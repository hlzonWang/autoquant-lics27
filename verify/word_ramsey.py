"""Word Ramsey tests. '_' is padding. All input NFAs accept convolutions only."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import product, zip_longest
from random import Random

G = '01'
D = '_'
PAD = G+D
PAIRS = tuple(w for w in product(PAD,repeat=2) if w != (D,D))


def conv(z):
    return tuple(zip_longest(*z,fillvalue=D))


@dataclass
class NFA:
    n: int
    Q: tuple
    I: tuple
    F: set
    table: dict

    def step(self,p,w):
        return self.table.get((p,w), ())

    def accepts(self,z):
        states = self.I
        for col in conv(z):
            states = {t for p in states for t in self.step(p,col)}
        return bool(self.F.intersection(states))


def closure(initial, edges):
    reached = set(initial)
    todo = list(reached)
    while todo:
        for q in edges(todo.pop()):
            if q not in reached:
                reached.add(q)
                todo.append(q)
    return reached


def has_infinite_clique(a):
    """BGLZ 4.4, with # cuts as macro states. Before the first # the
    unconstrained bottom components need no storage. Multiple initials
    can be homogenized by finite Ramsey. During alpha padding, nu is
    already finished and must not read a spurious (_,_) column.
    """
    def block(cut):
        p,q = cut
        def edges(state,first=False):
            u,v,s,t,end = state
            for b in G:
                diag = a.step(u,(b,b))
                if not diag:
                    continue
                mu = (None,) if s is None else a.step(s,(D,b))
                if not mu:
                    continue
                for c in (D if end else PAD):
                    if c==D and first:
                        continue
                    lam = a.step(v,(c,b))
                    if not lam:
                        continue
                    nu = (t,) if t is None or c==D else a.step(t,(D,c))
                    for i,j,k,l in product(diag,lam,mu,nu):
                        yield (i,j,k,l,c==D)
        start = (p,p,q,q,False)
        return {(u,v) for u,v,s,t,_ in closure(edges(start,True), edges)
                if s is None or (v==s and t in a.F)}

    # An infinite path in this finite graph is precisely infinitely many #s.
    done, active = set(), set()
    def cycle(v):
        if v in active:
            return True
        if v in done:
            return False
        active.add(v)
        if any(cycle(w) for w in block(v)):
            return True
        active.remove(v)
        done.add(v)
        return False
    return any(cycle((p,None)) for p in a.I)


def specialize(a,z):
    """Product with a linear parameter reader. Consume remaining parameter
    columns at end of the binary input with both unknown tracks padded.
    """
    cols = conv(z)
    length = len(cols)
    rows = {}
    final = set()
    for i in reversed(range(length+1)):
        c = cols[i] if i<length else (D,)*len(z)
        for p in a.Q:
            if (p in a.F if i==length else
                    any((v,i+1) in final for v in a.step(p,c+(D,D)))):
                final.add((p,i))
            for pair in PAIRS:
                vs = a.step(p,c+pair)
                if vs:
                    rows[(p,i),pair] = tuple((v,min(i+1,length)) for v in vs)
    return NFA(2,tuple(product(a.Q,range(length+1))),tuple((p,0) for p in a.I),final,rows)


def prefix_ramsey(a):
    k = a.n-2
    rows = defaultdict(set)
    tail = {}
    for (p,w),vs in a.table.items():
        if w[-1]==w[-2]!=D and any(c!=D for c in w[:-2]):
            rows[p,w[:-2]].update(vs)
        if w[:-2]==(D,)*k and w[-2:]!=(D,D):
            for mask in range(4):
                pad = (w[-2]==D) + 2*(w[-1]==D)
                if mask & ~pad == 0:
                    tail[(p,mask),w[-2:]] = tuple((v,pad) for v in vs)
    b = NFA(2,tuple(product(a.Q,range(4))),(),set(product(a.F,range(4))),tail)
    final = set()
    for p in a.Q:
        b.I = ((p,0),)
        if has_infinite_clique(b):
            final.add(p)
    return NFA(k,a.Q,a.I,final,dict(rows))


def duplicated(a):
    """Theorem 2.2: read alpha_1 on the packed alphabet (x,z), guess
    beta_1=(y,z). After z, finish the first block by epsilon projection.
    Beyond # all parameter coordinates must be absent, since the two
    copies must be equal even in comparisons with the first word.
    Validity of both packed words follows from validity of a.
    """
    k = a.n-2
    blank = (D,)*k
    initial = tuple((i,i) for i in a.I)
    rows = defaultdict(set)
    letters = {w[:-2] for _,w in a.table if w[:-2]!=blank}
    def pair_step(state,c,x,y):
        p,q = state
        return product(a.step(p,c+(y,y)),a.step(q,c+(x,y)))
    for p,q in product(a.Q,repeat=2):
        for c in letters:
            for x,y in product(PAD,repeat=2):
                for v in pair_step((p,q),c,x,y):
                    rows[(p,q),c].add(v)
    # # can be taken now or after a nonempty extension. When alpha ends
    # earlier than beta, padding must continue up to #.
    def post(cut):
        p,q = cut
        def advance(state,first=False):
            i,j,h,l,end = state
            for x,y in product(D if end else PAD,G):
                if first and x==D:
                    continue
                for u,v in pair_step((i,j),blank,x,y):
                    for m in a.step(h,blank+(D,y)):
                        for n in ((l,) if x==D else a.step(l,blank+(D,x))):
                            yield (u,v,m,n,x==D)
        start = (p,p,q,q,False)
        return {(i,j) for i,j,h,l,_ in closure(advance(start,True),advance)
                if j==h and l in a.F}
    graph = {v:post(v) for v in product(a.Q,repeat=2)}
    good = set(graph)
    while True:
        new = {v for v in good if graph[v]&good}
        if new==good:
            break
        good = new
    # Nonempty alpha_1 is automatic if z is nonempty. For z empty,
    # require an actual first letter before permitting the first cut.
    def extend(state):
        p,q,end=state
        for x,y in product(D if end else PAD,G):
            for u,v in pair_step((p,q),blank,x,y):
                yield u,v,x==D
    final = {v for v in graph if any((i,j) in good for i,j,_ in closure([(*v,False)],extend))}
    fresh = ('initial',)
    for v in initial:
        for c in letters:
            if (v,c) in rows:
                rows[fresh,c].update(rows[v,c])
        if any(t in final for x,y in product(G,repeat=2) for t in pair_step(v,blank,x,y)):
            final.add(fresh)
    return NFA(k,tuple(graph)+(fresh,),(fresh,),final,dict(rows))


def compile_valid(n,start,advance,accept):
    """Reachable part of a DFA crossed with the per-coordinate padding DFA."""
    rows = {}
    states = [(start,0)]
    for p,mask in states:
        for w in product(PAD,repeat=n):
            pad = sum(1<<i for i,c in enumerate(w) if c==D)
            if pad==(1<<n)-1 or mask & ~pad:
                continue
            q = advance(p,*w)
            if q is not None:
                target = (q,pad)
                if target not in states:
                    states.append(target)
                rows[((p,mask),w)] = (target,)
    return NFA(n,tuple(states),(states[0],),{s for s in states if accept(s[0])},rows)


def examples():
    def shorter(p,x,y):
        return int(x==D) if y!=D else None
    binary = [
        ('shorter',shorter,bool,True),
        ('unary shorter',lambda p,x,y:shorter(p,x,y) if '1' not in (x,y) else None,bool,True),
        ('successor',lambda p,x,y:shorter(p,x,y) if not p else None,bool,False),
        ('bounded unequal',lambda p,x,y: p+1+10*(D in (x,y)) if p%10<5 and '1' not in (x,y)
         else None,lambda p:p>=10,False),
        ('marker order',lambda p,x,y:
         (1 if x=='1' else 0) if p==0 and y=='0' else
         (2 if y=='1' else 1) if p==1 and x!='1' and y!=D else
         2 if p==2 and '1' not in (x,y) else None,lambda p:p==2,True),
        ('empty left',lambda p,x,y:0 if (x,y)==(D,'0') else None,lambda p:True,False),
        ('empty right',lambda p,x,y:0 if y==D else None,lambda p:True,False),
        ('empty pair only',lambda *args:None,lambda p:True,False),
        ('epsilon optional',lambda p,x,y:shorter(p,x,y) if y=='0' and x!='1' else None,bool,True),
        ('nontransitive',lambda p,x,y:(1 if x==D else 0) if p!=2 and y=='0' and x!='1' else
         2 if p==0 and (x,y)==('1','0') else None,bool,True),
        ('equality',lambda p,x,y:0 if x==y else None,lambda p:True,False),
        ('strict reverse',lambda p,x,y:shorter(p,y,x),bool,False),
        ('unequal length',lambda p,x,y:int(D in (x,y)),bool,True),
        ('universal with epsilon',lambda *args:0,lambda p:True,True),
        ('without epsilon',lambda p,x,y:1 if p or D not in (x,y) else None,bool,True),
    ]
    for name,step,final,truth in binary:
        yield name,compile_valid(2,0,step,final),lambda z,v=truth:v
    # Require both words strictly beyond the parameter boundary.
    yield 'long tail',compile_valid(3,0,lambda p,z,x,y: int(p or z==D and D not in (x,y)),
                                    bool),lambda z:True
    yield 'bounded by parameter',compile_valid(3,0,lambda p,z,x,y:0 if z!=D else None,
                                               lambda p:True),lambda z:False
    yield 'padding trap',compile_valid(3,0,lambda p,z,x,y:0 if z==D or x==y==D else None,
                                       lambda p:True),lambda z:not z[0]
    yield 'short witnesses',compile_valid(3,0,lambda p,z,x,y:1 if p==0 or x==y==D else None,
                                          lambda p:True),lambda z:False
    yield 'parameter exceeds second',compile_valid(4,0,lambda p,a,b,x,y:
             int(p or a!=D and b==D) if x==y=='0' or a==b==D else None,
             bool),lambda z:len(z[0])>len(z[1])
    yield 'uneven parameters',compile_valid(4,0,lambda p,a,b,x,y:0 if b!=D or a==D else None,
                                             lambda p:True),lambda z:len(z[0])<=len(z[1])
    yield 'unreachable accepting junk',NFA(3,(0,1),(0,),{1},
           {(1,w):(1,) for w in product(PAD,repeat=3) if w!=(D,)*3}),lambda z:False


def random_valid(rng,k,n):
    # A state's mask records exactly the tapes that have already ended.
    # No transition can revive one of them. Bias toward productive tails.
    masks = [0]
    if k:
        masks.append((1<<k)-1)
    if len(masks)<n:
        masks.append((1<<(k+1))-1)
    while len(masks)<n:
        masks.append(rng.choice([0,(1<<k)-1,rng.randrange((1<<(k+2))-1),
                                 rng.randrange(1<<k)]))
    rows = {}
    density = rng.uniform(.23,.88)
    for w in product(PAD,repeat=k+2):
        mask = sum(1<<i for i,c in enumerate(w) if c==D)
        if mask==(1<<(k+2))-1:
            continue
        for p in range(n):
            if masks[p]&~mask:
                continue
            qs = tuple(q for q,m in enumerate(masks) if m==mask and rng.random()<density)
            if qs:
                rows[p,w]=qs
    return NFA(k+2,tuple(range(n)),(0,),{p for p in range(n) if rng.random()<.65},rows)


def words(k,h):
    values = [''.join(w) for i in range(h+1) for w in product(G,repeat=i)]
    return sorted(product(values,repeat=k),key=lambda z:sum(map(len,z)))


def run():
    stats = Counter()
    total = 0
    def structural(a,b):
        # On valid inputs a padded prefix often has no accepting extension.
        # Check the transition rule directly even for dead/junk states.
        if b.Q!=a.Q or b.I!=a.I:
            raise AssertionError(f'wrong prefix Q or I {a=!r} {b=!r}')
        for v in product(PAD,repeat=b.n):
            for p in a.Q:
                want = set()
                if v!=(D,)*b.n:
                    for c in G:
                        want.update(a.step(p,v+(c,c)))
                got = set(b.step(p,v))
                if got!=want:
                    raise AssertionError(f'prefix {p=} {v=} {got=} {want=} {a=!r}')

    def measure(a,z,nested):
        b = prefix_ramsey(a)
        ref = duplicated(a)
        if nested:
            return (prefix_ramsey(b).accepts(z),has_infinite_clique(specialize(ref,z)))
        return (b.accepts(z),has_infinite_clique(specialize(a,z)),ref.accepts(z))

    def reduce_failure(a,z,nested):
        # Delete transitions to a fixed point. Subautomata preserve validity.
        changed = True
        while changed:
            changed = False
            for key,qs in list(a.table.items()):
                for q in sorted(qs):
                    table = dict(a.table)
                    table[key] = set(table[key])-{q}
                    if not table[key]:
                        del table[key]
                    trial = NFA(a.n,a.Q,a.I,a.F,table)
                    if len(set(measure(trial,z,nested)))>1:
                        a = trial
                        changed = True
        return a

    def check(a,name,known=None,nested=False):
        nonlocal total
        total += 1
        b = prefix_ramsey(a)
        structural(a,b)
        ref = duplicated(a)
        if nested:
            inner = b
            b = prefix_ramsey(inner)
            structural(inner,b)
        else:
            direct = ref
            ref = a
        for z in words(b.n, 2 if nested else 4):
            ours = b.accepts(z)
            binary = specialize(ref,z)
            fixed = has_infinite_clique(binary)
            if known or nested:
                for pair in words(2,1):
                    if binary.accepts(pair)!=ref.accepts(z+pair):
                        raise AssertionError(f'bad specialization {name} {z=} {pair=} '
                                             f'fixed={binary.accepts(pair)} direct={ref.accepts(z+pair)} {a!r}')
            other = fixed if nested else direct.accepts(z)
            truth = known(z) if known else fixed
            if not ours==fixed==other==truth:
                if not ours==fixed==other:
                    a = reduce_failure(a,z,nested)
                    answers = measure(a,z,nested)
                    raise AssertionError(f'{name} Ramsey depth={1+nested} {z=} '
                                         f'(prefix,fixed[,duplicated])={answers} minimal edges\n{a!r}')
                raise AssertionError(f'{name} Ramsey depth={1+nested} {z=} prefix={ours} '
                                     f'fixed={fixed} duplicated={other} expected={truth}\n{a!r}')
            stats[ours]+=1
    for name,a,known in examples():
        check(a,name,known)
    print(f'  word handcrafted {total}, {dict(stats)}',flush=True)
    rng = Random(6237)
    hand = stats.copy()
    for i in range(300):
        k = (0,1,1,1,2)[i%5]
        check(random_valid(rng,k,2+i%3),f'random #{i}')
    print('  word random 300',dict(stats-hand),flush=True)
    before = stats.copy()
    for i in range(20):
        # Five tapes require successive masks for the two nested tails.
        n = 5
        masks = (0,1,3,7,15)
        table = {}
        for p,m in enumerate(masks):
            for q in range(p,n):
                for w in product(*(D if masks[q]>>j&1 else G for j in range(5))):
                    if rng.random()<(.85 if i%2 else .35):
                        table[p,w]=(q,)
        check(NFA(5,tuple(range(n)),(0,),{4},table),f'nested #{i}',nested=True)
    nested_stats = stats-before
    print('  word nested 20',dict(nested_stats))
    if len(nested_stats)!=2:
        raise AssertionError('one-sided nested cases')
    return total,stats


if __name__=='__main__':
    print(run())
