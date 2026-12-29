"""Ranked trees are (label, *children), None means a missing subtree.
Rules are (column, child states, parent). In the inputs the required
track-presence pattern is encoded in the state, including at the root.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import product
from random import Random

D = '_'
MIX = {'a':0,'b':1,'c':2}
HIGH = {'a':0,'c':2,'d':3}


def rank(g,w):
    return max((g[c] for c in w if c!=D),default=0)


def unpack(ts):
    w = tuple(t[0] if t else D for t in ts)
    return w, tuple(tuple(t[j] if t and j<len(t) else None for t in ts)
                    for j in range(1,max(map(lambda t:len(t) if t else 0,ts),default=0)))


def trees(g,h):
    small = trees(g,h-1) if h else ()
    return [(a,)+cs for a,d in g.items() for cs in product(small,repeat=d)]


@dataclass
class NFTA:
    g: dict
    n: int
    Q: tuple
    F: set
    rules: list

    def __post_init__(self):
        self.up = defaultdict(set)
        for w,cs,q in self.rules:
            if all(c==D for c in w) or len(cs)!=rank(self.g,w):
                raise ValueError((w,cs,q))
            self.up[w,cs].add(q)

    def states(self,ts):
        w,sons = unpack(ts)
        choices = [self.states(c) for c in sons]
        return {q for cs in product(*choices) for q in self.up.get((w,cs),())}

    def accepts(self,*ts):
        return bool(self.F & self.states(ts))


def productive(rules):
    live = set()
    while True:
        nxt = live | {q for _,cs,q in rules if live.issuperset(cs)}
        if nxt==live:
            return live
        live = nxt


def infinite_states(rules):
    live = productive(rules)
    reach = {p:set() for p in live}
    for _,cs,q in rules:
        if live.issuperset(cs):
            for c in cs:
                reach[c].add(q)
    for p in live:
        for row in reach.values():
            if p in row:
                row.update(reach[p])
    return set().union(*(row for p,row in reach.items() if p in row))


def is_infinite(a):
    """Reference: DFS *downward* from finals through realizable rules.
    A repeated state on one branch gives a pump with productive siblings.
    """
    edges = defaultdict(set)
    heights = {}
    change = True
    while change:
        change = False
        for _,cs,q in a.rules:
            if all(c in heights for c in cs):
                edges[q].update(cs)
                if q not in heights:
                    heights[q] = 1+max((heights[c] for c in cs),default=-1)
                    change = True
    stack,done = set(),set()
    def dfs(q):
        if q in stack:
            return True
        if q in done:
            return False
        stack.add(q)
        if any(dfs(c) for c in edges[q]):
            return True
        stack.remove(q)
        done.add(q)
        return False
    return any(dfs(q) for q in a.F)


def height_test(a):
    """Enumerate all reachable root states by exact tree height. A tree
    of height >= N pumps. If there are arbitrarily tall accepted trees,
    take a subtree of height N and use a shortest productive context
    above its root (<= N-1 edges, sibling heights < N).
    """
    n = len(a.Q)
    exact = {q for _,cs,q in a.rules if not cs}
    upto = set(exact)
    for h in range(1,2*n):
        exact = {q for _,cs,q in a.rules if upto.issuperset(cs) and exact.intersection(cs)}
        if h>=n and a.F & exact:
            return True
        upto.update(exact)
    return False


def specialize(a,ts):
    """Exact product with fixed finite trees, sharing equal subtrees.
    A parameter-only child is compiled away using its actual run set.
    """
    n = a.n-len(ts)
    blank = (None,)*len(ts)
    sub = {blank}
    def visit(t):
        if t not in sub:
            sub.add(t)
            for c in unpack(t)[1]:
                visit(c)
    visit(ts)
    only = {t:a.states(t+(None,)*n) for t in sub if t!=blank}
    by = defaultdict(list)
    for w,cs,q in a.rules:
        if w[-n:]!=(D,)*n:
            by[w[:-n]].append((w[-n:],cs,q))
    rules = []
    for t in sub:
        w,sons = unpack(t)
        for v,cs,q in by[w]:
            d = rank(a.g,v)
            if any(cs[i] not in only[sons[i]] for i in range(d,len(sons))):
                continue
            children = tuple((sons[i] if i<len(sons) else blank,cs[i]) for i in range(d))
            rules.append((v,children,(t,q)))
    return NFTA(a.g,n,tuple(product(sub,a.Q)),{(ts,q) for q in a.F},rules)


class CombGame:
    """BGLZ 5.3 subset NBTA with a common Büchi event (#).

    At each node guess one common encoding letter and a transition for
    every obligation. Adam chooses a child. The four modes read beta/beta,
    alpha/beta, _/beta and _/alpha respectively. Track presence is forced
    by parent ranks. One marked path must continue forever, so a finite
    encoding cannot win. All infinite paths must visit # infinitely often.
    """
    def __init__(self,a):
        self.g = a.g
        self.down = defaultdict(list)
        live = productive(a.rules)
        for w,cs,q in a.rules:
            if live.issuperset(cs):
                self.down[q,w].append(cs)
        self.arena = {}

    def expand(self,state):
        alpha,beta,k,l,mu,nu,marked = state
        if not alpha and beta:
            # A hole is allowed only outside alpha. All older mu runs AND
            # this lambda spawn both a continuing and a terminating run.
            # Keeping all of them is essential for Figure 4.
            pending = mu | {l}
            yield True, ((True,True,k,k,pending,pending,marked),)
        for a,b in product(self.g if alpha else (D,),self.g if beta else (D,)):
            da,db = self.g.get(a,0),self.g.get(b,0)
            d = max(da,db)
            if marked and not d:
                continue
            options = [self.down.get((k,(b,b)),()) if beta else [()],
                       self.down.get((l,(a,b)),())]
            options.extend(self.down.get((p,(D,b)),()) for p in mu)
            options.extend(self.down.get((p,(D,a)),()) for p in nu)
            if not all(options):
                continue
            for r in product(*options):
                sons = []
                for i in range(d):
                    u = frozenset(c[i] for c in r[2:2+len(mu)]) if i<db else frozenset()
                    v = frozenset(c[i] for c in r[2+len(mu):]) if i<da else frozenset()
                    sons.append((i<da,i<db,r[0][i] if i<db else None,r[1][i],u,v))
                for chosen in (range(d) if marked else (-1,)):
                    yield False, tuple(s+(i==chosen,) for i,s in enumerate(sons))

    def winners(self,final):
        empty = frozenset()
        roots = {q:(True,True,q,q,empty,empty,True) for q in final}
        todo = list(roots.values())
        while todo:
            s = todo.pop()
            if s not in self.arena:
                moves = self.arena[s] = set(self.expand(s))
                todo.extend(c for _,move in moves for c in move if c not in self.arena)
        # nu Z . mu Y . (Pre_#(Z) or Pre_letter(Y)). A finite leaf has
        # an empty conjunction. # is a separate move, not a property of
        # all moves out of a node at which a hole is permitted.
        z = set(self.arena)
        while True:
            y = set()
            while True:
                before = len(y)
                for s in z-y:
                    for hole,move in self.arena[s]:
                        if (z if hole else y).issuperset(move):
                            y.add(s)
                            break
                if len(y)==before:
                    break
            if z==y:
                return {q for q,s in roots.items() if s in z}
            z = y


def tree_has_infinite_clique(a):
    return bool(CombGame(a).winners(a.F))


def eliminate(a,ram):
    n = 2 if ram else 1
    k = a.n-n
    fringe = [(w[k:],cs,q) for w,cs,q in a.rules if w[:k]==(D,)*k]
    diag = [(w,cs,q) for w,cs,q in fringe if w[0]==w[-1]]
    finite = productive(diag)
    if ram:
        special = CombGame(NFTA(a.g,2,a.Q,set(a.Q),fringe)).winners(a.Q)
    else:
        special = infinite_states(fringe)
    if not k:
        return bool(a.F & special)
    rules = []
    for w,cs,q in a.rules:
        v = w[:k]
        if v==(D,)*k or w[k]!=w[-1]:
            continue
        d = rank(a.g,v)
        if not (finite | special).issuperset(cs[d:]):
            continue
        flag = bool(special.intersection(cs[d:]))
        for bits in product((False,True),repeat=d):
            rules.append((v,tuple(zip(cs[:d],bits)),(q,flag or any(bits))))
    return NFTA(a.g,k,tuple(product(a.Q,(False,True))),{(q,True) for q in a.F},rules)


def typed(g,types,final,allow):
    """Generate only rules matching the exact track masks of their children."""
    n = len(types[0])
    rules = []
    for w in product((*g,D),repeat=n):
        present = tuple(int(c!=D) for c in w)
        if not any(present):
            continue
        children = [tuple(int(g.get(c,0)>j) for c in w) for j in range(rank(g,w))]
        choices = [[p for p,t in enumerate(types) if t==mask] for mask in children]
        for q,t in enumerate(types):
            if t==present:
                for cs in product(*choices):
                    if allow(w,cs,q):
                        rules.append((w,cs,q))
    return NFTA(g,n,tuple(range(len(types))),set(final),rules)


def random_nfta(g,ram,k,n,rng):
    width = k+1+ram
    types = [(1,)*width]
    if k:
        types.append((0,)+(1,)*(width-1))
    if len(types)<n and ram:
        types.append((0,)*(width-1)+(1,))
    while len(types)<n:
        types.append(rng.choice(types+([(1,0)] if k and not ram else [])))
    density = rng.uniform(.22,.9)
    return typed(g,types,[0],lambda *_:rng.random()<density)


def fringe_example(ram,growing):
    # A parameter leaf, a binary witness root. Left fringe is a constant
    # leaf. Right fringe is constant or a unary chain (strict increase).
    n = 1+ram
    rules = [(('a',)+('c',)*n,(1,2),0), ((D,)+('a',)*n,(),1)]
    if not growing:
        rules.append(((D,)+('a',)*n,(),2))
    elif ram:
        rules.extend([((D,'b','b'),(2,),2),((D,'a','b'),(3,),2),
                      ((D,D,'b'),(3,),3),((D,D,'a'),(),3)])
    else:
        rules.extend([((D,'a'),(),2),((D,'b'),(2,),2)])
    return NFTA(MIX,n+1,tuple(range(4)),{0},rules)


def asymmetric(ram):
    n = 1+ram
    a = fringe_example(ram,True)
    # Witness root unary, parameter root binary. Only the left subtree
    # grows. The entire right subtree has missing witness tracks.
    rules = a.rules + [(('c',)+('b',)*n,(0,4),5),(('b',)+(D,)*n,(4,),4),
                       (('a',)+(D,)*n,(),4)]
    return NFTA(MIX,n+1,tuple(range(6)),{5},rules)


def decorated(languages):
    """Section 5.1, with one-node decorations. Every old leaf must expand.
    A run seeded at such a leaf counts right moves modulo N.
    """
    colors = sorted(set.union(*languages))
    g = {'A':3,'C':0,**dict.fromkeys(colors,0)}
    rules = [(('A','A'),('root','root','any'),'root'),
             (('C','A'),(0,1,'q0'),'root')]
    rules.extend(((x,y),(),'any') for x,y in product(colors,repeat=2))
    for i,lang in enumerate(languages):
        rules.extend([((D,'C'),(),i),((D,'A'),(i,(i+1)%len(languages),f'q{i}'),i)])
        rules.extend(((D,c),(),f'q{i}') for c in sorted(lang))
    return NFTA(g,2,tuple(dict.fromkeys(q for _,_,q in rules)),{'root'},rules)


def run():
    total = 0
    stats = Counter()
    def compare(a,ram,ts):
        b = eliminate(a,ram)
        ref = specialize(a,ts)
        return (b.accepts(*ts) if ts else b,
                tree_has_infinite_clique(ref) if ram else is_infinite(ref))

    def shrink(a,ram,ts):
        changed = True
        while changed:
            changed = False
            for rule in list(a.rules):
                remaining = a.rules.copy()
                remaining.remove(rule)
                trial = NFTA(a.g,a.n,a.Q,a.F,remaining)
                if len(set(compare(trial,ram,ts)))>1:
                    a = trial
                    changed = True
        return a

    def check(name,a,ram,params,known=None):
        nonlocal total
        total += 1
        b = eliminate(a,ram)
        if isinstance(b,NFTA) and (set(b.Q)!=set(product(a.Q,(0,1))) or
                                  b.F!=set(product(a.F,(1,)))):
            raise AssertionError(f'wrong state/final set {ram=} {a=!r} {b=!r}')
        for t in params:
            ts = t if a.n-1-ram==2 else (t,) if t else ()
            result = b.accepts(*ts) if ts else b
            ref = specialize(a,ts)
            oracle = tree_has_infinite_clique(ref) if ram else is_infinite(ref)
            if ram:
                for x,y in product(trees(a.g,1),repeat=2):
                    if ref.accepts(x,y)!=a.accepts(*ts,x,y):
                        raise AssertionError(f'{name} bad Ramsey product {ts=} {x=} {y=} '
                                             f'product={ref.accepts(x,y)} direct={a.accepts(*ts,x,y)} {a!r}')
            else:
                height_answer = height_test(ref)
                if height_answer!=oracle:
                    raise AssertionError(f'{name} Inf {ts=} {oracle=} {height_answer=} {a!r}')
                # Compare every bounded membership, including parameter-
                # only tails. Height >= |Q| is already a pumping witness.
                def height(s):
                    return 1+max(map(height,s[1:]),default=-1)
                for s in trees(a.g,2):
                    accepted = ref.accepts(s)
                    if accepted!=a.accepts(*ts,s) or (accepted and height(s)>=len(ref.Q) and not oracle):
                        raise AssertionError(f'{name} {ts=} {s=} {accepted=} {oracle=} {a!r}')
            if result!=oracle or (known is not None and oracle!=known):
                if result!=oracle:
                    a = shrink(a,ram,ts)
                    result,oracle = compare(a,ram,ts)
                raise AssertionError(f'{name} {ram=} parameter={ts} 2Q={result} '
                                     f'oracle={oracle} {known=}\n{a!r}')
            stats[ram,result]+=1

    for ram in (False,True):
        for growing in (False,True):
            check('constant fringe / growing sibling',fringe_example(ram,growing),ram,[('a',)],growing)
        check('asymmetric',asymmetric(ram),ram,[('c',('a',),('b',('b',('a',))))],True)
        width = 1+ram
        for cycle in (True,False):
            rules = [(('a',)*width,(),0),(('b',)*width,(0,),0)]
            if ram and cycle:
                rules.extend([(('a','b'),(1,),0),((D,'a'),(),1),((D,'b'),(1,),1)])
            if not cycle and not ram:
                rules = [(('a',),(),0),(('b',),(1,),0),(('b',),(1,),1)]
            check('closed cycle or dead/equality',NFTA(MIX,width,(0,1),{0},rules),ram,[None],cycle)
        # A multi-parameter convolution with gaps on opposite tracks.
        # A subtree on the right exists only in the second parameter.
        base = asymmetric(ram)
        rules = []
        for w,cs,q in base.rules:
            pair = ('c','c') if q==5 else (D,w[0]) if q==4 else (w[0],w[0])
            if q==5:
                pair = ('b','c')
            rules.append((pair+w[1:],cs,q))
        check('two parameters',NFTA(MIX,base.n+1,base.Q,base.F,rules),ram,
              [(('b',('a',)),('c',('a',),('b',('a',))))],True)
    for common in (False,True):
        langs = intersection(common)
        check('BGLZ Figure 4 decorated',decorated(langs),True,[None],common)
    for ram,amount in ((False,170),(True,92)):
        rng = Random(4072+ram)
        before = stats.copy()
        for i in range(amount):
            g = MIX if i%4<2 else HIGH
            k = int(i%9!=0)
            n = 2+i%2
            a = random_nfta(g,ram,k,n,rng)
            check(f'random #{i}',a,ram,trees(g,2) if k else [None])
        diff = stats-before
        if len(diff)!=2:
            raise AssertionError(f'one-sided tree coverage {diff}')
        print('  tree', 'Ramsey' if ram else 'Inf',amount,'random',
              f'True={diff[ram,True]} False={diff[ram,False]}',flush=True)
    return total,Counter({b:sum(stats[r,b] for r in (False,True)) for b in (True,False)})


def intersection(common):
    # Four deterministic leaf automata. Only i rejects the leaf str(i).
    colors = set('0123') | ({'x'} if common else set())
    return [colors-{str(i)} for i in range(4)]


# Suite 4. A decoration is a single leaf recognized by a one-state
# partial automaton. z has '-' at shared internal nodes, a bit vector
# elsewhere, and a copy of the chosen automaton index at decoration leaves.
M = 2
BITS = tuple(product((0,1),repeat=M))  # low bit first


def encode(i):
    return tuple((i >> b)&1 for b in range(M))


def canonical(height,color):
    if not height:
        return ('C',)
    child = canonical(height-1,color)
    return ('A',child,child,(color,))


def witness(s,t,i=0):
    if s and s[0]=='A':
        return ('-',witness(s[1],t[1]),witness(s[2],t[2]),('-',))
    if t[0]=='C':
        return (encode(i),)
    return (encode(i),witness(None,t[1],i),witness(None,t[2],(i+1)%4),(encode(i),))


class MS:
    """Symbolic bad-triple NFTA. Evaluate the set of possible error runs.
    A subtree can report a single guessed bit (b,value) to its parent,
    or propagate an error. The carry into b is a predicate on the current
    letter. Control uses 2m reports and a constant number of shape/error
    states. The alphabet and decoration table here are for m=2 only.
    """
    def __init__(self,languages):
        self.allowed = {encode(i):set(lang) for i,lang in enumerate(languages)}
        self.colors = set.union(*languages)

    @staticmethod
    def edge(parent,reports,right):
        for b,value in reports:
            carry = right and all(parent[:b])
            if value != (parent[b] ^ carry):
                return True
        return False

    def decoration_error(self,label,leaf,run):
        # A decoration leaf checks its own run locally, then reports
        # just one bit for a possible mismatch with the parent.
        if len(run)!=1 or run[0] not in BITS or len(leaf)!=1:
            return True
        return (leaf[0] not in self.allowed[run[0]] or
                self.edge(label,enumerate(run[0]),False))

    def errors(self,s,t,z):
        bad = set()
        def visit(old,new,run):
            if not new or not run or (old and old[0] not in ('A','C')):
                bad.add('shape')
                return ()
            shared = old and old[0]=='A'
            if old and (new[0]!='A' or len(old)!=(4 if shared else 1)):
                bad.add('extension')
                return ()
            if new[0] not in ('A','C') or len(new)!=(4 if new[0]=='A' else 1) or len(run)!=len(new):
                bad.add('shape')
                return ()
            label = run[0]
            if shared:
                if label!='-' or run[3]!=('-',) or old[3] not in [(c,) for c in self.colors]:
                    bad.add('shared')
                if new[3] not in [(c,) for c in self.colors]:
                    bad.add('shape')
                for j in (1,2):
                    visit(old[j],new[j],run[j])
                return ()
            if label not in BITS:
                bad.add('counter format')
                return ()
            if old and any(label):
                bad.add('initial')
            if new[0]=='A':
                if self.decoration_error(label,new[3],run[3]):
                    bad.add('decoration')
                for j in (1,2):
                    reports = visit(None,new[j],run[j])
                    if self.edge(label,reports,j==2):
                        bad.add('increment' if j==2 else 'copy')
            return tuple(enumerate(label))
        if not s:
            bad.add('shape')
        visit(s,t,z)
        return bad


def replace_at(t,path,label):
    if not path:
        return (label,)+t[1:]
    i = path[0]
    return t[:i]+(replace_at(t[i],path[1:],label),)+t[i+1:]


def run_gadget():
    stats = Counter()
    def compare(gadget,s,t,z,valid,reason=None):
        errors = gadget.errors(s,t,z)
        if (not errors)!=valid or (reason and reason not in errors):
            raise AssertionError(f'M_S languages={gadget.allowed} {s=} {t=} {z=} '
                                 f'errors={errors} expected valid={valid} {reason=}')
        stats[not errors]+=1

    for common in (True,False):
        languages = intersection(common)
        gadget = MS(languages)
        direct = decorated(languages)
        for color in sorted(gadget.colors):
            seq = [canonical(j,color) for j in range(5)]
            clique = True
            for j,t in enumerate(seq):
                for s in seq[:j]:
                    z = witness(s,t)
                    valid = direct.accepts(s,t)
                    if not common and color=='3' and j<4 and not valid:
                        raise AssertionError(f'unexpected early obstruction {s=} {t=}')
                    compare(gadget,s,t,z,valid)
                    clique &= valid
                    if color=='x':
                        def mutate(run,path=()):
                            if run[0] in BITS:
                                kind = ('initial' if not path or
                                        at(z,path[:-1])[0]=='-' else
                                        {1:'copy',2:'increment',3:'decoration'}[path[-1]])
                                for wrong in BITS:
                                    if wrong!=run[0]:
                                        compare(gadget,s,t,replace_at(z,path,wrong),False,kind)
                            for i,child in enumerate(run[1:],1):
                                mutate(child,path+(i,))
                        mutate(z)
                        compare(gadget,s,t,z[:-1],False,'shape')
            if clique!=(color=='x'):
                raise AssertionError(f'{languages=} {color=} {clique=}')
        # Exhaustive local obstruction for arbitrary five-tree cliques.
        # Start at a leaf v1 of t0. From vi go right once, then left
        # until reaching a leaf of ti. In t4 the resulting v4 is internal,
        # with four simultaneous obligations (3,2,1,0). Any number of
        # left copies leaves the value unchanged. Exhaust every reported
        # bit vector on both edges, including wraparound, and every leaf.
        for p in BITS:
            for q in BITS:
                for right in (False,True):
                    wrong = gadget.edge(p,enumerate(q),right)
                    expected = q!=encode((p[0]+2*p[1]+right)%4)
                    if wrong!=expected:
                        raise AssertionError(f'M_S {p=} {q=} {right=} {wrong=} {expected=}')
                    stats[not wrong]+=1
        possible = set()
        for color in gadget.colors:
            # Each of the four decoration runs may be guessed independently.
            for indices in product(BITS,repeat=4):
                valid = all(not gadget.decoration_error(encode(i),(color,),(indices[i],))
                            for i in range(4))
                expected = (indices==tuple(map(encode,range(4))) and
                            all(color in lang for lang in languages))
                if valid!=expected:
                    raise AssertionError(f'{color=} {indices=} {valid=} {expected=}')
                if valid:
                    possible.add(color)
                stats[valid]+=1
        if possible!=set.intersection(*languages) or bool(possible)!=common:
            raise AssertionError(f'{languages=} {possible=} expected nonempty={common}')
        print(f'  M_S common={common}, feasible decorations={sorted(possible)}')
    return 2,stats


def at(t,path):
    for i in path:
        t = t[i]
    return t


if __name__=='__main__':
    print(run())
    print(run_gadget())
