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
            # Every `#` child starts a fresh layer whose progress flag resets to True (Appendix A.5).
            pending = mu | {l}
            yield True, ((True,True,k,k,pending,pending,True),)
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


def at(t,path):
    for i in path:
        t = t[i]
    return t


# ---------------------------------------------------------------------------
# Suite 4B: Exact 9-State Bottom-Up Carry DTA & Level-1/2 Stockmeyer Trees
# (Lemma 18 & Appendix A.1, matching TreeLowerBound.lean verbatim)
# ---------------------------------------------------------------------------

def carry_out_step(q, b, star_out):
    if q == 'all1':
        if b == 1 and star_out == 0: return 'all1'
        if b == 0 and star_out == 1: return 'seen'
        if b == 0 and star_out == 0: return 'has0'
    elif q == 'has0':
        if b == 0 and star_out == 1: return 'seen'
        if star_out == 0: return 'has0'
    elif q == 'seen':
        if b == 1 and star_out == 0: return 'seen'
    return 'rej'


def carry_in_step(q, b, star_in):
    if q == 'all0':
        if b == 0 and star_in == 0: return 'all0'
        if b == 1 and star_in == 1: return 'seen'
        if b == 1 and star_in == 0: return 'has1'
    elif q == 'has1':
        if b == 1 and star_in == 1: return 'seen'
        if star_in == 0: return 'has1'
    elif q == 'seen':
        if b == 0 and star_in == 0: return 'seen'
    return 'rej'


def carry_out_run(cells):
    q = 'all1'
    for b, s_out in reversed(cells):
        q = carry_out_step(q, b, s_out)
    return q


def carry_in_run(cells):
    q = 'all0'
    for b, s_in in reversed(cells):
        q = carry_in_step(q, b, s_in)
    return q


def carry_out_accepts(cells):
    return carry_out_run(cells) in ('all1', 'seen')


def carry_in_accepts(cells):
    return carry_in_run(cells) in ('all0', 'seen')


def carry9_accepts(cells):
    return (carry_out_accepts([(b, so) for b, _si, so in cells]) and
            carry_in_accepts([(b, si) for b, si, _so in cells]))


def tower_n(m, level):
    """Exact tower recurrence: level=1 -> m bits (range 2^m); level=k+1 -> tower_n(m, k) -> 2^(tower_n)."""
    val = m
    for _ in range(level - 1):
        val = 1 << val
    return val


def mk_stock_tree(m, level, val):
    """Build canonical valid Stockmeyer tree (level=1: m-bit tuple; level>=2: tower_n(m, level) cells)."""
    assert level >= 1
    if level == 1:
        return tuple((val >> i) & 1 for i in range(m))
    N = tower_n(m, level)
    bits = [(val >> i) & 1 for i in range(N)]
    cells = []
    for i in range(N):
        b = bits[i]
        s_out = int((b == 0) and all(bits[j] == 1 for j in range(i)))
        s_in = int((b == 1) and all(bits[j] == 0 for j in range(i)))
        cells.append((b, s_in, s_out, mk_stock_tree(m, level - 1, i)))
    return tuple(cells)


def stock_neq(level, u1, u2):
    if level == 1:
        return any(b1 != b2 for b1, b2 in zip(u1, u2)) or len(u1) != len(u2)
    return any(b1 != b2 and not stock_neq(level - 1, idx1, idx2)
               for (b1, _si1, _so1, idx1) in u1
               for (b2, _si2, _so2, idx2) in u2)


def stock_eq(level, u1, u2):
    return not stock_neq(level, u1, u2)


def _bad_succ_l1_bit(u1, u2, modular=False):
    """Pure bit-level Level-1 successor check (matching `BadSucc1Bit` / `BadSuccMod1Bit` in Lean)."""
    if len(u1) != len(u2):
        return True
    c = next((i for i, b in enumerate(u1) if b == 0), None)
    if c is None:
        return (not all(b == 0 for b in u2)) if modular else True
    return not (
        all(u2[j] == 0 for j in range(c)) and
        u2[c] == 1 and
        all(u2[j] == u1[j] for j in range(c + 1, len(u1)))
    )


def stock_bad_succ(level, u1, u2):
    """Exact Lemma 18 `StockBadSucc` formula (matching `TreeLowerBound.lean` verbatim):
    `¬R_locsucc ∨ (pickcarry ∧ Neq_{k-1}) ∨ (pickabove ∧ Eq_{k-1})`."""
    if level == 1:
        return _bad_succ_l1_bit(u1, u2, modular=False)
    loc_succ = (
        carry_out_run([(b, so) for b, _si, so, _ in u1]) == 'seen' and
        carry_in_run([(b, si) for b, si, _so, _ in u2]) == 'seen'
    )
    if not loc_succ:
        return True
    # pickcarry ∧ Neq_{k-1}
    for c1, (_b1, _si1, so1, idx1) in enumerate(u1):
        if so1 != 1:
            continue
        for c2, (_b2, si2, _so2, idx2) in enumerate(u2):
            if si2 != 1:
                continue
            if stock_neq(level - 1, idx1, idx2):
                return True
            # pickabove ∧ Eq_{k-1}
            for r1 in range(c1 + 1, len(u1)):
                b1, _s1, _o1, ridx1 = u1[r1]
                for r2 in range(c2 + 1, len(u2)):
                    b2, _s2, _o2, ridx2 = u2[r2]
                    if b1 != b2 and stock_eq(level - 1, ridx1, ridx2):
                        return True
    return False


def stock_bad_succ_mod(m, level, u1, u2):
    """Exact Lemma 18 `StockBadSuccMod` formula (matching `TreeLowerBound.lean` verbatim)."""
    if level == 1:
        return _bad_succ_l1_bit(u1, u2, modular=True)
    ro = carry_out_run([(b, so) for b, _si, so, _ in u1])
    ri = carry_in_run([(b, si) for b, si, _so, _ in u2])
    loc_succ_mod = (ro == 'seen' and ri == 'seen') or (ro == 'all1' and ri == 'all0')
    if not loc_succ_mod:
        return True
    if ro == 'all1' and ri == 'all0':
        return False
    return stock_bad_succ(level, u1, u2)


def test_stockmeyer_dual_carry(stats):
    instances = 0
    # 1. Exhaustive 9-state carry DTA verification for lengths 1, 2, 3
    for L in (1, 2, 3):
        for vec in product((0, 1), repeat=3 * L):
            cells = [(vec[3 * i], vec[3 * i + 1], vec[3 * i + 2]) for i in range(L)]
            bits = [c[0] for c in cells]
            exp_out = all(
                (cells[i][2] == 1) == (bits[i] == 0 and all(bits[j] == 1 for j in range(i)))
                for i in range(L)
            )
            exp_in = all(
                (cells[i][1] == 1) == (bits[i] == 1 and all(bits[j] == 0 for j in range(i)))
                for i in range(L)
            )
            got = carry9_accepts(cells)
            exp = exp_out and exp_in
            if got != exp:
                raise AssertionError(f'carry9 mismatch L={L} {cells=}: got={got} exp={exp}')
            stats[exp] += 1

    # 2. Level-1 Stockmeyer trees (m = 1, 2, 3)
    for m in (1, 2, 3):
        instances += 1
        N = 1 << m
        trees_l1 = [mk_stock_tree(m, 1, v) for v in range(N)]
        for v1, u1 in enumerate(trees_l1):
            for v2, u2 in enumerate(trees_l1):
                for got, exp, tag in (
                    (stock_neq(1, u1, u2), v1 != v2, 'neq'),
                    (stock_eq(1, u1, u2), v1 == v2, 'eq'),
                    (stock_bad_succ(1, u1, u2), v2 != v1 + 1, 'bad_succ'),
                    (stock_bad_succ_mod(m, 1, u1, u2), v2 != (v1 + 1) % N, 'bad_succ_mod'),
                ):
                    if got != exp:
                        raise AssertionError(f'L1 m={m} {tag} ({v1},{v2}): got={got} exp={exp}')
                    stats[exp] += 1

    # 3. Level-2 Stockmeyer dual-carry trees (m = 1 => N2=4; m = 2 => N2=16)
    for m in (1, 2):
        instances += 1
        N1 = 1 << m
        N2 = 1 << N1
        trees_l2 = [mk_stock_tree(m, 2, v) for v in range(N2)]
        # Verify 9-state DTA accepts every canonical tree and rejects EVERY single carry-bit flip
        for v, u in enumerate(trees_l2):
            raw = [(b, si, so) for b, si, so, _ in u]
            if not carry9_accepts(raw):
                raise AssertionError(f'L2 m={m} v={v} valid tree rejected by carry9')
            stats[True] += 1
            for pos in range(N1):
                for field in (1, 2):
                    mut = list(raw)
                    row = list(mut[pos])
                    row[field] ^= 1
                    mut[pos] = tuple(row)
                    if carry9_accepts(mut):
                        raise AssertionError(f'L2 m={m} v={v} mutated carry ({pos},{field}) accepted!')
                    stats[False] += 1
        # Verify Lemma 18 StockNeq / StockEq / StockBadSucc / StockBadSuccMod on ALL pairs (v1, v2)
        for v1, u1 in enumerate(trees_l2):
            for v2, u2 in enumerate(trees_l2):
                for got, exp, tag in (
                    (stock_neq(2, u1, u2), v1 != v2, 'neq'),
                    (stock_eq(2, u1, u2), v1 == v2, 'eq'),
                    (stock_bad_succ(2, u1, u2), v2 != v1 + 1, 'bad_succ'),
                    (stock_bad_succ_mod(m, 2, u1, u2), v2 != (v1 + 1) % N2, 'bad_succ_mod'),
                ):
                    if got != exp:
                        raise AssertionError(f'L2 m={m} {tag} ({v1},{v2}): got={got} exp={exp}')
                    stats[exp] += 1
    print(f'  Stockmeyer dual-carry + 9-state DTA: {instances} instances verified', flush=True)
    return instances


# ---------------------------------------------------------------------------
# Suite 4C: Exact (m + 1)-State Bottom-Up Reverse Init-Config DFA (Appendix A.2)
# ---------------------------------------------------------------------------

def init_dfa_step(q_init, blank, w, st, sym):
    m = len(w)
    if st == 0:
        return None
    if st == m and sym == ('tape', blank):
        return st
    if st == 1:
        return 0 if sym == ('head', q_init, w[0]) else None
    return (st - 1) if sym == ('tape', w[st - 1]) else None


def init_dfa_run(q_init, blank, w, cells):
    st = len(w)
    for sym in reversed(cells):
        st = init_dfa_step(q_init, blank, w, st, sym)
        if st is None:
            return None
    return st


def make_init_cfg(q_init, blank, w, N):
    return [('head', q_init, w[0])] + [('tape', w[i]) for i in range(1, len(w))] + [('tape', blank)] * (N - len(w))


def test_reverse_init_dfa(stats):
    q_init, blank = 'q0', '_'
    inputs = [['a'], ['a', 'b'], ['a', 'b', 'a'], ['1', '0', '1', '1']]
    for w in inputs:
        m = len(w)
        alt_syms = [('tape', blank), ('tape', 'z'), ('head', q_init, w[0]), ('head', 'q1', w[0]), ('head', q_init, blank)]
        for N in (m, m + 1, m + 2, m + 4):
            cfg = make_init_cfg(q_init, blank, w, N)
            if init_dfa_run(q_init, blank, w, cfg) != 0:
                raise AssertionError(f'initDFA rejected valid cfg w={w} N={N}')
            stats[True] += 1
            # Single-cell mutations at every tape position
            for pos in range(N):
                for bad in alt_syms:
                    if bad == cfg[pos]:
                        continue
                    mut = list(cfg)
                    mut[pos] = bad
                    if init_dfa_run(q_init, blank, w, mut) == 0:
                        raise AssertionError(f'initDFA accepted mutated cfg w={w} N={N} pos={pos} bad={bad}')
                    stats[False] += 1
        # Too-short configurations (< m) must always reject
        for short_len in range(m):
            short_cfg = make_init_cfg(q_init, blank, w, m)[:short_len]
            if init_dfa_run(q_init, blank, w, short_cfg) == 0:
                raise AssertionError(f'initDFA accepted too-short cfg w={w} len={short_len}')
            stats[False] += 1
    print(f'  Reverse (m+1)-state init-config DFA: {len(inputs)} input lengths verified', flush=True)
    return len(inputs)


# ---------------------------------------------------------------------------
# Suite 4D: Exact Appendix A.3 4-Phase 3-Cell ATM Neighborhood DTA & Trees
# ---------------------------------------------------------------------------

def matches_ctrl(tag, ctrl_ty):
    return ((tag == 'acc' and ctrl_ty == 'acc') or
            (tag in ('ex1', 'ex2') and ctrl_ty == 'ex') or
            (tag == 'univ' and ctrl_ty == 'univ'))


class ToySpaceATM:
    """Space-bounded ATM with deterministic 3-cell neighborhood rule local_next(tag, L, C, R, branch)."""
    def __init__(self, q_init, blank, ctrl, rules):
        # rules[(q, a, tag, branch)] = (q', write_a, dir in {-1, 0, +1})
        self.q_init = q_init
        self.blank = blank
        self.ctrl = ctrl
        self.rules = rules

    def _move(self, sym, tag, branch):
        if sym[0] != 'head':
            return None
        q, a = sym[1], sym[2]
        return self.rules.get((q, a, tag, branch))

    def local_next(self, tag, left, cur, right, branch):
        # Check if head moves into `cur` from `left` (dir=+1), stays at `cur` (dir=0), or enters from `right` (dir=-1)
        cur_sym = cur[2] if cur[0] == 'head' else cur[1]
        if cur[0] == 'head':
            mv = self._move(cur, tag, branch)
            if mv is None:
                return None
            q2, w2, d = mv
            if d == 0:
                return ('head', q2, w2)
            return ('tape', w2)
        if left[0] == 'head':
            mv = self._move(left, tag, branch)
            if mv is None:
                return None
            q2, _w2, d = mv
            if d == 1:
                return ('head', q2, cur_sym)
        if right[0] == 'head':
            mv = self._move(right, tag, branch)
            if mv is None:
                return None
            q2, _w2, d = mv
            if d == -1:
                return ('head', q2, cur_sym)
        return ('tape', cur_sym)

    def step_cfg(self, cfg, tag, branch):
        N = len(cfg)
        out = []
        for p in range(N):
            L = cfg[p - 1] if p > 0 else ('wallL',)
            C = cfg[p]
            R = cfg[p + 1] if p + 1 < N else ('wallR',)
            out.append(self.local_next(tag, L, C, R, branch))
        return out


def check_3cell_rule(atm, tag, c1, c2, left, cur, right):
    if tag == 'acc':
        return True
    if tag in ('ex1', 'ex2'):
        return c1 is not None and c1 == atm.local_next(tag, left, cur, right, 0)
    if tag == 'univ':
        return (c1 is not None and c2 is not None and
                c1 == atm.local_next('univ', left, cur, right, 0) and
                c2 == atm.local_next('univ', left, cur, right, 1))
    return False


def cfg_dta_run(atm, tag, c1, c2, cells_with_bul):
    hd = 'zero'
    phase = ('wait', ('wallR',))
    for sym, is_bul in reversed(cells_with_bul):
        if sym[0] in ('wallL', 'wallR'):
            hd = 'rej'
        elif sym[0] == 'head':
            hd = 'one' if (hd == 'zero' and matches_ctrl(tag, atm.ctrl[sym[1]])) else 'rej'
        if phase[0] == 'wait':
            phase = ('atBullet', sym, phase[1]) if is_bul else ('wait', sym)
        elif phase[0] == 'atBullet':
            if (not is_bul) and check_3cell_rule(atm, tag, c1, c2, sym, phase[1], phase[2]):
                phase = ('done', phase[1])
            else:
                phase = ('rej',)
        elif phase[0] == 'done':
            if is_bul:
                phase = ('rej',)
        else:
            phase = ('rej',)
    return hd, phase


def cfg_root_export(atm, tag, c1, c2, state):
    hd, phase = state
    if hd != 'one':
        return None
    if phase[0] == 'atBullet':
        return phase[1] if check_3cell_rule(atm, tag, c1, c2, ('wallL',), phase[1], phase[2]) else None
    if phase[0] == 'done':
        return phase[1]
    return None


def verify_atm_tree(atm, node, stats, expect_valid=True, expected_len=None):
    tag, cfg, children = node
    N = len(cfg)
    expected_arity = {'acc': 0, 'ex1': 1, 'ex2': 1, 'univ': 2}.get(tag, -1)
    shape_ok = (N >= 1 and (expected_len is None or N == expected_len) and
                len(children) == expected_arity and all(len(ch[1]) == N for ch in children))
    if not shape_ok:
        if expect_valid:
            raise AssertionError(f'Invalid ATM tree shape: tag={tag} N={N} expected_len={expected_len} arity={len(children)}')
        return False
    c_cfgs = [ch[1] for ch in children]
    all_ok = True
    for p in range(N):
        c1 = c_cfgs[0][p] if len(c_cfgs) >= 1 else None
        c2 = c_cfgs[1][p] if len(c_cfgs) >= 2 else None
        marked = [(cfg[i], i == p) for i in range(N)]
        exp_sym = cfg_root_export(atm, tag, c1, c2, cfg_dta_run(atm, tag, c1, c2, marked))
        if exp_sym != cfg[p]:
            all_ok = False
        if expect_valid:
            if exp_sym != cfg[p]:
                raise AssertionError(f'3-cell DTA rejected valid cell p={p} tag={tag} cfg={cfg}')
            stats[True] += 1
            # Mutate child cell p (for non-acc tags) and confirm rejection
            if tag in ('ex1', 'ex2'):
                bad_c1 = ('tape', 'ERR') if c1 != ('tape', 'ERR') else ('tape', 'ERR2')
                if cfg_root_export(atm, tag, bad_c1, None, cfg_dta_run(atm, tag, bad_c1, None, marked)) is not None:
                    raise AssertionError(f'3-cell DTA accepted bad child c1 at p={p}')
                stats[False] += 1
            elif tag == 'univ':
                for idx in (0, 1):
                    bc1, bc2 = c1, c2
                    if idx == 0:
                        bc1 = ('tape', 'ERR') if c1 != ('tape', 'ERR') else ('tape', 'ERR2')
                    else:
                        bc2 = ('tape', 'ERR') if c2 != ('tape', 'ERR') else ('tape', 'ERR2')
                    if cfg_root_export(atm, tag, bc1, bc2, cfg_dta_run(atm, tag, bc1, bc2, marked)) is not None:
                        raise AssertionError(f'3-cell DTA accepted bad univ child {idx} at p={p}')
                    stats[False] += 1
    if expect_valid:
        # Also test missing bullet, double bullet, duplicate head, and wrong tag
        no_bul = [(s, False) for s in cfg]
        c1_0 = c_cfgs[0][0] if len(c_cfgs) >= 1 else None
        c2_0 = c_cfgs[1][0] if len(c_cfgs) >= 2 else None
        if cfg_root_export(atm, tag, c1_0, c2_0, cfg_dta_run(atm, tag, c1_0, c2_0, no_bul)) is not None:
            raise AssertionError('3-cell DTA accepted 0 bullets')
        stats[False] += 1
        if N >= 2:
            dbl_bul = [(cfg[i], i in (0, 1)) for i in range(N)]
            if cfg_root_export(atm, tag, c1_0, c2_0, cfg_dta_run(atm, tag, c1_0, c2_0, dbl_bul)) is not None:
                raise AssertionError('3-cell DTA accepted 2 bullets')
            stats[False] += 1
            # Duplicate head mutation
            dup_hd = list(cfg)
            for idx in range(N):
                if dup_hd[idx][0] == 'tape':
                    dup_hd[idx] = ('head', atm.q_init, dup_hd[idx][1])
                    break
            marked0 = [(dup_hd[i], i == 0) for i in range(N)]
            if cfg_root_export(atm, tag, c1_0, c2_0, cfg_dta_run(atm, tag, c1_0, c2_0, marked0)) is not None:
                raise AssertionError('3-cell DTA accepted duplicate head')
            stats[False] += 1
        for ch in children:
            verify_atm_tree(atm, ch, stats, expect_valid=True, expected_len=N)
    else:
        for ch in children:
            all_ok = all_ok and verify_atm_tree(atm, ch, stats, expect_valid=False, expected_len=N)
    return all_ok


def test_atm_3cell_dta(stats):
    # Shared rich ATM alphabet/states covering ex1, ex2, univ, acc, left/right wall boundaries
    ctrl = {'q0': 'ex', 'qU': 'univ', 'qL': 'ex', 'qR': 'ex', 'qAcc': 'acc'}
    rules = {
        # ex1 moves right, ex2 enters univ on cell 0
        ('q0', 'a', 'ex1', 0): ('qR', 'b', 1),
        ('q0', 'a', 'ex2', 0): ('qU', 'a', 0),
        ('qR', '_', 'ex1', 0): ('qAcc', 'c', 1),
        ('qR', '_', 'ex2', 0): ('qAcc', 'd', 0),
        ('qR', 'b', 'ex1', 0): ('qAcc', 'b', 0),
        # univ branches: branch 0 stays & writes 'x' going to qL; branch 1 moves right going to qR
        ('qU', 'a', 'univ', 0): ('qL', 'x', 0),
        ('qU', 'a', 'univ', 1): ('qR', 'y', 1),
        ('qL', 'x', 'ex1', 0): ('qAcc', 'x', 0),
        ('qL', 'x', 'ex2', 0): ('qAcc', 'z', 0),
    }
    atm = ToySpaceATM('q0', '_', ctrl, rules)

    # Instance 1: Accepting ex1 chain hitting right wall (N=3)
    c0 = make_init_cfg('q0', '_', ['a'], 3)
    c1 = atm.step_cfg(c0, 'ex1', 0)
    c2 = atm.step_cfg(c1, 'ex1', 0)
    t1 = ('ex1', c0, [('ex1', c1, [('acc', c2, [])])])
    verify_atm_tree(atm, t1, stats, expect_valid=True)

    # Instance 2: Accepting ex2 -> univ -> (ex1->acc, ex2->acc) alternating tree (N=3)
    u0 = make_init_cfg('q0', '_', ['a'], 3)
    u1 = atm.step_cfg(u0, 'ex2', 0)
    u1_l = atm.step_cfg(u1, 'univ', 0)
    u1_r = atm.step_cfg(u1, 'univ', 1)
    u2_l = atm.step_cfg(u1_l, 'ex1', 0)
    u2_r = atm.step_cfg(u1_r, 'ex2', 0)
    t2 = ('ex2', u0, [('univ', u1, [('ex1', u1_l, [('acc', u2_l, [])]),
                                    ('ex2', u1_r, [('acc', u2_r, [])])])])
    verify_atm_tree(atm, t2, stats, expect_valid=True)

    # Instance 3: Direct univ root at left wall ⊢ (N=2)
    atm_u = ToySpaceATM('qU', '_', ctrl, rules)
    w0 = make_init_cfg('qU', '_', ['a'], 2)
    w_l = atm_u.step_cfg(w0, 'univ', 0)
    w_r = atm_u.step_cfg(w0, 'univ', 1)
    w_ll = atm_u.step_cfg(w_l, 'ex2', 0)
    w_rr = atm_u.step_cfg(w_r, 'ex2', 0)
    t3 = ('univ', w0, [('ex2', w_l, [('acc', w_ll, [])]),
                       ('ex2', w_r, [('acc', w_rr, [])])])
    verify_atm_tree(atm_u, t3, stats, expect_valid=True)

    # Instance 4: Multi-symbol input w='ab', N=4
    w4_0 = make_init_cfg('q0', '_', ['a', 'b'], 4)
    w4_1 = atm.step_cfg(w4_0, 'ex1', 0)
    w4_2 = atm.step_cfg(w4_1, 'ex1', 0)
    t4 = ('ex1', w4_0, [('ex1', w4_1, [('acc', w4_2, [])])])
    verify_atm_tree(atm, t4, stats, expect_valid=True)

    # Instance 5 (rejecting): tampered cell 0 (left wall ⊢ boundary check in cfg_root_export)
    bad_c1 = list(c1)
    bad_c1[0] = ('tape', 'WRONG')
    t5 = ('ex1', c0, [('ex1', bad_c1, [('acc', c2, [])])])
    if verify_atm_tree(atm, t5, stats, expect_valid=False):
        raise AssertionError('3-cell DTA failed to catch cell-0 left-wall tamper')
    stats[False] += 1

    # Instance 6 (rejecting): mismatched tag ('univ' on existential state q0), plus shape-error rejections
    t6 = ('univ', c0, [('acc', c1, []), ('acc', c1, [])])
    if verify_atm_tree(atm, t6, stats, expect_valid=False):
        raise AssertionError('3-cell DTA failed to catch tag/control-type mismatch')
    stats[False] += 1
    if verify_atm_tree(atm, ('acc', c2, [('acc', c2, [])]), stats, expect_valid=False):
        raise AssertionError('ATM verifier accepted acc leaf with extra child')
    stats[False] += 1
    if verify_atm_tree(atm, ('acc', [], []), stats, expect_valid=False):
        raise AssertionError('ATM verifier accepted empty configuration')
    stats[False] += 1

    print('  ATM 3-cell neighborhood DTA: 6 accepting/rejecting computation trees verified', flush=True)
    return 6


def run_gadget():
    stats = Counter()
    def compare(gadget,s,t,z,valid,reason=None):
        errors = gadget.errors(s,t,z)
        if (not errors)!=valid or (reason and reason not in errors):
            raise AssertionError(f'M_S languages={gadget.allowed} {s=} {t=} {z=} '
                                 f'errors={errors} expected valid={valid} {reason=}')
        stats[not errors]+=1

    instances = 0
    for common in (True,False):
        instances += 1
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

    instances += test_stockmeyer_dual_carry(stats)
    instances += test_reverse_init_dfa(stats)
    instances += test_atm_3cell_dta(stats)
    return instances,stats


if __name__=='__main__':
    print(run())
    print(run_gadget())
