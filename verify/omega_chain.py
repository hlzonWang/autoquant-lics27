"""Lazy Büchi constructions. Letters are tuples of bits, including ().
The independent cardinality oracle counts words, never accepting runs.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random


@lru_cache(None)
def alphabet(n):
    return tuple(product((0, 1), repeat=n))


class NBA:
    def __init__(self, n, initial, final, step, states=None):
        self.n, self.initial, self.final = n, tuple(initial), final
        self.step, self.states = step, states


def machine(n, size, initial, final, table):
    a = NBA(n, initial, final.__contains__, lambda p, w: table.get((p, w), ()), range(size))
    a.description = (n, size, tuple(initial), sorted(final),
                     sorted((p, w, sorted(rs)) for (p, w), rs in table.items() if rs))
    return a


def components(initial, step, accepting=None):
    """Iterative Tarjan. Yield SCCs in reverse topological order, lazily."""
    number, low, live, stack = {}, {}, set(), []
    active = {}
    for root in initial:
        if root in number:
            continue
        todo = [(root, None)]
        while todo:
            v, it = todo[-1]
            if it is None:
                low[v] = number[v] = len(number)
                if accepting:
                    active[v] = (active[todo[-2][0]] if len(todo)>1 else 0) + accepting(v)
                stack.append(v)
                live.add(v)
                it = iter(step(v))
                todo[-1] = v, it
            for w in it:
                if w not in number:
                    todo.append((w, None))
                    break
                if accepting and w in active and active[v] >= active[w] + (not accepting(w)):
                    # Accepting back edge. Only used for emptiness.
                    # Report the actual cycle, including its accepting vertex.
                    cycle = set()
                    for p,_ in reversed(todo):
                        cycle.add(p)
                        if p == w:
                            break
                    yield cycle
                    return
                if w in live:
                    low[v] = min(low[v], number[w])
            else:
                todo.pop()
                active.pop(v,None)
                if todo:
                    parent = todo[-1][0]
                    low[parent] = min(low[parent], low[v])
                if low[v] == number[v]:
                    group = set()
                    while v in live:
                        w = stack.pop()
                        live.remove(w)
                        group.add(w)
                    yield group


def fixed(a, x, y):
    """Intersect the leading coordinates with a lasso before projection."""
    if not y:
        raise ValueError('empty period')
    letters = x + y
    def step(state, w):
        p, i = state
        j = i + 1 if i + 1 < len(letters) else len(x)
        return ((q, j) for q in a.step(p, letters[i] + w))
    return NBA(a.n - len(y[0]), ((p, 0) for p in a.initial), lambda s: a.final(s[0]), step)


def nba_accepts_up(a, x, y):
    b = fixed(a, x, y)
    if b.n:
        raise ValueError('wrong lasso arity')
    def edges(p):
        return b.step(p, ())
    return any(any(map(b.final, c)) and (len(c) > 1 or next(iter(c)) in edges(next(iter(c))))
               for c in components(b.initial, edges, b.final))


def elim_exists(a):
    def step(p, w):
        return {q for bit in (0, 1) for q in a.step(p, w + (bit,))}
    return NBA(a.n-1, a.initial, a.final, step)


def elim_inf_single(a, *, first_bit_only=False):
    """An idle bridge can wait, or depart before the first differing bit. Completion
    permits splicing onto the accepting target forever. Infinitely many
    departures give distinct words. Conversely take a limit spine and thin
    accepting departures to meet one target infinitely often (finite Q).
    """
    def step(state, w):
        p, t, bridge, mode = state
        moves = [tuple(a.step(p, w + (c,))) for c in (0, 1)]
        targets = {v for c in (0, 1) for v in a.step(t, w + (c,))}
        out = set()
        for bit in (0, 1):
            # In an NFA two runs may split *before* their labels differ.
            src, different = (p,False) if bridge is None else bridge
            for u, v in product(moves[bit], targets):
                if not mode:
                    out.add((u, v, None, int(a.final(t))))
                else:
                    if bridge is None:
                        out.add((u, v, None, 1))
                    for c in (0,1):
                        for b in a.step(src, w+(c,)):
                            seen = different or c != bit
                            if first_bit_only and not seen:
                                continue
                            out.add((u,v,(b,seen),1))
                            if seen and b == v:
                                out.add((u,v,None,0))
        return out
    return NBA(a.n-1, ((p, t, None, 0) for p in a.initial for t in a.initial),
               lambda s: not s[3] and a.final(s[1]), step)


def elim_uncount_single(a):
    """Independent choices of two different returning words per block give
    continuum many words. Conversely two non-eventually-equal accepting
    runs can be thinned to common recurring states at synchronized times.
    """
    def hit(s):
        return len(s) == 6 and s[0] == s[1] == s[2] and all(s[3:])
    def step(s, w):
        out = set()
        if len(s) == 1:
            for bit in (0, 1):
                for q in a.step(s[0], w + (bit,)):
                    out.add((q,))
                    out.add((q, q, q, False, False, False))
        else:
            anchor, p, q, f, g, diff = s
            if hit(s):
                f = g = diff = False
            for i, j in alphabet(2):
                for r, t in product(a.step(p, w+(i,)), a.step(q, w+(j,))):
                    out.add((anchor, r, t, f or a.final(r), g or a.final(t), diff or i != j))
        return out
    return NBA(a.n-1, (s for p in a.initial for s in ((p,), (p,p,p,False,False,False))), hit, step)


OPS = {'E': elim_exists, 'Inf': elim_inf_single, 'Unc': elim_uncount_single}


def graph(a):
    todo = dict.fromkeys(a.initial)
    edges = {}
    while todo:
        p, _ = todo.popitem()
        row = edges[p] = {w: set(a.step(p, w)) for w in alphabet(a.n)}
        for qs in row.values():
            todo.update((v,None) for v in qs if v not in edges)
    return edges


def trim(a):
    """Delete dead states and quotient by strong labelled bisimulation.
    Safe between operators since the entire tuple language is preserved.
    """
    edges = graph(a)
    adj = {p: set().union(*row.values()) for p, row in edges.items()}
    live = set()
    for c in components(a.initial, adj.get):
        p = next(iter(c))
        cyclic = len(c) > 1 or p in adj[p]
        accepting = cyclic and any(map(a.final, c))
        if accepting or any(adj[q] & live for q in c):
            live.update(c)
    ordered = sorted(live, key=repr)
    color = {q: int(a.final(q)) for q in live}
    while True:
        classes, new = {}, {}
        for q in ordered:
            sig = (color[q], tuple(frozenset(color[v] for v in vs if v in live)
                                   for vs in edges[q].values()))
            new[q] = classes.setdefault(sig, len(classes))
        if new == color:
            break
        color = new
    table = {(i, w): tuple(dest) for (_, row), i in classes.items()
             for w, dest in zip(alphabet(a.n), row) if dest}
    return machine(a.n, len(classes), sorted({color[p] for p in a.initial if p in live}),
                   {color[p] for p in live if a.final(p)}, table)


def cardinalities(a):
    """On a productive cycle, two distinct live continuations imply infinity
    by delaying the deviation. Within an accepting SCC a differing pair
    yields noncommuting loops (close both paths and swap their order).
    With no such pair each accepting tail is determined by its entry state.
    """
    row = graph(a)
    adj = {p: set().union(*r.values()) for p,r in row.items()}
    live = set()
    infinite = continuum = False

    def branches(c, allowed):
        todo = [(p,p) for p in c]
        seen = set(todo)
        while todo:
            p, q = todo.pop()
            for (i, us), (j, vs) in product(row[p].items(), row[q].items()):
                for pair in product(us & allowed, vs & allowed):
                    if i != j:
                        return True
                    if pair not in seen:
                        seen.add(pair)
                        todo.append(pair)
        return False

    for c in components(a.initial, adj.get):
        p = next(iter(c))
        cyclic = len(c) > 1 or p in adj[p]
        accepting = cyclic and any(map(a.final, c))
        if accepting or any(adj[q] & live for q in c):
            live.update(c)
            if cyclic:
                infinite |= branches(c, live)
                continuum |= accepting and branches(c, c)
    return {'E': bool(live), 'Inf': infinite, 'Unc': continuum}


def chain(a, prefix):
    """One shot construction. Indices and levels are zero-based."""
    n = a.n - len(prefix)
    blocks = [k for k,q in enumerate(prefix) if q != 'E']
    if not blocks:
        def project(p, w):
            return {v for z in alphabet(len(prefix)) for v in a.step(p, w+z)}
        return NBA(n, a.initial, a.final, project)
    r = prefix.count('Inf')
    tau = [prefix[:i+1].count('Inf') for i in range(len(prefix))]
    # Adjacent levels j and j+1 must agree exactly on this initial segment.
    widths = [sum(t <= j for t in tau) for j in range(r)]
    def starts(p):
        for rest in product(a.states, repeat=r):
            yield ('P2_start', (p,) + rest, 0, False)

    @lru_cache(None)
    def moves(p, w):
        return [(z, v) for z in alphabet(len(prefix)) for v in a.step(p, w+z)]

    @lru_cache(None)
    def block(idx, vec, w):
        """Enumerate joint letters, merging choices with identical observable
        successors. A fork reuses the lower levels of the first branch.
        """
        k = blocks[idx]
        bridge = prefix[k] == 'Inf'
        level = tau[k] - int(bridge)
        result = set()
        letters, dest = [], []

        def extend(j):
            if j == r+1:
                base = letters[level]
                if bridge:
                    for d, v in moves(vec[-1], w):
                        if d[:k] == base[:k]:
                            result.add((tuple(dest), v, base[k] != d[k]))
                else:
                    fork(level, base)
                return
            for z, v in moves(vec[j], w):
                if j and z[:widths[j-1]] != letters[-1][:widths[j-1]]:
                    continue
                letters.append(z)
                dest.append(v)
                extend(j+1)
                dest.pop()
                letters.pop()

        def fork(j, base):
            if j == r+1:
                result.add((tuple(dest[:r+1]), tuple(dest[r+1:]), base[k] != letters[r+1][k]))
                return
            for z, v in moves(vec[r+1+j-level], w):
                if j == level:
                    if z[:k] != base[:k]:
                        continue
                elif z[:widths[j-1]] != letters[-1][:widths[j-1]]:
                    continue
                letters.append(z)
                dest.append(v)
                fork(j+1, base)
                dest.pop()
                letters.pop()
        extend(0)
        return result

    def step(state, w):
        if state[0] == 'P1':
            for v in {v for _,v in moves(state[1], w)}:
                yield ('P1', v)
                yield from starts(v)
            return
        tag, p, idx = state[:3]
        k = blocks[idx]
        bridge = prefix[k] == 'Inf'
        level = tau[k] - int(bridge)
        if tag == 'P2_start':
            vec = p + ((p[level],) if bridge else p[level:])
            f = g = diff = False
        elif bridge:
            x, y, f, diff = state[3:]
            vec = x + (y,)
        else:
            lo, hi, hi2, f, g, diff = state[3:]
            vec = lo + hi + hi2
        for x, y, delta in block(idx, vec, w):
            ff, dd = f or a.final(x[-1]), diff or delta
            if bridge:
                close = y == p[level+1]
                work = ('Inf_work', p, idx, x, y, ff, dd)
            else:
                gg = g or a.final(y[-1])
                close = y == p[level:] and gg
                work = ('Unc_work', p, idx, x[:level], x[level:], y, ff, gg, dd)
            if close and ff and dd and x == p:
                nxt = (idx+1) % len(blocks)
                yield ('P2_start', p, nxt, nxt == 0)
            yield work

    initial = [('P1', p) for p in a.initial] + [s for p in a.initial for s in starts(p)]
    return NBA(n, initial, lambda s: s[0] == 'P2_start' and s[3], step)


PAIR = tuple(product(OPS, repeat=2))
TRIPLE = tuple(tuple(s.split()) for s in (
    'Inf Inf Inf', 'Unc Unc Unc', 'Unc Inf Unc', 'Unc E Inf',
    'Inf E Unc', 'Inf Unc Inf', 'E Inf Unc', 'E Unc Inf'))
LASSOS = (('', '0'), ('', '1'), ('', '01'), ('0', '1'), ('1', '001'), ('0','01'))


def outer(b,op):
    # Search small subgraphs for a positive witness first. A negative
    # answer always requires exhaustive unrestricted emptiness.
    if op != 'E' and len(b.states)>4:
        # On a trimmed one-letter alphabet every live state accepts
        # the same singleton. Quotienting avoids exploring millions of
        # ambiguous runs on the only possible word.
        labels = [w for w in alphabet(1) if any(b.step(p,w) for p in b.states)]
        if len(labels)==1:
            singleton = machine(1,1,(0,),{0},{(0,labels[0]):(0,)})
            return nba_accepts_up(OPS[op](singleton), (), ((),))
        # First choose successors closest to acceptance. In a trimmed
        # graph every state has finite distance to an accepting state.
        dist = {p:0 for p in b.states if b.final(p)}
        while len(dist)<len(b.states):
            layer = {p:1+min(dist[q] for w in alphabet(1)
                             for q in b.step(p,w) if q in dist)
                     for p in b.states if p not in dist and
                     any(q in dist for w in alphabet(1) for q in b.step(p,w))}
            if not layer:
                break
            dist.update(layer)
        for seed in range(-1,4):
            def choose(p,w):
                qs = b.step(p,w)
                if qs and seed==-1:
                    return (min(qs,key=dist.get),)
                return (qs[(p*13 + seed + w[0]) % len(qs)],) if qs else ()
            sub = NBA(1,b.initial[:1],b.final,choose)
            if nba_accepts_up(OPS[op](sub), (), ((),)):
                return True
    return nba_accepts_up(OPS[op](b), (), ((),))


def answers(a, prefix, x, y, memo):
    """Memoize common suffixes of prefixes on the same automaton/lasso."""
    def inner(suffix):
        if suffix not in memo:
            b = (OPS[suffix[0]](inner(suffix[1:])) if suffix else fixed(a,x,y))
            memo[suffix] = trim(b)
        return memo[suffix]
    tail = prefix[1:]
    b = inner(tail)
    key = ('card', tail)
    if key not in memo:
        memo[key] = cardinalities(b)
    op = prefix[0]
    expected = memo[key][op]
    iterative = outer(b,op)
    got = nba_accepts_up(chain(a, prefix), x, y)
    return got, expected, iterative


def check(a, prefixes, counts, name, known=None):
    for pre, period in (LASSOS if a.n > len(prefixes[0]) else (('', ''),)):
        x = tuple((int(i),) for i in pre)
        y = tuple((int(i),) for i in period) or ((),)
        memo = {}
        for prefix in prefixes:
            got, expected, iterative = answers(a, prefix, x, y, memo)
            truth = expected if known is None else known(prefix, pre, period)
            if not got == iterative == expected == truth:
                if len({got,expected,iterative})>1:
                    a = shrink(a, lambda b: len(set(answers(b,prefix,x,y,{})))>1)
                    got, expected, iterative = answers(a,prefix,x,y,{})
                    truth = expected
                raise AssertionError(f'{name} {prefix=} u={pre}({period})^omega '
                                     f'chain={got} SCC={expected} iterative={iterative} known={truth}\n'
                                     f'NBA(n,size,I,F,edges)={a.description}')
            counts[prefix, got] += 1


def shrink(a, fails):
    """Deletion-minimal edge witness, keeping the initial/final sets fixed."""
    n, size, initial, final, rows = a.description
    table = {(p,w): set(qs) for p,w,qs in rows}
    changed = True
    while changed:
        changed = False
        for key, qs in table.items():
            for q in sorted(qs):
                qs.remove(q)
                if fails(machine(n,size,initial,final,table)):
                    changed = True
                else:
                    qs.add(q)
    return machine(n,size,initial,final,table)


def handcrafted(counts):
    total = 0
    def test(name,n,size,final,rule,known):
        nonlocal total
        table = {(p,w): rule(p,*w) for p in range(size) for w in alphabet(n)}
        a = machine(n,size,(0,),final,table)
        check(a,tuple(known),counts,name,
              lambda q,x,y: known[q](x,y) if callable(known[q]) else known[q])
        total += 1
        return a

    def single(inf,unc=False,exists=True):
        return {('Inf',):inf, ('Unc',):unc, ('E',):exists}
    def once(p,b):
        return (p+b,) if p+b <= 1 else ()
    ones = lambda x,y: '1' in y
    test('rejecting spine',1,2,{1},once,single(True))
    test('unreachable accepting state',1,2,{1},lambda p,b:(p,),single(False,False,False))
    test('constants',1,3,{1,2},lambda p,b: (1+b,) if not p or p==1+b else (),single(False))
    split = test('minimal delayed divergence',1,2,{1},
                 lambda p,b: () if p!=b else (0,) if p else (0,1),single(True,True))
    # Each state has just one enabled label, yet arbitrary concatenations
    # of 0 and 01 containing infinitely many 1s are accepted.
    strict = elim_inf_single(split,first_bit_only=True)
    if nba_accepts_up(strict,(),((),)):
        raise AssertionError(f'unexpected strict first-bit bridge {split.description}')
    print('  reference regression: strict first-bit Inf=False, SCC=True, '
          'whole-bridge Inf=True on 0 -0-> {0,1}, 1 -1-> 0, I={0}, F={1}')
    test('split before differing bit',1,3,{2},
         lambda p,b: ((1,2) if p==0 else (0,)) if b and p!=2 else
         ((1,) if not b and p==2 else ()), single(True,True))
    test('all',1,1,{0},lambda p,b:(0,),single(True,True))
    test('ambiguous singleton',1,2,{1},lambda p,b: () if b else (0,1),single(False))
    test('Hamming distance one',2,2,{1},lambda p,u,v:once(p,u^v),single(True))
    test('complement or equal',2,3,{1,2},
         lambda p,u,v:(1+(u^v),) if not p or p==1+(u^v) else (),single(False))
    test('flip one set bit',2,2,{1},lambda p,u,v:once(p,u-v) if v<=u else (),
         single(ones,False,lambda x,y:'1' in x+y))
    test('pointwise',2,1,{0},lambda p,u,v:(0,) if v<=u else (),single(ones,ones))
    test('time slicing',2,1,{0},lambda p,x,y:(0,) if y<=x else (),dict.fromkeys(PAIR,True))
    test('after marker',2,2,{1},lambda p,x,y:once(p,x) if p or not y else (),
         {q:q[0]!='Unc' for q in PAIR})
    test('shared existential',3,2,{1},lambda p,x,y,z:once(p,z) if x==y else (),
         {q:q[1]=='E' and q[2]!='Unc' for q in TRIPLE})
    test('last coordinate fixed by first',3,1,{0},lambda p,x,y,z:(0,) if x==z else (),
         dict.fromkeys(TRIPLE,False))
    test('independent forks',3,1,{0},lambda p,x,y,z:(0,) if z<=y<=x else (),
         dict.fromkeys(TRIPLE,True))
    # The spine requires y=0 forever. Every accepting target requires
    # y=1 eventually. Relaxing cross-level sharing would allow infinitely
    # many positions for the switch at a *fixed* y.
    test('shared across levels',2,2,{1},lambda p,y,z:
         (p+z,) if p+z<=1 and y==p else (),
         {q:q[0]!='Unc' and q[1]=='E' for q in PAIR})
    test('outer coordinate fixes switch',3,2,{1},lambda p,x,y,z:
         (p+z,) if p+z<=1 and y==p else (),dict.fromkeys(TRIPLE,False))
    test('fork with fixed outer variable',3,1,{0},lambda p,x,y,z:
         (0,) if y==z else (),dict.fromkeys(TRIPLE,False))
    # 0(01)^omega has a transient first 0, then recurrent boundaries
    # after every 0 (even positions from 2 onwards).
    test('transient',3,3,{2},lambda p,u,x,y:
         ((1,) if p==0 and u==0 else (2,) if p==1 and u==0 else
          (1,) if p==2 and u==1 else ()),dict.fromkeys(PAIR,lambda x,y:(x,y)==('0','01')))
    return total


def run():
    counts = Counter()
    total = handcrafted(counts)
    print('  omega known automata',total,flush=True)
    for length,amount,prefixes in ((2,100,PAIR),(3,48,TRIPLE)):
        rng = Random(7141+length)
        stats = Counter()
        for i in range(amount):
            m = 0 if length==3 and i>=40 else i%2
            size = 2 + (length==2 and i%4>=2)
            n = length+m
            table = {}
            if length==2:
                for p in range(size):
                    for w in alphabet(n):
                        if rng.random() < (.22,.32,.44)[(i//2)%3]:
                            table[p,w] = tuple({rng.randrange(size) for _ in range(1+(rng.random()<.18))})
                final = rng.randrange(size)
            elif i>=40:
                # Random marker languages separate countable from continuum.
                # The marked coordinate changes phase exactly once. Other
                # bits have a random pointwise constraint on either side.
                coord = m+2
                marker = rng.randrange(2)
                for p,w in product(range(2),alphabet(n)):
                    hit = int(w[coord]==marker)
                    if p+hit<=1 and rng.random()<.83:
                        table[p,w]=(p+hit,)
                final = 1
            elif i%4 in (0,1):
                # Arbitrary alphabet after a transient; random, independent
                # constraints at 0 and 1 positions of a free parameter.
                table = {(0,w):(1,) for w in alphabet(n) if rng.random()<.7}
                table.update({(1,w):(1,) for w in alphabet(n) if rng.random()<.68})
                final = 1
            else:
                table = {(p,u+w):(rng.randrange(2),) for p in range(2)
                         for u in alphabet(m) for w in rng.sample(alphabet(3),1 + (p==1))}
                if not m:
                    # Project the sampled graph to one letter per state.
                    # Split on identical labels to force delayed divergence.
                    first,second = (next(w for p,w in table if p==v) for v in (0,1))
                    table = {(0,first):(0,1), (1,second):(0,)}
                final = rng.randrange(2)
            initial = (0,1) if i%11==0 and (length==2 or i<40) else (0,)
            a = machine(n,size,initial,{final},table)
            check(a,prefixes,stats,f'random length={length} #{i}')
        counts.update(stats)
        total += amount
        print(f'  {amount} random NBAs, prefix True/False',flush=True)
        for q in prefixes:
            if not stats[q,True] or not stats[q,False]:
                raise AssertionError(f'one-sided random coverage {q}')
            print('   ', ' '.join(q), stats[q,True], stats[q,False])
    return total, Counter({b:sum(v for (_,t),v in counts.items() if t==b) for b in (True,False)})


if __name__ == '__main__':
    print(run())
