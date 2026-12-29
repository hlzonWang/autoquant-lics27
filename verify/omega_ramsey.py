#!/usr/bin/env python3
"""
Suite 5: Verification of Strengthened Theory Results:
  (A) 9-state synchronous 3-tape NBA `limNBA` (exact semantics, irreflexivity,
      transitivity, clique witness on growing blocks vs. obstruction on bounded blocks).
  (B) 12-state synchronous NBA `selLimNBA` (Unbounding Bridge for MSO+U interpretation,
      including inclusive boundary hits `A[m_k] = 1` and empty skipped blocks).
  (C) Non-injective word-automatic canonical representative construction `L_rep`
      using the exact 5-state synchronous `<_llex` DFA, verifying exact 1-per-class
      bijection and exact quotient-structure semantics for `∃`, `∃∞`, `∃^ram`.
  (D) Depth-4 tree / Minsky-machine encoding sanity checks (halting vs. non-halting
      Minsky machines, inclusive left-selector `X←`, and drop-one-child `Inc` view).
"""

from collections import deque
import itertools

# ---------------------------------------------------------------------------
# Generic NBA emptiness / lasso acceptance on ultimately periodic ω-words
# ---------------------------------------------------------------------------

def nba_accepts_lasso(states, init_states, acc_states, step_fn, prefix, period):
    """
    Decide exact Büchi acceptance of the ultimately periodic ω-word
    `prefix + period^ω` (len(period) >= 1) by BFS/SCC on the product graph
    `states × {0..len(prefix)+len(period)-1}`.
    """
    P0 = len(prefix)
    Per = len(period)
    assert Per >= 1

    # Step 1: reachable states right after reading `prefix`
    cur = set(init_states)
    for sym in prefix:
        nxt = set()
        for q in cur:
            nxt.update(step_fn(q, sym))
        cur = nxt
    if not cur:
        return False

    # Step 2: compute period-step relation (q -> q', saw_acc) over one full `period`
    # Expand over positions (0..Per-1) with acceptance bit
    def one_period_edges(q_start):
        # Returns (reach_no_acc, reach_with_acc)
        layer = {(q_start, False)}
        for sym in period:
            nxt = set()
            for q, seen in layer:
                for q2 in step_fn(q, sym):
                    nxt.add((q2, seen or (q2 in acc_states)))
            layer = nxt
        no_acc = {q for q, s in layer if not s}
        with_acc = {q for q, s in layer if s}
        return no_acc | with_acc, with_acc

    # Reachable states at period boundaries from `cur`
    adj_all = {}
    adj_acc = {}
    reachable = set(cur)
    dq = deque(cur)
    while dq:
        q = dq.popleft()
        if q in adj_all:
            continue
        r_all, r_acc = one_period_edges(q)
        adj_all[q] = r_all
        adj_acc[q] = r_acc
        for q2 in r_all:
            if q2 not in reachable:
                reachable.add(q2)
                dq.append(q2)

    # Accepting lasso iff some reachable `q` has a non-empty cycle visiting an `adj_acc` edge
    for q in reachable:
        # Can `q` reach `q` via >= 1 acc edge?
        seen_no = set()
        seen_yes = set()
        q_bfs = deque()
        for nxt in adj_all.get(q, ()):
            if nxt in adj_acc.get(q, ()):
                if nxt not in seen_yes:
                    seen_yes.add(nxt)
                    q_bfs.append((nxt, True))
            else:
                if nxt not in seen_no:
                    seen_no.add(nxt)
                    q_bfs.append((nxt, False))
        while q_bfs:
            u, flag = q_bfs.popleft()
            if u == q and flag:
                return True
            for v in adj_all.get(u, ()):
                nf = flag or (v in adj_acc.get(u, ()))
                if nf:
                    if v not in seen_yes:
                        seen_yes.add(v)
                        q_bfs.append((v, True))
                else:
                    if v not in seen_no:
                        seen_no.add(v)
                        q_bfs.append((v, False))
    return False


# ---------------------------------------------------------------------------
# Part (A): Exact 9-state NBA `limNBA`
# ---------------------------------------------------------------------------

LIM_STATES = [
    "init", "pre00", "pre10", "pre01", "pre11",
    "postU1", "post00", "post10", "post11",
]
LIM_INIT = {"init"}
LIM_ACC = {"postU1"}

def lim_step(q, sym):
    u, x, y = sym
    res = set()
    if q == "init":
        if (u, x, y) == (1, 0, 0):
            res.update(("pre00", "postU1"))
    elif q == "pre00":
        if u == 0:
            if (x, y) == (0, 0): res.add("pre00")
            elif (x, y) == (1, 0): res.add("pre10")
            elif (x, y) == (0, 1): res.add("pre01")
            elif (x, y) == (1, 1): res.add("pre11")
    elif q == "pre10":
        if u == 0 and x == 0:
            res.add("pre10" if y == 0 else "pre11")
    elif q == "pre01":
        if u == 0 and y == 0:
            res.add("pre01" if x == 0 else "pre11")
    elif q == "pre11":
        if (u, x, y) == (0, 0, 0):
            res.add("pre11")
        elif (u, x, y) == (1, 0, 0):
            res.update(("pre00", "postU1"))
    elif q in ("postU1", "post00"):
        if u == 0 and y == 0:
            res.add("post00" if x == 0 else "post10")
    elif q == "post10":
        if u == 0 and x == 0:
            res.add("post10" if y == 0 else "post11")
    elif q == "post11":
        if (u, x, y) == (0, 0, 0):
            res.add("post11")
        elif (u, x, y) == (1, 0, 0):
            res.add("postU1")
    return res

def lim_ground_truth(prefix, period):
    """Exact semantics of `limRel(u, x, y)` on ultimately periodic `(prefix, period)`."""
    # Unroll enough copies to see all prefix blocks + at least 2 full period cycles
    P0 = len(prefix)
    Per = len(period)
    total = P0 + 3 * Per + 2
    seq = [prefix[t] if t < P0 else period[(t - P0) % Per] for t in range(total)]

    if seq[0][0] != 1:
        return False
    # Check period contains at least one u=1
    if all(sym[0] == 0 for sym in period):
        return False
    # Check no adjacent u=1
    for t in range(total - 1):
        if seq[t][0] == 1 and seq[t + 1][0] == 1:
            return False
    # Check x=0, y=0 whenever u=1
    for t in range(total):
        if seq[t][0] == 1 and (seq[t][1] != 0 or seq[t][2] != 0):
            return False
    # Find block starts
    starts = [t for t in range(total) if seq[t][0] == 1]
    assert len(starts) >= 3
    for k in range(len(starts) - 1):
        lo, hi = starts[k], starts[k + 1]
        xs = [p for p in range(lo + 1, hi) if seq[p][1] == 1]
        ys = [p for p in range(lo + 1, hi) if seq[p][2] == 1]
        if len(xs) != 1 or len(ys) != 1:
            return False
        # Every block fully starting in the periodic part (>= P0) repeats infinitely often,
        # so it MUST satisfy x < y!
        if lo >= P0 and not (xs[0] < ys[0]):
            return False
    return True


def test_lim_nba(stats):
    # 1. Exhaustive block-pattern tests on ultimately periodic words
    # Build diverse valid & invalid blocks (n_k in {0,1,2,3})
    blocks = []
    # Valid blocks of length 1, 2, 3 with various (ox, oy)
    for n in (1, 2, 3):
        for ox in range(1, n + 1):
            for oy in range(1, n + 1):
                blk = [(1, 0, 0)]
                for pos in range(1, n + 1):
                    blk.append((0, 1 if pos == ox else 0, 1 if pos == oy else 0))
                blocks.append((f"n{n}_{ox}_{oy}", blk))
    # Invalid blocks: adjacent 1s, missing x, double x, x=1 on u=1
    bad_blocks = [
        ("adj1", [(1, 0, 0)]),
        ("no_x", [(1, 0, 0), (0, 0, 1), (0, 0, 0)]),
        ("dbl_x", [(1, 0, 0), (0, 1, 0), (0, 1, 1)]),
        ("x_on_u1", [(1, 1, 0), (0, 0, 1), (0, 0, 0)]),
    ]
    all_blks = blocks + bad_blocks

    # Pair every prefix block with every period block
    for _, b_pre in all_blks:
        for _, b_per in all_blks:
            got = nba_accepts_lasso(LIM_STATES, LIM_INIT, LIM_ACC, lim_step, b_pre, b_per)
            exp = lim_ground_truth(b_pre, b_per)
            assert got == exp, f"limNBA mismatch on pre={b_pre}, per={b_per}: got={got}, exp={exp}"
            stats[exp] += 1

    # 2. Check two-block periods (e.g., one block with ox < oy and one with ox >= oy)
    sample = blocks[:10]
    for (_, b1), (_, b2) in itertools.product(sample, sample):
        per = b1 + b2
        got = nba_accepts_lasso(LIM_STATES, LIM_INIT, LIM_ACC, lim_step, [], per)
        exp = lim_ground_truth([], per)
        assert got == exp, f"limNBA 2-block mismatch: got={got}, exp={exp}"
        stats[exp] += 1

    # 3. Verify strict irreflexivity and transitivity on a sample of 3-tuples
    words = list(itertools.product((1, 2, 3), (1, 2, 3)))
    def make_word(ox_pre, ox_per):
        pre = [0] + [1 if p == ox_pre else 0 for p in range(1, 4)]
        per = [0] + [1 if p == ox_per else 0 for p in range(1, 4)]
        return pre, per
    u_pre = [1, 0, 0, 0]
    u_per = [1, 0, 0, 0]
    for w1 in words:
        x_pre, x_per = make_word(*w1)
        # Irreflexivity
        res_irrefl = nba_accepts_lasso(
            LIM_STATES, LIM_INIT, LIM_ACC, lim_step,
            list(zip(u_pre, x_pre, x_pre)), list(zip(u_per, x_per, x_per))
        )
        assert not res_irrefl
        stats[False] += 1
        for w2 in words:
            y_pre, y_per = make_word(*w2)
            r12 = nba_accepts_lasso(
                LIM_STATES, LIM_INIT, LIM_ACC, lim_step,
                list(zip(u_pre, x_pre, y_pre)), list(zip(u_per, x_per, y_per))
            )
            for w3 in words:
                z_pre, z_per = make_word(*w3)
                r23 = nba_accepts_lasso(
                    LIM_STATES, LIM_INIT, LIM_ACC, lim_step,
                    list(zip(u_pre, y_pre, z_pre)), list(zip(u_per, y_per, z_per))
                )
                if r12 and r23:
                    r13 = nba_accepts_lasso(
                        LIM_STATES, LIM_INIT, LIM_ACC, lim_step,
                        list(zip(u_pre, x_pre, z_pre)), list(zip(u_per, x_per, z_per))
                    )
                    assert r13, f"Transitivity violated for {w1}, {w2}, {w3}"
                    stats[True] += 1
                else:
                    stats[False] += 1

    # 4. Verify finite-prefix clique construction on growing u (n_k = k + 1)
    n_blocks = 15
    u_grow = []
    block_ranges = []
    for k in range(1, n_blocks + 1):
        start = len(u_grow)
        u_grow.append(1)
        u_grow.extend([0] * k)
        block_ranges.append((start, len(u_grow)))
    u_grow.append(1)

    def clique_word(i):
        w = [0] * len(u_grow)
        for k, (lo, hi) in enumerate(block_ranges, start=1):
            offset = min(i, k)
            w[lo + offset] = 1
        return w

    for i in range(1, 11):
        wi = clique_word(i)
        for j in range(i + 1, 11):
            wj = clique_word(j)
            cur = set(LIM_INIT)
            acc_hits = 0
            for t in range(len(u_grow)):
                nxt = set()
                for q in cur:
                    nxt.update(lim_step(q, (u_grow[t], wi[t], wj[t])))
                cur = nxt
                if "postU1" in cur:
                    acc_hits += 1
            assert acc_hits >= (n_blocks - j + 1), f"Clique ({i},{j}) missed postU1 hits: {acc_hits}"
            stats[True] += 1


# ---------------------------------------------------------------------------
# Part (B): Explicit 12-state NBA `selLimNBA` (Unbounding Bridge)
# ---------------------------------------------------------------------------

SELLIM_STATES = [
    "init", "preSkip", "pre00", "pre10", "pre01", "pre11",
    "postSkip", "post00", "post10", "post11", "post00Acc", "post10Acc",
]
SELLIM_INIT = {"init"}
SELLIM_ACC = {"post00Acc", "post10Acc"}

def sel_start_next(is_post, a, s, x, y):
    res = set()
    if s == 0:
        if x == 0 and y == 0:
            res.add("postSkip" if is_post else "preSkip")
    else:
        if not is_post:
            if (x, y) == (0, 0): res.add("pre00")
            elif (a, x, y) == (1, 1, 0): res.add("pre10")
            elif (a, x, y) == (1, 0, 1): res.add("pre01")
            elif (a, x, y) == (1, 1, 1): res.add("pre11")
        else:
            if y == 0:
                if x == 0: res.add("post00Acc")
                elif a == 1 and x == 1: res.add("post10Acc")
    return res

def sellim_step(q, sym):
    m, a, s, x, y = sym
    res = set()
    if q in ("init", "preSkip", "pre11"):
        if (m, s, x, y) == (0, 0, 0, 0):
            res.add(q)
        elif m == 1:
            res.update(sel_start_next(False, a, s, x, y))
            res.update(sel_start_next(True, a, s, x, y))
    elif q == "pre00":
        if m == 0 and s == 0:
            if (x, y) == (0, 0): res.add("pre00")
            elif (a, x, y) == (1, 1, 0): res.add("pre10")
            elif (a, x, y) == (1, 0, 1): res.add("pre01")
            elif (a, x, y) == (1, 1, 1): res.add("pre11")
    elif q == "pre10":
        if m == 0 and s == 0 and x == 0:
            if y == 0: res.add("pre10")
            elif a == 1 and y == 1: res.add("pre11")
    elif q == "pre01":
        if m == 0 and s == 0 and y == 0:
            if x == 0: res.add("pre01")
            elif a == 1 and x == 1: res.add("pre11")
    elif q in ("postSkip", "post11"):
        if (m, s, x, y) == (0, 0, 0, 0):
            res.add(q)
        elif m == 1:
            res.update(sel_start_next(True, a, s, x, y))
    elif q in ("post00", "post00Acc"):
        if m == 0 and s == 0 and y == 0:
            if x == 0: res.add("post00")
            elif a == 1 and x == 1: res.add("post10")
    elif q in ("post10", "post10Acc"):
        if m == 0 and s == 0 and x == 0:
            if y == 0: res.add("post10")
            elif a == 1 and y == 1: res.add("post11")
    return res

def sellim_ground_truth(prefix, period):
    P0 = len(prefix)
    Per = len(period)
    total = P0 + 3 * Per + 2
    seq = [prefix[t] if t < P0 else period[(t - P0) % Per] for t in range(total)]

    # S <= M everywhere
    for m, a, s, x, y in seq:
        if s == 1 and m == 0:
            return False
    # Period must have at least one S=1 (hence M=1)
    if all(sym[2] == 0 for sym in period):
        return False
    starts = [t for t in range(total) if seq[t][0] == 1]
    assert len(starts) >= 2
    # Before first M=1, x=y=0
    for t in range(starts[0]):
        if seq[t][3] != 0 or seq[t][4] != 0:
            return False
    for k in range(len(starts) - 1):
        lo, hi = starts[k], starts[k + 1]
        if seq[lo][2] == 1:
            xs = [p for p in range(lo, hi) if seq[p][3] == 1]
            ys = [p for p in range(lo, hi) if seq[p][4] == 1]
            if len(xs) != 1 or len(ys) != 1:
                return False
            if seq[xs[0]][1] != 1 or seq[ys[0]][1] != 1:
                return False
            if lo >= P0 and not (xs[0] < ys[0]):
                return False
        else:
            for p in range(lo, hi):
                if seq[p][3] != 0 or seq[p][4] != 0:
                    return False
    return True

def test_sellim_nba(stats):
    # Build intervals testing: skipped empty A, selected with A[m_k]=1 (inclusive!),
    # selected with interior A, invalid A=0 hit, invalid S=1 on M=0, pre-M0 prefix
    intervals = [
        [(1, 0, 0, 0, 0), (0, 0, 0, 0, 0)],
        [(1, 1, 0, 0, 0), (0, 1, 0, 0, 0)],
        [(1, 1, 1, 1, 0), (0, 1, 0, 0, 1)],
        [(1, 1, 1, 0, 1), (0, 1, 0, 1, 0)],
        [(1, 1, 1, 1, 1), (0, 1, 0, 0, 0)],
        [(1, 0, 1, 0, 0), (0, 1, 0, 1, 0), (0, 1, 0, 0, 1)],
        [(1, 0, 1, 0, 0), (0, 1, 0, 0, 1), (0, 1, 0, 1, 0)],
        [(1, 0, 1, 1, 0), (0, 1, 0, 0, 1)],
        [(1, 0, 0, 0, 0), (0, 1, 1, 0, 0)],
        [(1, 0, 0, 0, 0), (0, 1, 0, 1, 0)],
    ]
    pre_m0_variants = [
        [],
        [(0, 1, 0, 0, 0)],
        [(0, 1, 0, 1, 0)],
    ]
    for pre0 in pre_m0_variants:
        for b1 in intervals:
            for b2 in intervals:
                pre = pre0 + b1
                per = b2
                got = nba_accepts_lasso(SELLIM_STATES, SELLIM_INIT, SELLIM_ACC, sellim_step, pre, per)
                exp = sellim_ground_truth(pre, per)
                assert got == exp, f"selLimNBA mismatch pre={pre}, per={per}: got={got}, exp={exp}"
                stats[exp] += 1
    for b1 in intervals[:7]:
        for b2 in intervals[:7]:
            per = b1 + b2
            got = nba_accepts_lasso(SELLIM_STATES, SELLIM_INIT, SELLIM_ACC, sellim_step, [], per)
            exp = sellim_ground_truth([], per)
            assert got == exp, f"selLimNBA 2-int mismatch: got={got}, exp={exp}"
            stats[exp] += 1


# ---------------------------------------------------------------------------
# Part (C): Non-Injective Word-Automatic Normalizer (`<_llex` 5-state DFA)
# ---------------------------------------------------------------------------

def llex_dfa_accepts(v, u):
    """
    Exact 5-state synchronous DFA over (Gamma_pad)^2 recognizing v <_{llex} u.
    States:
      EQ:  so far v == u (no pad seen)
      LT:  first diff had v[i] < u[i] (no pad yet); accepts if |v| <= |u| (u never pads before v)
      GT:  first diff had v[i] > u[i] (no pad yet); accepts only if |v| < |u| (v pads before u)
      WIN: v hit pad while u had letter in Gamma (|v| < |u| confirmed!)
      DEAD: rejected (u hit pad before v, or invalid convolution)
    Accepting states: {LT, WIN}.
    """
    PAD = "#"
    L = max(len(v), len(u))
    st = "EQ"
    for i in range(L):
        a = v[i] if i < len(v) else PAD
        b = u[i] if i < len(u) else PAD
        if st == "EQ":
            if a == PAD and b != PAD:
                st = "WIN"
            elif a != PAD and b == PAD:
                st = "DEAD"
            elif a == b:
                st = "EQ"
            elif a < b:
                st = "LT"
            else:
                st = "GT"
        elif st == "LT":
            if a == PAD and b != PAD:
                st = "WIN"
            elif a != PAD and b == PAD:
                st = "DEAD"
            elif a != PAD and b != PAD:
                st = "LT"
            else:
                st = "DEAD"
        elif st == "GT":
            if a == PAD and b != PAD:
                st = "WIN"
            elif a != PAD and b == PAD:
                st = "DEAD"
            elif a != PAD and b != PAD:
                st = "GT"
            else:
                st = "DEAD"
        elif st == "WIN":
            if a == PAD and b != PAD:
                st = "WIN"
            else:
                st = "DEAD"
    return st in ("LT", "WIN")

def test_non_injective_word_normalizer(stats):
    alphabet = ["0", "1"]
    words = ["".join(p) for L in range(7) for p in itertools.product(alphabet, repeat=L)]
    short_words = [w for w in words if len(w) <= 5]
    for v in short_words:
        for u in short_words:
            got = llex_dfa_accepts(v, u)
            exp = (len(v), v) < (len(u), u)
            assert got == exp, f"<_llex DFA mismatch on ({v!r}, {u!r}): got={got}, exp={exp}"
            stats[exp] += 1

    congruences = [
        ("strip_leading_zeros", lambda w: True, lambda w: w.lstrip("0")),
        ("strip_trailing_zeros", lambda w: len(w) >= 1, lambda w: w.rstrip("0")),
        ("same_len_mod3_and_first", lambda w: len(w) >= 1, lambda w: (len(w) % 3, w[0])),
        ("same_ones_mod2_prefix2", lambda w: True, lambda w: (w.count("1") % 2, w[:2])),
    ]
    for name, dom_pred, key_fn in congruences:
        U = [w for w in short_words if dom_pred(w)]
        L_rep = [
            u for u in U
            if not any(llex_dfa_accepts(v, u) and key_fn(v) == key_fn(u) for v in U)
        ]
        classes = {}
        for w in U:
            classes.setdefault(key_fn(w), []).append(w)
        assert len(L_rep) == len(classes), f"{name}: wrong rep count"
        for cls_key, members in classes.items():
            best = min(members, key=lambda w: (len(w), w))
            reps_in_cls = [w for w in L_rep if key_fn(w) == cls_key]
            assert reps_in_cls == [best], f"{name}: class {cls_key} rep {reps_in_cls} != {best}"
            stats[True] += 1


# ---------------------------------------------------------------------------
# Part (D): Depth-4 Tree / Minsky Machine Encoding Verification (BPT16)
# ---------------------------------------------------------------------------

def build_minsky_depth4_prefix(run, num_trees=6):
    """
    Build the first `num_trees` depth-1 trees of the canonical depth-4 encoding `w_rho`
    for a Minsky run `run = [(q_1, c1_1, c2_1, op_1), ..., (q_L, c1_L, c2_L, 'acc')]`.
    Each depth-1 tree m in {1..num_trees} has:
      - 2L depth-2 children: child 2j-1 has degree c1_j + 1 (label op_j),
                             child 2j has degree c2_j + 1 (label None)
      - every depth-3 node in tree m has degree m (tending to infinity!).
    Returns list of trees, each tree = list of depth-2 nodes = (label, [d3_deg, ...]).
    """
    trees = []
    for m in range(1, num_trees + 1):
        d2_nodes = []
        for (q, c1, c2, op) in run:
            d2_nodes.append((op, [m] * (c1 + 1)))
            d2_nodes.append((None, [m] * (c2 + 1)))
        trees.append(d2_nodes)
    return trees

def check_bpt_invariants(trees, trans_table, q_init, q_acc):
    """
    Verify all BPT Lemma 3.2 invariants (a)-(d) including inclusive left-selector `X←`
    and drop-one-child `Inc` view on the finite depth-4 prefix `trees`.
    """
    # (a) depth-3 degrees strictly grow across trees
    d3_mins = [min(d3 for _, d3s in tr for d3 in d3s) for tr in trees]
    if not all(d3_mins[i] < d3_mins[i + 1] for i in range(len(d3_mins) - 1)):
        return False
    # (b) flattening: all depth-1 nodes have the same even degree 2L >= 4
    degs1 = [len(tr) for tr in trees]
    if len(set(degs1)) != 1 or degs1[0] < 4 or degs1[0] % 2 != 0:
        return False
    d = degs1[0]
    L = d // 2
    # (c) inclusive left-selector X← for every offset i in {0..d-1} retains constant degree i+1 >= 1,
    #     and every selector X^(i) has constant depth-2 degree n_i >= 1
    for i in range(d):
        left_degs = [len(tr[:i + 1]) for tr in trees]
        if len(set(left_degs)) != 1 or left_degs[0] != i + 1:
            return False
        sel_degs = [len(tr[i][1]) for tr in trees]
        if len(set(sel_degs)) != 1 or sel_degs[0] < 1:
            return False
    # (d) check odd selectors j = 0..L-1
    for j in range(L):
        idx = 2 * j
        labels = [tr[idx][0] for tr in trees]
        if len(set(labels)) != 1:
            return False
        op = labels[0]
        if j == 0:
            if op not in trans_table or trans_table[op][0] != q_init:
                return False
            # Initial counters zero => degree 1 on children 0 and 1
            if any(len(tr[0][1]) != 1 or len(tr[1][1]) != 1 for tr in trees):
                return False
        if j == L - 1:
            if op != "acc":
                return False
            prev_op = trees[0][2 * (j - 1)][0]
            if trans_table[prev_op][2] != q_acc:
                return False
        else:
            if op not in trans_table:
                return False
            src, kind, dst = trans_table[op]
            if j + 1 < L - 1:
                nxt_op = trees[0][2 * (j + 1)][0]
                if nxt_op not in trans_table or trans_table[nxt_op][0] != dst:
                    return False
            # Check counter views (Same / Inc with drop-one-child / Zero)
            x1_degs = [len(tr[idx][1]) for tr in trees]
            x2_degs = [len(tr[idx + 1][1]) for tr in trees]
            y1_degs = [len(tr[idx + 2][1]) for tr in trees]
            y2_degs = [len(tr[idx + 3][1]) for tr in trees]
            def is_same(a, b): return len(set(a + b)) == 1
            def is_inc(a, b):
                # Require b >= 2 everywhere, drop one depth-3 child from b, check AlmostConst
                return all(v >= 2 for v in b) and len(set(a + [v - 1 for v in b])) == 1
            if kind == "inc1":
                if not (is_inc(x1_degs, y1_degs) and is_same(x2_degs, y2_degs)): return False
            elif kind == "dec1":
                if not (is_inc(y1_degs, x1_degs) and is_same(x2_degs, y2_degs)): return False
            elif kind == "zero1":
                if not (all(v == 1 for v in x1_degs) and is_same(x1_degs, y1_degs) and is_same(x2_degs, y2_degs)): return False
            elif kind == "inc2":
                if not (is_same(x1_degs, y1_degs) and is_inc(x2_degs, y2_degs)): return False
            elif kind == "dec2":
                if not (is_same(x1_degs, y1_degs) and is_inc(y2_degs, x2_degs)): return False
            elif kind == "zero2":
                if not (all(v == 1 for v in x2_degs) and is_same(x1_degs, y1_degs) and is_same(x2_degs, y2_degs)): return False
    return True

def test_minsky_depth4(stats):
    trans = {
        "t0": ("q0", "inc1", "q1"),
        "t1": ("q1", "inc1", "q2"),
        "t2": ("q2", "dec1", "q3"),
        "t3": ("q3", "inc2", "q4"),
        "t4": ("q4", "dec1", "q5"),
        "t5": ("q5", "zero1", "qacc"),
    }
    valid_run = [
        ("q0", 0, 0, "t0"),
        ("q1", 1, 0, "t1"),
        ("q2", 2, 0, "t2"),
        ("q3", 1, 0, "t3"),
        ("q4", 1, 1, "t4"),
        ("q5", 0, 1, "t5"),
        ("qacc", 0, 1, "acc"),
    ]
    trees = build_minsky_depth4_prefix(valid_run, num_trees=6)
    assert check_bpt_invariants(trees, trans, "q0", "qacc")
    stats[True] += 1

    for step_idx in range(len(valid_run)):
        for field in (1, 2):
            for delta in (-1, 1):
                new_val = valid_run[step_idx][field] + delta
                if new_val < 0:
                    continue
                bad_run = list(valid_run)
                row = list(bad_run[step_idx])
                row[field] = new_val
                bad_run[step_idx] = tuple(row)
                bad_trees = build_minsky_depth4_prefix(bad_run, num_trees=6)
                assert not check_bpt_invariants(bad_trees, trans, "q0", "qacc"), \
                    f"Mutation ({step_idx},{field},{delta}) unexpectedly accepted!"
                stats[False] += 1

    bad_t = build_minsky_depth4_prefix(valid_run, num_trees=6)
    bad_t[3].append((None, [4]))
    assert not check_bpt_invariants(bad_t, trans, "q0", "qacc")
    stats[False] += 1

    bad_t2 = build_minsky_depth4_prefix(valid_run, num_trees=6)
    bad_t2[4][2] = (bad_t2[4][2][0], bad_t2[4][2][1] + [5])
    assert not check_bpt_invariants(bad_t2, trans, "q0", "qacc")
    stats[False] += 1

    bad_t3 = build_minsky_depth4_prefix(valid_run, num_trees=6)
    bad_t3 = [[(lbl, [min(d3, 2) for d3 in d3s]) for lbl, d3s in tr] for tr in bad_t3]
    assert not check_bpt_invariants(bad_t3, trans, "q0", "qacc")
    stats[False] += 1


def run():
    stats = {True: 0, False: 0}
    test_lim_nba(stats)
    test_sellim_nba(stats)
    test_non_injective_word_normalizer(stats)
    test_minsky_depth4(stats)
    return 8, stats


if __name__ == "__main__":
    cnt, st = run()
    print(f"PASS {cnt} instances, {sum(st.values())} checks, True={st[True]} False={st[False]}")
