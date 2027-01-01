#!/usr/bin/env python3
"""
Suite 5: Verification of Strengthened Theory Results:
  (A) 9-state synchronous 3-tape NBA `limNBA` (exact semantics, irreflexivity,
      transitivity, clique witness on growing blocks vs. obstruction on bounded blocks).
  (B) 12-state synchronous NBA `selLimNBA` (Unbounding Bridge for MSO+U interpretation,
      including inclusive boundary hits `A[m_k] = 1` and empty skipped blocks).
  (C) Non-injective word-automatic canonical representative construction `L_rep`
      using the exact 5-state synchronous `<_llex` DFA, verifying exact 1-per-class
      bijection across four congruences (quantifier preservation is mechanized in
      Lean as `noninj_word_lrep_eval_iff`).
  (D) Executable Appendix B.2 & B.4 lookahead automata (3-state View 2 checked
      against an independent tree-level oracle, unambiguous 9-state View 4_b and
      5-state View 5a_b/5b_b, and O(|Delta_M|)-state R_chain lookahead).
  (E) Depth-4 tree / Minsky-machine encoding checks across 6 distinct halting and
      non-halting machines (global RTree4 validation, inclusive left-selector X<-,
      and drop-one-child Inc view).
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
            # Track a SINGLE post-threshold run: enter `postU1` at block j's start
            # and verify it survives purely in post-threshold states through every subsequent delimiter.
            cur_pre = set(LIM_INIT)
            j_start = block_ranges[j - 1][0]
            for t in range(j_start):
                nxt = set()
                for q in cur_pre:
                    nxt.update(lim_step(q, (u_grow[t], wi[t], wj[t])))
                cur_pre = nxt
            # Take the threshold jump into postU1 on delimiter at j_start
            cur_post = {
                q2 for q in cur_pre
                for q2 in lim_step(q, (u_grow[j_start], wi[j_start], wj[j_start]))
                if q2 == "postU1"
            }
            assert cur_post == {"postU1"}, f"Clique ({i},{j}) failed to enter postU1 at block {j}"
            post_hits = 1
            for t in range(j_start + 1, len(u_grow)):
                nxt = set()
                for q in cur_post:
                    nxt.update(lim_step(q, (u_grow[t], wi[t], wj[t])))
                cur_post = {q for q in nxt if q.startswith("post")}
                if "postU1" in cur_post:
                    post_hits += 1
            assert cur_post == {"postU1"} and post_hits == (n_blocks - j + 2), \
                f"Clique ({i},{j}) single post-threshold run failed: cur={cur_post}, hits={post_hits}"
            stats[True] += 1

            # Negative check: reversed pair (wj, wi) has NO surviving post-threshold run from block j
            cur_rev = {"postU1"}
            for t in range(j_start + 1, len(u_grow)):
                nxt = set()
                for q in cur_rev:
                    nxt.update(lim_step(q, (u_grow[t], wj[t], wi[t])))
                cur_rev = {q for q in nxt if q.startswith("post")}
            assert not cur_rev, f"Reversed pair ({j},{i}) unexpectedly survived post-threshold!"
            stats[False] += 1

        # Negative check: identical pair (wi, wi) has NO surviving post-threshold run from ANY block k
        for k_idx, (k_start, _) in enumerate(block_ranges):
            cur_id = {"postU1"}
            for t in range(k_start + 1, len(u_grow)):
                nxt = set()
                for q in cur_id:
                    nxt.update(lim_step(q, (u_grow[t], wi[t], wi[t])))
                cur_id = {q for q in nxt if q.startswith("post")}
            assert not cur_id, f"Identical pair ({i},{i}) survived post-threshold from block {k_idx+1}!"
            stats[False] += 1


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
    return len(congruences)


# ---------------------------------------------------------------------------
# Part (D): Executable Appendix B.2 & B.4 Unambiguous Lookahead Automata
#   (3-state View 2, 9-state View 4_b, 5-state View 5a_b/5b_b, O(|Delta|) R_chain)
# ---------------------------------------------------------------------------

def encode_depth4_block(d2_nodes, sel_offset):
    """Encode one depth-1 block `[(label, [d3_deg, ...]), ...]` into `(syms, x_bits)`."""
    syms = [("d1", None)]
    x_bits = [0]
    for j, (lbl, d3_degs) in enumerate(d2_nodes):
        syms.append(("d2", lbl))
        x_bits.append(1 if j == sel_offset else 0)
        for d3_deg in d3_degs:
            syms.append(("d3", None))
            x_bits.append(0)
            for _ in range(d3_deg):
                syms.append(("d4", None))
                x_bits.append(0)
    return syms, x_bits


def view2_run(syms, x_bits):
    """Exact 3-state deterministic View 2 tracker (`beforeX`, `inX`, `afterX`) matching `view2StateAt` in Lean:
    returns states `st_before[t]` immediately BEFORE reading position `t`."""
    st = "beforeX"
    states_before = []
    for (kind, _), xb in zip(syms, x_bits):
        states_before.append(st)
        if kind == "d1":
            st = "beforeX"
        elif kind == "d2":
            if st == "beforeX":
                st = "inX" if xb == 1 else "beforeX"
            elif st == "inX":
                st = "afterX"
    return states_before


def view2_tree_oracle(blk, sel):
    """Independent tree-level oracle for View 2 (`flat(X<-)`): computes exact index sets `(M2, D2, L2)`
    directly from the tree structure `blk = [(lbl, [d3_deg, ...]), ...]` without simulating the automaton."""
    ref_m2, ref_d2, ref_l2 = set(), set(), set()
    pos = 0
    ref_m2.add(pos)  # root (1, bot)
    pos += 1
    for j, (_lbl, d3_degs) in enumerate(blk):
        if j <= sel:
            ref_d2.add(pos)
        pos += 1
        for d3_deg in d3_degs:
            pos += 1  # (3, bot) is flattened away in View 2 (NOT in L2!)
            for _ in range(d3_deg):
                if j <= sel:
                    ref_l2.add(pos)  # ONLY (4, bot) leaves belong to L2!
                pos += 1
    return ref_m2, ref_d2, ref_l2


def view4_step(st, kind, xb):
    """Exact 9-state unambiguous lookahead transition relation (OmegaUndecFull.lean)."""
    if kind == "d1":
        if xb == 0 and st in ("preX", "good3", "goodPast", "bad0", "bad1", "bad2"):
            return ["preX"]
        return []
    if kind == "d2":
        if xb == 1:
            return ["good0", "bad0"] if st == "preX" else []
        nxt = {
            "preX": ["preX"],
            "good0": ["good1"],
            "good1": ["good2"],
            "good2": ["good3"],
            "good3": ["goodPast"],
            "goodPast": ["goodPast"],
            "bad0": ["bad1"],
            "bad1": ["bad2"],
        }
        return nxt.get(st, [])
    if kind in ("d3", "d4"):
        return [st] if xb == 0 else []
    return []


def view5_step(st, kind):
    """Exact 5-state unambiguous lookahead transition relation (OmegaUndecFull.lean)."""
    if kind == "d1":
        return ["eq1First"] if st in ("ge2Rest", "eq1First") else []
    if kind == "d2":
        return ["ge2Root", "eq1Root"] if st in ("ge2Rest", "eq1First") else []
    if kind == "d3":
        nxt = {
            "ge2Root": ["ge2First"],
            "ge2First": ["ge2Rest"],
            "ge2Rest": ["ge2Rest"],
            "eq1Root": ["eq1First"],
        }
        return nxt.get(st, [])
    if kind == "d4":
        return [st] if st in ("ge2First", "ge2Rest", "eq1First") else []
    return []


def enumerate_runs(step_fn, init_state, inputs, accept_final_states):
    """Enumerate all valid runs starting at `init_state` and ending in `accept_final_states`."""
    runs = [[init_state]]
    for inp in inputs:
        nxt_runs = []
        for r in runs:
            for q2 in step_fn(r[-1], *inp):
                nxt_runs.append(r + [q2])
        runs = nxt_runs
    return [r for r in runs if r[-1] in accept_final_states]


def rchain_block_accepts(syms, x_bits, trans_table, q_acc):
    """
    Exact O(|Delta_M|)-state lookahead automaton for `R_chain` (Appendix B.4 item iii):
    Remembers transition `tIdx` at `X`, scans `X+1, X+2, X+3`, and on the next `(1, bot)`
    accepts iff either `off + 4 == d1Deg` (`s3`) with `dst(tIdx) == q_acc`, or `off + 4 < d1Deg`
    (`past`) with `src(tIdx2) == dst(tIdx)` verified at `X+2`.
    """
    # Append closing `.d1` marker representing the start of the next depth-1 block
    seq = list(zip(syms, x_bits)) + [(("d1", None), 0)]
    st = ("preX",)
    for idx, ((kind, lbl), xb) in enumerate(seq):
        if kind == "d1":
            if idx == 0:
                st = ("preX",)
            else:
                if st[0] == "s3":
                    _, t_id, _ok = st
                    return trans_table[t_id][2] == q_acc
                if st[0] == "past":
                    return st[1]
                return False
        elif kind == "d2":
            if xb == 1:
                if st[0] != "preX" or lbl not in trans_table:
                    return False
                st = ("s0", lbl)
            else:
                if st[0] == "preX":
                    st = ("preX",)
                elif st[0] == "s0":
                    st = ("s1", st[1])
                elif st[0] == "s1":
                    t_id = st[1]
                    ok_next = (lbl in trans_table and trans_table[lbl][0] == trans_table[t_id][2])
                    st = ("s2", t_id, ok_next)
                elif st[0] == "s2":
                    st = ("s3", st[1], st[2])
                elif st[0] == "s3":
                    # Strictly more d2 nodes follow X+3 => off + 4 < d1Deg (non-last!)
                    st = ("past", st[2])
                elif st[0] == "past":
                    st = ("past", st[1])
        elif kind in ("d3", "d4"):
            if xb != 0:
                return False
    return False


def test_view_and_chain_automata(stats):
    # Test blocks combining short/long d1 degrees (2, 4, 6) and mixed d2 degrees (1, 2, 3)
    test_blocks = [
        [("t0", [1]), ("t1", [2, 1])],
        [("t0", [1]), (None, [2, 2]), ("t1", [1, 1, 1]), (None, [1])],
        [("t0", [2, 1]), (None, [1]), ("t1", [1, 2]), (None, [3, 1, 1]), ("acc", [1]), (None, [2, 2])],
    ]

    # 1. 3-state View 2 automaton (compared against independent tree-level oracle; L2 keeps ONLY d4 leaves!)
    for blk in test_blocks:
        for sel in range(len(blk)):
            syms, x_bits = encode_depth4_block(blk, sel)
            st_before = view2_run(syms, x_bits)
            ref_m2, ref_d2, ref_l2 = view2_tree_oracle(blk, sel)
            for t, (kind, _) in enumerate(syms):
                got_m2 = (kind == "d1")
                got_d2 = (kind == "d2" and st_before[t] == "beforeX")
                got_l2 = (kind == "d4" and st_before[t] in ("beforeX", "inX"))
                exp_m2 = (t in ref_m2)
                exp_d2 = (t in ref_d2)
                exp_l2 = (t in ref_l2)
                assert (got_m2, got_d2, got_l2) == (exp_m2, exp_d2, exp_l2), \
                    f"View2 mismatch at t={t} sel={sel}: got={(got_m2, got_d2, got_l2)}, exp={(exp_m2, exp_d2, exp_l2)}"
                stats[exp_m2 or exp_d2 or exp_l2] += 1

    # 2. 9-state View 4_b unambiguous lookahead automaton (verifying UNIQUE valid run + exact markers!)
    for blk in test_blocks:
        for sel in range(len(blk)):
            syms, x_bits = encode_depth4_block(blk, sel)
            # Close with next `.d1` so lookahead obligations discharge identically to infinite ω-words
            inp = [(k, xb) for (k, _), xb in zip(syms, x_bits)] + [("d1", 0)]
            runs = enumerate_runs(view4_step, "preX", inp, {"preX"})
            assert len(runs) == 1, f"View4 not unambiguous! got {len(runs)} runs for deg={len(blk)} sel={sel}"
            rho = runs[0]
            stats[True] += 1
            good = (sel + 3 < len(blk))
            d2_idx = -1
            for t, (kind, _) in enumerate(syms):
                if kind == "d2":
                    d2_idx += 1
                for b in (0, 1):
                    active_st = ("good1", "good3") if b else ("good0", "good2")
                    got_act = (rho[t + 1] in active_st)
                    exp_act = good and (d2_idx in ((sel + 1, sel + 3) if b else (sel, sel + 2)))
                    assert got_act == exp_act, f"View4_{b+1} mismatch at t={t} sel={sel} deg={len(blk)}"
                    stats[exp_act] += 1

    # 3. 5-state View 5a_b / 5b_b unambiguous lookahead automaton (UNIQUE run + exact product readout!)
    for blk in test_blocks:
        syms0, _ = encode_depth4_block(blk, 0)
        inp5 = [(k,) for (k, _) in syms0] + [("d1",)]
        runs5 = enumerate_runs(view5_step, "eq1First", inp5, {"eq1First"})
        assert len(runs5) == 1, f"View5 not unambiguous! got {len(runs5)} runs for blk={blk}"
        sigma = runs5[0]
        stats[True] += 1
        for sel in range(len(blk)):
            syms, x_bits = encode_depth4_block(blk, sel)
            inp4 = [(k, xb) for (k, _), xb in zip(syms, x_bits)] + [("d1", 0)]
            rho = enumerate_runs(view4_step, "preX", inp4, {"preX"})[0]
            good = (sel + 3 < len(blk))
            d2_idx = -1
            d3_in_d2 = 0
            for t, (kind, _) in enumerate(syms):
                if kind == "d2":
                    d2_idx += 1
                    d3_in_d2 = 0
                elif kind == "d3":
                    d3_in_d2 += 1
                if kind == "d2":
                    exp_ge2 = (len(blk[d2_idx][1]) >= 2)
                    got_ge2 = (sigma[t + 1] == "ge2Root")
                    assert got_ge2 == exp_ge2, f"d2HasGe2D3 mismatch at d2_idx={d2_idx}"
                    stats[exp_ge2] += 1
                for b in (0, 1):
                    stA = "good1" if b else "good0"
                    stB = "good3" if b else "good2"
                    offA = sel + (1 if b else 0)
                    offB = sel + (3 if b else 2)
                    # Check View 5a_b (keep A, drop first d3 of B if deg(B) >= 2)
                    got_m = (kind == "d2" and (rho[t + 1] == stA or (rho[t + 1] == stB and sigma[t + 1] == "ge2Root")))
                    got_d = (kind == "d3" and (rho[t + 1] == stA or (rho[t + 1] == stB and sigma[t + 1] == "ge2Rest")))
                    got_l = (kind == "d4" and (rho[t + 1] == stA or (rho[t + 1] == stB and sigma[t + 1] == "ge2Rest")))
                    exp_m = (kind == "d2" and good and (d2_idx == offA or (d2_idx == offB and len(blk[d2_idx][1]) >= 2)))
                    exp_d = (kind == "d3" and good and (d2_idx == offA or (d2_idx == offB and len(blk[d2_idx][1]) >= 2 and d3_in_d2 >= 2)))
                    exp_l = (kind == "d4" and good and (d2_idx == offA or (d2_idx == offB and len(blk[d2_idx][1]) >= 2 and d3_in_d2 >= 2)))
                    assert (got_m, got_d, got_l) == (exp_m, exp_d, exp_l), f"View5a_{b+1} mismatch at t={t}"
                    stats[exp_m or exp_d or exp_l] += 1
                    # Check View 5b_b (keep B, drop first d3 of A if deg(A) >= 2)
                    got_m2 = (kind == "d2" and (rho[t + 1] == stB or (rho[t + 1] == stA and sigma[t + 1] == "ge2Root")))
                    got_d2 = (kind == "d3" and (rho[t + 1] == stB or (rho[t + 1] == stA and sigma[t + 1] == "ge2Rest")))
                    got_l2 = (kind == "d4" and (rho[t + 1] == stB or (rho[t + 1] == stA and sigma[t + 1] == "ge2Rest")))
                    exp_m2 = (kind == "d2" and good and (d2_idx == offB or (d2_idx == offA and len(blk[d2_idx][1]) >= 2)))
                    exp_d2 = (kind == "d3" and good and (d2_idx == offB or (d2_idx == offA and len(blk[d2_idx][1]) >= 2 and d3_in_d2 >= 2)))
                    exp_l2 = (kind == "d4" and good and (d2_idx == offB or (d2_idx == offA and len(blk[d2_idx][1]) >= 2 and d3_in_d2 >= 2)))
                    assert (got_m2, got_d2, got_l2) == (exp_m2, exp_d2, exp_l2), f"View5b_{b+1} mismatch at t={t}"
                    stats[exp_m2 or exp_d2 or exp_l2] += 1

    # 4. O(|Delta_M|)-state R_chain lookahead automaton (incl. non-last `acc` cheating obstruction!)
    trans = {
        "t0": ("q0", "inc1", "q1"),
        "t1": ("q1", "dec1", "qacc"),
        "t_bad": ("q2", "inc1", "qacc"),
    }
    blk_ok = [("t0", [1]), (None, [1]), ("t1", [2]), (None, [1]), ("acc", [1]), (None, [1])]
    # Non-last valid chain (off=0: t0 -> t1, off+4=4 < 6)
    s0, x0 = encode_depth4_block(blk_ok, 0)
    assert rchain_block_accepts(s0, x0, trans, "qacc")
    stats[True] += 1
    # Last valid chain (off=2: t1 -> qacc, off+4=6 == 6)
    s2, x2 = encode_depth4_block(blk_ok, 2)
    assert rchain_block_accepts(s2, x2, trans, "qacc")
    stats[True] += 1
    # Too close to end (off=4: off+3=7 >= 6)
    s4, x4 = encode_depth4_block(blk_ok, 4)
    assert not rchain_block_accepts(s4, x4, trans, "qacc")
    stats[False] += 1
    # Adversarial non-last `acc` cheat: put `t1` (dst=qacc) at off=0 and `acc` at off=2 while off+4 < 6!
    blk_cheat = [("t1", [1]), (None, [1]), ("acc", [1]), (None, [1]), ("acc", [1]), (None, [1])]
    sc, xc = encode_depth4_block(blk_cheat, 0)
    assert not rchain_block_accepts(sc, xc, trans, "qacc"), "R_chain failed to catch non-last acc cheat!"
    stats[False] += 1
    # Broken state link at off=0 (t0 -> t_bad where dst(t0)=q1 != src(t_bad)=q2)
    blk_brk = [("t0", [1]), (None, [1]), ("t_bad", [1]), (None, [1]), ("acc", [1]), (None, [1])]
    sb, xb = encode_depth4_block(blk_brk, 0)
    assert not rchain_block_accepts(sb, xb, trans, "qacc")
    stats[False] += 1
    # Wrong final dst at off+4 == d1Deg (t0 has dst=q1 != qacc)
    blk_badend = [("t0", [1]), (None, [1]), ("acc", [1]), (None, [1])]
    se, xe = encode_depth4_block(blk_badend, 0)
    assert not rchain_block_accepts(se, xe, trans, "qacc")
    stats[False] += 1
    # Regression for the `off + 4 < d1Deg` guard on the 2nd disjunct of `RChainRel`:
    # at `off + 4 == d1Deg`, `[t0, None, t1, None]` has `dst(t0)=q1=src(t1) != qacc` and MUST be rejected.
    blk_final_tr = [("t0", [1]), (None, [1]), ("t1", [1]), (None, [1])]
    sf, xf = encode_depth4_block(blk_final_tr, 0)
    assert not rchain_block_accepts(sf, xf, trans, "qacc"), (
        "R_chain failed to reject dst(t0)!=qacc at off+4==d1Deg despite src(t1)==dst(t0)!"
    )
    stats[False] += 1
    # Conversely, when `off + 4 == d1Deg` and `dst(t1) == qacc`, `R_chain` checks only `dst(t1) == qacc`
    # (slot `off+2` carrying `"acc"` is enforced separately by `R_last^cofin -> R_accLbl^cofin` at `off = 2`).
    blk_final_qacc = [("t1", [1]), (None, [1]), ("t0", [1]), (None, [1])]
    sq, xq = encode_depth4_block(blk_final_qacc, 0)
    assert rchain_block_accepts(sq, xq, trans, "qacc")
    stats[True] += 1
    return 4


# ---------------------------------------------------------------------------
# Part (E): Multi-Machine Depth-4 Tree / Minsky Encoding Suite (BPT16)
# ---------------------------------------------------------------------------

def build_minsky_depth4_prefix(run, num_trees=6):
    """
    Build the first `num_trees` depth-1 trees of the canonical depth-4 encoding `w_rho`
    for a Minsky run `run = [(q_1, c1_1, c2_1, op_1), ..., (q_L, c1_L, c2_L, 'acc')]`.
    Each depth-1 tree m in {1..num_trees} has:
      - 2L depth-2 children: child 2j-1 has degree c1_j + 1 (label op_j),
                             child 2j has degree c2_j + 1 (label None)
      - every depth-3 node in tree m has degree m (tending to infinity!).
    """
    trees = []
    for m in range(1, num_trees + 1):
        d2_nodes = []
        for (_q, c1, c2, op) in run:
            d2_nodes.append((op, [m] * (c1 + 1)))
            d2_nodes.append((None, [m] * (c2 + 1)))
        trees.append(d2_nodes)
    return trees


def is_valid_rtree4_prefix(trees, trans_table):
    """Validate global `RTree4` syntactic invariants on EVERY depth-1 block (even before `cofin_skip`):
    even depth-2 degree >= 4, valid labels on odd/even offsets, >= 1 d3 per d2, >= 1 d4 per d3."""
    if not trees:
        return False
    for tr in trees:
        if len(tr) < 4 or len(tr) % 2 != 0:
            return False
        for j, (lbl, d3s) in enumerate(tr):
            if j % 2 == 0:
                if lbl != "acc" and lbl not in trans_table:
                    return False
            else:
                if lbl is not None:
                    return False
            if not d3s or any(d3 < 1 for d3 in d3s):
                return False
    return True


def check_bpt_invariants(trees, trans_table, q_init, q_acc, cofin_skip=0):
    """
    Verify global `RTree4` syntax on all blocks AND BPT Lemma 3.2 invariants (a)-(d)
    (inclusive left-selector `X<-`, drop-one-child `Inc` view, and executable `R_chain`
    lookahead) on the stabilized suffix `trees[cofin_skip:]`.
    """
    if not is_valid_rtree4_prefix(trees, trans_table):
        return False
    tail = trees[cofin_skip:]
    if len(tail) < 2:
        return False
    # (a) depth-3 degrees strictly grow across tail trees
    d3_mins = [min(d3 for _, d3s in tr for d3 in d3s) for tr in tail]
    if not all(d3_mins[i] < d3_mins[i + 1] for i in range(len(d3_mins) - 1)):
        return False
    # (b) flattening: all tail depth-1 nodes have the same even degree 2L >= 4
    degs1 = [len(tr) for tr in tail]
    if len(set(degs1)) != 1 or degs1[0] < 4 or degs1[0] % 2 != 0:
        return False
    d = degs1[0]
    L = d // 2
    # (c) inclusive left-selector X<- and per-selector constant depth-2 degree >= 1
    for i in range(d):
        left_degs = [len(tr[:i + 1]) for tr in tail]
        if len(set(left_degs)) != 1 or left_degs[0] != i + 1:
            return False
        sel_degs = [len(tr[i][1]) for tr in tail]
        if len(set(sel_degs)) != 1 or sel_degs[0] < 1:
            return False
    # (d) check odd selectors j = 0..L-1 (using executable R_chain lookahead automaton!)
    for j in range(L):
        idx = 2 * j
        labels = [tr[idx][0] for tr in tail]
        if len(set(labels)) != 1:
            return False
        op = labels[0]
        if j == 0:
            if op not in trans_table or trans_table[op][0] != q_init:
                return False
            if any(len(tr[0][1]) != 1 or len(tr[1][1]) != 1 for tr in tail):
                return False
        if j == L - 1:
            if op != "acc":
                return False
        else:
            if op not in trans_table:
                return False
            # Verify state chaining via exact executable R_chain lookahead automaton on every tail block
            for tr in tail:
                syms, x_bits = encode_depth4_block(tr, idx)
                if not rchain_block_accepts(syms, x_bits, trans_table, q_acc):
                    return False
            _src, kind, _dst = trans_table[op]
            x1_degs = [len(tr[idx][1]) for tr in tail]
            x2_degs = [len(tr[idx + 1][1]) for tr in tail]
            y1_degs = [len(tr[idx + 2][1]) for tr in tail]
            y2_degs = [len(tr[idx + 3][1]) for tr in tail]
            def is_same(a, b): return len(set(a + b)) == 1
            def is_inc(a, b):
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
    instances = 0

    # Machine 1 (halting): 6-step run exercising inc1, dec1, inc2, zero1
    instances += 1
    trans1 = {
        "t0": ("q0", "inc1", "q1"),
        "t1": ("q1", "inc1", "q2"),
        "t2": ("q2", "dec1", "q3"),
        "t3": ("q3", "inc2", "q4"),
        "t4": ("q4", "dec1", "q5"),
        "t5": ("q5", "zero1", "qacc"),
    }
    run1 = [
        ("q0", 0, 0, "t0"), ("q1", 1, 0, "t1"), ("q2", 2, 0, "t2"),
        ("q3", 1, 0, "t3"), ("q4", 1, 1, "t4"), ("q5", 0, 1, "t5"),
        ("qacc", 0, 1, "acc"),
    ]
    assert check_bpt_invariants(build_minsky_depth4_prefix(run1, 6), trans1, "q0", "qacc")
    stats[True] += 1
    for step_idx in range(len(run1)):
        for field in (1, 2):
            for delta in (-1, 1):
                new_val = run1[step_idx][field] + delta
                if new_val < 0:
                    continue
                bad_run = list(run1)
                row = list(bad_run[step_idx])
                row[field] = new_val
                bad_run[step_idx] = tuple(row)
                assert not check_bpt_invariants(build_minsky_depth4_prefix(bad_run, 6), trans1, "q0", "qacc")
                stats[False] += 1

    # Machine 2 (halting): 6-op complete machine exercising ALL 6 ops (incl. dec2 and zero2!)
    instances += 1
    trans2 = {
        "a0": ("q0", "inc1", "q1"),
        "a1": ("q1", "inc2", "q2"),
        "a2": ("q2", "inc2", "q3"),
        "a3": ("q3", "dec2", "q4"),
        "a4": ("q4", "dec2", "q5"),
        "a5": ("q5", "zero2", "q6"),
        "a6": ("q6", "dec1", "q7"),
        "a7": ("q7", "zero1", "qacc"),
    }
    run2 = [
        ("q0", 0, 0, "a0"), ("q1", 1, 0, "a1"), ("q2", 1, 1, "a2"),
        ("q3", 1, 2, "a3"), ("q4", 1, 1, "a4"), ("q5", 1, 0, "a5"),
        ("q6", 1, 0, "a6"), ("q7", 0, 0, "a7"), ("qacc", 0, 0, "acc"),
    ]
    assert check_bpt_invariants(build_minsky_depth4_prefix(run2, 5), trans2, "q0", "qacc")
    stats[True] += 1
    for step_idx in range(len(run2)):
        for field in (1, 2):
            for delta in (-1, 1):
                new_val = run2[step_idx][field] + delta
                if new_val < 0:
                    continue
                bad_run = list(run2)
                row = list(bad_run[step_idx])
                row[field] = new_val
                bad_run[step_idx] = tuple(row)
                assert not check_bpt_invariants(build_minsky_depth4_prefix(bad_run, 5), trans2, "q0", "qacc")
                stats[False] += 1

    # Machine 3 (halting): minimal 1-step (d=2, 2d=4 depth-2 children) halting run
    instances += 1
    trans3 = {"z0": ("q0", "zero1", "qacc")}
    run3 = [("q0", 0, 0, "z0"), ("qacc", 0, 0, "acc")]
    assert check_bpt_invariants(build_minsky_depth4_prefix(run3, 4), trans3, "q0", "qacc")
    stats[True] += 1
    # Tamper initial counter c2 != 0
    assert not check_bpt_invariants(build_minsky_depth4_prefix([("q0", 0, 1, "z0"), ("qacc", 0, 1, "acc")], 4), trans3, "q0", "qacc")
    stats[False] += 1

    # Machine 4 (distinct 2-step halting machine with legal RTree4 cofin prefix noise):
    # first 2 depth-1 blocks have legal even widths >= 4 (width 6 & width 4 with perturbed labels/counters),
    # while tail stabilizes to a valid 2-step inc2 -> dec2 -> qacc halting run.
    instances += 1
    trans4 = {"u0": ("q0", "inc2", "q1"), "u1": ("q1", "dec2", "qacc")}
    run4 = [("q0", 0, 0, "u0"), ("q1", 0, 1, "u1"), ("qacc", 0, 0, "acc")]
    trees_cofin = build_minsky_depth4_prefix(run4, 6)
    trees_cofin[0] = [("u1", [1, 1]), (None, [1]), ("u0", [1]), (None, [1, 1])]  # legal width-4 wrong prefix!
    trees_cofin[1] = [("u0", [2]), (None, [2, 2]), ("u1", [2]), (None, [2]),
                      ("u0", [2]), (None, [2]), ("acc", [2]), (None, [2])]        # legal width-8 wrong prefix!
    assert is_valid_rtree4_prefix(trees_cofin, trans4)
    assert not check_bpt_invariants(trees_cofin, trans4, "q0", "qacc", cofin_skip=0)
    assert check_bpt_invariants(trees_cofin, trans4, "q0", "qacc", cofin_skip=2)
    stats[False] += 1
    stats[True] += 1
    # Illegal RTree4 odd-width prefix must fail EVEN with cofin_skip=2!
    trees_bad_rtree = build_minsky_depth4_prefix(run4, 6)
    trees_bad_rtree[0].append((None, [1]))
    assert not check_bpt_invariants(trees_bad_rtree, trans4, "q0", "qacc", cofin_skip=2)
    stats[False] += 1

    # Machine 5 (non-halting): infinite counter-increment loop (no path to qacc)
    instances += 1
    trans5 = {"l0": ("q0", "inc1", "q1"), "l1": ("q1", "inc2", "q0")}
    for bad_candidate in (
        [("q0", 0, 0, "l0"), ("q1", 1, 0, "acc")],
        [("q0", 0, 0, "l0"), ("q1", 1, 0, "l1"), ("q0", 1, 1, "acc")],
        [("q0", 0, 0, "l0"), ("q1", 1, 0, "l1")],
    ):
        assert not check_bpt_invariants(build_minsky_depth4_prefix(bad_candidate, 4), trans5, "q0", "qacc")
        stats[False] += 1

    # Machine 6 (non-halting zero-guard/decrement trap): dec1 on 0 or zero2 on nonzero counter
    instances += 1
    trans6 = {"d0": ("q0", "dec1", "qacc"), "z2": ("q0", "inc2", "q1"), "z2b": ("q1", "zero2", "qacc")}
    for bad_candidate in (
        [("q0", 0, 0, "d0"), ("qacc", 0, 0, "acc")],
        [("q0", 0, 0, "z2"), ("q1", 0, 1, "z2b"), ("qacc", 0, 1, "acc")],
    ):
        assert not check_bpt_invariants(build_minsky_depth4_prefix(bad_candidate, 4), trans6, "q0", "qacc")
        stats[False] += 1

    # Structural drift & bounded depth-3 degree attacks on Machine 1
    bad_t = build_minsky_depth4_prefix(run1, 6)
    bad_t[3].append((None, [4]))
    assert not check_bpt_invariants(bad_t, trans1, "q0", "qacc")
    stats[False] += 1

    bad_t2 = build_minsky_depth4_prefix(run1, 6)
    bad_t2[4][2] = (bad_t2[4][2][0], bad_t2[4][2][1] + [5])
    assert not check_bpt_invariants(bad_t2, trans1, "q0", "qacc")
    stats[False] += 1

    bad_t3 = build_minsky_depth4_prefix(run1, 6)
    bad_t3 = [[(lbl, [min(d3, 2) for d3 in d3s]) for lbl, d3s in tr] for tr in bad_t3]
    assert not check_bpt_invariants(bad_t3, trans1, "q0", "qacc")
    stats[False] += 1

    return instances


def run():
    stats = {True: 0, False: 0}
    instances = 0
    test_lim_nba(stats); instances += 1
    test_sellim_nba(stats); instances += 1
    instances += test_non_injective_word_normalizer(stats)
    instances += test_view_and_chain_automata(stats)
    instances += test_minsky_depth4(stats)
    return instances, stats


if __name__ == "__main__":
    cnt, st = run()
    print(f"PASS {cnt} instances, {sum(st.values())} checks, True={st[True]} False={st[False]}")
