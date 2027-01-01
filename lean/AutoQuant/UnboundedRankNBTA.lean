/-
# Unbounded-Rank D↑TA Comb-NBTA Construction (Appendix A.5 / Lemma 16)

Self-contained (zero-Mathlib, zero-`sorry`) Lean 4 formalization of the polynomial-time
unbounded-rank ranked-tree comb-NBTA construction for deterministic bottom-up synchronous
2-tape tree automata (`SyncDTA`), matching Appendix A.5 and Bergsträßer–Ganardi–Lin–Zetzsche
(LICS 2022, Proposition 5.4) without any `|Q|^{r_max}` transition blowup and without restricting
cliques to binary branching:

1. **Deterministic 2-tape bottom-up tree automata (`SyncDTA`)** with uniqueness of bottom-up runs.
2. **Ranked-tree `CombNBTA` over `Ω = (Γ_⋄^2) ∪ {#}`** with inert `⊥` (`none`) transitions,
   explicit first-`#` and subsequent-`#` transitions, and `r`-ary branching sending all `r` children
   simultaneously into the NBTA.
3. **Explicit polynomial size bounds** (zero `r_max`-exponential):
   - State list `combStateList`: exact length `(|Q| + 1)^4`.
   - `#`-transition list `combHashTransList`: exact length `2 * |Q|^2`.
   - Symbol-transition list `combNodeTransList` (active 2nd component): exact length
    `|Δ| · (|Δ| + 1)^3 ≤ (|Δ| + 1)^4`, `Nodup`, sound, complete, and uniquely determining `(a, b, st, ch)`
     (completely independent of `r_max`).
4. **Soundness (`combNBTA_sound`)**: Any valid comb encoding accepted by `combNBTA M` generates
   an infinite directed clique `(t_j)_{j ≥ 0}` in `R(M)` (pairwise distinct and `M.Accepts (t_i ⊗ t_j)`
   for all `i < j`).
5. **Completeness on comb generators (`combNBTA_complete_of_comb`)**: Any comb generator `(α, β)`
   with consistent D↑TA layer states is accepted by `combNBTA M` (using determinism of `M` to
   collapse `μ_{i,j}` and `ν_{i,j}` at `#`-leaves).
6. **Ternary complete-tree benchmark (`ternary_counterexample_accepted`)**: Concrete instantiation
   on `rk(a) = 3, rk(c) = 0`, `R = {(s, t) | dom(s) ⊆ a(t)}` (where `Δ*(h, h) = ∅` for all `h`
   and all 3 children grow unboundedly), proving `combNBTA` faithfully accepts its comb encoding.
7. **Unbounded-rank comb extraction from arbitrary cliques (`combNBTA_complete_of_clique`,
   `combNBTA_exists_iff_clique`)**: Eliminates any reliance on binary/bounded-rank extraction —
   for ANY finite ranked alphabet `(Γ, rk)` of arbitrary unbounded rank `r_max` and ANY finite
   `SyncDTA` `M`, an infinite directed clique in `R(M)` exists iff `combNBTA M` accepts some
   valid comb generator `C : CombGen Γ rk`.
-/

import AutoQuant.TreeQuantifiers

namespace AutoQuant
section

attribute [local instance] Classical.propDecidable

universe u v

/-! ## 1. Deterministic 2-Tape Bottom-Up Tree Automata (`SyncDTA`) -/

theorem RTree.node_congr {A : Type u} {rkA : A → Nat} {a1 a2 : A}
    (ha : a1 = a2) {ch1 : Fin (rkA a1) → RTree A rkA} {ch2 : Fin (rkA a2) → RTree A rkA}
    (hch : ∀ j : Fin (rkA a1), ch1 j = ch2 ⟨j.val, ha ▸ j.isLt⟩) :
    RTree.node a1 ch1 = RTree.node a2 ch2 := by
  subst ha; congr 1; funext j; exact hch j

/-- Convenience pair constructor `Fin 2 → α`. -/
def pair2F {α : Type u} (x y : α) : Fin 2 → α
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- Rank of a 2-tuple `(a, b) ∈ (Option Γ)^2`. -/
def pairRk {Γ : Type u} (rk : Γ → Nat) (a b : Option Γ) : Nat :=
  max (optRk rk a) (optRk rk b)

theorem tupleRk_pair2F {Γ : Type u} (rk : Γ → Nat) (a b : Option Γ) :
    tupleRk rk (pair2F a b) = pairRk rk a b := by
  apply Nat.le_antisymm
  · apply maxFin_le
    intro i
    match i with
    | ⟨0, _⟩ => exact Nat.le_max_left _ _
    | ⟨1, _⟩ => exact Nat.le_max_right _ _
  · apply Nat.max_le.mpr
    exact ⟨le_tupleRk rk (pair2F a b) ⟨0, by omega⟩, le_tupleRk rk (pair2F a b) ⟨1, by omega⟩⟩

/-- Cast a child vector across `pairRk rk a b = tupleRk rk (pair2F a b)`. -/
def castPairChildren {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {a b : Option Γ}
    (qs : Fin (pairRk rk a b) → Q) : Fin (tupleRk rk (pair2F a b)) → Q :=
  fun j => qs ⟨j.val, by rw [← tupleRk_pair2F rk a b]; exact j.isLt⟩

/-- Explicit transition record of a bottom-up 2-tape tree automaton. -/
structure DTATrans (Γ : Type u) (rk : Γ → Nat) (Q : Type v) where
  a : Option Γ
  b : Option Γ
  children : Fin (pairRk rk a b) → Q
  target : Q

/-- A deterministic bottom-up synchronous 2-tape tree automaton (`SyncDTA`). -/
structure SyncDTA (Γ : Type u) (rk : Γ → Nat) (Q : Type v) extends SyncNFTA Γ rk Q 2 where
  det : ∀ a qs q1 q2, step a qs q1 → step a qs q2 → q1 = q2

/-- Helper step predicate indexed directly by `(a, b) : Option Γ × Option Γ`. -/
def SyncDTA.step2 {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (a b : Option Γ) (qs : Fin (pairRk rk a b) → Q) (q : Q) : Prop :=
  M.step (pair2F a b) (castPairChildren qs) q

/-- Bottom-up runs of a `SyncDTA` are unique on every tree. -/
theorem SyncDTA.runAt_unique {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) :
    ∀ {t : RTree (Fin 2 → Option Γ) (tupleRk rk)} {q1 q2 : Q},
      M.RunAt t q1 → M.RunAt t q2 → q1 = q2
  | .node a ch, _, _, ⟨qs1, hch1, hs1⟩, ⟨qs2, hch2, hs2⟩ => by
    have hq : qs1 = qs2 := funext fun j => M.runAt_unique (hch1 j) (hch2 j)
    subst hq
    exact M.det a qs1 _ _ hs1 hs2

/-- Convolution of two optional trees as a 2-track `RTree`. -/
def tconvOpt2 {Γ : Type u} {rk : Γ → Nat}
    (t1 t2 : Option (RTree Γ rk)) : RTree (Fin 2 → Option Γ) (tupleRk rk) :=
  tconv (pair2F t1 t2)

theorem tconvOpt2_unfold {Γ : Type u} {rk : Γ → Nat}
    (t1 t2 : Option (RTree Γ rk)) :
    tconvOpt2 t1 t2 =
      RTree.node (pair2F (optRoot t1) (optRoot t2))
        (fun j => tconvOpt2 (optChild t1 j.val) (optChild t2 j.val)) := by
  dsimp only [tconvOpt2]
  rw [tconv_unfold]
  refine RTree.node_congr ?_ (fun j => ?_)
  · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  · congr 1; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Bottom-up run criterion for `tconvOpt2 t1 t2` in terms of `step2`. -/
theorem SyncDTA.runAt_tconvOpt2_iff {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (t1 t2 : Option (RTree Γ rk)) (q : Q) :
    M.RunAt (tconvOpt2 t1 t2) q ↔
      ∃ qs : Fin (pairRk rk (optRoot t1) (optRoot t2)) → Q,
        (∀ j : Fin (pairRk rk (optRoot t1) (optRoot t2)),
          M.RunAt (tconvOpt2 (optChild t1 j.val) (optChild t2 j.val)) (qs j)) ∧
        M.step2 (optRoot t1) (optRoot t2) qs q := by
  rw [tconvOpt2_unfold]
  constructor
  · rintro ⟨qs, hch, hstep⟩
    refine ⟨fun j => qs ⟨j.val, by rw [tupleRk_pair2F]; exact j.isLt⟩, fun j => hch _, ?_⟩
    dsimp only [SyncDTA.step2, castPairChildren]
    exact hstep
  · rintro ⟨qs, hch, hstep⟩
    refine ⟨castPairChildren qs, fun j => hch ⟨j.val, by rw [← tupleRk_pair2F]; exact j.isLt⟩, hstep⟩

theorem tconvFull_pair2F {Γ : Type u} {rk : Γ → Nat} (t1 t2 : RTree Γ rk) :
    tconvFull (pair2F t1 t2) = tconvOpt2 (some t1) (some t2) := by
  dsimp only [tconvFull, tconvOpt2]
  congr 1; funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-! ## 2. Ranked-Tree Comb Generators and Arbitrary-Rank Comb Encodings -/

/-- A single finite comb layer over arbitrary ranked alphabet `(Γ, rk)`:
    each internal node carries `(a, b) ∈ (Option Γ)^2` of rank `pairRk rk a b`,
    and `#` marks a context hole where the next layer attaches. -/
inductive LayerTree (Γ : Type u) (rk : Γ → Nat) : Type u where
  | hash : LayerTree Γ rk
  | node (a b : Option Γ) (ch : Fin (pairRk rk a b) → LayerTree Γ rk) : LayerTree Γ rk

def LayerTree.noA {Γ : Type u} {rk : Γ → Nat} : LayerTree Γ rk → Prop
  | .hash => True
  | .node a _ ch => a = none ∧ ∀ j, (ch j).noA

def LayerTree.noB {Γ : Type u} {rk : Γ → Nat} : LayerTree Γ rk → Prop
  | .hash => False
  | .node _ b ch => b = none ∧ ∀ j, (ch j).noB

def LayerTree.hasA {Γ : Type u} {rk : Γ → Nat} : LayerTree Γ rk → Prop
  | .hash => False
  | .node a _ _ => a ≠ none

def LayerTree.hasBOrHash {Γ : Type u} {rk : Γ → Nat} : LayerTree Γ rk → Prop
  | .hash => True
  | .node _ b _ => b ≠ none

/-- Structural well-formedness of a comb layer tree `L`. -/
def LayerTree.Valid {Γ : Type u} {rk : Γ → Nat} : LayerTree Γ rk → Prop
  | .hash => True
  | .node a b ch =>
    (a ≠ none ∨ b ≠ none) ∧
    (∀ j : Fin (pairRk rk a b),
      (if j.val < optRk rk a then (ch j).hasA else (ch j).noA) ∧
      (if j.val < optRk rk b then (ch j).hasBOrHash else (ch j).noB) ∧
      (ch j).Valid)

def LayerTree.hasHash {Γ : Type u} {rk : Γ → Nat} : LayerTree Γ rk → Prop
  | .hash => True
  | .node _ _ ch => ∃ j, (ch j).hasHash

/-- `L.hasHashPath cur target` holds iff `target` is the path of some `#`-leaf in `L` rooted at `cur`. -/
def LayerTree.hasHashPath {Γ : Type u} {rk : Γ → Nat} :
    LayerTree Γ rk → List Nat → List Nat → Prop
  | .hash, cur, target => cur = target
  | .node _ _ ch, cur, target => ∃ j, (ch j).hasHashPath (cur ++ [j.val]) target

theorem LayerTree.noA_not_hasA {Γ : Type u} {rk : Γ → Nat} :
    ∀ {T : LayerTree Γ rk}, T.noA → ¬ T.hasA
  | .hash, _, h => h
  | .node _ _ _, ⟨ha, _⟩, h => h ha

theorem LayerTree.noB_not_hasBOrHash {Γ : Type u} {rk : Γ → Nat} :
    ∀ {T : LayerTree Γ rk}, T.noB → ¬ T.hasBOrHash
  | .hash, h, _ => h
  | .node _ _ _, ⟨hb, _⟩, h => h hb

/-- Extract the definite `RTree` on track 1 (`a`) when `L.hasA`. -/
def LayerTree.extractA {Γ : Type u} {rk : Γ → Nat} :
    (L : LayerTree Γ rk) → L.Valid → L.hasA → RTree Γ rk
  | .hash, _, hA => False.elim hA
  | .node none _ _, _, hA => False.elim (hA rfl)
  | .node (some a') b ch, hV, _ =>
    RTree.node a' fun j =>
      let j' : Fin (pairRk rk (some a') b) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_left _ _)⟩
      have hch := hV.2 j'
      have hchA : (ch j').hasA := by simpa [j', optRk, j.isLt] using hch.1
      (ch j').extractA hch.2.2 hchA

/-- Extract the definite `RTree` on track 2 (`b`), grafting `repl path` at `#`, when `L.hasBOrHash`. -/
def LayerTree.graftB {Γ : Type u} {rk : Γ → Nat} :
    (L : LayerTree Γ rk) → L.Valid → L.hasBOrHash → (List Nat → RTree Γ rk) → List Nat → RTree Γ rk
  | .hash, _, _, repl, path => repl path
  | .node _ none _, _, hB, _, _ => False.elim (hB rfl)
  | .node a (some b') ch, hV, _, repl, path =>
    RTree.node b' fun j =>
      let j' : Fin (pairRk rk a (some b')) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_right _ _)⟩
      have hch := hV.2 j'
      have hchB : (ch j').hasBOrHash := by simpa [j', optRk, j.isLt] using hch.2.1
      (ch j').graftB hch.2.2 hchB repl (path ++ [j.val])

/-- Optional track-1 extraction `optA`. -/
noncomputable def LayerTree.optA {Γ : Type u} {rk : Γ → Nat}
    (L : LayerTree Γ rk) (hV : L.Valid) : Option (RTree Γ rk) :=
  if h : L.hasA then some (L.extractA hV h) else none

/-- Optional track-2 extraction `optB`. -/
noncomputable def LayerTree.optB {Γ : Type u} {rk : Γ → Nat}
    (L : LayerTree Γ rk) (hV : L.Valid) (repl : List Nat → RTree Γ rk) (path : List Nat) :
    Option (RTree Γ rk) :=
  if h : L.hasBOrHash then some (L.graftB hV h repl path) else none

theorem LayerTree.optA_eq_some_extractA {Γ : Type u} {rk : Γ → Nat}
    (L : LayerTree Γ rk) (hV : L.Valid) (hA : L.hasA) :
    L.optA hV = some (L.extractA hV hA) := dite_eq_left hA

theorem LayerTree.optB_eq_some_graftB {Γ : Type u} {rk : Γ → Nat}
    (L : LayerTree Γ rk) (hV : L.Valid) (hB : L.hasBOrHash)
    (repl : List Nat → RTree Γ rk) (path : List Nat) :
    L.optB hV repl path = some (L.graftB hV hB repl path) := dite_eq_left hB

theorem LayerTree.optRoot_optA {Γ : Type u} {rk : Γ → Nat} :
    ∀ (L : LayerTree Γ rk) (hV : L.Valid),
      optRoot (L.optA hV) = match L with | .hash => none | .node a _ _ => a
  | .hash, hV => by
    dsimp only [LayerTree.optA]; rw [dite_eq_right (show ¬ LayerTree.hash.hasA from id)]; rfl
  | .node none b ch, hV => by
    dsimp only [LayerTree.optA]
    rw [dite_eq_right (show ¬ (LayerTree.node none b ch).hasA from fun h => h rfl)]; rfl
  | .node (some a') b ch, hV => by
    dsimp only [LayerTree.optA]
    rw [dite_eq_left (show (LayerTree.node (some a') b ch).hasA from Option.some_ne_none _)]; rfl

theorem LayerTree.optRoot_optB {Γ : Type u} {rk : Γ → Nat} :
    ∀ (L : LayerTree Γ rk) (hV : L.Valid) (repl : List Nat → RTree Γ rk) (path : List Nat),
      optRoot (L.optB hV repl path) =
        match L with | .hash => some (repl path).label | .node _ b _ => b
  | .hash, hV, repl, path => by
    dsimp only [LayerTree.optB]; rw [dite_eq_left (show LayerTree.hash.hasBOrHash from trivial)]
    dsimp only [LayerTree.graftB, optRoot]; cases repl path; rfl
  | .node a none ch, hV, _, _ => by
    dsimp only [LayerTree.optB]
    rw [dite_eq_right (show ¬ (LayerTree.node a none ch).hasBOrHash from fun h => h rfl)]; rfl
  | .node a (some b') ch, hV, _, _ => by
    dsimp only [LayerTree.optB]
    rw [dite_eq_left (show (LayerTree.node a (some b') ch).hasBOrHash from Option.some_ne_none _)]; rfl

theorem LayerTree.optChild_optA {Γ : Type u} {rk : Γ → Nat}
    (a b : Option Γ) (ch : Fin (pairRk rk a b) → LayerTree Γ rk)
    (hV : (LayerTree.node a b ch).Valid) (j : Fin (pairRk rk a b)) :
    optChild ((LayerTree.node a b ch).optA hV) j.val = (ch j).optA (hV.2 j).2.2 := by
  cases a with
  | none =>
    have hnotA : ¬ (ch j).hasA := LayerTree.noA_not_hasA (by simpa [optRk] using (hV.2 j).1)
    dsimp only [LayerTree.optA]
    rw [dite_eq_right (show ¬ (LayerTree.node none b ch).hasA from fun h => h rfl),
        dite_eq_right hnotA]; rfl
  | some a' =>
    dsimp only [LayerTree.optA]
    rw [dite_eq_left (show (LayerTree.node (some a') b ch).hasA from Option.some_ne_none _)]
    dsimp only [LayerTree.extractA, optChild]
    by_cases hj : j.val < rk a'
    · have hchA : (ch j).hasA := by simpa [optRk, hj] using (hV.2 j).1
      rw [dite_eq_left hj, dite_eq_left hchA]
    · have hnotA : ¬ (ch j).hasA := LayerTree.noA_not_hasA (by simpa [optRk, hj] using (hV.2 j).1)
      rw [dite_eq_right hj, dite_eq_right hnotA]

theorem LayerTree.optChild_optB {Γ : Type u} {rk : Γ → Nat}
    (a b : Option Γ) (ch : Fin (pairRk rk a b) → LayerTree Γ rk)
    (hV : (LayerTree.node a b ch).Valid) (repl : List Nat → RTree Γ rk) (path : List Nat)
    (j : Fin (pairRk rk a b)) :
    optChild ((LayerTree.node a b ch).optB hV repl path) j.val =
      (ch j).optB (hV.2 j).2.2 repl (path ++ [j.val]) := by
  cases b with
  | none =>
    have hnotB : ¬ (ch j).hasBOrHash := LayerTree.noB_not_hasBOrHash (by simpa [optRk] using (hV.2 j).2.1)
    dsimp only [LayerTree.optB]
    rw [dite_eq_right (show ¬ (LayerTree.node a none ch).hasBOrHash from fun h => h rfl),
        dite_eq_right hnotB]; rfl
  | some b' =>
    dsimp only [LayerTree.optB]
    rw [dite_eq_left (show (LayerTree.node a (some b') ch).hasBOrHash from Option.some_ne_none _)]
    dsimp only [LayerTree.graftB, optChild]
    by_cases hj : j.val < rk b'
    · have hchB : (ch j).hasBOrHash := by simpa [optRk, hj] using (hV.2 j).2.1
      rw [dite_eq_left hj, dite_eq_left hchB]
    · have hnotB : ¬ (ch j).hasBOrHash := LayerTree.noB_not_hasBOrHash (by simpa [optRk, hj] using (hV.2 j).2.1)
      rw [dite_eq_right hj, dite_eq_right hnotB]

/-- An infinite ranked-tree comb generator: at every `#`-depth `k` and `#`-leaf path `p`,
    `layer k p` is a valid non-hash `LayerTree` with both tracks active (`hasA`, `hasB`)
    and containing at least one `#`-leaf (`hasHash`). -/
structure CombGen (Γ : Type u) (rk : Γ → Nat) where
  layer : Nat → List Nat → LayerTree Γ rk
  valid : ∀ k p, (layer k p).Valid
  hasA : ∀ k p, (layer k p).hasA
  hasB : ∀ k p, (layer k p).hasBOrHash
  notHash : ∀ k p, layer k p ≠ .hash
  hasHash : ∀ k p, (layer k p).hasHash

def CombGen.treeAt {Γ : Type u} {rk : Γ → Nat} (C : CombGen Γ rk) :
    Nat → List Nat → Nat → RTree Γ rk
  | k, p, 0 => (C.layer k p).extractA (C.valid k p) (C.hasA k p)
  | k, p, n + 1 =>
    (C.layer k p).graftB (C.valid k p) (C.hasB k p) (fun q => C.treeAt (k + 1) q n) p

def CombGen.tree {Γ : Type u} {rk : Γ → Nat} (C : CombGen Γ rk) (j : Nat) : RTree Γ rk :=
  C.treeAt 0 [] j

/-- Reachable `#`-leaf positions `(k, p)` of a comb generator `C` starting from the root `(0, [])`. -/
def CombGen.Reachable {Γ : Type u} {rk : Γ → Nat} (C : CombGen Γ rk) : Nat → List Nat → Prop
  | 0, p => p = []
  | k + 1, q => ∃ p, C.Reachable k p ∧ (C.layer k p).hasHashPath p q

/-- Membership of a node path `r : List Nat` in `dom(t)`. -/
def RTree.hasPos {Γ : Type u} {rk : Γ → Nat} : RTree Γ rk → List Nat → Prop
  | _, [] => True
  | .node a ch, j :: rest => ∃ h : j < rk a, (ch ⟨j, h⟩).hasPos rest

def optHasPos {Γ : Type u} {rk : Γ → Nat} : Option (RTree Γ rk) → List Nat → Prop
  | none, _ => False
  | some t, r => t.hasPos r

theorem optHasPos_cons {Γ : Type u} {rk : Γ → Nat} (o : Option (RTree Γ rk)) (j : Nat) (r : List Nat) :
    optHasPos o (j :: r) ↔ optHasPos (optChild o j) r := by
  cases o with
  | none => simp [optHasPos, optChild]
  | some t =>
    cases t with
    | node a ch =>
      simp only [optHasPos, RTree.hasPos, optChild]
      by_cases h : j < rk a
      · simp [h]
      · simp [h]

/-- Every `#`-leaf in `L` provides a path `r` present in `optB` and absent in `optA`. -/
theorem LayerTree.hash_separates_optA_optB {Γ : Type u} {rk : Γ → Nat} :
    ∀ (L : LayerTree Γ rk) (hV : L.Valid) (_hH : L.hasHash)
      (repl : List Nat → RTree Γ rk) (path : List Nat),
      ∃ r : List Nat, optHasPos (L.optB hV repl path) r ∧ ¬ optHasPos (L.optA hV) r
  | .hash, hV, _, repl, path => by
    refine ⟨[], ?_, ?_⟩
    · rw [LayerTree.optB_eq_some_graftB .hash hV trivial repl path]
      dsimp only [optHasPos, LayerTree.graftB]; cases repl path; trivial
    · dsimp only [LayerTree.optA]; rw [dite_eq_right (show ¬ LayerTree.hash.hasA from id)]; exact id
  | .node a b ch, hV, ⟨j, hjH⟩, repl, path => by
    rcases LayerTree.hash_separates_optA_optB (ch j) (hV.2 j).2.2 hjH repl (path ++ [j.val]) with
      ⟨r, hrB, hrA⟩
    refine ⟨j.val :: r, ?_, ?_⟩
    · rw [optHasPos_cons, LayerTree.optChild_optB]; exact hrB
    · rw [optHasPos_cons, LayerTree.optChild_optA]; exact hrA

/-- `optB` is injective on `repl` whenever `L` contains a `#`-leaf. -/
theorem LayerTree.optB_ne_of_ne {Γ : Type u} {rk : Γ → Nat} :
    ∀ (L : LayerTree Γ rk) (hV : L.Valid) (_hH : L.hasHash)
      (f g : List Nat → RTree Γ rk) (path : List Nat),
      (∀ q, f q ≠ g q) → L.optB hV f path ≠ L.optB hV g path
  | .hash, hV, _, f, g, path, hfg => fun heq => by
    rw [LayerTree.optB_eq_some_graftB .hash hV trivial f path,
        LayerTree.optB_eq_some_graftB .hash hV trivial g path] at heq
    exact hfg path (Option.some.inj heq)
  | .node a b ch, hV, ⟨j, hjH⟩, f, g, path, hfg => fun heq => by
    have hch := congrArg (fun o => optChild o j.val) heq
    rw [LayerTree.optChild_optB, LayerTree.optChild_optB] at hch
    exact LayerTree.optB_ne_of_ne (ch j) (hV.2 j).2.2 hjH f g (path ++ [j.val]) hfg hch

theorem CombGen.treeAt_ne_of_lt {Γ : Type u} {rk : Γ → Nat} (C : CombGen Γ rk) :
    ∀ {k p i j}, i < j → C.treeAt k p i ≠ C.treeAt k p j := by
  intro k p i
  induction i generalizing k p with
  | zero =>
    intro j hj
    cases j with
    | zero => omega
    | succ j' =>
      rcases LayerTree.hash_separates_optA_optB (C.layer k p) (C.valid k p) (C.hasHash k p)
        (fun q => C.treeAt (k + 1) q j') p with ⟨r, hrB, hrA⟩
      rw [LayerTree.optB_eq_some_graftB _ _ (C.hasB k p)] at hrB
      rw [LayerTree.optA_eq_some_extractA _ _ (C.hasA k p)] at hrA
      intro heq
      dsimp only [CombGen.treeAt] at heq
      exact hrA (by dsimp only [optHasPos] at hrB ⊢; rw [heq]; exact hrB)
  | succ i' ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j' =>
      intro heq
      have hopt : (C.layer k p).optB (C.valid k p) (fun q => C.treeAt (k + 1) q i') p =
                  (C.layer k p).optB (C.valid k p) (fun q => C.treeAt (k + 1) q j') p := by
        rw [LayerTree.optB_eq_some_graftB _ _ (C.hasB k p),
            LayerTree.optB_eq_some_graftB _ _ (C.hasB k p)]
        exact congrArg some heq
      exact LayerTree.optB_ne_of_ne (C.layer k p) (C.valid k p) (C.hasHash k p) _ _ p
        (fun q => ih (Nat.lt_of_succ_lt_succ hj)) hopt

theorem CombGen.tree_injective {Γ : Type u} {rk : Γ → Nat} (C : CombGen Γ rk) :
    ∀ {i j}, i ≠ j → C.tree i ≠ C.tree j := by
  intro i j hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact C.treeAt_ne_of_lt h
  · exact fun heq => C.treeAt_ne_of_lt h heq.symm

/-! ## 3. Ranked-Tree Comb-NBTA (Appendix A.5 — Arbitrary Unbounded Rank) -/

/-- State space of the ranked-tree comb-NBTA: `4`-tuples over `Q_⊥ = Option Q` (`none = ⊥`). -/
abbrev CombState (Q : Type v) := Option Q × Option Q × Option Q × Option Q

/-- Single component step of `M` lifted to `Option Q` with **inert `⊥` (`none`)**:
    - `none` has ONE single deterministic transition `none → (none, ..., none)` (zero `|Q|^{r_max}` blowup!).
    - `some q'` executes an existing transition of `M.step2 x y` on the first `pairRk rk x y` children
      and pads slots `j ≥ pairRk rk x y` with `none`. -/
def CompStep {Γ : Type u} {rk : Γ → Nat} {Q : Type v} (M : SyncDTA Γ rk Q)
    (x y : Option Γ) {r : Nat} (_hle : pairRk rk x y ≤ r)
    (q : Option Q) (qs : Fin r → Option Q) : Prop :=
  match q with
  | none => ∀ j : Fin r, qs j = none
  | some q' =>
    ∃ sub : Fin (pairRk rk x y) → Q,
      M.step2 x y sub q' ∧
      ∀ j : Fin r,
        if h : j.val < pairRk rk x y then qs j = some (sub ⟨j.val, h⟩) else qs j = none

/-- One `r`-ary symbol transition of `combNBTA M` on `(a, b) ∈ Γ_⋄^2`,
    sending ALL `r = pairRk rk a b` children simultaneously (requiring an active second component
    `st.2.1 = some _`, which fixes `(a, b)` and holds invariantly at every reachable comb node). -/
def CombNodeStep {Γ : Type u} {rk : Γ → Nat} {Q : Type v} (M : SyncDTA Γ rk Q)
    (a b : Option Γ) (st : CombState Q) (ch : Fin (pairRk rk a b) → CombState Q) : Prop :=
  have hbb : pairRk rk b b ≤ pairRk rk a b := by dsimp only [pairRk]; omega
  have hab : pairRk rk a b ≤ pairRk rk a b := Nat.le_refl _
  have hnb : pairRk rk none b ≤ pairRk rk a b := by dsimp only [pairRk, optRk]; omega
  have hna : pairRk rk none a ≤ pairRk rk a b := by dsimp only [pairRk, optRk]; omega
  st.2.1.isSome = true ∧
  CompStep M b b hbb st.1 (fun j => (ch j).1) ∧
  CompStep M a b hab st.2.1 (fun j => (ch j).2.1) ∧
  CompStep M none b hnb st.2.2.1 (fun j => (ch j).2.2.1) ∧
  CompStep M none a hna st.2.2.2 (fun j => (ch j).2.2.2)

/-- Explicit `#`-transition of `combNBTA M`:
    - First-`#` (layer 0 → 1): `(some p, some q, none, none) --#--> (some p, some p, some q, some q)`.
    - Subsequent-`#` (layer `k → k+1`): `(some p, some q, some q, none) --#--> (some p, some p, some q, some q)`. -/
def CombHashStep {Q : Type v} (st st' : CombState Q) : Prop :=
  ∃ p q : Q,
    (st = (some p, some q, none, none) ∨ st = (some p, some q, some q, none)) ∧
    st' = (some p, some p, some q, some q)

/-- Top-down run of `combNBTA M` inside a single comb layer `L : LayerTree Γ rk`. -/
def CombLayerRun {Γ : Type u} {rk : Γ → Nat} {Q : Type v} (M : SyncDTA Γ rk Q) :
    LayerTree Γ rk → CombState Q → List Nat → (List Nat → CombState Q → Prop) → Prop
  | .hash, st, path, cont => ∃ st', CombHashStep st st' ∧ cont path st'
  | .node a b ch, st, path, cont =>
    ∃ chSt : Fin (pairRk rk a b) → CombState Q,
      CombNodeStep M a b st chSt ∧
      ∀ j, CombLayerRun M (ch j) (chSt j) (path ++ [j.val]) cont

/-- Full acceptance of an infinite comb generator `C : CombGen Γ rk` by `combNBTA M`
    (verified over all reachable `#`-leaf coordinates starting from root `(0, [])`). -/
def CombNBTAAccepts {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (C : CombGen Γ rk) : Prop :=
  ∃ (qF : Q) (S : Nat → List Nat → CombState Q),
    M.acc qF ∧
    S 0 [] = (some qF, some qF, none, none) ∧
    ∀ k p, C.Reachable k p → CombLayerRun M (C.layer k p) (S k p) p (fun q st' => st' = S (k + 1) q)

/-! ## 4. Explicit Polynomial Size Bounds (Zero `r_max`-Exponential Blowup) -/

theorem length_flatMap_const {α : Type u} {β : Type v} (xs : List α) (f : α → List β) (c : Nat)
    (hf : ∀ x, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, List.length_append, hf x, ih, Nat.succ_mul, Nat.add_comm]

/-- Explicit enumeration of all states in `CombState Q`: exact count `(|Q| + 1)^4`. -/
def combStateList {Q : Type v} [FinType Q] : List (CombState Q) :=
  let opts := none :: (FinType.elems (α := Q)).map some
  opts.flatMap fun s1 =>
    opts.flatMap fun s2 =>
      opts.flatMap fun s3 =>
        opts.map fun s4 => (s1, s2, s3, s4)

theorem combStateList_length {Q : Type v} [FinType Q] :
    (combStateList (Q := Q)).length = ((FinType.elems (α := Q)).length + 1) ^ 4 := by
  dsimp only [combStateList]
  let opts := none :: (FinType.elems (α := Q)).map some
  have hlen : opts.length = (FinType.elems (α := Q)).length + 1 := by simp [opts]
  change (opts.flatMap fun s1 => opts.flatMap fun s2 => opts.flatMap fun s3 => opts.map fun s4 => (s1, s2, s3, s4)).length = _
  rw [length_flatMap_const opts _ (opts.length * (opts.length * opts.length)) (fun _ =>
    length_flatMap_const opts _ (opts.length * opts.length) (fun _ =>
      length_flatMap_const opts _ opts.length (fun _ => by simp)))]
  rw [hlen]
  generalize (FinType.elems (α := Q)).length + 1 = n
  have hpow : n ^ 4 = n * n * n * n := by simp [Nat.pow_succ, Nat.pow_zero]
  rw [hpow, Nat.mul_assoc, Nat.mul_assoc]

theorem combStateList_complete {Q : Type v} [FinType Q] (st : CombState Q) :
    st ∈ combStateList := by
  rcases st with ⟨s1, s2, s3, s4⟩
  have hmem : ∀ s : Option Q, s ∈ (none :: (FinType.elems (α := Q)).map some) := fun s => by
    cases s with
    | none => simp
    | some q => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, FinType.complete q, rfl⟩)
  dsimp only [combStateList]
  rw [List.mem_flatMap]; refine ⟨s1, hmem s1, ?_⟩
  rw [List.mem_flatMap]; refine ⟨s2, hmem s2, ?_⟩
  rw [List.mem_flatMap]; refine ⟨s3, hmem s3, ?_⟩
  exact List.mem_map.mpr ⟨s4, hmem s4, rfl⟩

theorem combStateList_nodup {Q : Type v} [FinType Q] :
    (combStateList (Q := Q)).Nodup := by
  have hOpts : (none :: (FinType.elems (α := Q)).map some).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun h => ?_, nodup_map_of_inj (fun _ _ heq => Option.some.inj heq) FinType.nodup⟩
    rcases List.mem_map.mp h with ⟨_, _, hne⟩; cases hne
  dsimp only [combStateList]
  refine nodup_flatMap_of_disj (fun s1 =>
    nodup_flatMap_of_disj (fun s2 =>
      nodup_flatMap_of_disj (fun s3 =>
        nodup_map_of_inj (fun _ _ heq => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2) hOpts)
        (fun a b hne _ h1 h2 => by
          rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp h2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1.symm) hOpts)
      (fun a b hne _ h1 h2 => by
        rcases List.mem_flatMap.mp h1 with ⟨_, _, h1'⟩; rcases List.mem_map.mp h1' with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp h2 with ⟨_, _, h2'⟩; rcases List.mem_map.mp h2' with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm) hOpts)
    (fun a b hne _ h1 h2 => by
      rcases List.mem_flatMap.mp h1 with ⟨_, _, h1'⟩; rcases List.mem_flatMap.mp h1' with ⟨_, _, h1''⟩
      rcases List.mem_map.mp h1'' with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp h2 with ⟨_, _, h2'⟩; rcases List.mem_flatMap.mp h2' with ⟨_, _, h2''⟩
      rcases List.mem_map.mp h2'' with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm) hOpts

/-- Explicit finite enumeration of all `#`-transitions of `combNBTA M` (exact size `2 * |Q|^2`). -/
def combHashTransList {Q : Type v} [FinType Q] : List (CombState Q × CombState Q) :=
  (FinType.elems (α := Q)).flatMap fun p =>
    (FinType.elems (α := Q)).flatMap fun q =>
      [ ((some p, some q, none, none), (some p, some p, some q, some q)),
        ((some p, some q, some q, none), (some p, some p, some q, some q)) ]

theorem combHashTransList_length {Q : Type v} [FinType Q] :
    (combHashTransList (Q := Q)).length = 2 * (FinType.elems (α := Q)).length ^ 2 := by
  dsimp only [combHashTransList]
  rw [length_flatMap_const _ _ ((FinType.elems (α := Q)).length * 2) (fun _ =>
    length_flatMap_const _ _ 2 (fun _ => rfl))]
  generalize (FinType.elems (α := Q)).length = n
  rw [Nat.pow_two]
  calc n * (n * 2) = (n * n) * 2 := (Nat.mul_assoc n n 2).symm
    _ = 2 * (n * n) := Nat.mul_comm _ _

theorem combHashTransList_complete {Q : Type v} [FinType Q] (st st' : CombState Q) :
    CombHashStep st st' → (st, st') ∈ combHashTransList := by
  rintro ⟨p, q, hst | hst, rfl⟩
  · subst hst
    dsimp only [combHashTransList]
    rw [List.mem_flatMap]; refine ⟨p, FinType.complete p, ?_⟩
    rw [List.mem_flatMap]; refine ⟨q, FinType.complete q, by simp⟩
  · subst hst
    dsimp only [combHashTransList]
    rw [List.mem_flatMap]; refine ⟨p, FinType.complete p, ?_⟩
    rw [List.mem_flatMap]; refine ⟨q, FinType.complete q, by simp⟩

theorem combHashTransList_nodup {Q : Type v} [FinType Q] :
    (combHashTransList (Q := Q)).Nodup := by
  dsimp only [combHashTransList]
  refine nodup_flatMap_of_disj (fun p =>
    nodup_flatMap_of_disj (fun q => by simp)
      (fun q1 q2 hne _ h1 h2 => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with heq | heq <;>
          (have hq := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).1).2).1; exact hne (Option.some.inj hq)))
      FinType.nodup)
    (fun p1 p2 hne _ h1 h2 => by
      rcases List.mem_flatMap.mp h1 with ⟨_, _, h1'⟩
      rcases List.mem_flatMap.mp h2 with ⟨_, _, h2'⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1' h2'
      rcases h1' with rfl | rfl <;> rcases h2' with heq | heq <;>
        (have hp := (Prod.mk.inj (Prod.mk.inj heq).1).1; exact hne (Option.some.inj hp)))
    FinType.nodup

/-- Explicit finite enumeration of all symbol-transition 4-tuples from `Δ` with active 2nd component
    (`none` = single inert `⊥`-transition on components 1, 3, 4; active `t2 ∈ Δ` on component 2
    uniquely fixes `(a, b)`): exact size `|Δ| · (|Δ| + 1)^3 ≤ (|Δ| + 1)^4`, **independent of `r_max`**! -/
def combNodeTransList {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (Δ : List (DTATrans Γ rk Q)) :
    List (Option (DTATrans Γ rk Q) × DTATrans Γ rk Q ×
          Option (DTATrans Γ rk Q) × Option (DTATrans Γ rk Q)) :=
  let opts := none :: Δ.map some
  opts.flatMap fun t1 =>
    Δ.flatMap fun t2 =>
      opts.flatMap fun t3 =>
        opts.map fun t4 => (t1, t2, t3, t4)

theorem combNodeTransList_length {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (Δ : List (DTATrans Γ rk Q)) :
    (combNodeTransList Δ).length = Δ.length * (Δ.length + 1) ^ 3 := by
  dsimp only [combNodeTransList]
  let opts := none :: Δ.map some
  have hlen : opts.length = Δ.length + 1 := by simp [opts]
  change (opts.flatMap fun t1 => Δ.flatMap fun t2 => opts.flatMap fun t3 => opts.map fun t4 => (t1, t2, t3, t4)).length = _
  rw [length_flatMap_const opts _ (Δ.length * (opts.length * opts.length)) (fun _ =>
    length_flatMap_const Δ _ (opts.length * opts.length) (fun _ =>
      length_flatMap_const opts _ opts.length (fun _ => by simp)))]
  rw [hlen]
  generalize Δ.length = d
  have hpow : (d + 1) ^ 3 = (d + 1) * ((d + 1) * (d + 1)) := by
    simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  rw [hpow]
  calc (d + 1) * (d * ((d + 1) * (d + 1)))
      = ((d + 1) * d) * ((d + 1) * (d + 1)) := (Nat.mul_assoc _ _ _).symm
    _ = (d * (d + 1)) * ((d + 1) * (d + 1)) := by rw [Nat.mul_comm (d + 1) d]
    _ = d * ((d + 1) * ((d + 1) * (d + 1))) := Nat.mul_assoc _ _ _

theorem combNodeTransList_length_le {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (Δ : List (DTATrans Γ rk Q)) :
    (combNodeTransList Δ).length ≤ (Δ.length + 1) ^ 4 := by
  rw [combNodeTransList_length]
  have hpow : (Δ.length + 1) ^ 4 = (Δ.length + 1) * (Δ.length + 1) ^ 3 := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem combNodeTransList_nodup {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    {Δ : List (DTATrans Γ rk Q)} (hnd : Δ.Nodup) :
    (combNodeTransList Δ).Nodup := by
  have hOpts : (none :: Δ.map some).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun h => ?_, nodup_map_of_inj (fun _ _ heq => Option.some.inj heq) hnd⟩
    rcases List.mem_map.mp h with ⟨_, _, hne⟩; cases hne
  dsimp only [combNodeTransList]
  refine nodup_flatMap_of_disj (fun t1 =>
    nodup_flatMap_of_disj (fun t2 =>
      nodup_flatMap_of_disj (fun t3 =>
        nodup_map_of_inj (fun _ _ heq => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2) hOpts)
        (fun a b hne _ h1 h2 => by
          rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp h2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1.symm) hOpts)
      (fun a b hne _ h1 h2 => by
        rcases List.mem_flatMap.mp h1 with ⟨_, _, h1'⟩; rcases List.mem_map.mp h1' with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp h2 with ⟨_, _, h2'⟩; rcases List.mem_map.mp h2' with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm) hnd)
    (fun a b hne _ h1 h2 => by
      rcases List.mem_flatMap.mp h1 with ⟨_, _, h1'⟩; rcases List.mem_flatMap.mp h1' with ⟨_, _, h1''⟩
      rcases List.mem_map.mp h1'' with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp h2 with ⟨_, _, h2'⟩; rcases List.mem_flatMap.mp h2' with ⟨_, _, h2''⟩
      rcases List.mem_map.mp h2'' with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm) hOpts

/-- Component-level correspondence between an optional `DTATrans` record and `(q, qs)`. -/
def CompTransMatches {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (x y : Option Γ) {r : Nat}
    (ot : Option (DTATrans Γ rk Q)) (q : Option Q) (qs : Fin r → Option Q) : Prop :=
  match ot with
  | none => q = none ∧ ∀ j : Fin r, qs j = none
  | some tr =>
    tr.a = x ∧ tr.b = y ∧ q = some tr.target ∧
    ∀ j : Fin r,
      if h : j.val < pairRk rk tr.a tr.b then
        qs j = some (tr.children ⟨j.val, h⟩)
      else qs j = none

/-- Full 4-component correspondence between a transition tuple `t ∈ combNodeTransList Δ`
    and a valid symbol transition `(a, b, st, ch)` of `combNBTA M`. -/
def CombTransMatches {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (t : Option (DTATrans Γ rk Q) × DTATrans Γ rk Q ×
         Option (DTATrans Γ rk Q) × Option (DTATrans Γ rk Q))
    (a b : Option Γ) (st : CombState Q) (ch : Fin (pairRk rk a b) → CombState Q) : Prop :=
  t.2.1.a = a ∧ t.2.1.b = b ∧
  CompTransMatches b b t.1 st.1 (fun j => (ch j).1) ∧
  CompTransMatches a b (some t.2.1) st.2.1 (fun j => (ch j).2.1) ∧
  CompTransMatches none b t.2.2.1 st.2.2.1 (fun j => (ch j).2.2.1) ∧
  CompTransMatches none a t.2.2.2 st.2.2.2 (fun j => (ch j).2.2.2)

/-- Every tuple `t` determines the symbol pair `(a, b)`, parent state `st`, and child state vector `ch` uniquely. -/
theorem combTransMatches_unique {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    {t : Option (DTATrans Γ rk Q) × DTATrans Γ rk Q ×
         Option (DTATrans Γ rk Q) × Option (DTATrans Γ rk Q)}
    {a1 b1 a2 b2 : Option Γ} {st1 st2 : CombState Q}
    {ch1 : Fin (pairRk rk a1 b1) → CombState Q}
    {ch2 : Fin (pairRk rk a2 b2) → CombState Q}
    (h1 : CombTransMatches t a1 b1 st1 ch1)
    (h2 : CombTransMatches t a2 b2 st2 ch2) :
    ∃ (_ha : a1 = a2) (_hb : b1 = b2),
      st1 = st2 ∧
      ∀ (j : Nat) (hj1 : j < pairRk rk a1 b1) (hj2 : j < pairRk rk a2 b2),
        ch1 ⟨j, hj1⟩ = ch2 ⟨j, hj2⟩ := by
  have ha : a1 = a2 := h1.1.symm.trans h2.1
  have hb : b1 = b2 := h1.2.1.symm.trans h2.2.1
  subst ha; subst hb
  have hcomp : ∀ {x y : Option Γ} {r : Nat} {ot : Option (DTATrans Γ rk Q)}
      {q1 q2 : Option Q} {qs1 qs2 : Fin r → Option Q},
      CompTransMatches x y ot q1 qs1 → CompTransMatches x y ot q2 qs2 →
      q1 = q2 ∧ ∀ j : Fin r, qs1 j = qs2 j := by
    intro x y r ot q1 q2 qs1 qs2 hm1 hm2
    cases ot with
    | none => exact ⟨hm1.1.trans hm2.1.symm, fun j => (hm1.2 j).trans (hm2.2 j).symm⟩
    | some tr =>
      refine ⟨hm1.2.2.1.trans hm2.2.2.1.symm, fun j => ?_⟩
      have hj1 := hm1.2.2.2 j; have hj2 := hm2.2.2.2 j
      by_cases h : j.val < pairRk rk tr.a tr.b
      · rw [dite_eq_left h] at hj1 hj2; exact hj1.trans hj2.symm
      · rw [dite_eq_right h] at hj1 hj2; exact hj1.trans hj2.symm
  rcases hcomp h1.2.2.1 h2.2.2.1 with ⟨hs1, hc1⟩
  rcases hcomp h1.2.2.2.1 h2.2.2.2.1 with ⟨hs2, hc2⟩
  rcases hcomp h1.2.2.2.2.1 h2.2.2.2.2.1 with ⟨hs3, hc3⟩
  rcases hcomp h1.2.2.2.2.2 h2.2.2.2.2.2 with ⟨hs4, hc4⟩
  refine ⟨rfl, rfl, ?_, fun j hj1 hj2 => ?_⟩
  · rcases st1 with ⟨p1, s1, q1, t1⟩; rcases st2 with ⟨p2, s2, q2, t2⟩
    simp only at hs1 hs2 hs3 hs4; subst hs1; subst hs2; subst hs3; subst hs4; rfl
  · have hEqJ : (⟨j, hj1⟩ : Fin (pairRk rk a1 b1)) = ⟨j, hj2⟩ := rfl
    rw [hEqJ]
    have h1j := hc1 ⟨j, hj2⟩; have h2j := hc2 ⟨j, hj2⟩
    have h3j := hc3 ⟨j, hj2⟩; have h4j := hc4 ⟨j, hj2⟩
    rcases hch1 : ch1 ⟨j, hj2⟩ with ⟨p1, s1, q1, t1⟩
    rcases hch2 : ch2 ⟨j, hj2⟩ with ⟨p2, s2, q2, t2⟩
    simp only [hch1, hch2] at h1j h2j h3j h4j
    subst h1j; subst h2j; subst h3j; subst h4j; rfl

/-- **Completeness of `combNodeTransList Δ`**: under any faithful enumeration `Δ` of `M.step2`,
    every valid `CombNodeStep M a b st ch` is matched by some tuple in `combNodeTransList Δ`. -/
theorem combNodeTransList_complete {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (Δ : List (DTATrans Γ rk Q))
    (hΔ : ∀ a b sub q, M.step2 a b sub q → ⟨a, b, sub, q⟩ ∈ Δ)
    {a b : Option Γ} {st : CombState Q} {ch : Fin (pairRk rk a b) → CombState Q}
    (hStep : CombNodeStep M a b st ch) :
    ∃ t ∈ combNodeTransList Δ, CombTransMatches t a b st ch := by
  rcases hStep with ⟨h2Some, hC1, hC2, hC3, hC4⟩
  have hcompEx : ∀ {x y : Option Γ} {r : Nat} {hle : pairRk rk x y ≤ r}
      {q : Option Q} {qs : Fin r → Option Q},
      CompStep M x y hle q qs →
      ∃ ot ∈ (none :: Δ.map some), CompTransMatches x y ot q qs := by
    intro x y r hle q qs hc
    cases q with
    | none => exact ⟨none, by simp, rfl, hc⟩
    | some q' =>
      rcases hc with ⟨sub, hst, hsub⟩
      exact ⟨some ⟨x, y, sub, q'⟩, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, hΔ x y sub q' hst, rfl⟩),
        rfl, rfl, rfl, hsub⟩
  rcases hcompEx hC1 with ⟨t1, ht1, hm1⟩
  cases hs2 : st.2.1 with
  | none => simp [hs2] at h2Some
  | some s2 =>
    rw [hs2] at hC2
    rcases hC2 with ⟨sub2, hst2, hsub2⟩
    let t2 : DTATrans Γ rk Q := ⟨a, b, sub2, s2⟩
    have ht2 : t2 ∈ Δ := hΔ a b sub2 s2 hst2
    have hm2 : CompTransMatches a b (some t2) st.2.1 (fun j => (ch j).2.1) :=
      ⟨rfl, rfl, hs2, hsub2⟩
    rcases hcompEx hC3 with ⟨t3, ht3, hm3⟩
    rcases hcompEx hC4 with ⟨t4, ht4, hm4⟩
    refine ⟨(t1, t2, t3, t4), ?_, rfl, rfl, hm1, hm2, hm3, hm4⟩
    dsimp only [combNodeTransList]
    rw [List.mem_flatMap]; refine ⟨t1, ht1, ?_⟩
    rw [List.mem_flatMap]; refine ⟨t2, ht2, ?_⟩
    rw [List.mem_flatMap]; refine ⟨t3, ht3, ?_⟩
    exact List.mem_map.mpr ⟨t4, ht4, rfl⟩

/-- **Soundness of `combNodeTransList Δ`**: every matched tuple in a sound list `Δ` yields
    a valid `CombNodeStep M a b st ch`. -/
theorem combNodeTransList_sound {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (Δ : List (DTATrans Γ rk Q))
    (hSound : ∀ tr ∈ Δ, M.step2 tr.a tr.b tr.children tr.target)
    {t : Option (DTATrans Γ rk Q) × DTATrans Γ rk Q ×
         Option (DTATrans Γ rk Q) × Option (DTATrans Γ rk Q)}
    (ht : t ∈ combNodeTransList Δ)
    {a b : Option Γ} {st : CombState Q} {ch : Fin (pairRk rk a b) → CombState Q}
    (hm : CombTransMatches t a b st ch) :
    CombNodeStep M a b st ch := by
  dsimp only [combNodeTransList] at ht
  rcases List.mem_flatMap.mp ht with ⟨t1, ht1, ht'⟩
  rcases List.mem_flatMap.mp ht' with ⟨t2, ht2, ht''⟩
  rcases List.mem_flatMap.mp ht'' with ⟨t3, ht3, ht'''⟩
  rcases List.mem_map.mp ht''' with ⟨t4, ht4, rfl⟩
  have hcompOk : ∀ {x y : Option Γ} {r : Nat} {hle : pairRk rk x y ≤ r}
      {ot : Option (DTATrans Γ rk Q)} {q : Option Q} {qs : Fin r → Option Q},
      ot ∈ (none :: Δ.map some) → CompTransMatches x y ot q qs →
      CompStep M x y hle q qs := by
    intro x y r hle ot q qs hot hmt
    cases ot with
    | none => rw [hmt.1]; exact hmt.2
    | some tr =>
      rcases hmt with ⟨hx, hy, hq, hsub⟩
      have htr : tr ∈ Δ := by
        rcases List.mem_cons.mp hot with h | h
        · cases h
        · rcases List.mem_map.mp h with ⟨tr', htr', heq⟩
          exact (Option.some.inj heq) ▸ htr'
      have hstep := hSound tr htr
      cases tr with
      | mk ta tb tsub ttgt =>
        dsimp only at hx hy hq hsub hstep
        subst hx; subst hy; rw [hq]
        exact ⟨tsub, hstep, hsub⟩
  rcases hm with ⟨ha, hb, hm1, hm2, hm3, hm4⟩
  refine ⟨by rw [hm2.2.2.1]; rfl, hcompOk ht1 hm1,
    hcompOk (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t2, ht2, rfl⟩)) hm2,
    hcompOk ht3 hm3, hcompOk ht4 hm4⟩

/-! ## 5. Soundness of `combNBTA M` for Arbitrary Unbounded Rank -/

/-- Layer-level soundness for all four comb components simultaneously. -/
theorem layerRun_sound {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) :
    ∀ (L : LayerTree Γ rk) (hV : L.Valid)
      (st : CombState Q) (path : List Nat) (cont : List Nat → CombState Q → Prop),
      CombLayerRun M L st path cont →
      (∀ (p : Q) (f1 f2 : List Nat → RTree Γ rk),
        L.hasBOrHash → st.1 = some p →
        (∀ q pH qH, L.hasHashPath path q → cont q (some pH, some pH, some qH, some qH) →
          M.RunAt (tconvOpt2 (some (f1 q)) (some (f2 q))) pH) →
        M.RunAt (tconvOpt2 (L.optB hV f1 path) (L.optB hV f2 path)) p) ∧
      (∀ (s : Q) (f : List Nat → RTree Γ rk),
        st.2.1 = some s →
        (∀ q pH qH, L.hasHashPath path q → cont q (some pH, some pH, some qH, some qH) →
          M.RunAt (tconvOpt2 none (some (f q))) qH) →
        M.RunAt (tconvOpt2 (L.optA hV) (L.optB hV f path)) s) ∧
      (∀ (q0 : Q) (f : List Nat → RTree Γ rk),
        L.hasBOrHash → st.2.2.1 = some q0 →
        (∀ q pH qH, L.hasHashPath path q → cont q (some pH, some pH, some qH, some qH) →
          M.RunAt (tconvOpt2 none (some (f q))) qH) →
        M.RunAt (tconvOpt2 none (L.optB hV f path)) q0) ∧
      (∀ (t0 : Q),
        L.hasA → st.2.2.2 = some t0 →
        M.RunAt (tconvOpt2 none (L.optA hV)) t0) := by
  intro L
  induction L with
  | hash =>
    intro hV st path cont hrun
    rcases hrun with ⟨st', ⟨pH, qH, hst | hst, rfl⟩, hcont⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro p f1 f2 _ hp hrec
        have hp' : p = pH := by simp [hst] at hp; exact hp.symm
        subst hp'
        rw [LayerTree.optB_eq_some_graftB .hash hV trivial f1 path,
            LayerTree.optB_eq_some_graftB .hash hV trivial f2 path]
        exact hrec path p qH rfl hcont
      · intro s f hs hrec
        have hs' : s = qH := by simp [hst] at hs; exact hs.symm
        subst hs'
        rw [show LayerTree.optA .hash hV = none from dite_eq_right id,
            LayerTree.optB_eq_some_graftB .hash hV trivial f path]
        exact hrec path pH s rfl hcont
      · intro q0 _ _ hq; simp [hst] at hq
      · intro _ hA; exact False.elim hA
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro p f1 f2 _ hp hrec
        have hp' : p = pH := by simp [hst] at hp; exact hp.symm
        subst hp'
        rw [LayerTree.optB_eq_some_graftB .hash hV trivial f1 path,
            LayerTree.optB_eq_some_graftB .hash hV trivial f2 path]
        exact hrec path p qH rfl hcont
      · intro s f hs hrec
        have hs' : s = qH := by simp [hst] at hs; exact hs.symm
        subst hs'
        rw [show LayerTree.optA .hash hV = none from dite_eq_right id,
            LayerTree.optB_eq_some_graftB .hash hV trivial f path]
        exact hrec path pH s rfl hcont
      · intro q0 f _ hq hrec
        have hq' : q0 = qH := by simp [hst] at hq; exact hq.symm
        subst hq'
        rw [LayerTree.optB_eq_some_graftB .hash hV trivial f path]
        exact hrec path pH q0 rfl hcont
      · intro _ hA; exact False.elim hA
  | node a b ch ih =>
    intro hV st path cont hrun
    rcases hrun with ⟨chSt, ⟨_, hC1, hC2, hC3, hC4⟩, hchRun⟩
    have hIH := fun j => ih j (hV.2 j).2.2 (chSt j) (path ++ [j.val]) cont (hchRun j)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p f1 f2 hB hp hrec
      rw [hp] at hC1
      rcases hC1 with ⟨sub, hstep, hsub⟩
      rw [SyncDTA.runAt_tconvOpt2_iff, LayerTree.optRoot_optB, LayerTree.optRoot_optB]
      refine ⟨sub, fun j => ?_, hstep⟩
      have hjlt : j.val < pairRk rk a b := Nat.lt_of_lt_of_le j.isLt (by dsimp only [pairRk]; omega)
      let j' : Fin (pairRk rk a b) := ⟨j.val, hjlt⟩
      rw [LayerTree.optChild_optB a b ch hV f1 path j',
          LayerTree.optChild_optB a b ch hV f2 path j']
      have hjb : j'.val < optRk rk b := by
        have h := j.isLt; dsimp only [pairRk] at h; exact Nat.max_self (optRk rk b) ▸ h
      have hchB : (ch j').hasBOrHash := by simpa [hjb] using (hV.2 j').2.1
      have hst1 : (chSt j').1 = some (sub j) := by have := hsub j'; simpa [j', j.isLt] using this
      exact (hIH j').1 (sub j) f1 f2 hchB hst1 (fun q pH qH hpth => hrec q pH qH ⟨j', hpth⟩)
    · intro s f hs hrec
      rw [hs] at hC2
      rcases hC2 with ⟨sub, hstep, hsub⟩
      rw [SyncDTA.runAt_tconvOpt2_iff, LayerTree.optRoot_optA, LayerTree.optRoot_optB]
      refine ⟨sub, fun j => ?_, hstep⟩
      rw [LayerTree.optChild_optA a b ch hV j, LayerTree.optChild_optB a b ch hV f path j]
      have hst2 : (chSt j).2.1 = some (sub j) := by have := hsub j; simpa [j.isLt] using this
      exact (hIH j).2.1 (sub j) f hst2 (fun q pH qH hpth => hrec q pH qH ⟨j, hpth⟩)
    · intro q0 f hB hq hrec
      rw [hq] at hC3
      rcases hC3 with ⟨sub, hstep, hsub⟩
      rw [SyncDTA.runAt_tconvOpt2_iff, show optRoot (none : Option (RTree Γ rk)) = none from rfl,
          LayerTree.optRoot_optB]
      refine ⟨sub, fun j => ?_, hstep⟩
      have hjlt : j.val < pairRk rk a b := Nat.lt_of_lt_of_le j.isLt (by dsimp only [pairRk, optRk]; omega)
      let j' : Fin (pairRk rk a b) := ⟨j.val, hjlt⟩
      rw [show optChild (none : Option (RTree Γ rk)) j.val = none from rfl,
          LayerTree.optChild_optB a b ch hV f path j']
      have hjb : j'.val < optRk rk b := by
        have h : j.val < pairRk rk none b := j.isLt
        dsimp only [pairRk, optRk] at h
        dsimp only [optRk, j']; omega
      have hchB : (ch j').hasBOrHash := by simpa [hjb] using (hV.2 j').2.1
      have hst3 : (chSt j').2.2.1 = some (sub j) := by have := hsub j'; simpa [j', j.isLt] using this
      exact (hIH j').2.2.1 (sub j) f hchB hst3 (fun q pH qH hpth => hrec q pH qH ⟨j', hpth⟩)
    · intro t0 hA ht
      rw [ht] at hC4
      rcases hC4 with ⟨sub, hstep, hsub⟩
      rw [SyncDTA.runAt_tconvOpt2_iff, show optRoot (none : Option (RTree Γ rk)) = none from rfl,
          LayerTree.optRoot_optA]
      refine ⟨sub, fun j => ?_, hstep⟩
      have hjlt : j.val < pairRk rk a b := Nat.lt_of_lt_of_le j.isLt (by dsimp only [pairRk, optRk]; omega)
      let j' : Fin (pairRk rk a b) := ⟨j.val, hjlt⟩
      rw [show optChild (none : Option (RTree Γ rk)) j.val = none from rfl,
          LayerTree.optChild_optA a b ch hV j']
      have hja : j'.val < optRk rk a := by
        have h : j.val < pairRk rk none a := j.isLt
        dsimp only [pairRk, optRk] at h
        dsimp only [optRk, j']; omega
      have hchA : (ch j').hasA := by simpa [hja] using (hV.2 j').1
      have hst4 : (chSt j').2.2.2 = some (sub j) := by have := hsub j'; simpa [j', j.isLt] using this
      exact (hIH j').2.2.2 (sub j) hchA hst4

theorem combNBTA_sound_tail {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (C : CombGen Γ rk) (S : Nat → List Nat → CombState Q)
    (hS : ∀ k p, C.Reachable k p → CombLayerRun M (C.layer k p) (S k p) p (fun q st' => st' = S (k + 1) q)) :
    ∀ (n k : Nat) (p : List Nat) (q0 : Q),
      C.Reachable k p →
      (S k p).2.2.1 = some q0 → (S k p).2.2.2 = some q0 →
      M.RunAt (tconvOpt2 none (some (C.treeAt k p n))) q0 := by
  intro n
  induction n with
  | zero =>
    intro k p q0 hR _ ht
    have h4 := (layerRun_sound M (C.layer k p) (C.valid k p) (S k p) p _ (hS k p hR)).2.2.2
    have hrun := h4 q0 (C.hasA k p) ht
    rwa [LayerTree.optA_eq_some_extractA _ _ (C.hasA k p)] at hrun
  | succ n' ih =>
    intro k p q0 hR hq _
    have h3 := (layerRun_sound M (C.layer k p) (C.valid k p) (S k p) p _ (hS k p hR)).2.2.1
    have hrun := h3 q0 (fun q => C.treeAt (k + 1) q n') (C.hasB k p) hq (fun q pH qH hpth hEq => by
      have h3' : (S (k + 1) q).2.2.1 = some qH := by rw [← hEq]
      have h4' : (S (k + 1) q).2.2.2 = some qH := by rw [← hEq]
      exact ih (k + 1) q qH ⟨p, hR, hpth⟩ h3' h4')
    rwa [LayerTree.optB_eq_some_graftB _ _ (C.hasB k p)] at hrun

theorem combNBTA_sound_pair {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (C : CombGen Γ rk) (S : Nat → List Nat → CombState Q)
    (hS : ∀ k p, C.Reachable k p → CombLayerRun M (C.layer k p) (S k p) p (fun q st' => st' = S (k + 1) q)) :
    ∀ (i j k : Nat) (p : List Nat) (p0 : Q),
      C.Reachable k p →
      i < j → (S k p).1 = some p0 → (S k p).2.1 = some p0 →
      M.RunAt (tconvOpt2 (some (C.treeAt k p i)) (some (C.treeAt k p j))) p0 := by
  intro i
  induction i with
  | zero =>
    intro j k p p0 hR hij _ hs
    cases j with
    | zero => omega
    | succ j' =>
      have h2 := (layerRun_sound M (C.layer k p) (C.valid k p) (S k p) p _ (hS k p hR)).2.1
      have hrun := h2 p0 (fun q => C.treeAt (k + 1) q j') hs (fun q pH qH hpth hEq => by
        have h3' : (S (k + 1) q).2.2.1 = some qH := by rw [← hEq]
        have h4' : (S (k + 1) q).2.2.2 = some qH := by rw [← hEq]
        exact combNBTA_sound_tail M C S hS j' (k + 1) q qH ⟨p, hR, hpth⟩ h3' h4')
      rw [LayerTree.optA_eq_some_extractA _ _ (C.hasA k p),
          LayerTree.optB_eq_some_graftB _ _ (C.hasB k p)] at hrun
      exact hrun
  | succ i' ih =>
    intro j k p p0 hR hij hp _
    cases j with
    | zero => omega
    | succ j' =>
      have h1 := (layerRun_sound M (C.layer k p) (C.valid k p) (S k p) p _ (hS k p hR)).1
      have hrun := h1 p0 (fun q => C.treeAt (k + 1) q i') (fun q => C.treeAt (k + 1) q j')
        (C.hasB k p) hp (fun q pH qH hpth hEq => by
          have h1' : (S (k + 1) q).1 = some pH := by rw [← hEq]
          have h2' : (S (k + 1) q).2.1 = some pH := by rw [← hEq]
          exact ih j' (k + 1) q pH ⟨p, hR, hpth⟩ (Nat.lt_of_succ_lt_succ hij) h1' h2')
      rw [LayerTree.optB_eq_some_graftB _ _ (C.hasB k p),
          LayerTree.optB_eq_some_graftB _ _ (C.hasB k p)] at hrun
      exact hrun

/-- **Soundness of Unbounded-Rank Ranked-Tree Comb-NBTA (Appendix A.5 / Lemma 16)**:
    If `combNBTA M` accepts any valid comb generator `C : CombGen Γ rk`, then `C.tree`
    is an infinite directed clique in `R(M)`! -/
theorem combNBTA_sound {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (C : CombGen Γ rk) :
    CombNBTAAccepts M C →
      ExistsRam (RTree Γ rk) (fun t1 t2 => M.Accepts (tconvFull (pair2F t1 t2))) := by
  rintro ⟨qF, S, hAcc, hInit, hS⟩
  refine ⟨C.tree, fun i j h => Classical.byContradiction (fun hne => C.tree_injective hne h), fun i j hij => ?_⟩
  dsimp only
  rw [tconvFull_pair2F]
  refine ⟨qF, hAcc, ?_⟩
  have h1 : (S 0 []).1 = some qF := by rw [hInit]
  have h2 : (S 0 []).2.1 = some qF := by rw [hInit]
  exact combNBTA_sound_pair M C S hS i j 0 [] qF rfl hij h1 h2

/-! ## 6. Completeness on Comb Generators (via D↑TA Determinism) -/

theorem layerRun_complete {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) :
    ∀ (L : LayerTree Γ rk) (hV : L.Valid) (path : List Nat)
      (f0 f1 f2 : List Nat → RTree Γ rk)
      (pHash qHash : List Nat → Q) (st : CombState Q),
      (∀ q, L.hasHashPath path q → M.RunAt (tconvOpt2 (some (f1 q)) (some (f2 q))) (pHash q)) →
      (∀ q, L.hasHashPath path q → M.RunAt (tconvOpt2 none (some (f0 q))) (qHash q)) →
      (L.hasBOrHash → ∃ p, st.1 = some p ∧ M.RunAt (tconvOpt2 (L.optB hV f1 path) (L.optB hV f2 path)) p) →
      (¬ L.hasBOrHash → st.1 = none) →
      (∃ s, st.2.1 = some s ∧ M.RunAt (tconvOpt2 (L.optA hV) (L.optB hV f0 path)) s) →
      (L.hasBOrHash → st.2.2.1 = none ∨ ∃ q, st.2.2.1 = some q ∧ M.RunAt (tconvOpt2 none (L.optB hV f0 path)) q) →
      (¬ L.hasBOrHash → st.2.2.1 = none) →
      (L.hasA → st.2.2.2 = none ∨ ∃ t, st.2.2.2 = some t ∧ M.RunAt (tconvOpt2 none (L.optA hV)) t) →
      (¬ L.hasA → st.2.2.2 = none) →
      CombLayerRun M L st path (fun q st' => st' = (some (pHash q), some (pHash q), some (qHash q), some (qHash q))) := by
  intro L
  induction L with
  | hash =>
    intro hV path f0 f1 f2 pHash qHash st hf12 hf0 h1 _ h2 h3 _ _ h4n
    rcases h1 trivial with ⟨p, hp, hrun1⟩
    rcases h2 with ⟨s, hs, hrun2⟩
    rw [LayerTree.optB_eq_some_graftB .hash hV trivial f1 path,
        LayerTree.optB_eq_some_graftB .hash hV trivial f2 path] at hrun1
    rw [show LayerTree.optA .hash hV = none from dite_eq_right id,
        LayerTree.optB_eq_some_graftB .hash hV trivial f0 path] at hrun2
    have hpEq : p = pHash path := M.runAt_unique hrun1 (hf12 path rfl)
    have hsEq : s = qHash path := M.runAt_unique hrun2 (hf0 path rfl)
    have htNone : st.2.2.2 = none := h4n id
    rcases h3 trivial with hqNone | ⟨q, hq, hrun3⟩
    · refine ⟨(some (pHash path), some (pHash path), some (qHash path), some (qHash path)), ?_, rfl⟩
      refine ⟨pHash path, qHash path, Or.inl ?_, rfl⟩
      rcases st with ⟨s1, s2, s3, s4⟩
      dsimp only at hp hs hqNone htNone
      rw [hp, hs, hqNone, htNone, hpEq, hsEq]
    · rw [LayerTree.optB_eq_some_graftB .hash hV trivial f0 path] at hrun3
      have hqEq : q = qHash path := M.runAt_unique hrun3 (hf0 path rfl)
      refine ⟨(some (pHash path), some (pHash path), some (qHash path), some (qHash path)), ?_, rfl⟩
      refine ⟨pHash path, qHash path, Or.inr ?_, rfl⟩
      rcases st with ⟨s1, s2, s3, s4⟩
      dsimp only at hp hs hq htNone
      rw [hp, hs, hq, htNone, hpEq, hsEq, hqEq]
  | node a b ch ih =>
    intro hV path f0 f1 f2 pHash qHash st hf12 hf0 h1 h1n h2 h3 h3n h4 h4n
    have hc1 : ∃ ch1 : Fin (pairRk rk a b) → Option Q,
        CompStep M b b (by dsimp only [pairRk]; omega) st.1 ch1 ∧
        ∀ j : Fin (pairRk rk a b),
          ((ch j).hasBOrHash → ∃ p', ch1 j = some p' ∧
            M.RunAt (tconvOpt2 ((ch j).optB (hV.2 j).2.2 f1 (path ++ [j.val]))
                               ((ch j).optB (hV.2 j).2.2 f2 (path ++ [j.val]))) p') ∧
          (¬ (ch j).hasBOrHash → ch1 j = none) := by
      by_cases hB : (LayerTree.node a b ch).hasBOrHash
      · rcases h1 hB with ⟨p, hp, hrun1⟩
        rw [SyncDTA.runAt_tconvOpt2_iff, LayerTree.optRoot_optB, LayerTree.optRoot_optB] at hrun1
        rcases hrun1 with ⟨sub, hsub, hstep⟩
        refine ⟨fun j => if h : j.val < pairRk rk b b then some (sub ⟨j.val, h⟩) else none, ?_, ?_⟩
        · rw [hp]; refine ⟨sub, hstep, fun j => by by_cases h : j.val < pairRk rk b b <;> simp [h]⟩
        · intro j
          have hbb_eq : pairRk rk b b = optRk rk b := Nat.max_self _
          constructor
          · intro hchB
            have hjlt : j.val < pairRk rk b b := by
              rw [hbb_eq]
              exact Classical.byContradiction fun hge =>
                LayerTree.noB_not_hasBOrHash (by simpa [hge] using (hV.2 j).2.1) hchB
            refine ⟨sub ⟨j.val, hjlt⟩, by simp [hjlt], ?_⟩
            have hrunj := hsub ⟨j.val, hjlt⟩
            rwa [LayerTree.optChild_optB a b ch hV f1 path j,
                 LayerTree.optChild_optB a b ch hV f2 path j] at hrunj
          · intro hnotB
            have hge : ¬ j.val < pairRk rk b b := by
              rw [hbb_eq]; intro hlt; exact hnotB (by simpa [hlt] using (hV.2 j).2.1)
            simp [hge]
      · refine ⟨fun _ => none, by rw [h1n hB]; intro _; rfl, fun j => ⟨?_, fun _ => rfl⟩⟩
        intro hchB
        have hb : b = none := by
          cases b with | none => rfl | some _ => exact False.elim (hB (Option.some_ne_none _))
        exact False.elim (LayerTree.noB_not_hasBOrHash (by simpa [hb, optRk] using (hV.2 j).2.1) hchB)
    have hc2 : ∃ ch2 : Fin (pairRk rk a b) → Option Q,
        CompStep M a b (Nat.le_refl _) st.2.1 ch2 ∧
        ∀ j : Fin (pairRk rk a b),
          ∃ s', ch2 j = some s' ∧
            M.RunAt (tconvOpt2 ((ch j).optA (hV.2 j).2.2)
                               ((ch j).optB (hV.2 j).2.2 f0 (path ++ [j.val]))) s' := by
      rcases h2 with ⟨s, hs, hrun2⟩
      rw [SyncDTA.runAt_tconvOpt2_iff, LayerTree.optRoot_optA, LayerTree.optRoot_optB] at hrun2
      rcases hrun2 with ⟨sub, hsub, hstep⟩
      refine ⟨fun j => some (sub j), ?_, fun j => ⟨sub j, rfl, ?_⟩⟩
      · rw [hs]; refine ⟨sub, hstep, fun j => by simp [j.isLt]⟩
      · have hrunj := hsub j
        rwa [LayerTree.optChild_optA a b ch hV j, LayerTree.optChild_optB a b ch hV f0 path j] at hrunj
    have hc3 : ∃ ch3 : Fin (pairRk rk a b) → Option Q,
        CompStep M none b (by dsimp only [pairRk, optRk]; omega) st.2.2.1 ch3 ∧
        ∀ j : Fin (pairRk rk a b),
          ((ch j).hasBOrHash → ch3 j = none ∨ ∃ q', ch3 j = some q' ∧
            M.RunAt (tconvOpt2 none ((ch j).optB (hV.2 j).2.2 f0 (path ++ [j.val]))) q') ∧
          (¬ (ch j).hasBOrHash → ch3 j = none) := by
      by_cases hB : (LayerTree.node a b ch).hasBOrHash
      · rcases h3 hB with hqNone | ⟨q, hq, hrun3⟩
        · refine ⟨fun _ => none, by rw [hqNone]; intro _; rfl, fun _ => ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
        · rw [SyncDTA.runAt_tconvOpt2_iff, show optRoot (none : Option (RTree Γ rk)) = none from rfl,
              LayerTree.optRoot_optB] at hrun3
          rcases hrun3 with ⟨sub, hsub, hstep⟩
          refine ⟨fun j => if h : j.val < pairRk rk none b then some (sub ⟨j.val, h⟩) else none, ?_, ?_⟩
          · rw [hq]; refine ⟨sub, hstep, fun j => by by_cases h : j.val < pairRk rk none b <;> simp [h]⟩
          · intro j
            have hnb_eq : pairRk rk none b = optRk rk b := by dsimp only [pairRk, optRk]; omega
            constructor
            · intro hchB
              have hjlt : j.val < pairRk rk none b := by
                rw [hnb_eq]
                exact Classical.byContradiction fun hge =>
                  LayerTree.noB_not_hasBOrHash (by simpa [hge] using (hV.2 j).2.1) hchB
              refine Or.inr ⟨sub ⟨j.val, hjlt⟩, by simp [hjlt], ?_⟩
              have hrunj := hsub ⟨j.val, hjlt⟩
              rwa [show optChild (none : Option (RTree Γ rk)) j.val = none from rfl,
                   LayerTree.optChild_optB a b ch hV f0 path j] at hrunj
            · intro hnotB
              have hge : ¬ j.val < pairRk rk none b := by
                rw [hnb_eq]; intro hlt; exact hnotB (by simpa [hlt] using (hV.2 j).2.1)
              simp [hge]
      · refine ⟨fun _ => none, by rw [h3n hB]; intro _; rfl, fun _ => ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
    have hc4 : ∃ ch4 : Fin (pairRk rk a b) → Option Q,
        CompStep M none a (by dsimp only [pairRk, optRk]; omega) st.2.2.2 ch4 ∧
        ∀ j : Fin (pairRk rk a b),
          ((ch j).hasA → ch4 j = none ∨ ∃ t', ch4 j = some t' ∧
            M.RunAt (tconvOpt2 none ((ch j).optA (hV.2 j).2.2)) t') ∧
          (¬ (ch j).hasA → ch4 j = none) := by
      by_cases hA : (LayerTree.node a b ch).hasA
      · rcases h4 hA with htNone | ⟨t, ht, hrun4⟩
        · refine ⟨fun _ => none, by rw [htNone]; intro _; rfl, fun _ => ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
        · rw [SyncDTA.runAt_tconvOpt2_iff, show optRoot (none : Option (RTree Γ rk)) = none from rfl,
              LayerTree.optRoot_optA] at hrun4
          rcases hrun4 with ⟨sub, hsub, hstep⟩
          refine ⟨fun j => if h : j.val < pairRk rk none a then some (sub ⟨j.val, h⟩) else none, ?_, ?_⟩
          · rw [ht]; refine ⟨sub, hstep, fun j => by by_cases h : j.val < pairRk rk none a <;> simp [h]⟩
          · intro j
            have hna_eq : pairRk rk none a = optRk rk a := by dsimp only [pairRk, optRk]; omega
            constructor
            · intro hchA
              have hjlt : j.val < pairRk rk none a := by
                rw [hna_eq]
                exact Classical.byContradiction fun hge =>
                  LayerTree.noA_not_hasA (by simpa [hge] using (hV.2 j).1) hchA
              refine Or.inr ⟨sub ⟨j.val, hjlt⟩, by simp [hjlt], ?_⟩
              have hrunj := hsub ⟨j.val, hjlt⟩
              rwa [show optChild (none : Option (RTree Γ rk)) j.val = none from rfl,
                   LayerTree.optChild_optA a b ch hV j] at hrunj
            · intro hnotA
              have hge : ¬ j.val < pairRk rk none a := by
                rw [hna_eq]; intro hlt; exact hnotA (by simpa [hlt] using (hV.2 j).1)
              simp [hge]
      · refine ⟨fun _ => none, by rw [h4n hA]; intro _; rfl, fun _ => ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
    rcases hc1 with ⟨ch1, hS1, hP1⟩
    rcases hc2 with ⟨ch2, hS2, hP2⟩
    rcases hc3 with ⟨ch3, hS3, hP3⟩
    rcases hc4 with ⟨ch4, hS4, hP4⟩
    have h2some : st.2.1.isSome = true := by rcases h2 with ⟨s, hs, _⟩; simp [hs]
    refine ⟨fun j => (ch1 j, ch2 j, ch3 j, ch4 j), ⟨h2some, hS1, hS2, hS3, hS4⟩, fun j => ?_⟩
    exact ih j (hV.2 j).2.2 (path ++ [j.val]) f0 f1 f2 pHash qHash
      (ch1 j, ch2 j, ch3 j, ch4 j) (fun q hpth => hf12 q ⟨j, hpth⟩) (fun q hpth => hf0 q ⟨j, hpth⟩)
      (hP1 j).1 (hP1 j).2 (hP2 j) (hP3 j).1 (hP3 j).2 (hP4 j).1 (hP4 j).2

/-- Completeness on reachable `#`-leaf coordinates of a comb generator. -/
theorem combNBTA_complete_of_comb_reachable {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (C : CombGen Γ rk)
    (pLayer qLayer : Nat → List Nat → Q)
    (hAcc : M.acc (pLayer 0 []))
    (hPair01 : ∀ k p, C.Reachable k p →
      M.RunAt (tconvOpt2 (some (C.treeAt k p 0)) (some (C.treeAt k p 1))) (pLayer k p))
    (hPair12 : ∀ k p, C.Reachable k p →
      M.RunAt (tconvOpt2 (some (C.treeAt k p 1)) (some (C.treeAt k p 2))) (pLayer k p))
    (hTail0 : ∀ k p, C.Reachable (k + 1) p →
      M.RunAt (tconvOpt2 none (some (C.treeAt (k + 1) p 0))) (qLayer (k + 1) p))
    (hTail1 : ∀ k p, C.Reachable (k + 1) p →
      M.RunAt (tconvOpt2 none (some (C.treeAt (k + 1) p 1))) (qLayer (k + 1) p)) :
    CombNBTAAccepts M C := by
  let S : Nat → List Nat → CombState Q := fun k p =>
    match k with
    | 0 => (some (pLayer 0 p), some (pLayer 0 p), none, none)
    | k' + 1 => (some (pLayer (k' + 1) p), some (pLayer (k' + 1) p),
                 some (qLayer (k' + 1) p), some (qLayer (k' + 1) p))
  refine ⟨pLayer 0 [], S, hAcc, rfl, fun k p hR => ?_⟩
  have hL := layerRun_complete M (C.layer k p) (C.valid k p) p
    (fun q => C.treeAt (k + 1) q 0)
    (fun q => C.treeAt (k + 1) q 0)
    (fun q => C.treeAt (k + 1) q 1)
    (pLayer (k + 1)) (qLayer (k + 1)) (S k p)
    (fun q hpth => hPair01 (k + 1) q ⟨p, hR, hpth⟩)
    (fun q hpth => hTail0 k q ⟨p, hR, hpth⟩)
  cases k with
  | zero =>
    apply hL
    · intro _; refine ⟨pLayer 0 p, rfl, ?_⟩
      rw [LayerTree.optB_eq_some_graftB _ _ (C.hasB 0 p),
          LayerTree.optB_eq_some_graftB _ _ (C.hasB 0 p)]
      exact hPair12 0 p hR
    · intro hnotB; exact False.elim (hnotB (C.hasB 0 p))
    · refine ⟨pLayer 0 p, rfl, ?_⟩
      rw [LayerTree.optA_eq_some_extractA _ _ (C.hasA 0 p),
          LayerTree.optB_eq_some_graftB _ _ (C.hasB 0 p)]
      exact hPair01 0 p hR
    · intro _; exact Or.inl rfl
    · intro _; rfl
    · intro _; exact Or.inl rfl
    · intro _; rfl
  | succ k' =>
    apply hL
    · intro _; refine ⟨pLayer (k' + 1) p, rfl, ?_⟩
      rw [LayerTree.optB_eq_some_graftB _ _ (C.hasB (k' + 1) p),
          LayerTree.optB_eq_some_graftB _ _ (C.hasB (k' + 1) p)]
      exact hPair12 (k' + 1) p hR
    · intro hnotB; exact False.elim (hnotB (C.hasB (k' + 1) p))
    · refine ⟨pLayer (k' + 1) p, rfl, ?_⟩
      rw [LayerTree.optA_eq_some_extractA _ _ (C.hasA (k' + 1) p),
          LayerTree.optB_eq_some_graftB _ _ (C.hasB (k' + 1) p)]
      exact hPair01 (k' + 1) p hR
    · intro _; refine Or.inr ⟨qLayer (k' + 1) p, rfl, ?_⟩
      rw [LayerTree.optB_eq_some_graftB _ _ (C.hasB (k' + 1) p)]
      exact hTail1 k' p hR
    · intro hnotB; exact False.elim (hnotB (C.hasB (k' + 1) p))
    · intro _; refine Or.inr ⟨qLayer (k' + 1) p, rfl, ?_⟩
      rw [LayerTree.optA_eq_some_extractA _ _ (C.hasA (k' + 1) p)]
      exact hTail0 k' p hR
    · intro hnotA; exact False.elim (hnotA (C.hasA (k' + 1) p))

/-- **Completeness of Unbounded-Rank Ranked-Tree Comb-NBTA (BGLZ Prop. 5.4 / Appendix A.5)**:
    Whenever a comb generator `C : CombGen Γ rk` admits consistent D↑TA layer states `pLayer k p`
    and `qLayer k p`, `combNBTA M` accepts `C` (regardless of `r_max` or how many children grow
    simultaneously!). -/
theorem combNBTA_complete_of_comb {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (C : CombGen Γ rk)
    (pLayer qLayer : Nat → List Nat → Q)
    (hAcc : M.acc (pLayer 0 []))
    (hPair01 : ∀ k p, M.RunAt (tconvOpt2 (some (C.treeAt k p 0)) (some (C.treeAt k p 1))) (pLayer k p))
    (hPair12 : ∀ k p, M.RunAt (tconvOpt2 (some (C.treeAt k p 1)) (some (C.treeAt k p 2))) (pLayer k p))
    (hTail0 : ∀ k p, M.RunAt (tconvOpt2 none (some (C.treeAt (k + 1) p 0))) (qLayer (k + 1) p))
    (hTail1 : ∀ k p, M.RunAt (tconvOpt2 none (some (C.treeAt (k + 1) p 1))) (qLayer (k + 1) p)) :
    CombNBTAAccepts M C :=
  combNBTA_complete_of_comb_reachable M C pLayer qLayer hAcc
    (fun k p _ => hPair01 k p) (fun k p _ => hPair12 k p)
    (fun k p _ => hTail0 k p) (fun k p _ => hTail1 k p)

/-! ## 7. Ternary Complete-Tree Benchmark (Multi-Child Unbounded Growth, Empty Diagonal) -/

/-- Ternary ranked alphabet: `a` of rank 3, `c` of rank 0. -/
inductive TernSym where | a | c deriving DecidableEq

def ternRk : TernSym → Nat | .a => 3 | .c => 0

inductive TernState where | ok | below deriving DecidableEq

/-- Transition relation for `R = {(s, t) | dom(s) ⊆ a(t)}` over ternary trees. -/
def ternStep (a : Fin 2 → Option TernSym) (qs : Fin (tupleRk ternRk a) → TernState)
    (q : TernState) : Prop :=
  (a ⟨0, by omega⟩ = none ∧ a ⟨1, by omega⟩ = some .c ∧ q = .below) ∨
  (a ⟨0, by omega⟩ = none ∧ a ⟨1, by omega⟩ = some .a ∧ (∀ j, qs j = .below) ∧ q = .below) ∨
  (a ⟨0, by omega⟩ = some .c ∧ a ⟨1, by omega⟩ = some .a ∧ (∀ j, qs j = .below) ∧ q = .ok) ∨
  (a ⟨0, by omega⟩ = some .a ∧ a ⟨1, by omega⟩ = some .a ∧ (∀ j, qs j = .ok) ∧ q = .ok)

theorem ternStep_sync_aux :
    ∀ (t : RTree (Fin 2 → Option TernSym) (tupleRk ternRk)) (q : TernState),
      nftaRunAt ternStep t q →
      (q = .below → ∃ t2 : RTree TernSym ternRk, t = tconvOpt2 none (some t2)) ∧
      (q = .ok → ∃ t1 t2 : RTree TernSym ternRk, t = tconvOpt2 (some t1) (some t2))
  | .node a ch, q, ⟨qs, hch, hstep⟩ => by
    rcases hstep with ⟨h0, h1, hq⟩ | ⟨h0, h1, hqs, hq⟩ | ⟨h0, h1, hqs, hq⟩ | ⟨h0, h1, hqs, hq⟩
    · subst hq
      refine ⟨fun _ => ⟨RTree.node .c Fin.elim0, ?_⟩, fun h => by cases h⟩
      rw [tconvOpt2_unfold]
      have ha : a = pair2F none (some TernSym.c) := by
        funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
      refine RTree.node_congr ha (fun j => ?_)
      have hj := j.isLt
      have htrk : tupleRk ternRk a = 0 := by rw [ha, tupleRk_pair2F]; rfl
      omega
    · subst hq
      refine ⟨fun _ => ?_, (fun h => by cases h)⟩
      have ha : a = pair2F none (some TernSym.a) := by
        funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
      have htrk : tupleRk ternRk a = 3 := by rw [ha, tupleRk_pair2F]; rfl
      have hsub : ∀ j : Fin 3, ∃ t2 : RTree TernSym ternRk,
          ch ⟨j.val, by rw [htrk]; exact j.isLt⟩ = tconvOpt2 none (some t2) := fun j =>
        (ternStep_sync_aux _ _ (hch ⟨j.val, by rw [htrk]; exact j.isLt⟩)).1 (hqs _)
      let f : Fin 3 → RTree TernSym ternRk := fun j => Classical.choose (hsub j)
      have hf : ∀ j : Fin 3, ch ⟨j.val, by rw [htrk]; exact j.isLt⟩ = tconvOpt2 none (some (f j)) :=
        fun j => Classical.choose_spec (hsub j)
      refine ⟨RTree.node .a f, ?_⟩
      rw [tconvOpt2_unfold]
      refine RTree.node_congr ha (fun j => ?_)
      have hj3 : j.val < 3 := by rw [← htrk]; exact j.isLt
      have h := hf ⟨j.val, hj3⟩
      simpa [optChild, ternRk, hj3] using h
    · subst hq
      refine ⟨(fun h => by cases h), fun _ => ?_⟩
      have ha : a = pair2F (some TernSym.c) (some TernSym.a) := by
        funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
      have htrk : tupleRk ternRk a = 3 := by rw [ha, tupleRk_pair2F]; rfl
      have hsub : ∀ j : Fin 3, ∃ t2 : RTree TernSym ternRk,
          ch ⟨j.val, by rw [htrk]; exact j.isLt⟩ = tconvOpt2 none (some t2) := fun j =>
        (ternStep_sync_aux _ _ (hch ⟨j.val, by rw [htrk]; exact j.isLt⟩)).1 (hqs _)
      let f : Fin 3 → RTree TernSym ternRk := fun j => Classical.choose (hsub j)
      have hf : ∀ j : Fin 3, ch ⟨j.val, by rw [htrk]; exact j.isLt⟩ = tconvOpt2 none (some (f j)) :=
        fun j => Classical.choose_spec (hsub j)
      refine ⟨RTree.node .c Fin.elim0, RTree.node .a f, ?_⟩
      rw [tconvOpt2_unfold]
      refine RTree.node_congr ha (fun j => ?_)
      have hj3 : j.val < 3 := by rw [← htrk]; exact j.isLt
      have hj0 : ¬ j.val < 0 := by omega
      have h := hf ⟨j.val, hj3⟩
      simpa [optChild, ternRk, hj3, hj0] using h
    · subst hq
      refine ⟨(fun h => by cases h), fun _ => ?_⟩
      have ha : a = pair2F (some TernSym.a) (some TernSym.a) := by
        funext i; match i with | ⟨0, _⟩ => exact h0 | ⟨1, _⟩ => exact h1
      have htrk : tupleRk ternRk a = 3 := by rw [ha, tupleRk_pair2F]; rfl
      have hsub : ∀ j : Fin 3, ∃ t1 t2 : RTree TernSym ternRk,
          ch ⟨j.val, by rw [htrk]; exact j.isLt⟩ = tconvOpt2 (some t1) (some t2) := fun j =>
        (ternStep_sync_aux _ _ (hch ⟨j.val, by rw [htrk]; exact j.isLt⟩)).2 (hqs _)
      let f1 : Fin 3 → RTree TernSym ternRk := fun j => Classical.choose (hsub j)
      let f2 : Fin 3 → RTree TernSym ternRk := fun j => Classical.choose (Classical.choose_spec (hsub j))
      have hf : ∀ j : Fin 3, ch ⟨j.val, by rw [htrk]; exact j.isLt⟩ = tconvOpt2 (some (f1 j)) (some (f2 j)) :=
        fun j => Classical.choose_spec (Classical.choose_spec (hsub j))
      refine ⟨RTree.node .a f1, RTree.node .a f2, ?_⟩
      rw [tconvOpt2_unfold]
      refine RTree.node_congr ha (fun j => ?_)
      have hj3 : j.val < 3 := by rw [← htrk]; exact j.isLt
      have h := hf ⟨j.val, hj3⟩
      simpa [optChild, ternRk, hj3] using h

/-- The concrete 2-state ternary `SyncDTA` from our hostile audit counterexample. -/
def ternaryDTA : SyncDTA TernSym ternRk TernState where
  step := ternStep
  acc := fun q => q = .ok
  step_valid := by
    intro a qs q h
    rcases h with ⟨_, h1, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ <;>
      exact ⟨⟨1, by omega⟩, by rw [h1]; exact Option.some_ne_none _⟩
  sync := by
    rintro t ⟨q, rfl, hrun⟩
    rcases (ternStep_sync_aux t .ok hrun).2 rfl with ⟨t1, t2, ht⟩
    exact ⟨pair2F t1 t2, by rw [tconvFull_pair2F]; exact ht⟩
  det := by
    intro a qs q1 q2 h1 h2
    rcases h1 with ⟨a0, a1, rfl⟩ | ⟨a0, a1, _, rfl⟩ | ⟨a0, a1, _, rfl⟩ | ⟨a0, a1, _, rfl⟩ <;>
    rcases h2 with ⟨b0, b1, rfl⟩ | ⟨b0, b1, _, rfl⟩ | ⟨b0, b1, _, rfl⟩ | ⟨b0, b1, _, rfl⟩ <;>
      first | rfl | (rw [a0] at b0; cases b0) | (rw [a1] at b1; cases b1)

/-- Diagonal reachability of `ternaryDTA` is **completely empty** (`∀ h, Δ*(h, h) = ∅`). -/
theorem ternaryDTA_diag_empty :
    ∀ (h : RTree TernSym ternRk) (q : TernState),
      ¬ ternaryDTA.RunAt (tconvOpt2 (some h) (some h)) q
  | .node .c _, q, hrun => by
    rw [SyncDTA.runAt_tconvOpt2_iff] at hrun
    rcases hrun with ⟨_, _, hstep⟩
    rcases hstep with ⟨h0, _, _⟩ | ⟨h0, _, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨h0, _, _, _⟩
    · simp [pair2F, optRoot] at h0
    · simp [pair2F, optRoot] at h0
    · simp [pair2F, optRoot] at h1
    · simp [pair2F, optRoot] at h0
  | .node .a ch, q, hrun => by
    rw [SyncDTA.runAt_tconvOpt2_iff] at hrun
    rcases hrun with ⟨qs, hsub, _⟩
    have hlt0 : 0 < pairRk ternRk (optRoot (some (RTree.node TernSym.a ch)))
                                  (optRoot (some (RTree.node TernSym.a ch))) := by
      show 0 < 3; omega
    have h0 : ternaryDTA.RunAt (tconvOpt2 (some (ch ⟨0, by decide⟩)) (some (ch ⟨0, by decide⟩)))
        (qs ⟨0, hlt0⟩) := by
      have := hsub ⟨0, hlt0⟩
      simpa [optChild, ternRk] using this
    exact ternaryDTA_diag_empty (ch ⟨0, by decide⟩) _ h0

/-- The complete ternary comb layer: root `(some c, some a)` of rank 3 with ALL 3 children `#`. -/
def ternaryLayer : LayerTree TernSym ternRk :=
  LayerTree.node (some .c) (some .a) (fun _ => LayerTree.hash)

def ternaryComb : CombGen TernSym ternRk where
  layer := fun _ _ => ternaryLayer
  valid := fun _ _ => ⟨Or.inl (Option.some_ne_none _), fun j => by
    have hj : j.val < 3 := j.isLt
    simp [optRk, ternRk, LayerTree.noA, LayerTree.hasBOrHash, LayerTree.Valid, hj]⟩
  hasA := fun _ _ => Option.some_ne_none _
  hasB := fun _ _ => Option.some_ne_none _
  notHash := fun _ _ h => by cases h
  hasHash := fun _ _ => ⟨⟨0, by dsimp [pairRk, optRk, ternRk]; omega⟩, trivial⟩

/-- **Benchmark Verification**: Our unbounded-rank `combNBTA` faithfully ACCEPTS the complete
    ternary comb (all 3 children growing simultaneously, empty diagonal), and `combNBTA_sound`
    immediately certifies the infinite directed clique in `ternaryDTA`! -/
theorem ternary_counterexample_accepted : CombNBTAAccepts ternaryDTA ternaryComb := by
  let S : Nat → List Nat → CombState TernState := fun k _ =>
    match k with
    | 0 => (some .ok, some .ok, none, none)
    | _ + 1 => (some .ok, some .ok, some .below, some .below)
  refine ⟨.ok, S, rfl, rfl, fun k p _ => ?_⟩
  cases k with
  | zero =>
    refine ⟨fun _ => (some .ok, some .below, none, none), ?_, fun j => ?_⟩
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun _ => .ok, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun _ => rfl, rfl⟩)), fun j => ?_⟩
        have hj : j.val < 3 := j.isLt; simp [pairRk, optRk, ternRk, hj]
      · refine ⟨fun _ => .below, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun _ => rfl, rfl⟩)), fun j => ?_⟩
        have hj : j.val < 3 := j.isLt; simp [pairRk, optRk, ternRk, hj]
      · intro _; rfl
      · intro _; rfl
    · refine ⟨(some .ok, some .ok, some .below, some .below), ⟨.ok, .below, Or.inl rfl, rfl⟩, rfl⟩
  | succ k' =>
    refine ⟨fun _ => (some .ok, some .below, some .below, none), ?_, fun j => ?_⟩
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun _ => .ok, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun _ => rfl, rfl⟩)), fun j => ?_⟩
        have hj : j.val < 3 := j.isLt; simp [pairRk, optRk, ternRk, hj]
      · refine ⟨fun _ => .below, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun _ => rfl, rfl⟩)), fun j => ?_⟩
        have hj : j.val < 3 := j.isLt; simp [pairRk, optRk, ternRk, hj]
      · refine ⟨fun _ => .below, Or.inr (Or.inl ⟨rfl, rfl, fun _ => rfl, rfl⟩), fun j => ?_⟩
        have hj : j.val < 3 := j.isLt; simp [pairRk, optRk, ternRk, hj]
      · refine ⟨Fin.elim0, Or.inl ⟨rfl, rfl, rfl⟩, fun j => ?_⟩
        simp [pairRk, optRk, ternRk]
    · refine ⟨(some .ok, some .ok, some .below, some .below), ⟨.ok, .below, Or.inr rfl, rfl⟩, rfl⟩

theorem ternaryDTA_has_ramsey :
    ExistsRam (RTree TernSym ternRk) (fun t1 t2 => ternaryDTA.Accepts (tconvFull (pair2F t1 t2))) :=
  combNBTA_sound ternaryDTA ternaryComb ternary_counterexample_accepted

/-! ## 8. Unbounded-Rank Comb Extraction from Arbitrary Infinite Cliques -/

/-! ### 8.1 Surjective Enumeration of `List Nat` (Tree Positions) -/

def tzAux : Nat → Nat → Nat × Nat
  | 0, k => (0, k)
  | fuel + 1, k =>
    if k % 2 = 0 then
      let r := tzAux fuel (k / 2)
      (r.1 + 1, r.2)
    else
      (0, k / 2)

theorem pow2_ge_succ (a : Nat) : a + 1 ≤ 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    have hpow : 2 ^ (a + 1) = 2 ^ a * 2 := Nat.pow_succ 2 a
    omega

theorem tzAux_spec : ∀ (a b fuel : Nat), a < fuel →
    tzAux fuel (2 ^ a * (2 * b + 1)) = (a, b)
  | 0, b, fuel + 1, _ => by
    simp only [Nat.pow_zero, Nat.one_mul, tzAux]
    have hodd : (2 * b + 1) % 2 ≠ 0 := by omega
    simp only [hodd, ite_false]
    exact Prod.ext rfl (by omega)
  | a + 1, b, fuel + 1, hf => by
    have hpow : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    rw [hpow]
    simp only [tzAux]
    have heven : (2 * (2 ^ a * (2 * b + 1))) % 2 = 0 := by omega
    simp only [heven, ite_true]
    have hdiv : (2 * (2 ^ a * (2 * b + 1))) / 2 = 2 ^ a * (2 * b + 1) := by omega
    rw [hdiv, tzAux_spec a b fuel (by omega)]

def encodeList : List Nat → Nat
  | [] => 0
  | x :: xs => 2 ^ x * (2 * encodeList xs + 1)

theorem encodeList_cons_pos (x : Nat) (xs : List Nat) : 0 < encodeList (x :: xs) := by
  dsimp only [encodeList]
  have hp := pow2_ge_succ x
  have h1 : 1 ≤ 2 ^ x := by omega
  have h2 : 1 ≤ 2 * encodeList xs + 1 := by omega
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.mul_le_mul h1 h2)

theorem encodeList_tail_lt (x : Nat) (xs : List Nat) : encodeList xs < encodeList (x :: xs) := by
  dsimp only [encodeList]
  have hp := pow2_ge_succ x
  have h1 : 1 ≤ 2 ^ x := by omega
  have hm := Nat.mul_le_mul_right (2 * encodeList xs + 1) h1
  omega

theorem encodeList_head_lt (x : Nat) (xs : List Nat) : x < encodeList (x :: xs) := by
  dsimp only [encodeList]
  have hp := pow2_ge_succ x
  have h2 : 1 ≤ 2 * encodeList xs + 1 := by omega
  have hm := Nat.mul_le_mul_left (2 ^ x) h2
  omega

def decodeListFuel : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n + 1 =>
    let r := tzAux (n + 1) (n + 1)
    r.1 :: decodeListFuel fuel r.2

def decodeList (n : Nat) : List Nat := decodeListFuel n n

theorem decodeListFuel_encodeList : ∀ (p : List Nat) (fuel : Nat),
    encodeList p ≤ fuel → decodeListFuel fuel (encodeList p) = p
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | x :: xs, fuel, hf => by
    have hpos := encodeList_cons_pos x xs
    cases fuel with
    | zero => omega
    | succ fuel' =>
      cases hne : encodeList (x :: xs) with
      | zero => omega
      | succ m =>
        dsimp only [decodeListFuel]
        rw [← hne]
        have htz : tzAux (encodeList (x :: xs)) (encodeList (x :: xs)) = (x, encodeList xs) := by
          dsimp only [encodeList]
          exact tzAux_spec x (encodeList xs) (encodeList (x :: xs)) (encodeList_head_lt x xs)
        rw [htz]
        congr 1
        have hlt := encodeList_tail_lt x xs
        exact decodeListFuel_encodeList xs fuel' (by omega)

theorem decodeList_encodeList (p : List Nat) : decodeList (encodeList p) = p :=
  decodeListFuel_encodeList p (encodeList p) (Nat.le_refl _)

/-! ### 8.2 Ranked-Tree Positions, Subtrees, and Bottom-Up Run Extraction -/

def RTree.subtreeAt? {Γ : Type u} {rk : Γ → Nat} : RTree Γ rk → List Nat → Option (RTree Γ rk)
  | t, [] => some t
  | .node a ch, j :: r =>
    if h : j < rk a then (ch ⟨j, h⟩).subtreeAt? r else none

def RTree.labelAt? {Γ : Type u} {rk : Γ → Nat} (t : RTree Γ rk) (p : List Nat) : Option Γ :=
  (t.subtreeAt? p).map RTree.label

theorem RTree.labelAt?_ne_none_iff {Γ : Type u} {rk : Γ → Nat} (t : RTree Γ rk) (p : List Nat) :
    t.labelAt? p ≠ none ↔ t.subtreeAt? p ≠ none := by
  dsimp only [RTree.labelAt?]
  cases t.subtreeAt? p <;> simp

theorem RTree.subtreeAt?_append {Γ : Type u} {rk : Γ → Nat} :
    ∀ (t : RTree Γ rk) (p r : List Nat),
      t.subtreeAt? (p ++ r) = (t.subtreeAt? p).bind (fun s => s.subtreeAt? r)
  | _, [], _ => by simp [RTree.subtreeAt?]
  | .node a ch, j :: p, r => by
    simp only [List.cons_append, RTree.subtreeAt?]
    by_cases h : j < rk a
    · simp only [dite_eq_left h]
      exact RTree.subtreeAt?_append (ch ⟨j, h⟩) p r
    · simp [dite_eq_right h]

def RTree.posList {Γ : Type u} {rk : Γ → Nat} : RTree Γ rk → List (List Nat)
  | .node a ch =>
    [] :: (List.finRange (rk a)).flatMap fun j => (ch j).posList.map (fun r => j.val :: r)

theorem RTree.mem_posList_iff {Γ : Type u} {rk : Γ → Nat} :
    ∀ (t : RTree Γ rk) (p : List Nat), p ∈ t.posList ↔ t.subtreeAt? p ≠ none
  | .node a ch, [] => by simp [RTree.posList, RTree.subtreeAt?]
  | .node a ch, j :: r => by
    simp only [RTree.posList, List.mem_cons, List.mem_flatMap, List.mem_map, RTree.subtreeAt?]
    constructor
    · rintro (h | ⟨k, _, r', hr', heq⟩)
      · cases h
      · have hjk : k.val = j := (List.cons.inj heq).1
        have hrr : r' = r := (List.cons.inj heq).2
        subst hjk; subst hrr
        rw [dite_eq_left k.isLt]
        exact (RTree.mem_posList_iff (ch k) r').mp hr'
    · intro hne
      by_cases h : j < rk a
      · rw [dite_eq_left h] at hne
        right
        refine ⟨⟨j, h⟩, List.mem_finRange _, r, (RTree.mem_posList_iff (ch ⟨j, h⟩) r).mpr hne, rfl⟩
      · rw [dite_eq_right h] at hne
        exact False.elim (hne rfl)

theorem RTree.eq_of_labelAt?_eq {Γ : Type u} {rk : Γ → Nat} :
    ∀ (t1 t2 : RTree Γ rk),
      (∀ p ∈ t1.posList, t1.labelAt? p = t2.labelAt? p) → t1 = t2
  | .node a1 ch1, .node a2 ch2, h => by
    have hroot := h [] (by simp [RTree.posList])
    simp only [RTree.labelAt?, RTree.subtreeAt?, RTree.label, Option.map] at hroot
    have ha : a1 = a2 := Option.some.inj hroot
    subst ha
    congr 1; funext j
    apply RTree.eq_of_labelAt?_eq
    intro r hr
    have hmem : j.val :: r ∈ (RTree.node a1 ch1).posList := by
      simp only [RTree.posList, List.mem_cons, List.mem_flatMap, List.mem_map]
      right; exact ⟨j, List.mem_finRange _, r, hr, rfl⟩
    have hjr := h (j.val :: r) hmem
    simpa [RTree.labelAt?, RTree.subtreeAt?, j.isLt] using hjr

def optSubtree {Γ : Type u} {rk : Γ → Nat} : Option (RTree Γ rk) → List Nat → Option (RTree Γ rk)
  | none, _ => none
  | some t, r => t.subtreeAt? r

theorem optSubtree_cons {Γ : Type u} {rk : Γ → Nat} (o : Option (RTree Γ rk)) (j : Nat) (r : List Nat) :
    optSubtree o (j :: r) = optSubtree (optChild o j) r := by
  cases o with
  | none => rfl
  | some t =>
    cases t with
    | node a ch =>
      simp only [optSubtree, RTree.subtreeAt?, optChild]
      by_cases h : j < rk a <;> simp [h]

theorem SyncDTA.runAt_subtree {Γ : Type u} {rk : Γ → Nat} {Q : Type v} (M : SyncDTA Γ rk Q) :
    ∀ (r : List Nat) (o1 : Option (RTree Γ rk)) (t2 s2 : RTree Γ rk) (q : Q),
      M.RunAt (tconvOpt2 o1 (some t2)) q →
      t2.subtreeAt? r = some s2 →
      ∃ q', M.RunAt (tconvOpt2 (optSubtree o1 r) (some s2)) q'
  | [], o1, t2, s2, q, hrun, hsub => by
    simp only [RTree.subtreeAt?] at hsub
    have hs : t2 = s2 := Option.some.inj hsub
    subst hs
    exact ⟨q, by cases o1 <;> simpa [optSubtree, RTree.subtreeAt?] using hrun⟩
  | j :: r, o1, .node b ch2, s2, q, hrun, hsub => by
    simp only [RTree.subtreeAt?] at hsub
    by_cases hj : j < rk b
    · rw [dite_eq_left hj] at hsub
      rw [SyncDTA.runAt_tconvOpt2_iff] at hrun
      rcases hrun with ⟨qs, hch, _⟩
      have hjlt : j < pairRk rk (optRoot o1) (optRoot (some (RTree.node b ch2))) := by
        dsimp only [pairRk, optRk, optRoot]; omega
      have hrunj := hch ⟨j, hjlt⟩
      have hch2 : optChild (some (RTree.node b ch2)) j = some (ch2 ⟨j, hj⟩) := by
        simp [optChild, hj]
      rw [hch2] at hrunj
      rw [optSubtree_cons]
      exact SyncDTA.runAt_subtree M r (optChild o1 j) (ch2 ⟨j, hj⟩) s2 (qs ⟨j, hjlt⟩) hrunj hsub
    · rw [dite_eq_right hj] at hsub; cases hsub

/-! ### 8.3 Pointwise Limit Tree, Finite Subtrees, and Unbounded-Rank `buildLayer` -/

structure LimTree (Γ : Type u) (rk : Γ → Nat) where
  lbl : List Nat → Option Γ
  root_some : lbl [] ≠ none
  child_iff : ∀ p b j, lbl p = some b → (lbl (p ++ [j]) ≠ none ↔ j < rk b)
  none_child : ∀ p j, lbl p = none → lbl (p ++ [j]) = none

def LimTree.InfSub {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk) (p : List Nat) : Prop :=
  ∀ d : Nat, ∃ r : List Nat, r.length = d ∧ T.lbl (p ++ r) ≠ none

theorem LimTree.infSub_ne_none {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk) (p : List Nat)
    (h : T.InfSub p) : T.lbl p ≠ none := by
  rcases h 0 with ⟨r, hr, hne⟩
  cases r with
  | nil => simpa using hne
  | cons _ _ => simp at hr

theorem LimTree.none_desc {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk) :
    ∀ (s p : List Nat), T.lbl p = none → T.lbl (p ++ s) = none
  | [], p, hp => by simpa using hp
  | j :: s, p, hp => by
    have h1 := T.none_child p j hp
    simpa [List.append_assoc] using T.none_desc s (p ++ [j]) h1

theorem LimTree.infSub_child_exists {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk)
    (p : List Nat) (b : Γ) (hb : T.lbl p = some b) (hInf : T.InfSub p) :
    ∃ j : Fin (rk b), T.InfSub (p ++ [j.val]) := by
  have hex : ∀ d : Nat, ∃ j : Fin (rk b), ∃ r' : List Nat,
      r'.length = d ∧ T.lbl ((p ++ [j.val]) ++ r') ≠ none := by
    intro d
    rcases hInf (d + 1) with ⟨r, hr, hne⟩
    cases r with
    | nil => simp at hr
    | cons j r' =>
      have hjne : T.lbl (p ++ [j]) ≠ none := fun hnone =>
        hne (by simpa [List.append_assoc] using T.none_desc r' (p ++ [j]) hnone)
      have hjlt : j < rk b := (T.child_iff p b j hb).mp hjne
      refine ⟨⟨j, hjlt⟩, r', by simp at hr; omega, by simpa [List.append_assoc] using hne⟩
  let chooseJ : Nat → Fin (rk b) := fun d => Classical.choose (hex d)
  rcases pigeonhole_nat chooseJ with ⟨j0, hj0⟩
  refine ⟨j0, fun d => ?_⟩
  rcases hj0 d with ⟨d', hd', hEq⟩
  rcases Classical.choose_spec (hex d') with ⟨r', hr', hne'⟩
  have hne0 : T.lbl ((p ++ [j0.val]) ++ r') ≠ none := by rwa [← hEq]
  refine ⟨r'.take d, by simp [hr', hd'], fun hnone => ?_⟩
  have hjoin : r'.take d ++ r'.drop d = r' := List.take_append_drop d r'
  have hdrop := T.none_desc (r'.drop d) ((p ++ [j0.val]) ++ r'.take d) hnone
  rw [List.append_assoc, hjoin] at hdrop
  exact hne0 hdrop

noncomputable def LimTree.finTreeOf {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk) :
    (d : Nat) → (p : List Nat) → T.lbl p ≠ none →
    (∀ r : List Nat, r.length = d → T.lbl (p ++ r) = none) → RTree Γ rk
  | 0, p, hne, hzero => False.elim (hne (by simpa using hzero [] rfl))
  | d + 1, p, hne, hzero =>
    let b := Option.get (T.lbl p) (Option.isSome_iff_ne_none.mpr hne)
    have hb : T.lbl p = some b := (Option.some_get (Option.isSome_iff_ne_none.mpr hne)).symm
    RTree.node b fun j =>
      T.finTreeOf d (p ++ [j.val])
        ((T.child_iff p b j.val hb).mpr j.isLt)
        (fun r hr => by
          have := hzero (j.val :: r) (by simp [hr])
          simpa [List.append_assoc] using this)

theorem LimTree.finTreeOf_labelAt? {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk) :
    ∀ (d : Nat) (p : List Nat) (hne : T.lbl p ≠ none)
      (hzero : ∀ r : List Nat, r.length = d → T.lbl (p ++ r) = none)
      (r : List Nat), r ∈ (T.finTreeOf d p hne hzero).posList →
      (T.finTreeOf d p hne hzero).labelAt? r = T.lbl (p ++ r)
  | 0, p, hne, hzero, _, _ => False.elim (hne (by simpa using hzero [] rfl))
  | d + 1, p, hne, hzero, r, hr => by
    dsimp only [LimTree.finTreeOf] at hr ⊢
    let b := Option.get (T.lbl p) (Option.isSome_iff_ne_none.mpr hne)
    have hb : T.lbl p = some b := (Option.some_get (Option.isSome_iff_ne_none.mpr hne)).symm
    cases r with
    | nil =>
      simp only [RTree.labelAt?, RTree.subtreeAt?, RTree.label, Option.map, List.append_nil]
      exact hb.symm
    | cons j r' =>
      simp only [RTree.posList, List.mem_cons, List.mem_flatMap, List.mem_map] at hr
      rcases hr with hnil | ⟨k, _, r'', hr'', heq⟩
      · cases hnil
      · have hjk : k.val = j := (List.cons.inj heq).1
        have hrr : r'' = r' := (List.cons.inj heq).2
        subst hjk; subst hrr
        have hih := T.finTreeOf_labelAt? d (p ++ [k.val])
          ((T.child_iff p b k.val hb).mpr k.isLt)
          (fun s hs => by simpa [List.append_assoc] using hzero (k.val :: s) (by simp [hs]))
          r'' hr''
        simpa [RTree.labelAt?, RTree.subtreeAt?, k.isLt, List.append_assoc] using hih

/-- Pure track-A finite `LayerTree` (track B absent everywhere, zero `#`-leaves). -/
def LayerTree.ofAOnly {Γ : Type u} {rk : Γ → Nat} : RTree Γ rk → LayerTree Γ rk
  | .node a ch =>
    LayerTree.node (some a) none fun j =>
      have hj : j.val < rk a := by have := j.isLt; dsimp only [pairRk, optRk] at this; omega
      LayerTree.ofAOnly (ch ⟨j.val, hj⟩)

theorem LayerTree.ofAOnly_props {Γ : Type u} {rk : Γ → Nat} :
    ∀ (t : RTree Γ rk),
      (LayerTree.ofAOnly t).Valid ∧
      (LayerTree.ofAOnly t).hasA ∧
      (LayerTree.ofAOnly t).noB ∧
      (∀ cur target, ¬ (LayerTree.ofAOnly t).hasHashPath cur target)
  | .node a ch => by
    have hch := fun j => LayerTree.ofAOnly_props (ch j)
    refine ⟨⟨Or.inl (Option.some_ne_none _), fun j => ?_⟩,
            Option.some_ne_none _,
            ⟨rfl, fun j => ?_⟩,
            fun cur target ⟨j, hj⟩ => ?_⟩
    · have hjlt : j.val < rk a := by have := j.isLt; dsimp only [pairRk, optRk] at this; omega
      have h0 := hch ⟨j.val, hjlt⟩
      simpa [LayerTree.ofAOnly, optRk, hjlt] using ⟨h0.2.1, h0.2.2.1, h0.1⟩
    · have hjlt : j.val < rk a := by have := j.isLt; dsimp only [pairRk, optRk] at this; omega
      exact (hch ⟨j.val, hjlt⟩).2.2.1
    · have hjlt : j.val < rk a := by have := j.isLt; dsimp only [pairRk, optRk] at this; omega
      exact (hch ⟨j.val, hjlt⟩).2.2.2 _ _ hj

theorem LayerTree.ofAOnly_extractA {Γ : Type u} {rk : Γ → Nat} :
    ∀ (t : RTree Γ rk) (hV : (LayerTree.ofAOnly t).Valid) (hA : (LayerTree.ofAOnly t).hasA),
      (LayerTree.ofAOnly t).extractA hV hA = t
  | .node a ch, hV, hA => by
    dsimp only [LayerTree.ofAOnly, LayerTree.extractA]
    congr 1; funext j
    exact LayerTree.ofAOnly_extractA (ch j) _ _

/-- Pure track-B finite `LayerTree` (track A absent everywhere, zero `#`-leaves). -/
def LayerTree.ofBOnly {Γ : Type u} {rk : Γ → Nat} : RTree Γ rk → LayerTree Γ rk
  | .node b ch =>
    LayerTree.node none (some b) fun j =>
      have hj : j.val < rk b := by have := j.isLt; dsimp only [pairRk, optRk] at this; omega
      LayerTree.ofBOnly (ch ⟨j.val, hj⟩)

theorem LayerTree.ofBOnly_props {Γ : Type u} {rk : Γ → Nat} :
    ∀ (t : RTree Γ rk),
      (LayerTree.ofBOnly t).Valid ∧
      (LayerTree.ofBOnly t).noA ∧
      (LayerTree.ofBOnly t).hasBOrHash ∧
      (∀ cur target, ¬ (LayerTree.ofBOnly t).hasHashPath cur target)
  | .node b ch => by
    have hch := fun j => LayerTree.ofBOnly_props (ch j)
    refine ⟨⟨Or.inr (Option.some_ne_none _), fun j => ?_⟩,
            ⟨rfl, fun j => ?_⟩,
            Option.some_ne_none _,
            fun cur target ⟨j, hj⟩ => ?_⟩
    · have hjlt : j.val < rk b := by have := j.isLt; dsimp only [pairRk, optRk] at this; omega
      have h0 := hch ⟨j.val, hjlt⟩
      simpa [LayerTree.ofBOnly, optRk, hjlt] using ⟨h0.2.1, h0.2.2.1, h0.1⟩
    · have hjlt : j.val < rk b := by have := j.isLt; dsimp only [pairRk, optRk] at this; omega
      exact (hch ⟨j.val, hjlt⟩).2.1
    · have hjlt : j.val < rk b := by have := j.isLt; dsimp only [pairRk, optRk] at this; omega
      exact (hch ⟨j.val, hjlt⟩).2.2.2 _ _ hj

theorem LayerTree.ofBOnly_graftB {Γ : Type u} {rk : Γ → Nat} :
    ∀ (t : RTree Γ rk) (hV : (LayerTree.ofBOnly t).Valid) (hB : (LayerTree.ofBOnly t).hasBOrHash)
      (repl : List Nat → RTree Γ rk) (path : List Nat),
      (LayerTree.ofBOnly t).graftB hV hB repl path = t
  | .node b ch, hV, hB, repl, path => by
    dsimp only [LayerTree.ofBOnly, LayerTree.graftB]
    congr 1; funext j
    exact LayerTree.ofBOnly_graftB (ch j) _ _ repl (path ++ [j.val])

/-- Explicit finite list of all `#`-leaf paths in `L` rooted at `cur`. -/
def LayerTree.hashList {Γ : Type u} {rk : Γ → Nat} :
    LayerTree Γ rk → List Nat → List (List Nat)
  | .hash, cur => [cur]
  | .node _ _ ch, cur =>
    (List.finRange _).flatMap fun j => (ch j).hashList (cur ++ [j.val])

theorem LayerTree.mem_hashList_iff {Γ : Type u} {rk : Γ → Nat} :
    ∀ (L : LayerTree Γ rk) (cur target : List Nat),
      target ∈ L.hashList cur ↔ L.hasHashPath cur target
  | .hash, cur, target => by
    simp [LayerTree.hashList, LayerTree.hasHashPath, eq_comm]
  | .node _ _ ch, cur, target => by
    simp only [LayerTree.hashList, LayerTree.hasHashPath, List.mem_flatMap]
    constructor
    · rintro ⟨j, _, hj⟩; exact ⟨j, (LayerTree.mem_hashList_iff (ch j) _ target).mp hj⟩
    · rintro ⟨j, hj⟩; exact ⟨j, List.mem_finRange _, (LayerTree.mem_hashList_iff (ch j) _ target).mpr hj⟩

/-- Explicit finite list of all node positions (relative to `cur`) in `L`. -/
def LayerTree.allNodes {Γ : Type u} {rk : Γ → Nat} :
    LayerTree Γ rk → List Nat → List (List Nat)
  | .hash, cur => [cur]
  | .node _ _ ch, cur =>
    cur :: (List.finRange _).flatMap fun j => (ch j).allNodes (cur ++ [j.val])

theorem LayerTree.mem_allNodes_root {Γ : Type u} {rk : Γ → Nat} (L : LayerTree Γ rk) (cur : List Nat) :
    cur ∈ L.allNodes cur := by
  cases L <;> simp [LayerTree.allNodes]

theorem LayerTree.mem_allNodes_child {Γ : Type u} {rk : Γ → Nat}
    {a b : Option Γ} {ch : Fin (pairRk rk a b) → LayerTree Γ rk}
    (cur q : List Nat) (j : Fin (pairRk rk a b)) (hq : q ∈ (ch j).allNodes (cur ++ [j.val])) :
    q ∈ (LayerTree.node a b ch).allNodes cur := by
  simp only [LayerTree.allNodes, List.mem_cons, List.mem_flatMap]
  right; exact ⟨j, List.mem_finRange _, hq⟩

/-- Finite subtree emitted when `T.lbl q ≠ none` and `¬ T.InfSub q`. -/
noncomputable def LimTree.finSubtree {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk)
    (q : List Nat) (hne : T.lbl q ≠ none) (hNotInf : ¬ T.InfSub q) : RTree Γ rk :=
  have hex : ∃ d : Nat, ∀ r : List Nat, r.length = d → T.lbl (q ++ r) = none := by
    have hnf := Classical.not_forall.mp hNotInf
    refine ⟨Classical.choose hnf, fun r hr => ?_⟩
    exact Classical.byContradiction fun hne' => Classical.choose_spec hnf ⟨r, hr, hne'⟩
  T.finTreeOf (Classical.choose hex) q hne (Classical.choose_spec hex)

theorem LimTree.finSubtree_labelAt? {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk)
    (q : List Nat) (hne : T.lbl q ≠ none) (hNotInf : ¬ T.InfSub q)
    (r : List Nat) (hr : r ∈ (T.finSubtree q hne hNotInf).posList) :
    (T.finSubtree q hne hNotInf).labelAt? r = T.lbl (q ++ r) :=
  T.finTreeOf_labelAt? _ q hne _ r hr

/-- Non-A branch of `buildLayer` at position `q` with `T.lbl q ≠ none`. -/
noncomputable def buildLayerTail {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk)
    (q : List Nat) (hne : T.lbl q ≠ none) : LayerTree Γ rk :=
  if hInf : T.InfSub q then LayerTree.hash
  else LayerTree.ofBOnly (T.finSubtree q hne hInf)

/-- Child function of `buildLayer` when `T.lbl p = some b`. -/
noncomputable def buildLayerChild {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk)
    (a : Γ) (rec : (j : Fin (rk a)) → LayerTree Γ rk)
    (p : List Nat) (b : Γ) (hB : T.lbl p = some b)
    (j : Fin (pairRk rk (some a) (some b))) : LayerTree Γ rk :=
  if hA : j.val < rk a then rec ⟨j.val, hA⟩
  else
    have hjB : j.val < rk b := by have := j.isLt; dsimp only [pairRk, optRk] at this; omega
    buildLayerTail T (p ++ [j.val]) ((T.child_iff p b j.val hB).mpr hjB)

/-- Helper dispatching on `T.lbl p` with an explicit equality proof. -/
noncomputable def buildLayerAux {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk)
    (a : Γ) (ch : Fin (rk a) → RTree Γ rk) (rec : (j : Fin (rk a)) → LayerTree Γ rk)
    (p : List Nat) : (bOpt : Option Γ) → T.lbl p = bOpt → LayerTree Γ rk
  | none, _ => LayerTree.ofAOnly (.node a ch)
  | some b, hB => LayerTree.node (some a) (some b) (buildLayerChild T a rec p b hB)

/-- Build the finite arbitrary-rank comb layer between a definite track-A tree `A` and the
    pointwise limit tree `T` at position `p`. -/
noncomputable def buildLayer {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk) :
    RTree Γ rk → List Nat → LayerTree Γ rk
  | .node a ch, p =>
    buildLayerAux T a ch (fun j => buildLayer T (ch j) (p ++ [j.val])) p (T.lbl p) rfl

theorem buildLayer_eq_none {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk)
    (a : Γ) (ch : Fin (rk a) → RTree Γ rk) (p : List Nat) (hB : T.lbl p = none) :
    buildLayer T (.node a ch) p = LayerTree.ofAOnly (.node a ch) := by
  change buildLayerAux T a ch (fun j => buildLayer T (ch j) (p ++ [j.val])) p (T.lbl p) rfl = _
  have hAux : ∀ (o : Option Γ) (ho : T.lbl p = o), o = none →
      buildLayerAux T a ch (fun j => buildLayer T (ch j) (p ++ [j.val])) p o ho =
      LayerTree.ofAOnly (.node a ch) := by
    intro o ho h; subst h; rfl
  exact hAux (T.lbl p) rfl hB

theorem buildLayer_eq_some {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk)
    (a : Γ) (ch : Fin (rk a) → RTree Γ rk) (p : List Nat) (b : Γ) (hB : T.lbl p = some b) :
    buildLayer T (.node a ch) p =
      LayerTree.node (some a) (some b)
        (buildLayerChild T a (fun j => buildLayer T (ch j) (p ++ [j.val])) p b hB) := by
  change buildLayerAux T a ch (fun j => buildLayer T (ch j) (p ++ [j.val])) p (T.lbl p) rfl = _
  have hAux : ∀ (o : Option Γ) (ho : T.lbl p = o) (hEq : o = some b),
      buildLayerAux T a ch (fun j => buildLayer T (ch j) (p ++ [j.val])) p o ho =
      LayerTree.node (some a) (some b)
        (buildLayerChild T a (fun j => buildLayer T (ch j) (p ++ [j.val])) p b (ho.trans hEq)) := by
    intro o ho hEq; subst hEq; rfl
  exact hAux (T.lbl p) rfl hB

theorem LayerTree.extractA_congr {Γ : Type u} {rk : Γ → Nat}
    {L1 L2 : LayerTree Γ rk} (hEq : L1 = L2)
    (hV1 : L1.Valid) (hA1 : L1.hasA) (hV2 : L2.Valid) (hA2 : L2.hasA) :
    L1.extractA hV1 hA1 = L2.extractA hV2 hA2 := by
  subst hEq; rfl

theorem LayerTree.graftB_congr {Γ : Type u} {rk : Γ → Nat}
    {L1 L2 : LayerTree Γ rk} (hEq : L1 = L2)
    (hV1 : L1.Valid) (hB1 : L1.hasBOrHash) (hV2 : L2.Valid) (hB2 : L2.hasBOrHash)
    (repl : List Nat → RTree Γ rk) (path : List Nat) :
    L1.graftB hV1 hB1 repl path = L2.graftB hV2 hB2 repl path := by
  subst hEq; rfl

theorem buildLayer_valid_hasA {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk) :
    ∀ (A : RTree Γ rk) (p : List Nat),
      (buildLayer T A p).Valid ∧
      (buildLayer T A p).hasA ∧
      (T.lbl p ≠ none → (buildLayer T A p).hasBOrHash) ∧
      (T.lbl p = none → (buildLayer T A p).noB) ∧
      (buildLayer T A p ≠ .hash)
  | .node a ch, p => by
    cases hB : T.lbl p with
    | none =>
      rw [buildLayer_eq_none T a ch p hB]
      have hA := LayerTree.ofAOnly_props (RTree.node a ch)
      refine ⟨hA.1, hA.2.1, fun h => False.elim (h rfl), fun _ => hA.2.2.1, fun h => by
        dsimp only [LayerTree.ofAOnly] at h; cases h⟩
    | some b =>
      rw [buildLayer_eq_some T a ch p b hB]
      refine ⟨⟨Or.inl (Option.some_ne_none _), fun j => ?_⟩,
              Option.some_ne_none _,
              fun _ => Option.some_ne_none _,
              (fun h => by cases h),
              (fun h => by cases h)⟩
      dsimp only [buildLayerChild]
      by_cases hA : j.val < rk a
      · rw [dite_eq_left hA]
        have hih := buildLayer_valid_hasA T (ch ⟨j.val, hA⟩) (p ++ [j.val])
        have hchild := T.child_iff p b j.val hB
        refine ⟨by simpa [optRk, hA] using hih.2.1, ?_, hih.1⟩
        by_cases hBj : j.val < rk b
        · simpa [optRk, hBj] using hih.2.2.1 (hchild.mpr hBj)
        · have hnone : T.lbl (p ++ [j.val]) = none :=
            Classical.byContradiction fun hne => hBj (hchild.mp hne)
          simpa [optRk, hBj] using hih.2.2.2.1 hnone
      · rw [dite_eq_right hA]
        have hjB : j.val < rk b := by
          have := j.isLt; dsimp only [pairRk, optRk] at this; omega
        dsimp only [buildLayerTail]
        by_cases hInf : T.InfSub (p ++ [j.val])
        · rw [dite_eq_left hInf]
          simp [optRk, hA, hjB, LayerTree.noA, LayerTree.hasBOrHash, LayerTree.Valid]
        · rw [dite_eq_right hInf]
          have hBp := LayerTree.ofBOnly_props (T.finSubtree (p ++ [j.val]) ((T.child_iff p b j.val hB).mpr hjB) hInf)
          simpa [optRk, hA, hjB] using ⟨hBp.2.1, hBp.2.2.1, hBp.1⟩

theorem buildLayer_hasHash {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk) :
    ∀ (A : RTree Γ rk) (p : List Nat), T.InfSub p → (buildLayer T A p).hasHash
  | .node a ch, p, hInf => by
    have hne : T.lbl p ≠ none := T.infSub_ne_none p hInf
    cases hB : T.lbl p with
    | none => exact False.elim (hne hB)
    | some b =>
      rw [buildLayer_eq_some T a ch p b hB]
      rcases T.infSub_child_exists p b hB hInf with ⟨j0, hj0Inf⟩
      let j' : Fin (pairRk rk (some a) (some b)) :=
        ⟨j0.val, Nat.lt_of_lt_of_le j0.isLt (Nat.le_max_right _ _)⟩
      refine ⟨j', ?_⟩
      dsimp only [buildLayerChild, j']
      by_cases hA : j0.val < rk a
      · rw [dite_eq_left hA]
        exact buildLayer_hasHash T (ch ⟨j0.val, hA⟩) (p ++ [j0.val]) hj0Inf
      · rw [dite_eq_right hA]
        dsimp only [buildLayerTail]
        rw [dite_eq_left hj0Inf]; trivial

theorem buildLayer_extractA {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk) :
    ∀ (A : RTree Γ rk) (p : List Nat) (hV : (buildLayer T A p).Valid) (hA : (buildLayer T A p).hasA),
      (buildLayer T A p).extractA hV hA = A
  | .node a ch, p, hV, hA => by
    cases hB : T.lbl p with
    | none =>
      have hEq := buildLayer_eq_none T a ch p hB
      rw [LayerTree.extractA_congr hEq hV hA (LayerTree.ofAOnly_props _).1 (LayerTree.ofAOnly_props _).2.1]
      exact LayerTree.ofAOnly_extractA (.node a ch) _ _
    | some b =>
      have hEq := buildLayer_eq_some T a ch p b hB
      have hV2 := hEq ▸ hV
      rw [LayerTree.extractA_congr hEq hV hA hV2 (Option.some_ne_none _)]
      dsimp only [LayerTree.extractA]
      congr 1; funext j
      let j' : Fin (pairRk rk (some a) (some b)) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_left _ _)⟩
      have hchEq : buildLayerChild T a (fun k => buildLayer T (ch k) (p ++ [k.val])) p b hB j' =
          buildLayer T (ch j) (p ++ [j.val]) := by
        dsimp only [buildLayerChild, j']; rw [dite_eq_left j.isLt]
      have hP := buildLayer_valid_hasA T (ch j) (p ++ [j.val])
      rw [LayerTree.extractA_congr hchEq _ _ hP.1 hP.2.1]
      exact buildLayer_extractA T (ch j) (p ++ [j.val]) hP.1 hP.2.1

theorem buildLayer_hashPath_spec {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk) :
    ∀ (A : RTree Γ rk) (p q : List Nat),
      (buildLayer T A p).hasHashPath p q →
      T.InfSub q ∧ ∃ r : List Nat, q = p ++ r ∧ A.subtreeAt? r = none
  | .node a ch, p, q, hpth => by
    cases hB : T.lbl p with
    | none =>
      rw [buildLayer_eq_none T a ch p hB] at hpth
      exact False.elim ((LayerTree.ofAOnly_props _).2.2.2 p q hpth)
    | some b =>
      rw [buildLayer_eq_some T a ch p b hB] at hpth
      rcases hpth with ⟨j, hj⟩
      dsimp only [buildLayerChild] at hj
      by_cases hA : j.val < rk a
      · rw [dite_eq_left hA] at hj
        rcases buildLayer_hashPath_spec T (ch ⟨j.val, hA⟩) (p ++ [j.val]) q hj with
          ⟨hInf, r', hr', hsub⟩
        refine ⟨hInf, j.val :: r', by simpa [List.append_assoc] using hr', ?_⟩
        simpa [RTree.subtreeAt?, hA] using hsub
      · rw [dite_eq_right hA] at hj
        dsimp only [buildLayerTail] at hj
        by_cases hInf : T.InfSub (p ++ [j.val])
        · rw [dite_eq_left hInf] at hj
          dsimp only [LayerTree.hasHashPath] at hj
          subst hj
          refine ⟨hInf, [j.val], rfl, ?_⟩
          simp [RTree.subtreeAt?, hA]
        · rw [dite_eq_right hInf] at hj
          exact False.elim ((LayerTree.ofBOnly_props _).2.2.2 _ _ hj)

theorem buildLayer_graftB_eq {Γ : Type u} {rk : Γ → Nat} (T : LimTree Γ rk) :
    ∀ (A : RTree Γ rk) (p : List Nat) (hV : (buildLayer T A p).Valid)
      (hBne : T.lbl p ≠ none)
      (t : RTree Γ rk) (sub_p : RTree Γ rk),
      t.subtreeAt? p = some sub_p →
      (∀ u ∈ (buildLayer T A p).allNodes p, t.labelAt? u = T.lbl u) →
      ∀ (repl : List Nat → RTree Γ rk),
      (∀ q, (buildLayer T A p).hasHashPath p q → t.subtreeAt? q = some (repl q)) →
      (buildLayer T A p).graftB hV ((buildLayer_valid_hasA T A p).2.2.1 hBne) repl p = sub_p
  | .node a ch, p, hV, hBne, t, sub_p, hsub, hAgree, repl, hRepl => by
    let b := Option.get (T.lbl p) (Option.isSome_iff_ne_none.mpr hBne)
    have hB : T.lbl p = some b := (Option.some_get (Option.isSome_iff_ne_none.mpr hBne)).symm
    have hrootLbl : t.labelAt? p = some b := by
      have := hAgree p (LayerTree.mem_allNodes_root _ p)
      rwa [hB] at this
    cases sub_p with
    | node b' chSub =>
      have hbb : b' = b := by
        have : (t.subtreeAt? p).map RTree.label = some b := hrootLbl
        rw [hsub] at this; exact Option.some.inj this
      let chSub' : Fin (rk b) → RTree Γ rk := hbb ▸ chSub
      have hsub' : t.subtreeAt? p = some (RTree.node b chSub') := by
        have hnode : RTree.node b' chSub = RTree.node b chSub' := by cases hbb; rfl
        rwa [hnode] at hsub
      suffices hGoal : (buildLayer T (.node a ch) p).graftB hV ((buildLayer_valid_hasA T (.node a ch) p).2.2.1 hBne) repl p =
          RTree.node b chSub' by
        cases hbb; exact hGoal
      have hEq := buildLayer_eq_some T a ch p b hB
      have hV2 := hEq ▸ hV
      let fCh := buildLayerChild T a (fun k => buildLayer T (ch k) (p ++ [k.val])) p b hB
      have hAgree2 : ∀ u ∈ (LayerTree.node (some a) (some b) fCh).allNodes p, t.labelAt? u = T.lbl u := by
        rwa [← hEq]
      have hRepl2 : ∀ q, (LayerTree.node (some a) (some b) fCh).hasHashPath p q → t.subtreeAt? q = some (repl q) := by
        rwa [← hEq]
      rw [LayerTree.graftB_congr hEq hV _ hV2 (Option.some_ne_none _)]
      dsimp only [LayerTree.graftB]
      congr 1; funext j
      let j' : Fin (pairRk rk (some a) (some b)) :=
        ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_max_right _ _)⟩
      have hsubChild : t.subtreeAt? (p ++ [j.val]) = some (chSub' j) := by
        rw [RTree.subtreeAt?_append, hsub']
        simp [Option.bind, RTree.subtreeAt?, j.isLt]
      by_cases hA : j.val < rk a
      · have hchEq : fCh j' = buildLayer T (ch ⟨j.val, hA⟩) (p ++ [j.val]) := by
          dsimp only [fCh, buildLayerChild, j']; rw [dite_eq_left hA]
        have hP := buildLayer_valid_hasA T (ch ⟨j.val, hA⟩) (p ++ [j.val])
        have hBneJ : T.lbl (p ++ [j.val]) ≠ none := (T.child_iff p b j.val hB).mpr j.isLt
        have hAgreeJ : ∀ u ∈ (buildLayer T (ch ⟨j.val, hA⟩) (p ++ [j.val])).allNodes (p ++ [j.val]),
            t.labelAt? u = T.lbl u := fun u hu =>
          hAgree2 u (LayerTree.mem_allNodes_child p u j' (by rw [hchEq]; exact hu))
        have hReplJ : ∀ q, (buildLayer T (ch ⟨j.val, hA⟩) (p ++ [j.val])).hasHashPath (p ++ [j.val]) q →
            t.subtreeAt? q = some (repl q) := fun q hq =>
          hRepl2 q ⟨j', by rw [hchEq]; exact hq⟩
        rw [LayerTree.graftB_congr hchEq _ _ hP.1 (hP.2.2.1 hBneJ)]
        exact buildLayer_graftB_eq T (ch ⟨j.val, hA⟩) (p ++ [j.val]) hP.1 hBneJ t (chSub' j) hsubChild hAgreeJ repl hReplJ
      · by_cases hInf : T.InfSub (p ++ [j.val])
        · have hchEq : fCh j' = LayerTree.hash := by
            dsimp only [fCh, buildLayerChild, j']; rw [dite_eq_right hA]
            dsimp only [buildLayerTail]; rw [dite_eq_left hInf]
          rw [LayerTree.graftB_congr hchEq _ _ trivial trivial]
          dsimp only [LayerTree.graftB]
          have hrp := hRepl2 (p ++ [j.val]) ⟨j', by rw [hchEq]; rfl⟩
          exact Option.some.inj (hrp.symm.trans hsubChild)
        · have hneJ : T.lbl (p ++ [j.val]) ≠ none := (T.child_iff p b j.val hB).mpr j.isLt
          let ft := T.finSubtree (p ++ [j.val]) hneJ hInf
          have hchEq : fCh j' = LayerTree.ofBOnly ft := by
            dsimp only [fCh, buildLayerChild, j']; rw [dite_eq_right hA]
            dsimp only [buildLayerTail]; rw [dite_eq_right hInf]
          have hBp := LayerTree.ofBOnly_props ft
          rw [LayerTree.graftB_congr hchEq _ _ hBp.1 hBp.2.2.1]
          rw [LayerTree.ofBOnly_graftB ft hBp.1 hBp.2.2.1 repl (p ++ [j.val])]
          have hNodes : ∀ (s : RTree Γ rk) (cur r : List Nat),
              r ∈ s.posList → cur ++ r ∈ (LayerTree.ofBOnly s).allNodes cur := by
            intro s
            induction s with
            | node c chs ihs =>
              intro cur r hr
              cases r with
              | nil => simpa using LayerTree.mem_allNodes_root (LayerTree.ofBOnly (.node c chs)) cur
              | cons k r' =>
                simp only [RTree.posList, List.mem_cons, List.mem_flatMap, List.mem_map] at hr
                rcases hr with hnil | ⟨k', _, r'', hr'', heq⟩
                · cases hnil
                · have hkk : k'.val = k := (List.cons.inj heq).1
                  have hrr : r'' = r' := (List.cons.inj heq).2
                  subst hkk; subst hrr
                  let k0 : Fin (pairRk rk none (some c)) := ⟨k'.val, by dsimp [pairRk, optRk]; omega⟩
                  have hchild := ihs k' (cur ++ [k'.val]) r'' hr''
                  have hmem := LayerTree.mem_allNodes_child
                    (a := none) (b := some c)
                    (ch := fun j => LayerTree.ofBOnly (chs ⟨j.val, by have := j.isLt; dsimp [pairRk, optRk] at this; omega⟩))
                    cur (cur ++ [k'.val] ++ r'') k0 hchild
                  simpa [LayerTree.ofBOnly, List.append_assoc] using hmem
          apply RTree.eq_of_labelAt?_eq
          intro r hr
          have hftLbl : ft.labelAt? r = T.lbl ((p ++ [j.val]) ++ r) :=
            T.finSubtree_labelAt? (p ++ [j.val]) hneJ hInf r hr
          have hInAll : (p ++ [j.val]) ++ r ∈ (LayerTree.ofBOnly ft).allNodes (p ++ [j.val]) :=
            hNodes ft (p ++ [j.val]) r hr
          have htAgree : t.labelAt? ((p ++ [j.val]) ++ r) = T.lbl ((p ++ [j.val]) ++ r) :=
            hAgree2 _ (LayerTree.mem_allNodes_child p _ j' (by rw [hchEq]; exact hInAll))
          have hsubLbl : (chSub' j).labelAt? r = t.labelAt? ((p ++ [j.val]) ++ r) := by
            simp only [RTree.labelAt?, RTree.subtreeAt?_append, hsubChild, Option.bind]
          rw [hftLbl, hsubLbl, htAgree]

/-! ### 8.4 Full Unbounded-Rank Comb Extraction & Equivalence Theorem -/

/-- Helper to extract a definite subtree when `t.subtreeAt? p ≠ none`. -/
noncomputable def getSubtree {Γ : Type u} {rk : Γ → Nat}
    (t : RTree Γ rk) (p : List Nat) (h : t.subtreeAt? p ≠ none) : RTree Γ rk :=
  Option.get (t.subtreeAt? p) (Option.isSome_iff_ne_none.mpr h)

theorem getSubtree_spec {Γ : Type u} {rk : Γ → Nat}
    (t : RTree Γ rk) (p : List Nat) (h : t.subtreeAt? p ≠ none) :
    t.subtreeAt? p = some (getSubtree t p h) :=
  (Option.some_get (Option.isSome_iff_ne_none.mpr h)).symm

theorem getSubtree_congr {Γ : Type u} {rk : Γ → Nat}
    (t : RTree Γ rk) {p1 p2 : List Nat} (hp : p1 = p2)
    (h1 : t.subtreeAt? p1 ≠ none) (h2 : t.subtreeAt? p2 ≠ none) :
    getSubtree t p1 h1 = getSubtree t p2 h2 := by
  subst hp; rfl

/-- Inductive state of the layer-by-layer Ramsey comb extraction at `#`-depth `k`. -/
structure CombStage {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (t : Nat → RTree Γ rk) (T : LimTree Γ rk) (k : Nat) where
  paths : List (List Nat)
  idx : Nat → Nat
  pState : List Nat → Q
  qState : List Nat → Q
  hPathsInf : ∀ p ∈ paths, T.InfSub p
  hMono : StrictMonoNat idx
  hInDom : ∀ p ∈ paths, ∀ n, (t (idx n)).subtreeAt? p ≠ none
  hPair : ∀ p (hp : p ∈ paths) (i j : Nat), i < j →
    M.RunAt (tconvOpt2
      (some (getSubtree (t (idx i)) p (hInDom p hp i)))
      (some (getSubtree (t (idx j)) p (hInDom p hp j)))) (pState p)
  hTail : k > 0 → ∀ p (hp : p ∈ paths) (n : Nat),
    M.RunAt (tconvOpt2 none (some (getSubtree (t (idx n)) p (hInDom p hp n)))) (qState p)
  hAcc0 : k = 0 → M.acc (pState [])
  hRoot0 : k = 0 → [] ∈ paths

/-- **Unconditional Completeness of Unbounded-Rank `combNBTA` from Arbitrary Cliques (Appendix A.5 / Lemma 16)**:
    For ANY finite ranked alphabet `(Γ, rk)` of arbitrary unbounded rank `r_max` and ANY finite
    deterministic 2-tape bottom-up tree automaton `M : SyncDTA Γ rk Q`, every infinite directed
    clique in `R(M)` yields a valid comb generator `C : CombGen Γ rk` accepted by `combNBTA M`. -/
theorem combNBTA_complete_of_clique {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    [FinType Γ] [FinType Q] (M : SyncDTA Γ rk Q) :
    ExistsRam (RTree Γ rk) (fun t1 t2 => M.Accepts (tconvFull (pair2F t1 t2))) →
      ∃ C : CombGen Γ rk, CombNBTAAccepts M C := by
  rintro ⟨tRaw, htInj, htClq⟩
  -- 1. Extract pointwise-convergent subsequence and ranked-complete limit tree `T`.
  rcases seq_compact (fun n m => (tRaw n).labelAt? (decodeList m)) with ⟨lim, sub0, hsub0, hlim⟩
  let t : Nat → RTree Γ rk := fun n => tRaw (sub0 n)
  have ht_inj : Function.Injective t := fun i j h => by
    have hsubEq : sub0 i = sub0 j := htInj h
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hsubEq (Nat.ne_of_lt (hsub0 i j hlt))
    · exact heq
    · exact absurd hsubEq.symm (Nat.ne_of_lt (hsub0 j i hgt))
  have ht_clq : ∀ i j, i < j → M.Accepts (tconvOpt2 (some (t i)) (some (t j))) := fun i j hij => by
    have h := htClq (sub0 i) (sub0 j) (hsub0 i j hij)
    dsimp only at h
    rwa [tconvFull_pair2F] at h
  have hAgreeAt : ∀ p n, encodeList p ≤ n → (t n).labelAt? p = lim (encodeList p) := fun p n hn => by
    have := hlim n (encodeList p) hn
    rwa [decodeList_encodeList] at this
  have hAgreeList : ∀ (L : List (List Nat)), ∃ N, ∀ n ≥ N, ∀ p ∈ L, (t n).labelAt? p = lim (encodeList p) := by
    intro L
    induction L with
    | nil => exact ⟨0, fun _ _ _ h => nomatch h⟩
    | cons p ps ih =>
      rcases ih with ⟨N, hN⟩
      refine ⟨max N (encodeList p), fun n hn u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact hAgreeAt u n (Nat.le_trans (Nat.le_max_right _ _) hn)
      · exact hN n (Nat.le_trans (Nat.le_max_left _ _) hn) u hmem
  let T : LimTree Γ rk := {
    lbl := fun p => lim (encodeList p)
    root_some := by
      have h := hAgreeAt [] (encodeList []) (Nat.le_refl _)
      rw [← h]; cases t (encodeList []) with | node a _ => simp [RTree.labelAt?, RTree.subtreeAt?]
    child_iff := fun p b j hb => by
      let N := max (encodeList p) (encodeList (p ++ [j]))
      have hp := hAgreeAt p N (Nat.le_max_left _ _)
      have hc := hAgreeAt (p ++ [j]) N (Nat.le_max_right _ _)
      rw [hb] at hp
      rw [← hc, RTree.labelAt?_ne_none_iff, RTree.subtreeAt?_append]
      cases hsub : (t N).subtreeAt? p with
      | none => simp [RTree.labelAt?, hsub] at hp
      | some sp =>
        cases sp with
        | node b' ch' =>
          have hbb : b' = b := by simp [RTree.labelAt?, hsub, RTree.label] at hp; exact hp
          subst hbb
          simp only [Option.bind, RTree.subtreeAt?]
          by_cases hj : j < rk b'
          · rw [dite_eq_left hj]; simp [hj]
          · rw [dite_eq_right hj]; simp [hj]
    none_child := fun p j hp => by
      let N := max (encodeList p) (encodeList (p ++ [j]))
      have h1 := hAgreeAt p N (Nat.le_max_left _ _)
      have h2 := hAgreeAt (p ++ [j]) N (Nat.le_max_right _ _)
      rw [hp] at h1
      rw [← h2]
      have hsub : (t N).subtreeAt? p = none := by
        cases h : (t N).subtreeAt? p with
        | none => rfl
        | some s => simp [RTree.labelAt?, h] at h1
      simp [RTree.labelAt?, RTree.subtreeAt?_append, hsub]
  }
  -- 2. Show `T.InfSub []` (otherwise `t n` stabilizes to a finite tree, contradicting `ht_inj`).
  have hInfRoot : T.InfSub [] := by
    intro d
    exact Classical.byContradiction fun hnone => by
      have hzero : ∀ r : List Nat, r.length = d → T.lbl ([] ++ r) = none := fun r hr =>
        Classical.byContradiction fun hne => hnone ⟨r, hr, hne⟩
      let ft := T.finTreeOf d [] T.root_some hzero
      rcases hAgreeList ft.posList with ⟨N, hN⟩
      have hEqN : ∀ n ≥ N, ft = t n := fun n hn => by
        apply RTree.eq_of_labelAt?_eq
        intro r hr
        rw [T.finTreeOf_labelAt? d [] T.root_some hzero r hr]
        exact (hN n hn r hr).symm
      have heq : t N = t (N + 1) := (hEqN N (Nat.le_refl N)).symm.trans (hEqN (N + 1) (Nat.le_succ N))
      exact Nat.ne_of_lt (Nat.lt_succ_self N) (ht_inj heq)
  -- 3. Base stage `k = 0`: apply `ramsey2` to root accepting states.
  have hAccChoice : ∀ i j, i < j → ∃ q, M.acc q ∧ M.RunAt (tconvOpt2 (some (t i)) (some (t j))) q :=
    fun i j hij => ht_clq i j hij
  let qDummy : Q := Classical.choose (hAccChoice 0 1 (by omega))
  let col0 : Nat → Nat → Q := fun i j =>
    if h : i < j then Classical.choose (hAccChoice i j h) else qDummy
  rcases ramsey2 col0 with ⟨qF, g0, hg0, hcol0⟩
  have hqF_spec : ∀ i j, i < j → M.acc qF ∧ M.RunAt (tconvOpt2 (some (t (g0 i))) (some (t (g0 j)))) qF := by
    intro i j hij
    have hlt : g0 i < g0 j := hg0 i j hij
    have hEq : col0 (g0 i) (g0 j) = qF := hcol0 i j hij
    dsimp only [col0] at hEq
    rw [dite_eq_left hlt] at hEq
    rw [← hEq]
    exact Classical.choose_spec (hAccChoice (g0 i) (g0 j) hlt)
  let stage0 : CombStage M t T 0 := {
    paths := [[]]
    idx := g0
    pState := fun _ => qF
    qState := fun _ => qF
    hPathsInf := fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact hInfRoot
    hMono := hg0
    hInDom := fun p hp n => by rcases List.mem_singleton.mp hp with rfl; simp [RTree.subtreeAt?]
    hPair := fun p hp i j hij => by
      rcases List.mem_singleton.mp hp with rfl
      have hsubI : getSubtree (t (g0 i)) [] (by simp [RTree.subtreeAt?]) = t (g0 i) :=
        Option.some.inj (by simpa [RTree.subtreeAt?] using (getSubtree_spec (t (g0 i)) [] (by simp [RTree.subtreeAt?])).symm)
      have hsubJ : getSubtree (t (g0 j)) [] (by simp [RTree.subtreeAt?]) = t (g0 j) :=
        Option.some.inj (by simpa [RTree.subtreeAt?] using (getSubtree_spec (t (g0 j)) [] (by simp [RTree.subtreeAt?])).symm)
      rw [hsubI, hsubJ]
      exact (hqF_spec i j hij).2
    hTail := fun h => by omega
    hAcc0 := fun _ => (hqF_spec 0 1 (by omega)).1
    hRoot0 := fun _ => List.mem_cons_self
  }
  -- 4. Inductive step `k → k + 1`: build layers from `a_k = st.idx 0`, wait for agreement on
  --    all layer nodes, then extract homogeneous tail states (`pigeonhole_subseq`) and pair
  --    states (`ramsey2`) across ALL finite next `#`-leaf paths simultaneously!
  let nextStage : ∀ {k : Nat} (st : CombStage M t T k),
      { st' : CombStage M t T (k + 1) //
        (∃ sub : Nat → Nat, StrictMonoNat sub ∧ (∀ n, 0 < sub n) ∧
          (∀ n, st'.idx n = st.idx (sub n))) ∧
        (∀ p (hp : p ∈ st.paths) (q : List Nat),
          (buildLayer T (getSubtree (t (st.idx 0)) p (st.hInDom p hp 0)) p).hasHashPath p q →
          q ∈ st'.paths) ∧
        (∀ p (hp : p ∈ st.paths) (n : Nat) (u : List Nat),
          u ∈ (buildLayer T (getSubtree (t (st.idx 0)) p (st.hInDom p hp 0)) p).allNodes p →
          (t (st'.idx n)).labelAt? u = T.lbl u) } := fun {k} st => by
    let layerOf : (p : List Nat) → p ∈ st.paths → LayerTree Γ rk := fun p hp =>
      buildLayer T (getSubtree (t (st.idx 0)) p (st.hInDom p hp 0)) p
    let paths' : List (List Nat) :=
      st.paths.attach.flatMap fun ⟨p, hp⟩ => (layerOf p hp).hashList p
    let allB : List (List Nat) :=
      st.paths.attach.flatMap fun ⟨p, hp⟩ => (layerOf p hp).allNodes p
    have hMemPaths' : ∀ q, q ∈ paths' ↔
        ∃ p, ∃ hp : p ∈ st.paths, (layerOf p hp).hasHashPath p q := by
      intro q
      simp only [paths', List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨p, hp, hmem⟩
        exact ⟨p, hp, (LayerTree.mem_hashList_iff (layerOf p hp) p q).mp hmem⟩
      · rintro ⟨p, hp, hpth⟩
        exact ⟨p, hp, (LayerTree.mem_hashList_iff (layerOf p hp) p q).mpr hpth⟩
    have hPaths'Inf : ∀ q ∈ paths', T.InfSub q := by
      intro q hq
      rcases (hMemPaths' q).mp hq with ⟨p, hp, hpth⟩
      exact (buildLayer_hashPath_spec T _ p q hpth).1
    have hAgreed := hAgreeList (allB ++ paths')
    let N0 := Classical.choose hAgreed
    have hN0 : ∀ m ≥ N0, ∀ u ∈ allB ++ paths', (t m).labelAt? u = T.lbl u :=
      Classical.choose_spec hAgreed
    let N := max 1 N0
    have hAgreeFromN : ∀ n, ∀ u ∈ allB ++ paths', (t (st.idx (N + n))).labelAt? u = T.lbl u := by
      intro n u hu
      have hge : N0 ≤ st.idx (N + n) :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_right 1 N0) (Nat.le_add_right N n)) (st.hMono.ge_id (N + n))
      exact hN0 (st.idx (N + n)) hge u hu
    have hInDomN : ∀ q ∈ paths', ∀ n, (t (st.idx (N + n))).subtreeAt? q ≠ none := by
      intro q hq n
      rw [← RTree.labelAt?_ne_none_iff]
      rw [hAgreeFromN n q (List.mem_append_right _ hq)]
      exact T.infSub_ne_none q (hPaths'Inf q hq)
    -- Extract unique tail state `τ(n, q)` and pair state `σ(i, j, q)` via `SyncDTA.runAt_subtree`!
    have hTailEx : ∀ (n : Nat) (q : List Nat) (hq : q ∈ paths'),
        ∃ qT : Q, M.RunAt (tconvOpt2 none (some (getSubtree (t (st.idx (N + n))) q (hInDomN q hq n)))) qT := by
      intro n q hq
      rcases (hMemPaths' q).mp hq with ⟨p, hp, hpth⟩
      rcases (buildLayer_hashPath_spec T _ p q hpth).2 with ⟨r, rfl, hAnon⟩
      have hpos : 0 < N + n := by omega
      have hPair0 := st.hPair p hp 0 (N + n) hpos
      have hsubR : (getSubtree (t (st.idx (N + n))) p (st.hInDom p hp (N + n))).subtreeAt? r =
          some (getSubtree (t (st.idx (N + n))) (p ++ r) (hInDomN (p ++ r) hq n)) := by
        have h1 := getSubtree_spec (t (st.idx (N + n))) (p ++ r) (hInDomN (p ++ r) hq n)
        rw [RTree.subtreeAt?_append, getSubtree_spec (t (st.idx (N + n))) p (st.hInDom p hp (N + n))] at h1
        exact h1
      rcases SyncDTA.runAt_subtree M r _ _ _ _ hPair0 hsubR with ⟨qT, hrunT⟩
      have hoptNone : optSubtree (some (getSubtree (t (st.idx 0)) p (st.hInDom p hp 0))) r = none := hAnon
      rw [hoptNone] at hrunT
      exact ⟨qT, hrunT⟩
    have hPairEx : ∀ (i j : Nat) (_hij : i < j) (q : List Nat) (hq : q ∈ paths'),
        ∃ qP : Q, M.RunAt (tconvOpt2
          (some (getSubtree (t (st.idx (N + i))) q (hInDomN q hq i)))
          (some (getSubtree (t (st.idx (N + j))) q (hInDomN q hq j)))) qP := by
      intro i j hij q hq
      rcases (hMemPaths' q).mp hq with ⟨p, hp, hpth⟩
      rcases (buildLayer_hashPath_spec T _ p q hpth).2 with ⟨r, rfl, _⟩
      have hPairIJ := st.hPair p hp (N + i) (N + j) (Nat.add_lt_add_left hij N)
      have hsubI : (getSubtree (t (st.idx (N + i))) p (st.hInDom p hp (N + i))).subtreeAt? r =
          some (getSubtree (t (st.idx (N + i))) (p ++ r) (hInDomN (p ++ r) hq i)) := by
        have h1 := getSubtree_spec (t (st.idx (N + i))) (p ++ r) (hInDomN (p ++ r) hq i)
        rw [RTree.subtreeAt?_append, getSubtree_spec (t (st.idx (N + i))) p (st.hInDom p hp (N + i))] at h1
        exact h1
      have hsubJ : (getSubtree (t (st.idx (N + j))) p (st.hInDom p hp (N + j))).subtreeAt? r =
          some (getSubtree (t (st.idx (N + j))) (p ++ r) (hInDomN (p ++ r) hq j)) := by
        have h1 := getSubtree_spec (t (st.idx (N + j))) (p ++ r) (hInDomN (p ++ r) hq j)
        rw [RTree.subtreeAt?_append, getSubtree_spec (t (st.idx (N + j))) p (st.hInDom p hp (N + j))] at h1
        exact h1
      rcases SyncDTA.runAt_subtree M r _ _ _ _ hPairIJ hsubJ with ⟨qP, hrunP⟩
      have hoptSome : optSubtree (some (getSubtree (t (st.idx (N + i))) p (st.hInDom p hp (N + i)))) r =
          some (getSubtree (t (st.idx (N + i))) (p ++ r) (hInDomN (p ++ r) hq i)) := hsubI
      rw [hoptSome] at hrunP
      exact ⟨qP, hrunP⟩
    -- Pigeonhole on tail state vector `Fin paths'.length → Q`, then `ramsey2` on pair state vector!
    let tailVec : Nat → (Fin paths'.length → Q) := fun n idxQ =>
      Classical.choose (hTailEx n (paths'[idxQ.val]'idxQ.isLt) (List.getElem_mem idxQ.isLt))
    have hPig := pigeonhole_subseq tailVec
    let qVec := Classical.choose hPig
    let sub1 := Classical.choose (Classical.choose_spec hPig)
    have hsub1_mono : StrictMonoNat sub1 := (Classical.choose_spec (Classical.choose_spec hPig)).1
    have hsub1_eq : ∀ n, tailVec (sub1 n) = qVec := (Classical.choose_spec (Classical.choose_spec hPig)).2
    let pairVec : Nat → Nat → (Fin paths'.length → Q) := fun i j =>
      if h : i < j then fun idxQ =>
        Classical.choose (hPairEx (sub1 i) (sub1 j) (hsub1_mono i j h)
          (paths'[idxQ.val]'idxQ.isLt) (List.getElem_mem idxQ.isLt))
      else fun _ => qDummy
    have hRam := ramsey2 pairVec
    let pVec := Classical.choose hRam
    let sub2 := Classical.choose (Classical.choose_spec hRam)
    have hsub2_mono : StrictMonoNat sub2 := (Classical.choose_spec (Classical.choose_spec hRam)).1
    have hsub2_eq : ∀ i j, i < j → pairVec (sub2 i) (sub2 j) = pVec :=
      (Classical.choose_spec (Classical.choose_spec hRam)).2
    let sub : Nat → Nat := fun n => N + sub1 (sub2 n)
    have hsub_mono : StrictMonoNat sub := fun i j hij =>
      Nat.add_lt_add_left (hsub1_mono _ _ (hsub2_mono i j hij)) N
    have hsub_pos : ∀ n, 0 < sub n := fun n => by dsimp only [sub, N]; omega
    let pFn : List Nat → Q := fun q =>
      if h : ∃ idxQ : Fin paths'.length, paths'[idxQ.val]'idxQ.isLt = q then
        pVec (Classical.choose h)
      else qDummy
    let qFn : List Nat → Q := fun q =>
      if h : ∃ idxQ : Fin paths'.length, paths'[idxQ.val]'idxQ.isLt = q then
        qVec (Classical.choose h)
      else qDummy
    let st' : CombStage M t T (k + 1) := {
      paths := paths'
      idx := fun n => st.idx (sub n)
      pState := pFn
      qState := qFn
      hPathsInf := hPaths'Inf
      hMono := st.hMono.comp hsub_mono
      hInDom := fun q hq n => hInDomN q hq (sub1 (sub2 n))
      hPair := fun q hq i j hij => by
        have hexIdx : ∃ idxQ : Fin paths'.length, paths'[idxQ.val]'idxQ.isLt = q := by
          rcases List.getElem_of_mem hq with ⟨m, hm, hEq⟩
          exact ⟨⟨m, hm⟩, hEq⟩
        let idxQ := Classical.choose hexIdx
        have hidxEq : paths'[idxQ.val]'idxQ.isLt = q := Classical.choose_spec hexIdx
        have hpEq : pFn q = pVec idxQ := by
          dsimp only [pFn]; rw [dite_eq_left hexIdx]
        rw [hpEq]
        have hlt2 : sub2 i < sub2 j := hsub2_mono i j hij
        have hvEq := congrFun (hsub2_eq i j hij) idxQ
        dsimp only [pairVec] at hvEq
        rw [dite_eq_left hlt2] at hvEq
        rw [← hvEq]
        have hspec := Classical.choose_spec (hPairEx (sub1 (sub2 i)) (sub1 (sub2 j))
          (hsub1_mono _ _ hlt2) (paths'[idxQ.val]'idxQ.isLt) (List.getElem_mem idxQ.isLt))
        have hEqI : getSubtree (t (st.idx (N + sub1 (sub2 i)))) (paths'[idxQ.val]'idxQ.isLt)
            (hInDomN _ (List.getElem_mem idxQ.isLt) (sub1 (sub2 i))) =
            getSubtree (t (st.idx (sub i))) q (hInDomN q hq (sub1 (sub2 i))) :=
          getSubtree_congr (t (st.idx (N + sub1 (sub2 i)))) hidxEq _ _
        have hEqJ : getSubtree (t (st.idx (N + sub1 (sub2 j)))) (paths'[idxQ.val]'idxQ.isLt)
            (hInDomN _ (List.getElem_mem idxQ.isLt) (sub1 (sub2 j))) =
            getSubtree (t (st.idx (sub j))) q (hInDomN q hq (sub1 (sub2 j))) :=
          getSubtree_congr (t (st.idx (N + sub1 (sub2 j)))) hidxEq _ _
        rw [← hEqI, ← hEqJ]
        exact hspec
      hTail := fun _ q hq n => by
        have hexIdx : ∃ idxQ : Fin paths'.length, paths'[idxQ.val]'idxQ.isLt = q := by
          rcases List.getElem_of_mem hq with ⟨m, hm, hEq⟩
          exact ⟨⟨m, hm⟩, hEq⟩
        let idxQ := Classical.choose hexIdx
        have hidxEq : paths'[idxQ.val]'idxQ.isLt = q := Classical.choose_spec hexIdx
        have hqEq : qFn q = qVec idxQ := by
          dsimp only [qFn]; rw [dite_eq_left hexIdx]
        rw [hqEq]
        have hvEq := congrFun (hsub1_eq (sub2 n)) idxQ
        dsimp only [tailVec] at hvEq
        rw [← hvEq]
        have hspec := Classical.choose_spec (hTailEx (sub1 (sub2 n))
          (paths'[idxQ.val]'idxQ.isLt) (List.getElem_mem idxQ.isLt))
        have hEqN : getSubtree (t (st.idx (N + sub1 (sub2 n)))) (paths'[idxQ.val]'idxQ.isLt)
            (hInDomN _ (List.getElem_mem idxQ.isLt) (sub1 (sub2 n))) =
            getSubtree (t (st.idx (sub n))) q (hInDomN q hq (sub1 (sub2 n))) :=
          getSubtree_congr (t (st.idx (N + sub1 (sub2 n)))) hidxEq _ _
        rw [← hEqN]
        exact hspec
      hAcc0 := fun h => by cases h
      hRoot0 := fun h => by cases h
    }
    exact ⟨st', ⟨sub, hsub_mono, hsub_pos, fun _ => rfl⟩,
      fun p hp q hpth => (hMemPaths' q).mpr ⟨p, hp, hpth⟩,
      fun p hp n u hu => hAgreeFromN (sub1 (sub2 n)) u (List.mem_append_left _ (by
        simp only [allB, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
        exact ⟨p, hp, hu⟩))⟩
  -- 5. Iterate `nextStage` via `Nat.rec` to obtain stages for all `k : Nat`.
  let stages : (k : Nat) → CombStage M t T k :=
    Nat.rec stage0 fun _ st => (nextStage st).val
  have hStepSub : ∀ k, ∃ sub : Nat → Nat, StrictMonoNat sub ∧ (∀ n, 0 < sub n) ∧
      (∀ n, (stages (k + 1)).idx n = (stages k).idx (sub n)) :=
    fun k => (nextStage (stages k)).property.1
  have hStepHash : ∀ k p (hp : p ∈ (stages k).paths) (q : List Nat),
      (buildLayer T (getSubtree (t ((stages k).idx 0)) p ((stages k).hInDom p hp 0)) p).hasHashPath p q →
      q ∈ (stages (k + 1)).paths :=
    fun k => (nextStage (stages k)).property.2.1
  have hStepAgree : ∀ k p (hp : p ∈ (stages k).paths) (n : Nat) (u : List Nat),
      u ∈ (buildLayer T (getSubtree (t ((stages k).idx 0)) p ((stages k).hInDom p hp 0)) p).allNodes p →
      (t ((stages (k + 1)).idx n)).labelAt? u = T.lbl u :=
    fun k => (nextStage (stages k)).property.2.2
  -- Show `(stages (k + d)).idx n` always lies inside `(stages k).idx` (strictly past 0 if `d > 0`).
  have hStageEmbed : ∀ k d, ∃ emb : Nat → Nat, StrictMonoNat emb ∧
      (d > 0 → ∀ n, 0 < emb n) ∧
      (∀ n, (stages (k + d)).idx n = (stages k).idx (emb n)) := by
    intro k d
    induction d with
    | zero => exact ⟨id, fun _ _ h => h, fun h => by omega, fun _ => rfl⟩
    | succ d ih =>
      rcases ih with ⟨emb1, hM1, _, hEq1⟩
      rcases hStepSub (k + d) with ⟨sub, hMs, hPosS, hEqS⟩
      refine ⟨fun n => emb1 (sub n), hM1.comp hMs, fun _ n => ?_, fun n => ?_⟩
      · exact Nat.lt_of_lt_of_le (hPosS n) (hM1.ge_id (sub n))
      · rw [show k + (d + 1) = (k + d) + 1 by omega, hEqS n, hEq1 (sub n)]
  -- 6. Assemble the valid `CombGen Γ rk`!
  let dummyLayer := buildLayer T (t ((stages 0).idx 0)) []
  have hDummyP := buildLayer_valid_hasA T (t ((stages 0).idx 0)) []
  have hDummyH := buildLayer_hasHash T (t ((stages 0).idx 0)) [] hInfRoot
  let C : CombGen Γ rk := {
    layer := fun k p =>
      if hp : p ∈ (stages k).paths then
        buildLayer T (getSubtree (t ((stages k).idx 0)) p ((stages k).hInDom p hp 0)) p
      else dummyLayer
    valid := fun k p => by
      by_cases hp : p ∈ (stages k).paths
      · rw [dite_eq_left hp]; exact (buildLayer_valid_hasA T _ p).1
      · rw [dite_eq_right hp]; exact hDummyP.1
    hasA := fun k p => by
      by_cases hp : p ∈ (stages k).paths
      · rw [dite_eq_left hp]; exact (buildLayer_valid_hasA T _ p).2.1
      · rw [dite_eq_right hp]; exact hDummyP.2.1
    hasB := fun k p => by
      by_cases hp : p ∈ (stages k).paths
      · rw [dite_eq_left hp]
        exact (buildLayer_valid_hasA T _ p).2.2.1 (T.infSub_ne_none p ((stages k).hPathsInf p hp))
      · rw [dite_eq_right hp]; exact hDummyP.2.2.1 T.root_some
    notHash := fun k p => by
      by_cases hp : p ∈ (stages k).paths
      · rw [dite_eq_left hp]; exact (buildLayer_valid_hasA T _ p).2.2.2.2
      · rw [dite_eq_right hp]; exact hDummyP.2.2.2.2
    hasHash := fun k p => by
      by_cases hp : p ∈ (stages k).paths
      · rw [dite_eq_left hp]; exact buildLayer_hasHash T _ p ((stages k).hPathsInf p hp)
      · rw [dite_eq_right hp]; exact hDummyH
  }
  have hReachMem : ∀ k p, C.Reachable k p → p ∈ (stages k).paths := by
    intro k
    induction k with
    | zero => intro p hp; rw [hp]; exact (stages 0).hRoot0 rfl
    | succ k ih =>
      rintro q ⟨p, hRp, hpth⟩
      have hp : p ∈ (stages k).paths := ih p hRp
      have hLay : C.layer k p = buildLayer T (getSubtree (t ((stages k).idx 0)) p ((stages k).hInDom p hp 0)) p :=
        dite_eq_left hp
      rw [hLay] at hpth
      exact hStepHash k p hp q hpth
  -- 7. Prove `C.treeAt k p n = subTree (t ((stages (k + n)).idx 0)) p` on all `p ∈ (stages k).paths`!
  have hTreeAtEq : ∀ (n k : Nat) (p : List Nat) (hp : p ∈ (stages k).paths),
      (t ((stages (k + n)).idx 0)).subtreeAt? p = some (C.treeAt k p n) := by
    intro n
    induction n with
    | zero =>
      intro k p hp
      dsimp only [CombGen.treeAt]
      have hLay : C.layer k p = buildLayer T (getSubtree (t ((stages k).idx 0)) p ((stages k).hInDom p hp 0)) p :=
        dite_eq_left hp
      have hEx : (C.layer k p).extractA (C.valid k p) (C.hasA k p) =
          getSubtree (t ((stages k).idx 0)) p ((stages k).hInDom p hp 0) := by
        have hP := buildLayer_valid_hasA T (getSubtree (t ((stages k).idx 0)) p ((stages k).hInDom p hp 0)) p
        rw [LayerTree.extractA_congr hLay (C.valid k p) (C.hasA k p) hP.1 hP.2.1]
        exact buildLayer_extractA T _ p hP.1 hP.2.1
      rw [hEx]
      exact getSubtree_spec (t ((stages k).idx 0)) p ((stages k).hInDom p hp 0)
    | succ n' ih =>
      intro k p hp
      dsimp only [CombGen.treeAt]
      have hLay : C.layer k p = buildLayer T (getSubtree (t ((stages k).idx 0)) p ((stages k).hInDom p hp 0)) p :=
        dite_eq_left hp
      -- `(stages (k + (n' + 1))).idx 0 = (stages (k + 1)).idx m` for some `m`!
      rcases hStageEmbed (k + 1) n' with ⟨emb, _, _, hEmb⟩
      have hIdxEq : (stages (k + (n' + 1))).idx 0 = (stages (k + 1)).idx (emb 0) := by
        rw [show k + (n' + 1) = (k + 1) + n' by omega, hEmb 0]
      rcases hStepSub k with ⟨subK, _, _, hSubK⟩
      have hIdxK : (stages (k + (n' + 1))).idx 0 = (stages k).idx (subK (emb 0)) := by
        rw [hIdxEq, hSubK (emb 0)]
      have hInP : (t ((stages (k + (n' + 1))).idx 0)).subtreeAt? p ≠ none := by
        rw [hIdxK]; exact (stages k).hInDom p hp (subK (emb 0))
      let subP := getSubtree (t ((stages (k + (n' + 1))).idx 0)) p hInP
      have hSubP : (t ((stages (k + (n' + 1))).idx 0)).subtreeAt? p = some subP :=
        getSubtree_spec _ p hInP
      have hGraft : (C.layer k p).graftB (C.valid k p) (C.hasB k p)
          (fun q => C.treeAt (k + 1) q n') p = subP := by
        have hP := buildLayer_valid_hasA T (getSubtree (t ((stages k).idx 0)) p ((stages k).hInDom p hp 0)) p
        have hBne := T.infSub_ne_none p ((stages k).hPathsInf p hp)
        rw [LayerTree.graftB_congr hLay (C.valid k p) (C.hasB k p) hP.1 (hP.2.2.1 hBne)]
        exact buildLayer_graftB_eq T _ p hP.1 hBne
          (t ((stages (k + (n' + 1))).idx 0)) subP hSubP
          (fun u hu => by rw [hIdxEq]; exact hStepAgree k p hp (emb 0) u hu)
          (fun q => C.treeAt (k + 1) q n')
          (fun q hpth => by
            rw [show k + (n' + 1) = (k + 1) + n' by omega]
            exact ih (k + 1) q (hStepHash k p hp q hpth))
      rw [hGraft]; exact hSubP
  -- 8. Apply `combNBTA_complete_of_comb_reachable`!
  refine ⟨C, combNBTA_complete_of_comb_reachable M C
    (fun k p => (stages k).pState p) (fun k p => (stages k).qState p)
    ((stages 0).hAcc0 rfl) ?_ ?_ ?_ ?_⟩
  · intro k p hR
    have hp := hReachMem k p hR
    rcases hStepSub k with ⟨sub, _, hPos, hEq⟩
    have h0 := hTreeAtEq 0 k p hp
    have h1 := hTreeAtEq 1 k p hp
    have hTree0 : C.treeAt k p 0 = getSubtree (t ((stages k).idx 0)) p ((stages k).hInDom p hp 0) :=
      Option.some.inj (h0.symm.trans (getSubtree_spec _ p _))
    have hTree1 : C.treeAt k p 1 = getSubtree (t ((stages k).idx (sub 0))) p ((stages k).hInDom p hp (sub 0)) := by
      have h1' : (t ((stages k).idx (sub 0))).subtreeAt? p = some (C.treeAt k p 1) := by
        rwa [← hEq 0]
      exact Option.some.inj (h1'.symm.trans (getSubtree_spec _ p _))
    rw [hTree0, hTree1]
    exact (stages k).hPair p hp 0 (sub 0) (hPos 0)
  · intro k p hR
    have hp := hReachMem k p hR
    rcases hStepSub k with ⟨sub1, hM1, _, hEq1⟩
    rcases hStepSub (k + 1) with ⟨sub2, _, hPos2, hEq2⟩
    have h1 := hTreeAtEq 1 k p hp
    have h2 := hTreeAtEq 2 k p hp
    have hTree1 : C.treeAt k p 1 = getSubtree (t ((stages k).idx (sub1 0))) p ((stages k).hInDom p hp (sub1 0)) := by
      have h1' : (t ((stages k).idx (sub1 0))).subtreeAt? p = some (C.treeAt k p 1) := by rwa [← hEq1 0]
      exact Option.some.inj (h1'.symm.trans (getSubtree_spec _ p _))
    have hTree2 : C.treeAt k p 2 =
        getSubtree (t ((stages k).idx (sub1 (sub2 0)))) p ((stages k).hInDom p hp (sub1 (sub2 0))) := by
      have h2' : (t ((stages k).idx (sub1 (sub2 0)))).subtreeAt? p = some (C.treeAt k p 2) := by
        rw [← hEq1 (sub2 0), ← hEq2 0]; exact h2
      exact Option.some.inj (h2'.symm.trans (getSubtree_spec _ p _))
    rw [hTree1, hTree2]
    exact (stages k).hPair p hp (sub1 0) (sub1 (sub2 0)) (hM1 0 (sub2 0) (hPos2 0))
  · intro k p hR
    have hp := hReachMem (k + 1) p hR
    have h0 := hTreeAtEq 0 (k + 1) p hp
    have hTree0 : C.treeAt (k + 1) p 0 =
        getSubtree (t ((stages (k + 1)).idx 0)) p ((stages (k + 1)).hInDom p hp 0) :=
      Option.some.inj (h0.symm.trans (getSubtree_spec _ p _))
    rw [hTree0]
    exact (stages (k + 1)).hTail (Nat.succ_pos k) p hp 0
  · intro k p hR
    have hp := hReachMem (k + 1) p hR
    rcases hStepSub (k + 1) with ⟨sub, _, _, hEq⟩
    have h1 := hTreeAtEq 1 (k + 1) p hp
    have hTree1 : C.treeAt (k + 1) p 1 =
        getSubtree (t ((stages (k + 1)).idx (sub 0))) p ((stages (k + 1)).hInDom p hp (sub 0)) := by
      have h1' : (t ((stages (k + 1)).idx (sub 0))).subtreeAt? p = some (C.treeAt (k + 1) p 1) := by
        rwa [← hEq 0]
      exact Option.some.inj (h1'.symm.trans (getSubtree_spec _ p _))
    rw [hTree1]
    exact (stages (k + 1)).hTail (Nat.succ_pos k) p hp (sub 0)

/-- **Full Unconditional Equivalence for Unbounded-Rank `combNBTA` (Appendix A.5 / Lemma 16)**:
    For ANY finite ranked alphabet `(Γ, rk)` of arbitrary unbounded rank `r_max` and ANY finite
    `SyncDTA` `M`, `combNBTA M` accepts some valid comb generator `C` iff `R(M)` contains an
    infinite directed clique. -/
theorem combNBTA_exists_iff_clique {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    [FinType Γ] [FinType Q] (M : SyncDTA Γ rk Q) :
    (∃ C : CombGen Γ rk, CombNBTAAccepts M C) ↔
      ExistsRam (RTree Γ rk) (fun t1 t2 => M.Accepts (tconvFull (pair2F t1 t2))) :=
  ⟨fun ⟨C, hC⟩ => combNBTA_sound M C hC, combNBTA_complete_of_clique M⟩

/-! ## 8. Raw Infinite Ranked-Tree Semantics (`B ∩ Enc_Γ` directly on `Ω`-trees) -/

/-- Extended ranked alphabet `Ω = Γ_⋄^2 ∪ {#}` of Appendix A.5 (`rk(#) = 1`, `rk(a,b) = pairRk rk a b`). -/
inductive CombSym (Γ : Type u) where
  | hash : CombSym Γ
  | sym (a b : Option Γ) : CombSym Γ

def combSymRk {Γ : Type u} (rk : Γ → Nat) : CombSym Γ → Nat
  | .hash => 1
  | .sym a b => pairRk rk a b

/-- A raw infinite ranked `Ω`-tree represented as a partial map on child-index paths `List Nat`. -/
abbrev RawCombTree (Γ : Type u) := List Nat → Option (CombSym Γ)

/-- Finite prefix of an infinite child-index branch `π : Nat → Nat`. -/
def branchPref (π : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => branchPref π n ++ [π n]

/-- Top-down regular track-presence invariant of `Enc_Γ` (3 reachable modes: `(T,T)`, `(T,F)`, `(F,T)`):
    - `(true, true)` at root and immediately below every `#` (both tracks non-`⋄`);
    - `(false, true)` permits `.hash` (unary child resets to `(true, true)`) or `.sym none (some b)`;
    - `(true, false)` permits `.sym (some a) none`;
    - children `j < pairRk rk a b` inherit `(j < optRk rk a, j < optRk rk b)`. -/
def EncTrackStep {Γ : Type u} (rk : Γ → Nat) (T : RawCombTree Γ)
    (mode : List Nat → Bool × Bool) : Prop :=
  mode [] = (true, true) ∧
  (∀ u, T u = none → ∀ j, T (u ++ [j]) = none) ∧
  (∀ u, T u = some .hash →
    mode u = (false, true) ∧
    (∃ a b : Γ, T (u ++ [0]) = some (.sym (some a) (some b))) ∧
    mode (u ++ [0]) = (true, true) ∧
    (∀ j, 0 < j → T (u ++ [j]) = none)) ∧
  (∀ u a b, T u = some (.sym a b) →
    (a ≠ none ∨ b ≠ none) ∧
    (if (mode u).1 then a ≠ none else a = none) ∧
    (if (mode u).2 then b ≠ none else b = none) ∧
    (∀ j, pairRk rk a b ≤ j → T (u ++ [j]) = none) ∧
    (∀ j, j < pairRk rk a b →
      T (u ++ [j]) ≠ none ∧
      mode (u ++ [j]) = (decide (j < optRk rk a), decide (j < optRk rk b))))

/-- Finite `#`-free descent from `u` inside `T` reaching a `.hash` node. -/
inductive ReachesHashInLayer {Γ : Type u} (rk : Γ → Nat) (T : RawCombTree Γ) : List Nat → Prop
  | here {u} : T u = some .hash → ReachesHashInLayer rk T u
  | step {u a b} (j : Nat) :
      T u = some (.sym a b) → j < pairRk rk a b →
      ReachesHashInLayer rk T (u ++ [j]) →
      ReachesHashInLayer rk T u

/-- **Exact regular language `Enc_Γ` of valid infinite ranked-tree comb encodings (Appendix A.5)**:
    (i) top-down track presence & rank consistency (`EncTrackStep`),
    (ii) Büchi condition: every infinite branch in `dom(T)` visits `#` infinitely often, and
    (iii) layer progress: root and every `#`-child reach at least one `#` within their layer
          (witnessed in `Enc_Γ` by the 1-bit child-selector flag). -/
def InEncΓ {Γ : Type u} (rk : Γ → Nat) (T : RawCombTree Γ) : Prop :=
  (∃ a b : Γ, T [] = some (.sym (some a) (some b))) ∧
  (∃ mode, EncTrackStep rk T mode) ∧
  (∀ π : Nat → Nat, (∀ n, T (branchPref π n) ≠ none) →
    ∀ N, ∃ n, N ≤ n ∧ T (branchPref π n) = some .hash) ∧
  (∀ u, (u = [] ∨ ∃ u', u = u' ++ [0] ∧ T u' = some .hash) → ReachesHashInLayer rk T u)

/-- **Raw top-down Büchi run of `combNBTA M` on an arbitrary infinite `Ω`-tree `T` (Appendix A.5)**:
    starts at root in `(some qF, some qF, none, none)` (`qF ∈ F`), obeys `CombNodeStep` at every
    `(a, b)` node and `CombHashStep` at every `#` node. (Combined with `InEncΓ`, every infinite
    branch visits `#` infinitely often, discharging the Büchi condition.) -/
def RawCombNBTAAccepts {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (T : RawCombTree Γ) : Prop :=
  ∃ (qF : Q) (ρ : List Nat → CombState Q),
    M.acc qF ∧
    ρ [] = (some qF, some qF, none, none) ∧
    (∀ u a b, T u = some (.sym a b) →
      CombNodeStep M a b (ρ u) (fun j => ρ (u ++ [j.val]))) ∧
    (∀ u, T u = some .hash → CombHashStep (ρ u) (ρ (u ++ [0])))

/-- Predicate: `T` has a `#`-free path of length `n` starting at `u` (all nodes `.sym`). -/
def HasSymPath {Γ : Type u} (rk : Γ → Nat) (T : RawCombTree Γ) : List Nat → Nat → Prop
  | u, 0 => ∃ a b, T u = some (.sym a b)
  | u, n + 1 =>
    ∃ a b j, T u = some (.sym a b) ∧ j < pairRk rk a b ∧ HasSymPath rk T (u ++ [j]) n

private theorem hasSymPath_mono {Γ : Type u} {rk : Γ → Nat} {T : RawCombTree Γ} :
    ∀ {m n : Nat} {u : List Nat}, m ≤ n → HasSymPath rk T u n → HasSymPath rk T u m
  | 0, 0, _, _, h => h
  | 0, _ + 1, _, _, ⟨a, b, _, hu, _, _⟩ => ⟨a, b, hu⟩
  | _ + 1, 0, _, hle, _ => by omega
  | m' + 1, n' + 1, _, hle, ⟨a, b, j, hu, hj, hsub⟩ =>
    ⟨a, b, j, hu, hj, hasSymPath_mono (Nat.le_of_succ_le_succ hle) hsub⟩

/-- König's lemma for finite branching: if `u` has arbitrarily long `#`-free paths inside `T`,
    some child `j < pairRk rk a b` also has arbitrarily long `#`-free paths! -/
private theorem konig_sym_step {Γ : Type u} {rk : Γ → Nat} {T : RawCombTree Γ}
    {u : List Nat} {a b : Option Γ} (hu : T u = some (.sym a b))
    (hUnb : ∀ n, HasSymPath rk T u n) :
    ∃ j, j < pairRk rk a b ∧ ∀ n, HasSymPath rk T (u ++ [j]) n := by
  apply Classical.byContradiction; intro hAll
  have hBound : ∀ j : Fin (pairRk rk a b), ∃ B, ¬ HasSymPath rk T (u ++ [j.val]) B := by
    intro j
    apply Classical.byContradiction; intro hNo
    exact hAll ⟨j.val, j.isLt, fun n => Classical.byContradiction (fun hn => hNo ⟨n, hn⟩)⟩
  -- Take max of all finite bounds across `j < pairRk rk a b`.
  have hMax : ∀ d (hd : d ≤ pairRk rk a b),
      ∃ M, ∀ j, j < d → ¬ HasSymPath rk T (u ++ [j]) M := by
    intro d
    induction d with
    | zero => intro _; exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ d' ih =>
      intro hd
      rcases ih (by omega) with ⟨M1, hM1⟩
      rcases hBound ⟨d', hd⟩ with ⟨M2, hM2⟩
      refine ⟨max M1 M2, fun j hj hP => ?_⟩
      by_cases hEq : j = d'
      · subst hEq; exact hM2 (hasSymPath_mono (Nat.le_max_right M1 M2) hP)
      · exact hM1 j (by omega) (hasSymPath_mono (Nat.le_max_left M1 M2) hP)
  rcases hMax (pairRk rk a b) (Nat.le_refl _) with ⟨M, hM⟩
  rcases hUnb (M + 1) with ⟨a', b', j, hu', hj, hsub⟩
  rw [hu] at hu'; cases hu'
  exact hM j hj hsub

/-- Every node `u` in `InEncΓ rk T` has a finite `#`-free depth bound! -/
private theorem enc_layer_bounded {Γ : Type u} {rk : Γ → Nat} {T : RawCombTree Γ}
    (hEnc : InEncΓ rk T) (u : List Nat) (hDom : T u ≠ none) :
    ∃ H, ¬ HasSymPath rk T u H := by
  apply Classical.byContradiction; intro hAll
  have hUnb0 : ∀ n, HasSymPath rk T u n := fun n =>
    Classical.byContradiction (fun hn => hAll ⟨n, hn⟩)
  -- Build an infinite `#`-free branch from `u`, prepending `u` to get a branch from `[]`!
  let tailNode : Nat → { v : List Nat // ∀ n, HasSymPath rk T v n } := fun k =>
    Nat.rec ⟨u, hUnb0⟩ (fun _ cur =>
      let h0 := cur.2 0
      let a := Classical.choose h0
      let b := Classical.choose (Classical.choose_spec h0)
      have hu : T cur.1 = some (.sym a b) := Classical.choose_spec (Classical.choose_spec h0)
      let hst := konig_sym_step hu cur.2
      ⟨cur.1 ++ [Classical.choose hst], (Classical.choose_spec hst).2⟩) k
  let stepIdx : Nat → Nat := fun k =>
    let cur := tailNode k
    let h0 := cur.2 0
    let a := Classical.choose h0
    let b := Classical.choose (Classical.choose_spec h0)
    have hu : T cur.1 = some (.sym a b) := Classical.choose_spec (Classical.choose_spec h0)
    Classical.choose (konig_sym_step hu cur.2)
  have hTailEq : ∀ k, (tailNode k).1 = u ++ branchPref stepIdx k := by
    intro k
    induction k with
    | zero => simp [branchPref]; rfl
    | succ k ih =>
      change (tailNode k).1 ++ [stepIdx k] = u ++ (branchPref stepIdx k ++ [stepIdx k])
      rw [ih, List.append_assoc]
  -- Define full branch `π` starting at `[]`: follows `u` for `i < u.length`, then `stepIdx`.
  let π : Nat → Nat := fun i =>
    if h : i < u.length then u[i] else stepIdx (i - u.length)
  have hPrefPre : ∀ m, m ≤ u.length → branchPref π m = u.take m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hlt : m < u.length := by omega
      dsimp only [branchPref]
      rw [ih (by omega)]
      have hπ : π m = u[m] := by dsimp only [π]; rw [dite_eq_left hlt]
      rw [hπ, List.take_succ_eq_append_getElem hlt]
  have hPrefPost : ∀ k, branchPref π (u.length + k) = u ++ branchPref stepIdx k := by
    intro k
    induction k with
    | zero =>
      simpa [branchPref] using hPrefPre u.length (Nat.le_refl _)
    | succ k ih =>
      rw [show u.length + (k + 1) = (u.length + k) + 1 by omega]
      dsimp only [branchPref]
      rw [ih]
      have hπ : π (u.length + k) = stepIdx k := by
        dsimp only [π]
        rw [dite_eq_right (by omega : ¬ (u.length + k < u.length))]
        simp
      rw [hπ, List.append_assoc]
  rcases hEnc with ⟨_, ⟨mode, hStep⟩, hBuchi, _⟩
  have hAllDom : ∀ n, T (branchPref π n) ≠ none := by
    intro n
    by_cases hn : n ≤ u.length
    · rw [hPrefPre n hn]
      intro hNone
      have hNoneApp : ∀ r v, T v = none → T (v ++ r) = none := by
        intro r
        induction r with
        | nil => intro v hv; simpa using hv
        | cons x xs ih =>
          intro v hv
          have hvx : T (v ++ [x]) = none := hStep.2.1 v hv x
          have h := ih (v ++ [x]) hvx
          simpa [List.append_assoc] using h
      have huEq : u.take n ++ u.drop n = u := List.take_append_drop n u
      exact hDom (by rw [← huEq]; exact hNoneApp (u.drop n) (u.take n) hNone)
    · have hk : n = u.length + (n - u.length) := by omega
      rw [hk, hPrefPost (n - u.length), ← hTailEq (n - u.length)]
      rcases (tailNode (n - u.length)).2 0 with ⟨a, b, hab⟩
      rw [hab]; exact Option.some_ne_none _
  rcases hBuchi π hAllDom u.length with ⟨n, hnGe, hHash⟩
  have hk : n = u.length + (n - u.length) := by omega
  rw [hk, hPrefPost (n - u.length), ← hTailEq (n - u.length)] at hHash
  rcases (tailNode (n - u.length)).2 0 with ⟨a, b, hab⟩
  rw [hab] at hHash; cases hHash

/-- Extract a finite `LayerTree` starting at `u` using fuel `H` (exact whenever `¬ HasSymPath rk T u H`). -/
private noncomputable def extractRawLayerAux {Γ : Type u} (rk : Γ → Nat) (T : RawCombTree Γ) :
    Nat → List Nat → LayerTree Γ rk
  | 0, _ => .hash
  | H + 1, u =>
    match T u with
    | some (.sym a b) => .node a b (fun j => extractRawLayerAux rk T H (u ++ [j.val]))
    | _ => .hash

private noncomputable def extractRawLayer {Γ : Type u} (rk : Γ → Nat) (T : RawCombTree Γ)
    (u : List Nat) : LayerTree Γ rk :=
  if h : ∃ H, ¬ HasSymPath rk T u H then
    extractRawLayerAux rk T (Classical.choose h) u
  else .hash

private theorem extractRawLayerAux_spec {Γ : Type u} {rk : Γ → Nat} {T : RawCombTree Γ}
    {mode : List Nat → Bool × Bool} (hStep : EncTrackStep rk T mode) :
    ∀ (H : Nat) (u : List Nat),
      T u ≠ none →
      ¬ HasSymPath rk T u H →
      let L := extractRawLayerAux rk T H u
      L.Valid ∧
      (if (mode u).1 then L.hasA else L.noA) ∧
      (if (mode u).2 then L.hasBOrHash else L.noB) ∧
      (L = .hash ↔ T u = some .hash) ∧
      (ReachesHashInLayer rk T u → L.hasHash) ∧
      (∀ base q, L.hasHashPath base q →
        ∃ r, q = base ++ r ∧ T (u ++ r) = some .hash) := by
  intro H
  induction H with
  | zero =>
    intro u hDom hNo
    cases hTu : T u with
    | none => exact absurd hTu hDom
    | some c =>
      cases c with
      | sym a b => exact absurd ⟨a, b, hTu⟩ hNo
      | hash =>
        rcases hStep.2.2.1 u hTu with ⟨hMode, _, _, _⟩
        dsimp only [extractRawLayerAux]
        refine ⟨trivial, ?_, ?_, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => trivial,
                fun base q hq => ⟨[], by simpa [LayerTree.hasHashPath] using hq.symm, by simpa using hTu⟩⟩
        · rw [hMode]; exact trivial
        · rw [hMode]; exact trivial
  | succ H' ih =>
    intro u hDom hNo
    cases hTu : T u with
    | none => exact absurd hTu hDom
    | some c =>
      cases c with
      | hash =>
        rcases hStep.2.2.1 u hTu with ⟨hMode, _, _, _⟩
        dsimp only [extractRawLayerAux]; rw [hTu]
        refine ⟨trivial, ?_, ?_, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => trivial,
                fun base q hq => ⟨[], by simpa [LayerTree.hasHashPath] using hq.symm, by simpa using hTu⟩⟩
        · rw [hMode]; exact trivial
        · rw [hMode]; exact trivial
      | sym a b =>
        rcases hStep.2.2.2 u a b hTu with ⟨hNe, hMA, hMB, _, hCh⟩
        dsimp only [extractRawLayerAux]; rw [hTu]
        have hChIH : ∀ j : Fin (pairRk rk a b),
            let Lj := extractRawLayerAux rk T H' (u ++ [j.val])
            Lj.Valid ∧
            (if j.val < optRk rk a then Lj.hasA else Lj.noA) ∧
            (if j.val < optRk rk b then Lj.hasBOrHash else Lj.noB) ∧
            (Lj = .hash ↔ T (u ++ [j.val]) = some .hash) ∧
            (ReachesHashInLayer rk T (u ++ [j.val]) → Lj.hasHash) ∧
            (∀ base q, Lj.hasHashPath base q →
              ∃ r, q = base ++ r ∧ T (u ++ [j.val] ++ r) = some .hash) := fun j => by
          have ⟨hjDom, hjMode⟩ := hCh j.val j.isLt
          have hjNo : ¬ HasSymPath rk T (u ++ [j.val]) H' :=
            fun hP => hNo ⟨a, b, j.val, hTu, j.isLt, hP⟩
          have h := ih (u ++ [j.val]) hjDom hjNo
          rw [hjMode] at h
          simpa [decide_eq_true_eq] using h
        refine ⟨⟨hNe, fun j => ⟨(hChIH j).2.1, (hChIH j).2.2.1, (hChIH j).1⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
        · cases h1 : (mode u).1 with
          | true => rw [h1] at hMA; simpa [LayerTree.hasA] using hMA
          | false =>
            rw [h1] at hMA
            refine ⟨hMA, fun j => ?_⟩
            have hopt0 : optRk rk a = 0 := by rw [hMA]; rfl
            have h0 : ¬ (j.val < optRk rk a) := by rw [hopt0]; omega
            simpa [h0] using (hChIH j).2.1
        · cases h2 : (mode u).2 with
          | true => rw [h2] at hMB; simpa [LayerTree.hasBOrHash] using hMB
          | false =>
            rw [h2] at hMB
            refine ⟨hMB, fun j => ?_⟩
            have hopt0 : optRk rk b = 0 := by rw [hMB]; rfl
            have h0 : ¬ (j.val < optRk rk b) := by rw [hopt0]; omega
            simpa [h0] using (hChIH j).2.2.1
        · exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
        · intro hR
          cases hR with
          | here hh => rw [hTu] at hh; cases hh
          | step j hu' hj hSub =>
            rw [hTu] at hu'; cases hu'
            exact ⟨⟨j, hj⟩, (hChIH ⟨j, hj⟩).2.2.2.2.1 hSub⟩
        · intro base q ⟨j, hjP⟩
          rcases (hChIH j).2.2.2.2.2 (base ++ [j.val]) q hjP with ⟨r, hq, hHash⟩
          refine ⟨j.val :: r, ?_, ?_⟩
          · rw [hq, List.append_assoc]; rfl
          · simpa [List.append_assoc] using hHash

private theorem extractRawLayerAux_run {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    {M : SyncDTA Γ rk Q} {T : RawCombTree Γ}
    {mode : List Nat → Bool × Bool} (hStep : EncTrackStep rk T mode)
    {ρ : List Nat → CombState Q}
    (hSym : ∀ u a b, T u = some (.sym a b) → CombNodeStep M a b (ρ u) (fun j => ρ (u ++ [j.val])))
    (hHash : ∀ u, T u = some .hash → CombHashStep (ρ u) (ρ (u ++ [0]))) :
    ∀ (H : Nat) (u base : List Nat) (cont : List Nat → CombState Q → Prop),
      T u ≠ none →
      ¬ HasSymPath rk T u H →
      (∀ r, T (u ++ r) = some .hash → cont (base ++ r) (ρ (u ++ r ++ [0]))) →
      CombLayerRun M (extractRawLayerAux rk T H u) (ρ u) base cont := by
  intro H
  induction H with
  | zero =>
    intro u base cont hDom hNo hCont
    cases hTu : T u with
    | none => exact absurd hTu hDom
    | some c =>
      cases c with
      | sym a b => exact absurd ⟨a, b, hTu⟩ hNo
      | hash =>
        dsimp only [extractRawLayerAux, CombLayerRun]
        refine ⟨ρ (u ++ [0]), hHash u hTu, ?_⟩
        simpa using hCont [] (by simpa using hTu)
  | succ H' ih =>
    intro u base cont hDom hNo hCont
    cases hTu : T u with
    | none => exact absurd hTu hDom
    | some c =>
      cases c with
      | hash =>
        dsimp only [extractRawLayerAux, CombLayerRun]; rw [hTu]
        refine ⟨ρ (u ++ [0]), hHash u hTu, ?_⟩
        simpa using hCont [] (by simpa using hTu)
      | sym a b =>
        dsimp only [extractRawLayerAux, CombLayerRun]; rw [hTu]
        rcases hStep.2.2.2 u a b hTu with ⟨_, _, _, _, hCh⟩
        refine ⟨fun j => ρ (u ++ [j.val]), hSym u a b hTu, fun j => ?_⟩
        exact ih (u ++ [j.val]) (base ++ [j.val]) cont (hCh j.val j.isLt).1
          (fun hP => hNo ⟨a, b, j.val, hTu, j.isLt, hP⟩)
          (fun r hr => by
            have h := hCont (j.val :: r) (by simpa [List.append_assoc] using hr)
            simpa [List.append_assoc] using h)

/-- Prefix-freeness of `#`-leaves inside a `LayerTree`: no `#`-leaf path is a proper prefix
    of another `#`-leaf path in the same layer! -/
private theorem LayerTree.hasHashPath_prefix_inj {Γ : Type u} {rk : Γ → Nat} :
    ∀ (L : LayerTree Γ rk) (base q1 q2 s1 s2 : List Nat),
      L.hasHashPath base q1 → L.hasHashPath base q2 →
      q1 ++ s1 = q2 ++ s2 → q1 = q2
  | .hash, _, _, _, _, _, h1, h2, _ => by
    dsimp only [LayerTree.hasHashPath] at h1 h2; rw [← h1, ← h2]
  | .node _ _ ch, base, q1, q2, s1, s2, ⟨j1, h1⟩, ⟨j2, h2⟩, hEq => by
    have hPre : ∀ {L' : LayerTree Γ rk} {b q : List Nat}, L'.hasHashPath b q → ∃ r, q = b ++ r := by
      intro L'; induction L' with
      | hash => intro b q h; exact ⟨[], by simpa [LayerTree.hasHashPath] using h.symm⟩
      | node _ _ c ih' =>
        intro b q ⟨j, hj⟩
        rcases ih' j hj with ⟨r, hr⟩
        exact ⟨j.val :: r, by rw [hr, List.append_assoc]; rfl⟩
    rcases hPre h1 with ⟨r1, hr1⟩
    rcases hPre h2 with ⟨r2, hr2⟩
    have hEq' : base ++ (j1.val :: (r1 ++ s1)) = base ++ (j2.val :: (r2 ++ s2)) := by
      have h1' : q1 ++ s1 = base ++ (j1.val :: (r1 ++ s1)) := by
        rw [hr1, List.append_assoc]; simp [List.append_assoc]
      have h2' : q2 ++ s2 = base ++ (j2.val :: (r2 ++ s2)) := by
        rw [hr2, List.append_assoc]; simp [List.append_assoc]
      rw [← h1', ← h2', hEq]
    have hCons := List.append_cancel_left hEq'
    have hjEq : j1 = j2 := Fin.ext (List.cons.inj hCons).1
    subst hjEq
    exact LayerTree.hasHashPath_prefix_inj (ch j1) (base ++ [j1.val]) q1 q2 s1 s2 h1 h2 hEq

/-- Level state for inductive extraction of `CombGen` from a raw infinite `Ω`-tree `T`. -/
private structure RawLevel {Γ : Type u} (rk : Γ → Nat) (T : RawCombTree Γ) where
  root : List Nat → List Nat
  reach : List Nat → Prop
  hRootOk : ∀ p, root p = [] ∨ ∃ u', root p = u' ++ [0] ∧ T u' = some .hash
  hPrefixFree : ∀ p1 p2 s1 s2, reach p1 → reach p2 → p1 ++ s1 = p2 ++ s2 → p1 = p2

/-- **Soundness directly from an arbitrary raw infinite `Ω`-tree accepted by `B ∩ Enc_Γ`**:
    extracts a valid `CombGen Γ rk` accepted by `combNBTA M`! -/
theorem rawCombNBTA_sound {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (T : RawCombTree Γ)
    (hEnc : InEncΓ rk T) (hAcc : RawCombNBTAAccepts M T) :
    ∃ C : CombGen Γ rk, CombNBTAAccepts M C := by
  rcases hEnc with ⟨⟨a0, b0, hRoot⟩, ⟨mode, hStep⟩, hBuchi, hProgress⟩
  have hEnc' : InEncΓ rk T := ⟨⟨a0, b0, hRoot⟩, ⟨mode, hStep⟩, hBuchi, hProgress⟩
  rcases hAcc with ⟨qF, ρ, hqF, hρ0, hSym, hHash⟩
  -- Helper: any layer root `u` (`[]` or `u' ++ [0]` below `.hash`) is a valid `(T, T)` non-hash root.
  have hLayerRootInfo : ∀ u, (u = [] ∨ ∃ u', u = u' ++ [0] ∧ T u' = some .hash) →
      (∃ a b : Γ, T u = some (.sym (some a) (some b))) ∧ mode u = (true, true) ∧ T u ≠ none := by
    rintro u (rfl | ⟨u', rfl, hu'⟩)
    · exact ⟨⟨a0, b0, hRoot⟩, hStep.1, by rw [hRoot]; exact Option.some_ne_none _⟩
    · rcases hStep.2.2.1 u' hu' with ⟨_, ⟨a, b, hab⟩, hM, _⟩
      exact ⟨⟨a, b, hab⟩, hM, by rw [hab]; exact Option.some_ne_none _⟩
  have hExtractOk : ∀ u, (u = [] ∨ ∃ u', u = u' ++ [0] ∧ T u' = some .hash) →
      let L := extractRawLayer rk T u
      L.Valid ∧ L.hasA ∧ L.hasBOrHash ∧ L ≠ .hash ∧ L.hasHash ∧
      (∀ base q, L.hasHashPath base q → ∃ r, q = base ++ r ∧ T (u ++ r) = some .hash) := by
    intro u hu
    rcases hLayerRootInfo u hu with ⟨⟨a, b, hab⟩, hMode, hDom⟩
    have hBnd := enc_layer_bounded hEnc' u hDom
    have hSp := extractRawLayerAux_spec hStep (Classical.choose hBnd) u hDom (Classical.choose_spec hBnd)
    dsimp only [extractRawLayer]; rw [dite_eq_left hBnd]
    rw [hMode] at hSp
    refine ⟨hSp.1, hSp.2.1, hSp.2.2.1, ?_, hSp.2.2.2.2.1 (hProgress u hu), hSp.2.2.2.2.2⟩
    intro hH
    have hTuH := hSp.2.2.2.1.mp hH
    rw [hab] at hTuH; cases hTuH
  -- Build level-by-level `(root, reach)` preserving prefix-freeness!
  let stepLevel (Lv : RawLevel rk T) : RawLevel rk T :=
    let reach' : List Nat → Prop := fun q =>
      ∃ p, Lv.reach p ∧ (extractRawLayer rk T (Lv.root p)).hasHashPath p q
    let root' : List Nat → List Nat := fun q =>
      if h : ∃ p r, Lv.reach p ∧ (extractRawLayer rk T (Lv.root p)).hasHashPath p q ∧
          q = p ++ r ∧ T (Lv.root p ++ r) = some .hash then
        Lv.root (Classical.choose h) ++ Classical.choose (Classical.choose_spec h) ++ [0]
      else []
    { root := root'
      reach := reach'
      hRootOk := fun q => by
        dsimp only [root']
        by_cases h : ∃ p r, Lv.reach p ∧ (extractRawLayer rk T (Lv.root p)).hasHashPath p q ∧
            q = p ++ r ∧ T (Lv.root p ++ r) = some .hash
        · rw [dite_eq_left h]
          right
          exact ⟨Lv.root (Classical.choose h) ++ Classical.choose (Classical.choose_spec h),
            rfl, (Classical.choose_spec (Classical.choose_spec h)).2.2.2⟩
        · rw [dite_eq_right h]; left; rfl
      hPrefixFree := fun q1 q2 s1 s2 h1 h2 hEq => by
        rcases h1 with ⟨p1, hp1, hH1⟩
        rcases h2 with ⟨p2, hp2, hH2⟩
        rcases (hExtractOk (Lv.root p1) (Lv.hRootOk p1)).2.2.2.2.2 p1 q1 hH1 with ⟨r1, hr1, _⟩
        rcases (hExtractOk (Lv.root p2) (Lv.hRootOk p2)).2.2.2.2.2 p2 q2 hH2 with ⟨r2, hr2, _⟩
        have hpEq : p1 = p2 := Lv.hPrefixFree p1 p2 (r1 ++ s1) (r2 ++ s2) hp1 hp2 (by
          rw [← List.append_assoc, ← hr1, ← List.append_assoc, ← hr2, hEq])
        subst hpEq
        exact LayerTree.hasHashPath_prefix_inj _ p1 q1 q2 s1 s2 hH1 hH2 hEq }
  let levels : Nat → RawLevel rk T := fun k =>
    Nat.rec { root := fun _ => [], reach := fun p => p = [],
              hRootOk := fun _ => Or.inl rfl,
              hPrefixFree := fun _ _ _ _ h1 h2 _ => h1.trans h2.symm }
            (fun _ Lv => stepLevel Lv) k
  let C : CombGen Γ rk :=
    { layer := fun k p => extractRawLayer rk T ((levels k).root p)
      valid := fun k p => (hExtractOk _ ((levels k).hRootOk p)).1
      hasA := fun k p => (hExtractOk _ ((levels k).hRootOk p)).2.1
      hasB := fun k p => (hExtractOk _ ((levels k).hRootOk p)).2.2.1
      notHash := fun k p => (hExtractOk _ ((levels k).hRootOk p)).2.2.2.1
      hasHash := fun k p => (hExtractOk _ ((levels k).hRootOk p)).2.2.2.2.1 }
  have hReachEq : ∀ k p, C.Reachable k p ↔ (levels k).reach p := by
    intro k
    induction k with
    | zero => intro p; exact Iff.rfl
    | succ k ih =>
      intro q
      exact ⟨fun ⟨p, hR, hH⟩ => ⟨p, (ih p).mp hR, hH⟩, fun ⟨p, hR, hH⟩ => ⟨p, (ih p).mpr hR, hH⟩⟩
  -- Key uniqueness of `(levels (k + 1)).root q`: matches `root k p ++ r ++ [0]`!
  have hNextRoot : ∀ k p r, C.Reachable k p →
      (C.layer k p).hasHashPath p (p ++ r) →
      T ((levels k).root p ++ r) = some .hash →
      (levels (k + 1)).root (p ++ r) = (levels k).root p ++ r ++ [0] := by
    intro k p r hR hH hT_hash
    have hR' : (levels k).reach p := (hReachEq k p).mp hR
    have hex : ∃ p' r', (levels k).reach p' ∧
        (extractRawLayer rk T ((levels k).root p')).hasHashPath p' (p ++ r) ∧
        p ++ r = p' ++ r' ∧ T ((levels k).root p' ++ r') = some .hash :=
      ⟨p, r, hR', hH, rfl, hT_hash⟩
    change (if h : _ then _ else []) = _
    rw [dite_eq_left hex]
    let p' := Classical.choose hex
    let r' := Classical.choose (Classical.choose_spec hex)
    have hsp' := Classical.choose_spec (Classical.choose_spec hex)
    have hpEq : p' = p := (levels k).hPrefixFree p' p r' r hsp'.1 hR' hsp'.2.2.1.symm
    have hrEq : r' = r := by
      have h1 : p' ++ r' = p ++ r := hsp'.2.2.1.symm
      rw [hpEq] at h1
      exact List.append_cancel_left h1
    exact (show ∀ a b, a = p → b = r →
      (levels k).root a ++ b ++ [0] = (levels k).root p ++ r ++ [0] by
      rintro _ _ rfl rfl; rfl) p' r' hpEq hrEq
  -- Transfer `ρ` to `CombNBTAAccepts M C`!
  refine ⟨C, qF, fun k p => ρ ((levels k).root p), hqF, hρ0, fun k p hR => ?_⟩
  have hDom := (hLayerRootInfo _ ((levels k).hRootOk p)).2.2
  have hBnd := enc_layer_bounded hEnc' ((levels k).root p) hDom
  have hRunMatch : ∀ (H : Nat) (u base : List Nat),
      T u ≠ none → ¬ HasSymPath rk T u H →
      (∀ q r, (extractRawLayerAux rk T H u).hasHashPath base q →
        q = base ++ r → T (u ++ r) = some .hash →
        (levels (k + 1)).root q = u ++ r ++ [0]) →
      CombLayerRun M (extractRawLayerAux rk T H u) (ρ u) base
        (fun q st' => st' = ρ ((levels (k + 1)).root q)) := by
    intro H
    induction H with
    | zero =>
      intro u base hDu hNo hMatch
      cases hTu : T u with
      | none => exact absurd hTu hDu
      | some c =>
        cases c with
        | sym a b => exact absurd ⟨a, b, hTu⟩ hNo
        | hash =>
          dsimp only [extractRawLayerAux, CombLayerRun]
          refine ⟨ρ (u ++ [0]), hHash u hTu, ?_⟩
          have hEq := hMatch base [] rfl (by simp) (by simpa using hTu)
          rw [hEq]; simp
    | succ H' ih =>
      intro u base hDu hNo hMatch
      cases hTu : T u with
      | none => exact absurd hTu hDu
      | some c =>
        cases c with
        | hash =>
          dsimp only [extractRawLayerAux, CombLayerRun]; rw [hTu]
          refine ⟨ρ (u ++ [0]), hHash u hTu, ?_⟩
          have hEq := hMatch base [] (by dsimp only [extractRawLayerAux]; rw [hTu]; rfl) (by simp) (by simpa using hTu)
          dsimp only; rw [hEq]; simp
        | sym a b =>
          dsimp only [extractRawLayerAux, CombLayerRun]; rw [hTu]
          rcases hStep.2.2.2 u a b hTu with ⟨_, _, _, _, hCh⟩
          refine ⟨fun j => ρ (u ++ [j.val]), hSym u a b hTu, fun j => ?_⟩
          refine ih (u ++ [j.val]) (base ++ [j.val]) (hCh j.val j.isLt).1
            (fun hP => hNo ⟨a, b, j.val, hTu, j.isLt, hP⟩) (fun q r hH hq hTh => ?_)
          have h1 := hMatch q (j.val :: r)
            (by dsimp only [extractRawLayerAux]; rw [hTu]; exact ⟨j, hH⟩)
            (by rw [hq, List.append_assoc]; rfl)
            (by simpa [List.append_assoc] using hTh)
          simpa [List.append_assoc] using h1
  dsimp only [C, extractRawLayer]; rw [dite_eq_left hBnd]
  refine hRunMatch (Classical.choose hBnd) ((levels k).root p) p hDom (Classical.choose_spec hBnd)
    (fun q r hH hq hTh => ?_)
  subst hq
  have hH' : (C.layer k p).hasHashPath p (p ++ r) := by
    dsimp only [C, extractRawLayer]; rw [dite_eq_left hBnd]; exact hH
  exact hNextRoot k p r hR hH' hTh

/-- Pure non-dependent recursive walk unfolding a `CombGen` into a raw infinite `Ω`-tree + track mode. -/
private def walkRawTree {Γ : Type u} {rk : Γ → Nat} (C : CombGen Γ rk) :
    List Nat → Nat → List Nat → LayerTree Γ rk → Option (CombSym Γ)
  | [], _, _, .hash => some .hash
  | [], _, _, .node a b _ => some (.sym a b)
  | j :: rest, k, p, .hash =>
    if j = 0 then walkRawTree C rest (k + 1) p (C.layer (k + 1) p) else none
  | j :: rest, k, p, .node a b ch =>
    if h : j < pairRk rk a b then walkRawTree C rest k (p ++ [j]) (ch ⟨j, h⟩) else none

private def walkRawMode {Γ : Type u} {rk : Γ → Nat} (C : CombGen Γ rk) :
    List Nat → Nat → List Nat → LayerTree Γ rk → (Bool × Bool) → (Bool × Bool)
  | [], _, _, _, m => m
  | j :: rest, k, p, .hash, m =>
    if j = 0 then walkRawMode C rest (k + 1) p (C.layer (k + 1) p) (true, true) else m
  | j :: rest, k, p, .node a b ch, m =>
    if h : j < pairRk rk a b then
      walkRawMode C rest k (p ++ [j]) (ch ⟨j, h⟩) (decide (j < optRk rk a), decide (j < optRk rk b))
    else m

private noncomputable def walkRawRun {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (C : CombGen Γ rk) (S : Nat → List Nat → CombState Q)
    (hAll : ∀ k p, C.Reachable k p → CombLayerRun M (C.layer k p) (S k p) p (fun q st' => st' = S (k + 1) q)) :
    (u : List Nat) → (k : Nat) → (p : List Nat) → (L : LayerTree Γ rk) → (st : CombState Q) →
    CombLayerRun M L st p (fun q st' => st' = S (k + 1) q) →
    (∀ q, L.hasHashPath p q → C.Reachable (k + 1) q) →
    CombState Q
  | [], _, _, _, st, _, _ => st
  | j :: rest, k, p, .hash, st, _, hReach =>
    if j = 0 then
      walkRawRun M C S hAll rest (k + 1) p (C.layer (k + 1) p) (S (k + 1) p)
        (hAll (k + 1) p (hReach p rfl)) (fun _q hq => ⟨p, hReach p rfl, hq⟩)
    else st
  | j :: rest, k, p, .node a b ch, st, hRun, hReach =>
    if h : j < pairRk rk a b then
      let chSt := Classical.choose hRun
      let hch := Classical.choose_spec hRun
      walkRawRun M C S hAll rest k (p ++ [j]) (ch ⟨j, h⟩) (chSt ⟨j, h⟩) (hch.2 ⟨j, h⟩)
        (fun _q hq => hReach _q ⟨⟨j, h⟩, hq⟩)
    else st

/-- Tail suffix of an infinite branch `π` starting at index `start`. -/
private def branchTail (π : Nat → Nat) (start : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => π start :: branchTail π (start + 1) m

private theorem branchPref_add (π : Nat → Nat) (start m : Nat) :
    branchPref π (start + m) = branchPref π start ++ branchTail π start m := by
  induction m generalizing start with
  | zero => simp [branchTail]
  | succ m ih =>
    rw [show start + (m + 1) = (start + 1) + m by omega, ih (start + 1)]
    dsimp only [branchPref, branchTail]
    rw [List.append_assoc]; rfl

/-- **Completeness directly to a raw infinite `Ω`-tree accepted by `B ∩ Enc_Γ`**:
    any `CombGen` accepted by `combNBTA M` unfolds into a concrete `RawCombTree Γ` in `Enc_Γ`
    with a raw top-down Büchi run of `combNBTA M`! -/
theorem rawCombNBTA_complete_of_comb {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (C : CombGen Γ rk) (hAcc : CombNBTAAccepts M C) :
    ∃ T : RawCombTree Γ, InEncΓ rk T ∧ RawCombNBTAAccepts M T := by
  rcases hAcc with ⟨qF, S, hqF, hS0, hAll⟩
  let T : RawCombTree Γ := fun u => walkRawTree C u 0 [] (C.layer 0 [])
  let mode : List Nat → Bool × Bool := fun u => walkRawMode C u 0 [] (C.layer 0 []) (true, true)
  let ρ : List Nat → CombState Q := fun u =>
    walkRawRun M C S hAll u 0 [] (C.layer 0 []) (S 0 []) (hAll 0 [] rfl) (fun q hq => ⟨[], rfl, hq⟩)
  -- Helper: any layer root `C.layer k p` is `.node (some a) (some b) ch`.
  have hLayerNode : ∀ k p, ∃ (a b : Γ), ∃ ch, C.layer k p = .node (some a) (some b) ch := by
    intro k p
    have hA := C.hasA k p; have hB := C.hasB k p; have hN := C.notHash k p
    cases hL : C.layer k p with
    | hash => exact absurd hL hN
    | node a b ch =>
      rw [hL] at hA hB
      cases a with
      | none => exact absurd rfl hA
      | some a' =>
        cases b with
        | none => exact absurd rfl hB
        | some b' => exact ⟨a', b', ch, rfl⟩
  -- 1. Root has both tracks active.
  have hRoot : ∃ a b : Γ, T [] = some (.sym (some a) (some b)) := by
    rcases hLayerNode 0 [] with ⟨a, b, ch, hL⟩
    exact ⟨a, b, by dsimp only [T]; rw [hL]; rfl⟩
  -- 2. Prove `EncTrackStep` generalized over any `(u, k, p, L, m)`.
  have hTrackAux : ∀ (u : List Nat) (k : Nat) (p : List Nat) (L : LayerTree Γ rk) (m : Bool × Bool),
      L.Valid → (if m.1 then L.hasA else L.noA) → (if m.2 then L.hasBOrHash else L.noB) →
      (walkRawTree C u k p L = none → ∀ j, walkRawTree C (u ++ [j]) k p L = none) ∧
      (walkRawTree C u k p L = some .hash →
        walkRawMode C u k p L m = (false, true) ∧
        (∃ a b : Γ, walkRawTree C (u ++ [0]) k p L = some (.sym (some a) (some b))) ∧
        walkRawMode C (u ++ [0]) k p L m = (true, true) ∧
        (∀ j, 0 < j → walkRawTree C (u ++ [j]) k p L = none)) ∧
      (∀ a b, walkRawTree C u k p L = some (.sym a b) →
        (a ≠ none ∨ b ≠ none) ∧
        (if (walkRawMode C u k p L m).1 then a ≠ none else a = none) ∧
        (if (walkRawMode C u k p L m).2 then b ≠ none else b = none) ∧
        (∀ j, pairRk rk a b ≤ j → walkRawTree C (u ++ [j]) k p L = none) ∧
        (∀ j, j < pairRk rk a b →
          walkRawTree C (u ++ [j]) k p L ≠ none ∧
          walkRawMode C (u ++ [j]) k p L m = (decide (j < optRk rk a), decide (j < optRk rk b)))) := by
    intro u
    induction u with
    | nil =>
      intro k p L m hV hA hB
      cases L with
      | hash =>
        have hm1 : m.1 = false := by cases hm : m.1; rfl; rw [hm] at hA; exact False.elim hA
        have hm2 : m.2 = true := by cases hm : m.2; rw [hm] at hB; exact False.elim hB; rfl
        have hmEq : m = (false, true) := Prod.ext hm1 hm2
        refine ⟨fun h => (by cases h), fun _ => ?_, fun _ _ h => (by cases h)⟩
        rcases hLayerNode (k + 1) p with ⟨a, b, ch, hL⟩
        refine ⟨hmEq, ⟨a, b, ?_⟩, rfl, fun j hj => ?_⟩
        · simp only [List.nil_append, walkRawTree, ↓reduceIte]; rw [hL]; rfl
        · simp only [List.nil_append, walkRawTree]; rw [ite_eq_right (by omega)]
      | node a b ch =>
        refine ⟨fun h => (by cases h), fun h => (by cases h), fun a' b' hEq => ?_⟩
        dsimp only [walkRawTree] at hEq
        have ha : a = a' := by injection hEq with h1; injection h1
        have hb : b = b' := by injection hEq with h1; injection h1
        subst ha; subst hb
        refine ⟨hV.1, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
        · simp only [walkRawMode]
          rcases m with ⟨m1, m2⟩
          cases m1
          · simpa using hA.1
          · simpa [LayerTree.hasA] using hA
        · simp only [walkRawMode]
          rcases m with ⟨m1, m2⟩
          cases m2
          · simpa using hB.1
          · simpa [LayerTree.hasBOrHash] using hB
        · simp only [List.nil_append, walkRawTree]; rw [dite_eq_right (by omega)]
        · simp only [List.nil_append, walkRawTree, walkRawMode]
          rw [dite_eq_left hj, dite_eq_left hj]
          refine ⟨?_, rfl⟩
          cases ch ⟨j, hj⟩ <;> exact Option.some_ne_none _
    | cons j rest ih =>
      intro k p L m hV hA hB
      cases L with
      | hash =>
        by_cases hj0 : j = 0
        · subst hj0
          simp only [List.cons_append, walkRawTree, walkRawMode, ↓reduceIte]
          exact ih (k + 1) p (C.layer (k + 1) p) (true, true)
            (C.valid (k + 1) p) (C.hasA (k + 1) p) (C.hasB (k + 1) p)
        · refine ⟨fun _ j' => ?_, fun h => ?_, fun _ _ h => ?_⟩
          · simp only [List.cons_append, walkRawTree]; rw [ite_eq_right hj0]
          · dsimp only [walkRawTree] at h; rw [ite_eq_right hj0] at h; cases h
          · dsimp only [walkRawTree] at h; rw [ite_eq_right hj0] at h; cases h
      | node a b ch =>
        by_cases hj : j < pairRk rk a b
        · simp only [List.cons_append, walkRawTree, walkRawMode, hj, ↓reduceDIte]
          have hch := hV.2 ⟨j, hj⟩
          exact ih k (p ++ [j]) (ch ⟨j, hj⟩) (decide (j < optRk rk a), decide (j < optRk rk b))
            hch.2.2 (by simpa [decide_eq_true_eq] using hch.1) (by simpa [decide_eq_true_eq] using hch.2.1)
        · refine ⟨fun _ j' => ?_, fun h => ?_, fun _ _ h => ?_⟩
          · simp only [List.cons_append, walkRawTree]; rw [dite_eq_right hj]
          · dsimp only [walkRawTree] at h; rw [dite_eq_right hj] at h; cases h
          · dsimp only [walkRawTree] at h; rw [dite_eq_right hj] at h; cases h
  -- 3. Prove Büchi `#`-liveness along every infinite branch!
  have hWalkSplit : ∀ (u v : List Nat) (k : Nat) (p : List Nat) (L : LayerTree Γ rk),
      walkRawTree C u k p L ≠ none →
      ∃ k' p' L',
        (∀ w, walkRawTree C (u ++ w) k p L = walkRawTree C w k' p' L') := by
    intro u
    induction u with
    | nil => intro v k p L _; exact ⟨k, p, L, fun _ => rfl⟩
    | cons j rest ih =>
      intro v k p L hDom
      cases L with
      | hash =>
        by_cases hj0 : j = 0
        · subst hj0
          simp only [List.cons_append, walkRawTree, ↓reduceIte] at hDom ⊢
          exact ih v (k + 1) p (C.layer (k + 1) p) hDom
        · dsimp only [walkRawTree] at hDom; rw [ite_eq_right hj0] at hDom; exact absurd rfl hDom
      | node a b ch =>
        by_cases hj : j < pairRk rk a b
        · simp only [List.cons_append, walkRawTree, hj, ↓reduceDIte] at hDom ⊢
          exact ih v k (p ++ [j]) (ch ⟨j, hj⟩) hDom
        · dsimp only [walkRawTree] at hDom; rw [dite_eq_right hj] at hDom; exact absurd rfl hDom
  have hHitHash : ∀ (L : LayerTree Γ rk) (π : Nat → Nat) (start k : Nat) (p : List Nat),
      (∀ m, walkRawTree C (branchTail π start m) k p L ≠ none) →
      ∃ m, walkRawTree C (branchTail π start m) k p L = some .hash := by
    intro L
    induction L with
    | hash => intro π start k p _; exact ⟨0, rfl⟩
    | node a b ch ih =>
      intro π start k p hAllDom
      have h1 := hAllDom 1
      dsimp only [branchTail, walkRawTree] at h1
      by_cases hj : π start < pairRk rk a b
      · have hSub : ∀ m, walkRawTree C (branchTail π (start + 1) m) k (p ++ [π start]) (ch ⟨π start, hj⟩) ≠ none := by
          intro m
          have hm := hAllDom (m + 1)
          dsimp only [branchTail, walkRawTree] at hm
          rwa [dite_eq_left hj] at hm
        rcases ih ⟨π start, hj⟩ π (start + 1) k (p ++ [π start]) hSub with ⟨m, hm⟩
        refine ⟨m + 1, ?_⟩
        dsimp only [branchTail, walkRawTree]
        rw [dite_eq_left hj]; exact hm
      · rw [dite_eq_right hj] at h1; exact absurd rfl h1
  have hBuchi : ∀ π : Nat → Nat, (∀ n, T (branchPref π n) ≠ none) →
      ∀ N, ∃ n, N ≤ n ∧ T (branchPref π n) = some .hash := by
    intro π hDom N
    rcases hWalkSplit (branchPref π N) [] 0 [] (C.layer 0 []) (hDom N) with ⟨k', p', L', hSp⟩
    have hSub : ∀ m, walkRawTree C (branchTail π N m) k' p' L' ≠ none := fun m => by
      rw [← hSp (branchTail π N m), ← branchPref_add]; exact hDom (N + m)
    rcases hHitHash L' π N k' p' hSub with ⟨m, hm⟩
    exact ⟨N + m, by omega, by dsimp only [T]; rw [branchPref_add, hSp]; exact hm⟩
  -- 4. Prove layer progress `ReachesHashInLayer` from `L.hasHash`!
  have hReachHash : ∀ (L : LayerTree Γ rk) (u : List Nat) (k : Nat) (p : List Nat),
      L.hasHash →
      (∀ w, T (u ++ w) = walkRawTree C w k p L) →
      ReachesHashInLayer rk T u := by
    intro L
    induction L with
    | hash =>
      intro u k p _ hEq
      exact .here (by simpa [walkRawTree] using hEq [])
    | node a b ch ih =>
      intro u k p ⟨j, hjH⟩ hEq
      have hu : T u = some (.sym a b) := by simpa [walkRawTree] using hEq []
      refine .step j.val hu j.isLt (ih j (u ++ [j.val]) k (p ++ [j.val]) hjH (fun w => ?_))
      have h1 := hEq (j.val :: w)
      dsimp only [walkRawTree] at h1
      rw [dite_eq_left j.isLt] at h1
      simpa [List.append_assoc] using h1
  have hProgress : ∀ u, (u = [] ∨ ∃ u', u = u' ++ [0] ∧ T u' = some .hash) → ReachesHashInLayer rk T u := by
    rintro u (rfl | ⟨u', rfl, hu'⟩)
    · exact hReachHash (C.layer 0 []) [] 0 [] (C.hasHash 0 []) (fun _ => rfl)
    · -- Locate `(k', p')` at `u'` where `T u' = some .hash`.
      have hAtHash : ∀ (v : List Nat) (k : Nat) (p : List Nat) (L : LayerTree Γ rk),
          walkRawTree C v k p L = some .hash →
          ∃ k' p', ∀ w, walkRawTree C (v ++ [0] ++ w) k p L = walkRawTree C w (k' + 1) p' (C.layer (k' + 1) p') := by
        intro v
        induction v with
        | nil =>
          intro k p L hH
          cases L with
          | hash => exact ⟨k, p, fun w => by simp [walkRawTree]⟩
          | node _ _ _ => cases hH
        | cons j rest ih =>
          intro k p L hH
          cases L with
          | hash =>
            by_cases hj0 : j = 0
            · subst hj0
              dsimp only [walkRawTree] at hH
              simp only [↓reduceIte] at hH
              rcases ih (k + 1) p (C.layer (k + 1) p) hH with ⟨k', p', hEq⟩
              exact ⟨k', p', fun w => by
                have := hEq w; simpa [List.cons_append, walkRawTree] using this⟩
            · dsimp only [walkRawTree] at hH; rw [ite_eq_right hj0] at hH; cases hH
          | node a b ch =>
            by_cases hj : j < pairRk rk a b
            · dsimp only [walkRawTree] at hH
              rw [dite_eq_left hj] at hH
              rcases ih k (p ++ [j]) (ch ⟨j, hj⟩) hH with ⟨k', p', hEq⟩
              exact ⟨k', p', fun w => by
                have := hEq w
                change walkRawTree C (j :: (rest ++ [0] ++ w)) k p (.node a b ch) = _
                dsimp only [walkRawTree]; rw [dite_eq_left hj]; exact this⟩
            · dsimp only [walkRawTree] at hH; rw [dite_eq_right hj] at hH; cases hH
      rcases hAtHash u' 0 [] (C.layer 0 []) hu' with ⟨k', p', hEq⟩
      exact hReachHash (C.layer (k' + 1) p') (u' ++ [0]) (k' + 1) p' (C.hasHash (k' + 1) p') hEq
  -- 5. Prove `RawCombNBTAAccepts M T` for `ρ`!
  have hRunSteps : ∀ (u : List Nat) (k : Nat) (p : List Nat) (L : LayerTree Γ rk) (st : CombState Q)
      (hRun : CombLayerRun M L st p (fun q st' => st' = S (k + 1) q))
      (hReach : ∀ q, L.hasHashPath p q → C.Reachable (k + 1) q),
      (∀ a b, walkRawTree C u k p L = some (.sym a b) →
        CombNodeStep M a b
          (walkRawRun M C S hAll u k p L st hRun hReach)
          (fun j => walkRawRun M C S hAll (u ++ [j.val]) k p L st hRun hReach)) ∧
      (walkRawTree C u k p L = some .hash →
        CombHashStep
          (walkRawRun M C S hAll u k p L st hRun hReach)
          (walkRawRun M C S hAll (u ++ [0]) k p L st hRun hReach)) := by
    intro u
    induction u with
    | nil =>
      intro k p L st hRun hReach
      cases L with
      | hash =>
        refine ⟨fun _ _ h => (by cases h), fun _ => ?_⟩
        rcases hRun with ⟨st', hStepH, rfl⟩
        simpa [walkRawRun] using hStepH
      | node a b ch =>
        refine ⟨fun a' b' hEq => ?_, fun h => (by cases h)⟩
        dsimp only [walkRawTree] at hEq
        have ha : a = a' := by injection hEq with h1; injection h1
        have hb : b = b' := by injection hEq with h1; injection h1
        subst ha; subst hb
        have hch := Classical.choose_spec hRun
        simp only [List.nil_append, walkRawRun, Fin.isLt, ↓reduceDIte]
        exact hch.1
    | cons j rest ih =>
      intro k p L st hRun hReach
      cases L with
      | hash =>
        by_cases hj0 : j = 0
        · subst hj0
          simp only [List.cons_append, walkRawTree, walkRawRun, ↓reduceIte]
          exact ih (k + 1) p (C.layer (k + 1) p) (S (k + 1) p)
            (hAll (k + 1) p (hReach p rfl)) (fun _q hq => ⟨p, hReach p rfl, hq⟩)
        · refine ⟨fun _ _ h => ?_, fun h => ?_⟩
          · dsimp only [walkRawTree] at h; rw [ite_eq_right hj0] at h; cases h
          · dsimp only [walkRawTree] at h; rw [ite_eq_right hj0] at h; cases h
      | node a b ch =>
        by_cases hj : j < pairRk rk a b
        · simp only [List.cons_append, walkRawTree, walkRawRun, hj, ↓reduceDIte]
          exact ih k (p ++ [j]) (ch ⟨j, hj⟩) (Classical.choose hRun ⟨j, hj⟩)
            ((Classical.choose_spec hRun).2 ⟨j, hj⟩) (fun _q hq => hReach _q ⟨⟨j, hj⟩, hq⟩)
        · refine ⟨fun _ _ h => ?_, fun h => ?_⟩
          · dsimp only [walkRawTree] at h; rw [dite_eq_right hj] at h; cases h
          · dsimp only [walkRawTree] at h; rw [dite_eq_right hj] at h; cases h
  refine ⟨T, ⟨hRoot, ⟨mode, ?_⟩, hBuchi, hProgress⟩, ⟨qF, ρ, hqF, hS0, ?_, ?_⟩⟩
  · refine ⟨rfl, fun u => (hTrackAux u 0 [] (C.layer 0 []) (true, true) (C.valid 0 []) (C.hasA 0 []) (C.hasB 0 [])).1,
      fun u => (hTrackAux u 0 [] (C.layer 0 []) (true, true) (C.valid 0 []) (C.hasA 0 []) (C.hasB 0 [])).2.1,
      fun u => (hTrackAux u 0 [] (C.layer 0 []) (true, true) (C.valid 0 []) (C.hasA 0 []) (C.hasB 0 [])).2.2⟩
  · intro u a b hu
    exact (hRunSteps u 0 [] (C.layer 0 []) (S 0 []) (hAll 0 [] rfl) (fun q hq => ⟨[], rfl, hq⟩)).1 a b hu
  · intro u hu
    exact (hRunSteps u 0 [] (C.layer 0 []) (S 0 []) (hAll 0 [] rfl) (fun q hq => ⟨[], rfl, hq⟩)).2 hu

/-- **Full Unconditional Equivalence directly on Raw Infinite `Ω`-Trees (`B ∩ Enc_Γ`, Appendix A.5)**:
    For ANY finite ranked alphabet `(Γ, rk)` of arbitrary unbounded rank `r_max` and ANY finite
    `SyncDTA` `M`, there exists an infinite `Ω`-tree `T ∈ Enc_Γ` accepted by the raw top-down
    Büchi tree automaton `combNBTA M` iff `R(M)` contains an infinite directed clique! -/
theorem rawCombNBTA_exists_iff_clique {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    [FinType Γ] [FinType Q] (M : SyncDTA Γ rk Q) :
    (∃ T : RawCombTree Γ, InEncΓ rk T ∧ RawCombNBTAAccepts M T) ↔
      ExistsRam (RTree Γ rk) (fun t1 t2 => M.Accepts (tconvFull (pair2F t1 t2))) :=
  ⟨fun ⟨T, hEnc, hAcc⟩ =>
      let ⟨C, hC⟩ := rawCombNBTA_sound M T hEnc hAcc
      combNBTA_sound M C hC,
   fun hRam =>
      let ⟨C, hC⟩ := combNBTA_complete_of_clique M hRam
      rawCombNBTA_complete_of_comb M C hC⟩

end
end AutoQuant
