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
   - Symbol-transition candidate list `combNodeCandList`: exact length `(|Δ| + 1)^4`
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
    sending ALL `r = pairRk rk a b` children simultaneously! -/
def CombNodeStep {Γ : Type u} {rk : Γ → Nat} {Q : Type v} (M : SyncDTA Γ rk Q)
    (a b : Option Γ) (st : CombState Q) (ch : Fin (pairRk rk a b) → CombState Q) : Prop :=
  have hbb : pairRk rk b b ≤ pairRk rk a b := by dsimp only [pairRk]; omega
  have hab : pairRk rk a b ≤ pairRk rk a b := Nat.le_refl _
  have hnb : pairRk rk none b ≤ pairRk rk a b := by dsimp only [pairRk, optRk]; omega
  have hna : pairRk rk none a ≤ pairRk rk a b := by dsimp only [pairRk, optRk]; omega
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

/-- Full acceptance of an infinite comb generator `C : CombGen Γ rk` by `combNBTA M`. -/
def CombNBTAAccepts {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (C : CombGen Γ rk) : Prop :=
  ∃ (qF : Q) (S : Nat → List Nat → CombState Q),
    M.acc qF ∧
    S 0 [] = (some qF, some qF, none, none) ∧
    ∀ k p, CombLayerRun M (C.layer k p) (S k p) p (fun q st' => st' = S (k + 1) q)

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

/-- Explicit finite enumeration of all symbol-transition candidate 4-tuples from `Δ`
    (`none` = single inert `⊥`-transition, `some tr` = existing transition in `Δ`):
    exact size `(|Δ| + 1)^4`, **completely independent of `r_max`**! -/
def combNodeCandList {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (Δ : List (DTATrans Γ rk Q)) :
    List (Option (DTATrans Γ rk Q) × Option (DTATrans Γ rk Q) ×
          Option (DTATrans Γ rk Q) × Option (DTATrans Γ rk Q)) :=
  let opts := none :: Δ.map some
  opts.flatMap fun t1 =>
    opts.flatMap fun t2 =>
      opts.flatMap fun t3 =>
        opts.map fun t4 => (t1, t2, t3, t4)

theorem combNodeCandList_length {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (Δ : List (DTATrans Γ rk Q)) :
    (combNodeCandList Δ).length = (Δ.length + 1) ^ 4 := by
  dsimp only [combNodeCandList]
  let opts := none :: Δ.map some
  have hlen : opts.length = Δ.length + 1 := by simp [opts]
  change (opts.flatMap fun t1 => opts.flatMap fun t2 => opts.flatMap fun t3 => opts.map fun t4 => (t1, t2, t3, t4)).length = _
  rw [length_flatMap_const opts _ (opts.length * (opts.length * opts.length)) (fun _ =>
    length_flatMap_const opts _ (opts.length * opts.length) (fun _ =>
      length_flatMap_const opts _ opts.length (fun _ => by simp)))]
  rw [hlen]
  generalize Δ.length + 1 = n
  have hpow : n ^ 4 = n * n * n * n := by simp [Nat.pow_succ, Nat.pow_zero]
  rw [hpow, Nat.mul_assoc, Nat.mul_assoc]

/-! ## 5. Soundness of `combNBTA M` for Arbitrary Unbounded Rank -/

/-- Layer-level soundness for all four comb components simultaneously. -/
theorem layerRun_sound {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) :
    ∀ (L : LayerTree Γ rk) (hV : L.Valid)
      (st : CombState Q) (path : List Nat) (cont : List Nat → CombState Q → Prop),
      CombLayerRun M L st path cont →
      (∀ (p : Q) (f1 f2 : List Nat → RTree Γ rk),
        L.hasBOrHash → st.1 = some p →
        (∀ q pH qH, cont q (some pH, some pH, some qH, some qH) →
          M.RunAt (tconvOpt2 (some (f1 q)) (some (f2 q))) pH) →
        M.RunAt (tconvOpt2 (L.optB hV f1 path) (L.optB hV f2 path)) p) ∧
      (∀ (s : Q) (f : List Nat → RTree Γ rk),
        st.2.1 = some s →
        (∀ q pH qH, cont q (some pH, some pH, some qH, some qH) →
          M.RunAt (tconvOpt2 none (some (f q))) qH) →
        M.RunAt (tconvOpt2 (L.optA hV) (L.optB hV f path)) s) ∧
      (∀ (q0 : Q) (f : List Nat → RTree Γ rk),
        L.hasBOrHash → st.2.2.1 = some q0 →
        (∀ q pH qH, cont q (some pH, some pH, some qH, some qH) →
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
        exact hrec path p qH hcont
      · intro s f hs hrec
        have hs' : s = qH := by simp [hst] at hs; exact hs.symm
        subst hs'
        rw [show LayerTree.optA .hash hV = none from dite_eq_right id,
            LayerTree.optB_eq_some_graftB .hash hV trivial f path]
        exact hrec path pH s hcont
      · intro q0 _ _ hq; simp [hst] at hq
      · intro _ hA; exact False.elim hA
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro p f1 f2 _ hp hrec
        have hp' : p = pH := by simp [hst] at hp; exact hp.symm
        subst hp'
        rw [LayerTree.optB_eq_some_graftB .hash hV trivial f1 path,
            LayerTree.optB_eq_some_graftB .hash hV trivial f2 path]
        exact hrec path p qH hcont
      · intro s f hs hrec
        have hs' : s = qH := by simp [hst] at hs; exact hs.symm
        subst hs'
        rw [show LayerTree.optA .hash hV = none from dite_eq_right id,
            LayerTree.optB_eq_some_graftB .hash hV trivial f path]
        exact hrec path pH s hcont
      · intro q0 f _ hq hrec
        have hq' : q0 = qH := by simp [hst] at hq; exact hq.symm
        subst hq'
        rw [LayerTree.optB_eq_some_graftB .hash hV trivial f path]
        exact hrec path pH q0 hcont
      · intro _ hA; exact False.elim hA
  | node a b ch ih =>
    intro hV st path cont hrun
    rcases hrun with ⟨chSt, ⟨hC1, hC2, hC3, hC4⟩, hchRun⟩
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
      exact (hIH j').1 (sub j) f1 f2 hchB hst1 hrec
    · intro s f hs hrec
      rw [hs] at hC2
      rcases hC2 with ⟨sub, hstep, hsub⟩
      rw [SyncDTA.runAt_tconvOpt2_iff, LayerTree.optRoot_optA, LayerTree.optRoot_optB]
      refine ⟨sub, fun j => ?_, hstep⟩
      rw [LayerTree.optChild_optA a b ch hV j, LayerTree.optChild_optB a b ch hV f path j]
      have hst2 : (chSt j).2.1 = some (sub j) := by have := hsub j; simpa [j.isLt] using this
      exact (hIH j).2.1 (sub j) f hst2 hrec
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
      exact (hIH j').2.2.1 (sub j) f hchB hst3 hrec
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
    (hS : ∀ k p, CombLayerRun M (C.layer k p) (S k p) p (fun q st' => st' = S (k + 1) q)) :
    ∀ (n k : Nat) (p : List Nat) (q0 : Q),
      (S k p).2.2.1 = some q0 → (S k p).2.2.2 = some q0 →
      M.RunAt (tconvOpt2 none (some (C.treeAt k p n))) q0 := by
  intro n
  induction n with
  | zero =>
    intro k p q0 _ ht
    have h4 := (layerRun_sound M (C.layer k p) (C.valid k p) (S k p) p _ (hS k p)).2.2.2
    have hrun := h4 q0 (C.hasA k p) ht
    rwa [LayerTree.optA_eq_some_extractA _ _ (C.hasA k p)] at hrun
  | succ n' ih =>
    intro k p q0 hq _
    have h3 := (layerRun_sound M (C.layer k p) (C.valid k p) (S k p) p _ (hS k p)).2.2.1
    have hrun := h3 q0 (fun q => C.treeAt (k + 1) q n') (C.hasB k p) hq (fun q pH qH hEq => by
      have h3' : (S (k + 1) q).2.2.1 = some qH := by rw [← hEq]
      have h4' : (S (k + 1) q).2.2.2 = some qH := by rw [← hEq]
      exact ih (k + 1) q qH h3' h4')
    rwa [LayerTree.optB_eq_some_graftB _ _ (C.hasB k p)] at hrun

theorem combNBTA_sound_pair {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) (C : CombGen Γ rk) (S : Nat → List Nat → CombState Q)
    (hS : ∀ k p, CombLayerRun M (C.layer k p) (S k p) p (fun q st' => st' = S (k + 1) q)) :
    ∀ (i j k : Nat) (p : List Nat) (p0 : Q),
      i < j → (S k p).1 = some p0 → (S k p).2.1 = some p0 →
      M.RunAt (tconvOpt2 (some (C.treeAt k p i)) (some (C.treeAt k p j))) p0 := by
  intro i
  induction i with
  | zero =>
    intro j k p p0 hij _ hs
    cases j with
    | zero => omega
    | succ j' =>
      have h2 := (layerRun_sound M (C.layer k p) (C.valid k p) (S k p) p _ (hS k p)).2.1
      have hrun := h2 p0 (fun q => C.treeAt (k + 1) q j') hs (fun q pH qH hEq => by
        have h3' : (S (k + 1) q).2.2.1 = some qH := by rw [← hEq]
        have h4' : (S (k + 1) q).2.2.2 = some qH := by rw [← hEq]
        exact combNBTA_sound_tail M C S hS j' (k + 1) q qH h3' h4')
      rw [LayerTree.optA_eq_some_extractA _ _ (C.hasA k p),
          LayerTree.optB_eq_some_graftB _ _ (C.hasB k p)] at hrun
      exact hrun
  | succ i' ih =>
    intro j k p p0 hij hp _
    cases j with
    | zero => omega
    | succ j' =>
      have h1 := (layerRun_sound M (C.layer k p) (C.valid k p) (S k p) p _ (hS k p)).1
      have hrun := h1 p0 (fun q => C.treeAt (k + 1) q i') (fun q => C.treeAt (k + 1) q j')
        (C.hasB k p) hp (fun q pH qH hEq => by
          have h1' : (S (k + 1) q).1 = some pH := by rw [← hEq]
          have h2' : (S (k + 1) q).2.1 = some pH := by rw [← hEq]
          exact ih j' (k + 1) q pH (Nat.lt_of_succ_lt_succ hij) h1' h2')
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
  exact combNBTA_sound_pair M C S hS i j 0 [] qF hij h1 h2

/-! ## 6. Completeness on Comb Generators (via D↑TA Determinism) -/

theorem layerRun_complete {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncDTA Γ rk Q) :
    ∀ (L : LayerTree Γ rk) (hV : L.Valid) (path : List Nat)
      (f0 f1 f2 : List Nat → RTree Γ rk)
      (pHash qHash : List Nat → Q) (st : CombState Q),
      (∀ q, M.RunAt (tconvOpt2 (some (f1 q)) (some (f2 q))) (pHash q)) →
      (∀ q, M.RunAt (tconvOpt2 none (some (f0 q))) (qHash q)) →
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
    have hpEq : p = pHash path := M.runAt_unique hrun1 (hf12 path)
    have hsEq : s = qHash path := M.runAt_unique hrun2 (hf0 path)
    have htNone : st.2.2.2 = none := h4n id
    rcases h3 trivial with hqNone | ⟨q, hq, hrun3⟩
    · refine ⟨(some (pHash path), some (pHash path), some (qHash path), some (qHash path)), ?_, rfl⟩
      refine ⟨pHash path, qHash path, Or.inl ?_, rfl⟩
      rcases st with ⟨s1, s2, s3, s4⟩
      dsimp only at hp hs hqNone htNone
      rw [hp, hs, hqNone, htNone, hpEq, hsEq]
    · rw [LayerTree.optB_eq_some_graftB .hash hV trivial f0 path] at hrun3
      have hqEq : q = qHash path := M.runAt_unique hrun3 (hf0 path)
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
    refine ⟨fun j => (ch1 j, ch2 j, ch3 j, ch4 j), ⟨hS1, hS2, hS3, hS4⟩, fun j => ?_⟩
    exact ih j (hV.2 j).2.2 (path ++ [j.val]) f0 f1 f2 pHash qHash
      (ch1 j, ch2 j, ch3 j, ch4 j) hf12 hf0
      (hP1 j).1 (hP1 j).2 (hP2 j) (hP3 j).1 (hP3 j).2 (hP4 j).1 (hP4 j).2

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
    CombNBTAAccepts M C := by
  let S : Nat → List Nat → CombState Q := fun k p =>
    match k with
    | 0 => (some (pLayer 0 p), some (pLayer 0 p), none, none)
    | k' + 1 => (some (pLayer (k' + 1) p), some (pLayer (k' + 1) p),
                 some (qLayer (k' + 1) p), some (qLayer (k' + 1) p))
  refine ⟨pLayer 0 [], S, hAcc, rfl, fun k p => ?_⟩
  have hL := layerRun_complete M (C.layer k p) (C.valid k p) p
    (fun q => C.treeAt (k + 1) q 0)
    (fun q => C.treeAt (k + 1) q 0)
    (fun q => C.treeAt (k + 1) q 1)
    (pLayer (k + 1)) (qLayer (k + 1)) (S k p)
    (fun q => hPair01 (k + 1) q)
    (fun q => hTail0 k q)
  cases k with
  | zero =>
    apply hL
    · intro _; refine ⟨pLayer 0 p, rfl, ?_⟩
      rw [LayerTree.optB_eq_some_graftB _ _ (C.hasB 0 p),
          LayerTree.optB_eq_some_graftB _ _ (C.hasB 0 p)]
      exact hPair12 0 p
    · intro hnotB; exact False.elim (hnotB (C.hasB 0 p))
    · refine ⟨pLayer 0 p, rfl, ?_⟩
      rw [LayerTree.optA_eq_some_extractA _ _ (C.hasA 0 p),
          LayerTree.optB_eq_some_graftB _ _ (C.hasB 0 p)]
      exact hPair01 0 p
    · intro _; exact Or.inl rfl
    · intro _; rfl
    · intro _; exact Or.inl rfl
    · intro _; rfl
  | succ k' =>
    apply hL
    · intro _; refine ⟨pLayer (k' + 1) p, rfl, ?_⟩
      rw [LayerTree.optB_eq_some_graftB _ _ (C.hasB (k' + 1) p),
          LayerTree.optB_eq_some_graftB _ _ (C.hasB (k' + 1) p)]
      exact hPair12 (k' + 1) p
    · intro hnotB; exact False.elim (hnotB (C.hasB (k' + 1) p))
    · refine ⟨pLayer (k' + 1) p, rfl, ?_⟩
      rw [LayerTree.optA_eq_some_extractA _ _ (C.hasA (k' + 1) p),
          LayerTree.optB_eq_some_graftB _ _ (C.hasB (k' + 1) p)]
      exact hPair01 (k' + 1) p
    · intro _; refine Or.inr ⟨qLayer (k' + 1) p, rfl, ?_⟩
      rw [LayerTree.optB_eq_some_graftB _ _ (C.hasB (k' + 1) p)]
      exact hTail1 k' p
    · intro hnotB; exact False.elim (hnotB (C.hasB (k' + 1) p))
    · intro _; refine Or.inr ⟨qLayer (k' + 1) p, rfl, ?_⟩
      rw [LayerTree.optA_eq_some_extractA _ _ (C.hasA (k' + 1) p)]
      exact hTail0 k' p
    · intro hnotA; exact False.elim (hnotA (C.hasA (k' + 1) p))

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
  refine ⟨.ok, S, rfl, rfl, fun k p => ?_⟩
  cases k with
  | zero =>
    refine ⟨fun _ => (some .ok, some .below, none, none), ?_, fun j => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · refine ⟨fun _ => .ok, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun _ => rfl, rfl⟩)), fun j => ?_⟩
        have hj : j.val < 3 := j.isLt; simp [pairRk, optRk, ternRk, hj]
      · refine ⟨fun _ => .below, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun _ => rfl, rfl⟩)), fun j => ?_⟩
        have hj : j.val < 3 := j.isLt; simp [pairRk, optRk, ternRk, hj]
      · intro _; rfl
      · intro _; rfl
    · refine ⟨(some .ok, some .ok, some .below, some .below), ⟨.ok, .below, Or.inl rfl, rfl⟩, rfl⟩
  | succ k' =>
    refine ⟨fun _ => (some .ok, some .below, some .below, none), ?_, fun j => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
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

end
end AutoQuant
