import AutoQuant.Combinatorics
import AutoQuant.WordRamsey

/-!
# Part II: Tree-Automatic Structures — $2|Q|$-State Quantifier Elimination

Self-contained (zero-Mathlib) Lean 4 formalization of:
1. Ranked trees (`RTree`), synchronous tree convolution (`tconv`), track extraction
   (`extractTrack`), and synchronous bottom-up nondeterministic finite tree automata (`SyncNFTA`).
2. Structural shape-and-fringe decomposition (`ShapeTree`, `Fringe`, `overlayTree1`,
   `overlayTree2`) with `FinType` instances and multi-slot constant-or-injective extraction.
3. **Lemma II.6**: Tree `∃` (`|Q|` states) and `∃∞` (`Q × Bool`, `2|Q|` states) elimination
   (exact soundness, completeness, and synchronicity preservation, for both `k = 0` and `k ≥ 1`).
4. **Lemma II.7**: Tree Prefix-Synchronized Ramsey Lemma (`Q × Bool`, `2|Q|` states) —
   exact soundness, completeness, and synchronicity preservation, for both `k = 0` and `k ≥ 1`.
-/

namespace AutoQuant

/-! ## 1. Finite Dependent Products, Options, and Ranked Trees -/

/-- Finite enumeration of dependent functions `(j : Fin r) → F j`. -/
def finDepList : {r : Nat} → {F : Fin r → Type u} →
    ((j : Fin r) → List (F j)) → List ((j : Fin r) → F j)
  | 0, _, _ => [fun j => absurd j.isLt (Nat.not_lt_zero _)]
  | r + 1, F, ls =>
    (ls ⟨0, Nat.zero_lt_succ r⟩).flatMap fun x =>
      (finDepList (F := fun j : Fin r => F j.succ) (fun j => ls j.succ)).map fun f =>
        fun i : Fin (r + 1) =>
          if h : i.val = 0 then
            (Fin.ext h.symm : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) = i) ▸ x
          else
            (Fin.ext (by show (i.val - 1) + 1 = i.val; omega) :
              Fin.succ ⟨i.val - 1, by omega⟩ = i) ▸ f ⟨i.val - 1, by omega⟩

theorem mem_finDepList :
    ∀ {r : Nat} {F : Fin r → Type u} (ls : (j : Fin r) → List (F j)),
      (∀ j x, x ∈ ls j) → ∀ f : (j : Fin r) → F j, f ∈ finDepList ls
  | 0, _, _, _, f => by
    simp only [finDepList, List.mem_singleton]
    funext j
    exact absurd j.isLt (Nat.not_lt_zero _)
  | r + 1, F, ls, hls, f => by
    simp only [finDepList, List.mem_flatMap, List.mem_map]
    refine ⟨f ⟨0, Nat.zero_lt_succ r⟩, hls _ _,
      fun j : Fin r => f j.succ,
      mem_finDepList (fun j => ls j.succ) (fun j => hls j.succ) _, ?_⟩
    funext i
    by_cases h : i.val = 0
    · rw [dite_eq_left h]
      cases i with
      | mk val isLt =>
        dsimp only at h
        subst h
        rfl
    · rw [dite_eq_right h]
      cases i with
      | mk val isLt =>
        cases val with
        | zero => exact absurd rfl h
        | succ v => rfl

theorem nodup_finDepList :
    ∀ {r : Nat} {F : Fin r → Type u} (ls : (j : Fin r) → List (F j)),
      (∀ j, (ls j).Nodup) → (finDepList ls).Nodup
  | 0, _, _, _ => by simp [finDepList]
  | r + 1, F, ls, hnd =>
    nodup_flatMap_of_disj
      (fun x => nodup_map_of_inj (fun f1 f2 heq => by
        funext j
        have h := congrFun heq j.succ
        simpa [Fin.succ] using h) (nodup_finDepList (fun j => ls j.succ) (fun j => hnd j.succ)))
      (fun x1 x2 hne g hg1 hg2 => by
        rcases List.mem_map.mp hg1 with ⟨f1, _, rfl⟩
        rcases List.mem_map.mp hg2 with ⟨f2, _, heq⟩
        have h0 := congrFun heq ⟨0, Nat.zero_lt_succ r⟩
        simp at h0
        exact hne h0.symm)
      (hnd ⟨0, Nat.zero_lt_succ r⟩)

instance {r : Nat} {F : Fin r → Type u} [∀ j, FinType (F j)] : FinType ((j : Fin r) → F j) where
  elems := finDepList (fun j => FinType.elems (α := F j))
  complete := mem_finDepList _ (fun _ x => FinType.complete x)
  nodup := nodup_finDepList _ (fun _j => FinType.nodup)

/-- Sequence `Fin r → Option α` into `Option (Fin r → α)`. -/
def seqOptionFin {α : Type u} : {r : Nat} → (Fin r → Option α) → Option (Fin r → α)
  | 0, _ => some (fun j => absurd j.isLt (Nat.not_lt_zero _))
  | r + 1, f =>
    match f ⟨0, Nat.zero_lt_succ r⟩, seqOptionFin (fun j : Fin r => f j.succ) with
    | some x, some g => some fun i =>
        if h : i.val = 0 then x else g ⟨i.val - 1, by omega⟩
    | _, _ => none

theorem seqOptionFin_some {α : Type u} :
    ∀ {r : Nat} (f : Fin r → α), seqOptionFin (fun i => some (f i)) = some f
  | 0, f => by
    simp only [seqOptionFin, Option.some.injEq]
    funext j
    exact absurd j.isLt (Nat.not_lt_zero _)
  | r + 1, f => by
    simp only [seqOptionFin]
    rw [seqOptionFin_some (fun j : Fin r => f j.succ)]
    simp only [Option.some.injEq]
    funext i
    by_cases h : i.val = 0
    · rw [dite_eq_left h]
      congr 1
      exact Fin.ext h.symm
    · rw [dite_eq_right h]
      dsimp only [Fin.succ]
      congr 1
      apply Fin.ext
      dsimp only
      omega

/-- Maximum of a finite function `Fin n → Nat`. -/
def maxFin : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => max (maxFin (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                    (f ⟨n, Nat.lt_succ_self n⟩)

theorem le_maxFin : ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n), f i ≤ maxFin f
  | 0, _, i => absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, f, i => by
    dsimp only [maxFin]
    by_cases h : i.val < n
    · exact Nat.le_trans (le_maxFin (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, h⟩)
        (Nat.le_max_left _ _)
    · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      subst heq
      exact Nat.le_max_right _ _

theorem maxFin_le : ∀ {n : Nat} (f : Fin n → Nat) (M : Nat), (∀ i, f i ≤ M) → maxFin f ≤ M
  | 0, _, _, _ => Nat.zero_le _
  | n + 1, f, M, h => by
    dsimp only [maxFin]
    exact Nat.max_le.mpr
      ⟨maxFin_le (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) M (fun j => h _),
       h ⟨n, Nat.lt_succ_self n⟩⟩

theorem exists_of_lt_maxFin :
    ∀ {n : Nat} {f : Fin n → Nat} {x : Nat}, x < maxFin f → ∃ i : Fin n, x < f i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, f, x, h => by
    dsimp only [maxFin] at h
    by_cases h1 : x < f ⟨n, Nat.lt_succ_self n⟩
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, h1⟩
    · have h2 : x < maxFin (fun j : Fin n => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by omega
      rcases exists_of_lt_maxFin h2 with ⟨j, hj⟩
      exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj⟩

/-- Append one coordinate `x` to a `k`-tuple `z : Fin k → α`. -/
def snoc1 {α : Type u} {k : Nat} (z : Fin k → α) (x : α) : Fin (k + 1) → α :=
  fun i => if h : i.val < k then z ⟨i.val, h⟩ else x

/-- Ranked finite non-empty tree over alphabet `Γ` with rank function `rk : Γ → Nat`. -/
inductive RTree (Γ : Type u) (rk : Γ → Nat) : Type u where
  | node (a : Γ) (ch : Fin (rk a) → RTree Γ rk) : RTree Γ rk

/-- Root label of a ranked tree. -/
def RTree.label {Γ : Type u} {rk : Γ → Nat} : RTree Γ rk → Γ
  | .node a _ => a

theorem RTree.node_inj_ch {A : Type u} {rkA : A → Nat} {a : A}
    {ch1 ch2 : Fin (rkA a) → RTree A rkA}
    (h : RTree.node a ch1 = RTree.node a ch2) : ch1 = ch2 := by
  cases h; rfl

theorem RTree.node_heq_ch {A : Type u} {rkA : A → Nat} {a1 a2 : A}
    {ch1 : Fin (rkA a1) → RTree A rkA} {ch2 : Fin (rkA a2) → RTree A rkA}
    (h : RTree.node a1 ch1 = RTree.node a2 ch2) (j : Fin (rkA a1)) (hj : j.val < rkA a2) :
    ch1 j = ch2 ⟨j.val, hj⟩ := by
  cases h; rfl

/-- Height of a ranked tree (always ≥ 1). -/
def RTree.height {Γ : Type u} {rk : Γ → Nat} : RTree Γ rk → Nat
  | .node _ ch => 1 + maxFin (fun j => (ch j).height)

theorem RTree.height_pos {Γ : Type u} {rk : Γ → Nat} (t : RTree Γ rk) : 0 < t.height := by
  cases t with
  | node _ _ => dsimp only [RTree.height]; omega

/-- Rank of an optional symbol (`none` = padding `⋄` has rank 0). -/
def optRk {Γ : Type u} (rk : Γ → Nat) : Option Γ → Nat
  | none => 0
  | some a => rk a

/-- Rank of a synchronous `m`-tuple `(a_1, ..., a_m) ∈ (Γ ∪ {⋄})^m`. -/
def tupleRk {Γ : Type u} (rk : Γ → Nat) {m : Nat} (a : Fin m → Option Γ) : Nat :=
  maxFin (fun i => optRk rk (a i))

theorem le_tupleRk {Γ : Type u} (rk : Γ → Nat) {m : Nat} (a : Fin m → Option Γ) (i : Fin m) :
    optRk rk (a i) ≤ tupleRk rk a :=
  le_maxFin (fun l => optRk rk (a l)) i

theorem tupleRk_snoc1 {Γ : Type u} (rk : Γ → Nat) {k : Nat}
    (a : Fin k → Option Γ) (c : Option Γ) :
    tupleRk rk (snoc1 a c) = max (tupleRk rk a) (optRk rk c) := by
  apply Nat.le_antisymm
  · apply maxFin_le
    intro i
    dsimp only [snoc1]
    by_cases h : i.val < k
    · rw [dite_eq_left h]
      exact Nat.le_trans (le_tupleRk rk a ⟨i.val, h⟩) (Nat.le_max_left _ _)
    · rw [dite_eq_right h]
      exact Nat.le_max_right _ _
  · apply Nat.max_le.mpr
    constructor
    · apply maxFin_le
      intro i
      have h := le_tupleRk rk (snoc1 a c) ⟨i.val, by omega⟩
      have hsn : snoc1 a c ⟨i.val, by omega⟩ = a i := by simp [snoc1, i.isLt]
      rwa [hsn] at h
    · have h := le_tupleRk rk (snoc1 a c) ⟨k, by omega⟩
      have hnk : ¬ (k < k) := Nat.lt_irrefl k
      have hsn : snoc1 a c ⟨k, by omega⟩ = c := by simp [snoc1, hnk]
      rwa [hsn] at h

theorem tupleRk_snoc2 {Γ : Type u} (rk : Γ → Nat) {k : Nat}
    (a : Fin k → Option Γ) (c1 c2 : Option Γ) :
    tupleRk rk (snoc2 a c1 c2) = max (max (tupleRk rk a) (optRk rk c1)) (optRk rk c2) := by
  apply Nat.le_antisymm
  · apply maxFin_le
    intro i
    dsimp only [snoc2]
    by_cases h1 : i.val < k
    · rw [dite_eq_left h1]
      exact Nat.le_trans (Nat.le_trans (le_tupleRk rk a ⟨i.val, h1⟩)
        (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
    · rw [dite_eq_right h1]
      by_cases h2 : i.val = k
      · rw [ite_eq_left h2]
        exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      · rw [ite_eq_right h2]
        exact Nat.le_max_right _ _
  · apply Nat.max_le.mpr
    constructor
    · apply Nat.max_le.mpr
      constructor
      · apply maxFin_le
        intro i
        have h := le_tupleRk rk (snoc2 a c1 c2) ⟨i.val, by omega⟩
        have hsn : snoc2 a c1 c2 ⟨i.val, by omega⟩ = a i := by simp [snoc2, i.isLt]
        rwa [hsn] at h
      · have h := le_tupleRk rk (snoc2 a c1 c2) ⟨k, by omega⟩
        have hnk : ¬ (k < k) := Nat.lt_irrefl k
        have hsn : snoc2 a c1 c2 ⟨k, by omega⟩ = c1 := by simp [snoc2, hnk]
        rwa [hsn] at h
    · have h := le_tupleRk rk (snoc2 a c1 c2) ⟨k + 1, by omega⟩
      have h1 : ¬ (k + 1 < k) := by omega
      have h2 : ¬ (k + 1 = k) := by omega
      have hsn : snoc2 a c1 c2 ⟨k + 1, by omega⟩ = c2 := by simp [snoc2, h1]
      rwa [hsn] at h

theorem tupleRk_snoc2_diag {Γ : Type u} (rk : Γ → Nat) {k : Nat}
    (a : Fin k → Option Γ) (c : Option Γ) :
    tupleRk rk (snoc2 a c c) = max (tupleRk rk a) (optRk rk c) := by
  rw [tupleRk_snoc2]
  omega

theorem lt_tupleRk_snoc1_left {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    {a : Fin k → Option Γ} {c : Option Γ} {j : Nat} (h : j < tupleRk rk a) :
    j < tupleRk rk (snoc1 a c) := by
  rw [tupleRk_snoc1]; exact Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)

theorem lt_fringe_of_snoc1 {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    {a : Fin k → Option Γ} {c : Option Γ} {j : Nat}
    (hj : j < tupleRk rk (snoc1 a c)) (h : ¬ j < tupleRk rk a) :
    j - tupleRk rk a < optRk rk c - tupleRk rk a := by
  rw [tupleRk_snoc1] at hj; omega

theorem lt_tupleRk_snoc1_fringe {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    {a : Fin k → Option Γ} {c : Option Γ} {j : Nat}
    (hj : j < optRk rk c - tupleRk rk a) :
    tupleRk rk a + j < tupleRk rk (snoc1 a c) := by
  rw [tupleRk_snoc1]; omega

theorem lt_tupleRk_snoc2_left {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    {a : Fin k → Option Γ} {c : Option Γ} {j : Nat} (h : j < tupleRk rk a) :
    j < tupleRk rk (snoc2 a c c) := by
  rw [tupleRk_snoc2_diag]; exact Nat.lt_of_lt_of_le h (Nat.le_max_left _ _)

theorem lt_fringe_of_snoc2 {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    {a : Fin k → Option Γ} {c : Option Γ} {j : Nat}
    (hj : j < tupleRk rk (snoc2 a c c)) (h : ¬ j < tupleRk rk a) :
    j - tupleRk rk a < optRk rk c - tupleRk rk a := by
  rw [tupleRk_snoc2_diag] at hj; omega

theorem lt_tupleRk_snoc2_fringe {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    {a : Fin k → Option Γ} {c : Option Γ} {j : Nat}
    (hj : j < optRk rk c - tupleRk rk a) :
    tupleRk rk a + j < tupleRk rk (snoc2 a c c) := by
  rw [tupleRk_snoc2_diag]; omega

/-- Root symbol of an optional tree. -/
def optRoot {Γ : Type u} {rk : Γ → Nat} : Option (RTree Γ rk) → Option Γ
  | none => none
  | some (.node a _) => some a

/-- `j`-th child of an optional tree (`none` if out of bounds or `none`). -/
def optChild {Γ : Type u} {rk : Γ → Nat} : Option (RTree Γ rk) → Nat → Option (RTree Γ rk)
  | none, _ => none
  | some (.node a ch), j => if h : j < rk a then some (ch ⟨j, h⟩) else none

/-- Height of an optional tree (`0` for `none`). -/
def optHeight {Γ : Type u} {rk : Γ → Nat} : Option (RTree Γ rk) → Nat
  | none => 0
  | some t => t.height

theorem optHeight_child_lt {Γ : Type u} {rk : Γ → Nat} {m : Nat}
    (ts : Fin m → Option (RTree Γ rk))
    {j : Nat} (hj : j < tupleRk rk (fun i => optRoot (ts i))) :
    maxFin (fun i => optHeight (optChild (ts i) j)) < maxFin (fun i => optHeight (ts i)) := by
  rcases exists_of_lt_maxFin hj with ⟨i0, hi0⟩
  have hpos : 0 < maxFin (fun i => optHeight (ts i)) := by
    cases hts0 : ts i0 with
    | none => simp [hts0, optRoot, optRk] at hi0
    | some t0 =>
      have h1 : 0 < optHeight (ts i0) := by rw [hts0]; exact t0.height_pos
      exact Nat.lt_of_lt_of_le h1 (le_maxFin (fun i => optHeight (ts i)) i0)
  suffices hall : ∀ i : Fin m, optHeight (optChild (ts i) j) + 1 ≤ maxFin (fun l => optHeight (ts l)) by
    have hle := maxFin_le (fun i => optHeight (optChild (ts i) j)) (maxFin (fun l => optHeight (ts l)) - 1)
      (fun i => by have := hall i; omega)
    omega
  intro i
  cases htsi : ts i with
  | none =>
    exact hpos
  | some t =>
    cases t with
    | node a ch =>
      dsimp only [optChild]
      by_cases hja : j < rk a
      · rw [dite_eq_left hja]
        have hch : (ch ⟨j, hja⟩).height + 1 ≤ (RTree.node a ch).height := by
          dsimp only [RTree.height]
          have := le_maxFin (fun l => (ch l).height) ⟨j, hja⟩
          omega
        have hle := le_maxFin (fun l => optHeight (ts l)) i
        rw [htsi] at hle
        exact Nat.le_trans hch hle
      · rw [dite_eq_right hja]
        exact hpos

/-- Synchronous tree convolution `⊗(t_1, ..., t_m)` of optional ranked trees. -/
def tconv {Γ : Type u} {rk : Γ → Nat} {m : Nat}
    (ts : Fin m → Option (RTree Γ rk)) : RTree (Fin m → Option Γ) (tupleRk rk) :=
  .node (fun i => optRoot (ts i)) fun j =>
    tconv (fun i => optChild (ts i) j.val)
termination_by maxFin (fun i => optHeight (ts i))
decreasing_by exact optHeight_child_lt ts j.isLt

theorem tconv_unfold {Γ : Type u} {rk : Γ → Nat} {m : Nat}
    (ts : Fin m → Option (RTree Γ rk)) :
    tconv ts = .node (fun i => optRoot (ts i)) (fun j => tconv (fun i => optChild (ts i) j.val)) := by
  rw [tconv]

/-- Synchronous convolution of `m` non-empty trees `ts : Fin m → RTree Γ rk`. -/
def tconvFull {Γ : Type u} {rk : Γ → Nat} {m : Nat} (ts : Fin m → RTree Γ rk) :
    RTree (Fin m → Option Γ) (tupleRk rk) :=
  tconv (fun i => some (ts i))

/-- Padding a single tree `h` with `k` leading `⋄` tracks: `⊗(ε^k, h)`. -/
def padTree1 {Γ : Type u} {rk : Γ → Nat} (k : Nat) (h : RTree Γ rk) :
    RTree (Fin (k + 1) → Option Γ) (tupleRk rk) :=
  tconv (snoc1 (fun _ : Fin k => none) (some h))

/-- Padding two trees `(h1, h2)` with `k` leading `⋄` tracks: `⊗(ε^k, h1, h2)`. -/
def padTree2 {Γ : Type u} {rk : Γ → Nat} (k : Nat) (h1 h2 : RTree Γ rk) :
    RTree (Fin (k + 2) → Option Γ) (tupleRk rk) :=
  tconv (snoc2 (fun _ : Fin k => none) (some h1) (some h2))

/-- Extract track `i` from a tree over `(Γ ∪ {⋄})^m` without dummy fallback values. -/
def extractTrack {Γ : Type u} {rk : Γ → Nat} {m : Nat} :
    RTree (Fin m → Option Γ) (tupleRk rk) → (i : Fin m) → Option (RTree Γ rk)
  | .node a ch, i =>
    match h : a i with
    | none => none
    | some c =>
      (seqOptionFin fun j : Fin (rk c) =>
        have hj : j.val < tupleRk rk a :=
          Nat.lt_of_lt_of_le j.isLt (by
            have hle := le_tupleRk rk a i
            rw [h] at hle
            exact hle)
        extractTrack (ch ⟨j.val, hj⟩) i).map (RTree.node c)

theorem extractTrack_node_none {Γ : Type u} {rk : Γ → Nat} {m : Nat}
    (a : Fin m → Option Γ) (ch : Fin (tupleRk rk a) → RTree (Fin m → Option Γ) (tupleRk rk))
    (i : Fin m) (h : a i = none) :
    extractTrack (.node a ch) i = none := by
  unfold extractTrack
  split
  · rfl
  · rename_i c hc; rw [h] at hc; exact nomatch hc

theorem extractTrack_node_some {Γ : Type u} {rk : Γ → Nat} {m : Nat}
    (a : Fin m → Option Γ) (ch : Fin (tupleRk rk a) → RTree (Fin m → Option Γ) (tupleRk rk))
    (i : Fin m) (c : Γ) (h : a i = some c) :
    extractTrack (.node a ch) i =
      (seqOptionFin fun j : Fin (rk c) =>
        extractTrack (ch ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by
          have hle : optRk rk (a i) ≤ tupleRk rk a := le_tupleRk rk a i
          rw [h] at hle
          exact hle)⟩) i).map (RTree.node c) := by
  conv => lhs; unfold extractTrack
  split
  · rename_i hc; rw [h] at hc; exact nomatch hc
  · rename_i c' hc
    rw [h] at hc
    cases hc
    rfl

theorem extractTrack_tconv {Γ : Type u} {rk : Γ → Nat} {m : Nat}
    (ts : Fin m → Option (RTree Γ rk)) (i : Fin m) :
    extractTrack (tconv ts) i = ts i := by
  rw [tconv_unfold]
  cases htsi : ts i with
  | none =>
    exact extractTrack_node_none _ _ i (by simp [htsi, optRoot])
  | some t =>
    cases t with
    | node c ch =>
      have hroot : optRoot (ts i) = some c := by simp [htsi, optRoot]
      rw [extractTrack_node_some _ _ i c hroot]
      have hch : ∀ j : Fin (rk c),
          extractTrack (tconv (fun l => optChild (ts l) j.val)) i = some (ch j) := by
        intro j
        rw [extractTrack_tconv (fun l => optChild (ts l) j.val) i]
        simp [htsi, optChild, j.isLt]
      have hfn : (fun j : Fin (rk c) =>
          extractTrack (tconv (fun l => optChild (ts l) j.val)) i) =
          (fun j : Fin (rk c) => some (ch j)) := funext hch
      rw [hfn, seqOptionFin_some]
      rfl
termination_by maxFin (fun l => optHeight (ts l))
decreasing_by
  have hj : j.val < tupleRk rk (fun l => optRoot (ts l)) :=
    Nat.lt_of_lt_of_le j.isLt (by
      have hle := le_tupleRk rk (fun l => optRoot (ts l)) i
      simpa [hroot, optRk] using hle)
  exact optHeight_child_lt ts hj

/-! ## 2. Shape-and-Fringe Decomposition for Fixed Base Tree -/

/-- A labeling of every node of a fixed base tree `base` with values in `β`. -/
inductive ShapeTree {A : Type u} {rkA : A → Nat} (β : Type v) : RTree A rkA → Type (max u v) where
  | node {a : A} {ch : Fin (rkA a) → RTree A rkA}
      (val : β) (sub : (j : Fin (rkA a)) → ShapeTree β (ch j)) :
      ShapeTree β (.node a ch)

/-- Root value of a `ShapeTree`. -/
def ShapeTree.root {A : Type u} {rkA : A → Nat} {β : Type v} {t : RTree A rkA} :
    ShapeTree β t → β
  | .node v _ => v

theorem ShapeTree.node_inj_sub {A : Type u} {rkA : A → Nat} {β : Type v}
    {a : A} {ch : Fin (rkA a) → RTree A rkA} {v : β}
    {s1 s2 : (j : Fin (rkA a)) → ShapeTree β (ch j)}
    (h : ShapeTree.node v s1 = ShapeTree.node v s2) (j : Fin (rkA a)) :
    s1 j = s2 j := by
  cases h; rfl

/-- Finite enumeration of `ShapeTree β base` for any `[FinType β]`. -/
@[instance_reducible]
def shapeTreeFinType {A : Type u} {rkA : A → Nat} (β : Type v) [FinType β] :
    (base : RTree A rkA) → FinType (ShapeTree β base)
  | .node a ch =>
    haveI : ∀ j : Fin (rkA a), FinType (ShapeTree β (ch j)) := fun j => shapeTreeFinType β (ch j)
    { elems := (FinType.elems (α := β)).flatMap fun val =>
        (FinType.elems (α := (j : Fin (rkA a)) → ShapeTree β (ch j))).map fun sub =>
          ShapeTree.node val sub
      complete := fun s => by
        cases s with
        | node val sub =>
          simp only [List.mem_flatMap, List.mem_map]
          exact ⟨val, FinType.complete val, sub, FinType.complete sub, rfl⟩
      nodup :=
        nodup_flatMap_of_disj
          (fun val => nodup_map_of_inj (fun _ _ heq => by cases heq; rfl) FinType.nodup)
          (fun v1 v2 hne s hs1 hs2 => by
            rcases List.mem_map.mp hs1 with ⟨_, _, rfl⟩
            rcases List.mem_map.mp hs2 with ⟨_, _, heq⟩
            cases heq; exact hne rfl)
          FinType.nodup }

instance {A : Type u} {rkA : A → Nat} {β : Type v} [FinType β] {base : RTree A rkA} :
    FinType (ShapeTree β base) :=
  shapeTreeFinType β base

/-- Inductive fringe vector of values in `X` attached along the boundary `∂D(w)` of `w`. -/
inductive Fringe {Γ : Type u} {rk : Γ → Nat} {k : Nat} (X : Type v) :
    {base : RTree (Fin k → Option Γ) (tupleRk rk)} → ShapeTree (Option Γ) base → Type (max u v) where
  | mk {a : Fin k → Option Γ} {ch : Fin (tupleRk rk a) → RTree (Fin k → Option Γ) (tupleRk rk)}
      {c : Option Γ} {wch : (j : Fin (tupleRk rk a)) → ShapeTree (Option Γ) (ch j)}
      (loc : Fin (optRk rk c - tupleRk rk a) → X)
      (sub : (j : Fin (tupleRk rk a)) → Fringe X (wch j)) :
      Fringe X (.node c wch)

/-- `FinType` instance for `Fringe X w` whenever `[FinType X]`. -/
@[instance_reducible]
def fringeFinType {Γ : Type u} {rk : Γ → Nat} {k : Nat} (X : Type v) [FinType X] :
    {base : RTree (Fin k → Option Γ) (tupleRk rk)} → (w : ShapeTree (Option Γ) base) →
    FinType (Fringe X w)
  | .node a _, .node c wch =>
    haveI : ∀ j : Fin (tupleRk rk a), FinType (Fringe X (wch j)) := fun j => fringeFinType X (wch j)
    { elems := (FinType.elems (α := Fin (optRk rk c - tupleRk rk a) → X)).flatMap fun loc =>
        (FinType.elems (α := (j : Fin (tupleRk rk a)) → Fringe X (wch j))).map fun sub =>
          Fringe.mk loc sub
      complete := fun fr => by
        cases fr with
        | mk loc sub =>
          simp only [List.mem_flatMap, List.mem_map]
          exact ⟨loc, FinType.complete loc, sub, FinType.complete sub, rfl⟩
      nodup :=
        nodup_flatMap_of_disj
          (fun loc => nodup_map_of_inj (fun _ _ heq => by cases heq; rfl) FinType.nodup)
          (fun l1 l2 hne fr h1 h2 => by
            rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
            rcases List.mem_map.mp h2 with ⟨_, _, heq⟩
            cases heq; exact hne rfl)
          FinType.nodup }

instance {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v} [FinType X]
    {base : RTree (Fin k → Option Γ) (tupleRk rk)} {w : ShapeTree (Option Γ) base} :
    FinType (Fringe X w) :=
  fringeFinType X w

/-- Projections of `Fringe.mk`. -/
def Fringe.loc {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v}
    {a : Fin k → Option Γ} {ch : Fin (tupleRk rk a) → RTree (Fin k → Option Γ) (tupleRk rk)}
    {c : Option Γ} {wch : (j : Fin (tupleRk rk a)) → ShapeTree (Option Γ) (ch j)} :
    Fringe X (.node c wch) → Fin (optRk rk c - tupleRk rk a) → X
  | .mk loc _ => loc

def Fringe.sub {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v}
    {a : Fin k → Option Γ} {ch : Fin (tupleRk rk a) → RTree (Fin k → Option Γ) (tupleRk rk)}
    {c : Option Γ} {wch : (j : Fin (tupleRk rk a)) → ShapeTree (Option Γ) (ch j)} :
    Fringe X (.node c wch) → (j : Fin (tupleRk rk a)) → Fringe X (wch j)
  | .mk _ sub => sub

theorem Fringe.ext {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v}
    {a : Fin k → Option Γ} {ch : Fin (tupleRk rk a) → RTree (Fin k → Option Γ) (tupleRk rk)}
    {c : Option Γ} {wch : (j : Fin (tupleRk rk a)) → ShapeTree (Option Γ) (ch j)}
    {f1 f2 : Fringe X (.node c wch)}
    (h1 : f1.loc = f2.loc) (h2 : f1.sub = f2.sub) : f1 = f2 := by
  cases f1; cases f2
  dsimp only [Fringe.loc, Fringe.sub] at h1 h2
  subst h1; subst h2; rfl

/-- Universal quantification over every fringe slot. -/
def FringeAll {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v} (P : X → Prop) :
    {base : RTree (Fin k → Option Γ) (tupleRk rk)} → {w : ShapeTree (Option Γ) base} →
    Fringe X w → Prop
  | _, _, .mk loc sub => (∀ j, P (loc j)) ∧ (∀ j, FringeAll P (sub j))

/-- Existential quantification over fringe slots (exact semantics of the OR-bit). -/
def FringeAny {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v} (P : X → Prop) :
    {base : RTree (Fin k → Option Γ) (tupleRk rk)} → {w : ShapeTree (Option Γ) base} →
    Fringe X w → Prop
  | _, _, .mk loc sub => (∃ j, P (loc j)) ∨ (∃ j, FringeAny P (sub j))

/-- Pointwise relation between two fringe assignments. -/
def FringeRel {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v} {Y : Type w}
    (R : X → Y → Prop) :
    {base : RTree (Fin k → Option Γ) (tupleRk rk)} → {w : ShapeTree (Option Γ) base} →
    Fringe X w → Fringe Y w → Prop
  | _, _, .mk loc1 sub1, .mk loc2 sub2 =>
    (∀ j, R (loc1 j) (loc2 j)) ∧ (∀ j, FringeRel R (sub1 j) (sub2 j))

/-- Pointwise ternary relation between two fringe value assignments and a fringe state assignment. -/
def FringeRel3 {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v} {Y : Type w}
    (R : X → X → Y → Prop) :
    {base : RTree (Fin k → Option Γ) (tupleRk rk)} → {w : ShapeTree (Option Γ) base} →
    Fringe X w → Fringe X w → Fringe Y w → Prop
  | _, _, .mk loc1 sub1, .mk loc2 sub2, .mk locQ subQ =>
    (∀ j, R (loc1 j) (loc2 j) (locQ j)) ∧ (∀ j, FringeRel3 R (sub1 j) (sub2 j) (subQ j))

/-- Pointwise distinctness witness at some fringe slot. -/
def FringeDiff {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v} :
    {base : RTree (Fin k → Option Γ) (tupleRk rk)} → {w : ShapeTree (Option Γ) base} →
    Fringe X w → Fringe X w → Prop
  | _, _, .mk loc1 sub1, .mk loc2 sub2 =>
    (∃ j, loc1 j ≠ loc2 j) ∨ (∃ j, FringeDiff (sub1 j) (sub2 j))

/-- Helper: given a finite family `Nat → Fin r → β`, pass to a strictly increasing
    subsequence where EVERY coordinate is either constant or injective. -/
theorem fin_const_or_inj_subseq {β : Type v} :
    ∀ {r : Nat} (F : Nat → Fin r → β),
      ∃ g : Nat → Nat, StrictMonoNat g ∧
        ∀ j : Fin r,
          (∃ b : β, ∀ n, F (g n) j = b) ∨
          Function.Injective (fun n => F (g n) j)
  | 0, _ => ⟨id, fun _ _ h => h, fun j => absurd j.isLt (Nat.not_lt_zero _)⟩
  | r + 1, F => by
    rcases fin_const_or_inj_subseq (fun n (j : Fin r) => F n j.succ) with ⟨g1, hg1, hrest⟩
    rcases const_or_inj_subseq (fun n => F (g1 n) ⟨0, Nat.zero_lt_succ r⟩) with
      ⟨b0, g2, hg2, hb0⟩ | ⟨g2, hg2, hinj0⟩
    · refine ⟨fun n => g1 (g2 n), hg1.comp hg2, fun j => ?_⟩
      cases j with
      | mk val isLt =>
        cases val with
        | zero => left; exact ⟨b0, hb0⟩
        | succ v =>
          rcases hrest ⟨v, Nat.lt_of_succ_lt_succ isLt⟩ with ⟨b, hb⟩ | hinj
          · left; exact ⟨b, fun n => hb (g2 n)⟩
          · right; exact fun x y hxy => hg2.inj x y (hinj hxy)
    · refine ⟨fun n => g1 (g2 n), hg1.comp hg2, fun j => ?_⟩
      cases j with
      | mk val isLt =>
        cases val with
        | zero => right; exact hinj0
        | succ v =>
          rcases hrest ⟨v, Nat.lt_of_succ_lt_succ isLt⟩ with ⟨b, hb⟩ | hinj
          · left; exact ⟨b, fun n => hb (g2 n)⟩
          · right; exact fun x y hxy => hg2.inj x y (hinj hxy)

/-- Dependent version of subsequence refinement over `Fin r`. -/
theorem dep_subseq_refine {r : Nat} {P : Fin r → (Nat → Nat) → Prop}
    (hstep : ∀ (j : Fin r) (g : Nat → Nat), StrictMonoNat g →
      ∃ h : Nat → Nat, StrictMonoNat h ∧ P j (fun n => g (h n)))
    (hmono : ∀ (j : Fin r) (g h : Nat → Nat), StrictMonoNat h → P j g → P j (fun n => g (h n))) :
    ∃ g : Nat → Nat, StrictMonoNat g ∧ ∀ j : Fin r, P j g := by
  induction r with
  | zero => exact ⟨id, fun _ _ h => h, fun j => absurd j.isLt (Nat.not_lt_zero _)⟩
  | succ r ih =>
    rcases ih (P := fun j => P j.succ) (fun j => hstep j.succ) (fun j => hmono j.succ) with
      ⟨g1, hg1, hrest⟩
    rcases hstep ⟨0, Nat.zero_lt_succ r⟩ g1 hg1 with ⟨g2, hg2, h0⟩
    refine ⟨fun n => g1 (g2 n), hg1.comp hg2, fun j => ?_⟩
    cases j with
    | mk val isLt =>
      cases val with
      | zero => exact h0
      | succ v => exact hmono ⟨v + 1, isLt⟩ g1 g2 hg2 (hrest ⟨v, Nat.lt_of_succ_lt_succ isLt⟩)

/-- Every fringe slot in a sequence `f : Nat → Fringe X w` is either constant or injective. -/
def FringeSlotConstOrInj {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v} :
    {base : RTree (Fin k → Option Γ) (tupleRk rk)} → {w : ShapeTree (Option Γ) base} →
    (Nat → Fringe X w) → Prop
  | .node _ _, .node _ _, f =>
    (∀ j, (∃ x : X, ∀ n, (f n).loc j = x) ∨ Function.Injective (fun n => (f n).loc j)) ∧
    (∀ j, FringeSlotConstOrInj (fun n => (f n).sub j))

/-- At least one fringe slot in `f : Nat → Fringe X w` is injective. -/
def FringeSomeSlotInj {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v} :
    {base : RTree (Fin k → Option Γ) (tupleRk rk)} → {w : ShapeTree (Option Γ) base} →
    (Nat → Fringe X w) → Prop
  | .node _ _, .node _ _, f =>
    (∃ j, Function.Injective (fun n => (f n).loc j)) ∨
    (∃ j, FringeSomeSlotInj (fun n => (f n).sub j))

theorem fringeSlotConstOrInj_comp {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v} :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {w : ShapeTree (Option Γ) base}
      {f : Nat → Fringe X w} {h : Nat → Nat},
      StrictMonoNat h → FringeSlotConstOrInj f → FringeSlotConstOrInj (fun n => f (h n))
  | .node _ _, .node _ _, _, h, hh, hci =>
    ⟨fun j => match hci.1 j with
      | Or.inl ⟨x, hx⟩ => Or.inl ⟨x, fun n => hx (h n)⟩
      | Or.inr hinj => Or.inr (fun a b hab => hh.inj a b (hinj hab)),
     fun j => fringeSlotConstOrInj_comp hh (hci.2 j)⟩

/-- Multi-slot constant-or-injective extraction across the entire finite fringe of `(base, w)`. -/
theorem fringe_const_or_inj {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v} :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {w : ShapeTree (Option Γ) base}
      (f : Nat → Fringe X w),
      ∃ g : Nat → Nat, StrictMonoNat g ∧ FringeSlotConstOrInj (fun n => f (g n))
  | .node _ _, .node _ _, f => by
    rcases fin_const_or_inj_subseq (fun n => (f n).loc) with ⟨g1, hg1, hloc⟩
    rcases dep_subseq_refine
      (P := fun j h => FringeSlotConstOrInj (fun n => (f (g1 (h n))).sub j))
      (fun j h hh => by
        rcases fringe_const_or_inj (fun n => (f (g1 (h n))).sub j) with ⟨h', hh', hp⟩
        exact ⟨h', hh', hp⟩)
      (fun j h1 h2 hh2 hp => fringeSlotConstOrInj_comp hh2 hp) with ⟨g2, hg2, hsub⟩
    refine ⟨fun n => g1 (g2 n), hg1.comp hg2, ?_⟩
    dsimp only [FringeSlotConstOrInj]
    refine ⟨fun j => ?_, hsub⟩
    rcases hloc j with ⟨x, hx⟩ | hinj
    · left; exact ⟨x, fun n => hx (g2 n)⟩
    · right; exact fun x y hxy => hg2.inj x y (hinj hxy)

/-- If every fringe slot is constant or injective, and the overall sequence `f : Nat → Fringe X w`
    is injective, then at least one fringe slot must be injective! -/
theorem fringe_someSlotInj_of_inj {Γ : Type u} {rk : Γ → Nat} {k : Nat} {X : Type v} :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {w : ShapeTree (Option Γ) base}
      {f : Nat → Fringe X w},
      FringeSlotConstOrInj f → Function.Injective f → FringeSomeSlotInj f
  | .node _ _, .node _ _, f, hci, hinj => by
    classical
    by_cases h1 : ∃ j, Function.Injective (fun n => (f n).loc j)
    · exact Or.inl h1
    · right
      have hloc_const : ∀ j, ∃ x : X, ∀ n, (f n).loc j = x := fun j =>
        match hci.1 j with
        | Or.inl hc => hc
        | Or.inr hi => absurd ⟨j, hi⟩ h1
      have hloc_eq : (f 0).loc = (f 1).loc := by
        funext j
        rcases hloc_const j with ⟨x, hx⟩
        rw [hx 0, hx 1]
      by_cases h2 : ∃ j, FringeSomeSlotInj (fun n => (f n).sub j)
      · exact h2
      · exfalso
        have hsub_const : ∀ {b' : RTree (Fin k → Option Γ) (tupleRk rk)} {w' : ShapeTree (Option Γ) b'}
            {g : Nat → Fringe X w'},
            FringeSlotConstOrInj g → ¬ FringeSomeSlotInj g → g 0 = g 1 := by
          intro b'
          induction b' with
          | node a' ch' ih' =>
            intro w' g hci' hni
            cases w' with
            | node c' wch' =>
              apply Fringe.ext
              · funext j
                rcases hci'.1 j with ⟨x, hx⟩ | hi
                · rw [hx 0, hx 1]
                · exact absurd (Or.inl ⟨j, hi⟩) hni
              · funext j
                exact ih' j (hci'.2 j) (fun h => hni (Or.inr ⟨j, h⟩))
        have h01 : f 0 = f 1 :=
          Fringe.ext hloc_eq (funext fun j => hsub_const (hci.2 j) (fun h => h2 ⟨j, h⟩))
        exact Nat.zero_ne_one (hinj h01)

/-! ## 3. Restriction, Fringe Extraction, and Overlay Trees -/

/-- Restrict an optional tree `s` onto the domain of `base`. -/
def restrict1 {Γ : Type u} {rk : Γ → Nat} {k : Nat} :
    (base : RTree (Fin k → Option Γ) (tupleRk rk)) → Option (RTree Γ rk) →
    ShapeTree (Option Γ) base
  | .node _ ch, s =>
    .node (optRoot s) fun j => restrict1 (ch j) (optChild s j.val)

/-- Extract the fringe subtrees of `s` hanging off `base` along `restrict1 base s`. -/
def extractFringe1 {Γ : Type u} {rk : Γ → Nat} {k : Nat} :
    (base : RTree (Fin k → Option Γ) (tupleRk rk)) → (s : Option (RTree Γ rk)) →
    Fringe (RTree Γ rk) (restrict1 base s)
  | .node a ch, none =>
    .mk (fun j => absurd j.isLt (by simp [optRoot, optRk]))
        (fun j => extractFringe1 (ch j) none)
  | .node a ch, some (.node c sch) =>
    .mk (fun j : Fin (rk c - tupleRk rk a) => sch ⟨tupleRk rk a + j.val, by omega⟩)
        (fun j => extractFringe1 (ch j) (optChild (some (.node c sch)) j.val))

/-- Overlay a partial labeling `w` and fringe trees `fr` onto `base` (1 extra track). -/
def overlayTree1 {Γ : Type u} {rk : Γ → Nat} {k : Nat} :
    (base : RTree (Fin k → Option Γ) (tupleRk rk)) → (w : ShapeTree (Option Γ) base) →
    Fringe (RTree Γ rk) w → RTree (Fin (k + 1) → Option Γ) (tupleRk rk)
  | .node a ch, .node c wch, .mk loc sub =>
    .node (snoc1 a c) fun j =>
      if h : j.val < tupleRk rk a then
        overlayTree1 (ch ⟨j.val, h⟩) (wch ⟨j.val, h⟩) (sub ⟨j.val, h⟩)
      else
        padTree1 k (loc ⟨j.val - tupleRk rk a, lt_fringe_of_snoc1 j.isLt h⟩)

/-- Overlay a shared partial labeling `w` and TWO fringe assignments `(fr1, fr2)` onto `base`
    (2 extra tracks, sharing `w` inside `dom(base)`!). -/
def overlayTree2 {Γ : Type u} {rk : Γ → Nat} {k : Nat} :
    (base : RTree (Fin k → Option Γ) (tupleRk rk)) → (w : ShapeTree (Option Γ) base) →
    Fringe (RTree Γ rk) w → Fringe (RTree Γ rk) w →
    RTree (Fin (k + 2) → Option Γ) (tupleRk rk)
  | .node a ch, .node c wch, .mk loc1 sub1, .mk loc2 sub2 =>
    .node (snoc2 a c c) fun j =>
      if h : j.val < tupleRk rk a then
        overlayTree2 (ch ⟨j.val, h⟩) (wch ⟨j.val, h⟩) (sub1 ⟨j.val, h⟩) (sub2 ⟨j.val, h⟩)
      else
        padTree2 k (loc1 ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩)
                   (loc2 ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩)

/-- Helper: transport `RTree.node` equality when root labels are equal. -/
theorem rtree_node_eq_of_heq {A : Type u} {rkA : A → Nat} {a1 a2 : A}
    {ch1 : Fin (rkA a1) → RTree A rkA} {ch2 : Fin (rkA a2) → RTree A rkA}
    (ha : a1 = a2) (hch : ∀ (j : Fin (rkA a1)), ch1 j = ch2 ⟨j.val, ha ▸ j.isLt⟩) :
    RTree.node a1 ch1 = RTree.node a2 ch2 := by
  subst ha
  congr 1
  funext j
  exact hch j

/-- Exact identity: `tconv (snoc1 ts s)` equals `overlayTree1 (tconv ts) (restrict1 _ s) (extractFringe1 _ s)`. -/
theorem tconv_snoc1_eq_overlay {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    (ts : Fin k → Option (RTree Γ rk)) (s : Option (RTree Γ rk)) :
    tconv (snoc1 ts s) =
      overlayTree1 (tconv ts) (restrict1 (tconv ts) s) (extractFringe1 (tconv ts) s) := by
  have hrootEq : (fun i => optRoot (snoc1 ts s i)) =
      snoc1 (fun i => optRoot (ts i)) (optRoot s) := by
    funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
  rw [tconv_unfold]
  conv => rhs; rw [tconv_unfold]
  cases hs : s with
  | none =>
    dsimp only [restrict1, extractFringe1, overlayTree1]
    apply rtree_node_eq_of_heq (by simpa [hs, optRoot] using hrootEq)
    intro j
    have hj' : j.val < tupleRk rk (snoc1 (fun i => optRoot (ts i)) none) := by
      have h1 : (fun i => optRoot (snoc1 ts none i)) = snoc1 (fun i => optRoot (ts i)) none := by
        simpa [hs, optRoot] using hrootEq
      exact h1 ▸ j.isLt
    have hlt : j.val < tupleRk rk (fun i => optRoot (ts i)) := by
      rw [tupleRk_snoc1] at hj'; simp [optRk] at hj'; exact hj'
    dsimp only
    rw [dite_eq_left hlt]
    have hfn : (fun i => optChild (snoc1 ts none i) j.val) =
        snoc1 (fun i => optChild (ts i) j.val) none := by
      funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h, optChild]
    rw [hfn]
    exact tconv_snoc1_eq_overlay (fun i => optChild (ts i) j.val) none
  | some t =>
    cases t with
    | node c sch =>
      dsimp only [restrict1, extractFringe1, overlayTree1]
      have hrootEq' : (fun i => optRoot (snoc1 ts (some (RTree.node c sch)) i)) =
          snoc1 (fun i => optRoot (ts i)) (some c) := by
        simpa [hs, optRoot] using hrootEq
      apply rtree_node_eq_of_heq hrootEq'
      intro j
      dsimp only
      by_cases hlt : j.val < tupleRk rk (fun i => optRoot (ts i))
      · rw [dite_eq_left hlt]
        have hfn : (fun i => optChild (snoc1 ts (some (RTree.node c sch)) i) j.val) =
            snoc1 (fun i => optChild (ts i) j.val) (optChild (some (RTree.node c sch)) j.val) := by
          funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
        rw [hfn]
        exact tconv_snoc1_eq_overlay (fun i => optChild (ts i) j.val)
          (optChild (some (RTree.node c sch)) j.val)
      · rw [dite_eq_right hlt]
        have hj' : j.val < tupleRk rk (snoc1 (fun i => optRoot (ts i)) (some c)) := hrootEq' ▸ j.isLt
        have hjc : j.val < rk c := by
          rw [tupleRk_snoc1] at hj'; simp only [optRk] at hj'; omega
        have hfn : (fun i => optChild (snoc1 ts (some (RTree.node c sch)) i) j.val) =
            snoc1 (fun _ : Fin k => none)
              (some (sch ⟨tupleRk rk (fun i => optRoot (ts i)) + (j.val - tupleRk rk (fun i => optRoot (ts i))), by omega⟩)) := by
          funext i
          dsimp only [snoc1]
          by_cases h : i.val < k
          · rw [dite_eq_left h, dite_eq_left h]
            cases htsi : ts ⟨i.val, h⟩ with
            | none => rfl
            | some ti =>
              cases ti with
              | node ai chi =>
                have hle : rk ai ≤ tupleRk rk (fun l => optRoot (ts l)) := by
                  have := le_tupleRk rk (fun l => optRoot (ts l)) ⟨i.val, h⟩
                  simpa [htsi, optRoot, optRk] using this
                have hnot : ¬ (j.val < rk ai) := by omega
                simp [optChild, hnot]
          · rw [dite_eq_right h, dite_eq_right h]
            simp only [optChild, dite_eq_left hjc, Option.some.injEq]
            congr 1; apply Fin.ext; dsimp only; omega
        rw [hfn]
        rfl
termination_by maxFin (fun i => optHeight (ts i))
decreasing_by
  · exact optHeight_child_lt ts hlt
  · exact optHeight_child_lt ts hlt

/-- Helper: equal `restrict1` implies equal `optRoot`. -/
theorem optRoot_eq_of_restrict1_eq {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    (base : RTree (Fin k → Option Γ) (tupleRk rk)) (s1 s2 : Option (RTree Γ rk))
    (hw : restrict1 base s1 = restrict1 base s2) : optRoot s1 = optRoot s2 := by
  cases base with
  | node a ch =>
    exact congrArg ShapeTree.root hw

/-- Helper: equal `restrict1` on `.node a ch` implies equal `restrict1` on every child. -/
theorem restrict1_child_eq_of_eq {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    (a : Fin k → Option Γ) (ch : Fin (tupleRk rk a) → RTree (Fin k → Option Γ) (tupleRk rk))
    (s1 s2 : Option (RTree Γ rk)) (hr : optRoot s1 = optRoot s2)
    (hw : restrict1 (.node a ch) s1 = restrict1 (.node a ch) s2)
    (j : Fin (tupleRk rk a)) :
    restrict1 (ch j) (optChild s1 j.val) = restrict1 (ch j) (optChild s2 j.val) := by
  dsimp only [restrict1] at hw
  revert hw
  rw [hr]
  intro hw
  exact ShapeTree.node_inj_sub hw j

/-- Helper to unfold `overlayTree2` on `tconv ts` without dependent-transport pain. -/
theorem overlayTree2_node_eq {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    (a : Fin k → Option Γ) (ch : Fin (tupleRk rk a) → RTree (Fin k → Option Γ) (tupleRk rk))
    (c : Option Γ)
    (w1 w2 : (j : Fin (tupleRk rk a)) → ShapeTree (Option Γ) (ch j))
    (hw : ShapeTree.node c w1 = ShapeTree.node c w2)
    (hsub : ∀ j, w1 j = w2 j)
    (loc1 loc2 : Fin (optRk rk c - tupleRk rk a) → RTree Γ rk)
    (sub1 : (j : Fin (tupleRk rk a)) → Fringe (RTree Γ rk) (w1 j))
    (sub2 : (j : Fin (tupleRk rk a)) → Fringe (RTree Γ rk) (w2 j)) :
    overlayTree2 (.node a ch) (.node c w1) (.mk loc1 sub1) (hw ▸ .mk loc2 sub2) =
      .node (snoc2 a c c) fun j =>
        if h : j.val < tupleRk rk a then
          overlayTree2 (ch ⟨j.val, h⟩) (w1 ⟨j.val, h⟩) (sub1 ⟨j.val, h⟩)
            ((hsub ⟨j.val, h⟩) ▸ sub2 ⟨j.val, h⟩)
        else
          padTree2 k (loc1 ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩)
                     (loc2 ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩) := by
  have hweq : w1 = w2 := funext hsub
  subst hweq
  rfl

/-- Exact identity for 2 extra tracks sharing the SAME restriction `w = restrict1 (tconv ts) s1 = restrict1 (tconv ts) s2`. -/
theorem tconv_snoc2_eq_overlay {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    (ts : Fin k → Option (RTree Γ rk)) :
    ∀ (s1 s2 : Option (RTree Γ rk)) (hw : restrict1 (tconv ts) s1 = restrict1 (tconv ts) s2),
      tconv (snoc2 ts s1 s2) =
        overlayTree2 (tconv ts) (restrict1 (tconv ts) s1)
          (extractFringe1 (tconv ts) s1)
          (hw ▸ extractFringe1 (tconv ts) s2)
  | none, none, hw => by
    have hrf : hw = rfl := rfl
    rw [hrf]
    rw [tconv_unfold]
    conv => rhs; rw [tconv_unfold]
    dsimp only [restrict1, extractFringe1, overlayTree2]
    have hrootEq' : (fun i => optRoot (snoc2 ts none none i)) =
        snoc2 (fun i => optRoot (ts i)) none none := by
      funext i; dsimp only [snoc2]
      by_cases h1 : i.val < k
      · simp [h1]
      · by_cases h2 : i.val = k <;> simp [h1, h2, optRoot]
    apply rtree_node_eq_of_heq hrootEq'
    intro j
    have hj' : j.val < tupleRk rk (snoc2 (fun i => optRoot (ts i)) none none) := hrootEq' ▸ j.isLt
    have hlt : j.val < tupleRk rk (fun i => optRoot (ts i)) := by
      rw [tupleRk_snoc2_diag] at hj'; simp [optRk] at hj'; exact hj'
    dsimp only
    rw [dite_eq_left hlt]
    have hfn : (fun i => optChild (snoc2 ts none none i) j.val) =
        snoc2 (fun i => optChild (ts i) j.val) none none := by
      funext i; dsimp only [snoc2]
      by_cases h1 : i.val < k
      · simp [h1]
      · by_cases h2 : i.val = k <;> simp [h1, h2, optChild]
    rw [hfn]
    exact tconv_snoc2_eq_overlay (fun i => optChild (ts i) j.val) none none rfl
  | none, some (.node _ _), hw => by
    have h := optRoot_eq_of_restrict1_eq (tconv ts) none _ hw
    simp [optRoot] at h
  | some (.node _ _), none, hw => by
    have h := optRoot_eq_of_restrict1_eq (tconv ts) _ none hw
    simp [optRoot] at h
  | some (.node c1 sch1), some (.node c2 sch2), hw => by
    have hc : c1 = c2 := by
      have h := optRoot_eq_of_restrict1_eq (tconv ts) (some (.node c1 sch1)) (some (.node c2 sch2)) hw
      simpa [optRoot] using h
    subst hc
    have hsub_hw : ∀ j : Fin (tupleRk rk (fun i => optRoot (ts i))),
        restrict1 (tconv (fun i => optChild (ts i) j.val))
          (optChild (some (RTree.node c1 sch1)) j.val) =
        restrict1 (tconv (fun i => optChild (ts i) j.val))
          (optChild (some (RTree.node c1 sch2)) j.val) := by
      intro j
      have hw' := hw
      rw [tconv_unfold] at hw'
      exact restrict1_child_eq_of_eq _ _
        (some (RTree.node c1 sch1)) (some (RTree.node c1 sch2)) rfl hw' j
    have hrootEq' : (fun i => optRoot (snoc2 ts (some (RTree.node c1 sch1)) (some (RTree.node c1 sch2)) i)) =
        snoc2 (fun i => optRoot (ts i)) (some c1) (some c1) := by
      funext i; dsimp only [snoc2]
      by_cases h1 : i.val < k
      · simp [h1]
      · by_cases h2 : i.val = k <;> simp [h1, h2, optRoot]
    have hrhs :
        overlayTree2 (tconv ts) (restrict1 (tconv ts) (some (RTree.node c1 sch1)))
          (extractFringe1 (tconv ts) (some (RTree.node c1 sch1)))
          (hw ▸ extractFringe1 (tconv ts) (some (RTree.node c1 sch2))) =
        .node (snoc2 (fun i => optRoot (ts i)) (some c1) (some c1)) fun j =>
          if h : j.val < tupleRk rk (fun i => optRoot (ts i)) then
            overlayTree2 (tconv (fun i => optChild (ts i) j.val))
              (restrict1 (tconv (fun i => optChild (ts i) j.val))
                (optChild (some (RTree.node c1 sch1)) j.val))
              (extractFringe1 (tconv (fun i => optChild (ts i) j.val))
                (optChild (some (RTree.node c1 sch1)) j.val))
              ((hsub_hw ⟨j.val, h⟩) ▸ extractFringe1 (tconv (fun i => optChild (ts i) j.val))
                (optChild (some (RTree.node c1 sch2)) j.val))
          else
            padTree2 k
              (sch1 ⟨tupleRk rk (fun i => optRoot (ts i)) + (j.val - tupleRk rk (fun i => optRoot (ts i))),
                by have := lt_fringe_of_snoc2 j.isLt h; simp [optRk] at this; omega⟩)
              (sch2 ⟨tupleRk rk (fun i => optRoot (ts i)) + (j.val - tupleRk rk (fun i => optRoot (ts i))),
                by have := lt_fringe_of_snoc2 j.isLt h; simp [optRk] at this; omega⟩) := by
      revert hw
      rw [tconv_unfold ts]
      intro hw
      exact overlayTree2_node_eq
        (fun i => optRoot (ts i))
        (fun j => tconv (fun i => optChild (ts i) j.val))
        (some c1)
        (fun j => restrict1 (tconv (fun i => optChild (ts i) j.val)) (optChild (some (RTree.node c1 sch1)) j.val))
        (fun j => restrict1 (tconv (fun i => optChild (ts i) j.val)) (optChild (some (RTree.node c1 sch2)) j.val))
        hw hsub_hw
        (fun j => sch1 ⟨tupleRk rk (fun i => optRoot (ts i)) + j.val, by have := j.isLt; dsimp [optRk] at this; omega⟩)
        (fun j => sch2 ⟨tupleRk rk (fun i => optRoot (ts i)) + j.val, by have := j.isLt; dsimp [optRk] at this; omega⟩)
        (fun j => extractFringe1 (tconv (fun i => optChild (ts i) j.val)) (optChild (some (RTree.node c1 sch1)) j.val))
        (fun j => extractFringe1 (tconv (fun i => optChild (ts i) j.val)) (optChild (some (RTree.node c1 sch2)) j.val))
    rw [hrhs, tconv_unfold]
    apply rtree_node_eq_of_heq hrootEq'
    intro j
    dsimp only
    by_cases hlt : j.val < tupleRk rk (fun i => optRoot (ts i))
    · rw [dite_eq_left hlt]
      have hfn : (fun i => optChild (snoc2 ts (some (RTree.node c1 sch1)) (some (RTree.node c1 sch2)) i) j.val) =
          snoc2 (fun i => optChild (ts i) j.val)
            (optChild (some (RTree.node c1 sch1)) j.val)
            (optChild (some (RTree.node c1 sch2)) j.val) := by
        funext i; dsimp only [snoc2]
        by_cases h1 : i.val < k
        · simp [h1]
        · by_cases h2 : i.val = k <;> simp [h1, h2]
      rw [hfn]
      exact tconv_snoc2_eq_overlay (fun i => optChild (ts i) j.val)
        (optChild (some (RTree.node c1 sch1)) j.val)
        (optChild (some (RTree.node c1 sch2)) j.val)
        (hsub_hw ⟨j.val, hlt⟩)
    · rw [dite_eq_right hlt]
      have hj' : j.val < tupleRk rk (snoc2 (fun i => optRoot (ts i)) (some c1) (some c1)) := hrootEq' ▸ j.isLt
      have hjc : j.val < rk c1 := by
        rw [tupleRk_snoc2_diag] at hj'; simp only [optRk] at hj'; omega
      have hfn : (fun i => optChild (snoc2 ts (some (RTree.node c1 sch1)) (some (RTree.node c1 sch2)) i) j.val) =
          snoc2 (fun _ : Fin k => none)
            (some (sch1 ⟨tupleRk rk (fun i => optRoot (ts i)) + (j.val - tupleRk rk (fun i => optRoot (ts i))), by omega⟩))
            (some (sch2 ⟨tupleRk rk (fun i => optRoot (ts i)) + (j.val - tupleRk rk (fun i => optRoot (ts i))), by omega⟩)) := by
        funext i
        dsimp only [snoc2]
        by_cases h1 : i.val < k
        · rw [dite_eq_left h1, dite_eq_left h1]
          cases htsi : ts ⟨i.val, h1⟩ with
          | none => rfl
          | some ti =>
            cases ti with
            | node ai chi =>
              have hle : rk ai ≤ tupleRk rk (fun l => optRoot (ts l)) := by
                have := le_tupleRk rk (fun l => optRoot (ts l)) ⟨i.val, h1⟩
                simpa [htsi, optRoot, optRk] using this
              have hnot : ¬ (j.val < rk ai) := by omega
              simp [optChild, hnot]
        · rw [dite_eq_right h1, dite_eq_right h1]
          by_cases h2 : i.val = k
          · rw [ite_eq_left h2, ite_eq_left h2]
            simp only [optChild, dite_eq_left hjc, Option.some.injEq]
            congr 1; apply Fin.ext; dsimp only; omega
          · rw [ite_eq_right h2, ite_eq_right h2]
            simp only [optChild, dite_eq_left hjc, Option.some.injEq]
            congr 1; apply Fin.ext; dsimp only; omega
      rw [hfn]
      rfl
termination_by maxFin (fun i => optHeight (ts i))
decreasing_by
  · exact optHeight_child_lt ts hlt
  · exact optHeight_child_lt ts hlt

/-- Distinct fringe assignments produce distinct 1-track overlay trees! -/
theorem overlayTree1_ne_of_diff {Γ : Type u} {rk : Γ → Nat} {k : Nat} :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {w : ShapeTree (Option Γ) base}
      {fr1 fr2 : Fringe (RTree Γ rk) w},
      FringeDiff fr1 fr2 →
      overlayTree1 base w fr1 ≠ overlayTree1 base w fr2
  | .node a ch, .node c wch, .mk loc1 sub1, .mk loc2 sub2, hdiff, heq => by
    have hch : ∀ j : Fin (tupleRk rk (snoc1 a c)),
        (if h : j.val < tupleRk rk a then
          overlayTree1 (ch ⟨j.val, h⟩) (wch ⟨j.val, h⟩) (sub1 ⟨j.val, h⟩)
        else
          padTree1 k (loc1 ⟨j.val - tupleRk rk a, lt_fringe_of_snoc1 j.isLt h⟩)) =
        (if h : j.val < tupleRk rk a then
          overlayTree1 (ch ⟨j.val, h⟩) (wch ⟨j.val, h⟩) (sub2 ⟨j.val, h⟩)
        else
          padTree1 k (loc2 ⟨j.val - tupleRk rk a, lt_fringe_of_snoc1 j.isLt h⟩)) := by
      intro j; exact congrFun (RTree.node_inj_ch heq) j
    rcases hdiff with ⟨j, hne⟩ | ⟨j, hsub⟩
    · have h1 := hch ⟨tupleRk rk a + j.val, lt_tupleRk_snoc1_fringe j.isLt⟩
      have hnot : ¬ (tupleRk rk a + j.val < tupleRk rk a) := by omega
      rw [dite_eq_right hnot, dite_eq_right hnot] at h1
      have hpad := congrArg (fun t => extractTrack t ⟨k, by omega⟩) h1
      dsimp only [padTree1] at hpad
      rw [extractTrack_tconv, extractTrack_tconv] at hpad
      have hnk : ¬ (k < k) := Nat.lt_irrefl k
      simp only [snoc1, dite_eq_right hnk, Option.some.injEq] at hpad
      have hidx : (⟨tupleRk rk a + j.val - tupleRk rk a, lt_fringe_of_snoc1 (lt_tupleRk_snoc1_fringe j.isLt) hnot⟩ :
          Fin (optRk rk c - tupleRk rk a)) = j := Fin.ext (by dsimp; omega)
      rw [hidx] at hpad
      exact hne hpad
    · have h1 := hch ⟨j.val, lt_tupleRk_snoc1_left j.isLt⟩
      rw [dite_eq_left j.isLt, dite_eq_left j.isLt] at h1
      exact overlayTree1_ne_of_diff hsub h1

/-- Distinct left fringe assignments produce distinct 2-track overlay trees! -/
theorem overlayTree2_ne_of_diff_left {Γ : Type u} {rk : Γ → Nat} {k : Nat} :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {w : ShapeTree (Option Γ) base}
      {fr1 fr2 frG : Fringe (RTree Γ rk) w},
      FringeDiff fr1 fr2 →
      overlayTree2 base w fr1 frG ≠ overlayTree2 base w fr2 frG
  | .node a ch, .node c wch, .mk loc1 sub1, .mk loc2 sub2, .mk locG subG, hdiff, heq => by
    have hch : ∀ j : Fin (tupleRk rk (snoc2 a c c)),
        (if h : j.val < tupleRk rk a then
          overlayTree2 (ch ⟨j.val, h⟩) (wch ⟨j.val, h⟩) (sub1 ⟨j.val, h⟩) (subG ⟨j.val, h⟩)
        else
          padTree2 k (loc1 ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩)
                     (locG ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩)) =
        (if h : j.val < tupleRk rk a then
          overlayTree2 (ch ⟨j.val, h⟩) (wch ⟨j.val, h⟩) (sub2 ⟨j.val, h⟩) (subG ⟨j.val, h⟩)
        else
          padTree2 k (loc2 ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩)
                     (locG ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩)) := by
      intro j; exact congrFun (RTree.node_inj_ch heq) j
    rcases hdiff with ⟨j, hne⟩ | ⟨j, hsub⟩
    · have h1 := hch ⟨tupleRk rk a + j.val, lt_tupleRk_snoc2_fringe j.isLt⟩
      have hnot : ¬ (tupleRk rk a + j.val < tupleRk rk a) := by omega
      rw [dite_eq_right hnot, dite_eq_right hnot] at h1
      have hpad := congrArg (fun t => extractTrack t ⟨k, by omega⟩) h1
      dsimp only [padTree2] at hpad
      rw [extractTrack_tconv, extractTrack_tconv] at hpad
      have hnk : ¬ (k < k) := Nat.lt_irrefl k
      simp only [snoc2, dite_eq_right hnk, ite_true, Option.some.injEq] at hpad
      have hidx : (⟨tupleRk rk a + j.val - tupleRk rk a, lt_fringe_of_snoc2 (lt_tupleRk_snoc2_fringe j.isLt) hnot⟩ :
          Fin (optRk rk c - tupleRk rk a)) = j := Fin.ext (by dsimp; omega)
      rw [hidx] at hpad
      exact hne hpad
    · have h1 := hch ⟨j.val, lt_tupleRk_snoc2_left j.isLt⟩
      rw [dite_eq_left j.isLt, dite_eq_left j.isLt] at h1
      exact overlayTree2_ne_of_diff_left hsub h1

/-- Extract track `i < k` from `overlayTree1`: coincides with `extractTrack base i`! -/
theorem extractTrack_overlay1_left {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    (base : RTree (Fin k → Option Γ) (tupleRk rk)) (w : ShapeTree (Option Γ) base)
    (fr : Fringe (RTree Γ rk) w) (i : Fin k) :
    extractTrack (overlayTree1 base w fr) ⟨i.val, by omega⟩ = extractTrack base i := by
  induction base with
  | node a ch ih =>
    cases w with
    | node c wch =>
      cases fr with
      | mk loc sub =>
        have hsnoc : snoc1 a c ⟨i.val, by omega⟩ = a i := by simp [snoc1, i.isLt]
        cases hai : a i with
        | none =>
          rw [overlayTree1, extractTrack_node_none _ _ _ (hsnoc.trans hai), extractTrack_node_none _ _ _ hai]
        | some ci =>
          rw [overlayTree1, extractTrack_node_some _ _ _ ci (hsnoc.trans hai), extractTrack_node_some _ _ _ ci hai]
          congr 1; congr 1; funext j
          have hjlt : j.val < tupleRk rk a :=
            Nat.lt_of_lt_of_le j.isLt (by have := le_tupleRk rk a i; rw [hai] at this; exact this)
          dsimp only
          rw [dite_eq_left hjlt]
          exact ih ⟨j.val, hjlt⟩ (wch ⟨j.val, hjlt⟩) (sub ⟨j.val, hjlt⟩)

/-- Extract track `i < k` from `overlayTree2`: coincides with `extractTrack base i`! -/
theorem extractTrack_overlay2_left {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    (base : RTree (Fin k → Option Γ) (tupleRk rk)) (w : ShapeTree (Option Γ) base)
    (fr1 fr2 : Fringe (RTree Γ rk) w) (i : Fin k) :
    extractTrack (overlayTree2 base w fr1 fr2) ⟨i.val, by omega⟩ = extractTrack base i := by
  induction base with
  | node a ch ih =>
    cases w with
    | node c wch =>
      cases fr1 with
      | mk loc1 sub1 =>
        cases fr2 with
        | mk loc2 sub2 =>
          have hsnoc : snoc2 a c c ⟨i.val, by omega⟩ = a i := by simp [snoc2, i.isLt]
          cases hai : a i with
          | none =>
            rw [overlayTree2, extractTrack_node_none _ _ _ (hsnoc.trans hai), extractTrack_node_none _ _ _ hai]
          | some ci =>
            rw [overlayTree2, extractTrack_node_some _ _ _ ci (hsnoc.trans hai), extractTrack_node_some _ _ _ ci hai]
            congr 1; congr 1; funext j
            have hjlt : j.val < tupleRk rk a :=
              Nat.lt_of_lt_of_le j.isLt (by have := le_tupleRk rk a i; rw [hai] at this; exact this)
            dsimp only
            rw [dite_eq_left hjlt]
            exact ih ⟨j.val, hjlt⟩ (wch ⟨j.val, hjlt⟩) (sub1 ⟨j.val, hjlt⟩) (sub2 ⟨j.val, hjlt⟩)

/-- Track `k` extracted from `overlayTree2 base w fr1 fr2` depends ONLY on `fr1`
    and equals track `k` of `overlayTree1 base w fr1`! -/
theorem extractTrack_overlay2_mid {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    (base : RTree (Fin k → Option Γ) (tupleRk rk)) (w : ShapeTree (Option Γ) base)
    (fr1 fr2 : Fringe (RTree Γ rk) w) :
    extractTrack (overlayTree2 base w fr1 fr2) ⟨k, by omega⟩ =
      extractTrack (overlayTree1 base w fr1) ⟨k, by omega⟩ := by
  induction base with
  | node a ch ih =>
    cases w with
    | node c wch =>
      cases fr1 with
      | mk loc1 sub1 =>
        cases fr2 with
        | mk loc2 sub2 =>
          have hnk : ¬ (k < k) := Nat.lt_irrefl k
          cases c with
          | none =>
            have h1 : snoc2 a none none ⟨k, by omega⟩ = none := by simp [snoc2, hnk]
            have h2 : snoc1 a none ⟨k, by omega⟩ = none := by simp [snoc1, hnk]
            rw [overlayTree2, overlayTree1, extractTrack_node_none _ _ _ h1, extractTrack_node_none _ _ _ h2]
          | some ci =>
            have h1 : snoc2 a (some ci) (some ci) ⟨k, by omega⟩ = some ci := by simp [snoc2, hnk]
            have h2 : snoc1 a (some ci) ⟨k, by omega⟩ = some ci := by simp [snoc1, hnk]
            rw [overlayTree2, overlayTree1, extractTrack_node_some _ _ _ ci h1, extractTrack_node_some _ _ _ ci h2]
            congr 1; congr 1; funext j
            dsimp only
            by_cases hjlt : j.val < tupleRk rk a
            · rw [dite_eq_left hjlt, dite_eq_left hjlt]
              exact ih ⟨j.val, hjlt⟩ (wch ⟨j.val, hjlt⟩) (sub1 ⟨j.val, hjlt⟩) (sub2 ⟨j.val, hjlt⟩)
            · rw [dite_eq_right hjlt, dite_eq_right hjlt]
              dsimp only [padTree2, padTree1]
              rw [extractTrack_tconv, extractTrack_tconv]
              simp [snoc2, snoc1, hnk]

/-- Track `k + 1` extracted from `overlayTree2 base w fr1 fr2` depends ONLY on `fr2`
    and equals track `k` of `overlayTree1 base w fr2`! -/
theorem extractTrack_overlay2_right {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    (base : RTree (Fin k → Option Γ) (tupleRk rk)) (w : ShapeTree (Option Γ) base)
    (fr1 fr2 : Fringe (RTree Γ rk) w) :
    extractTrack (overlayTree2 base w fr1 fr2) ⟨k + 1, by omega⟩ =
      extractTrack (overlayTree1 base w fr2) ⟨k, by omega⟩ := by
  induction base with
  | node a ch ih =>
    cases w with
    | node c wch =>
      cases fr1 with
      | mk loc1 sub1 =>
        cases fr2 with
        | mk loc2 sub2 =>
          have h1 : ¬ (k + 1 < k) := by omega
          have hnk : ¬ (k < k) := Nat.lt_irrefl k
          cases c with
          | none =>
            have hs2 : snoc2 a none none ⟨k + 1, by omega⟩ = none := by simp [snoc2, h1]
            have hs1 : snoc1 a none ⟨k, by omega⟩ = none := by simp [snoc1, hnk]
            rw [overlayTree2, overlayTree1, extractTrack_node_none _ _ _ hs2, extractTrack_node_none _ _ _ hs1]
          | some ci =>
            have hs2 : snoc2 a (some ci) (some ci) ⟨k + 1, by omega⟩ = some ci := by simp [snoc2, h1]
            have hs1 : snoc1 a (some ci) ⟨k, by omega⟩ = some ci := by simp [snoc1, hnk]
            rw [overlayTree2, overlayTree1, extractTrack_node_some _ _ _ ci hs2, extractTrack_node_some _ _ _ ci hs1]
            congr 1; congr 1; funext j
            dsimp only
            by_cases hjlt : j.val < tupleRk rk a
            · rw [dite_eq_left hjlt, dite_eq_left hjlt]
              exact ih ⟨j.val, hjlt⟩ (wch ⟨j.val, hjlt⟩) (sub1 ⟨j.val, hjlt⟩) (sub2 ⟨j.val, hjlt⟩)
            · rw [dite_eq_right hjlt, dite_eq_right hjlt]
              dsimp only [padTree2, padTree1]
              rw [extractTrack_tconv, extractTrack_tconv]
              simp [snoc2, snoc1, h1, hnk]

/-! ## 4. Synchronous Bottom-Up NFTAs -/

/-- Bottom-up reachability `q ∈ Δ*(t)` for a transition relation `step`. -/
def nftaRunAt {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {m : Nat}
    (step : (a : Fin m → Option Γ) → (Fin (tupleRk rk a) → Q) → Q → Prop) :
    RTree (Fin m → Option Γ) (tupleRk rk) → Q → Prop
  | .node a ch, q => ∃ qs : Fin (tupleRk rk a) → Q, (∀ j, nftaRunAt step (ch j) (qs j)) ∧ step a qs q

/-- Every node of a tree carries a `ValidLetter`. -/
def TreeAllValid {Γ : Type u} {rk : Γ → Nat} {m : Nat} :
    RTree (Fin m → Option Γ) (tupleRk rk) → Prop
  | .node a ch => ValidLetter a ∧ ∀ j, TreeAllValid (ch j)

/-- Every node of `tconv ts0` carries a `ValidLetter` whenever at least one track is `some`. -/
theorem tconv_allValid {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    (ts0 : Fin k → Option (RTree Γ rk)) (hsome : ∃ i, ts0 i ≠ none) :
    TreeAllValid (tconv ts0) := by
  rw [tconv_unfold]
  refine ⟨?_, fun j => ?_⟩
  · rcases hsome with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    cases htsi : ts0 i with
    | none => exact absurd htsi hi
    | some t => cases t with | node a _ => simp [optRoot, htsi]
  · refine tconv_allValid (fun i => optChild (ts0 i) j.val) ?_
    rcases exists_of_lt_maxFin j.isLt with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    cases htsi : ts0 i with
    | none => simp [htsi, optRoot, optRk] at hi
    | some t =>
      cases t with
      | node a ch =>
        simp only [htsi, optRoot, optRk] at hi
        dsimp only [optChild]
        rw [dite_eq_left hi]
        exact Option.some_ne_none _
termination_by maxFin (fun i => optHeight (ts0 i))
decreasing_by exact optHeight_child_lt ts0 j.isLt

/-- A synchronous `m`-tape bottom-up NFTA over ranked alphabet `(Γ, rk)` with state type `Q`. -/
structure SyncNFTA (Γ : Type u) (rk : Γ → Nat) (Q : Type v) (m : Nat) where
  step : (a : Fin m → Option Γ) → (Fin (tupleRk rk a) → Q) → Q → Prop
  acc : Q → Prop
  step_valid : ∀ a qs q, step a qs q → ValidLetter a
  sync : ∀ t, (∃ q, acc q ∧ nftaRunAt step t q) →
    ∃ ts : Fin m → RTree Γ rk, t = tconvFull ts

/-- Bottom-up reachability `q ∈ Δ*_M(t)`. -/
abbrev SyncNFTA.RunAt {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {m : Nat}
    (M : SyncNFTA Γ rk Q m) := nftaRunAt M.step

/-- Acceptance of a tree `t` by `M`. -/
def SyncNFTA.Accepts {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {m : Nat}
    (M : SyncNFTA Γ rk Q m) (t : RTree (Fin m → Option Γ) (tupleRk rk)) : Prop :=
  ∃ q, M.acc q ∧ M.RunAt t q

/-! ## 5. Overlay Run Decomposition -/

/-- Run of `M` inside `dom(base)` on 1-track overlay `(base, w)` with fixed fringe states `frQ`. -/
def OverlayRun1 {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 1)) :
    (base : RTree (Fin k → Option Γ) (tupleRk rk)) → (w : ShapeTree (Option Γ) base) →
    Fringe Q w → Q → Prop
  | .node a ch, .node c wch, .mk locQ subQ, q =>
    ∃ qs : Fin (tupleRk rk a) → Q,
      (∀ j, OverlayRun1 M (ch j) (wch j) (subQ j) (qs j)) ∧
      M.step (snoc1 a c) (fun j =>
        if h : j.val < tupleRk rk a then qs ⟨j.val, h⟩
        else locQ ⟨j.val - tupleRk rk a, lt_fringe_of_snoc1 j.isLt h⟩) q

/-- Run of `M` inside `dom(base)` on 2-track diagonal overlay `(base, w)` with fixed fringe states `frQ`. -/
def OverlayRun2 {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 2)) :
    (base : RTree (Fin k → Option Γ) (tupleRk rk)) → (w : ShapeTree (Option Γ) base) →
    Fringe Q w → Q → Prop
  | .node a ch, .node c wch, .mk locQ subQ, q =>
    ∃ qs : Fin (tupleRk rk a) → Q,
      (∀ j, OverlayRun2 M (ch j) (wch j) (subQ j) (qs j)) ∧
      M.step (snoc2 a c c) (fun j =>
        if h : j.val < tupleRk rk a then qs ⟨j.val, h⟩
        else locQ ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩) q

/-- Fundamental decomposition for 1 extra track: `M.RunAt (overlayTree1 base w frH) q` iff
    there exist fringe states `frQ` reaching `q` via `OverlayRun1` and witnessed by `frH`! -/
theorem runAt_overlayTree1_iff {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 1)) :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {w : ShapeTree (Option Γ) base}
      {frH : Fringe (RTree Γ rk) w} {q : Q},
      M.RunAt (overlayTree1 base w frH) q ↔
        ∃ frQ : Fringe Q w,
          FringeRel (fun h qv => M.RunAt (padTree1 k h) qv) frH frQ ∧
          OverlayRun1 M base w frQ q
  | .node a ch, .node c wch, .mk locH subH, q => by
    constructor
    · rintro ⟨qs, hch, hstep⟩
      classical
      have hexSub : ∀ j : Fin (tupleRk rk a),
          ∃ frQj : Fringe Q (wch j),
            FringeRel (fun h qv => M.RunAt (padTree1 k h) qv) (subH j) frQj ∧
            OverlayRun1 M (ch j) (wch j) frQj (qs ⟨j.val, lt_tupleRk_snoc1_left j.isLt⟩) := by
        intro j
        have h1 := hch ⟨j.val, lt_tupleRk_snoc1_left j.isLt⟩
        dsimp only [overlayTree1] at h1
        rw [dite_eq_left j.isLt] at h1
        exact (runAt_overlayTree1_iff M).mp h1
      let locQ : Fin (optRk rk c - tupleRk rk a) → Q := fun j =>
        qs ⟨tupleRk rk a + j.val, lt_tupleRk_snoc1_fringe j.isLt⟩
      let subQ : (j : Fin (tupleRk rk a)) → Fringe Q (wch j) := fun j => Classical.choose (hexSub j)
      refine ⟨.mk locQ subQ, ⟨?_, fun j => (Classical.choose_spec (hexSub j)).1⟩, ?_⟩
      · intro j
        have h1 := hch ⟨tupleRk rk a + j.val, lt_tupleRk_snoc1_fringe j.isLt⟩
        dsimp only [overlayTree1] at h1
        have hnot : ¬ (tupleRk rk a + j.val < tupleRk rk a) := by omega
        rw [dite_eq_right hnot] at h1
        have hidx : (⟨tupleRk rk a + j.val - tupleRk rk a,
            lt_fringe_of_snoc1 (lt_tupleRk_snoc1_fringe j.isLt) hnot⟩ :
            Fin (optRk rk c - tupleRk rk a)) = j := Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        exact h1
      · refine ⟨fun j => qs ⟨j.val, lt_tupleRk_snoc1_left j.isLt⟩,
          fun j => (Classical.choose_spec (hexSub j)).2, ?_⟩
        have heq : (fun j : Fin (tupleRk rk (snoc1 a c)) =>
            if h : j.val < tupleRk rk a then qs ⟨j.val, lt_tupleRk_snoc1_left h⟩
            else locQ ⟨j.val - tupleRk rk a, lt_fringe_of_snoc1 j.isLt h⟩) = qs := by
          funext j
          by_cases h : j.val < tupleRk rk a
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]
            dsimp only [locQ]
            congr 1; apply Fin.ext; dsimp only; omega
        rw [heq]
        exact hstep
    · rintro ⟨frQ, hrel, hov⟩
      cases frQ with
      | mk locQ subQ =>
        rcases hrel with ⟨hloc, hsub⟩
        rcases hov with ⟨qs, hrunSub, hstep⟩
        refine ⟨fun j =>
          if h : j.val < tupleRk rk a then qs ⟨j.val, h⟩
          else locQ ⟨j.val - tupleRk rk a, lt_fringe_of_snoc1 j.isLt h⟩,
          fun j => ?_, hstep⟩
        dsimp only [overlayTree1]
        by_cases h : j.val < tupleRk rk a
        · rw [dite_eq_left h, dite_eq_left h]
          exact (runAt_overlayTree1_iff M).mpr ⟨subQ ⟨j.val, h⟩, hsub ⟨j.val, h⟩, hrunSub ⟨j.val, h⟩⟩
        · rw [dite_eq_right h, dite_eq_right h]
          exact hloc ⟨j.val - tupleRk rk a, lt_fringe_of_snoc1 j.isLt h⟩

/-- Fundamental decomposition for 2 extra tracks sharing `w`. -/
theorem runAt_overlayTree2_iff {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 2)) :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {w : ShapeTree (Option Γ) base}
      {fr1 fr2 : Fringe (RTree Γ rk) w} {q : Q},
      M.RunAt (overlayTree2 base w fr1 fr2) q ↔
        ∃ frQ : Fringe Q w,
          FringeRel3 (fun h1 h2 qv => M.RunAt (padTree2 k h1 h2) qv) fr1 fr2 frQ ∧
          OverlayRun2 M base w frQ q
  | .node a ch, .node c wch, .mk loc1 sub1, .mk loc2 sub2, q => by
    constructor
    · rintro ⟨qs, hch, hstep⟩
      classical
      have hexSub : ∀ j : Fin (tupleRk rk a),
          ∃ frQj : Fringe Q (wch j),
            FringeRel3 (fun h1 h2 qv => M.RunAt (padTree2 k h1 h2) qv) (sub1 j) (sub2 j) frQj ∧
            OverlayRun2 M (ch j) (wch j) frQj (qs ⟨j.val, lt_tupleRk_snoc2_left j.isLt⟩) := by
        intro j
        have h1 := hch ⟨j.val, lt_tupleRk_snoc2_left j.isLt⟩
        dsimp only [overlayTree2] at h1
        rw [dite_eq_left j.isLt] at h1
        exact (runAt_overlayTree2_iff M).mp h1
      let locQ : Fin (optRk rk c - tupleRk rk a) → Q := fun j =>
        qs ⟨tupleRk rk a + j.val, lt_tupleRk_snoc2_fringe j.isLt⟩
      let subQ : (j : Fin (tupleRk rk a)) → Fringe Q (wch j) := fun j => Classical.choose (hexSub j)
      refine ⟨.mk locQ subQ, ⟨?_, fun j => (Classical.choose_spec (hexSub j)).1⟩, ?_⟩
      · intro j
        have h1 := hch ⟨tupleRk rk a + j.val, lt_tupleRk_snoc2_fringe j.isLt⟩
        dsimp only [overlayTree2] at h1
        have hnot : ¬ (tupleRk rk a + j.val < tupleRk rk a) := by omega
        rw [dite_eq_right hnot] at h1
        have hidx : (⟨tupleRk rk a + j.val - tupleRk rk a,
            lt_fringe_of_snoc2 (lt_tupleRk_snoc2_fringe j.isLt) hnot⟩ :
            Fin (optRk rk c - tupleRk rk a)) = j := Fin.ext (by dsimp; omega)
        rw [hidx] at h1
        exact h1
      · refine ⟨fun j => qs ⟨j.val, lt_tupleRk_snoc2_left j.isLt⟩,
          fun j => (Classical.choose_spec (hexSub j)).2, ?_⟩
        have heq : (fun j : Fin (tupleRk rk (snoc2 a c c)) =>
            if h : j.val < tupleRk rk a then qs ⟨j.val, lt_tupleRk_snoc2_left h⟩
            else locQ ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩) = qs := by
          funext j
          by_cases h : j.val < tupleRk rk a
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]
            dsimp only [locQ]
            congr 1; apply Fin.ext; dsimp only; omega
        rw [heq]
        exact hstep
    · rintro ⟨frQ, hrel, hov⟩
      cases frQ with
      | mk locQ subQ =>
        rcases hrel with ⟨hloc, hsub⟩
        rcases hov with ⟨qs, hrunSub, hstep⟩
        refine ⟨fun j =>
          if h : j.val < tupleRk rk a then qs ⟨j.val, h⟩
          else locQ ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩,
          fun j => ?_, hstep⟩
        dsimp only [overlayTree2]
        by_cases h : j.val < tupleRk rk a
        · rw [dite_eq_left h, dite_eq_left h]
          exact (runAt_overlayTree2_iff M).mpr ⟨subQ ⟨j.val, h⟩, hsub ⟨j.val, h⟩, hrunSub ⟨j.val, h⟩⟩
        · rw [dite_eq_right h, dite_eq_right h]
          exact hloc ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩

/-! ## 6. Lemma II.6: Tree `∃` (`|Q|` States) and `∃∞` (`2|Q|` States) Elimination -/

/-- Fringe state set `E_∃`: states reachable on some padded tree `⊗(ε^k, h)`. -/
def E_exists {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 1)) (q : Q) : Prop :=
  ∃ h : RTree Γ rk, M.RunAt (padTree1 k h) q

/-- Fringe state set `E_∞`: states reachable on infinitely many distinct padded trees `⊗(ε^k, h)`. -/
def E_inf {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 1)) (q : Q) : Prop :=
  ExistsInf (RTree Γ rk) (fun h => M.RunAt (padTree1 k h) q)

/-- Lemma II.6 (`k = 0`, closed sentence): `∃ s : R(s)` iff `∃ q ∈ F ∩ E_∃`. -/
theorem tree_exists_closed_iff {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    (M : SyncNFTA Γ rk Q 1) :
    (∃ s : RTree Γ rk, M.Accepts (padTree1 0 s)) ↔ ∃ q, M.acc q ∧ E_exists M q := by
  constructor
  · rintro ⟨s, q, hacc, hrun⟩; exact ⟨q, hacc, s, hrun⟩
  · rintro ⟨q, hacc, s, hrun⟩; exact ⟨s, q, hacc, hrun⟩

/-- Lemma II.6 (`k = 0`, closed sentence): `∃∞ s : R(s)` iff `∃ q ∈ F ∩ E_∞`. -/
theorem tree_inf_closed_iff {Γ : Type u} {rk : Γ → Nat} {Q : Type v} [FinType Q]
    (M : SyncNFTA Γ rk Q 1) :
    ExistsInf (RTree Γ rk) (fun s => M.Accepts (padTree1 0 s)) ↔ ∃ q, M.acc q ∧ E_inf M q := by
  constructor
  · rintro ⟨s, hinj, hacc⟩
    classical
    let qOf : Nat → Q := fun n => Classical.choose (hacc n)
    rcases pigeonhole_subseq qOf with ⟨qStar, sub, hsub_mono, hsub_q⟩
    have h0 := Classical.choose_spec (hacc (sub 0))
    have hq0 : qOf (sub 0) = qStar := hsub_q 0
    refine ⟨qStar, by simpa [qOf, hq0] using h0.1,
      fun n => s (sub n), fun i j hij => hsub_mono.inj i j (hinj hij), fun n => ?_⟩
    have hn := (Classical.choose_spec (hacc (sub n))).2
    have hqn : qOf (sub n) = qStar := hsub_q n
    simpa [qOf, hqn] using hn
  · rintro ⟨q, hacc, s, hinj, hrun⟩
    exact ⟨s, hinj, fun n => ⟨q, hacc, hrun n⟩⟩

/-- Transitions of `M'_∃` on state type `Q` (Lemma II.6(1)). -/
def treeExistsStep {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 1)) (a : Fin k → Option Γ) (qs : Fin (tupleRk rk a) → Q) (q : Q) : Prop :=
  ValidLetter a ∧
  ∃ (c : Option Γ) (fr : Fin (optRk rk c - tupleRk rk a) → Q),
    (∀ j, E_exists M (fr j)) ∧
    M.step (snoc1 a c) (fun j =>
      if h : j.val < tupleRk rk a then qs ⟨j.val, h⟩
      else fr ⟨j.val - tupleRk rk a, lt_fringe_of_snoc1 j.isLt h⟩) q

/-- Transitions of `M'_∞` on state type `Q × Bool` (exact `2|Q|` states, Lemma II.6(2)). -/
def treeInfStep {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 1)) (a : Fin k → Option Γ)
    (qs : Fin (tupleRk rk a) → Q × Bool) (qb : Q × Bool) : Prop :=
  ValidLetter a ∧
  ∃ (c : Option Γ) (fr : Fin (optRk rk c - tupleRk rk a) → Q),
    (∀ j, E_exists M (fr j)) ∧
    (qb.2 = true ↔ (∃ j, (qs j).2 = true) ∨ (∃ j, E_inf M (fr j))) ∧
    M.step (snoc1 a c) (fun j =>
      if h : j.val < tupleRk rk a then (qs ⟨j.val, h⟩).1
      else fr ⟨j.val - tupleRk rk a, lt_fringe_of_snoc1 j.isLt h⟩) qb.1

/-- Helper: given `FringeAll (E_exists M) frQ`, pick one concrete witness tree per fringe slot. -/
theorem fringe_witness_exists {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 1)) :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {w : ShapeTree (Option Γ) base}
      {frQ : Fringe Q w},
      FringeAll (E_exists M) frQ →
      ∃ frH : Fringe (RTree Γ rk) w,
        FringeRel (fun h qv => M.RunAt (padTree1 k h) qv) frH frQ
  | _, _, .mk _ _, hall => by
    rcases hall with ⟨hloc, hsub⟩
    classical
    let locH := fun j => Classical.choose (hloc j)
    have hexSub := fun j => fringe_witness_exists M (hsub j)
    let subH := fun j => Classical.choose (hexSub j)
    exact ⟨.mk locH subH,
      ⟨fun j => Classical.choose_spec (hloc j),
       fun j => Classical.choose_spec (hexSub j)⟩⟩

/-- Helper: given `FringeAll (E_exists M) frQ` and `FringeAny (E_inf M) frQ`,
    produce an infinite family `frH : Nat → Fringe (RTree Γ rk) w` with pairwise `FringeDiff`. -/
theorem fringe_witness_inf {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 1)) :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {w : ShapeTree (Option Γ) base}
      {frQ : Fringe Q w},
      FringeAll (E_exists M) frQ → FringeAny (E_inf M) frQ →
      ∃ frH : Nat → Fringe (RTree Γ rk) w,
        (∀ n, FringeRel (fun h qv => M.RunAt (padTree1 k h) qv) (frH n) frQ) ∧
        (∀ i j, i ≠ j → FringeDiff (frH i) (frH j))
  | _, _, .mk locQ subQ, hall, hany => by
    rcases hall with ⟨hloc, hsub⟩
    classical
    rcases fringe_witness_exists M (frQ := .mk locQ subQ) ⟨hloc, hsub⟩ with ⟨fr0, hfr0⟩
    cases fr0 with
    | mk loc0 sub0 =>
      rcases hfr0 with ⟨hloc0, hsub0⟩
      rcases hany with ⟨j0, hj0⟩ | ⟨j0, hj0⟩
      · rcases hj0 with ⟨hs, hinj, hrun⟩
        refine ⟨fun n => .mk (fun j => if j = j0 then hs n else loc0 j) sub0,
          fun n => ⟨fun j => ?_, hsub0⟩,
          fun i j hij => Or.inl ⟨j0, by simp; exact fun heq => hij (hinj heq)⟩⟩
        by_cases hj : j = j0
        · subst hj; simpa using hrun n
        · simpa [hj] using hloc0 j
      · rcases fringe_witness_inf M (hsub j0) hj0 with ⟨subInf, hsubRel, hsubDiff⟩
        refine ⟨fun n => .mk loc0 (fun j => if h : j = j0 then h ▸ subInf n else sub0 j),
          fun n => ⟨hloc0, fun j => ?_⟩,
          fun i j hij => Or.inr ⟨j0, by
            dsimp only
            have h1 : (if h : j0 = j0 then h ▸ subInf i else sub0 j0) = subInf i := by simp
            have h2 : (if h : j0 = j0 then h ▸ subInf j else sub0 j0) = subInf j := by simp
            rw [h1, h2]
            exact hsubDiff i j hij⟩⟩
        by_cases hj : j = j0
        · subst hj; simpa using hsubRel n
        · simp [hj, hsub0 j]

/-- Exact characterization of runs of `treeExistsStep` via `OverlayRun1`. -/
theorem treeExistsStep_run_iff {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 1)) :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {q : Q},
      nftaRunAt (treeExistsStep M) base q ↔
        (∃ (w : ShapeTree (Option Γ) base) (frQ : Fringe Q w),
          FringeAll (E_exists M) frQ ∧ OverlayRun1 M base w frQ q) ∧
        TreeAllValid base
  | .node a ch, q => by
    constructor
    · rintro ⟨qs, hch, hva, c, locQ, hlocE, hstep⟩
      classical
      have hex := fun j => ((treeExistsStep_run_iff M).mp (hch j)).1
      let wch := fun j => Classical.choose (hex j)
      let frSub := fun j => Classical.choose (Classical.choose_spec (hex j))
      have hspec := fun j => Classical.choose_spec (Classical.choose_spec (hex j))
      exact ⟨⟨.node c wch, .mk locQ frSub, ⟨hlocE, fun j => (hspec j).1⟩,
        ⟨qs, fun j => (hspec j).2, hstep⟩⟩,
        ⟨hva, fun j => ((treeExistsStep_run_iff M).mp (hch j)).2⟩⟩
    · rintro ⟨⟨w, frQ, hallE, hrunOv⟩, ⟨hva, hvch⟩⟩
      cases w with
      | node c wch =>
        cases frQ with
        | mk locQ frSub =>
          rcases hallE with ⟨hlocE, hsubE⟩
          rcases hrunOv with ⟨qs, hrunSub, hstep⟩
          refine ⟨qs, fun j => (treeExistsStep_run_iff M).mpr ⟨⟨wch j, frSub j, hsubE j, hrunSub j⟩, hvch j⟩,
            hva, c, locQ, hlocE, hstep⟩

/-- Exact characterization of runs of `treeInfStep` via `OverlayRun1` and `FringeAny E_inf`. -/
theorem treeInfStep_run_iff {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 1)) :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {qb : Q × Bool},
      nftaRunAt (treeInfStep M) base qb ↔
        (∃ (w : ShapeTree (Option Γ) base) (frQ : Fringe Q w),
          FringeAll (E_exists M) frQ ∧
          (qb.2 = true ↔ FringeAny (E_inf M) frQ) ∧
          OverlayRun1 M base w frQ qb.1) ∧
        TreeAllValid base
  | .node a ch, (q, b) => by
    constructor
    · rintro ⟨qs, hch, hva, c, locQ, hlocE, hbit, hstep⟩
      classical
      have hex := fun j => ((treeInfStep_run_iff M).mp (hch j)).1
      let wch := fun j => Classical.choose (hex j)
      let frSub := fun j => Classical.choose (Classical.choose_spec (hex j))
      have hspec := fun j => Classical.choose_spec (Classical.choose_spec (hex j))
      refine ⟨⟨.node c wch, .mk locQ frSub, ⟨hlocE, fun j => (hspec j).1⟩, ?_,
        ⟨fun j => (qs j).1, fun j => (hspec j).2.2, hstep⟩⟩,
        ⟨hva, fun j => ((treeInfStep_run_iff M).mp (hch j)).2⟩⟩
      rw [hbit]
      dsimp only [FringeAny]
      constructor
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · exact Or.inr ⟨j, (hspec j).2.1.mp hj⟩
        · exact Or.inl ⟨j, hj⟩
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · exact Or.inr ⟨j, hj⟩
        · exact Or.inl ⟨j, (hspec j).2.1.mpr hj⟩
    · rintro ⟨⟨w, frQ, hallE, hbit, hrunOv⟩, ⟨hva, hvch⟩⟩
      cases w with
      | node c wch =>
        cases frQ with
        | mk locQ frSub =>
          rcases hallE with ⟨hlocE, hsubE⟩
          rcases hrunOv with ⟨qs1, hrunSub, hstep⟩
          classical
          let bSub : Fin (tupleRk rk a) → Bool := fun j =>
            if FringeAny (E_inf M) (frSub j) then true else false
          refine ⟨fun j => (qs1 j, bSub j), fun j => ?_, hva, c, locQ, hlocE, ?_, hstep⟩
          · refine (treeInfStep_run_iff M).mpr ⟨⟨wch j, frSub j, hsubE j, ?_, hrunSub j⟩, hvch j⟩
            dsimp only [bSub]
            by_cases h : FringeAny (E_inf M) (frSub j) <;> simp [h]
          · rw [hbit]
            dsimp only [FringeAny, bSub]
            constructor
            · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
              · exact Or.inr ⟨j, hj⟩
              · exact Or.inl ⟨j, by simp [hj]⟩
            · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
              · right; refine ⟨j, ?_⟩
                by_cases h : FringeAny (E_inf M) (frSub j)
                · exact h
                · simp [h] at hj
              · exact Or.inl ⟨j, hj⟩

/-- Helper: every valid-letter tree `base` whose 1-track overlay equals `tconvFull ts'`
    equals `tconvFull (fun i => ts' i)`. -/
theorem base_eq_tconvFull_of_overlay1 {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    (base : RTree (Fin k → Option Γ) (tupleRk rk))
    (w : ShapeTree (Option Γ) base) (fr : Fringe (RTree Γ rk) w)
    (ts' : Fin (k + 1) → RTree Γ rk)
    (heq : overlayTree1 base w fr = tconvFull ts') :
    base = tconvFull (fun i : Fin k => ts' ⟨i.val, by omega⟩) := by
  suffices h : ∀ (b : RTree (Fin k → Option Γ) (tupleRk rk))
      (wb : ShapeTree (Option Γ) b) (fb : Fringe (RTree Γ rk) wb)
      (ts : Fin (k + 1) → Option (RTree Γ rk)),
      overlayTree1 b wb fb = tconv ts →
      b = tconv (fun i : Fin k => ts ⟨i.val, by omega⟩) from
    h base w fr (fun i => some (ts' i)) heq
  intro b
  induction b with
  | node a ch ih =>
    intro wb fb ts heq'
    cases wb with
    | node c wch =>
      cases fb with
      | mk loc sub =>
        have hroot : snoc1 a c = fun i => optRoot (ts i) := by
          rw [tconv_unfold] at heq'
          exact congrArg RTree.label heq'
        have hrootLeft : a = fun i : Fin k => optRoot (ts ⟨i.val, by omega⟩) := by
          funext i
          have hi := congrFun hroot ⟨i.val, by omega⟩
          simpa [snoc1, i.isLt] using hi
        rw [tconv_unfold]
        apply rtree_node_eq_of_heq hrootLeft
        intro j
        have hchEq : overlayTree1 (ch j) (wch j) (sub j) =
            tconv (fun i => optChild (ts i) j.val) := by
          rw [tconv_unfold] at heq'
          have hch1 := RTree.node_heq_ch heq' ⟨j.val, lt_tupleRk_snoc1_left j.isLt⟩
            (hroot ▸ lt_tupleRk_snoc1_left j.isLt)
          dsimp only at hch1
          rw [dite_eq_left j.isLt] at hch1
          exact hch1
        exact ih j (wch j) (sub j) (fun i => optChild (ts i) j.val) hchEq

/-- **Lemma II.6(1) (Construction + Synchronicity)**: The `|Q|`-state NFTA `M'_∃` on `Q`. -/
def treeExistsNFTA {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 1)) : SyncNFTA Γ rk Q k where
  step := treeExistsStep M
  acc := M.acc
  step_valid := fun _ _ _ h => h.1
  sync := by
    rintro base ⟨q, hacc, hrun⟩
    rcases (treeExistsStep_run_iff M).mp hrun with ⟨⟨w, frQ, hallE, hrunOv⟩, _⟩
    rcases fringe_witness_exists M hallE with ⟨frH, hfrRel⟩
    have hrunM : M.RunAt (overlayTree1 base w frH) q :=
      (runAt_overlayTree1_iff M).mpr ⟨frQ, hfrRel, hrunOv⟩
    rcases M.sync (overlayTree1 base w frH) ⟨q, hacc, hrunM⟩ with ⟨ts', hts'⟩
    exact ⟨fun i => ts' ⟨i.val, by omega⟩, base_eq_tconvFull_of_overlay1 base w frH ts' hts'⟩

/-- **Lemma II.6(1) (Soundness & Completeness)**:
    For `k ≥ 1`, `treeExistsNFTA M` (state set `Q`) recognizes `∃ s : R(ts, s)`. -/
theorem treeExistsNFTA_iff {Γ : Type u} {rk : Γ → Nat} {Q : Type v}
    {k : Nat} (hk : 0 < k) (M : SyncNFTA Γ rk Q (k + 1)) (ts : Fin k → RTree Γ rk) :
    (treeExistsNFTA M).Accepts (tconvFull ts) ↔
      ∃ s : RTree Γ rk, M.Accepts (tconvFull (snoc1 ts s)) := by
  constructor
  · rintro ⟨q, hacc, hrun⟩
    rcases (treeExistsStep_run_iff M).mp hrun with ⟨⟨w, frQ, hallE, hrunOv⟩, _⟩
    rcases fringe_witness_exists M hallE with ⟨frH, hfrRel⟩
    have haccM : M.Accepts (overlayTree1 (tconvFull ts) w frH) :=
      ⟨q, hacc, (runAt_overlayTree1_iff M).mpr ⟨frQ, hfrRel, hrunOv⟩⟩
    rcases M.sync _ haccM with ⟨ts', hts'⟩
    refine ⟨ts' ⟨k, by omega⟩, ?_⟩
    have htsEq : ts' = snoc1 ts (ts' ⟨k, by omega⟩) := by
      funext i
      dsimp only [snoc1]
      by_cases h : i.val < k
      · rw [dite_eq_left h]
        have htr := congrArg (fun t => extractTrack t i) hts'
        have hleft := extractTrack_overlay1_left (tconvFull ts) w frH ⟨i.val, h⟩
        have hfin : (⟨i.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
        rw [hfin] at hleft
        rw [hleft, tconvFull, extractTrack_tconv, tconvFull, extractTrack_tconv] at htr
        exact (Option.some.inj htr).symm
      · rw [dite_eq_right h]
        have heq : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [heq]
    rw [← htsEq, ← hts']
    exact haccM
  · rintro ⟨s, q, hacc, hrun⟩
    have hov : tconvFull (snoc1 ts s) =
        overlayTree1 (tconvFull ts) (restrict1 (tconvFull ts) (some s))
          (extractFringe1 (tconvFull ts) (some s)) := by
      have h1 := tconv_snoc1_eq_overlay (fun i => some (ts i)) (some s)
      have hsn : snoc1 (fun i => some (ts i)) (some s) = fun i => some (snoc1 ts s i) := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
      rw [hsn] at h1
      exact h1
    rw [hov] at hrun
    rcases (runAt_overlayTree1_iff M).mp hrun with ⟨frQ, hrel, hrunOv⟩
    have hallE : FringeAll (E_exists M) frQ := by
      suffices h : ∀ {b : RTree (Fin k → Option Γ) (tupleRk rk)} {wb : ShapeTree (Option Γ) b}
          {fH : Fringe (RTree Γ rk) wb} {fQ : Fringe Q wb},
          FringeRel (fun h qv => M.RunAt (padTree1 k h) qv) fH fQ → FringeAll (E_exists M) fQ from
        h hrel
      intro b
      induction b with
      | node a ch ih =>
        intro wb fH fQ hr
        cases wb with
        | node c wch =>
          cases fH with
          | mk locH subH =>
            cases fQ with
            | mk locQ subQ =>
              exact ⟨fun j => ⟨locH j, hr.1 j⟩, fun j => ih j (hr.2 j)⟩
    refine ⟨q, hacc, (treeExistsStep_run_iff M).mpr ⟨⟨_, frQ, hallE, hrunOv⟩, ?_⟩⟩
    exact tconv_allValid (fun i => some (ts i)) ⟨⟨0, hk⟩, Option.some_ne_none _⟩

/-- **Lemma II.6(2) (Construction + Synchronicity)**: The `2|Q|`-state NFTA `M'_∞` on `Q × Bool`. -/
def treeInfNFTA {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 1)) : SyncNFTA Γ rk (Q × Bool) k where
  step := treeInfStep M
  acc := fun qb => M.acc qb.1 ∧ qb.2 = true
  step_valid := fun _ _ _ h => h.1
  sync := by
    rintro base ⟨⟨q, b⟩, ⟨hacc, rfl⟩, hrun⟩
    rcases (treeInfStep_run_iff M).mp hrun with ⟨⟨w, frQ, hallE, _, hrunOv⟩, _⟩
    rcases fringe_witness_exists M hallE with ⟨frH, hfrRel⟩
    have hrunM : M.RunAt (overlayTree1 base w frH) q :=
      (runAt_overlayTree1_iff M).mpr ⟨frQ, hfrRel, hrunOv⟩
    rcases M.sync (overlayTree1 base w frH) ⟨q, hacc, hrunM⟩ with ⟨ts', hts'⟩
    exact ⟨fun i => ts' ⟨i.val, by omega⟩, base_eq_tconvFull_of_overlay1 base w frH ts' hts'⟩

/-- **Lemma II.6(2) (Soundness & Completeness)**:
    For `k ≥ 1`, `treeInfNFTA M` (state set `Q × Bool`, i.e., `2|Q|` states!)
    recognizes `∃∞ s : R(ts, s)`. -/
theorem treeInfNFTA_iff {Γ : Type u} {rk : Γ → Nat} {Q : Type v} [FinType Γ] [FinType Q]
    {k : Nat} (hk : 0 < k) (M : SyncNFTA Γ rk Q (k + 1)) (ts : Fin k → RTree Γ rk) :
    (treeInfNFTA M).Accepts (tconvFull ts) ↔
      ExistsInf (RTree Γ rk) (fun s => M.Accepts (tconvFull (snoc1 ts s))) := by
  constructor
  · -- Soundness (⇒)
    rintro ⟨⟨q, b⟩, ⟨hacc, rfl⟩, hrun⟩
    rcases (treeInfStep_run_iff M).mp hrun with ⟨⟨w, frQ, hallE, hbit, hrunOv⟩, _⟩
    have hanyInf : FringeAny (E_inf M) frQ := hbit.mp rfl
    rcases fringe_witness_inf M hallE hanyInf with ⟨frH, hfrRel, hfrDiff⟩
    have hsyncN : ∀ n, ∃ ts' : Fin (k + 1) → RTree Γ rk,
        overlayTree1 (tconvFull ts) w (frH n) = tconvFull ts' := fun n =>
      M.sync _ ⟨q, hacc, (runAt_overlayTree1_iff M).mpr ⟨frQ, hfrRel n, hrunOv⟩⟩
    classical
    let s : Nat → RTree Γ rk := fun n => (Classical.choose (hsyncN n)) ⟨k, by omega⟩
    have hconvN : ∀ n, overlayTree1 (tconvFull ts) w (frH n) = tconvFull (snoc1 ts (s n)) := by
      intro n
      have hspec := Classical.choose_spec (hsyncN n)
      have htsEq : Classical.choose (hsyncN n) = snoc1 ts (s n) := by
        funext i
        dsimp only [snoc1]
        by_cases h : i.val < k
        · rw [dite_eq_left h]
          have htr := congrArg (fun t => extractTrack t i) hspec
          have hleft := extractTrack_overlay1_left (tconvFull ts) w (frH n) ⟨i.val, h⟩
          have hfin : (⟨i.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
          rw [hfin] at hleft
          rw [hleft] at htr
          dsimp only [tconvFull] at htr
          rw [extractTrack_tconv, extractTrack_tconv] at htr
          exact (Option.some.inj htr).symm
        · rw [dite_eq_right h]
          have heq : i = ⟨k, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          rw [heq]
      rw [hspec, htsEq]
    refine ⟨s, fun i j hij => Classical.byContradiction fun hne => ?_, fun n => ?_⟩
    · have h1 := hconvN i
      have h2 := hconvN j
      rw [hij] at h1
      exact overlayTree1_ne_of_diff (hfrDiff i j hne) (h1.trans h2.symm)
    · dsimp only
      rw [← hconvN n]
      exact ⟨q, hacc, (runAt_overlayTree1_iff M).mpr ⟨frQ, hfrRel n, hrunOv⟩⟩
  · -- Completeness (⇐)
    rintro ⟨s, hinj, hacc⟩
    classical
    rcases pigeonhole_subseq (fun n => restrict1 (tconvFull ts) (some (s n))) with
      ⟨w, sub1, hsub1_mono, hsub1_w⟩
    let frH : Nat → Fringe (RTree Γ rk) w := fun n =>
      (hsub1_w n) ▸ extractFringe1 (tconvFull ts) (some (s (sub1 n)))
    have hovN : ∀ n, overlayTree1 (tconvFull ts) w (frH n) = tconvFull (snoc1 ts (s (sub1 n))) := by
      intro n
      have h1 := tconv_snoc1_eq_overlay (fun i => some (ts i)) (some (s (sub1 n)))
      have hsn : snoc1 (fun i => some (ts i)) (some (s (sub1 n))) =
          fun i => some (snoc1 ts (s (sub1 n)) i) := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
      rw [hsn] at h1
      have hwEq : restrict1 (tconvFull ts) (some (s (sub1 n))) = w := hsub1_w n
      dsimp only [frH]
      have haux : ∀ (w' : ShapeTree (Option Γ) (tconvFull ts)) (heq : w' = w)
          (fr0 : Fringe (RTree Γ rk) w'),
          overlayTree1 (tconvFull ts) w (heq ▸ fr0) = overlayTree1 (tconvFull ts) w' fr0 := by
        intro w' heq fr0; subst heq; rfl
      rw [haux _ hwEq _]
      exact h1.symm
    have hfrH_inj : Function.Injective frH := by
      intro a b hab
      have hconv : tconvFull (snoc1 ts (s (sub1 a))) = tconvFull (snoc1 ts (s (sub1 b))) := by
        rw [← hovN a, ← hovN b, hab]
      have htr := congrArg (fun t => extractTrack t ⟨k, by omega⟩) hconv
      dsimp only [tconvFull] at htr
      rw [extractTrack_tconv, extractTrack_tconv] at htr
      have hnk : ¬ (k < k) := Nat.lt_irrefl k
      simp only [snoc1, dite_eq_right hnk, Option.some.injEq] at htr
      exact hsub1_mono.inj a b (hinj htr)
    have hdecomp : ∀ n, ∃ (q : Q) (frQ : Fringe Q w),
        M.acc q ∧
        FringeRel (fun h qv => M.RunAt (padTree1 k h) qv) (frH n) frQ ∧
        OverlayRun1 M (tconvFull ts) w frQ q := by
      intro n
      rcases hacc (sub1 n) with ⟨q, hqAcc, hqRun⟩
      rw [← hovN n] at hqRun
      rcases (runAt_overlayTree1_iff M).mp hqRun with ⟨frQ, hrel, hov⟩
      exact ⟨q, frQ, hqAcc, hrel, hov⟩
    let qfr : Nat → Q × Fringe Q w := fun n =>
      (Classical.choose (hdecomp n), Classical.choose (Classical.choose_spec (hdecomp n)))
    rcases pigeonhole_subseq qfr with ⟨⟨qStar, frQStar⟩, sub2, hsub2_mono, hsub2_eq⟩
    rcases fringe_const_or_inj (fun n => frH (sub2 n)) with ⟨sub3, hsub3_mono, hci⟩
    let idx : Nat → Nat := fun n => sub2 (sub3 n)
    have hidx_mono : StrictMonoNat idx := hsub2_mono.comp hsub3_mono
    have hsomeInj : FringeSomeSlotInj (fun n => frH (idx n)) :=
      fringe_someSlotInj_of_inj hci (fun a b hab => hidx_mono.inj a b (hfrH_inj hab))
    have hspecAt : ∀ n, M.acc qStar ∧
        FringeRel (fun h qv => M.RunAt (padTree1 k h) qv) (frH (idx n)) frQStar ∧
        OverlayRun1 M (tconvFull ts) w frQStar qStar := by
      intro n
      have heq := hsub2_eq (sub3 n)
      have hq : Classical.choose (hdecomp (idx n)) = qStar := congrArg Prod.fst heq
      have hfr : Classical.choose (Classical.choose_spec (hdecomp (idx n))) = frQStar := congrArg Prod.snd heq
      have hsp := Classical.choose_spec (Classical.choose_spec (hdecomp (idx n)))
      rw [hfr] at hsp
      rw [hq] at hsp
      exact hsp
    have hallE : FringeAll (E_exists M) frQStar := by
      have h0 := (hspecAt 0).2.1
      suffices h : ∀ {b : RTree (Fin k → Option Γ) (tupleRk rk)} {wb : ShapeTree (Option Γ) b}
          {fH : Fringe (RTree Γ rk) wb} {fQ : Fringe Q wb},
          FringeRel (fun h qv => M.RunAt (padTree1 k h) qv) fH fQ → FringeAll (E_exists M) fQ from
        h h0
      intro b
      induction b with
      | node a ch ih =>
        intro wb fH fQ hr
        cases wb with
        | node c wch =>
          cases fH with
          | mk locH subH =>
            cases fQ with
            | mk locQ subQ =>
              exact ⟨fun j => ⟨locH j, hr.1 j⟩, fun j => ih j (hr.2 j)⟩
    have hanyInf : FringeAny (E_inf M) frQStar := by
      have hallRel : ∀ n, FringeRel (fun h qv => M.RunAt (padTree1 k h) qv) (frH (idx n)) frQStar :=
        fun n => (hspecAt n).2.1
      suffices h : ∀ {b : RTree (Fin k → Option Γ) (tupleRk rk)} {wb : ShapeTree (Option Γ) b}
          {fH : Nat → Fringe (RTree Γ rk) wb} {fQ : Fringe Q wb},
          (∀ n, FringeRel (fun h qv => M.RunAt (padTree1 k h) qv) (fH n) fQ) →
          FringeSomeSlotInj fH → FringeAny (E_inf M) fQ from
        h hallRel hsomeInj
      intro b
      induction b with
      | node a ch ih =>
        intro wb fH fQ hrel hsi
        cases wb with
        | node c wch =>
          cases fQ with
          | mk locQ subQ =>
            rcases hsi with ⟨j, hjInj⟩ | ⟨j, hjSub⟩
            · left
              refine ⟨j, fun n => (fH n).loc j, hjInj, fun n => ?_⟩
              have hn := hrel n
              cases hfn : fH n with
              | mk locH _ =>
                rw [hfn] at hn
                simpa [hfn, Fringe.loc] using hn.1 j
            · right
              refine ⟨j, ih j (fun n => ?_) hjSub⟩
              have hn := hrel n
              cases hfn : fH n with
              | mk _ subH =>
                rw [hfn] at hn
                exact hn.2 j
    refine ⟨(qStar, true), ⟨(hspecAt 0).1, rfl⟩, (treeInfStep_run_iff M).mpr ?_⟩
    exact ⟨⟨w, frQStar, hallE, ⟨fun _ => hanyInf, fun _ => rfl⟩, (hspecAt 0).2.2⟩,
      tconv_allValid (fun i => some (ts i)) ⟨⟨0, hk⟩, Option.some_ne_none _⟩⟩

/-! ## 7. Lemma II.7: Tree Prefix-Synchronized Ramsey Lemma (`2|Q|` States) -/

/-- Diagonal fringe states `E_diag`: states reachable on some `⊗(ε^k, h, h)`. -/
def E_diag {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 2)) (q : Q) : Prop :=
  ∃ h : RTree Γ rk, M.RunAt (padTree2 k h h) q

/-- Ramsey fringe states `E_ram`: states whose suffix binary relation `R_q` has an infinite directed clique. -/
def E_ram {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 2)) (q : Q) : Prop :=
  ExistsRam (RTree Γ rk) (fun h1 h2 => M.RunAt (padTree2 k h1 h2) q)

/-- Lemma II.7 (`k = 0`, closed sentence): `∃^ram s, t : R(s, t)` iff `∃ q ∈ F ∩ E_ram`. -/
theorem tree_ram_closed_iff {Γ : Type u} {rk : Γ → Nat} {Q : Type v} [FinType Q]
    (M : SyncNFTA Γ rk Q 2) :
    ExistsRam (RTree Γ rk) (fun s t => M.Accepts (padTree2 0 s t)) ↔
      ∃ q, M.acc q ∧ E_ram M q := by
  constructor
  · rintro ⟨s, hinj, hclique⟩
    classical
    rcases hclique 0 1 (Nat.lt_succ_self 0) with ⟨qDef, _, _⟩
    let col : Nat → Nat → Q := fun i j =>
      if h : i < j then Classical.choose (hclique i j h) else qDef
    rcases ramsey2 col with ⟨qStar, sub, hsub_mono, hsub_col⟩
    have h01 : sub 0 < sub 1 := hsub_mono 0 1 (Nat.lt_succ_self 0)
    have hcol01 : col (sub 0) (sub 1) = qStar := hsub_col 0 1 (Nat.lt_succ_self 0)
    dsimp only [col] at hcol01; rw [dite_eq_left h01] at hcol01
    have haccStar : M.acc qStar := by
      have := (Classical.choose_spec (hclique (sub 0) (sub 1) h01)).1
      rwa [hcol01] at this
    refine ⟨qStar, haccStar, fun i => s (sub i), fun i j hij => hsub_mono.inj i j (hinj hij), fun i j hij => ?_⟩
    have hlt : sub i < sub j := hsub_mono i j hij
    have hcolij : col (sub i) (sub j) = qStar := hsub_col i j hij
    dsimp only [col] at hcolij; rw [dite_eq_left hlt] at hcolij
    have hrun := (Classical.choose_spec (hclique (sub i) (sub j) hlt)).2
    rwa [hcolij] at hrun
  · rintro ⟨q, hacc, s, hinj, hclique⟩
    exact ⟨s, hinj, fun i j hij => ⟨q, hacc, hclique i j hij⟩⟩

/-- Transitions of `M'_ram` on state type `Q × Bool` (exact `2|Q|` states, Lemma II.7). -/
def treeRamStep {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 2)) (a : Fin k → Option Γ)
    (qs : Fin (tupleRk rk a) → Q × Bool) (qb : Q × Bool) : Prop :=
  ValidLetter a ∧
  ∃ (c : Option Γ) (fr : Fin (optRk rk c - tupleRk rk a) → Q),
    (∀ j, E_diag M (fr j) ∨ E_ram M (fr j)) ∧
    (qb.2 = true ↔ (∃ j, (qs j).2 = true) ∨ (∃ j, E_ram M (fr j))) ∧
    M.step (snoc2 a c c) (fun j =>
      if h : j.val < tupleRk rk a then (qs ⟨j.val, h⟩).1
      else fr ⟨j.val - tupleRk rk a, lt_fringe_of_snoc2 j.isLt h⟩) qb.1

/-- Helper: given `FringeAll (E_diag ∨ E_ram) frQ`, produce an infinite family `frH : Nat → Fringe (RTree Γ rk) w`
    forming a clique on every slot with pairwise `FringeDiff` whenever `FringeAny E_ram frQ`. -/
theorem fringe_witness_ram {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 2)) :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {w : ShapeTree (Option Γ) base}
      {frQ : Fringe Q w},
      FringeAll (fun q => E_diag M q ∨ E_ram M q) frQ →
      ∃ frH : Nat → Fringe (RTree Γ rk) w,
        (∀ i j, i < j → FringeRel3 (fun h1 h2 qv => M.RunAt (padTree2 k h1 h2) qv) (frH i) (frH j) frQ) ∧
        (FringeAny (E_ram M) frQ → ∀ i j, i ≠ j → FringeDiff (frH i) (frH j))
  | _, _, .mk locQ subQ, hall => by
    rcases hall with ⟨hloc, hsub⟩
    classical
    let locSeq : (j : Fin _) → Nat → RTree Γ rk := fun j =>
      if h : E_ram M (locQ j) then Classical.choose h
      else fun _ => Classical.choose ((hloc j).resolve_right h)
    have hlocRel : ∀ j i j', i < j' → M.RunAt (padTree2 k (locSeq j i) (locSeq j j')) (locQ j) := by
      intro j i j' hij
      dsimp only [locSeq]
      by_cases h : E_ram M (locQ j)
      · rw [dite_eq_left h]
        exact (Classical.choose_spec h).2 i j' hij
      · rw [dite_eq_right h]
        exact Classical.choose_spec ((hloc j).resolve_right h)
    have hlocInj : ∀ j, E_ram M (locQ j) → Function.Injective (locSeq j) := by
      intro j h
      dsimp only [locSeq]
      rw [dite_eq_left h]
      exact (Classical.choose_spec h).1
    have hexSub := fun j => fringe_witness_ram M (hsub j)
    let subSeq := fun j => Classical.choose (hexSub j)
    have hsubSpec := fun j => Classical.choose_spec (hexSub j)
    refine ⟨fun n => .mk (fun j => locSeq j n) (fun j => subSeq j n),
      ⟨fun i j hij => ⟨fun l => hlocRel l i j hij, fun l => (hsubSpec l).1 i j hij⟩,
       fun hany i j hij => ?_⟩⟩
    rcases hany with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact Or.inl ⟨l, fun heq => hij (hlocInj l hl heq)⟩
    · exact Or.inr ⟨l, (hsubSpec l).2 hl i j hij⟩

/-- Exact characterization of runs of `treeRamStep` via `OverlayRun2` and `FringeAny E_ram`. -/
theorem treeRamStep_run_iff {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 2)) :
    ∀ {base : RTree (Fin k → Option Γ) (tupleRk rk)} {qb : Q × Bool},
      nftaRunAt (treeRamStep M) base qb ↔
        (∃ (w : ShapeTree (Option Γ) base) (frQ : Fringe Q w),
          FringeAll (fun r => E_diag M r ∨ E_ram M r) frQ ∧
          (qb.2 = true ↔ FringeAny (E_ram M) frQ) ∧
          OverlayRun2 M base w frQ qb.1) ∧
        TreeAllValid base
  | .node a ch, (q, b) => by
    constructor
    · rintro ⟨qs, hch, hva, c, locQ, hlocE, hbit, hstep⟩
      classical
      have hex := fun j => ((treeRamStep_run_iff M).mp (hch j)).1
      let wch := fun j => Classical.choose (hex j)
      let frSub := fun j => Classical.choose (Classical.choose_spec (hex j))
      have hspec := fun j => Classical.choose_spec (Classical.choose_spec (hex j))
      refine ⟨⟨.node c wch, .mk locQ frSub, ⟨hlocE, fun j => (hspec j).1⟩, ?_,
        ⟨fun j => (qs j).1, fun j => (hspec j).2.2, hstep⟩⟩,
        ⟨hva, fun j => ((treeRamStep_run_iff M).mp (hch j)).2⟩⟩
      rw [hbit]
      dsimp only [FringeAny]
      constructor
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · exact Or.inr ⟨j, (hspec j).2.1.mp hj⟩
        · exact Or.inl ⟨j, hj⟩
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · exact Or.inr ⟨j, hj⟩
        · exact Or.inl ⟨j, (hspec j).2.1.mpr hj⟩
    · rintro ⟨⟨w, frQ, hallE, hbit, hrunOv⟩, ⟨hva, hvch⟩⟩
      cases w with
      | node c wch =>
        cases frQ with
        | mk locQ frSub =>
          rcases hallE with ⟨hlocE, hsubE⟩
          rcases hrunOv with ⟨qs1, hrunSub, hstep⟩
          classical
          let bSub : Fin (tupleRk rk a) → Bool := fun j =>
            if FringeAny (E_ram M) (frSub j) then true else false
          refine ⟨fun j => (qs1 j, bSub j), fun j => ?_, hva, c, locQ, hlocE, ?_, hstep⟩
          · refine (treeRamStep_run_iff M).mpr ⟨⟨wch j, frSub j, hsubE j, ?_, hrunSub j⟩, hvch j⟩
            dsimp only [bSub]
            by_cases h : FringeAny (E_ram M) (frSub j) <;> simp [h]
          · rw [hbit]
            dsimp only [FringeAny, bSub]
            constructor
            · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
              · exact Or.inr ⟨j, hj⟩
              · exact Or.inl ⟨j, by simp [hj]⟩
            · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
              · right; refine ⟨j, ?_⟩
                by_cases h : FringeAny (E_ram M) (frSub j)
                · exact h
                · simp [h] at hj
              · exact Or.inl ⟨j, hj⟩

/-- Helper: every valid-letter tree `base` whose 2-track overlay equals `tconvFull ts'`
    equals `tconvFull (fun i => ts' i)`. -/
theorem base_eq_tconvFull_of_overlay2 {Γ : Type u} {rk : Γ → Nat} {k : Nat}
    (base : RTree (Fin k → Option Γ) (tupleRk rk))
    (w : ShapeTree (Option Γ) base) (fr1 fr2 : Fringe (RTree Γ rk) w)
    (ts' : Fin (k + 2) → RTree Γ rk)
    (heq : overlayTree2 base w fr1 fr2 = tconvFull ts') :
    base = tconvFull (fun i : Fin k => ts' ⟨i.val, by omega⟩) := by
  suffices h : ∀ (b : RTree (Fin k → Option Γ) (tupleRk rk))
      (wb : ShapeTree (Option Γ) b) (f1 f2 : Fringe (RTree Γ rk) wb)
      (ts : Fin (k + 2) → Option (RTree Γ rk)),
      overlayTree2 b wb f1 f2 = tconv ts →
      b = tconv (fun i : Fin k => ts ⟨i.val, by omega⟩) from
    h base w fr1 fr2 (fun i => some (ts' i)) heq
  intro b
  induction b with
  | node a ch ih =>
    intro wb f1 f2 ts heq'
    cases wb with
    | node c wch =>
      cases f1 with
      | mk loc1 sub1 =>
        cases f2 with
        | mk loc2 sub2 =>
          have hroot : snoc2 a c c = fun i => optRoot (ts i) := by
            rw [tconv_unfold] at heq'
            exact congrArg RTree.label heq'
          have hrootLeft : a = fun i : Fin k => optRoot (ts ⟨i.val, by omega⟩) := by
            funext i
            have hi := congrFun hroot ⟨i.val, by omega⟩
            simpa [snoc2, i.isLt] using hi
          rw [tconv_unfold]
          apply rtree_node_eq_of_heq hrootLeft
          intro j
          have hchEq : overlayTree2 (ch j) (wch j) (sub1 j) (sub2 j) =
              tconv (fun i => optChild (ts i) j.val) := by
            rw [tconv_unfold] at heq'
            have hch1 := RTree.node_heq_ch heq' ⟨j.val, lt_tupleRk_snoc2_left j.isLt⟩
              (hroot ▸ lt_tupleRk_snoc2_left j.isLt)
            dsimp only at hch1
            rw [dite_eq_left j.isLt] at hch1
            exact hch1
          exact ih j (wch j) (sub1 j) (sub2 j) (fun i => optChild (ts i) j.val) hchEq

/-- **Lemma II.7 (Construction + Synchronicity)**: The `2|Q|`-state Tree Ramsey NFTA `M'_ram`
    on state type `Q × Bool`. -/
def treeRamNFTA {Γ : Type u} {rk : Γ → Nat} {Q : Type v} {k : Nat}
    (M : SyncNFTA Γ rk Q (k + 2)) : SyncNFTA Γ rk (Q × Bool) k where
  step := treeRamStep M
  acc := fun qb => M.acc qb.1 ∧ qb.2 = true
  step_valid := fun _ _ _ h => h.1
  sync := by
    rintro base ⟨⟨q, b⟩, ⟨hacc, rfl⟩, hrun⟩
    rcases (treeRamStep_run_iff M).mp hrun with ⟨⟨w, frQ, hallE, _, hrunOv⟩, _⟩
    rcases fringe_witness_ram M hallE with ⟨frH, hfrRel, _⟩
    have hrunM : M.RunAt (overlayTree2 base w (frH 0) (frH 1)) q :=
      (runAt_overlayTree2_iff M).mpr ⟨frQ, hfrRel 0 1 (Nat.lt_succ_self 0), hrunOv⟩
    rcases M.sync _ ⟨q, hacc, hrunM⟩ with ⟨ts', hts'⟩
    exact ⟨fun i => ts' ⟨i.val, by omega⟩, base_eq_tconvFull_of_overlay2 base w (frH 0) (frH 1) ts' hts'⟩

/-- **Lemma II.7 (Soundness & Completeness)**:
    For `k ≥ 1`, `treeRamNFTA M` (state set `Q × Bool`, exact `2|Q|` states!)
    recognizes `∃^ram s, t : R(ts, s, t)`. -/
theorem treeRamNFTA_iff {Γ : Type u} {rk : Γ → Nat} {Q : Type v} [FinType Γ] [FinType Q]
    {k : Nat} (hk : 0 < k) (M : SyncNFTA Γ rk Q (k + 2)) (ts : Fin k → RTree Γ rk) :
    (treeRamNFTA M).Accepts (tconvFull ts) ↔
      ExistsRam (RTree Γ rk) (fun s1 s2 => M.Accepts (tconvFull (snoc2 ts s1 s2))) := by
  constructor
  · -- Soundness (⇒)
    rintro ⟨⟨q, b⟩, ⟨hacc, rfl⟩, hrun⟩
    rcases (treeRamStep_run_iff M).mp hrun with ⟨⟨w, frQ, hallE, hbit, hrunOv⟩, _⟩
    have hanyRam : FringeAny (E_ram M) frQ := hbit.mp rfl
    rcases fringe_witness_ram M hallE with ⟨frH, hfrRel, hfrDiff⟩
    have hsyncPair : ∀ i j, i < j → ∃ ts' : Fin (k + 2) → RTree Γ rk,
        overlayTree2 (tconvFull ts) w (frH i) (frH j) = tconvFull ts' := fun i j hij =>
      M.sync _ ⟨q, hacc, (runAt_overlayTree2_iff M).mpr ⟨frQ, hfrRel i j hij, hrunOv⟩⟩
    have hexTrack : ∀ i, ∃ si : RTree Γ rk,
        extractTrack (overlayTree1 (tconvFull ts) w (frH i)) ⟨k, by omega⟩ = some si := by
      intro i
      rcases hsyncPair i (i + 1) (Nat.lt_succ_self i) with ⟨ts', hts'⟩
      refine ⟨ts' ⟨k, by omega⟩, ?_⟩
      have h1 := extractTrack_overlay2_mid (tconvFull ts) w (frH i) (frH (i + 1))
      rw [← h1, hts', tconvFull, extractTrack_tconv]
    classical
    let s : Nat → RTree Γ rk := fun i => Classical.choose (hexTrack i)
    have hs_spec : ∀ i, extractTrack (overlayTree1 (tconvFull ts) w (frH i)) ⟨k, by omega⟩ = some (s i) :=
      fun i => Classical.choose_spec (hexTrack i)
    have hconvPair : ∀ i j, i < j →
        overlayTree2 (tconvFull ts) w (frH i) (frH j) = tconvFull (snoc2 ts (s i) (s j)) := by
      intro i j hij
      rcases hsyncPair i j hij with ⟨ts', hts'⟩
      have htsEq : ts' = snoc2 ts (s i) (s j) := by
        funext l
        dsimp only [snoc2]
        by_cases h1 : l.val < k
        · rw [dite_eq_left h1]
          have htr := congrArg (fun t => extractTrack t l) hts'
          have hleft := extractTrack_overlay2_left (tconvFull ts) w (frH i) (frH j) ⟨l.val, h1⟩
          have hfin : (⟨l.val, by omega⟩ : Fin (k + 2)) = l := Fin.ext rfl
          rw [hfin] at hleft
          rw [hleft, tconvFull, extractTrack_tconv, tconvFull, extractTrack_tconv] at htr
          exact (Option.some.inj htr).symm
        · rw [dite_eq_right h1]
          by_cases h2 : l.val = k
          · rw [ite_eq_left h2]
            have hfin : l = ⟨k, by omega⟩ := Fin.ext h2
            rw [hfin]
            have htr := congrArg (fun t => extractTrack t ⟨k, by omega⟩) hts'
            rw [extractTrack_overlay2_mid, hs_spec i] at htr
            dsimp only [tconvFull] at htr
            rw [extractTrack_tconv] at htr
            exact (Option.some.inj htr).symm
          · rw [ite_eq_right h2]
            have hfin : l = ⟨k + 1, by omega⟩ := Fin.ext (by have := l.isLt; dsimp; omega)
            rw [hfin]
            have htr := congrArg (fun t => extractTrack t ⟨k + 1, by omega⟩) hts'
            rw [extractTrack_overlay2_right, hs_spec j] at htr
            dsimp only [tconvFull] at htr
            rw [extractTrack_tconv] at htr
            exact (Option.some.inj htr).symm
      rw [hts', htsEq]
    refine ⟨s, fun i j hij => Classical.byContradiction fun hne => ?_, fun i j hij => ?_⟩
    · let m := max i j + 1
      have h1 := hconvPair i m (by omega)
      have h2 := hconvPair j m (by omega)
      rw [hij] at h1
      exact overlayTree2_ne_of_diff_left (hfrDiff hanyRam i j hne) (h1.trans h2.symm)
    · dsimp only
      rw [← hconvPair i j hij]
      exact ⟨q, hacc, (runAt_overlayTree2_iff M).mpr ⟨frQ, hfrRel i j hij, hrunOv⟩⟩
  · -- Completeness (⇐)
    rintro ⟨s, hinj, hclique⟩
    classical
    rcases pigeonhole_subseq (fun n => restrict1 (tconvFull ts) (some (s n))) with
      ⟨w, sub1, hsub1_mono, hsub1_w⟩
    let frH : Nat → Fringe (RTree Γ rk) w := fun n =>
      (hsub1_w n) ▸ extractFringe1 (tconvFull ts) (some (s (sub1 n)))
    have hovPair : ∀ a b,
        overlayTree2 (tconvFull ts) w (frH a) (frH b) =
          tconvFull (snoc2 ts (s (sub1 a)) (s (sub1 b))) := by
      intro a b
      have hwab : restrict1 (tconvFull ts) (some (s (sub1 a))) =
          restrict1 (tconvFull ts) (some (s (sub1 b))) := (hsub1_w a).trans (hsub1_w b).symm
      have h1 := tconv_snoc2_eq_overlay (fun i => some (ts i)) (some (s (sub1 a))) (some (s (sub1 b))) hwab
      have hsn : snoc2 (fun i => some (ts i)) (some (s (sub1 a))) (some (s (sub1 b))) =
          fun i => some (snoc2 ts (s (sub1 a)) (s (sub1 b)) i) := by
        funext i; dsimp only [snoc2]
        by_cases h1' : i.val < k
        · simp [h1']
        · by_cases h2' : i.val = k <;> simp [h1', h2']
      rw [hsn] at h1
      have haux : ∀ (wa wb : ShapeTree (Option Γ) (tconvFull ts))
          (hwa : wa = w) (hwb : wb = w) (hwab' : wa = wb)
          (fa : Fringe (RTree Γ rk) wa) (fb : Fringe (RTree Γ rk) wb),
          overlayTree2 (tconvFull ts) w (hwa ▸ fa) (hwb ▸ fb) =
            overlayTree2 (tconvFull ts) wa fa (hwab' ▸ fb) := by
        intro wa wb hwa hwb hwab' fa fb
        subst hwa; subst hwb; rfl
      dsimp only [frH]
      rw [haux _ _ (hsub1_w a) (hsub1_w b) hwab _ _]
      exact h1.symm
    have hfrH_inj : Function.Injective frH := by
      intro a b hab
      have hconv : tconvFull (snoc2 ts (s (sub1 a)) (s (sub1 0))) =
          tconvFull (snoc2 ts (s (sub1 b)) (s (sub1 0))) := by
        rw [← hovPair a 0, ← hovPair b 0, hab]
      have htr := congrArg (fun t => extractTrack t ⟨k, by omega⟩) hconv
      dsimp only [tconvFull] at htr
      rw [extractTrack_tconv, extractTrack_tconv] at htr
      have hnk : ¬ (k < k) := Nat.lt_irrefl k
      simp only [snoc2, dite_eq_right hnk, ite_true, Option.some.injEq] at htr
      exact hsub1_mono.inj a b (hinj htr)
    rcases fringe_const_or_inj frH with ⟨sub2, hsub2_mono, hci⟩
    have hdecomp : ∀ a b, a < b → ∃ (q : Q) (frQ : Fringe Q w),
        M.acc q ∧
        FringeRel3 (fun h1 h2 qv => M.RunAt (padTree2 k h1 h2) qv) (frH (sub2 a)) (frH (sub2 b)) frQ ∧
        OverlayRun2 M (tconvFull ts) w frQ q := by
      intro a b hab
      rcases hclique (sub1 (sub2 a)) (sub1 (sub2 b)) (hsub1_mono _ _ (hsub2_mono a b hab)) with ⟨q, hqAcc, hqRun⟩
      rw [← hovPair (sub2 a) (sub2 b)] at hqRun
      rcases (runAt_overlayTree2_iff M).mp hqRun with ⟨frQ, hrel, hov⟩
      exact ⟨q, frQ, hqAcc, hrel, hov⟩
    rcases hdecomp 0 1 (Nat.lt_succ_self 0) with ⟨qDef, frQDef, _, _, _⟩
    let col : Nat → Nat → Q × Fringe Q w := fun a b =>
      if h : a < b then
        (Classical.choose (hdecomp a b h), Classical.choose (Classical.choose_spec (hdecomp a b h)))
      else (qDef, frQDef)
    rcases ramsey2 col with ⟨⟨qStar, frQStar⟩, sub3, hsub3_mono, hsub3_col⟩
    let idx : Nat → Nat := fun n => sub2 (sub3 n)
    have hidx_mono : StrictMonoNat idx := hsub2_mono.comp hsub3_mono
    have hci3 : FringeSlotConstOrInj (fun n => frH (idx n)) :=
      fringeSlotConstOrInj_comp (f := fun n => frH (sub2 n)) hsub3_mono hci
    have hsomeInj : FringeSomeSlotInj (fun n => frH (idx n)) :=
      fringe_someSlotInj_of_inj hci3 (fun a b hab => hidx_mono.inj a b (hfrH_inj hab))
    have hspecPair : ∀ a b, a < b → M.acc qStar ∧
        FringeRel3 (fun h1 h2 qv => M.RunAt (padTree2 k h1 h2) qv) (frH (idx a)) (frH (idx b)) frQStar ∧
        OverlayRun2 M (tconvFull ts) w frQStar qStar := by
      intro a b hab
      have hlt : sub3 a < sub3 b := hsub3_mono a b hab
      have hcol := hsub3_col a b hab
      dsimp only [col] at hcol
      rw [dite_eq_left hlt] at hcol
      have hq : Classical.choose (hdecomp (sub3 a) (sub3 b) hlt) = qStar := congrArg Prod.fst hcol
      have hfr : Classical.choose (Classical.choose_spec (hdecomp (sub3 a) (sub3 b) hlt)) = frQStar :=
        congrArg Prod.snd hcol
      have hsp := Classical.choose_spec (Classical.choose_spec (hdecomp (sub3 a) (sub3 b) hlt))
      rw [hfr] at hsp
      rw [hq] at hsp
      exact hsp
    have hallDiagOrRam : FringeAll (fun r => E_diag M r ∨ E_ram M r) frQStar := by
      have hallRel : ∀ a b, a < b →
          FringeRel3 (fun h1 h2 qv => M.RunAt (padTree2 k h1 h2) qv) (frH (idx a)) (frH (idx b)) frQStar :=
        fun a b hab => (hspecPair a b hab).2.1
      suffices h : ∀ {b : RTree (Fin k → Option Γ) (tupleRk rk)} {wb : ShapeTree (Option Γ) b}
          {fH : Nat → Fringe (RTree Γ rk) wb} {fQ : Fringe Q wb},
          FringeSlotConstOrInj fH →
          (∀ i j, i < j → FringeRel3 (fun h1 h2 qv => M.RunAt (padTree2 k h1 h2) qv) (fH i) (fH j) fQ) →
          FringeAll (fun r => E_diag M r ∨ E_ram M r) fQ from
        h hci3 hallRel
      intro b
      induction b with
      | node a ch ih =>
        intro wb fH fQ hci' hrel
        cases wb with
        | node c wch =>
          cases fQ with
          | mk locQ subQ =>
            refine ⟨fun j => ?_, fun j => ih j (hci'.2 j) (fun i l hil => ?_)⟩
            · rcases hci'.1 j with ⟨h0, hh0⟩ | hinjJ
              · left
                refine ⟨h0, ?_⟩
                have h01 := hrel 0 1 (Nat.lt_succ_self 0)
                cases hf0 : fH 0 with
                | mk loc0 _ =>
                  cases hf1 : fH 1 with
                  | mk loc1 _ =>
                    rw [hf0, hf1] at h01
                    have heq0 : loc0 j = h0 := by simpa [hf0, Fringe.loc] using hh0 0
                    have heq1 : loc1 j = h0 := by simpa [hf1, Fringe.loc] using hh0 1
                    have hrun := h01.1 j
                    rwa [heq0, heq1] at hrun
              · right
                refine ⟨fun n => (fH n).loc j, hinjJ, fun i l hil => ?_⟩
                have hil' := hrel i l hil
                cases hfi : fH i with
                | mk loci _ =>
                  cases hfl : fH l with
                  | mk locl _ =>
                    rw [hfi, hfl] at hil'
                    simpa [hfi, hfl, Fringe.loc] using hil'.1 j
            · have hil' := hrel i l hil
              cases hfi : fH i with
              | mk _ subi =>
                cases hfl : fH l with
                | mk _ subl =>
                  rw [hfi, hfl] at hil'
                  exact hil'.2 j
    have hanyRam : FringeAny (E_ram M) frQStar := by
      have hallRel : ∀ a b, a < b →
          FringeRel3 (fun h1 h2 qv => M.RunAt (padTree2 k h1 h2) qv) (frH (idx a)) (frH (idx b)) frQStar :=
        fun a b hab => (hspecPair a b hab).2.1
      suffices h : ∀ {b : RTree (Fin k → Option Γ) (tupleRk rk)} {wb : ShapeTree (Option Γ) b}
          {fH : Nat → Fringe (RTree Γ rk) wb} {fQ : Fringe Q wb},
          (∀ i j, i < j → FringeRel3 (fun h1 h2 qv => M.RunAt (padTree2 k h1 h2) qv) (fH i) (fH j) fQ) →
          FringeSomeSlotInj fH → FringeAny (E_ram M) fQ from
        h hallRel hsomeInj
      intro b
      induction b with
      | node a ch ih =>
        intro wb fH fQ hrel hsi
        cases wb with
        | node c wch =>
          cases fQ with
          | mk locQ subQ =>
            rcases hsi with ⟨j, hjInj⟩ | ⟨j, hjSub⟩
            · left
              refine ⟨j, fun n => (fH n).loc j, hjInj, fun i l hil => ?_⟩
              have hil' := hrel i l hil
              cases hfi : fH i with
              | mk loci _ =>
                cases hfl : fH l with
                | mk locl _ =>
                  rw [hfi, hfl] at hil'
                  simpa [hfi, hfl, Fringe.loc] using hil'.1 j
            · right
              refine ⟨j, ih j (fun i l hil => ?_) hjSub⟩
              have hil' := hrel i l hil
              cases hfi : fH i with
              | mk _ subi =>
                cases hfl : fH l with
                | mk _ subl =>
                  rw [hfi, hfl] at hil'
                  exact hil'.2 j
    refine ⟨(qStar, true), ⟨(hspecPair 0 1 (Nat.lt_succ_self 0)).1, rfl⟩, (treeRamStep_run_iff M).mpr ?_⟩
    exact ⟨⟨w, frQStar, hallDiagOrRam, ⟨fun _ => hanyRam, fun _ => rfl⟩,
        (hspecPair 0 1 (Nat.lt_succ_self 0)).2.2⟩,
      tconv_allValid (fun i => some (ts i)) ⟨⟨0, hk⟩, Option.some_ne_none _⟩⟩

end AutoQuant
