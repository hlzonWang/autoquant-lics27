import AutoQuant.ReductionsAndNonInj

/-!
# Part VIII: End-to-End Fixed-Sentence `Σ_8` `ω`-Ramsey Undecidability (`thm:omega-ramsey`, `prop:omega-undec-full`)

Self-contained (zero-Mathlib, zero-`sorry`) Lean 4 formalization of **Theorem 8(2)**,
**Proposition 28**, and **Appendix B**:

1. **BPT16 Lemmas 2.1, 2.2, and 3.1 from Scratch** (Bojańczyk–Parys–Toruńczyk, STACS 2016):
   - Elementary Cantor tuple encoding (`encodeFin`, `decodeFin`, `decodeFin_encodeFin`).
   - `bpt_lemma_2_1_proj` & `bpt_lemma_2_1`: dimension separation under asymptotic mixing.
   - `bpt_lemma_2_2`: exact characterization of infinitely-often higher dimension via `g1 ≤ f1`
     not an asymptotic mix of any `g2 ≤ f2`.
   - `bpt_lemma_3_1`: exact characterization of almost-constant depth-1 degrees on well-formed
     depth-3 tree sequences via `AlmostConstPred`.
2. **Depth-4 Tree Encoding, Explicit 3-State View 2 Automaton, and All 9 Fixed Views (Appendix B.1–B.2)**:
   - Explicit 3-state View 2 tracker (`View2State := beforeX | inX | afterX`, `view2_exact`)
     proving `flat(X^←)` captures all depth-2 children up to `X` AND all of `X`'s depth-4 leaves.
   - All 9 fixed views `ViewIdx := v1 | v2 | v3 | v4 (b : Bool) | v5a (b : Bool) | v5b (b : Bool)`.
   - Sparse-`Z` truncated unbounding kernel `selLimViewRel` wired directly to `selLimNBA`
     from `OmegaRamseyUndec.lean` (`selLimViewRel_irrefl`, `unbView_iff_sup_unbounded`),
     truncating strictly at the next `M_v` marker (never the next `Z` marker).
   - Finite-prefix invariance and exact `AlmostConst` bridge (`almostConstView_iff`).
3. **Machine-Independent Fixed Signature `TauUndec`, Fixed `Formula` ASTs `phiUndec` & `phiUndecPure`,
   and Kernel-Checked `InSigma 8` Alternation Accounting**:
   - `phiUndec : Formula arityUndec 0` (independent of Minsky machine `M`),
     `phiUndecPure := replaceExWithDummyRam phiUndec`.
   - `phiUndec_inSigma8 : InSigma 8 QOmegaRam phiUndec`.
   - `phiUndecPure_inSigma8 : InSigma 8 QPureRam phiUndecPure`.
   - `phiUndec_irreflRamsey : IrreflRamseyFO (minskyStruct M) phiUndec`.
4. **End-to-End Proposition 28 / Theorem 8(2)**:
   - `prop28_minsky_iff_phiUndec`: `M.Halts ↔ phiUndec.eval (minskyStruct M) Fin.elim0`.
   - `prop28_pure_ramsey_iff`: `M.Halts ↔ phiUndecPure.eval (padStruct (minskyStruct M) _) Fin.elim0`
     (zero fake cliques via `pad_irreflRamsey_iff`).
-/

namespace AutoQuant

open Classical

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## 1. Elementary Pairing & Finite-Tuple Encoding (Zero-Mathlib) -/

/-- Bijective pairing `a, b ↦ 2^a * (2b + 1)` into positive naturals. -/
def encode2 (a b : Nat) : Nat := (2 ^ a) * (2 * b + 1)

/-- Inverse of `encode2` via well-founded recursion on `n`. -/
def decode2 : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      let p := decode2 ((n + 1) / 2)
      (p.1 + 1, p.2)
    else
      (0, (n + 1) / 2)

theorem decode2_encode2 (a b : Nat) : decode2 (encode2 a b) = (a, b) := by
  induction a with
  | zero =>
    have hval : encode2 0 b = (2 * b) + 1 := by dsimp only [encode2]; simp
    rw [hval]; unfold decode2
    have hodd : ¬ ((2 * b + 1) % 2 = 0) := by omega
    rw [ite_eq_right hodd]
    have hdiv : (2 * b + 1) / 2 = b := by omega
    rw [hdiv]
  | succ a ih =>
    have hpos : 0 < encode2 a b := by
      dsimp only [encode2]
      exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (by omega)
    have heq : encode2 (a + 1) b = 2 * encode2 a b := by
      dsimp only [encode2]; rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    have hsucc : encode2 (a + 1) b = (2 * encode2 a b - 1) + 1 := by omega
    rw [hsucc]; unfold decode2
    have hsub : 2 * encode2 a b - 1 + 1 = 2 * encode2 a b := by omega
    rw [hsub]
    have heven : (2 * encode2 a b) % 2 = 0 := by omega
    have hdiv : (2 * encode2 a b) / 2 = encode2 a b := by omega
    rw [ite_eq_left heven, hdiv, ih]

/-- Encode a `d`-tuple `Fin d → Nat` into `Nat`. -/
def encodeFin : {d : Nat} → (Fin d → Nat) → Nat
  | 0, _ => 0
  | _ + 1, v => encode2 (v ⟨0, Nat.zero_lt_succ _⟩) (encodeFin fun i => v i.succ)

/-- Decode `Nat` into `Fin d → Nat`. -/
def decodeFin : {d : Nat} → Nat → (Fin d → Nat)
  | 0, _ => fun i => absurd i.isLt (Nat.not_lt_zero _)
  | _ + 1, n =>
    let p := decode2 n
    let rest := decodeFin p.2
    fun i => Fin.cases p.1 rest i

theorem decodeFin_encodeFin : ∀ {d : Nat} (v : Fin d → Nat), decodeFin (encodeFin v) = v
  | 0, v => funext fun i => absurd i.isLt (Nat.not_lt_zero _)
  | _ + 1, v => by
    dsimp only [encodeFin, decodeFin]
    rw [decode2_encode2]
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      dsimp only [Fin.cases]
      exact congrFun (decodeFin_encodeFin (fun r => v r.succ)) j

theorem encodeFin_injective {d : Nat} : Function.Injective (encodeFin (d := d)) := by
  intro v1 v2 h
  have := congrArg (decodeFin (d := d)) h
  rwa [decodeFin_encodeFin, decodeFin_encodeFin] at this

/-! ## 2. BPT16 Lemmas 2.1, 2.2, and 3.1 (Zero-Mathlib, From Scratch) -/

/-- Boundedness of `s : α → Nat` on a subset `Z : α → Prop`. -/
def IsBoundedOn {α : Type u} (s : α → Nat) (Z : α → Prop) : Prop :=
  ∃ B : Nat, ∀ x, Z x → s x ≤ B

/-- Asymptotic equivalence of two `Nat`-valued functions on `α`. -/
def AsymEqOn {α : Type u} (s t : α → Nat) : Prop :=
  ∀ Z : α → Prop, IsBoundedOn s Z ↔ IsBoundedOn t Z

theorem asymEqOn_refl {α : Type u} (s : α → Nat) : AsymEqOn s s :=
  fun _ => Iff.rfl

theorem asymEqOn_symm {α : Type u} {s t : α → Nat} (h : AsymEqOn s t) : AsymEqOn t s :=
  fun Z => (h Z).symm

theorem asymEqOn_trans {α : Type u} {s t u : α → Nat}
    (h1 : AsymEqOn s t) (h2 : AsymEqOn t u) : AsymEqOn s u :=
  fun Z => (h1 Z).trans (h2 Z)

/-- Adding a constant `C` preserves asymptotic equivalence. -/
theorem asymEqOn_add_const {α : Type u} (s : α → Nat) (C : Nat) :
    AsymEqOn s (fun x => s x + C) := by
  intro Z
  constructor
  · rintro ⟨B, hB⟩; exact ⟨B + C, fun x hx => by dsimp only; have := hB x hx; omega⟩
  · rintro ⟨B, hB⟩; exact ⟨B, fun x hx => by have := hB x hx; dsimp only at this; omega⟩

/-- Removing index `skip : Fin (k + 1)` embeds `Fin k` into `Fin (k + 1)`. -/
def finSkip {k : Nat} (skip : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  if h : i.val < skip.val then ⟨i.val, Nat.lt_trans h skip.isLt⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem finSkip_ne {k : Nat} (skip : Fin (k + 1)) (i : Fin k) : finSkip skip i ≠ skip := by
  dsimp only [finSkip]
  by_cases h : i.val < skip.val
  · rw [dite_eq_left h]; intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
  · rw [dite_eq_right h]; intro heq; have := congrArg Fin.val heq; dsimp only at this; omega

/-- Inverse of `finSkip`: any `j ≠ skip` in `Fin (k + 1)` comes from a unique `i : Fin k`. -/
def finUnskip {k : Nat} (skip j : Fin (k + 1)) (hne : j ≠ skip) : Fin k :=
  if h : j.val < skip.val then ⟨j.val, by have := skip.isLt; omega⟩
  else ⟨j.val - 1, by
    have hneVal : j.val ≠ skip.val := fun hv => hne (Fin.ext hv)
    have := j.isLt; omega⟩

theorem finSkip_finUnskip {k : Nat} (skip j : Fin (k + 1)) (hne : j ≠ skip) :
    finSkip skip (finUnskip skip j hne) = j := by
  dsimp only [finSkip, finUnskip]
  by_cases h : j.val < skip.val
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h]
    have hneVal : j.val ≠ skip.val := fun hv => hne (Fin.ext hv)
    have hnot : ¬ (j.val - 1 < skip.val) := by omega
    rw [dite_eq_right hnot]
    apply Fin.ext; dsimp only; omega

/-- Prepend a value `a` to a `Fin (k + 1) → Nat` tuple. -/
def finConsNat {k : Nat} (a : Nat) (y : Fin k → Nat) : Fin (k + 1) → Nat :=
  fun i => Fin.cases a y i

/-- Maximum of a function `f : Fin n → Nat`. -/
def finMax : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => max (f ⟨0, Nat.zero_lt_succ _⟩) (finMax fun i => f i.succ)

theorem le_finMax : ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n), f i ≤ finMax f
  | 0, _, i => absurd i.isLt (Nat.not_lt_zero _)
  | _ + 1, f, i => by
    cases i using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ j => exact Nat.le_trans (le_finMax (fun r => f r.succ) j) (Nat.le_max_right _ _)

/-- **BPT16 Lemma 2.1 (Projection Strength — Zero-Mathlib)**:
    For every `k : Nat`, NO vector function `g : (Fin (k + 1) → Nat) → (Fin k → Nat)`
    can match all `k + 1` coordinate projections `π_i` up to asymptotic equivalence! -/
theorem bpt_lemma_2_1_proj : ∀ (k : Nat) (g : (Fin (k + 1) → Nat) → (Fin k → Nat)),
    ¬ (∀ i : Fin (k + 1), ∃ c : (Fin (k + 1) → Nat) → Fin k,
        AsymEqOn (fun x => x i) (fun x => g x (c x)))
  | 0, _, h => by
    rcases h ⟨0, Nat.zero_lt_succ 0⟩ with ⟨c, _⟩
    exact absurd (c (fun _ => 0)).isLt (Nat.not_lt_zero _)
  | k + 1, g, h => by
    -- Extract coordinate choices `c0` for `i = 0` and `cs j` for `i = j.succ`.
    rcases h ⟨0, Nat.zero_lt_succ _⟩ with ⟨c0, hc0⟩
    -- On `S0 := {x | x 0 = 0}`, coordinate `0` is bounded by `0`, so `g x (c0 x)` is bounded by `B0`.
    have h0bdd : IsBoundedOn (fun x : Fin (k + 2) → Nat => x ⟨0, Nat.zero_lt_succ _⟩)
        (fun x : Fin (k + 2) → Nat => x ⟨0, Nat.zero_lt_succ _⟩ = 0) :=
      ⟨0, fun _ hx => by dsimp only at hx ⊢; rw [hx]; exact Nat.le_refl 0⟩
    rcases (hc0 _).mp h0bdd with ⟨B0, hB0⟩
    -- For each `j : Fin (k + 1)`, pick `cj` matching `π_{j.succ}` and bound `y j` whenever `cj = c0`.
    have hCj : ∀ j : Fin (k + 1),
        ∃ cj : (Fin (k + 2) → Nat) → Fin (k + 1),
          AsymEqOn (fun x => x j.succ) (fun x => g x (cj x)) ∧
          ∃ C : Nat, ∀ y : Fin (k + 1) → Nat,
            cj (finConsNat 0 y) = c0 (finConsNat 0 y) → y j < C := by
      intro j
      rcases h j.succ with ⟨cj, hcj⟩
      let Xj : (Fin (k + 2) → Nat) → Prop :=
        fun x => x ⟨0, Nat.zero_lt_succ _⟩ = 0 ∧ cj x = c0 x
      have hgbdd : IsBoundedOn (fun x => g x (cj x)) Xj :=
        ⟨B0, fun x ⟨hx0, heq⟩ => by dsimp only; rw [heq]; exact hB0 x hx0⟩
      rcases (hcj Xj).mpr hgbdd with ⟨M, hM⟩
      refine ⟨cj, hcj, M + 1, fun y heq => ?_⟩
      have hle : finConsNat 0 y j.succ ≤ M := hM (finConsNat 0 y) ⟨rfl, heq⟩
      have hval : finConsNat 0 y j.succ = y j := rfl
      rw [hval] at hle; omega
    let cjFn : Fin (k + 1) → (Fin (k + 2) → Nat) → Fin (k + 1) :=
      fun j => Classical.choose (hCj j)
    have hcjSpec : ∀ j, AsymEqOn (fun x => x j.succ) (fun x => g x (cjFn j x)) :=
      fun j => (Classical.choose_spec (hCj j)).1
    let Cfn : Fin (k + 1) → Nat := fun j => Classical.choose (Classical.choose_spec (hCj j)).2
    have hCspec : ∀ j (y : Fin (k + 1) → Nat),
        cjFn j (finConsNat 0 y) = c0 (finConsNat 0 y) → y j < Cfn j :=
      fun j => Classical.choose_spec (Classical.choose_spec (hCj j)).2
    let C := finMax Cfn
    -- Shift map `σ y := finConsNat 0 (fun r => y r + C)`.
    let σ : (Fin (k + 1) → Nat) → (Fin (k + 2) → Nat) :=
      fun y => finConsNat 0 (fun r => y r + C)
    -- Every `cjFn j (σ y)` avoids `c0 (σ y)`!
    have hne : ∀ (j : Fin (k + 1)) (y : Fin (k + 1) → Nat), cjFn j (σ y) ≠ c0 (σ y) := by
      intro j y heq
      have hlt := hCspec j (fun r => y r + C) heq
      have hle : Cfn j ≤ C := le_finMax Cfn j
      omega
    -- Define reduced `k`-dimensional vector function `g'` dropping coordinate `c0 (σ y)`.
    let g' : (Fin (k + 1) → Nat) → (Fin k → Nat) :=
      fun y r => g (σ y) (finSkip (c0 (σ y)) r)
    apply bpt_lemma_2_1_proj k g'
    intro j
    refine ⟨fun y => finUnskip (c0 (σ y)) (cjFn j (σ y)) (hne j y), ?_⟩
    -- Prove `AsymEqOn (fun y => y j) (fun y => g' y (finUnskip ...))`.
    have hg'_eq : (fun y => g' y (finUnskip (c0 (σ y)) (cjFn j (σ y)) (hne j y))) =
        (fun y => g (σ y) (cjFn j (σ y))) := by
      funext y; dsimp only [g']; rw [finSkip_finUnskip]
    rw [hg'_eq]
    apply asymEqOn_trans (asymEqOn_add_const (fun y : Fin (k + 1) → Nat => y j) C)
    intro Z
    let Zσ : (Fin (k + 2) → Nat) → Prop := fun x => ∃ y, Z y ∧ x = σ y
    have hiff := hcjSpec j Zσ
    have hL : IsBoundedOn (fun y => y j + C) Z ↔ IsBoundedOn (fun x => x j.succ) Zσ := by
      constructor
      · rintro ⟨B, hB⟩; exact ⟨B, fun x ⟨y, hy, hx⟩ => by rw [hx]; exact hB y hy⟩
      · rintro ⟨B, hB⟩; exact ⟨B, fun y hy => hB (σ y) ⟨y, hy, rfl⟩⟩
    have hR : IsBoundedOn (fun y => g (σ y) (cjFn j (σ y))) Z ↔
        IsBoundedOn (fun x => g x (cjFn j x)) Zσ := by
      constructor
      · rintro ⟨B, hB⟩; exact ⟨B, fun x ⟨y, hy, hx⟩ => by rw [hx]; exact hB y hy⟩
      · rintro ⟨B, hB⟩; exact ⟨B, fun y hy => hB (σ y) ⟨y, hy, rfl⟩⟩
    exact hL.trans (hiff.trans hR.symm)

/-- A vector sequence `f : Nat → List Nat`. -/
abbrev VecSeq := Nat → List Nat

def VecBddDim (f : VecSeq) : Prop :=
  ∃ D : Nat, ∀ n, (f n).length ≤ D

def VecTendsToInf (f : VecSeq) : Prop :=
  ∀ B : Nat, ∃ N : Nat, ∀ n, N ≤ n → ∀ i (hi : i < (f n).length), B ≤ (f n)[i]

def VecLe (g f : VecSeq) : Prop :=
  ∀ n, (g n).length = (f n).length ∧ ∀ i (hg : i < (g n).length) (hf : i < (f n).length), (g n)[i]'hg ≤ (f n)[i]'hf

def SeqInVec (s : Nat → Nat) (f : VecSeq) : Prop :=
  ∀ n, ∃ i, ∃ hi : i < (f n).length, s n = (f n)[i]

def AsymMix (g1 g2 : VecSeq) : Prop :=
  ∀ s : Nat → Nat, SeqInVec s g1 → ∃ t : Nat → Nat, SeqInVec t g2 ∧ AsymEqOn s t

/-- **BPT16 Lemma 2.1 (Vector-Sequence Form)**:
    For every `d ≥ 1`, there exists a `d`-dimensional vector sequence `h : Nat → (Fin d → Nat)`
    which is NOT an asymptotic mix of any vector sequence `g` of dimension `< d`. -/
theorem bpt_lemma_2_1 (k : Nat) :
    ∃ h : Nat → (Fin (k + 1) → Nat),
      ∀ g : VecSeq, (∀ n, (g n).length ≤ k) →
        ¬ AsymMix (fun n => (List.finRange (k + 1)).map (h n)) g := by
  refine ⟨fun n => decodeFin (d := k + 1) n, ?_⟩
  intro g hdim hmix
  -- Case 1: if some `g n` is empty, `SeqInVec t g` is impossible, contradicting `hmix`.
  by_cases hemp : ∃ n0, (g n0).length = 0
  · rcases hemp with ⟨n0, hn0⟩
    have hIn : SeqInVec (fun n => decodeFin (d := k + 1) n ⟨0, Nat.zero_lt_succ k⟩)
        (fun n => (List.finRange (k + 1)).map (decodeFin (d := k + 1) n)) :=
      fun n => ⟨0, by simp, by simp⟩
    rcases hmix _ hIn with ⟨t, ht, _⟩
    rcases ht n0 with ⟨i, hi, _⟩
    omega
  · -- Every `g n` is non-empty, hence `1 ≤ (g n).length ≤ k`, so `k ≥ 1`.
    have hpos : ∀ n, 0 < (g n).length := fun n =>
      Classical.byContradiction fun h0 => hemp ⟨n, by omega⟩
    -- Pad each `g (encodeFin x)` to a `Fin k → Nat` tuple by repeating entry `0`.
    let gFin : (Fin (k + 1) → Nat) → (Fin k → Nat) := fun x r =>
      let l := g (encodeFin x)
      if hr : r.val < l.length then l[r.val]'hr else l[0]'(hpos (encodeFin x))
    apply bpt_lemma_2_1_proj k gFin
    intro i
    have hIn : SeqInVec (fun n => decodeFin (d := k + 1) n i)
        (fun n => (List.finRange (k + 1)).map (decodeFin (d := k + 1) n)) :=
      fun n => ⟨i.val, by simp [i.isLt], by simp⟩
    rcases hmix _ hIn with ⟨t, ht, heq⟩
    -- For each `x`, `t (encodeFin x)` equals some coordinate `r < (g (encodeFin x)).length ≤ k`.
    let c : (Fin (k + 1) → Nat) → Fin k := fun x =>
      let idx := Classical.choose (ht (encodeFin x))
      have hspec := Classical.choose_spec (ht (encodeFin x))
      ⟨idx, Nat.lt_of_lt_of_le hspec.1 (hdim (encodeFin x))⟩
    refine ⟨c, ?_⟩
    have hceq : ∀ x, gFin x (c x) = t (encodeFin x) := by
      intro x
      have hspec := Classical.choose_spec (ht (encodeFin x))
      dsimp only [gFin, c]
      rw [dite_eq_left hspec.1]
      exact hspec.2.symm
    intro Z
    let ZN : Nat → Prop := fun n => ∃ x, Z x ∧ n = encodeFin x
    have hiff := heq ZN
    have hL : IsBoundedOn (fun x => x i) Z ↔ IsBoundedOn (fun n => decodeFin n i) ZN := by
      constructor
      · rintro ⟨B, hB⟩; refine ⟨B, fun n ⟨x, hx, hn⟩ => ?_⟩
        dsimp only; rw [hn, decodeFin_encodeFin]; exact hB x hx
      · rintro ⟨B, hB⟩; refine ⟨B, fun x hx => ?_⟩
        have := hB (encodeFin x) ⟨x, hx, rfl⟩
        dsimp only at this ⊢; rwa [decodeFin_encodeFin] at this
    have hR : IsBoundedOn (fun x => gFin x (c x)) Z ↔ IsBoundedOn t ZN := by
      constructor
      · rintro ⟨B, hB⟩; refine ⟨B, fun n ⟨x, hx, hn⟩ => ?_⟩
        rw [hn, ← hceq x]; exact hB x hx
      · rintro ⟨B, hB⟩; refine ⟨B, fun x hx => ?_⟩
        dsimp only; rw [hceq x]; exact hB (encodeFin x) ⟨x, hx, rfl⟩
    exact hL.trans (hiff.trans hR.symm)

/-- Maximum of `s : Nat → Nat` on `{0, ..., N - 1}`. -/
def prefMax (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => max (prefMax s N) (s N)

theorem le_prefMax (s : Nat → Nat) : ∀ N n, n < N → s n ≤ prefMax s N
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, n, h => by
    by_cases heq : n = N
    · subst heq; exact Nat.le_max_right _ _
    · exact Nat.le_trans (le_prefMax s N n (by omega)) (Nat.le_max_left _ _)

/-- Helper: capping a sequence `s` by a sequence `cap` that tends to `∞` preserves `AsymEqOn`. -/
theorem asymEqOn_min_of_tendsToInf (s cap : Nat → Nat)
    (hInf : ∀ B, ∃ N, ∀ n, N ≤ n → B ≤ cap n) :
    AsymEqOn s (fun n => Nat.min (s n) (cap n)) := by
  intro Z
  constructor
  · rintro ⟨B, hB⟩; exact ⟨B, fun n hn => Nat.le_trans (Nat.min_le_left _ _) (hB n hn)⟩
  · rintro ⟨B, hB⟩
    rcases hInf (B + 1) with ⟨N, hN⟩
    refine ⟨max B (prefMax s N), fun n hn => ?_⟩
    by_cases hlt : n < N
    · exact Nat.le_trans (le_prefMax s N n hlt) (Nat.le_max_right _ _)
    · have hcap := hN n (by omega)
      have hmin : Nat.min (s n) (cap n) ≤ B := hB n hn
      have hsn : s n ≤ B := by dsimp only [Nat.min] at hmin; omega
      exact Nat.le_trans hsn (Nat.le_max_left _ _)

/-- Infinite pigeonhole over `Fin (D + 1)`: if `∀ N, ∃ n ≥ N, P n` and `f n ≤ D`, some value
    `d ≤ D` occurs infinitely often among `n` satisfying `P`. -/
theorem inf_pigeonhole_nat (P : Nat → Prop) (f : Nat → Nat) (D : Nat)
    (hInf : ∀ N, ∃ n, N ≤ n ∧ P n) (hBdd : ∀ n, P n → f n ≤ D) :
    ∃ d, d ≤ D ∧ ∀ N, ∃ n, N ≤ n ∧ P n ∧ f n = d := by
  induction D generalizing P with
  | zero =>
    refine ⟨0, Nat.le_refl 0, fun N => ?_⟩
    rcases hInf N with ⟨n, hn, hP⟩
    have := hBdd n hP; exact ⟨n, hn, hP, by omega⟩
  | succ D ih =>
    by_cases htop : ∀ N, ∃ n, N ≤ n ∧ P n ∧ f n = D + 1
    · exact ⟨D + 1, Nat.le_refl _, htop⟩
    · have hex : ∃ N0, ∀ n, N0 ≤ n → P n → f n ≠ D + 1 := by
        apply Classical.byContradiction; intro hno
        apply htop; intro N0
        exact Classical.byContradiction fun h => hno ⟨N0, fun n hn hP heq => h ⟨n, hn, hP, heq⟩⟩
      rcases hex with ⟨N0, hN0⟩
      have hInf' : ∀ N, ∃ n, N ≤ n ∧ (N0 ≤ n ∧ P n) := fun N => by
        rcases hInf (max N N0) with ⟨n, hn, hP⟩
        exact ⟨n, Nat.le_trans (Nat.le_max_left _ _) hn, Nat.le_trans (Nat.le_max_right _ _) hn, hP⟩
      have hBdd' : ∀ n, (N0 ≤ n ∧ P n) → f n ≤ D := fun n ⟨hle, hP⟩ => by
        have h1 := hBdd n hP; have h2 := hN0 n hle hP; omega
      rcases ih (fun n => N0 ≤ n ∧ P n) hInf' hBdd' with ⟨d, hd, hdInf⟩
      refine ⟨d, by omega, fun N => ?_⟩
      rcases hdInf N with ⟨n, hn, ⟨_, hP⟩, hfd⟩
      exact ⟨n, hn, hP, hfd⟩

/-- Extract a strictly increasing enumeration `idx : Nat → Nat` of an infinite predicate `P`. -/
theorem exists_strictMono_of_inf (P : Nat → Prop) (hInf : ∀ N, ∃ n, N ≤ n ∧ P n) :
    ∃ idx : Nat → Nat, (∀ r, idx r < idx (r + 1)) ∧ (∀ r, P (idx r)) := by
  let idx : Nat → Nat := fun r =>
    Nat.rec (motive := fun _ => Nat) (Classical.choose (hInf 0))
      (fun _ prev => Classical.choose (hInf (prev + 1))) r
  refine ⟨idx, fun r => ?_, fun r => ?_⟩
  · change idx r < Classical.choose (hInf (idx r + 1)); have h := (Classical.choose_spec (hInf (idx r + 1))).1; omega
  · cases r with
    | zero => exact (Classical.choose_spec (hInf 0)).2
    | succ r' => exact (Classical.choose_spec (hInf (idx r' + 1))).2

theorem strictMono_le {idx : Nat → Nat} (hstep : ∀ r, idx r < idx (r + 1)) :
    ∀ r, r ≤ idx r
  | 0 => Nat.zero_le _
  | r + 1 => by have ih := strictMono_le hstep r; have := hstep r; omega

theorem strictMono_lt {idx : Nat → Nat} (hstep : ∀ r, idx r < idx (r + 1)) :
    ∀ {a b}, a < b → idx a < idx b := by
  intro a b hab
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases heq : a = b
    · subst heq; exact hstep a
    · exact Nat.lt_trans (ih (by omega)) (hstep b)

theorem strictMono_inj {idx : Nat → Nat} (hstep : ∀ r, idx r < idx (r + 1)) :
    Function.Injective idx := by
  intro a b hab
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · have := strictMono_lt hstep hlt; omega
  · exact heq
  · have := strictMono_lt hstep hgt; omega

/-- **BPT16 Lemma 2.2 (Zero-Mathlib, Exact)**:
    For vector sequences `f1, f2` of bounded dimensions tending to `∞` (with non-empty entries),
    `f1` has strictly higher dimension than `f2` infinitely often IF AND ONLY IF there exists
    `g1 ≤ f1` that is not an asymptotic mix of any `g2 ≤ f2`! -/
theorem bpt_lemma_2_2 (f1 f2 : VecSeq)
    (hBdd1 : VecBddDim f1) (_hBdd2 : VecBddDim f2)
    (hInf1 : VecTendsToInf f1) (hInf2 : VecTendsToInf f2)
    (hPos1 : ∀ n, 0 < (f1 n).length) (hPos2 : ∀ n, 0 < (f2 n).length) :
    (∀ N, ∃ n, N ≤ n ∧ (f2 n).length < (f1 n).length) ↔
      ∃ g1 : VecSeq, VecLe g1 f1 ∧ ∀ g2 : VecSeq, VecLe g2 f2 → ¬ AsymMix g1 g2 := by
  constructor
  · intro hHigher
    rcases hBdd1 with ⟨D, hD⟩
    rcases inf_pigeonhole_nat (fun n => (f2 n).length < (f1 n).length)
        (fun n => (f1 n).length) D hHigher (fun n _ => hD n) with ⟨d1, _, hd1Inf⟩
    -- Since `(f2 n).length < d1`, we have `d1 ≥ 1`.
    rcases hd1Inf 0 with ⟨n0, _, hlt0, heq0⟩
    have hd1Pos : 0 < d1 := by omega
    let k := d1 - 1
    have hd1Eq : d1 = k + 1 := by omega
    rcases exists_strictMono_of_inf (fun n => (f2 n).length < (f1 n).length ∧ (f1 n).length = d1)
        (fun N => by rcases hd1Inf N with ⟨n, hn, h1, h2⟩; exact ⟨n, hn, h1, h2⟩) with
      ⟨idx, hidxStep, hidxSpec⟩
    have hidxInj := strictMono_inj hidxStep
    rcases bpt_lemma_2_1 k with ⟨h, hNotMix⟩
    -- Construct `g1 ≤ f1`: at `idx r`, cap `h r` by `f1 (idx r)`; elsewhere all `0`s.
    let g1 : VecSeq := fun n =>
      if hex : ∃ r, idx r = n then
        let r := Classical.choose hex
        have hlen : (f1 n).length = k + 1 := by
          rw [← Classical.choose_spec hex]; rw [(hidxSpec r).2, hd1Eq]
        (List.finRange (f1 n).length).map fun i =>
          Nat.min (h r ⟨i.val, by omega⟩) ((f1 n)[i.val])
      else
        List.replicate (f1 n).length 0
    have hg1Le : VecLe g1 f1 := by
      intro n
      dsimp only [g1]
      by_cases hex : ∃ r, idx r = n
      · rw [dite_eq_left hex]
        refine ⟨by simp, fun i hi hf => ?_⟩
        simp only [List.getElem_map, List.getElem_finRange]
        exact Nat.min_le_right _ _
      · rw [dite_eq_right hex]
        refine ⟨by simp, fun i hi hf => ?_⟩
        simp [Nat.zero_le]
    refine ⟨g1, hg1Le, ?_⟩
    intro g2 hg2Le hmix
    -- Pull `g2` back along `idx`: every `(g2 (idx r)).length = (f2 (idx r)).length ≤ k`.
    have hg2Dim : ∀ r, (g2 (idx r)).length ≤ k := by
      intro r
      have h1 := (hg2Le (idx r)).1
      have h2 := (hidxSpec r).1
      have h3 := (hidxSpec r).2
      omega
    apply hNotMix (fun r => g2 (idx r)) hg2Dim
    intro s hsIn
    -- Extend `s` from `idx r` to all `n : Nat`, capped by `f1 n`, giving `s' ∈ g1`.
    have hg1_at : ∀ r (i : Fin (k + 1)),
        ∃ hi : i.val < (g1 (idx r)).length,
          (g1 (idx r))[i.val]'hi =
            Nat.min (h r i) ((f1 (idx r))[i.val]'(by have := (hidxSpec r).2; omega)) := by
      intro r i
      have hex : ∃ r', idx r' = idx r := ⟨r, rfl⟩
      have hrEq : Classical.choose hex = r := hidxInj (Classical.choose_spec hex)
      have hlen1 : (f1 (idx r)).length = k + 1 := by rw [(hidxSpec r).2, hd1Eq]
      have hg1Eq : g1 (idx r) = (List.finRange (f1 (idx r)).length).map (fun j =>
          Nat.min (h (Classical.choose hex) ⟨j.val, by have := j.isLt; omega⟩)
                  ((f1 (idx r))[j.val])) := by
        dsimp only [g1]; rw [dite_eq_left hex]
      refine ⟨by rw [hg1Eq]; simp [hlen1, i.isLt], ?_⟩
      have hget : ∀ (l : List Nat) (hl : l = g1 (idx r)) (h1 : i.val < l.length) (h2 : i.val < (g1 (idx r)).length),
          (g1 (idx r))[i.val]'h2 = l[i.val]'h1 := by
        intro l hl _ _; subst hl; rfl
      rw [hget _ hg1Eq.symm (by simp [hlen1, i.isLt])]
      simp only [List.getElem_map, List.getElem_finRange, hrEq, Fin.val_cast, Fin.eta]
    have hidxPos : ∀ r, 0 < (f1 (idx r)).length := fun r => by have := (hidxSpec r).2; omega
    -- Choose coordinate `ci r : Fin (k + 1)` realizing `s r = h r (ci r)`.
    have hci : ∀ r, ∃ i : Fin (k + 1), s r = h r i := by
      intro r
      rcases hsIn r with ⟨j, hj, hsj⟩
      have hj' : j < k + 1 := by simpa using hj
      refine ⟨⟨j, hj'⟩, ?_⟩
      simpa using hsj
    let sFull : Nat → Nat := fun n =>
      if hex : ∃ r, idx r = n then
        let r := Classical.choose hex
        let i := Classical.choose (hci r)
        Nat.min (h r i) ((f1 n)[i.val]'(by rw [← Classical.choose_spec hex, (hidxSpec r).2, hd1Eq]; exact i.isLt))
      else 0
    have hsFullIn : SeqInVec sFull g1 := by
      intro n
      dsimp only [sFull]
      by_cases hex : ∃ r, idx r = n
      · rw [dite_eq_left hex]
        let r := Classical.choose hex
        have hrn : idx r = n := Classical.choose_spec hex
        let i := Classical.choose (hci r)
        rcases hg1_at r i with ⟨hi, hval⟩
        refine ⟨i.val, by rw [← hrn]; exact hi, ?_⟩
        have htr : ∀ (m : Nat) (hm : idx r = m) (h1 : i.val < (f1 m).length) (h2 : i.val < (g1 m).length),
            Nat.min (h r i) ((f1 m)[i.val]'h1) = (g1 m)[i.val]'h2 := by
          intro m hm h1 h2; subst hm; exact hval.symm
        exact htr n hrn _ _
      · rw [dite_eq_right hex]
        dsimp only [g1]
        rw [dite_eq_right hex]
        exact ⟨0, by simp [hPos1 n], by simp⟩
    rcases hmix sFull hsFullIn with ⟨tFull, htFullIn, hEqFull⟩
    refine ⟨fun r => tFull (idx r), fun r => htFullIn (idx r), ?_⟩
    -- Prove `AsymEqOn s (fun r => tFull (idx r))` via capping by `f1 (idx r)` which tends to `∞`.
    have hCapInf : ∀ B, ∃ N, ∀ r, N ≤ r →
        B ≤ (f1 (idx r))[(Classical.choose (hci r)).val]'(by have := (hidxSpec r).2; omega) := by
      intro B
      rcases hInf1 B with ⟨N, hN⟩
      exact ⟨N, fun r hr => hN (idx r) (Nat.le_trans hr (strictMono_le hidxStep r)) _ _⟩
    have hEqCap : AsymEqOn s (fun r => sFull (idx r)) := by
      have heqS : (fun r => sFull (idx r)) =
          (fun r => Nat.min (s r)
            ((f1 (idx r))[(Classical.choose (hci r)).val]'(by have := (hidxSpec r).2; omega))) := by
        funext r
        have hex : ∃ r', idx r' = idx r := ⟨r, rfl⟩
        have hrEq : Classical.choose hex = r := hidxInj (Classical.choose_spec hex)
        dsimp only [sFull]; rw [dite_eq_left hex]
        have hsEq : s r = h r (Classical.choose (hci r)) := Classical.choose_spec (hci r)
        simp only [hrEq, ← hsEq]
      rw [heqS]
      exact asymEqOn_min_of_tendsToInf s _ hCapInf
    apply asymEqOn_trans hEqCap
    intro Z
    let ZN : Nat → Prop := fun n => ∃ r, Z r ∧ n = idx r
    have hiff := hEqFull ZN
    have hL : IsBoundedOn (fun r => sFull (idx r)) Z ↔ IsBoundedOn sFull ZN := by
      constructor
      · rintro ⟨B, hB⟩; exact ⟨B, fun n ⟨r, hr, hn⟩ => by rw [hn]; exact hB r hr⟩
      · rintro ⟨B, hB⟩; exact ⟨B, fun r hr => hB (idx r) ⟨r, hr, rfl⟩⟩
    have hR : IsBoundedOn (fun r => tFull (idx r)) Z ↔ IsBoundedOn tFull ZN := by
      constructor
      · rintro ⟨B, hB⟩; exact ⟨B, fun n ⟨r, hr, hn⟩ => by rw [hn]; exact hB r hr⟩
      · rintro ⟨B, hB⟩; exact ⟨B, fun r hr => hB (idx r) ⟨r, hr, rfl⟩⟩
    exact hL.trans (hiff.trans hR.symm)
  · -- Reverse direction: contrapositive! If `∃ N0, ∀ n ≥ N0, (f1 n).length ≤ (f2 n).length`,
    -- then every `g1 ≤ f1` is an asymptotic mix of some `g2 ≤ f2`.
    intro hExists
    apply Classical.byContradiction
    intro hNotHigher
    have hLeEv : ∃ N0, ∀ n, N0 ≤ n → (f1 n).length ≤ (f2 n).length := by
      apply Classical.byContradiction; intro hno
      apply hNotHigher; intro N0
      exact Classical.byContradiction fun h => hno ⟨N0, fun n hn =>
        Classical.byContradiction fun hnotle => h ⟨n, hn, by omega⟩⟩
    rcases hLeEv with ⟨N0, hN0⟩
    rcases hExists with ⟨g1, hg1Le, hNoG2⟩
    -- Define `g2 n` copying `g1 n` capped by `f2 n` on `n ≥ N0` (and `0` on unused coords / `n < N0`).
    let g2 : VecSeq := fun n =>
      (List.finRange (f2 n).length).map fun i =>
        if h : i.val < (g1 n).length then Nat.min ((g1 n)[i.val]'h) ((f2 n)[i.val]) else 0
    have hg2Le : VecLe g2 f2 := by
      intro n
      refine ⟨by simp [g2], fun i hi hf => ?_⟩
      simp only [g2, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      by_cases h : i < (g1 n).length
      · rw [dite_eq_left h]; exact Nat.min_le_right _ _
      · rw [dite_eq_right h]; exact Nat.zero_le _
    apply hNoG2 g2 hg2Le
    intro s hsIn
    -- For each `n`, pick coordinate `c n < (g1 n).length` with `s n = (g1 n)[c n]`.
    let c : Nat → Nat := fun n => Classical.choose (hsIn n)
    have hcSpec : ∀ n, ∃ h : c n < (g1 n).length, s n = (g1 n)[c n]'h :=
      fun n => Classical.choose_spec (hsIn n)
    let t : Nat → Nat := fun n =>
      if h : c n < (f2 n).length then Nat.min (s n) ((f2 n)[c n]'h)
      else (g2 n)[0]'(by rw [(hg2Le n).1]; exact hPos2 n)
    have htIn : SeqInVec t g2 := by
      intro n
      dsimp only [t]
      by_cases h : c n < (f2 n).length
      · rw [dite_eq_left h]
        refine ⟨c n, by rw [(hg2Le n).1]; exact h, ?_⟩
        simp only [g2, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        rcases hcSpec n with ⟨h1, h2⟩
        rw [dite_eq_left h1, h2]
      · rw [dite_eq_right h]
        exact ⟨0, by rw [(hg2Le n).1]; exact hPos2 n, rfl⟩
    refine ⟨t, htIn, ?_⟩
    -- For all `n ≥ N0`, `c n < (g1 n).length = (f1 n).length ≤ (f2 n).length`,
    -- so `t n = min (s n) ((f2 n)[c n])`, where `(f2 n)[c n] → ∞`!
    let cap : Nat → Nat := fun n =>
      if h : c n < (f2 n).length then (f2 n)[c n]'h else 0
    have hCapInf : ∀ B, ∃ N, ∀ n, N ≤ n → B ≤ cap n := by
      intro B
      rcases hInf2 B with ⟨N1, hN1⟩
      refine ⟨max N0 N1, fun n hn => ?_⟩
      have hcn : c n < (f2 n).length := by
        have h1 := (hcSpec n).1
        have h2 := (hg1Le n).1
        have h3 := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
        omega
      dsimp only [cap]; rw [dite_eq_left hcn]
      exact hN1 n (Nat.le_trans (Nat.le_max_right _ _) hn) (c n) hcn
    have hEqMin := asymEqOn_min_of_tendsToInf s cap hCapInf
    apply asymEqOn_trans hEqMin
    intro Z
    have hAgree : ∀ n, N0 ≤ n → Nat.min (s n) (cap n) = t n := by
      intro n hn
      have hcn : c n < (f2 n).length := by
        have h1 := (hcSpec n).1; have h2 := (hg1Le n).1; have h3 := hN0 n hn; omega
      dsimp only [cap, t]; rw [dite_eq_left hcn, dite_eq_left hcn]
    constructor
    · rintro ⟨B, hB⟩
      refine ⟨max B (prefMax t N0), fun n hn => ?_⟩
      by_cases hlt : n < N0
      · exact Nat.le_trans (le_prefMax t N0 n hlt) (Nat.le_max_right _ _)
      · rw [← hAgree n (by omega)]; exact Nat.le_trans (hB n hn) (Nat.le_max_left _ _)
    · rintro ⟨B, hB⟩
      refine ⟨max B (prefMax (fun n => Nat.min (s n) (cap n)) N0), fun n hn => ?_⟩
      by_cases hlt : n < N0
      · exact Nat.le_trans (le_prefMax (fun m => Nat.min (s m) (cap m)) N0 n hlt) (Nat.le_max_right _ _)
      · dsimp only; rw [hAgree n (by omega)]; exact Nat.le_trans (hB n hn) (Nat.le_max_left _ _)

/-- Strictly alternating infinite index sequences `u 0 < v 0 < u 1 < v 1 < ...`. -/
def Alternating (u v : Nat → Nat) : Prop :=
  ∀ r, u r < v r ∧ v r < u (r + 1)

theorem alternating_step_u {u v : Nat → Nat} (h : Alternating u v) : ∀ r, u r < u (r + 1) :=
  fun r => Nat.lt_trans (h r).1 (h r).2

theorem alternating_step_v {u v : Nat → Nat} (h : Alternating u v) : ∀ r, v r < v (r + 1) :=
  fun r => Nat.lt_trans (h r).2 (h (r + 1)).1

/-- BPT16 `AlmostConst` semantic characterization predicate on a depth-3 tree sequence `T`. -/
def AlmostConstPred (T : VecSeq) : Prop :=
  VecBddDim T ∧
  ∀ u v : Nat → Nat, Alternating u v →
    ∀ g1 : VecSeq, VecLe g1 (fun r => T (u r)) →
      ∃ g2 : VecSeq, VecLe g2 (fun r => T (v r)) ∧ AsymMix g1 g2

/-- **BPT16 Lemma 3.1 (Zero-Mathlib, Exact)**:
    For ANY well-formed depth-3 tree sequence `T` (every depth-1 node has `≥ 1` depth-2 child,
    and depth-2 degrees tend to `∞`), `AlmostConstPred T` holds IF AND ONLY IF all but finitely
    many depth-1 nodes have the exact same degree (`AlmostConst (fun m => (T m).length)`)! -/
theorem bpt_lemma_3_1 (T : VecSeq) (hInf : VecTendsToInf T) (hPos : ∀ m, 0 < (T m).length) :
    AlmostConstPred T ↔ AlmostConst (fun m => (T m).length) := by
  constructor
  · rintro ⟨⟨D, hD⟩, hMixAll⟩
    -- Prove by contradiction: if not almost constant, two distinct values `a ≠ b` occur infinitely often.
    apply Classical.byContradiction
    intro hNotAC
    -- First find some value `a ≤ D` occurring infinitely often.
    rcases inf_pigeonhole_nat (fun _ => True) (fun m => (T m).length) D
        (fun N => ⟨N, Nat.le_refl N, trivial⟩) (fun m _ => hD m) with ⟨a, _, haInf⟩
    -- Since not almost constant with value `a`, `(T m).length ≠ a` occurs infinitely often!
    have hNeInf : ∀ N, ∃ m, N ≤ m ∧ (T m).length ≠ a := by
      intro N
      apply Classical.byContradiction; intro hno
      apply hNotAC
      refine ⟨a, N, fun m hm => Classical.byContradiction fun hne => hno ⟨m, hm, hne⟩⟩
    rcases inf_pigeonhole_nat (fun m => (T m).length ≠ a) (fun m => (T m).length) D
        hNeInf (fun m _ => hD m) with ⟨b, _, hbInf⟩
    rcases hbInf 0 with ⟨_, _, hne0, hbe0⟩
    have hab : a ≠ b := fun h => hne0 (hbe0.trans h.symm)
    -- Pick `hi > lo` among `{a, b}` so both `hi` and `lo` occur infinitely often.
    have hPairInf : ∃ hi lo, lo < hi ∧
        (∀ N, ∃ m, N ≤ m ∧ (T m).length = hi) ∧
        (∀ N, ∃ m, N ≤ m ∧ (T m).length = lo) := by
      rcases Nat.lt_trichotomy a b with hlt | heq | hgt
      · exact ⟨b, a, hlt,
          fun N => by rcases hbInf N with ⟨m, hm, _, heq⟩; exact ⟨m, hm, heq⟩,
          fun N => by rcases haInf N with ⟨m, hm, _, heq⟩; exact ⟨m, hm, heq⟩⟩
      · exact absurd heq hab
      · exact ⟨a, b, hgt,
          fun N => by rcases haInf N with ⟨m, hm, _, heq⟩; exact ⟨m, hm, heq⟩,
          fun N => by rcases hbInf N with ⟨m, hm, _, heq⟩; exact ⟨m, hm, heq⟩⟩
    rcases hPairInf with ⟨hi, lo, hlt, hHiInf, hLoInf⟩
    -- Greedily construct alternating `u 0 < v 0 < u 1 < v 1 < ...` with `T(u r).len = hi`, `T(v r).len = lo`.
    let pairSeq : Nat → Nat × Nat := fun r =>
      Nat.rec (motive := fun _ => Nat × Nat)
        (let u0 := Classical.choose (hHiInf 0)
         let v0 := Classical.choose (hLoInf (u0 + 1))
         (u0, v0))
        (fun _ prev =>
         let ur := Classical.choose (hHiInf (prev.2 + 1))
         let vr := Classical.choose (hLoInf (ur + 1))
         (ur, vr)) r
    let u : Nat → Nat := fun r => (pairSeq r).1
    let v : Nat → Nat := fun r => (pairSeq r).2
    have hAlt : Alternating u v := by
      intro r
      constructor
      · cases r with
        | zero =>
          change Classical.choose (hHiInf 0) < Classical.choose (hLoInf (Classical.choose (hHiInf 0) + 1))
          have h := (Classical.choose_spec (hLoInf (Classical.choose (hHiInf 0) + 1))).1; omega
        | succ r' =>
          change Classical.choose (hHiInf ((pairSeq r').2 + 1)) <
            Classical.choose (hLoInf (Classical.choose (hHiInf ((pairSeq r').2 + 1)) + 1))
          have h := (Classical.choose_spec (hLoInf (Classical.choose (hHiInf ((pairSeq r').2 + 1)) + 1))).1; omega
      · change (pairSeq r).2 < Classical.choose (hHiInf ((pairSeq r).2 + 1))
        have h := (Classical.choose_spec (hHiInf ((pairSeq r).2 + 1))).1; omega
    have huLen : ∀ r, (T (u r)).length = hi := by
      intro r; cases r with
      | zero => exact (Classical.choose_spec (hHiInf 0)).2
      | succ r' => exact (Classical.choose_spec (hHiInf ((pairSeq r').2 + 1))).2
    have hvLen : ∀ r, (T (v r)).length = lo := by
      intro r; cases r with
      | zero => exact (Classical.choose_spec (hLoInf (Classical.choose (hHiInf 0) + 1))).2
      | succ r' => exact (Classical.choose_spec (hLoInf (Classical.choose (hHiInf ((pairSeq r').2 + 1)) + 1))).2
    have hInfU : VecTendsToInf (fun r => T (u r)) := fun B => by
      rcases hInf B with ⟨N, hN⟩
      exact ⟨N, fun r hr => hN (u r) (Nat.le_trans hr (strictMono_le (alternating_step_u hAlt) r))⟩
    have hInfV : VecTendsToInf (fun r => T (v r)) := fun B => by
      rcases hInf B with ⟨N, hN⟩
      exact ⟨N, fun r hr => hN (v r) (Nat.le_trans hr (strictMono_le (alternating_step_v hAlt) r))⟩
    -- Apply BPT16 Lemma 2.2: since `lo < hi` for ALL `r`, some `g1 ≤ T ∘ u` is NOT an asymptotic mix of any `g2 ≤ T ∘ v`!
    have hNot := (bpt_lemma_2_2 (fun r => T (u r)) (fun r => T (v r))
        ⟨D, fun r => hD (u r)⟩ ⟨D, fun r => hD (v r)⟩ hInfU hInfV
        (fun r => hPos (u r)) (fun r => hPos (v r))).mp
        (fun N => ⟨N, Nat.le_refl N, by rw [huLen N, hvLen N]; exact hlt⟩)
    rcases hNot with ⟨g1, hg1Le, hNoG2⟩
    rcases hMixAll u v hAlt g1 hg1Le with ⟨g2, hg2Le, hmix⟩
    exact hNoG2 g2 hg2Le hmix
  · rintro ⟨d, N0, hN0⟩
    have hBdd : VecBddDim T :=
      ⟨max d (prefMax (fun m => (T m).length) N0), fun m => by
        by_cases hlt : m < N0
        · exact Nat.le_trans (le_prefMax (fun k => (T k).length) N0 m hlt) (Nat.le_max_right _ _)
        · have hm : (T m).length = d := hN0 m (by omega); rw [hm]; exact Nat.le_max_left _ _⟩
    refine ⟨hBdd, ?_⟩
    intro u v hAlt g1 hg1Le
    have hInfU : VecTendsToInf (fun r => T (u r)) := fun B => by
      rcases hInf B with ⟨N, hN⟩
      exact ⟨N, fun r hr => hN (u r) (Nat.le_trans hr (strictMono_le (alternating_step_u hAlt) r))⟩
    have hInfV : VecTendsToInf (fun r => T (v r)) := fun B => by
      rcases hInf B with ⟨N, hN⟩
      exact ⟨N, fun r hr => hN (v r) (Nat.le_trans hr (strictMono_le (alternating_step_v hAlt) r))⟩
    have hNotHigher : ¬ (∀ N, ∃ r, N ≤ r ∧ (T (v r)).length < (T (u r)).length) := by
      intro hh
      rcases hh N0 with ⟨r, hr, hlt⟩
      have hu : (T (u r)).length = d := hN0 (u r) (Nat.le_trans hr (strictMono_le (alternating_step_u hAlt) r))
      have hv : (T (v r)).length = d := hN0 (v r) (Nat.le_trans hr (strictMono_le (alternating_step_v hAlt) r))
      omega
    have hAllMix := mt (bpt_lemma_2_2 (fun r => T (u r)) (fun r => T (v r))
        ⟨hBdd.choose, fun r => hBdd.choose_spec (u r)⟩
        ⟨hBdd.choose, fun r => hBdd.choose_spec (v r)⟩
        hInfU hInfV (fun r => hPos (u r)) (fun r => hPos (v r))).mpr hNotHigher
    exact Classical.byContradiction fun hno =>
      hAllMix ⟨g1, hg1Le, fun g2 hg2 hmix => hno ⟨g2, hg2, hmix⟩⟩

/-! ## 3. Minsky Machines, Depth-4 Tree Words, 3-State View 2 Automaton, & All 9 Fixed Views -/

/-- Transition of a 2-counter Minsky machine. -/
structure MinskyTrans where
  src : Nat
  op  : MinskyOp
  dst : Nat
  deriving DecidableEq

/-- A normalized 2-counter Minsky machine (`qInit ≠ qAcc`). -/
structure MinskyMachine where
  qInit : Nat
  qAcc  : Nat
  trans : List MinskyTrans

/-- Valid halting run of `M`: finite non-empty sequence of `(state, c1, c2)` configurations
    starting at `(qInit, 0, 0)`, ending at `(qAcc, _, _)`, obeying `M.trans` at each step. -/
def MinskyMachine.ValidRun (M : MinskyMachine) (run : List (Nat × Nat × Nat)) : Prop :=
  0 < run.length ∧
  (∀ h0 : 0 < run.length, run[0]'h0 = (M.qInit, 0, 0)) ∧
  (∀ hl : run.length - 1 < run.length, (run[run.length - 1]'hl).1 = M.qAcc) ∧
  ∀ j (hj : j + 1 < run.length),
    ∃ tIdx : Fin M.trans.length,
      let tr := M.trans[tIdx.val]
      (run[j]'(by omega)).1 = tr.src ∧
      (run[j + 1]).1 = tr.dst ∧
      tr.op.Step (run[j]'(by omega)).2 (run[j + 1]).2

def MinskyMachine.Halts (M : MinskyMachine) : Prop :=
  ∃ run, M.ValidRun run

/-- Depth-2 label in `Γ_M`: `none = ⊥`, `some none = acc`, `some (some i) = δ_i ∈ Δ_M`. -/
abbrev D2Label (M : MinskyMachine) := Option (Option (Fin M.trans.length))

/-- Finite alphabet `Γ_M` of presentation `P_M` (Appendix B.1). -/
inductive WordSym (M : MinskyMachine) where
  | d1
  | d2 (lbl : D2Label M)
  | d3
  | d4
  | bit (b : Bool)
  deriving DecidableEq

/-- Universe `U_M = Γ_M^ω`. -/
abbrev OmegaWord (M : MinskyMachine) := Nat → WordSym M

def isBitWord {M : MinskyMachine} (X : OmegaWord M) : Prop :=
  ∀ t, X t = .bit false ∨ X t = .bit true

def toBoolWord {M : MinskyMachine} (X : OmegaWord M) (t : Nat) : Bool :=
  match X t with
  | .bit true => true
  | _ => false

def ofBoolWord {M : MinskyMachine} (b : Nat → Bool) : OmegaWord M :=
  fun t => .bit (b t)

theorem ofBoolWord_isBit {M : MinskyMachine} (b : Nat → Bool) : isBitWord (M := M) (ofBoolWord b) :=
  fun t => by cases b t <;> simp [ofBoolWord]

theorem toBoolWord_ofBoolWord {M : MinskyMachine} (b : Nat → Bool) :
    toBoolWord (M := M) (ofBoolWord b) = b := by
  funext t; dsimp only [toBoolWord, ofBoolWord]; cases b t <;> rfl

theorem ofBoolWord_toBoolWord {M : MinskyMachine} {X : OmegaWord M} (h : isBitWord X) :
    ofBoolWord (toBoolWord X) = X := by
  funext t
  rcases h t with h0 | h1
  · dsimp only [ofBoolWord, toBoolWord]; rw [h0]
  · dsimp only [ofBoolWord, toBoolWord]; rw [h1]

def isD1 {M : MinskyMachine} : WordSym M → Bool | .d1 => true | _ => false
def isD2 {M : MinskyMachine} : WordSym M → Bool | .d2 _ => true | _ => false
def isD3 {M : MinskyMachine} : WordSym M → Bool | .d3 => true | _ => false
def isD4 {M : MinskyMachine} : WordSym M → Bool | .d4 => true | _ => false

def isTreeSym {M : MinskyMachine} : WordSym M → Bool
  | .d1 | .d2 _ | .d3 | .d4 => true
  | .bit _ => false

/-- Exact `R_tree4(w)` predicate (Appendix B.1):
    `w` is a well-formed pre-order depth-4 tree word starting at `(1, ⊥)`, with infinitely many
    `(1, ⊥)` blocks, each having an even number `≥ 4` of depth-2 children (`d2`), each `d2` having
    `≥ 1` depth-3 children (`d3`), each `d3` having `≥ 1` depth-4 leaves (`d4`), and odd 1-indexed
    (0-indexed even) `d2` children carrying `some _` labels while even 1-indexed (0-indexed odd)
    carry `none`. -/
def RTree4 {M : MinskyMachine} (w : OmegaWord M) : Prop :=
  (∀ t, isTreeSym (w t) = true) ∧
  w 0 = .d1 ∧
  (∀ N, ∃ t, N ≤ t ∧ w t = .d1) ∧
  -- Pre-order structure: `d1 → d2`, `d2 → d3`, `d3 → d4`, `d4 → any tree sym`
  (∀ t, (w t = .d1 → isD2 (w (t + 1)) = true) ∧
        (isD2 (w t) = true → w (t + 1) = .d3) ∧
        (w t = .d3 → w (t + 1) = .d4)) ∧
  -- Every depth-1 block `[m k, m (k+1))` has even `≥ 4` `d2` children with matching label parity
  ∃ m, SelStarts (fun t => isD1 (w t)) m ∧
    ∀ k,
      let cnt := countTrue (fun t => isD2 (w t)) (m k) (m (k + 1))
      4 ≤ cnt ∧ cnt % 2 = 0 ∧
      ∀ j (_hj : j < cnt),
        let p := nthTrueLen (fun t => isD2 (w t)) (m k) (m (k + 1) - m k) j
        (j % 2 = 0 → ∃ l, w p = .d2 (some l)) ∧
        (j % 2 = 1 → w p = .d2 none)

/-- `R_oneD2(w, X)`: `w` satisfies `RTree4` and `X` is a bit-word marking a unique `.d2` child
    inside every depth-1 block of `w` (and `false` elsewhere). -/
def ROneD2 {M : MinskyMachine} (w X : OmegaWord M) : Prop :=
  RTree4 w ∧ isBitWord X ∧
  (∀ t, toBoolWord X t = true → isD2 (w t) = true) ∧
  ∀ m, SelStarts (fun t => isD1 (w t)) m →
    ∀ k, HasUniqueInA (fun t => isD2 (w t)) (toBoolWord X) (m k) (m (k + 1))

/-! ### Explicit 3-State View 2 Automaton (`flat(X^←)`, Appendix B.2) -/

/-- Exact 3-state tracker for View 2 (`flat(X^←)`): `beforeX → inX → afterX`, reset at `.d1`. -/
inductive View2State where
  | beforeX | inX | afterX
  deriving DecidableEq

/-- Transition of the 3-state View 2 tracker on reading `(w t, X t)` AFTER emitting markers at `t`. -/
def view2Next {M : MinskyMachine} (st : View2State) (sym : WordSym M) (xBit : Bool) : View2State :=
  match sym with
  | .d1 => .beforeX
  | .d2 _ =>
    match st with
    | .beforeX => if xBit then .inX else .beforeX
    | .inX => .afterX
    | .afterX => .afterX
  | _ => st

/-- State of the 3-state View 2 tracker IMMEDIATELY BEFORE reading position `t`. -/
def view2StateAt {M : MinskyMachine} (w X : OmegaWord M) : Nat → View2State
  | 0 => .beforeX
  | t + 1 => view2Next (view2StateAt w X t) (w t) (toBoolWord X t)

/-- Output markers `(M_2, D_2, L_2)` of the 3-state View 2 automaton! -/
def view2M {M : MinskyMachine} (w : OmegaWord M) (t : Nat) : Bool := isD1 (w t)

def view2D {M : MinskyMachine} (w X : OmegaWord M) (t : Nat) : Bool :=
  isD2 (w t) && (view2StateAt w X t == .beforeX)

def view2L {M : MinskyMachine} (w X : OmegaWord M) (t : Nat) : Bool :=
  isD4 (w t) && (view2StateAt w X t == .beforeX || view2StateAt w X t == .inX)

/-- **Exact Correctness of the 3-State View 2 Automaton (Appendix B.2)**:
    Inside every depth-1 block `[m k, m (k + 1))` where `X` marks unique `d2` child at `t_k`
    (with next `d2`-sibling or block-end at `nextPos` in `(t_k, m (k + 1)]`):
    - for `m k < t ≤ t_k`, `view2StateAt w X t = .beforeX` (so ALL `d2` children in `[m k, t_k]`
      INCLUDING `t_k` itself have `view2D = true`, and their leaves have `view2L = true`);
    - for `t_k < t ≤ nextPos`, `view2StateAt w X t = .inX` (so ALL `d4` leaves of `X` strictly
      between `t_k` and `nextPos` have `view2L = true`!);
    - for `nextPos < t ≤ m (k + 1)`, `view2StateAt w X t = .afterX` (so NO `d2` right sibling
      after `t_k` and NO leaf after `nextPos` is marked!). -/
theorem view2_exact {M : MinskyMachine} {w X : OmegaWord M}
    {m : Nat → Nat} (hm : SelStarts (fun t => isD1 (w t)) m)
    (k : Nat) (tk : Nat) (htk1 : m k < tk) (htk2 : tk < m (k + 1))
    (hD2tk : isD2 (w tk) = true) (hXtk : toBoolWord X tk = true)
    (hXuniq : ∀ q, m k ≤ q → q < m (k + 1) → toBoolWord X q = true → q = tk)
    (nextPos : Nat) (hnp1 : tk < nextPos) (hnp2 : nextPos ≤ m (k + 1))
    (hNoD2Between : ∀ q, tk < q → q < nextPos → isD2 (w q) = false)
    (hNextIsD2OrEnd : nextPos = m (k + 1) ∨ isD2 (w nextPos) = true) :
    (∀ t, m k < t → t ≤ tk → view2StateAt w X t = .beforeX) ∧
    (∀ t, tk < t → t ≤ nextPos → view2StateAt w X t = .inX) ∧
    (∀ t, nextPos < t → t ≤ m (k + 1) → view2StateAt w X t = .afterX) := by
  have hNotD1 : ∀ q, m k < q → q < m (k + 1) → isD1 (w q) = false := by
    intro q h1 h2
    cases hd : isD1 (w q)
    · rfl
    · rcases (hm.2 q).mp hd with ⟨j, rfl⟩
      rcases Nat.lt_trichotomy j k with hlt | heq | hgt
      · have := selStarts_strictMono hm j k hlt; omega
      · subst heq; omega
      · have := selStarts_mono hm (k + 1) j (by omega); omega
  have hPre : ∀ t, m k < t → t ≤ tk → view2StateAt w X t = .beforeX := by
    intro t
    induction t with
    | zero => intro h1 _; omega
    | succ t' ih =>
      intro h1 h2
      by_cases heq : t' = m k
      · subst heq
        have hd1 : w (m k) = .d1 := by
          have := (hm.2 (m k)).mpr ⟨k, rfl⟩
          cases hw : w (m k) <;> simp [hw, isD1] at this ⊢
        simp [view2StateAt, view2Next, hd1]
      · have hst := ih (by omega) (by omega)
        have hnd1 := hNotD1 t' (by omega) (by omega)
        have hnx : toBoolWord X t' = false := by
          cases hx : toBoolWord X t'
          · rfl
          · have := hXuniq t' (by omega) (by omega) hx; omega
        dsimp only [view2StateAt]; rw [hst]
        cases hw : w t' <;> simp [hw, isD1] at hnd1 <;> simp [view2Next, hnx]
  have hMid : ∀ t, tk < t → t ≤ nextPos → view2StateAt w X t = .inX := by
    intro t
    induction t with
    | zero => intro h1 _; omega
    | succ t' ih =>
      intro h1 h2
      by_cases heq : t' = tk
      · rw [heq]; have hst := hPre tk htk1 (Nat.le_refl tk)
        dsimp only [view2StateAt]; rw [hst]
        cases hw : w tk <;> simp [hw, isD2] at hD2tk <;> simp [view2Next, hXtk]
      · have hst := ih (by omega) (by omega)
        have hnd1 := hNotD1 t' (by omega) (by omega)
        have hnd2 := hNoD2Between t' (by omega) (by omega)
        dsimp only [view2StateAt]; rw [hst]
        cases hw : w t' <;> simp [hw, isD1, isD2] at hnd1 hnd2 <;> simp [view2Next]
  have hPost : ∀ t, nextPos < t → t ≤ m (k + 1) → view2StateAt w X t = .afterX := by
    intro t
    induction t with
    | zero => intro h1 _; omega
    | succ t' ih =>
      intro h1 h2
      by_cases heq : t' = nextPos
      · rw [heq]; have hst := hMid nextPos hnp1 (Nat.le_refl nextPos)
        dsimp only [view2StateAt]; rw [hst]
        rcases hNextIsD2OrEnd with hend | hd2
        · omega
        · cases hw : w nextPos <;> simp [hw, isD2] at hd2 <;> simp [view2Next]
      · have hst := ih (by omega) (by omega)
        have hnd1 := hNotD1 t' (by omega) (by omega)
        dsimp only [view2StateAt]; rw [hst]
        cases hw : w t' <;> simp [hw, isD1] at hnd1 <;> simp [view2Next]
  exact ⟨hPre, hMid, hPost⟩

/-! ## 4. Sparse-`Z` Truncated Unbounding Kernel, All 9 Fixed Views, and Exact `AlmostConst` Bridge -/

/-- Auxiliary `countTrueLen` / `nthTrueLen` lemmas (right-recursive, matching `OmegaRamseyUndec.lean`). -/
theorem countTrueLen_congr (A B : Nat → Bool) (lo : Nat) :
    ∀ n, (∀ t, lo ≤ t → t < lo + n → A t = B t) → countTrueLen A lo n = countTrueLen B lo n
  | 0, _ => rfl
  | n + 1, h => by
    dsimp only [countTrueLen]
    rw [countTrueLen_congr A B lo n (fun t h1 h2 => h t h1 (by omega)),
        h (lo + n) (by omega) (by omega)]

theorem countTrueLen_le_of_imp (A B : Nat → Bool) (lo : Nat) :
    ∀ n, (∀ t, lo ≤ t → t < lo + n → A t = true → B t = true) →
      countTrueLen A lo n ≤ countTrueLen B lo n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => by
    have ih := countTrueLen_le_of_imp A B lo n (fun t h1 h2 => h t h1 (by omega))
    dsimp only [countTrueLen]
    cases hA : A (lo + n)
    · cases B (lo + n) <;> simp <;> omega
    · have hB := h (lo + n) (by omega) (by omega) hA
      rw [hB]; simp; omega

theorem countTrueLen_zero_of_false (A : Nat → Bool) (lo : Nat) :
    ∀ n, (∀ t, lo ≤ t → t < lo + n → A t = false) → countTrueLen A lo n = 0
  | 0, _ => rfl
  | n + 1, h => by
    dsimp only [countTrueLen]
    rw [countTrueLen_zero_of_false A lo n (fun t h1 h2 => h t h1 (by omega)),
        h (lo + n) (by omega) (by omega)]
    rfl

theorem exists_nthTrueLen_of_true (A : Nat → Bool) :
    ∀ (n lo p : Nat), lo ≤ p → p < lo + n → A p = true →
      ∃ r, r < countTrueLen A lo n ∧ nthTrueLen A lo n r = p
  | 0, _, _, h1, h2, _ => by omega
  | n + 1, lo, p, h1, h2, hAp => by
    dsimp only [countTrueLen, nthTrueLen]
    by_cases heq : p = lo + n
    · subst heq
      rw [hAp]; simp only [↓reduceIte]
      refine ⟨countTrueLen A lo n, by omega, ?_⟩
      rw [ite_eq_right (Nat.lt_irrefl _)]
    · rcases exists_nthTrueLen_of_true A n lo p h1 (by omega) hAp with ⟨r, hr, hnth⟩
      refine ⟨r, ?_, ?_⟩
      · cases A (lo + n) <;> simp <;> omega
      · rw [ite_eq_left hr]; exact hnth

theorem countTrueLen_first_k (A : Nat → Bool) :
    ∀ (n lo k : Nat), k ≤ countTrueLen A lo n →
      countTrueLen (fun t => A t && decide (∃ r, r < k ∧ nthTrueLen A lo n r = t)) lo n = k
  | 0, lo, k, hk => by
    dsimp only [countTrueLen] at hk ⊢; omega
  | n + 1, lo, k, hk => by
    dsimp only [countTrueLen] at hk ⊢
    by_cases hkLe : k ≤ countTrueLen A lo n
    · have hEndFalse : (A (lo + n) && decide (∃ r, r < k ∧ nthTrueLen A lo (n + 1) r = lo + n)) = false := by
        cases hAn : A (lo + n)
        · rfl
        · simp only [Bool.true_and, decide_eq_false_iff_not]
          rintro ⟨r, hr, hnth⟩
          have hr' : r < countTrueLen A lo n := Nat.lt_of_lt_of_le hr hkLe
          dsimp only [nthTrueLen] at hnth; rw [ite_eq_left hr'] at hnth
          have hsp := nthTrueLen_spec A lo n r hr'
          omega
      simp only [hEndFalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hcongr : countTrueLen (fun t => A t && decide (∃ r, r < k ∧ nthTrueLen A lo (n + 1) r = t)) lo n =
          countTrueLen (fun t => A t && decide (∃ r, r < k ∧ nthTrueLen A lo n r = t)) lo n := by
        apply countTrueLen_congr; intro t _ _
        congr 1; apply decide_eq_decide.mpr
        constructor
        · rintro ⟨r, hr, hnth⟩
          have hr' : r < countTrueLen A lo n := Nat.lt_of_lt_of_le hr hkLe
          dsimp only [nthTrueLen] at hnth; rw [ite_eq_left hr'] at hnth
          exact ⟨r, hr, hnth⟩
        · rintro ⟨r, hr, hnth⟩
          have hr' : r < countTrueLen A lo n := Nat.lt_of_lt_of_le hr hkLe
          exact ⟨r, hr, by dsimp only [nthTrueLen]; rw [ite_eq_left hr']; exact hnth⟩
      rw [hcongr, countTrueLen_first_k A n lo k hkLe]
    · -- `k = countTrueLen A lo n + 1` and `A (lo + n) = true`!
      have hAn : A (lo + n) = true := by
        cases h : A (lo + n)
        · rw [h] at hk; simp at hk; omega
        · rfl
      rw [hAn] at hk; simp only [↓reduceIte] at hk
      have hkEq : k = countTrueLen A lo n + 1 := by omega
      have hEndTrue : (A (lo + n) && decide (∃ r, r < k ∧ nthTrueLen A lo (n + 1) r = lo + n)) = true := by
        rw [hAn]; simp only [Bool.true_and, decide_eq_true_eq]
        refine ⟨countTrueLen A lo n, by omega, ?_⟩
        dsimp only [nthTrueLen]; rw [ite_eq_right (Nat.lt_irrefl _)]
      simp only [hEndTrue, ↓reduceIte]
      have hcongr : countTrueLen (fun t => A t && decide (∃ r, r < k ∧ nthTrueLen A lo (n + 1) r = t)) lo n =
          countTrueLen (fun t => A t && decide (∃ r, r < countTrueLen A lo n ∧ nthTrueLen A lo n r = t)) lo n := by
        apply countTrueLen_congr; intro t ht1 ht2
        congr 1; apply decide_eq_decide.mpr
        constructor
        · rintro ⟨r, hr, hnth⟩
          dsimp only [nthTrueLen] at hnth
          by_cases hlt : r < countTrueLen A lo n
          · rw [ite_eq_left hlt] at hnth; exact ⟨r, hlt, hnth⟩
          · rw [ite_eq_right hlt] at hnth; omega
        · rintro ⟨r, hr, hnth⟩
          exact ⟨r, by omega, by dsimp only [nthTrueLen]; rw [ite_eq_left hr]; exact hnth⟩
      rw [hcongr, countTrueLen_first_k A n lo (countTrueLen A lo n) (Nat.le_refl _)]; omega

/-- Latest position `s ≤ t` where `P s = true` (deterministic 1-pass state). -/
def latestTrue (P : Nat → Bool) : Nat → Option Nat
  | 0 => if P 0 then some 0 else none
  | t + 1 => if P (t + 1) then some (t + 1) else latestTrue P t

theorem latestTrue_eq_some_iff (P : Nat → Bool) :
    ∀ t s, latestTrue P t = some s ↔ s ≤ t ∧ P s = true ∧ ∀ q, s < q → q ≤ t → P q = false
  | 0, s => by
    dsimp only [latestTrue]
    cases h0 : P 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; exact nomatch h
      · rintro ⟨hle, hPs, _⟩
        have hs0 : s = 0 := by omega
        rw [hs0, h0] at hPs; exact nomatch hPs
    · simp only [↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨Nat.le_refl 0, h0, fun _ h1 h2 => by omega⟩
      · rintro ⟨hle, _, _⟩; omega
  | t + 1, s => by
    dsimp only [latestTrue]
    cases ht : P (t + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [latestTrue_eq_some_iff P t s]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by omega, h2, fun q hq1 hq2 => ?_⟩
        by_cases heq : q = t + 1
        · rw [heq]; exact ht
        · exact h3 q hq1 (by omega)
      · rintro ⟨h1, h2, h3⟩
        have hne : s ≠ t + 1 := fun h => by rw [h, ht] at h2; exact nomatch h2
        exact ⟨by omega, h2, fun q hq1 hq2 => h3 q hq1 (by omega)⟩
    · simp only [↓reduceIte, Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨Nat.le_refl _, ht, fun _ h1 h2 => by omega⟩
      · rintro ⟨h1, _, h3⟩
        by_cases heq : s = t + 1
        · exact heq.symm
        · have := h3 (t + 1) (by omega) (Nat.le_refl _); rw [ht] at this; exact nomatch this

/-- Sparse-`Z` block guard: `true` at `t` iff the latest `M_v`-marker `m_k ≤ t` has `Z m_k = true`
    (truncating strictly at the next `M_v` marker `m_{k+1}`, NEVER crossing into unselected blocks!). -/
def inZBlock (Mv Z : Nat → Bool) (t : Nat) : Bool :=
  match latestTrue Mv t with
  | some mk => Z mk
  | none => false

/-- Exact 1-bit `inC` flag (Appendix B.2): `true` at `t` iff the latest `M_v ∨ D_v` marker `≤ t`
    is a `D_v`-marker marked by `C`. -/
def inCSubtree (Mv Dv C : Nat → Bool) (t : Nat) : Bool :=
  match latestTrue (fun s => Mv s || Dv s) t with
  | some dk => Dv dk && C dk
  | none => false

/-- Effective target leaf set `A_eff(t) := inZBlock ∧ inCSubtree ∧ L_v ∧ G` for sparse-`Z` `R_{lim,v}^{sel}`. -/
def effTarget (Mv Dv Lv Z G C : Nat → Bool) (t : Nat) : Bool :=
  inZBlock Mv Z t && inCSubtree Mv Dv C t && Lv t && G t

/-- Structural invariant shared by ALL 9 fixed views `(M_v, D_v, L_v)` on valid blocks:
    `M_v` has `SelStarts M_v m`, `M_v, D_v, L_v` are pairwise disjoint, `D_v, L_v` lie strictly
    after `m 0`, every block has `≥ 1` `D_v`-child, and every `L_v` leaf has a `D_v`-ancestor in its block. -/
structure ViewWellStructured (Mv Dv Lv : Nat → Bool) (m : Nat → Nat) : Prop where
  starts : SelStarts Mv m
  disjMD : ∀ t, Mv t = true → Dv t = false
  disjML : ∀ t, Mv t = true → Lv t = false
  disjDL : ∀ t, Dv t = true → Lv t = false
  dAfter0 : ∀ t, Dv t = true → m 0 < t
  lAfterD : ∀ t, Lv t = true → ∃ d, latestTrue (fun s => Mv s || Dv s) t = some d ∧ Dv d = true
  posDeg : ∀ k, 0 < countTrue Dv (m k) (m (k + 1))

/-- Position of the `j`-th `D_v`-child inside block `[m k, m (k + 1))`. -/
def d2Pos (m : Nat → Nat) (Dv : Nat → Bool) (k j : Nat) : Nat :=
  nthTrueLen Dv (m k) (m (k + 1) - m k) j

/-- Right endpoint of the `j`-th `D_v`-subtree inside block `[m k, m (k + 1))`. -/
def d2End (m : Nat → Nat) (Dv : Nat → Bool) (k j : Nat) : Nat :=
  if j + 1 < countTrue Dv (m k) (m (k + 1)) then d2Pos m Dv k (j + 1) else m (k + 1)

/-- Number of `L_v`-leaves under the `j`-th `D_v`-child of block `k`. -/
def childLeafCount (m : Nat → Nat) (Dv Lv : Nat → Bool) (k j : Nat) : Nat :=
  countTrue Lv (d2Pos m Dv k j) (d2End m Dv k j)

/-- Exact depth-3 tree vector sequence `T : Nat → List Nat` extracted from view `(M_v, D_v, L_v)`. -/
def viewTreeSeq (m : Nat → Nat) (Dv Lv : Nat → Bool) : VecSeq :=
  fun k => (List.finRange (countTrue Dv (m k) (m (k + 1)))).map fun j => childLeafCount m Dv Lv k j.val

theorem inZBlock_inside {Mv Z : Nat → Bool} {m : Nat → Nat} (hm : SelStarts Mv m)
    (k t : Nat) (h1 : m k ≤ t) (h2 : t < m (k + 1)) :
    inZBlock Mv Z t = Z (m k) := by
  have hlat : latestTrue Mv t = some (m k) := by
    rw [latestTrue_eq_some_iff]
    refine ⟨h1, (hm.2 (m k)).mpr ⟨k, rfl⟩, fun q hq1 hq2 => ?_⟩
    cases hMq : Mv q
    · rfl
    · rcases (hm.2 q).mp hMq with ⟨j, rfl⟩
      rcases Nat.lt_trichotomy j k with hlt | heq | hgt
      · have := selStarts_strictMono hm j k hlt; omega
      · subst heq; omega
      · have := selStarts_mono hm (k + 1) j (by omega); omega
  dsimp only [inZBlock]; rw [hlat]

theorem d2Pos_bounds {Mv Dv Lv : Nat → Bool} {m : Nat → Nat}
    (hW : ViewWellStructured Mv Dv Lv m) (k j : Nat)
    (hj : j < countTrue Dv (m k) (m (k + 1))) :
    m k < d2Pos m Dv k j ∧ d2Pos m Dv k j < m (k + 1) ∧ Dv (d2Pos m Dv k j) = true := by
  have hlt := hW.starts.1 k
  have hsp := nthTrueLen_spec Dv (m k) (m (k + 1) - m k) j hj
  have hne : d2Pos m Dv k j ≠ m k := by
    intro heq
    have hM : Mv (m k) = true := (hW.starts.2 (m k)).mpr ⟨k, rfl⟩
    have hD : Dv (m k) = false := hW.disjMD (m k) hM
    dsimp only [d2Pos] at heq; rw [← heq] at hD; rw [hsp.2.2] at hD; exact nomatch hD
  exact ⟨by dsimp only [d2Pos] at *; omega, by dsimp only [d2Pos] at *; omega, hsp.2.2⟩

theorem d2Pos_no_D_between {Mv Dv Lv : Nat → Bool} {m : Nat → Nat}
    (hW : ViewWellStructured Mv Dv Lv m) (k j : Nat)
    (hj : j < countTrue Dv (m k) (m (k + 1))) :
    ∀ q, d2Pos m Dv k j < q → q < d2End m Dv k j → Dv q = false := by
  intro q hq1 hq2
  have hlt := hW.starts.1 k
  have hbd := d2Pos_bounds hW k j hj
  have hqlt : q < m (k + 1) := by
    dsimp only [d2End] at hq2
    split at hq2
    · rename_i hj1; have := d2Pos_bounds hW k (j + 1) hj1; omega
    · omega
  cases hDq : Dv q
  · rfl
  · rcases exists_nthTrueLen_of_true Dv (m (k + 1) - m k) (m k) q (by omega) (by omega) hDq with
      ⟨r, hr, hrEq⟩
    have hjlt : j < r := by
      apply Classical.byContradiction; intro hle
      by_cases heq : r = j
      · subst heq; dsimp only [d2Pos] at hq1; omega
      · have := nthTrueLen_strictMono Dv (m k) (m (k + 1) - m k) (by omega : r < j) hj
        dsimp only [d2Pos] at hq1; omega
    have hj1 : j + 1 < countTrue Dv (m k) (m (k + 1)) := by
      dsimp only [countTrue] at *; omega
    dsimp only [d2End] at hq2; rw [ite_eq_left hj1] at hq2
    by_cases hre : r = j + 1
    · subst hre; dsimp only [d2Pos] at hq2; omega
    · have := nthTrueLen_strictMono Dv (m k) (m (k + 1) - m k) (by omega : j + 1 < r) hr
      dsimp only [d2Pos] at hq2; omega

theorem inCSubtree_exact {Mv Dv Lv C : Nat → Bool} {m : Nat → Nat}
    (hW : ViewWellStructured Mv Dv Lv m) (k j : Nat)
    (hj : j < countTrue Dv (m k) (m (k + 1)))
    (hCuniq : HasUniqueInA Dv C (m k) (m (k + 1)))
    (hCat : C (d2Pos m Dv k j) = true) :
    ∀ t, m k ≤ t → t < m (k + 1) →
      (inCSubtree Mv Dv C t = true ↔ d2Pos m Dv k j ≤ t ∧ t < d2End m Dv k j) := by
  have hbd := d2Pos_bounds hW k j hj
  have hEndLe : d2End m Dv k j ≤ m (k + 1) := by
    dsimp only [d2End]; split
    · rename_i hj1; exact Nat.le_of_lt (d2Pos_bounds hW k (j + 1) hj1).2.1
    · exact Nat.le_refl _
  have hCeq : ∀ q, m k ≤ q → q < m (k + 1) → C q = true → q = d2Pos m Dv k j := by
    rcases hCuniq with ⟨p0, hp1, hp2, _, hCp0, huniq⟩
    have hp0Eq : d2Pos m Dv k j = p0 := huniq (d2Pos m Dv k j) (by omega) hbd.2.1 hCat
    intro q hq1 hq2 hCq; rw [hp0Eq]; exact huniq q hq1 hq2 hCq
  have hNoM : ∀ q, m k < q → q < m (k + 1) → Mv q = false := by
    intro q h1 h2; cases hMq : Mv q; rfl
    rcases (hW.starts.2 q).mp hMq with ⟨r, rfl⟩
    rcases Nat.lt_trichotomy r k with hlt | heq | hgt
    · have := selStarts_strictMono hW.starts r k hlt; omega
    · subst heq; omega
    · have := selStarts_mono hW.starts (k + 1) r (by omega); omega
  intro t ht1 ht2
  constructor
  · intro hin
    dsimp only [inCSubtree] at hin
    cases hlat : latestTrue (fun s => Mv s || Dv s) t with
    | none => rw [hlat] at hin; exact nomatch hin
    | some dk =>
      rw [hlat] at hin
      simp only [Bool.and_eq_true] at hin
      rcases (latestTrue_eq_some_iff _ t dk).mp hlat with ⟨hdkLe, _, hnoAfter⟩
      have hdkGe : m k ≤ dk := by
        apply Classical.byContradiction; intro hlt
        have hMmk : (Mv (m k) || Dv (m k)) = true := by
          rw [(hW.starts.2 (m k)).mpr ⟨k, rfl⟩]; rfl
        have := hnoAfter (m k) (by omega) ht1; rw [hMmk] at this; exact nomatch this
      have hdkEq : dk = d2Pos m Dv k j := hCeq dk hdkGe (by omega) hin.2
      subst hdkEq
      refine ⟨hdkLe, Classical.byContradiction fun hge => ?_⟩
      dsimp only [d2End] at hge
      split at hge
      · rename_i hj1
        have hbd1 := d2Pos_bounds hW k (j + 1) hj1
        have hlt1 := nthTrueLen_strictMono Dv (m k) (m (k + 1) - m k) (Nat.lt_succ_self j) hj1
        have hD1 : (Mv (d2Pos m Dv k (j + 1)) || Dv (d2Pos m Dv k (j + 1))) = true := by
          rw [hbd1.2.2]; simp
        have := hnoAfter (d2Pos m Dv k (j + 1)) hlt1 (by omega)
        rw [hD1] at this; exact nomatch this
      · omega
  · rintro ⟨htGe, htLt⟩
    have hlat : latestTrue (fun s => Mv s || Dv s) t = some (d2Pos m Dv k j) := by
      rw [latestTrue_eq_some_iff]
      refine ⟨htGe, by rw [hbd.2.2]; simp, fun q hq1 hq2 => ?_⟩
      have hMq := hNoM q (by omega) (by omega)
      have hDq := d2Pos_no_D_between hW k j hj q hq1 (by omega)
      simp [hMq, hDq]
    dsimp only [inCSubtree]; rw [hlat]; dsimp only; rw [hbd.2.2, hCat]; rfl

/-- Exact slice count of `effTarget` inside block `k` when `C` marks `j`-th `D_v`-child:
    equals `|G ∩ L_v ∩ [d2Pos k j, d2End k j)|` if `Z (m k) = true`, and `0` if `Z (m k) = false`! -/
theorem countTrue_effTarget_block {Mv Dv Lv Z G C : Nat → Bool} {m : Nat → Nat}
    (hW : ViewWellStructured Mv Dv Lv m) (k j : Nat)
    (hj : j < countTrue Dv (m k) (m (k + 1)))
    (hCuniq : HasUniqueInA Dv C (m k) (m (k + 1)))
    (hCat : C (d2Pos m Dv k j) = true) :
    countTrue (effTarget Mv Dv Lv Z G C) (m k) (m (k + 1)) =
      if Z (m k) = true then countTrue (fun t => Lv t && G t) (d2Pos m Dv k j) (d2End m Dv k j)
      else 0 := by
  have hlt := hW.starts.1 k
  have hbd := d2Pos_bounds hW k j hj
  have hEndGe : d2Pos m Dv k j ≤ d2End m Dv k j := by
    dsimp only [d2End]; split
    · rename_i hj1
      exact Nat.le_of_lt (nthTrueLen_strictMono Dv (m k) (m (k + 1) - m k) (Nat.lt_succ_self j) hj1)
    · exact Nat.le_of_lt hbd.2.1
  have hEndLe : d2End m Dv k j ≤ m (k + 1) := by
    dsimp only [d2End]; split
    · rename_i hj1; exact Nat.le_of_lt (d2Pos_bounds hW k (j + 1) hj1).2.1
    · exact Nat.le_refl _
  by_cases hZk : Z (m k) = true
  · rw [ite_eq_left hZk]
    dsimp only [countTrue]
    have hsplit1 : m (k + 1) - m k = (d2Pos m Dv k j - m k) + (m (k + 1) - d2Pos m Dv k j) := by omega
    have hsplit2 : m (k + 1) - d2Pos m Dv k j = (d2End m Dv k j - d2Pos m Dv k j) + (m (k + 1) - d2End m Dv k j) := by omega
    rw [hsplit1, countTrueLen_add]
    have hadd1 : m k + (d2Pos m Dv k j - m k) = d2Pos m Dv k j := by omega
    rw [hadd1, hsplit2, countTrueLen_add]
    have hadd2 : d2Pos m Dv k j + (d2End m Dv k j - d2Pos m Dv k j) = d2End m Dv k j := by omega
    rw [hadd2]
    have hpre0 : countTrueLen (effTarget Mv Dv Lv Z G C) (m k) (d2Pos m Dv k j - m k) = 0 := by
      apply countTrueLen_zero_of_false
      intro t ht1 ht2
      have hnotC : inCSubtree Mv Dv C t = false := by
        cases h : inCSubtree Mv Dv C t; rfl
        have := (inCSubtree_exact hW k j hj hCuniq hCat t ht1 (by omega)).mp h; omega
      simp [effTarget, hnotC]
    have hpost0 : countTrueLen (effTarget Mv Dv Lv Z G C) (d2End m Dv k j) (m (k + 1) - d2End m Dv k j) = 0 := by
      apply countTrueLen_zero_of_false
      intro t ht1 ht2
      have hnotC : inCSubtree Mv Dv C t = false := by
        cases h : inCSubtree Mv Dv C t; rfl
        have := (inCSubtree_exact hW k j hj hCuniq hCat t (by omega) (by omega)).mp h; omega
      simp [effTarget, hnotC]
    have hmid : countTrueLen (effTarget Mv Dv Lv Z G C) (d2Pos m Dv k j) (d2End m Dv k j - d2Pos m Dv k j) =
        countTrueLen (fun t => Lv t && G t) (d2Pos m Dv k j) (d2End m Dv k j - d2Pos m Dv k j) := by
      apply countTrueLen_congr
      intro t ht1 ht2
      have hz := inZBlock_inside (Z := Z) hW.starts k t (by omega) (by omega)
      have hc := (inCSubtree_exact hW k j hj hCuniq hCat t (by omega) (by omega)).mpr ⟨ht1, by omega⟩
      simp [effTarget, hz, hZk, hc]
    rw [hpre0, hmid, hpost0]; omega
  · rw [ite_eq_right hZk]
    have hZf : Z (m k) = false := by cases h : Z (m k); rfl; exact absurd h hZk
    dsimp only [countTrue]
    apply countTrueLen_zero_of_false
    intro t ht1 ht2
    have hz := inZBlock_inside (Z := Z) hW.starts k t ht1 (by omega)
    simp [effTarget, hz, hZf]

/-- **Sparse-`Z` Truncated Unbounding Kernel (`R_{lim,v}^{sel}`, Appendix B.2)**:
    Enforces `Z ⊆ M_v`, `S ⊆ Z`, and wires directly to the 12-state `selLimNBA` from `OmegaRamseyUndec.lean`! -/
def selLimViewRel {M : MinskyMachine} (Mv Dv Lv : Nat → Bool)
    (Z G C S x y : OmegaWord M) : Prop :=
  isBitWord Z ∧ isBitWord G ∧ isBitWord C ∧ isBitWord S ∧ isBitWord x ∧ isBitWord y ∧
  (∀ t, toBoolWord Z t = true → Mv t = true) ∧
  (∀ t, toBoolWord S t = true → toBoolWord Z t = true) ∧
  selLimNBA.Accepts
    (fun t => (Mv t, effTarget Mv Dv Lv (toBoolWord Z) (toBoolWord G) (toBoolWord C) t, toBoolWord S t))
    (pairTracks (toBoolWord x) (toBoolWord y))

/-- Strict irreflexivity of `selLimViewRel` (1-line corollary of `selLimRel_irrefl`). -/
theorem selLimViewRel_irrefl {M : MinskyMachine} (Mv Dv Lv : Nat → Bool)
    (Z G C S x : OmegaWord M) :
    ¬ selLimViewRel Mv Dv Lv Z G C S x x := by
  rintro ⟨_, _, _, _, _, _, _, _, hacc⟩
  exact selLimRel_irrefl _ _ _ _ ((selLimNBA_accepts_iff _ _ _ _ _).mp hacc)

/-- Depth-1 boundedness kernel `R_{d1,v}^{sel}` (wired directly to `selLimNBA` on `(M_v, D_v)`). -/
def d1SelViewRel {M : MinskyMachine} (Mv Dv : Nat → Bool)
    (S x y : OmegaWord M) : Prop :=
  isBitWord S ∧ isBitWord x ∧ isBitWord y ∧
  selLimNBA.Accepts (fun t => (Mv t, Dv t, toBoolWord S t))
    (pairTracks (toBoolWord x) (toBoolWord y))

theorem d1SelViewRel_irrefl {M : MinskyMachine} (Mv Dv : Nat → Bool)
    (S x : OmegaWord M) :
    ¬ d1SelViewRel Mv Dv S x x := by
  rintro ⟨_, _, _, hacc⟩
  exact selLimRel_irrefl _ _ _ _ ((selLimNBA_accepts_iff _ _ _ _ _).mp hacc)

/-- **Exact Unbounding Bridge over `OmegaWord M`** (reduces directly to `exists_existsRam_selLim_iff_unbounded`!). -/
theorem exists_existsRam_selLim_omegaWord {M : MinskyMachine} (Mv A : Nat → Bool) (m : Nat → Nat)
    (hm : SelStarts Mv m) :
    (∃ S : OmegaWord M, ExistsRam (OmegaWord M) (fun x y =>
        isBitWord S ∧ isBitWord x ∧ isBitWord y ∧
        selLimNBA.Accepts (fun t => (Mv t, A t, toBoolWord S t))
          (pairTracks (toBoolWord x) (toBoolWord y)))) ↔
      ∀ B : Nat, ∃ k : Nat, B < countTrue A (m k) (m (k + 1)) := by
  rw [← exists_existsRam_selLim_iff_unbounded Mv A m hm]
  constructor
  · rintro ⟨S, f, _, hcl⟩
    refine ⟨toBoolWord S, fun i => toBoolWord (f i), ?_, fun i j hij => (hcl i j hij).2.2.2⟩
    intro i j heq
    rcases Nat.lt_trichotomy i j with hlt | hsame | hgt
    · have hacc := (hcl i j hlt).2.2.2
      dsimp only at heq; rw [heq] at hacc
      exact absurd ((selLimNBA_accepts_iff _ _ _ _ _).mp hacc) (selLimRel_irrefl _ _ _ _)
    · exact hsame
    · have hacc := (hcl j i hgt).2.2.2
      dsimp only at heq; rw [← heq] at hacc
      exact absurd ((selLimNBA_accepts_iff _ _ _ _ _).mp hacc) (selLimRel_irrefl _ _ _ _)
  · rintro ⟨S, f, hinj, hcl⟩
    refine ⟨ofBoolWord S, fun i => ofBoolWord (f i), ?_, fun i j hij => ?_⟩
    · intro i j heq
      apply hinj
      have := congrArg (toBoolWord (M := M)) heq
      rwa [toBoolWord_ofBoolWord, toBoolWord_ofBoolWord] at this
    · refine ⟨ofBoolWord_isBit S, ofBoolWord_isBit (f i), ofBoolWord_isBit (f j), ?_⟩
      rw [toBoolWord_ofBoolWord, toBoolWord_ofBoolWord, toBoolWord_ofBoolWord]
      exact hcl i j hij

/-- View structural guards (`R_{alt,v}`, `R_{sub,v}`, `R_{choice,v}`, `R_{pair,v}`, Appendix B.2). -/
def ViewAltRel {M : MinskyMachine} (Mv : Nat → Bool) (U V : OmegaWord M) : Prop :=
  isBitWord U ∧ isBitWord V ∧
  ∃ m, SelStarts Mv m ∧
    ∃ u v : Nat → Nat, Alternating u v ∧
      (∀ t, toBoolWord U t = true ↔ ∃ r, t = m (u r)) ∧
      (∀ t, toBoolWord V t = true ↔ ∃ r, t = m (v r))

def ViewSubRel {M : MinskyMachine} (Mv Lv : Nat → Bool) (U G : OmegaWord M) : Prop :=
  isBitWord U ∧ isBitWord G ∧
  ∀ t, toBoolWord G t = true → Lv t = true ∧ inZBlock Mv (toBoolWord U) t = true

def ViewChoiceRel {M : MinskyMachine} (Mv Dv : Nat → Bool) (U C : OmegaWord M) : Prop :=
  isBitWord U ∧ isBitWord C ∧
  (∀ t, toBoolWord C t = true → Dv t = true) ∧
  ∀ m, SelStarts Mv m → ∀ k,
    if toBoolWord U (m k) = true then HasUniqueInA Dv (toBoolWord C) (m k) (m (k + 1))
    else ∀ p, m k ≤ p → p < m (k + 1) → toBoolWord C p = false

def ViewPairRel {M : MinskyMachine} (Mv : Nat → Bool) (U V ZU ZV : OmegaWord M) : Prop :=
  isBitWord U ∧ isBitWord V ∧ isBitWord ZU ∧ isBitWord ZV ∧
  ∃ m, SelStarts Mv m ∧
    ∃ u v : Nat → Nat, Alternating u v ∧
      (∀ t, toBoolWord U t = true ↔ ∃ r, t = m (u r)) ∧
      (∀ t, toBoolWord V t = true ↔ ∃ r, t = m (v r)) ∧
      (∀ t, toBoolWord ZU t = true → toBoolWord U t = true) ∧
      (∀ t, toBoolWord ZV t = true → toBoolWord V t = true) ∧
      (∀ r, toBoolWord ZU (m (u r)) = true ↔ toBoolWord ZV (m (v r)) = true)

/-- Exact semantic meaning of `AlmostConst_v` for any view `(M_v, D_v, L_v)`. -/
def ViewAlmostConstSem {M : MinskyMachine} (Mv Dv Lv : Nat → Bool) : Prop :=
  (¬ ∃ S : OmegaWord M, ExistsRam (OmegaWord M) (d1SelViewRel Mv Dv S)) ∧
  ∀ U V G1 : OmegaWord M,
    (ViewAltRel Mv U V ∧ ViewSubRel Mv Lv U G1) →
    ∃ G2 : OmegaWord M, ViewSubRel Mv Lv V G2 ∧
      ∀ Ca : OmegaWord M, ViewChoiceRel Mv Dv U Ca →
        ∃ Cb : OmegaWord M, ViewChoiceRel Mv Dv V Cb ∧
          ∀ ZU ZV : OmegaWord M, ViewPairRel Mv U V ZU ZV →
            ((¬ ∃ S : OmegaWord M, ExistsRam (OmegaWord M) (selLimViewRel Mv Dv Lv ZU G1 Ca S)) ↔
             (¬ ∃ S : OmegaWord M, ExistsRam (OmegaWord M) (selLimViewRel Mv Dv Lv ZV G2 Cb S)))

/-- Uniqueness of `SelStarts M m` (helper). -/
theorem selStarts_unique {Mv : Nat → Bool} {m1 m2 : Nat → Nat}
    (h1 : SelStarts Mv m1) (h2 : SelStarts Mv m2) : ∀ k, m1 k = m2 k := by
  intro k
  induction k with
  | zero =>
    rcases (h2.2 (m1 0)).mp ((h1.2 (m1 0)).mpr ⟨0, rfl⟩) with ⟨j1, hj1⟩
    rcases (h1.2 (m2 0)).mp ((h2.2 (m2 0)).mpr ⟨0, rfl⟩) with ⟨j2, hj2⟩
    have hle1 : m2 0 ≤ m1 0 := by rw [hj1]; exact selStarts_mono h2 0 j1 (Nat.zero_le _)
    have hle2 : m1 0 ≤ m2 0 := by rw [hj2]; exact selStarts_mono h1 0 j2 (Nat.zero_le _)
    omega
  | succ k ih =>
    rcases (h2.2 (m1 (k + 1))).mp ((h1.2 (m1 (k + 1))).mpr ⟨k + 1, rfl⟩) with ⟨j1, hj1⟩
    rcases (h1.2 (m2 (k + 1))).mp ((h2.2 (m2 (k + 1))).mpr ⟨k + 1, rfl⟩) with ⟨j2, hj2⟩
    have hgt1 := h1.1 k; have hgt2 := h2.1 k
    have hj1ge : k + 1 ≤ j1 := Classical.byContradiction fun hlt => by
      have := selStarts_mono h2 j1 k (by omega); omega
    have hj2ge : k + 1 ≤ j2 := Classical.byContradiction fun hlt => by
      have := selStarts_mono h1 j2 k (by omega); omega
    have hle1 : m2 (k + 1) ≤ m1 (k + 1) := by rw [hj1]; exact selStarts_mono h2 (k + 1) j1 hj1ge
    have hle2 : m1 (k + 1) ≤ m2 (k + 1) := by rw [hj2]; exact selStarts_mono h1 (k + 1) j2 hj2ge
    omega

theorem selStarts_inj {Mv : Nat → Bool} {m : Nat → Nat} (hm : SelStarts Mv m) :
    Function.Injective m :=
  strictMono_inj hm.1

/-- **Universal BPT16 View Bridge (`almostConstView_iff`)**:
    For ANY well-structured view `(M_v, D_v, L_v)` whose depth-2 leaf counts tend to `∞`,
    `ViewAlmostConstSem M_v D_v L_v` holds IF AND ONLY IF all but finitely many `M_v`-blocks
    have the exact same `D_v`-degree! -/
theorem almostConstView_iff {M : MinskyMachine} {Mv Dv Lv : Nat → Bool} {m : Nat → Nat}
    (hW : ViewWellStructured Mv Dv Lv m)
    (hInf : VecTendsToInf (viewTreeSeq m Dv Lv)) :
    ViewAlmostConstSem (M := M) Mv Dv Lv ↔
      AlmostConst (fun k => countTrue Dv (m k) (m (k + 1))) := by
  let T := viewTreeSeq m Dv Lv
  have hTlen : ∀ k, (T k).length = countTrue Dv (m k) (m (k + 1)) := fun k => by simp [T, viewTreeSeq]
  have hTpos : ∀ k, 0 < (T k).length := fun k => by rw [hTlen k]; exact hW.posDeg k
  have hAC_eq : AlmostConst (fun k => countTrue Dv (m k) (m (k + 1))) ↔
      AlmostConst (fun k => (T k).length) := by
    simp only [hTlen]
  rw [hAC_eq, ← bpt_lemma_3_1 T hInf hTpos]
  -- Helper: extract vector sequence `vecOfSub u G ≤ T ∘ u` from `ViewSubRel Lv G`.
  let vecOfSub (u : Nat → Nat) (G : OmegaWord M) : VecSeq :=
    fun r => (List.finRange (countTrue Dv (m (u r)) (m (u r + 1)))).map fun j =>
      countTrue (fun t => Lv t && toBoolWord G t) (d2Pos m Dv (u r) j.val) (d2End m Dv (u r) j.val)
  have hvecOfSub_le : ∀ u G, VecLe (vecOfSub u G) (fun r => T (u r)) := by
    intro u G r
    refine ⟨by simp [vecOfSub, T, viewTreeSeq], fun i hg hf => ?_⟩
    simp only [vecOfSub, T, viewTreeSeq, List.getElem_map, List.getElem_finRange, Fin.val_cast, childLeafCount]
    dsimp only [countTrue]
    exact countTrueLen_le_of_imp _ _ _ _ (fun _ _ _ h => (Bool.and_eq_true _ _).mp h |>.1)
  -- Helper: realize ANY `g ≤ T ∘ u` as a bit-word `G` with `ViewSubRel Mv Lv U G` and `vecOfSub u G = g`!
  have hrealize_sub : ∀ (u : Nat → Nat), Function.Injective u →
      ∀ (U : OmegaWord M), isBitWord U →
      (∀ t, toBoolWord U t = true ↔ ∃ r, t = m (u r)) →
      ∀ (g : VecSeq), VecLe g (fun r => T (u r)) →
        ∃ G : OmegaWord M, ViewSubRel Mv Lv U G ∧ vecOfSub u G = g := by
    intro u huInj U hUb hUiff g hgLe
    -- Define `G` on each block `u r` and child `j` by picking the first `(g r)[j]` `L_v`-positions.
    let gBool : Nat → Bool := fun t =>
      if hex : ∃ r, m (u r) ≤ t ∧ t < m (u r + 1) then
        let r := Classical.choose hex
        if hJ : ∃ j, ∃ hj : j < countTrue Dv (m (u r)) (m (u r + 1)),
            d2Pos m Dv (u r) j ≤ t ∧ t < d2End m Dv (u r) j then
          let j := Classical.choose hJ
          let kVal := (g r)[j]'(by have h1 := (hgLe r).1; rw [hTlen] at h1; have h2 := (Classical.choose_spec hJ).1; omega)
          Lv t && decide (∃ idx, idx < kVal ∧
            nthTrueLen Lv (d2Pos m Dv (u r) j) (d2End m Dv (u r) j - d2Pos m Dv (u r) j) idx = t)
        else false
      else false
    refine ⟨ofBoolWord gBool, ⟨hUb, ofBoolWord_isBit gBool, fun t ht => ?_⟩, ?_⟩
    · rw [toBoolWord_ofBoolWord] at ht
      dsimp only [gBool] at ht
      split at ht
      · rename_i hex
        have hspec := Classical.choose_spec hex
        have hinU : inZBlock Mv (toBoolWord U) t = true := by
          rw [inZBlock_inside hW.starts (u (Classical.choose hex)) t hspec.1 hspec.2]
          exact (hUiff _).mpr ⟨Classical.choose hex, rfl⟩
        split at ht
        · exact ⟨((Bool.and_eq_true _ _).mp ht).1, hinU⟩
        · exact nomatch ht
      · exact nomatch ht
    · funext r
      have hglen : (g r).length = countTrue Dv (m (u r)) (m (u r + 1)) := by
        rw [(hgLe r).1, hTlen]
      apply List.ext_getElem
      · simp [vecOfSub, hglen]
      · intro j hj1 hj2
        have hjCnt : j < countTrue Dv (m (u r)) (m (u r + 1)) := by simpa [vecOfSub] using hj1
        simp only [vecOfSub, List.getElem_map, List.getElem_finRange, Fin.val_cast, toBoolWord_ofBoolWord]
        have hEndLe : d2End m Dv (u r) j ≤ m (u r + 1) := by
          dsimp only [d2End]; split
          · rename_i h1; exact Nat.le_of_lt (d2Pos_bounds hW (u r) (j + 1) h1).2.1
          · exact Nat.le_refl _
        have hbd := d2Pos_bounds hW (u r) j hjCnt
        have hcongr : countTrue (fun t => Lv t && gBool t) (d2Pos m Dv (u r) j) (d2End m Dv (u r) j) =
            countTrue (fun t => Lv t && decide (∃ idx, idx < (g r)[j]'hj2 ∧
              nthTrueLen Lv (d2Pos m Dv (u r) j) (d2End m Dv (u r) j - d2Pos m Dv (u r) j) idx = t))
              (d2Pos m Dv (u r) j) (d2End m Dv (u r) j) := by
          dsimp only [countTrue]
          apply countTrueLen_congr
          intro t ht1 ht2
          have hex : ∃ r', m (u r') ≤ t ∧ t < m (u r' + 1) := ⟨r, by omega, by omega⟩
          have hrEq : Classical.choose hex = r := by
            have hsp := Classical.choose_spec hex
            apply huInj
            rcases Nat.lt_trichotomy (u (Classical.choose hex)) (u r) with hlt | heq | hgt
            · have := selStarts_mono hW.starts (u (Classical.choose hex) + 1) (u r) (by omega); omega
            · exact heq
            · have := selStarts_mono hW.starts (u r + 1) (u (Classical.choose hex)) (by omega); omega
          have hJ : ∃ j', ∃ hj' : j' < countTrue Dv (m (u (Classical.choose hex))) (m (u (Classical.choose hex) + 1)),
              d2Pos m Dv (u (Classical.choose hex)) j' ≤ t ∧ t < d2End m Dv (u (Classical.choose hex)) j' := by
            rw [hrEq]; exact ⟨j, hjCnt, ht1, by omega⟩
          let j0 := Classical.choose hJ
          have hj0Spec : ∃ hj' : j0 < countTrue Dv (m (u r)) (m (u r + 1)),
              d2Pos m Dv (u r) j0 ≤ t ∧ t < d2End m Dv (u r) j0 := by
            have hsp := Classical.choose_spec hJ
            have htr : ∀ (r0 : Nat), r0 = r →
                (∃ hj' : j0 < countTrue Dv (m (u r0)) (m (u r0 + 1)),
                  d2Pos m Dv (u r0) j0 ≤ t ∧ t < d2End m Dv (u r0) j0) →
                ∃ hj' : j0 < countTrue Dv (m (u r)) (m (u r + 1)),
                  d2Pos m Dv (u r) j0 ≤ t ∧ t < d2End m Dv (u r) j0 := by
              intro r0 hEq; subst hEq; exact id
            exact htr (Classical.choose hex) hrEq hsp
          have hjEq : j0 = j := by
            rcases Nat.lt_trichotomy j0 j with hlt | heq | hgt
            · have hlt1 : j0 + 1 < countTrue Dv (m (u r)) (m (u r + 1)) := by omega
              have hle : d2End m Dv (u r) j0 ≤ d2Pos m Dv (u r) j := by
                dsimp only [d2End]; rw [ite_eq_left hlt1]
                by_cases he : j0 + 1 = j
                · rw [he]; exact Nat.le_refl _
                · exact Nat.le_of_lt (nthTrueLen_strictMono Dv (m (u r)) (m (u r + 1) - m (u r)) (by omega) hjCnt)
              have := hj0Spec.2.2; omega
            · exact heq
            · have hj0lt := hj0Spec.1
              have hlt1 : j + 1 < countTrue Dv (m (u r)) (m (u r + 1)) := by omega
              have hle : d2End m Dv (u r) j ≤ d2Pos m Dv (u r) j0 := by
                dsimp only [d2End]; rw [ite_eq_left hlt1]
                by_cases he : j + 1 = j0
                · rw [he]; exact Nat.le_refl _
                · exact Nat.le_of_lt (nthTrueLen_strictMono Dv (m (u r)) (m (u r + 1) - m (u r)) (by omega) hj0Spec.1)
              have := hj0Spec.2.1; omega
          have hgBoolEq : gBool t =
              (Lv t && decide (∃ idx, idx < (g r)[j]'hj2 ∧
                nthTrueLen Lv (d2Pos m Dv (u r) j) (d2End m Dv (u r) j - d2Pos m Dv (u r) j) idx = t)) := by
            dsimp only [gBool]
            rw [dite_eq_left hex, dite_eq_left hJ]
            have hstep : ∀ (r0 : Nat) (hr0 : r0 = r) (j1 : Nat) (hjEq' : j1 = j) (hb : j1 < (g r0).length),
                (Lv t && decide (∃ idx, idx < (g r0)[j1]'hb ∧
                  nthTrueLen Lv (d2Pos m Dv (u r0) j1) (d2End m Dv (u r0) j1 - d2Pos m Dv (u r0) j1) idx = t)) =
                (Lv t && decide (∃ idx, idx < (g r)[j]'hj2 ∧
                  nthTrueLen Lv (d2Pos m Dv (u r) j) (d2End m Dv (u r) j - d2Pos m Dv (u r) j) idx = t)) := by
              intro r0 hr0 j1 hjEq' hb; subst hr0; subst hjEq'; rfl
            exact hstep (Classical.choose hex) hrEq j0 hjEq _
          rw [hgBoolEq]
          cases Lv t <;> rfl
        rw [hcongr]
        have hleLeaf : (g r)[j]'hj2 ≤ childLeafCount m Dv Lv (u r) j := by
          have := (hgLe r).2 j hj2 (by rw [hTlen]; exact hjCnt)
          simpa [T, viewTreeSeq] using this
        exact countTrueLen_first_k Lv (d2End m Dv (u r) j - d2Pos m Dv (u r) j)
          (d2Pos m Dv (u r) j) ((g r)[j]'hj2) hleLeaf
  -- Helper: correspondence between `ViewChoiceRel Mv Dv U Ca` and `SeqInVec s (vecOfSub u G1)`.
  have hBnd_eq : (¬ ∃ S : OmegaWord M, ExistsRam (OmegaWord M) (d1SelViewRel Mv Dv S)) ↔ VecBddDim T := by
    change (¬ ∃ S : OmegaWord M, ExistsRam (OmegaWord M) (fun x y =>
      isBitWord S ∧ isBitWord x ∧ isBitWord y ∧
      selLimNBA.Accepts (fun t => (Mv t, Dv t, toBoolWord S t)) (pairTracks (toBoolWord x) (toBoolWord y)))) ↔ VecBddDim T
    rw [exists_existsRam_selLim_omegaWord Mv Dv m hW.starts]
    constructor
    · intro hnot
      have hbdd : ∃ D, ∀ k, countTrue Dv (m k) (m (k + 1)) ≤ D :=
        Classical.byContradiction fun hno =>
          hnot (fun B => Classical.byContradiction fun hk =>
            hno ⟨B, fun k => Classical.byContradiction fun hgt => hk ⟨k, by omega⟩⟩)
      rcases hbdd with ⟨D, hD⟩
      exact ⟨D, fun k => by rw [hTlen k]; exact hD k⟩
    · rintro ⟨D, hD⟩ hunb
      rcases hunb D with ⟨k, hk⟩
      have := hD k; rw [hTlen k] at this; omega
  -- Helper: exact equivalence of inner `Mix` clause for any fixed alternating `U, V, G1, G2`.
  have hMix_iff : ∀ (u v : Nat → Nat) (hAlt : Alternating u v) (U V G1 G2 : OmegaWord M),
      isBitWord U → isBitWord V → isBitWord G1 → isBitWord G2 →
      (∀ t, toBoolWord U t = true ↔ ∃ r, t = m (u r)) →
      (∀ t, toBoolWord V t = true ↔ ∃ r, t = m (v r)) →
      ((∀ Ca : OmegaWord M, ViewChoiceRel Mv Dv U Ca →
        ∃ Cb : OmegaWord M, ViewChoiceRel Mv Dv V Cb ∧
          ∀ ZU ZV : OmegaWord M, ViewPairRel Mv U V ZU ZV →
            ((¬ ∃ S : OmegaWord M, ExistsRam (OmegaWord M) (selLimViewRel Mv Dv Lv ZU G1 Ca S)) ↔
             (¬ ∃ S : OmegaWord M, ExistsRam (OmegaWord M) (selLimViewRel Mv Dv Lv ZV G2 Cb S)))) ↔
       AsymMix (vecOfSub u G1) (vecOfSub v G2)) := by
    intro u v hAlt U V G1 G2 hUb hVb hG1b hG2b hUiff hViff
    have huInj := strictMono_inj (alternating_step_u hAlt)
    have hvInj := strictMono_inj (alternating_step_v hAlt)
    have hmInj := selStarts_inj hW.starts
    -- Helper: extract `j : Nat → Nat` from any `Ca` satisfying `ViewChoiceRel Mv Dv U Ca`.
    have hChoice_to_seq : ∀ (wIdx : Nat → Nat) (W : OmegaWord M)
        (hWiff : ∀ t, toBoolWord W t = true ↔ ∃ r, t = m (wIdx r))
        (G C : OmegaWord M), ViewChoiceRel Mv Dv W C →
        ∃ s : Nat → Nat, SeqInVec s (vecOfSub wIdx G) ∧
          ∀ r, ∃ j, ∃ hj : j < countTrue Dv (m (wIdx r)) (m (wIdx r + 1)),
            toBoolWord C (d2Pos m Dv (wIdx r) j) = true ∧
            s r = countTrue (fun t => Lv t && toBoolWord G t) (d2Pos m Dv (wIdx r) j) (d2End m Dv (wIdx r) j) := by
      intro wIdx W hWiff G C hCh
      have hEach : ∀ r, ∃ j, ∃ hj : j < countTrue Dv (m (wIdx r)) (m (wIdx r + 1)),
          toBoolWord C (d2Pos m Dv (wIdx r) j) = true := by
        intro r
        have hWr : toBoolWord W (m (wIdx r)) = true := (hWiff (m (wIdx r))).mpr ⟨r, rfl⟩
        have hUniq := hCh.2.2.2 m hW.starts (wIdx r)
        rw [ite_eq_left hWr] at hUniq
        rcases hUniq with ⟨p, hp1, hp2, hDp, hCp, _⟩
        have hlt := hW.starts.1 (wIdx r)
        rcases exists_nthTrueLen_of_true Dv (m (wIdx r + 1) - m (wIdx r)) (m (wIdx r)) p hp1 (by omega) hDp with
          ⟨j, hj, hjeq⟩
        exact ⟨j, hj, by dsimp only [d2Pos]; rw [hjeq]; exact hCp⟩
      let jFn : Nat → Nat := fun r => Classical.choose (hEach r)
      have hjSpec : ∀ r, ∃ hj : jFn r < countTrue Dv (m (wIdx r)) (m (wIdx r + 1)),
          toBoolWord C (d2Pos m Dv (wIdx r) (jFn r)) = true :=
        fun r => Classical.choose_spec (hEach r)
      refine ⟨fun r => countTrue (fun t => Lv t && toBoolWord G t)
          (d2Pos m Dv (wIdx r) (jFn r)) (d2End m Dv (wIdx r) (jFn r)), fun r => ?_, fun r => ?_⟩
      · refine ⟨jFn r, by simp [vecOfSub]; exact (hjSpec r).1, ?_⟩
        simp [vecOfSub]
      · exact ⟨jFn r, (hjSpec r).1, (hjSpec r).2, rfl⟩
    -- Helper: build `C` from any `s ∈ vecOfSub wIdx G`.
    have hSeq_to_choice : ∀ (wIdx : Nat → Nat) (hwInj : Function.Injective wIdx) (W : OmegaWord M)
        (hWb : isBitWord W) (hWiff : ∀ t, toBoolWord W t = true ↔ ∃ r, t = m (wIdx r))
        (G : OmegaWord M) (s : Nat → Nat), SeqInVec s (vecOfSub wIdx G) →
        ∃ C : OmegaWord M, ViewChoiceRel Mv Dv W C ∧
          ∀ r, ∃ j, ∃ hj : j < countTrue Dv (m (wIdx r)) (m (wIdx r + 1)),
            toBoolWord C (d2Pos m Dv (wIdx r) j) = true ∧
            s r = countTrue (fun t => Lv t && toBoolWord G t) (d2Pos m Dv (wIdx r) j) (d2End m Dv (wIdx r) j) := by
      intro wIdx hwInj W hWb hWiff G s hsIn
      let jFn : Nat → Nat := fun r => Classical.choose (hsIn r)
      have hjSpec : ∀ r, ∃ hj : jFn r < countTrue Dv (m (wIdx r)) (m (wIdx r + 1)),
          s r = countTrue (fun t => Lv t && toBoolWord G t) (d2Pos m Dv (wIdx r) (jFn r)) (d2End m Dv (wIdx r) (jFn r)) := by
        intro r
        rcases Classical.choose_spec (hsIn r) with ⟨hj, hseq⟩
        have hj' : jFn r < countTrue Dv (m (wIdx r)) (m (wIdx r + 1)) := by dsimp only [jFn]; simpa [vecOfSub] using hj
        refine ⟨hj', ?_⟩
        dsimp only [jFn]; simpa [vecOfSub] using hseq
      let cBool : Nat → Bool := fun t => decide (∃ r, t = d2Pos m Dv (wIdx r) (jFn r))
      refine ⟨ofBoolWord cBool, ⟨hWb, ofBoolWord_isBit cBool, fun t ht => ?_, fun m' hm' k => ?_⟩, fun r => ?_⟩
      · rw [toBoolWord_ofBoolWord] at ht
        rcases (decide_eq_true_eq.mp ht) with ⟨r, rfl⟩
        exact (d2Pos_bounds hW (wIdx r) (jFn r) (hjSpec r).1).2.2
      · have hmEq := selStarts_unique hW.starts hm'
        rw [← hmEq k, ← hmEq (k + 1)]
        by_cases hWk : toBoolWord W (m k) = true
        · rw [ite_eq_left hWk]
          rcases (hWiff (m k)).mp hWk with ⟨r, hr⟩
          have hkEq : k = wIdx r := hmInj hr
          subst hkEq
          have hbd := d2Pos_bounds hW (wIdx r) (jFn r) (hjSpec r).1
          refine ⟨d2Pos m Dv (wIdx r) (jFn r), by omega, hbd.2.1, hbd.2.2,
            by rw [toBoolWord_ofBoolWord]; exact decide_eq_true ⟨r, rfl⟩, fun q hq1 hq2 hCq => ?_⟩
          rw [toBoolWord_ofBoolWord] at hCq
          rcases decide_eq_true_eq.mp hCq with ⟨r', rfl⟩
          have hbd' := d2Pos_bounds hW (wIdx r') (jFn r') (hjSpec r').1
          have hr'Eq : wIdx r' = wIdx r := by
            rcases Nat.lt_trichotomy (wIdx r') (wIdx r) with hlt | heq | hgt
            · have := selStarts_mono hW.starts (wIdx r' + 1) (wIdx r) (by omega); omega
            · exact heq
            · have := selStarts_mono hW.starts (wIdx r + 1) (wIdx r') (by omega); omega
          have := hwInj hr'Eq; subst this; rfl
        · rw [ite_eq_right hWk]
          intro p hp1 hp2
          rw [toBoolWord_ofBoolWord]
          cases hcp : cBool p; rfl
          rcases decide_eq_true_eq.mp hcp with ⟨r', rfl⟩
          have hbd' := d2Pos_bounds hW (wIdx r') (jFn r') (hjSpec r').1
          have hkEq : wIdx r' = k := by
            rcases Nat.lt_trichotomy (wIdx r') k with hlt | heq | hgt
            · have := selStarts_mono hW.starts (wIdx r' + 1) k (by omega); omega
            · exact heq
            · have := selStarts_mono hW.starts (k + 1) (wIdx r') (by omega); omega
          subst hkEq
          exact absurd ((hWiff (m (wIdx r'))).mpr ⟨r', rfl⟩) hWk
      · exact ⟨jFn r, (hjSpec r).1, by rw [toBoolWord_ofBoolWord]; exact decide_eq_true ⟨r, rfl⟩, (hjSpec r).2⟩
    -- Helper: boundedness of `selLimViewRel` on `ZW ⊆ W` equals `IsBoundedOn s (fun r => ZW (m (wIdx r)))`.
    have hUnb_iff_bdd : ∀ (wIdx : Nat → Nat) (W : OmegaWord M)
        (hWiff : ∀ t, toBoolWord W t = true ↔ ∃ r, t = m (wIdx r))
        (G C ZW : OmegaWord M) (hGb : isBitWord G) (hCb : isBitWord C) (hZb : isBitWord ZW)
        (hZsub : ∀ t, toBoolWord ZW t = true → toBoolWord W t = true)
        (hCh : ViewChoiceRel Mv Dv W C) (s : Nat → Nat)
        (hsMatch : ∀ r, ∃ j, ∃ hj : j < countTrue Dv (m (wIdx r)) (m (wIdx r + 1)),
          toBoolWord C (d2Pos m Dv (wIdx r) j) = true ∧
          s r = countTrue (fun t => Lv t && toBoolWord G t) (d2Pos m Dv (wIdx r) j) (d2End m Dv (wIdx r) j)),
        (¬ ∃ S : OmegaWord M, ExistsRam (OmegaWord M) (selLimViewRel Mv Dv Lv ZW G C S)) ↔
        IsBoundedOn s (fun r => toBoolWord ZW (m (wIdx r)) = true) := by
      intro wIdx W hWiff G C ZW hGb hCb hZb hZsub hCh s hsMatch
      have hEquiv : (∃ S : OmegaWord M, ExistsRam (OmegaWord M) (selLimViewRel Mv Dv Lv ZW G C S)) ↔
          ∀ B : Nat, ∃ k : Nat, B < countTrue (effTarget Mv Dv Lv (toBoolWord ZW) (toBoolWord G) (toBoolWord C)) (m k) (m (k + 1)) := by
        rw [← exists_existsRam_selLim_omegaWord Mv _ m hW.starts]
        constructor
        · rintro ⟨S, f, hinj, hcl⟩
          exact ⟨S, f, hinj, fun i j hij => let h := hcl i j hij; ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩
        · rintro ⟨S, f, hinj, hcl⟩
          have hZMv : ∀ t, toBoolWord ZW t = true → Mv t = true := fun t ht => by
            rcases (hWiff t).mp (hZsub t ht) with ⟨r, rfl⟩
            exact (hW.starts.2 (m (wIdx r))).mpr ⟨wIdx r, rfl⟩
          have hSZ : ∀ t, toBoolWord S t = true → toBoolWord ZW t = true := fun t hSt => by
            have hrel := (selLimNBA_accepts_iff _ _ _ _ _).mp (hcl 0 1 (by omega)).2.2.2
            rcases hrel with ⟨m', hm', hSM, _, _, hUniqAll, _⟩
            have hmEq := selStarts_unique hW.starts hm'
            rcases (hW.starts.2 t).mp (hSM t hSt) with ⟨k, rfl⟩
            have hUk := hUniqAll k
            rw [← hmEq k, ← hmEq (k + 1), ite_eq_left hSt] at hUk
            rcases hUk.1 with ⟨p, hp1, hp2, hEff, _, _⟩
            have hz := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hEff).1).1).1
            rwa [inZBlock_inside hW.starts k p hp1 hp2] at hz
          exact ⟨S, f, hinj, fun i j hij => let h := hcl i j hij; ⟨hZb, hGb, hCb, h.1, h.2.1, h.2.2.1, hZMv, hSZ, h.2.2.2⟩⟩
      rw [hEquiv]
      constructor
      · intro hnot
        apply Classical.byContradiction; intro hnoB
        apply hnot; intro B
        have hex : ∃ r, toBoolWord ZW (m (wIdx r)) = true ∧ B < s r :=
          Classical.byContradiction fun hno =>
            hnoB ⟨B, fun r hr => Classical.byContradiction fun hgt => hno ⟨r, hr, by omega⟩⟩
        rcases hex with ⟨r, hZr, hBsr⟩
        rcases hsMatch r with ⟨j, hj, hCj, hsEq⟩
        have hUniq := hCh.2.2.2 m hW.starts (wIdx r)
        rw [ite_eq_left ((hWiff _).mpr ⟨r, rfl⟩)] at hUniq
        have hcnt := countTrue_effTarget_block (Z := toBoolWord ZW) (G := toBoolWord G) (C := toBoolWord C) hW (wIdx r) j hj hUniq hCj
        rw [ite_eq_left hZr] at hcnt
        exact ⟨wIdx r, by rw [hcnt, ← hsEq]; exact hBsr⟩
      · rintro ⟨B, hB⟩ hunb
        rcases hunb B with ⟨k, hk⟩
        by_cases hZk : toBoolWord ZW (m k) = true
        · rcases (hWiff (m k)).mp (hZsub (m k) hZk) with ⟨r, hr⟩
          have hkEq : k = wIdx r := hmInj hr
          subst hkEq
          rcases hsMatch r with ⟨j, hj, hCj, hsEq⟩
          have hUniq := hCh.2.2.2 m hW.starts (wIdx r)
          rw [ite_eq_left ((hWiff _).mpr ⟨r, rfl⟩)] at hUniq
          have hcnt := countTrue_effTarget_block (Z := toBoolWord ZW) (G := toBoolWord G) (C := toBoolWord C) hW (wIdx r) j hj hUniq hCj
          rw [ite_eq_left hZk] at hcnt
          have hle := hB r hZk
          omega
        · have hZf : toBoolWord ZW (m k) = false := by cases h : toBoolWord ZW (m k); rfl; exact absurd h hZk
          have h0 : countTrue (effTarget Mv Dv Lv (toBoolWord ZW) (toBoolWord G) (toBoolWord C)) (m k) (m (k + 1)) = 0 := by
            dsimp only [countTrue]; apply countTrueLen_zero_of_false; intro t ht1 ht2
            have hz := inZBlock_inside (Z := toBoolWord ZW) hW.starts k t ht1 (by omega)
            simp [effTarget, hz, hZf]
          omega
    -- Now prove both directions of `hMix_iff`!
    constructor
    · intro hAll s hsIn
      rcases hSeq_to_choice u huInj U hUb hUiff G1 s hsIn with ⟨Ca, hCaCh, hCaMatch⟩
      rcases hAll Ca hCaCh with ⟨Cb, hCbCh, hPairAll⟩
      rcases hChoice_to_seq v V hViff G2 Cb hCbCh with ⟨t, htIn, hCbMatch⟩
      refine ⟨t, htIn, fun Z => ?_⟩
      let zuBool : Nat → Bool := fun p => decide (∃ r, p = m (u r) ∧ Z r)
      let zvBool : Nat → Bool := fun p => decide (∃ r, p = m (v r) ∧ Z r)
      let ZU : OmegaWord M := ofBoolWord zuBool
      let ZV : OmegaWord M := ofBoolWord zvBool
      have hZU_at : ∀ r, toBoolWord ZU (m (u r)) = true ↔ Z r := fun r => by
        rw [toBoolWord_ofBoolWord]; dsimp only [zuBool]; rw [decide_eq_true_eq]
        exact ⟨fun ⟨r', hr', hZ⟩ => by rw [huInj (hmInj hr')]; exact hZ, fun hZ => ⟨r, rfl, hZ⟩⟩
      have hZV_at : ∀ r, toBoolWord ZV (m (v r)) = true ↔ Z r := fun r => by
        rw [toBoolWord_ofBoolWord]; dsimp only [zvBool]; rw [decide_eq_true_eq]
        exact ⟨fun ⟨r', hr', hZ⟩ => by rw [hvInj (hmInj hr')]; exact hZ, fun hZ => ⟨r, rfl, hZ⟩⟩
      have hZUsub : ∀ p, toBoolWord ZU p = true → toBoolWord U p = true := fun p hp => by
        rw [toBoolWord_ofBoolWord] at hp; rcases decide_eq_true_eq.mp hp with ⟨r, rfl, _⟩
        exact (hUiff _).mpr ⟨r, rfl⟩
      have hZVsub : ∀ p, toBoolWord ZV p = true → toBoolWord V p = true := fun p hp => by
        rw [toBoolWord_ofBoolWord] at hp; rcases decide_eq_true_eq.mp hp with ⟨r, rfl, _⟩
        exact (hViff _).mpr ⟨r, rfl⟩
      have hPair : ViewPairRel Mv U V ZU ZV :=
        ⟨hUb, hVb, ofBoolWord_isBit _, ofBoolWord_isBit _, m, hW.starts, u, v, hAlt, hUiff, hViff,
          hZUsub, hZVsub, fun r => (hZU_at r).trans (hZV_at r).symm⟩
      have hiff := hPairAll ZU ZV hPair
      rw [hUnb_iff_bdd u U hUiff G1 Ca ZU hG1b hCaCh.2.1 (ofBoolWord_isBit _) hZUsub hCaCh s hCaMatch,
          hUnb_iff_bdd v V hViff G2 Cb ZV hG2b hCbCh.2.1 (ofBoolWord_isBit _) hZVsub hCbCh t hCbMatch] at hiff
      have hZEq1 : (fun r => toBoolWord ZU (m (u r)) = true) = Z := funext fun r => propext (hZU_at r)
      have hZEq2 : (fun r => toBoolWord ZV (m (v r)) = true) = Z := funext fun r => propext (hZV_at r)
      rwa [hZEq1, hZEq2] at hiff
    · intro hMix Ca hCaCh
      rcases hChoice_to_seq u U hUiff G1 Ca hCaCh with ⟨s, hsIn, hCaMatch⟩
      rcases hMix s hsIn with ⟨t, htIn, hstEq⟩
      rcases hSeq_to_choice v hvInj V hVb hViff G2 t htIn with ⟨Cb, hCbCh, hCbMatch⟩
      refine ⟨Cb, hCbCh, fun ZU ZV hPair => ?_⟩
      rcases hPair with ⟨_, _, hZUb, hZVb, m', hm', u', v', hAlt', hU', hV', hZUsub, hZVsub, hSync⟩
      have hmEq := selStarts_unique hW.starts hm'
      -- Prove `u' = u` and `v' = v` (unique monotone enumerations of the same sets `U, V`)!
      have hu'Eq : ∀ r, u' r = u r := by
        have h1 : SelStarts (fun k => toBoolWord U (m k)) u :=
          ⟨alternating_step_u hAlt, fun k => ⟨fun h => by rcases (hUiff _).mp h with ⟨r, hr⟩; exact ⟨r, hmInj hr⟩,
            fun ⟨r, hr⟩ => (hUiff _).mpr ⟨r, by rw [hr]⟩⟩⟩
        have h2 : SelStarts (fun k => toBoolWord U (m k)) u' :=
          ⟨alternating_step_u hAlt', fun k => ⟨fun h => by rcases (hU' _).mp h with ⟨r, hr⟩; rw [← hmEq] at hr; exact ⟨r, hmInj hr⟩,
            fun ⟨r, hr⟩ => (hU' _).mpr ⟨r, by rw [← hmEq, hr]⟩⟩⟩
        exact selStarts_unique h2 h1
      have hv'Eq : ∀ r, v' r = v r := by
        have h1 : SelStarts (fun k => toBoolWord V (m k)) v :=
          ⟨alternating_step_v hAlt, fun k => ⟨fun h => by rcases (hViff _).mp h with ⟨r, hr⟩; exact ⟨r, hmInj hr⟩,
            fun ⟨r, hr⟩ => (hViff _).mpr ⟨r, by rw [hr]⟩⟩⟩
        have h2 : SelStarts (fun k => toBoolWord V (m k)) v' :=
          ⟨alternating_step_v hAlt', fun k => ⟨fun h => by rcases (hV' _).mp h with ⟨r, hr⟩; rw [← hmEq] at hr; exact ⟨r, hmInj hr⟩,
            fun ⟨r, hr⟩ => (hV' _).mpr ⟨r, by rw [← hmEq, hr]⟩⟩⟩
        exact selStarts_unique h2 h1
      rw [hUnb_iff_bdd u U hUiff G1 Ca ZU hG1b hCaCh.2.1 hZUb hZUsub hCaCh s hCaMatch,
          hUnb_iff_bdd v V hViff G2 Cb ZV hG2b hCbCh.2.1 hZVb hZVsub hCbCh t hCbMatch]
      have hSameZ : (fun r => toBoolWord ZV (m (v r)) = true) = (fun r => toBoolWord ZU (m (u r)) = true) := by
        funext r; apply propext
        have hs := hSync r; rw [← hmEq, ← hmEq, hu'Eq r, hv'Eq r] at hs; exact hs.symm
      rw [hSameZ]
      exact hstEq _
  -- Combine `hBnd_eq` and `hMix_iff` to finish `almostConstView_iff`!
  constructor
  · rintro ⟨hBnd, hAll⟩
    refine ⟨hBnd_eq.mp hBnd, fun u v hAlt g1 hg1Le => ?_⟩
    have huInj := strictMono_inj (alternating_step_u hAlt)
    have hmInj := selStarts_inj hW.starts
    let uBool : Nat → Bool := fun t => decide (∃ r, t = m (u r))
    let vBool : Nat → Bool := fun t => decide (∃ r, t = m (v r))
    let U : OmegaWord M := ofBoolWord uBool
    let V : OmegaWord M := ofBoolWord vBool
    have hUiff : ∀ t, toBoolWord U t = true ↔ ∃ r, t = m (u r) := fun t => by
      rw [toBoolWord_ofBoolWord]; dsimp only [uBool]; rw [decide_eq_true_eq]
    have hViff : ∀ t, toBoolWord V t = true ↔ ∃ r, t = m (v r) := fun t => by
      rw [toBoolWord_ofBoolWord]; dsimp only [vBool]; rw [decide_eq_true_eq]
    rcases hrealize_sub u huInj U (ofBoolWord_isBit _) hUiff g1 hg1Le with ⟨G1, hG1Sub, hG1Eq⟩
    have hAltUV : ViewAltRel Mv U V := ⟨ofBoolWord_isBit _, ofBoolWord_isBit _, m, hW.starts, u, v, hAlt, hUiff, hViff⟩
    rcases hAll U V G1 ⟨hAltUV, hG1Sub⟩ with ⟨G2, hG2Sub, hMixSem⟩
    refine ⟨vecOfSub v G2, hvecOfSub_le v G2, ?_⟩
    rw [← hG1Eq]
    exact (hMix_iff u v hAlt U V G1 G2 (ofBoolWord_isBit _) (ofBoolWord_isBit _) hG1Sub.2.1 hG2Sub.2.1 hUiff hViff).mp hMixSem
  · rintro ⟨hBdd, hAllMix⟩
    refine ⟨hBnd_eq.mpr hBdd, fun U V G1 ⟨hAltUV, hG1Sub⟩ => ?_⟩
    rcases hAltUV with ⟨hUb, hVb, m', hm', u, v, hAlt, hUiff', hViff'⟩
    have hmEq := selStarts_unique hW.starts hm'
    have hUiff : ∀ t, toBoolWord U t = true ↔ ∃ r, t = m (u r) := fun t => by
      rw [hUiff']; simp only [← hmEq]
    have hViff : ∀ t, toBoolWord V t = true ↔ ∃ r, t = m (v r) := fun t => by
      rw [hViff']; simp only [← hmEq]
    rcases hAllMix u v hAlt (vecOfSub u G1) (hvecOfSub_le u G1) with ⟨g2, hg2Le, hmix⟩
    rcases hrealize_sub v (strictMono_inj (alternating_step_v hAlt)) V hVb hViff g2 hg2Le with ⟨G2, hG2Sub, hG2Eq⟩
    refine ⟨G2, hG2Sub, ?_⟩
    rw [← hG2Eq] at hmix
    exact (hMix_iff u v hAlt U V G1 G2 hUb hVb hG1Sub.2.1 hG2Sub.2.1 hUiff hViff).mpr hmix

/-! ## 5. All 9 Fixed Views, Machine-Independent `TauUndec`, Fixed `Formula` ASTs, & Kernel-Checked `InSigma 8` -/

/-- The 9 fixed depth-3 views (`v ∈ V = {1, 2, 3} ∪ {4_b, 5a_b, 5b_b | b ∈ {1, 2}}`, Appendix B.2). -/
inductive ViewIdx where
  | v1 | v2 | v3
  | v4  (b : Bool)
  | v5a (b : Bool)
  | v5b (b : Bool)
  deriving DecidableEq

/-- Depth-4 tree helpers on a valid `RTree4` word `w` with `SelStarts (isD1 ∘ w) m`. -/
def d1Deg {M : MinskyMachine} (w : OmegaWord M) (m : Nat → Nat) (k : Nat) : Nat :=
  countTrue (fun t => isD2 (w t)) (m k) (m (k + 1))

def d2ChildPos {M : MinskyMachine} (w : OmegaWord M) (m : Nat → Nat) (k j : Nat) : Nat :=
  d2Pos m (fun t => isD2 (w t)) k j

def d2ChildEnd {M : MinskyMachine} (w : OmegaWord M) (m : Nat → Nat) (k j : Nat) : Nat :=
  d2End m (fun t => isD2 (w t)) k j

def d2Deg {M : MinskyMachine} (w : OmegaWord M) (m : Nat → Nat) (k j : Nat) : Nat :=
  countTrue (fun t => isD3 (w t)) (d2ChildPos w m k j) (d2ChildEnd w m k j)

def isD34 {M : MinskyMachine} (w : OmegaWord M) (t : Nat) : Bool :=
  isD3 (w t) || isD4 (w t)

/-- `inMarkedD2 M2 w t`: `true` iff the latest `.d1`/`.d2` ancestor `≤ t` is marked by `M2`. -/
def inMarkedD2 {M : MinskyMachine} (M2 : Nat → Bool) (w : OmegaWord M) (t : Nat) : Bool :=
  match latestTrue (fun s => isD1 (w s) || isD2 (w s)) t with
  | some d => M2 d
  | none => false

/-- `inSecondOrLaterD3 w t`: `true` iff the latest `.d3` ancestor `≤ t` is NOT immediately after `.d2`
    (i.e. omits the first `.d3` child `d + 1` and all its `.d4` leaves in Views `5a_b`/`5b_b`). -/
def inSecondOrLaterD3 {M : MinskyMachine} (w : OmegaWord M) (t : Nat) : Bool :=
  match latestTrue (fun s => isD3 (w s)) t with
  | some d3p => 0 < d3p && !(isD2 (w (d3p - 1)))
  | none => false

/-- Unique `d2` offset selected by `X` inside depth-1 block `k` (returns `0` if malformed). -/
def selOffsetOf {M : MinskyMachine} (w X : OmegaWord M) (m : Nat → Nat) (k : Nat) : Nat :=
  if h : ∃ j, j < d1Deg w m k ∧ toBoolWord X (d2ChildPos w m k j) = true then
    Classical.choose h
  else 0

/-- Position `t` is the `off`-th `.d2` node starting at `X` in a depth-1 block having all 4 offsets
    `X, X+1, X+2, X+3` (exact lookahead specification of Appendix B.2 item 4). -/
def isOffsetD2 {M : MinskyMachine} (w X : OmegaWord M) (off : Fin 4) (t : Nat) : Bool :=
  decide (RTree4 w ∧ ROneD2 w X ∧
    ∃ m, SelStarts (fun s => isD1 (w s)) m ∧
      ∃ k, selOffsetOf w X m k + 3 < d1Deg w m k ∧
        t = d2ChildPos w m k (selOffsetOf w X m k + off.val))

/-- `d2HasGe2D3 w t`: `true` iff `t` is a `.d2` node whose subtree has `≥ 2` `.d3` children
    (exact 5-state lookahead specification of Appendix B.2 item 5). -/
def d2HasGe2D3 {M : MinskyMachine} (w : OmegaWord M) (t : Nat) : Bool :=
  decide (RTree4 w ∧ ∃ m, SelStarts (fun s => isD1 (w s)) m ∧
    ∃ k j, j < d1Deg w m k ∧ t = d2ChildPos w m k j ∧ 2 ≤ d2Deg w m k j)

/-- Helper building the markers `(M_v, D_v, L_v)` for decrement views `A ∪ B^{-1}` (Views `5a_b`/`5b_b`). -/
def decViewMarkers {M : MinskyMachine} (w : OmegaWord M) (isA isB : Nat → Bool) :
    (Nat → Bool) × (Nat → Bool) × (Nat → Bool) :=
  let isBValid : Nat → Bool := fun t => isB t && d2HasGe2D3 w t
  let Mv : Nat → Bool := fun t => isA t || isBValid t
  let Dv : Nat → Bool := fun t =>
    isD3 (w t) &&
      (inMarkedD2 isA w t || (inMarkedD2 isBValid w t && (0 < t && !(isD2 (w (t - 1))))))
  let Lv : Nat → Bool := fun t =>
    isD4 (w t) &&
      (inMarkedD2 isA w t || (inMarkedD2 isBValid w t && inSecondOrLaterD3 w t))
  (Mv, Dv, Lv)

/-- **All 9 Fixed Views (`viewMarkers v w X = (M_v, D_v, L_v)`)** matching Appendix B.2 verbatim:
    - `v1`: `flat(w)`
    - `v2`: `flat(X^←)` via the explicit 3-state automaton `(view2M, view2D, view2L)`
    - `v3`: `sub(w, X)`
    - `v4 b`: `X_b ∪ Y_b` (`b = false` → counter 1, `b = true` → counter 2)
    - `v5a b`: `X_b ∪ Y_b^{-1}` (for `inc_b`)
    - `v5b b`: `Y_b ∪ X_b^{-1}` (for `dec_b`) -/
def viewMarkers {M : MinskyMachine} (v : ViewIdx) (w X : OmegaWord M) :
    (Nat → Bool) × (Nat → Bool) × (Nat → Bool) :=
  match v with
  | .v1 => (fun t => isD1 (w t), fun t => isD2 (w t), fun t => isD4 (w t))
  | .v2 => (view2M w, view2D w X, view2L w X)
  | .v3 =>
    let M3 : Nat → Bool := fun t => isD2 (w t) && toBoolWord X t
    (M3, fun t => isD3 (w t) && inMarkedD2 M3 w t, fun t => isD4 (w t) && inMarkedD2 M3 w t)
  | .v4 b =>
    let offA : Fin 4 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let offB : Fin 4 := if b then ⟨3, by decide⟩ else ⟨2, by decide⟩
    let M4 : Nat → Bool := fun t => isOffsetD2 w X offA t || isOffsetD2 w X offB t
    (M4, fun t => isD3 (w t) && inMarkedD2 M4 w t, fun t => isD4 (w t) && inMarkedD2 M4 w t)
  | .v5a b =>
    let offA : Fin 4 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let offB : Fin 4 := if b then ⟨3, by decide⟩ else ⟨2, by decide⟩
    decViewMarkers w (isOffsetD2 w X offA) (isOffsetD2 w X offB)
  | .v5b b =>
    let offA : Fin 4 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let offB : Fin 4 := if b then ⟨3, by decide⟩ else ⟨2, by decide⟩
    decViewMarkers w (isOffsetD2 w X offB) (isOffsetD2 w X offA)

/-- `R_{lim,d3}(w, x, y)`: applies the 9-state `limNBA` across consecutive `.d3`/`.d4` positions,
    enforcing that all depth-3 degrees tend to `∞` (Appendix B.3(a)). -/
def LimD3Rel {M : MinskyMachine} (w x y : OmegaWord M) : Prop :=
  RTree4 w ∧ isBitWord x ∧ isBitWord y ∧
  ∃ p34, SelStarts (isD34 w) p34 ∧
    (∀ t, isD34 w t = false → toBoolWord x t = false ∧ toBoolWord y t = false) ∧
    limNBA.Accepts (fun i => isD3 (w (p34 i)))
      (pairTracks (fun i => toBoolWord x (p34 i)) (fun i => toBoolWord y (p34 i)))

theorem limD3Rel_irrefl {M : MinskyMachine} (w x : OmegaWord M) : ¬ LimD3Rel w x x := by
  rintro ⟨_, _, _, p34, _, _, hacc⟩
  exact limNBA_irrefl _ _ hacc

/-- Machine-independent fixed relational signature `τ_undec` (Proposition 28, Appendix B.4). -/
inductive TauUndec : Type where
  | rTree4
  | rOneD2
  | rLimD3
  | rLimSel (v : ViewIdx)
  | rD1Sel  (v : ViewIdx)
  | rAlt    (v : ViewIdx)
  | rSub    (v : ViewIdx)
  | rChoice (v : ViewIdx)
  | rPair   (v : ViewIdx)
  | rOdd
  | rFirst
  | rLast
  | rEvConstLbl
  | rInitLbl
  | rAccLbl
  | rChain
  | rDegEq1 (i : Fin 4)
  | rDegGe2 (i : Fin 4)
  | rOp     (op : MinskyOp)
  deriving DecidableEq

/-- Fixed arities of `τ_undec` matching Proposition 28 verbatim (`7`/`8`, `4`/`5`, `3`/`4`, `5`/`6`). -/
def arityUndec : TauUndec → Nat
  | .rTree4      => 1
  | .rOneD2      => 2
  | .rLimD3      => 3
  | .rLimSel .v1 => 7
  | .rLimSel _   => 8
  | .rD1Sel  .v1 => 4
  | .rD1Sel  _   => 5
  | .rAlt    .v1 => 3
  | .rAlt    _   => 4
  | .rSub    .v1 => 3
  | .rSub    _   => 4
  | .rChoice .v1 => 3
  | .rChoice _   => 4
  | .rPair   .v1 => 5
  | .rPair   _   => 6
  | .rOdd        => 2
  | .rFirst      => 2
  | .rLast       => 2
  | .rEvConstLbl => 2
  | .rInitLbl    => 2
  | .rAccLbl     => 2
  | .rChain      => 2
  | .rDegEq1 _   => 2
  | .rDegGe2 _   => 2
  | .rOp _       => 2

/-- Cofinal Minsky selector predicates on `(w, X)` (Section 5.4 & Proposition 28). -/
def CofinSelPred {M : MinskyMachine} (w X : OmegaWord M)
    (P : (m : Nat → Nat) → (k : Nat) → Prop) : Prop :=
  ROneD2 w X ∧ ∀ m, SelStarts (fun t => isD1 (w t)) m → ∃ N, ∀ k, N ≤ k → P m k

def ROddRel {M : MinskyMachine} (w X : OmegaWord M) : Prop :=
  CofinSelPred w X fun m k => selOffsetOf w X m k % 2 = 0

def RFirstRel {M : MinskyMachine} (w X : OmegaWord M) : Prop :=
  CofinSelPred w X fun m k => selOffsetOf w X m k = 0

def RLastRel {M : MinskyMachine} (w X : OmegaWord M) : Prop :=
  CofinSelPred w X fun m k => selOffsetOf w X m k + 2 = d1Deg w m k

def REvConstLblRel {M : MinskyMachine} (w X : OmegaWord M) : Prop :=
  ROneD2 w X ∧ ∀ m, SelStarts (fun t => isD1 (w t)) m →
    ∃ l : D2Label M, ∃ N, ∀ k, N ≤ k → w (d2ChildPos w m k (selOffsetOf w X m k)) = .d2 l

def RInitLblRel {M : MinskyMachine} (w X : OmegaWord M) : Prop :=
  CofinSelPred w X fun m k =>
    ∃ tIdx : Fin M.trans.length,
      w (d2ChildPos w m k (selOffsetOf w X m k)) = .d2 (some (some tIdx)) ∧
      (M.trans[tIdx.val]).src = M.qInit

def RAccLblRel {M : MinskyMachine} (w X : OmegaWord M) : Prop :=
  CofinSelPred w X fun m k =>
    w (d2ChildPos w m k (selOffsetOf w X m k)) = .d2 (some none)

def RChainRel {M : MinskyMachine} (w X : OmegaWord M) : Prop :=
  CofinSelPred w X fun m k =>
    let off := selOffsetOf w X m k
    off + 3 < d1Deg w m k ∧
    ∃ tIdx : Fin M.trans.length,
      w (d2ChildPos w m k off) = .d2 (some (some tIdx)) ∧
      ((off + 4 = d1Deg w m k ∧ (M.trans[tIdx.val]).dst = M.qAcc) ∨
       (off + 4 < d1Deg w m k ∧
        ∃ tIdx2 : Fin M.trans.length,
          w (d2ChildPos w m k (off + 2)) = .d2 (some (some tIdx2)) ∧
          (M.trans[tIdx2.val]).src = (M.trans[tIdx.val]).dst))

def RDegEq1Rel {M : MinskyMachine} (i : Fin 4) (w X : OmegaWord M) : Prop :=
  CofinSelPred w X fun m k =>
    selOffsetOf w X m k + i.val < d1Deg w m k ∧ d2Deg w m k (selOffsetOf w X m k + i.val) = 1

def RDegGe2Rel {M : MinskyMachine} (i : Fin 4) (w X : OmegaWord M) : Prop :=
  CofinSelPred w X fun m k =>
    selOffsetOf w X m k + i.val < d1Deg w m k ∧ 2 ≤ d2Deg w m k (selOffsetOf w X m k + i.val)

def ROpRel {M : MinskyMachine} (op : MinskyOp) (w X : OmegaWord M) : Prop :=
  CofinSelPred w X fun m k =>
    ∃ tIdx : Fin M.trans.length,
      w (d2ChildPos w m k (selOffsetOf w X m k)) = .d2 (some (some tIdx)) ∧
      (M.trans[tIdx.val]).op = op

/-- Structure `S(P_M)` over universe `U_M = Γ_M^ω` interpreting `τ_undec` (Proposition 28). -/
def minskyStruct (M : MinskyMachine) : RelStruct TauUndec arityUndec (OmegaWord M) where
  nonempty := ⟨fun _ => .bit false⟩
  interp := fun R xs =>
    match R with
    | .rTree4 => RTree4 (xs ⟨0, by simp [arityUndec]⟩)
    | .rOneD2 => ROneD2 (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
    | .rLimD3 => LimD3Rel (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩) (xs ⟨2, by simp [arityUndec]⟩)
    | .rLimSel v =>
      match v with
      | .v1 =>
        let vm := viewMarkers .v1 (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨0, by simp [arityUndec]⟩)
        selLimViewRel vm.1 vm.2.1 vm.2.2
          (xs ⟨1, by simp [arityUndec]⟩) (xs ⟨2, by simp [arityUndec]⟩) (xs ⟨3, by simp [arityUndec]⟩)
          (xs ⟨4, by simp [arityUndec]⟩) (xs ⟨5, by simp [arityUndec]⟩) (xs ⟨6, by simp [arityUndec]⟩)
      | .v2 | .v3 | .v4 _ | .v5a _ | .v5b _ =>
        let vm := viewMarkers v (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
        selLimViewRel vm.1 vm.2.1 vm.2.2
          (xs ⟨2, by simp [arityUndec]⟩) (xs ⟨3, by simp [arityUndec]⟩) (xs ⟨4, by simp [arityUndec]⟩)
          (xs ⟨5, by simp [arityUndec]⟩) (xs ⟨6, by simp [arityUndec]⟩) (xs ⟨7, by simp [arityUndec]⟩)
    | .rD1Sel v =>
      match v with
      | .v1 =>
        let vm := viewMarkers .v1 (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨0, by simp [arityUndec]⟩)
        d1SelViewRel vm.1 vm.2.1 (xs ⟨1, by simp [arityUndec]⟩) (xs ⟨2, by simp [arityUndec]⟩) (xs ⟨3, by simp [arityUndec]⟩)
      | .v2 | .v3 | .v4 _ | .v5a _ | .v5b _ =>
        let vm := viewMarkers v (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
        d1SelViewRel vm.1 vm.2.1 (xs ⟨2, by simp [arityUndec]⟩) (xs ⟨3, by simp [arityUndec]⟩) (xs ⟨4, by simp [arityUndec]⟩)
    | .rAlt v =>
      match v with
      | .v1 =>
        let vm := viewMarkers .v1 (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨0, by simp [arityUndec]⟩)
        ViewAltRel vm.1 (xs ⟨1, by simp [arityUndec]⟩) (xs ⟨2, by simp [arityUndec]⟩)
      | .v2 | .v3 | .v4 _ | .v5a _ | .v5b _ =>
        let vm := viewMarkers v (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
        ViewAltRel vm.1 (xs ⟨2, by simp [arityUndec]⟩) (xs ⟨3, by simp [arityUndec]⟩)
    | .rSub v =>
      match v with
      | .v1 =>
        let vm := viewMarkers .v1 (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨0, by simp [arityUndec]⟩)
        ViewSubRel vm.1 vm.2.2 (xs ⟨1, by simp [arityUndec]⟩) (xs ⟨2, by simp [arityUndec]⟩)
      | .v2 | .v3 | .v4 _ | .v5a _ | .v5b _ =>
        let vm := viewMarkers v (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
        ViewSubRel vm.1 vm.2.2 (xs ⟨2, by simp [arityUndec]⟩) (xs ⟨3, by simp [arityUndec]⟩)
    | .rChoice v =>
      match v with
      | .v1 =>
        let vm := viewMarkers .v1 (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨0, by simp [arityUndec]⟩)
        ViewChoiceRel vm.1 vm.2.1 (xs ⟨1, by simp [arityUndec]⟩) (xs ⟨2, by simp [arityUndec]⟩)
      | .v2 | .v3 | .v4 _ | .v5a _ | .v5b _ =>
        let vm := viewMarkers v (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
        ViewChoiceRel vm.1 vm.2.1 (xs ⟨2, by simp [arityUndec]⟩) (xs ⟨3, by simp [arityUndec]⟩)
    | .rPair v =>
      match v with
      | .v1 =>
        let vm := viewMarkers .v1 (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨0, by simp [arityUndec]⟩)
        ViewPairRel vm.1 (xs ⟨1, by simp [arityUndec]⟩) (xs ⟨2, by simp [arityUndec]⟩) (xs ⟨3, by simp [arityUndec]⟩) (xs ⟨4, by simp [arityUndec]⟩)
      | .v2 | .v3 | .v4 _ | .v5a _ | .v5b _ =>
        let vm := viewMarkers v (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
        ViewPairRel vm.1 (xs ⟨2, by simp [arityUndec]⟩) (xs ⟨3, by simp [arityUndec]⟩) (xs ⟨4, by simp [arityUndec]⟩) (xs ⟨5, by simp [arityUndec]⟩)
    | .rOdd        => ROddRel (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
    | .rFirst      => RFirstRel (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
    | .rLast       => RLastRel (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
    | .rEvConstLbl => REvConstLblRel (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
    | .rInitLbl    => RInitLblRel (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
    | .rAccLbl     => RAccLblRel (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
    | .rChain      => RChainRel (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
    | .rDegEq1 i   => RDegEq1Rel i (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
    | .rDegGe2 i   => RDegGe2Rel i (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)
    | .rOp op      => ROpRel op (xs ⟨0, by simp [arityUndec]⟩) (xs ⟨1, by simp [arityUndec]⟩)

/-! ### Exact Machine-Independent `Formula arityUndec 0` ASTs (`phiUndec` & `phiUndecPure`) -/

def fImp {k : Nat} (φ ψ : Formula arityUndec k) : Formula arityUndec k := .or (.neg φ) ψ
def fIff {k : Nat} (φ ψ : Formula arityUndec k) : Formula arityUndec k := .and (fImp φ ψ) (fImp ψ φ)
def fForall {k : Nat} (φ : Formula arityUndec (k + 1)) : Formula arityUndec k := .neg (.ex (.neg φ))

/-- Number of header arguments (`1` for `v1` = `[w]`, `2` for `v ≠ v1` = `[w, X]`). -/
abbrev viewHdr : ViewIdx → Nat
  | .v1 => 1
  | _   => 2

/-- Build a relation atom for view `v` with header vars `0` (and `1` if `v ≠ v1`) plus extra vars `es` (no `Fin.cast`!). -/
def viewArgs (v : ViewIdx) {k m n : Nat} (hn : n = viewHdr v + m)
    (es : Fin m → Fin k) (hk : viewHdr v ≤ k) : Fin n → Fin k := fun i =>
  if h0 : i.val < viewHdr v then ⟨i.val, Nat.lt_of_lt_of_le h0 hk⟩
  else es ⟨i.val - viewHdr v, by have := i.isLt; omega⟩

/-- Helper casting `arityUndec` of each view relation to `viewHdr v + m`. -/
theorem arity_rLimSel (v : ViewIdx) : arityUndec (.rLimSel v) = viewHdr v + 6 := by
  cases v <;> rfl
theorem arity_rD1Sel (v : ViewIdx) : arityUndec (.rD1Sel v) = viewHdr v + 3 := by
  cases v <;> rfl
theorem arity_rAlt (v : ViewIdx) : arityUndec (.rAlt v) = viewHdr v + 2 := by
  cases v <;> rfl
theorem arity_rSub (v : ViewIdx) : arityUndec (.rSub v) = viewHdr v + 2 := by
  cases v <;> rfl
theorem arity_rChoice (v : ViewIdx) : arityUndec (.rChoice v) = viewHdr v + 2 := by
  cases v <;> rfl
theorem arity_rPair (v : ViewIdx) : arityUndec (.rPair v) = viewHdr v + 4 := by
  cases v <;> rfl

/-- Exact `Bnd_v(w, [X], Z, G, C) := ¬ ∃ S ∃^ram x y : R_{lim,v}^{sel}(w, [X], Z, G, C, S, x, y)` (`Π_1`). -/
def fBndView (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k) (iZ iG iC : Fin k) : Formula arityUndec k :=
  .neg (.ex (.exRam (.rel (.rLimSel v)
    (viewArgs v (arity_rLimSel v) (k := k + 3) (m := 6)
      (fun j => match j.val with
        | 0 => ⟨iZ.val, by have := iZ.isLt; omega⟩
        | 1 => ⟨iG.val, by have := iG.isLt; omega⟩
        | 2 => ⟨iC.val, by have := iC.isLt; omega⟩
        | 3 => ⟨k, by omega⟩
        | 4 => ⟨k + 1, by omega⟩
        | _ => ⟨k + 2, by omega⟩) (by omega)))))

/-- Exact `Bnd_{d1,v}(w, [X]) := ¬ ∃ S ∃^ram x y : R_{d1,v}^{sel}(w, [X], S, x, y)` (`Π_1`). -/
def fBndD1View (v : ViewIdx) : Formula arityUndec (viewHdr v) :=
  let k := viewHdr v
  .neg (.ex (.exRam (.rel (.rD1Sel v)
    (viewArgs v (arity_rD1Sel v) (k := k + 3) (m := 3)
      (fun j => match j.val with
        | 0 => ⟨k, by omega⟩
        | 1 => ⟨k + 1, by omega⟩
        | _ => ⟨k + 2, by omega⟩) (by omega)))))

/-- Exact `AlmostConst_v(w, [X])` (`Π_6`, matching Proposition 28 Table verbatim!).
    Variables above `h := viewHdr v`:
    `h+0 = U, h+1 = V, h+2 = G1, h+3 = G2, h+4 = Ca, h+5 = Cb, h+6 = ZU, h+7 = ZV`. -/
def fAlmostConst (v : ViewIdx) : Formula arityUndec (viewHdr v) :=
  let h := viewHdr v
  let rPair : Formula arityUndec (h + 8) :=
    .rel (.rPair v) (viewArgs v (arity_rPair v) (k := h + 8) (m := 4)
      (fun j => match j.val with
        | 0 => ⟨h, by omega⟩
        | 1 => ⟨h + 1, by omega⟩
        | 2 => ⟨h + 6, by omega⟩
        | _ => ⟨h + 7, by omega⟩) (by omega))
  let bndU : Formula arityUndec (h + 8) :=
    fBndView v (k := h + 8) (by omega) ⟨h + 6, by omega⟩ ⟨h + 2, by omega⟩ ⟨h + 4, by omega⟩
  let bndV : Formula arityUndec (h + 8) :=
    fBndView v (k := h + 8) (by omega) ⟨h + 7, by omega⟩ ⟨h + 3, by omega⟩ ⟨h + 5, by omega⟩
  let fAsym : Formula arityUndec (h + 6) :=
    .neg (.ex (.ex (.and rPair (.neg (fIff bndU bndV)))))
  let rChV : Formula arityUndec (h + 6) :=
    .rel (.rChoice v) (viewArgs v (arity_rChoice v) (k := h + 6) (m := 2)
      (fun j => if j.val = 0 then ⟨h + 1, by omega⟩ else ⟨h + 5, by omega⟩) (by omega))
  let rChU : Formula arityUndec (h + 5) :=
    .rel (.rChoice v) (viewArgs v (arity_rChoice v) (k := h + 5) (m := 2)
      (fun j => if j.val = 0 then ⟨h, by omega⟩ else ⟨h + 4, by omega⟩) (by omega))
  let fMix : Formula arityUndec (h + 4) :=
    .neg (.ex (.and rChU (.neg (.ex (.and rChV fAsym)))))
  let rSubV : Formula arityUndec (h + 4) :=
    .rel (.rSub v) (viewArgs v (arity_rSub v) (k := h + 4) (m := 2)
      (fun j => if j.val = 0 then ⟨h + 1, by omega⟩ else ⟨h + 3, by omega⟩) (by omega))
  let rAltUV : Formula arityUndec (h + 3) :=
    .rel (.rAlt v) (viewArgs v (arity_rAlt v) (k := h + 3) (m := 2)
      (fun j => if j.val = 0 then ⟨h, by omega⟩ else ⟨h + 1, by omega⟩) (by omega))
  let rSubU : Formula arityUndec (h + 3) :=
    .rel (.rSub v) (viewArgs v (arity_rSub v) (k := h + 3) (m := 2)
      (fun j => if j.val = 0 then ⟨h, by omega⟩ else ⟨h + 2, by omega⟩) (by omega))
  -- `∀ U, V, G1 : ((R_alt ∧ R_subU) → ∃ G2 : (R_subV ∧ Mix))` = `¬ ∃ U, V, G1 : (R_alt ∧ R_subU ∧ ¬ ∃ G2 : (R_subV ∧ Mix))` (`Π_6`)
  let fAll : Formula arityUndec h :=
    .neg (.ex (.ex (.ex (.and (.and rAltUV rSubU) (.neg (.ex (.and rSubV fMix)))))))
  .and (fBndD1View v) fAll

/-- Helper for binary `(w, X)` relation atoms at `k = 2`. -/
def rel2 (R : TauUndec) (_hAr : arityUndec R = 2) : Formula arityUndec 2 :=
  .rel R (fun i => if i.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩)

/-- `LimInf_{d3}(w) := ∃^ram x, y : R_{lim,d3}(w, x, y)` at `k = 1` (`Σ_1`). -/
def fLimInfD3 : Formula arityUndec 1 :=
  .exRam (.rel .rLimD3 (fun i => match i.val with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩))

/-- `IsSel(w, X) := R_oneD2(w, X) ∧ AlmostConst_2(w, X)` at `k = 2` (`Π_6`). -/
def fIsSel : Formula arityUndec 2 :=
  .and (rel2 .rOneD2 rfl) (fAlmostConst .v2)

/-- Operation formula `Φ_op(w, X)` (`Π_6`) for each of the 6 Minsky operations. -/
def fOpCheck : MinskyOp → Formula arityUndec 2
  | .inc1 =>
    .and (.and (rel2 (.rDegGe2 ⟨2, by decide⟩) rfl) (fAlmostConst (.v5a false)))
         (fAlmostConst (.v4 true))
  | .dec1 =>
    .and (.and (rel2 (.rDegGe2 ⟨0, by decide⟩) rfl) (fAlmostConst (.v5b false)))
         (fAlmostConst (.v4 true))
  | .zero1 =>
    .and (.and (rel2 (.rDegEq1 ⟨0, by decide⟩) rfl) (rel2 (.rDegEq1 ⟨2, by decide⟩) rfl))
         (fAlmostConst (.v4 true))
  | .inc2 =>
    .and (.and (rel2 (.rDegGe2 ⟨3, by decide⟩) rfl) (fAlmostConst (.v5a true)))
         (fAlmostConst (.v4 false))
  | .dec2 =>
    .and (.and (rel2 (.rDegGe2 ⟨1, by decide⟩) rfl) (fAlmostConst (.v5b true)))
         (fAlmostConst (.v4 false))
  | .zero2 =>
    .and (.and (rel2 (.rDegEq1 ⟨1, by decide⟩) rfl) (rel2 (.rDegEq1 ⟨3, by decide⟩) rfl))
         (fAlmostConst (.v4 false))

/-- `CheckStep(w, X)` (`Π_6`) matching Section 5.4 and Proposition 28 verbatim! -/
def fCheckStep : Formula arityUndec 2 :=
  let rOdd := rel2 .rOdd rfl
  let rFirst := rel2 .rFirst rfl
  let rLast := rel2 .rLast rfl
  let opDisj : Formula arityUndec 2 :=
    .or (.and (rel2 (.rOp .inc1) rfl) (fOpCheck .inc1))
    (.or (.and (rel2 (.rOp .dec1) rfl) (fOpCheck .dec1))
    (.or (.and (rel2 (.rOp .zero1) rfl) (fOpCheck .zero1))
    (.or (.and (rel2 (.rOp .inc2) rfl) (fOpCheck .inc2))
    (.or (.and (rel2 (.rOp .dec2) rfl) (fOpCheck .dec2))
         (.and (rel2 (.rOp .zero2) rfl) (fOpCheck .zero2))))))
  let nonLastCheck : Formula arityUndec 2 :=
    fImp (.and rOdd (.neg rLast)) (.and (rel2 .rChain rfl) opDisj)
  let firstCheck : Formula arityUndec 2 :=
    fImp rFirst (.and (rel2 .rInitLbl rfl)
      (.and (rel2 (.rDegEq1 ⟨0, by decide⟩) rfl) (rel2 (.rDegEq1 ⟨1, by decide⟩) rfl)))
  let lastCheck : Formula arityUndec 2 :=
    fImp rLast (rel2 .rAccLbl rfl)
  let oddLblCheck : Formula arityUndec 2 :=
    fImp rOdd (rel2 .rEvConstLbl rfl)
  .and (fAlmostConst .v3)
    (.and oddLblCheck (.and firstCheck (.and lastCheck nonLastCheck)))

/-- **Exact Machine-Independent Fixed `Σ_8[∃, ∃^ram]` Sentence `φ_undec`** (Theorem 8(2), Prop. 28). -/
def phiUndec : Formula arityUndec 0 :=
  .ex (.and (.rel .rTree4 (fun _ => ⟨0, by decide⟩))
    (.and fLimInfD3
      (.and (fAlmostConst .v1)
        (.neg (.ex (.and fIsSel (.neg fCheckStep)))))))

/-- **Exact Machine-Independent Fixed Pure `Σ_8[∃^ram]` Sentence `φ̃_undec`** (Theorem 8(2), Prop. 28). -/
def phiUndecPure : Formula arityUndec 0 :=
  replaceExWithDummyRam phiUndec

/-! ### Kernel-Checked `InSigma 8` & `IrreflRamseyFO` Proofs -/

def QOmegaRam : QAllow := { hasEx := true, hasRam := true }
def QPureRam  : QAllow := { hasRam := true }

theorem inSigma_mono_step {τ : Type u} {arity : τ → Nat} {Q : QAllow} {n k : Nat} {φ : Formula arity k}
    (h : InSigma n Q φ) : InSigma (n + 1) Q φ :=
  .base (.base h)

theorem inBoolComb_mono {τ : Type u} {arity : τ → Nat} {Q : QAllow} {n k : Nat} {φ : Formula arity k}
    (h : InBoolComb (InSigma n Q) φ) : InBoolComb (InSigma (n + 1) Q) φ := by
  induction h with
  | base h' => exact .base (inSigma_mono_step h')
  | bot => exact .bot
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | and _ _ ih1 ih2 => exact .and ih1 ih2
  | neg _ ih => exact .neg ih

theorem inBoolComb_of_isQF {τ : Type u} {arity : τ → Nat} {Q : QAllow} {k : Nat} {φ : Formula arity k}
    (h : IsQF φ) : ∀ n, InBoolComb (InSigma n Q) φ
  | 0 => .base h
  | n + 1 => inBoolComb_mono (inBoolComb_of_isQF h n)

theorem fBndView_inB1 (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k) (iZ iG iC : Fin k) :
    InBoolComb (InSigma 1 QOmegaRam) (fBndView v hk iZ iG iC) :=
  .neg (.base (.ex rfl (.exRam rfl (.base (.base (.rel _ _))))))

theorem fBndD1View_inB1 (v : ViewIdx) :
    InBoolComb (InSigma 1 QOmegaRam) (fBndD1View v) :=
  .neg (.base (.ex rfl (.exRam rfl (.base (.base (.rel _ _))))))

theorem fAlmostConst_inB6 (v : ViewIdx) :
    InBoolComb (InSigma 6 QOmegaRam) (fAlmostConst v) := by
  dsimp only [fAlmostConst, fIff, fImp]
  have hB1 := fBndD1View_inB1 v
  have hB6 : InBoolComb (InSigma 6 QOmegaRam) (fBndD1View v) :=
    inBoolComb_mono (inBoolComb_mono (inBoolComb_mono (inBoolComb_mono (inBoolComb_mono hB1))))
  have hBndU := fBndView_inB1 v (k := viewHdr v + 8) (by omega)
    ⟨viewHdr v + 6, by omega⟩ ⟨viewHdr v + 2, by omega⟩ ⟨viewHdr v + 4, by omega⟩
  have hBndV := fBndView_inB1 v (k := viewHdr v + 8) (by omega)
    ⟨viewHdr v + 7, by omega⟩ ⟨viewHdr v + 3, by omega⟩ ⟨viewHdr v + 5, by omega⟩
  apply InBoolComb.and hB6
  apply InBoolComb.neg; apply InBoolComb.base
  apply SigmaStep.ex rfl; apply SigmaStep.ex rfl; apply SigmaStep.ex rfl
  apply SigmaStep.base; apply InBoolComb.and
  · exact .and (inBoolComb_of_isQF (.rel _ _) 5) (inBoolComb_of_isQF (.rel _ _) 5)
  · apply InBoolComb.neg; apply InBoolComb.base
    apply SigmaStep.ex rfl; apply SigmaStep.base
    apply InBoolComb.and (inBoolComb_of_isQF (.rel _ _) 4)
    apply InBoolComb.neg; apply InBoolComb.base
    apply SigmaStep.ex rfl; apply SigmaStep.base
    apply InBoolComb.and (inBoolComb_of_isQF (.rel _ _) 3)
    apply InBoolComb.neg; apply InBoolComb.base
    apply SigmaStep.ex rfl; apply SigmaStep.base
    apply InBoolComb.and (inBoolComb_of_isQF (.rel _ _) 2)
    apply InBoolComb.neg; apply InBoolComb.base
    apply SigmaStep.ex rfl; apply SigmaStep.ex rfl; apply SigmaStep.base
    apply InBoolComb.and (inBoolComb_of_isQF (.rel _ _) 1)
    exact .neg (.and (.or (.neg hBndU) hBndV) (.or (.neg hBndV) hBndU))

theorem fIsSel_inB6 : InBoolComb (InSigma 6 QOmegaRam) fIsSel :=
  .and (inBoolComb_of_isQF (.rel _ _) 6) (fAlmostConst_inB6 .v2)

theorem fOpCheck_inB6 (op : MinskyOp) : InBoolComb (InSigma 6 QOmegaRam) (fOpCheck op) := by
  cases op with
  | inc1  => exact .and (.and (inBoolComb_of_isQF (.rel _ _) 6) (fAlmostConst_inB6 (.v5a false))) (fAlmostConst_inB6 (.v4 true))
  | dec1  => exact .and (.and (inBoolComb_of_isQF (.rel _ _) 6) (fAlmostConst_inB6 (.v5b false))) (fAlmostConst_inB6 (.v4 true))
  | zero1 => exact .and (.and (inBoolComb_of_isQF (.rel _ _) 6) (inBoolComb_of_isQF (.rel _ _) 6)) (fAlmostConst_inB6 (.v4 true))
  | inc2  => exact .and (.and (inBoolComb_of_isQF (.rel _ _) 6) (fAlmostConst_inB6 (.v5a true))) (fAlmostConst_inB6 (.v4 false))
  | dec2  => exact .and (.and (inBoolComb_of_isQF (.rel _ _) 6) (fAlmostConst_inB6 (.v5b true))) (fAlmostConst_inB6 (.v4 false))
  | zero2 => exact .and (.and (inBoolComb_of_isQF (.rel _ _) 6) (inBoolComb_of_isQF (.rel _ _) 6)) (fAlmostConst_inB6 (.v4 false))

theorem fCheckStep_inB6 : InBoolComb (InSigma 6 QOmegaRam) fCheckStep := by
  dsimp only [fCheckStep, fImp]
  have hq : ∀ (R : TauUndec) (h : arityUndec R = 2), InBoolComb (InSigma 6 QOmegaRam) (rel2 R h) :=
    fun _ _ => inBoolComb_of_isQF (.rel _ _) 6
  refine .and (fAlmostConst_inB6 .v3) (.and (.or (.neg (hq _ _)) (hq _ _))
    (.and (.or (.neg (hq _ _)) (.and (hq _ _) (.and (hq _ _) (hq _ _))))
      (.and (.or (.neg (hq _ _)) (hq _ _))
        (.or (.neg (.and (hq _ _) (.neg (hq _ _))))
          (.and (hq _ _)
            (.or (.and (hq _ _) (fOpCheck_inB6 .inc1))
            (.or (.and (hq _ _) (fOpCheck_inB6 .dec1))
            (.or (.and (hq _ _) (fOpCheck_inB6 .zero1))
            (.or (.and (hq _ _) (fOpCheck_inB6 .inc2))
            (.or (.and (hq _ _) (fOpCheck_inB6 .dec2))
                 (.and (hq _ _) (fOpCheck_inB6 .zero2))))))))))))

/-- **Kernel-Checked `Σ_8[∃, ∃^ram]` Alternation Membership of `phiUndec` (Proposition 28)**! -/
theorem phiUndec_inSigma8 : InSigma 8 QOmegaRam phiUndec := by
  dsimp only [phiUndec]
  have hLim1 : InSigma 1 QOmegaRam fLimInfD3 := .exRam rfl (.base (.base (.rel _ _)))
  have hLim7 : InBoolComb (InSigma 7 QOmegaRam) fLimInfD3 :=
    inBoolComb_mono (inBoolComb_mono (inBoolComb_mono (inBoolComb_mono (inBoolComb_mono (inBoolComb_mono (.base hLim1))))))
  have hAC1 : InBoolComb (InSigma 7 QOmegaRam) (fAlmostConst .v1) :=
    inBoolComb_mono (fAlmostConst_inB6 .v1)
  have hAllX : InBoolComb (InSigma 7 QOmegaRam) (.neg (.ex (.and fIsSel (.neg fCheckStep)))) :=
    .neg (.base (.ex rfl (.base (.and fIsSel_inB6 (.neg fCheckStep_inB6)))))
  exact .ex rfl (.base (.and (inBoolComb_of_isQF (.rel _ _) 7) (.and hLim7 (.and hAC1 hAllX))))

/-- `replaceExWithDummyRam` preserves `InSigma n` while eliminating all `∃` into pure `∃^ram`! -/
theorem isQF_replaceExWithDummyRam {τ : Type u} {arity : τ → Nat} :
    ∀ {k : Nat} {φ : Formula arity k}, IsQF φ → IsQF (replaceExWithDummyRam φ)
  | _, _, .bot => .bot
  | _, _, .eq _ _ => .eq _ _
  | _, _, .rel _ _ => .rel _ _
  | _, _, .or h1 h2 => .or (isQF_replaceExWithDummyRam h1) (isQF_replaceExWithDummyRam h2)
  | _, _, .and h1 h2 => .and (isQF_replaceExWithDummyRam h1) (isQF_replaceExWithDummyRam h2)
  | _, _, .neg h => .neg (isQF_replaceExWithDummyRam h)

theorem inBoolComb_replaceExWithDummyRam {τ : Type u} {arity : τ → Nat}
    {F G : {k : Nat} → Formula arity k → Prop}
    (hFG : ∀ {k} {φ : Formula arity k}, F φ → G (replaceExWithDummyRam φ)) :
    ∀ {k : Nat} {φ : Formula arity k}, InBoolComb F φ → InBoolComb G (replaceExWithDummyRam φ)
  | _, _, .base h => .base (hFG h)
  | _, _, .bot => .bot
  | _, _, .or h1 h2 => .or (inBoolComb_replaceExWithDummyRam hFG h1) (inBoolComb_replaceExWithDummyRam hFG h2)
  | _, _, .and h1 h2 => .and (inBoolComb_replaceExWithDummyRam hFG h1) (inBoolComb_replaceExWithDummyRam hFG h2)
  | _, _, .neg h => .neg (inBoolComb_replaceExWithDummyRam hFG h)

theorem inSigma_replaceExWithDummyRam {τ : Type u} {arity : τ → Nat} :
    ∀ (n : Nat) {k : Nat} {φ : Formula arity k},
      InSigma n QOmegaRam φ → InSigma n QPureRam (replaceExWithDummyRam φ)
  | 0, _, _, h => isQF_replaceExWithDummyRam h
  | n + 1, _, _, h => by
    have hstep : ∀ {k : Nat} {ψ : Formula arity k},
        SigmaStep QOmegaRam (InBoolComb (InSigma n QOmegaRam)) ψ →
        SigmaStep QPureRam (InBoolComb (InSigma n QPureRam)) (replaceExWithDummyRam ψ) := by
      intro k ψ hs
      induction hs with
      | base hb => exact .base (inBoolComb_replaceExWithDummyRam (fun h' => inSigma_replaceExWithDummyRam n h') hb)
      | or _ _ ih1 ih2 => exact .or ih1 ih2
      | and _ _ ih1 ih2 => exact .and ih1 ih2
      | @ex k' φ' _ _ ih =>
        exact .exRam rfl (sigmaStep_mapVars (fun f _ h => inBoolComb_mapVars (fun f' _ h' => inSigma_mapVars n QPureRam f' h') f h) (wkLeft (k' + 1) 1) ih)
      | exRam _ _ ih => exact .exRam rfl ih
      | exInf hQ _ => exact nomatch hQ
      | exUnc hQ _ => exact nomatch hQ
      | exMod hQ _ _ _ => exact nomatch hQ
    exact hstep h

/-- **Kernel-Checked Pure `Σ_8[∃^ram]` Alternation Membership of `phiUndecPure` (Proposition 28)**! -/
theorem phiUndecPure_inSigma8 : InSigma 8 QPureRam phiUndecPure :=
  inSigma_replaceExWithDummyRam 8 phiUndec_inSigma8

theorem snoc2_at_k {U : Type v} {k : Nat} (env : Fin k → U) (x y : U) :
    snoc2 env x y ⟨k, by omega⟩ = x := by
  dsimp only [snoc2]; rw [dite_eq_right (Nat.lt_irrefl k), ite_eq_left rfl]

theorem snoc2_at_k1 {U : Type v} {k : Nat} (env : Fin k → U) (x y : U) :
    snoc2 env x y ⟨k + 1, by omega⟩ = y := by
  dsimp only [snoc2]
  have h1 : ¬ (k + 1 < k) := by omega
  have h2 : k + 1 ≠ k := by omega
  rw [dite_eq_right h1, ite_eq_right h2]

theorem snoc2_at_lt {U : Type v} {k : Nat} (env : Fin k → U) (x y : U) (i : Nat) (hi : i < k) :
    snoc2 env x y ⟨i, by omega⟩ = env ⟨i, hi⟩ := by
  dsimp only [snoc2]; rw [dite_eq_left hi]

theorem snoc1_at_k {U : Type v} {k : Nat} (env : Fin k → U) (x : U) :
    snoc1 env x ⟨k, Nat.lt_succ_self k⟩ = x := by
  dsimp only [snoc1]; rw [dite_eq_right (Nat.lt_irrefl k)]

theorem snoc1_at_lt {U : Type v} {k : Nat} (env : Fin k → U) (x : U) (i : Nat) (hi : i < k) :
    snoc1 env x ⟨i, Nat.lt_succ_of_lt hi⟩ = env ⟨i, hi⟩ := by
  dsimp only [snoc1]; rw [dite_eq_left hi]

/-- Extract the header `(w, X)` markers for view `v` from an environment of length `viewHdr v`. -/
def viewEnvMarkers {M : MinskyMachine} (v : ViewIdx) (env : Fin (viewHdr v) → OmegaWord M) :
    (Nat → Bool) × (Nat → Bool) × (Nat → Bool) :=
  match v with
  | .v1 => viewMarkers .v1 (env ⟨0, by simp [viewHdr]⟩) (env ⟨0, by simp [viewHdr]⟩)
  | .v2 | .v3 | .v4 _ | .v5a _ | .v5b _ =>
    viewMarkers v (env ⟨0, by simp [viewHdr]⟩) (env ⟨1, by simp [viewHdr]⟩)

/-- Project the header prefix of any extended environment `env : Fin k → OmegaWord M`. -/
def viewEnvPrefix {M : MinskyMachine} (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k)
    (env : Fin k → OmegaWord M) : Fin (viewHdr v) → OmegaWord M :=
  fun i => env ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

theorem viewEnvPrefix_snoc1 {M : MinskyMachine} (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k)
    (env : Fin k → OmegaWord M) (x : OmegaWord M) :
    viewEnvPrefix v (k := k + 1) (by omega) (snoc1 env x) = viewEnvPrefix v hk env := by
  funext i; dsimp only [viewEnvPrefix]; exact snoc1_at_lt env x i.val (Nat.lt_of_lt_of_le i.isLt hk)

theorem viewEnvPrefix_snoc2 {M : MinskyMachine} (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k)
    (env : Fin k → OmegaWord M) (x y : OmegaWord M) :
    viewEnvPrefix v (k := k + 2) (by omega) (snoc2 env x y) = viewEnvPrefix v hk env := by
  funext i; dsimp only [viewEnvPrefix]; exact snoc2_at_lt env x y i.val (Nat.lt_of_lt_of_le i.isLt hk)

theorem viewEnvPrefix_self {M : MinskyMachine} (v : ViewIdx) (env : Fin (viewHdr v) → OmegaWord M) :
    viewEnvPrefix v (Nat.le_refl _) env = env := by
  funext i; rfl

theorem minskyStruct_rLimSel (M : MinskyMachine) (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k)
    (es : Fin 6 → Fin k) (env : Fin k → OmegaWord M) :
    (minskyStruct M).interp (.rLimSel v) (fun l => env (viewArgs v (arity_rLimSel v) es hk l)) ↔
      let vm := viewEnvMarkers v (viewEnvPrefix v hk env)
      selLimViewRel vm.1 vm.2.1 vm.2.2
        (env (es ⟨0, by decide⟩)) (env (es ⟨1, by decide⟩)) (env (es ⟨2, by decide⟩))
        (env (es ⟨3, by decide⟩)) (env (es ⟨4, by decide⟩)) (env (es ⟨5, by decide⟩)) := by
  cases v <;> rfl

theorem minskyStruct_rD1Sel (M : MinskyMachine) (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k)
    (es : Fin 3 → Fin k) (env : Fin k → OmegaWord M) :
    (minskyStruct M).interp (.rD1Sel v) (fun l => env (viewArgs v (arity_rD1Sel v) es hk l)) ↔
      let vm := viewEnvMarkers v (viewEnvPrefix v hk env)
      d1SelViewRel vm.1 vm.2.1
        (env (es ⟨0, by decide⟩)) (env (es ⟨1, by decide⟩)) (env (es ⟨2, by decide⟩)) := by
  cases v <;> rfl

theorem minskyStruct_rAlt (M : MinskyMachine) (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k)
    (es : Fin 2 → Fin k) (env : Fin k → OmegaWord M) :
    (minskyStruct M).interp (.rAlt v) (fun l => env (viewArgs v (arity_rAlt v) es hk l)) ↔
      let vm := viewEnvMarkers v (viewEnvPrefix v hk env)
      ViewAltRel vm.1 (env (es ⟨0, by decide⟩)) (env (es ⟨1, by decide⟩)) := by
  cases v <;> rfl

theorem minskyStruct_rSub (M : MinskyMachine) (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k)
    (es : Fin 2 → Fin k) (env : Fin k → OmegaWord M) :
    (minskyStruct M).interp (.rSub v) (fun l => env (viewArgs v (arity_rSub v) es hk l)) ↔
      let vm := viewEnvMarkers v (viewEnvPrefix v hk env)
      ViewSubRel vm.1 vm.2.2 (env (es ⟨0, by decide⟩)) (env (es ⟨1, by decide⟩)) := by
  cases v <;> rfl

theorem minskyStruct_rChoice (M : MinskyMachine) (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k)
    (es : Fin 2 → Fin k) (env : Fin k → OmegaWord M) :
    (minskyStruct M).interp (.rChoice v) (fun l => env (viewArgs v (arity_rChoice v) es hk l)) ↔
      let vm := viewEnvMarkers v (viewEnvPrefix v hk env)
      ViewChoiceRel vm.1 vm.2.1 (env (es ⟨0, by decide⟩)) (env (es ⟨1, by decide⟩)) := by
  cases v <;> rfl

theorem minskyStruct_rPair (M : MinskyMachine) (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k)
    (es : Fin 4 → Fin k) (env : Fin k → OmegaWord M) :
    (minskyStruct M).interp (.rPair v) (fun l => env (viewArgs v (arity_rPair v) es hk l)) ↔
      let vm := viewEnvMarkers v (viewEnvPrefix v hk env)
      ViewPairRel vm.1 (env (es ⟨0, by decide⟩)) (env (es ⟨1, by decide⟩))
        (env (es ⟨2, by decide⟩)) (env (es ⟨3, by decide⟩)) := by
  cases v <;> rfl

/-- **Strict Irreflexivity of ALL `∃^ram` Kernels in `phiUndec`** (driving `pad_irreflRamsey_iff`!). -/
theorem fBndView_irreflRamsey (M : MinskyMachine) (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k)
    (iZ iG iC : Fin k) : IrreflRamseyFO (minskyStruct M) (fBndView v hk iZ iG iC) := by
  refine ⟨trivial, fun env x h => ?_⟩
  dsimp only [Formula.eval] at h
  rw [minskyStruct_rLimSel] at h
  simp only [] at h
  rw [snoc2_at_k, snoc2_at_k1] at h
  exact selLimViewRel_irrefl _ _ _ _ _ _ _ _ h

theorem fBndD1View_irreflRamsey (M : MinskyMachine) (v : ViewIdx) :
    IrreflRamseyFO (minskyStruct M) (fBndD1View v) := by
  refine ⟨trivial, fun env x h => ?_⟩
  dsimp only [Formula.eval] at h
  rw [minskyStruct_rD1Sel] at h
  simp only [] at h
  rw [snoc2_at_k, snoc2_at_k1] at h
  exact d1SelViewRel_irrefl _ _ _ _ h

theorem fAlmostConst_irreflRamsey (M : MinskyMachine) (v : ViewIdx) :
    IrreflRamseyFO (minskyStruct M) (fAlmostConst v) := by
  refine ⟨fBndD1View_irreflRamsey M v, ⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, ⟨trivial,
    ⟨trivial, ⟨⟨fBndView_irreflRamsey M v _ _ _ _, fBndView_irreflRamsey M v _ _ _ _⟩,
      ⟨fBndView_irreflRamsey M v _ _ _ _, fBndView_irreflRamsey M v _ _ _ _⟩⟩⟩⟩⟩⟩⟩⟩

theorem phiUndec_irreflRamsey (M : MinskyMachine) :
    IrreflRamseyFO (minskyStruct M) phiUndec := by
  have hLim : IrreflRamseyFO (minskyStruct M) fLimInfD3 :=
    ⟨trivial, fun env x h => limD3Rel_irrefl _ _ h⟩
  have hIsSel : IrreflRamseyFO (minskyStruct M) fIsSel := ⟨trivial, fAlmostConst_irreflRamsey M .v2⟩
  have hOp : ∀ op, IrreflRamseyFO (minskyStruct M) (fOpCheck op) := fun op => by
    cases op with
    | inc1 | dec1 | inc2 | dec2 => exact ⟨⟨trivial, fAlmostConst_irreflRamsey M _⟩, fAlmostConst_irreflRamsey M _⟩
    | zero1 | zero2 => exact ⟨⟨trivial, trivial⟩, fAlmostConst_irreflRamsey M _⟩
  have hCS : IrreflRamseyFO (minskyStruct M) fCheckStep :=
    ⟨fAlmostConst_irreflRamsey M .v3,
      ⟨⟨trivial, trivial⟩,
        ⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
          ⟨⟨trivial, trivial⟩,
            ⟨⟨trivial, trivial⟩, ⟨trivial,
              ⟨⟨trivial, hOp .inc1⟩, ⟨⟨trivial, hOp .dec1⟩, ⟨⟨trivial, hOp .zero1⟩,
                ⟨⟨trivial, hOp .inc2⟩, ⟨⟨trivial, hOp .dec2⟩, ⟨trivial, hOp .zero2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  exact ⟨trivial, ⟨hLim, ⟨fAlmostConst_irreflRamsey M .v1, ⟨hIsSel, hCS⟩⟩⟩⟩

/-! ## 6. End-to-End Proposition 28 / Theorem 8(2) Soundness, Completeness, & Pure-Ramsey Transfer -/

/-! ### 6.1 Exact `Formula.eval` Bridges for `fAlmostConst`, `fLimInfD3`, and `d3_leaves_tend_to_inf` -/

theorem prop_imp_of_or (P Q : Prop) : (¬ P ∨ Q) ↔ (P → Q) :=
  ⟨fun h hp => h.elim (fun hnp => absurd hp hnp) id,
   fun h => (Classical.em P).elim (fun hp => Or.inr (h hp)) Or.inl⟩

theorem prop_iff_of_or (P Q : Prop) : ((¬ P ∨ Q) ∧ (¬ Q ∨ P)) ↔ (P ↔ Q) := by
  rw [prop_imp_of_or, prop_imp_of_or]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

theorem not_exists_and_not_iff {α : Type u} {P Q : α → Prop} :
    (¬ ∃ x, P x ∧ ¬ Q x) ↔ ∀ x, P x → Q x := by
  constructor
  · intro h x hp; exact Classical.byContradiction fun hnq => h ⟨x, hp, hnq⟩
  · rintro h ⟨x, hp, hnq⟩; exact hnq (h x hp)

theorem fBndView_eval_iff (M : MinskyMachine) (v : ViewIdx) {k : Nat} (hk : viewHdr v ≤ k)
    (iZ iG iC : Fin k) (env : Fin k → OmegaWord M) :
    (fBndView v hk iZ iG iC).eval (minskyStruct M) env ↔
      let vm := viewEnvMarkers v (viewEnvPrefix v hk env)
      ¬ ∃ S : OmegaWord M, ExistsRam (OmegaWord M)
        (selLimViewRel vm.1 vm.2.1 vm.2.2 (env iZ) (env iG) (env iC) S) := by
  dsimp only [fBndView, Formula.eval]
  apply not_congr; apply exists_congr; intro S
  have hbody : ∀ x y : OmegaWord M,
      (minskyStruct M).interp (.rLimSel v) (fun l => snoc2 (snoc1 env S) x y
        (viewArgs v (arity_rLimSel v) (k := k + 3) (m := 6)
          (fun j => match j.val with
            | 0 => ⟨iZ.val, by have := iZ.isLt; omega⟩
            | 1 => ⟨iG.val, by have := iG.isLt; omega⟩
            | 2 => ⟨iC.val, by have := iC.isLt; omega⟩
            | 3 => ⟨k, by omega⟩
            | 4 => ⟨k + 1, by omega⟩
            | _ => ⟨k + 2, by omega⟩) (by omega) l)) ↔
      let vm := viewEnvMarkers v (viewEnvPrefix v hk env)
      selLimViewRel vm.1 vm.2.1 vm.2.2 (env iZ) (env iG) (env iC) S x y := by
    intro x y
    rw [minskyStruct_rLimSel]
    have hpre : viewEnvPrefix v (k := k + 3) (by omega) (snoc2 (snoc1 env S) x y) = viewEnvPrefix v hk env := by
      rw [viewEnvPrefix_snoc2 (hk := by omega), viewEnvPrefix_snoc1 (hk := hk)]
    rw [hpre]
    simp only []
    rw [snoc2_at_lt _ _ _ iZ.val (by have := iZ.isLt; omega), snoc1_at_lt _ _ iZ.val iZ.isLt,
        snoc2_at_lt _ _ _ iG.val (by have := iG.isLt; omega), snoc1_at_lt _ _ iG.val iG.isLt,
        snoc2_at_lt _ _ _ iC.val (by have := iC.isLt; omega), snoc1_at_lt _ _ iC.val iC.isLt,
        snoc2_at_lt _ _ _ k (by omega), snoc1_at_k,
        snoc2_at_k, snoc2_at_k1]
  exact ⟨fun ⟨f, hinj, hcl⟩ => ⟨f, hinj, fun i j hij => (hbody _ _).mp (hcl i j hij)⟩,
         fun ⟨f, hinj, hcl⟩ => ⟨f, hinj, fun i j hij => (hbody _ _).mpr (hcl i j hij)⟩⟩

theorem fBndD1View_eval_iff (M : MinskyMachine) (v : ViewIdx) (env : Fin (viewHdr v) → OmegaWord M) :
    (fBndD1View v).eval (minskyStruct M) env ↔
      let vm := viewEnvMarkers v env
      ¬ ∃ S : OmegaWord M, ExistsRam (OmegaWord M) (d1SelViewRel vm.1 vm.2.1 S) := by
  dsimp only [fBndD1View, Formula.eval]
  apply not_congr; apply exists_congr; intro S
  have hbody : ∀ x y : OmegaWord M,
      (minskyStruct M).interp (.rD1Sel v) (fun l => snoc2 (snoc1 env S) x y
        (viewArgs v (arity_rD1Sel v) (k := viewHdr v + 3) (m := 3)
          (fun j => match j.val with
            | 0 => ⟨viewHdr v, by omega⟩
            | 1 => ⟨viewHdr v + 1, by omega⟩
            | _ => ⟨viewHdr v + 2, by omega⟩) (by omega) l)) ↔
      let vm := viewEnvMarkers v env
      d1SelViewRel vm.1 vm.2.1 S x y := by
    intro x y
    rw [minskyStruct_rD1Sel]
    have hpre : viewEnvPrefix v (k := viewHdr v + 3) (by omega) (snoc2 (snoc1 env S) x y) = env := by
      rw [viewEnvPrefix_snoc2 (hk := by omega), viewEnvPrefix_snoc1 (hk := Nat.le_refl _), viewEnvPrefix_self]
    rw [hpre]
    simp only []
    rw [snoc2_at_lt _ _ _ (viewHdr v) (by omega), snoc1_at_k,
        snoc2_at_k, snoc2_at_k1]
  exact ⟨fun ⟨f, hinj, hcl⟩ => ⟨f, hinj, fun i j hij => (hbody _ _).mp (hcl i j hij)⟩,
         fun ⟨f, hinj, hcl⟩ => ⟨f, hinj, fun i j hij => (hbody _ _).mpr (hcl i j hij)⟩⟩

/-- **Exact `Formula.eval` Bridge for `fAlmostConst v`** (uniform across all 9 views!). -/
theorem fAlmostConst_eval_iff (M : MinskyMachine) (v : ViewIdx) (env : Fin (viewHdr v) → OmegaWord M) :
    (fAlmostConst v).eval (minskyStruct M) env ↔
      let vm := viewEnvMarkers v env
      ViewAlmostConstSem (M := M) vm.1 vm.2.1 vm.2.2 := by
  dsimp only [fAlmostConst, fIff, fImp, Formula.eval, ViewAlmostConstSem]
  apply and_congr (fBndD1View_eval_iff M v env)
  have h1 : ∀ (P Q : OmegaWord M → OmegaWord M → OmegaWord M → Prop),
      (¬ ∃ U V G1, P U V G1 ∧ ¬ Q U V G1) ↔ ∀ U V G1, P U V G1 → Q U V G1 := fun P Q =>
    ⟨fun h U V G1 hp => Classical.byContradiction fun hnq => h ⟨U, V, G1, hp, hnq⟩,
     fun h ⟨U, V, G1, hp, hnq⟩ => hnq (h U V G1 hp)⟩
  have h2 : ∀ (P Q : OmegaWord M → OmegaWord M → Prop),
      (¬ ∃ ZU ZV, P ZU ZV ∧ ¬ Q ZU ZV) ↔ ∀ ZU ZV, P ZU ZV → Q ZU ZV := fun P Q =>
    ⟨fun h ZU ZV hp => Classical.byContradiction fun hnq => h ⟨ZU, ZV, hp, hnq⟩,
     fun h ⟨ZU, ZV, hp, hnq⟩ => hnq (h ZU ZV hp)⟩
  have h10 : (1 = 0) = False := by decide
  rw [h1]
  apply forall_congr'; intro U
  apply forall_congr'; intro V
  apply forall_congr'; intro G1
  have hp3 : viewEnvPrefix v (k := viewHdr v + 3) (by omega) (snoc1 (snoc1 (snoc1 env U) V) G1) = env := by
    rw [viewEnvPrefix_snoc1 (hk := by omega), viewEnvPrefix_snoc1 (hk := by omega),
        viewEnvPrefix_snoc1 (hk := Nat.le_refl _), viewEnvPrefix_self]
  apply imp_congr
  · apply and_congr
    · rw [minskyStruct_rAlt, hp3]; simp only [h10, ↓reduceIte]
      rw [snoc1_at_lt _ _ (viewHdr v) (by omega), snoc1_at_lt _ _ (viewHdr v) (by omega), snoc1_at_k,
          snoc1_at_lt _ _ (viewHdr v + 1) (by omega), snoc1_at_k]
    · rw [minskyStruct_rSub, hp3]; simp only [h10, ↓reduceIte]
      rw [snoc1_at_lt _ _ (viewHdr v) (by omega), snoc1_at_lt _ _ (viewHdr v) (by omega), snoc1_at_k,
          snoc1_at_k]
  apply exists_congr; intro G2
  have hp4 : viewEnvPrefix v (k := viewHdr v + 4) (by omega) (snoc1 (snoc1 (snoc1 (snoc1 env U) V) G1) G2) = env := by
    rw [viewEnvPrefix_snoc1 (hk := by omega), hp3]
  apply and_congr
  · rw [minskyStruct_rSub, hp4]; simp only [h10, ↓reduceIte]
    rw [snoc1_at_lt _ _ (viewHdr v + 1) (by omega), snoc1_at_lt _ _ (viewHdr v + 1) (by omega),
        snoc1_at_k, snoc1_at_k]
  rw [not_exists_and_not_iff]
  apply forall_congr'; intro Ca
  have hp5 : viewEnvPrefix v (k := viewHdr v + 5) (by omega)
      (snoc1 (snoc1 (snoc1 (snoc1 (snoc1 env U) V) G1) G2) Ca) = env := by
    rw [viewEnvPrefix_snoc1 (hk := by omega), hp4]
  apply imp_congr
  · rw [minskyStruct_rChoice, hp5]; simp only [h10, ↓reduceIte]
    rw [snoc1_at_lt _ _ (viewHdr v) (by omega), snoc1_at_lt _ _ (viewHdr v) (by omega),
        snoc1_at_lt _ _ (viewHdr v) (by omega), snoc1_at_lt _ _ (viewHdr v) (by omega), snoc1_at_k,
        snoc1_at_k]
  apply exists_congr; intro Cb
  have hp6 : viewEnvPrefix v (k := viewHdr v + 6) (by omega)
      (snoc1 (snoc1 (snoc1 (snoc1 (snoc1 (snoc1 env U) V) G1) G2) Ca) Cb) = env := by
    rw [viewEnvPrefix_snoc1 (hk := by omega), hp5]
  apply and_congr
  · rw [minskyStruct_rChoice, hp6]; simp only [h10, ↓reduceIte]
    rw [snoc1_at_lt _ _ (viewHdr v + 1) (by omega), snoc1_at_lt _ _ (viewHdr v + 1) (by omega),
        snoc1_at_lt _ _ (viewHdr v + 1) (by omega), snoc1_at_lt _ _ (viewHdr v + 1) (by omega), snoc1_at_k,
        snoc1_at_k]
  rw [h2]
  apply forall_congr'; intro ZU
  apply forall_congr'; intro ZV
  have hp8 : viewEnvPrefix v (k := viewHdr v + 8) (by omega)
      (snoc1 (snoc1 (snoc1 (snoc1 (snoc1 (snoc1 (snoc1 (snoc1 env U) V) G1) G2) Ca) Cb) ZU) ZV) = env := by
    rw [viewEnvPrefix_snoc1 (hk := by omega), viewEnvPrefix_snoc1 (hk := by omega), hp6]
  apply imp_congr
  · rw [minskyStruct_rPair, hp8]; simp only []
    rw [snoc1_at_lt _ _ (viewHdr v) (by omega), snoc1_at_lt _ _ (viewHdr v) (by omega),
        snoc1_at_lt _ _ (viewHdr v) (by omega), snoc1_at_lt _ _ (viewHdr v) (by omega),
        snoc1_at_lt _ _ (viewHdr v) (by omega), snoc1_at_lt _ _ (viewHdr v) (by omega),
        snoc1_at_lt _ _ (viewHdr v) (by omega), snoc1_at_k,
        snoc1_at_lt _ _ (viewHdr v + 1) (by omega), snoc1_at_lt _ _ (viewHdr v + 1) (by omega),
        snoc1_at_lt _ _ (viewHdr v + 1) (by omega), snoc1_at_lt _ _ (viewHdr v + 1) (by omega),
        snoc1_at_lt _ _ (viewHdr v + 1) (by omega), snoc1_at_lt _ _ (viewHdr v + 1) (by omega), snoc1_at_k,
        snoc1_at_lt _ _ (viewHdr v + 6) (by omega), snoc1_at_k,
        snoc1_at_k]
  rw [prop_iff_of_or]
  apply iff_congr
  · rw [fBndView_eval_iff, hp8]
    rw [snoc1_at_lt _ _ (viewHdr v + 6) (by omega), snoc1_at_k,
        snoc1_at_lt _ _ (viewHdr v + 2) (by omega), snoc1_at_lt _ _ (viewHdr v + 2) (by omega),
        snoc1_at_lt _ _ (viewHdr v + 2) (by omega), snoc1_at_lt _ _ (viewHdr v + 2) (by omega),
        snoc1_at_lt _ _ (viewHdr v + 2) (by omega), snoc1_at_k,
        snoc1_at_lt _ _ (viewHdr v + 4) (by omega), snoc1_at_lt _ _ (viewHdr v + 4) (by omega),
        snoc1_at_lt _ _ (viewHdr v + 4) (by omega), snoc1_at_k]
  · rw [fBndView_eval_iff, hp8]
    rw [snoc1_at_k,
        snoc1_at_lt _ _ (viewHdr v + 3) (by omega), snoc1_at_lt _ _ (viewHdr v + 3) (by omega),
        snoc1_at_lt _ _ (viewHdr v + 3) (by omega), snoc1_at_lt _ _ (viewHdr v + 3) (by omega), snoc1_at_k,
        snoc1_at_lt _ _ (viewHdr v + 5) (by omega), snoc1_at_lt _ _ (viewHdr v + 5) (by omega), snoc1_at_k]

/-- `D3LeafCountsTendToInf w`: the `.d3`/`.d4` subsequence of `w` lies in `L_lim`. -/
def D3LeafCountsTendToInf {M : MinskyMachine} (w : OmegaWord M) : Prop :=
  ∃ p34, SelStarts (isD34 w) p34 ∧ LimInfLang (fun i => isD3 (w (p34 i)))

/-- **Exact `Formula.eval` Bridge for `fLimInfD3`** (via `existsRam_limNBA_iff`!). -/
theorem fLimInfD3_eval_iff {M : MinskyMachine} (w : OmegaWord M) (hT : RTree4 w) :
    fLimInfD3.eval (minskyStruct M) (fun _ : Fin 1 => w) ↔ D3LeafCountsTendToInf w := by
  dsimp only [fLimInfD3, Formula.eval]
  have hrel : ∀ x y : OmegaWord M,
      (minskyStruct M).interp .rLimD3 (fun i => snoc2 (fun _ : Fin 1 => w) x y
        (match i.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩)) ↔
      LimD3Rel w x y := by
    intro x y
    dsimp only [minskyStruct]
    simp only []
    rw [snoc2_at_lt _ _ _ 0 (by decide), snoc2_at_k, snoc2_at_k1]
  constructor
  · rintro ⟨f, _, hcl⟩
    rcases (hrel (f 0) (f 1)).mp (hcl 0 1 (by decide)) with ⟨_, _, _, p34, hp34, _, _⟩
    refine ⟨p34, hp34, (existsRam_limNBA_iff (fun i => isD3 (w (p34 i)))).mp ?_⟩
    have hacc : ∀ i j, i < j → limNBA.Accepts (fun r => isD3 (w (p34 r)))
        (pairTracks (fun r => toBoolWord (f i) (p34 r)) (fun r => toBoolWord (f j) (p34 r))) := by
      intro i j hij
      rcases (hrel (f i) (f j)).mp (hcl i j hij) with ⟨_, _, _, p34', hp34', _, ha⟩
      have hpEq : p34' = p34 := funext (selStarts_unique hp34' hp34)
      rwa [hpEq] at ha
    refine ⟨fun i r => toBoolWord (f i) (p34 r), ?_, hacc⟩
    intro i j hij
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · have ha := hacc i j hlt; dsimp only at hij; rw [hij] at ha
      exact absurd ha (limNBA_irrefl _ _)
    · exact heq
    · have ha := hacc j i hgt; dsimp only at hij; rw [← hij] at ha
      exact absurd ha (limNBA_irrefl _ _)
  · rintro ⟨p34, hp34, hLim⟩
    rcases (existsRam_limNBA_iff (fun i => isD3 (w (p34 i)))).mpr hLim with ⟨g, hgInj, hcl⟩
    have hpInj := selStarts_inj hp34
    let lift (i : Nat) : Nat → Bool := fun t =>
      if h : ∃ r, t = p34 r then g i (Classical.choose h) else false
    have hlift_at : ∀ i r, lift i (p34 r) = g i r := by
      intro i r
      have hex : ∃ r', p34 r = p34 r' := ⟨r, rfl⟩
      dsimp only [lift]; rw [dite_eq_left hex]
      have heq : Classical.choose hex = r := hpInj (Classical.choose_spec hex).symm
      rw [heq]
    refine ⟨fun i => ofBoolWord (lift i), ?_, fun i j hij => (hrel _ _).mpr ?_⟩
    · intro i j heq
      apply hgInj; funext r
      have := congrFun (congrArg (toBoolWord (M := M)) heq) (p34 r)
      rwa [toBoolWord_ofBoolWord, toBoolWord_ofBoolWord, hlift_at, hlift_at] at this
    · refine ⟨hT, ofBoolWord_isBit _, ofBoolWord_isBit _, p34, hp34, fun t ht => ?_, ?_⟩
      · have hno : ¬ ∃ r, t = p34 r := by
          rintro ⟨r, rfl⟩
          have := (hp34.2 (p34 r)).mpr ⟨r, rfl⟩; rw [ht] at this; exact nomatch this
        simp [toBoolWord_ofBoolWord, lift, dite_eq_right hno]
      · simp only [toBoolWord_ofBoolWord, hlift_at]
        exact hcl i j hij

/-- **Uniform Depth-3 Leaf Growth Lemma (`d3_leaves_tend_to_inf`)**:
    Under `RTree4 w ∧ D3LeafCountsTendToInf w`, for every bound `B`, eventually every `.d3` node `t`
    in `w` is followed immediately by at least `B + 1` consecutive `.d4` leaves! -/
theorem d3_leaves_tend_to_inf {M : MinskyMachine} {w : OmegaWord M}
    (hT : RTree4 w) (hLim : D3LeafCountsTendToInf w) :
    ∀ B : Nat, ∃ T : Nat, ∀ t, T ≤ t → w t = .d3 →
      ∀ s, 1 ≤ s → s ≤ B + 1 → w (t + s) = .d4 := by
  rcases hLim with ⟨p34, hp34, b, hb, hBnd⟩
  intro B
  rcases hBnd B with ⟨K, hK⟩
  refine ⟨p34 (b K), fun t ht hwd3 => ?_⟩
  have hd34 : isD34 w t = true := by simp [isD34, hwd3, isD3]
  rcases (hp34.2 t).mp hd34 with ⟨idx, hidx⟩
  have hd3idx : isD3 (w (p34 idx)) = true := by rw [← hidx, hwd3]; rfl
  rcases (hb.2.2 idx).mp hd3idx with ⟨r, hr⟩
  have hKr : K ≤ r := Classical.byContradiction fun hlt => by
    have h1 : b r < b K := blockStarts_strictMono hb r K (by omega)
    have h2 : p34 (b r) < p34 (b K) := selStarts_strictMono hp34 (b r) (b K) h1
    rw [← hr, ← hidx] at h2; omega
  have hlen : B < b (r + 1) - b r - 1 := hK r hKr
  have hstep : ∀ s, s ≤ B + 1 → p34 (b r + s) = t + s ∧ (1 ≤ s → w (t + s) = .d4) := by
    intro s
    induction s with
    | zero => intro _; exact ⟨by rw [Nat.add_zero, Nat.add_zero, ← hr, hidx], fun h => by omega⟩
    | succ s ih =>
      intro hs
      have ih' := ih (by omega)
      have hidxLt : b r + (s + 1) < b (r + 1) := by omega
      have hnotD3 : isD3 (w (p34 (b r + (s + 1)))) = false := by
        cases h : isD3 (w (p34 (b r + (s + 1))))
        · rfl
        · rcases (hb.2.2 (b r + (s + 1))).mp h with ⟨r', hr'⟩
          rcases Nat.lt_trichotomy r' r with hlt | heq | hgt
          · have := blockStarts_strictMono hb r' r hlt; omega
          · subst heq; omega
          · have hge : b (r + 1) ≤ b r' := by
              by_cases h1 : r + 1 = r'; rw [h1]; exact Nat.le_refl _
              exact Nat.le_of_lt (blockStarts_strictMono hb (r + 1) r' (by omega))
            omega
      have hd34next : isD34 w (p34 (b r + (s + 1))) = true := (hp34.2 _).mpr ⟨b r + (s + 1), rfl⟩
      have hd4next : w (p34 (b r + (s + 1))) = .d4 := by
        cases hw : w (p34 (b r + (s + 1))) <;> simp [hw, isD3, isD4, isD34] at hnotD3 hd34next ⊢
      have hge : t + s + 1 ≤ p34 (b r + (s + 1)) := by
        have h1 := hp34.1 (b r + s); rw [ih'.1, Nat.add_assoc] at h1; omega
      have heq : p34 (b r + (s + 1)) = t + (s + 1) := by
        apply Classical.byContradiction; intro hne
        have hlt : t + s + 1 < p34 (b r + (s + 1)) := by omega
        -- Therefore `isD34 w (t + s + 1) = false`, so `w (t + s + 1)` is `.d1` or `.d2`.
        have hnot34 : isD34 w (t + s + 1) = false := by
          cases h34 : isD34 w (t + s + 1)
          · rfl
          · rcases (hp34.2 (t + s + 1)).mp h34 with ⟨j, hj⟩
            have hjgt : b r + s < j := Classical.byContradiction fun hle => by
              have := selStarts_mono hp34 j (b r + s) (by omega); rw [ih'.1] at this; omega
            have hjlt : j < b r + (s + 1) := Classical.byContradiction fun hge' => by
              have := selStarts_mono hp34 (b r + (s + 1)) j (by omega); omega
            omega
        have hsym := hT.1 (t + s + 1)
        cases hwq : w (t + s + 1) with
        | bit _ => rw [hwq] at hsym; exact nomatch hsym
        | d3 => simp [isD34, hwq, isD3] at hnot34
        | d4 => simp [isD34, hwq, isD4] at hnot34
        | d2 _ =>
          have hd3_1 : w (t + s + 2) = .d3 := (hT.2.2.2.1 (t + s + 1)).2.1 (by simp [hwq, isD2])
          have h34_1 : isD34 w (t + s + 2) = true := by simp [isD34, hd3_1, isD3]
          rcases (hp34.2 (t + s + 2)).mp h34_1 with ⟨j, hj⟩
          have hjgt : b r + s < j := Classical.byContradiction fun hle => by
            have := selStarts_mono hp34 j (b r + s) (by omega); rw [ih'.1] at this; omega
          have hjle : b r + (s + 1) ≤ j := by omega
          have hple : p34 (b r + (s + 1)) ≤ p34 j := selStarts_mono hp34 _ _ hjle
          have hpEq : p34 (b r + (s + 1)) = t + s + 2 := by omega
          rw [hpEq, hd3_1] at hd4next; exact nomatch hd4next
        | d1 =>
          have hd2_1 : isD2 (w (t + s + 2)) = true := (hT.2.2.2.1 (t + s + 1)).1 hwq
          have hnot34_1 : isD34 w (t + s + 2) = false := by
            cases h2 : w (t + s + 2) <;> simp [h2, isD2, isD3, isD4, isD34] at hd2_1 ⊢
          have hd3_2 : w (t + s + 3) = .d3 := (hT.2.2.2.1 (t + s + 2)).2.1 hd2_1
          have h34_2 : isD34 w (t + s + 3) = true := by simp [isD34, hd3_2, isD3]
          rcases (hp34.2 (t + s + 3)).mp h34_2 with ⟨j, hj⟩
          have hjgt : b r + s < j := Classical.byContradiction fun hle => by
            have := selStarts_mono hp34 j (b r + s) (by omega); rw [ih'.1] at this; omega
          have hple : p34 (b r + (s + 1)) ≤ p34 j := selStarts_mono hp34 _ _ (by omega)
          have hne2 : p34 (b r + (s + 1)) ≠ t + s + 2 := fun h => by
            have h34n := (hp34.2 (p34 (b r + (s + 1)))).mpr ⟨_, rfl⟩
            rw [h, hnot34_1] at h34n; exact nomatch h34n
          have hpEq : p34 (b r + (s + 1)) = t + s + 3 := by omega
          rw [hpEq, hd3_2] at hd4next; exact nomatch hd4next
      exact ⟨heq, fun _ => by rw [← heq]; exact hd4next⟩
  exact fun s hs1 hs2 => (hstep s hs2).2 hs1

/-- **One-Shot `VecTendsToInf` Criterion** (used uniformly for ALL 9 views!). -/
theorem vecTendsToInf_of_d3_leaves {M : MinskyMachine} {w : OmegaWord M}
    (hT : RTree4 w) (hLim : D3LeafCountsTendToInf w)
    {Mv Dv Lv : Nat → Bool} {m : Nat → Nat} (hW : ViewWellStructured Mv Dv Lv m)
    (hHasD3 : ∀ k j, j < countTrue Dv (m k) (m (k + 1)) →
      ∃ t, d2Pos m Dv k j ≤ t ∧ w t = .d3 ∧
        ∀ p, t < p → (∀ q, t < q → q ≤ p → w q = .d4) → p < d2End m Dv k j ∧ Lv p = true) :
    VecTendsToInf (viewTreeSeq m Dv Lv) := by
  intro B
  rcases d3_leaves_tend_to_inf hT hLim B with ⟨T, hT'⟩
  have hmGe : ∀ k, k ≤ m k := by
    intro k; induction k with
    | zero => omega
    | succ k ih => have := hW.starts.1 k; omega
  refine ⟨T, fun k hk j hj => ?_⟩
  have hjCnt : j < countTrue Dv (m k) (m (k + 1)) := by simpa [viewTreeSeq] using hj
  simp only [viewTreeSeq, List.getElem_map, List.getElem_finRange, Fin.val_cast, childLeafCount]
  rcases hHasD3 k j hjCnt with ⟨t, htGe, hwd3, hD4⟩
  have hbd := d2Pos_bounds hW k j hjCnt
  have htT : T ≤ t := by have := hmGe k; omega
  have hrun : ∀ s, 1 ≤ s → s ≤ B + 1 → w (t + s) = .d4 := hT' t htT hwd3
  have hall : ∀ s, 1 ≤ s → s ≤ B + 1 → t + s < d2End m Dv k j ∧ Lv (t + s) = true := by
    intro s hs1 hs2
    exact hD4 (t + s) (by omega) (fun q hq1 hq2 => by
      have : q = t + (q - t) := by omega
      rw [this]; exact hrun (q - t) (by omega) (by omega))
  have hendGe : t + (B + 2) ≤ d2End m Dv k j := by have := (hall (B + 1) (by omega) (Nat.le_refl _)).1; omega
  dsimp only [countTrue]
  have hsp1 : d2End m Dv k j - d2Pos m Dv k j = (t + 1 - d2Pos m Dv k j) + (d2End m Dv k j - (t + 1)) := by omega
  have hsp2 : d2End m Dv k j - (t + 1) = (B + 1) + (d2End m Dv k j - (t + B + 2)) := by omega
  rw [hsp1, countTrueLen_add]
  have ha1 : d2Pos m Dv k j + (t + 1 - d2Pos m Dv k j) = t + 1 := by omega
  rw [ha1, hsp2, countTrueLen_add]
  have hcnt : countTrueLen Lv (t + 1) (B + 1) = B + 1 := by
    have haux : ∀ n, n ≤ B + 1 → countTrueLen Lv (t + 1) n = n := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        dsimp only [countTrueLen]
        have hlv : Lv (t + 1 + n) = true := by
          have : t + 1 + n = t + (n + 1) := by omega
          rw [this]; exact (hall (n + 1) (by omega) hn).2
        rw [ih (by omega), hlv]; simp
    exact haux (B + 1) (Nat.le_refl _)
  omega

/-! ### 6.2 Concrete View Bridges for ALL 9 Fixed Views (`v1`, `v2`, `v3`, `v4 b`, `v5a b`, `v5b b`) -/

/-- Least natural number satisfying a predicate (classical well-ordering). -/
theorem nat_least_of_exists (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  rcases h with ⟨n, hn⟩
  suffices ∀ b, (∃ m ≤ b, P m) → ∃ m, P m ∧ ∀ k, k < m → ¬ P k from this n ⟨n, Nat.le_refl n, hn⟩
  intro b
  induction b with
  | zero =>
    rintro ⟨m, hm, hPm⟩
    have hm0 : m = 0 := by omega
    subst hm0; exact ⟨0, hPm, fun k hk => by omega⟩
  | succ b ih =>
    rintro ⟨m, hm, hPm⟩
    by_cases hex : ∃ m' ≤ b, P m'
    · exact ih hex
    · have hmeq : m = b + 1 := by
        apply Classical.byContradiction; intro hne
        exact hex ⟨m, by omega, hPm⟩
      subst hmeq
      exact ⟨b + 1, hPm, fun k hk hPk => hex ⟨k, by omega, hPk⟩⟩

def selStartsRec (nextFrom : Nat → Nat) : Nat → Nat
  | 0 => nextFrom 0
  | k + 1 => nextFrom (selStartsRec nextFrom k + 1)

/-- Construct `SelStarts P m` for any infinitely occurring boolean predicate `P`. -/
theorem exists_selStarts (P : Nat → Bool) (hInf : ∀ N, ∃ t, N ≤ t ∧ P t = true) :
    ∃ m, SelStarts P m := by
  have hnext : ∀ N, ∃ t, N ≤ t ∧ P t = true ∧ ∀ q, N ≤ q → q < t → P q = false := by
    intro N
    rcases nat_least_of_exists (fun t => N ≤ t ∧ P t = true) (hInf N) with ⟨t, ⟨hNt, hPt⟩, hmin⟩
    refine ⟨t, hNt, hPt, fun q hNq hqt => ?_⟩
    cases hPq : P q
    · rfl
    · exact absurd ⟨hNq, hPq⟩ (hmin q hqt)
  let nextFrom (N : Nat) : Nat := Classical.choose (hnext N)
  have hnextSpec : ∀ N, N ≤ nextFrom N ∧ P (nextFrom N) = true ∧
      ∀ q, N ≤ q → q < nextFrom N → P q = false := fun N => Classical.choose_spec (hnext N)
  let m : Nat → Nat := selStartsRec nextFrom
  have hm0 : m 0 = nextFrom 0 := rfl
  have hms : ∀ k, m (k + 1) = nextFrom (m k + 1) := fun _ => rfl
  have hstep : ∀ k, m k < m (k + 1) := fun k => by
    rw [hms k]; have := (hnextSpec (m k + 1)).1; omega
  have hPt : ∀ k, P (m k) = true := fun k => by
    cases k with
    | zero => rw [hm0]; exact (hnextSpec 0).2.1
    | succ k => rw [hms k]; exact (hnextSpec (m k + 1)).2.1
  have hge : ∀ k, k ≤ m k := by
    intro k; induction k with
    | zero => omega
    | succ k ih => have := hstep k; omega
  refine ⟨m, hstep, fun t => ⟨fun hPt' => ?_, fun ⟨k, hk⟩ => hk ▸ hPt k⟩⟩
  by_cases hlt0 : t < m 0
  · rw [hm0] at hlt0
    have := (hnextSpec 0).2.2 t (Nat.zero_le t) hlt0
    rw [hPt'] at this; exact nomatch this
  · have haux : ∀ b, t < m b → ∃ k, t = m k := by
      intro b
      induction b with
      | zero => intro h; omega
      | succ b ih =>
        intro hlt
        by_cases hlt' : t < m b
        · exact ih hlt'
        · by_cases heq : t = m b
          · exact ⟨b, heq⟩
          · rw [hms b] at hlt
            have := (hnextSpec (m b + 1)).2.2 t (by omega) hlt
            rw [hPt'] at this; exact nomatch this
    exact haux (t + 1) (by have := hge (t + 1); omega)

theorem selStarts_block_of_ge {P : Nat → Bool} {m : Nat → Nat} (hm : SelStarts P m)
    (t : Nat) (ht : m 0 ≤ t) : ∃ k, m k ≤ t ∧ t < m (k + 1) := by
  have hge : ∀ k, k ≤ m k := by
    intro k; induction k with
    | zero => omega
    | succ k ih => have := hm.1 k; omega
  have haux : ∀ b, t < m b → ∃ k, m k ≤ t ∧ t < m (k + 1) := by
    intro b; induction b with
    | zero => intro h; omega
    | succ b ih =>
      intro hlt
      by_cases hlt' : t < m b
      · exact ih hlt'
      · exact ⟨b, by omega, hlt⟩
  exact haux (t + 1) (by have := hge (t + 1); omega)

theorem rtree4_m0 {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hT : RTree4 w) (hm : SelStarts (fun t => isD1 (w t)) m) : m 0 = 0 := by
  have h0 : isD1 (w 0) = true := by rw [hT.2.1]; rfl
  rcases (hm.2 0).mp h0 with ⟨j, hj⟩
  have hle : m 0 ≤ m j := selStarts_mono hm 0 j (Nat.zero_le _)
  omega

theorem rtree4_no_d1_inside {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hm : SelStarts (fun t => isD1 (w t)) m) (k q : Nat) (h1 : m k < q) (h2 : q < m (k + 1)) :
    isD1 (w q) = false := by
  cases h : isD1 (w q)
  · rfl
  · rcases (hm.2 q).mp h with ⟨r, rfl⟩
    rcases Nat.lt_trichotomy r k with hlt | heq | hgt
    · have := selStarts_strictMono hm r k hlt; omega
    · subst heq; omega
    · have := selStarts_mono hm (k + 1) r (by omega); omega

theorem rtree4_v1_wellStructured {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hT : RTree4 w) (hm : SelStarts (fun t => isD1 (w t)) m) :
    ViewWellStructured (fun t => isD1 (w t)) (fun t => isD2 (w t)) (fun t => isD4 (w t)) m := by
  rcases hT.2.2.2.2 with ⟨m', hm', hblk⟩
  have hmEq := selStarts_unique hm hm'
  refine ⟨hm, fun t h => by cases hw : w t <;> simp [hw, isD1, isD2] at h ⊢,
    fun t h => by cases hw : w t <;> simp [hw, isD1, isD4] at h ⊢,
    fun t h => by cases hw : w t <;> simp [hw, isD2, isD4] at h ⊢,
    fun t h => ?_, fun t h => ?_, fun k => ?_⟩
  · have hm0 := rtree4_m0 hT hm
    have hne : t ≠ 0 := fun h0 => by subst h0; rw [hT.2.1] at h; exact nomatch h
    omega
  · have hm0 := rtree4_m0 hT hm
    rcases selStarts_block_of_ge hm t (by omega) with ⟨k, hk1, hk2⟩
    have hne : t ≠ m k := fun heq => by
      have := (hm.2 (m k)).mpr ⟨k, rfl⟩
      subst heq; cases hw : w (m k) <;> simp [hw, isD1, isD4] at h this
    have hd2_1 : isD2 (w (m k + 1)) = true := by
      have hd1 : w (m k) = .d1 := by
        have := (hm.2 (m k)).mpr ⟨k, rfl⟩
        cases hw : w (m k) <;> simp [hw, isD1] at this ⊢
      exact (hT.2.2.2.1 (m k)).1 hd1
    have hgt1 : m k + 1 < t := by
      have hne1 : t ≠ m k + 1 := fun heq => by
        subst heq; cases hw : w (m k + 1) <;> simp [hw, isD2, isD4] at h hd2_1
      omega
    -- Latest `isD1 || isD2` position `≤ t` must lie in `[m k + 1, t)` and hence be `.d2`!
    have hex12 : ∃ s, s ≤ t ∧ (isD1 (w s) || isD2 (w s)) = true ∧
        ∀ q, s < q → q ≤ t → (isD1 (w q) || isD2 (w q)) = false := by
      rcases nat_least_of_exists (fun d => d ≤ t ∧ (isD1 (w (t - d)) || isD2 (w (t - d))) = true)
        ⟨t - (m k + 1), by omega, by rw [show t - (t - (m k + 1)) = m k + 1 by omega, hd2_1]; simp⟩
        with ⟨d, ⟨hd1, hd2⟩, hmin⟩
      refine ⟨t - d, by omega, hd2, fun q hq1 hq2 => ?_⟩
      cases hq : (isD1 (w q) || isD2 (w q))
      · rfl
      · exfalso; exact hmin (t - q) (by omega) ⟨by omega, by rw [show t - (t - q) = q by omega]; exact hq⟩
    rcases hex12 with ⟨d, hdLe, hd12, hnoAfter⟩
    have hdGe : m k + 1 ≤ d := Classical.byContradiction fun hlt => by
      have := hnoAfter (m k + 1) (by omega) (by omega)
      rw [hd2_1] at this; simp at this
    have hnd1 : isD1 (w d) = false := rtree4_no_d1_inside hm k d (by omega) (by omega)
    have hdD2 : isD2 (w d) = true := by rw [hnd1] at hd12; simpa using hd12
    exact ⟨d, (latestTrue_eq_some_iff _ t d).mpr ⟨hdLe, hd12, hnoAfter⟩, hdD2⟩
  · have := (hblk k).1; rw [← hmEq k, ← hmEq (k + 1)] at this; omega

/-- Master structural lemma for every `.d2` child inside a depth-1 block of `RTree4 w`. -/
theorem rtree4_d2Child_spec {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hT : RTree4 w) (hm : SelStarts (fun t => isD1 (w t)) m)
    (k j : Nat) (hj : j < d1Deg w m k) :
    let p := d2ChildPos w m k j
    let e := d2ChildEnd w m k j
    m k < p ∧ p < e ∧ e ≤ m (k + 1) ∧ isD2 (w p) = true ∧
    (∀ q, p < q → q < e → isD1 (w q) = false ∧ isD2 (w q) = false) ∧
    (e = m (k + 1) ∨ isD2 (w e) = true) ∧
    1 ≤ d2Deg w m k j ∧
    (∀ t, p ≤ t → t < e → latestTrue (fun s => isD1 (w s) || isD2 (w s)) t = some p) := by
  have hW1 := rtree4_v1_wellStructured hT hm
  have hbd := d2Pos_bounds hW1 k j hj
  have hEndLe : d2ChildEnd w m k j ≤ m (k + 1) := by
    dsimp only [d2ChildEnd, d2End]; split
    · rename_i hj1; exact Nat.le_of_lt (d2Pos_bounds hW1 k (j + 1) hj1).2.1
    · exact Nat.le_refl _
  have hEndGt : d2ChildPos w m k j < d2ChildEnd w m k j := by
    dsimp only [d2ChildEnd, d2End, d2ChildPos]; split
    · rename_i hj1; exact nthTrueLen_strictMono _ _ _ (Nat.lt_succ_self j) hj1
    · exact hbd.2.1
  have hNo12 : ∀ q, d2ChildPos w m k j < q → q < d2ChildEnd w m k j →
      isD1 (w q) = false ∧ isD2 (w q) = false := fun q h1 h2 =>
    ⟨rtree4_no_d1_inside hm k q (by dsimp only [d2ChildPos] at h1; omega) (by omega),
     d2Pos_no_D_between hW1 k j hj q h1 h2⟩
  have hEndKind : d2ChildEnd w m k j = m (k + 1) ∨ isD2 (w (d2ChildEnd w m k j)) = true := by
    dsimp only [d2ChildEnd, d2End]; split
    · rename_i hj1; exact Or.inr (d2Pos_bounds hW1 k (j + 1) hj1).2.2
    · exact Or.inl rfl
  have hd3_at : w (d2ChildPos w m k j + 1) = .d3 := (hT.2.2.2.1 _).2.1 hbd.2.2
  have hlt_p1 : d2ChildPos w m k j + 1 < d2ChildEnd w m k j := by
    have hne : d2ChildPos w m k j + 1 ≠ d2ChildEnd w m k j := by
      intro heq
      rcases hEndKind with hEndM | hEndD2
      · have hd1 : isD1 (w (m (k + 1))) = true := (hm.2 _).mpr ⟨k + 1, rfl⟩
        rw [← hEndM, ← heq, hd3_at] at hd1; exact nomatch hd1
      · rw [← heq, hd3_at] at hEndD2; exact nomatch hEndD2
    omega
  have hdeg1 : 1 ≤ d2Deg w m k j := by
    dsimp only [d2Deg, countTrue]
    have h1 := countTrueLen_gt_of_strictMono (fun t => isD3 (w t)) (d2ChildPos w m k j)
      (d2ChildEnd w m k j - d2ChildPos w m k j) 0 (fun _ => d2ChildPos w m k j + 1)
      (fun i j hij => by omega) (fun _ _ => ⟨by omega, by omega, by rw [hd3_at]; rfl⟩)
    omega
  have hlat : ∀ t, d2ChildPos w m k j ≤ t → t < d2ChildEnd w m k j →
      latestTrue (fun s => isD1 (w s) || isD2 (w s)) t = some (d2ChildPos w m k j) := by
    intro t ht1 ht2
    rw [latestTrue_eq_some_iff]
    refine ⟨ht1, by dsimp only [d2ChildPos]; rw [hbd.2.2]; simp, fun q hq1 hq2 => ?_⟩
    have := hNo12 q hq1 (by omega)
    simp [this.1, this.2]
  exact ⟨hbd.1, hEndGt, hEndLe, hbd.2.2, hNo12, hEndKind, hdeg1, hlat⟩

theorem rtree4_d2_locate {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hT : RTree4 w) (hm : SelStarts (fun t => isD1 (w t)) m)
    (t : Nat) (hD2 : isD2 (w t) = true) :
    ∃ k j, j < d1Deg w m k ∧ t = d2ChildPos w m k j := by
  have hm0 := rtree4_m0 hT hm
  rcases selStarts_block_of_ge hm t (by omega) with ⟨k, hk1, hk2⟩
  rcases exists_nthTrueLen_of_true (fun s => isD2 (w s)) (m (k + 1) - m k) (m k) t
    hk1 (by omega) hD2 with ⟨j, hj, hjeq⟩
  exact ⟨k, j, hj, hjeq.symm⟩

theorem rtree4_d2ChildPos_inj {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hT : RTree4 w) (hm : SelStarts (fun t => isD1 (w t)) m)
    {k1 j1 k2 j2 : Nat} (hj1 : j1 < d1Deg w m k1) (hj2 : j2 < d1Deg w m k2)
    (heq : d2ChildPos w m k1 j1 = d2ChildPos w m k2 j2) : k1 = k2 ∧ j1 = j2 := by
  have h1 := rtree4_d2Child_spec hT hm k1 j1 hj1
  have h2 := rtree4_d2Child_spec hT hm k2 j2 hj2
  have hkEq : k1 = k2 := by
    rcases Nat.lt_trichotomy k1 k2 with hlt | heq' | hgt
    · have := selStarts_mono hm (k1 + 1) k2 (by omega); omega
    · exact heq'
    · have := selStarts_mono hm (k2 + 1) k1 (by omega); omega
  subst hkEq
  have hjEq : j1 = j2 := by
    rcases Nat.lt_trichotomy j1 j2 with hlt | heq' | hgt
    · have := nthTrueLen_strictMono (fun t => isD2 (w t)) (m k1) (m (k1 + 1) - m k1) hlt hj2
      dsimp only [d2ChildPos, d2Pos] at heq; omega
    · exact heq'
    · have := nthTrueLen_strictMono (fun t => isD2 (w t)) (m k1) (m (k1 + 1) - m k1) hgt hj1
      dsimp only [d2ChildPos, d2Pos] at heq; omega
  exact ⟨rfl, hjEq⟩

theorem selOffsetOf_spec {M : MinskyMachine} {w X : OmegaWord M} {m : Nat → Nat}
    (hOne : ROneD2 w X) (hm : SelStarts (fun t => isD1 (w t)) m) (k : Nat) :
    selOffsetOf w X m k < d1Deg w m k ∧
    toBoolWord X (d2ChildPos w m k (selOffsetOf w X m k)) = true ∧
    (∀ q, m k ≤ q → q < m (k + 1) → toBoolWord X q = true →
      q = d2ChildPos w m k (selOffsetOf w X m k)) ∧
    (∀ j, j < d1Deg w m k → toBoolWord X (d2ChildPos w m k j) = true →
      j = selOffsetOf w X m k) := by
  have hUniq := hOne.2.2.2 m hm k
  rcases hUniq with ⟨p, hp1, hp2, hD2p, hXp, hAll⟩
  rcases exists_nthTrueLen_of_true (fun t => isD2 (w t)) (m (k + 1) - m k) (m k) p
    hp1 (by omega) hD2p with ⟨j0, hj0, hjeq⟩
  have hex : ∃ j, j < d1Deg w m k ∧ toBoolWord X (d2ChildPos w m k j) = true :=
    ⟨j0, hj0, by dsimp only [d2ChildPos, d2Pos]; rw [hjeq]; exact hXp⟩
  have hsp : selOffsetOf w X m k < d1Deg w m k ∧
      toBoolWord X (d2ChildPos w m k (selOffsetOf w X m k)) = true := by
    dsimp only [selOffsetOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  have hbd := rtree4_d2Child_spec hOne.1 hm k (selOffsetOf w X m k) hsp.1
  have hpEq : d2ChildPos w m k (selOffsetOf w X m k) = p :=
    hAll _ (by omega) (by omega) hsp.2
  refine ⟨hsp.1, hsp.2, fun q hq1 hq2 hXq => (hAll q hq1 hq2 hXq).trans hpEq.symm, fun j hj hXj => ?_⟩
  have hbdj := rtree4_d2Child_spec hOne.1 hm k j hj
  have hposEq : d2ChildPos w m k j = d2ChildPos w m k (selOffsetOf w X m k) :=
    (hAll _ (by omega) (by omega) hXj).trans hpEq.symm
  exact (rtree4_d2ChildPos_inj hOne.1 hm hj hsp.1 hposEq).2

/-- Helper building the 2-element header environment `[w, X]`. -/
def pairEnv {M : MinskyMachine} (w X : OmegaWord M) : Fin 2 → OmegaWord M :=
  fun i => if i.val = 0 then w else X

theorem pairEnv_0 {M : MinskyMachine} (w X : OmegaWord M) : pairEnv w X ⟨0, by decide⟩ = w := rfl
theorem pairEnv_1 {M : MinskyMachine} (w X : OmegaWord M) : pairEnv w X ⟨1, by decide⟩ = X := rfl

/-- **View 1 Bridge (`flat(w)`)**: `AlmostConst_1(w) ↔ AlmostConst (d1Deg w m)`. -/
theorem view1_almostConst_iff {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hT : RTree4 w) (hLim : D3LeafCountsTendToInf w)
    (hm : SelStarts (fun t => isD1 (w t)) m) :
    (fAlmostConst .v1).eval (minskyStruct M) (fun _ => w) ↔ AlmostConst (d1Deg w m) := by
  rw [fAlmostConst_eval_iff]
  dsimp only [viewEnvMarkers, viewMarkers]
  have hW1 := rtree4_v1_wellStructured hT hm
  have hInf : VecTendsToInf (viewTreeSeq m (fun t => isD2 (w t)) (fun t => isD4 (w t))) := by
    apply vecTendsToInf_of_d3_leaves hT hLim hW1
    intro k j hj
    have hsp := rtree4_d2Child_spec hT hm k j hj
    refine ⟨d2ChildPos w m k j + 1, by dsimp only [d2ChildPos]; omega, (hT.2.2.2.1 _).2.1 hsp.2.2.2.1,
      fun p hp1 hAllD4 => ?_⟩
    have hpd4 : w p = .d4 := hAllD4 p hp1 (Nat.le_refl p)
    refine ⟨Classical.byContradiction fun hge => ?_, by rw [hpd4]; rfl⟩
    have hendGt : d2ChildPos w m k j + 1 < d2ChildEnd w m k j := by
      have hd3 := (hT.2.2.2.1 _).2.1 hsp.2.2.2.1
      have hne : d2ChildPos w m k j + 1 ≠ d2ChildEnd w m k j := fun heq => by
        rcases hsp.2.2.2.2.2.1 with hM | hD2
        · have h1 : isD1 (w (m (k + 1))) = true := (hm.2 (m (k + 1))).mpr ⟨k + 1, rfl⟩
          rw [← hM, ← heq, hd3] at h1; exact nomatch h1
        · rw [← heq, hd3] at hD2; exact nomatch hD2
      omega
    have hed4 : w (d2ChildEnd w m k j) = .d4 := hAllD4 (d2ChildEnd w m k j) hendGt (by dsimp only [d2ChildEnd] at *; omega)
    rcases hsp.2.2.2.2.2.1 with hM | hD2
    · have h1 : isD1 (w (m (k + 1))) = true := (hm.2 (m (k + 1))).mpr ⟨k + 1, rfl⟩
      rw [← hM, hed4] at h1; exact nomatch h1
    · rw [hed4] at hD2; exact nomatch hD2
  exact almostConstView_iff hW1 hInf

/-- **View 2 Bridge (`flat(X^←)` via 3-state `view2_exact`)**:
    `AlmostConst_2(w, X) ↔ AlmostConst (selOffsetOf w X m)`. -/
theorem view2_almostConst_iff {M : MinskyMachine} {w X : OmegaWord M} {m : Nat → Nat}
    (hOne : ROneD2 w X) (hLim : D3LeafCountsTendToInf w)
    (hm : SelStarts (fun t => isD1 (w t)) m) :
    (fAlmostConst .v2).eval (minskyStruct M) (pairEnv w X) ↔ AlmostConst (selOffsetOf w X m) := by
  rw [fAlmostConst_eval_iff]
  simp only [viewEnvMarkers, pairEnv_0, pairEnv_1, viewMarkers]
  have hT := hOne.1
  have hm0 := rtree4_m0 hT hm
  -- Apply `view2_exact` inside every depth-1 block `k`!
  have hv2_blk : ∀ k,
      let tk := d2ChildPos w m k (selOffsetOf w X m k)
      let np := d2ChildEnd w m k (selOffsetOf w X m k)
      (∀ t, m k < t → t ≤ tk → view2StateAt w X t = .beforeX) ∧
      (∀ t, tk < t → t ≤ np → view2StateAt w X t = .inX) ∧
      (∀ t, np < t → t ≤ m (k + 1) → view2StateAt w X t = .afterX) := by
    intro k
    have hsel := selOffsetOf_spec hOne hm k
    have hsp := rtree4_d2Child_spec hT hm k (selOffsetOf w X m k) hsel.1
    exact view2_exact hm k _ hsp.1 (by omega) hsp.2.2.2.1 hsel.2.1 hsel.2.2.1
      _ hsp.2.1 hsp.2.2.1 (fun q hq1 hq2 => (hsp.2.2.2.2.1 q hq1 hq2).2) hsp.2.2.2.2.2.1
  -- Exact characterization of `view2D` inside block `k`: `isD2 (w t) ∧ t ≤ tk`!
  have hv2D_eq : ∀ k t, m k ≤ t → t < m (k + 1) →
      (view2D w X t = true ↔ isD2 (w t) = true ∧ t ≤ d2ChildPos w m k (selOffsetOf w X m k)) := by
    intro k t ht1 ht2
    have hsel := selOffsetOf_spec hOne hm k
    have hsp := rtree4_d2Child_spec hT hm k (selOffsetOf w X m k) hsel.1
    have hv := hv2_blk k
    dsimp only [view2D]
    constructor
    · intro h
      rcases (Bool.and_eq_true _ _).mp h with ⟨hD2, hst⟩
      refine ⟨hD2, Classical.byContradiction fun hgt => ?_⟩
      by_cases hlt : t < d2ChildEnd w m k (selOffsetOf w X m k)
      · have := (hsp.2.2.2.2.1 t (by omega) hlt).2; rw [hD2] at this; exact nomatch this
      · by_cases heq : t = d2ChildEnd w m k (selOffsetOf w X m k)
        · have := hv.2.1 t (by omega) (by omega); rw [this] at hst; exact nomatch hst
        · have := hv.2.2 t (by omega) (by omega); rw [this] at hst; exact nomatch hst
    · rintro ⟨hD2, hle⟩
      have hgt : m k < t := by
        have hne : t ≠ m k := fun heq => by
          subst heq; have := (hm.2 (m k)).mpr ⟨k, rfl⟩
          cases hw : w (m k) <;> simp [hw, isD1, isD2] at this hD2
        omega
      rw [hD2, hv.1 t hgt hle]; rfl
  -- Exact `view2D` degree in block `k` is `selOffsetOf w X m k + 1`!
  have hv2D_cnt : ∀ k, countTrue (view2D w X) (m k) (m (k + 1)) = selOffsetOf w X m k + 1 := by
    intro k
    have hsel := selOffsetOf_spec hOne hm k
    have hsp := rtree4_d2Child_spec hT hm k (selOffsetOf w X m k) hsel.1
    have hcongr : countTrue (view2D w X) (m k) (m (k + 1)) =
        countTrue (fun t => isD2 (w t) && decide (∃ r, r < selOffsetOf w X m k + 1 ∧
          nthTrueLen (fun s => isD2 (w s)) (m k) (m (k + 1) - m k) r = t)) (m k) (m (k + 1)) := by
      dsimp only [countTrue]
      apply countTrueLen_congr; intro t ht1 ht2
      have htlt : t < m (k + 1) := by have := hm.1 k; omega
      cases hD2 : isD2 (w t)
      · simp [view2D, hD2]
      · simp only [Bool.true_and]
        have h1 : view2D w X t = true ↔ t ≤ d2ChildPos w m k (selOffsetOf w X m k) := by
          rw [hv2D_eq k t ht1 htlt, hD2]; simp
        have h2 : (∃ r, r < selOffsetOf w X m k + 1 ∧
            nthTrueLen (fun s => isD2 (w s)) (m k) (m (k + 1) - m k) r = t) ↔
            t ≤ d2ChildPos w m k (selOffsetOf w X m k) := by
          constructor
          · rintro ⟨r, hr, rfl⟩
            by_cases hre : r = selOffsetOf w X m k
            · subst hre; exact Nat.le_refl _
            · exact Nat.le_of_lt (nthTrueLen_strictMono (fun s => isD2 (w s)) (m k) (m (k + 1) - m k) (by omega) hsel.1)
          · intro hle
            rcases exists_nthTrueLen_of_true (fun s => isD2 (w s)) (m (k + 1) - m k) (m k) t
              ht1 (by omega) hD2 with ⟨r, hr, hreq⟩
            refine ⟨r, Classical.byContradiction fun hge => ?_, hreq⟩
            have hlt' := nthTrueLen_strictMono (fun s => isD2 (w s)) (m k) (m (k + 1) - m k) (by omega : selOffsetOf w X m k < r) hr
            dsimp only [d2ChildPos, d2Pos] at hle; omega
        cases hL : view2D w X t
        · rw [Bool.false_eq, decide_eq_false_iff_not]; intro hex
          have := h1.mpr (h2.mp hex); rw [hL] at this; exact nomatch this
        · rw [Bool.true_eq, decide_eq_true_eq]; exact h2.mpr (h1.mp hL)
    rw [hcongr]
    have hselLt := hsel.1
    dsimp only [d1Deg, countTrue] at hselLt
    exact countTrueLen_first_k (fun s => isD2 (w s)) (m (k + 1) - m k) (m k) (selOffsetOf w X m k + 1) (by omega)
  -- Exact `d2Pos m (view2D w X) k j = d2ChildPos w m k j` for all `j ≤ selOffsetOf w X m k`!
  have hv2D_pos : ∀ k j, j < selOffsetOf w X m k + 1 →
      d2Pos m (view2D w X) k j = d2ChildPos w m k j := by
    intro k
    have hsel := selOffsetOf_spec hOne hm k
    have hsp := rtree4_d2Child_spec hT hm k (selOffsetOf w X m k) hsel.1
    have hlt := hm.1 k
    have haux : ∀ n, m k + n ≤ d2ChildPos w m k (selOffsetOf w X m k) + 1 →
        countTrueLen (view2D w X) (m k) n = countTrueLen (fun s => isD2 (w s)) (m k) n ∧
        ∀ r, r < countTrueLen (fun s => isD2 (w s)) (m k) n →
          nthTrueLen (view2D w X) (m k) n r = nthTrueLen (fun s => isD2 (w s)) (m k) n r := by
      intro n
      induction n with
      | zero => intro _; exact ⟨rfl, fun r hr => by dsimp only [countTrueLen] at hr; omega⟩
      | succ n ih =>
        intro hn
        have ih' := ih (by omega)
        have hEqAt : view2D w X (m k + n) = isD2 (w (m k + n)) := by
          cases hD : isD2 (w (m k + n))
          · simp [view2D, hD]
          · exact (hv2D_eq k (m k + n) (by omega) (by omega)).mpr ⟨hD, by omega⟩
        refine ⟨by dsimp only [countTrueLen]; rw [ih'.1, hEqAt], fun r hr => ?_⟩
        dsimp only [nthTrueLen]; rw [ih'.1]
        by_cases hlt' : r < countTrueLen (fun s => isD2 (w s)) (m k) n
        · rw [ite_eq_left hlt', ite_eq_left hlt']; exact ih'.2 r hlt'
        · rw [ite_eq_right hlt', ite_eq_right hlt']
    -- Now lift from `n0 = tk + 1 - m k` to `m (k + 1) - m k` (where `view2D = false` after `tk`!).
    let n0 := d2ChildPos w m k (selOffsetOf w X m k) + 1 - m k
    have hn0 : m k + n0 = d2ChildPos w m k (selOffsetOf w X m k) + 1 := by omega
    have hpre := haux n0 (by omega)
    have htail : ∀ d, n0 + d ≤ m (k + 1) - m k →
        countTrueLen (view2D w X) (m k) (n0 + d) = countTrueLen (view2D w X) (m k) n0 ∧
        ∀ r, r < countTrueLen (view2D w X) (m k) n0 →
          nthTrueLen (view2D w X) (m k) (n0 + d) r = nthTrueLen (view2D w X) (m k) n0 r := by
      intro d
      induction d with
      | zero => intro _; exact ⟨rfl, fun _ _ => rfl⟩
      | succ d ih =>
        intro hd
        have ih' := ih (by omega)
        have hf : view2D w X (m k + (n0 + d)) = false := by
          cases h : view2D w X (m k + (n0 + d))
          · rfl
          · have := ((hv2D_eq k (m k + (n0 + d)) (by omega) (by omega)).mp h).2; omega
        refine ⟨by rw [← Nat.add_assoc]; dsimp only [countTrueLen]; rw [ih'.1, hf]; simp, fun r hr => ?_⟩
        rw [← Nat.add_assoc]; dsimp only [nthTrueLen]; rw [ih'.1, ite_eq_left hr]; exact ih'.2 r hr
    have hfull := htail ((m (k + 1) - m k) - n0) (by omega)
    have hsum : n0 + ((m (k + 1) - m k) - n0) = m (k + 1) - m k := by omega
    rw [hsum] at hfull
    have hcntN0 : countTrueLen (view2D w X) (m k) n0 = selOffsetOf w X m k + 1 := by
      have := hv2D_cnt k; dsimp only [countTrue] at this; rw [← hfull.1, this]
    -- Also `nthTrueLen (isD2 ∘ w)` at `n0` matches `m (k + 1) - m k` for `j < selOffsetOf + 1`!
    have hd2_stable : ∀ d, n0 + d ≤ m (k + 1) - m k → ∀ r, r < countTrueLen (fun s => isD2 (w s)) (m k) n0 →
        nthTrueLen (fun s => isD2 (w s)) (m k) (n0 + d) r = nthTrueLen (fun s => isD2 (w s)) (m k) n0 r := by
      intro d
      induction d with
      | zero => intro _ _ _; rfl
      | succ d ih =>
        intro hd r hr
        rw [← Nat.add_assoc]; dsimp only [nthTrueLen]
        have hr' : r < countTrueLen (fun s => isD2 (w s)) (m k) (n0 + d) :=
          Nat.lt_of_lt_of_le hr (countTrueLen_mono _ _ (Nat.le_add_right n0 d))
        rw [ite_eq_left hr']; exact ih (by omega) r hr
    have hd2_full := hd2_stable ((m (k + 1) - m k) - n0) (by omega)
    rw [hsum] at hd2_full
    intro j hj
    dsimp only [d2Pos, d2ChildPos]
    rw [hfull.2 j (by omega), hpre.2 j (by omega), ← hd2_full j (by omega)]
  -- Verify `ViewWellStructured (view2M w) (view2D w X) (view2L w X) m`!
  have hW2 : ViewWellStructured (view2M w) (view2D w X) (view2L w X) m := by
    refine ⟨hm, fun t h => by cases hw : w t <;> simp [view2M, view2D, hw, isD1, isD2] at h ⊢,
      fun t h => by cases hw : w t <;> simp [view2M, view2L, hw, isD1, isD4] at h ⊢,
      fun t h => by cases hw : w t <;> simp [view2D, view2L, hw, isD2, isD4] at h ⊢,
      fun t h => ?_, fun t h => ?_, fun k => by rw [hv2D_cnt k]; omega⟩
    · have hne : t ≠ 0 := fun h0 => by subst h0; simp [view2D, hT.2.1, isD2] at h
      omega
    · rcases (Bool.and_eq_true _ _).mp h with ⟨hD4, hst⟩
      rcases selStarts_block_of_ge hm t (by omega) with ⟨k, hk1, hk2⟩
      have hsel := selOffsetOf_spec hOne hm k
      have hsp := rtree4_d2Child_spec hT hm k (selOffsetOf w X m k) hsel.1
      have hv := hv2_blk k
      have htLtNp : t < d2ChildEnd w m k (selOffsetOf w X m k) := by
        apply Classical.byContradiction; intro hge
        by_cases heq : t = d2ChildEnd w m k (selOffsetOf w X m k)
        · rw [heq] at hD4 hk2
          rcases hsp.2.2.2.2.2.1 with hM | hD2
          · omega
          · cases hw : w (d2ChildEnd w m k (selOffsetOf w X m k)) <;> simp [hw, isD2, isD4] at hD2 hD4
        · have := hv.2.2 t (by omega) (by omega); rw [this] at hst; exact nomatch hst
      -- Latest `isD1 || isD2` ancestor `d` of `t` satisfies `m k < d ≤ tk`, so `view2D w X d = true`!
      have hW1 := rtree4_v1_wellStructured hT hm
      rcases hW1.lAfterD t hD4 with ⟨d, hlat1, hD2d⟩
      rcases (latestTrue_eq_some_iff _ t d).mp hlat1 with ⟨hdLe, _, hno12⟩
      have hdGe : m k < d := by
        apply Classical.byContradiction; intro hle
        by_cases heq : d = m k
        · rw [heq] at hD2d
          have h1 : isD1 (w (m k)) = true := (hm.2 (m k)).mpr ⟨k, rfl⟩
          cases hw : w (m k) <;> simp [hw, isD1, isD2] at h1 hD2d
        · have h1 : isD1 (w (m k)) = true := (hm.2 (m k)).mpr ⟨k, rfl⟩
          have hMmk : (isD1 (w (m k)) || isD2 (w (m k))) = true := by rw [h1]; rfl
          have := hno12 (m k) (by omega) hk1; rw [hMmk] at this; exact nomatch this
      have hdLeTk : d ≤ d2ChildPos w m k (selOffsetOf w X m k) := by
        apply Classical.byContradiction; intro hgt
        have := (hsp.2.2.2.2.1 d (by omega) (by omega)).2; rw [hD2d] at this; exact nomatch this
      have hv2Dd : view2D w X d = true := (hv2D_eq k d (by omega) (by omega)).mpr ⟨hD2d, hdLeTk⟩
      refine ⟨d, (latestTrue_eq_some_iff _ t d).mpr ⟨hdLe, by rw [hv2Dd]; simp, fun q hq1 hq2 => ?_⟩, hv2Dd⟩
      have h12 := hno12 q hq1 hq2
      cases h1 : isD1 (w q) <;> cases h2 : isD2 (w q) <;> simp [h1, h2, view2M, view2D] at h12 ⊢
  -- Verify `VecTendsToInf` via `vecTendsToInf_of_d3_leaves`!
  have hInf : VecTendsToInf (viewTreeSeq m (view2D w X) (view2L w X)) := by
    apply vecTendsToInf_of_d3_leaves hT hLim hW2
    intro k j hj
    rw [hv2D_cnt k] at hj
    have hsel := selOffsetOf_spec hOne hm k
    have hspj := rtree4_d2Child_spec hT hm k j (by omega)
    have hv := hv2_blk k
    have hposEq : d2Pos m (view2D w X) k j = d2ChildPos w m k j := hv2D_pos k j hj
    -- Note `d2ChildEnd w m k j ≤ d2End m (view2D w X) k j`!
    have hendLe : d2ChildEnd w m k j ≤ d2End m (view2D w X) k j := by
      dsimp only [d2End, d2ChildEnd]
      rw [hv2D_cnt k]
      by_cases hj1 : j + 1 < selOffsetOf w X m k + 1
      · have hj1' : j + 1 < countTrue (fun t => isD2 (w t)) (m k) (m (k + 1)) := by
          have := hsel.1; dsimp only [d1Deg] at this; omega
        rw [ite_eq_left hj1, ite_eq_left hj1', hv2D_pos k (j + 1) hj1]
        exact Nat.le_refl _
      · rw [ite_eq_right hj1]
        split
        · rename_i hlt'
          have h1 := rtree4_d2Child_spec hT hm k (j + 1) hlt'
          dsimp only [d2ChildPos] at h1; omega
        · exact Nat.le_refl _
    refine ⟨d2ChildPos w m k j + 1, by rw [hposEq]; omega, (hT.2.2.2.1 _).2.1 hspj.2.2.2.1,
      fun p hp1 hAllD4 => ?_⟩
    have hpd4 : w p = .d4 := hAllD4 p hp1 (Nat.le_refl p)
    have hpltEnd : p < d2ChildEnd w m k j := Classical.byContradiction fun hge => by
      have hendGt : d2ChildPos w m k j + 1 < d2ChildEnd w m k j := by
        have hd3 := (hT.2.2.2.1 _).2.1 hspj.2.2.2.1
        have hne : d2ChildPos w m k j + 1 ≠ d2ChildEnd w m k j := fun heq => by
          rcases hspj.2.2.2.2.2.1 with hM | hD2
          · have h1 : isD1 (w (m (k + 1))) = true := (hm.2 (m (k + 1))).mpr ⟨k + 1, rfl⟩
            rw [← hM, ← heq, hd3] at h1; exact nomatch h1
          · rw [← heq, hd3] at hD2; exact nomatch hD2
        omega
      have hed4 := hAllD4 (d2ChildEnd w m k j) hendGt (by omega)
      rcases hspj.2.2.2.2.2.1 with hM | hD2
      · have h1 : isD1 (w (m (k + 1))) = true := (hm.2 (m (k + 1))).mpr ⟨k + 1, rfl⟩
        rw [← hM, hed4] at h1; exact nomatch h1
      · rw [hed4] at hD2; exact nomatch hD2
    have hEndLeNp : d2ChildEnd w m k j ≤ d2ChildEnd w m k (selOffsetOf w X m k) := by
      by_cases hje : j = selOffsetOf w X m k
      · subst hje; exact Nat.le_refl _
      · have hlt' : j + 1 < countTrue (fun t => isD2 (w t)) (m k) (m (k + 1)) := by
          have := hsel.1; dsimp only [d1Deg] at this; omega
        have h1 : d2ChildEnd w m k j = d2Pos m (fun t => isD2 (w t)) k (j + 1) := by
          dsimp only [d2ChildEnd, d2End]; rw [ite_eq_left hlt']
        rw [h1]
        have hleTk : d2Pos m (fun t => isD2 (w t)) k (j + 1) ≤ d2ChildPos w m k (selOffsetOf w X m k) := by
          by_cases h2 : j + 1 = selOffsetOf w X m k
          · rw [h2]; exact Nat.le_refl _
          · exact Nat.le_of_lt (nthTrueLen_strictMono _ _ _ (by omega) hsel.1)
        have hspSel := rtree4_d2Child_spec hT hm k (selOffsetOf w X m k) hsel.1
        omega
    have hv2Lp : view2L w X p = true := by
      dsimp only [view2L]; rw [hpd4]; simp only [isD4, Bool.true_and]
      by_cases hpTk : p ≤ d2ChildPos w m k (selOffsetOf w X m k)
      · rw [hv.1 p (by omega) hpTk]; rfl
      · rw [hv.2.1 p (by omega) (by omega)]; rfl
    exact ⟨by omega, hv2Lp⟩
  rw [almostConstView_iff hW2 hInf]
  simp only [hv2D_cnt]
  constructor
  · rintro ⟨c, N, hN⟩
    exact ⟨c - 1, N, fun k hk => by have h1 := hN k hk; dsimp only at h1; omega⟩
  · rintro ⟨c, N, hN⟩
    exact ⟨c + 1, N, fun k hk => by have h1 := hN k hk; dsimp only at h1 ⊢; omega⟩

/-- **Generic Marked-`.d2` Subset View Bridge** (covers `v3` and `v4 b` uniformly!). -/
theorem d2SubsetView_almostConst_iff {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hT : RTree4 w) (hLim : D3LeafCountsTendToInf w)
    (hm : SelStarts (fun t => isD1 (w t)) m)
    (M2 : Nat → Bool) (hSub : ∀ t, M2 t = true → isD2 (w t) = true)
    (m2 : Nat → Nat) (hm2 : SelStarts M2 m2) :
    let D2 : Nat → Bool := fun t => isD3 (w t) && inMarkedD2 M2 w t
    let L2 : Nat → Bool := fun t => isD4 (w t) && inMarkedD2 M2 w t
    (∀ r k j, j < d1Deg w m k → m2 r = d2ChildPos w m k j →
      countTrue D2 (m2 r) (m2 (r + 1)) = d2Deg w m k j) ∧
    (ViewAlmostConstSem (M := M) M2 D2 L2 ↔
      AlmostConst (fun r => countTrue D2 (m2 r) (m2 (r + 1)))) := by
  intro D2 L2
  have hSubtreeEnd : ∀ r k j, j < d1Deg w m k → m2 r = d2ChildPos w m k j →
      d2ChildEnd w m k j ≤ m2 (r + 1) := by
    intro r k j hj hmr
    have hsp := rtree4_d2Child_spec hT hm k j hj
    have hgt := hm2.1 r
    have hD2next : isD2 (w (m2 (r + 1))) = true := hSub _ ((hm2.2 _).mpr ⟨r + 1, rfl⟩)
    apply Classical.byContradiction; intro hlt
    have := (hsp.2.2.2.2.1 (m2 (r + 1)) (by omega) (by omega)).2
    rw [hD2next] at this; exact nomatch this
  -- Exact `inMarkedD2 M2 w t` inside `[m2 r, m2 (r + 1))`: `true` iff `t < d2ChildEnd w m k j`!
  have hinM_block : ∀ r k j, j < d1Deg w m k → m2 r = d2ChildPos w m k j →
      ∀ t, m2 r ≤ t → t < m2 (r + 1) →
        inMarkedD2 M2 w t = decide (t < d2ChildEnd w m k j) := by
    intro r k j hj hmr t ht1 ht2
    have hsp := rtree4_d2Child_spec hT hm k j hj
    have hM2r : M2 (m2 r) = true := (hm2.2 _).mpr ⟨r, rfl⟩
    by_cases hlt : t < d2ChildEnd w m k j
    · rw [decide_eq_true hlt]
      simp [inMarkedD2, hsp.2.2.2.2.2.2.2 t (by omega) hlt, ← hmr, hM2r]
    · rw [decide_eq_false hlt]
      dsimp only [inMarkedD2]
      cases hlat : latestTrue (fun s => isD1 (w s) || isD2 (w s)) t with
      | none => rfl
      | some d =>
        rcases (latestTrue_eq_some_iff _ t d).mp hlat with ⟨hdLe, hd12, hnoAfter⟩
        have hEnd12 : (isD1 (w (d2ChildEnd w m k j)) || isD2 (w (d2ChildEnd w m k j))) = true := by
          rcases hsp.2.2.2.2.2.1 with hM | hD2
          · have h1 : isD1 (w (m (k + 1))) = true := (hm.2 (m (k + 1))).mpr ⟨k + 1, rfl⟩
            rw [hM, h1]; rfl
          · rw [hD2]; simp
        have hdGe : d2ChildEnd w m k j ≤ d := Classical.byContradiction fun hlt' => by
          have := hnoAfter (d2ChildEnd w m k j) (by omega) (by omega); rw [hEnd12] at this; exact nomatch this
        cases hM2d : M2 d
        · exact hM2d
        · rcases (hm2.2 d).mp hM2d with ⟨r', hr'⟩
          have hr'gt : r < r' := Classical.byContradiction fun hle => by
            have := selStarts_mono hm2 r' r (by omega); omega
          have := selStarts_mono hm2 (r + 1) r' (by omega); omega
  -- Exact count of `D2` in `[m2 r, m2 (r + 1))`!
  have hCnt : ∀ r k j, j < d1Deg w m k → m2 r = d2ChildPos w m k j →
      countTrue D2 (m2 r) (m2 (r + 1)) = d2Deg w m k j := by
    intro r k j hj hmr
    have hsp := rtree4_d2Child_spec hT hm k j hj
    have hEndLe := hSubtreeEnd r k j hj hmr
    dsimp only [countTrue, d2Deg]
    have hsplit : m2 (r + 1) - m2 r = (d2ChildEnd w m k j - m2 r) + (m2 (r + 1) - d2ChildEnd w m k j) := by omega
    rw [hsplit, countTrueLen_add]
    have ha : m2 r + (d2ChildEnd w m k j - m2 r) = d2ChildEnd w m k j := by omega
    rw [ha]
    have hpost0 : countTrueLen D2 (d2ChildEnd w m k j) (m2 (r + 1) - d2ChildEnd w m k j) = 0 := by
      apply countTrueLen_zero_of_false; intro t ht1 ht2
      have hin := hinM_block r k j hj hmr t (by omega) (by omega)
      rw [decide_eq_false (by omega)] at hin; simp [D2, hin]
    have hpre : countTrueLen D2 (m2 r) (d2ChildEnd w m k j - m2 r) =
        countTrueLen (fun t => isD3 (w t)) (d2ChildPos w m k j) (d2ChildEnd w m k j - d2ChildPos w m k j) := by
      rw [hmr]; apply countTrueLen_congr; intro t ht1 ht2
      have hin := hinM_block r k j hj hmr t (by omega) (by omega)
      rw [decide_eq_true (by omega)] at hin; simp [D2, hin]
    rw [hpost0, hpre, Nat.add_zero]
  -- Verify `ViewWellStructured M2 D2 L2 m2`!
  have hW : ViewWellStructured M2 D2 L2 m2 := by
    refine ⟨hm2,
      fun t h => by have hd := hSub t h; cases hw : w t <;> simp [D2, hw, isD2, isD3] at hd ⊢,
      fun t h => by have hd := hSub t h; cases hw : w t <;> simp [L2, hw, isD2, isD4] at hd ⊢,
      fun t h => by rcases (Bool.and_eq_true _ _).mp h with ⟨h3, _⟩; cases hw : w t <;> simp [L2, hw, isD3, isD4] at h3 ⊢,
      fun t h => ?_, fun t h => ?_, fun r => ?_⟩
    · rcases (Bool.and_eq_true _ _).mp h with ⟨h3, hin⟩
      dsimp only [inMarkedD2] at hin
      cases hlat : latestTrue (fun s => isD1 (w s) || isD2 (w s)) t with
      | none => rw [hlat] at hin; exact nomatch hin
      | some d =>
        rw [hlat] at hin
        rcases (latestTrue_eq_some_iff _ t d).mp hlat with ⟨hdLe, _, _⟩
        rcases (hm2.2 d).mp hin with ⟨r, rfl⟩
        have hle := selStarts_mono hm2 0 r (Nat.zero_le _)
        have hne : t ≠ m2 r := fun heq => by
          subst heq; have hd := hSub _ hin; cases hw : w (m2 r) <;> simp [hw, isD2, isD3] at hd h3
        omega
    · rcases (Bool.and_eq_true _ _).mp h with ⟨h4, hin⟩
      dsimp only [inMarkedD2] at hin
      cases hlat : latestTrue (fun s => isD1 (w s) || isD2 (w s)) t with
      | none => rw [hlat] at hin; exact nomatch hin
      | some d =>
        rw [hlat] at hin
        rcases (latestTrue_eq_some_iff _ t d).mp hlat with ⟨hdLe, _, hno12⟩
        have hdD2 := hSub d hin
        have hd3_1 : w (d + 1) = .d3 := (hT.2.2.2.1 d).2.1 hdD2
        have hne0 : t ≠ d := fun heq => by subst heq; cases hw : w t <;> simp [hw, isD2, isD4] at hdD2 h4
        have hne1 : t ≠ d + 1 := fun heq => by subst heq; rw [hd3_1] at h4; exact nomatch h4
        have hlt1 : d + 1 < t := by omega
        -- Find latest `.d3` in `[d + 1, t)`.
        have hex3 : ∃ d3p, d3p ≤ t ∧ w d3p = .d3 ∧ ∀ q, d3p < q → q ≤ t → w q ≠ .d3 := by
          rcases nat_least_of_exists (fun off => off ≤ t ∧ w (t - off) = .d3)
            ⟨t - (d + 1), by omega, by rw [show t - (t - (d + 1)) = d + 1 by omega]; exact hd3_1⟩
            with ⟨off, ⟨hoff1, hoff2⟩, hmin⟩
          refine ⟨t - off, by omega, hoff2, fun q hq1 hq2 hq3 =>
            hmin (t - q) (by omega) ⟨by omega, by rw [show t - (t - q) = q by omega]; exact hq3⟩⟩
        rcases hex3 with ⟨d3p, hd3Le, hd3w, hno3⟩
        have hd3Ge : d + 1 ≤ d3p := Classical.byContradiction fun hlt => hno3 (d + 1) (by omega) (by omega) hd3_1
        have hlat_d3p : latestTrue (fun s => isD1 (w s) || isD2 (w s)) d3p = some d := by
          rw [latestTrue_eq_some_iff]
          exact ⟨by omega, by rw [hdD2]; simp, fun q hq1 hq2 => hno12 q hq1 (by omega)⟩
        have hD2_d3p : D2 d3p = true := by simp [D2, hd3w, isD3, inMarkedD2, hlat_d3p, hin]
        refine ⟨d3p, (latestTrue_eq_some_iff _ t d3p).mpr ⟨hd3Le, by rw [hD2_d3p]; simp, fun q hq1 hq2 => ?_⟩, hD2_d3p⟩
        have h12 := hno12 q (by omega) hq2
        have h3 := hno3 q hq1 hq2
        have hM2f : M2 q = false := by
          cases hM : M2 q; rfl
          have := hSub q hM; rw [this] at h12; simp at h12
        have hD3f : isD3 (w q) = false := by cases hw : w q <;> simp [hw, isD3] at h3 ⊢
        simp [hM2f, D2, hD3f]
    · have hD2r : isD2 (w (m2 r)) = true := hSub _ ((hm2.2 _).mpr ⟨r, rfl⟩)
      rcases rtree4_d2_locate hT hm (m2 r) hD2r with ⟨k, j, hj, hmr⟩
      rw [hCnt r k j hj hmr]
      exact (rtree4_d2Child_spec hT hm k j hj).2.2.2.2.2.2.1
  -- Verify `VecTendsToInf` via `vecTendsToInf_of_d3_leaves`!
  have hInf : VecTendsToInf (viewTreeSeq m2 D2 L2) := by
    apply vecTendsToInf_of_d3_leaves hT hLim hW
    intro r j hj
    have hbd := d2Pos_bounds hW r j hj
    rcases (Bool.and_eq_true _ _).mp hbd.2.2 with ⟨hd3b, hin⟩
    have hwd3 : w (d2Pos m2 D2 r j) = .d3 := by cases hw : w (d2Pos m2 D2 r j) <;> simp [hw, isD3] at hd3b ⊢
    refine ⟨d2Pos m2 D2 r j, Nat.le_refl _, hwd3, fun p hp1 hAllD4 => ?_⟩
    have hpd4 : w p = .d4 := hAllD4 p hp1 (Nat.le_refl p)
    have hEndLt : p < d2End m2 D2 r j := Classical.byContradiction fun hge => by
      have hendGt : d2Pos m2 D2 r j < d2End m2 D2 r j := by
        dsimp only [d2End]; split
        · rename_i hj1; exact nthTrueLen_strictMono _ _ _ (Nat.lt_succ_self j) hj1
        · exact hbd.2.1
      have hed4 := hAllD4 (d2End m2 D2 r j) hendGt (by omega)
      by_cases hj1 : j + 1 < countTrue D2 (m2 r) (m2 (r + 1))
      · dsimp only [d2End] at hed4; rw [ite_eq_left hj1] at hed4
        have hD := (d2Pos_bounds hW r (j + 1) hj1).2.2
        dsimp only [D2] at hD; rw [hed4] at hD; exact nomatch hD
      · dsimp only [d2End] at hed4; rw [ite_eq_right hj1] at hed4
        have hM := (hm2.2 (m2 (r + 1))).mpr ⟨r + 1, rfl⟩
        have hD2 := hSub _ hM; rw [hed4] at hD2; exact nomatch hD2
    have hlatSame : latestTrue (fun s => isD1 (w s) || isD2 (w s)) p =
        latestTrue (fun s => isD1 (w s) || isD2 (w s)) (d2Pos m2 D2 r j) := by
      cases hlat0 : latestTrue (fun s => isD1 (w s) || isD2 (w s)) (d2Pos m2 D2 r j) with
      | none => simp [inMarkedD2, hlat0] at hin
      | some d =>
        rcases (latestTrue_eq_some_iff _ _ d).mp hlat0 with ⟨hdLe, hd12, hnoAfter⟩
        rw [latestTrue_eq_some_iff]
        refine ⟨by omega, hd12, fun q hq1 hq2 => ?_⟩
        by_cases hqLe : q ≤ d2Pos m2 D2 r j
        · exact hnoAfter q hq1 hqLe
        · have := hAllD4 q (by omega) hq2; rw [this]; rfl
    have hLp : L2 p = true := by
      dsimp only [L2, inMarkedD2]; rw [hpd4, hlatSame]; dsimp only [inMarkedD2] at hin; rw [hin]; rfl
    exact ⟨hEndLt, hLp⟩
  exact ⟨hCnt, almostConstView_iff hW hInf⟩

/-- **Generic Decrement View Bridge** (covers `v5a b` and `v5b b` uniformly!). -/
theorem decView_almostConst_iff {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hT : RTree4 w) (hLim : D3LeafCountsTendToInf w)
    (hm : SelStarts (fun t => isD1 (w t)) m)
    (isA isB : Nat → Bool)
    (hSubA : ∀ t, isA t = true → isD2 (w t) = true)
    (hSubB : ∀ t, isB t = true → isD2 (w t) = true)
    (hDisj : ∀ t, isA t = true → isB t = false)
    (mv : Nat → Nat) (hmv : SelStarts (decViewMarkers w isA isB).1 mv) :
    let vm := decViewMarkers w isA isB
    (∀ r k j, j < d1Deg w m k → mv r = d2ChildPos w m k j →
      (isA (mv r) = true → countTrue vm.2.1 (mv r) (mv (r + 1)) = d2Deg w m k j) ∧
      (isB (mv r) = true → 2 ≤ d2Deg w m k j ∧ countTrue vm.2.1 (mv r) (mv (r + 1)) = d2Deg w m k j - 1)) ∧
    (ViewAlmostConstSem (M := M) vm.1 vm.2.1 vm.2.2 ↔
      AlmostConst (fun r => countTrue vm.2.1 (mv r) (mv (r + 1)))) := by
  intro vm
  let isBValid : Nat → Bool := fun t => isB t && d2HasGe2D3 w t
  have hSubM : ∀ t, vm.1 t = true → isD2 (w t) = true := fun t h => by
    rcases (Bool.or_eq_true _ _).mp h with hA | hB
    · exact hSubA t hA
    · exact hSubB t ((Bool.and_eq_true _ _).mp hB).1
  have hSubtreeEnd : ∀ r k j, j < d1Deg w m k → mv r = d2ChildPos w m k j →
      d2ChildEnd w m k j ≤ mv (r + 1) := by
    intro r k j hj hmr
    have hsp := rtree4_d2Child_spec hT hm k j hj
    have hgt := hmv.1 r
    have hD2next := hSubM _ ((hmv.2 _).mpr ⟨r + 1, rfl⟩)
    apply Classical.byContradiction; intro hlt
    have := (hsp.2.2.2.2.1 (mv (r + 1)) (by omega) (by omega)).2
    rw [hD2next] at this; exact nomatch this
  have hd2Ge2_iff : ∀ k j, j < d1Deg w m k →
      (d2HasGe2D3 w (d2ChildPos w m k j) = true ↔ 2 ≤ d2Deg w m k j) := by
    intro k j hj
    dsimp only [d2HasGe2D3]; rw [decide_eq_true_eq]
    constructor
    · rintro ⟨_, m', hm', k', j', hj', hpos, hge2⟩
      have hmEq := selStarts_unique hm hm'
      have hpos' : d2ChildPos w m k j = d2ChildPos w m k' j' := by
        simpa [d2ChildPos, d2Pos, hmEq] using hpos
      have hj'' : j' < d1Deg w m k' := by simpa [d1Deg, hmEq] using hj'
      rcases rtree4_d2ChildPos_inj hT hm hj hj'' hpos' with ⟨rfl, rfl⟩
      simpa [d2Deg, d2ChildPos, d2ChildEnd, d2Pos, d2End, hmEq] using hge2
    · intro hge2; exact ⟨hT, m, hm, k, j, hj, rfl, hge2⟩
  -- Outside `[mv r, d2ChildEnd w m k j)`, neither `isA` nor `isBValid` holds on `latestTrue (isD1 || isD2)`!
  have hout : ∀ r k j, j < d1Deg w m k → mv r = d2ChildPos w m k j →
      ∀ t, d2ChildEnd w m k j ≤ t → t < mv (r + 1) →
        inMarkedD2 isA w t = false ∧ inMarkedD2 isBValid w t = false := by
    intro r k j hj hmr t ht1 ht2
    have hsp := rtree4_d2Child_spec hT hm k j hj
    dsimp only [inMarkedD2]
    cases hlat : latestTrue (fun s => isD1 (w s) || isD2 (w s)) t with
    | none => exact ⟨rfl, rfl⟩
    | some d =>
      rcases (latestTrue_eq_some_iff _ t d).mp hlat with ⟨hdLe, _, hnoAfter⟩
      have hEnd12 : (isD1 (w (d2ChildEnd w m k j)) || isD2 (w (d2ChildEnd w m k j))) = true := by
        rcases hsp.2.2.2.2.2.1 with hM | hD2
        · have h1 : isD1 (w (m (k + 1))) = true := (hm.2 (m (k + 1))).mpr ⟨k + 1, rfl⟩
          rw [hM, h1]; rfl
        · rw [hD2]; simp
      have hdGe : d2ChildEnd w m k j ≤ d := Classical.byContradiction fun hlt => by
        have := hnoAfter (d2ChildEnd w m k j) (by omega) (by omega); rw [hEnd12] at this; exact nomatch this
      have hnotMv : vm.1 d = false := by
        cases hM : vm.1 d; rfl
        rcases (hmv.2 d).mp hM with ⟨r', hr'⟩
        have hr'gt : r < r' := Classical.byContradiction fun hle => by
          have := selStarts_mono hmv r' r (by omega); omega
        have := selStarts_mono hmv (r + 1) r' (by omega); omega
      cases hA : isA d <;> cases hB : isBValid d <;> simp [vm, decViewMarkers, isBValid, hA, hB] at hnotMv ⊢
  -- Exact count of `vm.2.1` inside `[mv r, mv (r + 1))`!
  have hCnt : ∀ r k j, j < d1Deg w m k → mv r = d2ChildPos w m k j →
      (isA (mv r) = true → countTrue vm.2.1 (mv r) (mv (r + 1)) = d2Deg w m k j) ∧
      (isB (mv r) = true → 2 ≤ d2Deg w m k j ∧ countTrue vm.2.1 (mv r) (mv (r + 1)) = d2Deg w m k j - 1) := by
    intro r k j hj hmr
    have hsp := rtree4_d2Child_spec hT hm k j hj
    have hEndLe := hSubtreeEnd r k j hj hmr
    have hMvr : vm.1 (mv r) = true := (hmv.2 _).mpr ⟨r, rfl⟩
    have hpost0 : countTrueLen vm.2.1 (d2ChildEnd w m k j) (mv (r + 1) - d2ChildEnd w m k j) = 0 := by
      apply countTrueLen_zero_of_false; intro t ht1 ht2
      have ho := hout r k j hj hmr t ht1 (by omega)
      simp [vm, decViewMarkers, isBValid] at ho ⊢; simp [ho.1, ho.2]
    have hsplit : countTrue vm.2.1 (mv r) (mv (r + 1)) = countTrue vm.2.1 (mv r) (d2ChildEnd w m k j) := by
      dsimp only [countTrue]
      have hsp1 : mv (r + 1) - mv r = (d2ChildEnd w m k j - mv r) + (mv (r + 1) - d2ChildEnd w m k j) := by omega
      rw [hsp1, countTrueLen_add, show mv r + (d2ChildEnd w m k j - mv r) = d2ChildEnd w m k j by omega, hpost0, Nat.add_zero]
    constructor
    · intro hAr
      rw [hsplit, hmr]; dsimp only [countTrue, d2Deg]
      apply countTrueLen_congr; intro t ht1 ht2
      have hinA : inMarkedD2 isA w t = true := by
        simp [inMarkedD2, hsp.2.2.2.2.2.2.2 t ht1 (by omega), ← hmr, hAr]
      simp [vm, decViewMarkers, hinA]
    · intro hBr
      have hAf : isA (mv r) = false := by
        cases h : isA (mv r); rfl; have := hDisj _ h; rw [hBr] at this; exact nomatch this
      have hBV : isBValid (mv r) = true := by
        rcases (Bool.or_eq_true _ _).mp hMvr with hA | hB
        · rw [hAf] at hA; exact nomatch hA
        · exact hB
      have hge2 : 2 ≤ d2Deg w m k j := (hd2Ge2_iff k j hj).mp (by rw [← hmr]; exact ((Bool.and_eq_true _ _).mp hBV).2)
      refine ⟨hge2, ?_⟩
      rw [hsplit, hmr]
      have hd3_1 : w (d2ChildPos w m k j + 1) = .d3 := (hT.2.2.2.1 _).2.1 hsp.2.2.2.1
      have hlen2 : d2ChildPos w m k j + 2 ≤ d2ChildEnd w m k j := by
        have hlt1 : 1 < countTrueLen (fun s => isD3 (w s)) (d2ChildPos w m k j)
            (d2ChildEnd w m k j - d2ChildPos w m k j) := by
          dsimp only [d2Deg, countTrue] at hge2; omega
        have hnth1 := nthTrueLen_spec (fun s => isD3 (w s)) (d2ChildPos w m k j)
          (d2ChildEnd w m k j - d2ChildPos w m k j) 1 hlt1
        have hnth0 := nthTrueLen_spec (fun s => isD3 (w s)) (d2ChildPos w m k j)
          (d2ChildEnd w m k j - d2ChildPos w m k j) 0 (by omega)
        have hlt01 := nthTrueLen_strictMono (fun s => isD3 (w s)) (d2ChildPos w m k j)
          (d2ChildEnd w m k j - d2ChildPos w m k j) (Nat.lt_succ_self 0) hlt1
        have hne0 : nthTrueLen (fun s => isD3 (w s)) (d2ChildPos w m k j)
            (d2ChildEnd w m k j - d2ChildPos w m k j) 0 ≠ d2ChildPos w m k j := fun heq => by
          rw [heq] at hnth0; have := hsp.2.2.2.1; cases hw : w (d2ChildPos w m k j) <;> simp [hw, isD2, isD3] at this hnth0
        have h0gt : d2ChildPos w m k j < nthTrueLen (fun s => isD3 (w s)) (d2ChildPos w m k j)
            (d2ChildEnd w m k j - d2ChildPos w m k j) 0 := Nat.lt_of_le_of_ne hnth0.1 hne0.symm
        have h1hi := hnth1.2.1; have hgt := hsp.2.1
        omega
      dsimp only [countTrue, d2Deg]
      have hsp2 : d2ChildEnd w m k j - d2ChildPos w m k j = 2 + (d2ChildEnd w m k j - (d2ChildPos w m k j + 2)) := by omega
      rw [hsp2, countTrueLen_add, countTrueLen_add]
      have h2_vm : countTrueLen vm.2.1 (d2ChildPos w m k j) 2 = 0 := by
        dsimp only [countTrueLen]
        have h0 : isD3 (w (d2ChildPos w m k j)) = false := by
          have := hsp.2.2.2.1; cases hw : w (d2ChildPos w m k j) <;> simp [hw, isD2, isD3] at this ⊢
        have hinAf1 : inMarkedD2 isA w (d2ChildPos w m k j + 1) = false := by
          dsimp only [inMarkedD2]
          rw [hsp.2.2.2.2.2.2.2 (d2ChildPos w m k j + 1) (by omega) (by omega), ← hmr]
          exact hAf
        have hvm0 : vm.2.1 (d2ChildPos w m k j) = false := by simp [vm, decViewMarkers, h0]
        have hvm1 : vm.2.1 (d2ChildPos w m k j + 1) = false := by
          dsimp only [vm, decViewMarkers]; rw [hinAf1, show d2ChildPos w m k j + 1 - 1 = d2ChildPos w m k j by omega, hsp.2.2.2.1]; simp
        simp only [Nat.add_zero, hvm0, hvm1]; rfl
      have h2_d3 : countTrueLen (fun s => isD3 (w s)) (d2ChildPos w m k j) 2 = 1 := by
        have h0 : isD3 (w (d2ChildPos w m k j)) = false := by
          have := hsp.2.2.2.1; cases hw : w (d2ChildPos w m k j) <;> simp [hw, isD2, isD3] at this ⊢
        have h1 : isD3 (w (d2ChildPos w m k j + 1)) = true := by rw [hd3_1]; rfl
        simp only [countTrueLen, Nat.add_zero, h0, h1, Bool.false_eq_true, ↓reduceIte]
      have hrest : countTrueLen vm.2.1 (d2ChildPos w m k j + 2) (d2ChildEnd w m k j - (d2ChildPos w m k j + 2)) =
          countTrueLen (fun s => isD3 (w s)) (d2ChildPos w m k j + 2) (d2ChildEnd w m k j - (d2ChildPos w m k j + 2)) := by
        apply countTrueLen_congr; intro t ht1 ht2
        have hinB : inMarkedD2 (fun s => isB s && d2HasGe2D3 w s) w t = true := by
          dsimp only [inMarkedD2]
          rw [hsp.2.2.2.2.2.2.2 t (by omega) (by omega), ← hmr]
          exact hBV
        have hnd2 : isD2 (w (t - 1)) = false := (hsp.2.2.2.2.1 (t - 1) (by omega) (by omega)).2
        have htpos : decide (0 < t) = true := decide_eq_true (by omega)
        dsimp only [vm, decViewMarkers]
        rw [hinB, htpos, hnd2]; simp
      rw [h2_vm, h2_d3, hrest]; omega
  -- Verify `ViewWellStructured vm.1 vm.2.1 vm.2.2 mv`!
  have hW : ViewWellStructured vm.1 vm.2.1 vm.2.2 mv := by
    refine ⟨hmv,
      fun t h => by have hd := hSubM t h; cases hw : w t <;> simp [vm, decViewMarkers, hw, isD2, isD3] at hd ⊢,
      fun t h => by have hd := hSubM t h; cases hw : w t <;> simp [vm, decViewMarkers, hw, isD2, isD4] at hd ⊢,
      fun t h => by rcases (Bool.and_eq_true _ _).mp h with ⟨h3, _⟩; cases hw : w t <;> simp [vm, decViewMarkers, hw, isD3, isD4] at h3 ⊢,
      fun t h => ?_, fun t h => ?_, fun r => ?_⟩
    · rcases (Bool.and_eq_true _ _).mp h with ⟨h3, hIn⟩
      have hMd : ∃ d, latestTrue (fun s => isD1 (w s) || isD2 (w s)) t = some d ∧ vm.1 d = true := by
        rcases (Bool.or_eq_true _ _).mp hIn with hA | hB
        · dsimp only [inMarkedD2] at hA
          cases hlat : latestTrue (fun s => isD1 (w s) || isD2 (w s)) t with
          | none => rw [hlat] at hA; exact nomatch hA
          | some d => rw [hlat] at hA; exact ⟨d, rfl, by simp [vm, decViewMarkers, hA]⟩
        · have hB' := ((Bool.and_eq_true _ _).mp hB).1
          dsimp only [inMarkedD2] at hB'
          cases hlat : latestTrue (fun s => isD1 (w s) || isD2 (w s)) t with
          | none => rw [hlat] at hB'; exact nomatch hB'
          | some d => rw [hlat] at hB'; exact ⟨d, rfl, by simp [vm, decViewMarkers, hB']⟩
      rcases hMd with ⟨d, hlat, hMd⟩
      rcases (latestTrue_eq_some_iff _ t d).mp hlat with ⟨hdLe, _, _⟩
      rcases (hmv.2 d).mp hMd with ⟨r, rfl⟩
      have hle := selStarts_mono hmv 0 r (Nat.zero_le _)
      have hne : t ≠ mv r := fun heq => by
        subst heq; have hd := hSubM _ hMd; cases hw : w (mv r) <;> simp [hw, isD2, isD3] at hd h3
      omega
    · rcases (Bool.and_eq_true _ _).mp h with ⟨h4, hIn⟩
      -- Latest `.d1`/`.d2` ancestor `d` has `vm.1 d = true`, and latest `.d3` ancestor `d3p` satisfies `vm.2.1 d3p = true`!
      rcases (Bool.or_eq_true _ _).mp hIn with hA | hB
      · dsimp only [inMarkedD2] at hA
        cases hlat : latestTrue (fun s => isD1 (w s) || isD2 (w s)) t with
        | none => rw [hlat] at hA; exact nomatch hA
        | some d =>
          rw [hlat] at hA; dsimp only at hA
          rcases (latestTrue_eq_some_iff _ t d).mp hlat with ⟨hdLe, _, hno12⟩
          have hdD2 := hSubA d hA
          have hd3_1 : w (d + 1) = .d3 := (hT.2.2.2.1 d).2.1 hdD2
          have hne0 : t ≠ d := fun heq => by rw [heq] at h4; cases hw : w d <;> simp [hw, isD2, isD4] at hdD2 h4
          have hne1 : t ≠ d + 1 := fun heq => by rw [heq, hd3_1] at h4; exact nomatch h4
          have hex3 : ∃ d3p, d3p ≤ t ∧ w d3p = .d3 ∧ ∀ q, d3p < q → q ≤ t → w q ≠ .d3 := by
            rcases nat_least_of_exists (fun off => off ≤ t ∧ w (t - off) = .d3)
              ⟨t - (d + 1), by omega, by rw [show t - (t - (d + 1)) = d + 1 by omega]; exact hd3_1⟩
              with ⟨off, ⟨hoff1, hoff2⟩, hmin⟩
            refine ⟨t - off, by omega, hoff2, fun q hq1 hq2 hq3 =>
              hmin (t - q) (by omega) ⟨by omega, by rw [show t - (t - q) = q by omega]; exact hq3⟩⟩
          rcases hex3 with ⟨d3p, hd3Le, hd3w, hno3⟩
          have hd3Ge : d + 1 ≤ d3p := Classical.byContradiction fun hlt => hno3 (d + 1) (by omega) (by omega) hd3_1
          have hlat_d3p : latestTrue (fun s => isD1 (w s) || isD2 (w s)) d3p = some d := by
            rw [latestTrue_eq_some_iff]
            exact ⟨by omega, by rw [hdD2]; simp, fun q hq1 hq2 => hno12 q hq1 (by omega)⟩
          have hDv : vm.2.1 d3p = true := by simp [vm, decViewMarkers, hd3w, isD3, inMarkedD2, hlat_d3p, hA]
          refine ⟨d3p, (latestTrue_eq_some_iff _ t d3p).mpr ⟨hd3Le, by rw [hDv]; simp, fun q hq1 hq2 => ?_⟩, hDv⟩
          have h12 := hno12 q (by omega) hq2
          have h3 := hno3 q hq1 hq2
          have hMf : vm.1 q = false := by
            cases hM : vm.1 q; rfl; have := hSubM q hM; rw [this] at h12; simp at h12
          have hD3f : isD3 (w q) = false := by cases hw : w q <;> simp [hw, isD3] at h3 ⊢
          rw [hMf]; simp [vm, decViewMarkers, hD3f]
      · rcases (Bool.and_eq_true _ _).mp hB with ⟨hBV, hSec⟩
        dsimp only [inMarkedD2] at hBV
        cases hlat : latestTrue (fun s => isD1 (w s) || isD2 (w s)) t with
        | none => rw [hlat] at hBV; exact nomatch hBV
        | some d =>
          rw [hlat] at hBV; dsimp only at hBV
          rcases (latestTrue_eq_some_iff _ t d).mp hlat with ⟨hdLe, _, hno12⟩
          have hdD2 := hSubB d ((Bool.and_eq_true _ _).mp hBV).1
          have hd3_1 : w (d + 1) = .d3 := (hT.2.2.2.1 d).2.1 hdD2
          dsimp only [inSecondOrLaterD3] at hSec
          cases hlat3 : latestTrue (fun s => isD3 (w s)) t with
          | none => rw [hlat3] at hSec; exact nomatch hSec
          | some d3p =>
            rw [hlat3] at hSec; dsimp only at hSec
            rcases (latestTrue_eq_some_iff _ t d3p).mp hlat3 with ⟨hd3Le, hd3t, hno3⟩
            have hd3Ge : d + 1 ≤ d3p := Classical.byContradiction fun hlt => by
              have hne0 : t ≠ d := fun heq => by rw [heq] at h4; cases hw : w d <;> simp [hw, isD2, isD4] at hdD2 h4
              have hne1 : t ≠ d + 1 := fun heq => by rw [heq, hd3_1] at h4; exact nomatch h4
              have := hno3 (d + 1) (by omega) (by omega); rw [hd3_1] at this; exact nomatch this
            have hlat_d3p : latestTrue (fun s => isD1 (w s) || isD2 (w s)) d3p = some d := by
              rw [latestTrue_eq_some_iff]
              exact ⟨by omega, by rw [hdD2]; simp, fun q hq1 hq2 => hno12 q hq1 (by omega)⟩
            have hDv : vm.2.1 d3p = true := by
              dsimp only [vm, decViewMarkers]; simp only [hd3t, Bool.true_and]
              have : inMarkedD2 (fun t => isB t && d2HasGe2D3 w t) w d3p = true := by
                simp only [inMarkedD2, hlat_d3p]; exact hBV
              rw [this, hSec]; simp
            refine ⟨d3p, (latestTrue_eq_some_iff _ t d3p).mpr ⟨hd3Le, by rw [hDv]; simp, fun q hq1 hq2 => ?_⟩, hDv⟩
            have h12 := hno12 q (by omega) hq2
            have h3 := hno3 q hq1 hq2
            have hMf : vm.1 q = false := by
              cases hM : vm.1 q; rfl; have := hSubM q hM; rw [this] at h12; simp at h12
            rw [hMf]; simp [vm, decViewMarkers, h3]
    · have hMvr : vm.1 (mv r) = true := (hmv.2 _).mpr ⟨r, rfl⟩
      have hD2r := hSubM _ hMvr
      rcases rtree4_d2_locate hT hm (mv r) hD2r with ⟨k, j, hj, hmr⟩
      rcases (Bool.or_eq_true _ _).mp hMvr with hA | hB
      · rw [(hCnt r k j hj hmr).1 hA]; exact (rtree4_d2Child_spec hT hm k j hj).2.2.2.2.2.2.1
      · have h2 := (hCnt r k j hj hmr).2 ((Bool.and_eq_true _ _).mp hB).1; omega
  -- Verify `VecTendsToInf` via `vecTendsToInf_of_d3_leaves`!
  have hInf : VecTendsToInf (viewTreeSeq mv vm.2.1 vm.2.2) := by
    apply vecTendsToInf_of_d3_leaves hT hLim hW
    intro r j hj
    have hbd := d2Pos_bounds hW r j hj
    rcases (Bool.and_eq_true _ _).mp hbd.2.2 with ⟨hd3b, hin⟩
    have hwd3 : w (d2Pos mv vm.2.1 r j) = .d3 := by cases hw : w (d2Pos mv vm.2.1 r j) <;> simp [hw, isD3] at hd3b ⊢
    refine ⟨d2Pos mv vm.2.1 r j, Nat.le_refl _, hwd3, fun p hp1 hAllD4 => ?_⟩
    have hpd4 : w p = .d4 := hAllD4 p hp1 (Nat.le_refl p)
    have hEndLt : p < d2End mv vm.2.1 r j := Classical.byContradiction fun hge => by
      have hendGt : d2Pos mv vm.2.1 r j < d2End mv vm.2.1 r j := by
        dsimp only [d2End]; split
        · rename_i hj1; exact nthTrueLen_strictMono _ _ _ (Nat.lt_succ_self j) hj1
        · exact hbd.2.1
      have hed4 := hAllD4 (d2End mv vm.2.1 r j) hendGt (by omega)
      by_cases hj1 : j + 1 < countTrue vm.2.1 (mv r) (mv (r + 1))
      · dsimp only [d2End] at hed4; rw [ite_eq_left hj1] at hed4
        have hD := ((Bool.and_eq_true _ _).mp (d2Pos_bounds hW r (j + 1) hj1).2.2).1
        rw [hed4] at hD; exact nomatch hD
      · dsimp only [d2End] at hed4; rw [ite_eq_right hj1] at hed4
        have hM := (hmv.2 (mv (r + 1))).mpr ⟨r + 1, rfl⟩
        have hD2 := hSubM _ hM; rw [hed4] at hD2; exact nomatch hD2
    have hlat12_eq : ∀ d, latestTrue (fun s => isD1 (w s) || isD2 (w s)) (d2Pos mv vm.2.1 r j) = some d →
        latestTrue (fun s => isD1 (w s) || isD2 (w s)) p = some d := by
      intro d hlat0
      rcases (latestTrue_eq_some_iff _ _ d).mp hlat0 with ⟨hdLe, hd12, hnoAfter⟩
      rw [latestTrue_eq_some_iff]
      refine ⟨by omega, hd12, fun q hq1 hq2 => ?_⟩
      by_cases hqLe : q ≤ d2Pos mv vm.2.1 r j
      · exact hnoAfter q hq1 hqLe
      · have := hAllD4 q (by omega) hq2; rw [this]; rfl
    have hlat3_p : latestTrue (fun s => isD3 (w s)) p = some (d2Pos mv vm.2.1 r j) := by
      rw [latestTrue_eq_some_iff]
      exact ⟨by omega, by rw [hwd3]; rfl, fun q hq1 hq2 => by rw [hAllD4 q hq1 hq2]; rfl⟩
    have hLp : vm.2.2 p = true := by
      rcases (Bool.or_eq_true _ _).mp hin with hA | hB
      · dsimp only [inMarkedD2] at hA
        cases hlat0 : latestTrue (fun s => isD1 (w s) || isD2 (w s)) (d2Pos mv vm.2.1 r j) with
        | none => rw [hlat0] at hA; exact nomatch hA
        | some d =>
          rw [hlat0] at hA
          simp [vm, decViewMarkers, hpd4, isD4, inMarkedD2, hlat12_eq d hlat0, hA]
      · rcases (Bool.and_eq_true _ _).mp hB with ⟨hBV, hSec⟩
        dsimp only [inMarkedD2] at hBV
        cases hlat0 : latestTrue (fun s => isD1 (w s) || isD2 (w s)) (d2Pos mv vm.2.1 r j) with
        | none => rw [hlat0] at hBV; exact nomatch hBV
        | some d =>
          rw [hlat0] at hBV
          dsimp only [vm, decViewMarkers]; simp only [hpd4, isD4, Bool.true_and]
          have h1 : inMarkedD2 (fun t => isB t && d2HasGe2D3 w t) w p = true := by
            simp only [inMarkedD2, hlat12_eq d hlat0]; exact hBV
          have h2 : inSecondOrLaterD3 w p = true := by
            simp only [inSecondOrLaterD3, hlat3_p]; exact hSec
          rw [h1, h2]; simp
    exact ⟨hEndLt, hLp⟩
  exact ⟨hCnt, almostConstView_iff hW hInf⟩

/-- **View 3 Bridge (`sub(w, X)`)**:
    `AlmostConst_3(w, X) ↔ AlmostConst (fun k => d2Deg w m k (selOffsetOf w X m k))`. -/
theorem view3_almostConst_iff {M : MinskyMachine} {w X : OmegaWord M} {m : Nat → Nat}
    (hOne : ROneD2 w X) (hLim : D3LeafCountsTendToInf w)
    (hm : SelStarts (fun t => isD1 (w t)) m) :
    (fAlmostConst .v3).eval (minskyStruct M) (pairEnv w X) ↔
      AlmostConst (fun k => d2Deg w m k (selOffsetOf w X m k)) := by
  rw [fAlmostConst_eval_iff]
  simp only [viewEnvMarkers, pairEnv_0, pairEnv_1, viewMarkers]
  let M3 : Nat → Bool := fun t => isD2 (w t) && toBoolWord X t
  let m3 : Nat → Nat := fun k => d2ChildPos w m k (selOffsetOf w X m k)
  have hm3 : SelStarts M3 m3 := by
    refine ⟨fun k => ?_, fun t => ⟨fun hM3 => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
    · have h1 := rtree4_d2Child_spec hOne.1 hm k (selOffsetOf w X m k) (selOffsetOf_spec hOne hm k).1
      have h2 := rtree4_d2Child_spec hOne.1 hm (k + 1) (selOffsetOf w X m (k + 1)) (selOffsetOf_spec hOne hm (k + 1)).1
      dsimp only [m3]; omega
    · rcases (Bool.and_eq_true _ _).mp hM3 with ⟨hD2, hXt⟩
      have hm0 := rtree4_m0 hOne.1 hm
      rcases selStarts_block_of_ge hm t (by omega) with ⟨k, hk1, hk2⟩
      exact ⟨k, (selOffsetOf_spec hOne hm k).2.2.1 t hk1 hk2 hXt⟩
    · subst hk
      have hs := selOffsetOf_spec hOne hm k
      have hsp := rtree4_d2Child_spec hOne.1 hm k (selOffsetOf w X m k) hs.1
      simp [M3, m3, hsp.2.2.2.1, hs.2.1]
  have hbr := d2SubsetView_almostConst_iff hOne.1 hLim hm M3 (fun t h => ((Bool.and_eq_true _ _).mp h).1) m3 hm3
  rw [hbr.2]
  have heq : (fun k => countTrue (fun t => isD3 (w t) && inMarkedD2 M3 w t) (m3 k) (m3 (k + 1))) =
      (fun k => d2Deg w m k (selOffsetOf w X m k)) :=
    funext fun k => hbr.1 k k (selOffsetOf w X m k) (selOffsetOf_spec hOne hm k).1 rfl
  rw [heq]

/-- Helper: shifting a sequence by a finite prefix `R0` preserves `AlmostConst`. -/
theorem almostConst_shift_iff (f : Nat → Nat) (R0 : Nat) :
    AlmostConst f ↔ AlmostConst (fun t => f (R0 + t)) := by
  constructor
  · rintro ⟨c, N, hN⟩; exact ⟨c, N, fun t ht => hN (R0 + t) (by omega)⟩
  · rintro ⟨c, N, hN⟩; exact ⟨c, R0 + N, fun k hk => by
      have : k = R0 + (k - R0) := by omega
      rw [this]; exact hN (k - R0) (by omega)⟩

/-- Helper: if `mv` enumerates a `.d2`-subset `Mv` which for all `k ≥ N` marks **exactly two**
    positions `pLo k < pHi k` inside block `[m k, m (k + 1))`, then after a finite prefix `R0`,
    `mv (R0 + 2 * j) = pLo (N + j)` and `mv (R0 + 2 * j + 1) = pHi (N + j)`! -/
theorem selStarts_cofin_pair_align {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hT : RTree4 w) (hm : SelStarts (fun t => isD1 (w t)) m)
    {Mv : Nat → Bool} {mv : Nat → Nat} (hmv : SelStarts Mv mv)
    (N : Nat) (pLo pHi : Nat → Nat)
    (hPair : ∀ k, N ≤ k →
      m k < pLo k ∧ pLo k < pHi k ∧ pHi k < m (k + 1) ∧
      ∀ t, m k ≤ t → t < m (k + 1) → (Mv t = true ↔ t = pLo k ∨ t = pHi k)) :
    ∃ R0, ∀ j, mv (R0 + 2 * j) = pLo (N + j) ∧ mv (R0 + 2 * j + 1) = pHi (N + j) := by
  have hm0 := rtree4_m0 hT hm
  have hPLoN : Mv (pLo N) = true := ((hPair N (Nat.le_refl N)).2.2.2 (pLo N) (by have := hPair N (Nat.le_refl N); omega)
    (by have := hPair N (Nat.le_refl N); omega)).mpr (Or.inl rfl)
  rcases (hmv.2 (pLo N)).mp hPLoN with ⟨R0, hR0⟩
  refine ⟨R0, fun j => ?_⟩
  have hstep_pair : ∀ r k, N ≤ k → mv r = pLo k → mv (r + 1) = pHi k := by
    intro r k hk hr
    have hp := hPair k hk
    have hMhi : Mv (pHi k) = true := (hp.2.2.2 (pHi k) (by omega) hp.2.2.1).mpr (Or.inr rfl)
    rcases (hmv.2 (pHi k)).mp hMhi with ⟨r', hr'⟩
    have hr'gt : r < r' := Classical.byContradiction fun hle => by
      have := selStarts_mono hmv r' r (by omega); omega
    have hle : mv (r + 1) ≤ pHi k := by rw [hr']; exact selStarts_mono hmv (r + 1) r' (by omega)
    have hgt : pLo k < mv (r + 1) := by have := hmv.1 r; omega
    have hM1 : Mv (mv (r + 1)) = true := (hmv.2 _).mpr ⟨r + 1, rfl⟩
    rcases (hp.2.2.2 (mv (r + 1)) (by omega) (by omega)).mp hM1 with h1 | h2
    · omega
    · exact h2
  have hstep_next : ∀ r k, N ≤ k → mv r = pHi k → mv (r + 1) = pLo (k + 1) := by
    intro r k hk hr
    have hp := hPair k hk
    have hp1 := hPair (k + 1) (by omega)
    have hMlo : Mv (pLo (k + 1)) = true := (hp1.2.2.2 (pLo (k + 1)) (by omega) (by omega)).mpr (Or.inl rfl)
    rcases (hmv.2 (pLo (k + 1))).mp hMlo with ⟨r', hr'⟩
    have hr'gt : r < r' := Classical.byContradiction fun hle => by
      have := selStarts_mono hmv r' r (by omega); omega
    have hle : mv (r + 1) ≤ pLo (k + 1) := by rw [hr']; exact selStarts_mono hmv (r + 1) r' (by omega)
    have hgt : pHi k < mv (r + 1) := by have := hmv.1 r; omega
    have hM1 : Mv (mv (r + 1)) = true := (hmv.2 _).mpr ⟨r + 1, rfl⟩
    by_cases hlt : mv (r + 1) < m (k + 1)
    · rcases (hp.2.2.2 (mv (r + 1)) (by omega) hlt).mp hM1 with h1 | h2 <;> omega
    · rcases (hp1.2.2.2 (mv (r + 1)) (by omega) (by omega)).mp hM1 with h1 | h2
      · exact h1
      · omega
  induction j with
  | zero =>
    have h0 : mv (R0 + 2 * 0) = pLo (N + 0) := by simpa using hR0.symm
    exact ⟨h0, hstep_pair (R0 + 2 * 0) (N + 0) (Nat.le_refl N) h0⟩
  | succ j ih =>
    have hLo : mv (R0 + 2 * (j + 1)) = pLo (N + (j + 1)) := by
      have := hstep_next (R0 + 2 * j + 1) (N + j) (by omega) ih.2
      simpa [show R0 + 2 * (j + 1) = (R0 + 2 * j + 1) + 1 by omega, show N + (j + 1) = (N + j) + 1 by omega] using this
    exact ⟨hLo, hstep_pair (R0 + 2 * (j + 1)) (N + (j + 1)) (by omega) hLo⟩

theorem isOffsetD2_iff {M : MinskyMachine} {w X : OmegaWord M} {m : Nat → Nat}
    (hOne : ROneD2 w X) (hm : SelStarts (fun t => isD1 (w t)) m) (off : Fin 4) (t : Nat) :
    isOffsetD2 w X off t = true ↔
      ∃ k, selOffsetOf w X m k + 3 < d1Deg w m k ∧ t = d2ChildPos w m k (selOffsetOf w X m k + off.val) := by
  dsimp only [isOffsetD2]; rw [decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, m', hm', k, hlt, ht⟩
    have hmEq : m' = m := funext fun r => (selStarts_unique hm hm' r).symm
    subst hmEq; exact ⟨k, hlt, ht⟩
  · rintro ⟨k, hlt, ht⟩
    exact ⟨hOne.1, hOne, m, hm, k, hlt, ht⟩

/-- **View `4_b` Bridge (`X_b ∪ Y_b`, Same check)**:
    Under `ROneD2 w X`, `D3LeafCountsTendToInf w`, cofinal `off + 3 < d1Deg`, and almost-constant
    degrees `ca, cb` at `off + oA` and `off + oB`: `AlmostConst_{4_b}(w, X) ↔ ca = cb`! -/
theorem view4_almostConst_iff {M : MinskyMachine} {w X : OmegaWord M} {m : Nat → Nat}
    (b : Bool) (hOne : ROneD2 w X) (hLim : D3LeafCountsTendToInf w)
    (hm : SelStarts (fun t => isD1 (w t)) m)
    {N0 ca cb : Nat}
    (hFit : ∀ k, N0 ≤ k → selOffsetOf w X m k + 3 < d1Deg w m k)
    (hA : AlmostConstVal (fun k => d2Deg w m k (selOffsetOf w X m k + (if b then 1 else 0))) ca)
    (hB : AlmostConstVal (fun k => d2Deg w m k (selOffsetOf w X m k + (if b then 3 else 2))) cb) :
    (fAlmostConst (.v4 b)).eval (minskyStruct M) (pairEnv w X) ↔ ca = cb := by
  rw [fAlmostConst_eval_iff]
  simp only [viewEnvMarkers, pairEnv_0, pairEnv_1, viewMarkers]
  let offA : Fin 4 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let offB : Fin 4 := if b then ⟨3, by decide⟩ else ⟨2, by decide⟩
  have hABlt : offA.val < offB.val := by cases b <;> decide
  let M4 : Nat → Bool := fun t => isOffsetD2 w X offA t || isOffsetD2 w X offB t
  have hSub4 : ∀ t, M4 t = true → isD2 (w t) = true := fun t h => by
    rcases (Bool.or_eq_true _ _).mp h with h1 | h2
    · rcases (isOffsetD2_iff hOne hm offA t).mp h1 with ⟨k, hlt, rfl⟩
      exact (rtree4_d2Child_spec hOne.1 hm k _ (by have := offA.isLt; omega)).2.2.2.1
    · rcases (isOffsetD2_iff hOne hm offB t).mp h2 with ⟨k, hlt, rfl⟩
      exact (rtree4_d2Child_spec hOne.1 hm k _ (by have := offB.isLt; omega)).2.2.2.1
  have hInf4 : ∀ N, ∃ t, N ≤ t ∧ M4 t = true := fun N => by
    let k := max N N0
    have hge : k ≤ m k := by
      have : ∀ n, n ≤ m n := fun n => by induction n with | zero => omega | succ n ih => have := hm.1 n; omega
      exact this k
    have hsp := rtree4_d2Child_spec hOne.1 hm k (selOffsetOf w X m k + offA.val) (by have := hFit k (Nat.le_max_right _ _); have := offA.isLt; omega)
    refine ⟨d2ChildPos w m k (selOffsetOf w X m k + offA.val), by omega, ?_⟩
    have h1 := (isOffsetD2_iff hOne hm offA _).mpr ⟨k, hFit k (Nat.le_max_right _ _), rfl⟩
    simp [M4, h1]
  rcases exists_selStarts M4 hInf4 with ⟨m4, hm4⟩
  have hbr := d2SubsetView_almostConst_iff hOne.1 hLim hm M4 hSub4 m4 hm4
  rw [hbr.2]
  -- Align `m4` with `(pLo, pHi)` for all `k ≥ N0`!
  let pLo (k : Nat) := d2ChildPos w m k (selOffsetOf w X m k + offA.val)
  let pHi (k : Nat) := d2ChildPos w m k (selOffsetOf w X m k + offB.val)
  have hPair : ∀ k, N0 ≤ k → m k < pLo k ∧ pLo k < pHi k ∧ pHi k < m (k + 1) ∧
      ∀ t, m k ≤ t → t < m (k + 1) → (M4 t = true ↔ t = pLo k ∨ t = pHi k) := by
    intro k hk
    have hf := hFit k hk
    have hspA := rtree4_d2Child_spec hOne.1 hm k (selOffsetOf w X m k + offA.val) (by have := offA.isLt; omega)
    have hspB := rtree4_d2Child_spec hOne.1 hm k (selOffsetOf w X m k + offB.val) (by have := offB.isLt; omega)
    have hltAB : pLo k < pHi k := by
      have hf' := hf; dsimp only [d1Deg, countTrue] at hf'
      exact nthTrueLen_strictMono _ _ _ (by omega) (by have := offB.isLt; omega)
    have hspB1 := hspB.2.1; have hspB2 := hspB.2.2.1
    refine ⟨hspA.1, hltAB, by dsimp only [pHi]; omega, fun t ht1 ht2 => ⟨fun hM => ?_, fun hEq => ?_⟩⟩
    · rcases (Bool.or_eq_true _ _).mp hM with h1 | h2
      · rcases (isOffsetD2_iff hOne hm offA t).mp h1 with ⟨k', hlt', rfl⟩
        have hsp' := rtree4_d2Child_spec hOne.1 hm k' (selOffsetOf w X m k' + offA.val) (by have := offA.isLt; omega)
        have hkEq : k' = k := by
          rcases Nat.lt_trichotomy k' k with h1' | heq' | h2'
          · have := selStarts_mono hm (k' + 1) k (by omega); omega
          · exact heq'
          · have := selStarts_mono hm (k + 1) k' (by omega); omega
        subst hkEq; exact Or.inl rfl
      · rcases (isOffsetD2_iff hOne hm offB t).mp h2 with ⟨k', hlt', rfl⟩
        have hsp' := rtree4_d2Child_spec hOne.1 hm k' (selOffsetOf w X m k' + offB.val) (by have := offB.isLt; omega)
        have hkEq : k' = k := by
          rcases Nat.lt_trichotomy k' k with h1' | heq' | h2'
          · have := selStarts_mono hm (k' + 1) k (by omega); omega
          · exact heq'
          · have := selStarts_mono hm (k + 1) k' (by omega); omega
        subst hkEq; exact Or.inr rfl
    · rcases hEq with rfl | rfl
      · have hA1 : isOffsetD2 w X offA (pLo k) = true := (isOffsetD2_iff hOne hm offA _).mpr ⟨k, hf, rfl⟩
        simp [M4, hA1]
      · have hB1 : isOffsetD2 w X offB (pHi k) = true := (isOffsetD2_iff hOne hm offB _).mpr ⟨k, hf, rfl⟩
        simp [M4, hB1]
  rcases selStarts_cofin_pair_align hOne.1 hm hm4 N0 pLo pHi hPair with ⟨R0, hAlign⟩
  rw [almostConst_shift_iff _ R0]
  let a (j : Nat) := d2Deg w m (N0 + j) (selOffsetOf w X m (N0 + j) + offA.val)
  let bSeq (j : Nat) := d2Deg w m (N0 + j) (selOffsetOf w X m (N0 + j) + offB.val)
  have hfnEq : (fun t => countTrue (fun s => isD3 (w s) && inMarkedD2 M4 w s) (m4 (R0 + t)) (m4 (R0 + t + 1))) =
      interleave a bSeq := by
    funext t
    dsimp only [interleave]
    by_cases heven : t % 2 = 0
    · simp only [heven, ↓reduceIte]
      have ht : t = 2 * (t / 2) := by omega
      rw [ht, show (2 * (t / 2)) / 2 = t / 2 by omega]
      exact hbr.1 (R0 + 2 * (t / 2)) (N0 + t / 2) (selOffsetOf w X m (N0 + t / 2) + offA.val)
        (by have := hFit (N0 + t / 2) (by omega); have := offA.isLt; omega) (hAlign (t / 2)).1
    · simp only [heven, ↓reduceIte]
      have ht : t = 2 * (t / 2) + 1 := by omega
      rw [ht, show (2 * (t / 2) + 1) / 2 = t / 2 by omega, ← Nat.add_assoc]
      exact hbr.1 (R0 + 2 * (t / 2) + 1) (N0 + t / 2) (selOffsetOf w X m (N0 + t / 2) + offB.val)
        (by have := hFit (N0 + t / 2) (by omega); have := offB.isLt; omega) (hAlign (t / 2)).2
  rw [hfnEq]
  have hAShift : AlmostConstVal a ca := by
    rcases hA with ⟨Na, hNa⟩
    refine ⟨Na, fun j hj => ?_⟩
    have h1 := hNa (N0 + j) (by omega)
    dsimp only [a, offA]; cases b <;> exact h1
  have hBShift : AlmostConstVal bSeq cb := by
    rcases hB with ⟨Nb, hNb⟩
    refine ⟨Nb, fun j hj => ?_⟩
    have h1 := hNb (N0 + j) (by omega)
    dsimp only [bSeq, offB]; cases b <;> exact h1
  exact same_iff_almostConst_interleave hAShift hBShift

/-- **View `5a_b` Bridge (`X_b ∪ Y_b^{-1}`, Increment check)**:
    Under cofinal `off + 3 < d1Deg`, cofinal `2 ≤ d2Deg` at `Y_b`, and `ca ≥ 1`:
    `AlmostConst_{5a_b}(w, X) ↔ cb = ca + 1`! -/
theorem view5a_almostConst_iff {M : MinskyMachine} {w X : OmegaWord M} {m : Nat → Nat}
    (b : Bool) (hOne : ROneD2 w X) (hLim : D3LeafCountsTendToInf w)
    (hm : SelStarts (fun t => isD1 (w t)) m)
    {N0 ca cb : Nat}
    (hFit : ∀ k, N0 ≤ k → selOffsetOf w X m k + 3 < d1Deg w m k)
    (hGe2 : ∀ k, N0 ≤ k → 2 ≤ d2Deg w m k (selOffsetOf w X m k + (if b then 3 else 2)))
    (hA : AlmostConstVal (fun k => d2Deg w m k (selOffsetOf w X m k + (if b then 1 else 0))) ca)
    (hB : AlmostConstVal (fun k => d2Deg w m k (selOffsetOf w X m k + (if b then 3 else 2))) cb)
    (hca : 1 ≤ ca) :
    (fAlmostConst (.v5a b)).eval (minskyStruct M) (pairEnv w X) ↔ cb = ca + 1 := by
  rw [fAlmostConst_eval_iff]
  simp only [viewEnvMarkers, pairEnv_0, pairEnv_1, viewMarkers]
  let offA : Fin 4 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let offB : Fin 4 := if b then ⟨3, by decide⟩ else ⟨2, by decide⟩
  have hABlt : offA.val < offB.val := by cases b <;> decide
  let isA := isOffsetD2 w X offA
  let isB := isOffsetD2 w X offB
  have hSubA : ∀ t, isA t = true → isD2 (w t) = true := fun t h => by
    rcases (isOffsetD2_iff hOne hm offA t).mp h with ⟨k, hlt, rfl⟩
    exact (rtree4_d2Child_spec hOne.1 hm k _ (by have := offA.isLt; omega)).2.2.2.1
  have hSubB : ∀ t, isB t = true → isD2 (w t) = true := fun t h => by
    rcases (isOffsetD2_iff hOne hm offB t).mp h with ⟨k, hlt, rfl⟩
    exact (rtree4_d2Child_spec hOne.1 hm k _ (by have := offB.isLt; omega)).2.2.2.1
  have hDisj : ∀ t, isA t = true → isB t = false := fun t h1 => by
    cases h2 : isB t; rfl
    rcases (isOffsetD2_iff hOne hm offA t).mp h1 with ⟨k1, hlt1, rfl⟩
    rcases (isOffsetD2_iff hOne hm offB _).mp h2 with ⟨k2, hlt2, heq⟩
    rcases rtree4_d2ChildPos_inj hOne.1 hm (by have := offA.isLt; omega) (by have := offB.isLt; omega) heq with ⟨rfl, hjeq⟩
    omega
  let vm := decViewMarkers w isA isB
  have hInfM : ∀ N, ∃ t, N ≤ t ∧ vm.1 t = true := fun N => by
    let k := max N N0
    have hge : k ≤ m k := by
      have : ∀ n, n ≤ m n := fun n => by induction n with | zero => omega | succ n ih => have := hm.1 n; omega
      exact this k
    have hsp := rtree4_d2Child_spec hOne.1 hm k (selOffsetOf w X m k + offA.val)
      (by have := hFit k (Nat.le_max_right _ _); have := offA.isLt; omega)
    refine ⟨d2ChildPos w m k (selOffsetOf w X m k + offA.val), by omega, ?_⟩
    have h1 := (isOffsetD2_iff hOne hm offA _).mpr ⟨k, hFit k (Nat.le_max_right _ _), rfl⟩
    simp [vm, decViewMarkers, isA, h1]
  rcases exists_selStarts vm.1 hInfM with ⟨mv, hmv⟩
  have hbr := decView_almostConst_iff hOne.1 hLim hm isA isB hSubA hSubB hDisj mv hmv
  rw [hbr.2]
  let pLo (k : Nat) := d2ChildPos w m k (selOffsetOf w X m k + offA.val)
  let pHi (k : Nat) := d2ChildPos w m k (selOffsetOf w X m k + offB.val)
  have hPair : ∀ k, N0 ≤ k → m k < pLo k ∧ pLo k < pHi k ∧ pHi k < m (k + 1) ∧
      ∀ t, m k ≤ t → t < m (k + 1) → (vm.1 t = true ↔ t = pLo k ∨ t = pHi k) := by
    intro k hk
    have hf := hFit k hk
    have hspA := rtree4_d2Child_spec hOne.1 hm k (selOffsetOf w X m k + offA.val) (by have := offA.isLt; omega)
    have hspB := rtree4_d2Child_spec hOne.1 hm k (selOffsetOf w X m k + offB.val) (by have := offB.isLt; omega)
    have hltAB : pLo k < pHi k := by
      have hf' := hf; dsimp only [d1Deg, countTrue] at hf'
      exact nthTrueLen_strictMono _ _ _ (by omega) (by have := offB.isLt; omega)
    have hg2k : 2 ≤ d2Deg w m k (selOffsetOf w X m k + offB.val) := by
      have h1 := hGe2 k hk; dsimp only [offB]; cases b <;> exact h1
    have hspB1 := hspB.2.1; have hspB2 := hspB.2.2.1
    refine ⟨hspA.1, hltAB, by dsimp only [pHi]; omega, fun t ht1 ht2 => ⟨fun hM => ?_, fun hEq => ?_⟩⟩
    · rcases (Bool.or_eq_true _ _).mp hM with h1 | h2
      · rcases (isOffsetD2_iff hOne hm offA t).mp h1 with ⟨k', hlt', rfl⟩
        have hsp' := rtree4_d2Child_spec hOne.1 hm k' (selOffsetOf w X m k' + offA.val) (by have := offA.isLt; omega)
        have hkEq : k' = k := by
          rcases Nat.lt_trichotomy k' k with h1' | heq' | h2'
          · have := selStarts_mono hm (k' + 1) k (by omega); omega
          · exact heq'
          · have := selStarts_mono hm (k + 1) k' (by omega); omega
        subst hkEq; exact Or.inl rfl
      · rcases (isOffsetD2_iff hOne hm offB t).mp ((Bool.and_eq_true _ _).mp h2).1 with ⟨k', hlt', rfl⟩
        have hsp' := rtree4_d2Child_spec hOne.1 hm k' (selOffsetOf w X m k' + offB.val) (by have := offB.isLt; omega)
        have hkEq : k' = k := by
          rcases Nat.lt_trichotomy k' k with h1' | heq' | h2'
          · have := selStarts_mono hm (k' + 1) k (by omega); omega
          · exact heq'
          · have := selStarts_mono hm (k + 1) k' (by omega); omega
        subst hkEq; exact Or.inr rfl
    · rcases hEq with rfl | rfl
      · have hA1 : isA (pLo k) = true := (isOffsetD2_iff hOne hm offA _).mpr ⟨k, hf, rfl⟩
        simp [vm, decViewMarkers, hA1]
      · have hB1 : isB (pHi k) = true := (isOffsetD2_iff hOne hm offB _).mpr ⟨k, hf, rfl⟩
        have hG1 : d2HasGe2D3 w (pHi k) = true := by
          dsimp only [d2HasGe2D3]; exact decide_eq_true ⟨hOne.1, m, hm, k, _, by have := offB.isLt; omega, rfl, hg2k⟩
        simp [vm, decViewMarkers, hB1, hG1]
  rcases selStarts_cofin_pair_align hOne.1 hm hmv N0 pLo pHi hPair with ⟨R0, hAlign⟩
  rw [almostConst_shift_iff _ R0]
  let a (j : Nat) := d2Deg w m (N0 + j) (selOffsetOf w X m (N0 + j) + offA.val)
  let bSeq (j : Nat) := d2Deg w m (N0 + j) (selOffsetOf w X m (N0 + j) + offB.val)
  have hfnEq : (fun t => countTrue vm.2.1 (mv (R0 + t)) (mv (R0 + t + 1))) =
      interleave a (fun j => bSeq j - 1) := by
    funext t
    dsimp only [interleave]
    by_cases heven : t % 2 = 0
    · simp only [heven, ↓reduceIte]
      have ht : t = 2 * (t / 2) := by omega
      rw [ht, show (2 * (t / 2)) / 2 = t / 2 by omega]
      have hal := (hAlign (t / 2)).1
      have hA1 : isA (mv (R0 + 2 * (t / 2))) = true := by
        rw [hal]; exact (isOffsetD2_iff hOne hm offA _).mpr ⟨N0 + t / 2, hFit _ (by omega), rfl⟩
      exact (hbr.1 _ (N0 + t / 2) _ (by have := hFit (N0 + t / 2) (by omega); have := offA.isLt; omega) hal).1 hA1
    · simp only [heven, ↓reduceIte]
      have ht : t = 2 * (t / 2) + 1 := by omega
      rw [ht, show (2 * (t / 2) + 1) / 2 = t / 2 by omega, ← Nat.add_assoc]
      have hal := (hAlign (t / 2)).2
      have hB1 : isB (mv (R0 + 2 * (t / 2) + 1)) = true := by
        rw [hal]; exact (isOffsetD2_iff hOne hm offB _).mpr ⟨N0 + t / 2, hFit _ (by omega), rfl⟩
      exact ((hbr.1 _ (N0 + t / 2) _ (by have := hFit (N0 + t / 2) (by omega); have := offB.isLt; omega) hal).2 hB1).2
  rw [hfnEq]
  have hAShift : AlmostConstVal a ca := by
    rcases hA with ⟨Na, hNa⟩
    refine ⟨Na, fun j hj => ?_⟩
    have h1 := hNa (N0 + j) (by omega); dsimp only [a, offA]; cases b <;> exact h1
  have hBShift : AlmostConstVal bSeq cb := by
    rcases hB with ⟨Nb, hNb⟩
    refine ⟨Nb, fun j hj => ?_⟩
    have h1 := hNb (N0 + j) (by omega); dsimp only [bSeq, offB]; cases b <;> exact h1
  have hGe2Shift : ∃ N, ∀ j ≥ N, 2 ≤ bSeq j := ⟨0, fun j _ => by
    have h1 := hGe2 (N0 + j) (by omega); dsimp only [bSeq, offB]; cases b <;> exact h1⟩
  have hinc := inc_iff_cofinGe2_almostConst hAShift hBShift hca
  exact ⟨fun h => hinc.mp ⟨hGe2Shift, h⟩, fun h => (hinc.mpr h).2⟩

/-- **View `5b_b` Bridge (`Y_b ∪ X_b^{-1}`, Decrement check)**:
    Under cofinal `off + 3 < d1Deg`, cofinal `2 ≤ d2Deg` at `X_b`, and `cb ≥ 1`:
    `AlmostConst_{5b_b}(w, X) ↔ ca = cb + 1`! -/
theorem view5b_almostConst_iff {M : MinskyMachine} {w X : OmegaWord M} {m : Nat → Nat}
    (b : Bool) (hOne : ROneD2 w X) (hLim : D3LeafCountsTendToInf w)
    (hm : SelStarts (fun t => isD1 (w t)) m)
    {N0 ca cb : Nat}
    (hFit : ∀ k, N0 ≤ k → selOffsetOf w X m k + 3 < d1Deg w m k)
    (hGe2 : ∀ k, N0 ≤ k → 2 ≤ d2Deg w m k (selOffsetOf w X m k + (if b then 1 else 0)))
    (hA : AlmostConstVal (fun k => d2Deg w m k (selOffsetOf w X m k + (if b then 1 else 0))) ca)
    (hB : AlmostConstVal (fun k => d2Deg w m k (selOffsetOf w X m k + (if b then 3 else 2))) cb)
    (hcb : 1 ≤ cb) :
    (fAlmostConst (.v5b b)).eval (minskyStruct M) (pairEnv w X) ↔ ca = cb + 1 := by
  rw [fAlmostConst_eval_iff]
  simp only [viewEnvMarkers, pairEnv_0, pairEnv_1, viewMarkers]
  let offA : Fin 4 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let offB : Fin 4 := if b then ⟨3, by decide⟩ else ⟨2, by decide⟩
  have hABlt : offA.val < offB.val := by cases b <;> decide
  let isA := isOffsetD2 w X offB
  let isB := isOffsetD2 w X offA
  have hSubA : ∀ t, isA t = true → isD2 (w t) = true := fun t h => by
    rcases (isOffsetD2_iff hOne hm offB t).mp h with ⟨k, hlt, rfl⟩
    exact (rtree4_d2Child_spec hOne.1 hm k _ (by have := offB.isLt; omega)).2.2.2.1
  have hSubB : ∀ t, isB t = true → isD2 (w t) = true := fun t h => by
    rcases (isOffsetD2_iff hOne hm offA t).mp h with ⟨k, hlt, rfl⟩
    exact (rtree4_d2Child_spec hOne.1 hm k _ (by have := offA.isLt; omega)).2.2.2.1
  have hDisj : ∀ t, isA t = true → isB t = false := fun t h1 => by
    cases h2 : isB t; rfl
    rcases (isOffsetD2_iff hOne hm offB t).mp h1 with ⟨k1, hlt1, rfl⟩
    rcases (isOffsetD2_iff hOne hm offA _).mp h2 with ⟨k2, hlt2, heq⟩
    rcases rtree4_d2ChildPos_inj hOne.1 hm (by have := offB.isLt; omega) (by have := offA.isLt; omega) heq with ⟨rfl, hjeq⟩
    omega
  let vm := decViewMarkers w isA isB
  have hInfM : ∀ N, ∃ t, N ≤ t ∧ vm.1 t = true := fun N => by
    let k := max N N0
    have hge : k ≤ m k := by
      have : ∀ n, n ≤ m n := fun n => by induction n with | zero => omega | succ n ih => have := hm.1 n; omega
      exact this k
    have hsp := rtree4_d2Child_spec hOne.1 hm k (selOffsetOf w X m k + offB.val)
      (by have := hFit k (Nat.le_max_right _ _); have := offB.isLt; omega)
    refine ⟨d2ChildPos w m k (selOffsetOf w X m k + offB.val), by omega, ?_⟩
    have h1 := (isOffsetD2_iff hOne hm offB _).mpr ⟨k, hFit k (Nat.le_max_right _ _), rfl⟩
    simp [vm, decViewMarkers, isA, h1]
  rcases exists_selStarts vm.1 hInfM with ⟨mv, hmv⟩
  have hbr := decView_almostConst_iff hOne.1 hLim hm isA isB hSubA hSubB hDisj mv hmv
  rw [hbr.2]
  let pLo (k : Nat) := d2ChildPos w m k (selOffsetOf w X m k + offA.val)
  let pHi (k : Nat) := d2ChildPos w m k (selOffsetOf w X m k + offB.val)
  have hPair : ∀ k, N0 ≤ k → m k < pLo k ∧ pLo k < pHi k ∧ pHi k < m (k + 1) ∧
      ∀ t, m k ≤ t → t < m (k + 1) → (vm.1 t = true ↔ t = pLo k ∨ t = pHi k) := by
    intro k hk
    have hf := hFit k hk
    have hspA := rtree4_d2Child_spec hOne.1 hm k (selOffsetOf w X m k + offA.val) (by have := offA.isLt; omega)
    have hspB := rtree4_d2Child_spec hOne.1 hm k (selOffsetOf w X m k + offB.val) (by have := offB.isLt; omega)
    have hltAB : pLo k < pHi k := by
      have hf' := hf; dsimp only [d1Deg, countTrue] at hf'
      exact nthTrueLen_strictMono _ _ _ (by omega) (by have := offB.isLt; omega)
    have hg2k : 2 ≤ d2Deg w m k (selOffsetOf w X m k + offA.val) := by
      have h1 := hGe2 k hk; dsimp only [offA]; cases b <;> exact h1
    have hspB1 := hspB.2.1; have hspB2 := hspB.2.2.1
    refine ⟨hspA.1, hltAB, by dsimp only [pHi]; omega, fun t ht1 ht2 => ⟨fun hM => ?_, fun hEq => ?_⟩⟩
    · rcases (Bool.or_eq_true _ _).mp hM with h1 | h2
      · rcases (isOffsetD2_iff hOne hm offB t).mp h1 with ⟨k', hlt', rfl⟩
        have hsp' := rtree4_d2Child_spec hOne.1 hm k' (selOffsetOf w X m k' + offB.val) (by have := offB.isLt; omega)
        have hkEq : k' = k := by
          rcases Nat.lt_trichotomy k' k with h1' | heq' | h2'
          · have := selStarts_mono hm (k' + 1) k (by omega); omega
          · exact heq'
          · have := selStarts_mono hm (k + 1) k' (by omega); omega
        subst hkEq; exact Or.inr rfl
      · rcases (isOffsetD2_iff hOne hm offA t).mp ((Bool.and_eq_true _ _).mp h2).1 with ⟨k', hlt', rfl⟩
        have hsp' := rtree4_d2Child_spec hOne.1 hm k' (selOffsetOf w X m k' + offA.val) (by have := offA.isLt; omega)
        have hkEq : k' = k := by
          rcases Nat.lt_trichotomy k' k with h1' | heq' | h2'
          · have := selStarts_mono hm (k' + 1) k (by omega); omega
          · exact heq'
          · have := selStarts_mono hm (k + 1) k' (by omega); omega
        subst hkEq; exact Or.inl rfl
    · rcases hEq with rfl | rfl
      · have hB1 : isB (pLo k) = true := (isOffsetD2_iff hOne hm offA _).mpr ⟨k, hf, rfl⟩
        have hG1 : d2HasGe2D3 w (pLo k) = true := by
          dsimp only [d2HasGe2D3]; exact decide_eq_true ⟨hOne.1, m, hm, k, _, by have := offA.isLt; omega, rfl, hg2k⟩
        simp [vm, decViewMarkers, hB1, hG1]
      · have hA1 : isA (pHi k) = true := (isOffsetD2_iff hOne hm offB _).mpr ⟨k, hf, rfl⟩
        simp [vm, decViewMarkers, hA1]
  rcases selStarts_cofin_pair_align hOne.1 hm hmv N0 pLo pHi hPair with ⟨R0, hAlign⟩
  rw [almostConst_shift_iff _ R0]
  let a (j : Nat) := d2Deg w m (N0 + j) (selOffsetOf w X m (N0 + j) + offA.val)
  let bSeq (j : Nat) := d2Deg w m (N0 + j) (selOffsetOf w X m (N0 + j) + offB.val)
  have hfnEq : (fun t => countTrue vm.2.1 (mv (R0 + t)) (mv (R0 + t + 1))) =
      interleave (fun j => a j - 1) bSeq := by
    funext t
    dsimp only [interleave]
    by_cases heven : t % 2 = 0
    · simp only [heven, ↓reduceIte]
      have ht : t = 2 * (t / 2) := by omega
      rw [ht, show (2 * (t / 2)) / 2 = t / 2 by omega]
      have hal := (hAlign (t / 2)).1
      have hB1 : isB (mv (R0 + 2 * (t / 2))) = true := by
        rw [hal]; exact (isOffsetD2_iff hOne hm offA _).mpr ⟨N0 + t / 2, hFit _ (by omega), rfl⟩
      exact ((hbr.1 _ (N0 + t / 2) _ (by have := hFit (N0 + t / 2) (by omega); have := offA.isLt; omega) hal).2 hB1).2
    · simp only [heven, ↓reduceIte]
      have ht : t = 2 * (t / 2) + 1 := by omega
      rw [ht, show (2 * (t / 2) + 1) / 2 = t / 2 by omega, ← Nat.add_assoc]
      have hal := (hAlign (t / 2)).2
      have hA1 : isA (mv (R0 + 2 * (t / 2) + 1)) = true := by
        rw [hal]; exact (isOffsetD2_iff hOne hm offB _).mpr ⟨N0 + t / 2, hFit _ (by omega), rfl⟩
      exact (hbr.1 _ (N0 + t / 2) _ (by have := hFit (N0 + t / 2) (by omega); have := offB.isLt; omega) hal).1 hA1
  rw [hfnEq]
  have hAShift : AlmostConstVal a ca := by
    rcases hA with ⟨Na, hNa⟩
    refine ⟨Na, fun j hj => ?_⟩
    have h1 := hNa (N0 + j) (by omega); dsimp only [a, offA]; cases b <;> exact h1
  have hBShift : AlmostConstVal bSeq cb := by
    rcases hB with ⟨Nb, hNb⟩
    refine ⟨Nb, fun j hj => ?_⟩
    have h1 := hNb (N0 + j) (by omega); dsimp only [bSeq, offB]; cases b <;> exact h1
  have hASub : AlmostConstVal (fun j => a j - 1) (ca - 1) := by
    rcases hAShift with ⟨Na, hNa⟩; exact ⟨Na, fun j hj => by dsimp only; rw [hNa j hj]⟩
  rw [same_iff_almostConst_interleave hASub hBShift]
  have hcaGe2 : 2 ≤ ca := by
    rcases hAShift with ⟨Na, hNa⟩
    have h1 := hNa Na (Nat.le_refl Na)
    have h2 : 2 ≤ a Na := by have h3 := hGe2 (N0 + Na) (by omega); dsimp only [a, offA]; cases b <;> exact h3
    omega
  omega

/-! ### 6.3 End-to-End Proposition 28 / Theorem 8(2) Completeness, Soundness, & Pure-Ramsey Transfer -/

/-- Exact evaluation of `rel2 R h` on `pairEnv w X` (simplifying every binary atom in `fIsSel`/`fCheckStep`). -/
theorem rel2_rOneD2 (M : MinskyMachine) (w X : OmegaWord M) :
    (rel2 .rOneD2 rfl).eval (minskyStruct M) (pairEnv w X) ↔ ROneD2 w X := Iff.rfl
theorem rel2_rOdd (M : MinskyMachine) (w X : OmegaWord M) :
    (rel2 .rOdd rfl).eval (minskyStruct M) (pairEnv w X) ↔ ROddRel w X := Iff.rfl
theorem rel2_rFirst (M : MinskyMachine) (w X : OmegaWord M) :
    (rel2 .rFirst rfl).eval (minskyStruct M) (pairEnv w X) ↔ RFirstRel w X := Iff.rfl
theorem rel2_rLast (M : MinskyMachine) (w X : OmegaWord M) :
    (rel2 .rLast rfl).eval (minskyStruct M) (pairEnv w X) ↔ RLastRel w X := Iff.rfl
theorem rel2_rEvConstLbl (M : MinskyMachine) (w X : OmegaWord M) :
    (rel2 .rEvConstLbl rfl).eval (minskyStruct M) (pairEnv w X) ↔ REvConstLblRel w X := Iff.rfl
theorem rel2_rInitLbl (M : MinskyMachine) (w X : OmegaWord M) :
    (rel2 .rInitLbl rfl).eval (minskyStruct M) (pairEnv w X) ↔ RInitLblRel w X := Iff.rfl
theorem rel2_rAccLbl (M : MinskyMachine) (w X : OmegaWord M) :
    (rel2 .rAccLbl rfl).eval (minskyStruct M) (pairEnv w X) ↔ RAccLblRel w X := Iff.rfl
theorem rel2_rChain (M : MinskyMachine) (w X : OmegaWord M) :
    (rel2 .rChain rfl).eval (minskyStruct M) (pairEnv w X) ↔ RChainRel w X := Iff.rfl
theorem rel2_rDegEq1 (M : MinskyMachine) (i : Fin 4) (w X : OmegaWord M) :
    (rel2 (.rDegEq1 i) rfl).eval (minskyStruct M) (pairEnv w X) ↔ RDegEq1Rel i w X := Iff.rfl
theorem rel2_rDegGe2 (M : MinskyMachine) (i : Fin 4) (w X : OmegaWord M) :
    (rel2 (.rDegGe2 i) rfl).eval (minskyStruct M) (pairEnv w X) ↔ RDegGe2Rel i w X := Iff.rfl
theorem rel2_rOp (M : MinskyMachine) (op : MinskyOp) (w X : OmegaWord M) :
    (rel2 (.rOp op) rfl).eval (minskyStruct M) (pairEnv w X) ↔ ROpRel op w X := Iff.rfl

/-- Prefix sums of block lengths for concatenating an infinite sequence of non-empty finite blocks. -/
def blockStart {α : Type u} (B : Nat → List α) : Nat → Nat
  | 0 => 0
  | k + 1 => blockStart B k + (B k).length

theorem blockStart_strictMono {α : Type u} (B : Nat → List α) (hPos : ∀ k, 0 < (B k).length) :
    ∀ k, blockStart B k < blockStart B (k + 1) := fun k => by
  dsimp only [blockStart]; have := hPos k; omega

theorem blockStart_mono {α : Type u} (B : Nat → List α) (hPos : ∀ k, 0 < (B k).length)
    {a b : Nat} (hab : a ≤ b) : blockStart B a ≤ blockStart B b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    have h1 := blockStart_strictMono B hPos m
    rw [Nat.succ_eq_add_one]; omega

theorem blockStart_ge_id {α : Type u} (B : Nat → List α) (hPos : ∀ k, 0 < (B k).length) :
    ∀ k, k ≤ blockStart B k
  | 0 => Nat.zero_le _
  | k + 1 => by
    have h1 := blockStart_ge_id B hPos k
    have h2 : blockStart B k < blockStart B (k + 1) := blockStart_strictMono B hPos k
    omega

theorem exists_block_of_pos {α : Type u} (B : Nat → List α) (hPos : ∀ k, 0 < (B k).length) (t : Nat) :
    ∃ k, blockStart B k ≤ t ∧ t < blockStart B (k + 1) := by
  have haux : ∀ n, t < blockStart B n → ∃ k, blockStart B k ≤ t ∧ t < blockStart B (k + 1) := by
    intro n; induction n with
    | zero => intro h; dsimp only [blockStart] at h; omega
    | succ n ih =>
      intro hlt
      by_cases hlt' : t < blockStart B n
      · exact ih hlt'
      · exact ⟨n, by omega, hlt⟩
  exact haux (t + 1) (by have := blockStart_ge_id B hPos (t + 1); omega)

/-- Concatenate an infinite sequence of non-empty blocks `B 0 ++ B 1 ++ ...` into `Nat → α`. -/
def concatBlocks {α : Type u} (B : Nat → List α) (hPos : ∀ k, 0 < (B k).length) (t : Nat) : α :=
  let h := exists_block_of_pos B hPos t
  let k := h.choose
  (B k)[t - blockStart B k]'(by
    have h1 : blockStart B k ≤ t := h.choose_spec.1
    have h2 : t < blockStart B k + (B k).length := h.choose_spec.2
    generalize blockStart B k = s at h1 h2 ⊢
    generalize (B k).length = len at h2 ⊢
    omega)

theorem concatBlocks_at {α : Type u} (B : Nat → List α) (hPos : ∀ k, 0 < (B k).length)
    (k off : Nat) (hoff : off < (B k).length) :
    concatBlocks B hPos (blockStart B k + off) = (B k)[off]'hoff := by
  dsimp only [concatBlocks]
  let h := exists_block_of_pos B hPos (blockStart B k + off)
  let k' := Classical.choose h
  have hsp := Classical.choose_spec h
  have hkEq : k' = k := by
    have h1 : blockStart B k' ≤ blockStart B k + off := hsp.1
    have h2 : blockStart B k + off < blockStart B (k' + 1) := hsp.2
    rcases Nat.lt_trichotomy k' k with hlt | heq | hgt
    · have h3 : blockStart B (k' + 1) ≤ blockStart B k := blockStart_mono B hPos (show k' + 1 ≤ k by omega)
      omega
    · exact heq
    · have h3 : blockStart B (k + 1) ≤ blockStart B k' := blockStart_mono B hPos (show k + 1 ≤ k' by omega)
      have h4 : blockStart B (k + 1) = blockStart B k + (B k).length := rfl
      omega
  have hstep : ∀ (k0 : Nat) (hk0 : k0 = k) (hb : blockStart B k + off - blockStart B k0 < (B k0).length),
      (B k0)[blockStart B k + off - blockStart B k0]'hb = (B k)[off]'hoff := by
    intro k0 hk0 hb; subst hk0
    congr 1; omega
  exact hstep k' hkEq _

/-- Helper: flattening a list of lists with known cumulative offsets. -/
def listFlatStart {α : Type u} (xs : List (List α)) : Nat → Nat
  | 0 => 0
  | j + 1 => listFlatStart xs j + (if h : j < xs.length then (xs[j]'h).length else 0)

theorem listFlatStart_succ {α : Type u} (xs : List (List α)) (j : Nat) :
    listFlatStart xs (j + 1) = listFlatStart xs j + (if h : j < xs.length then (xs[j]'h).length else 0) := rfl

theorem listFlatStart_mono {α : Type u} (xs : List (List α)) {a b : Nat} (hab : a ≤ b) :
    listFlatStart xs a ≤ listFlatStart xs b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih => dsimp only [listFlatStart]; omega

theorem listFlatStart_cons_succ {α : Type u} (x : List α) (xs : List (List α)) (j : Nat) :
    listFlatStart (x :: xs) (j + 1) = x.length + listFlatStart xs j := by
  induction j with
  | zero => simp [listFlatStart]
  | succ j ih =>
    rw [listFlatStart_succ (x :: xs) (j + 1), listFlatStart_succ xs j, ih]
    by_cases hj : j < xs.length
    · have hj1 : j + 1 < (x :: xs).length := by simp; omega
      rw [dite_eq_left hj1, dite_eq_left hj, List.getElem_cons_succ, Nat.add_assoc]
    · have hj1 : ¬ (j + 1 < (x :: xs).length) := by simp; omega
      rw [dite_eq_right hj1, dite_eq_right hj, Nat.add_zero, Nat.add_zero]

theorem listFlatStart_end {α : Type u} : ∀ (xs : List (List α)), listFlatStart xs xs.length = xs.flatten.length
  | [] => rfl
  | x :: xs => by
    rw [List.length_cons, listFlatStart_cons_succ, listFlatStart_end xs, List.flatten_cons, List.length_append]

theorem listFlat_getElem {α : Type u} : ∀ (xs : List (List α)) (j off : Nat)
    (hj : j < xs.length) (hoff : off < (xs[j]'hj).length),
    have hlt : listFlatStart xs j + off < xs.flatten.length := by
      have h1 := listFlatStart_mono xs (show j + 1 ≤ xs.length by omega)
      rw [listFlatStart_end xs] at h1
      dsimp only [listFlatStart] at h1; rw [dite_eq_left hj] at h1; omega
    xs.flatten[listFlatStart xs j + off]'hlt = (xs[j]'hj)[off]'hoff
  | [], j, _, hj, _ => by simp at hj
  | x :: xs, 0, off, _, hoff => by
    intro hlt
    have hidx : listFlatStart (x :: xs) 0 + off = off := by simp [listFlatStart]
    simp only [List.flatten_cons, hidx]
    exact List.getElem_append_left (by simpa using hoff)
  | x :: xs, j + 1, off, hj, hoff => by
    intro hlt
    have hj' : j < xs.length := by simpa using hj
    have hoff' : off < (xs[j]'hj').length := by simpa using hoff
    have ih := listFlat_getElem xs j off hj' hoff'
    have hidx : listFlatStart (x :: xs) (j + 1) + off = x.length + (listFlatStart xs j + off) := by
      rw [listFlatStart_cons_succ]; omega
    simp only [List.flatten_cons]
    rw [List.getElem_append_right (by omega : x.length ≤ listFlatStart (x :: xs) (j + 1) + off)]
    have hsub : listFlatStart (x :: xs) (j + 1) + off - x.length = listFlatStart xs j + off := by omega
    simpa [hsub] using ih

/-- Build a `.d3` subtree with `k + 1` `.d4` leaves (length `k + 2`). -/
def mkD3Subtree {M : MinskyMachine} (k : Nat) : List (WordSym M) :=
  .d3 :: List.replicate (k + 1) .d4

theorem mkD3Subtree_length {M : MinskyMachine} (k : Nat) : (mkD3Subtree (M := M) k).length = k + 2 := by
  simp [mkD3Subtree]

theorem mkD3Subtree_getElem {M : MinskyMachine} (k i : Nat) (hi : i < (mkD3Subtree (M := M) k).length) :
    (mkD3Subtree (M := M) k)[i]'hi = if i = 0 then .d3 else .d4 := by
  cases i with
  | zero => rfl
  | succ i' =>
    simp only [mkD3Subtree, List.getElem_cons_succ, List.getElem_replicate, Nat.succ_ne_zero, ↓reduceIte]

/-- Build a `.d2` subtree with label `l`, `c` `.d3` children, each having `k + 1` `.d4` leaves. -/
def mkD2Subtree {M : MinskyMachine} (l : D2Label M) (c k : Nat) : List (WordSym M) :=
  .d2 l :: (List.replicate c (mkD3Subtree k)).flatten

theorem mkD2Subtree_rep_length {M : MinskyMachine} (k : Nat) :
    ∀ n, (List.replicate n (mkD3Subtree (M := M) k)).flatten.length = n * (k + 2)
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.length_append, mkD3Subtree_length,
        mkD2Subtree_rep_length k n, Nat.succ_mul, Nat.add_comm]

theorem mkD2Subtree_length {M : MinskyMachine} (l : D2Label M) (c k : Nat) :
    (mkD2Subtree l c k).length = 1 + c * (k + 2) := by
  dsimp only [mkD2Subtree]
  rw [List.length_cons, mkD2Subtree_rep_length]; omega

theorem mkD2Subtree_rep_getElem {M : MinskyMachine} (k : Nat) :
    ∀ n r (hr : r < (List.replicate n (mkD3Subtree (M := M) k)).flatten.length),
      (List.replicate n (mkD3Subtree (M := M) k)).flatten[r]'hr = if r % (k + 2) = 0 then .d3 else .d4
  | 0, r, hr => by simp at hr
  | n + 1, r, hr => by
    simp only [List.replicate_succ, List.flatten_cons]
    by_cases hlt : r < (mkD3Subtree (M := M) k).length
    · rw [List.getElem_append_left hlt, mkD3Subtree_getElem]
      rw [mkD3Subtree_length] at hlt
      rw [Nat.mod_eq_of_lt hlt]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      rw [mkD3Subtree_length] at hlt
      have hge : k + 2 ≤ r := Nat.le_of_not_lt hlt
      have hsub : (r - (k + 2)) % (k + 2) = r % (k + 2) := by
        have heq : r = (r - (k + 2)) + (k + 2) := by omega
        have hmod := Nat.add_mod_right (r - (k + 2)) (k + 2)
        rw [← heq] at hmod; exact hmod.symm
      have hlen : (mkD3Subtree (M := M) k).length = k + 2 := mkD3Subtree_length k
      simp only [hlen]
      rw [mkD2Subtree_rep_getElem k n (r - (k + 2)) _, hsub]

theorem mkD2Subtree_getElem {M : MinskyMachine} (l : D2Label M) (c k i : Nat)
    (hi : i < (mkD2Subtree l c k).length) :
    (mkD2Subtree l c k)[i]'hi =
      if i = 0 then .d2 l
      else if (i - 1) % (k + 2) = 0 then .d3
      else .d4 := by
  cases i with
  | zero => rfl
  | succ i' =>
    simp only [mkD2Subtree, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact mkD2Subtree_rep_getElem k c i' _

/-- Build the `k`-th depth-1 block from a list of `(label, d2Deg)` children. -/
def mkD1Block {M : MinskyMachine} (children : List (D2Label M × Nat)) (k : Nat) : List (WordSym M) :=
  .d1 :: (children.map fun p => mkD2Subtree p.1 p.2 k).flatten

theorem mkD1Block_pos {M : MinskyMachine} (children : List (D2Label M × Nat)) (k : Nat) :
    0 < (mkD1Block children k).length := by
  simp [mkD1Block]

/-- Exact offset of child `j` inside `mkD1Block children k`. -/
def mkD2Off {M : MinskyMachine} (children : List (D2Label M × Nat)) (k j : Nat) : Nat :=
  1 + listFlatStart (children.map fun p => mkD2Subtree p.1 p.2 k) j

theorem mkD1Block_length {M : MinskyMachine} (children : List (D2Label M × Nat)) (k : Nat) :
    (mkD1Block children k).length = mkD2Off children k children.length := by
  dsimp only [mkD1Block, mkD2Off]
  rw [List.length_cons, ← listFlatStart_end (children.map fun p => mkD2Subtree p.1 p.2 k), List.length_map]
  omega

theorem mkD2Off_succ {M : MinskyMachine} (children : List (D2Label M × Nat)) (k j : Nat)
    (hj : j < children.length) :
    mkD2Off children k (j + 1) = mkD2Off children k j + (1 + (children[j]'hj).2 * (k + 2)) := by
  dsimp only [mkD2Off, listFlatStart]
  have hj' : j < (children.map fun p => mkD2Subtree p.1 p.2 k).length := by simpa using hj
  rw [dite_eq_left hj', List.getElem_map, mkD2Subtree_length]; omega

theorem mkD2Off_mono {M : MinskyMachine} (children : List (D2Label M × Nat)) (k : Nat)
    {a b : Nat} (hab : a ≤ b) : mkD2Off children k a ≤ mkD2Off children k b := by
  dsimp only [mkD2Off]
  have := listFlatStart_mono (children.map fun p => mkD2Subtree p.1 p.2 k) hab
  omega

theorem mkD1Block_getElem_child {M : MinskyMachine} (children : List (D2Label M × Nat)) (k j off : Nat)
    (hj : j < children.length) (hoff : off < 1 + (children[j]'hj).2 * (k + 2)) :
    have hlt : mkD2Off children k j + off < (mkD1Block children k).length := by
      rw [mkD1Block_length]
      have h1 := mkD2Off_mono children k (show j + 1 ≤ children.length by omega)
      rw [mkD2Off_succ children k j hj] at h1; omega
    (mkD1Block children k)[mkD2Off children k j + off]'hlt =
      if off = 0 then .d2 (children[j]'hj).1
      else if (off - 1) % (k + 2) = 0 then .d3
      else .d4 := by
  intro hlt
  dsimp only [mkD1Block, mkD2Off]
  have h1 : 1 + listFlatStart (children.map fun p => mkD2Subtree p.1 p.2 k) j + off =
      (listFlatStart (children.map fun p => mkD2Subtree p.1 p.2 k) j + off) + 1 := by omega
  simp only [h1, List.getElem_cons_succ]
  have hj' : j < (children.map fun p => mkD2Subtree p.1 p.2 k).length := by simpa using hj
  have hoff' : off < ((children.map fun p => mkD2Subtree p.1 p.2 k)[j]'hj').length := by
    rw [List.getElem_map, mkD2Subtree_length]; exact hoff
  rw [listFlat_getElem (children.map fun p => mkD2Subtree p.1 p.2 k) j off hj' hoff']
  simp only [List.getElem_map]
  exact mkD2Subtree_getElem _ _ k off (by rw [mkD2Subtree_length]; exact hoff)

theorem mkD1Block_locate_child {M : MinskyMachine} (children : List (D2Label M × Nat)) (k i : Nat)
    (h1 : 0 < i) (h2 : i < (mkD1Block children k).length) :
    ∃ j, ∃ _hj : j < children.length,
      mkD2Off children k j ≤ i ∧ i < mkD2Off children k (j + 1) := by
  rw [mkD1Block_length] at h2
  have haux : ∀ n, n ≤ children.length → i < mkD2Off children k n →
      ∃ j, ∃ _hj : j < children.length, mkD2Off children k j ≤ i ∧ i < mkD2Off children k (j + 1) := by
    intro n; induction n with
    | zero => intro _ hlt; dsimp only [mkD2Off, listFlatStart] at hlt; omega
    | succ n ih =>
      intro hn hlt
      by_cases hlt' : i < mkD2Off children k n
      · exact ih (by omega) hlt'
      · exact ⟨n, by omega, by omega, hlt⟩
  exact haux children.length (Nat.le_refl _) h2

/-- Named canonical depth-4 word `mkRunWord children` and its block-start sequence `mkRunM children`. -/
abbrev mkRunWord {M : MinskyMachine} (children : List (D2Label M × Nat)) : OmegaWord M :=
  concatBlocks (mkD1Block children) (mkD1Block_pos children)

abbrev mkRunM {M : MinskyMachine} (children : List (D2Label M × Nat)) : Nat → Nat :=
  blockStart (mkD1Block children)

theorem mkRunWord_at {M : MinskyMachine} (children : List (D2Label M × Nat))
    (k off : Nat) (hoff : off < (mkD1Block children k).length) :
    mkRunWord children (mkRunM children k + off) = (mkD1Block children k)[off]'hoff :=
  concatBlocks_at (mkD1Block children) (mkD1Block_pos children) k off hoff

theorem mkRunWord_at_d1 {M : MinskyMachine} (children : List (D2Label M × Nat)) (k : Nat) :
    mkRunWord children (mkRunM children k) = .d1 := by
  have h := mkRunWord_at children k 0 (mkD1Block_pos children k)
  simpa [Nat.add_zero, mkD1Block] using h

theorem mkRunWord_at_child {M : MinskyMachine} (children : List (D2Label M × Nat))
    (k j off : Nat) (hj : j < children.length) (hoff : off < 1 + (children[j]'hj).2 * (k + 2)) :
    mkRunWord children (mkRunM children k + (mkD2Off children k j + off)) =
      if off = 0 then .d2 (children[j]'hj).1
      else if (off - 1) % (k + 2) = 0 then .d3
      else .d4 := by
  have hlt : mkD2Off children k j + off < (mkD1Block children k).length := by
    rw [mkD1Block_length]
    have h1 := mkD2Off_mono children k (show j + 1 ≤ children.length by omega)
    rw [mkD2Off_succ children k j hj] at h1; omega
  rw [mkRunWord_at children k _ hlt]
  exact mkD1Block_getElem_child children k j off hj hoff

theorem mkRunWord_selStarts {M : MinskyMachine} (children : List (D2Label M × Nat)) :
    SelStarts (fun t => isD1 (mkRunWord children t)) (mkRunM children) := by
  have hPos := mkD1Block_pos children
  refine ⟨blockStart_strictMono (mkD1Block children) hPos, fun t => ⟨fun hD1 => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · dsimp only at hD1
    rcases exists_block_of_pos (mkD1Block children) hPos t with ⟨k, hk1, hk2⟩
    have hk1' : mkRunM children k ≤ t := hk1
    have hk2' : t < mkRunM children k + (mkD1Block children k).length := hk2
    have hoff : t - mkRunM children k < (mkD1Block children k).length := by omega
    by_cases h0 : t - mkRunM children k = 0
    · exact ⟨k, by omega⟩
    · rcases mkD1Block_locate_child children k (t - mkRunM children k) (by omega) hoff with ⟨j, hj, hlo, hhi⟩
      let d := t - mkRunM children k - mkD2Off children k j
      have hdLt : d < 1 + (children[j]'hj).2 * (k + 2) := by
        have := mkD2Off_succ children k j hj; omega
      have htEq : t = mkRunM children k + (mkD2Off children k j + d) := by omega
      rw [htEq, mkRunWord_at_child children k j d hj hdLt] at hD1
      split at hD1
      · exact nomatch hD1
      · split at hD1 <;> exact nomatch hD1
  · dsimp only; subst hk; rw [mkRunWord_at_d1]; rfl

theorem mkRunWord_d2_spec {M : MinskyMachine} (children : List (D2Label M × Nat)) :
    (∀ k, d1Deg (mkRunWord children) (mkRunM children) k = children.length) ∧
    (∀ k j (hj : j < children.length),
      d2ChildPos (mkRunWord children) (mkRunM children) k j = mkRunM children k + mkD2Off children k j ∧
      d2ChildEnd (mkRunWord children) (mkRunM children) k j = mkRunM children k + mkD2Off children k (j + 1) ∧
      mkRunWord children (d2ChildPos (mkRunWord children) (mkRunM children) k j) = .d2 (children[j]'hj).1 ∧
      d2Deg (mkRunWord children) (mkRunM children) k j = (children[j]'hj).2) := by
  have hD2_prefix : ∀ k n, n ≤ children.length →
      countTrueLen (fun t => isD2 (mkRunWord children t)) (mkRunM children k) (mkD2Off children k n) = n ∧
      ∀ j, j < n → nthTrueLen (fun t => isD2 (mkRunWord children t)) (mkRunM children k) (mkD2Off children k n) j =
        mkRunM children k + mkD2Off children k j := by
    intro k n
    induction n with
    | zero =>
      intro _
      have h0 : mkD2Off children k 0 = 1 := rfl
      rw [h0]
      have hd1 : isD2 (mkRunWord children (mkRunM children k)) = false := by rw [mkRunWord_at_d1]; rfl
      exact ⟨by simp only [countTrueLen, Nat.add_zero, hd1, Bool.false_eq_true, ↓reduceIte], fun j hj => by omega⟩
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have hnLt : n < children.length := by omega
      have hsucc := mkD2Off_succ children k n hnLt
      have hAtN : isD2 (mkRunWord children (mkRunM children k + mkD2Off children k n)) = true := by
        have h := mkRunWord_at_child children k n 0 hnLt (by omega)
        simp only [Nat.add_zero, ↓reduceIte] at h
        rw [h]; rfl
      have hstep1 : countTrueLen (fun t => isD2 (mkRunWord children t)) (mkRunM children k) (mkD2Off children k n + 1) = n + 1 ∧
          ∀ j, j < n + 1 → nthTrueLen (fun t => isD2 (mkRunWord children t)) (mkRunM children k) (mkD2Off children k n + 1) j =
            mkRunM children k + mkD2Off children k j := by
        refine ⟨by simp only [countTrueLen, ih'.1, hAtN, ↓reduceIte], fun j hj => ?_⟩
        dsimp only [nthTrueLen]; rw [ih'.1]
        by_cases hlt : j < n
        · rw [ite_eq_left hlt]; exact ih'.2 j hlt
        · have heq : j = n := by omega
          subst heq; rw [ite_eq_right (Nat.lt_irrefl _)]
      have htail : ∀ c, c ≤ (children[n]'hnLt).2 * (k + 2) →
          countTrueLen (fun t => isD2 (mkRunWord children t)) (mkRunM children k) (mkD2Off children k n + 1 + c) = n + 1 ∧
          ∀ j, j < n + 1 → nthTrueLen (fun t => isD2 (mkRunWord children t)) (mkRunM children k) (mkD2Off children k n + 1 + c) j =
            mkRunM children k + mkD2Off children k j := by
        intro c; induction c with
        | zero => intro _; simpa using hstep1
        | succ c ihc =>
          intro hc
          have ihc' := ihc (by omega)
          have hf : isD2 (mkRunWord children (mkRunM children k + (mkD2Off children k n + 1 + c))) = false := by
            have h := mkRunWord_at_child children k n (1 + c) hnLt (by omega)
            have hposEq : mkRunM children k + (mkD2Off children k n + 1 + c) =
                mkRunM children k + (mkD2Off children k n + (1 + c)) := by omega
            rw [hposEq, h, ite_eq_right (show 1 + c ≠ 0 by omega)]
            split <;> rfl
          refine ⟨by rw [← Nat.add_assoc]; simp only [countTrueLen, ihc'.1, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero], fun j hj => ?_⟩
          rw [← Nat.add_assoc]; dsimp only [nthTrueLen]; rw [ihc'.1, ite_eq_left hj]; exact ihc'.2 j hj
      have hfin := htail ((children[n]'hnLt).2 * (k + 2)) (Nat.le_refl _)
      have hsum : mkD2Off children k n + 1 + (children[n]'hnLt).2 * (k + 2) = mkD2Off children k (n + 1) := by omega
      rwa [hsum] at hfin
  have hdiff : ∀ k, mkRunM children (k + 1) - mkRunM children k = mkD2Off children k children.length := fun k => by
    have h1 : mkRunM children (k + 1) = mkRunM children k + (mkD1Block children k).length := rfl
    rw [h1, Nat.add_sub_cancel_left]; exact mkD1Block_length children k
  have hd1Eq : ∀ k, d1Deg (mkRunWord children) (mkRunM children) k = children.length := fun k => by
    dsimp only [d1Deg, countTrue]; rw [hdiff k]; exact (hD2_prefix k children.length (Nat.le_refl _)).1
  have hd2Pos : ∀ k j (hj : j < children.length),
      d2ChildPos (mkRunWord children) (mkRunM children) k j = mkRunM children k + mkD2Off children k j := fun k j hj => by
    dsimp only [d2ChildPos, d2Pos]; rw [hdiff k]; exact (hD2_prefix k children.length (Nat.le_refl _)).2 j hj
  have hd2End : ∀ k j (hj : j < children.length),
      d2ChildEnd (mkRunWord children) (mkRunM children) k j = mkRunM children k + mkD2Off children k (j + 1) := fun k j hj => by
    dsimp only [d2ChildEnd, d2End]
    have hcnt : countTrue (fun t => isD2 (mkRunWord children t)) (mkRunM children k) (mkRunM children (k + 1)) = children.length :=
      hd1Eq k
    rw [hcnt]
    by_cases hj1 : j + 1 < children.length
    · rw [ite_eq_left hj1]; exact hd2Pos k (j + 1) hj1
    · rw [ite_eq_right hj1]
      have heq : j + 1 = children.length := by omega
      rw [heq, ← mkD1Block_length children k]; rfl
  have hd2Lbl : ∀ k j (hj : j < children.length),
      mkRunWord children (d2ChildPos (mkRunWord children) (mkRunM children) k j) = .d2 (children[j]'hj).1 := fun k j hj => by
    rw [hd2Pos k j hj]
    have h := mkRunWord_at_child children k j 0 hj (by omega)
    simpa [Nat.add_zero] using h
  have hd2Deg : ∀ k j (hj : j < children.length),
      d2Deg (mkRunWord children) (mkRunM children) k j = (children[j]'hj).2 := fun k j hj => by
    dsimp only [d2Deg, countTrue]
    rw [hd2Pos k j hj, hd2End k j hj]
    have hsucc := mkD2Off_succ children k j hj
    have hd : mkRunM children k + mkD2Off children k (j + 1) - (mkRunM children k + mkD2Off children k j) =
        1 + (children[j]'hj).2 * (k + 2) := by omega
    rw [hd, countTrueLen_add]
    have h0f : isD3 (mkRunWord children (mkRunM children k + mkD2Off children k j)) = false := by
      rw [← hd2Pos k j hj, hd2Lbl k j hj]; rfl
    have h0 : countTrueLen (fun t => isD3 (mkRunWord children t)) (mkRunM children k + mkD2Off children k j) 1 = 0 := by
      simp only [countTrueLen, Nat.add_zero, h0f, Bool.false_eq_true, ↓reduceIte]
    rw [h0, Nat.zero_add]
    have hblkCnt : ∀ c, c ≤ (children[j]'hj).2 →
        countTrueLen (fun t => isD3 (mkRunWord children t)) (mkRunM children k + mkD2Off children k j + 1) (c * (k + 2)) = c := by
      intro c; induction c with
      | zero => intro _; simp [countTrueLen]
      | succ c ihc =>
        intro hc
        rw [Nat.succ_mul, countTrueLen_add, ihc (by omega)]
        have hstep : countTrueLen (fun t => isD3 (mkRunWord children t))
            (mkRunM children k + mkD2Off children k j + 1 + c * (k + 2)) (k + 2) = 1 := by
          have hlen12 : countTrueLen (fun t => isD3 (mkRunWord children t))
              (mkRunM children k + mkD2Off children k j + 1 + c * (k + 2)) (k + 2) =
              countTrueLen (fun t => isD3 (mkRunWord children t))
              (mkRunM children k + mkD2Off children k j + 1 + c * (k + 2)) (1 + (k + 1)) := by
            congr 1; omega
          rw [hlen12, countTrueLen_add]
          have hfirst : isD3 (mkRunWord children (mkRunM children k + mkD2Off children k j + 1 + c * (k + 2))) = true := by
            have hoff : 1 + c * (k + 2) < 1 + (children[j]'hj).2 * (k + 2) := by
              have hmul := Nat.mul_le_mul_right (k + 2) hc; rw [Nat.succ_mul] at hmul; omega
            have h := mkRunWord_at_child children k j (1 + c * (k + 2)) hj hoff
            have hpos : mkRunM children k + mkD2Off children k j + 1 + c * (k + 2) =
                mkRunM children k + (mkD2Off children k j + (1 + c * (k + 2))) := by omega
            rw [hpos, h]; simp [isD3]
          have h1 : countTrueLen (fun t => isD3 (mkRunWord children t))
              (mkRunM children k + mkD2Off children k j + 1 + c * (k + 2)) 1 = 1 := by
            simp only [countTrueLen, Nat.add_zero, hfirst, ↓reduceIte]
          have hrest : countTrueLen (fun t => isD3 (mkRunWord children t))
              (mkRunM children k + mkD2Off children k j + 1 + c * (k + 2) + 1) (k + 1) = 0 := by
            apply countTrueLen_zero_of_false; intro t ht1 ht2
            let dd := t - (mkRunM children k + mkD2Off children k j + 1 + c * (k + 2))
            have hoff : 1 + c * (k + 2) + dd < 1 + (children[j]'hj).2 * (k + 2) := by
              have hmul := Nat.mul_le_mul_right (k + 2) hc; rw [Nat.succ_mul] at hmul; omega
            have h := mkRunWord_at_child children k j (1 + c * (k + 2) + dd) hj hoff
            have hpos : t = mkRunM children k + (mkD2Off children k j + (1 + c * (k + 2) + dd)) := by omega
            have hmod : (1 + c * (k + 2) + dd - 1) % (k + 2) ≠ 0 := by
              have h1' : 1 + c * (k + 2) + dd - 1 = dd + c * (k + 2) := by omega
              rw [h1', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
            rw [hpos, h]; simp [hmod, isD3]
          rw [h1, hrest]
        rw [hstep]
    exact hblkCnt (children[j]'hj).2 (Nat.le_refl _)
  exact ⟨hd1Eq, fun k j hj => ⟨hd2Pos k j hj, hd2End k j hj, hd2Lbl k j hj, hd2Deg k j hj⟩⟩

theorem mkRunWord_rtree4 {M : MinskyMachine} (children : List (D2Label M × Nat))
    (hLen4 : 4 ≤ children.length) (hEven : children.length % 2 = 0)
    (hDegPos : ∀ j (hj : j < children.length), 1 ≤ (children[j]'hj).2)
    (hLblPar : ∀ j (hj : j < children.length),
      (j % 2 = 0 → ∃ l, (children[j]'hj).1 = some l) ∧
      (j % 2 = 1 → (children[j]'hj).1 = none)) :
    RTree4 (mkRunWord children) := by
  have hPos := mkD1Block_pos children
  have hm := mkRunWord_selStarts children
  have hd2 := mkRunWord_d2_spec children
  have hSym : ∀ t, isTreeSym (mkRunWord children t) = true := fun t => by
    rcases exists_block_of_pos (mkD1Block children) hPos t with ⟨k, hk1, hk2⟩
    have hk1' : mkRunM children k ≤ t := hk1
    have hk2' : t < mkRunM children k + (mkD1Block children k).length := hk2
    have hoff : t - mkRunM children k < (mkD1Block children k).length := by omega
    by_cases h0 : t - mkRunM children k = 0
    · rw [show t = mkRunM children k by omega, mkRunWord_at_d1]; rfl
    · rcases mkD1Block_locate_child children k (t - mkRunM children k) (by omega) hoff with ⟨j, hj, hlo, hhi⟩
      let d := t - mkRunM children k - mkD2Off children k j
      have hdLt : d < 1 + (children[j]'hj).2 * (k + 2) := by have := mkD2Off_succ children k j hj; omega
      rw [show t = mkRunM children k + (mkD2Off children k j + d) by omega, mkRunWord_at_child children k j d hj hdLt]
      split <;> (try split) <;> rfl
  have h0 : mkRunWord children 0 = .d1 := mkRunWord_at_d1 children 0
  have hInfD1 : ∀ N, ∃ t, N ≤ t ∧ mkRunWord children t = .d1 := fun N =>
    ⟨mkRunM children N, blockStart_ge_id (mkD1Block children) hPos N, mkRunWord_at_d1 children N⟩
  have hPre : ∀ t, (mkRunWord children t = .d1 → isD2 (mkRunWord children (t + 1)) = true) ∧
      (isD2 (mkRunWord children t) = true → mkRunWord children (t + 1) = .d3) ∧
      (mkRunWord children t = .d3 → mkRunWord children (t + 1) = .d4) := by
    intro t
    rcases exists_block_of_pos (mkD1Block children) hPos t with ⟨k, hk1, hk2⟩
    have hk1' : mkRunM children k ≤ t := hk1
    have hk2' : t < mkRunM children (k + 1) := hk2
    have hk2len : t < mkRunM children k + (mkD1Block children k).length := hk2
    have hoff : t - mkRunM children k < (mkD1Block children k).length := by omega
    refine ⟨fun hd1 => ?_, fun hd2' => ?_, fun hd3 => ?_⟩
    · have htEq : t = mkRunM children k := by
        rcases (hm.2 t).mp (by dsimp only; rw [hd1]; rfl) with ⟨k', hk'⟩
        have hkEq : k' = k := by
          rcases Nat.lt_trichotomy k' k with h1 | heq | h2
          · have := hm.1 k'
            have := selStarts_mono hm (k' + 1) k (by omega); omega
          · exact heq
          · have := selStarts_mono hm (k + 1) k' (by omega); omega
        rw [hk', hkEq]
      have h1 : t + 1 = mkRunM children k + (mkD2Off children k 0 + 0) := by
        dsimp only [mkD2Off, listFlatStart]; omega
      rw [h1, mkRunWord_at_child children k 0 0 (by omega) (by omega)]; rfl
    · have hgt0 : 0 < t - mkRunM children k := by
        by_cases h0' : t - mkRunM children k = 0
        · rw [show t = mkRunM children k by omega, mkRunWord_at_d1] at hd2'; exact nomatch hd2'
        · omega
      rcases mkD1Block_locate_child children k (t - mkRunM children k) hgt0 hoff with ⟨j, hj, hlo, hhi⟩
      let d := t - mkRunM children k - mkD2Off children k j
      have hdLt : d < 1 + (children[j]'hj).2 * (k + 2) := by have := mkD2Off_succ children k j hj; omega
      have hsym := mkRunWord_at_child children k j d hj hdLt
      rw [show mkRunM children k + (mkD2Off children k j + d) = t by omega] at hsym
      have hd0 : d = 0 := Classical.byContradiction fun hne => by
        rw [hsym, ite_eq_right hne] at hd2'; split at hd2' <;> exact nomatch hd2'
      have hdeg := hDegPos j hj
      dsimp only [d] at hd0
      have hpos1 : t + 1 = mkRunM children k + (mkD2Off children k j + 1) := by omega
      rw [hpos1, mkRunWord_at_child children k j 1 hj (by have := Nat.mul_le_mul_right (k + 2) hdeg; omega)]; rfl
    · have hgt0 : 0 < t - mkRunM children k := by
        by_cases h0' : t - mkRunM children k = 0
        · rw [show t = mkRunM children k by omega, mkRunWord_at_d1] at hd3; exact nomatch hd3
        · omega
      rcases mkD1Block_locate_child children k (t - mkRunM children k) hgt0 hoff with ⟨j, hj, hlo, hhi⟩
      let d := t - mkRunM children k - mkD2Off children k j
      have hdLt : d < 1 + (children[j]'hj).2 * (k + 2) := by have := mkD2Off_succ children k j hj; omega
      have hsym := mkRunWord_at_child children k j d hj hdLt
      rw [show mkRunM children k + (mkD2Off children k j + d) = t by omega] at hsym
      rw [hsym] at hd3
      have hdPos : d ≠ 0 := fun h0' => by rw [h0'] at hd3; exact nomatch hd3
      rw [ite_eq_right hdPos] at hd3
      have hmod0 : (d - 1) % (k + 2) = 0 := Classical.byContradiction fun hne => by
        rw [ite_eq_right hne] at hd3; exact nomatch hd3
      have hq : d - 1 = ((d - 1) / (k + 2)) * (k + 2) := by
        have := Nat.div_add_mod (d - 1) (k + 2); rw [hmod0, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
      have hqLt : (d - 1) / (k + 2) < (children[j]'hj).2 := Classical.byContradiction fun hge => by
        have := Nat.mul_le_mul_right (k + 2) (Nat.le_of_not_lt hge); omega
      have hd1Lt : d + 1 < 1 + (children[j]'hj).2 * (k + 2) := by
        have h1 := Nat.mul_le_mul_right (k + 2) (show (d - 1) / (k + 2) + 1 ≤ (children[j]'hj).2 by omega)
        rw [Nat.succ_mul] at h1; omega
      have hpos1 : t + 1 = mkRunM children k + (mkD2Off children k j + (d + 1)) := by omega
      rw [hpos1, mkRunWord_at_child children k j (d + 1) hj hd1Lt]
      have hmod1 : (d + 1 - 1) % (k + 2) ≠ 0 := by
        have : d + 1 - 1 = (d - 1) + 1 := by omega
        rw [this, Nat.add_mod, hmod0]; simp [Nat.mod_eq_of_lt (show 1 < k + 2 by omega)]
      rw [ite_eq_right (by omega : d + 1 ≠ 0), ite_eq_right hmod1]
  refine ⟨hSym, h0, hInfD1, hPre, mkRunM children, hm, fun k => ?_⟩
  have hcnt : countTrue (fun t => isD2 (mkRunWord children t)) (mkRunM children k) (mkRunM children (k + 1)) = children.length :=
    hd2.1 k
  refine ⟨by omega, by omega, fun j hj => ?_⟩
  have hj' : j < children.length := by omega
  dsimp only
  have hp : nthTrueLen (fun t => isD2 (mkRunWord children t)) (mkRunM children k)
      (mkRunM children (k + 1) - mkRunM children k) j = d2ChildPos (mkRunWord children) (mkRunM children) k j := rfl
  rw [hp, (hd2.2 k j hj').2.2.1]
  exact ⟨fun he => by rcases (hLblPar j hj').1 he with ⟨l, hl⟩; exact ⟨l, by rw [hl]⟩,
         fun ho => by rw [(hLblPar j hj').2 ho]⟩

theorem mkRunWord_limInfD3 {M : MinskyMachine} (children : List (D2Label M × Nat))
    (hLen4 : 4 ≤ children.length) (hEven : children.length % 2 = 0)
    (hDegPos : ∀ j (hj : j < children.length), 1 ≤ (children[j]'hj).2)
    (hLblPar : ∀ j (hj : j < children.length),
      (j % 2 = 0 → ∃ l, (children[j]'hj).1 = some l) ∧
      (j % 2 = 1 → (children[j]'hj).1 = none)) :
    D3LeafCountsTendToInf (mkRunWord children) := by
  have hPos := mkD1Block_pos children
  have hT := mkRunWord_rtree4 children hLen4 hEven hDegPos hLblPar
  have hInf34 : ∀ N, ∃ t, N ≤ t ∧ isD34 (mkRunWord children) t = true := fun N => by
    have hd2 := (hT.2.2.2.1 (mkRunM children N)).1 (mkRunWord_at_d1 children N)
    have hd3 := (hT.2.2.2.1 (mkRunM children N + 1)).2.1 hd2
    have hgeN : N ≤ mkRunM children N := blockStart_ge_id (mkD1Block children) hPos N
    exact ⟨mkRunM children N + 2, by omega, by simp [isD34, hd3, isD3]⟩
  rcases exists_selStarts (isD34 (mkRunWord children)) hInf34 with ⟨p34, hp34⟩
  have hp34_0 : p34 0 = 2 := by
    have h0 : mkRunWord children 0 = .d1 := hT.2.1
    have h1 : isD2 (mkRunWord children 1) = true := (hT.2.2.2.1 0).1 h0
    have h2 : mkRunWord children 2 = .d3 := (hT.2.2.2.1 1).2.1 h1
    rcases (hp34.2 2).mp (by simp [isD34, h2, isD3]) with ⟨i, hi⟩
    have hle : p34 0 ≤ 2 := by rw [hi]; exact selStarts_mono hp34 0 i (Nat.zero_le _)
    have h34_0 : isD34 (mkRunWord children) (p34 0) = true := (hp34.2 _).mpr ⟨0, rfl⟩
    have hne0 : p34 0 ≠ 0 := fun h => by rw [h] at h34_0; simp [isD34, h0, isD3, isD4] at h34_0
    have hne1 : p34 0 ≠ 1 := fun h => by rw [h] at h34_0; cases hw : mkRunWord children 1 <;> simp [hw, isD2, isD3, isD4, isD34] at h1 h34_0
    omega
  have hu0 : isD3 (mkRunWord children (p34 0)) = true := by
    rw [hp34_0, (hT.2.2.2.1 1).2.1 ((hT.2.2.2.1 0).1 hT.2.1)]; rfl
  have huInf : ∀ N, ∃ i, N < i ∧ isD3 (mkRunWord children (p34 i)) = true := fun N => by
    rcases exists_block_of_pos (mkD1Block children) hPos (p34 (N + 1)) with ⟨kN, _, hkN2⟩
    have hkN2' : p34 (N + 1) < mkRunM children (kN + 1) := hkN2
    have hd2' := (hT.2.2.2.1 (mkRunM children (kN + 1))).1 (mkRunWord_at_d1 children (kN + 1))
    have hd3' := (hT.2.2.2.1 (mkRunM children (kN + 1) + 1)).2.1 hd2'
    rcases (hp34.2 (mkRunM children (kN + 1) + 2)).mp (by simp [isD34, hd3', isD3]) with ⟨i', hi'⟩
    have hle : N + 1 ≤ i' := Classical.byContradiction fun hlt => by
      have h1 := selStarts_strictMono hp34 i' (N + 1) (by omega)
      omega
    exact ⟨i', by omega, by rw [← hi', hd3']; rfl⟩
  have huSep : ∀ i, isD3 (mkRunWord children (p34 i)) = true → isD3 (mkRunWord children (p34 (i + 1))) = false := fun i hi => by
    have hd3 : mkRunWord children (p34 i) = .d3 := by cases hw : mkRunWord children (p34 i) <;> simp [hw, isD3] at hi ⊢
    have hd4 : mkRunWord children (p34 i + 1) = .d4 := (hT.2.2.2.1 (p34 i)).2.2 hd3
    rcases (hp34.2 (p34 i + 1)).mp (by simp [isD34, hd4, isD4]) with ⟨j, hj⟩
    have hgt : i < j := Classical.byContradiction fun hle => by
      have := selStarts_mono hp34 j i (by omega); omega
    have hle : p34 (i + 1) ≤ p34 i + 1 := by rw [hj]; exact selStarts_mono hp34 (i + 1) j (by omega)
    have hgt1 := hp34.1 i
    rw [show p34 (i + 1) = p34 i + 1 by omega, hd4]; rfl
  rcases exists_blockStarts hu0 huInf huSep with ⟨b, hb⟩
  refine ⟨p34, hp34, b, hb, fun Bnd => ?_⟩
  refine ⟨mkRunM children Bnd, fun r hr => ?_⟩
  have hbr_ge : r ≤ b r := by
    have haux : ∀ n, n ≤ b n := fun n => by induction n with | zero => omega | succ n ih => have := hb.2.1 n; omega
    exact haux r
  have hp34_ge : ∀ n, n ≤ p34 n := fun n => by induction n with | zero => omega | succ n ih => have := hp34.1 n; omega
  have hposGe : mkRunM children Bnd ≤ p34 (b r) := by have := hp34_ge (b r); omega
  rcases exists_block_of_pos (mkD1Block children) hPos (p34 (b r)) with ⟨k, hk1, hk2⟩
  have hk1' : mkRunM children k ≤ p34 (b r) := hk1
  have hk2' : p34 (b r) < mkRunM children (k + 1) := hk2
  have hk2len : p34 (b r) < mkRunM children k + (mkD1Block children k).length := hk2
  have hkGe : Bnd ≤ k := Classical.byContradiction fun hlt => by
    have h1 : mkRunM children (k + 1) ≤ mkRunM children Bnd :=
      blockStart_mono (mkD1Block children) hPos (show k + 1 ≤ Bnd by omega)
    omega
  have hd3r : mkRunWord children (p34 (b r)) = .d3 := by
    have h1 := (hb.2.2 (b r)).mpr ⟨r, rfl⟩
    cases hw : mkRunWord children (p34 (b r)) <;> simp [hw, isD3] at h1 ⊢
  have hoff : p34 (b r) - mkRunM children k < (mkD1Block children k).length := by omega
  have hgt0 : 0 < p34 (b r) - mkRunM children k := by
    by_cases h0' : p34 (b r) - mkRunM children k = 0
    · rw [show p34 (b r) = mkRunM children k by omega, mkRunWord_at_d1] at hd3r; exact nomatch hd3r
    · omega
  rcases mkD1Block_locate_child children k (p34 (b r) - mkRunM children k) hgt0 hoff with ⟨j, hj, hlo, hhi⟩
  let d := p34 (b r) - mkRunM children k - mkD2Off children k j
  have hdLt : d < 1 + (children[j]'hj).2 * (k + 2) := by have := mkD2Off_succ children k j hj; omega
  have hsym := mkRunWord_at_child children k j d hj hdLt
  rw [show mkRunM children k + (mkD2Off children k j + d) = p34 (b r) by omega] at hsym
  rw [hsym] at hd3r
  have hdPos : d ≠ 0 := fun h0' => by rw [h0'] at hd3r; exact nomatch hd3r
  rw [ite_eq_right hdPos] at hd3r
  have hmod0 : (d - 1) % (k + 2) = 0 := Classical.byContradiction fun hne => by
    rw [ite_eq_right hne] at hd3r; exact nomatch hd3r
  have hq : d - 1 = ((d - 1) / (k + 2)) * (k + 2) := by
    have := Nat.div_add_mod (d - 1) (k + 2); rw [hmod0, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
  have hqLt : (d - 1) / (k + 2) < (children[j]'hj).2 := Classical.byContradiction fun hge => by
    have := Nat.mul_le_mul_right (k + 2) (Nat.le_of_not_lt hge); omega
  have hNextD4 : ∀ s, 1 ≤ s → s ≤ k + 1 → mkRunWord children (p34 (b r) + s) = .d4 := by
    intro s hs1 hs2
    have hdsLt : d + s < 1 + (children[j]'hj).2 * (k + 2) := by
      have h1 := Nat.mul_le_mul_right (k + 2) (show (d - 1) / (k + 2) + 1 ≤ (children[j]'hj).2 by omega)
      rw [Nat.succ_mul] at h1; omega
    have hpos : p34 (b r) + s = mkRunM children k + (mkD2Off children k j + (d + s)) := by omega
    rw [hpos, mkRunWord_at_child children k j (d + s) hj hdsLt]
    have hmods : (d + s - 1) % (k + 2) ≠ 0 := by
      have : d + s - 1 = s + ((d - 1) / (k + 2)) * (k + 2) := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right (by omega : d + s ≠ 0), ite_eq_right hmods]
  have hpStep : ∀ s, s ≤ k + 1 → p34 (b r + s) = p34 (b r) + s := by
    intro s; induction s with
    | zero => intro _; rw [Nat.add_zero, Nat.add_zero]
    | succ s ihs =>
      intro hs
      have hprev := ihs (by omega)
      have hd4s := hNextD4 (s + 1) (by omega) hs
      rcases (hp34.2 (p34 (b r) + (s + 1))).mp (by simp [isD34, hd4s, isD4]) with ⟨idx, hidx⟩
      have hgt : b r + s < idx := Classical.byContradiction fun hle => by
        have := selStarts_mono hp34 idx (b r + s) (by omega); omega
      have hle1 : p34 (b r + (s + 1)) ≤ p34 (b r) + (s + 1) := by
        rw [hidx]; exact selStarts_mono hp34 (b r + (s + 1)) idx (by omega)
      have hgt1 := hp34.1 (b r + s)
      rw [hprev, Nat.add_assoc] at hgt1; omega
  have hgtB : b r + (k + 1) < b (r + 1) := Classical.byContradiction fun hle => by
    have h1 : b r < b (r + 1) := by have := hb.2.1 r; omega
    let s := b (r + 1) - b r
    have hs1 : 1 ≤ s := by omega
    have hs2 : s ≤ k + 1 := by omega
    have hd3n : isD3 (mkRunWord children (p34 (b (r + 1)))) = true := (hb.2.2 _).mpr ⟨r + 1, rfl⟩
    rw [show b (r + 1) = b r + s by omega, hpStep s hs2, hNextD4 s hs1 hs2] at hd3n; exact nomatch hd3n
  omega

/-- **Completeness of Proposition 28 (`M.Halts → φ_undec`)**! -/
theorem prop28_completeness (M : MinskyMachine) (hNe : M.qInit ≠ M.qAcc) :
    M.Halts → phiUndec.eval (minskyStruct M) Fin.elim0 := by
  rintro ⟨run, hLenPos, hInit, hAcc, hSteps⟩
  have hdGe2 : 2 ≤ run.length := Classical.byContradiction fun hlt => by
    have h0 := hInit hLenPos
    have hl := hAcc (by omega : run.length - 1 < run.length)
    have h0' : run[0]'hLenPos = run[run.length - 1]'(by omega) := by congr 1; omega
    rw [h0] at h0'; rw [← h0'] at hl; exact hNe hl
  let d := run.length
  let tIdxOf (i : Nat) (hi : i + 1 < d) : Fin M.trans.length := Classical.choose (hSteps i hi)
  have htSpec : ∀ i (hi : i + 1 < d),
      (run[i]'(by omega)).1 = (M.trans[(tIdxOf i hi).val]).src ∧
      (run[i + 1]'hi).1 = (M.trans[(tIdxOf i hi).val]).dst ∧
      (M.trans[(tIdxOf i hi).val]).op.Step (run[i]'(by omega)).2 (run[i + 1]'hi).2 :=
    fun i hi => Classical.choose_spec (hSteps i hi)
  let children : List (D2Label M × Nat) :=
    (List.finRange (2 * d)).map fun j =>
      let i := j.val / 2
      have hi : i < d := by have := j.isLt; omega
      if j.val % 2 = 0 then
        let lbl : D2Label M := if h1 : i + 1 < d then some (some (tIdxOf i h1)) else some none
        (lbl, (run[i]'hi).2.1 + 1)
      else
        (none, (run[i]'hi).2.2 + 1)
  have hChLen : children.length = 2 * d := by simp [children]
  have hCh4 : 4 ≤ children.length := by omega
  have hChEven : children.length % 2 = 0 := by omega
  have hChDegPos : ∀ j (hj : j < children.length), 1 ≤ (children[j]'hj).2 := fun j hj => by
    simp only [children, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    split <;> omega
  have hChPar : ∀ j (hj : j < children.length),
      (j % 2 = 0 → ∃ l, (children[j]'hj).1 = some l) ∧
      (j % 2 = 1 → (children[j]'hj).1 = none) := fun j hj => by
    simp only [children, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    constructor
    · intro he; rw [ite_eq_left he]
      split
      · exact ⟨some _, rfl⟩
      · exact ⟨none, rfl⟩
    · intro ho; rw [ite_eq_right (by omega : j % 2 ≠ 0)]
  have hT := mkRunWord_rtree4 children hCh4 hChEven hChDegPos hChPar
  have hLim := mkRunWord_limInfD3 children hCh4 hChEven hChDegPos hChPar
  have hm := mkRunWord_selStarts children
  rcases mkRunWord_d2_spec children with ⟨hd1Eq, hd2Spec⟩
  dsimp only [phiUndec, Formula.eval]
  refine ⟨mkRunWord children, ?_, ?_, ?_, ?_⟩
  · have hsn : snoc1 Fin.elim0 (mkRunWord children) ⟨0, by decide⟩ = mkRunWord children := snoc1_at_k Fin.elim0 _
    dsimp only [minskyStruct]; rw [hsn]; exact hT
  · have hfn : snoc1 Fin.elim0 (mkRunWord children) = fun _ : Fin 1 => mkRunWord children := funext fun i => by
      have : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      rw [this]; exact snoc1_at_k Fin.elim0 _
    rw [hfn, fLimInfD3_eval_iff _ hT]; exact hLim
  · have hfn : snoc1 Fin.elim0 (mkRunWord children) = fun _ : Fin 1 => mkRunWord children := funext fun i => by
      have : i = ⟨0, by decide⟩ := Fin.ext (by omega)
      rw [this]; exact snoc1_at_k Fin.elim0 _
    rw [hfn, view1_almostConst_iff hT hLim hm]
    exact ⟨children.length, 0, fun k _ => hd1Eq k⟩
  · rw [not_exists_and_not_iff]
    intro X hIsSel
    have hEnv : snoc1 (snoc1 Fin.elim0 (mkRunWord children)) X = pairEnv (mkRunWord children) X := funext fun i => by
      cases hi : i.val with
      | zero =>
        have : i = ⟨0, by decide⟩ := Fin.ext hi; rw [this]
        rw [snoc1_at_lt _ _ 0 (by decide), snoc1_at_k]; rfl
      | succ n =>
        cases n with
        | zero =>
          have : i = ⟨1, by decide⟩ := Fin.ext hi; rw [this]
          rw [snoc1_at_k]; rfl
        | succ m' => have := i.isLt; omega
    rw [hEnv] at hIsSel ⊢
    rcases hIsSel with ⟨hOne0, hAC2⟩
    have hOne' : ROneD2 (mkRunWord children) X := (rel2_rOneD2 M _ X).mp hOne0
    rcases (view2_almostConst_iff hOne' hLim hm).mp hAC2 with ⟨off, N, hOff⟩
    have hoffLt : off < 2 * d := by
      have h1 := (selOffsetOf_spec hOne' hm N).1
      rw [hOff N (Nat.le_refl N), hd1Eq N, hChLen] at h1; exact h1
    have hDegConst : ∀ delta (hlt : off + delta < 2 * d),
        AlmostConstVal (fun k => d2Deg (mkRunWord children) (mkRunM children) k
            (selOffsetOf (mkRunWord children) X (mkRunM children) k + delta))
          (children[off + delta]'(by omega)).2 := fun delta hlt =>
      ⟨N, fun k hk => by dsimp only; rw [hOff k hk]; exact (hd2Spec k (off + delta) (by omega)).2.2.2⟩
    have mkCofin : ∀ (P : (Nat → Nat) → Nat → Prop),
        (∀ k, N ≤ k → P (mkRunM children) k) → CofinSelPred (mkRunWord children) X P := fun P hP =>
      ⟨hOne', fun m' hm' => by
        have hmEq : m' = mkRunM children := funext fun r => selStarts_unique hm' hm r
        rw [hmEq]; exact ⟨N, hP⟩⟩
    dsimp only [fCheckStep, fImp, Formula.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [view3_almostConst_iff hOne' hLim hm]
      exact ⟨(children[off]'(by omega)).2, N, fun k hk => by
        dsimp only; rw [hOff k hk]; exact (hd2Spec k off (by omega)).2.2.2⟩
    · rw [prop_imp_of_or]; intro _
      refine (rel2_rEvConstLbl M _ X).mpr ⟨hOne', fun m' hm' => ?_⟩
      have hmEq : m' = mkRunM children := funext fun r => selStarts_unique hm' hm r
      rw [hmEq]
      exact ⟨(children[off]'(by omega)).1, N, fun k hk => by
        rw [hOff k hk]; exact (hd2Spec k off (by omega)).2.2.1⟩
    · rw [prop_imp_of_or]; intro hFirst0
      have hFirst := (rel2_rFirst M _ X).mp hFirst0
      rcases hFirst.2 (mkRunM children) hm with ⟨N1, hN1⟩
      have hoff0 : off = 0 := by
        have h1 := hN1 (max N N1) (Nat.le_max_right _ _)
        dsimp only at h1; rw [hOff (max N N1) (Nat.le_max_left _ _)] at h1; exact h1
      have h0lt : 0 + 1 < d := by omega
      have h0lbl : (children[0]'(by omega)).1 = some (some (tIdxOf 0 h0lt)) := by simp [children, h0lt]
      have h0deg : (children[0]'(by omega)).2 = 1 := by have h00 := hInit hLenPos; simp [children, h00]
      have h1deg : (children[1]'(by omega)).2 = 1 := by have h00 := hInit hLenPos; simp [children, h00]
      refine ⟨(rel2_rInitLbl M _ X).mpr (mkCofin _ fun k hk => ?_),
              (rel2_rDegEq1 M ⟨0, by decide⟩ _ X).mpr (mkCofin _ fun k hk => ?_),
              (rel2_rDegEq1 M ⟨1, by decide⟩ _ X).mpr (mkCofin _ fun k hk => ?_)⟩
      · refine ⟨tIdxOf 0 h0lt, ?_, (htSpec 0 h0lt).1.symm.trans (by rw [hInit hLenPos])⟩
        rw [hOff k hk, hoff0, (hd2Spec k 0 (by omega)).2.2.1, h0lbl]
      · rw [hOff k hk, hoff0, hd1Eq k, hChLen]
        exact ⟨by omega, by simp only [Nat.zero_add]; rw [(hd2Spec k 0 (by omega)).2.2.2, h0deg]⟩
      · rw [hOff k hk, hoff0, hd1Eq k, hChLen]
        exact ⟨by omega, by simp only [Nat.zero_add]; rw [(hd2Spec k 1 (by omega)).2.2.2, h1deg]⟩
    · rw [prop_imp_of_or]; intro hLast0
      have hLast := (rel2_rLast M _ X).mp hLast0
      rcases hLast.2 (mkRunM children) hm with ⟨N1, hN1⟩
      have hoffLast : off + 2 = 2 * d := by
        have h1 := hN1 (max N N1) (Nat.le_max_right _ _)
        dsimp only at h1; rw [hOff (max N N1) (Nat.le_max_left _ _), hd1Eq _, hChLen] at h1; exact h1
      have hEv : off % 2 = 0 := by omega
      have hNotLt : ¬ (off / 2 + 1 < d) := by omega
      have hLbl : (children[off]'(by omega)).1 = some none := by
        simp only [children, List.getElem_map, List.getElem_finRange, Fin.val_cast, hEv, ↓reduceIte]
        rw [dite_eq_right hNotLt]
      exact (rel2_rAccLbl M _ X).mpr (mkCofin _ fun k hk => by
        rw [hOff k hk, (hd2Spec k off (by omega)).2.2.1, hLbl])
    · rw [prop_imp_of_or]; rintro ⟨hOdd0, hNotLast0⟩
      have hOdd := (rel2_rOdd M _ X).mp hOdd0
      rcases hOdd.2 (mkRunM children) hm with ⟨N1, hN1⟩
      have hEv : off % 2 = 0 := by
        have h1 := hN1 (max N N1) (Nat.le_max_right _ _)
        dsimp only at h1; rw [hOff (max N N1) (Nat.le_max_left _ _)] at h1; exact h1
      have hoffNeLast : off + 2 ≠ 2 * d := fun heq => hNotLast0 ((rel2_rLast M _ X).mpr (mkCofin _ fun k hk => by
        rw [hOff k hk, hd1Eq k, hChLen]; exact heq))
      let i := off / 2
      have hoffEq : off = 2 * i := by omega
      have hi1 : i + 1 < d := by omega
      have hFit : ∀ k, N ≤ k → selOffsetOf (mkRunWord children) X (mkRunM children) k + 3 <
          d1Deg (mkRunWord children) (mkRunM children) k := fun k hk => by
        rw [hOff k hk, hd1Eq k, hChLen]; omega
      let tIdx := tIdxOf i hi1
      have hLblI : (children[off]'(by omega)).1 = some (some tIdx) := by
        simp only [children, List.getElem_map, List.getElem_finRange, Fin.val_cast, hEv, ↓reduceIte]
        rw [dite_eq_left hi1]
      have hStepI := htSpec i hi1
      rcases hrunI : run[i]'(by omega) with ⟨qI, v1, v2⟩
      rcases hrunI1 : run[i + 1]'hi1 with ⟨qI1, v1', v2'⟩
      have hDeg0 : (children[off + 0]'(by omega)).2 = v1 + 1 := by
        simp only [children, List.getElem_map, List.getElem_finRange, Fin.val_cast, Nat.add_zero, hEv, ↓reduceIte]
        exact congrArg (fun x => x.2.1 + 1) hrunI
      have hDeg1 : (children[off + 1]'(by omega)).2 = v2 + 1 := by
        simp only [children, List.getElem_map, List.getElem_finRange, Fin.val_cast,
          show (off + 1) % 2 ≠ 0 by omega, ↓reduceIte, show (off + 1) / 2 = i by omega, hrunI]
      have hDeg2 : (children[off + 2]'(by omega)).2 = v1' + 1 := by
        simp only [children, List.getElem_map, List.getElem_finRange, Fin.val_cast,
          show (off + 2) % 2 = 0 by omega, ↓reduceIte, show (off + 2) / 2 = i + 1 by omega, hrunI1]
      have hDeg3 : (children[off + 3]'(by omega)).2 = v2' + 1 := by
        simp only [children, List.getElem_map, List.getElem_finRange, Fin.val_cast,
          show (off + 3) % 2 ≠ 0 by omega, ↓reduceIte, show (off + 3) / 2 = i + 1 by omega, hrunI1]
      have hA0 := hDegConst 0 (by omega); rw [hDeg0] at hA0
      have hA1 := hDegConst 1 (by omega); rw [hDeg1] at hA1
      have hA2 := hDegConst 2 (by omega); rw [hDeg2] at hA2
      have hA3 := hDegConst 3 (by omega); rw [hDeg3] at hA3
      refine ⟨(rel2_rChain M _ X).mpr (mkCofin _ fun k hk => ?_), ?_⟩
      · refine ⟨hFit k hk, tIdx, by rw [hOff k hk, (hd2Spec k off (by omega)).2.2.1, hLblI], ?_⟩
        by_cases hlast2 : i + 2 = d
        · left
          refine ⟨by rw [hOff k hk, hd1Eq k, hChLen]; omega, ?_⟩
          have hAcc' := hAcc (by omega : run.length - 1 < run.length)
          have hEqR : run[i + 1]'hi1 = run[run.length - 1]'(by omega) := by congr 1; omega
          rw [← hStepI.2.1, hEqR, hAcc']
        · right
          have hi2 : i + 1 + 1 < d := by omega
          refine ⟨by rw [hOff k hk, hd1Eq k, hChLen]; omega, tIdxOf (i + 1) hi2, ?_, (htSpec (i + 1) hi2).1.symm.trans hStepI.2.1⟩
          rw [hOff k hk, (hd2Spec k (off + 2) (by omega)).2.2.1]
          have hLbl2 : (children[off + 2]'(by omega)).1 = some (some (tIdxOf (i + 1) hi2)) := by
            simp only [children, List.getElem_map, List.getElem_finRange, Fin.val_cast,
              show (off + 2) % 2 = 0 by omega, ↓reduceIte, show (off + 2) / 2 = i + 1 by omega]
            rw [dite_eq_left hi2]
          rw [hLbl2]
      · have hOpRel : ROpRel (M.trans[tIdx.val]).op (mkRunWord children) X := mkCofin _ fun k hk =>
          ⟨tIdx, by rw [hOff k hk, (hd2Spec k off (by omega)).2.2.1, hLblI], rfl⟩
        have hSt : (M.trans[tIdx.val]).op.Step (v1, v2) (v1', v2') := by
          have hStep' : (M.trans[tIdx.val]).op.Step (run[i]'(by omega)).2 (run[i + 1]'hi1).2 := hStepI.2.2
          generalize (M.trans[tIdx.val]).op = op at hStep' ⊢
          rw [hrunI, hrunI1] at hStep'
          exact hStep'
        cases hop : (M.trans[tIdx.val]).op with
        | inc1 =>
          rw [hop] at hOpRel hSt; dsimp only [MinskyOp.Step] at hSt
          left; refine ⟨(rel2_rOp M .inc1 _ X).mpr hOpRel,
            ⟨⟨(rel2_rDegGe2 M ⟨2, by decide⟩ _ X).mpr (mkCofin _ fun k hk => ?_), ?_⟩, ?_⟩⟩
          · rw [hOff k hk, hd1Eq k, hChLen]
            exact ⟨by omega, by rw [(hd2Spec k (off + 2) (by omega)).2.2.2, hDeg2]; omega⟩
          · exact (view5a_almostConst_iff false hOne' hLim hm hFit
              (fun k hk => by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hOff k hk, (hd2Spec k (off + 2) (by omega)).2.2.2, hDeg2]; omega)
              hA0 hA2 (by omega)).mpr (by omega)
          · exact (view4_almostConst_iff true hOne' hLim hm hFit hA1 hA3).mpr (by omega)
        | dec1 =>
          rw [hop] at hOpRel hSt; dsimp only [MinskyOp.Step] at hSt
          right; left; refine ⟨(rel2_rOp M .dec1 _ X).mpr hOpRel,
            ⟨⟨(rel2_rDegGe2 M ⟨0, by decide⟩ _ X).mpr (mkCofin _ fun k hk => ?_), ?_⟩, ?_⟩⟩
          · rw [hOff k hk, hd1Eq k, hChLen]
            exact ⟨by omega, by rw [(hd2Spec k (off + 0) (by omega)).2.2.2, hDeg0]; omega⟩
          · exact (view5b_almostConst_iff false hOne' hLim hm hFit
              (fun k hk => by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hOff k hk, (hd2Spec k (off + 0) (by omega)).2.2.2, hDeg0]; omega)
              hA0 hA2 (by omega)).mpr (by omega)
          · exact (view4_almostConst_iff true hOne' hLim hm hFit hA1 hA3).mpr (by omega)
        | zero1 =>
          rw [hop] at hOpRel hSt; dsimp only [MinskyOp.Step] at hSt
          right; right; left; refine ⟨(rel2_rOp M .zero1 _ X).mpr hOpRel,
            ⟨⟨(rel2_rDegEq1 M ⟨0, by decide⟩ _ X).mpr (mkCofin _ fun k hk => ?_),
              (rel2_rDegEq1 M ⟨2, by decide⟩ _ X).mpr (mkCofin _ fun k hk => ?_)⟩, ?_⟩⟩
          · rw [hOff k hk, hd1Eq k, hChLen]
            exact ⟨by omega, by rw [(hd2Spec k (off + 0) (by omega)).2.2.2, hDeg0]; omega⟩
          · rw [hOff k hk, hd1Eq k, hChLen]
            exact ⟨by omega, by rw [(hd2Spec k (off + 2) (by omega)).2.2.2, hDeg2]; omega⟩
          · exact (view4_almostConst_iff true hOne' hLim hm hFit hA1 hA3).mpr (by omega)
        | inc2 =>
          rw [hop] at hOpRel hSt; dsimp only [MinskyOp.Step] at hSt
          right; right; right; left; refine ⟨(rel2_rOp M .inc2 _ X).mpr hOpRel,
            ⟨⟨(rel2_rDegGe2 M ⟨3, by decide⟩ _ X).mpr (mkCofin _ fun k hk => ?_), ?_⟩, ?_⟩⟩
          · rw [hOff k hk, hd1Eq k, hChLen]
            exact ⟨by omega, by rw [(hd2Spec k (off + 3) (by omega)).2.2.2, hDeg3]; omega⟩
          · exact (view5a_almostConst_iff true hOne' hLim hm hFit
              (fun k hk => by simp only [↓reduceIte]; rw [hOff k hk, (hd2Spec k (off + 3) (by omega)).2.2.2, hDeg3]; omega)
              hA1 hA3 (by omega)).mpr (by omega)
          · exact (view4_almostConst_iff false hOne' hLim hm hFit hA0 hA2).mpr (by omega)
        | dec2 =>
          rw [hop] at hOpRel hSt; dsimp only [MinskyOp.Step] at hSt
          right; right; right; right; left; refine ⟨(rel2_rOp M .dec2 _ X).mpr hOpRel,
            ⟨⟨(rel2_rDegGe2 M ⟨1, by decide⟩ _ X).mpr (mkCofin _ fun k hk => ?_), ?_⟩, ?_⟩⟩
          · rw [hOff k hk, hd1Eq k, hChLen]
            exact ⟨by omega, by rw [(hd2Spec k (off + 1) (by omega)).2.2.2, hDeg1]; omega⟩
          · exact (view5b_almostConst_iff true hOne' hLim hm hFit
              (fun k hk => by simp only [↓reduceIte]; rw [hOff k hk, (hd2Spec k (off + 1) (by omega)).2.2.2, hDeg1]; omega)
              hA1 hA3 (by omega)).mpr (by omega)
          · exact (view4_almostConst_iff false hOne' hLim hm hFit hA0 hA2).mpr (by omega)
        | zero2 =>
          rw [hop] at hOpRel hSt; dsimp only [MinskyOp.Step] at hSt
          right; right; right; right; right; refine ⟨(rel2_rOp M .zero2 _ X).mpr hOpRel,
            ⟨⟨(rel2_rDegEq1 M ⟨1, by decide⟩ _ X).mpr (mkCofin _ fun k hk => ?_),
              (rel2_rDegEq1 M ⟨3, by decide⟩ _ X).mpr (mkCofin _ fun k hk => ?_)⟩, ?_⟩⟩
          · rw [hOff k hk, hd1Eq k, hChLen]
            exact ⟨by omega, by rw [(hd2Spec k (off + 1) (by omega)).2.2.2, hDeg1]; omega⟩
          · rw [hOff k hk, hd1Eq k, hChLen]
            exact ⟨by omega, by rw [(hd2Spec k (off + 3) (by omega)).2.2.2, hDeg3]; omega⟩
          · exact (view4_almostConst_iff false hOne' hLim hm hFit hA0 hA2).mpr (by omega)

/-- Canonical selector bit-word selecting the `off`-th `.d2` child in every block (falling back to `0`
    on finitely many prefix blocks with `d1Deg ≤ off`). -/
def canonSel {M : MinskyMachine} (w : OmegaWord M) (m : Nat → Nat) (off : Nat) : OmegaWord M :=
  ofBoolWord fun t => decide (∃ k, t = d2ChildPos w m k (if off < d1Deg w m k then off else 0))

theorem canonSel_spec {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hT : RTree4 w) (hm : SelStarts (fun t => isD1 (w t)) m) (off N0 : Nat)
    (hFit : ∀ k, N0 ≤ k → off < d1Deg w m k) :
    ROneD2 w (canonSel w m off) ∧
    ∀ k, N0 ≤ k → selOffsetOf w (canonSel w m off) m k = off := by
  have hD1Pos : ∀ k, 0 < d1Deg w m k := fun k => (rtree4_v1_wellStructured hT hm).posDeg k
  have hidxLt : ∀ k, (if off < d1Deg w m k then off else 0) < d1Deg w m k := fun k => by
    split
    · assumption
    · exact hD1Pos k
  have hOne : ROneD2 w (canonSel w m off) := by
    refine ⟨hT, ofBoolWord_isBit _, fun t ht => ?_, fun m' hm' k => ?_⟩
    · dsimp only [canonSel] at ht; rw [toBoolWord_ofBoolWord] at ht
      rcases decide_eq_true_eq.mp ht with ⟨k, rfl⟩
      exact (rtree4_d2Child_spec hT hm k _ (hidxLt k)).2.2.2.1
    · have hmEq : m' = m := funext fun r => selStarts_unique hm' hm r
      rw [hmEq]
      let p := d2ChildPos w m k (if off < d1Deg w m k then off else 0)
      have hsp := rtree4_d2Child_spec hT hm k _ (hidxLt k)
      refine ⟨p, by omega, by omega, hsp.2.2.2.1, ?_, fun q hq1 hq2 hq => ?_⟩
      · dsimp only [canonSel]; rw [toBoolWord_ofBoolWord]; exact decide_eq_true ⟨k, rfl⟩
      · dsimp only [canonSel] at hq; rw [toBoolWord_ofBoolWord] at hq
        rcases decide_eq_true_eq.mp hq with ⟨k', rfl⟩
        have hsp' := rtree4_d2Child_spec hT hm k' _ (hidxLt k')
        have hkEq : k' = k := by
          rcases Nat.lt_trichotomy k' k with h1 | heq | h2
          · have := selStarts_mono hm (k' + 1) k (by omega); omega
          · exact heq
          · have := selStarts_mono hm (k + 1) k' (by omega); omega
        subst hkEq; rfl
  refine ⟨hOne, fun k hk => ?_⟩
  have hs := selOffsetOf_spec hOne hm k
  have hlt := hFit k hk
  have hXat : toBoolWord (canonSel w m off) (d2ChildPos w m k off) = true := by
    dsimp only [canonSel]; rw [toBoolWord_ofBoolWord]
    exact decide_eq_true ⟨k, by rw [ite_eq_left hlt]⟩
  exact (hs.2.2.2 off hlt hXat).symm

/-- **Soundness of Proposition 28 (`φ_undec → M.Halts`)**! -/
theorem prop28_soundness (M : MinskyMachine) :
    phiUndec.eval (minskyStruct M) Fin.elim0 → M.Halts := by
  dsimp only [phiUndec, Formula.eval]
  rintro ⟨w, hT0, hLim0, hAC10, hAllX0⟩
  have hfn1 : snoc1 Fin.elim0 w = fun _ : Fin 1 => w := funext fun i => by
    have : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    rw [this]; exact snoc1_at_k Fin.elim0 w
  have hT : RTree4 w := by
    have hsn : snoc1 Fin.elim0 w ⟨0, by decide⟩ = w := snoc1_at_k Fin.elim0 w
    dsimp only [minskyStruct] at hT0; rwa [hsn] at hT0
  have hLim : D3LeafCountsTendToInf w := (fLimInfD3_eval_iff w hT).mp (by rwa [hfn1] at hLim0)
  rcases hT.2.2.2.2 with ⟨m, hm, hblk⟩
  have hAC1 : AlmostConst (d1Deg w m) :=
    (view1_almostConst_iff hT hLim hm).mp (by rwa [hfn1] at hAC10)
  rcases hAC1 with ⟨D, ND, hND⟩
  have hD4 : 4 ≤ D := by have := (hblk ND).1; have h1 := hND ND (Nat.le_refl ND); dsimp only [d1Deg] at h1; omega
  have hDEven : D % 2 = 0 := by have := (hblk ND).2.1; have h1 := hND ND (Nat.le_refl ND); dsimp only [d1Deg] at h1; omega
  let d := D / 2
  have hd2 : 2 ≤ d := by omega
  have hD2d : D = 2 * d := by omega
  have hCheckCanon : ∀ off, off < 2 * d →
      ROneD2 w (canonSel w m off) ∧
      (∀ k, ND ≤ k → selOffsetOf w (canonSel w m off) m k = off) ∧
      fCheckStep.eval (minskyStruct M) (pairEnv w (canonSel w m off)) := by
    intro off hoff
    rcases canonSel_spec hT hm off ND (fun k hk => by rw [hND k hk, hD2d]; exact hoff) with ⟨hOne, hOff⟩
    have hIsSel : fIsSel.eval (minskyStruct M) (pairEnv w (canonSel w m off)) :=
      ⟨(rel2_rOneD2 M w _).mpr hOne, (view2_almostConst_iff hOne hLim hm).mpr ⟨off, ND, hOff⟩⟩
    have hEnv : snoc1 (snoc1 Fin.elim0 w) (canonSel w m off) = pairEnv w (canonSel w m off) :=
      funext fun i => by
        cases hi : i.val with
        | zero =>
          have : i = ⟨0, by decide⟩ := Fin.ext hi; rw [this]
          rw [snoc1_at_lt _ _ 0 (by decide), snoc1_at_k]; rfl
        | succ n =>
          cases n with
          | zero =>
            have : i = ⟨1, by decide⟩ := Fin.ext hi; rw [this]
            rw [snoc1_at_k]; rfl
          | succ m' => have := i.isLt; omega
    have hCS : fCheckStep.eval (minskyStruct M) (pairEnv w (canonSel w m off)) := by
      have hAll' := not_exists_and_not_iff.mp hAllX0 (canonSel w m off)
      rw [hEnv] at hAll'
      exact hAll' hIsSel
    exact ⟨hOne, hOff, hCS⟩
  have hDegExists : ∀ off, off < 2 * d →
      ∃ c, 1 ≤ c ∧ AlmostConstVal (fun k => d2Deg w m k off) c := by
    intro off hoff
    rcases hCheckCanon off hoff with ⟨hOne, hOff, hCS⟩
    rcases (view3_almostConst_iff hOne hLim hm).mp hCS.1 with ⟨c, Nc, hNc⟩
    let N := max ND Nc
    have hc1 : 1 ≤ c := by
      have h1 := hNc N (Nat.le_max_right _ _)
      dsimp only at h1; rw [hOff N (Nat.le_max_left _ _)] at h1
      have h2 := (rtree4_d2Child_spec hT hm N off (by rw [hND N (Nat.le_max_left _ _), hD2d]; exact hoff)).2.2.2.2.2.2.1
      omega
    exact ⟨c, hc1, N, fun k hk => by
      have h1 := hNc k (by omega); dsimp only at h1 ⊢; rwa [hOff k (by omega)] at h1⟩
  let degVal (off : Nat) : Nat := if h : off < 2 * d then Classical.choose (hDegExists off h) else 1
  have hDegSpec : ∀ off, off < 2 * d →
      1 ≤ degVal off ∧ AlmostConstVal (fun k => d2Deg w m k off) (degVal off) := fun off hoff => by
    dsimp only [degVal]; rw [dite_eq_left hoff]; exact Classical.choose_spec (hDegExists off hoff)
  have hStepExists : ∀ i, i + 1 < d →
      ∃ tIdx : Fin M.trans.length,
        (∃ N, ∀ k, N ≤ k → w (d2ChildPos w m k (2 * i)) = .d2 (some (some tIdx))) ∧
        ((i + 2 = d ∧ (M.trans[tIdx.val]).dst = M.qAcc) ∨
         (i + 2 < d ∧ ∃ tIdx2 : Fin M.trans.length,
           (∃ N, ∀ k, N ≤ k → w (d2ChildPos w m k (2 * (i + 1))) = .d2 (some (some tIdx2))) ∧
           (M.trans[tIdx2.val]).src = (M.trans[tIdx.val]).dst)) ∧
        (M.trans[tIdx.val]).op.Step (degVal (2 * i) - 1, degVal (2 * i + 1) - 1)
          (degVal (2 * (i + 1)) - 1, degVal (2 * (i + 1) + 1) - 1) := by
    intro i hi1
    let off := 2 * i
    have hoff : off < 2 * d := by omega
    rcases hCheckCanon off hoff with ⟨hOne, hOff, hCS⟩
    dsimp only [fCheckStep, fImp, Formula.eval] at hCS
    have hOdd : ROddRel w (canonSel w m off) := ⟨hOne, fun m' hm' => by
      have hmEq : m' = m := funext fun r => selStarts_unique hm' hm r
      rw [hmEq]; exact ⟨ND, fun k hk => by dsimp only; rw [hOff k hk]; omega⟩⟩
    have hNotLast : ¬ RLastRel w (canonSel w m off) := fun hL => by
      rcases hL.2 m hm with ⟨NL, hNL⟩
      have h1 := hNL (max ND NL) (Nat.le_max_right _ _)
      dsimp only at h1; rw [hOff _ (Nat.le_max_left _ _), hND _ (Nat.le_max_left _ _)] at h1; omega
    have hEvLbl : REvConstLblRel w (canonSel w m off) :=
      (rel2_rEvConstLbl M w _).mp ((prop_imp_of_or _ _).mp hCS.2.1 ((rel2_rOdd M w _).mpr hOdd))
    rcases hEvLbl.2 m hm with ⟨lblI, NLbl, hNLbl⟩
    have hChainOp := (prop_imp_of_or _ _).mp hCS.2.2.2.2
      ⟨(rel2_rOdd M w _).mpr hOdd, fun h => hNotLast ((rel2_rLast M w _).mp h)⟩
    rcases hChainOp with ⟨hChain0, hOpDisj⟩
    have hChain := (rel2_rChain M w _).mp hChain0
    rcases hChain.2 m hm with ⟨NCh, hNCh⟩
    let k0 := max (max ND NLbl) NCh
    rcases (hNCh k0 (Nat.le_max_right _ _)).2 with ⟨tIdx, hW0, _⟩
    have hLblEq : lblI = some (some tIdx) := by
      have h1 := hNLbl k0 (by omega)
      rw [hOff k0 (by omega)] at h1 hW0
      rw [h1] at hW0; exact WordSym.d2.inj hW0
    have hAtI : ∃ N, ∀ k, N ≤ k → w (d2ChildPos w m k off) = .d2 (some (some tIdx)) :=
      ⟨max ND NLbl, fun k hk => by have h1 := hNLbl k (by omega); rwa [hOff k (by omega), hLblEq] at h1⟩
    have hChainPart : (i + 2 = d ∧ (M.trans[tIdx.val]).dst = M.qAcc) ∨
        (i + 2 < d ∧ ∃ tIdx2 : Fin M.trans.length,
          (∃ N, ∀ k, N ≤ k → w (d2ChildPos w m k (2 * (i + 1))) = .d2 (some (some tIdx2))) ∧
          (M.trans[tIdx2.val]).src = (M.trans[tIdx.val]).dst) := by
      rcases hCheckCanon (2 * (i + 1)) (by omega) with ⟨hOne2, hOff2, hCS2⟩
      dsimp only [fCheckStep, fImp, Formula.eval] at hCS2
      by_cases hlast2 : i + 2 = d
      · left
        have hLast2 : RLastRel w (canonSel w m (2 * (i + 1))) := ⟨hOne2, fun m' hm' => by
          have hmEq : m' = m := funext fun r => selStarts_unique hm' hm r
          rw [hmEq]; exact ⟨ND, fun k hk => by dsimp only; rw [hOff2 k hk, hND k hk]; omega⟩⟩
        have hAcc2 : RAccLblRel w (canonSel w m (2 * (i + 1))) :=
          (rel2_rAccLbl M w _).mp ((prop_imp_of_or _ _).mp hCS2.2.2.2.1 ((rel2_rLast M w _).mpr hLast2))
        rcases hAcc2.2 m hm with ⟨NA2, hNA2⟩
        let k1 := max (max (max ND NLbl) NCh) NA2
        rcases (hNCh k1 (by omega)).2 with ⟨tIdx1, hW1, hDst1⟩
        have htEq1 : tIdx1 = tIdx := by
          have h1 := hNLbl k1 (by omega); rw [hOff k1 (by omega)] at h1 hW1
          rw [h1, hLblEq] at hW1; exact (Option.some.inj (Option.some.inj (WordSym.d2.inj hW1))).symm
        subst htEq1
        rcases hDst1 with ⟨_, hAccDst⟩ | ⟨_, tIdx2', hW2', _⟩
        · exact ⟨hlast2, hAccDst⟩
        · have hA := hNA2 k1 (by omega); dsimp only at hA; rw [hOff2 k1 (by omega)] at hA
          rw [hOff k1 (by omega), show off + 2 = 2 * (i + 1) by omega] at hW2'
          rw [hW2'] at hA; exact nomatch hA
      · right
        have hi2 : i + 2 < d := by omega
        have hOdd2 : ROddRel w (canonSel w m (2 * (i + 1))) := ⟨hOne2, fun m' hm' => by
          have hmEq : m' = m := funext fun r => selStarts_unique hm' hm r
          rw [hmEq]; exact ⟨ND, fun k hk => by dsimp only; rw [hOff2 k hk]; omega⟩⟩
        have hEv2 := (rel2_rEvConstLbl M w _).mp ((prop_imp_of_or _ _).mp hCS2.2.1 ((rel2_rOdd M w _).mpr hOdd2))
        rcases hEv2.2 m hm with ⟨lbl2, NL2, hNL2⟩
        let k1 := max (max (max ND NLbl) NCh) NL2
        rcases (hNCh k1 (by omega)).2 with ⟨tIdx1, hW1, hDst1⟩
        have htEq1 : tIdx1 = tIdx := by
          have h1 := hNLbl k1 (by omega); rw [hOff k1 (by omega)] at h1 hW1
          rw [h1, hLblEq] at hW1; exact (Option.some.inj (Option.some.inj (WordSym.d2.inj hW1))).symm
        subst htEq1
        rcases hDst1 with ⟨hEnd1, _⟩ | ⟨_, tIdx2', hW2', hSrcEq'⟩
        · rw [hOff k1 (by omega), hND k1 (by omega)] at hEnd1; omega
        · have hL2 : lbl2 = some (some tIdx2') := by
            have h1 := hNL2 k1 (by omega); rw [hOff2 k1 (by omega)] at h1
            rw [hOff k1 (by omega), show off + 2 = 2 * (i + 1) by omega] at hW2'
            rw [h1] at hW2'; exact WordSym.d2.inj hW2'
          exact ⟨hi2, tIdx2',
            ⟨max ND NL2, fun k hk => by have h1 := hNL2 k (by omega); rwa [hOff2 k (by omega), hL2] at h1⟩,
            hSrcEq'⟩
    have hFit : ∀ k, ND ≤ k → selOffsetOf w (canonSel w m off) m k + 3 < d1Deg w m k := fun k hk => by
      rw [hOff k hk, hND k hk]; omega
    have hShiftDeg : ∀ delta (hd : off + delta < 2 * d),
        AlmostConstVal (fun k => d2Deg w m k (selOffsetOf w (canonSel w m off) m k + delta)) (degVal (off + delta)) := by
      intro delta hd
      rcases (hDegSpec (off + delta) hd).2 with ⟨Nd, hNd⟩
      exact ⟨max ND Nd, fun k hk => by dsimp only; rw [hOff k (by omega)]; exact hNd k (by omega)⟩
    have hA0 := hShiftDeg 0 (by omega)
    have hA1 := hShiftDeg 1 (by omega)
    have hA2 := hShiftDeg 2 (by omega)
    have hA3 := hShiftDeg 3 (by omega)
    have hOpEq : ∀ op, ROpRel op w (canonSel w m off) → (M.trans[tIdx.val]).op = op := fun op hOp => by
      rcases hOp.2 m hm with ⟨Nop, hNop⟩
      let k1 := max (max ND NLbl) Nop
      rcases hNop k1 (by omega) with ⟨tIdx', hW', hOp'⟩
      have h1 := hNLbl k1 (by omega); rw [hOff k1 (by omega)] at h1 hW'
      rw [h1, hLblEq] at hW'
      have htEq : tIdx = tIdx' := Option.some.inj (Option.some.inj (WordSym.d2.inj hW'))
      rw [htEq]; exact hOp'
    have hEq1_val : ∀ delta (h4 : delta < 4) (hd : off + delta < 2 * d),
        RDegEq1Rel ⟨delta, h4⟩ w (canonSel w m off) → degVal (off + delta) = 1 := by
      intro delta _ hd hE1
      rcases hE1.2 m hm with ⟨N1, hN1⟩
      rcases (hDegSpec (off + delta) hd).2 with ⟨N2, hN2⟩
      let k1 := max (max ND N1) N2
      have h1 := (hN1 k1 (by omega)).2; dsimp only at h1; rw [hOff k1 (by omega)] at h1
      have h2 := hN2 k1 (by omega); dsimp only at h2; omega
    have hGe2_cof : ∀ delta (h4 : delta < 4),
        RDegGe2Rel ⟨delta, h4⟩ w (canonSel w m off) →
        ∃ N, ∀ k, N ≤ k → 2 ≤ d2Deg w m k (selOffsetOf w (canonSel w m off) m k + delta) := by
      intro delta _ hG2
      rcases hG2.2 m hm with ⟨N1, hN1⟩
      exact ⟨N1, fun k hk => (hN1 k hk).2⟩
    have hStepPart : (M.trans[tIdx.val]).op.Step (degVal off - 1, degVal (off + 1) - 1)
        (degVal (off + 2) - 1, degVal (off + 3) - 1) := by
      have hc0 : 1 ≤ degVal off := (hDegSpec off (by omega)).1
      have hc1 : 1 ≤ degVal (off + 1) := (hDegSpec (off + 1) (by omega)).1
      have hc2 : 1 ≤ degVal (off + 2) := (hDegSpec (off + 2) (by omega)).1
      have hc3 : 1 ≤ degVal (off + 3) := (hDegSpec (off + 3) (by omega)).1
      have hA0' : AlmostConstVal (fun k => d2Deg w m k (selOffsetOf w (canonSel w m off) m k + 0)) (degVal off) := hA0
      rcases hOpDisj with ⟨hOp, ⟨hG2, h5a⟩, h4⟩ | ⟨hOp, ⟨hG2, h5b⟩, h4⟩ | ⟨hOp, ⟨hE0, hE2⟩, h4⟩ |
                          ⟨hOp, ⟨hG2, h5a⟩, h4⟩ | ⟨hOp, ⟨hG2, h5b⟩, h4⟩ | ⟨hOp, ⟨hE1, hE3⟩, h4⟩
      · rw [hOpEq .inc1 ((rel2_rOp M .inc1 w _).mp hOp)]; dsimp only [MinskyOp.Step]
        rcases hGe2_cof 2 (by decide) ((rel2_rDegGe2 M ⟨2, by decide⟩ w _).mp hG2) with ⟨NG, hNG⟩
        have hInc := (view5a_almostConst_iff false hOne hLim hm (N0 := max ND NG)
          (fun k hk => hFit k (by omega)) (fun k hk => hNG k (by omega)) hA0' hA2 hc0).mp h5a
        have hSame := (view4_almostConst_iff true hOne hLim hm hFit hA1 hA3).mp h4
        omega
      · rw [hOpEq .dec1 ((rel2_rOp M .dec1 w _).mp hOp)]; dsimp only [MinskyOp.Step]
        rcases hGe2_cof 0 (by decide) ((rel2_rDegGe2 M ⟨0, by decide⟩ w _).mp hG2) with ⟨NG, hNG⟩
        have hDec := (view5b_almostConst_iff false hOne hLim hm (N0 := max ND NG)
          (fun k hk => hFit k (by omega)) (fun k hk => hNG k (by omega)) hA0' hA2 hc2).mp h5b
        have hSame := (view4_almostConst_iff true hOne hLim hm hFit hA1 hA3).mp h4
        omega
      · rw [hOpEq .zero1 ((rel2_rOp M .zero1 w _).mp hOp)]; dsimp only [MinskyOp.Step]
        have h0 := hEq1_val 0 (by decide) (by omega) ((rel2_rDegEq1 M ⟨0, by decide⟩ w _).mp hE0)
        rw [Nat.add_zero] at h0
        have h2 := hEq1_val 2 (by decide) (by omega) ((rel2_rDegEq1 M ⟨2, by decide⟩ w _).mp hE2)
        have hSame := (view4_almostConst_iff true hOne hLim hm hFit hA1 hA3).mp h4
        omega
      · rw [hOpEq .inc2 ((rel2_rOp M .inc2 w _).mp hOp)]; dsimp only [MinskyOp.Step]
        rcases hGe2_cof 3 (by decide) ((rel2_rDegGe2 M ⟨3, by decide⟩ w _).mp hG2) with ⟨NG, hNG⟩
        have hInc := (view5a_almostConst_iff true hOne hLim hm (N0 := max ND NG)
          (fun k hk => hFit k (by omega)) (fun k hk => hNG k (by omega)) hA1 hA3 hc1).mp h5a
        have hSame := (view4_almostConst_iff false hOne hLim hm hFit hA0' hA2).mp h4
        omega
      · rw [hOpEq .dec2 ((rel2_rOp M .dec2 w _).mp hOp)]; dsimp only [MinskyOp.Step]
        rcases hGe2_cof 1 (by decide) ((rel2_rDegGe2 M ⟨1, by decide⟩ w _).mp hG2) with ⟨NG, hNG⟩
        have hDec := (view5b_almostConst_iff true hOne hLim hm (N0 := max ND NG)
          (fun k hk => hFit k (by omega)) (fun k hk => hNG k (by omega)) hA1 hA3 hc3).mp h5b
        have hSame := (view4_almostConst_iff false hOne hLim hm hFit hA0' hA2).mp h4
        omega
      · rw [hOpEq .zero2 ((rel2_rOp M .zero2 w _).mp hOp)]; dsimp only [MinskyOp.Step]
        have h1 := hEq1_val 1 (by decide) (by omega) ((rel2_rDegEq1 M ⟨1, by decide⟩ w _).mp hE1)
        have h3 := hEq1_val 3 (by decide) (by omega) ((rel2_rDegEq1 M ⟨3, by decide⟩ w _).mp hE3)
        have hSame := (view4_almostConst_iff false hOne hLim hm hFit hA0' hA2).mp h4
        omega
    exact ⟨tIdx, hAtI, hChainPart, hStepPart⟩
  let tIdxOf (i : Nat) (hi : i + 1 < d) : Fin M.trans.length := Classical.choose (hStepExists i hi)
  have htSpec := fun i (hi : i + 1 < d) => Classical.choose_spec (hStepExists i hi)
  let stateAt (i : Nat) : Nat :=
    if hi : i + 1 < d then (M.trans[(tIdxOf i hi).val]).src else M.qAcc
  let run : List (Nat × Nat × Nat) :=
    (List.finRange d).map fun i => (stateAt i.val, degVal (2 * i.val) - 1, degVal (2 * i.val + 1) - 1)
  refine ⟨run, by simp [run]; omega, fun _ => ?_, fun _ => ?_, fun j hj => ?_⟩
  · rcases hCheckCanon 0 (by omega) with ⟨hOne0, hOff0, hCS0⟩
    dsimp only [fCheckStep, fImp, Formula.eval] at hCS0
    have hFirst : RFirstRel w (canonSel w m 0) := ⟨hOne0, fun m' hm' => by
      have hmEq : m' = m := funext fun r => selStarts_unique hm' hm r
      rw [hmEq]; exact ⟨ND, fun k hk => hOff0 k hk⟩⟩
    rcases (prop_imp_of_or _ _).mp hCS0.2.2.1 ((rel2_rFirst M w _).mpr hFirst) with ⟨hInitL0, hE00, hE10⟩
    have hInitL := (rel2_rInitLbl M w _).mp hInitL0
    have hE0 := (rel2_rDegEq1 M ⟨0, by decide⟩ w _).mp hE00
    have hE1 := (rel2_rDegEq1 M ⟨1, by decide⟩ w _).mp hE10
    rcases hInitL.2 m hm with ⟨N1, hN1⟩
    rcases (htSpec 0 (by omega)).1 with ⟨N2, hN2⟩
    let k1 := max (max ND N1) N2
    rcases hN1 k1 (by omega) with ⟨t0, hW0, hSrc0⟩
    have hW2 := hN2 k1 (by omega)
    rw [hOff0 k1 (by omega)] at hW0; rw [hW2] at hW0
    have htEq : tIdxOf 0 (by omega) = t0 := Option.some.inj (Option.some.inj (WordSym.d2.inj hW0))
    have hD0 : degVal 0 = 1 := by
      rcases hE0.2 m hm with ⟨NE, hNE⟩; rcases (hDegSpec 0 (by omega)).2 with ⟨Nd, hNd⟩
      let k2 := max (max ND NE) Nd
      have h1 := (hNE k2 (by omega)).2; dsimp only at h1; rw [hOff0 k2 (by omega), Nat.zero_add] at h1
      have h2 := hNd k2 (by omega); dsimp only at h2; omega
    have hD1 : degVal 1 = 1 := by
      rcases hE1.2 m hm with ⟨NE, hNE⟩; rcases (hDegSpec 1 (by omega)).2 with ⟨Nd, hNd⟩
      let k2 := max (max ND NE) Nd
      have h1 := (hNE k2 (by omega)).2; dsimp only at h1; rw [hOff0 k2 (by omega), Nat.zero_add] at h1
      have h2 := hNd k2 (by omega); dsimp only at h2; omega
    simp only [run, List.getElem_map, List.getElem_finRange, Fin.val_cast, stateAt,
      dite_eq_left (show 0 + 1 < d by omega), congrArg Fin.val htEq, hSrc0, hD0, hD1]
  · simp only [run, List.getElem_map, List.getElem_finRange, Fin.val_cast, List.length_map, List.length_finRange,
      stateAt, dite_eq_right (show ¬ (d - 1 + 1 < d) by omega)]
  · have hj' : j + 1 < d := by simpa [run] using hj
    refine ⟨tIdxOf j hj', ?_, ?_, ?_⟩
    · simp only [run, List.getElem_map, List.getElem_finRange, Fin.val_cast, stateAt, dite_eq_left hj']
    · simp only [run, List.getElem_map, List.getElem_finRange, Fin.val_cast, stateAt]
      rcases (htSpec j hj').2.1 with ⟨hEnd, hAccDst⟩ | ⟨hj2, tIdx2, ⟨N2, hN2⟩, hSrcEq⟩
      · rw [dite_eq_right (by omega : ¬ (j + 1 + 1 < d))]; exact hAccDst.symm
      · rw [dite_eq_left (by omega : j + 1 + 1 < d)]
        rcases (htSpec (j + 1) (by omega)).1 with ⟨N1, hN1⟩
        let k1 := max N1 N2
        have h1 := hN1 k1 (Nat.le_max_left _ _)
        have h2 := hN2 k1 (Nat.le_max_right _ _)
        rw [h1] at h2
        have htEq : tIdxOf (j + 1) (by omega) = tIdx2 := Option.some.inj (Option.some.inj (WordSym.d2.inj h2))
        have hval : (tIdxOf (j + 1) (by omega)).val = tIdx2.val := congrArg Fin.val htEq
        simp only [hval]; exact hSrcEq
    · simpa [run] using (htSpec j hj').2.2

/-- **Flagship Theorem (`Proposition 28` / `Theorem 8(2)` — Fixed `Σ_8[∃, ∃^ram]` Undecidability)**:
    For every 2-counter Minsky machine `M` (with `qInit ≠ qAcc`), `M` halts if and only if the
    machine-independent fixed `Σ_8[∃, ∃^ram]` sentence `phiUndec` holds in `minskyStruct M`! -/
theorem prop28_minsky_iff_phiUndec (M : MinskyMachine) (hNe : M.qInit ≠ M.qAcc) :
    M.Halts ↔ phiUndec.eval (minskyStruct M) Fin.elim0 :=
  ⟨prop28_completeness M hNe, prop28_soundness M⟩

/-- **Flagship Theorem (`Proposition 28` / `Theorem 8(2)` — Fixed Pure `Σ_8[∃^ram]` Undecidability)**:
    On the padded structure `S(P_M)^{𝔠} = padStruct (minskyStruct M) _` (with padding `{0,1}^ω`),
    `M` halts if and only if the machine-independent fixed pure `Σ_8[∃^ram]` sentence `phiUndecPure` holds! -/
theorem prop28_pure_ramsey_iff (M : MinskyMachine) (hNe : M.qInit ≠ M.qAcc) :
    M.Halts ↔
      phiUndecPure.eval (padStruct (minskyStruct M) (⟨fun _ => false⟩ : Nonempty (Nat → Bool))) Fin.elim0 := by
  have hInfC : InfiniteUniverse (Nat → Bool) :=
    ⟨fun n k => decide (k = n), fun a b hab => by
      have h := congrFun hab a; simp at h; exact h⟩
  have hPad := pad_irreflRamsey_iff (minskyStruct M) hInfC phiUndec (phiUndec_irreflRamsey M) Fin.elim0
  have hElim : (fun i : Fin 0 => ((Fin.elim0 i : OmegaWord M × (Nat → Bool))).1) = Fin.elim0 :=
    funext fun i => i.elim0
  rw [hElim] at hPad
  exact (prop28_minsky_iff_phiUndec M hNe).trans hPad.symm

/-! ## 7. Explicit Unambiguous Lookahead Automata for Views `4_b` (9 States) and `5a_b/5b_b` (5 States) -/

/-! ### 7.1 Explicit 9-State Unambiguous Lookahead Automaton for `isOffsetD2` & Views `4_1, 4_2` -/

/-- Exact 9-state lookahead tracker for Views `4_1, 4_2, 5a_b, 5b_b` (Appendix B.2 item 4):
    `preX` before `X[t] = 1`; `good0..good3, goodPast` when `≥ 3` right `.d2` siblings follow `X`;
    `bad0..bad2` when `< 3` right `.d2` siblings follow `X`. -/
inductive View4State where
  | preX
  | good0 | good1 | good2 | good3 | goodPast
  | bad0  | bad1  | bad2
  deriving DecidableEq

def view4StateList : List View4State :=
  [.preX, .good0, .good1, .good2, .good3, .goodPast, .bad0, .bad1, .bad2]

theorem view4StateList_length : view4StateList.length = 9 := rfl

theorem view4StateList_nodup : view4StateList.Nodup := by decide

theorem view4StateList_complete (st : View4State) : st ∈ view4StateList := by
  cases st <;> simp [view4StateList]

def View4State.ofOff : Fin 4 → View4State
  | ⟨0, _⟩ => .good0
  | ⟨1, _⟩ => .good1
  | ⟨2, _⟩ => .good2
  | ⟨3, _⟩ => .good3

/-- Nondeterministic 9-state lookahead transition relation `View4Step st (w t) (X t) st'`.
    - On `.d1`: discharges lookahead (`good0/1/2` blocked; `good3/goodPast/bad0/1/2/preX → preX`).
    - On `.d2` with `X = true`: guesses `good0` (`sel + 3 < d1Deg`) or `bad0` (`sel + 3 ≥ d1Deg`).
    - On `.d2` with `X = false`: advances offset (`bad2` blocked!).
    - On `.d3` / `.d4`: stays in current state. -/
def View4Step {M : MinskyMachine} (st : View4State) (sym : WordSym M) (xBit : Bool) (st' : View4State) : Prop :=
  match sym with
  | .d1 =>
    xBit = false ∧
    (st = .preX ∨ st = .good3 ∨ st = .goodPast ∨ st = .bad0 ∨ st = .bad1 ∨ st = .bad2) ∧
    st' = .preX
  | .d2 _ =>
    if xBit = true then
      st = .preX ∧ (st' = .good0 ∨ st' = .bad0)
    else
      (st = .preX ∧ st' = .preX) ∨
      (st = .good0 ∧ st' = .good1) ∨
      (st = .good1 ∧ st' = .good2) ∨
      (st = .good2 ∧ st' = .good3) ∨
      (st = .good3 ∧ st' = .goodPast) ∨
      (st = .goodPast ∧ st' = .goodPast) ∨
      (st = .bad0 ∧ st' = .bad1) ∨
      (st = .bad1 ∧ st' = .bad2)
  | .d3 | .d4 => xBit = false ∧ st' = st
  | .bit _ => False

/-- A valid infinite run of the 9-state lookahead automaton on `(w, X)`. -/
def View4Run {M : MinskyMachine} (w X : OmegaWord M) (ρ : Nat → View4State) : Prop :=
  ρ 0 = .preX ∧ ∀ t, View4Step (ρ t) (w t) (toBoolWord X t) (ρ (t + 1))

/-- Local state-readout of `(M_{4_b}, D_{4_b}, L_{4_b})` from the 9-state run `ρ`. -/
def view4StateActive (b : Bool) (st : View4State) : Bool :=
  if b then (st == .good1 || st == .good3) else (st == .good0 || st == .good2)

/-- Helper locating any position `t` of an `RTree4` word inside either a `.d1` root `m k`
    or a unique `.d2` child interval `[d2ChildPos k j, d2ChildEnd k j)`. -/
theorem rtree4_pos_locate {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hT : RTree4 w) (hm : SelStarts (fun s => isD1 (w s)) m) (t : Nat) :
    (∃ k, t = m k) ∨
    (∃ k j, j < d1Deg w m k ∧ d2ChildPos w m k j ≤ t ∧ t < d2ChildEnd w m k j) := by
  have hm0 := rtree4_m0 hT hm
  rcases selStarts_block_of_ge hm t (by omega) with ⟨k, hk1, hk2⟩
  by_cases hEq : t = m k
  · exact Or.inl ⟨k, hEq⟩
  · right
    have hd1 : w (m k) = .d1 := by
      have h := (hm.2 (m k)).mpr ⟨k, rfl⟩
      cases hw : w (m k) <;> simp [hw, isD1] at h ⊢
    have hfirstD2 : isD2 (w (m k + 1)) = true := (hT.2.2.2.1 (m k)).1 hd1
    have hdegPos : 0 < d1Deg w m k := by
      rcases hT.2.2.2.2 with ⟨m', hm', hblk⟩
      have hmEq := selStarts_unique hm hm'
      have h4 := (hblk k).1
      rw [← hmEq k, ← hmEq (k + 1)] at h4
      dsimp only [d1Deg]; omega
    have hpos0 : d2ChildPos w m k 0 = m k + 1 := by
      have hsp0 := rtree4_d2Child_spec hT hm k 0 hdegPos
      have hle : d2ChildPos w m k 0 ≤ m k + 1 := by
        rcases exists_nthTrueLen_of_true (fun s => isD2 (w s)) (m (k + 1) - m k) (m k) (m k + 1)
          (by omega) (by have := hsp0.1; omega) hfirstD2 with ⟨j0, hj0, hEq0⟩
        by_cases hj : j0 = 0
        · rw [← hEq0, hj]; exact Nat.le_refl _
        · have := nthTrueLen_strictMono (fun s => isD2 (w s)) (m k) (m (k + 1) - m k) (Nat.pos_of_ne_zero hj) hj0
          dsimp only [d2ChildPos, d2Pos]; omega
      omega
    -- Pick the largest `j < d1Deg w m k` with `d2ChildPos w m k j ≤ t`.
    have hexJ : ∀ d, d ≤ d1Deg w m k → 0 < d →
        d2ChildPos w m k 0 ≤ t →
        ∃ j, j < d ∧ d2ChildPos w m k j ≤ t ∧
          (∀ j', j < j' → j' < d → t < d2ChildPos w m k j') := by
      intro d
      induction d with
      | zero => intro _ hpos; omega
      | succ d' ih =>
        intro hdLe _ h0
        cases d' with
        | zero => exact ⟨0, by omega, h0, fun j' h1 h2 => by omega⟩
        | succ d'' =>
          by_cases hlast : d2ChildPos w m k (d'' + 1) ≤ t
          · exact ⟨d'' + 1, by omega, hlast, fun j' h1 h2 => by omega⟩
          · rcases ih (by omega) (by omega) h0 with ⟨j, hjLt, hjLe, hjMax⟩
            refine ⟨j, by omega, hjLe, fun j' h1 h2 => ?_⟩
            by_cases he : j' = d'' + 1
            · rw [he]; omega
            · exact hjMax j' h1 (by omega)
    rcases hexJ (d1Deg w m k) (Nat.le_refl _) hdegPos (by omega) with ⟨j, hjLt, hjLe, hjMax⟩
    refine ⟨k, j, hjLt, hjLe, ?_⟩
    dsimp only [d2ChildEnd, d2End]
    by_cases hj1 : j + 1 < countTrue (fun t => isD2 (w t)) (m k) (m (k + 1))
    · rw [ite_eq_left hj1]
      exact hjMax (j + 1) (Nat.lt_succ_self j) hj1
    · rw [ite_eq_right hj1]; exact hk2

/-- Helper: canonical 9-state assignment for a valid `(w, X)` at each `(k, j)`. -/
def view4CanonAt (deg sel j : Nat) : View4State :=
  if j < sel then .preX
  else if sel + 3 < deg then
    match j - sel with
    | 0 => .good0
    | 1 => .good1
    | 2 => .good2
    | 3 => .good3
    | _ => .goodPast
  else
    match j - sel with
    | 0 => .bad0
    | 1 => .bad1
    | _ => .bad2

/-- **Unambiguity & Exactness of the 9-State Lookahead Automaton (Appendix B.2, Item 4)**:
    For every `(w, X)` satisfying `ROneD2 w X`, the 9-state automaton has a UNIQUE valid run `ρ`,
    which exactly tracks `isOffsetD2 w X off` at every position `t` and yields all 3 markers
    `(M_{4_b}, D_{4_b}, L_{4_b})` as a purely local state readout! -/
theorem view4Aut_unique_and_exact {M : MinskyMachine} {w X : OmegaWord M}
    (hOne : ROneD2 w X) :
    ∃ ρ : Nat → View4State,
      View4Run w X ρ ∧
      (∀ ρ', View4Run w X ρ' → ρ' = ρ) ∧
      (∀ (off : Fin 4) (t : Nat),
        isOffsetD2 w X off t = true ↔ isD2 (w t) = true ∧ ρ (t + 1) = View4State.ofOff off) ∧
      (∀ (b : Bool) (t : Nat),
        let vm := viewMarkers (.v4 b) w X
        vm.1 t = (isD2 (w t) && view4StateActive b (ρ (t + 1))) ∧
        vm.2.1 t = (isD3 (w t) && view4StateActive b (ρ (t + 1))) ∧
        vm.2.2 t = (isD4 (w t) && view4StateActive b (ρ (t + 1)))) := by
  have hT := hOne.1
  rcases hT.2.2.2.2 with ⟨m, hm, hblk⟩
  have hm0 := rtree4_m0 hT hm
  -- Helper: given any `View4Run w X ρ`, `ρ` is constant on `(d2ChildPos k j, d2ChildEnd k j]`.
  have hConstChild : ∀ (ρ : Nat → View4State), View4Run w X ρ →
      ∀ k j, j < d1Deg w m k →
        ∀ t, d2ChildPos w m k j < t → t ≤ d2ChildEnd w m k j →
          ρ t = ρ (d2ChildPos w m k j + 1) := by
    intro ρ hRun k j hj t
    induction t with
    | zero => intro h1 _; omega
    | succ t' ih =>
      intro h1 h2
      by_cases hEq : t' = d2ChildPos w m k j
      · rw [hEq]
      · have hsp := rtree4_d2Child_spec hT hm k j hj
        have hno12 := hsp.2.2.2.2.1 t' (by omega) (by omega)
        have htree := hT.1 t'
        have hstep := hRun.2 t'
        have hprev := ih (by omega) (by omega)
        rw [← hprev]
        cases hw : w t' with
        | d1 => simp [hw, isD1] at hno12
        | d2 _ => simp [hw, isD2] at hno12
        | d3 => rw [hw] at hstep; exact hstep.2
        | d4 => rw [hw] at hstep; exact hstep.2
        | bit _ => simp [hw, isTreeSym] at htree
  -- Helper: for any `j + 1 < d1Deg`, `d2ChildEnd w m k j = d2ChildPos w m k (j + 1)`.
  have hEndNext : ∀ k j, j + 1 < d1Deg w m k → d2ChildEnd w m k j = d2ChildPos w m k (j + 1) := by
    intro k j hj1; dsimp only [d2ChildEnd, d2End, d1Deg] at hj1 ⊢; rw [ite_eq_left hj1]; rfl
  have hEndLast : ∀ k, 0 < d1Deg w m k → d2ChildEnd w m k (d1Deg w m k - 1) = m (k + 1) := by
    intro k hpos; dsimp only [d2ChildEnd, d2End]
    have hne : ¬ (d1Deg w m k - 1 + 1 < countTrue (fun t => isD2 (w t)) (m k) (m (k + 1))) := by
      dsimp only [d1Deg] at hpos ⊢; omega
    rw [ite_eq_right hne]
  have hFirstPos : ∀ k, d2ChildPos w m k 0 = m k + 1 := by
    intro k
    have h4 := (hblk k).1
    have hdegPos : 0 < d1Deg w m k := by dsimp only [d1Deg]; omega
    have hsp0 := rtree4_d2Child_spec hT hm k 0 hdegPos
    have hd1 : w (m k) = .d1 := by
      have h := (hm.2 (m k)).mpr ⟨k, rfl⟩
      cases hw : w (m k) <;> simp [hw, isD1] at h ⊢
    have hfirstD2 : isD2 (w (m k + 1)) = true := (hT.2.2.2.1 (m k)).1 hd1
    rcases exists_nthTrueLen_of_true (fun s => isD2 (w s)) (m (k + 1) - m k) (m k) (m k + 1)
      (by omega) (by have := hsp0.1; omega) hfirstD2 with ⟨j0, hj0, hEq0⟩
    have hle : d2ChildPos w m k 0 ≤ m k + 1 := by
      by_cases hj : j0 = 0
      · rw [← hEq0, hj]; exact Nat.le_refl _
      · have := nthTrueLen_strictMono (fun s => isD2 (w s)) (m k) (m (k + 1) - m k) (Nat.pos_of_ne_zero hj) hj0
        dsimp only [d2ChildPos, d2Pos]; omega
    omega
  -- Define the explicit canonical run `ρCanon`!
  let ρCanon : Nat → View4State := fun t =>
    match t with
    | 0 => .preX
    | s + 1 =>
      if h : ∃ k j, j < d1Deg w m k ∧ d2ChildPos w m k j ≤ s ∧ s < d2ChildEnd w m k j then
        let k := Classical.choose h
        let j := Classical.choose (Classical.choose_spec h)
        view4CanonAt (d1Deg w m k) (selOffsetOf w X m k) j
      else .preX
  have hCanon_d1 : ∀ k, ρCanon (m k + 1) = .preX := by
    intro k; dsimp only [ρCanon]
    have hno : ¬ ∃ k' j', j' < d1Deg w m k' ∧ d2ChildPos w m k' j' ≤ m k ∧ m k < d2ChildEnd w m k' j' := by
      rintro ⟨k', j', hj', h1, h2⟩
      have hsp := rtree4_d2Child_spec hT hm k' j' hj'
      rcases Nat.lt_trichotomy k' k with hlt | heq | hgt
      · have := selStarts_mono hm (k' + 1) k (by omega); omega
      · subst heq; omega
      · have := selStarts_strictMono hm k k' hgt; omega
    rw [dite_eq_right hno]
  have hCanon_child : ∀ k j, j < d1Deg w m k →
      ∀ s, d2ChildPos w m k j ≤ s → s < d2ChildEnd w m k j →
        ρCanon (s + 1) = view4CanonAt (d1Deg w m k) (selOffsetOf w X m k) j := by
    intro k j hj s hs1 hs2
    have hex : ∃ k' j', j' < d1Deg w m k' ∧ d2ChildPos w m k' j' ≤ s ∧ s < d2ChildEnd w m k' j' :=
      ⟨k, j, hj, hs1, hs2⟩
    dsimp only [ρCanon]; rw [dite_eq_left hex]
    let k' := Classical.choose hex
    let j' := Classical.choose (Classical.choose_spec hex)
    have hsp' := Classical.choose_spec (Classical.choose_spec hex)
    have h1 := rtree4_d2Child_spec hT hm k j hj
    have h2 := rtree4_d2Child_spec hT hm k' j' hsp'.1
    have hlat1 := h1.2.2.2.2.2.2.2 s hs1 hs2
    have hlat2 := h2.2.2.2.2.2.2.2 s hsp'.2.1 hsp'.2.2
    have hpEq : d2ChildPos w m k' j' = d2ChildPos w m k j := Option.some.inj (hlat2.symm.trans hlat1)
    have ⟨hkEq, hjEq⟩ := rtree4_d2ChildPos_inj hT hm hsp'.1 hj hpEq
    exact (show ∀ a b, a = k → b = j →
      view4CanonAt (d1Deg w m a) (selOffsetOf w X m a) b =
        view4CanonAt (d1Deg w m k) (selOffsetOf w X m k) j by rintro _ _ rfl rfl; rfl) k' j' hkEq hjEq
  -- 1. Prove `View4Run w X ρCanon`!
  have hCanonRun : View4Run w X ρCanon := by
    refine ⟨rfl, fun t => ?_⟩
    rcases rtree4_pos_locate hT hm t with ⟨k, rfl⟩ | ⟨k, j, hj, hs1, hs2⟩
    · -- `t = m k` (`.d1`)
      have hd1 : w (m k) = .d1 := by
        have h := (hm.2 (m k)).mpr ⟨k, rfl⟩
        cases hw : w (m k) <;> simp [hw, isD1] at h ⊢
      have hnx : toBoolWord X (m k) = false := by
        cases hx : toBoolWord X (m k)
        · rfl
        · have := hOne.2.2.1 (m k) hx; rw [hd1] at this; exact nomatch this
      rw [hd1, hnx, hCanon_d1 k]
      dsimp only [View4Step]
      refine ⟨rfl, ?_, rfl⟩
      cases k with
      | zero => rw [hm0]; exact Or.inl rfl
      | succ k' =>
        have h4 := (hblk k').1
        have hdegPos : 0 < d1Deg w m k' := by dsimp only [d1Deg]; omega
        have hlast := hEndLast k' hdegPos
        have hspLast := rtree4_d2Child_spec hT hm k' (d1Deg w m k' - 1) (by omega)
        have hgt0 : 0 < m (k' + 1) := by have := hspLast.1; omega
        have hpred : ρCanon (m (k' + 1)) = view4CanonAt (d1Deg w m k') (selOffsetOf w X m k') (d1Deg w m k' - 1) := by
          have := hCanon_child k' (d1Deg w m k' - 1) (by omega) (m (k' + 1) - 1) (by omega) (by omega)
          rwa [show m (k' + 1) - 1 + 1 = m (k' + 1) by omega] at this
        rw [hpred]
        have hselLt := (selOffsetOf_spec hOne hm k').1
        dsimp only [view4CanonAt]
        rw [ite_eq_right (by omega : ¬ (d1Deg w m k' - 1 < selOffsetOf w X m k'))]
        by_cases hgood : selOffsetOf w X m k' + 3 < d1Deg w m k'
        · rw [ite_eq_left hgood]
          have hge3 : 3 ≤ d1Deg w m k' - 1 - selOffsetOf w X m k' := by omega
          rcases (show d1Deg w m k' - 1 - selOffsetOf w X m k' = 3 ∨
              4 ≤ d1Deg w m k' - 1 - selOffsetOf w X m k' by omega) with h3 | h4'
          · rw [h3]; exact Or.inr (Or.inl rfl)
          · match hm4 : d1Deg w m k' - 1 - selOffsetOf w X m k' with
            | 0 | 1 | 2 | 3 => omega
            | _ + 4 => exact Or.inr (Or.inr (Or.inl rfl))
        · rw [ite_eq_right hgood]
          match d1Deg w m k' - 1 - selOffsetOf w X m k' with
          | 0 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          | _ + 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · -- `t ∈ [d2ChildPos k j, d2ChildEnd k j)`
      have hsp := rtree4_d2Child_spec hT hm k j hj
      have hsel := selOffsetOf_spec hOne hm k
      by_cases hAt : t = d2ChildPos w m k j
      · subst hAt
        have hD2 := hsp.2.2.2.1
        have hprev : ρCanon (d2ChildPos w m k j) =
            if j = 0 then .preX else view4CanonAt (d1Deg w m k) (selOffsetOf w X m k) (j - 1) := by
          cases j with
          | zero => rw [hFirstPos k, hCanon_d1 k]; rfl
          | succ j' =>
            have hprevEnd := hEndNext k j' hj
            have hspPrev := rtree4_d2Child_spec hT hm k j' (by omega)
            have hgt0 : 0 < d2ChildPos w m k (j' + 1) := by omega
            have := hCanon_child k j' (by omega) (d2ChildPos w m k (j' + 1) - 1) (by omega) (by omega)
            rwa [show d2ChildPos w m k (j' + 1) - 1 + 1 = d2ChildPos w m k (j' + 1) by omega] at this
        rw [hCanon_child k j hj (d2ChildPos w m k j) (Nat.le_refl _) hsp.2.1, hprev]
        cases hw : w (d2ChildPos w m k j) <;> simp [hw, isD2] at hD2
        dsimp only [View4Step]
        by_cases hSelEq : j = selOffsetOf w X m k
        · subst hSelEq
          rw [hsel.2.1]; simp only [↓reduceIte]
          constructor
          · cases h0 : selOffsetOf w X m k with
            | zero => rfl
            | succ s' =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, view4CanonAt]
              rw [ite_eq_left (by omega)]
          · dsimp only [view4CanonAt]
            rw [ite_eq_right (Nat.lt_irrefl _)]
            by_cases hgood : selOffsetOf w X m k + 3 < d1Deg w m k
            · rw [ite_eq_left hgood, Nat.sub_self]; exact Or.inl rfl
            · rw [ite_eq_right hgood, Nat.sub_self]; exact Or.inr rfl
        · have hXfalse : toBoolWord X (d2ChildPos w m k j) = false := by
            cases hx : toBoolWord X (d2ChildPos w m k j)
            · rfl
            · have hposEq := hsel.2.2.1 (d2ChildPos w m k j) (by omega) (by omega) hx
              exact absurd (rtree4_d2ChildPos_inj hT hm hj hsel.1 hposEq).2 hSelEq
          rw [hXfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hltSel : j < selOffsetOf w X m k
          · have hcur : view4CanonAt (d1Deg w m k) (selOffsetOf w X m k) j = .preX := by
              dsimp only [view4CanonAt]; rw [ite_eq_left hltSel]
            rw [hcur]
            cases j with
            | zero => exact Or.inl ⟨rfl, rfl⟩
            | succ j' =>
              have hprevPre : (if j' + 1 = 0 then View4State.preX else view4CanonAt (d1Deg w m k) (selOffsetOf w X m k) (j' + 1 - 1)) = .preX := by
                simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, view4CanonAt]
                rw [ite_eq_left (by omega)]
              rw [hprevPre]; exact Or.inl ⟨rfl, rfl⟩
          · have hgtSel : selOffsetOf w X m k < j := by omega
            have hjNe0 : j ≠ 0 := by omega
            rw [ite_eq_right hjNe0]
            dsimp only [view4CanonAt]
            rw [ite_eq_right (by omega : ¬ (j < selOffsetOf w X m k)),
                ite_eq_right (by omega : ¬ (j - 1 < selOffsetOf w X m k))]
            by_cases hgood : selOffsetOf w X m k + 3 < d1Deg w m k
            · rw [ite_eq_left hgood, ite_eq_left hgood]
              have hd : j - selOffsetOf w X m k = (j - 1 - selOffsetOf w X m k) + 1 := by omega
              rw [hd]
              match j - 1 - selOffsetOf w X m k with
              | 0 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              | 1 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              | 2 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              | 3 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
              | _ + 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
            · rw [ite_eq_right hgood, ite_eq_right hgood]
              have hle2 : j - selOffsetOf w X m k ≤ 2 := by omega
              have hd : j - selOffsetOf w X m k = (j - 1 - selOffsetOf w X m k) + 1 := by omega
              rw [hd]
              match hm2 : j - 1 - selOffsetOf w X m k with
              | 0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
              | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
              | _ + 2 => omega
      · -- `d2ChildPos k j < t < d2ChildEnd k j` (`.d3` or `.d4`)
        have hno12 := hsp.2.2.2.2.1 t (by omega) hs2
        have htree := hT.1 t
        have hnx : toBoolWord X t = false := by
          cases hx : toBoolWord X t
          · rfl
          · have := hOne.2.2.1 t hx; rw [hno12.2] at this; exact nomatch this
        have hprev := hCanon_child k j hj (t - 1) (by omega) (by omega)
        rw [show t - 1 + 1 = t by omega] at hprev
        rw [hCanon_child k j hj t hs1 hs2, hprev, hnx]
        cases hw : w t with
        | d1 => simp [hw, isD1] at hno12
        | d2 _ => simp [hw, isD2] at hno12
        | d3 => exact ⟨rfl, rfl⟩
        | d4 => exact ⟨rfl, rfl⟩
        | bit _ => simp [hw, isTreeSym] at htree
  -- 2. Prove UNIQUENESS: ANY `View4Run w X ρ'` must equal `ρCanon`!
  have hUniq : ∀ ρ', View4Run w X ρ' → ρ' = ρCanon := by
    intro ρ' hRun'
    -- First show `ρ' (m k + 1) = .preX` for all `k` (immediate from `.d1` transition).
    have hD1' : ∀ k, ρ' (m k + 1) = .preX := fun k => by
      have hd1 : w (m k) = .d1 := by
        have h := (hm.2 (m k)).mpr ⟨k, rfl⟩
        cases hw : w (m k) <;> simp [hw, isD1] at h ⊢
      have hstep := hRun'.2 (m k); rw [hd1] at hstep; exact hstep.2.2
    -- Prove inside each depth-1 block `k`, `ρ' (d2ChildPos k j + 1) = view4CanonAt ... j` for all `j < d1Deg`!
    have hBlock' : ∀ k j, j < d1Deg w m k →
        ρ' (d2ChildPos w m k j + 1) = view4CanonAt (d1Deg w m k) (selOffsetOf w X m k) j := by
      intro k
      have hsel := selOffsetOf_spec hOne hm k
      -- Step A: `j < sel` stays `.preX` by induction on `j`.
      have hPre' : ∀ j, j < selOffsetOf w X m k → ρ' (d2ChildPos w m k j + 1) = .preX := by
        intro j
        induction j with
        | zero =>
          intro hlt
          have hstep := hRun'.2 (d2ChildPos w m k 0)
          have hsp0 := rtree4_d2Child_spec hT hm k 0 (by omega)
          have hX0 : toBoolWord X (d2ChildPos w m k 0) = false := by
            cases hx : toBoolWord X (d2ChildPos w m k 0); rfl
            have := hsel.2.2.1 _ (by omega) (by omega) hx
            have := (rtree4_d2ChildPos_inj hT hm (by omega) hsel.1 this).2; omega
          have h0 : ρ' (d2ChildPos w m k 0) = .preX := by rw [hFirstPos k]; exact hD1' k
          rw [h0, hX0] at hstep
          cases hw : w (d2ChildPos w m k 0) <;> simp [hw, isD2] at hsp0
          rw [hw] at hstep; simp [View4Step] at hstep; exact hstep
        | succ j' ih =>
          intro hlt
          have hprev := ih (by omega)
          have hsp := rtree4_d2Child_spec hT hm k (j' + 1) (by omega)
          have hX : toBoolWord X (d2ChildPos w m k (j' + 1)) = false := by
            cases hx : toBoolWord X (d2ChildPos w m k (j' + 1)); rfl
            have := hsel.2.2.1 _ (by omega) (by omega) hx
            have := (rtree4_d2ChildPos_inj hT hm (by omega) hsel.1 this).2; omega
          have hEqPrev : ρ' (d2ChildPos w m k (j' + 1)) = .preX := by
            rw [← hEndNext k j' (by omega), hConstChild ρ' hRun' k j' (by omega) _ (by have := (rtree4_d2Child_spec hT hm k j' (by omega)).2.1; omega) (Nat.le_refl _), hprev]
          have hstep := hRun'.2 (d2ChildPos w m k (j' + 1))
          rw [hEqPrev, hX] at hstep
          cases hw : w (d2ChildPos w m k (j' + 1)) <;> simp [hw, isD2] at hsp
          rw [hw] at hstep; simp [View4Step] at hstep; exact hstep
      -- Helper stepping one `.d2` child with `X = false` after `sel`.
      have hStepAfter : ∀ j, selOffsetOf w X m k < j → j < d1Deg w m k →
          let prev := ρ' (d2ChildPos w m k (j - 1) + 1)
          let cur := ρ' (d2ChildPos w m k j + 1)
          (prev = .good0 ∧ cur = .good1) ∨ (prev = .good1 ∧ cur = .good2) ∨
          (prev = .good2 ∧ cur = .good3) ∨ (prev = .good3 ∧ cur = .goodPast) ∨
          (prev = .goodPast ∧ cur = .goodPast) ∨
          (prev = .bad0 ∧ cur = .bad1) ∨ (prev = .bad1 ∧ cur = .bad2) ∨
          (prev = .preX ∧ cur = .preX) := by
        intro j hgt hj
        have hsp := rtree4_d2Child_spec hT hm k j hj
        have hX : toBoolWord X (d2ChildPos w m k j) = false := by
          cases hx : toBoolWord X (d2ChildPos w m k j); rfl
          have := hsel.2.2.1 _ (by omega) (by omega) hx
          have := (rtree4_d2ChildPos_inj hT hm hj hsel.1 this).2; omega
        have hprevEq : ρ' (d2ChildPos w m k j) = ρ' (d2ChildPos w m k (j - 1) + 1) := by
          have hj1 : (j - 1) + 1 = j := by omega
          have hEnd := hEndNext k (j - 1) (by omega)
          rw [hj1] at hEnd
          rw [← hEnd]
          exact hConstChild ρ' hRun' k (j - 1) (by omega) _ (by have := (rtree4_d2Child_spec hT hm k (j - 1) (by omega)).2.1; omega) (Nat.le_refl _)
        have hstep := hRun'.2 (d2ChildPos w m k j)
        rw [hprevEq, hX] at hstep
        cases hw : w (d2ChildPos w m k j) <;> simp [hw, isD2] at hsp
        rw [hw] at hstep
        dsimp only [View4Step] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        rcases hstep with h | h | h | h | h | h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      -- Step B: At `j = sel`, `ρ' (d2ChildPos sel + 1)` is `.good0` or `.bad0`.
      have hAtSel : ρ' (d2ChildPos w m k (selOffsetOf w X m k) + 1) = .good0 ∨
          ρ' (d2ChildPos w m k (selOffsetOf w X m k) + 1) = .bad0 := by
        have hsp := rtree4_d2Child_spec hT hm k (selOffsetOf w X m k) hsel.1
        have hstep := hRun'.2 (d2ChildPos w m k (selOffsetOf w X m k))
        rw [hsel.2.1] at hstep
        cases hw : w (d2ChildPos w m k (selOffsetOf w X m k)) <;> simp [hw, isD2] at hsp
        rw [hw] at hstep; dsimp only [View4Step] at hstep; simp only [↓reduceIte] at hstep
        exact hstep.2
      -- Step C: Propagation of `.good0` vs `.bad0` across `sel + d`!
      have hPropGood : ρ' (d2ChildPos w m k (selOffsetOf w X m k) + 1) = .good0 →
          ∀ d, selOffsetOf w X m k + d < d1Deg w m k →
            ρ' (d2ChildPos w m k (selOffsetOf w X m k + d) + 1) =
              match d with | 0 => .good0 | 1 => .good1 | 2 => .good2 | 3 => .good3 | _ => .goodPast := by
        intro h0 d
        induction d with
        | zero => intro _; simpa using h0
        | succ d' ih =>
          intro hlt
          have hp := ih (by omega)
          have hst := hStepAfter (selOffsetOf w X m k + (d' + 1)) (by omega) hlt
          rw [show selOffsetOf w X m k + (d' + 1) - 1 = selOffsetOf w X m k + d' by omega, hp] at hst
          cases d' with
          | zero => rcases hst with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h
          | succ d1 =>
            cases d1 with
            | zero => rcases hst with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h
            | succ d2 =>
              cases d2 with
              | zero => rcases hst with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h
              | succ d3 =>
                cases d3 with
                | zero => rcases hst with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h
                | succ _ => rcases hst with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h
      have hPropBad : ρ' (d2ChildPos w m k (selOffsetOf w X m k) + 1) = .bad0 →
          ∀ d, selOffsetOf w X m k + d < d1Deg w m k →
            d ≤ 2 ∧ ρ' (d2ChildPos w m k (selOffsetOf w X m k + d) + 1) =
              match d with | 0 => .bad0 | 1 => .bad1 | _ => .bad2 := by
        intro h0 d
        induction d with
        | zero => intro _; exact ⟨by omega, by simpa using h0⟩
        | succ d' ih =>
          intro hlt
          rcases ih (by omega) with ⟨hle, hp⟩
          have hst := hStepAfter (selOffsetOf w X m k + (d' + 1)) (by omega) hlt
          rw [show selOffsetOf w X m k + (d' + 1) - 1 = selOffsetOf w X m k + d' by omega, hp] at hst
          cases d' with
          | zero =>
            refine ⟨by omega, ?_⟩
            rcases hst with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h
          | succ d1 =>
            cases d1 with
            | zero =>
              refine ⟨by omega, ?_⟩
              rcases hst with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact h | cases h
            | succ d2 =>
              -- `bad2` has NO `.d2` transition! Contradiction!
              rcases hst with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
      -- Step D: Pin exact choice at `sel`!
      have hExactSel : ρ' (d2ChildPos w m k (selOffsetOf w X m k) + 1) =
          if selOffsetOf w X m k + 3 < d1Deg w m k then .good0 else .bad0 := by
        by_cases hgood : selOffsetOf w X m k + 3 < d1Deg w m k
        · rw [ite_eq_left hgood]
          rcases hAtSel with hg | hb
          · exact hg
          · exact absurd (hPropBad hb 3 hgood).1 (by omega)
        · rw [ite_eq_right hgood]
          rcases hAtSel with hg | hb
          · -- If `.good0`, then at `m (k + 1)` state is `good0/1/2`, blocked on `.d1`!
            have h4 := (hblk k).1
            have hdegPos : 0 < d1Deg w m k := by dsimp only [d1Deg]; omega
            have hlast := hEndLast k hdegPos
            have hspLast := rtree4_d2Child_spec hT hm k (d1Deg w m k - 1) (by omega)
            have hstEnd : ρ' (m (k + 1)) = ρ' (d2ChildPos w m k (d1Deg w m k - 1) + 1) := by
              rw [← hlast]; exact hConstChild ρ' hRun' k (d1Deg w m k - 1) (by omega) _ (by omega) (Nat.le_refl _)
            have hdLast := hPropGood hg (d1Deg w m k - 1 - selOffsetOf w X m k) (by omega)
            rw [show selOffsetOf w X m k + (d1Deg w m k - 1 - selOffsetOf w X m k) = d1Deg w m k - 1 by omega] at hdLast
            have hd1Next : w (m (k + 1)) = .d1 := by
              have h := (hm.2 (m (k + 1))).mpr ⟨k + 1, rfl⟩
              cases hw : w (m (k + 1)) <;> simp [hw, isD1] at h ⊢
            have hstepEnd := hRun'.2 (m (k + 1))
            rw [hd1Next, hstEnd, hdLast] at hstepEnd
            have hlt3 : d1Deg w m k - 1 - selOffsetOf w X m k < 3 := by omega
            match hdl : d1Deg w m k - 1 - selOffsetOf w X m k with
            | 0 | 1 | 2 =>
              rw [hdl] at hstepEnd
              rcases hstepEnd.2.1 with h | h | h | h | h | h <;> cases h
            | _ + 3 => omega
          · exact hb
      -- Combine Steps A–D for arbitrary `j < d1Deg w m k`!
      intro j hj
      dsimp only [view4CanonAt]
      by_cases hlt : j < selOffsetOf w X m k
      · rw [ite_eq_left hlt]; exact hPre' j hlt
      · rw [ite_eq_right hlt]
        by_cases hgood : selOffsetOf w X m k + 3 < d1Deg w m k
        · rw [ite_eq_left hgood]
          rw [ite_eq_left hgood] at hExactSel
          have h := hPropGood hExactSel (j - selOffsetOf w X m k) (by omega)
          rwa [show selOffsetOf w X m k + (j - selOffsetOf w X m k) = j by omega] at h
        · rw [ite_eq_right hgood]
          rw [ite_eq_right hgood] at hExactSel
          have h := (hPropBad hExactSel (j - selOffsetOf w X m k) (by omega)).2
          rwa [show selOffsetOf w X m k + (j - selOffsetOf w X m k) = j by omega] at h
    -- Finish `ρ' = ρCanon` by matching every `t`!
    funext t
    cases t with
    | zero => exact hRun'.1
    | succ s =>
      rcases rtree4_pos_locate hT hm s with ⟨k, rfl⟩ | ⟨k, j, hj, hs1, hs2⟩
      · rw [hD1' k, hCanon_d1 k]
      · rw [hCanon_child k j hj s hs1 hs2]
        have hconst := hConstChild ρ' hRun' k j hj (s + 1) (by omega) (by omega)
        rw [hconst, hBlock' k j hj]
  -- 3. Prove `isOffsetD2` exact equivalence and local `(M_{4_b}, D_{4_b}, L_{4_b})` readout!
  have hOffExact : ∀ (off : Fin 4) (t : Nat),
      isOffsetD2 w X off t = true ↔ isD2 (w t) = true ∧ ρCanon (t + 1) = View4State.ofOff off := by
    intro off t
    rw [isOffsetD2_iff hOne hm off t]
    constructor
    · rintro ⟨k, hgood, rfl⟩
      have hj : selOffsetOf w X m k + off.val < d1Deg w m k := by have := off.isLt; omega
      have hsp := rtree4_d2Child_spec hT hm k _ hj
      refine ⟨hsp.2.2.2.1, ?_⟩
      rw [hCanon_child k _ hj _ (Nat.le_refl _) hsp.2.1]
      dsimp only [view4CanonAt]
      rw [ite_eq_right (by omega : ¬ (selOffsetOf w X m k + off.val < selOffsetOf w X m k)),
          ite_eq_left hgood, show selOffsetOf w X m k + off.val - selOffsetOf w X m k = off.val by omega]
      rcases off with ⟨v, hv⟩
      match v with | 0 | 1 | 2 | 3 => rfl
    · rintro ⟨hD2, hst⟩
      rcases rtree4_d2_locate hT hm t hD2 with ⟨k, j, hj, rfl⟩
      have hsp := rtree4_d2Child_spec hT hm k j hj
      rw [hCanon_child k j hj _ (Nat.le_refl _) hsp.2.1] at hst
      dsimp only [view4CanonAt] at hst
      by_cases hlt : j < selOffsetOf w X m k
      · rw [ite_eq_left hlt] at hst; rcases off with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => cases hst
      · rw [ite_eq_right hlt] at hst
        by_cases hgood : selOffsetOf w X m k + 3 < d1Deg w m k
        · rw [ite_eq_left hgood] at hst
          refine ⟨k, hgood, ?_⟩
          congr 1
          rcases off with ⟨v, hv⟩
          match v with
          | 0 => match hm0' : j - selOffsetOf w X m k with | 0 => dsimp only; omega | 1 | 2 | 3 | _ + 4 => rw [hm0'] at hst; cases hst
          | 1 => match hm1' : j - selOffsetOf w X m k with | 1 => dsimp only; omega | 0 | 2 | 3 | _ + 4 => rw [hm1'] at hst; cases hst
          | 2 => match hm2' : j - selOffsetOf w X m k with | 2 => dsimp only; omega | 0 | 1 | 3 | _ + 4 => rw [hm2'] at hst; cases hst
          | 3 => match hm3' : j - selOffsetOf w X m k with | 3 => dsimp only; omega | 0 | 1 | 2 | _ + 4 => rw [hm3'] at hst; cases hst
        · rw [ite_eq_right hgood] at hst
          rcases off with ⟨v, hv⟩
          match hmd : j - selOffsetOf w X m k with
          | 0 | 1 | _ + 2 =>
            rw [hmd] at hst; match v with | 0 | 1 | 2 | 3 => cases hst
  -- Helper: `inMarkedD2 (isOffsetD2 w X off) w t = true ↔ ρCanon (t + 1) = View4State.ofOff off`
  have hInOff : ∀ (off : Fin 4) (t : Nat),
      inMarkedD2 (isOffsetD2 w X off) w t = (ρCanon (t + 1) == View4State.ofOff off) := by
    intro off t
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    rcases rtree4_pos_locate hT hm t with ⟨k, rfl⟩ | ⟨k, j, hj, hs1, hs2⟩
    · have hlat : latestTrue (fun s => isD1 (w s) || isD2 (w s)) (m k) = some (m k) := by
        rw [latestTrue_eq_some_iff]
        have hd1 : isD1 (w (m k)) = true := (hm.2 (m k)).mpr ⟨k, rfl⟩
        exact ⟨Nat.le_refl _, by simp [hd1], fun q h1 h2 => by omega⟩
      dsimp only [inMarkedD2]; rw [hlat, hCanon_d1 k]
      constructor
      · intro h
        rcases (hOffExact off (m k)).mp h with ⟨hD2, _⟩
        have hd1 : isD1 (w (m k)) = true := (hm.2 (m k)).mpr ⟨k, rfl⟩
        cases hw : w (m k) <;> simp [hw, isD1, isD2] at hd1 hD2
      · intro h; rcases off with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => cases h
    · have hsp := rtree4_d2Child_spec hT hm k j hj
      dsimp only [inMarkedD2]; rw [hsp.2.2.2.2.2.2.2 t hs1 hs2]
      rw [hOffExact off (d2ChildPos w m k j)]
      rw [hCanon_child k j hj t hs1 hs2, hCanon_child k j hj (d2ChildPos w m k j) (Nat.le_refl _) hsp.2.1]
      exact ⟨fun h => h.2, fun h => ⟨hsp.2.2.2.1, h⟩⟩
  refine ⟨ρCanon, hCanonRun, hUniq, hOffExact, fun b t => ?_⟩
  let offA : Fin 4 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let offB : Fin 4 := if b then ⟨3, by decide⟩ else ⟨2, by decide⟩
  have hM4 : (isOffsetD2 w X offA t || isOffsetD2 w X offB t) =
      (isD2 (w t) && view4StateActive b (ρCanon (t + 1))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, hOffExact, view4StateActive]
    cases b <;> simp only [offA, offB, View4State.ofOff, ↓reduceIte, Bool.false_eq_true, Bool.or_eq_true, beq_iff_eq]
    · constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, Or.inl h2⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
    · constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, Or.inl h2⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
  have hIn4 : inMarkedD2 (fun s => isOffsetD2 w X offA s || isOffsetD2 w X offB s) w t =
      view4StateActive b (ρCanon (t + 1)) := by
    have hsplit : ∀ s, inMarkedD2 (fun u => isOffsetD2 w X offA u || isOffsetD2 w X offB u) w s =
        (inMarkedD2 (isOffsetD2 w X offA) w s || inMarkedD2 (isOffsetD2 w X offB) w s) := fun s => by
      dsimp only [inMarkedD2]; cases latestTrue (fun u => isD1 (w u) || isD2 (w u)) s <;> rfl
    rw [hsplit t, hInOff offA t, hInOff offB t]
    cases b <;> rfl
  simp only [viewMarkers, offA, offB] at hM4 hIn4 ⊢
  exact ⟨hM4, by rw [hIn4], by rw [hIn4]⟩

/-! ### 7.2 Explicit 5-State Unambiguous Lookahead Automaton for `d2HasGe2D3` & Views `5a_b, 5b_b` -/

/-- Exact 5-state lookahead tracker for Views `5a_b, 5b_b` (Appendix B.2 item 5):
    - 3 states for `deg ≥ 2`: `ge2Root` (at `.d2`), `ge2First` (1st `.d3` child — omitted), `ge2Rest` (`≥ 2`-nd `.d3` — kept);
    - 2 states for `deg = 1`: `eq1Root` (at `.d2` — omitted), `eq1First` (unique `.d3` child — omitted; also reset state at `.d1`). -/
inductive View5State where
  | ge2Root | ge2First | ge2Rest
  | eq1Root | eq1First
  deriving DecidableEq

def view5StateList : List View5State :=
  [.ge2Root, .ge2First, .ge2Rest, .eq1Root, .eq1First]

theorem view5StateList_length : view5StateList.length = 5 := rfl

theorem view5StateList_nodup : view5StateList.Nodup := by decide

theorem view5StateList_complete (st : View5State) : st ∈ view5StateList := by
  cases st <;> simp [view5StateList]

/-- Nondeterministic 5-state lookahead transition relation `View5Step st (w t) st'`. -/
def View5Step {M : MinskyMachine} (st : View5State) (sym : WordSym M) (st' : View5State) : Prop :=
  match sym with
  | .d1 => (st = .ge2Rest ∨ st = .eq1First) ∧ st' = .eq1First
  | .d2 _ => (st = .ge2Rest ∨ st = .eq1First) ∧ (st' = .ge2Root ∨ st' = .eq1Root)
  | .d3 =>
    (st = .ge2Root ∧ st' = .ge2First) ∨
    (st = .ge2First ∧ st' = .ge2Rest) ∨
    (st = .ge2Rest ∧ st' = .ge2Rest) ∨
    (st = .eq1Root ∧ st' = .eq1First)
  | .d4 =>
    (st = .ge2First ∧ st' = .ge2First) ∨
    (st = .ge2Rest ∧ st' = .ge2Rest) ∨
    (st = .eq1First ∧ st' = .eq1First)
  | .bit _ => False

def View5Run {M : MinskyMachine} (w : OmegaWord M) (σ : Nat → View5State) : Prop :=
  σ 0 = .eq1First ∧ ∀ t, View5Step (σ t) (w t) (σ (t + 1))

theorem d2HasGe2D3_iff {M : MinskyMachine} {w : OmegaWord M} {m : Nat → Nat}
    (hT : RTree4 w) (hm : SelStarts (fun s => isD1 (w s)) m) (t : Nat) :
    d2HasGe2D3 w t = true ↔
      ∃ k j, j < d1Deg w m k ∧ t = d2ChildPos w m k j ∧ 2 ≤ d2Deg w m k j := by
  dsimp only [d2HasGe2D3]; rw [decide_eq_true_eq]
  constructor
  · rintro ⟨_, m', hm', k, j, hj, ht, h2⟩
    have hmEq : m' = m := funext fun r => (selStarts_unique hm hm' r).symm
    subst hmEq; exact ⟨k, j, hj, ht, h2⟩
  · rintro ⟨k, j, hj, ht, h2⟩
    exact ⟨hT, m, hm, k, j, hj, ht, h2⟩

/-- **Unambiguity & Exactness of the 5-State Lookahead Automaton (Appendix B.2, Item 5)**:
    For every `w` satisfying `RTree4 w`, the 5-state automaton has a UNIQUE valid run `σ`,
    which exactly decides `d2HasGe2D3 w` at every `.d2` node and omits the first `.d3` subtree
    on `deg ≥ 2` nodes; combined with the 9-state run `ρ` of `view4Aut_unique_and_exact`,
    it yields all 3 markers of `Views 5a_b` and `5b_b` as a purely local product-state readout! -/
theorem view5Aut_unique_and_exact {M : MinskyMachine} {w : OmegaWord M} (hT : RTree4 w) :
    ∃ σ : Nat → View5State,
      View5Run w σ ∧
      (∀ σ', View5Run w σ' → σ' = σ) ∧
      (∀ t, d2HasGe2D3 w t = true ↔ isD2 (w t) = true ∧ σ (t + 1) = .ge2Root) ∧
      (∀ (X : OmegaWord M), ROneD2 w X →
        ∀ (ρ : Nat → View4State), View4Run w X ρ →
        ∀ (b : Bool) (t : Nat),
          let stA := View4State.ofOff (if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)
          let stB := View4State.ofOff (if b then ⟨3, by decide⟩ else ⟨2, by decide⟩)
          let vmA := viewMarkers (.v5a b) w X
          let vmB := viewMarkers (.v5b b) w X
          vmA.1 t = (isD2 (w t) && ((ρ (t + 1) == stA) || (ρ (t + 1) == stB && σ (t + 1) == .ge2Root))) ∧
          vmA.2.1 t = (isD3 (w t) && ((ρ (t + 1) == stA) || (ρ (t + 1) == stB && σ (t + 1) == .ge2Rest))) ∧
          vmA.2.2 t = (isD4 (w t) && ((ρ (t + 1) == stA) || (ρ (t + 1) == stB && σ (t + 1) == .ge2Rest))) ∧
          vmB.1 t = (isD2 (w t) && ((ρ (t + 1) == stB) || (ρ (t + 1) == stA && σ (t + 1) == .ge2Root))) ∧
          vmB.2.1 t = (isD3 (w t) && ((ρ (t + 1) == stB) || (ρ (t + 1) == stA && σ (t + 1) == .ge2Rest))) ∧
          vmB.2.2 t = (isD4 (w t) && ((ρ (t + 1) == stB) || (ρ (t + 1) == stA && σ (t + 1) == .ge2Rest)))) := by
  rcases hT.2.2.2.2 with ⟨m, hm, hblk⟩
  have hm0 := rtree4_m0 hT hm
  -- Helper: inside `[p, e) = [d2ChildPos k j, d2ChildEnd k j)`, classify every position `s`
  -- by whether `countTrue isD3 p (s + 1)` is `0` (`s = p`), `1` (first `.d3` subtree), or `≥ 2` (`ge2Rest`)!
  let σCanon : Nat → View5State := fun t =>
    match t with
    | 0 => .eq1First
    | s + 1 =>
      if h : ∃ k j, j < d1Deg w m k ∧ d2ChildPos w m k j ≤ s ∧ s < d2ChildEnd w m k j then
        let k := Classical.choose h
        let j := Classical.choose (Classical.choose_spec h)
        let p := d2ChildPos w m k j
        let c := countTrue (fun u => isD3 (w u)) p (s + 1)
        if 2 ≤ d2Deg w m k j then
          if c = 0 then .ge2Root else if c = 1 then .ge2First else .ge2Rest
        else
          if c = 0 then .eq1Root else .eq1First
      else .eq1First
  have hCanon_d1 : ∀ k, σCanon (m k + 1) = .eq1First := by
    intro k; dsimp only [σCanon]
    have hno : ¬ ∃ k' j', j' < d1Deg w m k' ∧ d2ChildPos w m k' j' ≤ m k ∧ m k < d2ChildEnd w m k' j' := by
      rintro ⟨k', j', hj', h1, h2⟩
      have hsp := rtree4_d2Child_spec hT hm k' j' hj'
      rcases Nat.lt_trichotomy k' k with hlt | heq | hgt
      · have := selStarts_mono hm (k' + 1) k (by omega); omega
      · subst heq; omega
      · have := selStarts_strictMono hm k k' hgt; omega
    rw [dite_eq_right hno]
  have hCanon_child : ∀ k j, j < d1Deg w m k →
      ∀ s, d2ChildPos w m k j ≤ s → s < d2ChildEnd w m k j →
        let p := d2ChildPos w m k j
        let c := countTrue (fun u => isD3 (w u)) p (s + 1)
        σCanon (s + 1) =
          if 2 ≤ d2Deg w m k j then
            (if c = 0 then .ge2Root else if c = 1 then .ge2First else .ge2Rest)
          else (if c = 0 then .eq1Root else .eq1First) := by
    intro k j hj s hs1 hs2
    have hex : ∃ k' j', j' < d1Deg w m k' ∧ d2ChildPos w m k' j' ≤ s ∧ s < d2ChildEnd w m k' j' :=
      ⟨k, j, hj, hs1, hs2⟩
    dsimp only [σCanon]; rw [dite_eq_left hex]
    let k' := Classical.choose hex
    let j' := Classical.choose (Classical.choose_spec hex)
    have hsp' := Classical.choose_spec (Classical.choose_spec hex)
    have h1 := rtree4_d2Child_spec hT hm k j hj
    have h2 := rtree4_d2Child_spec hT hm k' j' hsp'.1
    have hpEq : d2ChildPos w m k' j' = d2ChildPos w m k j :=
      Option.some.inj ((h2.2.2.2.2.2.2.2 s hsp'.2.1 hsp'.2.2).symm.trans (h1.2.2.2.2.2.2.2 s hs1 hs2))
    have ⟨hkEq, hjEq⟩ := rtree4_d2ChildPos_inj hT hm hsp'.1 hj hpEq
    exact (show ∀ a b, a = k → b = j →
      (if 2 ≤ d2Deg w m a b then
        (if countTrue (fun u => isD3 (w u)) (d2ChildPos w m a b) (s + 1) = 0 then View5State.ge2Root
         else if countTrue (fun u => isD3 (w u)) (d2ChildPos w m a b) (s + 1) = 1 then View5State.ge2First
         else View5State.ge2Rest)
       else (if countTrue (fun u => isD3 (w u)) (d2ChildPos w m a b) (s + 1) = 0 then View5State.eq1Root
             else View5State.eq1First)) =
      (if 2 ≤ d2Deg w m k j then
        (if countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (s + 1) = 0 then View5State.ge2Root
         else if countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (s + 1) = 1 then View5State.ge2First
         else View5State.ge2Rest)
       else (if countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (s + 1) = 0 then View5State.eq1Root
             else View5State.eq1First)) by rintro _ _ rfl rfl; rfl) k' j' hkEq hjEq
  -- Helper: `countTrue (isD3 ∘ w) p (s + 1)` advances by `1` on `.d3` and `0` otherwise.
  have hCntStep : ∀ p s, p ≤ s →
      countTrue (fun u => isD3 (w u)) p (s + 1) =
        countTrue (fun u => isD3 (w u)) p s + (if isD3 (w s) = true then 1 else 0) := by
    intro p s hps
    dsimp only [countTrue]
    have h1 : s + 1 - p = (s - p) + 1 := by omega
    rw [h1]; dsimp only [countTrueLen]
    rw [show p + (s - p) = s by omega]
  have hCntStep_d3 : ∀ p s, p ≤ s → w s = .d3 →
      countTrue (fun u => isD3 (w u)) p (s + 1) = countTrue (fun u => isD3 (w u)) p s + 1 := by
    intro p s hps hw; rw [hCntStep p s hps, hw]; rfl
  have hCntStep_d4 : ∀ p s, p ≤ s → w s = .d4 →
      countTrue (fun u => isD3 (w u)) p (s + 1) = countTrue (fun u => isD3 (w u)) p s := by
    intro p s hps hw; rw [hCntStep p s hps, hw]; rfl
  have hCntAtP : ∀ k j, j < d1Deg w m k →
      countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (d2ChildPos w m k j + 1) = 0 := by
    intro k j hj
    have hsp := rtree4_d2Child_spec hT hm k j hj
    have hD2 := hsp.2.2.2.1
    rw [hCntStep _ _ (Nat.le_refl _)]
    have h0 : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (d2ChildPos w m k j) = 0 := by
      simp [countTrue, countTrueLen]
    have hnd3 : isD3 (w (d2ChildPos w m k j)) = false := by
      cases hw : w (d2ChildPos w m k j) <;> simp [hw, isD2, isD3] at hD2 ⊢
    rw [h0, hnd3]; rfl
  have hCntPosAfterP : ∀ k j, j < d1Deg w m k →
      ∀ s, d2ChildPos w m k j < s → s < d2ChildEnd w m k j →
        1 ≤ countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (s + 1) ∧
        countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (s + 1) ≤ d2Deg w m k j := by
    intro k j hj s hs1 hs2
    have hsp := rtree4_d2Child_spec hT hm k j hj
    have hd3_1 : w (d2ChildPos w m k j + 1) = .d3 := (hT.2.2.2.1 _).2.1 hsp.2.2.2.1
    have hmono : ∀ a b, d2ChildPos w m k j ≤ a → a ≤ b →
        countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) a ≤
        countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) b := by
      intro a b ha hab
      dsimp only [countTrue]
      have hsp' : b - d2ChildPos w m k j = (a - d2ChildPos w m k j) + (b - a) := by omega
      rw [hsp', countTrueLen_add]; omega
    have hAt1 : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (d2ChildPos w m k j + 2) = 1 := by
      rw [hCntStep _ _ (by omega), hCntAtP k j hj, hd3_1]; rfl
    exact ⟨by have := hmono (d2ChildPos w m k j + 2) (s + 1) (by omega) (by omega); omega,
           hmono (s + 1) (d2ChildEnd w m k j) (by omega) (by omega)⟩
  -- Helper: at the boundary `s + 1 = m k` or `s + 1 = d2ChildPos k j`, `σCanon (s + 1) ∈ {.ge2Rest, .eq1First}`!
  have hCanonEndOk : ∀ t, (isD1 (w t) = true ∨ isD2 (w t) = true) →
      σCanon t = .ge2Rest ∨ σCanon t = .eq1First := by
    intro t h12
    cases t with
    | zero => exact Or.inr rfl
    | succ s =>
      rcases rtree4_pos_locate hT hm s with ⟨k, rfl⟩ | ⟨k, j, hj, hs1, hs2⟩
      · rw [hCanon_d1 k]; exact Or.inr rfl
      · have hsp := rtree4_d2Child_spec hT hm k j hj
        have hsEnd : s + 1 = d2ChildEnd w m k j := by
          by_cases hlt : s + 1 < d2ChildEnd w m k j
          · have hno := hsp.2.2.2.2.1 (s + 1) (by omega) hlt
            rcases h12 with h1 | h2
            · rw [hno.1] at h1; exact nomatch h1
            · rw [hno.2] at h2; exact nomatch h2
          · omega
        rw [hCanon_child k j hj s hs1 hs2, hsEnd]
        have hdeg1 := hsp.2.2.2.2.2.2.1
        have hd2e : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (d2ChildEnd w m k j) = d2Deg w m k j := rfl
        rw [hd2e]
        by_cases h2 : 2 ≤ d2Deg w m k j
        · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega)]; exact Or.inl rfl
        · rw [ite_eq_right h2, ite_eq_right (by omega)]; exact Or.inr rfl
  -- 1. Prove `View5Run w σCanon`!
  have hCanonRun : View5Run w σCanon := by
    refine ⟨rfl, fun t => ?_⟩
    rcases rtree4_pos_locate hT hm t with ⟨k, rfl⟩ | ⟨k, j, hj, hs1, hs2⟩
    · have hd1 : w (m k) = .d1 := by
        have h := (hm.2 (m k)).mpr ⟨k, rfl⟩
        cases hw : w (m k) <;> simp [hw, isD1] at h ⊢
      have hok := hCanonEndOk (m k) (Or.inl (by rw [hd1]; rfl))
      rw [hd1, hCanon_d1 k]; exact ⟨hok, rfl⟩
    · have hsp := rtree4_d2Child_spec hT hm k j hj
      by_cases hAt : t = d2ChildPos w m k j
      · subst hAt
        have hD2 := hsp.2.2.2.1
        have hok := hCanonEndOk (d2ChildPos w m k j) (Or.inr hD2)
        rw [hCanon_child k j hj _ (Nat.le_refl _) hsp.2.1, hCntAtP k j hj]
        cases hw : w (d2ChildPos w m k j) <;> simp [hw, isD2] at hD2
        dsimp only [View5Step]
        refine ⟨hok, ?_⟩
        by_cases h2 : 2 ≤ d2Deg w m k j
        · rw [ite_eq_left h2]; exact Or.inl rfl
        · rw [ite_eq_right h2]; exact Or.inr rfl
      · have hno12 := hsp.2.2.2.2.1 t (by omega) hs2
        have htree := hT.1 t
        have hprev := hCanon_child k j hj (t - 1) (by omega) (by omega)
        rw [show t - 1 + 1 = t by omega] at hprev
        rw [hCanon_child k j hj t hs1 hs2, hprev]
        have hbdCnt := hCntPosAfterP k j hj t (by omega) hs2
        cases hw : w t with
        | d1 => simp [hw, isD1] at hno12
        | d2 _ => simp [hw, isD2] at hno12
        | d3 =>
          have hstepCnt := hCntStep_d3 (d2ChildPos w m k j) t hs1 hw
          dsimp only [View5Step]
          by_cases h2 : 2 ≤ d2Deg w m k j
          · rw [ite_eq_left h2, ite_eq_left h2, hstepCnt]
            match hc : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) t with
            | 0 => exact Or.inl ⟨rfl, rfl⟩
            | 1 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            | _ + 2 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · rw [ite_eq_right h2, ite_eq_right h2]
            have hdegEq1 : d2Deg w m k j = 1 := by have := hsp.2.2.2.2.2.2.1; omega
            have hc0 : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) t = 0 := by omega
            rw [hstepCnt, hc0]; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        | d4 =>
          have hstepCnt := hCntStep_d4 (d2ChildPos w m k j) t hs1 hw
          -- `.d4` cannot immediately follow `.d2`, so `countTrue ... t ≥ 1`!
          have hcPos : 1 ≤ countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) t := by omega
          dsimp only [View5Step]
          by_cases h2 : 2 ≤ d2Deg w m k j
          · rw [ite_eq_left h2, ite_eq_left h2, hstepCnt]
            match hc : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) t with
            | 0 => omega
            | 1 => exact Or.inl ⟨rfl, rfl⟩
            | _ + 2 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · rw [ite_eq_right h2, ite_eq_right h2, hstepCnt]
            rw [ite_eq_right (by omega)]
            exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        | bit _ => simp [hw, isTreeSym] at htree
  -- 2. Prove UNIQUENESS: ANY `View5Run w σ'` equals `σCanon`!
  have hUniq : ∀ σ', View5Run w σ' → σ' = σCanon := by
    intro σ' hRun'
    have hD1' : ∀ k, σ' (m k + 1) = .eq1First := fun k => by
      have hd1 : w (m k) = .d1 := by
        have h := (hm.2 (m k)).mpr ⟨k, rfl⟩
        cases hw : w (m k) <;> simp [hw, isD1] at h ⊢
      have hst := hRun'.2 (m k); rw [hd1] at hst; exact hst.2
    -- Inside any `.d2` child `[p, e)`, once `σ' (p + 1)` is fixed (`.ge2Root` or `.eq1Root`),
    -- every subsequent step inside `(p, e)` is deterministic!
    have hPropGe2 : ∀ k j, j < d1Deg w m k → σ' (d2ChildPos w m k j + 1) = .ge2Root →
        ∀ s, d2ChildPos w m k j ≤ s → s < d2ChildEnd w m k j →
          let c := countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (s + 1)
          σ' (s + 1) = if c = 0 then .ge2Root else if c = 1 then .ge2First else .ge2Rest := by
      intro k j hj hroot s
      induction s with
      | zero => intro h1 _; have := (rtree4_d2Child_spec hT hm k j hj).1; omega
      | succ s' ih =>
        intro h1 h2
        by_cases hEq : s' + 1 = d2ChildPos w m k j
        · rw [hEq, hCntAtP k j hj]; exact hroot
        · have hsp := rtree4_d2Child_spec hT hm k j hj
          have hprev := ih (by omega) (by omega)
          have hno12 := hsp.2.2.2.2.1 (s' + 1) (by omega) h2
          have htree := hT.1 (s' + 1)
          have hstep := hRun'.2 (s' + 1)
          rw [hprev] at hstep
          cases hw : w (s' + 1) with
          | d1 => simp [hw, isD1] at hno12
          | d2 _ => simp [hw, isD2] at hno12
          | d3 =>
            have hsc := hCntStep_d3 (d2ChildPos w m k j) (s' + 1) (by omega) hw
            rw [hw] at hstep; dsimp only; rw [hsc]
            match hc : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (s' + 1) with
            | 0 => rw [hc] at hstep; rcases hstep with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h
            | 1 => rw [hc] at hstep; rcases hstep with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h
            | _ + 2 => rw [hc] at hstep; rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact h | cases h
          | d4 =>
            have hsc := hCntStep_d4 (d2ChildPos w m k j) (s' + 1) (by omega) hw
            rw [hw] at hstep; dsimp only; rw [hsc]
            match hc : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (s' + 1) with
            | 0 => rw [hc] at hstep; rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
            | 1 => rw [hc] at hstep; rcases hstep with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h
            | _ + 2 => rw [hc] at hstep; rcases hstep with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact h | cases h
          | bit _ => simp [hw, isTreeSym] at htree
    have hPropEq1 : ∀ k j, j < d1Deg w m k → σ' (d2ChildPos w m k j + 1) = .eq1Root →
        ∀ s, d2ChildPos w m k j ≤ s → s < d2ChildEnd w m k j →
          let c := countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (s + 1)
          c ≤ 1 ∧ σ' (s + 1) = if c = 0 then .eq1Root else .eq1First := by
      intro k j hj hroot s
      induction s with
      | zero => intro h1 _; have := (rtree4_d2Child_spec hT hm k j hj).1; omega
      | succ s' ih =>
        intro h1 h2
        by_cases hEq : s' + 1 = d2ChildPos w m k j
        · rw [hEq, hCntAtP k j hj]; exact ⟨by omega, hroot⟩
        · have hsp := rtree4_d2Child_spec hT hm k j hj
          rcases ih (by omega) (by omega) with ⟨hcle, hprev⟩
          have hno12 := hsp.2.2.2.2.1 (s' + 1) (by omega) h2
          have htree := hT.1 (s' + 1)
          have hstep := hRun'.2 (s' + 1)
          rw [hprev] at hstep
          cases hw : w (s' + 1) with
          | d1 => simp [hw, isD1] at hno12
          | d2 _ => simp [hw, isD2] at hno12
          | d3 =>
            have hsc := hCntStep_d3 (d2ChildPos w m k j) (s' + 1) (by omega) hw
            rw [hw] at hstep; dsimp only; rw [hsc]
            match hc : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (s' + 1) with
            | 0 =>
              rw [hc] at hstep
              refine ⟨by omega, ?_⟩
              rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact h | cases h
            | _ + 1 =>
              rw [hc] at hstep
              rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          | d4 =>
            have hsc := hCntStep_d4 (d2ChildPos w m k j) (s' + 1) (by omega) hw
            rw [hw] at hstep; dsimp only; rw [hsc]
            match hc : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (s' + 1) with
            | 0 => rw [hc] at hstep; rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
            | _ + 1 =>
              rw [hc] at hstep
              refine ⟨by omega, ?_⟩
              rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact h | cases h
          | bit _ => simp [hw, isTreeSym] at htree
    -- Pin exact choice at every `.d2` root `d2ChildPos k j`:
    have hAtRoot' : ∀ k j, j < d1Deg w m k →
        σ' (d2ChildPos w m k j + 1) = if 2 ≤ d2Deg w m k j then .ge2Root else .eq1Root := by
      intro k j hj
      have hsp := rtree4_d2Child_spec hT hm k j hj
      have hD2 := hsp.2.2.2.1
      have hstep := hRun'.2 (d2ChildPos w m k j)
      have hchoice : σ' (d2ChildPos w m k j + 1) = .ge2Root ∨ σ' (d2ChildPos w m k j + 1) = .eq1Root := by
        cases hw : w (d2ChildPos w m k j) <;> simp [hw, isD2] at hD2
        rw [hw] at hstep; exact hstep.2
      have hEndStep := hRun'.2 (d2ChildEnd w m k j)
      have hEndNeed : σ' (d2ChildEnd w m k j) = .ge2Rest ∨ σ' (d2ChildEnd w m k j) = .eq1First := by
        rcases hsp.2.2.2.2.2.1 with hEndM | hEndD2
        · have hd1 : w (d2ChildEnd w m k j) = .d1 := by
            rw [hEndM]; have h := (hm.2 (m (k + 1))).mpr ⟨k + 1, rfl⟩
            cases hw : w (m (k + 1)) <;> simp [hw, isD1] at h ⊢
          rw [hd1] at hEndStep; exact hEndStep.1
        · cases hw : w (d2ChildEnd w m k j) <;> simp [hw, isD2] at hEndD2
          rw [hw] at hEndStep; exact hEndStep.1
      have hEndGe : d2ChildPos w m k j ≤ d2ChildEnd w m k j - 1 := by omega
      have hEndLt : d2ChildEnd w m k j - 1 < d2ChildEnd w m k j := by omega
      have hEndSucc : (d2ChildEnd w m k j - 1) + 1 = d2ChildEnd w m k j := by omega
      by_cases h2 : 2 ≤ d2Deg w m k j
      · rw [ite_eq_left h2]
        rcases hchoice with hge | heq
        · exact hge
        · have hle := (hPropEq1 k j hj heq (d2ChildEnd w m k j - 1) hEndGe hEndLt).1
          rw [hEndSucc] at hle; dsimp only [d2Deg] at h2; omega
      · rw [ite_eq_right h2]
        rcases hchoice with hge | heq
        · have hEndEq := hPropGe2 k j hj hge (d2ChildEnd w m k j - 1) hEndGe hEndLt
          rw [hEndSucc] at hEndEq
          have hdeg1 : d2Deg w m k j = 1 := by have := hsp.2.2.2.2.2.2.1; omega
          change σ' (d2ChildEnd w m k j) = (if d2Deg w m k j = 0 then .ge2Root else if d2Deg w m k j = 1 then .ge2First else .ge2Rest) at hEndEq
          rw [hdeg1] at hEndEq
          rw [hEndEq] at hEndNeed; rcases hEndNeed with h | h <;> cases h
        · exact heq
    funext t
    cases t with
    | zero => exact hRun'.1
    | succ s =>
      rcases rtree4_pos_locate hT hm s with ⟨k, rfl⟩ | ⟨k, j, hj, hs1, hs2⟩
      · rw [hD1' k, hCanon_d1 k]
      · rw [hCanon_child k j hj s hs1 hs2]
        have hr := hAtRoot' k j hj
        by_cases h2 : 2 ≤ d2Deg w m k j
        · rw [ite_eq_left h2] at hr ⊢
          exact hPropGe2 k j hj hr s hs1 hs2
        · rw [ite_eq_right h2] at hr ⊢
          exact (hPropEq1 k j hj hr s hs1 hs2).2
  -- 3. Prove `d2HasGe2D3` exactness and local `(M, D, L)` readout for ALL Views `5a_b, 5b_b`!
  have hGe2Exact : ∀ t, d2HasGe2D3 w t = true ↔ isD2 (w t) = true ∧ σCanon (t + 1) = .ge2Root := by
    intro t
    rw [d2HasGe2D3_iff hT hm t]
    constructor
    · rintro ⟨k, j, hj, rfl, h2⟩
      have hsp := rtree4_d2Child_spec hT hm k j hj
      refine ⟨hsp.2.2.2.1, ?_⟩
      rw [hCanon_child k j hj _ (Nat.le_refl _) hsp.2.1, hCntAtP k j hj, ite_eq_left h2]; rfl
    · rintro ⟨hD2, hst⟩
      rcases rtree4_d2_locate hT hm t hD2 with ⟨k, j, hj, rfl⟩
      have hsp := rtree4_d2Child_spec hT hm k j hj
      rw [hCanon_child k j hj _ (Nat.le_refl _) hsp.2.1, hCntAtP k j hj] at hst
      by_cases h2 : 2 ≤ d2Deg w m k j
      · exact ⟨k, j, hj, rfl, h2⟩
      · rw [ite_eq_right h2] at hst; cases hst
  -- Helper: inside any `.d2` subtree, `σCanon (t + 1) = .ge2Rest` iff `d2HasGe2D3` AND past first `.d3`!
  have hD3Rest : ∀ t, isD3 (w t) = true →
      ((inMarkedD2 (d2HasGe2D3 w) w t = true ∧ 0 < t ∧ isD2 (w (t - 1)) = false) ↔
       σCanon (t + 1) = .ge2Rest) := by
    intro t hD3
    rcases rtree4_pos_locate hT hm t with ⟨k, rfl⟩ | ⟨k, j, hj, hs1, hs2⟩
    · have hd1 : isD1 (w (m k)) = true := (hm.2 (m k)).mpr ⟨k, rfl⟩
      cases hw : w (m k) <;> simp [hw, isD1, isD3] at hd1 hD3
    · have hsp := rtree4_d2Child_spec hT hm k j hj
      have hgtP : d2ChildPos w m k j < t := by
        by_cases hEq : t = d2ChildPos w m k j
        · subst hEq; have hD2 := hsp.2.2.2.1
          cases hw : w (d2ChildPos w m k j) <;> simp [hw, isD2, isD3] at hD2 hD3
        · omega
      have hInGe2 : inMarkedD2 (d2HasGe2D3 w) w t = true ↔ 2 ≤ d2Deg w m k j := by
        dsimp only [inMarkedD2]; rw [hsp.2.2.2.2.2.2.2 t hs1 hs2, d2HasGe2D3_iff hT hm]
        exact ⟨fun ⟨k', j', hj', hpEq, h2⟩ => by
                 have ⟨hk, hj'⟩ := rtree4_d2ChildPos_inj hT hm hj hj' hpEq
                 rw [hk, hj']; exact h2,
               fun h2 => ⟨k, j, hj, rfl, h2⟩⟩
      have hD3First : (0 < t ∧ isD2 (w (t - 1)) = false) ↔
          2 ≤ countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (t + 1) := by
        have hCntBd := hCntPosAfterP k j hj t hgtP hs2
        have hd3_1 : w (d2ChildPos w m k j + 1) = .d3 := (hT.2.2.2.1 _).2.1 hsp.2.2.2.1
        constructor
        · rintro ⟨_, hnd2⟩
          have hgt1 : d2ChildPos w m k j + 1 < t := by
            by_cases hEq : t = d2ChildPos w m k j + 1
            · rw [hEq, Nat.add_sub_cancel] at hnd2; rw [hsp.2.2.2.1] at hnd2; exact nomatch hnd2
            · omega
          have hcnt2 := countTrueLen_gt_of_strictMono (fun u => isD3 (w u)) (d2ChildPos w m k j)
            (t + 1 - d2ChildPos w m k j) 1 (fun i => if i = 0 then d2ChildPos w m k j + 1 else t)
            (fun a b hab => by cases a <;> cases b <;> simp <;> omega)
            (fun i hi => by
              cases i with
              | zero => simp only [↓reduceIte]; exact ⟨by omega, by omega, by rw [hd3_1]; rfl⟩
              | succ _ => simp only [Nat.succ_ne_zero, ↓reduceIte]; exact ⟨by omega, by omega, hD3⟩)
          dsimp only [countTrue]; omega
        · intro hc2
          refine ⟨by omega, ?_⟩
          by_cases hEq : t = d2ChildPos w m k j + 1
          · rw [hEq] at hc2
            have hAt1 : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (d2ChildPos w m k j + 1 + 1) = 1 := by
              rw [hCntStep_d3 _ _ (by omega) hd3_1, hCntAtP k j hj]
            omega
          · exact (hsp.2.2.2.2.1 (t - 1) (by omega) (by omega)).2
      rw [hInGe2, hD3First, hCanon_child k j hj t hs1 hs2]
      have hCntBd := hCntPosAfterP k j hj t hgtP hs2
      by_cases h2 : 2 ≤ d2Deg w m k j
      · rw [ite_eq_left h2, ite_eq_right (by omega)]
        by_cases hc1 : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (t + 1) = 1
        · rw [ite_eq_left hc1]
          exact ⟨fun ⟨_, h⟩ => by omega, fun h => by cases h⟩
        · rw [ite_eq_right hc1]; exact ⟨fun _ => rfl, fun _ => ⟨h2, by omega⟩⟩
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
        exact ⟨fun h => absurd h.1 h2, fun h => by cases h⟩
  have hD4Rest : ∀ t, isD4 (w t) = true →
      ((inMarkedD2 (d2HasGe2D3 w) w t = true ∧ inSecondOrLaterD3 w t = true) ↔
       σCanon (t + 1) = .ge2Rest) := by
    intro t hD4
    rcases rtree4_pos_locate hT hm t with ⟨k, rfl⟩ | ⟨k, j, hj, hs1, hs2⟩
    · have hd1 : isD1 (w (m k)) = true := (hm.2 (m k)).mpr ⟨k, rfl⟩
      cases hw : w (m k) <;> simp [hw, isD1, isD4] at hd1 hD4
    · have hsp := rtree4_d2Child_spec hT hm k j hj
      have hgtP : d2ChildPos w m k j < t := by
        by_cases hEq : t = d2ChildPos w m k j
        · subst hEq; have hD2 := hsp.2.2.2.1
          cases hw : w (d2ChildPos w m k j) <;> simp [hw, isD2, isD4] at hD2 hD4
        · omega
      have hd3_1 : w (d2ChildPos w m k j + 1) = .d3 := (hT.2.2.2.1 _).2.1 hsp.2.2.2.1
      have hgt1 : d2ChildPos w m k j + 1 < t := by
        by_cases hEq : t = d2ChildPos w m k j + 1
        · rw [hEq, hd3_1] at hD4; exact nomatch hD4
        · omega
      -- Locate the latest `.d3` ≤ `t`: it lies in `[d2ChildPos k j + 1, t)`!
      have hLatD3 : ∃ d3p, latestTrue (fun u => isD3 (w u)) t = some d3p ∧
          d2ChildPos w m k j + 1 ≤ d3p ∧ d3p < t ∧ isD3 (w d3p) = true ∧
          ∀ q, d3p < q → q ≤ t → isD3 (w q) = false := by
        have hne : ∀ (P : Nat → Bool) (n q : Nat), q ≤ n → P q = true → latestTrue P n ≠ none := by
          intro P n
          induction n with
          | zero =>
            intro q hq hP
            have hq0 : q = 0 := by omega
            rw [hq0] at hP
            simp [latestTrue, hP]
          | succ n' ih =>
            intro q hq hP
            by_cases hPn : P (n' + 1) = true
            · simp [latestTrue, hPn]
            · have hq' : q ≤ n' := by
                by_cases hEq : q = n' + 1
                · subst hEq; exact absurd hP hPn
                · omega
              simp [latestTrue, hPn]; exact ih q hq' hP
        cases hlat : latestTrue (fun u => isD3 (w u)) t with
        | none =>
          exact absurd hlat (hne (fun u => isD3 (w u)) t (d2ChildPos w m k j + 1) (by omega) (by rw [hd3_1]; rfl))
        | some d3p =>
          rcases (latestTrue_eq_some_iff (fun u => isD3 (w u)) t d3p).mp hlat with ⟨hle, hd3p, hno⟩
          have hge1 : d2ChildPos w m k j + 1 ≤ d3p := by
            by_cases hlt : d3p < d2ChildPos w m k j + 1
            · have := hno (d2ChildPos w m k j + 1) hlt (by omega)
              rw [hd3_1] at this; exact nomatch this
            · omega
          have hltT : d3p < t := by
            by_cases hEq : d3p = t
            · subst hEq; cases hw : w d3p <;> simp [hw, isD3, isD4] at hd3p hD4
            · omega
          exact ⟨d3p, rfl, hge1, hltT, hd3p, hno⟩
      rcases hLatD3 with ⟨d3p, hlatD3, hd3Ge, hd3Lt, hd3Is, hnoD3⟩
      -- Count of `.d3` in `[p, t + 1)` equals count in `[p, d3p + 1)`!
      have hCntEq : countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (t + 1) =
          countTrue (fun u => isD3 (w u)) (d2ChildPos w m k j) (d3p + 1) := by
        dsimp only [countTrue]
        have hsp' : t + 1 - d2ChildPos w m k j = (d3p + 1 - d2ChildPos w m k j) + (t - d3p) := by omega
        rw [hsp', countTrueLen_add]
        have h0 : countTrueLen (fun u => isD3 (w u)) (d2ChildPos w m k j + (d3p + 1 - d2ChildPos w m k j)) (t - d3p) = 0 := by
          apply countTrueLen_zero_of_false; intro q hq1 hq2; exact hnoD3 q (by omega) (by omega)
        omega
      have hSameCanon : σCanon (t + 1) = σCanon (d3p + 1) := by
        rw [hCanon_child k j hj t hs1 hs2, hCanon_child k j hj d3p (by omega) (by omega), hCntEq]
      have hSameIn : inMarkedD2 (d2HasGe2D3 w) w t = inMarkedD2 (d2HasGe2D3 w) w d3p := by
        dsimp only [inMarkedD2]
        rw [hsp.2.2.2.2.2.2.2 t hs1 hs2, hsp.2.2.2.2.2.2.2 d3p (by omega) (by omega)]
      have hSecEq : inSecondOrLaterD3 w t = true ↔ (0 < d3p ∧ isD2 (w (d3p - 1)) = false) := by
        dsimp only [inSecondOrLaterD3]; rw [hlatD3]; simp
      rw [hSameIn, hSecEq, hSameCanon]
      exact hD3Rest d3p hd3Is
  -- Combine with `view4Aut_unique_and_exact` for `v5a b` and `v5b b`!
  refine ⟨σCanon, hCanonRun, hUniq, hGe2Exact, fun X hOne ρ hRun4 b t => ?_⟩
  rcases view4Aut_unique_and_exact hOne with ⟨ρ0, _, hUniq0, hOff0, _⟩
  have hρEq : ρ = ρ0 := hUniq0 ρ hRun4
  have hOff4 : ∀ (off : Fin 4) (s : Nat),
      isOffsetD2 w X off s = true ↔ isD2 (w s) = true ∧ ρ (s + 1) = View4State.ofOff off := by
    rw [hρEq]; exact hOff0
  have hInOff : ∀ (off : Fin 4),
      inMarkedD2 (isOffsetD2 w X off) w t = (ρ (t + 1) == View4State.ofOff off) := by
    intro off
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    rcases rtree4_pos_locate hT hm t with ⟨k, rfl⟩ | ⟨k, j, hj, hs1, hs2⟩
    · have hlat : latestTrue (fun s => isD1 (w s) || isD2 (w s)) (m k) = some (m k) := by
        rw [latestTrue_eq_some_iff]
        have hd1 : isD1 (w (m k)) = true := (hm.2 (m k)).mpr ⟨k, rfl⟩
        exact ⟨Nat.le_refl _, by simp [hd1], fun q h1 h2 => by omega⟩
      have hd1 : w (m k) = .d1 := by
        have h := (hm.2 (m k)).mpr ⟨k, rfl⟩
        cases hw : w (m k) <;> simp [hw, isD1] at h ⊢
      have hstD1 : ρ (m k + 1) = .preX := by have := hRun4.2 (m k); rw [hd1] at this; exact this.2.2
      dsimp only [inMarkedD2]; rw [hlat, hstD1]
      constructor
      · intro h; rcases (hOff4 off (m k)).mp h with ⟨hD2, _⟩; rw [hd1] at hD2; exact nomatch hD2
      · intro h; rcases off with ⟨v, hv⟩; match v with | 0 | 1 | 2 | 3 => cases h
    · have hsp := rtree4_d2Child_spec hT hm k j hj
      dsimp only [inMarkedD2]; rw [hsp.2.2.2.2.2.2.2 t hs1 hs2, hOff4 off (d2ChildPos w m k j)]
      -- On `(d2ChildPos k j, d2ChildEnd k j]`, `ρ` is constant!
      have hConst4 : ∀ s, d2ChildPos w m k j < s → s ≤ d2ChildEnd w m k j →
          ρ s = ρ (d2ChildPos w m k j + 1) := by
        intro s
        induction s with
        | zero => intro h1 _; omega
        | succ s' ih =>
          intro h1 h2
          by_cases hEq : s' = d2ChildPos w m k j
          · rw [hEq]
          · have hno12 := hsp.2.2.2.2.1 s' (by omega) (by omega)
            have htree := hT.1 s'
            have hstep := hRun4.2 s'
            rw [← ih (by omega) (by omega)]
            cases hw : w s' with
            | d1 => simp [hw, isD1] at hno12
            | d2 _ => simp [hw, isD2] at hno12
            | d3 => rw [hw] at hstep; exact hstep.2
            | d4 => rw [hw] at hstep; exact hstep.2
            | bit _ => simp [hw, isTreeSym] at htree
      rw [hConst4 (t + 1) (by omega) (by omega)]
      exact ⟨fun h => h.2, fun h => ⟨hsp.2.2.2.1, h⟩⟩
  have hDecExact : ∀ (o1 o2 : Fin 4),
      let dm := decViewMarkers w (isOffsetD2 w X o1) (isOffsetD2 w X o2)
      let s1 := View4State.ofOff o1
      let s2 := View4State.ofOff o2
      dm.1 t = (isD2 (w t) && ((ρ (t + 1) == s1) || (ρ (t + 1) == s2 && σCanon (t + 1) == .ge2Root))) ∧
      dm.2.1 t = (isD3 (w t) && ((ρ (t + 1) == s1) || (ρ (t + 1) == s2 && σCanon (t + 1) == .ge2Rest))) ∧
      dm.2.2 t = (isD4 (w t) && ((ρ (t + 1) == s1) || (ρ (t + 1) == s2 && σCanon (t + 1) == .ge2Rest))) := by
    intro o1 o2
    have hInAnd : inMarkedD2 (fun s => isOffsetD2 w X o2 s && d2HasGe2D3 w s) w t =
        (inMarkedD2 (isOffsetD2 w X o2) w t && inMarkedD2 (d2HasGe2D3 w) w t) := by
      dsimp only [inMarkedD2]; cases latestTrue (fun s => isD1 (w s) || isD2 (w s)) t <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [decViewMarkers, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hOff4, hGe2Exact]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩)
        · exact ⟨h1, Or.inl h2⟩
        · exact ⟨h1, Or.inr ⟨h2, h3⟩⟩
      · rintro ⟨h1, h2 | ⟨h2, h3⟩⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [decViewMarkers, hInAnd, hInOff, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq, Bool.not_eq_true']
      constructor
      · rintro ⟨hD3, h1 | ⟨⟨h2, hInG⟩, hgt0, hnd2⟩⟩
        · exact ⟨hD3, Or.inl h1⟩
        · exact ⟨hD3, Or.inr ⟨h2, (hD3Rest t hD3).mp ⟨hInG, hgt0, hnd2⟩⟩⟩
      · rintro ⟨hD3, h1 | ⟨h2, hrest⟩⟩
        · exact ⟨hD3, Or.inl h1⟩
        · rcases (hD3Rest t hD3).mpr hrest with ⟨hInG, hgt0, hnd2⟩
          exact ⟨hD3, Or.inr ⟨⟨h2, hInG⟩, hgt0, hnd2⟩⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [decViewMarkers, hInAnd, hInOff, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hD4, h1 | ⟨⟨h2, hInG⟩, hsec⟩⟩
        · exact ⟨hD4, Or.inl h1⟩
        · exact ⟨hD4, Or.inr ⟨h2, (hD4Rest t hD4).mp ⟨hInG, hsec⟩⟩⟩
      · rintro ⟨hD4, h1 | ⟨h2, hrest⟩⟩
        · exact ⟨hD4, Or.inl h1⟩
        · rcases (hD4Rest t hD4).mpr hrest with ⟨hInG, hsec⟩
          exact ⟨hD4, Or.inr ⟨⟨h2, hInG⟩, hsec⟩⟩
  let oA : Fin 4 := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let oB : Fin 4 := if b then ⟨3, by decide⟩ else ⟨2, by decide⟩
  have h5a := hDecExact oA oB
  have h5b := hDecExact oB oA
  exact ⟨h5a.1, h5a.2.1, h5a.2.2, h5b.1, h5b.2.1, h5b.2.2⟩

end

end AutoQuant
