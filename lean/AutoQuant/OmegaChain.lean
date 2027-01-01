import AutoQuant.Combinatorics
import AutoQuant.WordRamsey
import AutoQuant.TreeQuantifiers

/-!
# Part III: Injective `ω`-Automatic Structures — Chain-of-Spines & Nested-Set Collapse

Self-contained (zero-Mathlib) Lean 4 formalization of:
1. Multi-tape nondeterministic Büchi automata (`NBA`) over `ω`-words, quantifier prefixes
   `Q_1 y_1 ⋯ Q_ℓ y_ℓ` with `Q_i ∈ {∃, ∃∞, ∃^{>ℵ_0}}`, and level/settlement arithmetic `(F1)`–`(F2)`.
2. `BlockChainWitness` relative to any infinite set `A ⊆ Nat` (baseline, Type-`k` bridge,
   and Type-`k` branching blocks).
3. **Lemma III.4 (Coarsening Stability)**: `BlockChainWitness` is closed under passing to
   arbitrary infinite subsets `T' ⊆ T` with the same anchor tuple `p*`.
4. **Theorem III.5 (Chain-of-Spines & Nested-Set Collapse Theorem)**:
   Full equivalence `(1) ↔ (2) ↔ (3)`, including:
   - `(3) → (1)`: causal choice tree construction, acceptance, full causal independence
     (including interleaved `i < j_s < k`), and Cantor-embedding uncountability;
   - `(1) → (2)`: induction on prefix length `ℓ` uniformly over all infinite `A ⊆ Nat`,
     with `EventuallyEq`-class avoidance for `∃^{>ℵ_0}` and **joint compactness** on
     `(Fin ℓ → Γ) × Q` + **Ramsey merging** + **3-segment splicing** for `∃∞`
     (handling arbitrary nondeterministic delayed divergence).
5. **Corollary III.6 (One-Shot Block Elimination NBA `chainNBA`)**:
   Explicit NBA construction implementing Criterion `(3)` and exact language equivalence
   `(chainNBA M qs).Accepts u ↔ EvalPrefix qs (fun ys => M.Accepts u ys)`.
-/

namespace AutoQuant

/-! ## 1. Quantifier Prefixes, Level Arithmetic, and NBAs -/

/-- Quantifier kinds in `FO[∃, ∃∞, ∃^{>ℵ_0}]`. -/
inductive QKind where
  | ex  : QKind   -- ∃
  | inf : QKind   -- ∃∞
  | unc : QKind   -- ∃^{>ℵ_0}
  deriving DecidableEq

/-- Prepend an element `x` to a finite tuple `xs : Fin n → α`. -/
def finCons {α : Type u} {n : Nat} (x : α) (xs : Fin n → α) : Fin (n + 1) → α :=
  fun i => if h : i.val = 0 then x else xs ⟨i.val - 1, by omega⟩

theorem finCons_zero {α : Type u} {n : Nat} (x : α) (xs : Fin n → α) :
    finCons x xs ⟨0, Nat.zero_lt_succ n⟩ = x := by
  simp [finCons]

theorem finCons_succ {α : Type u} {n : Nat} (x : α) (xs : Fin n → α) (i : Fin n) :
    finCons x xs i.succ = xs i := by
  simp [finCons, Fin.succ]

/-- Semantics of a quantifier prefix `qs` applied to a predicate on `ℓ`-tuples of `ω`-words. -/
def EvalPrefix {Γ : Type u} : (qs : List QKind) → ((Fin qs.length → Nat → Γ) → Prop) → Prop
  | [], P => P (fun i => absurd i.isLt (Nat.not_lt_zero _))
  | .ex :: qs, P => ∃ y : Nat → Γ, EvalPrefix qs (fun ys => P (finCons y ys))
  | .inf :: qs, P => ExistsInf (Nat → Γ) (fun y => EvalPrefix qs (fun ys => P (finCons y ys)))
  | .unc :: qs, P => UncountablePred (fun y : Nat → Γ => EvalPrefix qs (fun ys => P (finCons y ys)))

/-- Monotonicity of `EvalPrefix` in its predicate argument. -/
theorem evalPrefix_mono {Γ : Type u} {qs : List QKind}
    {P1 P2 : (Fin qs.length → Nat → Γ) → Prop}
    (himp : ∀ ys, P1 ys → P2 ys) : EvalPrefix qs P1 → EvalPrefix qs P2 := by
  induction qs with
  | nil => exact fun h => himp _ h
  | cons q qs ih =>
    intro h
    cases q with
    | ex => rcases h with ⟨y, hy⟩; exact ⟨y, ih (fun ys h' => himp _ h') hy⟩
    | inf => rcases h with ⟨f, hinj, hf⟩; exact ⟨f, hinj, fun n => ih (fun ys h' => himp _ h') (hf n)⟩
    | unc => intro hcnt; exact h (countable_mono (fun y hy => ih (fun ys h' => himp _ h') hy) hcnt)

/-- Transport `EvalPrefix` across an equality of quantifier lists `l1 = l2`. -/
theorem evalPrefix_cast {Γ : Type u} {l1 l2 : List QKind} (heq : l1 = l2)
    {P1 : (Fin l1.length → Nat → Γ) → Prop} {P2 : (Fin l2.length → Nat → Γ) → Prop}
    (hP : ∀ (ys1 : Fin l1.length → Nat → Γ) (ys2 : Fin l2.length → Nat → Γ),
      (∀ (j1 : Fin l1.length) (j2 : Fin l2.length), j1.val = j2.val → ys1 j1 = ys2 j2) →
      P1 ys1 → P2 ys2) :
    EvalPrefix l1 P1 → EvalPrefix l2 P2 := by
  subst heq
  exact evalPrefix_mono (fun ys h => hP ys ys (fun j1 j2 hv => by have : j1 = j2 := Fin.ext hv; subst this; rfl) h)

/-- Helper: membership in a list yields an index `idx : Fin L.length` with `L.get idx = x`. -/
theorem list_mem_get {α : Type u} {L : List α} {x : α} (h : x ∈ L) :
    ∃ idx : Fin L.length, L.get idx = x := by
  induction L with
  | nil => exact nomatch h
  | cons hd tl ih =>
    rcases List.mem_cons.mp h with rfl | htl
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
    · rcases ih htl with ⟨idx, hidx⟩
      exact ⟨idx.succ, hidx⟩

/-- Number of `∃∞` quantifiers in `qs` (`r := |J_∞|`). -/
def numInf (qs : List QKind) : Nat :=
  qs.count .inf

/-- 0-indexed level `s(i) ∈ {0, ..., r}`: number of `∃∞` strictly before coordinate `i`. -/
def qLevel (qs : List QKind) (i : Nat) : Nat :=
  (qs.take i).count .inf

/-- 0-indexed settlement level `τ(i) ∈ {0, ..., r}`: `s(i) + 1` if `qs[i] = ∃∞`, else `s(i)`. -/
def qSettle (qs : List QKind) (i : Fin qs.length) : Nat :=
  if qs[i] = .inf then qLevel qs i.val + 1 else qLevel qs i.val

theorem count_take_mono (qs : List QKind) {i j : Nat} (hij : i ≤ j) :
    (qs.take i).count .inf ≤ (qs.take j).count .inf := by
  induction qs generalizing i j with
  | nil => simp
  | cons q qs ih =>
    cases i with
    | zero => simp
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.take_succ_cons, List.count_cons]
        have := ih (Nat.le_of_succ_le_succ hij)
        omega

theorem count_take_succ (qs : List QKind) (i : Fin qs.length) :
    (qs.take (i.val + 1)).count .inf =
      (qs.take i.val).count .inf + if qs[i] = .inf then 1 else 0 := by
  induction qs with
  | nil => exact absurd i.isLt (Nat.not_lt_zero _)
  | cons q qs ih =>
    cases i with
    | mk val isLt =>
      cases val with
      | zero =>
        simp only [List.take_succ_cons, List.take_zero, List.count_cons, List.count_nil]
        change (0 + if (q == .inf) then 1 else 0) = 0 + if q = .inf then 1 else 0
        cases q <;> decide
      | succ v =>
        simp only [List.take_succ_cons, List.count_cons]
        have h := ih ⟨v, Nat.lt_of_succ_lt_succ isLt⟩
        dsimp only at h
        change (List.count QKind.inf (List.take (v + 1) qs) + if (q == QKind.inf) then 1 else 0) =
          (List.count QKind.inf (List.take v qs) + if (q == QKind.inf) then 1 else 0) +
          if qs[(⟨v, Nat.lt_of_succ_lt_succ isLt⟩ : Fin qs.length)] = QKind.inf then 1 else 0
        omega

theorem qSettle_eq_count_take_succ (qs : List QKind) (i : Fin qs.length) :
    qSettle qs i = (qs.take (i.val + 1)).count .inf := by
  dsimp only [qSettle, qLevel]
  rw [count_take_succ]
  split <;> omega

theorem qLevel_le_numInf (qs : List QKind) (i : Nat) : qLevel qs i ≤ numInf qs := by
  dsimp only [qLevel, numInf]
  have h : qs = qs.take i ++ qs.drop i := (List.take_append_drop i qs).symm
  conv => rhs; rw [h]
  rw [List.count_append]
  omega

theorem qSettle_le_numInf (qs : List QKind) (i : Fin qs.length) : qSettle qs i ≤ numInf qs := by
  rw [qSettle_eq_count_take_succ]
  exact qLevel_le_numInf qs (i.val + 1)

/-- Elementary Index Facts **(F1)** & **(F2)** unified: for ANY `i < k`, `τ(i) ≤ s(k)`! -/
theorem qSettle_le_qLevel_of_lt (qs : List QKind) {i k : Fin qs.length} (hik : i.val < k.val) :
    qSettle qs i ≤ qLevel qs k.val := by
  rw [qSettle_eq_count_take_succ]
  exact count_take_mono qs hik

theorem qLevel_le_qSettle (qs : List QKind) (i : Fin qs.length) : qLevel qs i.val ≤ qSettle qs i := by
  dsimp only [qSettle]
  split <;> omega

/-- Nondeterministic Büchi automaton with parameter alphabet `Σ`, quantified alphabet `Γ`,
    state type `Q`, and `ℓ` quantified tracks. -/
structure NBA (A : Type u) (Γ : Type v) (Q : Type w) (ℓ : Nat) where
  init : Q → Prop
  step : Q → A → (Fin ℓ → Γ) → Q → Prop
  acc  : Q → Prop

/-- An infinite run `ρ : Nat → Q` of `M` on `(u, ys)`. -/
def NBA.IsRun {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    (M : NBA A Γ Q ℓ) (u : Nat → A) (ys : Fin ℓ → Nat → Γ) (ρ : Nat → Q) : Prop :=
  M.init (ρ 0) ∧ ∀ t, M.step (ρ t) (u t) (fun i => ys i t) (ρ (t + 1))

/-- Büchi acceptance of an infinite run `ρ`: visits `M.acc` infinitely often. -/
def NBA.IsAccRun {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    (M : NBA A Γ Q ℓ) (u : Nat → A) (ys : Fin ℓ → Nat → Γ) (ρ : Nat → Q) : Prop :=
  M.IsRun u ys ρ ∧ ∀ N, ∃ t ≥ N, M.acc (ρ t)

/-- Language acceptance `(u, ys) ∈ L(M)`. -/
def NBA.Accepts {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    (M : NBA A Γ Q ℓ) (u : Nat → A) (ys : Fin ℓ → Nat → Γ) : Prop :=
  ∃ ρ, M.IsAccRun u ys ρ

/-- Peel off coordinate `0` of an `(ℓ + 1)`-track NBA into the parameter alphabet `A × Γ`. -/
def peelNBA {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    (M : NBA A Γ Q (ℓ + 1)) : NBA (A × Γ) Γ Q ℓ where
  init := M.init
  step := fun p ac ys q => M.step p ac.1 (finCons ac.2 ys) q
  acc  := M.acc

theorem peelNBA_accepts_iff {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    (M : NBA A Γ Q (ℓ + 1)) (u : Nat → A) (y0 : Nat → Γ) (ys : Fin ℓ → Nat → Γ) :
    (peelNBA M).Accepts (fun t => (u t, y0 t)) ys ↔ M.Accepts u (finCons y0 ys) := by
  have hstep : ∀ t, finCons (y0 t) (fun i => ys i t) = fun i => finCons y0 ys i t := by
    intro t; funext i; dsimp only [finCons]; by_cases h : i.val = 0 <;> simp [h]
  constructor
  · rintro ⟨ρ, ⟨hinit, htr⟩, hacc⟩
    exact ⟨ρ, ⟨hinit, fun t => by rw [← hstep t]; exact htr t⟩, hacc⟩
  · rintro ⟨ρ, ⟨hinit, htr⟩, hacc⟩
    exact ⟨ρ, ⟨hinit, fun t => by dsimp only [peelNBA]; rw [hstep t]; exact htr t⟩, hacc⟩

/-! ## 2. Finite Segment Runs and Block-Chain Witnesses -/

/-- A finite run segment of `M` on `u` over `[t1, t2)` (`t1 ≤ t2`) from `p` to `q`
    reading `w : Nat → Fin ℓ → Γ`, optionally required to visit `M.acc` in `(t1, t2]`. -/
def SegRun {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    (M : NBA A Γ Q ℓ) (u : Nat → A) (w : Fin ℓ → Nat → Γ)
    (t1 t2 : Nat) (p q : Q) (needF : Bool) : Prop :=
  ∃ ρ : Nat → Q,
    ρ t1 = p ∧ ρ t2 = q ∧
    (∀ t, t1 ≤ t → t < t2 → M.step (ρ t) (u t) (fun i => w i t) (ρ (t + 1))) ∧
    (needF = true → ∃ t, t1 < t ∧ t ≤ t2 ∧ M.acc (ρ t))

theorem segRun_congr_word {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    {M : NBA A Γ Q ℓ} {u : Nat → A} {w1 w2 : Fin ℓ → Nat → Γ}
    {t1 t2 : Nat} {p q : Q} {needF : Bool}
    (heq : ∀ t, t1 ≤ t → t < t2 → ∀ i, w1 i t = w2 i t)
    (h : SegRun M u w1 t1 t2 p q needF) :
    SegRun M u w2 t1 t2 p q needF := by
  rcases h with ⟨ρ, h1, h2, htr, hF⟩
  refine ⟨ρ, h1, h2, fun t ht1 ht2 => ?_, hF⟩
  have hw : (fun i => w1 i t) = (fun i => w2 i t) := funext (heq t ht1 ht2)
  rw [← hw]
  exact htr t ht1 ht2

/-- Splice two segment runs on `[t1, t2)` and `[t2, t3)` into one on `[t1, t3)`. -/
theorem segRun_append {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    {M : NBA A Γ Q ℓ} {u : Nat → A} {w1 w2 : Fin ℓ → Nat → Γ}
    {t1 t2 t3 : Nat} (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    {p r q : Q} {f1 f2 : Bool}
    (h1 : SegRun M u w1 t1 t2 p r f1) (h2 : SegRun M u w2 t2 t3 r q f2) :
    SegRun M u (fun i t => if t < t2 then w1 i t else w2 i t) t1 t3 p q (f1 || f2) := by
  rcases h1 with ⟨ρ1, hp1, hr1, htr1, hF1⟩
  rcases h2 with ⟨ρ2, hr2, hq2, htr2, hF2⟩
  let ρ : Nat → Q := fun t => if t < t2 then ρ1 t else ρ2 t
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · dsimp only [ρ]
    by_cases hlt : t1 < t2
    · rw [ite_eq_left hlt]; exact hp1
    · have heq : t1 = t2 := by omega
      rw [ite_eq_right hlt, heq, hr2, ← hr1, ← heq, hp1]
  · dsimp only [ρ]
    have hnot : ¬ (t3 < t2) := by omega
    rw [ite_eq_right hnot]; exact hq2
  · intro t ht1 ht3
    dsimp only [ρ]
    by_cases hlt : t < t2
    · have h1' : (fun i => if t < t2 then w1 i t else w2 i t) = (fun i => w1 i t) := by
        funext i; rw [ite_eq_left hlt]
      rw [ite_eq_left hlt, h1']
      by_cases hlt1 : t + 1 < t2
      · rw [ite_eq_left hlt1]; exact htr1 t ht1 hlt
      · have heq : t + 1 = t2 := by omega
        rw [ite_eq_right hlt1, heq, hr2, ← hr1, ← heq]
        exact htr1 t ht1 hlt
    · have h1' : (fun i => if t < t2 then w1 i t else w2 i t) = (fun i => w2 i t) := by
        funext i; rw [ite_eq_right hlt]
      have hnot1 : ¬ (t + 1 < t2) := by omega
      rw [ite_eq_right hlt, ite_eq_right hnot1, h1']
      exact htr2 t (by omega) ht3
  · intro hor
    cases f1 with
    | true =>
      rcases hF1 rfl with ⟨t, ht1, ht2, hacc⟩
      refine ⟨t, ht1, Nat.le_trans ht2 h23, ?_⟩
      dsimp only [ρ]
      by_cases hlt : t < t2
      · rw [ite_eq_left hlt]; exact hacc
      · have heq : t = t2 := by omega
        rw [ite_eq_right hlt, heq, hr2, ← hr1, ← heq]; exact hacc
    | false =>
      have hf2 : f2 = true := by simpa using hor
      rcases hF2 hf2 with ⟨t, ht2, ht3, hacc⟩
      refine ⟨t, Nat.lt_of_le_of_lt h12 ht2, ht3, ?_⟩
      dsimp only [ρ]
      have hnot : ¬ (t < t2) := by omega
      rw [ite_eq_right hnot]; exact hacc

theorem segRun_weaken_needF {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    {M : NBA A Γ Q ℓ} {u : Nat → A} {w : Fin ℓ → Nat → Γ}
    {t1 t2 : Nat} {p q : Q} {f : Bool}
    (h : SegRun M u w t1 t2 p q f) : SegRun M u w t1 t2 p q false := by
  rcases h with ⟨ρ, h1, h2, htr, _⟩
  exact ⟨ρ, h1, h2, htr, fun hf => nomatch hf⟩

/-- The Agreement Invariant on `[t1, t2)` for an `(r + 1)`-level tuple of words `W`. -/
def AgreeInv {Γ : Type v} (qs : List QKind) (t1 t2 : Nat)
    (W : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ) : Prop :=
  ∀ (i : Fin qs.length) (s1 s2 : Fin (numInf qs + 1)),
    qSettle qs i ≤ s1.val → qSettle qs i ≤ s2.val →
    ∀ t, t1 ≤ t → t < t2 → W s1 i t = W s2 i t

/-- A **baseline block** on `[t1, t2)` at anchor `p* : Fin (r + 1) → Q`. -/
def IsBaseline {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} (M : NBA A Γ Q qs.length) (u : Nat → A)
    (pStar : Fin (numInf qs + 1) → Q) (t1 t2 : Nat)
    (W : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ) : Prop :=
  AgreeInv qs t1 t2 W ∧
  ∀ s : Fin (numInf qs + 1),
    SegRun M u (W s) t1 t2 (pStar s) (pStar s) (s.val == numInf qs)

/-- A **Type-`k` bridge block** (`qs[k] = ∃∞`, level `s = qLevel qs k < r`) on `[t1, t2)`. -/
def IsBridgeBlock {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} (M : NBA A Γ Q qs.length) (u : Nat → A)
    (pStar : Fin (numInf qs + 1) → Q) (t1 t2 : Nat)
    (k : Fin qs.length) (hk : qs[k] = .inf) : Prop :=
  ∃ (W : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ)
    (d : Fin qs.length → Nat → Γ),
    IsBaseline M u pStar t1 t2 W ∧
    (have hs : qLevel qs k.val < numInf qs := by
       have := qSettle_le_numInf qs k
       dsimp only [qSettle] at this; rw [ite_eq_left hk] at this; omega
     SegRun M u d t1 t2 (pStar ⟨qLevel qs k.val, by omega⟩) (pStar ⟨qLevel qs k.val + 1, by omega⟩) false ∧
     (∀ i : Fin qs.length, i.val < k.val → ∀ t, t1 ≤ t → t < t2 →
       d i t = W ⟨qLevel qs k.val, by omega⟩ i t) ∧
     (∃ t, t1 ≤ t ∧ t < t2 ∧ d k t ≠ W ⟨qLevel qs k.val, by omega⟩ k t))

/-- A **Type-`k` branching block** (`qs[k] = ∃^{>ℵ_0}`, level `s0 = qLevel qs k = qSettle qs k`) on `[t1, t2)`. -/
def IsBranchBlock {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} (M : NBA A Γ Q qs.length) (u : Nat → A)
    (pStar : Fin (numInf qs + 1) → Q) (t1 t2 : Nat)
    (k : Fin qs.length) (_hk : qs[k] = .unc) : Prop :=
  ∃ (W0 W1 : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ),
    IsBaseline M u pStar t1 t2 W0 ∧
    IsBaseline M u pStar t1 t2 W1 ∧
    (∀ s : Fin (numInf qs + 1), s.val < qLevel qs k.val →
      ∀ i t, t1 ≤ t → t < t2 → W0 s i t = W1 s i t) ∧
    (∀ i : Fin qs.length, i.val < k.val → ∀ t, t1 ≤ t → t < t2 →
      W0 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ i t =
      W1 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ i t) ∧
    (∃ t, t1 ≤ t ∧ t < t2 ∧
      W0 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k t ≠
      W1 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k t)

/-- A Type-`k` active block for any `k` with `qs[k] ≠ .ex`. -/
def IsTypeKBlock {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} (M : NBA A Γ Q qs.length) (u : Nat → A)
    (pStar : Fin (numInf qs + 1) → Q) (t1 t2 : Nat)
    (k : Fin qs.length) : Prop :=
  if h1 : qs[k] = .inf then IsBridgeBlock M u pStar t1 t2 k h1
  else if h2 : qs[k] = .unc then IsBranchBlock M u pStar t1 t2 k h2
  else ∃ W, IsBaseline M u pStar t1 t2 W

/-- Prefix run from `I` to `pStar 0` on `[0, t0)`. -/
def HasPrefixRun {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    (M : NBA A Γ Q ℓ) (u : Nat → A) (t0 : Nat) (p0 : Q) : Prop :=
  ∃ (q0 : Q) (w0 : Fin ℓ → Nat → Γ), M.init q0 ∧ SegRun M u w0 0 t0 q0 p0 false

/-- **Block-Chain Witness** relative to an infinite set `A : Nat → Nat` (`StrictMonoNat A`). -/
def BlockChainWitness {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} (M : NBA A Γ Q qs.length) (u : Nat → A) (Aset : Nat → Nat) : Prop :=
  ∃ (pStar : Fin (numInf qs + 1) → Q) (sub : Nat → Nat),
    StrictMonoNat sub ∧
    let T := fun a => Aset (sub a)
    HasPrefixRun M u (T 0) (pStar ⟨0, Nat.zero_lt_succ _⟩) ∧
    ∀ a,
      (∃ W, IsBaseline M u pStar (T a) (T (a + 1)) W) ∧
      (∀ k : Fin qs.length, IsTypeKBlock M u pStar (T a) (T (a + 1)) k)

/-! ## 3. Lemma III.4: Coarsening Stability -/

/-- Concatenate two baseline blocks on `[t1, t2)` and `[t2, t3)`. -/
theorem baseline_append {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} {M : NBA A Γ Q qs.length} {u : Nat → A}
    {pStar : Fin (numInf qs + 1) → Q} {t1 t2 t3 : Nat}
    (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    {W1 W2 : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ}
    (h1 : IsBaseline M u pStar t1 t2 W1)
    (h2 : IsBaseline M u pStar t2 t3 W2) :
    IsBaseline M u pStar t1 t3 (fun s i t => if t < t2 then W1 s i t else W2 s i t) := by
  refine ⟨?_, ?_⟩
  · intro i s1 s2 hs1 hs2 t ht1 ht3
    dsimp only
    by_cases hlt : t < t2
    · rw [ite_eq_left hlt, ite_eq_left hlt]; exact h1.1 i s1 s2 hs1 hs2 t ht1 hlt
    · rw [ite_eq_right hlt, ite_eq_right hlt]; exact h2.1 i s1 s2 hs1 hs2 t (by omega) ht3
  · intro s
    have hseg := segRun_append h12 h23 (h1.2 s) (h2.2 s)
    simpa [Bool.or_self] using hseg

/-- Append a baseline block on `[t2, t3)` to a Type-`k` bridge block on `[t1, t2)`
    by extending the bridge along level `s + 1` of the baseline (using **(F1)**!). -/
theorem bridge_append_baseline {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} {M : NBA A Γ Q qs.length} {u : Nat → A}
    {pStar : Fin (numInf qs + 1) → Q} {t1 t2 t3 : Nat}
    (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    {k : Fin qs.length} (hk : qs[k] = .inf)
    (hbr : IsBridgeBlock M u pStar t1 t2 k hk)
    {W2 : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ}
    (hb2 : IsBaseline M u pStar t2 t3 W2) :
    IsBridgeBlock M u pStar t1 t3 k hk := by
  rcases hbr with ⟨W1, d1, hb1, hrun1, houter1, ⟨td, htd1, htd2, hneq⟩⟩
  have hs : qLevel qs k.val < numInf qs := by
    have := qSettle_le_numInf qs k
    dsimp only [qSettle] at this; rw [ite_eq_left hk] at this; omega
  let s1 : Fin (numInf qs + 1) := ⟨qLevel qs k.val + 1, by omega⟩
  let W' : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ :=
    fun s i t => if t < t2 then W1 s i t else W2 s i t
  let d' : Fin qs.length → Nat → Γ :=
    fun i t => if t < t2 then d1 i t else W2 s1 i t
  refine ⟨W', d', baseline_append h12 h23 hb1 hb2, ?_, ?_, ?_⟩
  · exact segRun_append h12 h23 hrun1 (segRun_weaken_needF (hb2.2 s1))
  · intro i hik t ht1 ht3
    dsimp only [W', d']
    by_cases hlt : t < t2
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact houter1 i hik t ht1 hlt
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      have htau : qSettle qs i ≤ qLevel qs k.val := qSettle_le_qLevel_of_lt qs hik
      exact hb2.1 i s1 ⟨qLevel qs k.val, by omega⟩ (by dsimp [s1]; omega) htau t (by omega) ht3
  · refine ⟨td, htd1, Nat.lt_of_lt_of_le htd2 h23, ?_⟩
    dsimp only [W', d']
    rw [ite_eq_left htd2, ite_eq_left htd2]
    exact hneq

/-- Append a baseline block on `[t2, t3)` to BOTH branches of a Type-`k` branching block on `[t1, t2)`. -/
theorem branch_append_baseline {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} {M : NBA A Γ Q qs.length} {u : Nat → A}
    {pStar : Fin (numInf qs + 1) → Q} {t1 t2 t3 : Nat}
    (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    {k : Fin qs.length} (hk : qs[k] = .unc)
    (hbr : IsBranchBlock M u pStar t1 t2 k hk)
    {W2 : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ}
    (hb2 : IsBaseline M u pStar t2 t3 W2) :
    IsBranchBlock M u pStar t1 t3 k hk := by
  rcases hbr with ⟨W0, W1, hb0, hb1, hlow, houter, ⟨td, htd1, htd2, hneq⟩⟩
  refine ⟨fun s i t => if t < t2 then W0 s i t else W2 s i t,
          fun s i t => if t < t2 then W1 s i t else W2 s i t,
          baseline_append h12 h23 hb0 hb2,
          baseline_append h12 h23 hb1 hb2, ?_, ?_, ?_⟩
  · intro s hs i t ht1 ht3
    dsimp only
    by_cases hlt : t < t2
    · rw [ite_eq_left hlt, ite_eq_left hlt]; exact hlow s hs i t ht1 hlt
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  · intro i hik t ht1 ht3
    dsimp only
    by_cases hlt : t < t2
    · rw [ite_eq_left hlt, ite_eq_left hlt]; exact houter i hik t ht1 hlt
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  · refine ⟨td, htd1, Nat.lt_of_lt_of_le htd2 h23, ?_⟩
    dsimp only
    rw [ite_eq_left htd2, ite_eq_left htd2]
    exact hneq

/-- Coarsen across `d + 1` consecutive blocks `T a, ..., T (a + d + 1)`. -/
theorem coarsen_span {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} {M : NBA A Γ Q qs.length} {u : Nat → A}
    {pStar : Fin (numInf qs + 1) → Q} {T : Nat → Nat} (hT : StrictMonoNat T)
    (hblocks : ∀ a,
      (∃ W, IsBaseline M u pStar (T a) (T (a + 1)) W) ∧
      (∀ k : Fin qs.length, IsTypeKBlock M u pStar (T a) (T (a + 1)) k)) :
    ∀ a d,
      (∃ W, IsBaseline M u pStar (T a) (T (a + d + 1)) W) ∧
      (∀ k : Fin qs.length, IsTypeKBlock M u pStar (T a) (T (a + d + 1)) k)
  | a, 0 => hblocks a
  | a, d + 1 => by
    rcases coarsen_span hT hblocks a d with ⟨⟨Wprev, hWprev⟩, hKprev⟩
    rcases hblocks (a + d + 1) with ⟨⟨Wnext, hWnext⟩, _⟩
    have h12 : T a ≤ T (a + d + 1) := Nat.le_of_lt (hT a (a + d + 1) (by omega))
    have h23 : T (a + d + 1) ≤ T (a + d + 1 + 1) := Nat.le_of_lt (hT _ _ (Nat.lt_succ_self _))
    refine ⟨⟨_, baseline_append h12 h23 hWprev hWnext⟩, fun k => ?_⟩
    have hkPrev := hKprev k
    dsimp only [IsTypeKBlock] at hkPrev ⊢
    by_cases h1 : qs[k] = .inf
    · rw [dite_eq_left h1] at hkPrev ⊢
      exact bridge_append_baseline h12 h23 h1 hkPrev hWnext
    · rw [dite_eq_right h1] at hkPrev ⊢
      by_cases h2 : qs[k] = .unc
      · rw [dite_eq_left h2] at hkPrev ⊢
        exact branch_append_baseline h12 h23 h2 hkPrev hWnext
      · rw [dite_eq_right h2] at hkPrev ⊢
        exact ⟨_, baseline_append h12 h23 hWprev hWnext⟩

/-- **Lemma III.4 (Coarsening Stability)**:
    If `(p*, T, π_0)` is a Block-Chain Witness and `sub' : Nat → Nat` is ANY strictly increasing
    subsequence of `T`, then `(p*, T ∘ sub', π'_0)` is a Block-Chain Witness with the **same** `p*`,
    and every supplied prefix state trace `ρ0` (reading `w0`) on `[0, T 0]` extends to an explicit
    trace `ρ0'` (reading `w0'`) on `[0, T (sub' 0)]` agreeing with `(w0, ρ0)` throughout `[0, T 0]`! -/
theorem coarsening_stability {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} {M : NBA A Γ Q qs.length} {u : Nat → A}
    {pStar : Fin (numInf qs + 1) → Q} {T : Nat → Nat} (hT : StrictMonoNat T)
    (hpref : HasPrefixRun M u (T 0) (pStar ⟨0, Nat.zero_lt_succ _⟩))
    (hblocks : ∀ a,
      (∃ W, IsBaseline M u pStar (T a) (T (a + 1)) W) ∧
      (∀ k : Fin qs.length, IsTypeKBlock M u pStar (T a) (T (a + 1)) k))
    (sub' : Nat → Nat) (hsub' : StrictMonoNat sub') :
    (HasPrefixRun M u (T (sub' 0)) (pStar ⟨0, Nat.zero_lt_succ _⟩) ∧
      ∀ (w0 : Fin qs.length → Nat → Γ) (ρ0 : Nat → Q),
        M.init (ρ0 0) → ρ0 (T 0) = pStar ⟨0, Nat.zero_lt_succ _⟩ →
        (∀ t, t < T 0 → M.step (ρ0 t) (u t) (fun i => w0 i t) (ρ0 (t + 1))) →
        ∃ (w0' : Fin qs.length → Nat → Γ) (ρ0' : Nat → Q),
          (∀ t, t < T 0 → ∀ i, w0' i t = w0 i t) ∧
          (∀ t, t ≤ T 0 → ρ0' t = ρ0 t) ∧
          ρ0' (T (sub' 0)) = pStar ⟨0, Nat.zero_lt_succ _⟩ ∧
          (∀ t, t < T (sub' 0) → M.step (ρ0' t) (u t) (fun i => w0' i t) (ρ0' (t + 1)))) ∧
    ∀ a,
      (∃ W, IsBaseline M u pStar (T (sub' a)) (T (sub' (a + 1))) W) ∧
      (∀ k : Fin qs.length, IsTypeKBlock M u pStar (T (sub' a)) (T (sub' (a + 1))) k) := by
  have hExt : ∀ (w0 : Fin qs.length → Nat → Γ) (ρ0 : Nat → Q),
      M.init (ρ0 0) → ρ0 (T 0) = pStar ⟨0, Nat.zero_lt_succ _⟩ →
      (∀ t, t < T 0 → M.step (ρ0 t) (u t) (fun i => w0 i t) (ρ0 (t + 1))) →
      ∃ (w0' : Fin qs.length → Nat → Γ) (ρ0' : Nat → Q),
        (∀ t, t < T 0 → ∀ i, w0' i t = w0 i t) ∧
        (∀ t, t ≤ T 0 → ρ0' t = ρ0 t) ∧
        ρ0' (T (sub' 0)) = pStar ⟨0, Nat.zero_lt_succ _⟩ ∧
        (∀ t, t < T (sub' 0) → M.step (ρ0' t) (u t) (fun i => w0' i t) (ρ0' (t + 1))) := by
    intro w0 ρ0 _ hρ0_end htr0
    cases h0 : sub' 0 with
    | zero => exact ⟨w0, ρ0, fun _ _ _ => rfl, fun _ _ => rfl, hρ0_end, htr0⟩
    | succ d =>
      rcases (coarsen_span hT hblocks 0 d).1 with ⟨W, hW⟩
      have h23 : T 0 < T (d + 1) := hT 0 (d + 1) (Nat.zero_lt_succ d)
      have hsegW := segRun_weaken_needF (hW.2 ⟨0, Nat.zero_lt_succ _⟩)
      rw [Nat.zero_add] at hsegW
      rcases hsegW with ⟨ρW, hρW_start, hρW_end, htrW, _⟩
      let w0' : Fin qs.length → Nat → Γ :=
        fun i t => if t < T 0 then w0 i t else W ⟨0, Nat.zero_lt_succ _⟩ i t
      let ρ0' : Nat → Q := fun t => if t < T 0 then ρ0 t else ρW t
      refine ⟨w0', ρ0', fun t ht i => by simp [w0', ht], fun t ht => ?_, ?_, fun t ht => ?_⟩
      · dsimp only [ρ0']
        by_cases hlt : t < T 0
        · rw [ite_eq_left hlt]
        · have heq : t = T 0 := by omega
          rw [ite_eq_right hlt, heq, hρW_start, hρ0_end]
      · dsimp only [ρ0']
        have hnot : ¬ (T (d + 1) < T 0) := by omega
        rw [ite_eq_right hnot, hρW_end]
      · dsimp only [ρ0', w0']
        by_cases hlt : t < T 0
        · have hw : (fun i => if t < T 0 then w0 i t else W ⟨0, Nat.zero_lt_succ _⟩ i t) =
              (fun i => w0 i t) := funext fun i => by rw [ite_eq_left hlt]
          rw [ite_eq_left hlt, hw]
          by_cases hlt1 : t + 1 < T 0
          · rw [ite_eq_left hlt1]; exact htr0 t hlt
          · have heq : t + 1 = T 0 := by omega
            rw [ite_eq_right hlt1, heq, hρW_start, ← hρ0_end, ← heq]
            exact htr0 t hlt
        · have hw : (fun i => if t < T 0 then w0 i t else W ⟨0, Nat.zero_lt_succ _⟩ i t) =
              (fun i => W ⟨0, Nat.zero_lt_succ _⟩ i t) := funext fun i => by rw [ite_eq_right hlt]
          have hnot1 : ¬ (t + 1 < T 0) := by omega
          rw [ite_eq_right hlt, ite_eq_right hnot1, hw]
          exact htrW t (by omega) ht
  constructor
  · refine ⟨?_, hExt⟩
    rcases hpref with ⟨q0, w0, hinit, ρ0, hρ0_0, hρ0_end, htr0, _⟩
    rcases hExt w0 ρ0 (hρ0_0 ▸ hinit) hρ0_end (fun t ht => htr0 t (Nat.zero_le t) ht) with
      ⟨w0', ρ0', _, hρ0_ag, hρ0'_end, htr0'⟩
    exact ⟨q0, w0', hinit, ρ0', (hρ0_ag 0 (Nat.zero_le _)).trans hρ0_0, hρ0'_end,
      fun t _ ht => htr0' t ht, fun hf => nomatch hf⟩
  · intro a
    have hlt : sub' a < sub' (a + 1) := hsub' a (a + 1) (Nat.lt_succ_self a)
    have hdiff : sub' a + (sub' (a + 1) - sub' a - 1) + 1 = sub' (a + 1) := by omega
    rw [← hdiff]
    exact coarsen_span hT hblocks (sub' a) (sub' (a + 1) - sub' a - 1)

/-! ## 4. Theorem III.5, Direction `(3) → (1)` (Soundness via Causal Choice Tree) -/

/-- List of active (non-`∃`) coordinates `K = J_∞ ∪ J_c` of `qs`. -/
def activeCoords (qs : List QKind) : List (Fin qs.length) :=
  (List.finRange qs.length).filter (fun k => qs[k] != .ex)

theorem mem_activeCoords {qs : List QKind} {k : Fin qs.length} :
    k ∈ activeCoords qs ↔ qs[k] ≠ .ex := by
  simp only [activeCoords, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne, ne_eq]

/-- Weak cyclic form (Criterion `(3)` of Theorem III.5):
    every block `[T a, T (a+1))` admits a Type-`k_a` block cycling over `activeCoords qs`
    (or a baseline block when `activeCoords qs = []`). -/
def WeakCyclicWitness {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} (M : NBA A Γ Q qs.length) (u : Nat → A) : Prop :=
  ∃ (pStar : Fin (numInf qs + 1) → Q) (T : Nat → Nat),
    StrictMonoNat T ∧
    HasPrefixRun M u (T 0) (pStar ⟨0, Nat.zero_lt_succ _⟩) ∧
    match hK : activeCoords qs with
    | [] => ∀ a, ∃ W, IsBaseline M u pStar (T a) (T (a + 1)) W
    | k0 :: ks =>
      let K := k0 :: ks
      ∀ a, IsTypeKBlock M u pStar (T a) (T (a + 1)) (K.get ⟨a % K.length, Nat.mod_lt a (by simp [K])⟩)

/-- **Theorem III.5, `(2) → (3)`**: Any Block-Chain Witness gives a Weak Cyclic Witness. -/
theorem blockChain_to_weakCyclic {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} {M : NBA A Γ Q qs.length} {u : Nat → A}
    {Aset : Nat → Nat} (hA : StrictMonoNat Aset)
    (h : BlockChainWitness M u Aset) : WeakCyclicWitness M u := by
  rcases h with ⟨pStar, sub, hsub, hpref, hblocks⟩
  refine ⟨pStar, fun a => Aset (sub a), hA.comp hsub, hpref, ?_⟩
  cases hK : activeCoords qs with
  | nil => exact fun a => (hblocks a).1
  | cons k0 ks => exact fun a => (hblocks a).2 _

/-- Locate the unique block index `a` such that `T a ≤ t < T (a + 1)` when `T 0 ≤ t`. -/
theorem exists_block_of_ge {T : Nat → Nat} (hT : StrictMonoNat T) :
    ∀ {t : Nat}, T 0 ≤ t → ∃ a, T a ≤ t ∧ t < T (a + 1)
  | 0, h0 => ⟨0, h0, Nat.lt_of_le_of_lt (Nat.zero_le (T 0)) (hT 0 1 (Nat.lt_succ_self 0))⟩
  | t + 1, ht1 => by
    by_cases h0 : T 0 ≤ t
    · rcases exists_block_of_ge hT h0 with ⟨a, ha1, ha2⟩
      by_cases hlt : t + 1 < T (a + 1)
      · exact ⟨a, Nat.le_succ_of_le ha1, hlt⟩
      · have heq : t + 1 = T (a + 1) := by omega
        exact ⟨a + 1, by omega, by rw [heq]; exact hT (a + 1) (a + 2) (Nat.lt_succ_self _)⟩
    · have heq : t + 1 = T 0 := by omega
      exact ⟨0, by omega, by rw [heq]; exact hT 0 1 (Nat.lt_succ_self 0)⟩

theorem block_unique {T : Nat → Nat} (hT : StrictMonoNat T) {t a1 a2 : Nat}
    (h1 : T a1 ≤ t ∧ t < T (a1 + 1)) (h2 : T a2 ≤ t ∧ t < T (a2 + 1)) : a1 = a2 := by
  rcases Nat.lt_trichotomy a1 a2 with hlt | heq | hgt
  · have hle : a1 + 1 ≤ a2 := hlt
    have hTle : T (a1 + 1) ≤ T a2 := by
      rcases Nat.lt_or_eq_of_le hle with h | rfl
      · exact Nat.le_of_lt (hT _ _ h)
      · exact Nat.le_refl _
    omega
  · exact heq
  · have hle : a2 + 1 ≤ a1 := hgt
    have hTle : T (a2 + 1) ≤ T a1 := by
      rcases Nat.lt_or_eq_of_le hle with h | rfl
      · exact Nat.le_of_lt (hT _ _ h)
      · exact Nat.le_refl _
    omega

/-- Choice structure for the causal choice tree in `(3) → (1)`:
    for every coordinate `i : Fin qs.length`:
    - if `qs[i] = .inf`: a bridge block index `m_i : Nat`
    - if `qs[i] = .unc`: an infinite binary choice sequence `β_i : Nat → Bool`
    (bundled uniformly as `(Fin qs.length → Nat) × (Fin qs.length → Nat → Bool)`!). -/
structure ChoiceData (qs : List QKind) where
  bridgeIdx : Fin qs.length → Nat
  branchBit : Fin qs.length → Nat → Bool

/-- Validity of `c : ChoiceData qs` for a cyclic block schedule `btype : Nat → Fin qs.length`:
    every `∃∞`-coordinate picks a block of its own type, in strictly increasing order `m_{j_1} < ⋯ < m_{j_r}`. -/
def ValidChoice {qs : List QKind} (btype : Nat → Fin qs.length) (c : ChoiceData qs) : Prop :=
  (∀ k : Fin qs.length, qs[k] = .inf → btype (c.bridgeIdx k) = k) ∧
  (∀ k1 k2 : Fin qs.length, qs[k1] = .inf → qs[k2] = .inf → k1.val < k2.val →
    c.bridgeIdx k1 < c.bridgeIdx k2)

/-- Current level `s(a) ∈ {0, ..., r}` on block `a`: number of `∃∞`-coordinates `k` with `m_k < a`. -/
def blockLevel {qs : List QKind} (c : ChoiceData qs) (a : Nat) : Nat :=
  ((List.finRange qs.length).filter (fun k => qs[k] == .inf && decide (c.bridgeIdx k < a))).length

/-- Unified count helper: `filter (qs[i] = .inf ∧ i < m)` over `List.finRange qs.length` equals `(qs.take m).count .inf`. -/
theorem finRange_filter_lt_count (qs : List QKind) (m : Nat) :
    ((List.finRange qs.length).filter (fun i => qs[i] == .inf && decide (i.val < m))).length =
      (qs.take m).count .inf := by
  induction qs generalizing m with
  | nil => simp
  | cons q qs ih =>
    cases m with
    | zero =>
      simp only [List.take_zero, List.count_nil, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro i _; simp
    | succ m' =>
      have hfr : List.finRange (q :: qs).length =
          (0 : Fin (q :: qs).length) :: (List.finRange qs.length).map Fin.succ := List.finRange_succ
      rw [hfr, List.filter_cons, List.filter_map, List.take_succ_cons, List.count_cons]
      have hmap : ((List.finRange qs.length).filter (fun i =>
          ((q :: qs)[i.succ] == .inf) && decide (i.succ.val < m' + 1))).length =
          ((List.finRange qs.length).filter (fun i =>
            (qs[i] == .inf) && decide (i.val < m'))).length := by
        apply congrArg List.length
        apply List.filter_congr
        intro i _; simp [Fin.succ]
      cases q with
      | inf =>
        have h0 : ((QKind.inf :: qs)[(0 : Fin (QKind.inf :: qs).length)] == QKind.inf &&
            decide ((0 : Fin (QKind.inf :: qs).length).val < m' + 1)) = true := by simp
        rw [h0]; simp only [ite_true, List.length_cons, List.length_map, Function.comp_def, hmap, ih m']
        change List.count QKind.inf (List.take m' qs) + 1 = List.count QKind.inf (List.take m' qs) + 1
        rfl
      | ex =>
        have h0 : ((QKind.ex :: qs)[(0 : Fin (QKind.ex :: qs).length)] == QKind.inf &&
            decide ((0 : Fin (QKind.ex :: qs).length).val < m' + 1)) = false := by simp
        rw [h0]; simp only [Bool.false_eq_true, ite_false, List.length_map, Function.comp_def, hmap, ih m']
        change List.count QKind.inf (List.take m' qs) = List.count QKind.inf (List.take m' qs) + 0
        omega
      | unc =>
        have h0 : ((QKind.unc :: qs)[(0 : Fin (QKind.unc :: qs).length)] == QKind.inf &&
            decide ((0 : Fin (QKind.unc :: qs).length).val < m' + 1)) = false := by simp
        rw [h0]; simp only [Bool.false_eq_true, ite_false, List.length_map, Function.comp_def, hmap, ih m']
        change List.count QKind.inf (List.take m' qs) = List.count QKind.inf (List.take m' qs) + 0
        omega

theorem count_filter_finRange_eq (qs : List QKind) :
    ((List.finRange qs.length).filter (fun k => qs[k] == .inf)).length = numInf qs := by
  have h1 := finRange_filter_lt_count qs qs.length
  rw [List.take_length] at h1
  have h2 : (List.finRange qs.length).filter (fun i => qs[i] == .inf && decide (i.val < qs.length)) =
      (List.finRange qs.length).filter (fun k => qs[k] == .inf) := by
    apply List.filter_congr; intro i _; simp [i.isLt]
  rw [h2] at h1
  exact h1

theorem blockLevel_le_numInf {qs : List QKind} (c : ChoiceData qs) (a : Nat) :
    blockLevel c a ≤ numInf qs := by
  rw [← count_filter_finRange_eq qs]
  dsimp only [blockLevel]
  suffices h : ∀ {α : Type _} (L : List α) (p1 p2 : α → Bool),
      (∀ x, p1 x = true → p2 x = true) → (L.filter p1).length ≤ (L.filter p2).length from
    h (List.finRange qs.length) _ _ (fun k hk => by simp only [Bool.and_eq_true] at hk; exact hk.1)
  intro α L p1 p2 himp
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp1 : p1 x with
    | false =>
      cases p2 x <;> simp <;> omega
    | true =>
      rw [himp x hp1]
      simp; omega

theorem finRange_filter_lt_eq {qs : List QKind} (k : Fin qs.length) :
    ((List.finRange qs.length).filter (fun i => qs[i] == .inf && decide (i.val < k.val))).length =
      qLevel qs k.val :=
  finRange_filter_lt_count qs k.val

/-- Key monotonicity properties of `blockLevel c a` under `ValidChoice btype c`! -/
theorem blockLevel_at_bridge {qs : List QKind} {btype : Nat → Fin qs.length}
    {c : ChoiceData qs} (hc : ValidChoice btype c) (k : Fin qs.length) (hk : qs[k] = .inf) :
    blockLevel c (c.bridgeIdx k) = qLevel qs k.val := by
  rw [← finRange_filter_lt_eq k]
  dsimp only [blockLevel]
  congr 1
  apply List.filter_congr
  intro i _
  cases hqi : qs[i] with
  | ex => rfl
  | unc => rfl
  | inf =>
    simp only [beq_self_eq_true, Bool.true_and, decide_eq_decide]
    constructor
    · intro hlt
      rcases Nat.lt_trichotomy i.val k.val with h | heq | hgt
      · exact h
      · have : i = k := Fin.ext heq; subst this; exact absurd hlt (Nat.lt_irrefl _)
      · exact absurd (Nat.lt_trans hlt (hc.2 k i hk hqi hgt)) (Nat.lt_irrefl _)
    · exact hc.2 i k hqi hk

theorem blockLevel_step {qs : List QKind} {btype : Nat → Fin qs.length}
    {c : ChoiceData qs} (hc : ValidChoice btype c) (a : Nat) :
    (∃ k : Fin qs.length, qs[k] = .inf ∧ c.bridgeIdx k = a ∧
      blockLevel c a = qLevel qs k.val ∧ blockLevel c (a + 1) = qLevel qs k.val + 1) ∨
    ((∀ k : Fin qs.length, qs[k] = .inf → c.bridgeIdx k ≠ a) ∧
      blockLevel c (a + 1) = blockLevel c a) := by
  classical
  by_cases hex : ∃ k : Fin qs.length, qs[k] = .inf ∧ c.bridgeIdx k = a
  · left
    rcases hex with ⟨k, hk, hka⟩
    have huniq : ∀ i : Fin qs.length, qs[i] = .inf → (c.bridgeIdx i < a + 1 ↔ c.bridgeIdx i < a ∨ i = k) := by
      intro i hi
      constructor
      · intro hlt
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | heq
        · exact Or.inl h
        · right
          rcases Nat.lt_trichotomy i.val k.val with h1 | h1 | h1
          · exact absurd (heq.trans hka.symm) (Nat.ne_of_lt (hc.2 i k hi hk h1))
          · exact Fin.ext h1
          · exact absurd (hka.trans heq.symm) (Nat.ne_of_lt (hc.2 k i hk hi h1))
      · rintro (hlt | rfl)
        · exact Nat.lt_succ_of_lt hlt
        · omega
    have hbl_a : blockLevel c a = qLevel qs k.val := by
      rw [← hka]; exact blockLevel_at_bridge hc k hk
    have hbl_succ : blockLevel c (a + 1) = qLevel qs k.val + 1 := by
      have h1 : (List.finRange qs.length).filter (fun i => qs[i] == .inf && decide (c.bridgeIdx i < a + 1)) =
          (List.finRange qs.length).filter (fun i => qs[i] == .inf && decide (i.val < k.val + 1)) := by
        apply List.filter_congr
        intro i _
        cases hqi : qs[i] with
        | ex => rfl
        | unc => rfl
        | inf =>
          simp only [beq_self_eq_true, Bool.true_and, decide_eq_decide]
          rw [huniq i hqi]
          constructor
          · rintro (hlt | rfl)
            · have : i.val < k.val := by
                rcases Nat.lt_trichotomy i.val k.val with h | heq | hgt
                · exact h
                · have : i = k := Fin.ext heq; subst this; omega
                · have := hc.2 k i hk hqi hgt; omega
              omega
            · omega
          · intro hlt
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | heq
            · left; rw [← hka]; exact hc.2 i k hqi hk h
            · right; exact Fin.ext heq
      dsimp only [blockLevel]
      rw [h1, finRange_filter_lt_count qs (k.val + 1), ← qSettle_eq_count_take_succ]
      dsimp only [qSettle]; rw [ite_eq_left hk]
    exact ⟨k, hk, hka, hbl_a, hbl_succ⟩
  · right
    have hnone : ∀ k : Fin qs.length, qs[k] = .inf → c.bridgeIdx k ≠ a :=
      fun k hk heq => hex ⟨k, hk, heq⟩
    refine ⟨hnone, ?_⟩
    dsimp only [blockLevel]
    congr 1
    apply List.filter_congr
    intro i _
    cases hqi : qs[i] with
    | ex => rfl
    | unc => rfl
    | inf =>
      simp only [beq_self_eq_true, Bool.true_and, decide_eq_decide]
      have hne := hnone i hqi
      omega

/-- Agreement of `blockLevel c a` when all bridge choices with `k.val ≤ i.val` agree
    (and `blockLevel c a ≥ qSettle qs i` once all bridges `≤ i` are passed!). -/
theorem blockLevel_ge_settle_or_depends_le {qs : List QKind} {btype : Nat → Fin qs.length}
    {c1 c2 : ChoiceData qs} (hc1 : ValidChoice btype c1) (hc2 : ValidChoice btype c2)
    (i : Fin qs.length) (hagree : ∀ k : Fin qs.length, k.val ≤ i.val → c1.bridgeIdx k = c2.bridgeIdx k)
    (a : Nat) :
    (qSettle qs i ≤ blockLevel c1 a ∧ qSettle qs i ≤ blockLevel c2 a) ∨
    (blockLevel c1 a = blockLevel c2 a ∧
      ∀ k : Fin qs.length, qs[k] = .inf → (c1.bridgeIdx k = a ↔ c2.bridgeIdx k = a)) := by
  classical
  by_cases hall : ∀ k : Fin qs.length, qs[k] = .inf → k.val ≤ i.val → c1.bridgeIdx k < a
  · left
    have hge : ∀ (c : ChoiceData qs),
        (∀ k : Fin qs.length, qs[k] = .inf → k.val ≤ i.val → c.bridgeIdx k < a) →
        qSettle qs i ≤ blockLevel c a := by
      intro c hallc
      rw [qSettle_eq_count_take_succ, ← finRange_filter_lt_count qs (i.val + 1)]
      dsimp only [blockLevel]
      suffices hmono : ∀ {α : Type _} (L : List α) (p1 p2 : α → Bool),
          (∀ x, p1 x = true → p2 x = true) → (L.filter p1).length ≤ (L.filter p2).length from
        hmono _ _ _ (fun k hk => by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk ⊢
          exact ⟨hk.1, hallc k hk.1 (Nat.le_of_lt_succ hk.2)⟩)
      intro α L p1 p2 himp
      induction L with
      | nil => exact Nat.le_refl 0
      | cons x xs ih =>
        simp only [List.filter_cons]
        cases hp1 : p1 x with
        | false => cases p2 x <;> simp <;> omega
        | true => rw [himp x hp1]; simp; omega
    exact ⟨hge c1 hall, hge c2 (fun k hk hle => by rw [← hagree k hle]; exact hall k hk hle)⟩
  · right
    have hex : ∃ k0 : Fin qs.length, qs[k0] = .inf ∧ k0.val ≤ i.val ∧ a ≤ c1.bridgeIdx k0 :=
      Classical.byContradiction fun h => hall fun k hk hle =>
        Nat.lt_of_not_ge fun hge => h ⟨k, hk, hle, hge⟩
    rcases hex with ⟨k0, hk0, hk0le, ha_le⟩
    have hgt_none : ∀ k : Fin qs.length, qs[k] = .inf → i.val < k.val →
        a < c1.bridgeIdx k ∧ a < c2.bridgeIdx k := by
      intro k hk hik
      have h1 : c1.bridgeIdx k0 < c1.bridgeIdx k := hc1.2 k0 k hk0 hk (by omega)
      have h2 : c2.bridgeIdx k0 < c2.bridgeIdx k := hc2.2 k0 k hk0 hk (by omega)
      rw [← hagree k0 hk0le] at h2
      exact ⟨by omega, by omega⟩
    refine ⟨?_, ?_⟩
    · dsimp only [blockLevel]
      congr 1
      apply List.filter_congr
      intro k _
      cases hqk : qs[k] with
      | ex => rfl
      | unc => rfl
      | inf =>
        simp only [beq_self_eq_true, Bool.true_and, decide_eq_decide]
        by_cases hle : k.val ≤ i.val
        · rw [hagree k hle]
        · have ⟨h1, h2⟩ := hgt_none k hqk (by omega)
          omega
    · intro k hk
      by_cases hle : k.val ≤ i.val
      · rw [hagree k hle]
      · have ⟨h1, h2⟩ := hgt_none k hk (by omega)
        omega

/-- **Theorem III.5, `(3) → (1)`**:
    A Weak Cyclic Witness implies `EvalPrefix qs (fun ys => M.Accepts u ys)`. -/
theorem weakCyclic_to_eval {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} {M : NBA A Γ Q qs.length} {u : Nat → A}
    (h : WeakCyclicWitness M u) :
    EvalPrefix qs (fun ys => M.Accepts u ys) := by
  classical
  rcases h with ⟨pStar, T, hT, ⟨q0, w0, hinit0, ⟨ρ0, hρ0_0, hρ0_T0, hρ0_tr, _⟩⟩, hcyc⟩
  cases hK : activeCoords qs with
  | nil =>
    -- No active (`∃∞` or `∃^{>ℵ_0}`) coordinates: `qs` consists purely of `.ex`!
    rw [hK] at hcyc
    dsimp only at hcyc
    have hallEx : ∀ i : Fin qs.length, qs[i] = .ex := fun i =>
      Classical.byContradiction fun hne => by
        have hmem : i ∈ activeCoords qs := mem_activeCoords.mpr hne
        rw [hK] at hmem; exact nomatch hmem
    have hr0 : numInf qs = 0 := by
      rw [← count_filter_finRange_eq qs, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro i _
      simp [hallEx i]
    -- Concatenate `ρ0` on `[0, T 0)` with top-level baseline runs on every `[T a, T (a+1))`.
    let topS : Fin (numInf qs + 1) := ⟨numInf qs, Nat.lt_succ_self _⟩
    have h0top : (⟨0, Nat.zero_lt_succ (numInf qs)⟩ : Fin (numInf qs + 1)) = topS := Fin.ext hr0.symm
    let Wblk : Nat → Fin (numInf qs + 1) → Fin qs.length → Nat → Γ := fun a => Classical.choose (hcyc a)
    have hWblk : ∀ a, IsBaseline M u pStar (T a) (T (a + 1)) (Wblk a) := fun a => Classical.choose_spec (hcyc a)
    let Rblk : Nat → Nat → Q := fun a => Classical.choose ((hWblk a).2 topS)
    have hRblk : ∀ a, Rblk a (T a) = pStar topS ∧ Rblk a (T (a + 1)) = pStar topS ∧
        (∀ t, T a ≤ t → t < T (a + 1) → M.step (Rblk a t) (u t) (fun i => Wblk a topS i t) (Rblk a (t + 1))) ∧
        (∃ t, T a < t ∧ t ≤ T (a + 1) ∧ M.acc (Rblk a t)) := fun a => by
      have hsp := Classical.choose_spec ((hWblk a).2 topS)
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2 (by simp [topS])⟩
    let blkOf (t : Nat) (ht : T 0 ≤ t) : Nat := Classical.choose (exists_block_of_ge hT ht)
    let ys : Fin qs.length → Nat → Γ := fun i t =>
      if ht : T 0 ≤ t then Wblk (blkOf t ht) topS i t else w0 i t
    let ρ : Nat → Q := fun t =>
      if ht : T 0 ≤ t then Rblk (blkOf t ht) t else ρ0 t
    have haccM : M.Accepts u ys := by
      refine ⟨ρ, ⟨?_, ?_⟩, ?_⟩
      · dsimp only [ρ]
        by_cases h0 : T 0 ≤ 0
        · rw [dite_eq_left h0]
          have hT0 : T 0 = 0 := by omega
          have hblk0 : blkOf 0 h0 = 0 := block_unique hT (Classical.choose_spec (exists_block_of_ge hT h0))
            ⟨h0, Nat.lt_of_le_of_lt (Nat.zero_le (T 0)) (hT 0 1 (Nat.lt_succ_self 0))⟩
          have hR0 : Rblk 0 0 = pStar topS := by
            have := (hRblk 0).1; rwa [hT0] at this
          rw [hblk0, hR0, ← h0top, ← hρ0_T0, hT0, hρ0_0]
          exact hinit0
        · rw [dite_eq_right h0, hρ0_0]; exact hinit0
      · intro t
        dsimp only [ρ, ys]
        by_cases ht : T 0 ≤ t
        · rw [dite_eq_left ht]
          have ht1 : T 0 ≤ t + 1 := Nat.le_succ_of_le ht
          rw [dite_eq_left ht1]
          have hyl : (fun i => if ht' : T 0 ≤ t then Wblk (blkOf t ht') topS i t else w0 i t) =
              (fun i => Wblk (blkOf t ht) topS i t) := by funext i; rw [dite_eq_left ht]
          rw [hyl]
          let a := blkOf t ht
          have ha : T a ≤ t ∧ t < T (a + 1) := Classical.choose_spec (exists_block_of_ge hT ht)
          by_cases hlt : t + 1 < T (a + 1)
          · have hblk1 : blkOf (t + 1) ht1 = a :=
              block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1)) ⟨by omega, hlt⟩
            rw [hblk1]
            exact (hRblk a).2.2.1 t ha.1 ha.2
          · have heq : t + 1 = T (a + 1) := by omega
            have hblk1 : blkOf (t + 1) ht1 = a + 1 :=
              block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1))
                ⟨by omega, by rw [heq]; exact hT (a + 1) (a + 2) (Nat.lt_succ_self _)⟩
            rw [hblk1, heq, (hRblk (a + 1)).1, ← (hRblk a).2.1, ← heq]
            exact (hRblk a).2.2.1 t ha.1 ha.2
        · rw [dite_eq_right ht]
          have hyl : (fun i => if ht' : T 0 ≤ t then Wblk (blkOf t ht') topS i t else w0 i t) =
              (fun i => w0 i t) := by funext i; rw [dite_eq_right ht]
          rw [hyl]
          by_cases ht1 : T 0 ≤ t + 1
          · rw [dite_eq_left ht1]
            have heq : t + 1 = T 0 := by omega
            have hblk1 : blkOf (t + 1) ht1 = 0 :=
              block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1))
                ⟨by omega, by rw [heq]; exact hT 0 1 (Nat.lt_succ_self 0)⟩
            rw [hblk1, heq, (hRblk 0).1, ← h0top, ← hρ0_T0, ← heq]
            exact hρ0_tr t (Nat.zero_le t) (by omega)
          · rw [dite_eq_right ht1]
            exact hρ0_tr t (Nat.zero_le t) (by omega)
      · intro N
        -- Pick block `a = N` (so `T a ≥ N` and the accepting state in `(T a, T (a+1)]` is `≥ N`).
        rcases (hRblk N).2.2.2 with ⟨t, ht1, ht2, hacc⟩
        have hgeN : N ≤ t := Nat.le_trans (hT.ge_id N) (Nat.le_of_lt ht1)
        have hge0 : T 0 ≤ t := by
          have : T 0 ≤ T N := by
            cases N with
            | zero => exact Nat.le_refl _
            | succ n => exact Nat.le_of_lt (hT 0 (n + 1) (Nat.zero_lt_succ n))
          omega
        refine ⟨t, hgeN, ?_⟩
        dsimp only [ρ]
        rw [dite_eq_left hge0]
        by_cases hlt : t < T (N + 1)
        · have hblkt : blkOf t hge0 = N :=
            block_unique hT (Classical.choose_spec (exists_block_of_ge hT hge0)) ⟨Nat.le_of_lt ht1, hlt⟩
          rw [hblkt]; exact hacc
        · have heq : t = T (N + 1) := by omega
          have hblkt : blkOf t hge0 = N + 1 :=
            block_unique hT (Classical.choose_spec (exists_block_of_ge hT hge0))
              ⟨by omega, by rw [heq]; exact hT (N + 1) (N + 2) (Nat.lt_succ_self _)⟩
          rw [hblkt, heq, (hRblk (N + 1)).1, ← (hRblk N).2.1, ← heq]; exact hacc
    -- Since all quantifiers in `qs` are `.ex`, any single witness `ys` satisfies `EvalPrefix qs`!
    suffices hEx : ∀ (qs' : List QKind) (P : (Fin qs'.length → Nat → Γ) → Prop)
        (ys' : Fin qs'.length → Nat → Γ),
        (∀ i : Fin qs'.length, qs'[i] = .ex) → P ys' → EvalPrefix qs' P from
      hEx qs (fun y => M.Accepts u y) ys hallEx haccM
    intro qs'
    induction qs' with
    | nil =>
      intro P ys' _ hP
      dsimp only [EvalPrefix]
      have heq : (fun i : Fin [].length => absurd i.isLt (Nat.not_lt_zero _)) = ys' := by
        funext i; exact absurd i.isLt (Nat.not_lt_zero _)
      rwa [heq]
    | cons q qs'' ih =>
      intro P ys' hall hP
      have hq : q = .ex := hall ⟨0, Nat.zero_lt_succ _⟩
      subst hq
      refine ⟨ys' ⟨0, Nat.zero_lt_succ _⟩,
        ih (fun y => P (finCons (ys' ⟨0, Nat.zero_lt_succ _⟩) y)) (fun i => ys' i.succ)
          (fun i => hall i.succ) ?_⟩
      have heq : finCons (ys' ⟨0, Nat.zero_lt_succ _⟩) (fun i => ys' i.succ) = ys' := by
        funext i
        cases i with
        | mk val isLt =>
          cases val with
          | zero => rfl
          | succ v => rfl
      rwa [heq]
  | cons k0 ks =>
    -- Non-empty active set `K = k0 :: ks`.
    rw [hK] at hcyc
    dsimp only at hcyc
    let K := k0 :: ks
    let btype : Nat → Fin qs.length := fun a => K.get ⟨a % K.length, Nat.mod_lt a (by simp [K])⟩
    have hbtype_inf : ∀ k : Fin qs.length, qs[k] = .inf → ∀ N, ∃ a ≥ N, btype a = k := by
      intro k hk N
      have hmem : k ∈ K := by
        change k ∈ k0 :: ks
        rw [← hK]; exact mem_activeCoords.mpr (by rw [hk]; decide)
      rcases list_mem_get hmem with ⟨idx, hidx⟩
      let a := (N + 1) * K.length + idx.val
      have hKpos : 0 < K.length := Nat.zero_lt_succ ks.length
      have haN : N ≤ a := Nat.le_trans (Nat.le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right (N + 1) hKpos)) (Nat.le_add_right _ _)
      refine ⟨a, haN, ?_⟩
      dsimp only [btype]
      have hmod : a % K.length = idx.val := by
        have h1 : ((N + 1) * K.length + idx.val) % K.length = idx.val % K.length := by
          rw [Nat.mul_add_mod_self_right]
        rw [h1, Nat.mod_eq_of_lt idx.isLt]
      have hfin : (⟨a % K.length, Nat.mod_lt a hKpos⟩ : Fin K.length) = idx := Fin.ext hmod
      rw [hfin, hidx]
    have hbtype_unc : ∀ k : Fin qs.length, qs[k] = .unc → ∀ N, ∃ a ≥ N, btype a = k := by
      intro k hk N
      have hmem : k ∈ K := by
        change k ∈ k0 :: ks
        rw [← hK]; exact mem_activeCoords.mpr (by rw [hk]; decide)
      rcases list_mem_get hmem with ⟨idx, hidx⟩
      let a := (N + 1) * K.length + idx.val
      have hKpos : 0 < K.length := Nat.zero_lt_succ ks.length
      have haN : N ≤ a := Nat.le_trans (Nat.le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right (N + 1) hKpos)) (Nat.le_add_right _ _)
      refine ⟨a, haN, ?_⟩
      dsimp only [btype]
      have hmod : a % K.length = idx.val := by
        have h1 : ((N + 1) * K.length + idx.val) % K.length = idx.val % K.length := by
          rw [Nat.mul_add_mod_self_right]
        rw [h1, Nat.mod_eq_of_lt idx.isLt]
      have hfin : (⟨a % K.length, Nat.mod_lt a hKpos⟩ : Fin K.length) = idx := Fin.ext hmod
      rw [hfin, hidx]
    -- Fix concrete block data on every block `a`!
    -- For each `a`, we fix:
    --   - if `qs[btype a] = .inf`: baseline `W_a` and bridge `d_a`
    --   - if `qs[btype a] = .unc`: two baselines `W0_a, W1_a`
    -- Define the active word and run segment on block `a` for any `c : ChoiceData qs`!
    have hblk_active : ∀ a, qs[btype a] = .inf ∨ qs[btype a] = .unc := by
      intro a
      have hmem : btype a ∈ activeCoords qs := by rw [hK]; exact List.get_mem K _
      have hne := mem_activeCoords.mp hmem
      cases hq : qs[btype a] with
      | ex => exact absurd hq hne
      | inf => left; rfl
      | unc => right; rfl
    -- Package block `a`'s chosen word/run tuple for a given `c : ChoiceData qs` cleanly:
    -- Define `blkWord c a : Fin qs.length → Nat → Γ` and `blkRun c a : Nat → Q` directly from `hcyc a`!
    let getBridge (a : Nat) (hinf : qs[btype a] = .inf) :=
      have hbr : IsBridgeBlock M u pStar (T a) (T (a + 1)) (btype a) hinf := by
        have h := hcyc a; dsimp only [IsTypeKBlock] at h; rw [dite_eq_left hinf] at h; exact h
      (Classical.choose hbr, Classical.choose (Classical.choose_spec hbr))
    let getBranch (a : Nat) (hunc : qs[btype a] = .unc) :=
      have hbr : IsBranchBlock M u pStar (T a) (T (a + 1)) (btype a) hunc := by
        have h := hcyc a; dsimp only [IsTypeKBlock] at h
        have hni : qs[btype a] ≠ .inf := by rw [hunc]; decide
        rw [dite_eq_right hni, dite_eq_left hunc] at h; exact h
      (Classical.choose hbr, Classical.choose (Classical.choose_spec hbr))
    -- Given `c : ChoiceData qs` and block `a`, define `selWord c a : Fin qs.length → Nat → Γ`:
    let selWord (c : ChoiceData qs) (a : Nat) : Fin qs.length → Nat → Γ :=
      let s : Fin (numInf qs + 1) := ⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩
      if hinf : qs[btype a] = .inf then
        let pair := getBridge a hinf
        if c.bridgeIdx (btype a) = a then pair.2 else pair.1 s
      else if hunc : qs[btype a] = .unc then
        let pair := getBranch a hunc
        if s.val < qLevel qs (btype a).val then pair.1 s
        else if c.branchBit (btype a) a then pair.2 s else pair.1 s
      else
        -- unreachable since `btype a ∈ activeCoords`
        fun _ _ => w0 ⟨0, by have := (btype a).isLt; omega⟩ 0
    -- Prove `selWord c a` ALWAYS admits a `SegRun` from `pStar (blockLevel c a)` to `pStar (blockLevel c (a+1))`
    -- visiting `F` whenever `blockLevel c a = numInf qs`!
    have hselRun : ∀ (c : ChoiceData qs), ValidChoice btype c → ∀ a,
        SegRun M u (selWord c a) (T a) (T (a + 1))
          (pStar ⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩)
          (pStar ⟨blockLevel c (a + 1), Nat.lt_succ_of_le (blockLevel_le_numInf c (a + 1))⟩)
          (blockLevel c a == numInf qs) := by
      intro c hc a
      dsimp only [selWord]
      rcases hblk_active a with hinf | hunc
      · rw [dite_eq_left hinf]
        have hbr : IsBridgeBlock M u pStar (T a) (T (a + 1)) (btype a) hinf := by
          have h := hcyc a; dsimp only [IsTypeKBlock] at h; rw [dite_eq_left hinf] at h; exact h
        have hspec := Classical.choose_spec (Classical.choose_spec hbr)
        by_cases hhit : c.bridgeIdx (btype a) = a
        · rw [ite_eq_left hhit]
          -- On this block, `blockLevel c a = qLevel qs (btype a)` and `blockLevel c (a+1) = qLevel qs (btype a) + 1`.
          rcases blockLevel_step hc a with ⟨k', hk', hk'a, hbl_a, hbl_s⟩ | ⟨hnone, _⟩
          · have hkEq : k' = btype a := by rw [← hc.1 k' hk', hk'a]
            subst hkEq
            have hlt : qLevel qs (btype a).val < numInf qs := by
              have := qSettle_le_numInf qs (btype a)
              dsimp only [qSettle] at this; rw [ite_eq_left hinf] at this; omega
            have hneq : (blockLevel c a == numInf qs) = false := by
              rw [hbl_a]; simp; omega
            rw [hneq]
            have hfin1 : (⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩ : Fin (numInf qs + 1)) =
                ⟨qLevel qs (btype a).val, by omega⟩ := Fin.ext hbl_a
            have hfin2 : (⟨blockLevel c (a + 1), Nat.lt_succ_of_le (blockLevel_le_numInf c (a + 1))⟩ : Fin (numInf qs + 1)) =
                ⟨qLevel qs (btype a).val + 1, by omega⟩ := Fin.ext hbl_s
            rw [hfin1, hfin2]
            exact hspec.2.1
          · exact absurd hhit (hnone (btype a) hinf)
        · rw [ite_eq_right hhit]
          -- No bridge is crossed on block `a` (any `k'` with `c.bridgeIdx k' = a` would satisfy `btype a = k'`, contradicting `hhit`).
          have hbl_eq : blockLevel c (a + 1) = blockLevel c a := by
            rcases blockLevel_step hc a with ⟨k', hk', hk'a, _, _⟩ | ⟨_, heq⟩
            · have hkEq : k' = btype a := by rw [← hc.1 k' hk', hk'a]
              subst hkEq; exact absurd hk'a hhit
            · exact heq
          have hfin : (⟨blockLevel c (a + 1), Nat.lt_succ_of_le (blockLevel_le_numInf c (a + 1))⟩ : Fin (numInf qs + 1)) =
              ⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩ := Fin.ext hbl_eq
          rw [hfin]
          exact hspec.1.2 ⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩
      · have hni : qs[btype a] ≠ .inf := by rw [hunc]; decide
        rw [dite_eq_right hni, dite_eq_left hunc]
        have hbr : IsBranchBlock M u pStar (T a) (T (a + 1)) (btype a) hunc := by
          have h := hcyc a; dsimp only [IsTypeKBlock] at h
          rw [dite_eq_right hni, dite_eq_left hunc] at h; exact h
        have hspec := Classical.choose_spec (Classical.choose_spec hbr)
        -- No bridge is crossed on a `.unc` block!
        have hbl_eq : blockLevel c (a + 1) = blockLevel c a := by
          rcases blockLevel_step hc a with ⟨k', hk', hk'a, _, _⟩ | ⟨_, heq⟩
          · have hkEq : k' = btype a := by rw [← hc.1 k' hk', hk'a]
            subst hkEq; exact absurd hk' hni
          · exact heq
        have hfin : (⟨blockLevel c (a + 1), Nat.lt_succ_of_le (blockLevel_le_numInf c (a + 1))⟩ : Fin (numInf qs + 1)) =
            ⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩ := Fin.ext hbl_eq
        rw [hfin]
        split
        · exact hspec.1.2 _
        · split
          · exact hspec.2.1.2 _
          · exact hspec.1.2 _
    -- Define the full `ω`-word tuple `wordOf c : Fin qs.length → Nat → Γ` from `w0` and `selWord c`.
    let blkOf (t : Nat) (ht : T 0 ≤ t) : Nat := Classical.choose (exists_block_of_ge hT ht)
    let wordOf (c : ChoiceData qs) : Fin qs.length → Nat → Γ := fun i t =>
      if ht : T 0 ≤ t then selWord c (blkOf t ht) i t else w0 i t
    -- **Property 1 (Acceptance)**: `ValidChoice btype c → M.Accepts u (wordOf c)`!
    have hacc_wordOf : ∀ c, ValidChoice btype c → M.Accepts u (wordOf c) := by
      intro c hc
      let Rblk : Nat → Nat → Q := fun a => Classical.choose (hselRun c hc a)
      have hRblk : ∀ a, Rblk a (T a) = pStar ⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩ ∧
          Rblk a (T (a + 1)) = pStar ⟨blockLevel c (a + 1), Nat.lt_succ_of_le (blockLevel_le_numInf c (a + 1))⟩ ∧
          (∀ t, T a ≤ t → t < T (a + 1) → M.step (Rblk a t) (u t) (fun i => selWord c a i t) (Rblk a (t + 1))) ∧
          ((blockLevel c a == numInf qs) = true → ∃ t, T a < t ∧ t ≤ T (a + 1) ∧ M.acc (Rblk a t)) :=
        fun a => Classical.choose_spec (hselRun c hc a)
      let ρ : Nat → Q := fun t => if ht : T 0 ≤ t then Rblk (blkOf t ht) t else ρ0 t
      -- Wait: `blockLevel c 0 = 0` ALWAYS (no `Nat` is `< 0`)!
      have hbl0 : blockLevel c 0 = 0 := by
        dsimp only [blockLevel]
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro k _; simp
      -- And there exists `A_top` such that for all `a ≥ A_top`, `blockLevel c a = numInf qs`!
      have htop : ∃ Atop, ∀ a ≥ Atop, blockLevel c a = numInf qs := by
        let Atop := maxFin (fun k : Fin qs.length => c.bridgeIdx k + 1)
        refine ⟨Atop, fun a ha => ?_⟩
        rw [← count_filter_finRange_eq qs]
        dsimp only [blockLevel]
        congr 1
        apply List.filter_congr
        intro k _
        have hlt : c.bridgeIdx k < a := Nat.lt_of_lt_of_le
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_maxFin (fun k : Fin qs.length => c.bridgeIdx k + 1) k)) ha
        simp [hlt]
      refine ⟨ρ, ⟨?_, ?_⟩, ?_⟩
      · dsimp only [ρ]
        by_cases h0 : T 0 ≤ 0
        · rw [dite_eq_left h0]
          have hT0 : T 0 = 0 := by omega
          have hblk0 : blkOf 0 h0 = 0 := block_unique hT (Classical.choose_spec (exists_block_of_ge hT h0))
            ⟨h0, Nat.lt_of_le_of_lt (Nat.zero_le (T 0)) (hT 0 1 (Nat.lt_succ_self 0))⟩
          have hfin0 : (⟨blockLevel c 0, Nat.lt_succ_of_le (blockLevel_le_numInf c 0)⟩ : Fin (numInf qs + 1)) =
              ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hbl0
          have hR0 : Rblk 0 0 = pStar ⟨0, Nat.zero_lt_succ _⟩ := by
            have := (hRblk 0).1; rw [hT0, hfin0] at this; exact this
          rw [hblk0, hR0, ← hρ0_T0, hT0, hρ0_0]
          exact hinit0
        · rw [dite_eq_right h0, hρ0_0]; exact hinit0
      · intro t
        dsimp only [ρ, wordOf]
        by_cases ht : T 0 ≤ t
        · rw [dite_eq_left ht]
          have ht1 : T 0 ≤ t + 1 := Nat.le_succ_of_le ht
          rw [dite_eq_left ht1]
          have hyl : (fun i => if ht' : T 0 ≤ t then selWord c (blkOf t ht') i t else w0 i t) =
              (fun i => selWord c (blkOf t ht) i t) := by funext i; rw [dite_eq_left ht]
          rw [hyl]
          let a := blkOf t ht
          have ha : T a ≤ t ∧ t < T (a + 1) := Classical.choose_spec (exists_block_of_ge hT ht)
          by_cases hlt : t + 1 < T (a + 1)
          · have hblk1 : blkOf (t + 1) ht1 = a :=
              block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1)) ⟨by omega, hlt⟩
            rw [hblk1]
            exact (hRblk a).2.2.1 t ha.1 ha.2
          · have heq : t + 1 = T (a + 1) := by omega
            have hblk1 : blkOf (t + 1) ht1 = a + 1 :=
              block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1))
                ⟨by omega, by rw [heq]; exact hT (a + 1) (a + 2) (Nat.lt_succ_self _)⟩
            rw [hblk1, heq, (hRblk (a + 1)).1, ← (hRblk a).2.1, ← heq]
            exact (hRblk a).2.2.1 t ha.1 ha.2
        · rw [dite_eq_right ht]
          have hyl : (fun i => if ht' : T 0 ≤ t then selWord c (blkOf t ht') i t else w0 i t) =
              (fun i => w0 i t) := by funext i; rw [dite_eq_right ht]
          rw [hyl]
          by_cases ht1 : T 0 ≤ t + 1
          · rw [dite_eq_left ht1]
            have heq : t + 1 = T 0 := by omega
            have hblk1 : blkOf (t + 1) ht1 = 0 :=
              block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1))
                ⟨by omega, by rw [heq]; exact hT 0 1 (Nat.lt_succ_self 0)⟩
            have hfin0 : (⟨blockLevel c 0, Nat.lt_succ_of_le (blockLevel_le_numInf c 0)⟩ : Fin (numInf qs + 1)) =
                ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hbl0
            rw [hblk1, heq, (hRblk 0).1, hfin0, ← hρ0_T0, ← heq]
            exact hρ0_tr t (Nat.zero_le t) (by omega)
          · rw [dite_eq_right ht1]
            exact hρ0_tr t (Nat.zero_le t) (by omega)
      · intro N
        rcases htop with ⟨Atop, hAtop⟩
        let a := max N Atop
        have ha_top : blockLevel c a = numInf qs := hAtop a (Nat.le_max_right N Atop)
        rcases (hRblk a).2.2.2 (by simp [ha_top]) with ⟨t, ht1, ht2, hacc⟩
        have hgeN : N ≤ t := Nat.le_trans (Nat.le_trans (Nat.le_max_left N Atop) (hT.ge_id a)) (Nat.le_of_lt ht1)
        have hge0 : T 0 ≤ t := by
          have : T 0 ≤ T a := by
            cases a with
            | zero => exact Nat.le_refl _
            | succ n => exact Nat.le_of_lt (hT 0 (n + 1) (Nat.zero_lt_succ n))
          omega
        refine ⟨t, hgeN, ?_⟩
        dsimp only [ρ]
        rw [dite_eq_left hge0]
        by_cases hlt : t < T (a + 1)
        · have hblkt : blkOf t hge0 = a :=
            block_unique hT (Classical.choose_spec (exists_block_of_ge hT hge0)) ⟨Nat.le_of_lt ht1, hlt⟩
          rw [hblkt]; exact hacc
        · have heq : t = T (a + 1) := by omega
          have hblkt : blkOf t hge0 = a + 1 :=
            block_unique hT (Classical.choose_spec (exists_block_of_ge hT hge0))
              ⟨by omega, by rw [heq]; exact hT (a + 1) (a + 2) (Nat.lt_succ_self _)⟩
          rw [hblkt, heq, (hRblk (a + 1)).1, ← (hRblk a).2.1, ← heq]; exact hacc
    -- **Property 2 (Causal Independence)**:
    -- `wordOf c i` depends ONLY on choices `(bridgeIdx k, branchBit k)` for `k ≤ i`!
    -- (Including the subtle interleaved case `i < j_s < k`!)
    have hcausal : ∀ (c1 c2 : ChoiceData qs), ValidChoice btype c1 → ValidChoice btype c2 →
        ∀ i : Fin qs.length,
          (∀ k : Fin qs.length, k.val ≤ i.val →
            c1.bridgeIdx k = c2.bridgeIdx k ∧ c1.branchBit k = c2.branchBit k) →
          wordOf c1 i = wordOf c2 i := by
      intro c1 c2 hc1 hc2 i hagree
      funext t
      dsimp only [wordOf]
      by_cases ht : T 0 ≤ t
      · rw [dite_eq_left ht, dite_eq_left ht]
        let a := blkOf t ht
        have ha : T a ≤ t ∧ t < T (a + 1) := Classical.choose_spec (exists_block_of_ge hT ht)
        have hbl := blockLevel_ge_settle_or_depends_le hc1 hc2 i (fun k hle => (hagree k hle).1) a
        dsimp only [selWord]
        rcases hblk_active a with hinf | hunc
        · rw [dite_eq_left hinf, dite_eq_left hinf]
          have hbr : IsBridgeBlock M u pStar (T a) (T (a + 1)) (btype a) hinf := by
            have h := hcyc a; dsimp only [IsTypeKBlock] at h; rw [dite_eq_left hinf] at h; exact h
          have hspec := Classical.choose_spec (Classical.choose_spec hbr)
          rcases hbl with ⟨hs1, hs2⟩ | ⟨hseq, hhitEq⟩
          · -- Both `c1` and `c2` are already at level `≥ qSettle qs i`!
            -- Also any bridge hit at `a` must be for `btype a > i` (Wait: could `btype a ≤ i`?
            -- If `btype a ≤ i`, since `qs[btype a] = .inf`, `qSettle qs (btype a) ≤ qSettle qs i ≤ blockLevel c1 a`,
            -- so `qLevel qs (btype a) < blockLevel c1 a`, hence `c1.bridgeIdx (btype a) ≠ a` by `blockLevel_at_bridge`!).
            have hcheck : ∀ (c : ChoiceData qs), ValidChoice btype c → qSettle qs i ≤ blockLevel c a →
                (if c.bridgeIdx (btype a) = a then (getBridge a hinf).2
                 else (getBridge a hinf).1 ⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩) i t =
                (getBridge a hinf).1 ⟨qSettle qs i, Nat.lt_succ_of_le (qSettle_le_numInf qs i)⟩ i t := by
              intro c hc hs
              by_cases hhit : c.bridgeIdx (btype a) = a
              · rw [ite_eq_left hhit]
                have hbl_a : blockLevel c a = qLevel qs (btype a).val := by
                  conv => lhs; rw [← hhit]
                  exact blockLevel_at_bridge hc (btype a) hinf
                have hik : i.val < (btype a).val := by
                  by_cases hle : (btype a).val ≤ i.val
                  · exfalso
                    have h1 : qSettle qs (btype a) ≤ qSettle qs i := by
                      rw [qSettle_eq_count_take_succ, qSettle_eq_count_take_succ]
                      exact count_take_mono qs (Nat.succ_le_succ hle)
                    have h2 : qSettle qs (btype a) = qLevel qs (btype a).val + 1 := by
                      dsimp only [qSettle]; rw [ite_eq_left hinf]
                    omega
                  · omega
                have houter := hspec.2.2.1 i hik t ha.1 ha.2
                have hagr := hspec.1.1 i
                  ⟨qLevel qs (btype a).val, by have := qLevel_le_numInf qs (btype a).val; omega⟩
                  ⟨qSettle qs i, Nat.lt_succ_of_le (qSettle_le_numInf qs i)⟩
                  (qSettle_le_qLevel_of_lt qs hik) (Nat.le_refl _) t ha.1 ha.2
                exact houter.trans hagr
              · rw [ite_eq_right hhit]
                exact hspec.1.1 i
                  ⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩
                  ⟨qSettle qs i, Nat.lt_succ_of_le (qSettle_le_numInf qs i)⟩
                  hs (Nat.le_refl _) t ha.1 ha.2
            rw [hcheck c1 hc1 hs1, hcheck c2 hc2 hs2]
          · -- `blockLevel c1 a = blockLevel c2 a` AND `c1.bridgeIdx (btype a) = a ↔ c2.bridgeIdx (btype a) = a`!
            have hhitIff := hhitEq (btype a) hinf
            by_cases hhit : c1.bridgeIdx (btype a) = a
            · rw [ite_eq_left hhit, ite_eq_left (hhitIff.mp hhit)]
            · rw [ite_eq_right hhit, ite_eq_right (mt hhitIff.mpr hhit)]
              have hfin : (⟨blockLevel c1 a, Nat.lt_succ_of_le (blockLevel_le_numInf c1 a)⟩ : Fin (numInf qs + 1)) =
                  ⟨blockLevel c2 a, Nat.lt_succ_of_le (blockLevel_le_numInf c2 a)⟩ := Fin.ext hseq
              rw [hfin]
        · have hni : qs[btype a] ≠ .inf := by rw [hunc]; decide
          rw [dite_eq_right hni, dite_eq_left hunc, dite_eq_right hni, dite_eq_left hunc]
          have hbr : IsBranchBlock M u pStar (T a) (T (a + 1)) (btype a) hunc := by
            have h := hcyc a; dsimp only [IsTypeKBlock] at h
            rw [dite_eq_right hni, dite_eq_left hunc] at h; exact h
          have hspec := Classical.choose_spec (Classical.choose_spec hbr)
          -- Split on whether `(btype a).val ≤ i.val` or `i.val < (btype a).val`!
          by_cases hle : (btype a).val ≤ i.val
          · -- Here `c1.branchBit (btype a) = c2.branchBit (btype a)`!
            -- Moreover, if `blockLevel c1 a ≥ qSettle qs i`, then `blockLevel c1 a ≥ qLevel qs (btype a)` as well!
            rcases hbl with ⟨hs1, hs2⟩ | ⟨hseq, _⟩
            · have hk_le : qLevel qs (btype a).val ≤ qSettle qs i := by
                have h1 : qSettle qs (btype a) ≤ qSettle qs i := by
                  rw [qSettle_eq_count_take_succ, qSettle_eq_count_take_succ]
                  exact count_take_mono qs (Nat.succ_le_succ hle)
                exact Nat.le_trans (qLevel_le_qSettle qs (btype a)) h1
              have hnot1 : ¬ (blockLevel c1 a < qLevel qs (btype a).val) := by omega
              have hnot2 : ¬ (blockLevel c2 a < qLevel qs (btype a).val) := by omega
              rw [ite_eq_right hnot1, ite_eq_right hnot2, (hagree (btype a) hle).2]
              cases c2.branchBit (btype a) a with
              | false =>
                exact hspec.1.1 i _ _ hs1 hs2 t ha.1 ha.2
              | true =>
                exact hspec.2.1.1 i _ _ hs1 hs2 t ha.1 ha.2
            · have hfin : (⟨blockLevel c1 a, Nat.lt_succ_of_le (blockLevel_le_numInf c1 a)⟩ : Fin (numInf qs + 1)) =
                  ⟨blockLevel c2 a, Nat.lt_succ_of_le (blockLevel_le_numInf c2 a)⟩ := Fin.ext hseq
              by_cases hlt1 : blockLevel c1 a < qLevel qs (btype a).val
              · have hlt2 : blockLevel c2 a < qLevel qs (btype a).val := by omega
                rw [ite_eq_left hlt1, ite_eq_left hlt2, hfin]
              · have hlt2 : ¬ (blockLevel c2 a < qLevel qs (btype a).val) := by omega
                rw [ite_eq_right hlt1, ite_eq_right hlt2, (hagree (btype a) hle).2]
                split <;> rw [hfin]
          · -- Here `i.val < (btype a).val`! By (F2), `qSettle qs i ≤ qLevel qs (btype a)`!
            -- So ANY branch `W0/W1` at ANY level `≥ qLevel qs (btype a)` equals `W0` at `qLevel qs (btype a)`!
            have hik : i.val < (btype a).val := by omega
            have htau : qSettle qs i ≤ qLevel qs (btype a).val := qSettle_le_qLevel_of_lt qs hik
            let s0 : Fin (numInf qs + 1) := ⟨qLevel qs (btype a).val, Nat.lt_succ_of_le (qLevel_le_numInf qs (btype a).val)⟩
            -- First show that on branch `W1` at any level `s ≥ s0`, `W1 s i t = W0 s0 i t`!
            have hW1_eq : ∀ s : Fin (numInf qs + 1), s0.val ≤ s.val →
                (getBranch a hunc).2 s i t = (getBranch a hunc).1 s0 i t := by
              intro s hs
              have h1 := hspec.2.1.1 i s s0 (Nat.le_trans htau hs) htau t ha.1 ha.2
              exact h1.trans (hspec.2.2.2.1 i hik t ha.1 ha.2).symm
            -- Show that for any `c`, the emitted symbol equals `(getBranch a hunc).1 (blockLevel c a) i t`!
            have hcollapse : ∀ c : ChoiceData qs,
                (if blockLevel c a < qLevel qs (btype a).val then
                  (getBranch a hunc).1 ⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩
                 else if c.branchBit (btype a) a then
                  (getBranch a hunc).2 ⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩
                 else
                  (getBranch a hunc).1 ⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩) i t =
                (getBranch a hunc).1 ⟨blockLevel c a, Nat.lt_succ_of_le (blockLevel_le_numInf c a)⟩ i t := by
              intro c
              by_cases hlt : blockLevel c a < qLevel qs (btype a).val
              · rw [ite_eq_left hlt]
              · rw [ite_eq_right hlt]
                cases c.branchBit (btype a) a with
                | false => rfl
                | true =>
                  simp only [ite_true]
                  have hge : s0.val ≤ blockLevel c a := Nat.le_of_not_lt hlt
                  exact (hW1_eq _ hge).trans (hspec.1.1 i s0 _ htau (Nat.le_trans htau hge) t ha.1 ha.2)
            rw [hcollapse c1, hcollapse c2]
            -- Now both sides evaluate `W0` at `blockLevel c1 a` vs `blockLevel c2 a`!
            -- This handles even the interleaved `i < j_s < btype a` case!
            rcases hbl with ⟨hs1, hs2⟩ | ⟨hseq, _⟩
            · exact hspec.1.1 i _ _ hs1 hs2 t ha.1 ha.2
            · have hfin : (⟨blockLevel c1 a, Nat.lt_succ_of_le (blockLevel_le_numInf c1 a)⟩ : Fin (numInf qs + 1)) =
                  ⟨blockLevel c2 a, Nat.lt_succ_of_le (blockLevel_le_numInf c2 a)⟩ := Fin.ext hseq
              rw [hfin]
      · rw [dite_eq_right ht, dite_eq_right ht]
    -- **Property 3 (Quantifier Prefix Induction from right to left)**:
    -- Prove by descending induction on `pos : Nat` (`pos ≤ qs.length`) that for ANY partial valid
    -- assignment of choices on indices `< pos`, the remaining tail `qs.drop pos` evaluates to True!
    suffices hind : ∀ (rem : Nat) (pos : Nat) (hpos : pos + rem = qs.length)
        (c0 : ChoiceData qs),
        (∀ k : Fin qs.length, k.val < pos → qs[k] = .inf → btype (c0.bridgeIdx k) = k) →
        (∀ k1 k2 : Fin qs.length, k1.val < pos → k2.val < pos →
          qs[k1] = .inf → qs[k2] = .inf → k1.val < k2.val → c0.bridgeIdx k1 < c0.bridgeIdx k2) →
        EvalPrefix (qs.drop pos) (fun ys =>
          ∃ c : ChoiceData qs, ValidChoice btype c ∧
            (∀ k : Fin qs.length, k.val < pos →
              c.bridgeIdx k = c0.bridgeIdx k ∧ c.branchBit k = c0.branchBit k) ∧
            ∀ j : Fin (qs.drop pos).length, wordOf c ⟨pos + j.val, by have := j.isLt; simp at this; omega⟩ = ys j) by
      have h0 := hind qs.length 0 (Nat.zero_add qs.length)
        ⟨fun _ => 0, fun _ _ => false⟩ (fun _ h => absurd h (Nat.not_lt_zero _))
        (fun _ _ h => absurd h (Nat.not_lt_zero _))
      have h0' : EvalPrefix qs (fun ys =>
          ∃ c : ChoiceData qs, ValidChoice btype c ∧
            ∀ j : Fin qs.length, wordOf c j = ys j) := by
        refine evalPrefix_cast List.drop_zero (fun ys1 ys2 hys12 ⟨c, hc, _, hys⟩ => ⟨c, hc, fun j => ?_⟩) h0
        have hj1 : j.val < (qs.drop 0).length := by simp [j.isLt]
        have h1 := hys ⟨j.val, hj1⟩
        have h2 := hys12 ⟨j.val, hj1⟩ j rfl
        have hfin : (⟨0 + j.val, by simp [j.isLt]⟩ : Fin qs.length) = j := Fin.ext (Nat.zero_add j.val)
        rw [hfin] at h1
        exact h1.trans h2
      refine evalPrefix_mono (fun ys ⟨c, hc, hys⟩ => ?_) h0'
      have heq : wordOf c = ys := funext hys
      rw [← heq]
      exact hacc_wordOf c hc
    intro rem
    induction rem with
    | zero =>
      intro pos hpos c0 htype hmono
      have hdrop : qs.drop pos = [] := List.drop_eq_nil_of_le (by omega)
      have hnil : @EvalPrefix Γ ([] : List QKind) (fun _ =>
          ∃ c : ChoiceData qs, ValidChoice btype c ∧
            (∀ k : Fin qs.length, k.val < pos → c.bridgeIdx k = c0.bridgeIdx k ∧ c.branchBit k = c0.branchBit k)) :=
        ⟨c0, ⟨fun k hk => htype k (by omega) hk,
          fun k1 k2 hk1 hk2 hlt => hmono k1 k2 (by omega) (by omega) hk1 hk2 hlt⟩,
          fun _ _ => ⟨rfl, rfl⟩⟩
      refine evalPrefix_cast hdrop.symm (fun _ _ _ ⟨c, hc, hagr⟩ => ⟨c, hc, hagr, fun j => ?_⟩) hnil
      have hj : j.val < ([] : List QKind).length := by rw [← hdrop]; exact j.isLt
      exact absurd hj (Nat.not_lt_zero _)
    | succ rem ih =>
      intro pos hpos c0 htype hmono
      have hposLt : pos < qs.length := by omega
      let i : Fin qs.length := ⟨pos, hposLt⟩
      have hdrop : qs.drop pos = qs[i] :: qs.drop (pos + 1) := List.drop_eq_getElem_cons hposLt
      -- Helper to lift `ih` from `pos + 1` to `pos` for a concrete extension `c1` of `c0` at `i`!
      have hstep_ih : ∀ (c1 : ChoiceData qs),
          (∀ k : Fin qs.length, k.val < pos → c1.bridgeIdx k = c0.bridgeIdx k ∧ c1.branchBit k = c0.branchBit k) →
          (qs[i] = .inf → btype (c1.bridgeIdx i) = i ∧
            ∀ k : Fin qs.length, k.val < pos → qs[k] = .inf → c1.bridgeIdx k < c1.bridgeIdx i) →
          ∃ cFull : ChoiceData qs, ValidChoice btype cFull ∧
            (∀ k : Fin qs.length, k.val ≤ pos → cFull.bridgeIdx k = c1.bridgeIdx k ∧ cFull.branchBit k = c1.branchBit k) := by
        intro c1 hagr1 hinf1
        let nextM (p : Nat) (cur : Fin qs.length → Nat) : Fin qs.length → Nat :=
          if hp : p < qs.length then
            if hq : qs[p] = .inf then
              let bound := maxFin (fun j : Fin p => cur ⟨j.val, by omega⟩ + 1)
              let a := Classical.choose (hbtype_inf ⟨p, hp⟩ hq bound)
              fun k => if k.val = p then a else cur k
            else cur
          else cur
        -- Use `Nat.rec` (not nested `let rec`) so it reduces definitionally!
        let extendM : Nat → (Fin qs.length → Nat) := fun d =>
          Nat.rec c1.bridgeIdx (fun d' prev => nextM (pos + 1 + d') prev) d
        let mFull := extendM rem
        have hmFull_le : ∀ d (k : Fin qs.length), k.val ≤ pos → extendM d k = c1.bridgeIdx k := by
          intro d
          induction d with
          | zero => intro _ _; rfl
          | succ d ihd =>
            intro k hk
            change nextM (pos + 1 + d) (extendM d) k = c1.bridgeIdx k
            dsimp only [nextM]
            by_cases hp : pos + 1 + d < qs.length
            · rw [dite_eq_left hp]
              by_cases hq : qs[pos + 1 + d] = .inf
              · rw [dite_eq_left hq]
                have hne : k.val ≠ pos + 1 + d := by omega
                rw [ite_eq_right hne]; exact ihd k hk
              · rw [dite_eq_right hq]; exact ihd k hk
            · rw [dite_eq_right hp]; exact ihd k hk
        have hmFull_valid : ∀ d, pos + 1 + d ≤ qs.length →
            (∀ k : Fin qs.length, k.val < pos + 1 + d → qs[k] = .inf → btype (extendM d k) = k) ∧
            (∀ k1 k2 : Fin qs.length, k1.val < pos + 1 + d → k2.val < pos + 1 + d →
              qs[k1] = .inf → qs[k2] = .inf → k1.val < k2.val →
              extendM d k1 < extendM d k2) := by
          intro d
          induction d with
          | zero =>
            intro _
            refine ⟨fun k hk hqk => ?_, fun k1 k2 hk1 hk2 hq1 hq2 hlt => ?_⟩
            · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
              · change btype (c1.bridgeIdx k) = k
                rw [(hagr1 k hlt).1]; exact htype k hlt hqk
              · have : k = i := Fin.ext heq; subst this; exact (hinf1 hqk).1
            · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk2) with hlt2 | heq2
              · change c1.bridgeIdx k1 < c1.bridgeIdx k2
                rw [(hagr1 k1 (by omega)).1, (hagr1 k2 hlt2).1]; exact hmono k1 k2 (by omega) hlt2 hq1 hq2 hlt
              · have : k2 = i := Fin.ext heq2; subst this
                exact (hinf1 hq2).2 k1 (by omega) hq1
          | succ d ihd =>
            intro hle
            rcases ihd (by omega) with ⟨ht, hm⟩
            let p := pos + 1 + d
            have hp : p < qs.length := by omega
            have hstep : extendM (d + 1) = nextM p (extendM d) := rfl
            rw [hstep]
            dsimp only [nextM]
            rw [dite_eq_left hp]
            by_cases hqp : qs[p] = .inf
            · rw [dite_eq_left hqp]
              let bound := maxFin (fun j : Fin p => extendM d ⟨j.val, by omega⟩ + 1)
              have haSpec := Classical.choose_spec (hbtype_inf ⟨p, hp⟩ hqp bound)
              refine ⟨fun k hk hqk => ?_, fun k1 k2 hk1 hk2 hq1 hq2 hlt => ?_⟩
              · by_cases hkp : k.val = p
                · rw [ite_eq_left hkp]
                  have : k = ⟨p, hp⟩ := Fin.ext hkp; subst this; exact haSpec.2
                · rw [ite_eq_right hkp]; exact ht k (by omega) hqk
              · by_cases hk2p : k2.val = p
                · have hk1ne : k1.val ≠ p := by omega
                  rw [ite_eq_right hk1ne, ite_eq_left hk2p]
                  have hltB : extendM d k1 < bound := by
                    have := le_maxFin (fun j : Fin p => extendM d ⟨j.val, by omega⟩ + 1) ⟨k1.val, by omega⟩
                    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) this
                  exact Nat.lt_of_lt_of_le hltB haSpec.1
                · have hk1ne : k1.val ≠ p := by omega
                  rw [ite_eq_right hk1ne, ite_eq_right hk2p]
                  exact hm k1 k2 (by omega) (by omega) hq1 hq2 hlt
            · rw [dite_eq_right hqp]
              refine ⟨fun k hk hqk => ?_, fun k1 k2 hk1 hk2 hq1 hq2 hlt => ?_⟩
              · have hne : k.val ≠ p := fun heq => by
                  cases k with
                  | mk kv hkLt => dsimp only at heq hqk; subst heq; exact hqp hqk
                exact ht k (by omega) hqk
              · have hne2 : k2.val ≠ p := fun heq => by
                  cases k2 with
                  | mk kv hkLt => dsimp only at heq hq2; subst heq; exact hqp hq2
                exact hm k1 k2 (by omega) (by omega) hq1 hq2 hlt
        rcases hmFull_valid rem (by omega) with ⟨htF, hmF⟩
        exact ⟨⟨mFull, c1.branchBit⟩,
          ⟨fun k hk => htF k (by omega) hk, fun k1 k2 hk1 hk2 hlt => hmF k1 k2 (by omega) (by omega) hk1 hk2 hlt⟩,
          fun k hle => ⟨hmFull_le rem k hle, rfl⟩⟩
      -- Helper: transport `EvalPrefix` across `qs.drop pos = qs[i] :: qs.drop (pos + 1)` cleanly!
      -- Given a witness choice `c1` extending `c0` at `i`, `ih` gives `EvalPrefix (qs.drop (pos + 1))`
      -- for `ys_tail`, which by causal independence matches `wordOf cFull i` at coordinate `i`!
      have hlub : ∀ (c1 : ChoiceData qs),
          (∀ k : Fin qs.length, k.val < pos → c1.bridgeIdx k = c0.bridgeIdx k ∧ c1.branchBit k = c0.branchBit k) →
          (qs[i] = .inf → btype (c1.bridgeIdx i) = i ∧
            ∀ k : Fin qs.length, k.val < pos → qs[k] = .inf → c1.bridgeIdx k < c1.bridgeIdx i) →
          ∀ (y_i : Nat → Γ),
          (∀ cFull : ChoiceData qs, ValidChoice btype cFull →
            (∀ k : Fin qs.length, k.val ≤ pos → cFull.bridgeIdx k = c1.bridgeIdx k ∧ cFull.branchBit k = c1.branchBit k) →
            wordOf cFull i = y_i) →
          EvalPrefix (qs.drop (pos + 1)) (fun ys =>
            ∃ c : ChoiceData qs, ValidChoice btype c ∧
              (∀ k : Fin qs.length, k.val < pos → c.bridgeIdx k = c0.bridgeIdx k ∧ c.branchBit k = c0.branchBit k) ∧
              ∀ j : Fin (qs[i] :: qs.drop (pos + 1)).length,
                wordOf c ⟨pos + j.val, by have := j.isLt; simp at this; omega⟩ = finCons y_i ys j) := by
        intro c1 hagr1 hinf1 y_i hy_i
        have hih := ih (pos + 1) (by omega) c1
          (fun k hk hqk => by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
            · rw [(hagr1 k hlt).1]; exact htype k hlt hqk
            · have : k = i := Fin.ext heq; subst this; exact (hinf1 hqk).1)
          (fun k1 k2 hk1 hk2 hq1 hq2 hlt => by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk2) with hlt2 | heq2
            · rw [(hagr1 k1 (by omega)).1, (hagr1 k2 hlt2).1]; exact hmono k1 k2 (by omega) hlt2 hq1 hq2 hlt
            · have : k2 = i := Fin.ext heq2; subst this; exact (hinf1 hq2).2 k1 (by omega) hq1)
        refine evalPrefix_mono (fun ys ⟨c, hc, hagrC, hys⟩ => ?_) hih
        refine ⟨c, hc, fun k hk => ?_, fun j => ?_⟩
        · exact ⟨(hagrC k (by omega)).1.trans (hagr1 k hk).1, (hagrC k (by omega)).2.trans (hagr1 k hk).2⟩
        · cases j with
          | mk val isLt =>
            cases val with
            | zero =>
              simp only [Nat.add_zero, finCons_zero]
              exact hy_i c hc (fun k hle => hagrC k (by omega))
            | succ v =>
              have hvLt : v < (qs.drop (pos + 1)).length := by
                have : (qs[i] :: qs.drop (pos + 1)).length = (qs.drop (pos + 1)).length + 1 := rfl
                omega
              have hcons : finCons y_i ys ⟨v + 1, isLt⟩ = ys ⟨v, hvLt⟩ := finCons_succ y_i ys ⟨v, hvLt⟩
              rw [hcons]
              have hfin : (⟨pos + (v + 1), by simp at isLt; omega⟩ : Fin qs.length) =
                  ⟨pos + 1 + v, by simp at isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hfin]
              exact hys ⟨v, hvLt⟩
      -- Now split on `qs[i]` (`ex` / `inf` / `unc`)!
      -- Transport `qs.drop pos = qs[i] :: qs.drop (pos + 1)` cleanly via `evalPrefix_cast`!
      suffices hgoal : EvalPrefix (qs[i] :: qs.drop (pos + 1)) (fun ys =>
          ∃ c : ChoiceData qs, ValidChoice btype c ∧
            (∀ k : Fin qs.length, k.val < pos → c.bridgeIdx k = c0.bridgeIdx k ∧ c.branchBit k = c0.branchBit k) ∧
            ∀ j : Fin (qs[i] :: qs.drop (pos + 1)).length,
              wordOf c ⟨pos + j.val, by have := j.isLt; simp at this; omega⟩ = ys j) by
        refine evalPrefix_cast hdrop.symm (fun ys1 ys2 hys12 ⟨c, hc, hagr, hys⟩ =>
          ⟨c, hc, hagr, fun j2 => ?_⟩) hgoal
        have hj1 : j2.val < (qs[i] :: qs.drop (pos + 1)).length := by rw [← hdrop]; exact j2.isLt
        exact (hys ⟨j2.val, hj1⟩).trans (hys12 ⟨j2.val, hj1⟩ j2 rfl)
      cases hqi : qs[i] with
      | ex =>
        rcases hstep_ih c0 (fun _ _ => ⟨rfl, rfl⟩) (fun h => by rw [hqi] at h; exact nomatch h) with
          ⟨cFull, hcFull, hagrFull⟩
        refine ⟨wordOf cFull i, hlub c0 (fun _ _ => ⟨rfl, rfl⟩) (fun h => by rw [hqi] at h; exact nomatch h)
          (wordOf cFull i) (fun c' hc' hagr' => ?_)⟩
        exact hcausal c' cFull hc' hcFull i (fun k hle =>
          ⟨(hagr' k hle).1.trans (hagrFull k hle).1.symm, (hagr' k hle).2.trans (hagrFull k hle).2.symm⟩)
      | inf =>
        -- Pick strictly increasing sequence of block indices `mSeq : Nat → Nat` strictly above all `c0.bridgeIdx k` (`k < pos`)
        -- with `btype (mSeq n) = i`!
        let M0 := maxFin (fun j : Fin pos => c0.bridgeIdx ⟨j.val, by omega⟩ + 1)
        have hunb : ∀ N, ∃ a ≥ N, M0 ≤ a ∧ btype a = i := fun N => by
          rcases hbtype_inf i hqi (max N M0) with ⟨a, ha, hba⟩
          exact ⟨a, Nat.le_trans (Nat.le_max_left N M0) ha, Nat.le_trans (Nat.le_max_right N M0) ha, hba⟩
        rcases strictMono_of_unbounded (fun a => M0 ≤ a ∧ btype a = i) hunb with ⟨mSeq, hmSeq_mono, hmSeq_spec⟩
        let cOf (n : Nat) : ChoiceData qs :=
          ⟨fun k => if k = i then mSeq n else c0.bridgeIdx k, c0.branchBit⟩
        have hcOf_ext : ∀ n, ∃ cFull : ChoiceData qs, ValidChoice btype cFull ∧
            (∀ k : Fin qs.length, k.val ≤ pos →
              cFull.bridgeIdx k = (cOf n).bridgeIdx k ∧ cFull.branchBit k = (cOf n).branchBit k) := fun n =>
          hstep_ih (cOf n)
            (fun k hk => ⟨by
              have hne : k ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hk
              simp [cOf, hne], rfl⟩)
            (fun _ => ⟨by simp [cOf, (hmSeq_spec n).2], fun k hk _ => by
              have hne : k ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hk
              simp only [cOf, ite_eq_right hne, ite_true]
              have hltM0 : c0.bridgeIdx k < M0 :=
                Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_maxFin (fun j : Fin pos => c0.bridgeIdx ⟨j.val, by omega⟩ + 1) ⟨k.val, hk⟩)
              exact Nat.lt_of_lt_of_le hltM0 (hmSeq_spec n).1⟩)
        let cFullOf (n : Nat) := Classical.choose (hcOf_ext n)
        have hcFullOf := fun n => Classical.choose_spec (hcOf_ext n)
        -- Show `n ↦ wordOf (cFullOf n) i` is INJECTIVE: for `n1 < n2`, on block `a = mSeq n1`,
        -- `cFullOf n1` crosses bridge `i` while `cFullOf n2` stays at baseline level `qLevel qs i`!
        have hinjY : Function.Injective (fun n => wordOf (cFullOf n) i) := by
          intro n1 n2 heq
          suffices hne : ∀ a b, a < b → wordOf (cFullOf a) i ≠ wordOf (cFullOf b) i by
            rcases Nat.lt_trichotomy n1 n2 with hlt | hEq | hgt
            · exact absurd heq (hne n1 n2 hlt)
            · exact hEq
            · exact absurd heq.symm (hne n2 n1 hgt)
          intro n1 n2 hlt heq'
          let a := mSeq n1
          have hba : btype a = i := (hmSeq_spec n1).2
          have hinf_a : qs[btype a] = .inf :=
            (congrArg (fun k : Fin qs.length => qs[k]) hba).trans hqi
          have hbr : IsBridgeBlock M u pStar (T a) (T (a + 1)) (btype a) hinf_a := by
            have h := hcyc a; dsimp only [IsTypeKBlock] at h; rw [dite_eq_left hinf_a] at h; exact h
          rcases (Classical.choose_spec (Classical.choose_spec hbr)).2.2.2 with ⟨td, htd1, htd2, hneq⟩
          have hge0 : T 0 ≤ td := by
            have : T 0 ≤ T a := by
              cases a with
              | zero => exact Nat.le_refl _
              | succ m => exact Nat.le_of_lt (hT 0 (m + 1) (Nat.zero_lt_succ m))
            omega
          have hblk_td : blkOf td hge0 = a :=
            block_unique hT (Classical.choose_spec (exists_block_of_ge hT hge0)) ⟨htd1, htd2⟩
          have hval := congrFun heq' td
          dsimp only [wordOf] at hval
          rw [dite_eq_left hge0, dite_eq_left hge0, hblk_td] at hval
          dsimp only [selWord] at hval
          rw [dite_eq_left hinf_a, dite_eq_left hinf_a] at hval
          have hhit1 : (cFullOf n1).bridgeIdx (btype a) = a := by
            rw [hba, ((hcFullOf n1).2 i (Nat.le_refl pos)).1]; simp [cOf, a]
          have hhit2 : (cFullOf n2).bridgeIdx (btype a) ≠ a := by
            rw [hba, ((hcFullOf n2).2 i (Nat.le_refl pos)).1]
            simp only [cOf, ite_true]
            exact Nat.ne_of_gt (hmSeq_mono n1 n2 hlt)
          rw [ite_eq_left hhit1, ite_eq_right hhit2] at hval
          -- Show `blockLevel (cFullOf n2) a = qLevel qs i`!
          have hbl2 : blockLevel (cFullOf n2) a = qLevel qs (btype a).val := by
            -- `blockLevel (cFullOf n1) a = qLevel qs i` by `blockLevel_at_bridge`; and for all `k`:
            -- `k < i → bridgeIdx k < mSeq n1 = a`; `k ≥ i → bridgeIdx k ≥ mSeq n2 > a`!
            have hbl1 : blockLevel (cFullOf n1) a = qLevel qs (btype a).val := by
              conv => lhs; rw [← hhit1]
              exact blockLevel_at_bridge (hcFullOf n1).1 (btype a) hinf_a
            rw [← hbl1]
            dsimp only [blockLevel]
            congr 1
            apply List.filter_congr
            intro k _
            cases hqk : qs[k] with
            | ex => rfl
            | unc => rfl
            | inf =>
              simp only [beq_self_eq_true, Bool.true_and, decide_eq_decide]
              by_cases hklt : k.val < pos
              · have h1 : (cFullOf n1).bridgeIdx k = c0.bridgeIdx k := by
                  have := ((hcFullOf n1).2 k (Nat.le_of_lt hklt)).1
                  have hne : k ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hklt
                  simpa [cOf, hne] using this
                have h2 : (cFullOf n2).bridgeIdx k = c0.bridgeIdx k := by
                  have := ((hcFullOf n2).2 k (Nat.le_of_lt hklt)).1
                  have hne : k ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hklt
                  simpa [cOf, hne] using this
                rw [h1, h2]
              · have hge1 : a ≤ (cFullOf n1).bridgeIdx k := by
                  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hklt) with heqk | hgtk
                  · have : k = i := Fin.ext heqk.symm; subst this; rw [← hba, hhit1]; exact Nat.le_refl _
                  · have hlt' := (hcFullOf n1).1.2 i k hqi hqk hgtk
                    rw [← hba, hhit1] at hlt'; exact Nat.le_of_lt hlt'
                have hge2 : a ≤ (cFullOf n2).bridgeIdx k := by
                  have h2i : a < (cFullOf n2).bridgeIdx i := by
                    rw [((hcFullOf n2).2 i (Nat.le_refl pos)).1]; simp only [cOf, ite_true]
                    exact hmSeq_mono n1 n2 hlt
                  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hklt) with heqk | hgtk
                  · have : k = i := Fin.ext heqk.symm; subst this; exact Nat.le_of_lt h2i
                  · exact Nat.le_of_lt (Nat.lt_trans h2i ((hcFullOf n2).1.2 i k hqi hqk hgtk))
                omega
          have hfin : (⟨blockLevel (cFullOf n2) a, Nat.lt_succ_of_le (blockLevel_le_numInf (cFullOf n2) a)⟩ : Fin (numInf qs + 1)) =
              ⟨qLevel qs (btype a).val, by
                have := qSettle_le_numInf qs (btype a); dsimp only [qSettle] at this; rw [ite_eq_left hinf_a] at this; omega⟩ :=
            Fin.ext hbl2
          rw [hfin, ← hba] at hval
          exact hneq hval
        refine ⟨fun n => wordOf (cFullOf n) i, hinjY, fun n => ?_⟩
        refine hlub (cOf n)
          (fun k hk => ⟨by
            have hne : k ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hk
            simp [cOf, hne], rfl⟩)
          (fun _ => ⟨by simp [cOf, (hmSeq_spec n).2], fun k hk _ => by
            have hne : k ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hk
            simp only [cOf, ite_eq_right hne, ite_true]
            exact Nat.lt_of_lt_of_le
              (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_maxFin (fun j : Fin pos => c0.bridgeIdx ⟨j.val, by omega⟩ + 1) ⟨k.val, hk⟩))
              (hmSeq_spec n).1⟩)
          (wordOf (cFullOf n) i) (fun c' hc' hagr' => ?_)
        exact hcausal c' (cFullOf n) hc' (hcFullOf n).1 i (fun k hle =>
          ⟨(hagr' k hle).1.trans ((hcFullOf n).2 k hle).1.symm,
           (hagr' k hle).2.trans ((hcFullOf n).2 k hle).2.symm⟩)
      | unc =>
        -- Pick infinitely many Type-`i` blocks strictly above all `c0.bridgeIdx k` (`k < pos`)!
        let M0 := maxFin (fun j : Fin pos => c0.bridgeIdx ⟨j.val, by omega⟩ + 1)
        have hunb : ∀ N, ∃ a ≥ N, M0 ≤ a ∧ btype a = i := fun N => by
          rcases hbtype_unc i hqi (max N M0) with ⟨a, ha, hba⟩
          exact ⟨a, Nat.le_trans (Nat.le_max_left N M0) ha, Nat.le_trans (Nat.le_max_right N M0) ha, hba⟩
        rcases strictMono_of_unbounded (fun a => M0 ≤ a ∧ btype a = i) hunb with ⟨uSeq, huSeq_mono, huSeq_spec⟩
        -- For every binary sequence `β : Nat → Bool`, define choice `cOf β` setting `branchBit i (uSeq n) = β n`!
        let cOf (β : Nat → Bool) : ChoiceData qs :=
          ⟨c0.bridgeIdx, fun k a =>
            if k = i then
              if h : ∃ n, uSeq n = a then β (Classical.choose h) else false
            else c0.branchBit k a⟩
        have hcOf_ext : ∀ β, ∃ cFull : ChoiceData qs, ValidChoice btype cFull ∧
            (∀ k : Fin qs.length, k.val ≤ pos →
              cFull.bridgeIdx k = (cOf β).bridgeIdx k ∧ cFull.branchBit k = (cOf β).branchBit k) := fun β =>
          hstep_ih (cOf β)
            (fun k hk => ⟨rfl, by
              have hne : k ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hk
              funext a; simp [cOf, hne]⟩)
            (fun h => by rw [hqi] at h; exact nomatch h)
        let cFullOf (β : Nat → Bool) := Classical.choose (hcOf_ext β)
        have hcFullOf := fun β => Classical.choose_spec (hcOf_ext β)
        -- Show `β ↦ wordOf (cFullOf β) i` is INJECTIVE (Cantor embedding into `EvalPrefix` → `UncountablePred`!)
        have hinjCantor : Function.Injective (fun β : Nat → Bool => wordOf (cFullOf β) i) := by
          intro β1 β2 heq
          funext n
          exact Classical.byContradiction fun hne => by
            let a := uSeq n
            have hba : btype a = i := (huSeq_spec n).2
            have hunc_a : qs[btype a] = .unc :=
              (congrArg (fun k : Fin qs.length => qs[k]) hba).trans hqi
            have hni_a : qs[btype a] ≠ .inf := by rw [hunc_a]; decide
            have hbr : IsBranchBlock M u pStar (T a) (T (a + 1)) (btype a) hunc_a := by
              have h := hcyc a; dsimp only [IsTypeKBlock] at h
              rw [dite_eq_right hni_a, dite_eq_left hunc_a] at h; exact h
            have hspec := Classical.choose_spec (Classical.choose_spec hbr)
            rcases hspec.2.2.2.2 with ⟨td, htd1, htd2, hneq⟩
            have hge0 : T 0 ≤ td := by
              have : T 0 ≤ T a := by
                cases a with
                | zero => exact Nat.le_refl _
                | succ m => exact Nat.le_of_lt (hT 0 (m + 1) (Nat.zero_lt_succ m))
              omega
            have hblk_td : blkOf td hge0 = a :=
              block_unique hT (Classical.choose_spec (exists_block_of_ge hT hge0)) ⟨htd1, htd2⟩
            -- For BOTH `β1, β2`, `blockLevel (cFullOf β) a ≥ qLevel qs i = qSettle qs i`!
            have hbl_ge : ∀ β, qLevel qs (btype a).val ≤ blockLevel (cFullOf β) a := by
              intro β
              rw [← finRange_filter_lt_eq (btype a)]
              dsimp only [blockLevel]
              suffices hmono' : ∀ {α : Type _} (L : List α) (p1 p2 : α → Bool),
                  (∀ x, p1 x = true → p2 x = true) → (L.filter p1).length ≤ (L.filter p2).length from
                hmono' _ _ _ (fun k hk => by
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk ⊢
                  refine ⟨hk.1, ?_⟩
                  have hklt : k.val < pos := by rw [hba] at hk; exact hk.2
                  rw [((hcFullOf β).2 k (Nat.le_of_lt hklt)).1]
                  dsimp only [cOf]
                  exact Nat.lt_of_lt_of_le
                    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_maxFin (fun j : Fin pos => c0.bridgeIdx ⟨j.val, by omega⟩ + 1) ⟨k.val, hklt⟩))
                    (huSeq_spec n).1)
              intro α L p1 p2 himp
              induction L with
              | nil => exact Nat.le_refl 0
              | cons x xs ih' =>
                simp only [List.filter_cons]
                cases hp1 : p1 x with
                | false => cases p2 x <;> simp <;> omega
                | true => rw [himp x hp1]; simp; omega
            have hbitOf : ∀ β, (cFullOf β).branchBit (btype a) a = β n := by
              intro β
              rw [hba, ((hcFullOf β).2 i (Nat.le_refl pos)).2]
              dsimp only [cOf]
              rw [ite_eq_left rfl]
              have hexn : ∃ m, uSeq m = a := ⟨n, rfl⟩
              rw [dite_eq_left hexn]
              have hch : Classical.choose hexn = n := huSeq_mono.inj _ _ (Classical.choose_spec hexn)
              rw [hch]
            have hval := congrFun heq td
            dsimp only [wordOf] at hval
            rw [dite_eq_left hge0, dite_eq_left hge0, hblk_td] at hval
            dsimp only [selWord] at hval
            rw [dite_eq_right hni_a, dite_eq_left hunc_a, dite_eq_right hni_a, dite_eq_left hunc_a] at hval
            have hnot1 : ¬ (blockLevel (cFullOf β1) a < qLevel qs (btype a).val) := by have := hbl_ge β1; omega
            have hnot2 : ¬ (blockLevel (cFullOf β2) a < qLevel qs (btype a).val) := by have := hbl_ge β2; omega
            rw [ite_eq_right hnot1, ite_eq_right hnot2, hbitOf β1, hbitOf β2] at hval
            -- By Agreement Invariant (since `qSettle qs (btype a) = qLevel qs (btype a)`), both sides agree with level `s0`!
            have htau_i : qSettle qs (btype a) = qLevel qs (btype a).val := by
              dsimp only [qSettle]; rw [ite_eq_right hni_a]
            let s0 : Fin (numInf qs + 1) := ⟨qLevel qs (btype a).val, Nat.lt_succ_of_le (qLevel_le_numInf qs (btype a).val)⟩
            have hagr0 : ∀ s : Fin (numInf qs + 1), s0.val ≤ s.val →
                (getBranch a hunc_a).1 s (btype a) td = (getBranch a hunc_a).1 s0 (btype a) td := fun s hs =>
              hspec.1.1 (btype a) s s0 (by rw [htau_i]; exact hs) (by rw [htau_i]; exact Nat.le_refl _) td htd1 htd2
            have hagr1 : ∀ s : Fin (numInf qs + 1), s0.val ≤ s.val →
                (getBranch a hunc_a).2 s (btype a) td = (getBranch a hunc_a).2 s0 (btype a) td := fun s hs =>
              hspec.2.1.1 (btype a) s s0 (by rw [htau_i]; exact hs) (by rw [htau_i]; exact Nat.le_refl _) td htd1 htd2
            rw [← hba] at hval
            cases hb1 : β1 n <;> cases hb2 : β2 n
            · exact hne (hb1.trans hb2.symm)
            · rw [hb1, hb2] at hval
              simp only [Bool.false_eq_true, ite_false, ite_true] at hval
              rw [hagr0 _ (hbl_ge β1), hagr1 _ (hbl_ge β2)] at hval
              exact hneq hval
            · rw [hb1, hb2] at hval
              simp only [Bool.false_eq_true, ite_false, ite_true] at hval
              rw [hagr1 _ (hbl_ge β1), hagr0 _ (hbl_ge β2)] at hval
              exact hneq hval.symm
            · exact hne (hb1.trans hb2.symm)
        refine uncountable_of_cantor_embed _ (fun β => wordOf (cFullOf β) i) (fun β => ?_) hinjCantor
        refine hlub (cOf β)
          (fun k hk => ⟨rfl, by
            have hne : k ≠ i := fun h => by subst h; exact Nat.lt_irrefl _ hk
            funext a; simp [cOf, hne]⟩)
          (fun h => by rw [hqi] at h; exact nomatch h)
          (wordOf (cFullOf β) i) (fun c' hc' hagr' => ?_)
        exact hcausal c' (cFullOf β) hc' (hcFullOf β).1 i (fun k hle =>
          ⟨(hagr' k hle).1.trans ((hcFullOf β).2 k hle).1.symm,
           (hagr' k hle).2.trans ((hcFullOf β).2 k hle).2.symm⟩)

/-! ## 5. Theorem III.5, Direction `(1) → (2)` (Completeness by Induction on `ℓ`) -/

/-- Lift a segment run of `peelNBA M` on `(u, y0)` reading `w` to `M` on `u` reading `finCons y0 w`. -/
theorem segRun_of_peel {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    {M : NBA A Γ Q (ℓ + 1)} {u : Nat → A} {y0 : Nat → Γ} {w : Fin ℓ → Nat → Γ}
    {t1 t2 : Nat} {p q : Q} {needF : Bool}
    (h : SegRun (peelNBA M) (fun t => (u t, y0 t)) w t1 t2 p q needF) :
    SegRun M u (finCons y0 w) t1 t2 p q needF := by
  rcases h with ⟨ρ, h1, h2, htr, hF⟩
  refine ⟨ρ, h1, h2, fun t ht1 ht2 => ?_, hF⟩
  have hstep : finCons (y0 t) (fun i => w i t) = fun i => finCons y0 w i t := by
    funext i; dsimp only [finCons]; by_cases hi : i.val = 0 <;> simp [hi]
  rw [← hstep]
  exact htr t ht1 ht2

/-- Lift a prefix run of `peelNBA M` to `M`. -/
theorem hasPrefixRun_of_peel {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    {M : NBA A Γ Q (ℓ + 1)} {u : Nat → A} {y0 : Nat → Γ} {t0 : Nat} {p0 : Q}
    (h : HasPrefixRun (peelNBA M) (fun t => (u t, y0 t)) t0 p0) :
    HasPrefixRun M u t0 p0 := by
  rcases h with ⟨q0, w0, hinit, hseg⟩
  exact ⟨q0, finCons y0 w0, hinit, segRun_of_peel hseg⟩

/-- Arithmetic identities for prepending a non-`∃∞` quantifier (`q ≠ .inf`). -/
theorem numInf_cons_ne_inf {q : QKind} (hq : q ≠ .inf) (qs : List QKind) :
    numInf (q :: qs) = numInf qs := by
  cases q with
  | inf => exact absurd rfl hq
  | ex => dsimp only [numInf]; rw [List.count_cons]; change List.count QKind.inf qs + 0 = _; omega
  | unc => dsimp only [numInf]; rw [List.count_cons]; change List.count QKind.inf qs + 0 = _; omega

theorem qLevel_cons_ne_inf {q : QKind} (hq : q ≠ .inf) (qs : List QKind) (i : Nat) :
    qLevel (q :: qs) (i + 1) = qLevel qs i := by
  cases q with
  | inf => exact absurd rfl hq
  | ex => dsimp only [qLevel]; rw [List.take_succ_cons, List.count_cons]; change List.count QKind.inf (qs.take i) + 0 = _; omega
  | unc => dsimp only [qLevel]; rw [List.take_succ_cons, List.count_cons]; change List.count QKind.inf (qs.take i) + 0 = _; omega

theorem qSettle_cons_ne_inf_succ {q : QKind} (hq : q ≠ .inf) (qs : List QKind) (i : Fin qs.length) :
    qSettle (q :: qs) i.succ = qSettle qs i := by
  dsimp only [qSettle]
  have hget : (q :: qs)[i.succ] = qs[i] := rfl
  rw [hget, Fin.val_succ, qLevel_cons_ne_inf hq qs i.val]

/-- Arithmetic identities for prepending `Q_0 = ∃∞`. -/
theorem numInf_cons_inf (qs : List QKind) : numInf (.inf :: qs) = numInf qs + 1 := by
  dsimp only [numInf]; rw [List.count_cons]; rfl

theorem qLevel_cons_inf (qs : List QKind) (i : Nat) :
    qLevel (.inf :: qs) (i + 1) = qLevel qs i + 1 := by
  dsimp only [qLevel]; rw [List.take_succ_cons, List.count_cons]; rfl

theorem qSettle_cons_inf_zero (qs : List QKind) :
    qSettle (.inf :: qs) ⟨0, Nat.zero_lt_succ _⟩ = 1 := by
  dsimp only [qSettle, qLevel]; simp

theorem qSettle_cons_inf_succ (qs : List QKind) (i : Fin qs.length) :
    qSettle (.inf :: qs) i.succ = qSettle qs i + 1 := by
  dsimp only [qSettle]
  have hget : (QKind.inf :: qs)[i.succ] = qs[i] := rfl
  rw [hget, Fin.val_succ, qLevel_cons_inf qs i.val]
  split <;> omega

/-- Lift a baseline of `peelNBA M` (for `q :: qs` with `q ≠ .inf`) to a baseline of `M`. -/
theorem liftBaseline_ne_inf {A : Type u} {Γ : Type v} {Q : Type w}
    {q : QKind} (hq : q ≠ .inf) {qs : List QKind}
    {M : NBA A Γ Q (q :: qs).length} {u : Nat → A} {y0 : Nat → Γ}
    {pStar : Fin (numInf qs + 1) → Q} {t1 t2 : Nat}
    {W : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ}
    (hW : IsBaseline (peelNBA M) (fun t => (u t, y0 t)) pStar t1 t2 W) :
    let hnum : numInf (q :: qs) = numInf qs := numInf_cons_ne_inf hq qs
    let pStar' : Fin (numInf (q :: qs) + 1) → Q := fun s => pStar ⟨s.val, by omega⟩
    let W' : Fin (numInf (q :: qs) + 1) → Fin (q :: qs).length → Nat → Γ :=
      fun s => finCons y0 (W ⟨s.val, by omega⟩)
    IsBaseline M u pStar' t1 t2 W' := by
  intro hnum pStar' W'
  refine ⟨?_, ?_⟩
  · intro i s1 s2 hs1 hs2 t ht1 ht2
    cases i with
    | mk val isLt =>
      cases val with
      | zero =>
        change finCons y0 (W ⟨s1.val, by omega⟩) ⟨0, isLt⟩ t = finCons y0 (W ⟨s2.val, by omega⟩) ⟨0, isLt⟩ t
        rw [finCons_zero, finCons_zero]
      | succ v =>
        let j : Fin qs.length := ⟨v, Nat.lt_of_succ_lt_succ isLt⟩
        have hfin : (⟨v + 1, isLt⟩ : Fin (q :: qs).length) = j.succ := rfl
        rw [hfin] at hs1 hs2 ⊢
        change finCons y0 (W ⟨s1.val, by omega⟩) j.succ t = finCons y0 (W ⟨s2.val, by omega⟩) j.succ t
        rw [finCons_succ, finCons_succ]
        rw [qSettle_cons_ne_inf_succ hq qs j] at hs1 hs2
        exact hW.1 j ⟨s1.val, by omega⟩ ⟨s2.val, by omega⟩ hs1 hs2 t ht1 ht2
  · intro s
    have hbeq : (s.val == numInf (q :: qs)) = (s.val == numInf qs) := congrArg (s.val == ·) hnum
    rw [hbeq]
    exact segRun_of_peel (hW.2 ⟨s.val, by omega⟩)

/-- Lift a Type-`j` block of `peelNBA M` to a Type-`j.succ` block of `M` when `q ≠ .inf`. -/
theorem liftTypeKBlock_ne_inf {A : Type u} {Γ : Type v} {Q : Type w}
    {q : QKind} (hq : q ≠ .inf) {qs : List QKind}
    {M : NBA A Γ Q (q :: qs).length} {u : Nat → A} {y0 : Nat → Γ}
    {pStar : Fin (numInf qs + 1) → Q} {t1 t2 : Nat} {j : Fin qs.length}
    (hblk : IsTypeKBlock (peelNBA M) (fun t => (u t, y0 t)) pStar t1 t2 j) :
    let hnum : numInf (q :: qs) = numInf qs := numInf_cons_ne_inf hq qs
    let pStar' : Fin (numInf (q :: qs) + 1) → Q := fun s => pStar ⟨s.val, by omega⟩
    IsTypeKBlock M u pStar' t1 t2 j.succ := by
  intro hnum pStar'
  dsimp only [IsTypeKBlock] at hblk ⊢
  have hget : (q :: qs)[j.succ] = qs[j] := rfl
  by_cases h1 : qs[j] = .inf
  · have h1' : (q :: qs)[j.succ] = .inf := h1
    rw [dite_eq_left h1] at hblk
    rw [dite_eq_left h1']
    rcases hblk with ⟨W, d, hW, hsegD, hagrD, ⟨td, htd1, htd2, hneqD⟩⟩
    refine ⟨fun s => finCons y0 (W ⟨s.val, by omega⟩), finCons y0 d,
      liftBaseline_ne_inf hq hW, ?_, ?_, ?_⟩
    · have hql : qLevel (q :: qs) j.succ.val = qLevel qs j.val := qLevel_cons_ne_inf hq qs j.val
      have h1fin : pStar' ⟨qLevel (q :: qs) j.succ.val, by have := qLevel_le_numInf (q :: qs) j.succ.val; omega⟩ =
          pStar ⟨qLevel qs j.val, by have := qLevel_le_numInf qs j.val; omega⟩ := by
        dsimp only [pStar']; congr 1; exact Fin.ext hql
      have h2fin : pStar' ⟨qLevel (q :: qs) j.succ.val + 1, by
            have := qSettle_le_numInf (q :: qs) j.succ; dsimp only [qSettle] at this; rw [ite_eq_left h1'] at this; omega⟩ =
          pStar ⟨qLevel qs j.val + 1, by
            have := qSettle_le_numInf qs j; dsimp only [qSettle] at this; rw [ite_eq_left h1] at this; omega⟩ := by
        dsimp only [pStar']; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [h1fin, h2fin]
      exact segRun_of_peel hsegD
    · intro i hi t ht1 ht2
      cases i with
      | mk val isLt =>
        cases val with
        | zero =>
          change finCons y0 d ⟨0, isLt⟩ t = finCons y0 (W _) ⟨0, isLt⟩ t
          rw [finCons_zero, finCons_zero]
        | succ v =>
          let i' : Fin qs.length := ⟨v, Nat.lt_of_succ_lt_succ isLt⟩
          have hfin : (⟨v + 1, isLt⟩ : Fin (q :: qs).length) = i'.succ := rfl
          rw [hfin]
          change finCons y0 d i'.succ t = finCons y0 (W ⟨qLevel (q :: qs) j.succ.val, _⟩) i'.succ t
          rw [finCons_succ, finCons_succ]
          have hql : (⟨qLevel (q :: qs) j.succ.val, by have := qLevel_le_numInf (q :: qs) j.succ.val; omega⟩ : Fin (numInf qs + 1)) =
              ⟨qLevel qs j.val, by have := qLevel_le_numInf qs j.val; omega⟩ := Fin.ext (qLevel_cons_ne_inf hq qs j.val)
          rw [hql]
          exact hagrD i' (Nat.lt_of_succ_lt_succ hi) t ht1 ht2
    · refine ⟨td, htd1, htd2, ?_⟩
      change finCons y0 d j.succ td ≠ finCons y0 (W ⟨qLevel (q :: qs) j.succ.val, _⟩) j.succ td
      rw [finCons_succ, finCons_succ]
      have hql : (⟨qLevel (q :: qs) j.succ.val, by have := qLevel_le_numInf (q :: qs) j.succ.val; omega⟩ : Fin (numInf qs + 1)) =
          ⟨qLevel qs j.val, by have := qLevel_le_numInf qs j.val; omega⟩ := Fin.ext (qLevel_cons_ne_inf hq qs j.val)
      rw [hql]
      exact hneqD
  · have h1' : (q :: qs)[j.succ] ≠ .inf := h1
    rw [dite_eq_right h1] at hblk
    rw [dite_eq_right h1']
    by_cases h2 : qs[j] = .unc
    · have h2' : (q :: qs)[j.succ] = .unc := h2
      rw [dite_eq_left h2] at hblk
      rw [dite_eq_left h2']
      rcases hblk with ⟨W0, W1, hW0, hW1, hlow, hleft, ⟨td, htd1, htd2, hneq⟩⟩
      refine ⟨fun s => finCons y0 (W0 ⟨s.val, by omega⟩), fun s => finCons y0 (W1 ⟨s.val, by omega⟩),
        liftBaseline_ne_inf hq hW0, liftBaseline_ne_inf hq hW1, ?_, ?_, ?_⟩
      · intro s hs i t ht1 ht2
        have hs' : s.val < qLevel qs j.val := by rw [← qLevel_cons_ne_inf hq qs j.val]; exact hs
        cases i with
        | mk val isLt =>
          cases val with
          | zero => change finCons y0 _ ⟨0, isLt⟩ t = finCons y0 _ ⟨0, isLt⟩ t; rw [finCons_zero, finCons_zero]
          | succ v =>
            let i' : Fin qs.length := ⟨v, Nat.lt_of_succ_lt_succ isLt⟩
            have hfin : (⟨v + 1, isLt⟩ : Fin (q :: qs).length) = i'.succ := rfl
            rw [hfin]; change finCons y0 _ i'.succ t = finCons y0 _ i'.succ t
            rw [finCons_succ, finCons_succ]
            exact hlow ⟨s.val, by omega⟩ hs' i' t ht1 ht2
      · intro i hi t ht1 ht2
        cases i with
        | mk val isLt =>
          cases val with
          | zero => change finCons y0 _ ⟨0, isLt⟩ t = finCons y0 _ ⟨0, isLt⟩ t; rw [finCons_zero, finCons_zero]
          | succ v =>
            let i' : Fin qs.length := ⟨v, Nat.lt_of_succ_lt_succ isLt⟩
            have hfin : (⟨v + 1, isLt⟩ : Fin (q :: qs).length) = i'.succ := rfl
            rw [hfin]; change finCons y0 _ i'.succ t = finCons y0 _ i'.succ t
            rw [finCons_succ, finCons_succ]
            have hql : (⟨qLevel (q :: qs) j.succ.val, by have := qLevel_le_numInf (q :: qs) j.succ.val; omega⟩ : Fin (numInf qs + 1)) =
                ⟨qLevel qs j.val, Nat.lt_succ_of_le (qLevel_le_numInf qs j.val)⟩ := Fin.ext (qLevel_cons_ne_inf hq qs j.val)
            rw [hql]
            exact hleft i' (Nat.lt_of_succ_lt_succ hi) t ht1 ht2
      · refine ⟨td, htd1, htd2, ?_⟩
        change finCons y0 _ j.succ td ≠ finCons y0 _ j.succ td
        rw [finCons_succ, finCons_succ]
        have hql : (⟨qLevel (q :: qs) j.succ.val, by have := qLevel_le_numInf (q :: qs) j.succ.val; omega⟩ : Fin (numInf qs + 1)) =
            ⟨qLevel qs j.val, Nat.lt_succ_of_le (qLevel_le_numInf qs j.val)⟩ := Fin.ext (qLevel_cons_ne_inf hq qs j.val)
        rw [hql]
        exact hneq
    · have h2' : (q :: qs)[j.succ] ≠ .unc := h2
      rw [dite_eq_right h2] at hblk
      rw [dite_eq_right h2']
      rcases hblk with ⟨W, hW⟩
      exact ⟨_, liftBaseline_ne_inf hq hW⟩

/-- Lift a baseline of `peelNBA M` (for `.inf :: qs`) by prepending a level-0 track `wLim`
    running from `p0Star` to `p0Star` on `[t1, t2)`. -/
theorem liftBaseline_inf {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} {M : NBA A Γ Q (QKind.inf :: qs).length}
    {u : Nat → A} {y0 : Nat → Γ} {wLim : Fin (QKind.inf :: qs).length → Nat → Γ}
    {p0Star : Q} {qStar : Fin (numInf qs + 1) → Q} {t1 t2 : Nat}
    {W : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ}
    (hlim : SegRun M u wLim t1 t2 p0Star p0Star false)
    (hW : IsBaseline (peelNBA M) (fun t => (u t, y0 t)) qStar t1 t2 W) :
    let pStar : Fin (numInf (.inf :: qs) + 1) → Q := fun s =>
      if _h0 : s.val = 0 then p0Star else qStar ⟨s.val - 1, by have := s.isLt; have := numInf_cons_inf qs; omega⟩
    let W' : Fin (numInf (.inf :: qs) + 1) → Fin (QKind.inf :: qs).length → Nat → Γ := fun s =>
      if _h0 : s.val = 0 then wLim else finCons y0 (W ⟨s.val - 1, by have := s.isLt; have := numInf_cons_inf qs; omega⟩)
    IsBaseline M u pStar t1 t2 W' := by
  intro pStar W'
  refine ⟨?_, ?_⟩
  · intro i s1 s2 hs1 hs2 t ht1 ht2
    cases i with
    | mk val isLt =>
      cases val with
      | zero =>
        have htau0 : qSettle (.inf :: qs) ⟨0, isLt⟩ = 1 := qSettle_cons_inf_zero qs
        rw [htau0] at hs1 hs2
        have hne1 : s1.val ≠ 0 := by omega
        have hne2 : s2.val ≠ 0 := by omega
        dsimp only [W']
        rw [dite_eq_right hne1, dite_eq_right hne2]
        change finCons y0 _ ⟨0, isLt⟩ t = finCons y0 _ ⟨0, isLt⟩ t
        rw [finCons_zero, finCons_zero]
      | succ v =>
        let j : Fin qs.length := ⟨v, Nat.lt_of_succ_lt_succ isLt⟩
        have hfin : (⟨v + 1, isLt⟩ : Fin (QKind.inf :: qs).length) = j.succ := rfl
        rw [hfin] at hs1 hs2 ⊢
        rw [qSettle_cons_inf_succ qs j] at hs1 hs2
        have hne1 : s1.val ≠ 0 := by omega
        have hne2 : s2.val ≠ 0 := by omega
        dsimp only [W']
        rw [dite_eq_right hne1, dite_eq_right hne2, finCons_succ, finCons_succ]
        exact hW.1 j
          ⟨s1.val - 1, by have := s1.isLt; have := numInf_cons_inf qs; omega⟩
          ⟨s2.val - 1, by have := s2.isLt; have := numInf_cons_inf qs; omega⟩
          (by dsimp only; omega) (by dsimp only; omega) t ht1 ht2
  · intro s
    by_cases h0 : s.val = 0
    · dsimp only [pStar, W']
      rw [dite_eq_left h0, dite_eq_left h0]
      have hbf : (s.val == numInf (.inf :: qs)) = false :=
        beq_false_of_ne (by have := numInf_cons_inf qs; omega)
      rw [hbf]
      exact hlim
    · dsimp only [pStar, W']
      rw [dite_eq_right h0, dite_eq_right h0]
      have hbf : (s.val == numInf (.inf :: qs)) = ((s.val - 1) == numInf qs) := by
        have hnum := numInf_cons_inf qs
        by_cases heq : s.val = numInf (.inf :: qs)
        · have heq' : s.val - 1 = numInf qs := by omega
          rw [beq_iff_eq.mpr heq, beq_iff_eq.mpr heq']
        · have hne' : s.val - 1 ≠ numInf qs := by omega
          rw [beq_false_of_ne heq, beq_false_of_ne hne']
      rw [hbf]
      exact segRun_of_peel (hW.2 ⟨s.val - 1, by have := s.isLt; have := numInf_cons_inf qs; omega⟩)

/-- Lift a Type-`j` block of `peelNBA M` to a Type-`j.succ` block of `M` when `Q_0 = ∃∞`. -/
theorem liftTypeKBlock_inf {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} {M : NBA A Γ Q (QKind.inf :: qs).length}
    {u : Nat → A} {y0 : Nat → Γ} {wLim : Fin (QKind.inf :: qs).length → Nat → Γ}
    {p0Star : Q} {qStar : Fin (numInf qs + 1) → Q} {t1 t2 : Nat} {j : Fin qs.length}
    (hlim : SegRun M u wLim t1 t2 p0Star p0Star false)
    (hblk : IsTypeKBlock (peelNBA M) (fun t => (u t, y0 t)) qStar t1 t2 j) :
    let pStar : Fin (numInf (.inf :: qs) + 1) → Q := fun s =>
      if _h0 : s.val = 0 then p0Star else qStar ⟨s.val - 1, by have := s.isLt; have := numInf_cons_inf qs; omega⟩
    IsTypeKBlock M u pStar t1 t2 j.succ := by
  intro pStar
  dsimp only [IsTypeKBlock] at hblk ⊢
  by_cases h1 : qs[j] = .inf
  · have h1' : (QKind.inf :: qs)[j.succ] = .inf := h1
    rw [dite_eq_left h1] at hblk
    rw [dite_eq_left h1']
    rcases hblk with ⟨W, d, hW, hsegD, hagrD, ⟨td, htd1, htd2, hneqD⟩⟩
    let W' : Fin (numInf (.inf :: qs) + 1) → Fin (QKind.inf :: qs).length → Nat → Γ := fun s =>
      if _h0 : s.val = 0 then wLim else finCons y0 (W ⟨s.val - 1, by have := s.isLt; have := numInf_cons_inf qs; omega⟩)
    have hql : qLevel (.inf :: qs) j.succ.val = qLevel qs j.val + 1 := qLevel_cons_inf qs j.val
    refine ⟨W', finCons y0 d, liftBaseline_inf hlim hW, ?_, ?_, ?_⟩
    · have hp1 : pStar ⟨qLevel (.inf :: qs) j.succ.val, by have := qLevel_le_numInf (.inf :: qs) j.succ.val; omega⟩ =
          qStar ⟨qLevel qs j.val, by have := qLevel_le_numInf qs j.val; omega⟩ := by
        dsimp only [pStar]
        have hne : qLevel (.inf :: qs) j.succ.val ≠ 0 := by omega
        rw [dite_eq_right hne]; congr 1; exact Fin.ext (by dsimp only; omega)
      have hp2 : pStar ⟨qLevel (.inf :: qs) j.succ.val + 1, by
            have := qSettle_le_numInf (.inf :: qs) j.succ; dsimp only [qSettle] at this; rw [ite_eq_left h1'] at this; omega⟩ =
          qStar ⟨qLevel qs j.val + 1, by
            have := qSettle_le_numInf qs j; dsimp only [qSettle] at this; rw [ite_eq_left h1] at this; omega⟩ := by
        dsimp only [pStar]
        have hne : qLevel (.inf :: qs) j.succ.val + 1 ≠ 0 := Nat.succ_ne_zero _
        rw [dite_eq_right hne]; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hp1, hp2]
      exact segRun_of_peel hsegD
    · intro i hi t ht1 ht2
      have hne : qLevel (.inf :: qs) j.succ.val ≠ 0 := by omega
      dsimp only [W']
      rw [dite_eq_right hne]
      have hfinS : (⟨qLevel (.inf :: qs) j.succ.val - 1, by have := qLevel_le_numInf (.inf :: qs) j.succ.val; have := numInf_cons_inf qs; omega⟩ : Fin (numInf qs + 1)) =
          ⟨qLevel qs j.val, by have := qLevel_le_numInf qs j.val; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfinS]
      cases i with
      | mk val isLt =>
        cases val with
        | zero =>
          change finCons y0 d ⟨0, isLt⟩ t = finCons y0 _ ⟨0, isLt⟩ t
          rw [finCons_zero, finCons_zero]
        | succ v =>
          let i' : Fin qs.length := ⟨v, Nat.lt_of_succ_lt_succ isLt⟩
          have hfin : (⟨v + 1, isLt⟩ : Fin (QKind.inf :: qs).length) = i'.succ := rfl
          rw [hfin, finCons_succ, finCons_succ]
          exact hagrD i' (Nat.lt_of_succ_lt_succ hi) t ht1 ht2
    · refine ⟨td, htd1, htd2, ?_⟩
      have hne : qLevel (.inf :: qs) j.succ.val ≠ 0 := by omega
      dsimp only [W']
      rw [dite_eq_right hne, finCons_succ, finCons_succ]
      have hfinS : (⟨qLevel (.inf :: qs) j.succ.val - 1, by have := qLevel_le_numInf (.inf :: qs) j.succ.val; have := numInf_cons_inf qs; omega⟩ : Fin (numInf qs + 1)) =
          ⟨qLevel qs j.val, by have := qLevel_le_numInf qs j.val; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfinS]
      exact hneqD
  · have h1' : (QKind.inf :: qs)[j.succ] ≠ .inf := h1
    rw [dite_eq_right h1] at hblk
    rw [dite_eq_right h1']
    by_cases h2 : qs[j] = .unc
    · have h2' : (QKind.inf :: qs)[j.succ] = .unc := h2
      rw [dite_eq_left h2] at hblk
      rw [dite_eq_left h2']
      rcases hblk with ⟨W0, W1, hW0, hW1, hlow, hleft, ⟨td, htd1, htd2, hneq⟩⟩
      let W0' : Fin (numInf (.inf :: qs) + 1) → Fin (QKind.inf :: qs).length → Nat → Γ := fun s =>
        if h0 : s.val = 0 then wLim else finCons y0 (W0 ⟨s.val - 1, by have := s.isLt; have := numInf_cons_inf qs; omega⟩)
      let W1' : Fin (numInf (.inf :: qs) + 1) → Fin (QKind.inf :: qs).length → Nat → Γ := fun s =>
        if h0 : s.val = 0 then wLim else finCons y0 (W1 ⟨s.val - 1, by have := s.isLt; have := numInf_cons_inf qs; omega⟩)
      have hql : qLevel (.inf :: qs) j.succ.val = qLevel qs j.val + 1 := qLevel_cons_inf qs j.val
      refine ⟨W0', W1', liftBaseline_inf hlim hW0, liftBaseline_inf hlim hW1, ?_, ?_, ?_⟩
      · intro s hs i t ht1 ht2
        by_cases h0 : s.val = 0
        · dsimp only [W0', W1']; rw [dite_eq_left h0, dite_eq_left h0]
        · dsimp only [W0', W1']; rw [dite_eq_right h0, dite_eq_right h0]
          cases i with
          | mk val isLt =>
            cases val with
            | zero => change finCons y0 _ ⟨0, isLt⟩ t = finCons y0 _ ⟨0, isLt⟩ t; rw [finCons_zero, finCons_zero]
            | succ v =>
              let i' : Fin qs.length := ⟨v, Nat.lt_of_succ_lt_succ isLt⟩
              have hfin : (⟨v + 1, isLt⟩ : Fin (QKind.inf :: qs).length) = i'.succ := rfl
              rw [hfin, finCons_succ, finCons_succ]
              exact hlow ⟨s.val - 1, by have := s.isLt; have := numInf_cons_inf qs; omega⟩ (by dsimp only; omega) i' t ht1 ht2
      · intro i hi t ht1 ht2
        have hne : qLevel (.inf :: qs) j.succ.val ≠ 0 := by omega
        dsimp only [W0', W1']
        rw [dite_eq_right hne, dite_eq_right hne]
        have hfinS : (⟨qLevel (.inf :: qs) j.succ.val - 1, by have := qLevel_le_numInf (.inf :: qs) j.succ.val; have := numInf_cons_inf qs; omega⟩ : Fin (numInf qs + 1)) =
            ⟨qLevel qs j.val, Nat.lt_succ_of_le (qLevel_le_numInf qs j.val)⟩ := Fin.ext (by dsimp only; omega)
        rw [hfinS]
        cases i with
        | mk val isLt =>
          cases val with
          | zero => change finCons y0 _ ⟨0, isLt⟩ t = finCons y0 _ ⟨0, isLt⟩ t; rw [finCons_zero, finCons_zero]
          | succ v =>
            let i' : Fin qs.length := ⟨v, Nat.lt_of_succ_lt_succ isLt⟩
            have hfin : (⟨v + 1, isLt⟩ : Fin (QKind.inf :: qs).length) = i'.succ := rfl
            rw [hfin, finCons_succ, finCons_succ]
            exact hleft i' (Nat.lt_of_succ_lt_succ hi) t ht1 ht2
      · refine ⟨td, htd1, htd2, ?_⟩
        have hne : qLevel (.inf :: qs) j.succ.val ≠ 0 := by omega
        dsimp only [W0', W1']
        rw [dite_eq_right hne, dite_eq_right hne, finCons_succ, finCons_succ]
        have hfinS : (⟨qLevel (.inf :: qs) j.succ.val - 1, by have := qLevel_le_numInf (.inf :: qs) j.succ.val; have := numInf_cons_inf qs; omega⟩ : Fin (numInf qs + 1)) =
            ⟨qLevel qs j.val, Nat.lt_succ_of_le (qLevel_le_numInf qs j.val)⟩ := Fin.ext (by dsimp only; omega)
        rw [hfinS]
        exact hneq
    · have h2' : (QKind.inf :: qs)[j.succ] ≠ .unc := h2
      rw [dite_eq_right h2] at hblk
      rw [dite_eq_right h2']
      rcases hblk with ⟨W, hW⟩
      exact ⟨_, liftBaseline_inf hlim hW⟩

/-- Extract a complete infinite run `(wFull, γ)` of `M` on `u` from a prefix run to `q0`
    and level-0 baseline runs from `q0` to `q0` on every `[T a, T (a+1))`, such that
    `γ (T a) = q0` for every `a`. -/
theorem extract_level0_run {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    {M : NBA A Γ Q ℓ} {u : Nat → A} {T : Nat → Nat} (hT : StrictMonoNat T) {q0 : Q}
    (hpref : HasPrefixRun M u (T 0) q0)
    (hloop : ∀ a, ∃ w : Fin ℓ → Nat → Γ, SegRun M u w (T a) (T (a + 1)) q0 q0 false) :
    ∃ (wFull : Fin ℓ → Nat → Γ) (γ : Nat → Q),
      M.IsRun u wFull γ ∧ ∀ a, γ (T a) = q0 := by
  classical
  rcases hpref with ⟨qinit, w0, hinit, ⟨ρ0, hρ0_0, hρ0_T0, hρ0_tr, _⟩⟩
  let Wblk : Nat → Fin ℓ → Nat → Γ := fun a => Classical.choose (hloop a)
  have hWblk : ∀ a, SegRun M u (Wblk a) (T a) (T (a + 1)) q0 q0 false := fun a => Classical.choose_spec (hloop a)
  let Rblk : Nat → Nat → Q := fun a => Classical.choose (hWblk a)
  have hRblk : ∀ a, Rblk a (T a) = q0 ∧ Rblk a (T (a + 1)) = q0 ∧
      (∀ t, T a ≤ t → t < T (a + 1) → M.step (Rblk a t) (u t) (fun i => Wblk a i t) (Rblk a (t + 1))) :=
    fun a => let s := Classical.choose_spec (hWblk a); ⟨s.1, s.2.1, s.2.2.1⟩
  let blkOf (t : Nat) (ht : T 0 ≤ t) : Nat := Classical.choose (exists_block_of_ge hT ht)
  let wFull : Fin ℓ → Nat → Γ := fun i t => if ht : T 0 ≤ t then Wblk (blkOf t ht) i t else w0 i t
  let γ : Nat → Q := fun t => if ht : T 0 ≤ t then Rblk (blkOf t ht) t else ρ0 t
  refine ⟨wFull, γ, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [γ]
    by_cases h0 : T 0 ≤ 0
    · rw [dite_eq_left h0]
      have hT0 : T 0 = 0 := by omega
      have hblk0 : blkOf 0 h0 = 0 := block_unique hT (Classical.choose_spec (exists_block_of_ge hT h0))
        ⟨h0, Nat.lt_of_le_of_lt (Nat.zero_le (T 0)) (hT 0 1 (Nat.lt_succ_self 0))⟩
      have hR0 : Rblk 0 0 = q0 := by have := (hRblk 0).1; rwa [hT0] at this
      rw [hblk0, hR0, ← hρ0_T0, hT0, hρ0_0]; exact hinit
    · rw [dite_eq_right h0, hρ0_0]; exact hinit
  · intro t
    dsimp only [γ, wFull]
    by_cases ht : T 0 ≤ t
    · rw [dite_eq_left ht]
      have ht1 : T 0 ≤ t + 1 := Nat.le_succ_of_le ht
      rw [dite_eq_left ht1]
      have hyl : (fun i => if ht' : T 0 ≤ t then Wblk (blkOf t ht') i t else w0 i t) =
          (fun i => Wblk (blkOf t ht) i t) := by funext i; rw [dite_eq_left ht]
      rw [hyl]
      let a := blkOf t ht
      have ha : T a ≤ t ∧ t < T (a + 1) := Classical.choose_spec (exists_block_of_ge hT ht)
      by_cases hlt : t + 1 < T (a + 1)
      · have hblk1 : blkOf (t + 1) ht1 = a :=
          block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1)) ⟨by omega, hlt⟩
        rw [hblk1]; exact (hRblk a).2.2 t ha.1 ha.2
      · have heq : t + 1 = T (a + 1) := by omega
        have hblk1 : blkOf (t + 1) ht1 = a + 1 :=
          block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1))
            ⟨by omega, by rw [heq]; exact hT (a + 1) (a + 2) (Nat.lt_succ_self _)⟩
        rw [hblk1, heq, (hRblk (a + 1)).1, ← (hRblk a).2.1, ← heq]
        exact (hRblk a).2.2 t ha.1 ha.2
    · rw [dite_eq_right ht]
      have hyl : (fun i => if ht' : T 0 ≤ t then Wblk (blkOf t ht') i t else w0 i t) =
          (fun i => w0 i t) := by funext i; rw [dite_eq_right ht]
      rw [hyl]
      by_cases ht1 : T 0 ≤ t + 1
      · rw [dite_eq_left ht1]
        have heq : t + 1 = T 0 := by omega
        have hblk1 : blkOf (t + 1) ht1 = 0 :=
          block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1))
            ⟨by omega, by rw [heq]; exact hT 0 1 (Nat.lt_succ_self 0)⟩
        rw [hblk1, heq, (hRblk 0).1, ← hρ0_T0, ← heq]
        exact hρ0_tr t (Nat.zero_le t) (by omega)
      · rw [dite_eq_right ht1]
        exact hρ0_tr t (Nat.zero_le t) (by omega)
  · intro a
    have hge0 : T 0 ≤ T a := by
      cases a with
      | zero => exact Nat.le_refl _
      | succ n => exact Nat.le_of_lt (hT 0 (n + 1) (Nat.zero_lt_succ n))
    dsimp only [γ]
    rw [dite_eq_left hge0]
    have hblka : blkOf (T a) hge0 = a :=
      block_unique hT (Classical.choose_spec (exists_block_of_ge hT hge0))
        ⟨Nat.le_refl _, hT a (a + 1) (Nat.lt_succ_self a)⟩
    rw [hblka]
    exact (hRblk a).1

/-- Extract a `SegRun` on `[t1, t2)` (`t1 ≤ t2`) from any infinite run `M.IsRun u w ρ`. -/
theorem segRun_of_isRun {A : Type u} {Γ : Type v} {Q : Type w} {ℓ : Nat}
    {M : NBA A Γ Q ℓ} {u : Nat → A} {w : Fin ℓ → Nat → Γ} {ρ : Nat → Q}
    (hrun : M.IsRun u w ρ) (t1 t2 : Nat) :
    SegRun M u w t1 t2 (ρ t1) (ρ t2) false :=
  ⟨ρ, rfl, rfl, fun t _ _ => hrun.2 t, fun h => nomatch h⟩

/-- **Theorem III.5, `(1) → (2)`**:
    For ANY finite `Γ, Q`, ANY quantifier prefix `qs`, ANY NBA `M`, ANY parameter `u`, and
    ANY infinite set `Aset` (`StrictMonoNat Aset`), `EvalPrefix qs (fun ys => M.Accepts u ys)`
    implies `BlockChainWitness M u Aset`! -/
theorem eval_to_blockChain {Γ : Type u} {Q : Type w} [FinType Γ] [FinType Q]
    (qs : List QKind) :
    ∀ {A : Type u} (M : NBA A Γ Q qs.length) (u : Nat → A)
      (Aset : Nat → Nat), StrictMonoNat Aset →
      EvalPrefix qs (fun ys => M.Accepts u ys) →
      BlockChainWitness M u Aset := by
  classical
  induction qs with
  | nil =>
    intro A M u Aset hA heval
    rcases heval with ⟨ρ, ⟨hinit, htr⟩, hacc⟩
    -- Thin `Aset` to a subsequence `sub1` visiting `M.acc` inside EVERY `(Aset (sub1 a), Aset (sub1 (a+1))]`!
    let nextAcc (k : Nat) : Nat :=
      let t := Classical.choose (hacc (Aset k + 1))
      max (k + 1) (t + 1)
    let sub1 : Nat → Nat := Nat.rec 0 (fun _ prev => nextAcc prev)
    have hsub1_succ : ∀ a, sub1 a < sub1 (a + 1) := fun a => by
      change sub1 a < max (sub1 a + 1) _
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    have hsub1_mono : StrictMonoNat sub1 := by
      intro i j hij
      induction j with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j ih =>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | heq
        · exact Nat.lt_trans (ih hlt) (hsub1_succ j)
        · subst heq; exact hsub1_succ i
    have hsub1_acc : ∀ a, ∃ t, Aset (sub1 a) < t ∧ t ≤ Aset (sub1 (a + 1)) ∧ M.acc (ρ t) := fun a => by
      let hsp := Classical.choose_spec (hacc (Aset (sub1 a) + 1))
      refine ⟨Classical.choose (hacc (Aset (sub1 a) + 1)), by omega, ?_, hsp.2⟩
      have hle : Classical.choose (hacc (Aset (sub1 a) + 1)) + 1 ≤ sub1 (a + 1) :=
        Nat.le_max_right _ _
      exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle)) (hA.ge_id (sub1 (a + 1)))
    -- Apply infinite pigeonhole on `a ↦ ρ (Aset (sub1 a)) ∈ Q`!
    rcases pigeonhole_subseq (fun a => ρ (Aset (sub1 a))) with ⟨p0, sub2, hsub2_mono, hp0⟩
    let sub : Nat → Nat := fun a => sub1 (sub2 a)
    have hsub_mono : StrictMonoNat sub := hsub1_mono.comp hsub2_mono
    let pStar : Fin (numInf [] + 1) → Q := fun _ => p0
    let wEmpty : Fin ([] : List QKind).length → Nat → Γ := fun i => absurd i.isLt (Nat.not_lt_zero _)
    refine ⟨pStar, sub, hsub_mono, ?_, ?_⟩
    · refine ⟨ρ 0, wEmpty, hinit, ⟨ρ, rfl, hp0 0, fun t _ _ => htr t, fun h => nomatch h⟩⟩
    · intro a
      have hbase : IsBaseline M u pStar (Aset (sub a)) (Aset (sub (a + 1))) (fun _ => wEmpty) := by
        refine ⟨fun i => absurd i.isLt (Nat.not_lt_zero _), fun s => ?_⟩
        refine ⟨ρ, hp0 a, hp0 (a + 1), fun t _ _ => htr t, fun _ => ?_⟩
        rcases hsub1_acc (sub2 a) with ⟨t, ht1, ht2, hMacc⟩
        have hle : sub1 (sub2 a + 1) ≤ sub1 (sub2 (a + 1)) := by
          have h1 : sub2 a + 1 ≤ sub2 (a + 1) := hsub2_mono a (a + 1) (Nat.lt_succ_self a)
          rcases Nat.lt_or_eq_of_le h1 with hlt | heq
          · exact Nat.le_of_lt (hsub1_mono _ _ hlt)
          · rw [heq]; exact Nat.le_refl _
        have hAle : Aset (sub1 (sub2 a + 1)) ≤ Aset (sub1 (sub2 (a + 1))) := by
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact Nat.le_of_lt (hA _ _ hlt)
          · rw [heq]; exact Nat.le_refl _
        exact ⟨t, ht1, Nat.le_trans ht2 hAle, hMacc⟩
      exact ⟨⟨_, hbase⟩, fun k => absurd k.isLt (Nat.not_lt_zero _)⟩
  | cons q qs ih =>
    intro A M u Aset hA heval
    cases q with
    | ex =>
      -- **Subcase 1 (`Q_0 = ∃`)**: pick witness `y0`, apply IH to `peelNBA M` on `(u, y0)`!
      rcases heval with ⟨y0, hy0⟩
      have hy0' : EvalPrefix qs (fun ys => (peelNBA M).Accepts (fun t => (u t, y0 t)) ys) :=
        evalPrefix_mono (fun ys h => (peelNBA_accepts_iff M u y0 ys).mpr h) hy0
      rcases ih (peelNBA M) (fun t => (u t, y0 t)) Aset hA hy0' with ⟨pStar, sub, hsub, hpref, hblks⟩
      have hne : QKind.ex ≠ QKind.inf := by decide
      have hnum : numInf (.ex :: qs) = numInf qs := numInf_cons_ne_inf hne qs
      let pStar' : Fin (numInf (.ex :: qs) + 1) → Q := fun s => pStar ⟨s.val, by omega⟩
      refine ⟨pStar', sub, hsub, hasPrefixRun_of_peel hpref, fun a => ?_⟩
      rcases (hblks a).1 with ⟨W, hW⟩
      refine ⟨⟨_, liftBaseline_ne_inf hne hW⟩, fun k => ?_⟩
      cases k with
      | mk val isLt =>
        cases val with
        | zero =>
          dsimp only [IsTypeKBlock]
          have h1 : (QKind.ex :: qs)[(⟨0, isLt⟩ : Fin (QKind.ex :: qs).length)] ≠ .inf := by
            change QKind.ex ≠ QKind.inf; decide
          have h2 : (QKind.ex :: qs)[(⟨0, isLt⟩ : Fin (QKind.ex :: qs).length)] ≠ .unc := by
            change QKind.ex ≠ QKind.unc; decide
          rw [dite_eq_right h1, dite_eq_right h2]
          exact ⟨_, liftBaseline_ne_inf hne hW⟩
        | succ v =>
          exact liftTypeKBlock_ne_inf hne ((hblks a).2 ⟨v, Nat.lt_of_succ_lt_succ isLt⟩)
    | unc =>
      -- **Subcase 2 (`Q_0 = ∃^{>ℵ_0}`)**: nested-set extraction avoiding `EventuallyEq` classes +
      -- finite pigeonhole on `pStar : Fin (r + 1) → Q` + Lemma III.4 (`coarsening_stability`)!
      have hne : QKind.unc ≠ QKind.inf := by decide
      have hnum : numInf (.unc :: qs) = numInf qs := numInf_cons_ne_inf hne qs
      let S : (Nat → Γ) → Prop := fun y =>
        EvalPrefix qs (fun ys => (peelNBA M).Accepts (fun t => (u t, y t)) ys)
      have hS_unc : UncountablePred S := fun hcnt =>
        heval (countable_mono (fun y hy => evalPrefix_mono (fun ys h => (peelNBA_accepts_iff M u y ys).mpr h) hy) hcnt)
      -- State of one step of nested extraction:
      -- `(ys_hist : List (Nat → Γ), subCur : Nat → Nat, pList : List (Fin (numInf qs + 1) → Q), ...)`
      -- Even cleaner: build a dependent `Stage m` via `Nat.rec` holding:
      --   - `ySeq : Fin m → Nat → Γ` (pairwise non-`EventuallyEq`)
      --   - `pSeq : Fin m → Fin (numInf qs + 1) → Q`
      --   - `subSeq : Fin m → Nat → Nat` (strictly increasing, `subSeq (d+1)` factors through `subSeq d`)
      --   - each `(pSeq d, Aset ∘ subSeq d)` is a valid Block-Chain witness for `(u, ySeq d)`!
      let GoodWitness (y : Nat → Γ) (p : Fin (numInf qs + 1) → Q) (s : Nat → Nat) : Prop :=
        StrictMonoNat s ∧
        HasPrefixRun (peelNBA M) (fun t => (u t, y t)) (Aset (s 0)) (p ⟨0, Nat.zero_lt_succ _⟩) ∧
        ∀ a, (∃ W, IsBaseline (peelNBA M) (fun t => (u t, y t)) p (Aset (s a)) (Aset (s (a + 1))) W) ∧
          (∀ k : Fin qs.length, IsTypeKBlock (peelNBA M) (fun t => (u t, y t)) p (Aset (s a)) (Aset (s (a + 1))) k)
      -- Step function: given a finite list `L` of words and a current strictly increasing `sPrev`,
      -- pick `y ∈ S` not `EventuallyEq` to any word in `L`, and apply `ih` relative to `Aset ∘ sPrev`!
      have hstep_unc : ∀ (L : List (Nat → Γ)) (sPrev : Nat → Nat), StrictMonoNat sPrev →
          ∃ (y : Nat → Γ) (p : Fin (numInf qs + 1) → Q) (stepSub : Nat → Nat),
            (∀ w ∈ L, ¬ EventuallyEq y w) ∧
            StrictMonoNat stepSub ∧
            GoodWitness y p (fun a => sPrev (stepSub a)) := by
        intro L sPrev hsPrev
        rcases exists_not_eventuallyEq_list hS_unc L with ⟨y, hyS, hnotEv⟩
        rcases ih (peelNBA M) (fun t => (u t, y t)) (fun a => Aset (sPrev a)) (hA.comp hsPrev) hyS with
          ⟨p, stepSub, hstepMono, hpref, hblks⟩
        exact ⟨y, p, stepSub, hnotEv, hstepMono, ⟨hsPrev.comp hstepMono, hpref, hblks⟩⟩
      -- Build chain of length `N = (FinType.elems (Fin (numInf qs + 1) → Q)).length + 1` by induction on `n`!
      have hchain : ∀ n : Nat,
          ∃ (yF : Fin n → Nat → Γ) (pF : Fin n → Fin (numInf qs + 1) → Q) (sF : Fin n → Nat → Nat),
            (∀ i : Fin n, GoodWitness (yF i) (pF i) (sF i)) ∧
            (∀ i j : Fin n, i.val < j.val →
              ¬ EventuallyEq (yF j) (yF i) ∧ ∃ f : Nat → Nat, StrictMonoNat f ∧ ∀ a, sF j a = sF i (f a)) := by
        intro n
        induction n with
        | zero =>
          exact ⟨fun i => absurd i.isLt (Nat.not_lt_zero _),
                 fun i => absurd i.isLt (Nat.not_lt_zero _),
                 fun i => absurd i.isLt (Nat.not_lt_zero _),
                 fun i => absurd i.isLt (Nat.not_lt_zero _),
                 fun i => absurd i.isLt (Nat.not_lt_zero _)⟩
        | succ n ihn =>
          rcases ihn with ⟨yF, pF, sF, hgood, hrel⟩
          let L : List (Nat → Γ) := (List.finRange n).map yF
          let sPrev : Nat → Nat := match n with
            | 0 => id
            | m + 1 => sF ⟨m, Nat.lt_succ_self m⟩
          have hsPrev : StrictMonoNat sPrev := by
            cases n with
            | zero => exact fun _ _ h => h
            | succ m => exact (hgood ⟨m, Nat.lt_succ_self m⟩).1
          rcases hstep_unc L sPrev hsPrev with ⟨yNew, pNew, stepSub, hnotEv, hstepMono, hgoodNew⟩
          let yF' : Fin (n + 1) → Nat → Γ := fun i =>
            if h : i.val < n then yF ⟨i.val, h⟩ else yNew
          let pF' : Fin (n + 1) → Fin (numInf qs + 1) → Q := fun i =>
            if h : i.val < n then pF ⟨i.val, h⟩ else pNew
          let sF' : Fin (n + 1) → Nat → Nat := fun i =>
            if h : i.val < n then sF ⟨i.val, h⟩ else fun a => sPrev (stepSub a)
          refine ⟨yF', pF', sF', ?_, ?_⟩
          · intro i
            dsimp only [yF', pF', sF']
            by_cases h : i.val < n
            · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]; exact hgood ⟨i.val, h⟩
            · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]; exact hgoodNew
          · intro i j hij
            have hi : i.val < n := by omega
            dsimp only [yF', sF']
            rw [dite_eq_left hi, dite_eq_left hi]
            by_cases hj : j.val < n
            · rw [dite_eq_left hj, dite_eq_left hj]
              exact hrel ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
            · rw [dite_eq_right hj, dite_eq_right hj]
              constructor
              · apply hnotEv
                simp only [L, List.mem_map]
                exact ⟨⟨i.val, hi⟩, List.mem_finRange _, rfl⟩
              · cases n with
                | zero => exact absurd hi (Nat.not_lt_zero _)
                | succ m =>
                  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hltm | heqm
                  · rcases (hrel ⟨i.val, hi⟩ ⟨m, Nat.lt_succ_self m⟩ hltm).2 with ⟨f, hfMono, hfEq⟩
                    refine ⟨fun a => f (stepSub a), hfMono.comp hstepMono, fun a => ?_⟩
                    exact hfEq (stepSub a)
                  · refine ⟨stepSub, hstepMono, fun a => ?_⟩
                    have hfin : (⟨i.val, hi⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext heqm
                    rw [hfin]
      let N := (FinType.elems (α := Fin (numInf qs + 1) → Q)).length + 1
      rcases hchain N with ⟨yF, pF, sF, hgood, hrel⟩
      rcases finite_pigeonhole (Nat.lt_succ_self _) pF with ⟨c, d, hcd, hpEq⟩
      rcases hrel c d hcd with ⟨hnotEv, fcd, hfcdMono, hfcdEq⟩
      -- `¬ EventuallyEq (yF d) (yF c)` gives unbounded disagreement positions!
      have hunb_diff : ∀ B, ∃ t ≥ B, yF c t ≠ yF d t := fun B =>
        Classical.byContradiction fun h =>
          hnotEv ⟨B, fun t ht => Classical.byContradiction fun hne => h ⟨t, ht, fun heq => hne heq.symm⟩⟩
      -- Thin `sF d` to `subSep` so every interval `[Aset (sF d (subSep a)), Aset (sF d (subSep (a+1))))`
      -- contains a position `t` where `yF c t ≠ yF d t`!
      let Td : Nat → Nat := fun a => Aset (sF d a)
      have hTd : StrictMonoNat Td := hA.comp (hgood d).1
      let nextSep (k : Nat) : Nat :=
        let t := Classical.choose (hunb_diff (Td k))
        max (k + 1) (t + 1)
      let subSep : Nat → Nat := Nat.rec 0 (fun _ prev => nextSep prev)
      have hsubSep_succ : ∀ a, subSep a < subSep (a + 1) := fun a => by
        change subSep a < max (subSep a + 1) _
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      have hsubSep_mono : StrictMonoNat subSep := by
        intro i j hij
        induction j with
        | zero => exact absurd hij (Nat.not_lt_zero _)
        | succ j ihj =>
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | heq
          · exact Nat.lt_trans (ihj hlt) (hsubSep_succ j)
          · subst heq; exact hsubSep_succ i
      have hsep_diff : ∀ a, ∃ t, Td (subSep a) ≤ t ∧ t < Td (subSep (a + 1)) ∧ yF c t ≠ yF d t := fun a => by
        let hsp := Classical.choose_spec (hunb_diff (Td (subSep a)))
        refine ⟨Classical.choose (hunb_diff (Td (subSep a))), hsp.1, ?_, hsp.2⟩
        have hlt : Classical.choose (hunb_diff (Td (subSep a))) < subSep (a + 1) :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
        exact Nat.lt_of_lt_of_le hlt (hTd.ge_id (subSep (a + 1)))
      -- Apply **Lemma III.4 (`coarsening_stability`)** to BOTH `c` and `d` onto the SAME grid `Td ∘ subSep`!
      let Tc : Nat → Nat := fun a => Aset (sF c a)
      have hTc : StrictMonoNat Tc := hA.comp (hgood c).1
      have hcoar_c := coarsening_stability hTc (hgood c).2.1 (hgood c).2.2
        (fun a => fcd (subSep a)) (hfcdMono.comp hsubSep_mono)
      have hcoar_d := coarsening_stability hTd (hgood d).2.1 (hgood d).2.2 subSep hsubSep_mono
      have hTc_eq_Td : ∀ a, Tc (fcd (subSep a)) = Td (subSep a) := fun a => by
        dsimp only [Tc, Td]; rw [hfcdEq (subSep a)]
      let subFinal : Nat → Nat := fun a => sF d (subSep a)
      have hsubFinal_mono : StrictMonoNat subFinal := (hgood d).1.comp hsubSep_mono
      let pStar' : Fin (numInf (.unc :: qs) + 1) → Q := fun s => pF c ⟨s.val, by omega⟩
      refine ⟨pStar', subFinal, hsubFinal_mono, ?_, ?_⟩
      · have hpref_c := hcoar_c.1.1
        rw [hTc_eq_Td 0] at hpref_c
        exact hasPrefixRun_of_peel hpref_c
      · intro a
        have hblks_c := hcoar_c.2 a
        rw [hTc_eq_Td a, hTc_eq_Td (a + 1)] at hblks_c
        rcases hblks_c.1 with ⟨W0, hW0⟩
        rcases (hcoar_d.2 a).1 with ⟨W1, hW1⟩
        rw [← hpEq] at hW1
        refine ⟨⟨_, liftBaseline_ne_inf hne hW0⟩, fun k => ?_⟩
        cases k with
        | mk val isLt =>
          cases val with
          | zero =>
            -- Type-`0` branching block (`qs[0] = .unc`, `qLevel = 0`) using `W0` (from `c`) and `W1` (from `d`)!
            dsimp only [IsTypeKBlock]
            have h1 : (QKind.unc :: qs)[(⟨0, isLt⟩ : Fin (QKind.unc :: qs).length)] ≠ .inf := by
              change QKind.unc ≠ QKind.inf; decide
            have h2 : (QKind.unc :: qs)[(⟨0, isLt⟩ : Fin (QKind.unc :: qs).length)] = .unc := rfl
            rw [dite_eq_right h1, dite_eq_left h2]
            refine ⟨fun s => finCons (yF c) (W0 ⟨s.val, by omega⟩),
                    fun s => finCons (yF d) (W1 ⟨s.val, by omega⟩),
                    liftBaseline_ne_inf hne hW0, liftBaseline_ne_inf hne hW1, ?_, ?_, ?_⟩
            · intro s hs; exact absurd hs (Nat.not_lt_zero _)
            · intro i hi; exact absurd hi (Nat.not_lt_zero _)
            · rcases hsep_diff a with ⟨td, htd1, htd2, hneq⟩
              refine ⟨td, htd1, htd2, ?_⟩
              change finCons (yF c) _ ⟨0, isLt⟩ td ≠ finCons (yF d) _ ⟨0, isLt⟩ td
              rw [finCons_zero, finCons_zero]
              exact hneq
          | succ v =>
            exact liftTypeKBlock_ne_inf hne (hblks_c.2 ⟨v, Nat.lt_of_succ_lt_succ isLt⟩)
    | inf =>
      -- **Subcase 3 (`Q_0 = ∃∞`)**: Joint compactness on `(Fin (ℓ'+1) → Γ) × Q` +
      -- Ramsey merging + 3-segment bridge splice + Lemma III.4 (`coarsening_stability`)!
      rcases heval with ⟨y0, hinjY0, hy0⟩
      -- Step 1: Apply IH to every `d : Nat` relative to `Aset`, and extract complete infinite run `(fullW d, γ d)`!
      have hih_d : ∀ d, BlockChainWitness (peelNBA M) (fun t => (u t, y0 d t)) Aset := fun d =>
        ih (peelNBA M) (fun t => (u t, y0 d t)) Aset hA
          (evalPrefix_mono (fun ys h => (peelNBA_accepts_iff M u (y0 d) ys).mpr h) (hy0 d))
      let qStar : Nat → Fin (numInf qs + 1) → Q := fun d => Classical.choose (hih_d d)
      let subD : Nat → Nat → Nat := fun d => Classical.choose (Classical.choose_spec (hih_d d))
      have hD_spec : ∀ d, StrictMonoNat (subD d) ∧
          HasPrefixRun (peelNBA M) (fun t => (u t, y0 d t)) (Aset (subD d 0)) (qStar d ⟨0, Nat.zero_lt_succ _⟩) ∧
          ∀ a, (∃ W, IsBaseline (peelNBA M) (fun t => (u t, y0 d t)) (qStar d) (Aset (subD d a)) (Aset (subD d (a + 1))) W) ∧
            (∀ k : Fin qs.length, IsTypeKBlock (peelNBA M) (fun t => (u t, y0 d t)) (qStar d) (Aset (subD d a)) (Aset (subD d (a + 1))) k) :=
        fun d => Classical.choose_spec (Classical.choose_spec (hih_d d))
      let TD : Nat → Nat → Nat := fun d a => Aset (subD d a)
      have hTD_mono : ∀ d, StrictMonoNat (TD d) := fun d => hA.comp (hD_spec d).1
      -- Extract complete level-0 infinite run `(fullW d, γ d)` of `M` on `u` with `fullW d 0 = y0 d` and `γ d (TD d a) = qStar d 0`!
      have hrun_d : ∀ d, ∃ (wSub : Fin qs.length → Nat → Γ) (γ : Nat → Q),
          M.IsRun u (finCons (y0 d) wSub) γ ∧ ∀ a, γ (TD d a) = qStar d ⟨0, Nat.zero_lt_succ _⟩ := by
        intro d
        have hloop : ∀ a, ∃ w : Fin qs.length → Nat → Γ,
            SegRun (peelNBA M) (fun t => (u t, y0 d t)) w (TD d a) (TD d (a + 1))
              (qStar d ⟨0, Nat.zero_lt_succ _⟩) (qStar d ⟨0, Nat.zero_lt_succ _⟩) false := fun a => by
          rcases ((hD_spec d).2.2 a).1 with ⟨W, hW⟩
          exact ⟨W ⟨0, Nat.zero_lt_succ _⟩, segRun_weaken_needF (hW.2 ⟨0, Nat.zero_lt_succ _⟩)⟩
        rcases extract_level0_run (hTD_mono d) (hD_spec d).2.1 hloop with ⟨wSub, γ, ⟨hinit, htr⟩, hq⟩
        refine ⟨wSub, γ, ⟨hinit, fun t => ?_⟩, hq⟩
        have hstep : (finCons (y0 d t) (fun i => wSub i t) : Fin (QKind.inf :: qs).length → Γ) =
            fun i => finCons (y0 d) wSub i t := by
          funext i; dsimp only [finCons]; by_cases hi : i.val = 0 <;> simp [hi]
        have htr' := htr t
        dsimp only [peelNBA] at htr'
        rw [hstep] at htr'; exact htr'
      let fullW : Nat → Fin (QKind.inf :: qs).length → Nat → Γ := fun d => finCons (y0 d) (Classical.choose (hrun_d d))
      let γ : Nat → Nat → Q := fun d => Classical.choose (Classical.choose_spec (hrun_d d))
      have hγ_spec : ∀ d, M.IsRun u (fullW d) (γ d) ∧ ∀ a, γ d (TD d a) = qStar d ⟨0, Nat.zero_lt_succ _⟩ :=
        fun d => Classical.choose_spec (Classical.choose_spec (hrun_d d))
      have hfullW0 : ∀ d t, fullW d ⟨0, Nat.zero_lt_succ _⟩ t = y0 d t := fun d t => by
        dsimp only [fullW]; rw [finCons_zero]
      -- Step 2: Joint sequential compactness on `(Fin (qs.length + 1) → Γ) × Q`!
      rcases seq_compact (fun d t => (fun i : Fin (QKind.inf :: qs).length => fullW d i t, γ d t)) with
        ⟨limPair, idx0, hidx0_mono, hidx0_lim⟩
      let wLim : Fin (QKind.inf :: qs).length → Nat → Γ := fun i t => (limPair t).1 i
      let ρStar : Nat → Q := fun t => (limPair t).2
      -- Discard at most one index where `y0 (idx0 k) = wLim 0`!
      have hshift : ∃ offset : Nat, ∀ k, y0 (idx0 (k + offset)) ≠ wLim ⟨0, Nat.zero_lt_succ _⟩ := by
        by_cases hex : ∃ k0, y0 (idx0 k0) = wLim ⟨0, Nat.zero_lt_succ _⟩
        · rcases hex with ⟨k0, hk0⟩
          refine ⟨k0 + 1, fun k heq => ?_⟩
          have heq' : idx0 (k + (k0 + 1)) = idx0 k0 := hinjY0 (heq.trans hk0.symm)
          have hlt : idx0 k0 < idx0 (k + (k0 + 1)) := hidx0_mono k0 (k + (k0 + 1)) (by omega)
          omega
        · exact ⟨0, fun k heq => hex ⟨k, heq⟩⟩
      rcases hshift with ⟨offset, hne_lim⟩
      let idx1 : Nat → Nat := fun k => idx0 (k + offset)
      have hidx1_mono : StrictMonoNat idx1 := fun i j hij => hidx0_mono _ _ (by omega)
      have hidx1_agree : ∀ k t, t ≤ k → (∀ i, fullW (idx1 k) i t = wLim i t) ∧ γ (idx1 k) t = ρStar t := by
        intro k t htk
        have h := hidx0_lim (k + offset) t (by omega)
        exact ⟨fun i => congrFun (congrArg Prod.fst h) i, congrArg Prod.snd h⟩
      -- Verify `ρStar` is a valid infinite run of `M` on `(u, wLim)`!
      have hρStar_run : M.IsRun u wLim ρStar := by
        constructor
        · rw [← (hidx1_agree 0 0 (Nat.le_refl 0)).2]
          exact (hγ_spec (idx1 0)).1.1
        · intro t
          have ht0 := hidx1_agree (t + 1) t (Nat.le_succ t)
          have ht1 := hidx1_agree (t + 1) (t + 1) (Nat.le_refl (t + 1))
          rw [← ht0.2, ← ht1.2]
          have hw : (fun i => wLim i t) = (fun i => fullW (idx1 (t + 1)) i t) :=
            funext fun i => (ht0.1 i).symm
          rw [hw]
          exact (hγ_spec (idx1 (t + 1))).1.2 t
      -- For every `k`, pick a divergence time `hDiv k` where `y0 (idx1 k) (hDiv k) ≠ wLim 0 (hDiv k)`!
      -- Because `y0 (idx1 k)` agrees with `wLim 0` on ALL `t ≤ k`, we automatically have `k < hDiv k`!
      have hex_div : ∀ k, ∃ h, k < h ∧ y0 (idx1 k) h ≠ wLim ⟨0, Nat.zero_lt_succ _⟩ h := by
        intro k
        have hex : ∃ h, y0 (idx1 k) h ≠ wLim ⟨0, Nat.zero_lt_succ _⟩ h :=
          Classical.byContradiction fun h => hne_lim k (funext fun t =>
            Classical.byContradiction fun hne => h ⟨t, hne⟩)
        rcases hex with ⟨h, hh⟩
        have hgt : k < h := Nat.lt_of_not_ge fun hle => by
          have hagr := (hidx1_agree k h hle).1 ⟨0, Nat.zero_lt_succ _⟩
          rw [hfullW0] at hagr
          exact hh hagr
        exact ⟨h, hgt, hh⟩
      let hDiv : Nat → Nat := fun k => Classical.choose (hex_div k)
      have hhDiv : ∀ k, k < hDiv k ∧ y0 (idx1 k) (hDiv k) ≠ wLim ⟨0, Nat.zero_lt_succ _⟩ (hDiv k) :=
        fun k => Classical.choose_spec (hex_div k)
      -- Step 3: Infinite Ramsey Theorem on "merge strictly after `max (hDiv a) (hDiv b)`"!
      let col : Nat → Nat → Bool := fun a b =>
        decide (∃ s, max (hDiv a) (hDiv b) < s ∧ γ (idx1 a) s = γ (idx1 b) s)
      rcases ramsey2 col with ⟨cStar, rsub, hrsub_mono, hrsub_col⟩
      -- Prove `cStar = true` by finite pigeonhole on `Q` at `s := max_{i < |Q|+1} hDiv (rsub i) + 1`!
      have hcStar : cStar = true := by
        let M_Q := (FinType.elems (α := Q)).length + 1
        let s : Nat := maxFin (fun i : Fin M_Q => hDiv (rsub i.val)) + 1
        rcases finite_pigeonhole (Nat.lt_succ_self _) (fun i : Fin M_Q => γ (idx1 (rsub i.val)) s) with
          ⟨i1, i2, hi12, hqEq⟩
        have h1lt : hDiv (rsub i1.val) < s :=
          Nat.lt_of_le_of_lt (le_maxFin (fun i : Fin M_Q => hDiv (rsub i.val)) i1) (Nat.lt_succ_self _)
        have h2lt : hDiv (rsub i2.val) < s :=
          Nat.lt_of_le_of_lt (le_maxFin (fun i : Fin M_Q => hDiv (rsub i.val)) i2) (Nat.lt_succ_self _)
        have hcolTrue : col (rsub i1.val) (rsub i2.val) = true := by
          dsimp only [col]
          rw [decide_eq_true_eq]
          exact ⟨s, by omega, hqEq⟩
        exact (hrsub_col i1.val i2.val hi12).symm.trans hcolTrue
      -- Pin anchor witness `d1 := idx1 (rsub 0)`! For every `m ≥ 1`, `γ (idx1 (rsub m))` merges with `γ d1` after `hDiv (rsub m)`!
      let d1 : Nat := idx1 (rsub 0)
      have hmerge : ∀ m, 0 < m → ∃ s, hDiv (rsub m) < s ∧ γ (idx1 (rsub m)) s = γ d1 s := by
        intro m hm
        have htrue : col (rsub 0) (rsub m) = true := (hrsub_col 0 m hm).trans hcStar
        dsimp only [col] at htrue
        rw [decide_eq_true_eq] at htrue
        rcases htrue with ⟨s, hs, hqEq⟩
        exact ⟨s, by omega, hqEq.symm⟩
      -- Step 4: Build strictly increasing subsequence `b : Nat → Nat` of `TD d1` such that every `[TD d1 (b n), TD d1 (b (n+1)))`
      -- encloses a full triple `TD d1 (b n) < g_n < h_n < s_n < TD d1 (b (n+1))`!
      let T1 : Nat → Nat := TD d1
      have hT1 : StrictMonoNat T1 := hTD_mono d1
      let mFor (k : Nat) : Nat := T1 k + 1
      let sFor (k : Nat) : Nat := Classical.choose (hmerge (mFor k) (Nat.zero_lt_succ _))
      have hsFor : ∀ k, hDiv (rsub (mFor k)) < sFor k ∧ γ (idx1 (rsub (mFor k))) (sFor k) = γ d1 (sFor k) :=
        fun k => Classical.choose_spec (hmerge (mFor k) (Nat.zero_lt_succ _))
      let b : Nat → Nat := Nat.rec 0 (fun _ prev => max (prev + 1) (sFor prev + 1))
      have hb_succ : ∀ n, b n < b (n + 1) := fun n => by
        change b n < max (b n + 1) _
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      have hb_mono : StrictMonoNat b := by
        intro i j hij
        induction j with
        | zero => exact absurd hij (Nat.not_lt_zero _)
        | succ j ihj =>
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | heq
          · exact Nat.lt_trans (ihj hlt) (hb_succ j)
          · subst heq; exact hb_succ i
      -- Pigeonhole on `n ↦ ρStar (T1 (b n)) ∈ Q` to fix anchor state `p0Star`!
      rcases pigeonhole_subseq (fun n => ρStar (T1 (b n))) with ⟨p0Star, psub, hpsub_mono, hp0Star⟩
      let subB : Nat → Nat := fun a => b (psub a)
      have hsubB_mono : StrictMonoNat subB := hb_mono.comp hpsub_mono
      let subFinal : Nat → Nat := fun a => subD d1 (subB a)
      have hsubFinal_mono : StrictMonoNat subFinal := (hD_spec d1).1.comp hsubB_mono
      -- Coarsen `d1`'s witness onto `subB` via **Lemma III.4 (`coarsening_stability`)**!
      have hcoar1 := coarsening_stability hT1 (hD_spec d1).2.1 (hD_spec d1).2.2 subB hsubB_mono
      let pStar : Fin (numInf (.inf :: qs) + 1) → Q := fun s =>
        if h0 : s.val = 0 then p0Star else qStar d1 ⟨s.val - 1, by have := s.isLt; have := numInf_cons_inf qs; omega⟩
      refine ⟨pStar, subFinal, hsubFinal_mono, ?_, ?_⟩
      · -- Prefix run on `[0, Aset (subFinal 0))` = `[0, T1 (subB 0))`: just `ρStar` reading `wLim`!
        have hp0eq : pStar ⟨0, Nat.zero_lt_succ _⟩ = p0Star := rfl
        rw [hp0eq]
        refine ⟨ρStar 0, wLim, hρStar_run.1, ?_⟩
        have hseg := segRun_of_isRun hρStar_run 0 (T1 (subB 0))
        rw [hp0Star 0] at hseg
        exact hseg
      · intro a
        have hlimSeg : SegRun M u wLim (T1 (subB a)) (T1 (subB (a + 1))) p0Star p0Star false := by
          have h := segRun_of_isRun hρStar_run (T1 (subB a)) (T1 (subB (a + 1)))
          rw [hp0Star a, hp0Star (a + 1)] at h
          exact h
        rcases (hcoar1.2 a).1 with ⟨Wsub, hWsub⟩
        have hbaseFull := liftBaseline_inf hlimSeg hWsub
        refine ⟨⟨_, hbaseFull⟩, fun k => ?_⟩
        cases k with
        | mk val isLt =>
          cases val with
          | zero =>
            -- **Type-`0` bridge block (`qs[0] = .inf`, `qLevel = 0`, from `pStar 0 = p0Star` to `pStar 1 = qStar d1 0`)**!
            -- 3-segment splice: `ρStar` on `[t1, g)`, `γ d_m` on `[g, s)`, `γ d1` on `[s, t2)`!
            dsimp only [IsTypeKBlock]
            have h1 : (QKind.inf :: qs)[(⟨0, isLt⟩ : Fin (QKind.inf :: qs).length)] = .inf := rfl
            rw [dite_eq_left h1]
            let n := psub a
            let m := mFor (b n)
            let g := rsub m
            let h := hDiv g
            let s := sFor (b n)
            let dm := idx1 g
            let t1 := T1 (subB a)
            let t2 := T1 (subB (a + 1))
            have ht1_lt_g : t1 < g := by
              have h1' : T1 (b n) < m := Nat.lt_succ_self _
              have h2' : m ≤ rsub m := hrsub_mono.ge_id m
              exact Nat.lt_of_lt_of_le h1' h2'
            have hg_lt_h : g < h := (hhDiv g).1
            have hh_lt_s : h < s := (hsFor (b n)).1
            have hs_lt_t2 : s < t2 := by
              have h1' : s < b (n + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_max_right _ _)
              have h2' : b (n + 1) ≤ subB (a + 1) := by
                have hps : psub a + 1 ≤ psub (a + 1) := hpsub_mono a (a + 1) (Nat.lt_succ_self a)
                rcases Nat.lt_or_eq_of_le hps with hlt | heq
                · exact Nat.le_of_lt (hb_mono _ _ hlt)
                · rw [heq]; exact Nat.le_refl _
              exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1' h2') (hT1.ge_id (subB (a + 1)))
            -- Segment 1: `ρStar` from `p0Star` to `ρStar g = γ dm g` on `[t1, g)`
            have hseg1 : SegRun M u wLim t1 g p0Star (γ dm g) false := by
              have hseg := segRun_of_isRun hρStar_run t1 g
              rw [hp0Star a, ← (hidx1_agree g g (Nat.le_refl g)).2] at hseg
              exact hseg
            -- Segment 2: `γ dm` from `γ dm g` to `γ dm s = γ d1 s` on `[g, s)`
            have hseg2 : SegRun M u (fullW dm) g s (γ dm g) (γ d1 s) false := by
              have hseg := segRun_of_isRun (hγ_spec dm).1 g s
              rw [(hsFor (b n)).2] at hseg
              exact hseg
            -- Segment 3: `γ d1` from `γ d1 s` to `γ d1 t2 = qStar d1 0` on `[s, t2)`
            have hseg3 : SegRun M u (fullW d1) s t2 (γ d1 s) (qStar d1 ⟨0, Nat.zero_lt_succ _⟩) false := by
              have hseg := segRun_of_isRun (hγ_spec d1).1 s t2
              rw [(hγ_spec d1).2 (subB (a + 1))] at hseg
              exact hseg
            have hseg12 := segRun_append (Nat.le_of_lt ht1_lt_g) (Nat.le_of_lt (Nat.lt_trans hg_lt_h hh_lt_s)) hseg1 hseg2
            have hseg123 := segRun_append (Nat.le_of_lt (Nat.lt_trans ht1_lt_g (Nat.lt_trans hg_lt_h hh_lt_s))) (Nat.le_of_lt hs_lt_t2) hseg12 hseg3
            let dBridge : Fin (QKind.inf :: qs).length → Nat → Γ := fun i t =>
              if t < s then (if t < g then wLim i t else fullW dm i t) else fullW d1 i t
            let Wfull : Fin (numInf (.inf :: qs) + 1) → Fin (QKind.inf :: qs).length → Nat → Γ := fun lv =>
              if h0 : lv.val = 0 then wLim else finCons (y0 d1) (Wsub ⟨lv.val - 1, by have := lv.isLt; have := numInf_cons_inf qs; omega⟩)
            refine ⟨Wfull, dBridge, hbaseFull, ?_, ?_, ?_⟩
            · have hp0' : pStar ⟨qLevel (.inf :: qs) 0, by have := qLevel_le_numInf (.inf :: qs) 0; omega⟩ = p0Star := rfl
              have hp1' : pStar ⟨qLevel (.inf :: qs) 0 + 1, by rw [numInf_cons_inf]; simp [qLevel]⟩ = qStar d1 ⟨0, Nat.zero_lt_succ _⟩ := by
                dsimp only [pStar, qLevel]; simp
              rw [hp0', hp1']
              exact hseg123
            · intro i hi; exact absurd hi (Nat.not_lt_zero _)
            · refine ⟨h, Nat.le_of_lt (Nat.lt_trans ht1_lt_g hg_lt_h), Nat.lt_trans hh_lt_s hs_lt_t2, ?_⟩
              dsimp only [dBridge, Wfull, qLevel]
              rw [ite_eq_left hh_lt_s, ite_eq_right (Nat.not_lt_of_gt hg_lt_h)]
              have h0eq : (⟨List.count QKind.inf (List.take 0 (QKind.inf :: qs)), by rw [numInf_cons_inf]; simp⟩ : Fin (numInf (.inf :: qs) + 1)).val = 0 := rfl
              rw [dite_eq_left h0eq, hfullW0]
              exact (hhDiv g).2
          | succ v =>
            exact liftTypeKBlock_inf hlimSeg ((hcoar1.2 a).2 ⟨v, Nat.lt_of_succ_lt_succ isLt⟩)

/-- **Theorem III.5 (Full Chain-of-Spines & Nested-Set Collapse Equivalence)**:
    `(1) EvalPrefix qs (M.Accepts u)  ↔  (2) ∀ A, BlockChainWitness M u A  ↔  (3) WeakCyclicWitness M u`. -/
theorem chain_collapse_iff {A : Type u} {Γ : Type u} {Q : Type w}
    [FinType Γ] [FinType Q]
    (qs : List QKind) (M : NBA A Γ Q qs.length) (u : Nat → A) :
    (EvalPrefix qs (fun ys => M.Accepts u ys) ↔
      ∀ Aset : Nat → Nat, StrictMonoNat Aset → BlockChainWitness M u Aset) ∧
    (EvalPrefix qs (fun ys => M.Accepts u ys) ↔ WeakCyclicWitness M u) :=
  ⟨⟨fun h Aset hA => eval_to_blockChain qs M u Aset hA h,
    fun h => weakCyclic_to_eval (blockChain_to_weakCyclic (fun _ _ hij => hij) (h id (fun _ _ hij => hij)))⟩,
   ⟨fun h => blockChain_to_weakCyclic (fun _ _ hij => hij) (eval_to_blockChain qs M u id (fun _ _ hij => hij) h),
    weakCyclic_to_eval⟩⟩

/-! ## 6. Corollary III.6: One-Shot Block-Elimination NBA `chainNBA` -/

/-- Number of cyclic block slots (`max 1 |activeCoords qs|`, always `≥ 1`). -/
def activeLen (qs : List QKind) : Nat :=
  max 1 (activeCoords qs).length

theorem activeLen_pos (qs : List QKind) : 0 < activeLen qs := by
  dsimp only [activeLen]; omega

theorem activeLen_eq_of_cons {qs : List QKind} {k0 : Fin qs.length} {ks : List (Fin qs.length)}
    (hK : activeCoords qs = k0 :: ks) : activeLen qs = (k0 :: ks).length := by
  dsimp only [activeLen]; rw [hK]; simp only [List.length_cons]; omega

/-- Cyclic successor in `Fin (activeLen qs)`. -/
def nextSlot (qs : List QKind) (idx : Fin (activeLen qs)) : Fin (activeLen qs) :=
  ⟨(idx.val + 1) % activeLen qs, Nat.mod_lt _ (activeLen_pos qs)⟩

/-- State space of the one-shot quantifier-elimination NBA `chainNBA M qs` (Corollary III.6):
    - `pref q`: Phase 0 (prefix `[0, T 0)`),
    - `bdry pStar idx`: block boundary `T a` (Büchi accepting state),
    - `mid pStar idx cur0 cur1 sf0 sf1 diff`: interior of block `[T a, T (a+1))`.
    Total cardinality: `|Q| + max(1, |K|) · (|Q|^{r+1} + 8 |Q|^{3r+3}) ≤ |Q| + 9 · max(1, ℓ) · |Q|^{3r+3}`. -/
inductive ChainState (qs : List QKind) (Q : Type w) where
  | pref (q : Q) : ChainState qs Q
  | bdry (pStar : Fin (numInf qs + 1) → Q)
         (idx : Fin (activeLen qs)) : ChainState qs Q
  | mid  (pStar : Fin (numInf qs + 1) → Q)
         (idx : Fin (activeLen qs))
         (cur0 cur1 : Fin (numInf qs + 1) → Q)
         (sf0 sf1 diff : Bool) : ChainState qs Q

/-- Explicit `FinType` instance proving `ChainState qs Q` is finite whenever `Q` is finite. -/
instance {qs : List QKind} {Q : Type w} [FinType Q] : FinType (ChainState qs Q) where
  elems :=
    (FinType.elems (α := Q)).map ChainState.pref ++
    (FinType.elems (α := (Fin (numInf qs + 1) → Q) × Fin (activeLen qs))).map
      (fun x => ChainState.bdry x.1 x.2) ++
    (FinType.elems (α := (Fin (numInf qs + 1) → Q) × Fin (activeLen qs) ×
      (Fin (numInf qs + 1) → Q) × (Fin (numInf qs + 1) → Q) × Bool × Bool × Bool)).map
      (fun x => ChainState.mid x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
  complete := fun st => by
    cases st with
    | pref q =>
      simp only [List.mem_append, List.mem_map]
      left; left; exact ⟨q, FinType.complete q, rfl⟩
    | bdry pStar idx =>
      simp only [List.mem_append, List.mem_map]
      left; right; exact ⟨(pStar, idx), FinType.complete _, rfl⟩
    | mid pStar idx cur0 cur1 sf0 sf1 diff =>
      simp only [List.mem_append, List.mem_map]
      right; exact ⟨(pStar, idx, cur0, cur1, sf0, sf1, diff), FinType.complete _, rfl⟩
  nodup :=
    nodup_append_of_disj
      (nodup_append_of_disj
        (nodup_map_of_inj (fun _ _ heq => by cases heq; rfl) FinType.nodup)
        (nodup_map_of_inj (fun x y heq => by cases x; cases y; cases heq; rfl) FinType.nodup)
        (fun s hs1 hs2 => by
          rcases List.mem_map.mp hs1 with ⟨_, _, rfl⟩
          rcases List.mem_map.mp hs2 with ⟨_, _, h⟩; cases h))
      (nodup_map_of_inj (fun x y heq => by
        rcases x with ⟨a1,a2,a3,a4,a5,a6,a7⟩; rcases y with ⟨b1,b2,b3,b4,b5,b6,b7⟩
        cases heq; rfl) FinType.nodup)
      (fun s hs1 hs2 => by
        rcases List.mem_map.mp hs2 with ⟨_, _, rfl⟩
        rcases List.mem_append.mp hs1 with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨_, _, h⟩; cases h
        · rcases List.mem_map.mp h2 with ⟨_, _, h⟩; cases h)

/-- Single-step Agreement Invariant for a level-indexed letter tuple. -/
def OneStepAgree {Γ : Type v} (qs : List QKind)
    (w : Fin (numInf qs + 1) → Fin qs.length → Γ) : Prop :=
  ∀ (i : Fin qs.length) (s1 s2 : Fin (numInf qs + 1)),
    qSettle qs i ≤ s1.val → qSettle qs i ≤ s2.val → w s1 i = w s2 i

/-- Coordinate handled by slot `idx`: `none` iff `activeCoords qs = []`, else `some k`. -/
def slotCoord (qs : List QKind) (idx : Fin (activeLen qs)) : Option (Fin qs.length) :=
  (activeCoords qs)[idx.val]?

theorem slotCoord_eq_none_of_nil {qs : List QKind} (hK : activeCoords qs = [])
    (idx : Fin (activeLen qs)) : slotCoord qs idx = none := by
  dsimp only [slotCoord]; rw [hK]; rfl

theorem slotCoord_eq_some_of_cons {qs : List QKind} {k0 : Fin qs.length} {ks : List (Fin qs.length)}
    (hK : activeCoords qs = k0 :: ks) (idx : Fin (activeLen qs)) :
    slotCoord qs idx = some ((k0 :: ks).get ⟨idx.val, by have h := idx.isLt; have := activeLen_eq_of_cons hK; omega⟩) := by
  dsimp only [slotCoord]
  have hlt : idx.val < (k0 :: ks).length := by have h := idx.isLt; have := activeLen_eq_of_cons hK; omega
  rw [hK, List.getElem?_eq_getElem hlt]
  rfl

/-- Initial second-track state tuple at the start of a block for slot `idx`. -/
def blockInitCur1 {Q : Type w} (qs : List QKind)
    (pStar : Fin (numInf qs + 1) → Q) (idx : Fin (activeLen qs)) : Fin (numInf qs + 1) → Q :=
  match slotCoord qs idx with
  | none => pStar
  | some k =>
    if qs[k] = .inf then fun _ => pStar ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩
    else pStar

/-- One-step block transition relation for `chainNBA M qs` on input letter `a`. -/
def BlockStep {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} (M : NBA A Γ Q qs.length) (a : A)
    (idx : Fin (activeLen qs))
    (cur0 cur1 : Fin (numInf qs + 1) → Q) (sf0 sf1 diff : Bool)
    (nxt0 nxt1 : Fin (numInf qs + 1) → Q) (sf0' sf1' diff' : Bool) : Prop :=
  match slotCoord qs idx with
  | none =>
    ∃ w : Fin (numInf qs + 1) → Fin qs.length → Γ,
      OneStepAgree qs w ∧
      (∀ s, M.step (cur0 s) a (w s) (nxt0 s)) ∧
      (sf0' = true ↔ sf0 = true ∨ M.acc (nxt0 ⟨numInf qs, Nat.lt_succ_self _⟩)) ∧
      nxt1 = cur1 ∧ sf1' = sf1 ∧ diff' = true
  | some k =>
    if qs[k] = .inf then
      ∃ (w : Fin (numInf qs + 1) → Fin qs.length → Γ) (d : Fin qs.length → Γ),
        OneStepAgree qs w ∧
        (∀ s, M.step (cur0 s) a (w s) (nxt0 s)) ∧
        M.step (cur1 ⟨0, Nat.zero_lt_succ _⟩) a d (nxt1 ⟨0, Nat.zero_lt_succ _⟩) ∧
        (∀ i : Fin qs.length, i.val < k.val →
          d i = w ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ i) ∧
        (sf0' = true ↔ sf0 = true ∨ M.acc (nxt0 ⟨numInf qs, Nat.lt_succ_self _⟩)) ∧
        (diff' = true ↔ diff = true ∨ d k ≠ w ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k) ∧
        sf1' = true
    else
      ∃ (w0 w1 : Fin (numInf qs + 1) → Fin qs.length → Γ),
        OneStepAgree qs w0 ∧ OneStepAgree qs w1 ∧
        (∀ s, M.step (cur0 s) a (w0 s) (nxt0 s)) ∧
        (∀ s, M.step (cur1 s) a (w1 s) (nxt1 s)) ∧
        (∀ s : Fin (numInf qs + 1), s.val < qLevel qs k.val → ∀ i, w0 s i = w1 s i) ∧
        (∀ i : Fin qs.length, i.val < k.val →
          w0 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ i =
          w1 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ i) ∧
        (sf0' = true ↔ sf0 = true ∨ M.acc (nxt0 ⟨numInf qs, Nat.lt_succ_self _⟩)) ∧
        (sf1' = true ↔ sf1 = true ∨ M.acc (nxt1 ⟨numInf qs, Nat.lt_succ_self _⟩)) ∧
        (diff' = true ↔ diff = true ∨
          w0 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k ≠
          w1 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k)

/-- Block completion predicate checking whether the block at slot `idx` can close cleanly
    after reaching `(nxt0, nxt1, sf0', sf1', diff')`. -/
def BlockDone {Q : Type w} (qs : List QKind)
    (pStar : Fin (numInf qs + 1) → Q) (idx : Fin (activeLen qs))
    (nxt0 nxt1 : Fin (numInf qs + 1) → Q) (sf0' sf1' diff' : Bool) : Prop :=
  match slotCoord qs idx with
  | none => nxt0 = pStar ∧ sf0' = true
  | some k =>
    if hinf : qs[k] = .inf then
      have hs : qLevel qs k.val < numInf qs := by
        have := qSettle_le_numInf qs k; dsimp only [qSettle] at this; rw [ite_eq_left hinf] at this; omega
      nxt0 = pStar ∧ nxt1 ⟨0, Nat.zero_lt_succ _⟩ = pStar ⟨qLevel qs k.val + 1, by omega⟩ ∧
      sf0' = true ∧ diff' = true
    else
      nxt0 = pStar ∧ nxt1 = pStar ∧ sf0' = true ∧ sf1' = true ∧ diff' = true

/-- **Corollary III.6 (One-Shot Quantifier-Elimination NBA)**:
    Compiles an entire quantifier block `qs` over `M` into a single 0-track NBA over `A`
    with state space `ChainState qs Q` (finite whenever `Q` is finite). -/
def chainNBA {A : Type u} {Γ : Type v} {Q : Type w}
    (qs : List QKind) (M : NBA A Γ Q qs.length) : NBA A Unit (ChainState qs Q) 0 where
  init := fun st =>
    match st with
    | .pref q => M.init q
    | .bdry pStar idx => idx.val = 0 ∧ M.init (pStar ⟨0, Nat.zero_lt_succ _⟩)
    | .mid _ _ _ _ _ _ _ => False
  acc := fun st =>
    match st with
    | .bdry _ _ => True
    | _ => False
  step := fun st a _ st' =>
    match st with
    | .pref q =>
      ∃ (w : Fin qs.length → Γ) (q' : Q),
        M.step q a w q' ∧
        (st' = .pref q' ∨ ∃ pStar : Fin (numInf qs + 1) → Q,
          pStar ⟨0, Nat.zero_lt_succ _⟩ = q' ∧ st' = .bdry pStar ⟨0, activeLen_pos qs⟩)
    | .bdry pStar idx =>
      ∃ nxt0 nxt1 sf0' sf1' diff',
        BlockStep M a idx pStar (blockInitCur1 qs pStar idx) false false false nxt0 nxt1 sf0' sf1' diff' ∧
        (st' = .mid pStar idx nxt0 nxt1 sf0' sf1' diff' ∨
         (BlockDone qs pStar idx nxt0 nxt1 sf0' sf1' diff' ∧ st' = .bdry pStar (nextSlot qs idx)))
    | .mid pStar idx cur0 cur1 sf0 sf1 diff =>
      ∃ nxt0 nxt1 sf0' sf1' diff',
        BlockStep M a idx cur0 cur1 sf0 sf1 diff nxt0 nxt1 sf0' sf1' diff' ∧
        (st' = .mid pStar idx nxt0 nxt1 sf0' sf1' diff' ∨
         (BlockDone qs pStar idx nxt0 nxt1 sf0' sf1' diff' ∧ st' = .bdry pStar (nextSlot qs idx)))

/-- Elementary least-number principle (zero-Mathlib): if `∃ t ≥ lo, P t`, then there is a
    least `t ≥ lo` with `P t`. -/
theorem exists_least_ge (P : Nat → Prop) (lo : Nat) (h : ∃ t ≥ lo, P t) :
    ∃ t, lo ≤ t ∧ P t ∧ ∀ s, lo ≤ s → s < t → ¬ P s := by
  classical
  rcases h with ⟨t0, ht0_ge, ht0_P⟩
  suffices hind : ∀ d : Nat, P (lo + d) → ∃ t, lo ≤ t ∧ P t ∧ ∀ s, lo ≤ s → s < t → ¬ P s by
    have heq : lo + (t0 - lo) = t0 := by omega
    exact hind (t0 - lo) (by rw [heq]; exact ht0_P)
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hPd
    by_cases hex : ∃ d' < d, P (lo + d')
    · rcases hex with ⟨d', hd'lt, hPd'⟩
      exact ih d' hd'lt hPd'
    · refine ⟨lo + d, Nat.le_add_right lo d, hPd, fun s hs1 hs2 hPs => ?_⟩
      have heqs : lo + (s - lo) = s := by omega
      exact hex ⟨s - lo, by omega, by rw [heqs]; exact hPs⟩

/-- Helper predicate: is a `ChainState` a boundary state? -/
def ChainState.isBdry {qs : List QKind} {Q : Type w} : ChainState qs Q → Prop
  | .bdry _ _ => True
  | _ => False

/-- Soundness of `chainNBA`: any accepting run of `chainNBA qs M` on `u` yields a `WeakCyclicWitness M u`. -/
theorem chainNBA_to_weakCyclic {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} {M : NBA A Γ Q qs.length} {u : Nat → A}
    (hacc : (chainNBA qs M).Accepts u (fun i => absurd i.isLt (Nat.not_lt_zero _))) :
    WeakCyclicWitness M u := by
  classical
  rcases hacc with ⟨ρ, ⟨hinit, htr⟩, hinf⟩
  have hfirst : ∃ t, 0 ≤ t ∧ (ρ t).isBdry ∧ ∀ s, 0 ≤ s → s < t → ¬ (ρ s).isBdry :=
    exists_least_ge (fun t => (ρ t).isBdry) 0 (by
      rcases hinf 0 with ⟨t, ht, hB⟩
      exact ⟨t, ht, by cases h : ρ t <;> simp [chainNBA, ChainState.isBdry] at hB ⊢ <;> rw [h] at hB <;> exact hB⟩)
  have hnext : ∀ lo, ∃ t, lo + 1 ≤ t ∧ (ρ t).isBdry ∧ ∀ s, lo + 1 ≤ s → s < t → ¬ (ρ s).isBdry := fun lo =>
    exists_least_ge (fun t => (ρ t).isBdry) (lo + 1) (by
      rcases hinf (lo + 1) with ⟨t, ht, hB⟩
      exact ⟨t, ht, by cases h : ρ t <;> simp [chainNBA, ChainState.isBdry] at hB ⊢ <;> rw [h] at hB <;> exact hB⟩)
  let T : Nat → Nat := fun n =>
    Nat.rec (motive := fun _ => Nat) (Classical.choose hfirst) (fun _ prev => Classical.choose (hnext prev)) n
  have hT0_spec : 0 ≤ T 0 ∧ (ρ (T 0)).isBdry ∧ ∀ s, 0 ≤ s → s < T 0 → ¬ (ρ s).isBdry :=
    Classical.choose_spec hfirst
  have hTsucc_spec : ∀ a, T a + 1 ≤ T (a + 1) ∧ (ρ (T (a + 1))).isBdry ∧
      ∀ s, T a + 1 ≤ s → s < T (a + 1) → ¬ (ρ s).isBdry :=
    fun a => Classical.choose_spec (hnext (T a))
  have hT_mono : StrictMonoNat T := by
    intro i j hij
    induction j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j ihj =>
      have hstep : T j < T (j + 1) := (hTsucc_spec j).1
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | heq
      · exact Nat.lt_trans (ihj hlt) hstep
      · subst heq; exact hstep
  have hpref_and_T0 : ∃ pStar : Fin (numInf qs + 1) → Q,
      ρ (T 0) = .bdry pStar ⟨0, activeLen_pos qs⟩ ∧
      HasPrefixRun M u (T 0) (pStar ⟨0, Nat.zero_lt_succ _⟩) := by
    by_cases h0 : T 0 = 0
    · cases hρ0 : ρ 0 with
      | pref q => have := hT0_spec.2.1; rw [h0, hρ0] at this; exact nomatch this
      | mid _ _ _ _ _ _ _ => have := hT0_spec.2.1; rw [h0, hρ0] at this; exact nomatch this
      | bdry pStar idx =>
        rw [hρ0] at hinit
        dsimp only [chainNBA] at hinit
        have hidx0 : idx = ⟨0, activeLen_pos qs⟩ := Fin.ext hinit.1
        subst hidx0
        refine ⟨pStar, by rw [h0, hρ0], ?_⟩
        have htr0 := htr 0
        rw [hρ0] at htr0
        dsimp only [chainNBA] at htr0
        rcases htr0 with ⟨nxt0, nxt1, sf0', sf1', diff', hBS, _⟩
        have hhasW : ∃ w0 : Fin qs.length → Nat → Γ, True := by
          dsimp only [BlockStep] at hBS
          cases hslot : slotCoord qs ⟨0, activeLen_pos qs⟩ with
          | none =>
            rw [hslot] at hBS
            rcases hBS with ⟨w, _⟩
            exact ⟨fun i _ => w ⟨0, Nat.zero_lt_succ _⟩ i, trivial⟩
          | some k =>
            rw [hslot] at hBS
            dsimp only at hBS
            split at hBS
            · rcases hBS with ⟨w, _⟩; exact ⟨fun i _ => w ⟨0, Nat.zero_lt_succ _⟩ i, trivial⟩
            · rcases hBS with ⟨w0, _⟩; exact ⟨fun i _ => w0 ⟨0, Nat.zero_lt_succ _⟩ i, trivial⟩
        rcases hhasW with ⟨w0, _⟩
        refine ⟨pStar ⟨0, Nat.zero_lt_succ _⟩, w0, hinit.2, ⟨fun _ => pStar ⟨0, Nat.zero_lt_succ _⟩, rfl, rfl, ?_, fun h => nomatch h⟩⟩
        intro t _ hlt; omega
    · have hpos : 0 < T 0 := Nat.pos_of_ne_zero h0
      have hallPref : ∀ t, t < T 0 → ∃ q, ρ t = .pref q := by
        intro t
        induction t with
        | zero =>
          intro hlt
          cases hρ0 : ρ 0 with
          | pref q => exact ⟨q, rfl⟩
          | bdry pStar idx => exfalso; exact hT0_spec.2.2 0 (Nat.le_refl 0) hlt (by rw [hρ0]; trivial)
          | mid _ _ _ _ _ _ _ => rw [hρ0] at hinit; exact nomatch hinit
        | succ t iht =>
          intro hlt
          rcases iht (by omega) with ⟨q, hq⟩
          have hstep := htr t
          rw [hq] at hstep
          dsimp only [chainNBA] at hstep
          rcases hstep with ⟨w, q', _, hEq | ⟨pStar, _, hEq⟩⟩
          · exact ⟨q', hEq⟩
          · exfalso; exact hT0_spec.2.2 (t + 1) (Nat.zero_le _) hlt (by rw [hEq]; trivial)
      rcases hallPref (T 0 - 1) (by omega) with ⟨qLast, hqLast⟩
      have hstepLast := htr (T 0 - 1)
      have hT0eq : T 0 - 1 + 1 = T 0 := by omega
      rw [hqLast, hT0eq] at hstepLast
      dsimp only [chainNBA] at hstepLast
      rcases hstepLast with ⟨wLast, q', hstepM_last, hEq | ⟨pStar, hp0Eq, hBdry⟩⟩
      · exfalso; have := hT0_spec.2.1; rw [hEq] at this; exact nomatch this
      · refine ⟨pStar, hBdry, ?_⟩
        let qOf (t : Nat) : Q :=
          if ht : t < T 0 then Classical.choose (hallPref t ht) else pStar ⟨0, Nat.zero_lt_succ _⟩
        have hqOf : ∀ t (ht : t < T 0), ρ t = .pref (qOf t) := fun t ht => by
          dsimp only [qOf]; rw [dite_eq_left ht]; exact Classical.choose_spec (hallPref t ht)
        have hstepAt : ∀ t (ht : t < T 0), ∃ w : Fin qs.length → Γ, M.step (qOf t) (u t) w (qOf (t + 1)) := by
          intro t ht
          have hst := htr t
          rw [hqOf t ht] at hst
          dsimp only [chainNBA] at hst
          rcases hst with ⟨w, qNext, hMstep, hEq | ⟨pS', hpS', hEq⟩⟩
          · by_cases ht1 : t + 1 < T 0
            · have h2 := hqOf (t + 1) ht1
              rw [hEq] at h2
              have hqEq : qNext = qOf (t + 1) := by cases h2; rfl
              rw [← hqEq]; exact ⟨w, hMstep⟩
            · have heqT0 : t + 1 = T 0 := by omega
              exfalso; have := hT0_spec.2.1; rw [← heqT0, hEq] at this; exact nomatch this
          · by_cases ht1 : t + 1 < T 0
            · exfalso; exact hT0_spec.2.2 (t + 1) (Nat.zero_le _) ht1 (by rw [hEq]; trivial)
            · have heqT0 : t + 1 = T 0 := by omega
              rw [heqT0, hBdry] at hEq
              have hpEq : pStar = pS' := by cases hEq; rfl
              have hqT0 : qOf (t + 1) = pStar ⟨0, Nat.zero_lt_succ _⟩ := by
                dsimp only [qOf]; rw [dite_eq_right ht1]
              rw [hqT0, hpEq, hpS']
              exact ⟨w, hMstep⟩
        let wPref : Fin qs.length → Nat → Γ := fun i t =>
          if ht : t < T 0 then Classical.choose (hstepAt t ht) i else wLast i
        have hinit0 : M.init (qOf 0) := by
          have h0' := hqOf 0 hpos
          rw [h0'] at hinit; exact hinit
        refine ⟨qOf 0, wPref, hinit0, ⟨qOf, rfl, ?_, ?_, fun h => nomatch h⟩⟩
        · dsimp only [qOf]; rw [dite_eq_right (Nat.lt_irrefl (T 0))]
        · intro t _ ht
          have hw : (fun i => wPref i t) = Classical.choose (hstepAt t ht) := by
            funext i; dsimp only [wPref]; rw [dite_eq_left ht]
          rw [hw]
          exact Classical.choose_spec (hstepAt t ht)
  rcases hpref_and_T0 with ⟨pStar, hρT0, hpref⟩
  have htrace_block : ∀ (a : Nat) (idx : Fin (activeLen qs)),
      ρ (T a) = .bdry pStar idx →
      ρ (T (a + 1)) = .bdry pStar (nextSlot qs idx) ∧
      match slotCoord qs idx with
      | none => ∃ W, IsBaseline M u pStar (T a) (T (a + 1)) W
      | some k => IsTypeKBlock M u pStar (T a) (T (a + 1)) k := by
    intro a idx hρTa
    have hTlt : T a < T (a + 1) := (hTsucc_spec a).1
    have hmid_inv : ∀ t, T a < t → t < T (a + 1) →
        ∃ cur0 cur1 sf0 sf1 diff, ρ t = .mid pStar idx cur0 cur1 sf0 sf1 diff := by
      intro t ht1 ht2
      suffices hind : ∀ d, T a + 1 + d < T (a + 1) →
          ∃ cur0 cur1 sf0 sf1 diff, ρ (T a + 1 + d) = .mid pStar idx cur0 cur1 sf0 sf1 diff by
        have heq : T a + 1 + (t - (T a + 1)) = t := by omega
        rw [← heq]; exact hind (t - (T a + 1)) (by omega)
      intro d
      induction d with
      | zero =>
        intro hlt
        have hst := htr (T a)
        rw [hρTa] at hst
        dsimp only [chainNBA] at hst
        rcases hst with ⟨n0, n1, s0, s1, df, _, hEq | ⟨_, hEq⟩⟩
        · exact ⟨n0, n1, s0, s1, df, hEq⟩
        · exfalso; exact (hTsucc_spec a).2.2 (T a + 1) (Nat.le_refl _) hlt (by rw [hEq]; trivial)
      | succ d ihd =>
        intro hlt
        rcases ihd (by omega) with ⟨c0, c1, s0, s1, df, hρd⟩
        have hst := htr (T a + 1 + d)
        rw [hρd] at hst
        dsimp only [chainNBA] at hst
        rcases hst with ⟨n0, n1, s0', s1', df', _, hEq | ⟨_, hEq⟩⟩
        · exact ⟨n0, n1, s0', s1', df', hEq⟩
        · exfalso; exact (hTsucc_spec a).2.2 (T a + 1 + d + 1) (by omega) hlt (by rw [hEq]; trivial)
    have hlast_step : ∃ (n0 n1 : Fin (numInf qs + 1) → Q) (s0 s1 df : Bool),
        ρ (T (a + 1)) = .bdry pStar (nextSlot qs idx) ∧
        BlockDone qs pStar idx n0 n1 s0 s1 df ∧
        ((T a + 1 = T (a + 1) ∧
          BlockStep M (u (T a)) idx pStar (blockInitCur1 qs pStar idx) false false false n0 n1 s0 s1 df) ∨
         (T a + 1 < T (a + 1) ∧
          ∃ c0 c1 sc0 sc1 d0, ρ (T (a + 1) - 1) = .mid pStar idx c0 c1 sc0 sc1 d0 ∧
            BlockStep M (u (T (a + 1) - 1)) idx c0 c1 sc0 sc1 d0 n0 n1 s0 s1 df)) := by
      rcases Nat.eq_or_lt_of_le (hTsucc_spec a).1 with h1step | hgt
      · have hst := htr (T a)
        rw [hρTa, h1step] at hst
        dsimp only [chainNBA] at hst
        rcases hst with ⟨n0, n1, s0, s1, df, hBS, hEq | ⟨hDone, hEq⟩⟩
        · exfalso; have := (hTsucc_spec a).2.1; rw [hEq] at this; exact nomatch this
        · exact ⟨n0, n1, s0, s1, df, hEq, hDone, Or.inl ⟨h1step, hBS⟩⟩
      · rcases hmid_inv (T (a + 1) - 1) (by omega) (by omega) with ⟨c0, c1, sc0, sc1, d0, hρprev⟩
        have hst := htr (T (a + 1) - 1)
        have hsucc : T (a + 1) - 1 + 1 = T (a + 1) := by omega
        rw [hρprev, hsucc] at hst
        dsimp only [chainNBA] at hst
        rcases hst with ⟨n0, n1, s0, s1, df, hBS, hEq | ⟨hDone, hEq⟩⟩
        · exfalso; have := (hTsucc_spec a).2.1; rw [hEq] at this; exact nomatch this
        · exact ⟨n0, n1, s0, s1, df, hEq, hDone, Or.inr ⟨hgt, c0, c1, sc0, sc1, d0, hρprev, hBS⟩⟩
    rcases hlast_step with ⟨endC0, endC1, endSF0, endSF1, endDF, hρNext, hDoneEnd, hLastBS⟩
    refine ⟨hρNext, ?_⟩
    let getMid (t : Nat) (h1 : T a < t) (h2 : t < T (a + 1)) :=
      let h := hmid_inv t h1 h2
      let c0 := Classical.choose h
      let h2' := Classical.choose_spec h
      let c1 := Classical.choose h2'
      let h3' := Classical.choose_spec h2'
      let s0 := Classical.choose h3'
      let h4' := Classical.choose_spec h3'
      let s1 := Classical.choose h4'
      let h5' := Classical.choose_spec h4'
      let df := Classical.choose h5'
      (c0, c1, s0, s1, df)
    have hgetMid : ∀ t (h1 : T a < t) (h2 : t < T (a + 1)),
        let m := getMid t h1 h2
        ρ t = .mid pStar idx m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2 := fun t h1 h2 =>
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hmid_inv t h1 h2)))))
    let C0 (t : Nat) : Fin (numInf qs + 1) → Q :=
      if t = T a then pStar
      else if h : T a < t ∧ t < T (a + 1) then (getMid t h.1 h.2).1
      else endC0
    let C1 (t : Nat) : Fin (numInf qs + 1) → Q :=
      if t = T a then blockInitCur1 qs pStar idx
      else if h : T a < t ∧ t < T (a + 1) then (getMid t h.1 h.2).2.1
      else endC1
    let SF0 (t : Nat) : Bool :=
      if t = T a then false
      else if h : T a < t ∧ t < T (a + 1) then (getMid t h.1 h.2).2.2.1
      else endSF0
    let SF1 (t : Nat) : Bool :=
      if t = T a then false
      else if h : T a < t ∧ t < T (a + 1) then (getMid t h.1 h.2).2.2.2.1
      else endSF1
    let DF (t : Nat) : Bool :=
      if t = T a then false
      else if h : T a < t ∧ t < T (a + 1) then (getMid t h.1 h.2).2.2.2.2
      else endDF
    have hC0_start : C0 (T a) = pStar := by dsimp only [C0]; rw [ite_eq_left rfl]
    have hC0_end : C0 (T (a + 1)) = endC0 := by
      dsimp only [C0]; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
    have hC1_start : C1 (T a) = blockInitCur1 qs pStar idx := by dsimp only [C1]; rw [ite_eq_left rfl]
    have hC1_end : C1 (T (a + 1)) = endC1 := by
      dsimp only [C1]; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
    have hSF0_start : SF0 (T a) = false := by dsimp only [SF0]; rw [ite_eq_left rfl]
    have hSF0_end : SF0 (T (a + 1)) = endSF0 := by
      dsimp only [SF0]; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
    have hSF1_start : SF1 (T a) = false := by dsimp only [SF1]; rw [ite_eq_left rfl]
    have hSF1_end : SF1 (T (a + 1)) = endSF1 := by
      dsimp only [SF1]; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
    have hDF_start : DF (T a) = false := by dsimp only [DF]; rw [ite_eq_left rfl]
    have hDF_end : DF (T (a + 1)) = endDF := by
      dsimp only [DF]; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
    have hAtMid : ∀ t (h1 : T a < t) (h2 : t < T (a + 1)),
        C0 t = (getMid t h1 h2).1 ∧ C1 t = (getMid t h1 h2).2.1 ∧
        SF0 t = (getMid t h1 h2).2.2.1 ∧ SF1 t = (getMid t h1 h2).2.2.2.1 ∧
        DF t = (getMid t h1 h2).2.2.2.2 := by
      intro t h1 h2
      have hne : t ≠ T a := by omega
      exact ⟨by dsimp only [C0]; rw [ite_eq_right hne, dite_eq_left ⟨h1, h2⟩],
             by dsimp only [C1]; rw [ite_eq_right hne, dite_eq_left ⟨h1, h2⟩],
             by dsimp only [SF0]; rw [ite_eq_right hne, dite_eq_left ⟨h1, h2⟩],
             by dsimp only [SF1]; rw [ite_eq_right hne, dite_eq_left ⟨h1, h2⟩],
             by dsimp only [DF]; rw [ite_eq_right hne, dite_eq_left ⟨h1, h2⟩]⟩
    have hallStep : ∀ t, T a ≤ t → t < T (a + 1) →
        BlockStep M (u t) idx (C0 t) (C1 t) (SF0 t) (SF1 t) (DF t)
          (C0 (t + 1)) (C1 (t + 1)) (SF0 (t + 1)) (SF1 (t + 1)) (DF (t + 1)) := by
      intro t ht1 ht2
      by_cases htlast : t + 1 = T (a + 1)
      · rw [htlast, hC0_end, hC1_end, hSF0_end, hSF1_end, hDF_end]
        by_cases ht0 : t = T a
        · rw [ht0, hC0_start, hC1_start, hSF0_start, hSF1_start, hDF_start]
          rcases hLastBS with ⟨_, hBS⟩ | ⟨hgt, _⟩
          · exact hBS
          · omega
        · have hmidT : T a < t ∧ t < T (a + 1) := ⟨by omega, ht2⟩
          rcases hAtMid t hmidT.1 hmidT.2 with ⟨hc0, hc1, hs0, hs1, hdf⟩
          rw [hc0, hc1, hs0, hs1, hdf]
          rcases hLastBS with ⟨h1s, _⟩ | ⟨_, c0, c1, sc0, sc1, d0, hρp, hBS⟩
          · omega
          · have heqT : t = T (a + 1) - 1 := by omega
            have hgm := hgetMid t hmidT.1 hmidT.2
            have hρt : ρ t = .mid pStar idx c0 c1 sc0 sc1 d0 := by rw [heqT]; exact hρp
            rw [hρt] at hgm
            cases hgm
            have hu : u t = u (T (a + 1) - 1) := congrArg u heqT
            rw [hu]; exact hBS
      · have hmid1 : T a < t + 1 ∧ t + 1 < T (a + 1) := ⟨by omega, by omega⟩
        rcases hAtMid (t + 1) hmid1.1 hmid1.2 with ⟨hc0', hc1', hs0', hs1', hdf'⟩
        rw [hc0', hc1', hs0', hs1', hdf']
        have hgm1 := hgetMid (t + 1) hmid1.1 hmid1.2
        by_cases ht0 : t = T a
        · subst ht0
          rw [hC0_start, hC1_start, hSF0_start, hSF1_start, hDF_start]
          have hst := htr (T a)
          rw [hρTa] at hst
          dsimp only [chainNBA] at hst
          rcases hst with ⟨n0, n1, s0, s1, df, hBS, hEq | ⟨_, hEq⟩⟩
          · rw [hgm1] at hEq
            cases hEq
            exact hBS
          · exfalso; exact (hTsucc_spec a).2.2 (T a + 1) (Nat.le_refl _) hmid1.2 (by rw [hEq]; trivial)
        · have hmidT : T a < t ∧ t < T (a + 1) := ⟨by omega, ht2⟩
          rcases hAtMid t hmidT.1 hmidT.2 with ⟨hc0, hc1, hs0, hs1, hdf⟩
          rw [hc0, hc1, hs0, hs1, hdf]
          have hgm := hgetMid t hmidT.1 hmidT.2
          have hst := htr t
          rw [hgm] at hst
          dsimp only [chainNBA] at hst
          rcases hst with ⟨n0, n1, s0, s1, df, hBS, hEq | ⟨_, hEq⟩⟩
          · rw [hgm1] at hEq
            cases hEq
            exact hBS
          · exfalso; exact (hTsucc_spec a).2.2 (t + 1) (by omega) hmid1.2 (by rw [hEq]; trivial)
    have hflag : ∀ (F : Nat → Bool) (P : Nat → Prop),
        F (T a) = false →
        (∀ t, T a ≤ t → t < T (a + 1) → (F (t + 1) = true ↔ F t = true ∨ P t)) →
        F (T (a + 1)) = true → ∃ t, T a ≤ t ∧ t < T (a + 1) ∧ P t := by
      intro F P hF0 hFstep hFend
      suffices hind : ∀ d, T a + d ≤ T (a + 1) → F (T a + d) = true → ∃ t, T a ≤ t ∧ t < T a + d ∧ P t by
        have heq : T a + (T (a + 1) - T a) = T (a + 1) := by omega
        rcases hind (T (a + 1) - T a) (by omega) (by rwa [heq]) with ⟨t, ht1, ht2, hPt⟩
        exact ⟨t, ht1, by omega, hPt⟩
      intro d
      induction d with
      | zero => intro _ htrue; rw [Nat.add_zero, hF0] at htrue; exact nomatch htrue
      | succ d ihd =>
        intro hle htrue
        rcases (hFstep (T a + d) (Nat.le_add_right _ _) (by omega)).mp htrue with hprev | hnow
        · rcases ihd (by omega) hprev with ⟨t, ht1, ht2, hPt⟩
          exact ⟨t, ht1, by omega, hPt⟩
        · exact ⟨T a + d, Nat.le_add_right _ _, by omega, hnow⟩
    cases hslot : slotCoord qs idx with
    | none =>
      dsimp only [BlockDone] at hDoneEnd; rw [hslot] at hDoneEnd
      have hBS_at : ∀ t (ht : T a ≤ t ∧ t < T (a + 1)),
          ∃ w : Fin (numInf qs + 1) → Fin qs.length → Γ,
            OneStepAgree qs w ∧
            (∀ s, M.step (C0 t s) (u t) (w s) (C0 (t + 1) s)) ∧
            (SF0 (t + 1) = true ↔ SF0 t = true ∨ M.acc (C0 (t + 1) ⟨numInf qs, Nat.lt_succ_self _⟩)) := by
        intro t ht
        have h := hallStep t ht.1 ht.2
        dsimp only [BlockStep] at h; rw [hslot] at h
        rcases h with ⟨w, h1, h2, h3, _⟩
        exact ⟨w, h1, h2, h3⟩
      have hwDef : Fin (numInf qs + 1) → Fin qs.length → Γ :=
        Classical.choose (hBS_at (T a) ⟨Nat.le_refl _, hTlt⟩)
      let W : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ := fun s i t =>
        if ht : T a ≤ t ∧ t < T (a + 1) then Classical.choose (hBS_at t ht) s i else hwDef s i
      refine ⟨W, ?_, ?_⟩
      · intro i s1 s2 hs1 hs2 t ht1 ht2
        dsimp only [W]; rw [dite_eq_left ⟨ht1, ht2⟩, dite_eq_left ⟨ht1, ht2⟩]
        exact (Classical.choose_spec (hBS_at t ⟨ht1, ht2⟩)).1 i s1 s2 hs1 hs2
      · intro s
        refine ⟨fun t => C0 t s, by dsimp only; rw [hC0_start], by dsimp only; rw [hC0_end, hDoneEnd.1], ?_, ?_⟩
        · intro t ht1 ht2
          have hw : (fun i => W s i t) = Classical.choose (hBS_at t ⟨ht1, ht2⟩) s := by
            funext i; dsimp only [W]; rw [dite_eq_left ⟨ht1, ht2⟩]
          rw [hw]; exact (Classical.choose_spec (hBS_at t ⟨ht1, ht2⟩)).2.1 s
        · intro hsTop
          have hsEq : s = ⟨numInf qs, Nat.lt_succ_self _⟩ := Fin.ext (beq_iff_eq.mp hsTop)
          rw [hsEq]
          rcases hflag SF0 (fun t => M.acc (C0 (t + 1) ⟨numInf qs, Nat.lt_succ_self _⟩))
            hSF0_start (fun t ht1 ht2 => (Classical.choose_spec (hBS_at t ⟨ht1, ht2⟩)).2.2)
            (by rw [hSF0_end]; exact hDoneEnd.2) with ⟨t, ht1, ht2, haccT⟩
          exact ⟨t + 1, by omega, by omega, haccT⟩
    | some k =>
      dsimp only [BlockDone] at hDoneEnd; rw [hslot] at hDoneEnd; dsimp only at hDoneEnd
      dsimp only [IsTypeKBlock]
      by_cases hinf : qs[k] = .inf
      · rw [dite_eq_left hinf] at hDoneEnd ⊢
        have hBS_at : ∀ t (ht : T a ≤ t ∧ t < T (a + 1)),
            ∃ (w : Fin (numInf qs + 1) → Fin qs.length → Γ) (d : Fin qs.length → Γ),
              OneStepAgree qs w ∧
              (∀ s, M.step (C0 t s) (u t) (w s) (C0 (t + 1) s)) ∧
              M.step (C1 t ⟨0, Nat.zero_lt_succ _⟩) (u t) d (C1 (t + 1) ⟨0, Nat.zero_lt_succ _⟩) ∧
              (∀ i : Fin qs.length, i.val < k.val → d i = w ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ i) ∧
              (SF0 (t + 1) = true ↔ SF0 t = true ∨ M.acc (C0 (t + 1) ⟨numInf qs, Nat.lt_succ_self _⟩)) ∧
              (DF (t + 1) = true ↔ DF t = true ∨ d k ≠ w ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k) := by
          intro t ht
          have h := hallStep t ht.1 ht.2
          dsimp only [BlockStep] at h; rw [hslot] at h; dsimp only at h
          rw [ite_eq_left hinf] at h
          rcases h with ⟨w, d, h1, h2, h3, h4, h5, h6, _⟩
          exact ⟨w, d, h1, h2, h3, h4, h5, h6⟩
        let getW (t : Nat) (ht : T a ≤ t ∧ t < T (a + 1)) := Classical.choose (hBS_at t ht)
        let getD (t : Nat) (ht : T a ≤ t ∧ t < T (a + 1)) := Classical.choose (Classical.choose_spec (hBS_at t ht))
        have hgetWD := fun t ht => Classical.choose_spec (Classical.choose_spec (hBS_at t ht))
        let wDef := getW (T a) ⟨Nat.le_refl _, hTlt⟩
        let dDef := getD (T a) ⟨Nat.le_refl _, hTlt⟩
        let W : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ := fun s i t =>
          if ht : T a ≤ t ∧ t < T (a + 1) then getW t ht s i else wDef s i
        let d : Fin qs.length → Nat → Γ := fun i t =>
          if ht : T a ≤ t ∧ t < T (a + 1) then getD t ht i else dDef i
        refine ⟨W, d, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · intro i s1 s2 hs1 hs2 t ht1 ht2
          dsimp only [W]; rw [dite_eq_left ⟨ht1, ht2⟩, dite_eq_left ⟨ht1, ht2⟩]
          exact (hgetWD t ⟨ht1, ht2⟩).1 i s1 s2 hs1 hs2
        · intro s
          refine ⟨fun t => C0 t s, by dsimp only; rw [hC0_start], by dsimp only; rw [hC0_end, hDoneEnd.1], ?_, ?_⟩
          · intro t ht1 ht2
            have hw : (fun i => W s i t) = getW t ⟨ht1, ht2⟩ s := by
              funext i; dsimp only [W]; rw [dite_eq_left ⟨ht1, ht2⟩]
            rw [hw]; exact (hgetWD t ⟨ht1, ht2⟩).2.1 s
          · intro hsTop
            have hsEq : s = ⟨numInf qs, Nat.lt_succ_self _⟩ := Fin.ext (beq_iff_eq.mp hsTop)
            rw [hsEq]
            rcases hflag SF0 (fun t => M.acc (C0 (t + 1) ⟨numInf qs, Nat.lt_succ_self _⟩))
              hSF0_start (fun t ht1 ht2 => (hgetWD t ⟨ht1, ht2⟩).2.2.2.2.1)
              (by rw [hSF0_end]; exact hDoneEnd.2.2.1) with ⟨t, ht1, ht2, haccT⟩
            exact ⟨t + 1, by omega, by omega, haccT⟩
        · have hC1_0 : C1 (T a) ⟨0, Nat.zero_lt_succ _⟩ = pStar ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ := by
            rw [hC1_start]; dsimp only [blockInitCur1]; rw [hslot]; dsimp only; rw [ite_eq_left hinf]
          refine ⟨fun t => C1 t ⟨0, Nat.zero_lt_succ _⟩, ?_, ?_, ?_, fun h => nomatch h⟩
          · exact hC1_0
          · dsimp only; rw [hC1_end]; exact hDoneEnd.2.1
          · intro t ht1 ht2
            have hd : (fun i => d i t) = getD t ⟨ht1, ht2⟩ := by
              funext i; dsimp only [d]; rw [dite_eq_left ⟨ht1, ht2⟩]
            rw [hd]; exact (hgetWD t ⟨ht1, ht2⟩).2.2.1
        · intro i hi t ht1 ht2
          dsimp only [d, W]; rw [dite_eq_left ⟨ht1, ht2⟩, dite_eq_left ⟨ht1, ht2⟩]
          exact (hgetWD t ⟨ht1, ht2⟩).2.2.2.1 i hi
        · rcases hflag DF (fun t =>
              if ht : T a ≤ t ∧ t < T (a + 1) then
                getD t ht k ≠ getW t ht ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k
              else False)
            hDF_start (fun t ht1 ht2 => by
              rw [dite_eq_left ⟨ht1, ht2⟩]; exact (hgetWD t ⟨ht1, ht2⟩).2.2.2.2.2)
            (by rw [hDF_end]; exact hDoneEnd.2.2.2) with ⟨t, ht1, ht2, hneq⟩
          rw [dite_eq_left ⟨ht1, ht2⟩] at hneq
          refine ⟨t, ht1, ht2, ?_⟩
          dsimp only [d, W]; rw [dite_eq_left ⟨ht1, ht2⟩, dite_eq_left ⟨ht1, ht2⟩]
          exact hneq
      · have hunc : qs[k] = .unc := by
          have hmem : k ∈ activeCoords qs := List.mem_of_getElem? hslot
          have hne := mem_activeCoords.mp hmem
          cases hqk : qs[k] with
          | ex => exact absurd hqk hne
          | inf => exact absurd hqk hinf
          | unc => rfl
        rw [dite_eq_right hinf] at hDoneEnd ⊢
        rw [dite_eq_left hunc]
        have hBS_at : ∀ t (ht : T a ≤ t ∧ t < T (a + 1)),
            ∃ (w0 w1 : Fin (numInf qs + 1) → Fin qs.length → Γ),
              OneStepAgree qs w0 ∧ OneStepAgree qs w1 ∧
              (∀ s, M.step (C0 t s) (u t) (w0 s) (C0 (t + 1) s)) ∧
              (∀ s, M.step (C1 t s) (u t) (w1 s) (C1 (t + 1) s)) ∧
              (∀ s : Fin (numInf qs + 1), s.val < qLevel qs k.val → ∀ i, w0 s i = w1 s i) ∧
              (∀ i : Fin qs.length, i.val < k.val →
                w0 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ i =
                w1 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ i) ∧
              (SF0 (t + 1) = true ↔ SF0 t = true ∨ M.acc (C0 (t + 1) ⟨numInf qs, Nat.lt_succ_self _⟩)) ∧
              (SF1 (t + 1) = true ↔ SF1 t = true ∨ M.acc (C1 (t + 1) ⟨numInf qs, Nat.lt_succ_self _⟩)) ∧
              (DF (t + 1) = true ↔ DF t = true ∨
                w0 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k ≠
                w1 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k) := by
          intro t ht
          have h := hallStep t ht.1 ht.2
          dsimp only [BlockStep] at h; rw [hslot] at h; dsimp only at h
          rw [ite_eq_right hinf] at h; exact h
        let getW0 (t : Nat) (ht : T a ≤ t ∧ t < T (a + 1)) := Classical.choose (hBS_at t ht)
        let getW1 (t : Nat) (ht : T a ≤ t ∧ t < T (a + 1)) := Classical.choose (Classical.choose_spec (hBS_at t ht))
        have hgetW01 := fun t ht => Classical.choose_spec (Classical.choose_spec (hBS_at t ht))
        let w0Def := getW0 (T a) ⟨Nat.le_refl _, hTlt⟩
        let w1Def := getW1 (T a) ⟨Nat.le_refl _, hTlt⟩
        let W0 : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ := fun s i t =>
          if ht : T a ≤ t ∧ t < T (a + 1) then getW0 t ht s i else w0Def s i
        let W1 : Fin (numInf qs + 1) → Fin qs.length → Nat → Γ := fun s i t =>
          if ht : T a ≤ t ∧ t < T (a + 1) then getW1 t ht s i else w1Def s i
        have hC1_pStar : C1 (T a) = pStar := by
          rw [hC1_start]; dsimp only [blockInitCur1]; rw [hslot]; dsimp only; rw [ite_eq_right hinf]
        refine ⟨W0, W1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · intro i s1 s2 hs1 hs2 t ht1 ht2
          dsimp only [W0]; rw [dite_eq_left ⟨ht1, ht2⟩, dite_eq_left ⟨ht1, ht2⟩]
          exact (hgetW01 t ⟨ht1, ht2⟩).1 i s1 s2 hs1 hs2
        · intro s
          refine ⟨fun t => C0 t s, by dsimp only; rw [hC0_start], by dsimp only; rw [hC0_end, hDoneEnd.1], ?_, ?_⟩
          · intro t ht1 ht2
            have hw : (fun i => W0 s i t) = getW0 t ⟨ht1, ht2⟩ s := by
              funext i; dsimp only [W0]; rw [dite_eq_left ⟨ht1, ht2⟩]
            rw [hw]; exact (hgetW01 t ⟨ht1, ht2⟩).2.2.1 s
          · intro hsTop
            have hsEq : s = ⟨numInf qs, Nat.lt_succ_self _⟩ := Fin.ext (beq_iff_eq.mp hsTop)
            rw [hsEq]
            rcases hflag SF0 (fun t => M.acc (C0 (t + 1) ⟨numInf qs, Nat.lt_succ_self _⟩))
              hSF0_start (fun t ht1 ht2 => (hgetW01 t ⟨ht1, ht2⟩).2.2.2.2.2.2.1)
              (by rw [hSF0_end]; exact hDoneEnd.2.2.1) with ⟨t, ht1, ht2, haccT⟩
            exact ⟨t + 1, by omega, by omega, haccT⟩
        · intro i s1 s2 hs1 hs2 t ht1 ht2
          dsimp only [W1]; rw [dite_eq_left ⟨ht1, ht2⟩, dite_eq_left ⟨ht1, ht2⟩]
          exact (hgetW01 t ⟨ht1, ht2⟩).2.1 i s1 s2 hs1 hs2
        · intro s
          refine ⟨fun t => C1 t s, by dsimp only; rw [hC1_pStar], by dsimp only; rw [hC1_end, hDoneEnd.2.1], ?_, ?_⟩
          · intro t ht1 ht2
            have hw : (fun i => W1 s i t) = getW1 t ⟨ht1, ht2⟩ s := by
              funext i; dsimp only [W1]; rw [dite_eq_left ⟨ht1, ht2⟩]
            rw [hw]; exact (hgetW01 t ⟨ht1, ht2⟩).2.2.2.1 s
          · intro hsTop
            have hsEq : s = ⟨numInf qs, Nat.lt_succ_self _⟩ := Fin.ext (beq_iff_eq.mp hsTop)
            rw [hsEq]
            rcases hflag SF1 (fun t => M.acc (C1 (t + 1) ⟨numInf qs, Nat.lt_succ_self _⟩))
              hSF1_start (fun t ht1 ht2 => (hgetW01 t ⟨ht1, ht2⟩).2.2.2.2.2.2.2.1)
              (by rw [hSF1_end]; exact hDoneEnd.2.2.2.1) with ⟨t, ht1, ht2, haccT⟩
            exact ⟨t + 1, by omega, by omega, haccT⟩
        · intro s hs i t ht1 ht2
          dsimp only [W0, W1]; rw [dite_eq_left ⟨ht1, ht2⟩, dite_eq_left ⟨ht1, ht2⟩]
          exact (hgetW01 t ⟨ht1, ht2⟩).2.2.2.2.1 s hs i
        · intro i hi t ht1 ht2
          dsimp only [W0, W1]; rw [dite_eq_left ⟨ht1, ht2⟩, dite_eq_left ⟨ht1, ht2⟩]
          exact (hgetW01 t ⟨ht1, ht2⟩).2.2.2.2.2.1 i hi
        · rcases hflag DF (fun t =>
              if ht : T a ≤ t ∧ t < T (a + 1) then
                getW0 t ht ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k ≠
                getW1 t ht ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k
              else False)
            hDF_start (fun t ht1 ht2 => by
              rw [dite_eq_left ⟨ht1, ht2⟩]; exact (hgetW01 t ⟨ht1, ht2⟩).2.2.2.2.2.2.2.2)
            (by rw [hDF_end]; exact hDoneEnd.2.2.2.2) with ⟨t, ht1, ht2, hneq⟩
          rw [dite_eq_left ⟨ht1, ht2⟩] at hneq
          refine ⟨t, ht1, ht2, ?_⟩
          dsimp only [W0, W1]; rw [dite_eq_left ⟨ht1, ht2⟩, dite_eq_left ⟨ht1, ht2⟩]
          exact hneq
  have hρTa_all : ∀ a, ρ (T a) = .bdry pStar ⟨a % activeLen qs, Nat.mod_lt a (activeLen_pos qs)⟩ := by
    intro a
    induction a with
    | zero =>
      have h0 : (⟨0 % activeLen qs, Nat.mod_lt 0 (activeLen_pos qs)⟩ : Fin (activeLen qs)) =
          ⟨0, activeLen_pos qs⟩ := Fin.ext (Nat.zero_mod _)
      rw [h0]; exact hρT0
    | succ a iha =>
      have hnext_eq := (htrace_block a _ iha).1
      have hmod : nextSlot qs ⟨a % activeLen qs, Nat.mod_lt a (activeLen_pos qs)⟩ =
          ⟨(a + 1) % activeLen qs, Nat.mod_lt (a + 1) (activeLen_pos qs)⟩ := by
        apply Fin.ext
        dsimp only [nextSlot]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod] at hnext_eq
      exact hnext_eq
  refine ⟨pStar, T, hT_mono, hpref, ?_⟩
  cases hK : activeCoords qs with
  | nil =>
    intro a
    have h := (htrace_block a _ (hρTa_all a)).2
    rw [slotCoord_eq_none_of_nil hK] at h; exact h
  | cons k0 ks =>
    intro a
    have h := (htrace_block a _ (hρTa_all a)).2
    rw [slotCoord_eq_some_of_cons hK] at h
    have hlen : activeLen qs = (k0 :: ks).length := activeLen_eq_of_cons hK
    have hfin : (⟨a % activeLen qs, by have hlt := Nat.mod_lt a (activeLen_pos qs); omega⟩ : Fin (k0 :: ks).length) =
        ⟨a % (k0 :: ks).length, Nat.mod_lt a (Nat.zero_lt_succ ks.length)⟩ := Fin.ext (by simp [hlen])
    dsimp only at h
    rw [hfin] at h
    exact h

/-- Completeness of `chainNBA`: any `WeakCyclicWitness M u` gives an accepting run of `chainNBA qs M` on `u`. -/
theorem weakCyclic_to_chainNBA {A : Type u} {Γ : Type v} {Q : Type w}
    {qs : List QKind} {M : NBA A Γ Q qs.length} {u : Nat → A}
    (h : WeakCyclicWitness M u) :
    (chainNBA qs M).Accepts u (fun i => absurd i.isLt (Nat.not_lt_zero _)) := by
  classical
  rcases h with ⟨pStar, T, hT, ⟨q0, w0, hinit0, ⟨ρ0, hρ0_0, hρ0_T0, hρ0_tr, _⟩⟩, hcyc⟩
  let slotOf (a : Nat) : Fin (activeLen qs) := ⟨a % activeLen qs, Nat.mod_lt a (activeLen_pos qs)⟩
  have hnextSlot : ∀ a, nextSlot qs (slotOf a) = slotOf (a + 1) := fun a => by
    apply Fin.ext; dsimp only [nextSlot, slotOf]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hblk_traj : ∀ a,
      ∃ (C0 C1 : Nat → Fin (numInf qs + 1) → Q) (SF0 SF1 DF : Nat → Bool),
        C0 (T a) = pStar ∧ C1 (T a) = blockInitCur1 qs pStar (slotOf a) ∧
        SF0 (T a) = false ∧ SF1 (T a) = false ∧ DF (T a) = false ∧
        (∀ t, T a ≤ t → t < T (a + 1) →
          BlockStep M (u t) (slotOf a) (C0 t) (C1 t) (SF0 t) (SF1 t) (DF t)
            (C0 (t + 1)) (C1 (t + 1)) (SF0 (t + 1)) (SF1 (t + 1)) (DF (t + 1))) ∧
        BlockDone qs pStar (slotOf a) (C0 (T (a + 1))) (C1 (T (a + 1)))
          (SF0 (T (a + 1))) (SF1 (T (a + 1))) (DF (T (a + 1))) := by
    intro a
    cases hK : activeCoords qs with
    | nil =>
      rw [hK] at hcyc
      have hslot : slotCoord qs (slotOf a) = none := slotCoord_eq_none_of_nil hK (slotOf a)
      rcases hcyc a with ⟨W, hAgree, hSegs⟩
      let R : Fin (numInf qs + 1) → Nat → Q := fun s => Classical.choose (hSegs s)
      have hR : ∀ s, R s (T a) = pStar s ∧ R s (T (a + 1)) = pStar s ∧
          (∀ t, T a ≤ t → t < T (a + 1) → M.step (R s t) (u t) (fun i => W s i t) (R s (t + 1))) ∧
          ((s.val == numInf qs) = true → ∃ t, T a < t ∧ t ≤ T (a + 1) ∧ M.acc (R s t)) :=
        fun s => Classical.choose_spec (hSegs s)
      let C0 : Nat → Fin (numInf qs + 1) → Q := fun t s => R s t
      let C1 : Nat → Fin (numInf qs + 1) → Q := fun _ => pStar
      let SF0 : Nat → Bool := fun t => decide (∃ τ, T a < τ ∧ τ ≤ t ∧ M.acc (R ⟨numInf qs, Nat.lt_succ_self _⟩ τ))
      let SF1 : Nat → Bool := fun _ => false
      let DF : Nat → Bool := fun t => decide (T a < t)
      refine ⟨C0, C1, SF0, SF1, DF, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
      · funext s; exact (hR s).1
      · dsimp only [C1, blockInitCur1]; rw [hslot]
      · dsimp only [SF0]; rw [decide_eq_false_iff_not]; rintro ⟨τ, h1, h2, _⟩; omega
      · dsimp only [DF]; rw [decide_eq_false_iff_not]; omega
      · intro t ht1 ht2
        dsimp only [BlockStep]; rw [hslot]
        refine ⟨fun s i => W s i t, fun i s1 s2 hs1 hs2 => hAgree i s1 s2 hs1 hs2 t ht1 ht2,
          fun s => (hR s).2.2.1 t ht1 ht2, ?_, rfl, rfl, ?_⟩
        · dsimp only [SF0]; rw [decide_eq_true_eq, decide_eq_true_eq]
          constructor
          · rintro ⟨τ, h1, h2, hacc⟩
            rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
            · left; exact ⟨τ, h1, Nat.le_of_lt_succ hlt, hacc⟩
            · right; exact hacc
          · rintro (⟨τ, h1, h2, hacc⟩ | hacc)
            · exact ⟨τ, h1, Nat.le_succ_of_le h2, hacc⟩
            · exact ⟨t + 1, by omega, Nat.le_refl _, hacc⟩
        · dsimp only [DF]; rw [decide_eq_true_eq]; omega
      · dsimp only [BlockDone]; rw [hslot]
        refine ⟨funext fun s => (hR s).2.1, ?_⟩
        dsimp only [SF0]; rw [decide_eq_true_eq]
        exact (hR ⟨numInf qs, Nat.lt_succ_self _⟩).2.2.2 (by simp)
    | cons k0 ks =>
      rw [hK] at hcyc
      have hlen : activeLen qs = (k0 :: ks).length := activeLen_eq_of_cons hK
      let k : Fin qs.length := (k0 :: ks).get ⟨(slotOf a).val, by
        have hlt := (slotOf a).isLt; omega⟩
      have hslot : slotCoord qs (slotOf a) = some k := slotCoord_eq_some_of_cons hK (slotOf a)
      have hk_eq : (k0 :: ks).get ⟨a % (k0 :: ks).length, Nat.mod_lt a (Nat.zero_lt_succ ks.length)⟩ = k := by
        dsimp only [k, slotOf]; congr 1; exact Fin.ext (by simp [hlen])
      have hblkA := hcyc a
      rw [hk_eq] at hblkA
      dsimp only [IsTypeKBlock] at hblkA
      by_cases hinf : qs[k] = .inf
      · rw [dite_eq_left hinf] at hblkA
        rcases hblkA with ⟨W, d, ⟨hAgree, hSegs⟩, hsegD, hagrD, ⟨td, htd1, htd2, hneqD⟩⟩
        let R : Fin (numInf qs + 1) → Nat → Q := fun s => Classical.choose (hSegs s)
        have hR : ∀ s, R s (T a) = pStar s ∧ R s (T (a + 1)) = pStar s ∧
            (∀ t, T a ≤ t → t < T (a + 1) → M.step (R s t) (u t) (fun i => W s i t) (R s (t + 1))) ∧
            ((s.val == numInf qs) = true → ∃ t, T a < t ∧ t ≤ T (a + 1) ∧ M.acc (R s t)) :=
          fun s => Classical.choose_spec (hSegs s)
        let RD : Nat → Q := Classical.choose hsegD
        have hRD := Classical.choose_spec hsegD
        let C0 : Nat → Fin (numInf qs + 1) → Q := fun t s => R s t
        let C1 : Nat → Fin (numInf qs + 1) → Q := fun t _ => RD t
        let SF0 : Nat → Bool := fun t => decide (∃ τ, T a < τ ∧ τ ≤ t ∧ M.acc (R ⟨numInf qs, Nat.lt_succ_self _⟩ τ))
        let SF1 : Nat → Bool := fun t => decide (T a < t)
        let DF : Nat → Bool := fun t => decide (∃ τ, T a ≤ τ ∧ τ < t ∧
          d k τ ≠ W ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k τ)
        refine ⟨C0, C1, SF0, SF1, DF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · funext s; exact (hR s).1
        · dsimp only [C1, blockInitCur1]; rw [hslot]; dsimp only; rw [ite_eq_left hinf]
          funext _; exact hRD.1
        · dsimp only [SF0]; rw [decide_eq_false_iff_not]; rintro ⟨τ, h1, h2, _⟩; omega
        · dsimp only [SF1]; rw [decide_eq_false_iff_not]; omega
        · dsimp only [DF]; rw [decide_eq_false_iff_not]; rintro ⟨τ, h1, h2, _⟩; omega
        · intro t ht1 ht2
          dsimp only [BlockStep]; rw [hslot]; dsimp only; rw [ite_eq_left hinf]
          refine ⟨fun s i => W s i t, fun i => d i t,
            fun i s1 s2 hs1 hs2 => hAgree i s1 s2 hs1 hs2 t ht1 ht2,
            fun s => (hR s).2.2.1 t ht1 ht2,
            hRD.2.2.1 t ht1 ht2,
            fun i hi => hagrD i hi t ht1 ht2, ?_, ?_, ?_⟩
          · dsimp only [SF0]; rw [decide_eq_true_eq, decide_eq_true_eq]
            constructor
            · rintro ⟨τ, h1, h2, hacc⟩
              rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
              · left; exact ⟨τ, h1, Nat.le_of_lt_succ hlt, hacc⟩
              · right; exact hacc
            · rintro (⟨τ, h1, h2, hacc⟩ | hacc)
              · exact ⟨τ, h1, Nat.le_succ_of_le h2, hacc⟩
              · exact ⟨t + 1, by omega, Nat.le_refl _, hacc⟩
          · dsimp only [DF]; rw [decide_eq_true_eq, decide_eq_true_eq]
            constructor
            · rintro ⟨τ, h1, h2, hneq⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with hlt | rfl
              · left; exact ⟨τ, h1, hlt, hneq⟩
              · right; exact hneq
            · rintro (⟨τ, h1, h2, hneq⟩ | hneq)
              · exact ⟨τ, h1, Nat.lt_succ_of_lt h2, hneq⟩
              · exact ⟨t, ht1, Nat.lt_succ_self t, hneq⟩
          · dsimp only [SF1]; rw [decide_eq_true_eq]; omega
        · dsimp only [BlockDone]; rw [hslot]; dsimp only; rw [dite_eq_left hinf]
          refine ⟨funext fun s => (hR s).2.1, hRD.2.1, ?_, ?_⟩
          · dsimp only [SF0]; rw [decide_eq_true_eq]
            exact (hR ⟨numInf qs, Nat.lt_succ_self _⟩).2.2.2 (by simp)
          · dsimp only [DF]; rw [decide_eq_true_eq]
            exact ⟨td, htd1, htd2, hneqD⟩
      · have hunc : qs[k] = .unc := by
          have hmem : k ∈ activeCoords qs := by rw [hK]; exact List.get_mem (k0 :: ks) _
          have hne := mem_activeCoords.mp hmem
          cases hqk : qs[k] with
          | ex => exact absurd hqk hne
          | inf => exact absurd hqk hinf
          | unc => rfl
        rw [dite_eq_right hinf, dite_eq_left hunc] at hblkA
        rcases hblkA with ⟨W0, W1, ⟨hAgr0, hSeg0⟩, ⟨hAgr1, hSeg1⟩, hlow, hleft, ⟨td, htd1, htd2, hneq⟩⟩
        let R0 : Fin (numInf qs + 1) → Nat → Q := fun s => Classical.choose (hSeg0 s)
        have hR0 : ∀ s, R0 s (T a) = pStar s ∧ R0 s (T (a + 1)) = pStar s ∧
            (∀ t, T a ≤ t → t < T (a + 1) → M.step (R0 s t) (u t) (fun i => W0 s i t) (R0 s (t + 1))) ∧
            ((s.val == numInf qs) = true → ∃ t, T a < t ∧ t ≤ T (a + 1) ∧ M.acc (R0 s t)) :=
          fun s => Classical.choose_spec (hSeg0 s)
        let R1 : Fin (numInf qs + 1) → Nat → Q := fun s => Classical.choose (hSeg1 s)
        have hR1 : ∀ s, R1 s (T a) = pStar s ∧ R1 s (T (a + 1)) = pStar s ∧
            (∀ t, T a ≤ t → t < T (a + 1) → M.step (R1 s t) (u t) (fun i => W1 s i t) (R1 s (t + 1))) ∧
            ((s.val == numInf qs) = true → ∃ t, T a < t ∧ t ≤ T (a + 1) ∧ M.acc (R1 s t)) :=
          fun s => Classical.choose_spec (hSeg1 s)
        let C0 : Nat → Fin (numInf qs + 1) → Q := fun t s => R0 s t
        let C1 : Nat → Fin (numInf qs + 1) → Q := fun t s => R1 s t
        let SF0 : Nat → Bool := fun t => decide (∃ τ, T a < τ ∧ τ ≤ t ∧ M.acc (R0 ⟨numInf qs, Nat.lt_succ_self _⟩ τ))
        let SF1 : Nat → Bool := fun t => decide (∃ τ, T a < τ ∧ τ ≤ t ∧ M.acc (R1 ⟨numInf qs, Nat.lt_succ_self _⟩ τ))
        let DF : Nat → Bool := fun t => decide (∃ τ, T a ≤ τ ∧ τ < t ∧
          W0 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k τ ≠
          W1 ⟨qLevel qs k.val, Nat.lt_succ_of_le (qLevel_le_numInf qs k.val)⟩ k τ)
        refine ⟨C0, C1, SF0, SF1, DF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · funext s; exact (hR0 s).1
        · dsimp only [C1, blockInitCur1]; rw [hslot]; dsimp only; rw [ite_eq_right hinf]
          funext s; exact (hR1 s).1
        · dsimp only [SF0]; rw [decide_eq_false_iff_not]; rintro ⟨τ, h1, h2, _⟩; omega
        · dsimp only [SF1]; rw [decide_eq_false_iff_not]; rintro ⟨τ, h1, h2, _⟩; omega
        · dsimp only [DF]; rw [decide_eq_false_iff_not]; rintro ⟨τ, h1, h2, _⟩; omega
        · intro t ht1 ht2
          dsimp only [BlockStep]; rw [hslot]; dsimp only; rw [ite_eq_right hinf]
          refine ⟨fun s i => W0 s i t, fun s i => W1 s i t,
            fun i s1 s2 hs1 hs2 => hAgr0 i s1 s2 hs1 hs2 t ht1 ht2,
            fun i s1 s2 hs1 hs2 => hAgr1 i s1 s2 hs1 hs2 t ht1 ht2,
            fun s => (hR0 s).2.2.1 t ht1 ht2,
            fun s => (hR1 s).2.2.1 t ht1 ht2,
            fun s hs i => hlow s hs i t ht1 ht2,
            fun i hi => hleft i hi t ht1 ht2, ?_, ?_, ?_⟩
          · dsimp only [SF0]; rw [decide_eq_true_eq, decide_eq_true_eq]
            constructor
            · rintro ⟨τ, h1, h2, hacc⟩
              rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
              · left; exact ⟨τ, h1, Nat.le_of_lt_succ hlt, hacc⟩
              · right; exact hacc
            · rintro (⟨τ, h1, h2, hacc⟩ | hacc)
              · exact ⟨τ, h1, Nat.le_succ_of_le h2, hacc⟩
              · exact ⟨t + 1, by omega, Nat.le_refl _, hacc⟩
          · dsimp only [SF1]; rw [decide_eq_true_eq, decide_eq_true_eq]
            constructor
            · rintro ⟨τ, h1, h2, hacc⟩
              rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
              · left; exact ⟨τ, h1, Nat.le_of_lt_succ hlt, hacc⟩
              · right; exact hacc
            · rintro (⟨τ, h1, h2, hacc⟩ | hacc)
              · exact ⟨τ, h1, Nat.le_succ_of_le h2, hacc⟩
              · exact ⟨t + 1, by omega, Nat.le_refl _, hacc⟩
          · dsimp only [DF]; rw [decide_eq_true_eq, decide_eq_true_eq]
            constructor
            · rintro ⟨τ, h1, h2, hne⟩
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with hlt | rfl
              · left; exact ⟨τ, h1, hlt, hne⟩
              · right; exact hne
            · rintro (⟨τ, h1, h2, hne⟩ | hne)
              · exact ⟨τ, h1, Nat.lt_succ_of_lt h2, hne⟩
              · exact ⟨t, ht1, Nat.lt_succ_self t, hne⟩
        · dsimp only [BlockDone]; rw [hslot]; dsimp only; rw [dite_eq_right hinf]
          refine ⟨funext fun s => (hR0 s).2.1, funext fun s => (hR1 s).2.1, ?_, ?_, ?_⟩
          · dsimp only [SF0]; rw [decide_eq_true_eq]
            exact (hR0 ⟨numInf qs, Nat.lt_succ_self _⟩).2.2.2 (by simp)
          · dsimp only [SF1]; rw [decide_eq_true_eq]
            exact (hR1 ⟨numInf qs, Nat.lt_succ_self _⟩).2.2.2 (by simp)
          · dsimp only [DF]; rw [decide_eq_true_eq]
            exact ⟨td, htd1, htd2, hneq⟩
  let getTr (a : Nat) :=
    let h1 := hblk_traj a
    let C0 := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let C1 := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let SF0 := Classical.choose h3
    let h4 := Classical.choose_spec h3
    let SF1 := Classical.choose h4
    let h5 := Classical.choose_spec h4
    let DF := Classical.choose h5
    (C0, C1, SF0, SF1, DF)
  have hTr : ∀ a,
      (getTr a).1 (T a) = pStar ∧ (getTr a).2.1 (T a) = blockInitCur1 qs pStar (slotOf a) ∧
      (getTr a).2.2.1 (T a) = false ∧ (getTr a).2.2.2.1 (T a) = false ∧ (getTr a).2.2.2.2 (T a) = false ∧
      (∀ t, T a ≤ t → t < T (a + 1) →
        BlockStep M (u t) (slotOf a) ((getTr a).1 t) ((getTr a).2.1 t) ((getTr a).2.2.1 t) ((getTr a).2.2.2.1 t) ((getTr a).2.2.2.2 t)
          ((getTr a).1 (t + 1)) ((getTr a).2.1 (t + 1)) ((getTr a).2.2.1 (t + 1)) ((getTr a).2.2.2.1 (t + 1)) ((getTr a).2.2.2.2 (t + 1))) ∧
      BlockDone qs pStar (slotOf a) ((getTr a).1 (T (a + 1))) ((getTr a).2.1 (T (a + 1)))
        ((getTr a).2.2.1 (T (a + 1))) ((getTr a).2.2.2.1 (T (a + 1))) ((getTr a).2.2.2.2 (T (a + 1))) :=
    fun a => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hblk_traj a)))))
  let blkOf (t : Nat) (ht : T 0 ≤ t) : Nat := Classical.choose (exists_block_of_ge hT ht)
  let ρ : Nat → ChainState qs Q := fun t =>
    if ht : T 0 ≤ t then
      let a := blkOf t ht
      if t = T a then .bdry pStar (slotOf a)
      else
        let tr := getTr a
        .mid pStar (slotOf a) (tr.1 t) (tr.2.1 t) (tr.2.2.1 t) (tr.2.2.2.1 t) (tr.2.2.2.2 t)
    else .pref (ρ0 t)
  refine ⟨ρ, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [ρ]
    by_cases h0 : T 0 ≤ 0
    · rw [dite_eq_left h0]
      have hT0 : T 0 = 0 := by omega
      have hblk0 : blkOf 0 h0 = 0 := block_unique hT (Classical.choose_spec (exists_block_of_ge hT h0))
        ⟨h0, Nat.lt_of_le_of_lt (Nat.zero_le (T 0)) (hT 0 1 (Nat.lt_succ_self 0))⟩
      rw [hblk0, ite_eq_left hT0.symm]
      dsimp only [chainNBA, slotOf]
      refine ⟨Nat.zero_mod _, ?_⟩
      rw [← hρ0_T0, hT0, hρ0_0]; exact hinit0
    · rw [dite_eq_right h0]; dsimp only [chainNBA]; rw [hρ0_0]; exact hinit0
  · intro t
    dsimp only [ρ]
    by_cases ht : T 0 ≤ t
    · rw [dite_eq_left ht]
      have ht1 : T 0 ≤ t + 1 := Nat.le_succ_of_le ht
      rw [dite_eq_left ht1]
      let a := blkOf t ht
      have ha : T a ≤ t ∧ t < T (a + 1) := Classical.choose_spec (exists_block_of_ge hT ht)
      let tr := getTr a
      have htrA := hTr a
      have hBS := htrA.2.2.2.2.2.1 t ha.1 ha.2
      by_cases htEq : t = T a
      · rw [ite_eq_left htEq]
        have hBS' : BlockStep M (u t) (slotOf a) pStar (blockInitCur1 qs pStar (slotOf a)) false false false
            (tr.1 (t + 1)) (tr.2.1 (t + 1)) (tr.2.2.1 (t + 1)) (tr.2.2.2.1 (t + 1)) (tr.2.2.2.2 (t + 1)) := by
          have h0 : BlockStep M (u (T a)) (slotOf a) pStar (blockInitCur1 qs pStar (slotOf a)) false false false
              (tr.1 (T a + 1)) (tr.2.1 (T a + 1)) (tr.2.2.1 (T a + 1)) (tr.2.2.2.1 (T a + 1)) (tr.2.2.2.2 (T a + 1)) := by
            have h := htrA.2.2.2.2.2.1 (T a) (Nat.le_refl _) (hT a (a + 1) (Nat.lt_succ_self a))
            rw [htrA.1, htrA.2.1, htrA.2.2.1, htrA.2.2.2.1, htrA.2.2.2.2.1] at h
            exact h
          rw [htEq]; exact h0
        dsimp only [chainNBA]
        refine ⟨tr.1 (t + 1), tr.2.1 (t + 1), tr.2.2.1 (t + 1), tr.2.2.2.1 (t + 1), tr.2.2.2.2 (t + 1), hBS', ?_⟩
        by_cases hlt1 : t + 1 < T (a + 1)
        · have hblk1 : blkOf (t + 1) ht1 = a :=
            block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1)) ⟨by omega, hlt1⟩
          rw [hblk1, ite_eq_right (by omega)]
          left; rfl
        · have heq1 : t + 1 = T (a + 1) := by omega
          have hblk1 : blkOf (t + 1) ht1 = a + 1 :=
            block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1))
              ⟨by omega, by rw [heq1]; exact hT (a + 1) (a + 2) (Nat.lt_succ_self _)⟩
          rw [hblk1, ite_eq_left heq1]
          right
          refine ⟨by rw [heq1]; exact htrA.2.2.2.2.2.2, by rw [hnextSlot a]⟩
      · rw [ite_eq_right htEq]
        dsimp only [chainNBA]
        refine ⟨tr.1 (t + 1), tr.2.1 (t + 1), tr.2.2.1 (t + 1), tr.2.2.2.1 (t + 1), tr.2.2.2.2 (t + 1), hBS, ?_⟩
        by_cases hlt1 : t + 1 < T (a + 1)
        · have hblk1 : blkOf (t + 1) ht1 = a :=
            block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1)) ⟨by omega, hlt1⟩
          rw [hblk1, ite_eq_right (by omega)]
          left; rfl
        · have heq1 : t + 1 = T (a + 1) := by omega
          have hblk1 : blkOf (t + 1) ht1 = a + 1 :=
            block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1))
              ⟨by omega, by rw [heq1]; exact hT (a + 1) (a + 2) (Nat.lt_succ_self _)⟩
          rw [hblk1, ite_eq_left heq1]
          right
          refine ⟨by rw [heq1]; exact htrA.2.2.2.2.2.2, by rw [hnextSlot a]⟩
    · rw [dite_eq_right ht]
      dsimp only [chainNBA]
      refine ⟨fun i => w0 i t, ρ0 (t + 1), hρ0_tr t (Nat.zero_le t) (by omega), ?_⟩
      by_cases ht1 : T 0 ≤ t + 1
      · rw [dite_eq_left ht1]
        have heq1 : t + 1 = T 0 := by omega
        have hblk1 : blkOf (t + 1) ht1 = 0 :=
          block_unique hT (Classical.choose_spec (exists_block_of_ge hT ht1))
            ⟨by omega, by rw [heq1]; exact hT 0 1 (Nat.lt_succ_self 0)⟩
        rw [hblk1, ite_eq_left heq1]
        right
        have hslot0 : slotOf 0 = ⟨0, activeLen_pos qs⟩ := Fin.ext (Nat.zero_mod _)
        refine ⟨pStar, by rw [heq1, hρ0_T0], by rw [hslot0]⟩
      · rw [dite_eq_right ht1]; left; rfl
  · intro N
    refine ⟨T N, hT.ge_id N, ?_⟩
    have hge0 : T 0 ≤ T N := by
      cases N with
      | zero => exact Nat.le_refl _
      | succ n => exact Nat.le_of_lt (hT 0 (n + 1) (Nat.zero_lt_succ n))
    dsimp only [ρ]
    rw [dite_eq_left hge0]
    have hblkN : blkOf (T N) hge0 = N :=
      block_unique hT (Classical.choose_spec (exists_block_of_ge hT hge0))
        ⟨Nat.le_refl _, hT N (N + 1) (Nat.lt_succ_self N)⟩
    rw [hblkN, ite_eq_left rfl]
    trivial

/-- **Corollary III.6 (Exact Equivalence of `chainNBA`)**:
    For ANY finite `Γ, Q`, ANY mixed quantifier block `qs` over `{∃, ∃∞, ∃^{>ℵ_0}}`,
    ANY multi-tape NBA `M`, and ANY parameter `u : Nat → A`:
    `chainNBA qs M` accepts `u` if and only if `EvalPrefix qs (fun ys => M.Accepts u ys)`. -/
theorem chainNBA_accepts_iff {A : Type u} {Γ : Type u} {Q : Type w}
    [FinType Γ] [FinType Q]
    (qs : List QKind) (M : NBA A Γ Q qs.length) (u : Nat → A) :
    (chainNBA qs M).Accepts u (fun i => absurd i.isLt (Nat.not_lt_zero _)) ↔
    EvalPrefix qs (fun ys => M.Accepts u ys) :=
  ⟨fun h => weakCyclic_to_eval (chainNBA_to_weakCyclic h),
   fun h => weakCyclic_to_chainNBA ((chain_collapse_iff qs M u).2.mp h)⟩

private theorem length_flatMap_const_oc {α : Type u} {β : Type v} (xs : List α) (f : α → List β)
    (c : Nat) (hf : ∀ x, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.flatMap_cons, List.length_append, hf x, ih, Nat.succ_mul, Nat.add_comm]

private theorem finList_length (n : Nat) : (finList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finList, ih]

private theorem finDepList_const_length {α : Type u} (as : List α) (k : Nat) :
    (finDepList (F := fun _ : Fin k => α) (fun _ => as)).length = as.length ^ k := by
  induction k with
  | zero => simp [finDepList]
  | succ k ih =>
    dsimp only [finDepList]
    rw [length_flatMap_const_oc as _ (as.length ^ k) (fun _ => by simp [ih])]
    rw [Nat.pow_succ, Nat.mul_comm]

private theorem activeLen_le_max (qs : List QKind) : activeLen qs ≤ max 1 qs.length := by
  dsimp only [activeLen, activeCoords]
  have h1 : ((List.finRange qs.length).filter (fun k => qs[k] != .ex)).length ≤ (List.finRange qs.length).length :=
    List.length_filter_le _ _
  rw [List.length_finRange] at h1
  omega

private theorem finType_prod_length {α : Type u} {β : Type v} [FinType α] [FinType β] :
    (FinType.elems (α := α × β)).length =
      (FinType.elems (α := α)).length * (FinType.elems (α := β)).length := by
  change ((FinType.elems (α := α)).flatMap fun a =>
    (FinType.elems (α := β)).map fun b => (a, b)).length = _
  exact length_flatMap_const_oc _ _ _ (fun _ => by simp)

private theorem finType_finFun_length {α : Type u} [FinType α] (k : Nat) :
    (FinType.elems (α := Fin k → α)).length = (FinType.elems (α := α)).length ^ k := by
  change (finDepList (F := fun _ : Fin k => α) (fun _ => FinType.elems (α := α))).length = _
  exact finDepList_const_length (FinType.elems (α := α)) k

private theorem finType_fin_length (n : Nat) :
    (FinType.elems (α := Fin n)).length = n := by
  change (finList n).length = n
  exact finList_length n

/-- **Corollary 22 (Exact State-Count Upper Bound of `chainNBA`)**:
    The explicit `FinType` state enumeration of `ChainState qs Q` has cardinality at most
    `|Q| + 9 · max(1, ℓ) · |Q|^{3 |J_∞| + 3}`! -/
theorem chainState_card_le {qs : List QKind} {Q : Type w} [FinType Q] :
    (FinType.elems (α := ChainState qs Q)).length ≤
      (FinType.elems (α := Q)).length +
        9 * max 1 qs.length * (FinType.elems (α := Q)).length ^ (3 * numInf qs + 3) := by
  have hBool : (FinType.elems (α := Bool)).length = 2 := rfl
  have hLen : (FinType.elems (α := ChainState qs Q)).length =
      (FinType.elems (α := Q)).length +
      (FinType.elems (α := Q)).length ^ (numInf qs + 1) * activeLen qs +
      (FinType.elems (α := Q)).length ^ (numInf qs + 1) *
        (activeLen qs *
          ((FinType.elems (α := Q)).length ^ (numInf qs + 1) *
            ((FinType.elems (α := Q)).length ^ (numInf qs + 1) * (2 * (2 * 2))))) := by
    change ((FinType.elems (α := Q)).map ChainState.pref ++
      (FinType.elems (α := (Fin (numInf qs + 1) → Q) × Fin (activeLen qs))).map _ ++
      (FinType.elems (α := (Fin (numInf qs + 1) → Q) × Fin (activeLen qs) ×
        (Fin (numInf qs + 1) → Q) × (Fin (numInf qs + 1) → Q) × Bool × Bool × Bool)).map _).length = _
    simp only [List.length_append, List.length_map, finType_prod_length,
      finType_fin_length, hBool, finType_finFun_length]
  rw [hLen]
  have hd : activeLen qs ≤ max 1 qs.length := activeLen_le_max qs
  generalize (FinType.elems (α := Q)).length = q
  generalize numInf qs = r
  generalize activeLen qs = d at hd ⊢
  have hpow3 : q ^ (r + 1) * (q ^ (r + 1) * q ^ (r + 1)) = q ^ (3 * r + 3) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have hmid : q ^ (r + 1) * (d * (q ^ (r + 1) * (q ^ (r + 1) * (2 * (2 * 2))))) =
      8 * d * q ^ (3 * r + 3) := by
    calc q ^ (r + 1) * (d * (q ^ (r + 1) * (q ^ (r + 1) * (2 * (2 * 2)))))
        = (2 * (2 * 2)) * d * (q ^ (r + 1) * (q ^ (r + 1) * q ^ (r + 1))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 8 * d * q ^ (3 * r + 3) := by rw [hpow3]
  have hbdry : q ^ (r + 1) * d ≤ d * q ^ (3 * r + 3) := by
    rw [Nat.mul_comm]
    apply Nat.mul_le_mul_left
    cases q with
    | zero =>
      rw [Nat.zero_pow (by omega), Nat.zero_pow (by omega)]
      exact Nat.le_refl 0
    | succ q' =>
      exact Nat.pow_le_pow_right (Nat.succ_pos q') (by omega)
  rw [hmid, Nat.add_assoc]
  apply Nat.add_le_add_left
  calc q ^ (r + 1) * d + 8 * d * q ^ (3 * r + 3)
      ≤ d * q ^ (3 * r + 3) + 8 * d * q ^ (3 * r + 3) := Nat.add_le_add_right hbdry _
    _ = 9 * d * q ^ (3 * r + 3) := by
        calc d * q ^ (3 * r + 3) + 8 * d * q ^ (3 * r + 3)
            = (1 + 8) * (d * q ^ (3 * r + 3)) := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          _ = 9 * d * q ^ (3 * r + 3) := by rw [Nat.mul_assoc]
    _ ≤ 9 * max 1 qs.length * q ^ (3 * r + 3) := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_left 9 hd

end AutoQuant
