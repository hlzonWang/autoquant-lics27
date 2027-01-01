import AutoQuant.FullFormula
import AutoQuant.OmegaRamseyUndec

/-!
# Part V: Non-Injective Normalization, Dual-Carry Arithmetic, Padding Transfers, and Minsky Gadget

Mechanized zero-Mathlib, zero-`sorry` Lean 4 proofs of the remaining structural theorems in the paper:

1. **Non-Injective Word Normalization (`cor:noninj`)**:
   - Exact `5`-state synchronous `<_llex` DFA (`LLexState`, `llexDFA`, `llexDFA_accepts_conv`).
   - Well-foundedness and unique minimum of `<_llex` (`llex_exists_unique_min`).
   - Exact `5(|Q_U| + 1)|Q_≈|`-state `nonMinNFA` (`LLexState × Option QU × Qeq`) recognizing
     `{v ∈ U | ∃ u ∈ U, u ≈ v ∧ u <_llex v}` (`nonMinNFA_accepts_conv`).
   - Structure isomorphism transfer for ALL full `FO[∃, ∃∞, ∃^ram, ∃^{>ℵ_0}, MOD]` formulas
     (`structIso_eval_iff`) and canonical `L_rep ≃ U / ≈` isomorphism (`noninj_word_lrep_eval_iff`).
   - Pure-`FO` congruence quotient theorem (`noninj_fo_quotient_iff`) explaining why pure `FO`
     needs no `L_rep` normalization while counting/infinity/Ramsey quantifiers do.
2. **Dual-Carry Stockmeyer Binary Arithmetic (`lem:stockmeyer`) & BGLZ Counter Coverage (`thm:tree-ramsey`)**:
   - Exact LSB-first value `finBitVal : (Fin N → Bool) → Nat`, injectivity (`finBitVal_inj`),
     exact dual-carry non-overflow successor (`stockmeyer_succ_iff`), exact modular wrap-around
     successor (`stockmeyer_modSucc_iff`), and right-turn modular coverage (`bglz_counter_coverage`).
3. **Full-Formula Padding Transfers (`S^∞` and `S^{𝔠}`)**:
   - `padStruct S C` (`U × C` ignoring the padding coordinate).
   - `pad_eqFree_inf_iff` (`S^∞`: replacing `∃` by `∃∞` on equality-free `FO` formulas).
   - `pad_eqFree_unc_iff` (`S^{𝔠}`: replacing `∃` by `∃^{>ℵ_0}` on equality-free `FO` formulas).
   - `pad_irreflRamsey_iff` (unified full-formula transfer replacing `∃` by dummy `∃^ram` while
     preserving EVERY strictly irreflexive `∃^ram` subformula — covering both `thm:tree-ramsey`
     on `S^∞` and `thm:omega-ramsey` on `S^{𝔠}`!).
4. **BPT16 Depth-4 Minsky `Same` / `Inc` Arithmetic (`thm:omega-ramsey`)**:
   - `AlmostConst`, `interleave`, `same_iff_almostConst_interleave`, `inc_iff_cofinGe2_almostConst`,
     and end-to-end Minsky counter-step soundness (`minsky_step_sound`).
-/

namespace AutoQuant

open Classical

noncomputable section

/-! ## 1. Non-Injective Word Normalization (`cor:noninj`) & Pure-`FO` Congruence Quotient -/

/-- A strict linear order on an alphabet `Γ`. -/
structure StrictLinOrder (Γ : Type v) where
  lt : Γ → Γ → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a

/-- Standard lexicographic order on equal-length words over `Γ`. -/
def LexLt {Γ : Type v} (ord : StrictLinOrder Γ) : List Γ → List Γ → Prop
  | [], [] => False
  | a :: u, b :: v => ord.lt a b ∨ (a = b ∧ LexLt ord u v)
  | _, _ => False

/-- Length-lexicographic strict order `u <_llex v` on `List Γ`. -/
def LLexLt {Γ : Type v} (ord : StrictLinOrder Γ) (u v : List Γ) : Prop :=
  u.length < v.length ∨ (u.length = v.length ∧ LexLt ord u v)

theorem lexLt_irrefl {Γ : Type v} (ord : StrictLinOrder Γ) : ∀ u, ¬ LexLt ord u u
  | [], h => h
  | a :: _, Or.inl h => ord.irrefl a h
  | _ :: u, Or.inr ⟨_, h⟩ => lexLt_irrefl ord u h

theorem lexLt_trans {Γ : Type v} (ord : StrictLinOrder Γ) :
    ∀ u v w, LexLt ord u v → LexLt ord v w → LexLt ord u w
  | [], [], [], h, _ => nomatch h
  | a :: u, b :: v, c :: w, h1, h2 => by
    rcases h1 with hab | ⟨rfl, huv⟩
    · rcases h2 with hbc | ⟨rfl, _⟩
      · exact Or.inl (ord.trans a b c hab hbc)
      · exact Or.inl hab
    · rcases h2 with hbc | ⟨rfl, hvw⟩
      · exact Or.inl hbc
      · exact Or.inr ⟨rfl, lexLt_trans ord u v w huv hvw⟩
  | [], _ :: _, _, h, _ => nomatch h
  | _ :: _, [], _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, h => nomatch h

theorem lexLt_trichotomy {Γ : Type v} (ord : StrictLinOrder Γ) :
    ∀ u v, u.length = v.length → LexLt ord u v ∨ u = v ∨ LexLt ord v u
  | [], [], _ => Or.inr (Or.inl rfl)
  | a :: u, b :: v, hlen => by
    rcases ord.trichotomy a b with hab | rfl | hba
    · exact Or.inl (Or.inl hab)
    · rcases lexLt_trichotomy ord u v (Nat.succ.inj hlen) with huv | rfl | hvu
      · exact Or.inl (Or.inr ⟨rfl, huv⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, hvu⟩))
    · exact Or.inr (Or.inr (Or.inl hba))
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem llex_irrefl {Γ : Type v} (ord : StrictLinOrder Γ) (u : List Γ) : ¬ LLexLt ord u u := by
  rintro (hlt | ⟨_, hlex⟩)
  · exact Nat.lt_irrefl _ hlt
  · exact lexLt_irrefl ord u hlex

theorem llex_trans {Γ : Type v} (ord : StrictLinOrder Γ) {u v w : List Γ}
    (h1 : LLexLt ord u v) (h2 : LLexLt ord v w) : LLexLt ord u w := by
  rcases h1 with hlen1 | ⟨heq1, hlex1⟩
  · rcases h2 with hlen2 | ⟨heq2, _⟩
    · exact Or.inl (Nat.lt_trans hlen1 hlen2)
    · exact Or.inl (heq2 ▸ hlen1)
  · rcases h2 with hlen2 | ⟨heq2, hlex2⟩
    · exact Or.inl (heq1.symm ▸ hlen2)
    · exact Or.inr ⟨heq1.trans heq2, lexLt_trans ord u v w hlex1 hlex2⟩

theorem llex_trichotomy {Γ : Type v} (ord : StrictLinOrder Γ) (u v : List Γ) :
    LLexLt ord u v ∨ u = v ∨ LLexLt ord v u := by
  rcases Nat.lt_trichotomy u.length v.length with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lexLt_trichotomy ord u v heq with h1 | h2 | h3
    · exact Or.inl (Or.inr ⟨heq, h1⟩)
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h3⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

/-- Every nonempty predicate over a finite strict linear order has a minimum element. -/
theorem fin_strictLinOrder_min {α : Type v} [FinType α] (ord : StrictLinOrder α)
    (P : α → Prop) (hne : ∃ x, P x) : ∃ m, P m ∧ ∀ x, P x → ¬ ord.lt x m := by
  -- Extract from the finite list `FinType.elems` of all elements satisfying `P`.
  suffices hlist : ∀ (L : List α), (∃ x ∈ L, P x) → ∃ m ∈ L, P m ∧ ∀ x ∈ L, P x → ¬ ord.lt x m by
    rcases hne with ⟨x0, hx0⟩
    rcases hlist (FinType.elems (α := α)) ⟨x0, FinType.complete x0, hx0⟩ with ⟨m, _, hPm, hmin⟩
    exact ⟨m, hPm, fun x hPx => hmin x (FinType.complete x) hPx⟩
  intro L
  induction L with
  | nil => rintro ⟨_, hm, _⟩; exact nomatch hm
  | cons a rest ih =>
    intro hex
    by_cases hR : ∃ x ∈ rest, P x
    · rcases ih hR with ⟨m, hmR, hPm, hminR⟩
      by_cases hPa : P a
      · rcases ord.trichotomy a m with ham | rfl | hma
        · refine ⟨a, List.mem_cons_self, hPa, fun x hx hPx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxR
          · exact ord.irrefl x
          · intro hxa; exact hminR x hxR hPx (ord.trans x a m hxa ham)
        · refine ⟨a, List.mem_cons_self, hPa, fun x hx hPx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxR
          · exact ord.irrefl x
          · exact hminR x hxR hPx
        · refine ⟨m, List.mem_cons_of_mem a hmR, hPm, fun x hx hPx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hxR
          · intro hxm; exact ord.irrefl m (ord.trans m x m hma hxm)
          · exact hminR x hxR hPx
      · refine ⟨m, List.mem_cons_of_mem a hmR, hPm, fun x hx hPx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxR
        · exact absurd hPx hPa
        · exact hminR x hxR hPx
    · rcases hex with ⟨x0, hx0, hPx0⟩
      rcases List.mem_cons.mp hx0 with rfl | hxR
      · refine ⟨x0, List.mem_cons_self, hPx0, fun x hx hPx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxR
        · exact ord.irrefl x
        · exact absurd ⟨x, hxR, hPx⟩ hR
      · exact absurd ⟨x0, hxR, hPx0⟩ hR

/-- Every nonempty predicate on `List Γ` (for finite `Γ`) has a unique `<_llex`-minimum! -/
theorem llex_exists_unique_min {Γ : Type v} [FinType Γ] (ord : StrictLinOrder Γ)
    (P : List Γ → Prop) (hne : ∃ w, P w) :
    ∃ m, P m ∧ (∀ u, P u → ¬ LLexLt ord u m) ∧
      (∀ m', P m' → (∀ u, P u → ¬ LLexLt ord u m') → m' = m) := by
  -- Step 1: Pick minimum word length `L`.
  have hLenEx : ∃ L, ∃ w, P w ∧ w.length = L := let ⟨w, hw⟩ := hne; ⟨w.length, w, hw, rfl⟩
  have hMinLen : ∃ L, (∃ w, P w ∧ w.length = L) ∧ ∀ L' < L, ¬ ∃ w, P w ∧ w.length = L' := by
    rcases hLenEx with ⟨L0, hL0⟩
    induction L0 using Nat.strongRecOn with
    | ind n ih =>
      by_cases hlt : ∃ k < n, ∃ w, P w ∧ w.length = k
      · rcases hlt with ⟨k, hk, hPk⟩; exact ih k hk hPk
      · exact ⟨n, hL0, fun k hk hPk => hlt ⟨k, hk, hPk⟩⟩
  rcases hMinLen with ⟨L, ⟨w0, hPw0, hLw0⟩, hminL⟩
  -- Step 2: Among finite `{l : List Γ // l.length = L}`, pick the `LexLt`-minimum!
  let subOrd : StrictLinOrder {l : List Γ // l.length = L} :=
    { lt := fun x y => LexLt ord x.val y.val
      irrefl := fun x => lexLt_irrefl ord x.val
      trans := fun x y z => lexLt_trans ord x.val y.val z.val
      trichotomy := fun x y => by
        rcases lexLt_trichotomy ord x.val y.val (x.2.trans y.2.symm) with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl (Subtype.ext h2))
        · exact Or.inr (Or.inr h3) }
  rcases fin_strictLinOrder_min subOrd (fun x => P x.val) ⟨⟨w0, hLw0⟩, hPw0⟩ with ⟨⟨m, hmL⟩, hPm, hminLex⟩
  refine ⟨m, hPm, fun u hPu hlt => ?_, fun m' hPm' hmin' => ?_⟩
  · rcases hlt with hlen | ⟨heq, hlex⟩
    · exact hminL u.length (hmL ▸ hlen) ⟨u, hPu, rfl⟩
    · exact hminLex ⟨u, heq.trans hmL⟩ hPu hlex
  · rcases llex_trichotomy ord m' m with h1 | h2 | h3
    · exact absurd h1 (fun h => by
        rcases h with hlen | ⟨heq, hlex⟩
        · exact hminL m'.length (hmL ▸ hlen) ⟨m', hPm', rfl⟩
        · exact hminLex ⟨m', heq.trans hmL⟩ hPm' hlex)
    · exact h2
    · exact absurd h3 (hmin' m hPm)

/-- Exact 5-state synchronous `<_llex` DFA state type (`cor:noninj`). -/
inductive LLexState where
  | eq     -- equal prefixes so far, neither ended
  | lt     -- same length so far, first differing char had `u[t] < v[t]`
  | gt     -- same length so far, first differing char had `u[t] > v[t]`
  | shortL -- `u` ended strictly before `v` (so `|u| < |v|`)
  | shortR -- `v` ended strictly before `u` (so `|u| > |v|`)
  deriving DecidableEq

instance : FinType LLexState where
  elems := [.eq, .lt, .gt, .shortL, .shortR]
  complete := fun s => by cases s <;> simp
  nodup := by decide

/-- Deterministic transition function of the 5-state synchronous `<_llex` DFA. -/
def llexStepFn {Γ : Type v} (ord : StrictLinOrder Γ) :
    LLexState → (Fin 2 → Option Γ) → Option LLexState
  | s, a =>
    match s, a ⟨0, Nat.zero_lt_succ 1⟩, a ⟨1, Nat.lt_succ_self 1⟩ with
    | .eq, some c1, some c2 =>
      if ord.lt c1 c2 then some .lt else if c1 = c2 then some .eq else some .gt
    | .eq, none, some _ => some .shortL
    | .eq, some _, none => some .shortR
    | .lt, some _, some _ => some .lt
    | .lt, none, some _ => some .shortL
    | .lt, some _, none => some .shortR
    | .gt, some _, some _ => some .gt
    | .gt, none, some _ => some .shortL
    | .gt, some _, none => some .shortR
    | .shortL, none, some _ => some .shortL
    | .shortR, some _, none => some .shortR
    | _, _, _ => none

/-- Exact `5`-state synchronous 2-tape DFA recognizing `u <_llex v` (`cor:noninj`). -/
@[reducible] def llexDFA {Γ : Type v} (ord : StrictLinOrder Γ) : SyncNFA Γ LLexState 2 where
  init := fun s => s = .eq
  step := fun p a q => ValidLetter a ∧ llexStepFn ord p a = some q
  acc := fun s => s = .lt ∨ s = .shortL
  step_valid := fun _ _ _ h => h.1
  sync := by
    -- Every valid run of `llexStepFn` has no `some` after `none` on either track!
    rintro w ⟨q0, qF, rfl, _, hrun⟩
    have hinv : ∀ (l : List (Fin 2 → Option Γ)) (p q : LLexState),
        nfaRun (fun p a q => ValidLetter a ∧ llexStepFn ord p a = some q) p l q →
        (∀ a ∈ l, ValidLetter a) ∧
        (p = .shortL → ∀ a ∈ l, a ⟨0, Nat.zero_lt_succ 1⟩ = none ∧ a ⟨1, Nat.lt_succ_self 1⟩ ≠ none) ∧
        (p = .shortR → ∀ a ∈ l, a ⟨0, Nat.zero_lt_succ 1⟩ ≠ none ∧ a ⟨1, Nat.lt_succ_self 1⟩ = none) ∧
        (∀ i : Fin 2, ∀ t1 t2 (h1 : t1 < l.length) (h2 : t2 < l.length),
          t1 < t2 → l[t1] i = none → l[t2] i = none) := by
      intro l; induction l with
      | nil =>
        intro p q _
        exact ⟨fun _ hm => (nomatch hm), fun _ _ hm => (nomatch hm), fun _ _ hm => (nomatch hm),
          fun _ _ _ h1 => absurd h1 (Nat.not_lt_zero _)⟩
      | cons a rest ih =>
        intro p q ⟨r, ⟨hva, hst⟩, hrest⟩
        rcases ih r q hrest with ⟨hvr, hSL, hSR, hmono⟩
        have hval : ∀ x ∈ a :: rest, ValidLetter x :=
          fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hva) (hvr x)
        have hSL' : p = .shortL → ∀ x ∈ a :: rest, x ⟨0, Nat.zero_lt_succ 1⟩ = none ∧ x ⟨1, Nat.lt_succ_self 1⟩ ≠ none := by
          rintro rfl x hx
          dsimp only [llexStepFn] at hst
          cases h0 : a ⟨0, Nat.zero_lt_succ 1⟩ <;> cases h1 : a ⟨1, Nat.lt_succ_self 1⟩ <;>
            rw [h0, h1] at hst <;> simp at hst
          subst hst
          rcases List.mem_cons.mp hx with rfl | hm
          · exact ⟨h0, by rw [h1]; exact Option.some_ne_none _⟩
          · exact hSL rfl x hm
        have hSR' : p = .shortR → ∀ x ∈ a :: rest, x ⟨0, Nat.zero_lt_succ 1⟩ ≠ none ∧ x ⟨1, Nat.lt_succ_self 1⟩ = none := by
          rintro rfl x hx
          dsimp only [llexStepFn] at hst
          cases h0 : a ⟨0, Nat.zero_lt_succ 1⟩ <;> cases h1 : a ⟨1, Nat.lt_succ_self 1⟩ <;>
            rw [h0, h1] at hst <;> simp at hst
          subst hst
          rcases List.mem_cons.mp hx with rfl | hm
          · exact ⟨by rw [h0]; exact Option.some_ne_none _, h1⟩
          · exact hSR rfl x hm
        refine ⟨hval, hSL', hSR', fun i t1 t2 h1 h2 hlt hnone => ?_⟩
        cases t1 with
        | zero =>
          cases t2 with
          | zero => omega
          | succ t2' =>
            dsimp at hnone
            have hi01 : i = ⟨0, Nat.zero_lt_succ 1⟩ ∨ i = ⟨1, Nat.lt_succ_self 1⟩ := by
              rcases i with ⟨iv, ilt⟩
              by_cases h0 : iv = 0
              · left; exact Fin.ext h0
              · right; exact Fin.ext (by dsimp; omega)
            rcases hi01 with rfl | rfl
            · have hrSL : r = .shortL := by
                dsimp only [llexStepFn] at hst
                cases h1' : a ⟨1, Nat.lt_succ_self 1⟩ <;> rw [hnone, h1'] at hst <;>
                  cases p <;> simp at hst <;> exact hst.symm
              exact (hSL hrSL (rest[t2']'(Nat.lt_of_succ_lt_succ h2)) (List.getElem_mem _)).1
            · have hrSR : r = .shortR := by
                dsimp only [llexStepFn] at hst
                cases h0' : a ⟨0, Nat.zero_lt_succ 1⟩ <;> rw [hnone, h0'] at hst <;>
                  cases p <;> simp at hst <;> exact hst.symm
              exact (hSR hrSR (rest[t2']'(Nat.lt_of_succ_lt_succ h2)) (List.getElem_mem _)).2
        | succ t1' =>
          cases t2 with
          | zero => omega
          | succ t2' =>
            exact hmono i t1' t2' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
              (Nat.lt_of_succ_lt_succ hlt) hnone
    rcases hinv w .eq qF hrun with ⟨hval, _, _, hmono⟩
    let z : Fin 2 → List Γ := fun i => w.filterMap (fun a => a i)
    have hget : ∀ (i : Fin 2) (t : Nat) (ht : t < w.length), (z i)[t]? = w[t] i := by
      intro i
      suffices hfm : ∀ (l : List (Fin 2 → Option Γ)),
          (∀ t1 t2 (h1 : t1 < l.length) (h2 : t2 < l.length), t1 < t2 → l[t1] i = none → l[t2] i = none) →
          ∀ t (ht : t < l.length), (l.filterMap (fun a => a i))[t]? = l[t] i from
        hfm w (hmono i)
      intro l; induction l with
      | nil => intro _ _ ht; exact absurd ht (Nat.not_lt_zero _)
      | cons a rest ih =>
        intro hm t ht
        cases h : a i with
        | some c =>
          simp only [List.filterMap_cons, h]
          cases t with
          | zero => simp [h]
          | succ t' =>
            simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
            exact ih (fun t1 t2 h1 h2 hlt hn =>
              hm (t1 + 1) (t2 + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2) (Nat.succ_lt_succ hlt) hn)
              t' (Nat.lt_of_succ_lt_succ ht)
        | none =>
          have hallNone : ∀ x ∈ rest, x i = none := by
            intro x hx
            rcases list_mem_get hx with ⟨idx, hidx⟩
            have h0 := hm 0 (idx.val + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ idx.isLt) (Nat.zero_lt_succ _) h
            simp only [List.getElem_cons_succ] at h0
            rw [← hidx]; exact h0
          have hnil : rest.filterMap (fun b => b i) = [] := by
            clear ih hm h t ht
            induction rest with
            | nil => rfl
            | cons b bs ihb =>
              rw [List.filterMap_cons, hallNone b List.mem_cons_self]
              exact ihb (fun x hx => hallNone x (List.mem_cons_of_mem b hx))
          simp only [List.filterMap_cons, h, hnil, List.getElem?_nil]
          cases t with
          | zero => exact h.symm
          | succ t' => exact (hm 0 (t' + 1) (Nat.zero_lt_succ _) ht (Nat.zero_lt_succ _) h).symm
    have hmax : maxLen z = w.length := by
      apply Nat.le_antisymm
      · exact maxLen_le z _ (fun i => List.length_filterMap_le (fun a => a i) w)
      · cases hw : w.length with
        | zero => exact Nat.zero_le _
        | succ m =>
          have hm : m < w.length := by omega
          rcases hval (w[m]'hm) (List.getElem_mem hm) with ⟨i, hi⟩
          rw [← hget i m hm] at hi
          have hlti : m < (z i).length :=
            Classical.byContradiction fun hge => hi (List.getElem?_eq_none (Nat.le_of_not_lt hge))
          have := le_maxLen z i; omega
    refine ⟨z, ?_⟩
    apply List.ext_getElem?
    intro t
    by_cases ht : t < w.length
    · rw [List.getElem?_eq_getElem ht, conv, List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.some.injEq]; funext i; exact (hget i t ht).symm
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt ht),
          List.getElem?_eq_none (by rw [conv_length, hmax]; exact Nat.le_of_not_lt ht)]

/-- Pair tuple helper `pair2 u v : Fin 2 → α`. -/
def pair2 {α : Type v} (u v : α) : Fin 2 → α :=
  fun i => if i.val = 0 then u else v

theorem maxLen_pair2 {Γ : Type v} (u v : List Γ) :
    maxLen (pair2 u v) = max u.length v.length := by
  apply Nat.le_antisymm
  · apply maxLen_le; intro i; dsimp only [pair2]
    by_cases h : i.val = 0
    · simp only [h, ↓reduceIte]; exact Nat.le_max_left _ _
    · simp only [h, ↓reduceIte]; exact Nat.le_max_right _ _
  · exact Nat.max_le.mpr
      ⟨by have h := le_maxLen (pair2 u v) ⟨0, Nat.zero_lt_succ 1⟩; simpa [pair2] using h,
       by have h := le_maxLen (pair2 u v) ⟨1, Nat.lt_succ_self 1⟩; simpa [pair2] using h⟩

theorem conv_pair2_cons {Γ : Type v} (a b : Γ) (u v : List Γ) :
    conv (pair2 (a :: u) (b :: v)) = pair2 (some a) (some b) :: conv (pair2 u v) := by
  have hmax : maxLen (pair2 (a :: u) (b :: v)) = maxLen (pair2 u v) + 1 := by
    rw [maxLen_pair2, maxLen_pair2, List.length_cons, List.length_cons]
    omega
  apply List.ext_getElem?
  intro t
  cases t with
  | zero =>
    rw [conv, hmax, List.getElem?_map, List.getElem?_range (Nat.zero_lt_succ _)]
    simp only [Option.map_some, List.getElem?_cons_zero, Option.some.injEq]
    funext i; dsimp only [pair2]; by_cases h : i.val = 0 <;> simp [h]
  | succ t' =>
    simp only [List.getElem?_cons_succ]
    by_cases ht : t' < maxLen (pair2 u v)
    · rw [conv, hmax, List.getElem?_map, List.getElem?_range (Nat.succ_lt_succ ht),
          conv, List.getElem?_map, List.getElem?_range ht]
      simp only [Option.map_some, Option.some.injEq]
      funext i; dsimp only [pair2]; by_cases h : i.val = 0 <;> simp [h]
    · rw [List.getElem?_eq_none (by rw [conv_length, hmax]; omega),
          List.getElem?_eq_none (by rw [conv_length]; omega)]

theorem conv_pair2_nil_cons {Γ : Type v} (b : Γ) (v : List Γ) :
    conv (pair2 ([] : List Γ) (b :: v)) = pair2 none (some b) :: conv (pair2 [] v) := by
  have hmax1 : maxLen (pair2 ([] : List Γ) (b :: v)) = v.length + 1 := by
    rw [maxLen_pair2]; simp
  have hmax2 : maxLen (pair2 ([] : List Γ) v) = v.length := by
    rw [maxLen_pair2]; simp
  apply List.ext_getElem?
  intro t
  cases t with
  | zero =>
    rw [conv, hmax1, List.getElem?_map, List.getElem?_range (Nat.zero_lt_succ _)]
    simp only [Option.map_some, List.getElem?_cons_zero, Option.some.injEq]
    funext i; dsimp only [pair2]; by_cases h : i.val = 0 <;> simp [h]
  | succ t' =>
    simp only [List.getElem?_cons_succ]
    by_cases ht : t' < v.length
    · rw [conv, hmax1, List.getElem?_map, List.getElem?_range (Nat.succ_lt_succ ht),
          conv, hmax2, List.getElem?_map, List.getElem?_range ht]
      simp only [Option.map_some, Option.some.injEq]
      funext i; dsimp only [pair2]; by_cases h : i.val = 0 <;> simp [h]
    · rw [List.getElem?_eq_none (by rw [conv_length, hmax1]; omega),
          List.getElem?_eq_none (by rw [conv_length, hmax2]; omega)]

theorem conv_pair2_cons_nil {Γ : Type v} (a : Γ) (u : List Γ) :
    conv (pair2 (a :: u) ([] : List Γ)) = pair2 (some a) none :: conv (pair2 u []) := by
  have hmax1 : maxLen (pair2 (a :: u) ([] : List Γ)) = u.length + 1 := by
    rw [maxLen_pair2]; simp
  have hmax2 : maxLen (pair2 u ([] : List Γ)) = u.length := by
    rw [maxLen_pair2]; simp
  apply List.ext_getElem?
  intro t
  cases t with
  | zero =>
    rw [conv, hmax1, List.getElem?_map, List.getElem?_range (Nat.zero_lt_succ _)]
    simp only [Option.map_some, List.getElem?_cons_zero, Option.some.injEq]
    funext i; dsimp only [pair2]; by_cases h : i.val = 0 <;> simp [h]
  | succ t' =>
    simp only [List.getElem?_cons_succ]
    by_cases ht : t' < u.length
    · rw [conv, hmax1, List.getElem?_map, List.getElem?_range (Nat.succ_lt_succ ht),
          conv, hmax2, List.getElem?_map, List.getElem?_range ht]
      simp only [Option.map_some, Option.some.injEq]
      funext i; dsimp only [pair2]; by_cases h : i.val = 0 <;> simp [h]
    · rw [List.getElem?_eq_none (by rw [conv_length, hmax1]; omega),
          List.getElem?_eq_none (by rw [conv_length, hmax2]; omega)]

/-- Exact run semantics of the 5-state synchronous `<_llex` DFA from any starting state `p`. -/
theorem llexDFA_run_spec {Γ : Type v} (ord : StrictLinOrder Γ) :
    ∀ (u v : List Γ) (p q : LLexState),
      nfaRun (llexDFA ord).step p (conv (pair2 u v)) q ↔
      match p with
      | .eq =>
        (u.length < v.length ∧ q = .shortL) ∨
        (v.length < u.length ∧ q = .shortR) ∨
        (u.length = v.length ∧
          ((LexLt ord u v ∧ q = .lt) ∨ (u = v ∧ q = .eq) ∨ (LexLt ord v u ∧ q = .gt)))
      | .lt =>
        (u.length < v.length ∧ q = .shortL) ∨
        (v.length < u.length ∧ q = .shortR) ∨
        (u.length = v.length ∧ q = .lt)
      | .gt =>
        (u.length < v.length ∧ q = .shortL) ∨
        (v.length < u.length ∧ q = .shortR) ∨
        (u.length = v.length ∧ q = .gt)
      | .shortL => u = [] ∧ q = .shortL
      | .shortR => v = [] ∧ q = .shortR := by
  intro u
  induction u with
  | nil =>
    intro v
    induction v with
    | nil =>
      have hnil : conv (pair2 ([] : List Γ) ([] : List Γ)) = [] := by
        simp [conv, maxLen_pair2]
      intro p q
      rw [hnil]
      cases p <;> simp [nfaRun, LexLt, eq_comm]
    | cons b v ihv =>
      intro p q
      rw [conv_pair2_nil_cons]
      cases p with
      | eq | lt | gt =>
        constructor
        · rintro ⟨r, ⟨_, hst⟩, hrest⟩
          simp only [llexStepFn, pair2] at hst
          cases Option.some.inj hst
          rcases (ihv .shortL q).mp hrest with ⟨_, rfl⟩
          exact Or.inl ⟨Nat.zero_lt_succ _, rfl⟩
        · rintro (⟨_, rfl⟩ | ⟨hgt, _⟩ | ⟨heq, _⟩)
          · refine ⟨.shortL, ⟨⟨⟨1, Nat.lt_succ_self 1⟩, by simp [pair2]⟩, by simp [llexStepFn, pair2]⟩,
              (ihv .shortL .shortL).mpr ⟨rfl, rfl⟩⟩
          · exact absurd hgt (Nat.not_lt_zero _)
          · simp at heq
      | shortL =>
        constructor
        · rintro ⟨r, ⟨_, hst⟩, hrest⟩
          simp only [llexStepFn, pair2] at hst
          cases Option.some.inj hst
          rcases (ihv .shortL q).mp hrest with ⟨_, rfl⟩
          exact ⟨rfl, rfl⟩
        · rintro ⟨_, rfl⟩
          exact ⟨.shortL, ⟨⟨⟨1, Nat.lt_succ_self 1⟩, by simp [pair2]⟩, by simp [llexStepFn, pair2]⟩,
            (ihv .shortL .shortL).mpr ⟨rfl, rfl⟩⟩
      | shortR =>
        constructor
        · rintro ⟨_, ⟨_, hst⟩, _⟩; simp [llexStepFn, pair2] at hst
        · rintro ⟨h, _⟩; exact nomatch h
  | cons a u ihu =>
    intro v
    cases v with
    | nil =>
      intro p q
      rw [conv_pair2_cons_nil]
      cases p with
      | eq | lt | gt =>
        constructor
        · rintro ⟨r, ⟨_, hst⟩, hrest⟩
          simp only [llexStepFn, pair2] at hst
          cases Option.some.inj hst
          rcases (ihu [] .shortR q).mp hrest with ⟨_, rfl⟩
          exact Or.inr (Or.inl ⟨Nat.zero_lt_succ _, rfl⟩)
        · rintro (⟨hlt, _⟩ | ⟨_, rfl⟩ | ⟨heq, _⟩)
          · exact absurd hlt (Nat.not_lt_zero _)
          · refine ⟨.shortR, ⟨⟨⟨0, Nat.zero_lt_succ 1⟩, by simp [pair2]⟩, by simp [llexStepFn, pair2]⟩,
              (ihu [] .shortR .shortR).mpr ⟨rfl, rfl⟩⟩
          · simp at heq
      | shortL =>
        constructor
        · rintro ⟨_, ⟨_, hst⟩, _⟩; simp [llexStepFn, pair2] at hst
        · rintro ⟨h, _⟩; exact nomatch h
      | shortR =>
        constructor
        · rintro ⟨r, ⟨_, hst⟩, hrest⟩
          simp only [llexStepFn, pair2] at hst
          cases Option.some.inj hst
          rcases (ihu [] .shortR q).mp hrest with ⟨_, rfl⟩
          exact ⟨rfl, rfl⟩
        · rintro ⟨_, rfl⟩
          exact ⟨.shortR, ⟨⟨⟨0, Nat.zero_lt_succ 1⟩, by simp [pair2]⟩, by simp [llexStepFn, pair2]⟩,
            (ihu [] .shortR .shortR).mpr ⟨rfl, rfl⟩⟩
    | cons b v =>
      intro p q
      rw [conv_pair2_cons]
      have hva : ValidLetter (pair2 (some a) (some b)) := ⟨⟨0, Nat.zero_lt_succ 1⟩, by simp [pair2]⟩
      cases p with
      | shortL =>
        constructor
        · rintro ⟨_, ⟨_, hst⟩, _⟩; simp [llexStepFn, pair2] at hst
        · rintro ⟨h, _⟩; exact nomatch h
      | shortR =>
        constructor
        · rintro ⟨_, ⟨_, hst⟩, _⟩; simp [llexStepFn, pair2] at hst
        · rintro ⟨h, _⟩; exact nomatch h
      | lt =>
        constructor
        · rintro ⟨r, ⟨_, hst⟩, hrest⟩
          simp only [llexStepFn, pair2] at hst; cases Option.some.inj hst
          rcases (ihu v .lt q).mp hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Nat.succ_lt_succ h1, h2⟩
          · exact Or.inr (Or.inl ⟨Nat.succ_lt_succ h1, h2⟩)
          · exact Or.inr (Or.inr ⟨by simp [h1], h2⟩)
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨.lt, ⟨hva, by simp [llexStepFn, pair2]⟩, (ihu v .lt q).mpr (Or.inl ⟨Nat.lt_of_succ_lt_succ h1, h2⟩)⟩
          · exact ⟨.lt, ⟨hva, by simp [llexStepFn, pair2]⟩, (ihu v .lt q).mpr (Or.inr (Or.inl ⟨Nat.lt_of_succ_lt_succ h1, h2⟩))⟩
          · exact ⟨.lt, ⟨hva, by simp [llexStepFn, pair2]⟩, (ihu v .lt q).mpr (Or.inr (Or.inr ⟨Nat.succ.inj h1, h2⟩))⟩
      | gt =>
        constructor
        · rintro ⟨r, ⟨_, hst⟩, hrest⟩
          simp only [llexStepFn, pair2] at hst; cases Option.some.inj hst
          rcases (ihu v .gt q).mp hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Nat.succ_lt_succ h1, h2⟩
          · exact Or.inr (Or.inl ⟨Nat.succ_lt_succ h1, h2⟩)
          · exact Or.inr (Or.inr ⟨by simp [h1], h2⟩)
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨.gt, ⟨hva, by simp [llexStepFn, pair2]⟩, (ihu v .gt q).mpr (Or.inl ⟨Nat.lt_of_succ_lt_succ h1, h2⟩)⟩
          · exact ⟨.gt, ⟨hva, by simp [llexStepFn, pair2]⟩, (ihu v .gt q).mpr (Or.inr (Or.inl ⟨Nat.lt_of_succ_lt_succ h1, h2⟩))⟩
          · exact ⟨.gt, ⟨hva, by simp [llexStepFn, pair2]⟩, (ihu v .gt q).mpr (Or.inr (Or.inr ⟨Nat.succ.inj h1, h2⟩))⟩
      | eq =>
        rcases ord.trichotomy a b with hab | rfl | hba
        · have hstep : llexStepFn ord .eq (pair2 (some a) (some b)) = some .lt := by
            simp [llexStepFn, pair2, hab]
          constructor
          · rintro ⟨r, ⟨_, hst⟩, hrest⟩
            rw [hstep] at hst; cases Option.some.inj hst
            rcases (ihu v .lt q).mp hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Nat.succ_lt_succ h1, h2⟩
            · exact Or.inr (Or.inl ⟨Nat.succ_lt_succ h1, h2⟩)
            · exact Or.inr (Or.inr ⟨by simp [h1], Or.inl ⟨Or.inl hab, h2⟩⟩)
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, (⟨_, hq⟩ | ⟨heq, _⟩ | ⟨hba', _⟩)⟩)
            · exact ⟨.lt, ⟨hva, hstep⟩, (ihu v .lt q).mpr (Or.inl ⟨Nat.lt_of_succ_lt_succ h1, h2⟩)⟩
            · exact ⟨.lt, ⟨hva, hstep⟩, (ihu v .lt q).mpr (Or.inr (Or.inl ⟨Nat.lt_of_succ_lt_succ h1, h2⟩))⟩
            · exact ⟨.lt, ⟨hva, hstep⟩, (ihu v .lt q).mpr (Or.inr (Or.inr ⟨Nat.succ.inj h1, hq⟩))⟩
            · cases (List.cons.inj heq).1; exact absurd hab (ord.irrefl _)
            · rcases hba' with hlt' | ⟨heq', _⟩
              · exact absurd (ord.trans a b a hab hlt') (ord.irrefl a)
              · subst heq'; exact absurd hab (ord.irrefl _)
        · have hstep : llexStepFn ord .eq (pair2 (some a) (some a)) = some .eq := by
            simp [llexStepFn, pair2, ord.irrefl a]
          constructor
          · rintro ⟨r, ⟨_, hst⟩, hrest⟩
            rw [hstep] at hst; cases Option.some.inj hst
            rcases (ihu v .eq q).mp hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, (⟨hlex, hq⟩ | ⟨rfl, hq⟩ | ⟨hlex, hq⟩)⟩
            · exact Or.inl ⟨Nat.succ_lt_succ h1, h2⟩
            · exact Or.inr (Or.inl ⟨Nat.succ_lt_succ h1, h2⟩)
            · exact Or.inr (Or.inr ⟨by simp [h1], Or.inl ⟨Or.inr ⟨rfl, hlex⟩, hq⟩⟩)
            · exact Or.inr (Or.inr ⟨by simp, Or.inr (Or.inl ⟨rfl, hq⟩)⟩)
            · exact Or.inr (Or.inr ⟨by simp [h1], Or.inr (Or.inr ⟨Or.inr ⟨rfl, hlex⟩, hq⟩)⟩)
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, (⟨hlex, hq⟩ | ⟨heq, hq⟩ | ⟨hlex, hq⟩)⟩)
            · exact ⟨.eq, ⟨hva, hstep⟩, (ihu v .eq q).mpr (Or.inl ⟨Nat.lt_of_succ_lt_succ h1, h2⟩)⟩
            · exact ⟨.eq, ⟨hva, hstep⟩, (ihu v .eq q).mpr (Or.inr (Or.inl ⟨Nat.lt_of_succ_lt_succ h1, h2⟩))⟩
            · rcases hlex with haa | ⟨_, huv⟩
              · exact absurd haa (ord.irrefl a)
              · exact ⟨.eq, ⟨hva, hstep⟩, (ihu v .eq q).mpr (Or.inr (Or.inr ⟨Nat.succ.inj h1, Or.inl ⟨huv, hq⟩⟩))⟩
            · have huv : u = v := (List.cons.inj heq).2
              exact ⟨.eq, ⟨hva, hstep⟩, (ihu v .eq q).mpr (Or.inr (Or.inr ⟨Nat.succ.inj h1, Or.inr (Or.inl ⟨huv, hq⟩)⟩))⟩
            · rcases hlex with haa | ⟨_, hvu⟩
              · exact absurd haa (ord.irrefl a)
              · exact ⟨.eq, ⟨hva, hstep⟩, (ihu v .eq q).mpr (Or.inr (Or.inr ⟨Nat.succ.inj h1, Or.inr (Or.inr ⟨hvu, hq⟩)⟩))⟩
        · have hnotlt : ¬ ord.lt a b := fun hab => ord.irrefl a (ord.trans a b a hab hba)
          have hne : a ≠ b := fun h => ord.irrefl a (h ▸ hba)
          have hstep : llexStepFn ord .eq (pair2 (some a) (some b)) = some .gt := by
            simp [llexStepFn, pair2, hnotlt, hne]
          constructor
          · rintro ⟨r, ⟨_, hst⟩, hrest⟩
            rw [hstep] at hst; cases Option.some.inj hst
            rcases (ihu v .gt q).mp hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Nat.succ_lt_succ h1, h2⟩
            · exact Or.inr (Or.inl ⟨Nat.succ_lt_succ h1, h2⟩)
            · exact Or.inr (Or.inr ⟨by simp [h1], Or.inr (Or.inr ⟨Or.inl hba, h2⟩)⟩)
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, (⟨hab', _⟩ | ⟨heq, _⟩ | ⟨_, hq⟩)⟩)
            · exact ⟨.gt, ⟨hva, hstep⟩, (ihu v .gt q).mpr (Or.inl ⟨Nat.lt_of_succ_lt_succ h1, h2⟩)⟩
            · exact ⟨.gt, ⟨hva, hstep⟩, (ihu v .gt q).mpr (Or.inr (Or.inl ⟨Nat.lt_of_succ_lt_succ h1, h2⟩))⟩
            · rcases hab' with hlt' | ⟨heq', _⟩
              · exact absurd hlt' hnotlt
              · exact absurd heq' hne
            · exact absurd (List.cons.inj heq).1 hne
            · exact ⟨.gt, ⟨hva, hstep⟩, (ihu v .gt q).mpr (Or.inr (Or.inr ⟨Nat.succ.inj h1, hq⟩))⟩

/-- Exact acceptance characterization of the 5-state synchronous `<_llex` DFA (`cor:noninj`). -/
theorem llexDFA_accepts_conv {Γ : Type v} (ord : StrictLinOrder Γ) (u v : List Γ) :
    (llexDFA ord).Accepts (conv (pair2 u v)) ↔ LLexLt ord u v := by
  constructor
  · rintro ⟨q0, qF, rfl, hacc, hrun⟩
    rcases (llexDFA_run_spec ord u v .eq qF).mp hrun with ⟨hlt, rfl⟩ | ⟨_, rfl⟩ | ⟨heq, (⟨hlex, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩)⟩
    · exact Or.inl hlt
    · rcases hacc with h | h <;> exact nomatch h
    · exact Or.inr ⟨heq, hlex⟩
    · rcases hacc with h | h <;> exact nomatch h
    · rcases hacc with h | h <;> exact nomatch h
  · rintro (hlt | ⟨heq, hlex⟩)
    · exact ⟨.eq, .shortL, rfl, Or.inr rfl, (llexDFA_run_spec ord u v .eq .shortL).mpr (Or.inl ⟨hlt, rfl⟩)⟩
    · exact ⟨.eq, .lt, rfl, Or.inl rfl, (llexDFA_run_spec ord u v .eq .lt).mpr (Or.inr (Or.inr ⟨heq, Or.inl ⟨hlex, rfl⟩⟩))⟩

/-- **Exact `5(|Q_U|+1)|Q_≈|`-state `nonMinNFA` (`cor:noninj`)**:
    Recognizing `{v ∈ Γ* | ∃ u ∈ L(M_U), (u, v) ∈ L(M_eq) ∧ u <_llex v}` on state type
    `LLexState × Option QU × Qeq` (cardinality `5 * (|Q_U| + 1) * |Q_≈|`)!
    Crucially, because `u <_llex v` forces `|u| ≤ |v|`, track `v` is non-`⋄` at every step,
    so `nonMinNFA` needs no trailing suffix check! -/
@[reducible] def nonMinNFA {Γ QU Qeq : Type v} (ord : StrictLinOrder Γ)
    (M_U : SyncNFA Γ QU 1) (M_eq : SyncNFA Γ Qeq 2) :
    SyncNFA Γ (LLexState × Option QU × Qeq) 1 where
  init := fun s => s.1 = .eq ∧ (∃ qU, s.2.1 = some qU ∧ M_U.init qU) ∧ M_eq.init s.2.2
  step := fun p a q =>
    ValidLetter a ∧
    ∃ cV : Γ, a ⟨0, Nat.zero_lt_succ 0⟩ = some cV ∧
    ∃ cU : Option Γ,
      (llexDFA ord).step p.1 (pair2 cU (some cV)) q.1 ∧
      M_eq.step p.2.2 (pair2 cU (some cV)) q.2.2 ∧
      match cU with
      | some c => ∃ pU qU, p.2.1 = some pU ∧ q.2.1 = some qU ∧ M_U.step pU (fun _ => some c) qU
      | none => q.2.1 = none ∧ (p.2.1 = none ∨ ∃ pU, p.2.1 = some pU ∧ M_U.acc pU)
  acc := fun s =>
    (s.1 = .lt ∨ s.1 = .shortL) ∧
    (s.2.1 = none ∨ ∃ qU, s.2.1 = some qU ∧ M_U.acc qU) ∧
    M_eq.acc s.2.2
  step_valid := fun _ _ _ h => h.1
  sync := by
    rintro win ⟨q0, qF, _, _, hrun⟩
    -- Every letter of `win` has `a 0 = some cV`, so `win = conv1 (win.filterMap (fun a => a 0))`!
    have hsome : ∀ (l : List (Fin 1 → Option Γ)) (p q : LLexState × Option QU × Qeq),
        nfaRun (fun p a q => ValidLetter a ∧ ∃ cV : Γ, a ⟨0, Nat.zero_lt_succ 0⟩ = some cV ∧
          ∃ cU : Option Γ, (llexDFA ord).step p.1 (pair2 cU (some cV)) q.1 ∧
            M_eq.step p.2.2 (pair2 cU (some cV)) q.2.2 ∧
            match cU with
            | some c => ∃ pU qU, p.2.1 = some pU ∧ q.2.1 = some qU ∧ M_U.step pU (fun _ => some c) qU
            | none => q.2.1 = none ∧ (p.2.1 = none ∨ ∃ pU, p.2.1 = some pU ∧ M_U.acc pU)) p l q →
        ∀ a ∈ l, ∃ cV : Γ, a = fun _ => some cV := by
      intro l; induction l with
      | nil => intro _ _ _ _ hm; exact nomatch hm
      | cons a rest ih =>
        intro p q ⟨r, ⟨_, cV, hcV, _⟩, hrest⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · refine ⟨cV, funext fun i => ?_⟩
          have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by have := i.isLt; omega)
          rw [hi, hcV]
        · exact ih r q hrest x hm
    have hall := hsome win q0 qF hrun
    let v : List Γ := win.filterMap (fun a => a ⟨0, Nat.zero_lt_succ 0⟩)
    have hvEq : win = conv1 v := by
      dsimp only [v]
      suffices hconv : ∀ (l : List (Fin 1 → Option Γ)),
          (∀ a ∈ l, ∃ cV : Γ, a = fun _ => some cV) →
          l = conv1 (l.filterMap (fun a => a ⟨0, Nat.zero_lt_succ 0⟩)) from hconv win hall
      intro l
      induction l with
      | nil => intro _; simp [conv1, conv, maxLen]
      | cons a rest ih =>
        intro h
        rcases h a List.mem_cons_self with ⟨cV, rfl⟩
        have hrest : rest = conv1 (rest.filterMap (fun a => a ⟨0, Nat.zero_lt_succ 0⟩)) :=
          ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        simp only [List.filterMap_cons]
        have hconvCons : ∀ (c : Γ) (ls : List Γ), conv1 (c :: ls) = (fun _ : Fin 1 => some c) :: conv1 ls := by
          intro c ls
          simp only [conv1, conv, maxLen, List.length_cons, Nat.max_eq_right (Nat.zero_le _)]
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
        rw [hconvCons cV, ← hrest]
    exact ⟨fun _ => v, hvEq⟩

theorem nonMinNFA_accepts_conv {Γ QU Qeq : Type v} (ord : StrictLinOrder Γ)
    (M_U : SyncNFA Γ QU 1) (M_eq : SyncNFA Γ Qeq 2) (v : List Γ) :
    (nonMinNFA ord M_U M_eq).Accepts (conv1 v) ↔
      ∃ u : List Γ, M_U.Accepts (conv1 u) ∧ M_eq.Accepts (conv (pair2 u v)) ∧ LLexLt ord u v := by
  have hconv1_cons : ∀ (c : Γ) (l : List Γ), conv1 (c :: l) = (fun _ : Fin 1 => some c) :: conv1 l := by
    intro c l
    simp only [conv1, conv, maxLen, List.length_cons, Nat.max_eq_right (Nat.zero_le _)]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  have hconv1_nil : conv1 ([] : List Γ) = [] := by simp [conv1, conv, maxLen]
  -- Helper: run of `M_U` tracking `Option QU` across `u` padded to `v`'s length!
  have hrun_u : ∀ (v : List Γ) (u : List Γ) (pU : QU) (qOpt : Option QU),
      u.length ≤ v.length →
      (nfaRun (fun (p : Option QU) (cU : Option Γ) (q : Option QU) =>
        match cU with
        | some c => ∃ p0 q0, p = some p0 ∧ q = some q0 ∧ M_U.step p0 (fun _ => some c) q0
        | none => q = none ∧ (p = none ∨ ∃ p0, p = some p0 ∧ M_U.acc p0))
        (some pU) ((List.range v.length).map (fun t => u[t]?)) qOpt ↔
       if u.length = v.length then ∃ qU, qOpt = some qU ∧ nfaRun M_U.step pU (conv1 u) qU
       else qOpt = none ∧ M_U.AcceptsFrom pU (conv1 u)) := by
    intro v; induction v with
    | nil =>
      intro u pU qOpt hle
      cases u with
      | nil =>
        simp only [List.length_nil, List.range_zero, List.map_nil, ite_true, hconv1_nil, nfaRun]
        exact ⟨fun h => ⟨pU, h.symm, rfl⟩, fun ⟨qU, hq, heq⟩ => by rw [hq, heq]⟩
      | cons _ _ => simp at hle
    | cons cV v ihv =>
      intro u pU qOpt hle
      cases u with
      | nil =>
        simp only [List.length_nil, List.length_cons, Nat.zero_ne_add_one, ite_false, hconv1_nil]
        have hmap : (List.range (v.length + 1)).map (fun t => ([] : List Γ)[t]?) =
            none :: (List.range v.length).map (fun _ => (none : Option Γ)) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
        rw [hmap]
        have hstayNone : ∀ (n : Nat) (qO : Option QU),
            nfaRun (fun (p : Option QU) (cU : Option Γ) (q : Option QU) =>
              match cU with
              | some c => ∃ p0 q0, p = some p0 ∧ q = some q0 ∧ M_U.step p0 (fun _ => some c) q0
              | none => q = none ∧ (p = none ∨ ∃ p0, p = some p0 ∧ M_U.acc p0))
              none ((List.range n).map (fun _ => (none : Option Γ))) qO ↔ qO = none := by
          intro n; induction n with
          | zero => intro qO; simp [nfaRun, eq_comm]
          | succ n ihn =>
            intro qO
            have hs : (List.range (n + 1)).map (fun _ => (none : Option Γ)) =
                none :: (List.range n).map (fun _ => (none : Option Γ)) := by
              rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
            rw [hs]; constructor
            · rintro ⟨r, ⟨rfl, _⟩, hr⟩; exact (ihn qO).mp hr
            · rintro rfl; exact ⟨none, ⟨rfl, Or.inl rfl⟩, (ihn none).mpr rfl⟩
        constructor
        · rintro ⟨r, ⟨rfl, (hnone | ⟨p0, hp0, hacc0⟩)⟩, hrest⟩
          · exact nomatch hnone
          · cases Option.some.inj hp0
            exact ⟨(hstayNone v.length qOpt).mp hrest, pU, hacc0, rfl⟩
        · rintro ⟨rfl, qF, haccF, hrunF⟩
          dsimp only [nfaRun] at hrunF; subst hrunF
          exact ⟨none, ⟨rfl, Or.inr ⟨pU, rfl, haccF⟩⟩, (hstayNone v.length none).mpr rfl⟩
      | cons cU u =>
        have hle' : u.length ≤ v.length := by simp at hle; omega
        have hmap : (List.range (v.length + 1)).map (fun t => (cU :: u)[t]?) =
            some cU :: (List.range v.length).map (fun t => u[t]?) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
        simp only [List.length_cons, Nat.succ.injEq]
        rw [hmap, hconv1_cons cU u]
        by_cases heq : u.length = v.length
        · simp only [heq, ↓reduceIte]
          constructor
          · rintro ⟨r, ⟨p0, q0, hp0, rfl, hst⟩, hrest⟩
            cases Option.some.inj hp0
            have hrec := (ihv u q0 qOpt hle').mp hrest
            simp only [heq, ↓reduceIte] at hrec
            rcases hrec with ⟨qF, hqOpt, hrunU⟩
            exact ⟨qF, hqOpt, q0, hst, hrunU⟩
          · rintro ⟨qF, hqOpt, q0, hst, hrunU⟩
            exact ⟨some q0, ⟨pU, q0, rfl, rfl, hst⟩, (ihv u q0 qOpt hle').mpr (by simp only [heq, ↓reduceIte]; exact ⟨qF, hqOpt, hrunU⟩)⟩
        · simp only [heq, ↓reduceIte]
          constructor
          · rintro ⟨r, ⟨p0, q0, hp0, rfl, hst⟩, hrest⟩
            cases Option.some.inj hp0
            have hrec := (ihv u q0 qOpt hle').mp hrest
            simp only [heq, ↓reduceIte] at hrec
            rcases hrec with ⟨hqOpt, qF, haccF, hrunU⟩
            exact ⟨hqOpt, qF, haccF, q0, hst, hrunU⟩
          · rintro ⟨hqOpt, qF, haccF, q0, hst, hrunU⟩
            exact ⟨some q0, ⟨pU, q0, rfl, rfl, hst⟩, (ihv u q0 qOpt hle').mpr (by simp only [heq, ↓reduceIte]; exact ⟨hqOpt, qF, haccF, hrunU⟩)⟩
  -- Helper: split a run of `nonMinNFA` on `conv1 v` into a choice list `cs : List (Option Γ)` of length `v.length`!
  let zipPair : List (Option Γ) → List Γ → List (Fin 2 → Option Γ) :=
    fun cs v => (List.range v.length).map (fun t => pair2 (cs[t]?.join) (v[t]?))
  have hlift : ∀ (v : List Γ) (p q : LLexState × Option QU × Qeq),
      nfaRun (nonMinNFA ord M_U M_eq).step p (conv1 v) q ↔
      ∃ cs : List (Option Γ), cs.length = v.length ∧
        nfaRun (llexDFA ord).step p.1 (zipPair cs v) q.1 ∧
        nfaRun M_eq.step p.2.2 (zipPair cs v) q.2.2 ∧
        nfaRun (fun (pU : Option QU) (cU : Option Γ) (qU : Option QU) =>
          match cU with
          | some c => ∃ p0 q0, pU = some p0 ∧ qU = some q0 ∧ M_U.step p0 (fun _ => some c) q0
          | none => qU = none ∧ (pU = none ∨ ∃ p0, pU = some p0 ∧ M_U.acc p0))
          p.2.1 cs q.2.1 := by
    intro v; induction v with
    | nil =>
      intro p q; rw [hconv1_nil]
      have hzn : ∀ cs, zipPair cs ([] : List Γ) = [] := fun _ => rfl
      constructor
      · intro h; subst h; exact ⟨[], rfl, rfl, rfl, rfl⟩
      · rintro ⟨cs, hlen, h1, h2, h3⟩
        cases cs with
        | nil =>
          rw [hzn] at h1 h2; dsimp only [nfaRun] at h1 h2 h3
          exact Prod.ext h1 (Prod.ext h3 h2)
        | cons _ _ => simp at hlen
    | cons cV v ihv =>
      intro p q; rw [hconv1_cons cV v]
      have hzipCons : ∀ (cU : Option Γ) (cs : List (Option Γ)),
          zipPair (cU :: cs) (cV :: v) = pair2 cU (some cV) :: zipPair cs v := by
        intro cU cs; dsimp only [zipPair, List.length_cons]
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
      constructor
      · rintro ⟨r, ⟨_, cV', hcV', cU, hL, hE, hU⟩, hrest⟩
        have hcEq : cV' = cV := Option.some.inj hcV'.symm
        subst hcEq
        rcases (ihv r q).mp hrest with ⟨cs, hlen, hrL, hrE, hrU⟩
        refine ⟨cU :: cs, by simp [hlen], ?_, ?_, ⟨r.2.1, hU, hrU⟩⟩
        · rw [hzipCons]; exact ⟨r.1, hL, hrL⟩
        · rw [hzipCons]; exact ⟨r.2.2, hE, hrE⟩
      · rintro ⟨cs, hlen, hL, hE, hU⟩
        cases cs with
        | nil => simp at hlen
        | cons cU cs' =>
          rw [hzipCons] at hL hE
          rcases hL with ⟨r1, hs1, hr1⟩
          rcases hE with ⟨r2, hs2, hr2⟩
          rcases hU with ⟨rU, hsU, hrU⟩
          refine ⟨(r1, rU, r2), ⟨⟨⟨0, Nat.zero_lt_succ 0⟩, Option.some_ne_none _⟩, cV, rfl, cU, hs1, hs2, hsU⟩,
            (ihv (r1, rU, r2) q).mpr ⟨cs', Nat.succ.inj hlen, hr1, hr2, hrU⟩⟩
  constructor
  · rintro ⟨q0, qF, ⟨hq0L, ⟨qU0, hq0U, hinitU⟩, hinitEq⟩, ⟨haccL, haccU, haccEq⟩, hrun⟩
    rcases (hlift v q0 qF).mp hrun with ⟨cs, hlen, hrunL, hrunEq, hrunU⟩
    have haccLlex : (llexDFA ord).Accepts (zipPair cs v) := ⟨q0.1, qF.1, hq0L, haccL, hrunL⟩
    rcases (llexDFA ord).sync _ haccLlex with ⟨ws, hws⟩
    let u := ws ⟨0, Nat.zero_lt_succ 1⟩
    have hvWs : ws ⟨1, Nat.lt_succ_self 1⟩ = v := by
      apply List.ext_getElem?
      intro t
      have h1 := congrArg (fun l => l[t]?) hws
      by_cases ht : t < v.length
      · have htot : t < maxLen ws := by
          have := congrArg List.length hws; simp [zipPair, conv_length] at this; omega
        have hL : (zipPair cs v)[t]? = some (pair2 (cs[t]?.join) (v[t]?)) := by
          dsimp only [zipPair]; rw [List.getElem?_map, List.getElem?_range ht]; rfl
        rw [hL, conv, List.getElem?_map, List.getElem?_range htot] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        have := congrFun h1 ⟨1, Nat.lt_succ_self 1⟩
        simpa [pair2] using this.symm
      · have hge : maxLen ws ≤ t := by
          have := congrArg List.length hws; simp [zipPair, conv_length] at this; omega
        rw [List.getElem?_eq_none (Nat.le_of_not_lt ht),
            List.getElem?_eq_none (Nat.le_trans (le_maxLen ws ⟨1, Nat.lt_succ_self 1⟩) hge)]
    have hwsPair : ws = pair2 u v := by
      funext i; dsimp only [pair2]
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte]; exact congrArg ws (Fin.ext h0)
      · simp only [h0, ↓reduceIte]; have hi1 : i = ⟨1, Nat.lt_succ_self 1⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        rw [hi1, hvWs]
    rw [hwsPair] at hws
    have hLt : LLexLt ord u v := (llexDFA_accepts_conv ord u v).mp (hws ▸ haccLlex)
    have hUlen : u.length ≤ v.length := by rcases hLt with h | ⟨h, _⟩ <;> omega
    have hcsEq : cs = (List.range v.length).map (fun t => u[t]?) := by
      apply List.ext_getElem?
      intro t
      by_cases ht : t < v.length
      · have htot : t < maxLen (pair2 u v) := by rw [maxLen_pair2]; omega
        have h1 := congrArg (fun l => l[t]?) hws
        have hL : (zipPair cs v)[t]? = some (pair2 (cs[t]?.join) (v[t]?)) := by
          dsimp only [zipPair]; rw [List.getElem?_map, List.getElem?_range ht]; rfl
        rw [hL, conv, List.getElem?_map, List.getElem?_range htot] at h1
        simp only [Option.map_some, Option.some.injEq] at h1
        have h0 := congrFun h1 ⟨0, Nat.zero_lt_succ 1⟩
        simp only [pair2, ite_true] at h0
        rw [List.getElem?_map, List.getElem?_range ht]
        simp only [Option.map_some]
        rw [List.getElem?_eq_getElem (by omega : t < cs.length)] at h0 ⊢
        simpa using h0
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    rw [hq0U, hcsEq] at hrunU
    have hUrec := (hrun_u v u qU0 qF.2.1 hUlen).mp hrunU
    have hAccU : M_U.Accepts (conv1 u) := by
      by_cases heq : u.length = v.length
      · simp only [heq, ↓reduceIte] at hUrec
        rcases hUrec with ⟨qU, hqU, hrun1⟩
        rcases haccU with hnone | ⟨qU', hqU', hacc'⟩
        · rw [hnone] at hqU; exact nomatch hqU
        · cases Option.some.inj (hqU.symm.trans hqU')
          exact ⟨qU0, qU, hinitU, hacc', hrun1⟩
      · simp only [heq, ↓reduceIte] at hUrec
        rcases hUrec with ⟨_, qF', hacc', hrun1⟩
        exact ⟨qU0, qF', hinitU, hacc', hrun1⟩
    exact ⟨u, hAccU, ⟨q0.2.2, qF.2.2, hinitEq, haccEq, hws ▸ hrunEq⟩, hLt⟩
  · rintro ⟨u, ⟨qU0, qUF, hinitU, haccU, hrunU⟩, ⟨qE0, qEF, hinitEq, haccEq, hrunEq⟩, hLt⟩
    have hUlen : u.length ≤ v.length := by rcases hLt with h | ⟨h, _⟩ <;> omega
    let cs : List (Option Γ) := (List.range v.length).map (fun t => u[t]?)
    have hzip : zipPair cs v = conv (pair2 u v) := by
      apply List.ext_getElem?
      intro t
      have hmax : maxLen (pair2 u v) = v.length := by rw [maxLen_pair2]; omega
      by_cases ht : t < v.length
      · dsimp only [zipPair]
        rw [List.getElem?_map, List.getElem?_range ht, conv, hmax, List.getElem?_map, List.getElem?_range ht]
        simp only [Option.map_some, Option.some.injEq]
        funext i; dsimp only [pair2]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceIte]; simp [cs, ht]
        · simp only [h0, ↓reduceIte]
      · rw [List.getElem?_eq_none (by simp [zipPair]; omega),
            List.getElem?_eq_none (by rw [conv_length, hmax]; omega)]
    rcases (llexDFA_accepts_conv ord u v).mpr hLt with ⟨qL0, qLF, hL0, hLF, hrunL⟩
    let qOpt : Option QU := if u.length = v.length then some qUF else none
    have hUrun' := (hrun_u v u qU0 qOpt hUlen).mpr (by
      by_cases heq : u.length = v.length
      · simp only [heq, ↓reduceIte]; exact ⟨qUF, by simp [qOpt, heq], hrunU⟩
      · simp only [heq, ↓reduceIte]; exact ⟨by simp [qOpt, heq], qUF, haccU, hrunU⟩)
    refine ⟨(qL0, some qU0, qE0), (qLF, qOpt, qEF), ⟨hL0, ⟨qU0, rfl, hinitU⟩, hinitEq⟩,
      ⟨hLF, ?_, haccEq⟩, (hlift v (qL0, some qU0, qE0) (qLF, qOpt, qEF)).mpr
        ⟨cs, by simp [cs], by rw [hzip]; exact hrunL, by rw [hzip]; exact hrunEq, hUrun'⟩⟩
    by_cases heq : u.length = v.length
    · right; exact ⟨qUF, by simp [qOpt, heq], haccU⟩
    · left; simp [qOpt, heq]

/-- Isomorphism between two relational structures over the same signature `(τ, arity)`. -/
structure StructIso {τ : Type u} {arity : τ → Nat} {U1 : Type v} {U2 : Type w}
    (S1 : RelStruct τ arity U1) (S2 : RelStruct τ arity U2) where
  toFun : U1 → U2
  invFun : U2 → U1
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_rel : ∀ (R : τ) (xs : Fin (arity R) → U1),
    S2.interp R (fun i => toFun (xs i)) ↔ S1.interp R xs

theorem StructIso.inj {τ : Type u} {arity : τ → Nat} {U1 : Type v} {U2 : Type w}
    {S1 : RelStruct τ arity U1} {S2 : RelStruct τ arity U2}
    (iso : StructIso S1 S2) : Function.Injective iso.toFun := fun x y h => by
  have := congrArg iso.invFun h; rw [iso.left_inv, iso.left_inv] at this; exact this

/-- **Full-Formula Isomorphism Invariance Theorem**:
    Any structure isomorphism preserves EVERY formula `φ` of the ENTIRE logic
    `FO[∃, ∃∞, ∃^ram, ∃^{>ℵ_0}, MOD]` (all quantifiers, arbitrary alternation depth)! -/
theorem structIso_eval_iff {τ : Type u} {arity : τ → Nat} {U1 : Type v} {U2 : Type w}
    {S1 : RelStruct τ arity U1} {S2 : RelStruct τ arity U2} (iso : StructIso S1 S2) :
    ∀ {k : Nat} (φ : Formula arity k) (env : Fin k → U1),
      φ.eval S1 env ↔ φ.eval S2 (fun i => iso.toFun (env i)) := by
  intro k φ
  induction φ with
  | bot => intro _; exact Iff.rfl
  | eq i j =>
    intro env; dsimp only [Formula.eval]
    exact ⟨fun h => congrArg iso.toFun h, fun h => iso.inj h⟩
  | rel R args =>
    intro env; exact (iso.map_rel R (fun l => env (args l))).symm
  | or φ ψ ih1 ih2 => intro env; exact or_congr (ih1 env) (ih2 env)
  | and φ ψ ih1 ih2 => intro env; exact and_congr (ih1 env) (ih2 env)
  | neg φ ih => intro env; exact not_congr (ih env)
  | @ex k φ ih =>
    intro env; dsimp only [Formula.eval]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨iso.toFun x, ?_⟩
      have hsn : snoc1 (fun i => iso.toFun (env i)) (iso.toFun x) = fun i => iso.toFun (snoc1 env x i) := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
      rw [hsn]; exact (ih (snoc1 env x)).mp hx
    · rintro ⟨y, hy⟩
      refine ⟨iso.invFun y, (ih (snoc1 env (iso.invFun y))).mpr ?_⟩
      have hsn : (fun i => iso.toFun (snoc1 env (iso.invFun y) i)) = snoc1 (fun i => iso.toFun (env i)) y := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h, iso.right_inv]
      rw [hsn]; exact hy
  | @exInf k φ ih =>
    intro env; dsimp only [Formula.eval]
    constructor
    · rintro ⟨u, hinj, hu⟩
      refine ⟨fun n => iso.toFun (u n), fun a b hab => hinj (iso.inj hab), fun n => ?_⟩
      have hsn : snoc1 (fun i => iso.toFun (env i)) (iso.toFun (u n)) = fun i => iso.toFun (snoc1 env (u n) i) := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
      dsimp only; rw [hsn]; exact (ih (snoc1 env (u n))).mp (hu n)
    · rintro ⟨v, hinj, hv⟩
      refine ⟨fun n => iso.invFun (v n), fun a b hab => hinj (by
          have := congrArg iso.toFun hab; rw [iso.right_inv, iso.right_inv] at this; exact this), fun n => ?_⟩
      apply (ih (snoc1 env (iso.invFun (v n)))).mpr
      have hsn : (fun i => iso.toFun (snoc1 env (iso.invFun (v n)) i)) = snoc1 (fun i => iso.toFun (env i)) (v n) := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h, iso.right_inv]
      rw [hsn]; exact hv n
  | @exRam k φ ih =>
    intro env; dsimp only [Formula.eval]
    constructor
    · rintro ⟨u, hinj, hcl⟩
      refine ⟨fun n => iso.toFun (u n), fun a b hab => hinj (iso.inj hab), fun i j hij => ?_⟩
      have hsn : snoc2 (fun l => iso.toFun (env l)) (iso.toFun (u i)) (iso.toFun (u j)) =
          fun l => iso.toFun (snoc2 env (u i) (u j) l) := by
        funext l; dsimp only [snoc2]; by_cases h1 : l.val < k; simp [h1]
        by_cases h2 : l.val = k <;> simp [h1, h2]
      dsimp only; rw [hsn]; exact (ih (snoc2 env (u i) (u j))).mp (hcl i j hij)
    · rintro ⟨v, hinj, hcl⟩
      refine ⟨fun n => iso.invFun (v n), fun a b hab => hinj (by
          have := congrArg iso.toFun hab; rw [iso.right_inv, iso.right_inv] at this; exact this), fun i j hij => ?_⟩
      apply (ih (snoc2 env (iso.invFun (v i)) (iso.invFun (v j)))).mpr
      have hsn : (fun l => iso.toFun (snoc2 env (iso.invFun (v i)) (iso.invFun (v j)) l)) =
          snoc2 (fun l => iso.toFun (env l)) (v i) (v j) := by
        funext l; dsimp only [snoc2]; by_cases h1 : l.val < k; simp [h1]
        by_cases h2 : l.val = k <;> simp [h1, h2, iso.right_inv]
      rw [hsn]; exact hcl i j hij
  | @exUnc k φ ih =>
    intro env; dsimp only [Formula.eval]
    constructor
    · intro hunc ⟨e, he⟩
      apply hunc
      refine ⟨fun n => (e n).map iso.invFun, fun x hx => ?_⟩
      have hsn : snoc1 (fun i => iso.toFun (env i)) (iso.toFun x) = fun i => iso.toFun (snoc1 env x i) := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
      rcases he (iso.toFun x) (by dsimp only; rw [hsn]; exact (ih (snoc1 env x)).mp hx) with ⟨n, hn⟩
      exact ⟨n, by dsimp only; rw [hn]; simp [iso.left_inv]⟩
    · intro hunc ⟨e, he⟩
      apply hunc
      refine ⟨fun n => (e n).map iso.toFun, fun y hy => ?_⟩
      have hsn : (fun i => iso.toFun (snoc1 env (iso.invFun y) i)) = snoc1 (fun i => iso.toFun (env i)) y := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h, iso.right_inv]
      rcases he (iso.invFun y) ((ih (snoc1 env (iso.invFun y))).mpr (by rw [hsn]; exact hy)) with ⟨n, hn⟩
      exact ⟨n, by dsimp only; rw [hn]; simp [iso.right_inv]⟩
  | @exMod k r p φ ih =>
    intro env; dsimp only [Formula.eval, ExistsMod]
    constructor
    · rintro ⟨hrp, hp2, L, hnd, hmem, hmod⟩
      refine ⟨hrp, hp2, L.map iso.toFun, ?_, fun y => ?_, by rw [List.length_map]; exact hmod⟩
      · clear hmem hmod
        induction L with
        | nil => exact List.nodup_nil
        | cons a rest ihL =>
          rw [List.map_cons, List.nodup_cons]
          rcases List.nodup_cons.mp hnd with ⟨hnm, hndR⟩
          refine ⟨fun hm => ?_, ihL hndR⟩
          rw [List.mem_map] at hm
          rcases hm with ⟨b, hb, heq⟩
          exact hnm (iso.inj heq ▸ hb)
      · have hsn : (fun i => iso.toFun (snoc1 env (iso.invFun y) i)) = snoc1 (fun i => iso.toFun (env i)) y := by
          funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h, iso.right_inv]
        constructor
        · intro hy
          rw [List.mem_map]
          refine ⟨iso.invFun y, (hmem (iso.invFun y)).mp ((ih _).mpr (by rw [hsn]; exact hy)), iso.right_inv y⟩
        · intro hy
          rw [List.mem_map] at hy
          rcases hy with ⟨x, hx, rfl⟩
          have hsn' : snoc1 (fun i => iso.toFun (env i)) (iso.toFun x) = fun i => iso.toFun (snoc1 env x i) := by
            funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
          rw [hsn']; exact (ih _).mp ((hmem x).mpr hx)
    · rintro ⟨hrp, hp2, L, hnd, hmem, hmod⟩
      refine ⟨hrp, hp2, L.map iso.invFun, ?_, fun x => ?_, by rw [List.length_map]; exact hmod⟩
      · clear hmem hmod
        induction L with
        | nil => exact List.nodup_nil
        | cons a rest ihL =>
          rw [List.map_cons, List.nodup_cons]
          rcases List.nodup_cons.mp hnd with ⟨hnm, hndR⟩
          refine ⟨fun hm => ?_, ihL hndR⟩
          rw [List.mem_map] at hm
          rcases hm with ⟨b, hb, heq⟩
          have hba : b = a := by have := congrArg iso.toFun heq; rw [iso.right_inv, iso.right_inv] at this; exact this
          exact hnm (hba ▸ hb)
      · have hsn : snoc1 (fun i => iso.toFun (env i)) (iso.toFun x) = fun i => iso.toFun (snoc1 env x i) := by
          funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
        constructor
        · intro hx
          rw [List.mem_map]
          refine ⟨iso.toFun x, (hmem (iso.toFun x)).mp (by rw [hsn]; exact (ih _).mp hx), iso.left_inv x⟩
        · intro hx
          rw [List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have hsn' : (fun i => iso.toFun (snoc1 env (iso.invFun y) i)) = snoc1 (fun i => iso.toFun (env i)) y := by
            funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h, iso.right_inv]
          exact (ih _).mpr (by rw [hsn']; exact (hmem y).mpr hy)

/-- A congruence relation `approx` on a structure `S : RelStruct τ arity U`. -/
structure StructCong {τ : Type u} {arity : τ → Nat} {U : Type v} (S : RelStruct τ arity U) where
  approx : U → U → Prop
  refl : ∀ x, approx x x
  symm : ∀ x y, approx x y → approx y x
  trans : ∀ x y z, approx x y → approx y z → approx x z
  compat : ∀ (R : τ) (xs ys : Fin (arity R) → U),
    (∀ i, approx (xs i) (ys i)) → (S.interp R xs ↔ S.interp R ys)

/-- Quotient relational structure `S / ≈`. -/
def quotientStruct {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) (C : StructCong S) :
    RelStruct τ arity (Quot C.approx) where
  nonempty := let ⟨x0⟩ := S.nonempty; ⟨Quot.mk C.approx x0⟩
  interp := fun R qs =>
    S.interp R (fun i => Classical.choose (Quot.exists_rep (qs i)))

theorem quotientStruct_interp_mk {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) (C : StructCong S) (R : τ) (xs : Fin (arity R) → U) :
    (quotientStruct S C).interp R (fun i => Quot.mk C.approx (xs i)) ↔ S.interp R xs := by
  dsimp only [quotientStruct]
  have hrel : ∀ i, C.approx (Classical.choose (Quot.exists_rep (Quot.mk C.approx (xs i)))) (xs i) := by
    intro i
    have hq : Quot.mk C.approx (Classical.choose (Quot.exists_rep (Quot.mk C.approx (xs i)))) =
        Quot.mk C.approx (xs i) := Classical.choose_spec (Quot.exists_rep (Quot.mk C.approx (xs i)))
    have hEqv : Equivalence C.approx := ⟨C.refl, fun h => C.symm _ _ h, fun h1 h2 => C.trans _ _ _ h1 h2⟩
    exact Quotient.exact (s := ⟨C.approx, hEqv⟩) hq
  exact C.compat R _ xs hrel

/-- **Corollary `cor:noninj` (Full-Formula Non-Injective Word Normalization)**:
    For ANY non-injective word-structure `S` over `U ⊆ Γ*` with congruence `C`, the set of
    `<_llex`-minimal representatives `L_rep := {w ∈ U | ∀ u ∈ U, u ≈ w → ¬ u <_llex w}`
    induces a structure canonically isomorphic to `S / ≈`, preserving EVERY formula of
    `FO[∃, ∃∞, ∃^ram, ∃^{>ℵ_0}, MOD]`! -/
theorem noninj_word_lrep_eval_iff {τ : Type u} {arity : τ → Nat} {Γ : Type v} [FinType Γ]
    (ord : StrictLinOrder Γ) (U : List Γ → Prop)
    (S : RelStruct τ arity {w : List Γ // U w}) (C : StructCong S) :
    let Lrep := {w : {w : List Γ // U w} // ∀ u : {w : List Γ // U w}, C.approx u w → ¬ LLexLt ord u.val w.val}
    have hNe : Nonempty Lrep := by
      rcases S.nonempty with ⟨w0⟩
      rcases llex_exists_unique_min ord (fun s => ∃ hU : U s, C.approx ⟨s, hU⟩ w0) ⟨w0.val, w0.2, C.refl w0⟩ with
        ⟨m, ⟨hUm, hmw0⟩, hmin, _⟩
      exact ⟨⟨⟨m, hUm⟩, fun u hu => hmin u.val ⟨u.2, C.trans u ⟨m, hUm⟩ w0 hu hmw0⟩⟩⟩
    let Srep : RelStruct τ arity Lrep :=
      { nonempty := hNe
        interp := fun R ws => S.interp R (fun i => (ws i).val) }
    ∀ {k : Nat} (φ : Formula arity k) (env : Fin k → Lrep),
      φ.eval Srep env ↔ φ.eval (quotientStruct S C) (fun i => Quot.mk C.approx (env i).val) := by
  intro Lrep hNe Srep
  have hEqv : Equivalence C.approx := ⟨C.refl, fun h => C.symm _ _ h, fun h1 h2 => C.trans _ _ _ h1 h2⟩
  -- Construct the exact bijection `Lrep ≃ Quot C.approx` via `llex_exists_unique_min`!
  have hrepOf : ∀ q : Quot C.approx, ∃ w : Lrep, Quot.mk C.approx w.val = q := by
    intro q
    rcases Quot.exists_rep q with ⟨x0, rfl⟩
    rcases llex_exists_unique_min ord (fun s => ∃ hU : U s, C.approx ⟨s, hU⟩ x0) ⟨x0.val, x0.2, C.refl x0⟩ with
      ⟨m, ⟨hUm, hmx0⟩, hmin, _⟩
    exact ⟨⟨⟨m, hUm⟩, fun u hu => hmin u.val ⟨u.2, C.trans u ⟨m, hUm⟩ x0 hu hmx0⟩⟩,
      Quot.sound hmx0⟩
  let iso : StructIso Srep (quotientStruct S C) :=
    { toFun := fun w => Quot.mk C.approx w.val
      invFun := fun q => Classical.choose (hrepOf q)
      left_inv := fun w => by
        let w' := Classical.choose (hrepOf (Quot.mk C.approx w.val))
        have hq : Quot.mk C.approx w'.val = Quot.mk C.approx w.val := Classical.choose_spec (hrepOf _)
        have hap : C.approx w'.val w.val := Quotient.exact (s := ⟨C.approx, hEqv⟩) hq
        apply Subtype.ext; apply Subtype.ext
        rcases llex_trichotomy ord w'.val.val w.val.val with h1 | h2 | h3
        · exact absurd h1 (w.2 w'.val hap)
        · exact h2
        · exact absurd h3 (w'.2 w.val (C.symm _ _ hap))
      right_inv := fun q => Classical.choose_spec (hrepOf q)
      map_rel := fun R ws => quotientStruct_interp_mk S C R (fun i => (ws i).val) }
  exact fun {k} φ env => structIso_eval_iff iso φ env

/-- Pure first-order formulas (only `⊥, =, R, ∨, ∧, ¬, ∃`; NO `∃∞, ∃^ram, ∃^{>ℵ_0}, MOD`). -/
def PureFO {τ : Type u} {arity : τ → Nat} : {k : Nat} → Formula arity k → Prop
  | _, .bot => True
  | _, .eq _ _ => True
  | _, .rel _ _ => True
  | _, .or φ ψ => PureFO φ ∧ PureFO ψ
  | _, .and φ ψ => PureFO φ ∧ PureFO ψ
  | _, .neg φ => PureFO φ
  | _, .ex φ => PureFO φ
  | _, .exInf _ => False
  | _, .exRam _ => False
  | _, .exUnc _ => False
  | _, .exMod _ _ _ => False

/-- Replace `x = y` by a designated binary relation symbol `eqSym` representing `≈`. -/
def replaceEqWithRel {τ : Type u} {arity : τ → Nat} (eqSym : τ) (hEqAr : arity eqSym = 2) :
    {k : Nat} → Formula arity k → Formula arity k
  | _, .bot => .bot
  | _, .eq i j => .rel eqSym (fun l => if l.val = 0 then i else j)
  | _, .rel R args => .rel R args
  | _, .or φ ψ => .or (replaceEqWithRel eqSym hEqAr φ) (replaceEqWithRel eqSym hEqAr ψ)
  | _, .and φ ψ => .and (replaceEqWithRel eqSym hEqAr φ) (replaceEqWithRel eqSym hEqAr ψ)
  | _, .neg φ => .neg (replaceEqWithRel eqSym hEqAr φ)
  | _, .ex φ => .ex (replaceEqWithRel eqSym hEqAr φ)
  | _, .exInf φ => .exInf (replaceEqWithRel eqSym hEqAr φ)
  | _, .exRam φ => .exRam (replaceEqWithRel eqSym hEqAr φ)
  | _, .exUnc φ => .exUnc (replaceEqWithRel eqSym hEqAr φ)
  | _, .exMod r p φ => .exMod r p (replaceEqWithRel eqSym hEqAr φ)

/-- **Pure-`FO` Congruence Quotient Theorem**:
    For pure `FO` (without `∃∞, ∃^ram, ∃^{>ℵ_0}, MOD`), evaluating `φ` on the quotient `S / ≈`
    is directly equivalent to replacing `=` by `≈` on `S` (no `L_rep` normalization needed!). -/
theorem noninj_fo_quotient_iff {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) (C : StructCong S) (eqSym : τ) (hEqAr : arity eqSym = 2)
    (hEqInterp : ∀ xs : Fin (arity eqSym) → U,
      S.interp eqSym xs ↔ C.approx (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩)) :
    ∀ {k : Nat} (φ : Formula arity k), PureFO φ →
      ∀ env : Fin k → U,
        (replaceEqWithRel eqSym hEqAr φ).eval S env ↔
        φ.eval (quotientStruct S C) (fun i => Quot.mk C.approx (env i)) := by
  have hEqv : Equivalence C.approx := ⟨C.refl, fun h => C.symm _ _ h, fun h1 h2 => C.trans _ _ _ h1 h2⟩
  intro k φ hFO
  induction φ with
  | bot => intro _; exact Iff.rfl
  | eq i j =>
    intro env
    dsimp only [replaceEqWithRel, Formula.eval]
    rw [hEqInterp]
    simp only [ite_true, Nat.one_ne_zero, ite_false]
    exact ⟨fun h => Quot.sound h, fun h => Quotient.exact (s := ⟨C.approx, hEqv⟩) h⟩
  | rel R args =>
    intro env
    exact (quotientStruct_interp_mk S C R (fun l => env (args l))).symm
  | or φ ψ ih1 ih2 => intro env; exact or_congr (ih1 hFO.1 env) (ih2 hFO.2 env)
  | and φ ψ ih1 ih2 => intro env; exact and_congr (ih1 hFO.1 env) (ih2 hFO.2 env)
  | neg φ ih => intro env; exact not_congr (ih hFO env)
  | @ex k φ ih =>
    intro env; dsimp only [replaceEqWithRel, Formula.eval]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨Quot.mk C.approx x, ?_⟩
      have hsn : snoc1 (fun i => Quot.mk C.approx (env i)) (Quot.mk C.approx x) =
          fun i => Quot.mk C.approx (snoc1 env x i) := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
      rw [hsn]; exact (ih hFO (snoc1 env x)).mp hx
    · rintro ⟨q, hq⟩
      rcases Quot.exists_rep q with ⟨x, rfl⟩
      refine ⟨x, (ih hFO (snoc1 env x)).mpr ?_⟩
      have hsn : (fun i => Quot.mk C.approx (snoc1 env x i)) =
          snoc1 (fun i => Quot.mk C.approx (env i)) (Quot.mk C.approx x) := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
      rw [hsn]; exact hq
  | exInf _ => exact nomatch hFO
  | exRam _ => exact nomatch hFO
  | exUnc _ => exact nomatch hFO
  | exMod _ _ _ => exact nomatch hFO

/-! ## 2. Dual-Carry Stockmeyer Exact Binary Arithmetic (`lem:stockmeyer`) & BGLZ Coverage -/

/-- Value of a fixed-width `N`-bit LSB-first binary word `u : Fin N → Bool`. -/
def finBitVal : {N : Nat} → (Fin N → Bool) → Nat
  | 0, _ => 0
  | N + 1, u => (if u ⟨0, Nat.zero_lt_succ N⟩ then 1 else 0) + 2 * finBitVal (fun i : Fin N => u i.succ)

theorem finBitVal_lt : ∀ {N : Nat} (u : Fin N → Bool), finBitVal u < 2 ^ N
  | 0, _ => Nat.zero_lt_succ 0
  | N + 1, u => by
    have ih := finBitVal_lt (fun i : Fin N => u i.succ)
    dsimp only [finBitVal]
    have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    cases u ⟨0, Nat.zero_lt_succ N⟩ <;> simp <;> omega

theorem finBitVal_allFalse : ∀ (N : Nat), finBitVal (fun _ : Fin N => false) = 0
  | 0 => rfl
  | N + 1 => by simp [finBitVal, finBitVal_allFalse N]

theorem finBitVal_allTrue : ∀ (N : Nat), finBitVal (fun _ : Fin N => true) + 1 = 2 ^ N
  | 0 => rfl
  | N + 1 => by
    have ih := finBitVal_allTrue N
    dsimp only [finBitVal]
    have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    simp; omega

/-- **Exact Equality/Disequality (`Eq_k` / `Neq_k` in Lemma `lem:stockmeyer`)**:
    Two `N`-bit words have equal values iff they agree at every bit position `i : Fin N`. -/
theorem finBitVal_inj : ∀ {N : Nat} (u v : Fin N → Bool), finBitVal u = finBitVal v ↔ u = v
  | 0, u, v => ⟨fun _ => funext fun i => absurd i.isLt (Nat.not_lt_zero _), fun _ => rfl⟩
  | N + 1, u, v => by
    constructor
    · intro heq
      dsimp only [finBitVal] at heq
      have h0 : u ⟨0, Nat.zero_lt_succ N⟩ = v ⟨0, Nat.zero_lt_succ N⟩ := by
        cases hu : u ⟨0, Nat.zero_lt_succ N⟩ <;> cases hv : v ⟨0, Nat.zero_lt_succ N⟩ <;>
          rw [hu, hv] at heq <;> simp at heq ⊢ <;> omega
      have htailVal : finBitVal (fun i : Fin N => u i.succ) = finBitVal (fun i : Fin N => v i.succ) := by
        rw [h0] at heq; cases v ⟨0, Nat.zero_lt_succ N⟩ <;> simp at heq <;> omega
      have htail := (finBitVal_inj (fun i : Fin N => u i.succ) (fun i : Fin N => v i.succ)).mp htailVal
      funext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun htail j
    · intro h; rw [h]

theorem stockmeyer_neq_iff {N : Nat} (u v : Fin N → Bool) :
    finBitVal u ≠ finBitVal v ↔ ∃ i : Fin N, u i ≠ v i := by
  rw [ne_eq, finBitVal_inj]
  constructor
  · intro hne
    exact Classical.byContradiction fun hall =>
      hne (funext fun i => Classical.byContradiction fun h => hall ⟨i, h⟩)
  · rintro ⟨i, hi⟩ heq; exact hi (congrFun heq i)

/-- Canonical `★_out` position `c` in `u`: bit `0` preceded only by `1`s. -/
def HasCanonOutCarry {N : Nat} (u : Fin N → Bool) (c : Fin N) : Prop :=
  u c = false ∧ ∀ j : Fin N, j.val < c.val → u j = true

/-- Canonical `★_in` position `c` in `v`: bit `1` preceded only by `0`s. -/
def HasCanonInCarry {N : Nat} (v : Fin N → Bool) (c : Fin N) : Prop :=
  v c = true ∧ ∀ j : Fin N, j.val < c.val → v j = false

/-- Uniqueness of `★_out` carry position (when not all-`1`). -/
theorem hasCanonOutCarry_unique {N : Nat} (u : Fin N → Bool) {c1 c2 : Fin N}
    (h1 : HasCanonOutCarry u c1) (h2 : HasCanonOutCarry u c2) : c1 = c2 := by
  rcases Nat.lt_trichotomy c1.val c2.val with hlt | heq | hgt
  · have := h2.2 c1 hlt; rw [h1.1] at this; exact nomatch this
  · exact Fin.ext heq
  · have := h1.2 c2 hgt; rw [h2.1] at this; exact nomatch this

/-- **Dual-Carry Non-Overflow Successor Equivalence (`BadSucc_k` in Lemma `lem:stockmeyer`)**:
    `val(v) = val(u) + 1` iff there exists a matching carry position `c = c_1 = c_2` such that
    `c` is `★_out` in `u`, `c` is `★_in` in `v`, and every bit strictly above `c` agrees! -/
theorem stockmeyer_succ_iff : ∀ {N : Nat} (u v : Fin N → Bool),
    finBitVal v = finBitVal u + 1 ↔
      ∃ c : Fin N, HasCanonOutCarry u c ∧ HasCanonInCarry v c ∧
        ∀ j : Fin N, c.val < j.val → u j = v j
  | 0, u, v => by
    constructor
    · intro h; simp [finBitVal] at h
    · rintro ⟨c, _⟩; exact absurd c.isLt (Nat.not_lt_zero _)
  | N + 1, u, v => by
    let u' : Fin N → Bool := fun i => u i.succ
    let v' : Fin N → Bool := fun i => v i.succ
    constructor
    · intro heq
      dsimp only [finBitVal] at heq
      cases hu0 : u ⟨0, Nat.zero_lt_succ N⟩ with
      | false =>
        cases hv0 : v ⟨0, Nat.zero_lt_succ N⟩ with
        | false => rw [hu0, hv0] at heq; simp at heq; omega
        | true =>
          rw [hu0, hv0] at heq; simp at heq
          have htail : u' = v' := (finBitVal_inj u' v').mp (by dsimp only [u', v']; omega)
          refine ⟨⟨0, Nat.zero_lt_succ N⟩, ⟨hu0, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
            ⟨hv0, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun j hj => ?_⟩
          cases j using Fin.cases with
          | zero => exact absurd hj (Nat.lt_irrefl 0)
          | succ j' => exact congrFun htail j'
      | true =>
        cases hv0 : v ⟨0, Nat.zero_lt_succ N⟩ with
        | true => rw [hu0, hv0] at heq; simp at heq; omega
        | false =>
          rw [hu0, hv0] at heq; simp at heq
          have htailVal : finBitVal v' = finBitVal u' + 1 := by dsimp only [u', v']; omega
          rcases (stockmeyer_succ_iff u' v').mp htailVal with ⟨c', hcOut, hcIn, habove⟩
          refine ⟨c'.succ, ⟨hcOut.1, fun j hj => ?_⟩, ⟨hcIn.1, fun j hj => ?_⟩, fun j hj => ?_⟩
          · cases j using Fin.cases with
            | zero => exact hu0
            | succ j' => exact hcOut.2 j' (Nat.lt_of_succ_lt_succ hj)
          · cases j using Fin.cases with
            | zero => exact hv0
            | succ j' => exact hcIn.2 j' (Nat.lt_of_succ_lt_succ hj)
          · cases j using Fin.cases with
            | zero => exact absurd hj (Nat.not_lt_zero _)
            | succ j' => exact habove j' (Nat.lt_of_succ_lt_succ hj)
    · rintro ⟨c, ⟨hcu, hpreU⟩, ⟨hcv, hpreV⟩, habove⟩
      cases c using Fin.cases with
      | zero =>
        have htail : u' = v' := funext fun j => habove j.succ (Nat.zero_lt_succ _)
        dsimp only [finBitVal]
        have hu0 : u ⟨0, Nat.zero_lt_succ N⟩ = false := hcu
        have hv0 : v ⟨0, Nat.zero_lt_succ N⟩ = true := hcv
        rw [hu0, hv0]
        have hval : finBitVal u' = finBitVal v' := congrArg finBitVal htail
        dsimp only [u', v'] at hval
        simp [hval]; omega
      | succ c' =>
        have hu0 : u ⟨0, Nat.zero_lt_succ N⟩ = true := hpreU ⟨0, Nat.zero_lt_succ N⟩ (Nat.zero_lt_succ _)
        have hv0 : v ⟨0, Nat.zero_lt_succ N⟩ = false := hpreV ⟨0, Nat.zero_lt_succ N⟩ (Nat.zero_lt_succ _)
        have htailVal : finBitVal v' = finBitVal u' + 1 :=
          (stockmeyer_succ_iff u' v').mpr ⟨c',
            ⟨hcu, fun j hj => hpreU j.succ (Nat.succ_lt_succ hj)⟩,
            ⟨hcv, fun j hj => hpreV j.succ (Nat.succ_lt_succ hj)⟩,
            fun j hj => habove j.succ (Nat.succ_lt_succ hj)⟩
        dsimp only [finBitVal]
        rw [hu0, hv0]
        dsimp only [u', v'] at htailVal
        simp; omega

/-- **Dual-Carry Modular Successor Equivalence (`BadSucc^mod_k` in Lemma `lem:stockmeyer`)**:
    `val(v) = (val(u) + 1) mod 2^N` iff either non-overflow dual-carry successor holds OR
    wrap-around (`u` is all-`1` and `v` is all-`0`) holds! -/
theorem stockmeyer_modSucc_iff {N : Nat} (u v : Fin N → Bool) :
    finBitVal v = (finBitVal u + 1) % 2 ^ N ↔
      (∃ c : Fin N, HasCanonOutCarry u c ∧ HasCanonInCarry v c ∧
        ∀ j : Fin N, c.val < j.val → u j = v j) ∨
      ((∀ j : Fin N, u j = true) ∧ (∀ j : Fin N, v j = false)) := by
  have huLt := finBitVal_lt u
  have hvLt := finBitVal_lt v
  have hallTrueIff : finBitVal u + 1 = 2 ^ N ↔ ∀ j : Fin N, u j = true := by
    constructor
    · intro h
      have hEq : finBitVal u = finBitVal (fun _ : Fin N => true) := by
        have := finBitVal_allTrue N; omega
      have huEq := (finBitVal_inj u (fun _ => true)).mp hEq
      intro j; exact congrFun huEq j
    · intro h
      have huEq : u = fun _ => true := funext h
      rw [huEq]; exact finBitVal_allTrue N
  have hallFalseIff : finBitVal v = 0 ↔ ∀ j : Fin N, v j = false := by
    constructor
    · intro h
      have hEq : finBitVal v = finBitVal (fun _ : Fin N => false) := by rw [h, finBitVal_allFalse]
      have hvEq := (finBitVal_inj v (fun _ => false)).mp hEq
      intro j; exact congrFun hvEq j
    · intro h
      have hvEq : v = fun _ => false := funext h
      rw [hvEq]; exact finBitVal_allFalse N
  by_cases hwrap : finBitVal u + 1 = 2 ^ N
  · rw [hwrap, Nat.mod_self, hallFalseIff]
    constructor
    · intro hv0; exact Or.inr ⟨hallTrueIff.mp hwrap, hv0⟩
    · rintro (⟨c, ⟨hcu, _⟩, _⟩ | ⟨_, hv0⟩)
      · have := hallTrueIff.mp hwrap c; rw [hcu] at this; exact nomatch this
      · exact hv0
  · have hlt : finBitVal u + 1 < 2 ^ N := by omega
    rw [Nat.mod_eq_of_lt hlt, stockmeyer_succ_iff]
    constructor
    · exact Or.inl
    · rintro (h | ⟨hu1, _⟩)
      · exact h
      · exact absurd (hallTrueIff.mpr hu1) hwrap

/-- **BGLZ Right-Turn Modular Counter Coverage (`thm:tree-ramsey`)**:
    In a decorated-tree clique `(t_0, t_1, ..., t_{N})` with frontier chain `v_1, ..., v_N`
    where each witness `z_{k-1, N}` starts at `0` at `v_k` and increments `mod N` on each of the
    `N - k` right turns to `v_N`, varying `k ∈ {1, ..., N}` covers every address `a < N`! -/
theorem bglz_counter_coverage (N : Nat) (_hN : 0 < N) :
    ∀ a : Nat, a < N → ∃ k : Nat, 1 ≤ k ∧ k ≤ N ∧ (N - k) % N = a := by
  intro a ha
  refine ⟨N - a, by omega, by omega, ?_⟩
  have hsub : N - (N - a) = a := by omega
  rw [hsub, Nat.mod_eq_of_lt ha]

/-! ## 3. Full-Formula Padding Transfers (`S^∞` and `S^{𝔠}`) -/

/-- Padding structure `S × C` ignoring the padding coordinate `C` on every relation `R`. -/
def padStruct {τ : Type u} {arity : τ → Nat} {U : Type v} {C : Type w}
    (S : RelStruct τ arity U) (hC : Nonempty C) : RelStruct τ arity (U × C) where
  nonempty := let ⟨u0⟩ := S.nonempty; let ⟨c0⟩ := hC; ⟨(u0, c0)⟩
  interp := fun R xs => S.interp R (fun i => (xs i).1)

/-- Equality-free formulas (no `.eq` atoms). -/
def EqFree {τ : Type u} {arity : τ → Nat} : {k : Nat} → Formula arity k → Prop
  | _, .bot => True
  | _, .eq _ _ => False
  | _, .rel _ _ => True
  | _, .or φ ψ => EqFree φ ∧ EqFree ψ
  | _, .and φ ψ => EqFree φ ∧ EqFree ψ
  | _, .neg φ => EqFree φ
  | _, .ex φ => EqFree φ
  | _, .exInf φ => EqFree φ
  | _, .exRam φ => EqFree φ
  | _, .exUnc φ => EqFree φ
  | _, .exMod _ _ φ => EqFree φ

/-- Replace every `∃` by `∃∞` (for `S^∞` padding transfer). -/
def replaceExWithInf {τ : Type u} {arity : τ → Nat} : {k : Nat} → Formula arity k → Formula arity k
  | _, .bot => .bot
  | _, .eq i j => .eq i j
  | _, .rel R args => .rel R args
  | _, .or φ ψ => .or (replaceExWithInf φ) (replaceExWithInf ψ)
  | _, .and φ ψ => .and (replaceExWithInf φ) (replaceExWithInf ψ)
  | _, .neg φ => .neg (replaceExWithInf φ)
  | _, .ex φ => .exInf (replaceExWithInf φ)
  | _, .exInf φ => .exInf (replaceExWithInf φ)
  | _, .exRam φ => .exRam (replaceExWithInf φ)
  | _, .exUnc φ => .exUnc (replaceExWithInf φ)
  | _, .exMod r p φ => .exMod r p (replaceExWithInf φ)

/-- Replace every `∃` by `∃^{>ℵ_0}` (for `S^{𝔠}` padding transfer). -/
def replaceExWithUnc {τ : Type u} {arity : τ → Nat} : {k : Nat} → Formula arity k → Formula arity k
  | _, .bot => .bot
  | _, .eq i j => .eq i j
  | _, .rel R args => .rel R args
  | _, .or φ ψ => .or (replaceExWithUnc φ) (replaceExWithUnc ψ)
  | _, .and φ ψ => .and (replaceExWithUnc φ) (replaceExWithUnc ψ)
  | _, .neg φ => .neg (replaceExWithUnc φ)
  | _, .ex φ => .exUnc (replaceExWithUnc φ)
  | _, .exInf φ => .exInf (replaceExWithUnc φ)
  | _, .exRam φ => .exRam (replaceExWithUnc φ)
  | _, .exUnc φ => .exUnc (replaceExWithUnc φ)
  | _, .exMod r p φ => .exMod r p (replaceExWithUnc φ)

/-- Replace every `∃` by dummy `∃^ram` (`∃^ram x, x' : φ(x)` with unused `x'`, weakening `φ` by 1 variable). -/
def replaceExWithDummyRam {τ : Type u} {arity : τ → Nat} : {k : Nat} → Formula arity k → Formula arity k
  | _, .bot => .bot
  | _, .eq i j => .eq i j
  | _, .rel R args => .rel R args
  | _, .or φ ψ => .or (replaceExWithDummyRam φ) (replaceExWithDummyRam ψ)
  | _, .and φ ψ => .and (replaceExWithDummyRam φ) (replaceExWithDummyRam ψ)
  | _, .neg φ => .neg (replaceExWithDummyRam φ)
  | k, .ex φ => .exRam ((replaceExWithDummyRam φ).mapVars (wkLeft (k + 1) 1))
  | _, .exInf φ => .exInf (replaceExWithDummyRam φ)
  | _, .exRam φ => .exRam (replaceExWithDummyRam φ)
  | _, .exUnc φ => .exUnc (replaceExWithDummyRam φ)
  | _, .exMod r p φ => .exMod r p (replaceExWithDummyRam φ)

/-- **Full-Formula `S^∞` Padding Transfer (`thm:tree-fo`, `thm:tree-mod`, `thm:omega-main`)**:
    For ANY infinite padding set `C` and ANY equality-free pure `FO` formula `φ`,
    replacing every `∃` with `∃∞` on `S × C` evaluates identically to `φ` on `S`! -/
theorem pad_eqFree_inf_iff {τ : Type u} {arity : τ → Nat} {U : Type v} {C : Type w}
    (S : RelStruct τ arity U) (hInfC : InfiniteUniverse C) :
    have hC : Nonempty C := let ⟨f, _⟩ := hInfC; ⟨f 0⟩
    ∀ {k : Nat} (φ : Formula arity k), EqFree φ → PureFO φ →
      ∀ env : Fin k → U × C,
        (replaceExWithInf φ).eval (padStruct S hC) env ↔ φ.eval S (fun i => (env i).1) := by
  intro hC k φ hEqF hFO
  induction φ with
  | bot => intro _; exact Iff.rfl
  | eq _ _ => exact nomatch hEqF
  | rel _ _ => intro _; exact Iff.rfl
  | or _ _ ih1 ih2 => intro env; exact or_congr (ih1 hEqF.1 hFO.1 env) (ih2 hEqF.2 hFO.2 env)
  | and _ _ ih1 ih2 => intro env; exact and_congr (ih1 hEqF.1 hFO.1 env) (ih2 hEqF.2 hFO.2 env)
  | neg _ ih => intro env; exact not_congr (ih hEqF hFO env)
  | @ex k φ ih =>
    intro env; dsimp only [replaceExWithInf, Formula.eval]
    constructor
    · rintro ⟨u, _, hu⟩
      refine ⟨(u 0).1, ?_⟩
      have h0 := (ih hEqF hFO (snoc1 env (u 0))).mp (hu 0)
      have hsn : (fun i : Fin (k + 1) => (snoc1 env (u 0) i).1) = snoc1 (fun i => (env i).1) (u 0).1 := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
      rwa [hsn] at h0
    · rintro ⟨x, hx⟩
      rcases hInfC with ⟨f, hfinj⟩
      refine ⟨fun n => (x, f n), fun a b hab => hfinj (congrArg Prod.snd hab), fun n => ?_⟩
      apply (ih hEqF hFO (snoc1 env (x, f n))).mpr
      have hsn : (fun i : Fin (k + 1) => (snoc1 env (x, f n) i).1) = snoc1 (fun i => (env i).1) x := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
      rw [hsn]; exact hx
  | exInf _ => exact nomatch hFO
  | exRam _ => exact nomatch hFO
  | exUnc _ => exact nomatch hFO
  | exMod _ _ _ => exact nomatch hFO

/-- **Full-Formula `S^{𝔠}` Padding Transfer (`thm:omega-main`)**:
    For ANY uncountable padding set `C` (e.g. `{0,1}^ω`) and ANY equality-free pure `FO` formula `φ`,
    replacing every `∃` with `∃^{>ℵ_0}` on `S × C` evaluates identically to `φ` on `S`! -/
theorem pad_eqFree_unc_iff {τ : Type u} {arity : τ → Nat} {U : Type v} {C : Type w}
    (S : RelStruct τ arity U) (hUncC : HasTier C .uncnt) :
    have hC : Nonempty C := by
      apply Classical.byContradiction; intro hEmpty
      apply hUncC; refine ⟨fun _ => none, fun c _ => absurd ⟨c⟩ hEmpty⟩
    ∀ {k : Nat} (φ : Formula arity k), EqFree φ → PureFO φ →
      ∀ env : Fin k → U × C,
        (replaceExWithUnc φ).eval (padStruct S hC) env ↔ φ.eval S (fun i => (env i).1) := by
  intro hC k φ hEqF hFO
  induction φ with
  | bot => intro _; exact Iff.rfl
  | eq _ _ => exact nomatch hEqF
  | rel _ _ => intro _; exact Iff.rfl
  | or _ _ ih1 ih2 => intro env; exact or_congr (ih1 hEqF.1 hFO.1 env) (ih2 hEqF.2 hFO.2 env)
  | and _ _ ih1 ih2 => intro env; exact and_congr (ih1 hEqF.1 hFO.1 env) (ih2 hEqF.2 hFO.2 env)
  | neg _ ih => intro env; exact not_congr (ih hEqF hFO env)
  | @ex k φ ih =>
    intro env; dsimp only [replaceExWithUnc, Formula.eval]
    constructor
    · intro hunc
      have hne : ∃ p : U × C, (replaceExWithUnc φ).eval (padStruct S hC) (snoc1 env p) :=
        Classical.byContradiction fun hnone =>
          hunc ⟨fun _ => none, fun p hp => absurd ⟨p, hp⟩ hnone⟩
      rcases hne with ⟨p, hp⟩
      refine ⟨p.1, ?_⟩
      have h0 := (ih hEqF hFO (snoc1 env p)).mp hp
      have hsn : (fun i : Fin (k + 1) => (snoc1 env p i).1) = snoc1 (fun i => (env i).1) p.1 := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
      rwa [hsn] at h0
    · rintro ⟨x, hx⟩ ⟨e, he⟩
      apply hUncC
      refine ⟨fun n => (e n).map Prod.snd, fun c _ => ?_⟩
      have hsn : (fun i : Fin (k + 1) => (snoc1 env (x, c) i).1) = snoc1 (fun i => (env i).1) x := by
        funext i; dsimp only [snoc1]; by_cases h : i.val < k <;> simp [h]
      rcases he (x, c) ((ih hEqF hFO (snoc1 env (x, c))).mpr (by rw [hsn]; exact hx)) with ⟨n, hn⟩
      exact ⟨n, by dsimp only; rw [hn]; rfl⟩
  | exInf _ => exact nomatch hFO
  | exRam _ => exact nomatch hFO
  | exUnc _ => exact nomatch hFO
  | exMod _ _ _ => exact nomatch hFO

/-- Predicate asserting a formula uses only `{∃, ∃^ram}` (equality-free) AND every `.exRam body`
    subformula is strictly irreflexive in `S` (`∀ e x, ¬ body.eval S (snoc2 e x x)`). -/
def IrreflRamseyFO {τ : Type u} {arity : τ → Nat} {U : Type v} (S : RelStruct τ arity U) :
    {k : Nat} → Formula arity k → Prop
  | _, .bot => True
  | _, .eq _ _ => False
  | _, .rel _ _ => True
  | _, .or φ ψ => IrreflRamseyFO S φ ∧ IrreflRamseyFO S ψ
  | _, .and φ ψ => IrreflRamseyFO S φ ∧ IrreflRamseyFO S ψ
  | _, .neg φ => IrreflRamseyFO S φ
  | _, .ex φ => IrreflRamseyFO S φ
  | _, .exRam φ => IrreflRamseyFO S φ ∧ ∀ env x, ¬ φ.eval S (snoc2 env x x)
  | _, .exInf _ => False
  | _, .exUnc _ => False
  | _, .exMod _ _ _ => False

/-- **Unified Full-Formula Strictly-Irreflexive Ramsey Padding Theorem (`thm:tree-ramsey` & `thm:omega-ramsey`)**:
    For ANY infinite padding set `C` (e.g. `ℕ` for `S^∞` in `thm:tree-ramsey` or `{0,1}^ω` for `S^{𝔠}`
    in `thm:omega-ramsey`) and ANY equality-free `FO[∃, ∃^ram]` formula `φ` whose every `∃^ram`
    subformula is strictly irreflexive in `S`, replacing every `∃` by dummy `∃^ram` on `S × C`
    preserves truth **at arbitrary alternation depth** (converting `Σ_n[∃, ∃^ram]` to pure `Σ_n[∃^ram]`)! -/
theorem pad_irreflRamsey_iff {τ : Type u} {arity : τ → Nat} {U : Type v} {C : Type w}
    (S : RelStruct τ arity U) (hInfC : InfiniteUniverse C) :
    have hC : Nonempty C := let ⟨f, _⟩ := hInfC; ⟨f 0⟩
    ∀ {k : Nat} (φ : Formula arity k), IrreflRamseyFO S φ →
      ∀ env : Fin k → U × C,
        (replaceExWithDummyRam φ).eval (padStruct S hC) env ↔ φ.eval S (fun i => (env i).1) := by
  intro hC k φ hIR
  induction φ with
  | bot => intro _; exact Iff.rfl
  | eq _ _ => exact nomatch hIR
  | rel _ _ => intro _; exact Iff.rfl
  | or _ _ ih1 ih2 => intro env; exact or_congr (ih1 hIR.1 env) (ih2 hIR.2 env)
  | and _ _ ih1 ih2 => intro env; exact and_congr (ih1 hIR.1 env) (ih2 hIR.2 env)
  | neg _ ih => intro env; exact not_congr (ih hIR env)
  | @ex k φ ih =>
    intro env; dsimp only [replaceExWithDummyRam, Formula.eval]
    have hwk : ∀ (p q : U × C),
        ((replaceExWithDummyRam φ).mapVars (wkLeft (k + 1) 1)).eval (padStruct S hC) (snoc2 env p q) ↔
        φ.eval S (snoc1 (fun i => (env i).1) p.1) := fun p q => by
      rw [Formula.eval_mapVars, ih hIR]
      have hsn : (fun i : Fin (k + 1) => (snoc2 env p q (wkLeft (k + 1) 1 i)).1) =
          snoc1 (fun i => (env i).1) p.1 := by
        funext i; dsimp only [snoc2, snoc1, wkLeft]
        by_cases h1 : i.val < k
        · simp [h1]
        · have heq : i.val = k := by have := i.isLt; omega
          simp [heq]
      rw [hsn]
    constructor
    · rintro ⟨u, _, hcl⟩
      exact ⟨(u 0).1, (hwk (u 0) (u 1)).mp (hcl 0 1 (Nat.lt_succ_self 0))⟩
    · rintro ⟨x, hx⟩
      rcases hInfC with ⟨f, hfinj⟩
      refine ⟨fun n => (x, f n), fun a b hab => hfinj (congrArg Prod.snd hab),
        fun i j _ => (hwk (x, f i) (x, f j)).mpr hx⟩
  | @exRam k φ ih =>
    intro env; dsimp only [replaceExWithDummyRam, Formula.eval]
    have hpair : ∀ (p q : U × C),
        (replaceExWithDummyRam φ).eval (padStruct S hC) (snoc2 env p q) ↔
        φ.eval S (snoc2 (fun i => (env i).1) p.1 q.1) := fun p q => by
      rw [ih hIR.1]
      have hsn : (fun i : Fin (k + 2) => (snoc2 env p q i).1) = snoc2 (fun i => (env i).1) p.1 q.1 := by
        funext i; dsimp only [snoc2]; by_cases h1 : i.val < k; simp [h1]
        by_cases h2 : i.val = k <;> simp [h1, h2]
      rw [hsn]
    constructor
    · rintro ⟨u, _, hcl⟩
      -- Strict irreflexivity of `φ` in `S` forces `fun n => (u n).1` to be INJECTIVE in `S`!
      have hinj1 : Function.Injective (fun n => (u n).1) := by
        intro i j hij
        dsimp only at hij
        rcases Nat.lt_trichotomy i j with hlt | heq | hgt
        · have h := (hpair (u i) (u j)).mp (hcl i j hlt)
          rw [hij] at h; exact absurd h (hIR.2 _ _)
        · exact heq
        · have h := (hpair (u j) (u i)).mp (hcl j i hgt)
          rw [← hij] at h; exact absurd h (hIR.2 _ _)
      exact ⟨fun n => (u n).1, hinj1, fun i j hij => (hpair (u i) (u j)).mp (hcl i j hij)⟩
    · rintro ⟨u, hinj, hcl⟩
      rcases hC with ⟨c0⟩
      exact ⟨fun n => (u n, c0), fun a b hab => hinj (congrArg Prod.fst hab),
        fun i j hij => (hpair (u i, c0) (u j, c0)).mpr (hcl i j hij)⟩
  | exInf _ => exact nomatch hIR
  | exUnc _ => exact nomatch hIR
  | exMod _ _ _ => exact nomatch hIR

/-! ## 4. BPT16 Depth-4 Minsky `Same` / `Inc` Arithmetic (`thm:omega-ramsey`) -/

/-- A sequence `f : Nat → Nat` is almost constant with eventual value `c`. -/
def AlmostConstVal (f : Nat → Nat) (c : Nat) : Prop :=
  ∃ N : Nat, ∀ k ≥ N, f k = c

/-- A sequence `f : Nat → Nat` is almost constant (has some eventual value). -/
def AlmostConst (f : Nat → Nat) : Prop :=
  ∃ c : Nat, AlmostConstVal f c

/-- Uniqueness of the eventual limit of an almost-constant sequence. -/
theorem almostConstVal_unique {f : Nat → Nat} {c1 c2 : Nat}
    (h1 : AlmostConstVal f c1) (h2 : AlmostConstVal f c2) : c1 = c2 := by
  rcases h1 with ⟨N1, hN1⟩
  rcases h2 with ⟨N2, hN2⟩
  have hM1 := hN1 (max N1 N2) (Nat.le_max_left N1 N2)
  have hM2 := hN2 (max N1 N2) (Nat.le_max_right N1 N2)
  exact hM1.symm.trans hM2

/-- Interleaving two sequences `a, b : Nat → Nat` (representing disjoint union `A ∪ B` of slices). -/
def interleave (a b : Nat → Nat) (n : Nat) : Nat :=
  if n % 2 = 0 then a (n / 2) else b (n / 2)

/-- **`Same(A, B) := AlmostConst(A ∪ B)` Exact Semantics (`thm:omega-ramsey`)**:
    Given almost-constant sequences `a → c_a` and `b → c_b`, their interleaving is almost constant
    if and only if `c_a = c_b`! -/
theorem same_iff_almostConst_interleave {a b : Nat → Nat} {ca cb : Nat}
    (ha : AlmostConstVal a ca) (hb : AlmostConstVal b cb) :
    AlmostConst (interleave a b) ↔ ca = cb := by
  rcases ha with ⟨Na, hNa⟩
  rcases hb with ⟨Nb, hNb⟩
  constructor
  · rintro ⟨c, Nc, hNc⟩
    let k := max (max Na Nb) Nc
    have heven : interleave a b (2 * k) = c := hNc (2 * k) (by omega)
    have hodd : interleave a b (2 * k + 1) = c := hNc (2 * k + 1) (by omega)
    dsimp only [interleave] at heven hodd
    have hmod0 : (2 * k) % 2 = 0 := by omega
    have hmod1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv0 : (2 * k) / 2 = k := by omega
    have hdiv1 : (2 * k + 1) / 2 = k := by omega
    simp only [hmod0, ↓reduceIte] at heven; rw [hdiv0, hNa k (by omega)] at heven
    simp only [hmod1, ↓reduceIte] at hodd; rw [hdiv1, hNb k (by omega)] at hodd
    exact heven.trans hodd.symm
  · rintro rfl
    refine ⟨ca, 2 * max Na Nb, fun n hn => ?_⟩
    dsimp only [interleave]
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]; exact hNa (n / 2) (by omega)
    · simp only [h, ↓reduceIte]; exact hNb (n / 2) (by omega)

/-- **`Inc(A, B) := R_{deg ≥ 2}^{cofin}(B) ∧ AlmostConst(A ∪ B^{-1})` Exact Semantics (`thm:omega-ramsey`)**:
    Given almost-constant degree sequences `a → c_a` and `b → c_b` (with `c_a ≥ 1`, encoding counter
    values `c_a - 1` and `c_b - 1`), `B` has cofinally degree `≥ 2` and `A ∪ B^{-1}` is almost constant
    if and only if `c_b = c_a + 1`! -/
theorem inc_iff_cofinGe2_almostConst {a b : Nat → Nat} {ca cb : Nat}
    (ha : AlmostConstVal a ca) (hb : AlmostConstVal b cb) (hca : 1 ≤ ca) :
    ((∃ N, ∀ k ≥ N, 2 ≤ b k) ∧ AlmostConst (interleave a (fun k => b k - 1))) ↔ cb = ca + 1 := by
  have hbSub : AlmostConstVal (fun k => b k - 1) (cb - 1) := by
    rcases hb with ⟨Nb, hNb⟩
    exact ⟨Nb, fun k hk => by dsimp only; rw [hNb k hk]⟩
  rw [same_iff_almostConst_interleave ha hbSub]
  constructor
  · rintro ⟨⟨N2, hN2⟩, heq⟩
    rcases hb with ⟨Nb, hNb⟩
    have hge2 : 2 ≤ cb := by
      have := hN2 (max N2 Nb) (Nat.le_max_left _ _)
      rw [hNb (max N2 Nb) (Nat.le_max_right _ _)] at this; exact this
    omega
  · intro heq
    rcases hb with ⟨Nb, hNb⟩
    exact ⟨⟨Nb, fun k hk => by rw [hNb k hk]; omega⟩, by omega⟩

/-- Counter operations of a 2-counter Minsky machine. -/
inductive MinskyOp where
  | inc1 | dec1 | zero1 | inc2 | dec2 | zero2
  deriving DecidableEq

/-- Exact Minsky transition step on encoded counter values `(v1, v2) → (v1', v2')`. -/
def MinskyOp.Step : MinskyOp → Nat × Nat → Nat × Nat → Prop
  | .inc1,  (v1, v2), (v1', v2') => v1' = v1 + 1 ∧ v2' = v2
  | .dec1,  (v1, v2), (v1', v2') => v1 = v1' + 1 ∧ v2' = v2
  | .zero1, (v1, v2), (v1', v2') => v1 = 0 ∧ v1' = 0 ∧ v2' = v2
  | .inc2,  (v1, v2), (v1', v2') => v2' = v2 + 1 ∧ v1' = v1
  | .dec2,  (v1, v2), (v1', v2') => v2 = v2' + 1 ∧ v1' = v1
  | .zero2, (v1, v2), (v1', v2') => v2 = 0 ∧ v2' = 0 ∧ v1' = v1

/-- BPT16 degree-slice transition check for operation `op` on four almost-constant degree sequences
    `(X1, X2, Y1, Y2)` (encoding counter values `deg - 1`). -/
def BPTCheckOp (op : MinskyOp) (X1 X2 Y1 Y2 : Nat → Nat) : Prop :=
  match op with
  | .inc1  => ((∃ N, ∀ k ≥ N, 2 ≤ Y1 k) ∧ AlmostConst (interleave X1 (fun k => Y1 k - 1))) ∧
               AlmostConst (interleave X2 Y2)
  | .dec1  => ((∃ N, ∀ k ≥ N, 2 ≤ X1 k) ∧ AlmostConst (interleave Y1 (fun k => X1 k - 1))) ∧
               AlmostConst (interleave X2 Y2)
  | .zero1 => (∃ N, ∀ k ≥ N, X1 k = 1) ∧ (∃ N, ∀ k ≥ N, Y1 k = 1) ∧
               AlmostConst (interleave X2 Y2)
  | .inc2  => ((∃ N, ∀ k ≥ N, 2 ≤ Y2 k) ∧ AlmostConst (interleave X2 (fun k => Y2 k - 1))) ∧
               AlmostConst (interleave X1 Y1)
  | .dec2  => ((∃ N, ∀ k ≥ N, 2 ≤ X2 k) ∧ AlmostConst (interleave Y2 (fun k => X2 k - 1))) ∧
               AlmostConst (interleave X1 Y1)
  | .zero2 => (∃ N, ∀ k ≥ N, X2 k = 1) ∧ (∃ N, ∀ k ≥ N, Y2 k = 1) ∧
               AlmostConst (interleave X1 Y1)

/-- **Exact Minsky Step Soundness & Completeness (`thm:omega-ramsey`)**:
    For any four almost-constant degree sequences `X1 → c1, X2 → c2, Y1 → d1, Y2 → d2` with all
    eventual degrees `≥ 1`, `BPTCheckOp op X1 X2 Y1 Y2` holds iff the decoded counter pair
    `(c1 - 1, c2 - 1) → (d1 - 1, d2 - 1)` is a valid Minsky transition for `op`! -/
theorem minsky_step_iff (op : MinskyOp) {X1 X2 Y1 Y2 : Nat → Nat} {c1 c2 d1 d2 : Nat}
    (hX1 : AlmostConstVal X1 c1) (hX2 : AlmostConstVal X2 c2)
    (hY1 : AlmostConstVal Y1 d1) (hY2 : AlmostConstVal Y2 d2)
    (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2) (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) :
    BPTCheckOp op X1 X2 Y1 Y2 ↔ op.Step (c1 - 1, c2 - 1) (d1 - 1, d2 - 1) := by
  cases op with
  | inc1 =>
    dsimp only [BPTCheckOp, MinskyOp.Step]
    rw [inc_iff_cofinGe2_almostConst hX1 hY1 hc1, same_iff_almostConst_interleave hX2 hY2]
    omega
  | dec1 =>
    dsimp only [BPTCheckOp, MinskyOp.Step]
    rw [inc_iff_cofinGe2_almostConst hY1 hX1 hd1, same_iff_almostConst_interleave hX2 hY2]
    omega
  | zero1 =>
    dsimp only [BPTCheckOp, MinskyOp.Step]
    rw [same_iff_almostConst_interleave hX2 hY2]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have heq1 := almostConstVal_unique hX1 h1
      have heq2 := almostConstVal_unique hY1 h2
      omega
    · rintro ⟨h1, h2, h3⟩
      have heq1 : c1 = 1 := by omega
      have heq2 : d1 = 1 := by omega
      exact ⟨heq1 ▸ hX1, heq2 ▸ hY1, by omega⟩
  | inc2 =>
    dsimp only [BPTCheckOp, MinskyOp.Step]
    rw [inc_iff_cofinGe2_almostConst hX2 hY2 hc2, same_iff_almostConst_interleave hX1 hY1]
    omega
  | dec2 =>
    dsimp only [BPTCheckOp, MinskyOp.Step]
    rw [inc_iff_cofinGe2_almostConst hY2 hX2 hd2, same_iff_almostConst_interleave hX1 hY1]
    omega
  | zero2 =>
    dsimp only [BPTCheckOp, MinskyOp.Step]
    rw [same_iff_almostConst_interleave hX1 hY1]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have heq1 := almostConstVal_unique hX2 h1
      have heq2 := almostConstVal_unique hY2 h2
      omega
    · rintro ⟨h1, h2, h3⟩
      have heq1 : c2 = 1 := by omega
      have heq2 : d2 = 1 := by omega
      exact ⟨heq1 ▸ hX2, heq2 ▸ hY2, by omega⟩

end
end AutoQuant
