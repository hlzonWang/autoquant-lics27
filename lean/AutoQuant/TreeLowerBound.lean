import AutoQuant.ReductionsAndNonInj

/-!
# Part VII: Succinct Level-`n` Counter BGLZ Reduction (`thm:tree-ramsey`, `lem:stockmeyer`, `lem:tree-global-sound`)

Self-contained (zero-Mathlib, zero-`sorry`) Lean 4 formalization of **Theorem 3**, **Lemma 18**,
and **Appendix A.1–A.4 / Lemma 27**:

1. **Exact 9-State Bottom-Up Canonical Carry `D↑TA` (Appendix A.1)**:
   - `CarryOutState` (`all1 | has0 | seen | rej`) and `CarryInState` (`all0 | has1 | seen | rej`),
     exact deterministic bottom-up runs (`carryOutRun`, `carryInRun`), and exact characterization
     theorems (`carryOutAccepts_iff`, `carryInAccepts_iff`).
2. **Dual-Carry Level-`k` Stockmeyer Address Trees & Lemma 18 (`lem:stockmeyer`)**:
   - Recursive `StockTree k` (Level `k + 1`, carrying `m` bits at Level 1 and `towerN m (k + 1)`
     cells with dual carries `(★_in, ★_out)` and Level-`k` index subtrees at Level `k + 2`).
   - Inductive comparison and successor formulas `StockNeq`, `StockEq`, `StockBadSucc`,
     `StockBadSuccMod` matching Lemma 18 verbatim.
   - **Localized Lemma 18 (`lemma18_stockmeyer_local`)**: assuming only that the selected pair
     `(U1, U2)` is valid (`U1.Valid m ∧ U2.Valid m`), `StockEq`, `StockNeq`, `StockBadSucc`,
     and `StockBadSuccMod` are exact.
   - **Non-Circular Validity Step (`stockTree_valid_from_local_checks`)**: proves Level-`(k+2)`
     validity strictly from Level-`(k+1)` validity + 9-state carry DTA + endpoints + `¬StockBadSucc`.
3. **Space-Bounded ATM & Exact Bottom-Up 3-Cell Checker `D↑TA` (Appendix A.3)**:
   - `SpaceATM`, `ATMCompTree`, `AcceptingCompTree`, and exact deterministic bottom-up
     configuration checker `cfgDTARun` / `cfgRootExport` (handling `wait → atBullet → done`,
     cell-0 `⊢` wall boundary check, `hd` uniqueness + control-type match, and `tag = acc` skip),
     with exact soundness/completeness (`cfgRootExport_eq_some_iff`).
4. **Decorated Trees, Witness Trees, Non-Circular Global Soundness (`lem:tree-global-sound`),
   End-to-End Theorem 3 (`theorem3_succinct_bglz_iff`), and Pure `Σ_n[∃^ram]` Transfer**:
   - `DecTree` (binary skeleton `a`/`c` with locked `δ_t(u)`), `WitTree` (expanding `∘`-slots on
     frontier subtrees `t ↓ u` without altering `δ_t(u)`), and `NoBug`.
   - `acSubsetA_aCount_lt`: strict monotonicity `ac(s) ⊆ a(t) → s.aCount < t.aCount`.
   - `lemma27_global_soundness`: full 5-step non-circular proof from an infinite clique to a
     global `AcceptingCompTree`.
   - `theorem3_succinct_bglz_iff`: exact equivalence between ATM acceptance in space
     `towerN m (k + 1)` and `ExistsRam (DecTree Q Σ k) (fun s t => ∃ z, NoBug M w m k s t z)`.
   - `theorem3_pure_ramsey_pad_iff`: `S^∞` padding transfer replacing `∃ z` by dummy `∃^ram z1, z2`
     with zero fake cliques.
-/

namespace AutoQuant

open Classical

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ## 1. Tower Exponential & LSB-First List Arithmetic -/

/-- `towerN m 0 = m`, `towerN m (k + 1) = 2 ^ towerN m k`.
    In paper notation, `N_1 = 2^m = towerN m 1` and `N_k = towerN m k` (`k ≥ 1`). -/
def towerN (m : Nat) : Nat → Nat
  | 0 => m
  | k + 1 => 2 ^ towerN m k

theorem towerN_pos {m : Nat} (hm : 0 < m) : ∀ k, 0 < towerN m k
  | 0 => hm
  | k + 1 => Nat.pow_pos (by decide : 0 < 2)

theorem lt_two_pow : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := lt_two_pow n
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
    omega

theorem le_towerN_succ (m : Nat) : ∀ k, m ≤ towerN m (k + 1)
  | 0 => Nat.le_of_lt (lt_two_pow m)
  | k + 1 =>
    Nat.le_trans (le_towerN_succ m k) (Nat.le_of_lt (lt_two_pow (towerN m (k + 1))))

/-- LSB-first natural value of a bit list. -/
def listBitVal : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * listBitVal bs

/-- Convert a list `bs` of length `N` to `Fin N → Bool`. -/
def listToFin {α : Type u} (l : List α) : Fin l.length → α :=
  fun i => l[i.val]

theorem listBitVal_eq_finBitVal : ∀ (bs : List Bool),
    listBitVal bs = finBitVal (listToFin bs)
  | [] => rfl
  | b :: bs => by
    dsimp only [listBitVal]
    change (if b then 1 else 0) + 2 * listBitVal bs =
      (if b then 1 else 0) + 2 * finBitVal (fun i : Fin bs.length => (b :: bs)[i.succ.val])
    have htail : (fun i : Fin bs.length => (b :: bs)[i.succ.val]) = listToFin bs := by
      funext i; rfl
    rw [htail, listBitVal_eq_finBitVal bs]

theorem listBitVal_eq_finBitVal_of_len {N : Nat} (bs : List Bool) (hlen : bs.length = N) :
    listBitVal bs = finBitVal (fun i : Fin N => bs[i.val]'(by omega)) := by
  subst hlen; exact listBitVal_eq_finBitVal bs

theorem listBitVal_lt (bs : List Bool) : listBitVal bs < 2 ^ bs.length := by
  rw [listBitVal_eq_finBitVal]; exact finBitVal_lt _

/-- Encode `v < 2^N` as an LSB-first bit list of length `N`. -/
def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | N + 1, v => (v % 2 == 1) :: natToBits N (v / 2)

theorem natToBits_length : ∀ N v, (natToBits N v).length = N
  | 0, _ => rfl
  | N + 1, v => by simp [natToBits, natToBits_length N (v / 2)]

theorem listBitVal_natToBits : ∀ N v, v < 2 ^ N → listBitVal (natToBits N v) = v
  | 0, v, hv => by simp [natToBits, listBitVal] at *; omega
  | N + 1, v, hv => by
    have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : v / 2 < 2 ^ N := by omega
    have ih := listBitVal_natToBits N (v / 2) hdiv
    dsimp only [natToBits, listBitVal]
    rw [ih]
    by_cases hodd : v % 2 = 1
    · simp [hodd]; omega
    · have heven : v % 2 = 0 := by omega
      simp [heven]; omega

theorem listBitVal_eq_zero_iff (bs : List Bool) :
    listBitVal bs = 0 ↔ ∀ i (hi : i < bs.length), bs[i] = false := by
  rw [listBitVal_eq_finBitVal]
  constructor
  · intro h i hi
    have hEq := (finBitVal_inj (listToFin bs) (fun _ => false)).mp
      (by rw [h, finBitVal_allFalse])
    exact congrFun hEq ⟨i, hi⟩
  · intro hall
    have hEq : listToFin bs = fun _ => false := funext fun i => hall i.val i.isLt
    rw [hEq, finBitVal_allFalse]

theorem listBitVal_eq_max_iff (bs : List Bool) :
    listBitVal bs + 1 = 2 ^ bs.length ↔ ∀ i (hi : i < bs.length), bs[i] = true := by
  rw [listBitVal_eq_finBitVal]
  constructor
  · intro h i hi
    have hEq := (finBitVal_inj (listToFin bs) (fun _ => true)).mp
      (by have := finBitVal_allTrue bs.length; omega)
    exact congrFun hEq ⟨i, hi⟩
  · intro hall
    have hEq : listToFin bs = fun _ => true := funext fun i => hall i.val i.isLt
    rw [hEq, finBitVal_allTrue]

/-! ## 2. Exact 9-State Bottom-Up Canonical Carry `D↑TA` (Appendix A.1) -/

/-- Exact 3 live states (`all1, has0, seen`) + rejecting sink (`rej`) for `★_out` (Appendix A.1). -/
inductive CarryOutState where
  | all1 | has0 | seen | rej
  deriving DecidableEq

/-- Exact 3 live states (`all0, has1, seen`) + rejecting sink (`rej`) for `★_in` (Appendix A.1). -/
inductive CarryInState where
  | all0 | has1 | seen | rej
  deriving DecidableEq

/-- Deterministic bottom-up transition for `★_out` on cell `(bit, starOut)` (Appendix A.1). -/
def carryOutStep (q : CarryOutState) (b starOut : Bool) : CarryOutState :=
  match q, b, starOut with
  | .all1, true,  false => .all1
  | .all1, false, true  => .seen
  | .all1, false, false => .has0
  | .has0, false, true  => .seen
  | .has0, false, false => .has0
  | .has0, true,  false => .has0
  | .seen, true,  false => .seen
  | _,     _,     _     => .rej

/-- Deterministic bottom-up transition for `★_in` on cell `(bit, starIn)` (dual, `0 ↔ 1`). -/
def carryInStep (q : CarryInState) (b starIn : Bool) : CarryInState :=
  match q, b, starIn with
  | .all0, false, false => .all0
  | .all0, true,  true  => .seen
  | .all0, true,  false => .has1
  | .has1, true,  true  => .seen
  | .has1, true,  false => .has1
  | .has1, false, false => .has1
  | .seen, false, false => .seen
  | _,     _,     _     => .rej

/-- Bottom-up evaluation from MSB (`end_k`, initialized to `all1`) upward to LSB cell 0. -/
def carryOutRun (cells : List (Bool × Bool)) : CarryOutState :=
  cells.foldr (fun c q => carryOutStep q c.1 c.2) .all1

def carryOutAccepts (cells : List (Bool × Bool)) : Bool :=
  carryOutRun cells == .all1 || carryOutRun cells == .seen

/-- Dual bottom-up evaluation for `★_in` (initialized to `all0` at `end_k`). -/
def carryInRun (cells : List (Bool × Bool)) : CarryInState :=
  cells.foldr (fun c q => carryInStep q c.1 c.2) .all0

def carryInAccepts (cells : List (Bool × Bool)) : Bool :=
  carryInRun cells == .all0 || carryInRun cells == .seen

/-- Product 9-state carry automaton (`CarryOutState × CarryInState`). -/
def carry9Accepts (cells : List (Bool × Bool × Bool)) : Bool :=
  carryOutAccepts (cells.map fun c => (c.1, c.2.2)) &&
  carryInAccepts (cells.map fun c => (c.1, c.2.1))

theorem carryOutRun_eq_all1_iff : ∀ (cells : List (Bool × Bool)),
    carryOutRun cells = .all1 ↔ ∀ i (hi : i < cells.length), cells[i] = (true, false)
  | [] => by simp [carryOutRun]
  | (b, s) :: rest => by
    change carryOutStep (carryOutRun rest) b s = .all1 ↔ _
    constructor
    · intro h
      have hsub : carryOutRun rest = .all1 ∧ b = true ∧ s = false := by
        cases hq : carryOutRun rest <;> cases b <;> cases s <;>
          simp [hq, carryOutStep] at h ⊢
      rcases hsub with ⟨hr, rfl, rfl⟩
      have ih := (carryOutRun_eq_all1_iff rest).mp hr
      intro i hi
      cases i with
      | zero => rfl
      | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)
    · intro hall
      have h0 : (b, s) = (true, false) := hall 0 (Nat.zero_lt_succ _)
      have hr : carryOutRun rest = .all1 :=
        (carryOutRun_eq_all1_iff rest).mpr fun i hi => hall (i + 1) (Nat.succ_lt_succ hi)
      cases h0; rw [hr]; rfl

theorem carryOutRun_eq_has0_iff : ∀ (cells : List (Bool × Bool)),
    carryOutRun cells = .has0 ↔
      (∀ i (hi : i < cells.length), (cells[i]).2 = false) ∧
      (∃ i, ∃ hi : i < cells.length, (cells[i]).1 = false)
  | [] => by simp [carryOutRun]
  | (b, s) :: rest => by
    change carryOutStep (carryOutRun rest) b s = .has0 ↔ _
    constructor
    · intro h
      have hcases : (carryOutRun rest = .all1 ∧ b = false ∧ s = false) ∨
          (carryOutRun rest = .has0 ∧ s = false) := by
        cases hq : carryOutRun rest <;> cases b <;> cases s <;>
          simp [hq, carryOutStep] at h ⊢
      rcases hcases with ⟨hr, rfl, rfl⟩ | ⟨hr, rfl⟩
      · have ih := (carryOutRun_eq_all1_iff rest).mp hr
        refine ⟨fun i hi => ?_, ⟨0, Nat.zero_lt_succ _, rfl⟩⟩
        cases i with
        | zero => rfl
        | succ i' => exact congrArg Prod.snd (ih i' (Nat.lt_of_succ_lt_succ hi))
      · rcases (carryOutRun_eq_has0_iff rest).mp hr with ⟨hs, ⟨i, hi, hb⟩⟩
        refine ⟨fun j hj => ?_, ⟨i + 1, Nat.succ_lt_succ hi, hb⟩⟩
        cases j with
        | zero => rfl
        | succ j' => exact hs j' (Nat.lt_of_succ_lt_succ hj)
    · rintro ⟨hs, ⟨i, hi, hb⟩⟩
      have hs0 : s = false := hs 0 (Nat.zero_lt_succ _)
      subst hs0
      by_cases hex : ∃ j, ∃ hj : j < rest.length, (rest[j]).1 = false
      · have hr : carryOutRun rest = .has0 :=
          (carryOutRun_eq_has0_iff rest).mpr ⟨fun j hj => hs (j + 1) (Nat.succ_lt_succ hj), hex⟩
        rw [hr]; cases b <;> rfl
      · have hr : carryOutRun rest = .all1 := by
          apply (carryOutRun_eq_all1_iff rest).mpr
          intro j hj
          have hbj : (rest[j]).1 = true := by
            cases h : (rest[j]).1
            · exact absurd ⟨j, hj, h⟩ hex
            · rfl
          have hsj : (rest[j]).2 = false := hs (j + 1) (Nat.succ_lt_succ hj)
          exact Prod.ext hbj hsj
        have hb0 : b = false := by
          cases i with
          | zero => exact hb
          | succ i' => exact absurd ⟨i', Nat.lt_of_succ_lt_succ hi, hb⟩ hex
        rw [hr, hb0]; rfl

theorem carryOutRun_eq_seen_iff : ∀ (cells : List (Bool × Bool)),
    carryOutRun cells = .seen ↔
      ∃ c, ∃ hc : c < cells.length,
        (cells[c]).1 = false ∧ (cells[c]).2 = true ∧
        (∀ j (hj : j < c), (cells[j]).1 = true ∧ (cells[j]).2 = false) ∧
        (∀ j (hj : j < cells.length), c < j → (cells[j]).2 = false)
  | [] => by simp [carryOutRun]
  | (b, s) :: rest => by
    change carryOutStep (carryOutRun rest) b s = .seen ↔ _
    constructor
    · intro h
      have hcases : (carryOutRun rest = .all1 ∧ b = false ∧ s = true) ∨
          (carryOutRun rest = .has0 ∧ b = false ∧ s = true) ∨
          (carryOutRun rest = .seen ∧ b = true ∧ s = false) := by
        cases hq : carryOutRun rest <;> cases b <;> cases s <;>
          simp [hq, carryOutStep] at h ⊢
      rcases hcases with ⟨hr, rfl, rfl⟩ | ⟨hr, rfl, rfl⟩ | ⟨hr, rfl, rfl⟩
      · have ih := (carryOutRun_eq_all1_iff rest).mp hr
        refine ⟨0, Nat.zero_lt_succ _, rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _),
          fun j hj hgt => ?_⟩
        cases j with
        | zero => omega
        | succ j' => exact congrArg Prod.snd (ih j' (Nat.lt_of_succ_lt_succ hj))
      · have ih := ((carryOutRun_eq_has0_iff rest).mp hr).1
        refine ⟨0, Nat.zero_lt_succ _, rfl, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _),
          fun j hj hgt => ?_⟩
        cases j with
        | zero => omega
        | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
      · rcases (carryOutRun_eq_seen_iff rest).mp hr with ⟨c, hc, hbc, hsc, hpre, hpost⟩
        refine ⟨c + 1, Nat.succ_lt_succ hc, hbc, hsc, fun j hj => ?_, fun j hj hgt => ?_⟩
        · cases j with
          | zero => exact ⟨rfl, rfl⟩
          | succ j' => exact hpre j' (Nat.lt_of_succ_lt_succ hj)
        · cases j with
          | zero => omega
          | succ j' => exact hpost j' (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hgt)
    · rintro ⟨c, hc, hbc, hsc, hpre, hpost⟩
      cases c with
      | zero =>
        change b = false at hbc; change s = true at hsc
        subst hbc; subst hsc
        by_cases hex : ∃ j, ∃ hj : j < rest.length, (rest[j]).1 = false
        · have hr : carryOutRun rest = .has0 :=
            (carryOutRun_eq_has0_iff rest).mpr
              ⟨fun j hj => hpost (j + 1) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _), hex⟩
          rw [hr]; rfl
        · have hr : carryOutRun rest = .all1 := by
            apply (carryOutRun_eq_all1_iff rest).mpr
            intro j hj
            have hbj : (rest[j]).1 = true := by
              cases h : (rest[j]).1
              · exact absurd ⟨j, hj, h⟩ hex
              · rfl
            exact Prod.ext hbj (hpost (j + 1) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _))
          rw [hr]; rfl
      | succ c' =>
        have h0 := hpre 0 (Nat.zero_lt_succ _)
        change b = true ∧ s = false at h0
        rcases h0 with ⟨rfl, rfl⟩
        have hr : carryOutRun rest = .seen :=
          (carryOutRun_eq_seen_iff rest).mpr
            ⟨c', Nat.lt_of_succ_lt_succ hc, hbc, hsc,
              fun j hj => hpre (j + 1) (Nat.succ_lt_succ hj),
              fun j hj hgt => hpost (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hgt)⟩
        rw [hr]; rfl

/-- **Exact `★_out` 3-State DTA Characterization (Appendix A.1)**:
    `carryOutAccepts cells = true` iff `starOut = true` holds at a cell precisely when that cell
    is the unique first `0`-bit from LSB (preceded exclusively by `1`-bits). -/
theorem carryOutAccepts_iff (cells : List (Bool × Bool)) :
    carryOutAccepts cells = true ↔
      ∀ i (hi : i < cells.length),
        (cells[i]).2 = true ↔
          ((cells[i]).1 = false ∧ ∀ j (hj : j < i), (cells[j]).1 = true) := by
  dsimp only [carryOutAccepts]
  simp only [Bool.or_eq_true, beq_iff_eq]
  rw [carryOutRun_eq_all1_iff, carryOutRun_eq_seen_iff]
  constructor
  · rintro (hall | ⟨c, hc, hbc, hsc, hpre, hpost⟩)
    · intro i hi
      have h := hall i hi
      have h1 : (cells[i]).1 = true := congrArg Prod.fst h
      have h2 : (cells[i]).2 = false := congrArg Prod.snd h
      rw [h1, h2]; simp
    · intro i hi
      constructor
      · intro hsi
        have hieq : i = c := by
          rcases Nat.lt_trichotomy i c with hlt | heq | hgt
          · have := (hpre i hlt).2; rw [hsi] at this; exact nomatch this
          · exact heq
          · have := hpost i hi hgt; rw [hsi] at this; exact nomatch this
        subst hieq
        exact ⟨hbc, fun j hj => (hpre j hj).1⟩
      · rintro ⟨hbi, hpi⟩
        have hieq : i = c := by
          rcases Nat.lt_trichotomy i c with hlt | heq | hgt
          · have := (hpre i hlt).1; rw [hbi] at this; exact nomatch this
          · exact heq
          · have := hpi c hgt; rw [hbc] at this; exact nomatch this
        subst hieq; exact hsc
  · intro hiff
    by_cases hall1 : ∀ i (hi : i < cells.length), (cells[i]).1 = true
    · left
      intro i hi
      have h1 := hall1 i hi
      have h2 : (cells[i]).2 = false := by
        cases hs : (cells[i]).2
        · rfl
        · have := ((hiff i hi).mp hs).1; rw [h1] at this; exact nomatch this
      exact Prod.ext h1 h2
    · right
      -- Find the minimum index `c < cells.length` with `(cells[c]).1 = false`.
      have hex0 : ∃ c, c < cells.length ∧ (cells[c]?).map Prod.fst = some false := by
        apply Classical.byContradiction; intro hno
        apply hall1; intro i hi
        cases hb : (cells[i]).1
        · exfalso; apply hno; refine ⟨i, hi, ?_⟩
          rw [List.getElem?_eq_getElem hi]; simp [hb]
        · rfl
      have hmin : ∀ n, (∃ c, c ≤ n ∧ c < cells.length ∧ (cells[c]?).map Prod.fst = some false) →
          ∃ c, ∃ hc : c < cells.length, (cells[c]).1 = false ∧
            ∀ j (hj : j < c), (cells[j]).1 = true := by
        intro n; induction n with
        | zero =>
          rintro ⟨c, hle, hc, hval⟩
          have hc0 : c = 0 := by omega
          subst hc0
          rw [List.getElem?_eq_getElem hc] at hval; simp at hval
          exact ⟨0, hc, hval, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ n ih =>
          rintro ⟨c, hle, hc, hval⟩
          by_cases hprev : ∃ c', c' ≤ n ∧ c' < cells.length ∧ (cells[c']?).map Prod.fst = some false
          · exact ih hprev
          · have hnotle : ¬ (c ≤ n) := fun hcn => hprev ⟨c, hcn, hc, hval⟩
            have hceq : c = n + 1 := by omega
            subst hceq
            rw [List.getElem?_eq_getElem hc] at hval; simp at hval
            refine ⟨n + 1, hc, hval, fun j hj => ?_⟩
            cases hbj : (cells[j]).1
            · exfalso; apply hprev
              refine ⟨j, by omega, Nat.lt_trans hj hc, ?_⟩
              rw [List.getElem?_eq_getElem (Nat.lt_trans hj hc)]; simp [hbj]
            · rfl
      rcases hex0 with ⟨c0, hc0, hval0⟩
      rcases hmin c0 ⟨c0, Nat.le_refl _, hc0, hval0⟩ with ⟨c, hc, hbc, hpre⟩
      refine ⟨c, hc, hbc, (hiff c hc).mpr ⟨hbc, hpre⟩, fun j hj => ?_, fun j hj hgt => ?_⟩
      · have hbj := hpre j hj
        have hsj : (cells[j]).2 = false := by
          cases hs : (cells[j]).2
          · rfl
          · have := ((hiff j (Nat.lt_trans hj hc)).mp hs).1; rw [hbj] at this; exact nomatch this
        exact ⟨hbj, hsj⟩
      · cases hs : (cells[j]).2
        · rfl
        · have := ((hiff j hj).mp hs).2 c hgt; rw [hbc] at this; exact nomatch this

/-- Dual: `carryInRun` coincides with `carryOutRun` on bit-flipped cells. -/
def flipCarryState : CarryOutState → CarryInState
  | .all1 => .all0
  | .has0 => .has1
  | .seen => .seen
  | .rej  => .rej

theorem carryInStep_eq_flip (q : CarryOutState) (b s : Bool) :
    carryInStep (flipCarryState q) b s = flipCarryState (carryOutStep q (!b) s) := by
  cases q <;> cases b <;> cases s <;> rfl

theorem carryInRun_eq_flip (cells : List (Bool × Bool)) :
    carryInRun cells = flipCarryState (carryOutRun (cells.map fun c => (!c.1, c.2))) := by
  induction cells with
  | nil => rfl
  | cons c rest ih =>
    change carryInStep (carryInRun rest) c.1 c.2 =
      flipCarryState (carryOutStep (carryOutRun (rest.map fun p => (!p.1, p.2))) (!c.1) c.2)
    rw [ih, carryInStep_eq_flip]

theorem carryInRun_eq_all0_iff (cells : List (Bool × Bool)) :
    carryInRun cells = .all0 ↔ ∀ i (hi : i < cells.length), cells[i] = (false, false) := by
  rw [carryInRun_eq_flip]
  have hfl : ∀ q, flipCarryState q = .all0 ↔ q = .all1 := fun q => by cases q <;> simp [flipCarryState]
  rw [hfl, carryOutRun_eq_all1_iff]
  constructor
  · intro h i hi
    have h1 := h i (by simp [hi])
    simp only [List.getElem_map] at h1
    cases hb : (cells[i]).1 <;> cases hs : (cells[i]).2 <;> simp [hb, hs] at h1 ⊢
    exact Prod.ext hb hs
  · intro h i hi
    have hi' : i < cells.length := by simpa using hi
    simp only [List.getElem_map, h i hi']; rfl

theorem carryInRun_eq_seen_iff (cells : List (Bool × Bool)) :
    carryInRun cells = .seen ↔
      ∃ c, ∃ hc : c < cells.length,
        (cells[c]).1 = true ∧ (cells[c]).2 = true ∧
        (∀ j (hj : j < c), (cells[j]).1 = false ∧ (cells[j]).2 = false) ∧
        (∀ j (hj : j < cells.length), c < j → (cells[j]).2 = false) := by
  rw [carryInRun_eq_flip]
  have hfl : ∀ q, flipCarryState q = .seen ↔ q = .seen := fun q => by cases q <;> simp [flipCarryState]
  rw [hfl, carryOutRun_eq_seen_iff]
  constructor
  · rintro ⟨c, hc, hbc, hsc, hpre, hpost⟩
    have hc' : c < cells.length := by simpa using hc
    simp only [List.getElem_map] at hbc hsc
    refine ⟨c, hc', by cases h : (cells[c]).1 <;> simp [h] at hbc ⊢, hsc,
      fun j hj => ?_, fun j hj hgt => ?_⟩
    · have hp := hpre j hj
      simp only [List.getElem_map] at hp
      exact ⟨by cases h : (cells[j]).1 <;> simp [h] at hp ⊢, hp.2⟩
    · have hp := hpost j (by simp [hj]) hgt
      simpa using hp
  · rintro ⟨c, hc, hbc, hsc, hpre, hpost⟩
    refine ⟨c, by simp [hc], by simp [hbc], by simp [hsc], fun j hj => ?_, fun j hj hgt => ?_⟩
    · have hp := hpre j hj
      simp [hp.1, hp.2]
    · have hj' : j < cells.length := by simpa using hj
      simpa using hpost j hj' hgt

/-- **Exact `★_in` 3-State DTA Characterization (Appendix A.1)**:
    `carryInAccepts cells = true` iff `starIn = true` holds at a cell precisely when that cell
    is the unique first `1`-bit from LSB (preceded exclusively by `0`-bits). -/
theorem carryInAccepts_iff (cells : List (Bool × Bool)) :
    carryInAccepts cells = true ↔
      ∀ i (hi : i < cells.length),
        (cells[i]).2 = true ↔
          ((cells[i]).1 = true ∧ ∀ j (hj : j < i), (cells[j]).1 = false) := by
  have hfl : carryInAccepts cells = carryOutAccepts (cells.map fun c => (!c.1, c.2)) := by
    dsimp only [carryInAccepts, carryOutAccepts]
    rw [carryInRun_eq_flip]
    cases carryOutRun (cells.map fun c => (!c.1, c.2)) <;> rfl
  rw [hfl, carryOutAccepts_iff]
  constructor
  · intro h i hi
    have hi' : i < (cells.map fun c => (!c.1, c.2)).length := by simp [hi]
    have h1 := h i hi'
    simp only [List.getElem_map, Bool.not_eq_false', Bool.not_eq_true'] at h1
    exact h1
  · intro h i hi
    have hi' : i < cells.length := by simpa using hi
    have h1 := h i hi'
    simp only [List.getElem_map, Bool.not_eq_false', Bool.not_eq_true']
    exact h1

/-! ## 3. Dual-Carry Level-`k` Stockmeyer Address Trees & Lemma 18 (`lem:stockmeyer`) -/

/-- Dual-carry Level-`(k + 1)` Stockmeyer address tree:
    - `k = 0` (Level 1): LSB-first bit chain `bits : List Bool`.
    - `k + 1` (Level `k + 2`): spine of cells `(bit, starIn, starOut, idx : StockTree k)`. -/
abbrev StockTree : Nat → Type
  | 0 => List Bool
  | k + 1 => List (Bool × Bool × Bool × StockTree k)

def stockBits : {k : Nat} → StockTree k → List Bool
  | 0, bs => bs
  | _ + 1, cs => cs.map fun c => c.1

def stockVal {k : Nat} (U : StockTree k) : Nat :=
  listBitVal (stockBits U)

def stockOutCells {k : Nat} (U : StockTree (k + 1)) : List (Bool × Bool) :=
  U.map fun c => (c.1, c.2.2.1)

def stockInCells {k : Nat} (U : StockTree (k + 1)) : List (Bool × Bool) :=
  U.map fun c => (c.1, c.2.1)

/-- Canonical Level-`(k + 1)` validity (`U ∈ T_{k+1}` in Lemma 18):
    - Level 1: exact length `m`.
    - Level `k + 2`: exact length `towerN m (k + 1)`, canonical 9-state carries, and every
      index child `i` is valid at Level `k + 1` with `val = i`. -/
def StockValid (m : Nat) : {k : Nat} → StockTree k → Prop
  | 0, bs => bs.length = m
  | k + 1, cs =>
    cs.length = towerN m (k + 1) ∧
    carryOutAccepts (cs.map fun c => (c.1, c.2.2.1)) = true ∧
    carryInAccepts (cs.map fun c => (c.1, c.2.1)) = true ∧
    ∀ i (hi : i < cs.length), StockValid m (cs[i]).2.2.2 ∧ stockVal (cs[i]).2.2.2 = i

theorem stockBits_length_of_valid {m : Nat} :
    ∀ {k : Nat} {U : StockTree k}, StockValid m U → (stockBits U).length = towerN m k
  | 0, _, hV => hV
  | _ + 1, _, hV => by simp [stockBits, hV.1]

theorem stockVal_lt_of_valid {m : Nat} {k : Nat} {U : StockTree k} (hV : StockValid m U) :
    stockVal U < towerN m (k + 1) := by
  have hlt := listBitVal_lt (stockBits U)
  rw [stockBits_length_of_valid hV] at hlt
  exact hlt

/-- Local syntactic check on all subtrees of a `StockTree`: every Level-1 leaf has length `m`,
    every Level-`(r+2)` spine passes the 9-state carry DTA, is non-empty, starts with all-0 index,
    and ends with all-1 index. -/
def StockLocalSyn (m : Nat) : {k : Nat} → StockTree k → Prop
  | 0, bs => bs.length = m
  | _ + 1, cs =>
    0 < cs.length ∧
    carryOutAccepts (cs.map fun c => (c.1, c.2.2.1)) = true ∧
    carryInAccepts (cs.map fun c => (c.1, c.2.1)) = true ∧
    (∀ i (hi : i < cs.length), StockLocalSyn m (cs[i]).2.2.2) ∧
    (∀ h0 : 0 < cs.length, ∀ j (hj : j < (stockBits (cs[0]).2.2.2).length), (stockBits (cs[0]).2.2.2)[j] = false) ∧
    (∀ hl : cs.length - 1 < cs.length,
      ∀ j (hj : j < (stockBits (cs[cs.length - 1]).2.2.2).length), (stockBits (cs[cs.length - 1]).2.2.2)[j] = true)

/-- Exact Level-1 (`k = 0`) bit-guessing `BadSucc^mod_1` predicate (Lemma 18):
    guesses a position `i` with prefix carry flag `all1` on `[0..i-1]` where `bs2[i]`
    violates the incremented bit `xor bs1[i] carry`. -/
def BadSuccMod1Bit (bs1 bs2 : List Bool) : Prop :=
  ∃ i, ∃ h1 : i < bs1.length, ∃ h2 : i < bs2.length,
    (bs2[i]'h2) ≠ xor (bs1[i]'h1) (decide (∀ j (hj : j < i), bs1[j]'(by omega) = true))

/-- Exact Level-1 (`k = 0`) bit-guessing `BadSucc_1` predicate (Lemma 18):
    either `BadSuccMod1Bit` holds or `bs1` is all-`1` (non-modular overflow). -/
def BadSucc1Bit (bs1 bs2 : List Bool) : Prop :=
  BadSuccMod1Bit bs1 bs2 ∨ ∀ i (hi : i < bs1.length), bs1[i]'hi = true

/-- Exact inductive comparison and successor formulas from Lemma 18 (`Neq_k`, `Eq_k`, `BadSucc_k`,
    `BadSucc^mod_k`), using bit-level checks at Level 1 (`k = 0`) and dual carries for `k ≥ 1`. -/
def StockNeq : {k : Nat} → StockTree k → StockTree k → Prop
  | 0, bs1, bs2 =>
    ∃ i, ∃ h1 : i < bs1.length, ∃ h2 : i < bs2.length, (bs1[i]'h1) ≠ (bs2[i]'h2)
  | _ + 1, cs1, cs2 =>
    ∃ i1, ∃ hi1 : i1 < cs1.length, ∃ i2, ∃ hi2 : i2 < cs2.length,
      (cs1[i1]).1 ≠ (cs2[i2]).1 ∧ ¬ StockNeq (cs1[i1]).2.2.2 (cs2[i2]).2.2.2

def StockEq {k : Nat} (U1 U2 : StockTree k) : Prop := ¬ StockNeq U1 U2

/-- Non-overflow local carry guard `R_{locsucc}` (Lemma 18). -/
def StockLocSucc {k : Nat} (U1 U2 : StockTree (k + 1)) : Prop :=
  carryOutRun (stockOutCells U1) = .seen ∧ carryInRun (stockInCells U2) = .seen

/-- Modular local carry guard `R^mod_{locsucc}` allowing all-1 → all-0 wrap-around (Lemma 18). -/
def StockLocSuccMod {k : Nat} (U1 U2 : StockTree (k + 1)) : Prop :=
  StockLocSucc U1 U2 ∨ (carryOutRun (stockOutCells U1) = .all1 ∧ carryInRun (stockInCells U2) = .all0)

/-- Exact `BadSucc_{k+1}` formula (Lemma 18). -/
def StockBadSucc : {k : Nat} → StockTree k → StockTree k → Prop
  | 0, U1, U2 => BadSucc1Bit U1 U2
  | _ + 1, cs1, cs2 =>
    ¬ StockLocSucc cs1 cs2 ∨
    (∃ c1, ∃ hc1 : c1 < cs1.length, ∃ c2, ∃ hc2 : c2 < cs2.length,
      (cs1[c1]).2.2.1 = true ∧ (cs2[c2]).2.1 = true ∧
      StockNeq (cs1[c1]).2.2.2 (cs2[c2]).2.2.2) ∨
    (∃ c1, ∃ _hc1 : c1 < cs1.length, ∃ c2, ∃ _hc2 : c2 < cs2.length,
      (cs1[c1]).2.2.1 = true ∧ (cs2[c2]).2.1 = true ∧
      ∃ r1, ∃ hr1 : r1 < cs1.length, ∃ r2, ∃ hr2 : r2 < cs2.length,
        c1 < r1 ∧ c2 < r2 ∧ (cs1[r1]).1 ≠ (cs2[r2]).1 ∧
        StockEq (cs1[r1]).2.2.2 (cs2[r2]).2.2.2)

/-- Exact `BadSucc^mod_{k+1}` formula (Lemma 18). -/
def StockBadSuccMod (_m : Nat) : {k : Nat} → StockTree k → StockTree k → Prop
  | 0, U1, U2 => BadSuccMod1Bit U1 U2
  | _ + 1, cs1, cs2 =>
    ¬ StockLocSuccMod cs1 cs2 ∨
    (∃ c1, ∃ hc1 : c1 < cs1.length, ∃ c2, ∃ hc2 : c2 < cs2.length,
      (cs1[c1]).2.2.1 = true ∧ (cs2[c2]).2.1 = true ∧
      StockNeq (cs1[c1]).2.2.2 (cs2[c2]).2.2.2) ∨
    (∃ c1, ∃ _hc1 : c1 < cs1.length, ∃ c2, ∃ _hc2 : c2 < cs2.length,
      (cs1[c1]).2.2.1 = true ∧ (cs2[c2]).2.1 = true ∧
      ∃ r1, ∃ hr1 : r1 < cs1.length, ∃ r2, ∃ hr2 : r2 < cs2.length,
        c1 < r1 ∧ c2 < r2 ∧ (cs1[r1]).1 ≠ (cs2[r2]).1 ∧
        StockEq (cs1[r1]).2.2.2 (cs2[r2]).2.2.2)

private theorem first_false_of_not_all_true {m : Nat} (u : Fin m → Bool)
    (hnot : ¬ ∀ j : Fin m, u j = true) :
    ∃ c : Fin m, u c = false ∧ ∀ j : Fin m, j.val < c.val → u j = true := by
  have hex : ∃ n, ∃ hn : n < m, u ⟨n, hn⟩ = false := by
    apply Classical.byContradiction
    intro h
    apply hnot
    intro j
    cases hj : u j with
    | true => rfl
    | false => exact absurd ⟨j.val, j.isLt, hj⟩ h
  have hmin : ∀ n, (∃ hn : n < m, u ⟨n, hn⟩ = false) →
      ∃ c, (∃ hc : c < m, u ⟨c, hc⟩ = false) ∧ ∀ j < c, ∀ hj : j < m, u ⟨j, hj⟩ = true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hlt : ∃ j < n, ∃ hj : j < m, u ⟨j, hj⟩ = false
      · rcases hlt with ⟨j, hjn, hj⟩
        exact ih j hjn hj
      · refine ⟨n, hn, fun j hjn hj => ?_⟩
        cases hv : u ⟨j, hj⟩ with
        | true => rfl
        | false => exact absurd ⟨j, hjn, hj, hv⟩ hlt
  rcases hex with ⟨n, hn⟩
  rcases hmin n hn with ⟨c, ⟨hc, hcu⟩, hpre⟩
  exact ⟨⟨c, hc⟩, hcu, fun j hj => hpre j.val hj j.isLt⟩

/-- **Lemma 18 (Localized Precondition) — Exact Soundness & Completeness of `Neq`, `Eq`,
    `BadSucc`, `BadSucc^mod`**:
    Assuming ONLY that the selected pair `(U1, U2)` is valid in `T_{k+1}`, all four formulas
    decide exact value equality/disequality and (non-)modular successor (proved from bit-level
    prefix-carry predicates at Level 1 and canonical dual carries at Levels `k ≥ 2`)! -/
theorem lemma18_stockmeyer_local (m : Nat) :
    ∀ {k : Nat} {U1 U2 : StockTree k}, StockValid m U1 → StockValid m U2 →
      (StockNeq U1 U2 ↔ stockVal U1 ≠ stockVal U2) ∧
      (StockEq U1 U2 ↔ stockVal U1 = stockVal U2) ∧
      (StockBadSucc U1 U2 ↔ stockVal U2 ≠ stockVal U1 + 1) ∧
      (StockBadSuccMod m U1 U2 ↔ stockVal U2 ≠ (stockVal U1 + 1) % towerN m (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro bs1 bs2 hV1 hV2
    have hlen1 : bs1.length = m := hV1
    have hlen2 : bs2.length = m := hV2
    let u1 : Fin m → Bool := fun i => bs1[i.val]'(by omega)
    let u2 : Fin m → Bool := fun i => bs2[i.val]'(by omega)
    have hv1 : stockVal (k := 0) bs1 = finBitVal u1 := listBitVal_eq_finBitVal_of_len bs1 hlen1
    have hv2 : stockVal (k := 0) bs2 = finBitVal u2 := listBitVal_eq_finBitVal_of_len bs2 hlen2
    have hNeq : StockNeq (k := 0) bs1 bs2 ↔ stockVal (k := 0) bs1 ≠ stockVal (k := 0) bs2 := by
      rw [hv1, hv2]
      constructor
      · rintro ⟨i, h1, h2, hne⟩ hval
        have hfeq := (finBitVal_inj u1 u2).mp hval
        have hi := congrFun hfeq ⟨i, by omega⟩
        exact hne hi
      · intro hval
        apply Classical.byContradiction
        intro hno
        apply hval
        rw [finBitVal_inj]
        funext i
        apply Classical.byContradiction
        intro hne
        exact hno ⟨i.val, by omega, by omega, hne⟩
    have hModPos : (¬ BadSuccMod1Bit bs1 bs2) ↔ finBitVal u2 = (finBitVal u1 + 1) % 2 ^ m := by
      rw [stockmeyer_modSucc_iff u1 u2]
      constructor
      · intro hnot
        have hbit : ∀ i : Fin m,
            u2 i = xor (u1 i) (decide (∀ j (hj : j < i.val), bs1[j]'(by omega) = true)) := by
          intro i
          apply Classical.byContradiction
          intro hne
          exact hnot ⟨i.val, by omega, by omega, hne⟩
        by_cases hall : ∀ j : Fin m, u1 j = true
        · refine Or.inr ⟨hall, fun i => ?_⟩
          have hb := hbit i
          have hpre : (∀ j (hj : j < i.val), bs1[j]'(by omega) = true) :=
            fun j hj => hall ⟨j, by omega⟩
          rw [decide_eq_true hpre, hall i] at hb
          exact hb
        · rcases first_false_of_not_all_true u1 hall with ⟨c, hcu, hpreU⟩
          refine Or.inl ⟨c, ⟨hcu, hpreU⟩, ⟨?_, fun j hj => ?_⟩, fun j hj => ?_⟩
          · have hb := hbit c
            have hpre : (∀ j (hj : j < c.val), bs1[j]'(by omega) = true) :=
              fun j hj => hpreU ⟨j, by omega⟩ hj
            rw [decide_eq_true hpre, hcu] at hb
            exact hb
          · have hb := hbit j
            have hpre : (∀ l (hl : l < j.val), bs1[l]'(by omega) = true) :=
              fun l hl => hpreU ⟨l, by omega⟩ (Nat.lt_trans hl hj)
            rw [decide_eq_true hpre, hpreU j hj] at hb
            exact hb
          · have hb := hbit j
            have hnp : ¬ (∀ l (hl : l < j.val), bs1[l]'(by omega) = true) := by
              intro hp
              have hc' := hp c.val hj
              have hcu' : bs1[c.val]'(by omega) = false := hcu
              rw [hcu'] at hc'; exact nomatch hc'
            rw [decide_eq_false hnp, Bool.xor_false] at hb
            exact hb.symm
      · rintro (⟨c, ⟨hcu, hpreU⟩, ⟨hcv, hpreV⟩, habove⟩ | ⟨hu1, hv0⟩) ⟨i, h1, h2, hne⟩
        · rcases Nat.lt_trichotomy i c.val with hlt | heq | hgt
          · have hpre : (∀ j (hj : j < i), bs1[j]'(by omega) = true) :=
              fun j hj => hpreU ⟨j, by omega⟩ (Nat.lt_trans hj hlt)
            have hi1 : bs1[i]'h1 = true := hpreU ⟨i, by omega⟩ hlt
            have hi2 : bs2[i]'h2 = false := hpreV ⟨i, by omega⟩ hlt
            rw [decide_eq_true hpre, hi1, hi2] at hne; exact hne rfl
          · subst heq
            have hpre : (∀ j (hj : j < c.val), bs1[j]'(by omega) = true) :=
              fun j hj => hpreU ⟨j, by omega⟩ hj
            have hi1 : bs1[c.val]'h1 = false := hcu
            have hi2 : bs2[c.val]'h2 = true := hcv
            rw [decide_eq_true hpre, hi1, hi2] at hne; exact hne rfl
          · have hnp : ¬ (∀ j (hj : j < i), bs1[j]'(by omega) = true) := by
              intro hp; have hc' := hp c.val hgt
              have hcu' : bs1[c.val]'(by omega) = false := hcu
              rw [hcu'] at hc'; exact nomatch hc'
            have heqBit : bs1[i]'h1 = bs2[i]'h2 := habove ⟨i, by omega⟩ hgt
            rw [decide_eq_false hnp, Bool.xor_false, heqBit] at hne; exact hne rfl
        · have hpre : (∀ j (hj : j < i), bs1[j]'(by omega) = true) :=
            fun j hj => hu1 ⟨j, by omega⟩
          have hi1 : bs1[i]'h1 = true := hu1 ⟨i, by omega⟩
          have hi2 : bs2[i]'h2 = false := hv0 ⟨i, by omega⟩
          rw [decide_eq_true hpre, hi1, hi2] at hne; exact hne rfl
    have hSuccPos : (¬ BadSucc1Bit bs1 bs2) ↔ finBitVal u2 = finBitVal u1 + 1 := by
      rw [stockmeyer_succ_iff u1 u2]
      dsimp only [BadSucc1Bit]
      rw [not_or, hModPos, stockmeyer_modSucc_iff u1 u2]
      constructor
      · rintro ⟨hmod | ⟨hu1, _⟩, hnotAll⟩
        · exact hmod
        · exact absurd (fun i hi => hu1 ⟨i, by omega⟩) hnotAll
      · intro hsucc
        rcases hsucc with ⟨c, ⟨hcu, hpreU⟩, hcv, habove⟩
        refine ⟨Or.inl ⟨c, ⟨hcu, hpreU⟩, hcv, habove⟩, fun hall => ?_⟩
        have hc1 := hall c.val (by omega)
        have hcu' : bs1[c.val]'(by omega) = false := hcu
        rw [hcu'] at hc1; exact nomatch hc1
    refine ⟨hNeq, ?_, ?_, ?_⟩
    · dsimp only [StockEq]; rw [hNeq, Classical.not_not]
    · dsimp only [StockBadSucc]; rw [hv1, hv2]
      exact ⟨fun h heq => hSuccPos.mpr heq h, fun hne => Classical.byContradiction fun h => hne (hSuccPos.mp h)⟩
    · dsimp only [StockBadSuccMod]; rw [hv1, hv2]
      change BadSuccMod1Bit bs1 bs2 ↔ finBitVal u2 ≠ (finBitVal u1 + 1) % 2 ^ m
      exact ⟨fun h heq => hModPos.mpr heq h, fun hne => Classical.byContradiction fun h => hne (hModPos.mp h)⟩
  | succ k ih =>
    intro cs1 cs2 hV1 hV2
    let N := towerN m (k + 1)
    have hlen1 : cs1.length = N := hV1.1
    have hlen2 : cs2.length = N := hV2.1
    let u1 : Fin N → Bool := fun i => (cs1[i.val]'(by omega)).1
    let u2 : Fin N → Bool := fun i => (cs2[i.val]'(by omega)).1
    have hval1 : stockVal (k := k + 1) cs1 = finBitVal u1 := by
      dsimp only [stockVal, stockBits]
      rw [listBitVal_eq_finBitVal_of_len (N := N) (cs1.map fun c => c.1) (by simp [hlen1])]
      congr 1; funext i; simp [u1]
    have hval2 : stockVal (k := k + 1) cs2 = finBitVal u2 := by
      dsimp only [stockVal, stockBits]
      rw [listBitVal_eq_finBitVal_of_len (N := N) (cs2.map fun c => c.1) (by simp [hlen2])]
      congr 1; funext i; simp [u2]
    have hIdxEq : ∀ i1 (hi1 : i1 < cs1.length) i2 (hi2 : i2 < cs2.length),
        StockEq (cs1[i1]).2.2.2 (cs2[i2]).2.2.2 ↔ i1 = i2 := by
      intro i1 hi1 i2 hi2
      have hv1 := hV1.2.2.2 i1 hi1
      have hv2 := hV2.2.2.2 i2 hi2
      have hih := (ih hv1.1 hv2.1).2.1
      rw [hih, hv1.2, hv2.2]
    have hIdxNeq : ∀ i1 (hi1 : i1 < cs1.length) i2 (hi2 : i2 < cs2.length),
        StockNeq (cs1[i1]).2.2.2 (cs2[i2]).2.2.2 ↔ i1 ≠ i2 := by
      intro i1 hi1 i2 hi2
      have hv1 := hV1.2.2.2 i1 hi1
      have hv2 := hV2.2.2.2 i2 hi2
      have hih := (ih hv1.1 hv2.1).1
      rw [hih, hv1.2, hv2.2]
    have hNeq : StockNeq (k := k + 1) cs1 cs2 ↔
        stockVal (k := k + 1) cs1 ≠ stockVal (k := k + 1) cs2 := by
      rw [hval1, hval2, stockmeyer_neq_iff]
      constructor
      · rintro ⟨i1, hi1, i2, hi2, hb, heq⟩
        have hieq : i1 = i2 := (hIdxEq i1 hi1 i2 hi2).mp heq
        subst hieq
        exact ⟨⟨i1, by omega⟩, hb⟩
      · rintro ⟨i, hb⟩
        exact ⟨i.val, by omega, i.val, by omega, hb, (hIdxEq i.val (by omega) i.val (by omega)).mpr rfl⟩
    have hEq : StockEq (k := k + 1) cs1 cs2 ↔
        stockVal (k := k + 1) cs1 = stockVal (k := k + 1) cs2 := by
      dsimp only [StockEq]; rw [hNeq, Classical.not_not]
    have hOutSeen : carryOutRun (stockOutCells (k := k) cs1) = .seen ↔
        ∃ c : Fin N, HasCanonOutCarry u1 c ∧ (cs1[c.val]'(by omega)).2.2.1 = true ∧
          ∀ j (hj : j < cs1.length), (cs1[j]).2.2.1 = true → j = c.val := by
      dsimp only [stockOutCells]
      rw [carryOutRun_eq_seen_iff]
      constructor
      · rintro ⟨c, hc, hbc, hsc, hpre, hpost⟩
        have hc' : c < cs1.length := by simpa using hc
        simp only [List.getElem_map] at hbc hsc
        refine ⟨⟨c, by omega⟩, ⟨hbc, fun j hj => ?_⟩, hsc, fun j hj hsj => ?_⟩
        · have hp := hpre j.val hj; simpa using hp.1
        · rcases Nat.lt_trichotomy j c with hlt | heq | hgt
          · have := (hpre j hlt).2; simp [hsj] at this
          · exact heq
          · have := hpost j (by simp [hj]) hgt; simp [hsj] at this
      · rintro ⟨c, ⟨hbc, hpre⟩, hsc, huniq⟩
        refine ⟨c.val, by simp [hlen1, c.isLt], by simp; exact hbc, by simp [hsc], fun j hj => ?_, fun j hj hgt => ?_⟩
        · have hj1 : j < cs1.length := by omega
          have hbj : (cs1[j]).1 = true := hpre ⟨j, by omega⟩ hj
          have hsj : (cs1[j]).2.2.1 = false := by
            cases h : (cs1[j]).2.2.1; rfl
            have := huniq j hj1 h; omega
          simp [hbj, hsj]
        · have hj1 : j < cs1.length := by simpa using hj
          have hsj : (cs1[j]).2.2.1 = false := by
            cases h : (cs1[j]).2.2.1; rfl
            have := huniq j hj1 h; omega
          simp [hsj]
    have hInSeen : carryInRun (stockInCells (k := k) cs2) = .seen ↔
        ∃ c : Fin N, HasCanonInCarry u2 c ∧ (cs2[c.val]'(by omega)).2.1 = true ∧
          ∀ j (hj : j < cs2.length), (cs2[j]).2.1 = true → j = c.val := by
      dsimp only [stockInCells]
      rw [carryInRun_eq_seen_iff]
      constructor
      · rintro ⟨c, hc, hbc, hsc, hpre, hpost⟩
        have hc' : c < cs2.length := by simpa using hc
        simp only [List.getElem_map] at hbc hsc
        refine ⟨⟨c, by omega⟩, ⟨hbc, fun j hj => ?_⟩, hsc, fun j hj hsj => ?_⟩
        · have hp := hpre j.val hj; simpa using hp.1
        · rcases Nat.lt_trichotomy j c with hlt | heq | hgt
          · have := (hpre j hlt).2; simp [hsj] at this
          · exact heq
          · have := hpost j (by simp [hj]) hgt; simp [hsj] at this
      · rintro ⟨c, ⟨hbc, hpre⟩, hsc, huniq⟩
        refine ⟨c.val, by simp [hlen2, c.isLt], by simp; exact hbc, by simp [hsc], fun j hj => ?_, fun j hj hgt => ?_⟩
        · have hj2 : j < cs2.length := by omega
          have hbj : (cs2[j]).1 = false := hpre ⟨j, by omega⟩ hj
          have hsj : (cs2[j]).2.1 = false := by
            cases h : (cs2[j]).2.1; rfl
            have := huniq j hj2 h; omega
          simp [hbj, hsj]
        · have hj2 : j < cs2.length := by simpa using hj
          have hsj : (cs2[j]).2.1 = false := by
            cases h : (cs2[j]).2.1; rfl
            have := huniq j hj2 h; omega
          simp [hsj]
    have hOutAll1 : carryOutRun (stockOutCells (k := k) cs1) = .all1 ↔
        (∀ j : Fin N, u1 j = true) ∧ (∀ j (hj : j < cs1.length), (cs1[j]).2.2.1 = false) := by
      dsimp only [stockOutCells]
      rw [carryOutRun_eq_all1_iff]
      constructor
      · intro h
        refine ⟨fun j => ?_, fun j hj => ?_⟩
        · have := h j.val (by simp [hlen1, j.isLt]); simp at this; exact this.1
        · have := h j (by simp [hj]); simp at this; exact this.2
      · rintro ⟨hb, hs⟩ j hj
        have hj1 : j < cs1.length := by simpa using hj
        simp only [List.getElem_map]
        exact Prod.ext (hb ⟨j, by omega⟩) (hs j hj1)
    have hInAll0 : carryInRun (stockInCells (k := k) cs2) = .all0 ↔
        (∀ j : Fin N, u2 j = false) ∧ (∀ j (hj : j < cs2.length), (cs2[j]).2.1 = false) := by
      dsimp only [stockInCells]
      rw [carryInRun_eq_all0_iff]
      constructor
      · intro h
        refine ⟨fun j => ?_, fun j hj => ?_⟩
        · have := h j.val (by simp [hlen2, j.isLt]); simp at this; exact this.1
        · have := h j (by simp [hj]); simp at this; exact this.2
      · rintro ⟨hb, hs⟩ j hj
        have hj2 : j < cs2.length := by simpa using hj
        simp only [List.getElem_map]
        exact Prod.ext (hb ⟨j, by omega⟩) (hs j hj2)
    have hSuccPos : (¬ StockBadSucc (k := k + 1) cs1 cs2) ↔ finBitVal u2 = finBitVal u1 + 1 := by
      rw [stockmeyer_succ_iff]
      dsimp only [StockBadSucc]
      constructor
      · intro hnb
        have hloc : StockLocSucc (k := k) cs1 cs2 :=
          Classical.byContradiction fun h => hnb (Or.inl h)
        have hnoCarry : ¬ (∃ c1, ∃ hc1 : c1 < cs1.length, ∃ c2, ∃ hc2 : c2 < cs2.length,
            (cs1[c1]).2.2.1 = true ∧ (cs2[c2]).2.1 = true ∧ StockNeq (cs1[c1]).2.2.2 (cs2[c2]).2.2.2) :=
          fun h => hnb (Or.inr (Or.inl h))
        have hnoAbove : ¬ (∃ c1, ∃ _hc1 : c1 < cs1.length, ∃ c2, ∃ _hc2 : c2 < cs2.length,
            (cs1[c1]).2.2.1 = true ∧ (cs2[c2]).2.1 = true ∧
            ∃ r1, ∃ hr1 : r1 < cs1.length, ∃ r2, ∃ hr2 : r2 < cs2.length,
              c1 < r1 ∧ c2 < r2 ∧ (cs1[r1]).1 ≠ (cs2[r2]).1 ∧
              StockEq (cs1[r1]).2.2.2 (cs2[r2]).2.2.2) :=
          fun h => hnb (Or.inr (Or.inr h))
        rcases hOutSeen.mp hloc.1 with ⟨c1, hc1Out, hs1, _⟩
        rcases hInSeen.mp hloc.2 with ⟨c2, hc2In, hs2, _⟩
        have hceq : c1.val = c2.val := Classical.byContradiction fun hne =>
          hnoCarry ⟨c1.val, by omega, c2.val, by omega, hs1, hs2,
            (hIdxNeq c1.val (by omega) c2.val (by omega)).mpr hne⟩
        have hcFin : c1 = c2 := Fin.ext hceq
        subst hcFin
        refine ⟨c1, hc1Out, hc2In, fun j hj => Classical.byContradiction fun hne => ?_⟩
        exact hnoAbove ⟨c1.val, by omega, c1.val, by omega, hs1, hs2,
          j.val, by omega, j.val, by omega, hj, hj, hne,
          (hIdxEq j.val (by omega) j.val (by omega)).mpr rfl⟩
      · rintro ⟨c, hcOut, hcIn, habove⟩ hbad
        have hOutAcc := (carryOutAccepts_iff (stockOutCells (k := k) cs1)).mp hV1.2.1
        have hInAcc := (carryInAccepts_iff (stockInCells (k := k) cs2)).mp hV2.2.2.1
        have hsc1 : (cs1[c.val]'(by omega)).2.2.1 = true := by
          have := (hOutAcc c.val (by simp [stockOutCells, hlen1, c.isLt])).mpr
            ⟨by simpa [stockOutCells] using hcOut.1,
              fun j hj => by simpa [stockOutCells] using hcOut.2 ⟨j, by omega⟩ hj⟩
          simpa [stockOutCells] using this
        have hsc2 : (cs2[c.val]'(by omega)).2.1 = true := by
          have := (hInAcc c.val (by simp [stockInCells, hlen2, c.isLt])).mpr
            ⟨by simpa [stockInCells] using hcIn.1,
              fun j hj => by simpa [stockInCells] using hcIn.2 ⟨j, by omega⟩ hj⟩
          simpa [stockInCells] using this
        have huniq1 : ∀ j (hj : j < cs1.length), (cs1[j]).2.2.1 = true → j = c.val := by
          intro j hj hsj
          have hcond := (hOutAcc j (by simp [stockOutCells, hj])).mp (by simpa [stockOutCells] using hsj)
          simp only [stockOutCells, List.getElem_map] at hcond
          have hcj : HasCanonOutCarry u1 ⟨j, by omega⟩ := ⟨hcond.1, fun t ht => by simpa using hcond.2 t.val ht⟩
          exact congrArg Fin.val (hasCanonOutCarry_unique u1 hcj hcOut)
        have huniq2 : ∀ j (hj : j < cs2.length), (cs2[j]).2.1 = true → j = c.val := by
          intro j hj hsj
          have hcond := (hInAcc j (by simp [stockInCells, hj])).mp (by simpa [stockInCells] using hsj)
          simp only [stockInCells, List.getElem_map] at hcond
          rcases Nat.lt_trichotomy j c.val with hlt | heq | hgt
          · have := hcIn.2 ⟨j, by omega⟩ hlt; dsimp only [u2] at this; rw [hcond.1] at this; exact nomatch this
          · exact heq
          · have := hcond.2 c.val hgt; have hc1 : (cs2[c.val]'(by omega)).1 = true := hcIn.1; simp [hc1] at this
        rcases hbad with hnotLoc | ⟨c1, hc1, c2, hc2, hs1, hs2, hneq⟩ |
            ⟨c1, hc1, c2, hc2, hs1, hs2, r1, hr1, r2, hr2, hlt1, hlt2, hdiff, heq⟩
        · exact hnotLoc ⟨hOutSeen.mpr ⟨c, hcOut, hsc1, huniq1⟩, hInSeen.mpr ⟨c, hcIn, hsc2, huniq2⟩⟩
        · have e1 := huniq1 c1 hc1 hs1; have e2 := huniq2 c2 hc2 hs2
          exact (hIdxNeq c1 hc1 c2 hc2).mp hneq (e1.trans e2.symm)
        · have e1 := huniq1 c1 hc1 hs1; have er := (hIdxEq r1 hr1 r2 hr2).mp heq
          subst er; rw [e1] at hlt1
          exact hdiff (habove ⟨r1, by omega⟩ hlt1)
    have hBadSucc : StockBadSucc (k := k + 1) cs1 cs2 ↔
        stockVal (k := k + 1) cs2 ≠ stockVal (k := k + 1) cs1 + 1 := by
      rw [hval1, hval2]
      exact ⟨fun hb h => (hSuccPos.mpr h) hb,
        fun hne => Classical.byContradiction fun hnb => hne (hSuccPos.mp hnb)⟩
    have hModSuccPos : (¬ StockBadSuccMod m (k := k + 1) cs1 cs2) ↔
        finBitVal u2 = (finBitVal u1 + 1) % 2 ^ N := by
      rw [stockmeyer_modSucc_iff]
      dsimp only [StockBadSuccMod]
      constructor
      · intro hnb
        have hloc : StockLocSuccMod (k := k) cs1 cs2 :=
          Classical.byContradiction fun h => hnb (Or.inl h)
        rcases hloc with hnon | ⟨ha1, ha0⟩
        · left
          have hnbNon : ¬ StockBadSucc (k := k + 1) cs1 cs2 := by
            rintro (h1 | h2 | h3)
            · exact h1 hnon
            · exact hnb (Or.inr (Or.inl h2))
            · exact hnb (Or.inr (Or.inr h3))
          exact (stockmeyer_succ_iff u1 u2).mp (hSuccPos.mp hnbNon)
        · right
          exact ⟨(hOutAll1.mp ha1).1, (hInAll0.mp ha0).1⟩
      · rintro (hnon | ⟨hu1, hu2⟩) hbad
        · have hnbNon : ¬ StockBadSucc (k := k + 1) cs1 cs2 :=
            hSuccPos.mpr ((stockmeyer_succ_iff u1 u2).mpr hnon)
          rcases hbad with hnotLoc | h2 | h3
          · have hloc : StockLocSucc (k := k) cs1 cs2 :=
              Classical.byContradiction fun h => hnbNon (Or.inl h)
            exact hnotLoc (Or.inl hloc)
          · exact hnbNon (Or.inr (Or.inl h2))
          · exact hnbNon (Or.inr (Or.inr h3))
        · have hOutAcc := (carryOutAccepts_iff (stockOutCells (k := k) cs1)).mp hV1.2.1
          have hInAcc := (carryInAccepts_iff (stockInCells (k := k) cs2)).mp hV2.2.2.1
          have hnoS1 : ∀ j (hj : j < cs1.length), (cs1[j]).2.2.1 = false := by
            intro j hj; cases hs : (cs1[j]).2.2.1; rfl
            have h1 := ((hOutAcc j (by simp [stockOutCells, hj])).mp (by simpa [stockOutCells] using hs)).1
            have h2 : (cs1[j]).1 = true := hu1 ⟨j, by omega⟩
            simp only [stockOutCells, List.getElem_map] at h1; rw [h2] at h1; exact nomatch h1
          have hnoS2 : ∀ j (hj : j < cs2.length), (cs2[j]).2.1 = false := by
            intro j hj; cases hs : (cs2[j]).2.1; rfl
            have h1 := ((hInAcc j (by simp [stockInCells, hj])).mp (by simpa [stockInCells] using hs)).1
            have h2 : (cs2[j]).1 = false := hu2 ⟨j, by omega⟩
            simp only [stockInCells, List.getElem_map] at h1; rw [h2] at h1; exact nomatch h1
          rcases hbad with hnotLoc | ⟨c1, hc1, _, _, hs1, _, _⟩ | ⟨c1, hc1, _, _, hs1, _, _⟩
          · exact hnotLoc (Or.inr ⟨hOutAll1.mpr ⟨hu1, hnoS1⟩, hInAll0.mpr ⟨hu2, hnoS2⟩⟩)
          · rw [hnoS1 c1 hc1] at hs1; exact nomatch hs1
          · rw [hnoS1 c1 hc1] at hs1; exact nomatch hs1
    have hBadSuccMod : StockBadSuccMod m (k := k + 1) cs1 cs2 ↔
        stockVal (k := k + 1) cs2 ≠ (stockVal (k := k + 1) cs1 + 1) % towerN m (k + 2) := by
      rw [hval1, hval2]
      have hNpow : towerN m (k + 2) = 2 ^ N := rfl
      rw [hNpow]
      exact ⟨fun hb h => (hModSuccPos.mpr h) hb,
        fun hne => Classical.byContradiction fun hnb => hne (hModSuccPos.mp hnb)⟩
    exact ⟨hNeq, hEq, hBadSucc, hBadSuccMod⟩

/-- **Non-Circular Validity Step (`lem:tree-global-sound` Step 1)**:
    A Level-`(k + 2)` tree `cs` is valid in `T_{k+2}` as soon as its Level-`(k + 1)` index children
    are valid in `T_{k+1}`, `cs` passes `StockLocalSyn m`, and adjacent indices satisfy `¬ StockBadSucc`. -/
theorem stockTree_valid_from_local_checks (m k : Nat)
    (cs : StockTree (k + 1))
    (hSyn : StockLocalSyn m cs)
    (hSubV : ∀ i (hi : i < cs.length), StockValid m (cs[i]).2.2.2)
    (hAdj : ∀ i (hi : i + 1 < cs.length),
      ¬ StockBadSucc (cs[i]'(by omega)).2.2.2 (cs[i + 1]).2.2.2) :
    StockValid m cs := by
  rcases hSyn with ⟨hpos, hOut, hIn, _, hFirst0, hLast1⟩
  have hval_i : ∀ i (hi : i < cs.length), stockVal (cs[i]).2.2.2 = i := by
    intro i; induction i with
    | zero =>
      intro hi
      dsimp only [stockVal]
      exact (listBitVal_eq_zero_iff _).mpr (hFirst0 hi)
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hv1 := hSubV i (by omega)
      have hv2 := hSubV (i + 1) hi
      have hbs := (lemma18_stockmeyer_local m hv1 hv2).2.2.1
      have hsucc : stockVal (cs[i + 1]).2.2.2 = stockVal (cs[i]'(by omega)).2.2.2 + 1 :=
        Classical.byContradiction fun hne => hAdj i hi (hbs.mpr hne)
      omega
  have hlast_max : stockVal (cs[cs.length - 1]'(by omega)).2.2.2 + 1 = towerN m (k + 1) := by
    have hVlast := hSubV (cs.length - 1) (by omega)
    have hblen := stockBits_length_of_valid hVlast
    have hmax := (listBitVal_eq_max_iff _).mpr (hLast1 (by omega))
    dsimp only [stockVal]
    rw [hblen] at hmax
    exact hmax
  have hlast_val := hval_i (cs.length - 1) (by omega)
  have hlen : cs.length = towerN m (k + 1) := by omega
  exact ⟨hlen, hOut, hIn, fun i hi => ⟨hSubV i hi, hval_i i hi⟩⟩

/-- Every subtree at depth `r` inside a `StockTree k` has valid adjacent indices (non-circular). -/
def StockAllAdjNoBug : {k : Nat} → StockTree k → Prop
  | 0, _ => True
  | _ + 1, cs =>
    (∀ i (hi : i < cs.length), StockAllAdjNoBug (cs[i]).2.2.2) ∧
    (∀ i (hi : i + 1 < cs.length), ¬ StockBadSucc (cs[i]'(by omega)).2.2.2 (cs[i + 1]).2.2.2)

/-- **Full Non-Circular Inductive Validity of Any `StockTree k`**:
    `StockLocalSyn m U ∧ StockAllAdjNoBug U → StockValid m U`. -/
theorem stockValid_of_localSyn_allAdj {m : Nat} :
    ∀ {k : Nat} {U : StockTree k}, StockLocalSyn m U → StockAllAdjNoBug U → StockValid m U
  | 0, _, hSyn, _ => hSyn
  | k + 1, cs, hSyn, hAdj =>
    stockTree_valid_from_local_checks m k cs hSyn
      (fun i hi => stockValid_of_localSyn_allAdj (hSyn.2.2.2.1 i hi) (hAdj.1 i hi))
      hAdj.2

/-- Canonical valid `StockTree k` encoding `v < towerN m (k + 1)` (used for completeness). -/
def mkValidStockTree (m : Nat) : ∀ k (v : Nat), v < towerN m (k + 1) → StockTree k
  | 0, v, _ => natToBits m v
  | k + 1, v, _ =>
    let N := towerN m (k + 1)
    let bs := natToBits N v
    (List.finRange N).map fun i =>
      let b := bs[i.val]'(by rw [natToBits_length]; exact i.isLt)
      let sOut := (!b) && (List.finRange i.val).all fun j =>
        bs[j.val]'(by rw [natToBits_length]; exact Nat.lt_trans j.isLt i.isLt)
      let sIn := b && (List.finRange i.val).all fun j =>
        !(bs[j.val]'(by rw [natToBits_length]; exact Nat.lt_trans j.isLt i.isLt))
      (b, sIn, sOut, mkValidStockTree m k i.val i.isLt)

theorem mkValidStockTree_spec (m : Nat) :
    ∀ k (v : Nat) (hv : v < towerN m (k + 1)),
      StockValid m (mkValidStockTree m k v hv) ∧ stockVal (mkValidStockTree m k v hv) = v := by
  intro k
  induction k with
  | zero =>
    intro v hv
    dsimp only [mkValidStockTree, StockValid, stockVal, stockBits]
    exact ⟨natToBits_length m v, listBitVal_natToBits m v hv⟩
  | succ k ih =>
    intro v hv
    let N := towerN m (k + 1)
    let bs := natToBits N v
    have hbslen : bs.length = N := natToBits_length N v
    have hvalbs : listBitVal bs = v := listBitVal_natToBits N v hv
    let cells : StockTree (k + 1) := (List.finRange N).map fun i : Fin N =>
      let b := bs[i.val]'(by rw [natToBits_length]; exact i.isLt)
      let sOut := (!b) && (List.finRange i.val).all fun j =>
        bs[j.val]'(by rw [natToBits_length]; exact Nat.lt_trans j.isLt i.isLt)
      let sIn := b && (List.finRange i.val).all fun j =>
        !(bs[j.val]'(by rw [natToBits_length]; exact Nat.lt_trans j.isLt i.isLt))
      (b, sIn, sOut, mkValidStockTree m k i.val i.isLt)
    change StockValid m cells ∧ stockVal cells = v
    have hclen : cells.length = N := by simp [cells]
    have hbits_eq : stockBits cells = bs := by
      apply List.ext_getElem
      · simp [stockBits, hclen, hbslen]
      · intro i hi1 hi2
        simp [stockBits, cells, bs]
    have hOut : carryOutAccepts (cells.map fun c => (c.1, c.2.2.1)) = true := by
      rw [carryOutAccepts_iff]
      intro i hi
      have hiN : i < N := by simpa [hclen] using hi
      simp only [List.getElem_map, cells, List.getElem_finRange, Bool.and_eq_true,
        Bool.not_eq_true', List.all_eq_true, List.mem_finRange, true_implies]
      constructor
      · rintro ⟨hb, hall⟩
        exact ⟨hb, fun j hj => hall ⟨j, by simpa using hj⟩⟩
      · rintro ⟨hb, hall⟩
        exact ⟨hb, fun j => hall j.val (by simpa using j.isLt)⟩
    have hIn : carryInAccepts (cells.map fun c => (c.1, c.2.1)) = true := by
      rw [carryInAccepts_iff]
      intro i hi
      have hiN : i < N := by simpa [hclen] using hi
      simp only [List.getElem_map, cells, List.getElem_finRange, Bool.and_eq_true,
        Bool.not_eq_true', List.all_eq_true, List.mem_finRange, true_implies]
      constructor
      · rintro ⟨hb, hall⟩
        exact ⟨hb, fun j hj => hall ⟨j, by simpa using hj⟩⟩
      · rintro ⟨hb, hall⟩
        exact ⟨hb, fun j => hall j.val (by simpa using j.isLt)⟩
    refine ⟨⟨hclen, hOut, hIn, fun i hi => ?_⟩, ?_⟩
    · have hiN : i < N := by simpa [hclen] using hi
      simp only [cells, List.getElem_map, List.getElem_finRange]
      exact ih i hiN
    · dsimp only [stockVal]; rw [hbits_eq, hvalbs]

theorem stockLocalSyn_of_valid {m : Nat} (hm : 0 < m) :
    ∀ {k : Nat} {U : StockTree k}, StockValid m U → StockLocalSyn m U
  | 0, _, hV => hV
  | k + 1, cs, hV => by
    have hNpos : 0 < towerN m (k + 1) := towerN_pos hm (k + 1)
    have hcspos : 0 < cs.length := by rw [hV.1]; exact hNpos
    refine ⟨hcspos, hV.2.1, hV.2.2.1,
      fun i hi => stockLocalSyn_of_valid hm (hV.2.2.2 i hi).1,
      fun h0 => (listBitVal_eq_zero_iff _).mp (hV.2.2.2 0 h0).2,
      fun hl => ?_⟩
    have hvLast := hV.2.2.2 (cs.length - 1) hl
    apply (listBitVal_eq_max_iff _).mp
    rw [stockBits_length_of_valid hvLast.1]
    have hlen := hV.1
    have hv := hvLast.2
    change stockVal (cs[cs.length - 1]).2.2.2 + 1 = towerN m (k + 1)
    omega

theorem stockAllAdjNoBug_of_valid {m : Nat} :
    ∀ {k : Nat} {U : StockTree k}, StockValid m U → StockAllAdjNoBug U
  | 0, _, _ => trivial
  | _ + 1, cs, hV =>
    ⟨fun i hi => stockAllAdjNoBug_of_valid (hV.2.2.2 i hi).1,
      fun i hi => by
        have hv1 := hV.2.2.2 i (by omega)
        have hv2 := hV.2.2.2 (i + 1) hi
        rw [(lemma18_stockmeyer_local m hv1.1 hv2.1).2.2.1]
        rw [hv1.2, hv2.2]; simp⟩

/-! ## 4. Space-Bounded ATM & Exact Bottom-Up 3-Cell Checker `D↑TA` (Appendix A.3) -/

/-- Fixed move tags stored inside the host decorated tree `t` (Appendix A.3). -/
inductive MoveTag where
  | acc | ex1 | ex2 | univ
  deriving DecidableEq

/-- Control type of each ATM state. -/
inductive CtrlType where
  | acc | ex | univ
  deriving DecidableEq

def MoveTag.matchesCtrl : MoveTag → CtrlType → Bool
  | .acc,  .acc  => true
  | .ex1,  .ex   => true
  | .ex2,  .ex   => true
  | .univ, .univ => true
  | _,     _     => false

/-- Extended tape-cell symbol (including head-present cells and wall sentinels `⊢, ⊣`). -/
inductive ExtSym (Q A : Type) where
  | wallL | wallR
  | tape (a : A)
  | head (q : Q) (a : A)
  deriving DecidableEq

/-- A space-bounded Alternating Turing Machine represented by its deterministic local 3-cell
    neighborhood rule `localNext tag left cur right branch`. -/
structure SpaceATM (Q A : Type) where
  qInit : Q
  blank : A
  ctrl : Q → CtrlType
  localNext : MoveTag → ExtSym Q A → ExtSym Q A → ExtSym Q A → Bool → ExtSym Q A

/-- Initial configuration `q_0 w_0 ... w_{m-1} ⊔^{N-m}` of length `N ≥ m ≥ 1`. -/
def SpaceATM.initCfg {Q A : Type} (M : SpaceATM Q A) (w : List A) (N : Nat) : List (ExtSym Q A) :=
  (List.finRange N).map fun p =>
    if p.val = 0 then
      if hw : 0 < w.length then .head M.qInit (w[0]'hw) else .head M.qInit M.blank
    else if hw : p.val < w.length then .tape (w[p.val]'hw)
    else .tape M.blank

/-- Cell `p` with wall sentinels `⊢` at `-1` and `⊣` at `N`. -/
def cfgLeft {Q A : Type} (cfg : List (ExtSym Q A)) (p : Nat) : ExtSym Q A :=
  if h : 0 < p ∧ p - 1 < cfg.length then cfg[p - 1]'(h.2) else .wallL

def cfgRight {Q A : Type} (cfg : List (ExtSym Q A)) (p : Nat) : ExtSym Q A :=
  if h : p + 1 < cfg.length then cfg[p + 1]'h else .wallR

/-- Valid head predicate: every cell is a tape or head symbol (no wall sentinel inside the tape),
    there is a unique head cell `hPos < cfg.length`, and its state's control type matches `tag`. -/
def ValidCfgHead {Q A : Type} (M : SpaceATM Q A) (tag : MoveTag) (cfg : List (ExtSym Q A)) : Prop :=
  (∀ p (hp : p < cfg.length), cfg[p] ≠ .wallL ∧ cfg[p] ≠ .wallR) ∧
  ∃ hPos, ∃ hh : hPos < cfg.length, ∃ q a,
    cfg[hPos] = .head q a ∧ tag.matchesCtrl (M.ctrl q) = true ∧
    ∀ p (hp : p < cfg.length), p ≠ hPos → ∃ b, cfg[p] = .tape b

/-- Plain ATM computation tree (branching arity matches `tag`). -/
inductive ATMCompTree (Q A : Type) where
  | accLeaf (cfg : List (ExtSym Q A)) : ATMCompTree Q A
  | exNode (isTwo : Bool) (cfg : List (ExtSym Q A)) (child : ATMCompTree Q A) : ATMCompTree Q A
  | univNode (cfg : List (ExtSym Q A)) (c1 c2 : ATMCompTree Q A) : ATMCompTree Q A

def ATMCompTree.rootCfg {Q A : Type} : ATMCompTree Q A → List (ExtSym Q A)
  | .accLeaf cfg => cfg
  | .exNode _ cfg _ => cfg
  | .univNode cfg _ _ => cfg

def ATMCompTree.rootTag {Q A : Type} : ATMCompTree Q A → MoveTag
  | .accLeaf _ => .acc
  | .exNode false _ _ => .ex1
  | .exNode true _ _ => .ex2
  | .univNode _ _ _ => .univ

/-- Valid ATM sub-computation tree (every configuration has length `N`, unique matching head,
    and every parent-child step obeys `M.localNext` at EVERY tape cell `0 ≤ p < N`). -/
def SpaceATM.ValidCompTree {Q A : Type} (M : SpaceATM Q A) (N : Nat) : ATMCompTree Q A → Prop
  | .accLeaf cfg =>
    cfg.length = N ∧ ValidCfgHead M .acc cfg
  | .exNode isTwo cfg c1 =>
    let tag := if isTwo then MoveTag.ex2 else MoveTag.ex1
    cfg.length = N ∧ ValidCfgHead M tag cfg ∧
    M.ValidCompTree N c1 ∧
    ∀ p (_hp : p < N) (hc : p < cfg.length) (h1 : p < c1.rootCfg.length),
      c1.rootCfg[p]'h1 = M.localNext tag (cfgLeft cfg p) (cfg[p]'hc) (cfgRight cfg p) false
  | .univNode cfg c1 c2 =>
    cfg.length = N ∧ ValidCfgHead M .univ cfg ∧
    M.ValidCompTree N c1 ∧ M.ValidCompTree N c2 ∧
    ∀ p (_hp : p < N) (hc : p < cfg.length) (h1 : p < c1.rootCfg.length) (h2 : p < c2.rootCfg.length),
      c1.rootCfg[p]'h1 = M.localNext .univ (cfgLeft cfg p) (cfg[p]'hc) (cfgRight cfg p) false ∧
      c2.rootCfg[p]'h2 = M.localNext .univ (cfgLeft cfg p) (cfg[p]'hc) (cfgRight cfg p) true

/-- Global accepting computation tree of `M` on `w` in space `N`. -/
def SpaceATM.AcceptingCompTree {Q A : Type} (M : SpaceATM Q A) (w : List A) (N : Nat)
    (τ : ATMCompTree Q A) : Prop :=
  τ.rootCfg = M.initCfg w N ∧ M.ValidCompTree N τ

/-! ### Exact Bottom-Up `(m + 1)`-State Reverse Initial-Configuration DFA (Appendix A.2) -/

/-- Partial deterministic transition of the `(m + 1)`-state reverse bottom-up DFA
    (states `Fin (w.length + 1)`: `r_m` expecting `⊔*`, down to accepting state `r_0`,
    `none` = reject sink) scanning a configuration spine from right (`N - 1`) to left (`0`).
    Handles `m = 1` cleanly (`r_1 --(q_0, w_0)--> r_0`) and uses `w_i ≠ M.blank` for determinism. -/
def initDFAStep {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) (st : Fin (w.length + 1)) (sym : ExtSym Q A) :
    Option (Fin (w.length + 1)) :=
  if h0 : st.val = 0 then
    none
  else if hm : st.val = w.length then
    if sym = .tape M.blank then some st
    else if h1 : st.val = 1 then
      if sym = .head M.qInit (w[0]'(by omega)) then some ⟨0, Nat.zero_lt_succ _⟩ else none
    else
      if sym = .tape (w[st.val - 1]'(by omega)) then some ⟨st.val - 1, by omega⟩ else none
  else if h1 : st.val = 1 then
    if sym = .head M.qInit (w[0]'(by omega)) then some ⟨0, Nat.zero_lt_succ _⟩ else none
  else
    if sym = .tape (w[st.val - 1]'(by omega)) then some ⟨st.val - 1, by omega⟩ else none

/-- Bottom-up evaluation of the `(m + 1)`-state reverse init-config DFA on a cell list `cells`
    (starting in `r_m = ⟨w.length, _⟩` at `end_cfg = []` and stepping bottom-up). -/
def initDFARun {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) : List (ExtSym Q A) → Option (Fin (w.length + 1))
  | [] => some ⟨w.length, Nat.lt_succ_self _⟩
  | sym :: rest =>
    match initDFARun M w rest with
    | none => none
    | some st => initDFAStep M w st sym

theorem initDFAState_card (m : Nat) : (FinType.elems (α := Fin (m + 1))).length = m + 1 := by
  change (finList (m + 1)).length = m + 1
  have hlen : ∀ n, (finList n).length = n := fun n => by
    induction n with
    | zero => rfl
    | succ k ih => simp [finList, ih]
  exact hlen (m + 1)

theorem initDFARun_eq_rM_iff {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) (hw : 0 < w.length)
    (hDisj : ∀ a ∈ w, a ≠ M.blank) :
    ∀ (cells : List (ExtSym Q A)),
      initDFARun M w cells = some ⟨w.length, Nat.lt_succ_self _⟩ ↔
      ∀ s ∈ cells, s = .tape M.blank
  | [] => by simp [initDFARun]
  | sym :: rest => by
    dsimp only [initDFARun]
    constructor
    · intro h
      cases hr : initDFARun M w rest with
      | none => rw [hr] at h; cases h
      | some st =>
        rw [hr] at h
        dsimp only [initDFAStep] at h
        by_cases h0 : st.val = 0
        · rw [dite_eq_left h0] at h; cases h
        · rw [dite_eq_right h0] at h
          by_cases hm : st.val = w.length
          · rw [dite_eq_left hm] at h
            by_cases hb : sym = .tape M.blank
            · rw [ite_eq_left hb] at h
              have hstEq : st = ⟨w.length, Nat.lt_succ_self _⟩ := Fin.ext hm
              rw [hstEq] at hr
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hmem
              · exact hb
              · exact (initDFARun_eq_rM_iff M w hw hDisj rest).mp hr s hmem
            · rw [ite_eq_right hb] at h
              by_cases h1 : st.val = 1
              · rw [dite_eq_left h1] at h
                by_cases hh : sym = .head M.qInit (w[0]'(by omega))
                · rw [ite_eq_left hh] at h
                  have hval : (0 : Nat) = w.length := congrArg Fin.val (Option.some.inj h)
                  omega
                · rw [ite_eq_right hh] at h; cases h
              · rw [dite_eq_right h1] at h
                by_cases ht : sym = .tape (w[st.val - 1]'(by omega))
                · rw [ite_eq_left ht] at h
                  have hval : st.val - 1 = w.length := congrArg Fin.val (Option.some.inj h)
                  omega
                · rw [ite_eq_right ht] at h; cases h
          · rw [dite_eq_right hm] at h
            by_cases h1 : st.val = 1
            · rw [dite_eq_left h1] at h
              by_cases hh : sym = .head M.qInit (w[0]'(by omega))
              · rw [ite_eq_left hh] at h
                have hval : (0 : Nat) = w.length := congrArg Fin.val (Option.some.inj h)
                omega
              · rw [ite_eq_right hh] at h; cases h
            · rw [dite_eq_right h1] at h
              by_cases ht : sym = .tape (w[st.val - 1]'(by omega))
              · rw [ite_eq_left ht] at h
                have hval : st.val - 1 = w.length := congrArg Fin.val (Option.some.inj h)
                have hstLt := st.isLt
                omega
              · rw [ite_eq_right ht] at h; cases h
    · intro hall
      have hsym : sym = .tape M.blank := hall sym List.mem_cons_self
      have hrest : initDFARun M w rest = some ⟨w.length, Nat.lt_succ_self _⟩ :=
        (initDFARun_eq_rM_iff M w hw hDisj rest).mpr (fun s hs => hall s (List.mem_cons_of_mem _ hs))
      rw [hrest]
      dsimp only [initDFAStep]
      rw [dite_eq_right (by omega : ¬ (w.length = 0)), dite_eq_left rfl, ite_eq_left hsym]

/-- General suffix invariant of the `(m + 1)`-state reverse DFA for any state `i < w.length`:
    `initDFARun M w cells = some ⟨i, _⟩` iff `cells` is `w[i..m-1]` (with head at `i = 0`) followed by `⊔*`! -/
theorem initDFARun_eq_lt_iff {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) (hw : 0 < w.length)
    (hDisj : ∀ a ∈ w, a ≠ M.blank) :
    ∀ (cells : List (ExtSym Q A)) (i : Nat) (hi : i < w.length),
      initDFARun M w cells = some ⟨i, by omega⟩ ↔
      w.length - i ≤ cells.length ∧
      (∀ p (hp : p < cells.length),
        cells[p]'hp =
          if i + p = 0 then .head M.qInit (w[0]'hw)
          else if hlt : i + p < w.length then .tape (w[i + p]'hlt)
          else .tape M.blank)
  | [], i, hi => by
    dsimp only [initDFARun]
    constructor
    · intro h
      have hval : w.length = i := congrArg Fin.val (Option.some.inj h)
      omega
    · rintro ⟨hlen, _⟩; simp at hlen; omega
  | sym :: rest, i, hi => by
    dsimp only [initDFARun]
    have hNeBlank : ∀ j (hj : j < w.length), w[j]'hj ≠ M.blank :=
      fun j hj => hDisj (w[j]'hj) (List.getElem_mem hj)
    constructor
    · intro h
      cases hr : initDFARun M w rest with
      | none => rw [hr] at h; cases h
      | some st =>
        rw [hr] at h
        dsimp only [initDFAStep] at h
        by_cases h0 : st.val = 0
        · rw [dite_eq_left h0] at h; cases h
        · rw [dite_eq_right h0] at h
          have hstep : st.val = i + 1 ∧
              sym = (if i = 0 then .head M.qInit (w[0]'hw) else .tape (w[i]'hi)) := by
            by_cases hm : st.val = w.length
            · rw [dite_eq_left hm] at h
              by_cases hb : sym = .tape M.blank
              · rw [ite_eq_left hb] at h
                have hval : st.val = i := congrArg Fin.val (Option.some.inj h)
                omega
              · rw [ite_eq_right hb] at h
                by_cases h1 : st.val = 1
                · rw [dite_eq_left h1] at h
                  by_cases hh : sym = .head M.qInit (w[0]'(by omega))
                  · rw [ite_eq_left hh] at h
                    have hi0 : i = 0 := (congrArg Fin.val (Option.some.inj h)).symm
                    exact ⟨by omega, by simp [hi0, hh]⟩
                  · rw [ite_eq_right hh] at h; cases h
                · rw [dite_eq_right h1] at h
                  by_cases ht : sym = .tape (w[st.val - 1]'(by omega))
                  · rw [ite_eq_left ht] at h
                    have hiEq : st.val - 1 = i := congrArg Fin.val (Option.some.inj h)
                    exact ⟨by omega, by rw [ite_eq_right (by omega : ¬ (i = 0))]; simpa [hiEq] using ht⟩
                  · rw [ite_eq_right ht] at h; cases h
            · rw [dite_eq_right hm] at h
              by_cases h1 : st.val = 1
              · rw [dite_eq_left h1] at h
                by_cases hh : sym = .head M.qInit (w[0]'(by omega))
                · rw [ite_eq_left hh] at h
                  have hi0 : i = 0 := (congrArg Fin.val (Option.some.inj h)).symm
                  exact ⟨by omega, by simp [hi0, hh]⟩
                · rw [ite_eq_right hh] at h; cases h
              · rw [dite_eq_right h1] at h
                by_cases ht : sym = .tape (w[st.val - 1]'(by omega))
                · rw [ite_eq_left ht] at h
                  have hiEq : st.val - 1 = i := congrArg Fin.val (Option.some.inj h)
                  exact ⟨by omega, by rw [ite_eq_right (by omega : ¬ (i = 0))]; simpa [hiEq] using ht⟩
                · rw [ite_eq_right ht] at h; cases h
          rcases hstep with ⟨hstVal, hsym⟩
          by_cases hmNext : i + 1 = w.length
          · have hstEq : st = ⟨w.length, Nat.lt_succ_self _⟩ := Fin.ext (show st.val = w.length by omega)
            rw [hstEq] at hr
            have hallB := (initDFARun_eq_rM_iff M w hw hDisj rest).mp hr
            refine ⟨by simp; omega, fun p hp => ?_⟩
            cases p with
            | zero =>
              simp only [List.getElem_cons_zero, Nat.add_zero]
              by_cases hi0 : i = 0
              · rw [ite_eq_left hi0]; simpa [hi0] using hsym
              · rw [ite_eq_right hi0, dite_eq_left hi]; simpa [hi0] using hsym
            | succ p' =>
              simp only [List.getElem_cons_succ]
              have hp' : p' < rest.length := by simp at hp; omega
              rw [ite_eq_right (by omega : ¬ (i + (p' + 1) = 0)),
                  dite_eq_right (by omega : ¬ (i + (p' + 1) < w.length))]
              exact hallB (rest[p']'hp') (List.getElem_mem hp')
          · have hi1 : i + 1 < w.length := by omega
            have hstEq : st = ⟨i + 1, by omega⟩ := Fin.ext hstVal
            rw [hstEq] at hr
            rcases (initDFARun_eq_lt_iff M w hw hDisj rest (i + 1) hi1).mp hr with ⟨hlenR, hcellsR⟩
            refine ⟨by simp; omega, fun p hp => ?_⟩
            cases p with
            | zero =>
              simp only [List.getElem_cons_zero, Nat.add_zero]
              by_cases hi0 : i = 0
              · rw [ite_eq_left hi0]; simpa [hi0] using hsym
              · rw [ite_eq_right hi0, dite_eq_left hi]; simpa [hi0] using hsym
            | succ p' =>
              simp only [List.getElem_cons_succ]
              have hp' : p' < rest.length := by simp at hp; omega
              have hR := hcellsR p' hp'
              have hidx : i + 1 + p' = i + (p' + 1) := by omega
              rw [hR]
              rw [ite_eq_right (by omega : ¬ (i + 1 + p' = 0)),
                  ite_eq_right (by omega : ¬ (i + (p' + 1) = 0))]
              by_cases hlt : i + (p' + 1) < w.length
              · rw [dite_eq_left (by omega : i + 1 + p' < w.length), dite_eq_left hlt]
                simp only [hidx]
              · rw [dite_eq_right (by omega : ¬ (i + 1 + p' < w.length)), dite_eq_right hlt]
    · rintro ⟨hlen, hcells⟩
      have hsym0 := hcells 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at hsym0
      by_cases hmNext : i + 1 = w.length
      · have hrestB : ∀ s ∈ rest, s = .tape M.blank := by
          intro s hs
          rcases List.getElem_of_mem hs with ⟨p', hp', rfl⟩
          have h := hcells (p' + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at h
          rw [ite_eq_right (by omega : ¬ (i + (p' + 1) = 0)),
              dite_eq_right (by omega : ¬ (i + (p' + 1) < w.length))] at h
          exact h
        have hr := (initDFARun_eq_rM_iff M w hw hDisj rest).mpr hrestB
        rw [hr]; dsimp only [initDFAStep]
        rw [dite_eq_right (by omega : ¬ (w.length = 0)), dite_eq_left rfl]
        by_cases hi0 : i = 0
        · rw [ite_eq_left hi0] at hsym0
          rw [ite_eq_right (by rw [hsym0]; intro h; cases h),
              dite_eq_left (by omega : w.length = 1), ite_eq_left hsym0]
          congr 1; exact Fin.ext hi0.symm
        · rw [ite_eq_right hi0, dite_eq_left hi] at hsym0
          have hneB : sym ≠ .tape M.blank := by
            rw [hsym0]; intro h; exact hNeBlank i hi (ExtSym.tape.inj h)
          rw [ite_eq_right hneB, dite_eq_right (by omega : ¬ (w.length = 1))]
          have hidx : w.length - 1 = i := by omega
          have hsym' : sym = .tape (w[w.length - 1]'(by omega)) := by rw [hsym0]; simp only [hidx]
          rw [ite_eq_left hsym']
          congr 1; exact Fin.ext hidx
      · have hi1 : i + 1 < w.length := by omega
        have hr : initDFARun M w rest = some ⟨i + 1, by omega⟩ := by
          apply (initDFARun_eq_lt_iff M w hw hDisj rest (i + 1) hi1).mpr
          refine ⟨by simp at hlen; omega, fun p' hp' => ?_⟩
          have h := hcells (p' + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at h
          rw [h, ite_eq_right (by omega : ¬ (i + (p' + 1) = 0)),
              ite_eq_right (by omega : ¬ (i + 1 + p' = 0))]
          have hidx : i + (p' + 1) = i + 1 + p' := by omega
          by_cases hlt : i + 1 + p' < w.length
          · rw [dite_eq_left (by omega : i + (p' + 1) < w.length), dite_eq_left hlt]
            simp only [hidx]
          · rw [dite_eq_right (by omega : ¬ (i + (p' + 1) < w.length)), dite_eq_right hlt]
        rw [hr]; dsimp only [initDFAStep]
        rw [dite_eq_right (by omega : ¬ (i + 1 = 0)), dite_eq_right hmNext]
        by_cases hi0 : i = 0
        · rw [ite_eq_left hi0] at hsym0
          rw [dite_eq_left (by omega : i + 1 = 1), ite_eq_left hsym0]
          congr 1; exact Fin.ext hi0.symm
        · rw [ite_eq_right hi0, dite_eq_left hi] at hsym0
          rw [dite_eq_right (by omega : ¬ (i + 1 = 1))]
          have hsym' : sym = .tape (w[i + 1 - 1]'(by omega)) := by simpa using hsym0
          rw [ite_eq_left hsym']
          congr 1

/-- **Exactness of the `(m + 1)`-State Reverse Initial-Configuration DFA (Appendix A.2)**:
    For any input `w` of length `m ≥ 1` disjoint from `M.blank`, and any configuration spine
    `cells` of length `N ≥ m`, the bottom-up reverse `(m + 1)`-state DFA accepts `cells`
    if and only if `cells = M.initCfg w N`! -/
theorem initDFARun_accepts_iff {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) (m N : Nat) (hm : 0 < m)
    (hw : w.length = m) (hDisj : ∀ a ∈ w, a ≠ M.blank)
    (cells : List (ExtSym Q A)) (hLen : cells.length = N) (hmN : m ≤ N) :
    initDFARun M w cells = some ⟨0, Nat.zero_lt_succ _⟩ ↔ cells = M.initCfg w N := by
  have hwPos : 0 < w.length := by omega
  rw [initDFARun_eq_lt_iff M w hwPos hDisj cells 0 hwPos]
  constructor
  · rintro ⟨_, hcells⟩
    apply List.ext_getElem
    · simp [SpaceATM.initCfg, hLen]
    · intro p hp1 hp2
      rw [hcells p hp1]
      simp only [SpaceATM.initCfg, List.getElem_map, List.getElem_finRange, Fin.val_cast,
        Nat.zero_add, hwPos, dite_true]
  · intro heq
    refine ⟨by omega, fun p hp => ?_⟩
    have h1 := congrArg (fun l => l[p]?) heq
    rw [List.getElem?_eq_getElem hp] at h1
    have hpN : p < (M.initCfg w N).length := by simp [SpaceATM.initCfg]; omega
    rw [List.getElem?_eq_getElem hpN] at h1
    have hget := Option.some.inj h1
    rw [hget]
    simp only [SpaceATM.initCfg, List.getElem_map, List.getElem_finRange, Fin.val_cast,
      Nat.zero_add, hwPos, dite_true]

/-! ### Exact Bottom-Up 3-Cell Checker `D↑TA` (Appendix A.3) -/

/-- Head-count state: `0` heads seen, `1` valid matching head seen, or `rej`. -/
inductive HdState where
  | zero | one | rej
  deriving DecidableEq

/-- Exact four-phase `st_•` state from Appendix A.3 (`wait`, `atBullet`, `done`, plus `rej`). -/
inductive BulletPhase (Q A : Type) where
  | wait (below : ExtSym Q A)
  | atBullet (cur below : ExtSym Q A)
  | done (bul : ExtSym Q A)
  | rej
  deriving DecidableEq

structure CfgDTAState (Q A : Type) where
  hd : HdState
  phase : BulletPhase Q A
  deriving DecidableEq

/-- Single cell check: does `(left, cur, right)` transition under `tag` to exported child symbol(s)? -/
def check3CellRule {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (tag : MoveTag) (c1 c2 : Option (ExtSym Q A))
    (left cur right : ExtSym Q A) : Bool :=
  match tag with
  | .acc => true
  | .ex1 | .ex2 =>
    match c1 with
    | some s1 => decide (s1 = M.localNext tag left cur right false)
    | none => false
  | .univ =>
    match c1, c2 with
    | some s1, some s2 =>
      decide (s1 = M.localNext .univ left cur right false) &&
      decide (s2 = M.localNext .univ left cur right true)
    | _, _ => false

/-- Deterministic bottom-up step on one tape cell `(sym, isBullet)` (Appendix A.3). -/
def cfgCellStep {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (tag : MoveTag) (c1 c2 : Option (ExtSym Q A))
    (sym : ExtSym Q A) (isBul : Bool) (st : CfgDTAState Q A) : CfgDTAState Q A :=
  let hd' :=
    match sym with
    | .wallL | .wallR => HdState.rej
    | .tape _ => st.hd
    | .head q _ =>
      if st.hd == .zero && tag.matchesCtrl (M.ctrl q) then .one else .rej
  let ph' :=
    match st.phase, isBul with
    | .wait _below, false => .wait sym
    | .wait below, true  => .atBullet sym below
    | .atBullet cur below, false =>
      if check3CellRule M tag c1 c2 sym cur below then .done cur else .rej
    | .atBullet _ _, true => .rej
    | .done bul, false => .done bul
    | .done _, true => .rej
    | .rej, _ => .rej
  ⟨hd', ph'⟩

/-- Bottom-up run along a configuration spine `cells : List (ExtSym Q A × Bool)`
    starting at `end_cfg` with `⟨.zero, .wait .wallR⟩`. -/
def cfgDTARun {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (tag : MoveTag) (c1 c2 : Option (ExtSym Q A))
    (cells : List (ExtSym Q A × Bool)) : CfgDTAState Q A :=
  cells.foldr (fun c st => cfgCellStep M tag c1 c2 c.1 c.2 st) ⟨.zero, .wait .wallR⟩

/-- Exact parent/root boundary acceptance & exported `•`-symbol (Appendix A.3 step 4):
    handles cell `0` being `•`-marked (`atBullet σ0 σ1` checked against `⊢ = .wallL`)
    or exporting `done σ_p`. -/
def cfgRootExport {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (tag : MoveTag) (c1 c2 : Option (ExtSym Q A))
    (st : CfgDTAState Q A) : Option (ExtSym Q A) :=
  if st.hd != .one then none
  else
    match st.phase with
    | .atBullet cur below =>
      if check3CellRule M tag c1 c2 .wallL cur below then some cur else none
    | .done bul => some bul
    | _ => none

/-- Exact `hd`-component characterization of `cfgDTARun`. -/
theorem cfgDTARun_hd_zero_iff {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (tag : MoveTag) (c1 c2 : Option (ExtSym Q A)) :
    ∀ (cells : List (ExtSym Q A × Bool)),
      (cfgDTARun M tag c1 c2 cells).hd = .zero ↔
        ∀ p (hp : p < cells.length), ∃ b, (cells[p]).1 = .tape b
  | [] => by simp [cfgDTARun]
  | (sym, bul) :: rest => by
    change (cfgCellStep M tag c1 c2 sym bul (cfgDTARun M tag c1 c2 rest)).hd = .zero ↔ _
    dsimp only [cfgCellStep]
    constructor
    · intro h
      cases sym with
      | wallL => exact nomatch h
      | wallR => exact nomatch h
      | head q a =>
        by_cases hc : (cfgDTARun M tag c1 c2 rest).hd == .zero && tag.matchesCtrl (M.ctrl q)
        · simp [hc] at h
        · simp [hc] at h
      | tape b =>
        have ih := (cfgDTARun_hd_zero_iff M tag c1 c2 rest).mp h
        intro p hp
        cases p with
        | zero => exact ⟨b, rfl⟩
        | succ p' => exact ih p' (Nat.lt_of_succ_lt_succ hp)
    · intro hall
      rcases hall 0 (Nat.zero_lt_succ _) with ⟨b, hb⟩
      change sym = .tape b at hb
      subst hb
      exact (cfgDTARun_hd_zero_iff M tag c1 c2 rest).mpr fun p hp => hall (p + 1) (Nat.succ_lt_succ hp)

theorem cfgDTARun_hd_one_iff {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (tag : MoveTag) (c1 c2 : Option (ExtSym Q A)) :
    ∀ (cells : List (ExtSym Q A × Bool)),
      (cfgDTARun M tag c1 c2 cells).hd = .one ↔ ValidCfgHead M tag (cells.map Prod.fst)
  | [] => by
    simp only [cfgDTARun, ValidCfgHead, List.map_nil, List.length_nil]
    constructor
    · intro h; exact nomatch h
    · rintro ⟨_, p, hp, _⟩; exact absurd hp (Nat.not_lt_zero _)
  | (sym, bul) :: rest => by
    change (cfgCellStep M tag c1 c2 sym bul (cfgDTARun M tag c1 c2 rest)).hd = .one ↔ _
    dsimp only [cfgCellStep]
    constructor
    · intro h
      cases sym with
      | wallL => exact nomatch h
      | wallR => exact nomatch h
      | tape b =>
        rcases (cfgDTARun_hd_one_iff M tag c1 c2 rest).mp h with ⟨hnowall, hp0, hlt0, q, a, hq, hm, hrest⟩
        refine ⟨fun p hp => ?_, hp0 + 1, by simp at hlt0 ⊢; exact hlt0, q, a, ?_, hm, fun p hp hne => ?_⟩
        · cases p with
          | zero => exact ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩
          | succ p' => exact hnowall p' (by simp at hp ⊢; omega)
        · simpa using hq
        · cases p with
          | zero => exact ⟨b, rfl⟩
          | succ p' => exact hrest p' (by simp at hp ⊢; omega) (by omega)
      | head q a =>
        have hcond : (cfgDTARun M tag c1 c2 rest).hd = .zero ∧ tag.matchesCtrl (M.ctrl q) = true := by
          by_cases hc : (cfgDTARun M tag c1 c2 rest).hd == .zero && tag.matchesCtrl (M.ctrl q)
          · simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc
          · simp [hc] at h
        have hzero := (cfgDTARun_hd_zero_iff M tag c1 c2 rest).mp hcond.1
        refine ⟨fun p hp => ?_, 0, Nat.zero_lt_succ _, q, a, rfl, hcond.2, fun p hp hne => ?_⟩
        · cases p with
          | zero => exact ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩
          | succ p' =>
            rcases hzero p' (by simp at hp; omega) with ⟨b, hb⟩
            simp only [List.map_cons, List.getElem_cons_succ, List.getElem_map, hb]
            exact ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩
        · cases p with
          | zero => exact absurd rfl hne
          | succ p' =>
            rcases hzero p' (by simp at hp; omega) with ⟨b, hb⟩
            exact ⟨b, by simp [hb]⟩
    · rintro ⟨_, hPos, hlt, q, a, hq, hm, hother⟩
      cases hPos with
      | zero =>
        simp only [List.map_cons, List.getElem_cons_zero] at hq
        subst hq
        have hrest0 : (cfgDTARun M tag c1 c2 rest).hd = .zero := by
          apply (cfgDTARun_hd_zero_iff M tag c1 c2 rest).mpr
          intro p hp
          rcases hother (p + 1) (by simp; omega) (by omega) with ⟨b, hb⟩
          exact ⟨b, by simpa using hb⟩
        simp [hrest0, hm]
      | succ p' =>
        rcases hother 0 (Nat.zero_lt_succ _) (by omega) with ⟨b, hb⟩
        simp only [List.map_cons, List.getElem_cons_zero] at hb
        subst hb
        apply (cfgDTARun_hd_one_iff M tag c1 c2 rest).mpr
        refine ⟨fun p hp => ?_, p', by simp at hlt ⊢; omega, q, a, by simpa using hq, hm, fun p hp hne => ?_⟩
        · by_cases heq : p = p'
          · subst heq; simp only [List.map_cons, List.getElem_cons_succ] at hq
            rw [hq]; exact ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩
          · rcases hother (p + 1) (by simp at hp ⊢; omega) (by omega) with ⟨b', hb'⟩
            simp only [List.map_cons, List.getElem_cons_succ] at hb'
            rw [hb']; exact ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩
        · rcases hother (p + 1) (by simp at hp ⊢; omega) (by omega) with ⟨b', hb'⟩
          exact ⟨b', by simpa using hb'⟩

/-- Exact `phase`-component characterization of `cfgDTARun` (`wait`, `atBullet`, `done`). -/
theorem cfgDTARun_wait_iff {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (tag : MoveTag) (c1 c2 : Option (ExtSym Q A)) :
    ∀ (cells : List (ExtSym Q A × Bool)) (s : ExtSym Q A),
      (cfgDTARun M tag c1 c2 cells).phase = .wait s ↔
        (∀ p (hp : p < cells.length), (cells[p]).2 = false) ∧
        s = (if h : 0 < cells.length then (cells[0]'h).1 else .wallR)
  | [], s => by simp [cfgDTARun]; exact eq_comm
  | (sym, bul) :: rest, s => by
    change (cfgCellStep M tag c1 c2 sym bul (cfgDTARun M tag c1 c2 rest)).phase = .wait s ↔ _
    dsimp only [cfgCellStep]
    constructor
    · intro h
      have hcases : (∃ w, (cfgDTARun M tag c1 c2 rest).phase = .wait w) ∧ bul = false ∧ s = sym := by
        cases hph : (cfgDTARun M tag c1 c2 rest).phase <;> cases bul <;> simp [hph] at h ⊢
        · exact h.symm
        · split at h <;> exact nomatch h
      rcases hcases with ⟨⟨w, hw⟩, rfl, rfl⟩
      have hrest := ((cfgDTARun_wait_iff M tag c1 c2 rest w).mp hw).1
      refine ⟨fun p hp => ?_, rfl⟩
      cases p with
      | zero => rfl
      | succ p' => exact hrest p' (Nat.lt_of_succ_lt_succ hp)
    · rintro ⟨hno, rfl⟩
      have hb0 : bul = false := hno 0 (Nat.zero_lt_succ _)
      subst hb0
      let w := if h : 0 < rest.length then (rest[0]'h).1 else .wallR
      have hw : (cfgDTARun M tag c1 c2 rest).phase = .wait w :=
        (cfgDTARun_wait_iff M tag c1 c2 rest w).mpr ⟨fun p hp => hno (p + 1) (Nat.succ_lt_succ hp), rfl⟩
      rw [hw]

theorem cfgDTARun_atBullet_iff {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (tag : MoveTag) (c1 c2 : Option (ExtSym Q A)) :
    ∀ (cells : List (ExtSym Q A × Bool)) (cur below : ExtSym Q A),
      (cfgDTARun M tag c1 c2 cells).phase = .atBullet cur below ↔
        ∃ h0 : 0 < cells.length,
          (cells[0]'h0).1 = cur ∧ (cells[0]'h0).2 = true ∧
          below = cfgRight (cells.map Prod.fst) 0 ∧
          ∀ p (hp : p < cells.length), 0 < p → (cells[p]).2 = false
  | [], _, _ => by simp [cfgDTARun]
  | (sym, bul) :: rest, cur, below => by
    change (cfgCellStep M tag c1 c2 sym bul (cfgDTARun M tag c1 c2 rest)).phase = .atBullet cur below ↔ _
    dsimp only [cfgCellStep]
    constructor
    · intro h
      have hcases : (cfgDTARun M tag c1 c2 rest).phase = .wait below ∧ bul = true ∧ sym = cur := by
        cases hph : (cfgDTARun M tag c1 c2 rest).phase <;> cases bul <;> simp [hph] at h ⊢
        · exact ⟨h.2, h.1⟩
        · split at h <;> exact nomatch h
      rcases hcases with ⟨hw, rfl, rfl⟩
      rcases (cfgDTARun_wait_iff M tag c1 c2 rest below).mp hw with ⟨hno, rfl⟩
      refine ⟨Nat.zero_lt_succ _, rfl, rfl, ?_, fun p hp hgt => ?_⟩
      · dsimp only [cfgRight]
        by_cases h1 : 0 < rest.length
        · have h2 : 1 < (((sym, true) :: rest).map Prod.fst).length := by simp; omega
          rw [dite_eq_left h1, dite_eq_left h2]; simp
        · have h2 : ¬ (1 < (((sym, true) :: rest).map Prod.fst).length) := by intro h; simp at h; omega
          rw [dite_eq_right h1, dite_eq_right h2]
      · cases p with
        | zero => omega
        | succ p' => exact hno p' (Nat.lt_of_succ_lt_succ hp)
    · rintro ⟨_, rfl, rfl, hbel, hno⟩
      have hbel' : below = if h : 0 < rest.length then (rest[0]'h).1 else .wallR := by
        rw [hbel]; dsimp only [cfgRight]
        by_cases h1 : 0 < rest.length
        · have h2 : 1 < (((sym, true) :: rest).map Prod.fst).length := by simp; omega
          rw [dite_eq_left h2, dite_eq_left h1]; simp
        · have h2 : ¬ (1 < (((sym, true) :: rest).map Prod.fst).length) := by intro h; simp at h; omega
          rw [dite_eq_right h2, dite_eq_right h1]
      have hw : (cfgDTARun M tag c1 c2 rest).phase = .wait below :=
        (cfgDTARun_wait_iff M tag c1 c2 rest below).mpr
          ⟨fun p hp => hno (p + 1) (Nat.succ_lt_succ hp) (Nat.zero_lt_succ _), hbel'⟩
      rw [hw]; rfl

theorem cfgDTARun_done_iff {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (tag : MoveTag) (c1 c2 : Option (ExtSym Q A)) :
    ∀ (cells : List (ExtSym Q A × Bool)) (bul : ExtSym Q A),
      (cfgDTARun M tag c1 c2 cells).phase = .done bul ↔
        ∃ p, ∃ hp : p < cells.length, 0 < p ∧
          (cells[p]).1 = bul ∧ (cells[p]).2 = true ∧
          (∀ j (hj : j < cells.length), j ≠ p → (cells[j]).2 = false) ∧
          check3CellRule M tag c1 c2
            (cfgLeft (cells.map Prod.fst) p) (cells[p]).1 (cfgRight (cells.map Prod.fst) p) = true
  | [], _ => by simp [cfgDTARun]
  | (sym, isBul) :: rest, bul => by
    change (cfgCellStep M tag c1 c2 sym isBul (cfgDTARun M tag c1 c2 rest)).phase = .done bul ↔ _
    dsimp only [cfgCellStep]
    constructor
    · intro h
      have hcases : (isBul = false ∧ ∃ below,
            (cfgDTARun M tag c1 c2 rest).phase = .atBullet bul below ∧
            check3CellRule M tag c1 c2 sym bul below = true) ∨
          (isBul = false ∧ (cfgDTARun M tag c1 c2 rest).phase = .done bul) := by
        cases hph : (cfgDTARun M tag c1 c2 rest).phase <;> cases isBul <;> simp [hph] at h ⊢
        · rename_i cur below
          by_cases hchk : check3CellRule M tag c1 c2 sym cur below = true
          · simp [hchk] at h; subst h; exact ⟨below, ⟨rfl, rfl⟩, hchk⟩
          · simp [hchk] at h
        · subst h; rfl
      rcases hcases with ⟨rfl, below, hat, hchk⟩ | ⟨rfl, hdn⟩
      · rcases (cfgDTARun_atBullet_iff M tag c1 c2 rest bul below).mp hat with
          ⟨h0, hcur, hbt, hbel, hno⟩
        refine ⟨1, Nat.succ_lt_succ h0, Nat.zero_lt_succ _, hcur, hbt, fun j hj hne => ?_, ?_⟩
        · cases j with
          | zero => rfl
          | succ j' => exact hno j' (Nat.lt_of_succ_lt_succ hj) (by omega)
        · have hL : cfgLeft (((sym, false) :: rest).map Prod.fst) 1 = sym := by
            simp [cfgLeft]
          have hR : cfgRight (((sym, false) :: rest).map Prod.fst) 1 = below := by
            rw [hbel]; dsimp only [cfgRight]
            by_cases h1 : 1 < rest.length
            · have h2 : 1 + 1 < (((sym, false) :: rest).map Prod.fst).length := by simp; omega
              have h3 : 0 + 1 < (rest.map Prod.fst).length := by simp; omega
              rw [dite_eq_left h2, dite_eq_left h3]; rfl
            · have h2 : ¬ (1 + 1 < (((sym, false) :: rest).map Prod.fst).length) := by simp; omega
              have h3 : ¬ (0 + 1 < (rest.map Prod.fst).length) := by simp; omega
              rw [dite_eq_right h2, dite_eq_right h3]
          rw [hL, hR]; simpa [hcur] using hchk
      · rcases (cfgDTARun_done_iff M tag c1 c2 rest bul).mp hdn with
          ⟨p, hp, hpos, hcur, hbt, hno, hchk⟩
        refine ⟨p + 1, Nat.succ_lt_succ hp, Nat.zero_lt_succ _, hcur, hbt, fun j hj hne => ?_, ?_⟩
        · cases j with
          | zero => rfl
          | succ j' => exact hno j' (Nat.lt_of_succ_lt_succ hj) (by omega)
        · have hL : cfgLeft (((sym, false) :: rest).map Prod.fst) (p + 1) =
              cfgLeft (rest.map Prod.fst) p := by
            dsimp only [cfgLeft]
            have h1 : 0 < p + 1 ∧ p + 1 - 1 < (((sym, false) :: rest).map Prod.fst).length := by simp; omega
            have h2 : 0 < p ∧ p - 1 < (rest.map Prod.fst).length := by simp; omega
            rw [dite_eq_left h1, dite_eq_left h2]
            cases p with | zero => omega | succ p' => simp
          have hR : cfgRight (((sym, false) :: rest).map Prod.fst) (p + 1) =
              cfgRight (rest.map Prod.fst) p := by
            dsimp only [cfgRight]
            by_cases h1 : p + 1 < rest.length
            · have h2 : p + 1 + 1 < (((sym, false) :: rest).map Prod.fst).length := by simp; omega
              have h3 : p + 1 < (rest.map Prod.fst).length := by simp; omega
              rw [dite_eq_left h2, dite_eq_left h3]; rfl
            · have h2 : ¬ (p + 1 + 1 < (((sym, false) :: rest).map Prod.fst).length) := by simp; omega
              have h3 : ¬ (p + 1 < (rest.map Prod.fst).length) := by simp; omega
              rw [dite_eq_right h2, dite_eq_right h3]
          rw [hL, hR]; simpa using hchk
    · rintro ⟨p, hp, hpos, hcur, hbt, hno, hchk⟩
      have hb0 : isBul = false := hno 0 (Nat.zero_lt_succ _) (by omega)
      subst hb0
      cases p with
      | zero => omega
      | succ p' =>
        cases p' with
        | zero =>
          have h0 : 0 < rest.length := Nat.lt_of_succ_lt_succ hp
          have hat : (cfgDTARun M tag c1 c2 rest).phase =
              .atBullet bul (cfgRight (rest.map Prod.fst) 0) :=
            (cfgDTARun_atBullet_iff M tag c1 c2 rest bul _).mpr
              ⟨h0, hcur, hbt, rfl, fun j hj hgt => hno (j + 1) (Nat.succ_lt_succ hj) (by omega)⟩
          have hL : cfgLeft (((sym, false) :: rest).map Prod.fst) 1 = sym := by simp [cfgLeft]
          have hR : cfgRight (((sym, false) :: rest).map Prod.fst) 1 = cfgRight (rest.map Prod.fst) 0 := by
            dsimp only [cfgRight]
            by_cases h1 : 1 < rest.length
            · have h2 : 1 + 1 < (((sym, false) :: rest).map Prod.fst).length := by simp; omega
              have h3 : 0 + 1 < (rest.map Prod.fst).length := by simp; omega
              rw [dite_eq_left h2, dite_eq_left h3]; rfl
            · have h2 : ¬ (1 + 1 < (((sym, false) :: rest).map Prod.fst).length) := by simp; omega
              have h3 : ¬ (0 + 1 < (rest.map Prod.fst).length) := by simp; omega
              rw [dite_eq_right h2, dite_eq_right h3]
          rw [hL, hR] at hchk
          rw [hat]; dsimp only; rw [hcur] at hchk; simp [hchk]
        | succ p'' =>
          have hdn : (cfgDTARun M tag c1 c2 rest).phase = .done bul := by
            apply (cfgDTARun_done_iff M tag c1 c2 rest bul).mpr
            refine ⟨p'' + 1, Nat.lt_of_succ_lt_succ hp, Nat.zero_lt_succ _, hcur, hbt,
              fun j hj hne => hno (j + 1) (Nat.succ_lt_succ hj) (by omega), ?_⟩
            have hlen' : p'' + 1 < rest.length := Nat.lt_of_succ_lt_succ hp
            have hL : cfgLeft (((sym, false) :: rest).map Prod.fst) (p'' + 2) =
                cfgLeft (rest.map Prod.fst) (p'' + 1) := by
              dsimp only [cfgLeft]
              have h1 : 0 < p'' + 2 ∧ p'' + 2 - 1 < (((sym, false) :: rest).map Prod.fst).length := by simp; omega
              have h2 : 0 < p'' + 1 ∧ p'' + 1 - 1 < (rest.map Prod.fst).length := by simp; omega
              rw [dite_eq_left h1, dite_eq_left h2]; simp
            have hR : cfgRight (((sym, false) :: rest).map Prod.fst) (p'' + 2) =
                cfgRight (rest.map Prod.fst) (p'' + 1) := by
              dsimp only [cfgRight]
              by_cases h1 : p'' + 2 < rest.length
              · have h2 : p'' + 2 + 1 < (((sym, false) :: rest).map Prod.fst).length := by simp; omega
                have h3 : p'' + 1 + 1 < (rest.map Prod.fst).length := by simp; omega
                rw [dite_eq_left h2, dite_eq_left h3]; rfl
              · have h2 : ¬ (p'' + 2 + 1 < (((sym, false) :: rest).map Prod.fst).length) := by simp; omega
                have h3 : ¬ (p'' + 1 + 1 < (rest.map Prod.fst).length) := by simp; omega
                rw [dite_eq_right h2, dite_eq_right h3]
            rw [hL, hR] at hchk; exact hchk
          rw [hdn]

/-- **Exact Bottom-Up 3-Cell Checker `D↑TA` Theorem (Appendix A.3)**:
    `cfgRootExport` returns `some bul` iff:
    (1) `ValidCfgHead M tag cfg` (unique head matching `tag`, no walls inside tape),
    (2) unique `•`-marked cell `p < cells.length` with symbol `bul`, AND
    (3) the 3-cell neighborhood `(cfgLeft p, bul, cfgRight p)` satisfies `check3CellRule`
        (including `⊢` when `p = 0`, `⊣` when `p = N - 1`, and vacuous skip when `tag = .acc`)! -/
theorem cfgRootExport_eq_some_iff {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (tag : MoveTag) (c1 c2 : Option (ExtSym Q A))
    (cells : List (ExtSym Q A × Bool)) (bul : ExtSym Q A) :
    cfgRootExport M tag c1 c2 (cfgDTARun M tag c1 c2 cells) = some bul ↔
      ValidCfgHead M tag (cells.map Prod.fst) ∧
      ∃ p, ∃ hp : p < cells.length,
        (cells[p]).1 = bul ∧ (cells[p]).2 = true ∧
        (∀ j (hj : j < cells.length), j ≠ p → (cells[j]).2 = false) ∧
        check3CellRule M tag c1 c2
          (cfgLeft (cells.map Prod.fst) p) bul (cfgRight (cells.map Prod.fst) p) = true := by
  dsimp only [cfgRootExport]
  constructor
  · intro h
    have hhd : (cfgDTARun M tag c1 c2 cells).hd = .one := by
      cases hq : (cfgDTARun M tag c1 c2 cells).hd <;> simp [hq] at h ⊢
    have hVhd := (cfgDTARun_hd_one_iff M tag c1 c2 cells).mp hhd
    simp only [hhd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    cases hph : (cfgDTARun M tag c1 c2 cells).phase with
    | wait _ => rw [hph] at h; exact nomatch h
    | rej => rw [hph] at h; exact nomatch h
    | atBullet cur below =>
      rw [hph] at h
      by_cases hchk : check3CellRule M tag c1 c2 .wallL cur below = true
      · simp [hchk] at h; subst h
        rcases (cfgDTARun_atBullet_iff M tag c1 c2 cells cur below).mp hph with
          ⟨h0, hcur, hbt, hbel, hno⟩
        refine ⟨hVhd, 0, h0, hcur, hbt, fun j hj hne => hno j hj (by omega), ?_⟩
        rw [show cfgLeft (cells.map Prod.fst) 0 = .wallL by simp [cfgLeft], ← hbel]
        exact hchk
      · simp [hchk] at h
    | done b' =>
      rw [hph] at h; simp at h; subst h
      rcases (cfgDTARun_done_iff M tag c1 c2 cells b').mp hph with
        ⟨p, hp, _, hcur, hbt, hno, hchk⟩
      rw [hcur] at hchk
      exact ⟨hVhd, p, hp, hcur, hbt, hno, hchk⟩
  · rintro ⟨hVhd, p, hp, hcur, hbt, hno, hchk⟩
    have hhd : (cfgDTARun M tag c1 c2 cells).hd = .one :=
      (cfgDTARun_hd_one_iff M tag c1 c2 cells).mpr hVhd
    simp only [hhd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases p with
    | zero =>
      have hat : (cfgDTARun M tag c1 c2 cells).phase =
          .atBullet bul (cfgRight (cells.map Prod.fst) 0) :=
        (cfgDTARun_atBullet_iff M tag c1 c2 cells bul _).mpr
          ⟨hp, hcur, hbt, rfl, fun j hj hgt => hno j hj (by omega)⟩
      rw [hat]
      have hL : cfgLeft (cells.map Prod.fst) 0 = .wallL := by simp [cfgLeft]
      rw [hL] at hchk; simp [hchk]
    | succ p' =>
      have hdn : (cfgDTARun M tag c1 c2 cells).phase = .done bul :=
        (cfgDTARun_done_iff M tag c1 c2 cells bul).mpr
          ⟨p' + 1, hp, Nat.zero_lt_succ _, hcur, hbt, hno, by rw [hcur]; exact hchk⟩
      rw [hdn]

/-! ## 5. Decorated Trees, Witness Trees, `NoBug`, Lemma 27, & End-to-End Theorem 3 -/

/-- Candidate computation tree locked INSIDE decorated tree `t` (`δ_t(v)`):
    each configuration spine stores `(sym, addr : StockTree k)` cells (no `•`, no `I_cell`,
    and existential move tags `isTwo` are fixed inside `t`!). -/
inductive CandCompTree (Q A : Type) (k : Nat) where
  | accLeaf (cells : List (ExtSym Q A × StockTree k)) : CandCompTree Q A k
  | exNode (isTwo : Bool) (cells : List (ExtSym Q A × StockTree k))
      (child : CandCompTree Q A k) : CandCompTree Q A k
  | univNode (cells : List (ExtSym Q A × StockTree k))
      (c1 c2 : CandCompTree Q A k) : CandCompTree Q A k

def CandCompTree.rootCells {Q A : Type} {k : Nat} : CandCompTree Q A k → List (ExtSym Q A × StockTree k)
  | .accLeaf cs => cs
  | .exNode _ cs _ => cs
  | .univNode cs _ _ => cs

def CandCompTree.eraseAddrs {Q A : Type} {k : Nat} : CandCompTree Q A k → ATMCompTree Q A
  | .accLeaf cs => .accLeaf (cs.map Prod.fst)
  | .exNode b cs c1 => .exNode b (cs.map Prod.fst) c1.eraseAddrs
  | .univNode cs c1 c2 => .univNode (cs.map Prod.fst) c1.eraseAddrs c2.eraseAddrs

theorem CandCompTree.rootCfg_eraseAddrs {Q A : Type} {k : Nat} (τ : CandCompTree Q A k) :
    τ.eraseAddrs.rootCfg = τ.rootCells.map Prod.fst := by
  cases τ <;> rfl

/-- Witness `∘`-slot annotation parallel to a `CandCompTree`: attaches `(isBullet, I_cell)`
    to every tape cell without being able to modify any symbol or move tag of `τ`! -/
inductive CompWit (k : Nat) where
  | accLeaf (wCells : List (Bool × StockTree k)) : CompWit k
  | exNode (wCells : List (Bool × StockTree k)) (w1 : CompWit k) : CompWit k
  | univNode (wCells : List (Bool × StockTree k)) (w1 w2 : CompWit k) : CompWit k

def CompWit.rootWCells {k : Nat} : CompWit k → List (Bool × StockTree k)
  | .accLeaf ws => ws
  | .exNode ws _ => ws
  | .univNode ws _ _ => ws

/-- Local + formula check for a candidate computation tree `τ` annotated by witness `ω`
    with expected counter tree `Iv` (checking `cfgRootExport`, Level-`1..k+1` local syn & adj,
    and Level-`(k+1)` counter copying clauses (ii)–(iv) — returning exported `•`-symbol!). -/
def CompChecked {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (m k : Nat) :
    CandCompTree Q A k → CompWit k → Option (ExtSym Q A) → Prop
  | .accLeaf cs, .accLeaf ws, some bul =>
    cs.length = ws.length ∧ 0 < cs.length ∧
    -- Every address & `I_cell` passes `LocalSyn m` and `AllAdjNoBug`
    (∀ p (hp : p < cs.length) (hpw : p < ws.length),
      StockLocalSyn m (cs[p]).2 ∧ StockAllAdjNoBug (cs[p]).2 ∧
      StockLocalSyn m (ws[p]'hpw).2 ∧ StockAllAdjNoBug (ws[p]'hpw).2) ∧
    -- Tape address spine endpoints (0 .. max) and adjacent `¬ StockBadSucc`
    (∀ h0 : 0 < cs.length, ∀ j (hj : j < (stockBits (cs[0]).2).length), (stockBits (cs[0]).2)[j] = false) ∧
    (∀ hl : cs.length - 1 < cs.length,
      ∀ j (hj : j < (stockBits (cs[cs.length - 1]).2).length), (stockBits (cs[cs.length - 1]).2)[j] = true) ∧
    (∀ p (hp : p + 1 < cs.length), ¬ StockBadSucc (cs[p]'(by omega)).2 (cs[p + 1]).2) ∧
    -- Local copy clauses (iii) & (iv): `I_p = I_{p+1}` and `•`-cell has `I_p = A_p`
    (∀ p (hp : p + 1 < ws.length), ¬ StockNeq (ws[p]'(by omega)).2 (ws[p + 1]).2) ∧
    (∀ p (hp : p < cs.length) (hpw : p < ws.length), (ws[p]'hpw).1 = true → ¬ StockNeq (ws[p]'hpw).2 (cs[p]).2) ∧
    -- Exact bottom-up 3-cell DTA accepts and exports `bul`
    cfgRootExport M .acc none none
      (cfgDTARun M .acc none none (List.zipWith (fun c w => (c.1, w.1)) cs ws)) = some bul
  | .exNode isTwo cs c1, .exNode ws w1, some bul =>
    let tag := if isTwo then MoveTag.ex2 else MoveTag.ex1
    ∃ bul1 : ExtSym Q A,
      cs.length = ws.length ∧ 0 < cs.length ∧
      (∀ p (hp : p < cs.length) (hpw : p < ws.length),
        StockLocalSyn m (cs[p]).2 ∧ StockAllAdjNoBug (cs[p]).2 ∧
        StockLocalSyn m (ws[p]'hpw).2 ∧ StockAllAdjNoBug (ws[p]'hpw).2) ∧
      (∀ h0 : 0 < cs.length, ∀ j (hj : j < (stockBits (cs[0]).2).length), (stockBits (cs[0]).2)[j] = false) ∧
      (∀ hl : cs.length - 1 < cs.length,
        ∀ j (hj : j < (stockBits (cs[cs.length - 1]).2).length), (stockBits (cs[cs.length - 1]).2)[j] = true) ∧
      (∀ p (hp : p + 1 < cs.length), ¬ StockBadSucc (cs[p]'(by omega)).2 (cs[p + 1]).2) ∧
      (∀ p (hp : p + 1 < ws.length), ¬ StockNeq (ws[p]'(by omega)).2 (ws[p + 1]).2) ∧
      (∀ p (hp : p < cs.length) (hpw : p < ws.length), (ws[p]'hpw).1 = true → ¬ StockNeq (ws[p]'hpw).2 (cs[p]).2) ∧
      -- Clause (iii) parent-to-child copy: last cell `I_cell` copied to child's first cell `I_cell`
      (∀ hl : ws.length - 1 < ws.length, ∀ h0 : 0 < w1.rootWCells.length,
        ¬ StockNeq (ws[ws.length - 1]'hl).2 (w1.rootWCells[0]'h0).2) ∧
      CompChecked M m k c1 w1 (some bul1) ∧
      cfgRootExport M tag (some bul1) none
        (cfgDTARun M tag (some bul1) none (List.zipWith (fun c w => (c.1, w.1)) cs ws)) = some bul
  | .univNode cs c1 c2, .univNode ws w1 w2, some bul =>
    ∃ bul1 bul2 : ExtSym Q A,
      cs.length = ws.length ∧ 0 < cs.length ∧
      (∀ p (hp : p < cs.length) (hpw : p < ws.length),
        StockLocalSyn m (cs[p]).2 ∧ StockAllAdjNoBug (cs[p]).2 ∧
        StockLocalSyn m (ws[p]'hpw).2 ∧ StockAllAdjNoBug (ws[p]'hpw).2) ∧
      (∀ h0 : 0 < cs.length, ∀ j (hj : j < (stockBits (cs[0]).2).length), (stockBits (cs[0]).2)[j] = false) ∧
      (∀ hl : cs.length - 1 < cs.length,
        ∀ j (hj : j < (stockBits (cs[cs.length - 1]).2).length), (stockBits (cs[cs.length - 1]).2)[j] = true) ∧
      (∀ p (hp : p + 1 < cs.length), ¬ StockBadSucc (cs[p]'(by omega)).2 (cs[p + 1]).2) ∧
      (∀ p (hp : p + 1 < ws.length), ¬ StockNeq (ws[p]'(by omega)).2 (ws[p + 1]).2) ∧
      (∀ p (hp : p < cs.length) (hpw : p < ws.length), (ws[p]'hpw).1 = true → ¬ StockNeq (ws[p]'hpw).2 (cs[p]).2) ∧
      (∀ hl : ws.length - 1 < ws.length, ∀ h0 : 0 < w1.rootWCells.length,
        ¬ StockNeq (ws[ws.length - 1]'hl).2 (w1.rootWCells[0]'h0).2) ∧
      (∀ hl : ws.length - 1 < ws.length, ∀ h0 : 0 < w2.rootWCells.length,
        ¬ StockNeq (ws[ws.length - 1]'hl).2 (w2.rootWCells[0]'h0).2) ∧
      CompChecked M m k c1 w1 (some bul1) ∧
      CompChecked M m k c2 w2 (some bul2) ∧
      cfgRootExport M .univ (some bul1) (some bul2)
        (cfgDTARun M .univ (some bul1) (some bul2) (List.zipWith (fun c w => (c.1, w.1)) cs ws)) = some bul
  | _, _, _ => False

/-- Helper: tape address spine validity & exact value `A_p = p` from local checks (Lemma 27 Step 2). -/
theorem tape_spine_exact {Q A : Type} {m k : Nat}
    (cs : List (ExtSym Q A × StockTree k)) (hpos : 0 < cs.length)
    (hV : ∀ p (hp : p < cs.length), StockValid m (cs[p]).2)
    (h0 : ∀ j (hj : j < (stockBits (cs[0]).2).length), (stockBits (cs[0]).2)[j] = false)
    (hLast : ∀ j (hj : j < (stockBits (cs[cs.length - 1]'(by omega)).2).length),
      (stockBits (cs[cs.length - 1]'(by omega)).2)[j] = true)
    (hAdj : ∀ p (hp : p + 1 < cs.length), ¬ StockBadSucc (cs[p]'(by omega)).2 (cs[p + 1]).2) :
    cs.length = towerN m (k + 1) ∧ ∀ p (hp : p < cs.length), stockVal (cs[p]).2 = p := by
  have hval : ∀ p (hp : p < cs.length), stockVal (cs[p]).2 = p := by
    intro p; induction p with
    | zero => intro hp; exact (listBitVal_eq_zero_iff _).mpr h0
    | succ p ih =>
      intro hp
      have hprev := ih (by omega)
      have h1 := hV p (by omega); have h2 := hV (p + 1) hp
      have hsucc : stockVal (cs[p + 1]).2 = stockVal (cs[p]'(by omega)).2 + 1 :=
        Classical.byContradiction fun hne => hAdj p hp ((lemma18_stockmeyer_local m h1 h2).2.2.1.mpr hne)
      omega
  have hmax := (listBitVal_eq_max_iff _).mpr hLast
  rw [stockBits_length_of_valid (hV (cs.length - 1) (by omega))] at hmax
  have hlv := hval (cs.length - 1) (by omega)
  change stockVal (cs[cs.length - 1]'(by omega)).2 + 1 = towerN m (k + 1) at hmax
  exact ⟨by omega, hval⟩

/-- Single-cell certificate extracted from `CompChecked M m k Iv τ ω (some bul)`:
    at EVERY node of `τ`, configuration length is `N`, head is valid, `bul` equals `rootCfg[p0]`
    for `p0 = stockVal Iv`, AND every parent-child step obeys `M.localNext` at cell `p0 = stockVal Iv`! -/
def ValidCompAtCell {Q A : Type} (M : SpaceATM Q A) (N p0 : Nat) (hp0 : p0 < N) :
    ATMCompTree Q A → Prop
  | .accLeaf cfg => cfg.length = N ∧ ValidCfgHead M .acc cfg
  | .exNode isTwo cfg c1 =>
    let tag := if isTwo then MoveTag.ex2 else MoveTag.ex1
    cfg.length = N ∧ ValidCfgHead M tag cfg ∧
    ValidCompAtCell M N p0 hp0 c1 ∧
    ∀ (hc : p0 < cfg.length) (h1 : p0 < c1.rootCfg.length),
      c1.rootCfg[p0]'h1 =
        M.localNext tag (cfgLeft cfg p0) (cfg[p0]'hc) (cfgRight cfg p0) false
  | .univNode cfg c1 c2 =>
    cfg.length = N ∧ ValidCfgHead M .univ cfg ∧
    ValidCompAtCell M N p0 hp0 c1 ∧ ValidCompAtCell M N p0 hp0 c2 ∧
    ∀ (hc : p0 < cfg.length) (h1 : p0 < c1.rootCfg.length) (h2 : p0 < c2.rootCfg.length),
      c1.rootCfg[p0]'h1 =
        M.localNext .univ (cfgLeft cfg p0) (cfg[p0]'hc) (cfgRight cfg p0) false ∧
      c2.rootCfg[p0]'h2 =
        M.localNext .univ (cfgLeft cfg p0) (cfg[p0]'hc) (cfgRight cfg p0) true

theorem validCompAtCell_congr {Q A : Type} {M : SpaceATM Q A} {N p1 p2 : Nat}
    (h1 : p1 < N) (h2 : p2 < N) (heq : p1 = p2) {τ : ATMCompTree Q A} :
    ValidCompAtCell M N p1 h1 τ → ValidCompAtCell M N p2 h2 τ := by
  subst heq; exact id

theorem validCompTree_of_all_cells {Q A : Type} (M : SpaceATM Q A) (N : Nat) (hN : 0 < N) :
    ∀ (τ : ATMCompTree Q A), (∀ p (hp : p < N), ValidCompAtCell M N p hp τ) → M.ValidCompTree N τ
  | .accLeaf _, hall => hall 0 hN
  | .exNode _ _ c1, hall =>
    ⟨(hall 0 hN).1, (hall 0 hN).2.1,
      validCompTree_of_all_cells M N hN c1 (fun p hp => (hall p hp).2.2.1),
      fun p hp hc h1 => (hall p hp).2.2.2 hc h1⟩
  | .univNode _ c1 c2, hall =>
    ⟨(hall 0 hN).1, (hall 0 hN).2.1,
      validCompTree_of_all_cells M N hN c1 (fun p hp => (hall p hp).2.2.1),
      validCompTree_of_all_cells M N hN c2 (fun p hp => (hall p hp).2.2.2.1),
      fun p hp hc h1 h2 => (hall p hp).2.2.2.2 hc h1 h2⟩

theorem zipWith_fst_eq {α β γ : Type u} (l1 : List (α × β)) (l2 : List (Bool × γ))
    (hlen : l1.length = l2.length) :
    (List.zipWith (fun c w => (c.1, w.1)) l1 l2).map Prod.fst = l1.map Prod.fst := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2; simp

/-- **Lemma 27 Steps 2 & 4 (Cell-Specific Certification via Strictly Local Clause (ii)/(iii) Propagation)**:
    Whenever `Iv.Valid m`, the root configuration's first cell matches `Iv` (Clause (ii)), and
    the purely local `CompChecked M m k τ ω (some bul)` holds (propagating `I_cell` across
    adjacent cells and parent-to-child configuration edges via Clause (iii)), `τ.eraseAddrs`
    satisfies `ValidCompAtCell M (towerN m (k + 1)) (stockVal Iv) _ τ.eraseAddrs`, AND
    `bul = (τ.eraseAddrs.rootCfg)[stockVal Iv]`! -/
theorem compChecked_sound {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (m k : Nat) :
    ∀ (τ : CandCompTree Q A k) (ω : CompWit k) (Iv : StockTree k) (hIv : StockValid m Iv) (bul : ExtSym Q A),
      (∀ h0 : 0 < ω.rootWCells.length, ¬ StockNeq Iv (ω.rootWCells[0]'h0).2) →
      CompChecked M m k τ ω (some bul) →
      ValidCompAtCell M (towerN m (k + 1)) (stockVal Iv) (stockVal_lt_of_valid hIv) τ.eraseAddrs ∧
      ∃ hlt : stockVal Iv < τ.eraseAddrs.rootCfg.length, τ.eraseAddrs.rootCfg[stockVal Iv]'hlt = bul := by
  let N := towerN m (k + 1)
  have hSpine : ∀ (Iv : StockTree k) (hIv : StockValid m Iv)
      (cs : List (ExtSym Q A × StockTree k)) (ws : List (Bool × StockTree k))
      (tag : MoveTag) (c1 c2 : Option (ExtSym Q A)) (bul : ExtSym Q A),
      cs.length = ws.length → 0 < cs.length →
      (∀ p (hp : p < cs.length) (hpw : p < ws.length),
        StockLocalSyn m (cs[p]).2 ∧ StockAllAdjNoBug (cs[p]).2 ∧
        StockLocalSyn m (ws[p]'hpw).2 ∧ StockAllAdjNoBug (ws[p]'hpw).2) →
      (∀ h0 : 0 < cs.length, ∀ j (hj : j < (stockBits (cs[0]).2).length), (stockBits (cs[0]).2)[j] = false) →
      (∀ hl : cs.length - 1 < cs.length,
        ∀ j (hj : j < (stockBits (cs[cs.length - 1]).2).length), (stockBits (cs[cs.length - 1]).2)[j] = true) →
      (∀ p (hp : p + 1 < cs.length), ¬ StockBadSucc (cs[p]'(by omega)).2 (cs[p + 1]).2) →
      (∀ h0 : 0 < ws.length, ¬ StockNeq Iv (ws[0]'h0).2) →
      (∀ p (hp : p + 1 < ws.length), ¬ StockNeq (ws[p]'(by omega)).2 (ws[p + 1]).2) →
      (∀ p (hp : p < cs.length) (hpw : p < ws.length), (ws[p]'hpw).1 = true → ¬ StockNeq (ws[p]'hpw).2 (cs[p]).2) →
      cfgRootExport M tag c1 c2
        (cfgDTARun M tag c1 c2 (List.zipWith (fun c w => (c.1, w.1)) cs ws)) = some bul →
      cs.length = N ∧ ValidCfgHead M tag (cs.map Prod.fst) ∧
      (∀ hl : stockVal Iv < (cs.map Prod.fst).length, (cs.map Prod.fst)[stockVal Iv]'hl = bul) ∧
      check3CellRule M tag c1 c2
        (cfgLeft (cs.map Prod.fst) (stockVal Iv)) bul (cfgRight (cs.map Prod.fst) (stockVal Iv)) = true ∧
      (∀ hl : ws.length - 1 < ws.length,
        StockValid m (ws[ws.length - 1]'hl).2 ∧ stockVal (ws[ws.length - 1]'hl).2 = stockVal Iv) := by
    intro Iv hIv cs ws tag c1 c2 bul hlen hpos hloc h0 hLast hAdj hI0 hIadj hIbul hdta
    have hVc : ∀ p (hp : p < cs.length), StockValid m (cs[p]).2 :=
      fun p hp => stockValid_of_localSyn_allAdj (hloc p hp (by omega)).1 (hloc p hp (by omega)).2.1
    have hVw : ∀ p (hp : p < ws.length), StockValid m (ws[p]).2 :=
      fun p hp => stockValid_of_localSyn_allAdj (hloc p (by omega) hp).2.2.1 (hloc p (by omega) hp).2.2.2
    rcases tape_spine_exact cs hpos hVc (h0 hpos) (hLast (by omega)) hAdj with ⟨hclen, hAval⟩
    have hIval : ∀ p (hp : p < ws.length), stockVal (ws[p]).2 = stockVal Iv := by
      intro p; induction p with
      | zero =>
        intro hp
        exact ((lemma18_stockmeyer_local m hIv (hVw 0 hp)).2.1.mp (hI0 hp)).symm
      | succ p ih =>
        intro hp
        have hprev := ih (by omega)
        have heq := (lemma18_stockmeyer_local m (hVw p (by omega)) (hVw (p + 1) hp)).2.1.mp (hIadj p hp)
        omega
    rcases (cfgRootExport_eq_some_iff M tag c1 c2 _ bul).mp hdta with
      ⟨hVhd, p, hpz, hcur, hbt, _, hchk⟩
    have hpmap := zipWith_fst_eq cs ws hlen
    rw [hpmap] at hVhd hchk
    have hpcs : p < cs.length := by simp [hlen] at hpz; omega
    have hpws : p < ws.length := by omega
    simp only [List.getElem_zipWith] at hcur hbt
    have hpeq : p = stockVal Iv := by
      have heq := (lemma18_stockmeyer_local m (hVw p hpws) (hVc p hpcs)).2.1.mp (hIbul p hpcs hpws hbt)
      rw [hIval p hpws, hAval p hpcs] at heq
      exact heq.symm
    subst hpeq
    refine ⟨hclen, hVhd, fun _ => ?_, hchk, fun hl => ⟨hVw (ws.length - 1) hl, hIval (ws.length - 1) hl⟩⟩
    simp [hcur]
  intro τ
  induction τ with
  | accLeaf cs =>
    intro ω Iv hIv bul hRoot hchk
    have hp0 : stockVal Iv < N := stockVal_lt_of_valid hIv
    cases ω with
    | accLeaf ws =>
      rcases hchk with ⟨hlen, hpos, hloc, h0, hLast, hAdj, hIadj, hIbul, hdta⟩
      rcases hSpine Iv hIv cs ws .acc none none bul hlen hpos hloc h0 hLast hAdj hRoot hIadj hIbul hdta with
        ⟨hclen, hVhd, hbul, _, _⟩
      exact ⟨⟨by simp [hclen, N], hVhd⟩,
        ⟨by simp [CandCompTree.eraseAddrs, ATMCompTree.rootCfg, hclen, hp0], hbul _⟩⟩
    | exNode _ _ => exact nomatch hchk
    | univNode _ _ _ => exact nomatch hchk
  | exNode isTwo cs c1 ih1 =>
    intro ω Iv hIv bul hRoot hchk
    have hp0 : stockVal Iv < N := stockVal_lt_of_valid hIv
    cases ω with
    | accLeaf _ => exact nomatch hchk
    | univNode _ _ _ => exact nomatch hchk
    | exNode ws w1 =>
      rcases hchk with ⟨bul1, hlen, hpos, hloc, h0, hLast, hAdj, hIadj, hIbul, hP2C1, hsub1, hdta⟩
      let tag := if isTwo then MoveTag.ex2 else MoveTag.ex1
      rcases hSpine Iv hIv cs ws tag (some bul1) none bul hlen hpos hloc h0 hLast hAdj hRoot hIadj hIbul hdta with
        ⟨hclen, hVhd, hbul, hrule, hLastW⟩
      have hl : ws.length - 1 < ws.length := by omega
      rcases hLastW hl with ⟨hIv1, hVal1⟩
      rcases ih1 w1 (ws[ws.length - 1]'hl).2 hIv1 bul1 (hP2C1 hl) hsub1 with ⟨hV1Raw, hlt1Raw, hbul1Raw⟩
      have hV1 : ValidCompAtCell M N (stockVal Iv) hp0 c1.eraseAddrs :=
        validCompAtCell_congr (stockVal_lt_of_valid hIv1) hp0 hVal1 hV1Raw
      have hbul1 : ∀ h1 : stockVal Iv < c1.eraseAddrs.rootCfg.length,
          c1.eraseAddrs.rootCfg[stockVal Iv]'h1 = bul1 := by
        intro h1
        have hidx : c1.eraseAddrs.rootCfg[stockVal (ws[ws.length - 1]'hl).2]'hlt1Raw =
            c1.eraseAddrs.rootCfg[stockVal Iv]'h1 := by simp [hVal1]
        rw [← hidx]; exact hbul1Raw
      have hstep : bul1 = M.localNext tag
          (cfgLeft (cs.map Prod.fst) (stockVal Iv)) bul (cfgRight (cs.map Prod.fst) (stockVal Iv)) false := by
        cases isTwo <;> dsimp only [tag, check3CellRule] at hrule ⊢ <;> simpa using hrule
      refine ⟨⟨by simp [hclen, N], hVhd, hV1, fun hc h1 => ?_⟩,
        ⟨by simp [CandCompTree.eraseAddrs, ATMCompTree.rootCfg, hclen, hp0], hbul _⟩⟩
      rw [hbul1 h1, hstep, hbul hc]
  | univNode cs c1 c2 ih1 ih2 =>
    intro ω Iv hIv bul hRoot hchk
    have hp0 : stockVal Iv < N := stockVal_lt_of_valid hIv
    cases ω with
    | accLeaf _ => exact nomatch hchk
    | exNode _ _ => exact nomatch hchk
    | univNode ws w1 w2 =>
      rcases hchk with ⟨bul1, bul2, hlen, hpos, hloc, h0, hLast, hAdj, hIadj, hIbul, hP2C1, hP2C2, hsub1, hsub2, hdta⟩
      rcases hSpine Iv hIv cs ws .univ (some bul1) (some bul2) bul hlen hpos hloc h0 hLast hAdj hRoot hIadj hIbul hdta with
        ⟨hclen, hVhd, hbul, hrule, hLastW⟩
      have hl : ws.length - 1 < ws.length := by omega
      rcases hLastW hl with ⟨hIv1, hVal1⟩
      rcases ih1 w1 (ws[ws.length - 1]'hl).2 hIv1 bul1 (hP2C1 hl) hsub1 with ⟨hV1Raw, hlt1Raw, hbul1Raw⟩
      rcases ih2 w2 (ws[ws.length - 1]'hl).2 hIv1 bul2 (hP2C2 hl) hsub2 with ⟨hV2Raw, hlt2Raw, hbul2Raw⟩
      have hV1 : ValidCompAtCell M N (stockVal Iv) hp0 c1.eraseAddrs :=
        validCompAtCell_congr (stockVal_lt_of_valid hIv1) hp0 hVal1 hV1Raw
      have hV2 : ValidCompAtCell M N (stockVal Iv) hp0 c2.eraseAddrs :=
        validCompAtCell_congr (stockVal_lt_of_valid hIv1) hp0 hVal1 hV2Raw
      have hbul1 : ∀ h1 : stockVal Iv < c1.eraseAddrs.rootCfg.length,
          c1.eraseAddrs.rootCfg[stockVal Iv]'h1 = bul1 := by
        intro h1
        have hidx : c1.eraseAddrs.rootCfg[stockVal (ws[ws.length - 1]'hl).2]'hlt1Raw =
            c1.eraseAddrs.rootCfg[stockVal Iv]'h1 := by simp [hVal1]
        rw [← hidx]; exact hbul1Raw
      have hbul2 : ∀ h2 : stockVal Iv < c2.eraseAddrs.rootCfg.length,
          c2.eraseAddrs.rootCfg[stockVal Iv]'h2 = bul2 := by
        intro h2
        have hidx : c2.eraseAddrs.rootCfg[stockVal (ws[ws.length - 1]'hl).2]'hlt2Raw =
            c2.eraseAddrs.rootCfg[stockVal Iv]'h2 := by simp [hVal1]
        rw [← hidx]; exact hbul2Raw
      dsimp only [check3CellRule] at hrule
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrule
      refine ⟨⟨by simp [hclen, N], hVhd, hV1, hV2, fun hc h1 h2 => ⟨?_, ?_⟩⟩,
        ⟨by simp [CandCompTree.eraseAddrs, ATMCompTree.rootCfg, hclen, hp0], hbul _⟩⟩
      · rw [hbul1 h1, hrule.1, hbul hc]
      · rw [hbul2 h2, hrule.2, hbul hc]

/-- Build a canonical `CandCompTree` (with valid Level-`(k+1)` addresses `0..N-1`) from a plain
    `ATMCompTree` of cell length `N = towerN m (k + 1)` (used for completeness). -/
def attachAddrs {Q A : Type} (m k : Nat) (hm : 0 < m) : ATMCompTree Q A → CandCompTree Q A k
  | .accLeaf cfg =>
    .accLeaf ((List.finRange cfg.length).map fun i =>
      if h : i.val < towerN m (k + 1) then (cfg[i.val], mkValidStockTree m k i.val h)
      else (cfg[i.val], mkValidStockTree m k 0 (towerN_pos hm (k + 1))))
  | .exNode b cfg c1 =>
    .exNode b ((List.finRange cfg.length).map fun i =>
      if h : i.val < towerN m (k + 1) then (cfg[i.val], mkValidStockTree m k i.val h)
      else (cfg[i.val], mkValidStockTree m k 0 (towerN_pos hm (k + 1))))
      (attachAddrs m k hm c1)
  | .univNode cfg c1 c2 =>
    .univNode ((List.finRange cfg.length).map fun i =>
      if h : i.val < towerN m (k + 1) then (cfg[i.val], mkValidStockTree m k i.val h)
      else (cfg[i.val], mkValidStockTree m k 0 (towerN_pos hm (k + 1))))
      (attachAddrs m k hm c1) (attachAddrs m k hm c2)

/-- Build a canonical `CompWit` marking cell `p0 < N` with `•` and filling every `I_cell := Iv`. -/
def mkCompWit {Q A : Type} {k : Nat} (N p0 : Nat) (Iv : StockTree k) : ATMCompTree Q A → CompWit k
  | .accLeaf _ => .accLeaf ((List.finRange N).map fun i => (i.val == p0, Iv))
  | .exNode _ _ c1 => .exNode ((List.finRange N).map fun i => (i.val == p0, Iv)) (mkCompWit N p0 Iv c1)
  | .univNode _ c1 c2 =>
    .univNode ((List.finRange N).map fun i => (i.val == p0, Iv)) (mkCompWit N p0 Iv c1) (mkCompWit N p0 Iv c2)

theorem compChecked_complete {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (m k : Nat) (hm : 0 < m) (p0 : Nat) (hp0 : p0 < towerN m (k + 1)) :
    ∀ (τ : ATMCompTree Q A) (hV : M.ValidCompTree (towerN m (k + 1)) τ),
      CompChecked M m k
        (attachAddrs m k hm τ) (mkCompWit (towerN m (k + 1)) p0 (mkValidStockTree m k p0 hp0) τ)
        (some (τ.rootCfg[p0]'(by cases τ with
          | accLeaf _ => exact hV.1.symm ▸ hp0
          | exNode _ _ _ => exact hV.1.symm ▸ hp0
          | univNode _ _ _ => exact hV.1.symm ▸ hp0))) := by
  let N := towerN m (k + 1)
  let Iv := mkValidStockTree m k p0 hp0
  have hIvSpec := mkValidStockTree_spec m k p0 hp0
  have hNpos : 0 < N := towerN_pos hm (k + 1)
  have hSpineCompl : ∀ (cfg : List (ExtSym Q A)) (tag : MoveTag) (c1 c2 : Option (ExtSym Q A))
      (hlen : cfg.length = N), ValidCfgHead M tag cfg →
      check3CellRule M tag c1 c2 (cfgLeft cfg p0) (cfg[p0]'(by omega)) (cfgRight cfg p0) = true →
      let cs := (List.finRange cfg.length).map fun i =>
        if h : i.val < N then (cfg[i.val], mkValidStockTree m k i.val h)
        else (cfg[i.val], mkValidStockTree m k 0 (towerN_pos hm (k + 1)))
      let ws := (List.finRange N).map fun i => (i.val == p0, Iv)
      cs.length = ws.length ∧ 0 < cs.length ∧
      (∀ p (hp : p < cs.length) (hpw : p < ws.length),
        StockLocalSyn m (cs[p]).2 ∧ StockAllAdjNoBug (cs[p]).2 ∧
        StockLocalSyn m (ws[p]'hpw).2 ∧ StockAllAdjNoBug (ws[p]'hpw).2) ∧
      (∀ h0 : 0 < cs.length, ∀ j (hj : j < (stockBits (cs[0]).2).length), (stockBits (cs[0]).2)[j] = false) ∧
      (∀ hl : cs.length - 1 < cs.length,
        ∀ j (hj : j < (stockBits (cs[cs.length - 1]).2).length), (stockBits (cs[cs.length - 1]).2)[j] = true) ∧
      (∀ p (hp : p + 1 < cs.length), ¬ StockBadSucc (cs[p]'(by omega)).2 (cs[p + 1]).2) ∧
      (∀ p (hp : p + 1 < ws.length), ¬ StockNeq (ws[p]'(by omega)).2 (ws[p + 1]).2) ∧
      (∀ p (hp : p < cs.length) (hpw : p < ws.length), (ws[p]'hpw).1 = true → ¬ StockNeq (ws[p]'hpw).2 (cs[p]).2) ∧
      cfgRootExport M tag c1 c2
        (cfgDTARun M tag c1 c2 (List.zipWith (fun c w => (c.1, w.1)) cs ws)) = some (cfg[p0]'(by omega)) := by
    intro cfg tag c1 c2 hlen hVhd hrule cs ws
    have hclen : cs.length = N := by simp [cs, hlen]
    have hwlen : ws.length = N := by simp [ws]
    have hcs_at : ∀ p (hp : p < N), (cs[p]'(by omega)) = (cfg[p]'(by omega), mkValidStockTree m k p hp) := by
      intro p hp
      simp [cs, hp]
    have hws_at : ∀ p (hp : p < N), (ws[p]'(by omega)) = (p == p0, Iv) := by
      intro p hp; simp [ws]
    have hzip_map : (List.zipWith (fun c w => (c.1, w.1)) cs ws).map Prod.fst = cfg := by
      apply List.ext_getElem
      · simp [hclen, hwlen, hlen]
      · intro p hp1 hp2
        have hpN : p < N := by omega
        simp [cs, hcs_at p hpN]
    refine ⟨by omega, by omega, fun p hp _hpw => ?_, fun _ => ?_, fun _ => ?_,
      fun p hp => ?_, fun p hp => ?_, fun p hp _hpw hbt => ?_, ?_⟩
    · have hpN : p < N := by omega
      rw [hcs_at p hpN, hws_at p hpN]
      have hsp := mkValidStockTree_spec m k p hpN
      exact ⟨stockLocalSyn_of_valid hm hsp.1, stockAllAdjNoBug_of_valid hsp.1,
        stockLocalSyn_of_valid hm hIvSpec.1, stockAllAdjNoBug_of_valid hIvSpec.1⟩
    · rw [hcs_at 0 hNpos]
      exact (listBitVal_eq_zero_iff _).mp (mkValidStockTree_spec m k 0 hNpos).2
    · have hlm : cs.length - 1 = N - 1 := by omega
      have hltN : cs.length - 1 < N := by omega
      rw [hcs_at (cs.length - 1) hltN]
      apply (listBitVal_eq_max_iff _).mp
      have hsp := mkValidStockTree_spec m k (cs.length - 1) hltN
      rw [stockBits_length_of_valid hsp.1]
      change stockVal (mkValidStockTree m k (cs.length - 1) hltN) + 1 = N
      rw [hsp.2]; omega
    · have hp1 : p < N := by omega
      have hp2 : p + 1 < N := by omega
      rw [hcs_at p hp1, hcs_at (p + 1) hp2]
      have h1 := mkValidStockTree_spec m k p hp1; have h2 := mkValidStockTree_spec m k (p + 1) hp2
      rw [(lemma18_stockmeyer_local m h1.1 h2.1).2.2.1, h1.2, h2.2]; simp
    · rw [hws_at p (by omega), hws_at (p + 1) (by omega)]
      rw [(lemma18_stockmeyer_local m hIvSpec.1 hIvSpec.1).1]; simp
    · have hpN : p < N := by omega
      rw [hws_at p hpN] at hbt ⊢
      rw [hcs_at p hpN]
      have hpeq : p = p0 := by simpa using hbt
      subst hpeq
      rw [(lemma18_stockmeyer_local m hIvSpec.1 (mkValidStockTree_spec m k p hpN).1).1, hIvSpec.2]; simp
    · rw [cfgRootExport_eq_some_iff, hzip_map]
      refine ⟨hVhd, p0, by simp [hclen, hwlen]; exact hp0, ?_, ?_, fun j hj hne => ?_, hrule⟩
      · simp [hcs_at p0 hp0]
      · simp [hws_at p0 hp0]
      · have hjN : j < N := by simp [hclen, hwlen] at hj; exact hj
        simp [hws_at j hjN, hne]
  intro τ
  induction τ with
  | accLeaf cfg =>
    rintro ⟨hlen, hVhd⟩
    exact hSpineCompl cfg .acc none none hlen hVhd rfl
  | exNode isTwo cfg c1 ih1 =>
    rintro ⟨hlen, hVhd, hV1, hstep⟩
    have h1len : c1.rootCfg.length = N := by
      cases c1 <;> exact hV1.1
    let tag := if isTwo then MoveTag.ex2 else MoveTag.ex1
    have hrule : check3CellRule M tag (some (c1.rootCfg[p0]'(by omega))) none
        (cfgLeft cfg p0) (cfg[p0]'(by omega)) (cfgRight cfg p0) = true := by
      have hs := hstep p0 hp0 (by omega) (by omega)
      cases isTwo <;> dsimp only [tag, check3CellRule] <;> simp [hs]
    rcases hSpineCompl cfg tag (some (c1.rootCfg[p0]'(by omega))) none hlen hVhd hrule with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨c1.rootCfg[p0]'(by omega), h1, h2, h3, h4, h5, h6, h7, h8, fun hl h0 => ?_, ih1 hV1, h9⟩
    have hw0 : ((mkCompWit N p0 Iv c1).rootWCells[0]'h0).2 = Iv := by
      cases c1 <;> simp [mkCompWit, CompWit.rootWCells]
    simp only [List.getElem_map, List.getElem_finRange]
    rw [hw0, (lemma18_stockmeyer_local m hIvSpec.1 hIvSpec.1).1]; simp
  | univNode cfg c1 c2 ih1 ih2 =>
    rintro ⟨hlen, hVhd, hV1, hV2, hstep⟩
    have h1len : c1.rootCfg.length = N := by cases c1 <;> exact hV1.1
    have h2len : c2.rootCfg.length = N := by cases c2 <;> exact hV2.1
    have hrule : check3CellRule M .univ
        (some (c1.rootCfg[p0]'(by omega))) (some (c2.rootCfg[p0]'(by omega)))
        (cfgLeft cfg p0) (cfg[p0]'(by omega)) (cfgRight cfg p0) = true := by
      have hs := hstep p0 hp0 (by omega) (by omega) (by omega)
      dsimp only [check3CellRule]; simp [hs.1, hs.2]
    rcases hSpineCompl cfg .univ (some (c1.rootCfg[p0]'(by omega))) (some (c2.rootCfg[p0]'(by omega)))
        hlen hVhd hrule with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨c1.rootCfg[p0]'(by omega), c2.rootCfg[p0]'(by omega),
      h1, h2, h3, h4, h5, h6, h7, h8, fun hl h0 => ?_, fun hl h0 => ?_, ih1 hV1, ih2 hV2, h9⟩
    · have hw0 : ((mkCompWit N p0 Iv c1).rootWCells[0]'h0).2 = Iv := by
        cases c1 <;> simp [mkCompWit, CompWit.rootWCells]
      simp only [List.getElem_map, List.getElem_finRange]
      rw [hw0, (lemma18_stockmeyer_local m hIvSpec.1 hIvSpec.1).1]; simp
    · have hw0 : ((mkCompWit N p0 Iv c2).rootWCells[0]'h0).2 = Iv := by
        cases c2 <;> simp [mkCompWit, CompWit.rootWCells]
      simp only [List.getElem_map, List.getElem_finRange]
      rw [hw0, (lemma18_stockmeyer_local m hIvSpec.1 hIvSpec.1).1]; simp

/-! ### Decorated Trees (`DecTree`), Witness Trees (`WitTree`), & Global Soundness (`lem:tree-global-sound`) -/

/-- Decorated binary tree `t` with rank-4 `a`-nodes (`left, right, δ_t(u), ∘`) and `c`-leaves. -/
inductive DecTree (Q A : Type) (k : Nat) where
  | leafC : DecTree Q A k
  | nodeA (left right : DecTree Q A k) (tau : CandCompTree Q A k) : DecTree Q A k

def DecTree.aCount {Q A : Type} {k : Nat} : DecTree Q A k → Nat
  | .leafC => 0
  | .nodeA l r _ => 1 + l.aCount + r.aCount

/-- Subtree at binary path `p : List Bool` (`false` = left child `1`, `true` = right child `2`). -/
def DecTree.subtreeAt? {Q A : Type} {k : Nat} : DecTree Q A k → List Bool → Option (DecTree Q A k)
  | t, [] => some t
  | .leafC, _ :: _ => none
  | .nodeA l _ _, false :: rest => l.subtreeAt? rest
  | .nodeA _ r _, true  :: rest => r.subtreeAt? rest

def DecTree.isANode {Q A : Type} {k : Nat} (t : DecTree Q A k) (p : List Bool) : Prop :=
  ∃ l r τ, t.subtreeAt? p = some (.nodeA l r τ)

def DecTree.isCLeaf {Q A : Type} {k : Nat} (t : DecTree Q A k) (p : List Bool) : Prop :=
  t.subtreeAt? p = some .leafC

/-- Relation `ac(s) ⊆ a(t)` (matching `R_syn^ram` skeleton alignment): every `a`-node and every
    `c`-leaf of `s` is an `a`-node of `t`. -/
def AcSubsetA {Q A : Type} {k : Nat} : DecTree Q A k → DecTree Q A k → Prop
  | .leafC, .leafC => False
  | .leafC, .nodeA _ _ _ => True
  | .nodeA _ _ _, .leafC => False
  | .nodeA sl sr _, .nodeA tl tr _ => AcSubsetA sl tl ∧ AcSubsetA sr tr

/-- **Strict Monotonicity for Pure `Σ_n[∃^ram]` Padding (`thm:tree-ramsey`)**:
    `ac(s) ⊆ a(t) → s.aCount < t.aCount` (hence `NoBug` is strictly irreflexive!). -/
theorem acSubsetA_aCount_lt {Q A : Type} {k : Nat} :
    ∀ {s t : DecTree Q A k}, AcSubsetA s t → s.aCount < t.aCount
  | .leafC, .nodeA l r _, _ => by simp [DecTree.aCount]; omega
  | .nodeA sl sr _, .nodeA tl tr _, ⟨hl, hr⟩ => by
    have h1 := acSubsetA_aCount_lt hl
    have h2 := acSubsetA_aCount_lt hr
    simp [DecTree.aCount]; omega

/-- Every `c`-leaf of `s` becomes an `a`-node of `t` whenever `ac(s) ⊆ a(t)`. -/
theorem acSubsetA_cLeaf_isANode {Q A : Type} {k : Nat} :
    ∀ {s t : DecTree Q A k} {p : List Bool}, AcSubsetA s t → s.isCLeaf p → t.isANode p
  | .leafC, .nodeA tl tr τ, [], _, _ => ⟨tl, tr, τ, rfl⟩
  | .leafC, .nodeA _ _ _, _ :: _, _, h => by simp [DecTree.isCLeaf, DecTree.subtreeAt?] at h
  | .nodeA _ _ _, .nodeA _ _ _, [], _, h => by simp [DecTree.isCLeaf, DecTree.subtreeAt?] at h
  | .nodeA sl _ _, .nodeA tl _ _, false :: rest, ⟨hl, _⟩, h =>
    acSubsetA_cLeaf_isANode (s := sl) (t := tl) (p := rest) hl h
  | .nodeA _ sr _, .nodeA _ tr _, true :: rest, ⟨_, hr⟩, h =>
    acSubsetA_cLeaf_isANode (s := sr) (t := tr) (p := rest) hr h

/-- Every finite decorated tree has a leftmost `c`-leaf path `false^c`. -/
def DecTree.leftmostCLeaf {Q A : Type} {k : Nat} : DecTree Q A k → List Bool
  | .leafC => []
  | .nodeA l _ _ => false :: l.leftmostCLeaf

theorem DecTree.leftmostCLeaf_isCLeaf {Q A : Type} {k : Nat} :
    ∀ (t : DecTree Q A k), t.isCLeaf t.leftmostCLeaf
  | .leafC => rfl
  | .nodeA l _ _ => l.leftmostCLeaf_isCLeaf

theorem DecTree.leftmostCLeaf_countTrue {Q A : Type} {k : Nat} :
    ∀ (t : DecTree Q A k), t.leftmostCLeaf.count true = 0
  | .leafC => rfl
  | .nodeA l _ _ => by simp [DecTree.leftmostCLeaf, l.leftmostCLeaf_countTrue]

theorem DecTree.subtreeAt_append {Q A : Type} {k : Nat} :
    ∀ (t : DecTree Q A k) (p q : List Bool) (u : DecTree Q A k),
      t.subtreeAt? p = some u → t.subtreeAt? (p ++ q) = u.subtreeAt? q
  | t, [], q, u, h => by simp [DecTree.subtreeAt?] at h; subst h; rfl
  | .leafC, _ :: _, _, _, h => by simp [DecTree.subtreeAt?] at h
  | .nodeA l r _, false :: rest, q, u, h => l.subtreeAt_append rest q u h
  | .nodeA l r _, true  :: rest, q, u, h => r.subtreeAt_append rest q u h

/-- Given `u ∈ c(s)` and `ac(s) ⊆ a(t)`, taking `1` right step into `u·2` and then leftmost
    left steps finds `v = u ++ [true] ++ false^c ∈ c(t)` (adding EXACTLY 1 right turn!). -/
theorem exists_next_cLeaf {Q A : Type} {k : Nat} {s t : DecTree Q A k} {u : List Bool}
    (hsub : AcSubsetA s t) (hu : s.isCLeaf u) :
    ∃ rel : List Bool, rel.count true = 1 ∧ t.isCLeaf (u ++ rel) := by
  rcases acSubsetA_cLeaf_isANode hsub hu with ⟨tl, tr, τ, htu⟩
  refine ⟨true :: tr.leftmostCLeaf, ?_, ?_⟩
  · simp [tr.leftmostCLeaf_countTrue]
  · dsimp only [DecTree.isCLeaf]
    rw [t.subtreeAt_append u (true :: tr.leftmostCLeaf) (.nodeA tl tr τ) htu]
    exact tr.leftmostCLeaf_isCLeaf

/-- Witness tree `z` expanding `∘`-slots inside a frontier subtree `t ↓ u`:
    at each `a`-node, supplies `Iv : StockTree k` and `ω : CompWit k` (leaving `δ_t(v)` untouched!). -/
inductive SubWit (k : Nat) where
  | leafC : SubWit k
  | nodeA (left right : SubWit k) (Iv : StockTree k) (compWit : CompWit k) : SubWit k

/-- Full witness `z` for `(s, t)`: unexpanded on `a(s)`, expanded via `SubWit` at every
    frontier root `u ∈ c(s)` (`(s(u), t(u)) = (c, a)`). -/
inductive WitTree (k : Nat) where
  | atFrontier (sub : SubWit k) : WitTree k
  | nodeA (left right : WitTree k) : WitTree k

/-- Frontier subtree checker: verifies `I_v` local syntax & validity, left-child copy
    (`I_{v·1} = I_v`), right-child modular increment (`I_{v·2} = (I_v + 1) mod N`),
    root configuration of `δ_t(v)` (`initCfg`), Clause (ii) linking `I_v` ONLY to the root
    configuration's first cell, and strictly local `CompChecked M m k (δ_t(v)) ω` (propagating
    `I_cell` via Clause (iii)) at EVERY `a`-node `v` inside `t ↓ u`! -/
def SubNoBug {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) (m k : Nat) :
    DecTree Q A k → SubWit k → Prop
  | .leafC, .leafC => True
  | .nodeA tl tr τ, .nodeA wl wr Iv ω =>
    StockLocalSyn m Iv ∧ StockAllAdjNoBug Iv ∧
    -- Root configuration accepted by the `(m + 1)`-state bottom-up reverse DFA (Appendix A.2)!
    initDFARun M w (τ.rootCells.map Prod.fst) = some ⟨0, Nat.zero_lt_succ _⟩ ∧
    -- Copy clause (ii): local link from `Iv` at `v·4` ONLY to the root configuration's first cell
    (∀ h0 : 0 < ω.rootWCells.length, ¬ StockNeq Iv (ω.rootWCells[0]'h0).2) ∧
    -- Purely local `CompChecked` holds on `τ` with witness `ω` (propagating via Clause (iii))
    (∃ bul, CompChecked M m k τ ω (some bul)) ∧
    -- Copy clause (i): if left child is an `a`-node, `I_{v·1} = I_v`
    (match tl, wl with
     | .nodeA _ _ _, .nodeA _ _ Il _ => ¬ StockNeq Iv Il
     | _, _ => True) ∧
    -- Modular right-turn increment: if right child is an `a`-node, `I_{v·2} = (I_v + 1) mod N`
    (match tr, wr with
     | .nodeA _ _ _, .nodeA _ _ Ir _ => ¬ StockBadSuccMod m Iv Ir
     | _, _ => True) ∧
    SubNoBug M w m k tl wl ∧
    SubNoBug M w m k tr wr
  | _, _ => False

/-- Exact `NoBug_n(s, t, z)` predicate of Theorem 3:
    `ac(s) ⊆ a(t)`, `z` expands `∘` precisely at every frontier root `u ∈ c(s)` with `I_u = 0`,
    and `SubNoBug` holds throughout every frontier subtree `t ↓ u`. -/
def NoBug {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) (m k : Nat) :
    DecTree Q A k → DecTree Q A k → WitTree k → Prop
  | .leafC, .nodeA tl tr τ, .atFrontier (.nodeA wl wr Iu ω) =>
    -- At frontier root `u`: `I_u` is all-0
    (∀ j (hj : j < (stockBits Iu).length), (stockBits Iu)[j] = false) ∧
    SubNoBug M w m k (.nodeA tl tr τ) (.nodeA wl wr Iu ω)
  | .nodeA sl sr _, .nodeA tl tr _, .nodeA zl zr =>
    NoBug M w m k sl tl zl ∧ NoBug M w m k sr tr zr
  | _, _, _ => False

theorem noBug_acSubsetA {Q A : Type} [DecidableEq Q] [DecidableEq A]
    {M : SpaceATM Q A} {w : List A} {m k : Nat} :
    ∀ {s t : DecTree Q A k} {z : WitTree k}, NoBug M w m k s t z → AcSubsetA s t
  | .leafC, .nodeA _ _ _, .atFrontier (.nodeA _ _ _ _), _ => trivial
  | .nodeA _ _ _, .nodeA _ _ _, .nodeA _ _, ⟨hl, hr⟩ => ⟨noBug_acSubsetA hl, noBug_acSubsetA hr⟩

/-- **Strict Monotonicity & Irreflexivity of `NoBug` (for pure `Σ_n[∃^ram]` `S^∞` padding)**:
    `NoBug M w m k s t z → s.aCount < t.aCount` and `¬ ∃ z, NoBug M w m k s s z`. -/
theorem noBug_aCount_lt {Q A : Type} [DecidableEq Q] [DecidableEq A]
    {M : SpaceATM Q A} {w : List A} {m k : Nat} {s t : DecTree Q A k} {z : WitTree k}
    (h : NoBug M w m k s t z) : s.aCount < t.aCount :=
  acSubsetA_aCount_lt (noBug_acSubsetA h)

theorem noBug_irrefl {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) (m k : Nat) (s : DecTree Q A k) :
    ¬ ∃ z, NoBug M w m k s s z := by
  rintro ⟨z, hz⟩
  have := noBug_aCount_lt hz; omega

/-- Lemma 27 Step 3: exact counter invariant inside a frontier subtree `t ↓ u`:
    at any `a`-node `v` at relative path `rel` from `u`, `I_v.val = (I_u.val + rel.count true) % N`
    and `τ = δ_t(v)` is certified at cell `I_v.val`! -/
theorem subNoBug_counter_and_cert {Q A : Type} [DecidableEq Q] [DecidableEq A]
    {M : SpaceATM Q A} {w : List A} {m k : Nat} (hm : 0 < m)
    (hwLen : w.length = m) (hDisj : ∀ a ∈ w, a ≠ M.blank) :
    ∀ {tSub : DecTree Q A k} {wSub : SubWit k} {rel : List Bool}
      {tl tr : DecTree Q A k} {τ : CandCompTree Q A k}
      {wl wr : SubWit k} {Iu : StockTree k} {ω : CompWit k},
      SubNoBug M w m k tSub wSub →
      tSub = .nodeA tl tr τ → wSub = .nodeA wl wr Iu ω →
      ∀ {vL vR : DecTree Q A k} {τv : CandCompTree Q A k},
        tSub.subtreeAt? rel = some (.nodeA vL vR τv) →
        let N := towerN m (k + 1)
        let p := (stockVal Iu + rel.count true) % N
        ∃ hp : p < N,
          τv.eraseAddrs.rootCfg = M.initCfg w N ∧
          ValidCompAtCell M N p hp τv.eraseAddrs := by
  intro tSub wSub rel
  induction rel generalizing tSub wSub with
  | nil =>
    intro tl tr τ wl wr Iu ω hSub ht hw vL vR τv hsub
    subst ht; subst hw
    simp only [DecTree.subtreeAt?, Option.some.injEq, DecTree.nodeA.injEq] at hsub
    rcases hsub with ⟨_, _, rfl⟩
    rcases hSub with ⟨hSyn, hAdj, hInitDFA, hRootCopy, ⟨bul, hChk⟩, _, _, _, _⟩
    have hV : StockValid m Iu := stockValid_of_localSyn_allAdj hSyn hAdj
    have hlt := stockVal_lt_of_valid hV
    have hmod : (stockVal Iu + ([] : List Bool).count true) % towerN m (k + 1) = stockVal Iu := by
      simp [Nat.mod_eq_of_lt hlt]
    have hS := (compChecked_sound M m k τ ω Iu hV bul hRootCopy hChk).1
    have hRootLen : (τ.rootCells.map Prod.fst).length = towerN m (k + 1) := by
      rw [← CandCompTree.rootCfg_eraseAddrs]
      cases hτ : τ.eraseAddrs <;> rw [hτ] at hS <;> exact hS.1
    have hInit : τ.rootCells.map Prod.fst = M.initCfg w (towerN m (k + 1)) :=
      (initDFARun_accepts_iff M w m (towerN m (k + 1)) hm hwLen hDisj
        (τ.rootCells.map Prod.fst) hRootLen (le_towerN_succ m k)).mp hInitDFA
    refine ⟨by rw [hmod]; exact hlt, ?_, ?_⟩
    · rw [CandCompTree.rootCfg_eraseAddrs]; exact hInit
    · exact validCompAtCell_congr hlt (by rw [hmod]; exact hlt) hmod.symm hS
  | cons dir rest ih =>
    intro tl tr τ wl wr Iu ω hSub ht hw vL vR τv hsub
    subst ht; subst hw
    rcases hSub with ⟨hSyn, hAdj, _, _, _, hLeftEq, hRightInc, hSubL, hSubR⟩
    have hVu : StockValid m Iu := stockValid_of_localSyn_allAdj hSyn hAdj
    cases dir with
    | false =>
      change tl.subtreeAt? rest = some (.nodeA vL vR τv) at hsub
      cases tl with
      | leafC =>
        cases rest with
        | nil => simp [DecTree.subtreeAt?] at hsub
        | cons _ _ => simp [DecTree.subtreeAt?] at hsub
      | nodeA tll tlr τl =>
        cases wl with
        | leafC => exact nomatch hSubL
        | nodeA wll wlr Il ωl =>
          have hVl : StockValid m Il := stockValid_of_localSyn_allAdj hSubL.1 hSubL.2.1
          have hEqVal : stockVal Iu = stockVal Il :=
            (lemma18_stockmeyer_local m hVu hVl).2.1.mp hLeftEq
          have hcnt : (false :: rest).count true = rest.count true := by simp
          rw [hcnt, hEqVal]
          exact ih hSubL rfl rfl hsub
    | true =>
      change tr.subtreeAt? rest = some (.nodeA vL vR τv) at hsub
      cases tr with
      | leafC =>
        cases rest with
        | nil => simp [DecTree.subtreeAt?] at hsub
        | cons _ _ => simp [DecTree.subtreeAt?] at hsub
      | nodeA trl trr τr =>
        cases wr with
        | leafC => exact nomatch hSubR
        | nodeA wrl wrr Ir ωr =>
          have hVr : StockValid m Ir := stockValid_of_localSyn_allAdj hSubR.1 hSubR.2.1
          have hIncVal : stockVal Ir = (stockVal Iu + 1) % towerN m (k + 1) :=
            Classical.byContradiction fun hne =>
              hRightInc ((lemma18_stockmeyer_local m hVu hVr).2.2.2.mpr hne)
          have hcnt : (true :: rest).count true = 1 + rest.count true := by
            simp; omega
          have hmodEq : (stockVal Iu + (1 + rest.count true)) % towerN m (k + 1) =
              (stockVal Ir + rest.count true) % towerN m (k + 1) := by
            rw [← Nat.add_assoc, hIncVal]
            exact (Nat.add_mod _ _ _).trans (by rw [← Nat.mod_mod (stockVal Iu + 1) (towerN m (k + 1)), ← Nat.add_mod, Nat.mod_mod])
          rcases ih hSubR rfl rfl hsub with ⟨hpR, hInitR, hCellR⟩
          refine ⟨by rw [hcnt, hmodEq]; exact hpR, hInitR,
            validCompAtCell_congr hpR (by rw [hcnt, hmodEq]; exact hpR) (by rw [hcnt, hmodEq]) hCellR⟩

/-- Extract the frontier subtree at any `c`-leaf `u` of `s` when `NoBug M w m k s t z`. -/
theorem noBug_at_cLeaf {Q A : Type} [DecidableEq Q] [DecidableEq A]
    {M : SpaceATM Q A} {w : List A} {m k : Nat} (hm : 0 < m)
    (hwLen : w.length = m) (hDisj : ∀ a ∈ w, a ≠ M.blank) :
    ∀ {s t : DecTree Q A k} {z : WitTree k} {u rel : List Bool}
      {vL vR : DecTree Q A k} {τv : CandCompTree Q A k},
      NoBug M w m k s t z → s.isCLeaf u →
      t.subtreeAt? (u ++ rel) = some (.nodeA vL vR τv) →
      let N := towerN m (k + 1)
      let p := rel.count true % N
      ∃ hp : p < N,
        τv.eraseAddrs.rootCfg = M.initCfg w N ∧
        ValidCompAtCell M N p hp τv.eraseAddrs
  | .leafC, .nodeA tl tr τ, .atFrontier (.nodeA wl wr Iu ω), [], rel, vL, vR, τv,
      ⟨hIu0, hSub⟩, _, hsub => by
    have hval0 : stockVal Iu = 0 := (listBitVal_eq_zero_iff _).mpr hIu0
    have h := subNoBug_counter_and_cert hm hwLen hDisj hSub rfl rfl hsub
    simpa [hval0] using h
  | .leafC, .nodeA _ _ _, .atFrontier (.nodeA _ _ _ _), _ :: _, _, _, _, _, _, hu, _ => by
    simp [DecTree.isCLeaf, DecTree.subtreeAt?] at hu
  | .nodeA _ _ _, .nodeA _ _ _, .nodeA _ _, [], _, _, _, _, _, hu, _ => by
    simp [DecTree.isCLeaf, DecTree.subtreeAt?] at hu
  | .nodeA _ _ _, .nodeA _ _ _, .nodeA _ _, false :: rest, rel, vL, vR, τv,
      ⟨hl, _⟩, hu, hsub =>
    noBug_at_cLeaf hm hwLen hDisj hl hu hsub
  | .nodeA _ _ _, .nodeA _ _ _, .nodeA _ _, true :: rest, rel, vL, vR, τv,
      ⟨_, hr⟩, hu, hsub =>
    noBug_at_cLeaf hm hwLen hDisj hr hu hsub

/-- **Lemma 27 (Non-Circular Global Soundness of Succinct Counter Reduction)**:
    Any infinite directed clique `t : Nat → DecTree Q A k` witnessing
    `∃^ram s, t ∃ z : NoBug M w m k s t z` locks a specific frontier node `vN` (a `c`-leaf
    of `t (N - 1)` and an `a`-node of `t N`, `N = towerN m (k + 1)`) whose locked decoration
    `τLock` erases to a valid global `AcceptingCompTree` of `M` on `w` in space `N`! -/
theorem lemma27_global_soundness {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) (m k : Nat) (hm : 0 < m)
    (hwLen : w.length = m) (hDisj : ∀ a ∈ w, a ≠ M.blank)
    (t : Nat → DecTree Q A k)
    (hclique : ∀ i j, i < j → ∃ z, NoBug M w m k (t i) (t j) z) :
    ∃ vN vL vR τLock,
      (t (towerN m (k + 1) - 1)).isCLeaf vN ∧
      (t (towerN m (k + 1))).subtreeAt? vN = some (.nodeA vL vR τLock) ∧
      M.AcceptingCompTree w (towerN m (k + 1)) τLock.eraseAddrs := by
  let N := towerN m (k + 1)
  have hNpos : 0 < N := towerN_pos hm (k + 1)
  -- Build the frontier chain `v 0 ∈ c(t 0)` and `v (r+1) = v r ++ step r ∈ c(t (r+1))`
  -- with `(step r).count true = 1`.
  have hstep : ∀ r u, (t r).isCLeaf u → ∃ rel : List Bool, rel.count true = 1 ∧ (t (r + 1)).isCLeaf (u ++ rel) := by
    intro r u hu
    rcases hclique r (r + 1) (Nat.lt_succ_self r) with ⟨z, hz⟩
    exact exists_next_cLeaf (noBug_acSubsetA hz) hu
  let chain : (r : Nat) → { u : List Bool // (t r).isCLeaf u } := fun r =>
    Nat.rec (motive := fun n => { u : List Bool // (t n).isCLeaf u })
      ⟨(t 0).leftmostCLeaf, (t 0).leftmostCLeaf_isCLeaf⟩
      (fun r' prev =>
        let ex := hstep r' prev.1 prev.2
        ⟨prev.1 ++ Classical.choose ex, (Classical.choose_spec ex).2⟩) r
  -- For any `a ≤ b`, `chain b = chain a ++ rel` with `rel.count true = b - a`.
  have hchain_diff : ∀ a b, a ≤ b →
      ∃ rel : List Bool, (chain b).1 = (chain a).1 ++ rel ∧ rel.count true = b - a := by
    intro a b hab
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst ha; exact ⟨[], by simp, rfl⟩
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact ⟨[], by simp, by simp⟩
      · have hle : a ≤ b := by omega
        rcases ih hle with ⟨rel0, hpath0, hcnt0⟩
        let ex := hstep b (chain b).1 (chain b).2
        refine ⟨rel0 ++ Classical.choose ex, ?_, ?_⟩
        · change (chain b).1 ++ Classical.choose ex = (chain a).1 ++ (rel0 ++ Classical.choose ex)
          exact (congrArg (· ++ Classical.choose ex) hpath0).trans (List.append_assoc _ _ _)
        · have h1 := (Classical.choose_spec ex).1
          rw [List.count_append, hcnt0, h1]; omega
  -- `v_N := chain (N - 1)` is a `c`-leaf of `t (N - 1)`, hence an `a`-node of `t N`!
  -- Wait: for `k ∈ {1, ..., N}`, `t_{k-1}` has `c`-leaf `chain (k - 1)`, and `v_N = chain (N - 1)`
  -- has `N - k` right turns from `chain (k - 1)`!
  rcases hclique (N - 1) N (by omega) with ⟨zLast, hzLast⟩
  rcases acSubsetA_cLeaf_isANode (noBug_acSubsetA hzLast) (chain (N - 1)).2 with
    ⟨vL, vR, τLock, hLock⟩
  -- Certify EVERY cell `a < N` on the EXACT SAME locked tree `τLock.eraseAddrs`!
  have hallCells : ∀ a (ha : a < N),
      τLock.eraseAddrs.rootCfg = M.initCfg w N ∧
      ValidCompAtCell M N a ha τLock.eraseAddrs := by
    intro a ha
    rcases bglz_counter_coverage N hNpos a ha with ⟨r, hr1, hrN, hmod⟩
    -- Take clique pair `(t (r - 1), t N)` with `r - 1 < N`!
    rcases hclique (r - 1) N (by omega) with ⟨zr, hzr⟩
    rcases hchain_diff (r - 1) (N - 1) (by omega) with ⟨rel, hpath, hcnt⟩
    have hsub : (t N).subtreeAt? ((chain (r - 1)).1 ++ rel) = some (.nodeA vL vR τLock) := by
      rw [← hpath]; exact hLock
    have hcert := noBug_at_cLeaf hm hwLen hDisj hzr (chain (r - 1)).2 hsub
    have hpeq : rel.count true % N = a := by
      have : (N - 1) - (r - 1) = N - r := by omega
      rw [hcnt, this, hmod]
    rcases hcert with ⟨hp', hInit, hCell⟩
    refine ⟨hInit, ?_⟩
    have hcongr : ∀ {p1 p2 : Nat} (h1 : p1 < N) (h2 : p2 < N), p1 = p2 →
        ValidCompAtCell M N p1 h1 τLock.eraseAddrs → ValidCompAtCell M N p2 h2 τLock.eraseAddrs := by
      intro p1 p2 h1 h2 heq; subst heq; exact id
    exact hcongr hp' ha hpeq hCell
  exact ⟨(chain (N - 1)).1, vL, vR, τLock, (chain (N - 1)).2, hLock, (hallCells 0 hNpos).1,
    validCompTree_of_all_cells M N hNpos τLock.eraseAddrs (fun a ha => (hallCells a ha).2)⟩

/-! ### Completeness Construction & End-to-End Theorem 3 -/

/-- Complete binary decorated tree of depth `d` carrying `candTau` at every `a`-node. -/
def completeDecTree {Q A : Type} {k : Nat} (candTau : CandCompTree Q A k) : Nat → DecTree Q A k
  | 0 => .leafC
  | d + 1 => .nodeA (completeDecTree candTau d) (completeDecTree candTau d) candTau

/-- Complete `SubWit` of depth `d` starting from counter value `cur < N`. -/
def mkCompleteSubWit {Q A : Type} (m k : Nat) (hm : 0 < m) (τ : ATMCompTree Q A) :
    (d : Nat) → (cur : Nat) → cur < towerN m (k + 1) → SubWit k
  | 0, _, _ => .leafC
  | d + 1, cur, hcur =>
    let N := towerN m (k + 1)
    let Iv := mkValidStockTree m k cur hcur
    let nxt := (cur + 1) % N
    have hnxt : nxt < N := Nat.mod_lt _ (towerN_pos hm (k + 1))
    .nodeA (mkCompleteSubWit m k hm τ d cur hcur)
      (mkCompleteSubWit m k hm τ d nxt hnxt)
      Iv (mkCompWit N cur Iv τ)

/-- Full witness `WitTree` for `(completeDecTree candTau i, completeDecTree candTau j)` (`i < j`). -/
def mkCompleteWit {Q A : Type} (m k : Nat) (hm : 0 < m) (τ : ATMCompTree Q A) :
    (i j : Nat) → i < j → WitTree k
  | 0, j, _ => .atFrontier (mkCompleteSubWit m k hm τ j 0 (towerN_pos hm (k + 1)))
  | i + 1, j + 1, hlt =>
    .nodeA (mkCompleteWit m k hm τ i j (Nat.lt_of_succ_lt_succ hlt))
           (mkCompleteWit m k hm τ i j (Nat.lt_of_succ_lt_succ hlt))
  | _ + 1, 0, hlt => absurd hlt (Nat.not_lt_zero _)

theorem subNoBug_complete {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) (m k : Nat) (hm : 0 < m)
    (hwLen : w.length = m) (hDisj : ∀ a ∈ w, a ≠ M.blank) (τ : ATMCompTree Q A)
    (hAcc : M.AcceptingCompTree w (towerN m (k + 1)) τ) :
    ∀ (d cur : Nat) (hcur : cur < towerN m (k + 1)),
      SubNoBug M w m k (completeDecTree (attachAddrs m k hm τ) d) (mkCompleteSubWit m k hm τ d cur hcur) := by
  let N := towerN m (k + 1)
  have hNpos : 0 < N := towerN_pos hm (k + 1)
  intro d
  induction d with
  | zero => intro _ _; trivial
  | succ d ih =>
    intro cur hcur
    dsimp only [completeDecTree, mkCompleteSubWit, SubNoBug]
    let Iv := mkValidStockTree m k cur hcur
    have hIvSpec := mkValidStockTree_spec m k cur hcur
    have hroot : (attachAddrs m k hm τ).rootCells.map Prod.fst = M.initCfg w N := by
      rw [← hAcc.1]
      cases τ with
      | accLeaf cfg =>
        have hl : cfg.length = N := hAcc.2.1
        apply List.ext_getElem; simp [attachAddrs, CandCompTree.rootCells, ATMCompTree.rootCfg]
        intro i hi1 hi2; simp [attachAddrs, CandCompTree.rootCells, ATMCompTree.rootCfg]; split <;> rfl
      | exNode b cfg c1 =>
        have hl : cfg.length = N := hAcc.2.1
        apply List.ext_getElem; simp [attachAddrs, CandCompTree.rootCells, ATMCompTree.rootCfg]
        intro i hi1 hi2; simp [attachAddrs, CandCompTree.rootCells, ATMCompTree.rootCfg]; split <;> rfl
      | univNode cfg c1 c2 =>
        have hl : cfg.length = N := hAcc.2.1
        apply List.ext_getElem; simp [attachAddrs, CandCompTree.rootCells, ATMCompTree.rootCfg]
        intro i hi1 hi2; simp [attachAddrs, CandCompTree.rootCells, ATMCompTree.rootCfg]; split <;> rfl
    have hrootDFA : initDFARun M w ((attachAddrs m k hm τ).rootCells.map Prod.fst) = some ⟨0, Nat.zero_lt_succ _⟩ :=
      (initDFARun_accepts_iff M w m N hm hwLen hDisj _
        (by rw [hroot]; simp [SpaceATM.initCfg]) (le_towerN_succ m k)).mpr hroot
    have hrootCopy : ∀ h0 : 0 < (mkCompWit N cur Iv τ).rootWCells.length,
        ¬ StockNeq Iv ((mkCompWit N cur Iv τ).rootWCells[0]'h0).2 := by
      intro h0
      have hw0 : ((mkCompWit N cur Iv τ).rootWCells[0]'h0).2 = Iv := by
        cases τ <;> simp [mkCompWit, CompWit.rootWCells]
      rw [hw0, (lemma18_stockmeyer_local m hIvSpec.1 hIvSpec.1).1]; simp
    refine ⟨stockLocalSyn_of_valid hm hIvSpec.1, stockAllAdjNoBug_of_valid hIvSpec.1,
      hrootDFA, hrootCopy, ⟨_, compChecked_complete M m k hm cur hcur τ hAcc.2⟩, ?_, ?_,
      ih cur hcur, ih ((cur + 1) % N) (Nat.mod_lt _ hNpos)⟩
    · cases d with
      | zero => trivial
      | succ d' =>
        dsimp only [completeDecTree, mkCompleteSubWit]
        rw [(lemma18_stockmeyer_local m hIvSpec.1 hIvSpec.1).1]; simp
    · cases d with
      | zero => trivial
      | succ d' =>
        dsimp only [completeDecTree, mkCompleteSubWit]
        have hNxtSpec := mkValidStockTree_spec m k ((cur + 1) % N) (Nat.mod_lt _ hNpos)
        rw [(lemma18_stockmeyer_local m hIvSpec.1 hNxtSpec.1).2.2.2, hIvSpec.2, hNxtSpec.2]; simp [N]

theorem noBug_complete {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) (m k : Nat) (hm : 0 < m)
    (hwLen : w.length = m) (hDisj : ∀ a ∈ w, a ≠ M.blank) (τ : ATMCompTree Q A)
    (hAcc : M.AcceptingCompTree w (towerN m (k + 1)) τ) :
    ∀ (i j : Nat) (hij : i < j),
      NoBug M w m k (completeDecTree (attachAddrs m k hm τ) i)
        (completeDecTree (attachAddrs m k hm τ) j) (mkCompleteWit m k hm τ i j hij) := by
  intro i
  induction i with
  | zero =>
    intro j hij
    cases j with
    | zero => omega
    | succ j' =>
      dsimp only [completeDecTree, mkCompleteWit, mkCompleteSubWit, NoBug]
      have h0Spec := mkValidStockTree_spec m k 0 (towerN_pos hm (k + 1))
      exact ⟨(listBitVal_eq_zero_iff _).mp h0Spec.2,
        subNoBug_complete M w m k hm hwLen hDisj τ hAcc (j' + 1) 0 (towerN_pos hm (k + 1))⟩
  | succ i ih =>
    intro j hij
    cases j with
    | zero => omega
    | succ j' =>
      exact ⟨ih j' (Nat.lt_of_succ_lt_succ hij), ih j' (Nat.lt_of_succ_lt_succ hij)⟩

/-- **End-to-End Theorem 3 (`thm:tree-ramsey`)**:
    For every space-bounded ATM `M`, input `w` of length `m ≥ 1` disjoint from `M.blank`,
    and level `n = k + 1 ≥ 1`, `M` has an accepting computation tree in space
    `towerN m (k + 1) = exp_n(m)` if and only if there exists an infinite directed clique of
    decorated trees satisfying `∃ z, NoBug M w m k s t z`! -/
theorem theorem3_succinct_bglz_iff {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) (m k : Nat) (hm : 0 < m)
    (hwLen : w.length = m) (hDisj : ∀ a ∈ w, a ≠ M.blank) :
    (∃ τ : ATMCompTree Q A, M.AcceptingCompTree w (towerN m (k + 1)) τ) ↔
      ExistsRam (DecTree Q A k) (fun s t => ∃ z, NoBug M w m k s t z) := by
  constructor
  · rintro ⟨τ, hAcc⟩
    let tSeq : Nat → DecTree Q A k := fun j => completeDecTree (attachAddrs m k hm τ) j
    have hcl : ∀ i j, i < j → ∃ z, NoBug M w m k (tSeq i) (tSeq j) z :=
      fun i j hij => ⟨mkCompleteWit m k hm τ i j hij, noBug_complete M w m k hm hwLen hDisj τ hAcc i j hij⟩
    have hinj : Function.Injective tSeq := by
      intro i j heq
      rcases Nat.lt_trichotomy i j with hlt | hsame | hgt
      · rcases hcl i j hlt with ⟨z, hz⟩
        have := noBug_aCount_lt hz; rw [heq] at this; omega
      · exact hsame
      · rcases hcl j i hgt with ⟨z, hz⟩
        have := noBug_aCount_lt hz; rw [heq] at this; omega
    exact ⟨tSeq, hinj, hcl⟩
  · rintro ⟨tSeq, _, hcl⟩
    rcases lemma27_global_soundness M w m k hm hwLen hDisj tSeq hcl with ⟨_, _, _, τLock, _, _, hAcc⟩
    exact ⟨τLock.eraseAddrs, hAcc⟩

/-- **Outer-Witness `S^∞`-Padding Transfer for Theorem 3 (`thm:tree-ramsey`, `thm:tree-threshold`)**:
    Over the two-sorted padded domains `DecTree × Nat` and `WitTree × Nat` (where `NoBug`
    ignores the `Nat` copy index), replacing the outer `∃ z` by dummy `∃^ram z1, z2` produces
    ZERO fake cliques (because `noBug_aCount_lt` forces strict monotonicity of `aCount`) and
    remains strictly equivalent to ATM acceptance in space `towerN m (k + 1)`!
    (Single-sorted arbitrary-alternation `S^∞/S^{\mathfrak{c}}` padding over `Formula` ASTs is
    mechanized separately as `pad_irreflRamsey_iff` in `ReductionsAndNonInj.lean`.) -/
theorem theorem3_pure_ramsey_pad_iff {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : SpaceATM Q A) (w : List A) (m k : Nat) (hm : 0 < m)
    (hwLen : w.length = m) (hDisj : ∀ a ∈ w, a ≠ M.blank) :
    (∃ τ : ATMCompTree Q A, M.AcceptingCompTree w (towerN m (k + 1)) τ) ↔
      ExistsRam (DecTree Q A k × Nat) (fun s t =>
        ExistsRam (WitTree k × Nat) (fun z1 _z2 => NoBug M w m k s.1 t.1 z1.1)) := by
  rw [theorem3_succinct_bglz_iff M w m k hm hwLen hDisj]
  constructor
  · rintro ⟨tSeq, hinj, hcl⟩
    refine ⟨fun j => (tSeq j, 0), fun i j heq => hinj (congrArg Prod.fst heq), fun i j hij => ?_⟩
    rcases hcl i j hij with ⟨z, hz⟩
    exact ⟨fun c => (z, c), fun a b hab => congrArg Prod.snd hab, fun _ _ _ => hz⟩
  · rintro ⟨pSeq, _, hcl⟩
    have hcl1 : ∀ i j, i < j → ∃ z, NoBug M w m k (pSeq i).1 (pSeq j).1 z := by
      intro i j hij
      rcases hcl i j hij with ⟨zSeq, _, hz⟩
      exact ⟨(zSeq 0).1, hz 0 1 (Nat.lt_succ_self 0)⟩
    have hinj1 : Function.Injective (fun j => (pSeq j).1) := by
      intro i j heq
      dsimp only at heq
      rcases Nat.lt_trichotomy i j with hlt | hsame | hgt
      · rcases hcl1 i j hlt with ⟨z, hz⟩
        have := noBug_aCount_lt hz; rw [heq] at this; omega
      · exact hsame
      · rcases hcl1 j i hgt with ⟨z, hz⟩
        have := noBug_aCount_lt hz; rw [heq] at this; omega
    exact ⟨fun j => (pSeq j).1, hinj1, hcl1⟩

end

end AutoQuant
