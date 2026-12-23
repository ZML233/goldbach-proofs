import Mathlib
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.PolyFamily

namespace RefuteHowardQuarter

open Finset

/-- Core states S1 ∪ S2 ∪ S3 of the binary-counter deterministic MDP. -/
inductive CoreState (d : ℕ) where
  | s (i : Fin d)
  | s1 (i : Fin d)
  | s2 (i : Fin d)
  | s3 (i : Fin d)
  | s4 (i : Fin d)
  | s5 (i : Fin d)
  | sb (i : Fin d)
  | sb1 (i : Fin d)
  | sb2 (i : Fin d)
  | sb3 (i : Fin d)
  | sb4 (i : Fin d)
  | sd
  | sbd
  | sc (i : Fin d)
  | sz (i : Fin d)
  | scm1
  | szm1
  | sr0 (i : Fin d)
  | sr1 (i : Fin d)
  | sr2 (i : Fin d)
  deriving DecidableEq

/-- Explicit equivalence CoreState d ≃ (Fin 16 × Fin d) ⊕ Fin 4 for Fintype and cardinality. -/
def coreStateEquiv (d : ℕ) : CoreState d ≃ (Fin 16 × Fin d) ⊕ Fin 4 where
  toFun
    | .s i => Sum.inl (0, i)
    | .s1 i => Sum.inl (1, i)
    | .s2 i => Sum.inl (2, i)
    | .s3 i => Sum.inl (3, i)
    | .s4 i => Sum.inl (4, i)
    | .s5 i => Sum.inl (5, i)
    | .sb i => Sum.inl (6, i)
    | .sb1 i => Sum.inl (7, i)
    | .sb2 i => Sum.inl (8, i)
    | .sb3 i => Sum.inl (9, i)
    | .sb4 i => Sum.inl (10, i)
    | .sc i => Sum.inl (11, i)
    | .sz i => Sum.inl (12, i)
    | .sr0 i => Sum.inl (13, i)
    | .sr1 i => Sum.inl (14, i)
    | .sr2 i => Sum.inl (15, i)
    | .sd => Sum.inr 0
    | .sbd => Sum.inr 1
    | .scm1 => Sum.inr 2
    | .szm1 => Sum.inr 3
  invFun
    | Sum.inl (k, i) =>
        match k.1 with
        | 0 => .s i
        | 1 => .s1 i
        | 2 => .s2 i
        | 3 => .s3 i
        | 4 => .s4 i
        | 5 => .s5 i
        | 6 => .sb i
        | 7 => .sb1 i
        | 8 => .sb2 i
        | 9 => .sb3 i
        | 10 => .sb4 i
        | 11 => .sc i
        | 12 => .sz i
        | 13 => .sr0 i
        | 14 => .sr1 i
        | _ => .sr2 i
    | Sum.inr k =>
        match k.1 with
        | 0 => .sd
        | 1 => .sbd
        | 2 => .scm1
        | _ => .szm1
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, i⟩ | ⟨k, hk⟩
    · interval_cases k <;> rfl
    · interval_cases k <;> rfl

instance instFintypeCoreState (d : ℕ) : Fintype (CoreState d) :=
  Fintype.ofEquiv _ (coreStateEquiv d).symm

lemma card_coreState (d : ℕ) : Fintype.card (CoreState d) = 16 * d + 4 := by
  rw [Fintype.card_congr (coreStateEquiv d)]
  simp

/-- Path length unit L = polyDeg d + 2. -/
def pathUnit (d : ℕ) : ℕ := polyDeg d + 2

/-- Expanded MDP state space: core states plus intermediate path states (and unused self-loops). -/
abbrev MDPState (d : ℕ) := CoreState d ⊕ (CoreState d × Bool × Fin (6 * pathUnit d))

lemma card_mdpState (d : ℕ) :
    Fintype.card (MDPState d) = (16 * d + 4) * (12 * pathUnit d + 1) := by
  simp only [MDPState, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    card_coreState]
  ring

def nextS {d : ℕ} (i : Fin d) : CoreState d :=
  if h : i.1 + 1 < d then .s ⟨i.1 + 1, h⟩ else .sd

def nextSb {d : ℕ} (i : Fin d) : CoreState d :=
  if h : i.1 + 1 < d then .sb ⟨i.1 + 1, h⟩ else .sbd

def prevSc {d : ℕ} (i : Fin d) : CoreState d :=
  if h : 0 < i.1 then .sc ⟨i.1 - 1, by omega⟩ else .scm1

def prevSz {d : ℕ} (i : Fin d) : CoreState d :=
  if h : 0 < i.1 then .sz ⟨i.1 - 1, by omega⟩ else .szm1

def hasTwoActions {d : ℕ} : CoreState d → Bool
  | .sbd => false
  | .scm1 => false
  | .szm1 => false
  | _ => true

def effAction {d : ℕ} (u : CoreState d) (a : Bool) : Bool :=
  if hasTwoActions u then a else false

/-- Block-transition endpoint (Table 2 of Zhong-Ye 2026). -/
def blockTarget {d : ℕ} (hd : 0 < d) : CoreState d → Bool → CoreState d
  | .s i, false => nextS i
  | .s i, true => .s1 i
  | .s1 i, false => nextS i
  | .s1 i, true => .s2 i
  | .s2 i, false => nextS i
  | .s2 i, true => .s3 i
  | .s3 i, false => nextS i
  | .s3 i, true => .s4 i
  | .s4 i, false => .s5 i
  | .s4 i, true => .sc i
  | .s5 i, false => nextS i
  | .s5 i, true => .sz i
  | .sb i, false => nextSb i
  | .sb i, true => .sb1 i
  | .sb1 i, false => nextSb i
  | .sb1 i, true => .sb2 i
  | .sb2 i, false => nextSb i
  | .sb2 i, true => .sb3 i
  | .sb3 i, false => nextSb i
  | .sb3 i, true => .sb4 i
  | .sb4 i, false => nextSb i
  | .sb4 i, true => .s i
  | .sd, false => .sb ⟨0, hd⟩
  | .sd, true => .s ⟨0, hd⟩
  | .sbd, _ => .sb ⟨0, hd⟩
  | .sc i, false => .sr0 i
  | .sc i, true => .sr1 i
  | .sz i, false => .sr0 i
  | .sz i, true => .sr2 i
  | .scm1, _ => .sb ⟨0, hd⟩
  | .szm1, _ => .sb ⟨0, hd⟩
  | .sr0 i, false => prevSz i
  | .sr0 i, true => nextS i
  | .sr1 i, false => prevSc i
  | .sr1 i, true => .s1 i
  | .sr2 i, false => prevSz i
  | .sr2 i, true => .s1 i

/-- Block-transition length in multiples of pathUnit d (Table 2). -/
def blockLenMult {d : ℕ} : CoreState d → Bool → ℕ
  | .s _, false => 6
  | .s _, true => 1
  | .s1 _, false => 5
  | .s1 _, true => 1
  | .s2 _, false => 4
  | .s2 _, true => 1
  | .s3 _, false => 3
  | .s3 _, true => 1
  | .s4 _, false => 1
  | .s4 _, true => 2
  | .s5 _, false => 1
  | .s5 _, true => 1
  | .sb _, false => 6
  | .sb _, true => 1
  | .sb1 _, false => 5
  | .sb1 _, true => 1
  | .sb2 _, false => 4
  | .sb2 _, true => 1
  | .sb3 _, false => 3
  | .sb3 _, true => 1
  | .sb4 _, false => 2
  | .sb4 _, true => 1
  | .sd, _ => 1
  | .sbd, _ => 1
  | .sc _, _ => 1
  | .sz _, _ => 1
  | .scm1, _ => 1
  | .szm1, _ => 1
  | .sr0 _, false => 1
  | .sr0 _, true => 6
  | .sr1 _, _ => 1
  | .sr2 _, _ => 1

def blockLen {d : ℕ} (u : CoreState d) (a : Bool) : ℕ :=
  blockLenMult u (effAction u a) * pathUnit d

lemma blockLenMult_bounds {d : ℕ} (u : CoreState d) (a : Bool) :
    1 ≤ blockLenMult u a ∧ blockLenMult u a ≤ 6 := by
  cases u <;> cases a <;> simp [blockLenMult]

lemma pathUnit_ge_four {d : ℕ} (hd : 3 ≤ d) : 4 ≤ pathUnit d := by
  have := polyDeg_ge_two hd
  unfold pathUnit
  omega

lemma blockLen_bounds {d : ℕ} (hd : 3 ≤ d) (u : CoreState d) (a : Bool) :
    4 ≤ blockLen u a ∧ blockLen u a ≤ 6 * pathUnit d := by
  have h1 := blockLenMult_bounds u (effAction u a)
  have h2 := pathUnit_ge_four hd
  unfold blockLen
  constructor <;> nlinarith

/-- Polynomial coefficient lookup: index j in 1 .. pathUnit d - 1 corresponds to x^(j-1). -/
def coeffF {d : ℕ} (pf : PolyFamily d) (i : Fin d) (j : ℕ) : ℤ :=
  if h : 1 ≤ j ∧ j ≤ polyDeg d + 1 then pf.HF i ⟨j - 1, by omega⟩ else 0

def coeffG {d : ℕ} (pf : PolyFamily d) (i : Fin d) (j : ℕ) : ℤ :=
  if h : 1 ≤ j ∧ j ≤ polyDeg d + 1 then pf.HG i ⟨j - 1, by omega⟩ else 0

lemma abs_coeffF_le_one {d : ℕ} (pf : PolyFamily d) (i : Fin d) (j : ℕ) :
    |coeffF pf i j| ≤ 1 := by
  unfold coeffF
  split_ifs
  · exact pf.hF_bound i _
  · simp

lemma abs_coeffG_le_one {d : ℕ} (pf : PolyFamily d) (i : Fin d) (j : ℕ) :
    |coeffG pf i j| ≤ 1 := by
  unfold coeffG
  split_ifs
  · exact pf.hG_bound i _
  · simp

/-- Unshifted intermediate step rewards (equations 2.7-2.9 divided by 96*d + 16). -/
def blockStepRew {d : ℕ} (hd : 0 < d) (pf : PolyFamily d) (u : CoreState d) (a : Bool) (j : ℕ) : ℤ :=
  let L := pathUnit d
  let i0 : Fin d := ⟨0, hd⟩
  let im : Fin d := ⟨d - 1, by omega⟩
  match u, effAction u a with
  | .s4 i, false => coeffG pf i j
  | .s4 i, true => 4 * coeffF pf i j - 16 * coeffF pf im j - 2 * coeffF pf i0 j
  | .s5 i, false => -coeffG pf i j
  | .s5 i, true => -coeffG pf i j - 4 * coeffF pf i j - coeffF pf i0 j
  | .sb4 i, false =>
      coeffG pf i j - (if L ≤ j then coeffG pf i (j - L) else 0)
  | .sb4 _, true => -32 * coeffF pf im j
  | .sd, false => 16 * coeffF pf im j
  | .scm1, false => 16 * coeffF pf im j
  | .sr0 i, false => 4 * coeffF pf i j
  | .sr0 i, true =>
      -32 * coeffF pf im j - 4 * coeffF pf i j + 4 * coeffF pf i0 j -
      (if L ≤ j then 4 * coeffF pf i0 (j - L) else 0)
  | .sr1 i, true => -32 * coeffF pf im j - 4 * coeffF pf i j
  | .sr2 i, true => -32 * coeffF pf im j - 4 * coeffF pf i j
  | _, _ => 0

lemma abs_blockStepRew_le {d : ℕ} (hd : 0 < d) (pf : PolyFamily d)
    (u : CoreState d) (a : Bool) (j : ℕ) :
    |blockStepRew hd pf u a j| ≤ 44 := by
  unfold blockStepRew
  dsimp only
  have hF := fun i k => abs_coeffF_le_one pf i k
  have hG := fun i k => abs_coeffG_le_one pf i k
  cases u with
  | s4 i =>
    cases a <;> dsimp [effAction, hasTwoActions]
    · exact (hG i j).trans (by norm_num)
    · have a1 := hF i j; have a2 := hF ⟨d - 1, by omega⟩ j; have a3 := hF ⟨0, hd⟩ j
      rw [abs_le] at a1 a2 a3 ⊢; omega
  | s5 i =>
    cases a <;> dsimp [effAction, hasTwoActions]
    · rw [abs_neg]; exact (hG i j).trans (by norm_num)
    · have a1 := hG i j; have a2 := hF i j; have a3 := hF ⟨0, hd⟩ j
      rw [abs_le] at a1 a2 a3 ⊢; omega
  | sb4 i =>
    cases a <;> dsimp [effAction, hasTwoActions]
    · split_ifs
      · have a1 := hG i j; have a2 := hG i (j - pathUnit d)
        rw [abs_le] at a1 a2 ⊢; omega
      · have a1 := hG i j; rw [abs_le] at a1 ⊢; omega
    · have a1 := hF ⟨d - 1, by omega⟩ j; rw [abs_le] at a1 ⊢; omega
  | sd =>
    cases a <;> dsimp [effAction, hasTwoActions]
    · have a1 := hF ⟨d - 1, by omega⟩ j; rw [abs_le] at a1 ⊢; omega
    · simp
  | scm1 =>
    cases a <;> dsimp [effAction, hasTwoActions] <;>
      (have a1 := hF ⟨d - 1, by omega⟩ j; rw [abs_le] at a1 ⊢; omega)
  | sr0 i =>
    cases a <;> dsimp [effAction, hasTwoActions]
    · have a1 := hF i j; rw [abs_le] at a1 ⊢; omega
    · split_ifs
      · have a1 := hF ⟨d - 1, by omega⟩ j; have a2 := hF i j
        have a3 := hF ⟨0, hd⟩ j; have a4 := hF ⟨0, hd⟩ (j - pathUnit d)
        rw [abs_le] at a1 a2 a3 a4 ⊢; omega
      · have a1 := hF ⟨d - 1, by omega⟩ j; have a2 := hF i j; have a3 := hF ⟨0, hd⟩ j
        rw [abs_le] at a1 a2 a3 ⊢; omega
  | sr1 i =>
    cases a <;> dsimp [effAction, hasTwoActions]
    · simp
    · have a1 := hF ⟨d - 1, by omega⟩ j; have a2 := hF i j
      rw [abs_le] at a1 a2 ⊢; omega
  | sr2 i =>
    cases a <;> dsimp [effAction, hasTwoActions]
    · simp
    · have a1 := hF ⟨d - 1, by omega⟩ j; have a2 := hF i j
      rw [abs_le] at a1 a2 ⊢; omega
  | _ => cases a <;> simp [effAction, hasTwoActions]

/-- Full expanded MDP transition function. -/
def mdpNext {d : ℕ} (hd : 3 ≤ d) (s : MDPState d) (a : Bool) : MDPState d :=
  match s with
  | Sum.inl u =>
      Sum.inr (u, effAction u a, ⟨1, by have := pathUnit_ge_four hd; omega⟩)
  | Sum.inr (u, a0, k) =>
      if h1 : 1 ≤ k.1 ∧ k.1 + 1 < blockLen u a0 then
        Sum.inr (u, a0, ⟨k.1 + 1, by have := (blockLen_bounds hd u a0).2; omega⟩)
      else if k.1 + 1 = blockLen u a0 then
        Sum.inl (blockTarget (by omega) u (effAction u a0))
      else
        Sum.inr (u, a0, k)

/-- Full expanded MDP unshifted integer reward in [-44, 44]. -/
def mdpRewUnshifted {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (s : MDPState d) (_a : Bool) : ℤ :=
  match s with
  | Sum.inl _ => 0
  | Sum.inr (u, a0, k) =>
      if 1 ≤ k.1 ∧ k.1 < blockLen u a0 then
        blockStepRew (by omega) pf u a0 k.1
      else
        0

lemma abs_mdpRewUnshifted_le {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (s : MDPState d) (a : Bool) :
    |mdpRewUnshifted hd pf s a| ≤ 44 := by
  cases s with
  | inl u => simp [mdpRewUnshifted]
  | inr p =>
    rcases p with ⟨u, a0, k⟩
    simp only [mdpRewUnshifted]
    split_ifs
    · exact abs_blockStepRew_le (by omega) pf u a0 k.1
    · simp

/-- Full expanded MDP shifted reward in Fin 89 ({0, ..., 88}). -/
def mdpRew {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (s : MDPState d) (a : Bool) : Fin 89 :=
  ⟨(mdpRewUnshifted hd pf s a + 44).toNat, by
    have h := abs_mdpRewUnshifted_le hd pf s a
    rw [abs_le] at h
    omega⟩

lemma mdpRew_val_cast {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (s : MDPState d) (a : Bool) :
    ((mdpRew hd pf s a).1 : ℚ) = (mdpRewUnshifted hd pf s a : ℚ) + 44 := by
  have h := abs_mdpRewUnshifted_le hd pf s a
  rw [abs_le] at h
  have hnonneg : 0 ≤ mdpRewUnshifted hd pf s a + 44 := by omega
  have hto : ((mdpRewUnshifted hd pf s a + 44).toNat : ℤ) = mdpRewUnshifted hd pf s a + 44 :=
    Int.toNat_of_nonneg hnonneg
  have hq : ((mdpRew hd pf s a).1 : ℤ) = mdpRewUnshifted hd pf s a + 44 := hto
  exact_mod_cast hq

/-- Discounted reward collected along a block-path from core state u under action a. -/
def blockDiscRew {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (u : CoreState d) (a : Bool) (γ : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 (blockLen u a), (blockStepRew (by omega) pf u a j : ℝ) * γ ^ j

/-- Exact collapse of intermediate path states (1 <= m <= blockLen u a - 1). -/
lemma bellman_inr_eval {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    {γ : ℝ} {π : MDPState d → Bool} {V : MDPState d → ℝ}
    (hV : ∀ s, V s = (mdpRewUnshifted hd pf s (π s) : ℝ) + γ * V (mdpNext hd s (π s)))
    (u : CoreState d) (a : Bool) :
    ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ blockLen u a - 1),
      V (Sum.inr (u, effAction u a, ⟨blockLen u a - m, by
        have := (blockLen_bounds hd u a).2; omega⟩)) =
      (∑ j ∈ Finset.Ico (blockLen u a - m) (blockLen u a),
        (blockStepRew (by omega) pf u a j : ℝ) * γ ^ (j - (blockLen u a - m))) +
      γ ^ m * V (Sum.inl (blockTarget (by omega) u (effAction u a))) := by
  intro m
  induction m with
  | zero => intro hm1 _; omega
  | succ m ih =>
    intro hm1 hm2
    have hmlen : blockLen u (effAction u a) = blockLen u a := by
      unfold blockLen
      have : effAction u (effAction u a) = effAction u a := by
        cases u <;> simp [effAction, hasTwoActions]
      rw [this]
    have hrew_eff : ∀ j, blockStepRew (by omega) pf u (effAction u a) j =
        blockStepRew (by omega) pf u a j := by
      intro j
      unfold blockStepRew
      have : effAction u (effAction u a) = effAction u a := by
        cases u <;> simp [effAction, hasTwoActions]
      simp [this]
    set k0 := blockLen u a - (m + 1)
    have hk0_pos : 1 ≤ k0 := by omega
    by_cases hm0 : m = 0
    · subst hm0
      have hspec := hV (Sum.inr (u, effAction u a, ⟨k0, by
        have := (blockLen_bounds hd u a).2; omega⟩))
      have heq_len : k0 + 1 = blockLen u (effAction u a) := by omega
      have hlt_len : k0 < blockLen u (effAction u a) := by omega
      have hnext : mdpNext hd (Sum.inr (u, effAction u a, ⟨k0, by
          have := (blockLen_bounds hd u a).2; omega⟩))
          (π (Sum.inr (u, effAction u a, ⟨k0, by
            have := (blockLen_bounds hd u a).2; omega⟩))) =
          Sum.inl (blockTarget (by omega) u (effAction u a)) := by
        have hlt_false : ¬ (1 ≤ k0 ∧ k0 + 1 < blockLen u (effAction u a)) := by omega
        have heff : effAction u (effAction u a) = effAction u a := by
          cases u <;> simp [effAction, hasTwoActions]
        dsimp only [mdpNext]
        rw [dif_neg hlt_false, if_pos heq_len, heff]
      have hrew : mdpRewUnshifted hd pf (Sum.inr (u, effAction u a, ⟨k0, by
          have := (blockLen_bounds hd u a).2; omega⟩))
          (π (Sum.inr (u, effAction u a, ⟨k0, by
            have := (blockLen_bounds hd u a).2; omega⟩))) =
          blockStepRew (by omega) pf u a k0 := by
        simp only [mdpRewUnshifted, hk0_pos, hlt_len, and_self, ite_true, hrew_eff]
      rw [hspec, hnext, hrew]
      have hico : Finset.Ico k0 (blockLen u a) = {k0} := by
        have : blockLen u a = k0 + 1 := by omega
        rw [this, Nat.Ico_succ_singleton]
      rw [hico, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one, pow_one]
    · have hm_pos : 1 ≤ m := by omega
      have hlt_succ : k0 + 1 < blockLen u (effAction u a) := by omega
      have hlt_len : k0 < blockLen u (effAction u a) := by omega
      have hspec := hV (Sum.inr (u, effAction u a, ⟨k0, by
        have := (blockLen_bounds hd u a).2; omega⟩))
      have hnext : mdpNext hd (Sum.inr (u, effAction u a, ⟨k0, by
          have := (blockLen_bounds hd u a).2; omega⟩))
          (π (Sum.inr (u, effAction u a, ⟨k0, by
            have := (blockLen_bounds hd u a).2; omega⟩))) =
          Sum.inr (u, effAction u a, ⟨k0 + 1, by
            have := (blockLen_bounds hd u a).2; omega⟩) := by
        simp only [mdpNext, hk0_pos, hlt_succ, and_self, dite_true]
      have hrew : mdpRewUnshifted hd pf (Sum.inr (u, effAction u a, ⟨k0, by
          have := (blockLen_bounds hd u a).2; omega⟩))
          (π (Sum.inr (u, effAction u a, ⟨k0, by
            have := (blockLen_bounds hd u a).2; omega⟩))) =
          blockStepRew (by omega) pf u a k0 := by
        simp only [mdpRewUnshifted, hk0_pos, hlt_len, and_self, ite_true, hrew_eff]
      rw [hspec, hnext, hrew]
      have hk_eq : k0 + 1 = blockLen u a - m := by omega
      have hfin_eq : (⟨k0 + 1, by have := (blockLen_bounds hd u a).2; omega⟩ :
          Fin (6 * pathUnit d)) =
          ⟨blockLen u a - m, by have := (blockLen_bounds hd u a).2; omega⟩ := by
        ext; exact hk_eq
      rw [hfin_eq, ih hm_pos (by omega)]
      have hico_split : Finset.Ico k0 (blockLen u a) =
          insert k0 (Finset.Ico (k0 + 1) (blockLen u a)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hk0_not_mem : k0 ∉ Finset.Ico (k0 + 1) (blockLen u a) := by simp
      rw [hico_split, Finset.sum_insert hk0_not_mem, Nat.sub_self, pow_zero, mul_one,
        mul_add, ← mul_assoc, ← pow_succ', ← add_assoc]
      congr 1
      rw [add_right_inj, Finset.mul_sum, ← hk_eq]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjge : k0 + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hexp : j - k0 = (j - (k0 + 1)) + 1 := by omega
      rw [hexp, pow_succ']
      ring

/-- Master block-Bellman formula at core states for any action a. -/
lemma bellman_core_action {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    {γ : ℝ} {π : MDPState d → Bool} {V : MDPState d → ℝ}
    (hV : ∀ s, V s = (mdpRewUnshifted hd pf s (π s) : ℝ) + γ * V (mdpNext hd s (π s)))
    (u : CoreState d) (a : Bool) :
    (mdpRewUnshifted hd pf (Sum.inl u) a : ℝ) + γ * V (mdpNext hd (Sum.inl u) a) =
    blockDiscRew hd pf u a γ +
      γ ^ blockLen u a * V (Sum.inl (blockTarget (by omega) u (effAction u a))) := by
  simp only [mdpRewUnshifted, Int.cast_zero, zero_add, mdpNext]
  have hlen := (blockLen_bounds hd u a).1
  have hm := bellman_inr_eval hd pf hV u a (blockLen u a - 1) (by omega) le_rfl
  have hsub : blockLen u a - (blockLen u a - 1) = 1 := by omega
  have hfin : (⟨1, by have := pathUnit_ge_four hd; omega⟩ : Fin (6 * pathUnit d)) =
      ⟨blockLen u a - (blockLen u a - 1), by have := (blockLen_bounds hd u a).2; omega⟩ := by
    ext; exact hsub.symm
  rw [hfin, hm, hsub, mul_add, ← mul_assoc, ← pow_succ']
  have hexp : blockLen u a - 1 + 1 = blockLen u a := by omega
  rw [hexp]
  congr 1
  unfold blockDiscRew
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  rw [show γ ^ j = γ * γ ^ (j - 1) by rw [← pow_succ', Nat.sub_add_cancel hj1]]
  ring

/-- Evaluated polynomials PF and PG at γ. -/
def evalPF {d : ℕ} (pf : PolyFamily d) (i : Fin d) (γ : ℝ) : ℝ :=
  ∑ j : Fin (polyDeg d + 1), (pf.HF i j : ℝ) * γ ^ j.1

def evalPG {d : ℕ} (pf : PolyFamily d) (i : Fin d) (γ : ℝ) : ℝ :=
  ∑ j : Fin (polyDeg d + 1), (pf.HG i j : ℝ) * γ ^ j.1

lemma sum_coeffF_eq {d : ℕ} (pf : PolyFamily d) (i : Fin d) (γ : ℝ) (M : ℕ)
    (hM : pathUnit d ≤ M) :
    ∑ j ∈ Finset.Ico 1 M, (coeffF pf i j : ℝ) * γ ^ j = γ * evalPF pf i γ := by
  have hsub : Finset.Ico 1 (pathUnit d) ⊆ Finset.Ico 1 M := Finset.Ico_subset_Ico_right hM
  rw [← Finset.sum_subset hsub]
  · unfold evalPF
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j hj => ⟨j - 1, by
        have := (Finset.mem_Ico.mp hj).2; unfold pathUnit at this; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j1 hj1 j2 hj2 h => by
        have h1 := (Finset.mem_Ico.mp hj1).1
        have h2 := (Finset.mem_Ico.mp hj2).1
        have heq := congrArg Fin.val h
        dsimp at heq; omega)
      (fun k _ => ⟨k.1 + 1, by
        rw [Finset.mem_Ico]; unfold pathUnit; omega, by ext; simp⟩)
      (fun j hj => ?_)
    have hj1 := (Finset.mem_Ico.mp hj).1
    have hj2 := (Finset.mem_Ico.mp hj).2
    have hjle : j ≤ polyDeg d + 1 := by unfold pathUnit at hj2; omega
    simp only [coeffF, hj1, hjle, and_self, dite_true]
    rw [show γ ^ j = γ * γ ^ (j - 1) by rw [← pow_succ', Nat.sub_add_cancel hj1]]
    ring
  · intro j _ hjnot
    have hgt : polyDeg d + 1 < j ∨ j < 1 := by
      simp only [Finset.mem_Ico] at hjnot
      unfold pathUnit at hjnot
      omega
    have hnot : ¬ (1 ≤ j ∧ j ≤ polyDeg d + 1) := by omega
    simp [coeffF, hnot]

lemma sum_coeffG_eq {d : ℕ} (pf : PolyFamily d) (i : Fin d) (γ : ℝ) (M : ℕ)
    (hM : pathUnit d ≤ M) :
    ∑ j ∈ Finset.Ico 1 M, (coeffG pf i j : ℝ) * γ ^ j = γ * evalPG pf i γ := by
  have hsub : Finset.Ico 1 (pathUnit d) ⊆ Finset.Ico 1 M := Finset.Ico_subset_Ico_right hM
  rw [← Finset.sum_subset hsub]
  · unfold evalPG
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j hj => ⟨j - 1, by
        have := (Finset.mem_Ico.mp hj).2; unfold pathUnit at this; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j1 hj1 j2 hj2 h => by
        have h1 := (Finset.mem_Ico.mp hj1).1
        have h2 := (Finset.mem_Ico.mp hj2).1
        have heq := congrArg Fin.val h
        dsimp at heq; omega)
      (fun k _ => ⟨k.1 + 1, by
        rw [Finset.mem_Ico]; unfold pathUnit; omega, by ext; simp⟩)
      (fun j hj => ?_)
    have hj1 := (Finset.mem_Ico.mp hj).1
    have hj2 := (Finset.mem_Ico.mp hj).2
    have hjle : j ≤ polyDeg d + 1 := by unfold pathUnit at hj2; omega
    simp only [coeffG, hj1, hjle, and_self, dite_true]
    rw [show γ ^ j = γ * γ ^ (j - 1) by rw [← pow_succ', Nat.sub_add_cancel hj1]]
    ring
  · intro j _ hjnot
    have hnot : ¬ (1 ≤ j ∧ j ≤ polyDeg d + 1) := by
      simp only [Finset.mem_Ico] at hjnot
      unfold pathUnit at hjnot
      omega
    simp [coeffG, hnot]

lemma sum_shifted_coeffF_eq {d : ℕ} (pf : PolyFamily d) (i : Fin d) (γ : ℝ) (M : ℕ)
    (hM : 2 * pathUnit d ≤ M) :
    ∑ j ∈ Finset.Ico 1 M,
      ((if pathUnit d ≤ j then coeffF pf i (j - pathUnit d) else 0) : ℝ) * γ ^ j =
    γ ^ (pathUnit d + 1) * evalPF pf i γ := by
  set L := pathUnit d
  have hsub : Finset.Ico (L + 1) (2 * L) ⊆ Finset.Ico 1 M := by
    intro j hj
    rw [Finset.mem_Ico] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · have hbij : ∑ j ∈ Finset.Ico (L + 1) (2 * L),
        ((if L ≤ j then coeffF pf i (j - L) else 0) : ℝ) * γ ^ j =
        γ ^ L * ∑ k ∈ Finset.Ico 1 L, (coeffF pf i k : ℝ) * γ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - L)
        (fun j hj => by rw [Finset.mem_Ico] at hj ⊢; omega)
        (fun j1 hj1 j2 hj2 h => by
          rw [Finset.mem_Ico] at hj1 hj2; omega)
        (fun k hk => ⟨k + L, by rw [Finset.mem_Ico] at hk ⊢; omega, by omega⟩)
        (fun j hj => ?_)
      have hjge : L ≤ j := by rw [Finset.mem_Ico] at hj; omega
      simp only [hjge, ite_true]
      rw [show γ ^ j = γ ^ L * γ ^ (j - L) by rw [← pow_add, Nat.add_sub_cancel' hjge]]
      ring
    rw [hbij, sum_coeffF_eq pf i γ L le_rfl]
    rw [← mul_assoc, ← pow_succ]
  · intro j hj hjnot
    rw [Finset.mem_Ico] at hj hjnot
    by_cases hLj : L ≤ j
    · simp only [hLj, ite_true]
      have hbad : ¬ (1 ≤ j - L ∧ j - L ≤ polyDeg d + 1) := by
        unfold L pathUnit at *
        omega
      have hz : coeffF pf i (j - L) = 0 := by unfold coeffF; rw [dif_neg hbad]
      simp [hz]
    · simp [hLj]

lemma sum_shifted_coeffG_eq {d : ℕ} (pf : PolyFamily d) (i : Fin d) (γ : ℝ) (M : ℕ)
    (hM : 2 * pathUnit d ≤ M) :
    ∑ j ∈ Finset.Ico 1 M,
      ((if pathUnit d ≤ j then coeffG pf i (j - pathUnit d) else 0) : ℝ) * γ ^ j =
    γ ^ (pathUnit d + 1) * evalPG pf i γ := by
  set L := pathUnit d
  have hsub : Finset.Ico (L + 1) (2 * L) ⊆ Finset.Ico 1 M := by
    intro j hj
    rw [Finset.mem_Ico] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · have hbij : ∑ j ∈ Finset.Ico (L + 1) (2 * L),
        ((if L ≤ j then coeffG pf i (j - L) else 0) : ℝ) * γ ^ j =
        γ ^ L * ∑ k ∈ Finset.Ico 1 L, (coeffG pf i k : ℝ) * γ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - L)
        (fun j hj => by rw [Finset.mem_Ico] at hj ⊢; omega)
        (fun j1 hj1 j2 hj2 h => by
          rw [Finset.mem_Ico] at hj1 hj2; omega)
        (fun k hk => ⟨k + L, by rw [Finset.mem_Ico] at hk ⊢; omega, by omega⟩)
        (fun j hj => ?_)
      have hjge : L ≤ j := by rw [Finset.mem_Ico] at hj; omega
      simp only [hjge, ite_true]
      rw [show γ ^ j = γ ^ L * γ ^ (j - L) by rw [← pow_add, Nat.add_sub_cancel' hjge]]
      ring
    rw [hbij, sum_coeffG_eq pf i γ L le_rfl]
    rw [← mul_assoc, ← pow_succ]
  · intro j hj hjnot
    rw [Finset.mem_Ico] at hj hjnot
    by_cases hLj : L ≤ j
    · simp only [hLj, ite_true]
      have hbad : ¬ (1 ≤ j - L ∧ j - L ≤ polyDeg d + 1) := by
        unfold L pathUnit at *
        omega
      have hz : coeffG pf i (j - L) = 0 := by unfold coeffG; rw [dif_neg hbad]
      simp [hz]
    · simp [hLj]

/-- Closed-form discounted block-rewards for all core states and actions. -/
lemma blockDiscRew_s4_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) :
    blockDiscRew hd pf (.s4 i) false γ = γ * evalPG pf i γ := by
  unfold blockDiscRew blockLen blockLenMult
  simp only [effAction, hasTwoActions, ite_true, one_mul, blockStepRew]
  exact sum_coeffG_eq pf i γ (pathUnit d) le_rfl

lemma blockDiscRew_s4_true {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) :
    blockDiscRew hd pf (.s4 i) true γ =
    γ * (4 * evalPF pf i γ - 16 * evalPF pf ⟨d - 1, by omega⟩ γ - 2 * evalPF pf ⟨0, by omega⟩ γ) := by
  unfold blockDiscRew blockLen blockLenMult
  simp only [effAction, hasTwoActions, ite_true, blockStepRew]
  have h1 : ∀ j, (((4 * coeffF pf i j - 16 * coeffF pf ⟨d - 1, by omega⟩ j -
      2 * coeffF pf ⟨0, by omega⟩ j : ℤ) : ℝ) * γ ^ j) =
      4 * ((coeffF pf i j : ℝ) * γ ^ j) - 16 * ((coeffF pf ⟨d - 1, by omega⟩ j : ℝ) * γ ^ j) -
      2 * ((coeffF pf ⟨0, by omega⟩ j : ℝ) * γ ^ j) := by
    intro j; push_cast; ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_coeffF_eq pf i γ (2 * pathUnit d) (by omega),
    sum_coeffF_eq pf ⟨d - 1, by omega⟩ γ (2 * pathUnit d) (by omega),
    sum_coeffF_eq pf ⟨0, by omega⟩ γ (2 * pathUnit d) (by omega)]
  ring

lemma blockDiscRew_s5_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) :
    blockDiscRew hd pf (.s5 i) false γ = -(γ * evalPG pf i γ) := by
  unfold blockDiscRew blockLen blockLenMult
  simp only [effAction, hasTwoActions, ite_true, one_mul, blockStepRew]
  simp_rw [Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  rw [sum_coeffG_eq pf i γ (pathUnit d) le_rfl]

lemma blockDiscRew_s5_true {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) :
    blockDiscRew hd pf (.s5 i) true γ =
    γ * (-evalPG pf i γ - 4 * evalPF pf i γ - evalPF pf ⟨0, by omega⟩ γ) := by
  unfold blockDiscRew blockLen blockLenMult
  simp only [effAction, hasTwoActions, ite_true, one_mul, blockStepRew]
  have h1 : ∀ j, (((-coeffG pf i j - 4 * coeffF pf i j - coeffF pf ⟨0, by omega⟩ j : ℤ) : ℝ) * γ ^ j) =
      -((coeffG pf i j : ℝ) * γ ^ j) - 4 * ((coeffF pf i j : ℝ) * γ ^ j) -
      ((coeffF pf ⟨0, by omega⟩ j : ℝ) * γ ^ j) := by
    intro j; push_cast; ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [sum_coeffG_eq pf i γ (pathUnit d) le_rfl,
    sum_coeffF_eq pf i γ (pathUnit d) le_rfl,
    sum_coeffF_eq pf ⟨0, by omega⟩ γ (pathUnit d) le_rfl]
  ring

lemma blockDiscRew_sb4_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) :
    blockDiscRew hd pf (.sb4 i) false γ = γ * (1 - γ ^ pathUnit d) * evalPG pf i γ := by
  unfold blockDiscRew blockLen blockLenMult
  simp only [effAction, hasTwoActions, ite_true, blockStepRew]
  have h1 : ∀ j, (((coeffG pf i j - (if pathUnit d ≤ j then coeffG pf i (j - pathUnit d) else 0) : ℤ) : ℝ) * γ ^ j) =
      (coeffG pf i j : ℝ) * γ ^ j -
      ((if pathUnit d ≤ j then coeffG pf i (j - pathUnit d) else 0) : ℝ) * γ ^ j := by
    intro j; split_ifs <;> push_cast <;> ring
  simp_rw [h1, Finset.sum_sub_distrib]
  rw [sum_coeffG_eq pf i γ (2 * pathUnit d) (by omega),
    sum_shifted_coeffG_eq pf i γ (2 * pathUnit d) le_rfl, pow_succ]
  ring

lemma blockDiscRew_sb4_true {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) :
    blockDiscRew hd pf (.sb4 i) true γ = -32 * γ * evalPF pf ⟨d - 1, by omega⟩ γ := by
  unfold blockDiscRew blockLen blockLenMult
  simp only [effAction, hasTwoActions, ite_true, one_mul, blockStepRew]
  have h1 : ∀ j, (((-32 * coeffF pf ⟨d - 1, by omega⟩ j : ℤ) : ℝ) * γ ^ j) =
      -32 * ((coeffF pf ⟨d - 1, by omega⟩ j : ℝ) * γ ^ j) := by
    intro j; push_cast; ring
  simp_rw [h1, ← Finset.mul_sum]
  rw [sum_coeffF_eq pf ⟨d - 1, by omega⟩ γ (pathUnit d) le_rfl]
  ring

lemma blockDiscRew_sd_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (γ : ℝ) :
    blockDiscRew hd pf .sd false γ = 16 * γ * evalPF pf ⟨d - 1, by omega⟩ γ := by
  unfold blockDiscRew blockLen blockLenMult
  simp only [effAction, hasTwoActions, ite_true, one_mul, blockStepRew]
  have h1 : ∀ j, (((16 * coeffF pf ⟨d - 1, by omega⟩ j : ℤ) : ℝ) * γ ^ j) =
      16 * ((coeffF pf ⟨d - 1, by omega⟩ j : ℝ) * γ ^ j) := by
    intro j; push_cast; ring
  simp_rw [h1, ← Finset.mul_sum]
  rw [sum_coeffF_eq pf ⟨d - 1, by omega⟩ γ (pathUnit d) le_rfl]
  ring

lemma blockDiscRew_scm1 {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (a : Bool) (γ : ℝ) :
    blockDiscRew hd pf .scm1 a γ = 16 * γ * evalPF pf ⟨d - 1, by omega⟩ γ := by
  unfold blockDiscRew blockLen blockLenMult
  simp only [effAction, hasTwoActions, Bool.false_eq_true, ite_false, one_mul, blockStepRew]
  have h1 : ∀ j, (((16 * coeffF pf ⟨d - 1, by omega⟩ j : ℤ) : ℝ) * γ ^ j) =
      16 * ((coeffF pf ⟨d - 1, by omega⟩ j : ℝ) * γ ^ j) := by
    intro j; push_cast; ring
  simp_rw [h1, ← Finset.mul_sum]
  rw [sum_coeffF_eq pf ⟨d - 1, by omega⟩ γ (pathUnit d) le_rfl]
  ring

lemma blockDiscRew_sr0_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) :
    blockDiscRew hd pf (.sr0 i) false γ = 4 * γ * evalPF pf i γ := by
  unfold blockDiscRew blockLen blockLenMult
  simp only [effAction, hasTwoActions, ite_true, one_mul, blockStepRew]
  have h1 : ∀ j, (((4 * coeffF pf i j : ℤ) : ℝ) * γ ^ j) =
      4 * ((coeffF pf i j : ℝ) * γ ^ j) := by
    intro j; push_cast; ring
  simp_rw [h1, ← Finset.mul_sum]
  rw [sum_coeffF_eq pf i γ (pathUnit d) le_rfl]
  ring

lemma blockDiscRew_sr0_true {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) :
    blockDiscRew hd pf (.sr0 i) true γ =
    γ * (-32 * evalPF pf ⟨d - 1, by omega⟩ γ - 4 * evalPF pf i γ +
      4 * (1 - γ ^ pathUnit d) * evalPF pf ⟨0, by omega⟩ γ) := by
  unfold blockDiscRew blockLen blockLenMult
  simp only [effAction, hasTwoActions, ite_true, blockStepRew]
  have h1 : ∀ j, (((-32 * coeffF pf ⟨d - 1, by omega⟩ j - 4 * coeffF pf i j +
      4 * coeffF pf ⟨0, by omega⟩ j -
      (if pathUnit d ≤ j then 4 * coeffF pf ⟨0, by omega⟩ (j - pathUnit d) else 0) : ℤ) : ℝ) * γ ^ j) =
      -32 * ((coeffF pf ⟨d - 1, by omega⟩ j : ℝ) * γ ^ j) -
      4 * ((coeffF pf i j : ℝ) * γ ^ j) +
      4 * ((coeffF pf ⟨0, by omega⟩ j : ℝ) * γ ^ j) -
      4 * (((if pathUnit d ≤ j then coeffF pf ⟨0, by omega⟩ (j - pathUnit d) else 0) : ℝ) * γ ^ j) := by
    intro j; split_ifs <;> push_cast <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_coeffF_eq pf ⟨d - 1, by omega⟩ γ (6 * pathUnit d) (by omega),
    sum_coeffF_eq pf i γ (6 * pathUnit d) (by omega),
    sum_coeffF_eq pf ⟨0, by omega⟩ γ (6 * pathUnit d) (by omega),
    sum_shifted_coeffF_eq pf ⟨0, by omega⟩ γ (6 * pathUnit d) (by omega), pow_succ]
  ring

lemma blockDiscRew_sr1_true {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) :
    blockDiscRew hd pf (.sr1 i) true γ =
    γ * (-32 * evalPF pf ⟨d - 1, by omega⟩ γ - 4 * evalPF pf i γ) := by
  unfold blockDiscRew blockLen blockLenMult
  simp only [effAction, hasTwoActions, ite_true, one_mul, blockStepRew]
  have h1 : ∀ j, (((-32 * coeffF pf ⟨d - 1, by omega⟩ j - 4 * coeffF pf i j : ℤ) : ℝ) * γ ^ j) =
      -32 * ((coeffF pf ⟨d - 1, by omega⟩ j : ℝ) * γ ^ j) -
      4 * ((coeffF pf i j : ℝ) * γ ^ j) := by
    intro j; push_cast; ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_coeffF_eq pf ⟨d - 1, by omega⟩ γ (pathUnit d) le_rfl,
    sum_coeffF_eq pf i γ (pathUnit d) le_rfl]
  ring

lemma blockDiscRew_sr2_true {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) :
    blockDiscRew hd pf (.sr2 i) true γ =
    γ * (-32 * evalPF pf ⟨d - 1, by omega⟩ γ - 4 * evalPF pf i γ) := by
  unfold blockDiscRew blockLen blockLenMult
  simp only [effAction, hasTwoActions, ite_true, one_mul, blockStepRew]
  have h1 : ∀ j, (((-32 * coeffF pf ⟨d - 1, by omega⟩ j - 4 * coeffF pf i j : ℤ) : ℝ) * γ ^ j) =
      -32 * ((coeffF pf ⟨d - 1, by omega⟩ j : ℝ) * γ ^ j) -
      4 * ((coeffF pf i j : ℝ) * γ ^ j) := by
    intro j; push_cast; ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_coeffF_eq pf ⟨d - 1, by omega⟩ γ (pathUnit d) le_rfl,
    sum_coeffF_eq pf i γ (pathUnit d) le_rfl]
  ring

lemma blockDiscRew_zero_other {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (u : CoreState d) (a : Bool) (γ : ℝ)
    (h : ∀ j, blockStepRew (by omega) pf u a j = 0) :
    blockDiscRew hd pf u a γ = 0 := by
  unfold blockDiscRew
  refine Finset.sum_eq_zero (fun j _ => by simp [h j])

end RefuteHowardQuarter
