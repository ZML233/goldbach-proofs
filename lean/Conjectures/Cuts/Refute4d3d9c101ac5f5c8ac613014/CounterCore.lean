import Mathlib
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.PolyFamily
import Conjectures.Cuts.Refute4d3d9c101ac5f5c8ac613014.MDPConstruction

namespace RefuteHowardQuarter

open Finset Filter Topology

/-- Bit vector predicates and binary increment on Fin d -> Bool. -/
def allOnes {d : ℕ} (b : Fin d → Bool) : Prop := ∀ i : Fin d, b i = true

instance instDecidableAllOnes {d : ℕ} (b : Fin d → Bool) : Decidable (allOnes b) :=
  inferInstanceAs (Decidable (∀ i : Fin d, b i = true))

lemma exists_zero_of_not_allOnes {d : ℕ} {b : Fin d → Bool} (hb : ¬ allOnes b) :
    ∃ k : ℕ, ∃ hk : k < d, b ⟨k, hk⟩ = false := by
  by_contra h
  push Not at h
  apply hb
  intro i
  cases hbi : b i
  · exact absurd hbi (h i.1 i.2)
  · rfl

noncomputable def leastZero {d : ℕ} (b : Fin d → Bool) (hb : ¬ allOnes b) : Fin d :=
  ⟨Nat.find (exists_zero_of_not_allOnes hb), (Nat.find_spec (exists_zero_of_not_allOnes hb)).1⟩

lemma leastZero_spec {d : ℕ} (b : Fin d → Bool) (hb : ¬ allOnes b) :
    b (leastZero b hb) = false :=
  (Nat.find_spec (exists_zero_of_not_allOnes hb)).2

lemma leastZero_lt {d : ℕ} (b : Fin d → Bool) (hb : ¬ allOnes b)
    (i : Fin d) (hi : i.1 < (leastZero b hb).1) : b i = true := by
  cases hbi : b i with
  | true => rfl
  | false =>
    exfalso
    exact Nat.find_min (exists_zero_of_not_allOnes hb) hi ⟨i.2, hbi⟩

noncomputable def bitSucc {d : ℕ} (b : Fin d → Bool) (hb : ¬ allOnes b) : Fin d → Bool :=
  fun i =>
    if i.1 < (leastZero b hb).1 then false
    else if i.1 = (leastZero b hb).1 then true
    else b i

/-- Standard binary encoding of a natural number k into Fin d -> Bool. -/
def bitsOf (d : ℕ) (k : ℕ) : Fin d → Bool := fun i => Nat.testBit k i.1

lemma bitsOf_zero (d : ℕ) : bitsOf d 0 = fun _ => false := by
  funext i; simp [bitsOf]

lemma not_allOnes_bitsOf {d k : ℕ} (hk : k < 2 ^ d - 1) : ¬ allOnes (bitsOf d k) := by
  intro hall
  have hmod : ∀ t ≤ d, k % (2 ^ t) = 2 ^ t - 1 := by
    intro t
    induction t with
    | zero => intro _; simp [Nat.mod_one]
    | succ t iht =>
      intro ht
      have h1 := iht (by omega)
      have hbit : Nat.testBit k t = true := hall ⟨t, by omega⟩
      rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
      have hdiv : (k / 2 ^ t) % 2 = 1 := by simpa using hbit
      have hq := Nat.div_add_mod k (2 ^ t)
      have hq2 := Nat.div_add_mod (k / 2 ^ t) 2
      have hpow : 2 ^ (t + 1) = 2 ^ t * 2 := by ring
      have hm1 := Nat.mod_lt k (Nat.two_pow_pos t)
      have hm2 := Nat.mod_lt (k / 2 ^ t) (by omega : 0 < 2)
      have hlt : k % (2 ^ t) + 2 ^ t * ((k / 2 ^ t) % 2) < 2 ^ (t + 1) := by nlinarith
      have hdecomp : k = 2 ^ (t + 1) * ((k / 2 ^ t) / 2) +
          (k % (2 ^ t) + 2 ^ t * ((k / 2 ^ t) % 2)) := by
        calc k = 2 ^ t * (k / 2 ^ t) + k % (2 ^ t) := hq.symm
          _ = 2 ^ t * (2 * ((k / 2 ^ t) / 2) + (k / 2 ^ t) % 2) + k % (2 ^ t) := by rw [hq2]
          _ = 2 ^ (t + 1) * ((k / 2 ^ t) / 2) + (k % (2 ^ t) + 2 ^ t * ((k / 2 ^ t) % 2)) := by
            rw [hpow]; ring
      conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, h1, hdiv, mul_one]
      have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      omega
  have hmodd := hmod d le_rfl
  have hle : k % (2 ^ d) ≤ k := Nat.mod_le k _
  omega

lemma bitSucc_bitsOf {d k : ℕ} (hk : k < 2 ^ d - 1) :
    bitSucc (bitsOf d k) (not_allOnes_bitsOf hk) = bitsOf d (k + 1) := by
  set hb := not_allOnes_bitsOf hk
  set κ := (leastZero (bitsOf d k) hb).1
  have hκ_lt : κ < d := (leastZero (bitsOf d k) hb).2
  have hκ_zero : Nat.testBit k κ = false := leastZero_spec (bitsOf d k) hb
  have hκ_below : ∀ j < κ, Nat.testBit k j = true := fun j hj =>
    leastZero_lt (bitsOf d k) hb ⟨j, by omega⟩ hj
  have hmod_low : k % (2 ^ κ) = 2 ^ κ - 1 := by
    have hmod : ∀ t ≤ κ, k % (2 ^ t) = 2 ^ t - 1 := by
      intro t
      induction t with
      | zero => intro _; simp [Nat.mod_one]
      | succ t ih =>
        intro ht
        have h1 := ih (by omega)
        have hbit := hκ_below t (by omega)
        rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
        have hdiv : (k / 2 ^ t) % 2 = 1 := by simpa using hbit
        have hq := Nat.div_add_mod k (2 ^ t)
        have hq2 := Nat.div_add_mod (k / 2 ^ t) 2
        have hm1 := Nat.mod_lt k (Nat.two_pow_pos t)
        have hm2 := Nat.mod_lt (k / 2 ^ t) (by omega : 0 < 2)
        have hpow : 2 ^ (t + 1) = 2 ^ t * 2 := by ring
        have hlt : k % (2 ^ t) + 2 ^ t * ((k / 2 ^ t) % 2) < 2 ^ (t + 1) := by nlinarith
        have hdecomp : k = 2 ^ (t + 1) * ((k / 2 ^ t) / 2) +
            (k % (2 ^ t) + 2 ^ t * ((k / 2 ^ t) % 2)) := by
          calc k = 2 ^ t * (k / 2 ^ t) + k % (2 ^ t) := hq.symm
            _ = 2 ^ t * (2 * ((k / 2 ^ t) / 2) + (k / 2 ^ t) % 2) + k % (2 ^ t) := by rw [hq2]
            _ = 2 ^ (t + 1) * ((k / 2 ^ t) / 2) + (k % (2 ^ t) + 2 ^ t * ((k / 2 ^ t) % 2)) := by
              rw [hpow]; ring
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, h1, hdiv, mul_one]
        have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        omega
    exact hmod κ le_rfl
  have hdiv_even : (k / 2 ^ κ) % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hκ_zero
    have hm := Nat.mod_lt (k / 2 ^ κ) (by omega : 0 < 2)
    have hne : (k / 2 ^ κ) % 2 ≠ 1 := by simpa using hκ_zero
    omega
  set q := (k / 2 ^ κ) / 2
  have hk_eq : k = 2 ^ (κ + 1) * q + (2 ^ κ - 1) := by
    have h1 := Nat.div_add_mod k (2 ^ κ)
    have h2 := Nat.div_add_mod (k / 2 ^ κ) 2
    have hpow : 2 ^ (κ + 1) = 2 ^ κ * 2 := by ring
    rw [hpow, ← h1, ← h2, hmod_low, hdiv_even]
    change 2 ^ κ * (2 * q + 0) + (2 ^ κ - 1) = 2 ^ κ * 2 * q + (2 ^ κ - 1)
    ring
  have hk1_eq : k + 1 = 2 ^ (κ + 1) * q + 2 ^ κ := by
    have hpos : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
    omega
  funext i
  simp only [bitSucc, bitsOf]
  split_ifs with hlt heq
  · rw [hk1_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv1 : (2 ^ (κ + 1) * q + 2 ^ κ) / 2 ^ i.1 = 2 ^ (κ + 1 - i.1) * q + 2 ^ (κ - i.1) := by
      have h1 : 2 ^ (κ + 1) = 2 ^ i.1 * 2 ^ (κ + 1 - i.1) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have h2 : 2 ^ κ = 2 ^ i.1 * 2 ^ (κ - i.1) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hmul : 2 ^ (κ + 1) * q + 2 ^ κ = 2 ^ i.1 * (2 ^ (κ + 1 - i.1) * q + 2 ^ (κ - i.1)) := by
        rw [h1, h2]; ring
      rw [hmul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i.1)]
    rw [hdiv1]
    have h2a : 2 ∣ 2 ^ (κ + 1 - i.1) := dvd_pow_self 2 (by omega)
    have h2b : 2 ∣ 2 ^ (κ - i.1) := dvd_pow_self 2 (by omega)
    have h2sum : 2 ∣ 2 ^ (κ + 1 - i.1) * q + 2 ^ (κ - i.1) := dvd_add (dvd_mul_of_dvd_left h2a q) h2b
    have hmod0 : (2 ^ (κ + 1 - i.1) * q + 2 ^ (κ - i.1)) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2sum
    simp [hmod0]
  · rw [heq, hk1_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hmul : 2 ^ (κ + 1) * q + 2 ^ κ = 2 ^ κ * (2 * q + 1) := by
      rw [pow_succ]; ring
    rw [hmul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos κ)]
    have hmod1 : (2 * q + 1) % 2 = 1 := by omega
    simp [hmod1]
  · have hgt : κ + 1 ≤ i.1 := by omega
    have hpow : 2 ^ i.1 = 2 ^ (κ + 1) * 2 ^ (i.1 - (κ + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hgt]
    have hdiv_eq : (k + 1) / 2 ^ i.1 = k / 2 ^ i.1 := by
      rw [hk1_eq, hk_eq, hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1
      have h1 : 2 ^ κ - 1 < 2 ^ (κ + 1) := by rw [pow_succ]; have := Nat.two_pow_pos κ; omega
      have h2 : 2 ^ κ < 2 ^ (κ + 1) := by rw [pow_succ]; have := Nat.two_pow_pos κ; omega
      rw [Nat.mul_add_div (Nat.two_pow_pos (κ + 1)), Nat.mul_add_div (Nat.two_pow_pos (κ + 1)),
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]

/-- Embed a core policy into the full MDP state space (intermediate states always take false). -/
def liftPol {d : ℕ} (p : CoreState d → Bool) : MDPState d → Bool
  | Sum.inl u => p u
  | Sum.inr _ => false

/-- Table 3 policies: π[b] (step 0), π_{t+1}..π_{t+4} (steps 1..4). -/
def piEnc {d : ℕ} (b : Fin d → Bool) : CoreState d → Bool
  | .s i => b i
  | .s1 _ => true
  | .s2 _ => true
  | .s3 _ => true
  | .s4 _ => false
  | .s5 _ => false
  | .sb i => b i
  | .sb1 i => b i
  | .sb2 i => b i
  | .sb3 i => b i
  | .sb4 _ => false
  | .sd => true
  | .sbd => false
  | .sc i => b i
  | .sz i => b i
  | .scm1 => false
  | .szm1 => false
  | .sr0 _ => false
  | .sr1 _ => false
  | .sr2 _ => false

noncomputable def piStep1 {d : ℕ} (b : Fin d → Bool) (hb : ¬ allOnes b) : CoreState d → Bool
  | .s _ => true
  | .s1 _ => true
  | .s2 _ => true
  | .s3 _ => true
  | .s4 i => decide (i.1 < (leastZero b hb).1)
  | .s5 i => decide ((leastZero b hb).1 < i.1 ∧ b i = false)
  | .sb i => b i
  | .sb1 i => b i
  | .sb2 i => b i
  | .sb3 _ => true
  | .sb4 _ => false
  | .sd => false
  | .sbd => false
  | .sc i => decide (i.1 ≤ (leastZero b hb).1)
  | .sz _ => false
  | .scm1 => false
  | .szm1 => false
  | .sr0 _ => false
  | .sr1 _ => false
  | .sr2 _ => false

noncomputable def piStep2 {d : ℕ} (b : Fin d → Bool) (hb : ¬ allOnes b) : CoreState d → Bool
  | .s i => bitSucc b hb i
  | .s1 i => bitSucc b hb i
  | .s2 i => bitSucc b hb i
  | .s3 i => bitSucc b hb i
  | .s4 _ => false
  | .s5 _ => false
  | .sb i => b i
  | .sb1 i => b i
  | .sb2 _ => true
  | .sb3 _ => true
  | .sb4 _ => false
  | .sd => false
  | .sbd => false
  | .sc i => decide (i.1 ≤ (leastZero b hb).1 + 1)
  | .sz _ => false
  | .scm1 => false
  | .szm1 => false
  | .sr0 _ => false
  | .sr1 _ => false
  | .sr2 _ => false

noncomputable def piStep3 {d : ℕ} (b : Fin d → Bool) (hb : ¬ allOnes b) : CoreState d → Bool
  | .s i => bitSucc b hb i
  | .s1 i => bitSucc b hb i
  | .s2 i => bitSucc b hb i
  | .s3 _ => true
  | .s4 _ => false
  | .s5 _ => false
  | .sb i => b i
  | .sb1 _ => true
  | .sb2 _ => true
  | .sb3 _ => true
  | .sb4 _ => false
  | .sd => true
  | .sbd => false
  | .sc i => decide (i.1 ≤ (leastZero b hb).1 + 2)
  | .sz _ => false
  | .scm1 => false
  | .szm1 => false
  | .sr0 _ => false
  | .sr1 _ => false
  | .sr2 _ => false

noncomputable def piStep4 {d : ℕ} (b : Fin d → Bool) (hb : ¬ allOnes b) : CoreState d → Bool
  | .s i => bitSucc b hb i
  | .s1 i => bitSucc b hb i
  | .s2 _ => true
  | .s3 _ => true
  | .s4 _ => false
  | .s5 _ => false
  | .sb _ => true
  | .sb1 _ => true
  | .sb2 _ => true
  | .sb3 _ => true
  | .sb4 _ => true
  | .sd => true
  | .sbd => false
  | .sc i => decide (i.1 ≤ (leastZero b hb).1 + 3)
  | .sz _ => false
  | .scm1 => false
  | .szm1 => false
  | .sr0 _ => true
  | .sr1 _ => true
  | .sr2 _ => true

/-- Limiting ratios f_i and g_i (matching eq. 2.4-2.5). -/
noncomputable def fLim {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) : ℝ :=
  (pf.cF i : ℝ) / (pf.cF ⟨0, by omega⟩ : ℝ)

noncomputable def gLim {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) : ℝ :=
  (pf.cG i : ℝ) / (((96 * d + 16 : ℕ) : ℝ) * (pf.cF ⟨0, by omega⟩ : ℝ))

lemma fLim_zero {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) :
    fLim hd pf ⟨0, by omega⟩ = 1 := by
  unfold fLim
  have hpos : (0 : ℝ) < (pf.cF ⟨0, by omega⟩ : ℝ) := by exact_mod_cast pf.hcF0 (by omega)
  exact div_self (ne_of_gt hpos)

lemma fLim_step {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : ℕ) (hi : i + 1 < d) :
    2 * fLim hd pf ⟨i, by omega⟩ ≤ fLim hd pf ⟨i + 1, hi⟩ := by
  unfold fLim
  have hpos : (0 : ℝ) < (pf.cF ⟨0, by omega⟩ : ℝ) := by exact_mod_cast pf.hcF0 (by omega)
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hpos.le
  exact_mod_cast pf.hcF_step i hi

lemma gLim_step {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : ℕ) (hi : i + 1 < d) :
    2 * gLim hd pf ⟨i, by omega⟩ ≤ gLim hd pf ⟨i + 1, hi⟩ := by
  unfold gLim
  have hpos : (0 : ℝ) < (((96 * d + 16 : ℕ) : ℝ) * (pf.cF ⟨0, by omega⟩ : ℝ)) := by
    have h1 : (0 : ℝ) < ((96 * d + 16 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < (pf.cF ⟨0, by omega⟩ : ℝ) := by exact_mod_cast pf.hcF0 (by omega)
    exact mul_pos h1 h2
  rw [mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ hpos.le
  exact_mod_cast pf.hcG_step i hi

lemma gLim_zero_ge {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) :
    4 * fLim hd pf ⟨d - 1, by omega⟩ ≤ gLim hd pf ⟨0, by omega⟩ := by
  unfold fLim gLim
  have h1 : (0 : ℝ) < ((96 * d + 16 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < (pf.cF ⟨0, by omega⟩ : ℝ) := by exact_mod_cast pf.hcF0 (by omega)
  have h3 : (4 : ℝ) * ((96 * d + 16 : ℕ) : ℝ) * (pf.cF ⟨d - 1, by omega⟩ : ℝ) ≤
      (pf.cG ⟨0, by omega⟩ : ℝ) := by exact_mod_cast pf.hcG0 (by omega)
  rw [mul_div_assoc', div_le_div_iff₀ h2 (mul_pos h1 h2)]
  nlinarith

lemma fLim_ge_one {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) :
    1 ≤ fLim hd pf i := by
  have hind : ∀ k (hk : k < d), 1 ≤ fLim hd pf ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; rw [fLim_zero]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := fLim_step hd pf k hk
      linarith
  exact hind i.1 i.2

lemma fLim_mono {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) {i j : Fin d} (hij : i.1 ≤ j.1) :
    fLim hd pf i ≤ fLim hd pf j := by
  have hind : ∀ k (hk : k < d), i.1 ≤ k → fLim hd pf i ≤ fLim hd pf ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk hle
      have : i = ⟨0, hk⟩ := by ext; dsimp; omega
      rw [this]
    | succ k ih =>
      intro hk hle
      by_cases heq : i.1 = k + 1
      · have : i = ⟨k + 1, hk⟩ := by ext; exact heq
        rw [this]
      · have h1 := ih (by omega) (by omega)
        have h2 := fLim_step hd pf k hk
        have h3 := fLim_ge_one hd pf ⟨k, by omega⟩
        linarith
  exact hind j.1 j.2 hij

lemma sum_fLim_lt {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < i.1), fLim hd pf j ≤
      fLim hd pf i - 1 := by
  have hind : ∀ k (hk : k < d),
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < k), fLim hd pf j ≤
        fLim hd pf ⟨k, hk⟩ - 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hemp : Finset.univ.filter (fun j : Fin d => j.1 < 0) = ∅ := by ext x; simp
      rw [hemp, Finset.sum_empty, fLim_zero]
      linarith
    | succ k ih =>
      intro hk
      have hsplit : Finset.univ.filter (fun j : Fin d => j.1 < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin d => j.1 < k)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k, by omega⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d => j.1 < k) := by
        simp
      rw [hsplit, Finset.sum_insert hnot]
      have h1 := ih (by omega)
      have h2 := fLim_step hd pf k hk
      linarith
  exact hind i.1 i.2

lemma sum_fLim_le {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1), fLim hd pf j ≤
      2 * fLim hd pf i - 1 := by
  have hsplit : Finset.univ.filter (fun j : Fin d => j.1 ≤ i.1) =
      insert i (Finset.univ.filter (fun j : Fin d => j.1 < i.1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : i ∉ Finset.univ.filter (fun j : Fin d => j.1 < i.1) := by simp
  rw [hsplit, Finset.sum_insert hnot]
  have := sum_fLim_lt hd pf i
  linarith

lemma sum_gLim_lt {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < i.1), gLim hd pf j ≤
      gLim hd pf i - gLim hd pf ⟨0, by omega⟩ := by
  have hind : ∀ k (hk : k < d),
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < k), gLim hd pf j ≤
        gLim hd pf ⟨k, hk⟩ - gLim hd pf ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hemp : Finset.univ.filter (fun j : Fin d => j.1 < 0) = ∅ := by ext x; simp
      rw [hemp, Finset.sum_empty]
      linarith
    | succ k ih =>
      intro hk
      have hsplit : Finset.univ.filter (fun j : Fin d => j.1 < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin d => j.1 < k)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : (⟨k, by omega⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d => j.1 < k) := by
        simp
      rw [hsplit, Finset.sum_insert hnot]
      have h1 := ih (by omega)
      have h2 := gLim_step hd pf k hk
      linarith
  exact hind i.1 i.2

/-- Scaled polynomial ratios f_i(γ), g_i(γ), and R_i(γ) (eq. A.3). -/
noncomputable def fRat {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) : ℝ :=
  evalPF pf i γ / evalPF pf ⟨0, by omega⟩ γ

noncomputable def gRat {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) : ℝ :=
  evalPG pf i γ / (((96 * d + 16 : ℕ) : ℝ) * evalPF pf ⟨0, by omega⟩ γ)

noncomputable def rTerm {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) : ℝ :=
  (24 * d + 4 : ℝ) * gRat hd pf i γ * (1 - γ ^ pathUnit d)

lemma rTerm_eq {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) (γ : ℝ) :
    rTerm hd pf i γ = (1 - γ ^ pathUnit d) * evalPG pf i γ / (4 * evalPF pf ⟨0, by omega⟩ γ) := by
  unfold rTerm gRat
  have h96 : ((96 * d + 16 : ℕ) : ℝ) = 4 * (24 * d + 4 : ℝ) := by push_cast; ring
  have h24 : (24 * d + 4 : ℝ) ≠ 0 := by positivity
  rw [h96]
  field_simp [h24]

lemma tendsto_fRat {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) :
    Tendsto (fRat hd pf i) (𝓝[<] (1 : ℝ)) (𝓝 (fLim hd pf i)) := by
  have h1 := pf.hF_lim i
  have h0 := pf.hF_lim ⟨0, by omega⟩
  have hc0 : (pf.cF ⟨0, by omega⟩ : ℝ) ≠ 0 := by
    have : 0 < pf.cF ⟨0, by omega⟩ := pf.hcF0 (by omega)
    exact_mod_cast ne_of_gt this
  have hdiv := h1.div h0 hc0
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hne : (1 - x) ^ pf.rStar ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt hx))
  dsimp only [Pi.div_apply]
  unfold fRat evalPF
  field_simp [hne]

lemma tendsto_gRat {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) :
    Tendsto (gRat hd pf i) (𝓝[<] (1 : ℝ)) (𝓝 (gLim hd pf i)) := by
  have h1 := pf.hG_lim i
  have h0 := pf.hF_lim ⟨0, by omega⟩
  have hc0 : (pf.cF ⟨0, by omega⟩ : ℝ) ≠ 0 := by
    have : 0 < pf.cF ⟨0, by omega⟩ := pf.hcF0 (by omega)
    exact_mod_cast ne_of_gt this
  have h96 : ((96 * d + 16 : ℕ) : ℝ) ≠ 0 := by positivity
  have hdiv := (h1.div h0 hc0).div_const ((96 * d + 16 : ℕ) : ℝ)
  have hlim : (pf.cG i : ℝ) / (pf.cF ⟨0, by omega⟩ : ℝ) / ((96 * d + 16 : ℕ) : ℝ) =
      gLim hd pf i := by
    unfold gLim; ring
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hne : (1 - x) ^ pf.rStar ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt hx))
  dsimp only [Pi.div_apply]
  unfold gRat evalPG evalPF
  field_simp [hne, h96]

lemma tendsto_rTerm_zero {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) :
    Tendsto (rTerm hd pf i) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => (24 * d + 4 : ℝ) * gRat hd pf i x) (𝓝[<] 1)
      (𝓝 ((24 * d + 4 : ℝ) * gLim hd pf i)) :=
    (tendsto_gRat hd pf i).const_mul _
  have h2 : Tendsto (fun x : ℝ => 1 - x ^ pathUnit d) (𝓝[<] 1) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => 1 - x ^ pathUnit d) :=
      continuous_const.sub (continuous_pow (pathUnit d))
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hmul := h1.mul h2
  rw [mul_zero] at hmul
  exact hmul

lemma eventually_pos_evalPF {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) :
    ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < evalPF pf i γ := by
  have hc : 0 < (pf.cF i : ℝ) := by
    have h1 := fLim_ge_one hd pf i
    have h0 : (0 : ℝ) < (pf.cF ⟨0, by omega⟩ : ℝ) := by exact_mod_cast pf.hcF0 (by omega)
    unfold fLim at h1
    have := (one_le_div h0).mp h1
    linarith
  have hlim := pf.hF_lim i
  have hev := hlim.eventually (lt_mem_nhds hc)
  filter_upwards [hev, self_mem_nhdsWithin] with x hx hx1
  have hpow : 0 < (1 - x) ^ pf.rStar := pow_pos (sub_pos.mpr hx1) _
  exact (div_pos_iff_of_pos_right hpow).mp hx

lemma eventually_pos_evalPG {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) :
    ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < evalPG pf i γ := by
  have hc : 0 < (pf.cG i : ℝ) := by
    have h1 := gLim_zero_ge hd pf
    have hfd := fLim_ge_one hd pf ⟨d - 1, by omega⟩
    have hg0 : 0 < gLim hd pf ⟨0, by omega⟩ := by linarith
    have hgi : gLim hd pf ⟨0, by omega⟩ ≤ gLim hd pf i := by
      have hind : ∀ k (hk : k < d), gLim hd pf ⟨0, by omega⟩ ≤ gLim hd pf ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro _; exact le_rfl
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hst := gLim_step hd pf k hk
          linarith
      exact hind i.1 i.2
    have hpos_g : 0 < gLim hd pf i := lt_of_lt_of_le hg0 hgi
    unfold gLim at hpos_g
    have hden : 0 < (((96 * d + 16 : ℕ) : ℝ) * (pf.cF ⟨0, by omega⟩ : ℝ)) := by
      have : (0 : ℝ) < (pf.cF ⟨0, by omega⟩ : ℝ) := by exact_mod_cast pf.hcF0 (by omega)
      positivity
    exact (div_pos_iff_of_pos_right hden).mp hpos_g
  have hlim := pf.hG_lim i
  have hev := hlim.eventually (lt_mem_nhds hc)
  filter_upwards [hev, self_mem_nhdsWithin] with x hx hx1
  have hpow : 0 < (1 - x) ^ pf.rStar := pow_pos (sub_pos.mpr hx1) _
  exact (div_pos_iff_of_pos_right hpow).mp hx

lemma eventually_pos_rTerm {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) :
    ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < rTerm hd pf i γ := by
  have h0 := eventually_pos_evalPF hd pf ⟨0, by omega⟩
  have hG := eventually_pos_evalPG hd pf i
  have hpos : ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < γ :=
    (continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [h0, hG, hpos, self_mem_nhdsWithin] with γ h0γ hGγ hγpos hγ1
  rw [rTerm_eq]
  have h1 : 0 < 1 - γ ^ pathUnit d := by
    have hpow : γ ^ pathUnit d < 1 := pow_lt_one₀ hγpos.le hγ1 (by have := pathUnit_ge_four hd; omega)
    linarith
  positivity

/-- Self-contained finite-sum limit lemma over ℝ. -/
lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j t hj ih =>
    have hf : (fun x => ∑ i ∈ insert j t, f i x) = fun x => f j x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert hj
    rw [hf, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j t)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Ratio (1 - γ^a) / (1 - γ^b) -> a / b as γ -> 1^-. -/
lemma tendsto_one_sub_pow_div {a b : ℕ} (hb : 0 < b) :
    Tendsto (fun γ : ℝ => (1 - γ ^ a) / (1 - γ ^ b))
      (𝓝[<] (1 : ℝ)) (𝓝 ((a : ℝ) / (b : ℝ))) := by
  have hcont_sum : ∀ m : ℕ, Continuous (fun γ : ℝ => ∑ k ∈ Finset.range m, γ ^ k) := by
    intro m
    have hgen : ∀ S : Finset ℕ, Continuous (fun γ : ℝ => ∑ k ∈ S, γ ^ k) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert x s hx ih =>
        have hfn : (fun γ : ℝ => ∑ k ∈ insert x s, γ ^ k) = fun γ => γ ^ x + ∑ k ∈ s, γ ^ k := by
          funext γ; exact Finset.sum_insert hx
        rw [hfn]
        exact (continuous_pow x).add ih
    exact hgen (Finset.range m)
  have hnum : Tendsto (fun γ : ℝ => ∑ k ∈ Finset.range a, γ ^ k) (𝓝[<] (1 : ℝ)) (𝓝 (a : ℝ)) := by
    simpa using ((hcont_sum a).tendsto 1).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun γ : ℝ => ∑ k ∈ Finset.range b, γ ^ k) (𝓝[<] (1 : ℝ)) (𝓝 (b : ℝ)) := by
    simpa using ((hcont_sum b).tendsto 1).mono_left nhdsWithin_le_nhds
  have hdiv := hnum.div hden (by exact_mod_cast ne_of_gt hb)
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ1
  dsimp only [Pi.div_apply]
  have h1 : 1 - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ1)
  have ha : 1 - γ ^ a = (1 - γ) * ∑ k ∈ Finset.range a, γ ^ k := by
    have := geom_sum_mul γ a
    linarith
  have hb' : 1 - γ ^ b = (1 - γ) * ∑ k ∈ Finset.range b, γ ^ k := by
    have := geom_sum_mul γ b
    linarith
  rw [ha, hb', mul_div_mul_left _ _ h1]

lemma tendsto_pow_one_left (m : ℕ) : Tendsto (fun γ : ℝ => γ ^ m) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  simpa using ((continuous_pow m).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds

/-- Contraction order lemma over ℝ on MDPState d. -/
lemma bellman_order_real {d : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (v w : MDPState d → ℝ) (F : MDPState d → MDPState d)
    (h : ∀ s, v s - w s ≤ γ * (v (F s) - w (F s))) (s : MDPState d) : v s ≤ w s := by
  obtain ⟨j, _, hm⟩ := Finset.exists_max_image Finset.univ (fun a => v a - w a)
    ⟨s, Finset.mem_univ _⟩
  have ha := hm s (Finset.mem_univ s)
  have hs := hm (F j) (Finset.mem_univ _)
  by_contra hlt
  push Not at hlt
  have hpos : 0 < v j - w j := (sub_pos.mpr hlt).trans_le ha
  have he := (h j).trans (mul_le_mul_of_nonneg_left hs hγ0.le)
  exact (not_lt_of_ge he) (mul_lt_of_lt_one_left hpos hγ1)

lemma exists_unique_unshifted_val {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : MDPState d → Bool) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃! V : MDPState d → ℝ,
      ∀ s, V s = (mdpRewUnshifted hd pf s (π s) : ℝ) + γ * V (mdpNext hd s (π s)) := by
  let F := fun s => mdpNext hd s (π s)
  let L : (MDPState d → ℝ) →ₗ[ℝ] (MDPState d → ℝ) :=
    { toFun := fun v s => v s - γ * v (F s)
      map_add' := fun x y => by funext s; simp only [Pi.add_apply]; ring
      map_smul' := fun a x => by funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hinj : Function.Injective L := by
    intro v w heq
    have hle : ∀ u1 u2, L u1 = L u2 → ∀ s, u1 s ≤ u2 s := by
      intro u1 u2 eq s
      refine bellman_order_real hγ0 hγ1 u1 u2 F (fun t => ?_) s
      have h := congrFun eq t
      dsimp [L] at h
      linarith
    funext s
    exact le_antisymm (hle v w heq s) (hle w v heq.symm s)
  obtain ⟨V, hV⟩ := LinearMap.injective_iff_surjective.mp hinj (fun s => (mdpRewUnshifted hd pf s (π s) : ℝ))
  refine ⟨V, fun s => ?_, fun W hW => ?_⟩
  · have h := congrFun hV s; dsimp [L] at h; linarith
  · apply hinj
    funext s
    have h1 := congrFun hV s
    have h2 := hW s
    dsimp [L, F] at h1 ⊢
    linarith

/-- Canonical unshifted value function of a core policy π as a function of γ : ℝ. -/
noncomputable def mdpVal {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (γ : ℝ) : MDPState d → ℝ :=
  if h : 0 < γ ∧ γ < 1 then
    Classical.choose (exists_unique_unshifted_val hd pf (liftPol π) h.1 h.2)
  else 0

lemma mdpVal_bellman {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (s : MDPState d) :
    mdpVal hd pf π γ s =
      (mdpRewUnshifted hd pf s (liftPol π s) : ℝ) +
      γ * mdpVal hd pf π γ (mdpNext hd s (liftPol π s)) := by
  unfold mdpVal
  rw [dif_pos ⟨hγ0, hγ1⟩]
  exact (Classical.choose_spec (exists_unique_unshifted_val hd pf (liftPol π) hγ0 hγ1)).1 s

lemma mdpVal_unique {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {W : MDPState d → ℝ}
    (hW : ∀ s, W s = (mdpRewUnshifted hd pf s (liftPol π s) : ℝ) + γ * W (mdpNext hd s (liftPol π s))) :
    W = mdpVal hd pf π γ := by
  unfold mdpVal
  rw [dif_pos ⟨hγ0, hγ1⟩]
  exact (Classical.choose_spec (exists_unique_unshifted_val hd pf (liftPol π) hγ0 hγ1)).2 W hW

/-- Scaling denominator 4 * γ * PF_0(γ). -/
noncomputable def scaleDen {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (γ : ℝ) : ℝ :=
  4 * γ * evalPF pf ⟨0, by omega⟩ γ

lemma eventually_pos_scaleDen {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) :
    ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < scaleDen hd pf γ := by
  have h0 := eventually_pos_evalPF hd pf ⟨0, by omega⟩
  have hpos : ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < γ :=
    (continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [h0, hpos] with γ h0γ hγpos
  unfold scaleDen
  positivity

lemma eventually_in_Ioo : ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < γ ∧ γ < 1 := by
  have hpos : ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < γ :=
    (continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [hpos, self_mem_nhdsWithin] with γ h0 h1
  exact ⟨h0, h1⟩

/-- Scaled core value Ṽ^π(u), action value Q̃^π(u, a), and advantage Δ^π(u) = Q̃(u,1) - Q̃(u,0). -/
noncomputable def vScale {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (u : CoreState d) (γ : ℝ) : ℝ :=
  mdpVal hd pf π γ (Sum.inl u) / scaleDen hd pf γ

noncomputable def qScale {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (u : CoreState d) (a : Bool) (γ : ℝ) : ℝ :=
  (blockDiscRew hd pf u a γ +
    γ ^ blockLen u a * mdpVal hd pf π γ (Sum.inl (blockTarget (by omega) u (effAction u a)))) /
  scaleDen hd pf γ

noncomputable def deltaScale {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (u : CoreState d) (γ : ℝ) : ℝ :=
  qScale hd pf π u true γ - qScale hd pf π u false γ

lemma vScale_eq_qScale {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (u : CoreState d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    vScale hd pf π u γ = qScale hd pf π u (π u) γ := by
  unfold vScale qScale
  have hB := mdpVal_bellman hd pf π hγ0 hγ1 (Sum.inl u)
  have hM := bellman_core_action hd pf (mdpVal_bellman hd pf π hγ0 hγ1) u (π u)
  change mdpVal hd pf π γ (Sum.inl u) =
    (mdpRewUnshifted hd pf (Sum.inl u) (π u) : ℝ) + γ * mdpVal hd pf π γ (mdpNext hd (Sum.inl u) (π u)) at hB
  rw [hB, hM]

lemma qScale_eq {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (u : CoreState d) (a : Bool) (γ : ℝ) :
    qScale hd pf π u a γ =
      blockDiscRew hd pf u a γ / scaleDen hd pf γ +
      γ ^ blockLen u a * vScale hd pf π (blockTarget (by omega) u (effAction u a)) γ := by
  unfold qScale vScale
  rw [add_div, mul_div_assoc]

/-- Exact core Bellman step: when scaleDen > 0, Howard update on core state u is decided by deltaScale. -/
lemma howard_core_update {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hden : 0 < scaleDen hd pf γ) (u : CoreState d) :
    let B := fun a => (mdpRewUnshifted hd pf (Sum.inl u) a : ℝ) +
      γ * mdpVal hd pf π γ (mdpNext hd (Sum.inl u) a)
    (B (!(π u)) > mdpVal hd pf π γ (Sum.inl u)) ↔
      (if π u then deltaScale hd pf π u γ < 0 else 0 < deltaScale hd pf π u γ) := by
  dsimp only
  have hM0 := bellman_core_action hd pf (mdpVal_bellman hd pf π hγ0 hγ1) u false
  have hM1 := bellman_core_action hd pf (mdpVal_bellman hd pf π hγ0 hγ1) u true
  have hV := vScale_eq_qScale hd pf π u hγ0 hγ1
  cases hpi : π u with
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ite_false]
    have h1 : (mdpRewUnshifted hd pf (Sum.inl u) true : ℝ) +
        γ * mdpVal hd pf π γ (mdpNext hd (Sum.inl u) true) =
        qScale hd pf π u true γ * scaleDen hd pf γ := by
      unfold qScale; rw [hM1]; field_simp [ne_of_gt hden]
    have h0 : mdpVal hd pf π γ (Sum.inl u) = qScale hd pf π u false γ * scaleDen hd pf γ := by
      have : vScale hd pf π u γ = qScale hd pf π u false γ := by simpa [hpi] using hV
      unfold vScale at this; rw [← this]; field_simp [ne_of_gt hden]
    rw [h1, h0]
    unfold deltaScale
    constructor
    · intro hlt; nlinarith
    · intro hlt; nlinarith
  | true =>
    simp only [Bool.not_true, ite_true]
    have h0 : (mdpRewUnshifted hd pf (Sum.inl u) false : ℝ) +
        γ * mdpVal hd pf π γ (mdpNext hd (Sum.inl u) false) =
        qScale hd pf π u false γ * scaleDen hd pf γ := by
      unfold qScale; rw [hM0]; field_simp [ne_of_gt hden]
    have h1 : mdpVal hd pf π γ (Sum.inl u) = qScale hd pf π u true γ * scaleDen hd pf γ := by
      have : vScale hd pf π u γ = qScale hd pf π u true γ := by simpa [hpi] using hV
      unfold vScale at this; rw [← this]; field_simp [ne_of_gt hden]
    rw [h0, h1]
    unfold deltaScale
    constructor
    · intro hlt; nlinarith
    · intro hlt; nlinarith

/-- Block-reward scaled by scaleDen: clean helper identities. -/
lemma div_scaleDen_s4_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) {γ : ℝ}
    (hγ0 : 0 < γ) :
    (blockDiscRew hd pf (.s4 i) false γ + γ ^ pathUnit d * blockDiscRew hd pf (.s5 i) false γ) /
      scaleDen hd pf γ = rTerm hd pf i γ := by
  rw [blockDiscRew_s4_false, blockDiscRew_s5_false, rTerm_eq]
  unfold scaleDen
  field_simp [ne_of_gt hγ0]
  ring

lemma div_scaleDen_sb4_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) {γ : ℝ}
    (hγ0 : 0 < γ) :
    blockDiscRew hd pf (.sb4 i) false γ / scaleDen hd pf γ = rTerm hd pf i γ := by
  rw [blockDiscRew_sb4_false, rTerm_eq]
  unfold scaleDen
  field_simp [ne_of_gt hγ0]

lemma div_scaleDen_sd_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) {γ : ℝ} (hγ0 : 0 < γ) :
    blockDiscRew hd pf .sd false γ / scaleDen hd pf γ = 4 * fRat hd pf ⟨d - 1, by omega⟩ γ := by
  rw [blockDiscRew_sd_false]
  unfold scaleDen fRat
  field_simp [ne_of_gt hγ0]
  ring

lemma div_scaleDen_scm1 {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (a : Bool) {γ : ℝ} (hγ0 : 0 < γ) :
    blockDiscRew hd pf .scm1 a γ / scaleDen hd pf γ = 4 * fRat hd pf ⟨d - 1, by omega⟩ γ := by
  rw [blockDiscRew_scm1]
  unfold scaleDen fRat
  field_simp [ne_of_gt hγ0]
  ring

lemma div_scaleDen_sr0_false {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) {γ : ℝ}
    (hγ0 : 0 < γ) :
    blockDiscRew hd pf (.sr0 i) false γ / scaleDen hd pf γ = fRat hd pf i γ := by
  rw [blockDiscRew_sr0_false]
  unfold scaleDen fRat
  field_simp [ne_of_gt hγ0]

lemma div_scaleDen_sb4_true {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) {γ : ℝ}
    (hγ0 : 0 < γ) :
    blockDiscRew hd pf (.sb4 i) true γ / scaleDen hd pf γ = -8 * fRat hd pf ⟨d - 1, by omega⟩ γ := by
  rw [blockDiscRew_sb4_true]
  unfold scaleDen fRat
  field_simp [ne_of_gt hγ0]
  ring

lemma div_scaleDen_sr1_true {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) {γ : ℝ}
    (hγ0 : 0 < γ) :
    blockDiscRew hd pf (.sr1 i) true γ / scaleDen hd pf γ =
      -8 * fRat hd pf ⟨d - 1, by omega⟩ γ - fRat hd pf i γ := by
  rw [blockDiscRew_sr1_true]
  unfold scaleDen fRat
  field_simp [ne_of_gt hγ0]
  ring

lemma div_scaleDen_sr2_true {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) {γ : ℝ}
    (hγ0 : 0 < γ) :
    blockDiscRew hd pf (.sr2 i) true γ / scaleDen hd pf γ =
      -8 * fRat hd pf ⟨d - 1, by omega⟩ γ - fRat hd pf i γ := by
  rw [blockDiscRew_sr2_true]
  unfold scaleDen fRat
  field_simp [ne_of_gt hγ0]
  ring

lemma div_scaleDen_sr0_true {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (i : Fin d) {γ : ℝ}
    (hγ0 : 0 < γ) (hF0 : evalPF pf ⟨0, by omega⟩ γ ≠ 0) :
    blockDiscRew hd pf (.sr0 i) true γ / scaleDen hd pf γ =
      -8 * fRat hd pf ⟨d - 1, by omega⟩ γ - fRat hd pf i γ + (1 - γ ^ pathUnit d) := by
  rw [blockDiscRew_sr0_true]
  unfold scaleDen fRat
  field_simp [ne_of_gt hγ0, hF0]
  ring

/-- Helper: cycle value equation for an encoded cycle on s or sb (eq. 2.13 and A.5-A.6). -/
noncomputable def encCycleSum {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (b : Fin d → Bool) (γ : ℝ) : ℝ :=
  (∑ i : Fin d, if b i then γ ^ ((6 * i.1 + 4) * pathUnit d) * rTerm hd pf i γ else 0) /
    (1 - γ ^ ((6 * d + 1) * pathUnit d))

noncomputable def encCycleLim {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (b : Fin d → Bool) : ℝ :=
  4 * ∑ i : Fin d, if b i then gLim hd pf i else 0

lemma tendsto_encCycleSum {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d) (b : Fin d → Bool) :
    Tendsto (encCycleSum hd pf b) (𝓝[<] (1 : ℝ)) (𝓝 (encCycleLim hd pf b)) := by
  have hterm : ∀ i : Fin d,
      Tendsto (fun γ : ℝ =>
        (if b i then γ ^ ((6 * i.1 + 4) * pathUnit d) * rTerm hd pf i γ else 0) /
          (1 - γ ^ ((6 * d + 1) * pathUnit d)))
        (𝓝[<] (1 : ℝ)) (𝓝 (if b i then 4 * gLim hd pf i else 0)) := by
    intro i
    cases hbi : b i with
    | false => simpa using tendsto_const_nhds
    | true =>
      simp only [ite_true]
      have hratio := tendsto_one_sub_pow_div (a := pathUnit d) (b := (6 * d + 1) * pathUnit d)
        (by have := pathUnit_ge_four hd; positivity)
      have hpow := tendsto_pow_one_left ((6 * i.1 + 4) * pathUnit d)
      have hg := tendsto_gRat hd pf i
      have hprod := (hpow.mul (hg.const_mul (24 * d + 4 : ℝ))).mul hratio
      have hlim : 1 * ((24 * d + 4 : ℝ) * gLim hd pf i) *
          ((pathUnit d : ℝ) / (((6 * d + 1) * pathUnit d : ℕ) : ℝ)) = 4 * gLim hd pf i := by
        have hL : (pathUnit d : ℝ) ≠ 0 := by
          have := pathUnit_ge_four hd; exact_mod_cast (by omega : pathUnit d ≠ 0)
        have h6d : (6 * (d : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hL, h6d]
        ring
      rw [hlim] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with γ _
      unfold rTerm
      ring
  have hsum : Tendsto (fun γ : ℝ => ∑ i : Fin d,
      (if b i then γ ^ ((6 * i.1 + 4) * pathUnit d) * rTerm hd pf i γ else 0) /
        (1 - γ ^ ((6 * d + 1) * pathUnit d)))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑ i : Fin d, if b i then 4 * gLim hd pf i else 0)) :=
    tendsto_finset_sum_real Finset.univ _ _ (fun i _ => hterm i)
  have hlim_eq : (∑ i : Fin d, if b i then 4 * gLim hd pf i else 0) = encCycleLim hd pf b := by
    unfold encCycleLim
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by split_ifs <;> ring)
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards with γ
  unfold encCycleSum
  rw [Finset.sum_div]

/-- Value recurrence along a single 6L step on s_i (when s_i=false or s1..s3=true, s4=s5=false). -/
lemma vScale_s_step {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (i : Fin d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hpath : π (.s i) = false ∨
      (π (.s i) = true ∧ π (.s1 i) = true ∧ π (.s2 i) = true ∧ π (.s3 i) = true ∧
        π (.s4 i) = false ∧ π (.s5 i) = false)) :
    vScale hd pf π (.s i) γ =
      (if π (.s i) then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
      γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ := by
  rcases hpath with h0 | ⟨hs, hs1, hs2, hs3, hs4, hs5⟩
  · rw [vScale_eq_qScale hd pf π (.s i) hγ0 hγ1, h0, qScale_eq]
    simp only [Bool.false_eq_true, ite_false, zero_add]
    have hz : blockDiscRew hd pf (.s i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    rw [hz, zero_div, zero_add]
    rfl
  · simp only [hs, ite_true]
    have e0 := vScale_eq_qScale hd pf π (.s i) hγ0 hγ1
    have e1 := vScale_eq_qScale hd pf π (.s1 i) hγ0 hγ1
    have e2 := vScale_eq_qScale hd pf π (.s2 i) hγ0 hγ1
    have e3 := vScale_eq_qScale hd pf π (.s3 i) hγ0 hγ1
    have e4 := vScale_eq_qScale hd pf π (.s4 i) hγ0 hγ1
    have e5 := vScale_eq_qScale hd pf π (.s5 i) hγ0 hγ1
    rw [hs, qScale_eq] at e0
    rw [hs1, qScale_eq] at e1
    rw [hs2, qScale_eq] at e2
    rw [hs3, qScale_eq] at e3
    rw [hs4, qScale_eq] at e4
    rw [hs5, qScale_eq] at e5
    have hz0 : blockDiscRew hd pf (.s i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hz1 : blockDiscRew hd pf (.s1 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hz2 : blockDiscRew hd pf (.s2 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hz3 : blockDiscRew hd pf (.s3 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    simp only [hz0, hz1, hz2, hz3, zero_div, zero_add, blockLen, blockLenMult, effAction,
      hasTwoActions, blockTarget, ite_true, one_mul] at e0 e1 e2 e3 e4 e5
    rw [e0, e1, e2, e3, e4, e5]
    have hR := div_scaleDen_s4_false hd pf i hγ0
    rw [add_div, mul_div_assoc] at hR
    have hpow4 : γ ^ (4 * pathUnit d) = γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have hpow6 : γ ^ (6 * pathUnit d) =
        γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d)))) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    rw [← hR, hpow4, hpow6]
    ring

/-- Value recurrence along a single 6L step on sb_i (when sb_i=false or sb1..sb3=true, sb4=false). -/
lemma vScale_sb_step {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (i : Fin d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hpath : π (.sb i) = false ∨
      (π (.sb i) = true ∧ π (.sb1 i) = true ∧ π (.sb2 i) = true ∧ π (.sb3 i) = true ∧
        π (.sb4 i) = false)) :
    vScale hd pf π (.sb i) γ =
      (if π (.sb i) then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
      γ ^ (6 * pathUnit d) * vScale hd pf π (nextSb i) γ := by
  rcases hpath with h0 | ⟨hs, hs1, hs2, hs3, hs4⟩
  · rw [vScale_eq_qScale hd pf π (.sb i) hγ0 hγ1, h0, qScale_eq]
    simp only [Bool.false_eq_true, ite_false, zero_add]
    have hz : blockDiscRew hd pf (.sb i) false γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    rw [hz, zero_div, zero_add]
    rfl
  · simp only [hs, ite_true]
    have e0 := vScale_eq_qScale hd pf π (.sb i) hγ0 hγ1
    have e1 := vScale_eq_qScale hd pf π (.sb1 i) hγ0 hγ1
    have e2 := vScale_eq_qScale hd pf π (.sb2 i) hγ0 hγ1
    have e3 := vScale_eq_qScale hd pf π (.sb3 i) hγ0 hγ1
    have e4 := vScale_eq_qScale hd pf π (.sb4 i) hγ0 hγ1
    rw [hs, qScale_eq] at e0
    rw [hs1, qScale_eq] at e1
    rw [hs2, qScale_eq] at e2
    rw [hs3, qScale_eq] at e3
    rw [hs4, qScale_eq] at e4
    have hz0 : blockDiscRew hd pf (.sb i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hz1 : blockDiscRew hd pf (.sb1 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hz2 : blockDiscRew hd pf (.sb2 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    have hz3 : blockDiscRew hd pf (.sb3 i) true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    simp only [hz0, hz1, hz2, hz3, zero_div, zero_add, blockLen, blockLenMult, effAction,
      hasTwoActions, blockTarget, ite_true, one_mul] at e0 e1 e2 e3 e4
    rw [e0, e1, e2, e3, e4, div_scaleDen_sb4_false hd pf i hγ0]
    have hpow4 : γ ^ (4 * pathUnit d) = γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ pathUnit d)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have hpow6 : γ ^ (6 * pathUnit d) =
        γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * (γ ^ pathUnit d * γ ^ (2 * pathUnit d)))) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    rw [hpow4, hpow6]
    ring

/-- Unrolling a full chain from index k to d along s (or sb). -/
lemma vScale_s_chain {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (b : Fin d → Bool) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hstep : ∀ i : Fin d, vScale hd pf π (.s i) γ =
      (if b i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
      γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ) :
    ∀ k : ℕ, (hk : k ≤ d) →
      (if h : k < d then vScale hd pf π (.s ⟨k, h⟩) γ else vScale hd pf π .sd γ) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.1),
        if b i then γ ^ ((6 * (i.1 - k) + 4) * pathUnit d) * rTerm hd pf i γ else 0) +
      γ ^ (6 * (d - k) * pathUnit d) * vScale hd pf π .sd γ := by
  intro k hk
  induction hdiff : d - k generalizing k with
  | zero =>
    have hkd : k = d := by omega
    rw [hkd]
    have hemp : Finset.univ.filter (fun i : Fin d => d ≤ i.1) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    simp [hemp]
  | succ m ih =>
    have hklt : k < d := by omega
    simp only [hklt, dite_true]
    have h1 := hstep ⟨k, hklt⟩
    have hnext : vScale hd pf π (nextS ⟨k, hklt⟩) γ =
        if h : k + 1 < d then vScale hd pf π (.s ⟨k + 1, h⟩) γ else vScale hd pf π .sd γ := by
      unfold nextS; split_ifs <;> rfl
    rw [h1, hnext, ih (k + 1) (by omega) (by omega)]
    have hsplit : Finset.univ.filter (fun i : Fin d => k ≤ i.1) =
        insert ⟨k, hklt⟩ (Finset.univ.filter (fun i : Fin d => k + 1 ≤ i.1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hklt⟩ : Fin d) ∉ Finset.univ.filter (fun i : Fin d => k + 1 ≤ i.1) := by
      simp
    rw [hsplit, Finset.sum_insert hnot, mul_add, ← mul_assoc, ← pow_add]
    have hexp_end : 6 * pathUnit d + 6 * m * pathUnit d = 6 * (m + 1) * pathUnit d := by ring
    rw [hexp_end]
    simp only [Nat.sub_self, mul_zero, zero_add]
    rw [add_assoc]
    congr 1
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hige : k + 1 ≤ i.1 := (Finset.mem_filter.mp hi).2
    split_ifs with hbi
    · rw [← mul_assoc, ← pow_add]
      congr 2
      have : i.1 - k = i.1 - (k + 1) + 1 := by omega
      rw [this]; ring
    · ring

lemma vScale_sb_chain {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (b : Fin d → Bool) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hstep : ∀ i : Fin d, vScale hd pf π (.sb i) γ =
      (if b i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
      γ ^ (6 * pathUnit d) * vScale hd pf π (nextSb i) γ) :
    ∀ k : ℕ, (hk : k ≤ d) →
      (if h : k < d then vScale hd pf π (.sb ⟨k, h⟩) γ else vScale hd pf π .sbd γ) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.1),
        if b i then γ ^ ((6 * (i.1 - k) + 4) * pathUnit d) * rTerm hd pf i γ else 0) +
      γ ^ (6 * (d - k) * pathUnit d) * vScale hd pf π .sbd γ := by
  intro k hk
  induction hdiff : d - k generalizing k with
  | zero =>
    have hkd : k = d := by omega
    rw [hkd]
    have hemp : Finset.univ.filter (fun i : Fin d => d ≤ i.1) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    simp [hemp]
  | succ m ih =>
    have hklt : k < d := by omega
    simp only [hklt, dite_true]
    have h1 := hstep ⟨k, hklt⟩
    have hnext : vScale hd pf π (nextSb ⟨k, hklt⟩) γ =
        if h : k + 1 < d then vScale hd pf π (.sb ⟨k + 1, h⟩) γ else vScale hd pf π .sbd γ := by
      unfold nextSb; split_ifs <;> rfl
    rw [h1, hnext, ih (k + 1) (by omega) (by omega)]
    have hsplit : Finset.univ.filter (fun i : Fin d => k ≤ i.1) =
        insert ⟨k, hklt⟩ (Finset.univ.filter (fun i : Fin d => k + 1 ≤ i.1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hklt⟩ : Fin d) ∉ Finset.univ.filter (fun i : Fin d => k + 1 ≤ i.1) := by
      simp
    rw [hsplit, Finset.sum_insert hnot, mul_add, ← mul_assoc, ← pow_add]
    have hexp_end : 6 * pathUnit d + 6 * m * pathUnit d = 6 * (m + 1) * pathUnit d := by ring
    rw [hexp_end]
    simp only [Nat.sub_self, mul_zero, zero_add]
    rw [add_assoc]
    congr 1
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hige : k + 1 ≤ i.1 := (Finset.mem_filter.mp hi).2
    split_ifs with hbi
    · rw [← mul_assoc, ← pow_add]
      congr 2
      have : i.1 - k = i.1 - (k + 1) + 1 := by omega
      rw [this]; ring
    · ring

/-- Closed-form value at s_0 (eq. 2.13) when the s-cycle encodes b and sd chooses true. -/
lemma vScale_s0_cycle {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (b : Fin d → Bool) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hsd : π .sd = true)
    (hstep : ∀ i : Fin d, vScale hd pf π (.s i) γ =
      (if b i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
      γ ^ (6 * pathUnit d) * vScale hd pf π (nextS i) γ) :
    vScale hd pf π (.s ⟨0, by omega⟩) γ = encCycleSum hd pf b γ := by
  have hchain := vScale_s_chain hd pf π b hγ0 hγ1 hstep 0 (by omega)
  have hsd_eq : vScale hd pf π .sd γ = γ ^ pathUnit d * vScale hd pf π (.s ⟨0, by omega⟩) γ := by
    rw [vScale_eq_qScale hd pf π .sd hγ0 hγ1, hsd, qScale_eq]
    have hz : blockDiscRew hd pf .sd true γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => rfl)
    simp [hz, blockLen, blockLenMult, effAction, hasTwoActions, blockTarget]
  have hdpos : 0 < d := by omega
  simp only [hdpos, dite_true, Nat.zero_le, Finset.filter_true, Nat.sub_zero] at hchain
  rw [hsd_eq, ← mul_assoc, ← pow_add] at hchain
  have hexp : 6 * d * pathUnit d + pathUnit d = (6 * d + 1) * pathUnit d := by ring
  rw [hexp] at hchain
  have hden : 1 - γ ^ ((6 * d + 1) * pathUnit d) ≠ 0 := by
    have hlt : γ ^ ((6 * d + 1) * pathUnit d) < 1 :=
      pow_lt_one₀ hγ0.le hγ1 (by have := pathUnit_ge_four hd; positivity)
    linarith
  unfold encCycleSum
  rw [eq_div_iff hden]
  linarith

/-- Closed-form value at sb_0 (eq. 2.13) when the sb-cycle encodes b. -/
lemma vScale_sb0_cycle {d : ℕ} (hd : 3 ≤ d) (pf : PolyFamily d)
    (π : CoreState d → Bool) (b : Fin d → Bool) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hstep : ∀ i : Fin d, vScale hd pf π (.sb i) γ =
      (if b i then γ ^ (4 * pathUnit d) * rTerm hd pf i γ else 0) +
      γ ^ (6 * pathUnit d) * vScale hd pf π (nextSb i) γ) :
    vScale hd pf π (.sb ⟨0, by omega⟩) γ = encCycleSum hd pf b γ := by
  have hchain := vScale_sb_chain hd pf π b hγ0 hγ1 hstep 0 (by omega)
  have hsbd_eq : vScale hd pf π .sbd γ = γ ^ pathUnit d * vScale hd pf π (.sb ⟨0, by omega⟩) γ := by
    rw [vScale_eq_qScale hd pf π .sbd hγ0 hγ1, qScale_eq]
    have hz : blockDiscRew hd pf .sbd (π .sbd) γ = 0 := blockDiscRew_zero_other hd pf _ _ _ (fun _ => by
      cases π .sbd <;> rfl)
    simp [hz, blockLen, blockLenMult, effAction, hasTwoActions, blockTarget]
  have hdpos : 0 < d := by omega
  simp only [hdpos, dite_true, Nat.zero_le, Finset.filter_true, Nat.sub_zero] at hchain
  rw [hsbd_eq, ← mul_assoc, ← pow_add] at hchain
  have hexp : 6 * d * pathUnit d + pathUnit d = (6 * d + 1) * pathUnit d := by ring
  rw [hexp] at hchain
  have hden : 1 - γ ^ ((6 * d + 1) * pathUnit d) ≠ 0 := by
    have hlt : γ ^ ((6 * d + 1) * pathUnit d) < 1 :=
      pow_lt_one₀ hγ0.le hγ1 (by have := pathUnit_ge_four hd; positivity)
    linarith
  unfold encCycleSum
  rw [eq_div_iff hden]
  linarith

end RefuteHowardQuarter
