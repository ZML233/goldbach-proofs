import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxFreq

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private lemma sum_blocks {G : Type*} [AddCommMonoid G] (f : ℕ → G) (k d : ℕ) :
    ∑ i ∈ range (k * d), f i =
      ∑ j ∈ range k, ∑ i ∈ range d, f (i + j * d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    simp only [Nat.add_comm (k * d)]

private lemma sum_progression (a p d : ℕ) (hp : p.Prime) (hd : 0 < d) (hpd : d < p) :
    ∑ j ∈ range p, atom p (a + j * d) = 0 := by
  have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hpd)
  let r (j : ℕ) := (a + j * d) % p
  have inj : Set.InjOn r (range p) := by
    intro i hi j hj h
    have hmod : a + i * d ≡ a + j * d [MOD p] := h
    have heq := (hmod.add_left_cancel' a).cancel_right_of_coprime hcop
    exact heq.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  have cover : (range p).image r = range p := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (Nat.mod_lt _ hp.pos)
    · rw [card_image_of_injOn inj]
  have hits : (∑ j ∈ range p, if p ∣ a + j * d then (1 : ℝ) else 0) = 1 := by
    calc
      _ = ∑ j ∈ range p, if r j = 0 then (1 : ℝ) else 0 := by
        simp only [r, Nat.dvd_iff_mod_eq_zero]
      _ = ∑ i ∈ (range p).image r, if i = 0 then (1 : ℝ) else 0 := by
        rw [sum_image inj]
      _ = 1 := by
        rw [cover]
        simp [hp.pos]
  simp only [atom, sum_sub_distrib, hits, sum_const, card_range, nsmul_eq_mul]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  exact sub_self _

private lemma ph_shift (a j d : ℕ) (c : ℤ) (hd : 0 < d) :
    ph ((↑(a + j * d) : ℝ) * (c / (d : ℝ))) = ph (a * (c / (d : ℝ))) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold ph
  symm
  rw [← mul_one (Complex.exp _), ← Complex.exp_int_mul_two_pi_mul_I ((j : ℤ) * c),
    ← Complex.exp_add]
  congr 1
  push_cast
  field_simp

private def term (p d : ℕ) (c : ℤ) (a : ℕ) : ℂ :=
  (atom p a : ℂ) * ph (a * (c / (d : ℝ)))

private lemma sum_block_zero (a p d : ℕ) (c : ℤ) (hp : p.Prime) (hd : 0 < d)
    (hpd : d < p) :
    ∑ i ∈ range (p * d), term p d c (a + i) = 0 := by
  rw [sum_blocks, sum_comm]
  apply sum_eq_zero
  intro i _
  simp only [term, ← Nat.add_assoc, ph_shift _ _ _ _ hd]
  rw [← sum_mul, ← Complex.ofReal_sum, sum_progression _ _ _ hp hd hpd,
    Complex.ofReal_zero, zero_mul]

private lemma norm_term_le (a p d : ℕ) (c : ℤ) :
    ‖term p d c a‖ ≤ atom p a + 2 / (p : ℝ) := by
  rw [term, norm_mul, ph, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  unfold atom
  have h : 0 ≤ (1 : ℝ) / p := by positivity
  have h' : 0 ≤ (if p ∣ a then (1 : ℝ) else 0) := by split <;> norm_num
  rw [show (2 : ℝ) / p = 1 / (p : ℝ) + 1 / p by ring]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma norm_tail (a n p d : ℕ) (c : ℤ) (hp : p.Prime) (hd : 0 < d)
    (hpd : d < p) (hn : n ≤ p * d) :
    ‖∑ i ∈ range n, term p d c (a + i)‖ ≤ 2 * (d : ℝ) := by
  have hz : ∑ i ∈ range (p * d), atom p (a + i) = 0 := by
    rw [sum_blocks, sum_comm]
    apply sum_eq_zero
    intro i _
    simp only [← Nat.add_assoc, sum_progression _ _ _ hp hd hpd]
  calc
    _ ≤ ∑ i ∈ range n, ‖term p d c (a + i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (p * d), ‖term p d c (a + i)‖ :=
      sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ i ∈ range (p * d), (atom p (a + i) + 2 / (p : ℝ)) :=
      sum_le_sum fun _ _ => norm_term_le _ _ _ _
    _ = 2 * (d : ℝ) := by
      rw [sum_add_distrib, hz, zero_add, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp

theorem periodic (A M p d : ℕ) (c : ℤ) (hp : p.Prime) (hd : 0 < d) (hpd : d < p) :
    ‖series (Ioc A M) (atom p) (c/(d:ℝ))‖ ≤ 2*(d:ℝ) := by
  have interval : Ioc A M = Ico (A + 1) (M + 1) := by
    ext i
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [series, interval, sum_Ico_eq_sum_range, Nat.add_sub_add_right]
  change ‖∑ i ∈ range (M - A), term p d c (A + 1 + i)‖ ≤ 2 * (d : ℝ)
  let r := (M - A) % (p * d)
  let k := (M - A) / (p * d)
  have hlen : M - A = r + k * (p * d) := by
    rw [Nat.mul_comm k]
    exact (Nat.mod_add_div _ _).symm
  have hz : ∑ i ∈ range (k * (p * d)), term p d c (A + 1 + (r + i)) = 0 := by
    rw [sum_blocks]
    apply sum_eq_zero
    intro j _
    simp only [Nat.add_comm _ (j * (p * d)), ← Nat.add_assoc]
    exact sum_block_zero _ _ _ _ hp hd hpd
  rw [hlen, sum_range_add, hz, add_zero]
  exact norm_tail _ _ _ _ _ hp hd hpd (Nat.mod_lt _ (Nat.mul_pos hp.pos hd)).le

end Mx
