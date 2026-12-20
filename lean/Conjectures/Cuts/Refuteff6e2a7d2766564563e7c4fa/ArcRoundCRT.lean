import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcRound
import Mathlib.Data.Nat.ModEq

/-!
In a period of length d*h the condition h ∣ r + M*n keeps exactly
one point in each residue class modulo d. Centering the retained
weight against the full weight divided by h leaves total norm at
most 2*B*d on the complete period, uniformly in h and r.
-/

namespace GN06.Arc
open Finset
noncomputable section

variable {d h M : ℕ} {A : ℕ → ℂ} {B : ℝ}

section
variable {E : Type*} [AddCommMonoid E] {F : ℕ → E}

theorem round_blocks (F : ℕ → E) (d h : ℕ) :
    (∑ n ∈ range (d*h), F n) =
      ∑ j ∈ range d, ∑ i ∈ range h, F (j+d*i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ _ h]
    rw [sum_add_distrib]
    exact congrArg (_ + ·) (sum_congr rfl (fun j _ => by rw [Nat.add_comm (d*h) j]))

theorem periodic_block (ha : Function.Periodic F d) (h : ℕ) :
    (∑ n ∈ range (d*h), F n) = h • ∑ j ∈ range d, F j := by
  have he (j i : ℕ) : F (j+d*i) = F j := by
    rw [Nat.mul_comm d i]
    exact ha.nat_mul i j
  rw [round_blocks]
  simp_rw [he,sum_const,card_range]
  rw [← smul_sum]

theorem affine_unique (hh : 0 < h) (hhd : h.Coprime d) (hhM : h.Coprime M) (r j : ℕ) :
    ∃ i ∈ range h, ∀ k ∈ range h, h ∣ r+M*(j+d*k) ↔ k=i := by
  let f := fun i : ℕ => (r+M*(j+d*i)) % h
  have hf : Set.InjOn f (↑(range h) : Set ℕ) := by
    intro i hi k hk he
    have ht : r+M*(j+d*i) ≡ r+M*(j+d*k) [MOD h] := he
    have hm := Nat.ModEq.cancel_left_of_coprime hhM (ht.add_left_cancel' r)
    have hd := Nat.ModEq.cancel_left_of_coprime hhd (hm.add_left_cancel' j)
    exact hd.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hk)
  have him : (range h).image f = range h := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn hf).ge
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ hh)
  have h0 : 0 ∈ (range h).image f := him.symm ▸ (mem_range.mpr hh)
  obtain ⟨i,hi,he⟩ := mem_image.mp h0
  refine ⟨i,hi,?_⟩
  intro k hk
  rw [Nat.dvd_iff_mod_eq_zero]
  exact ⟨fun hx => hf hk hi (hx.trans he.symm),fun hx => hx.symm ▸ he⟩

theorem periodic_thin_block (hh : 0 < h) (hhd : h.Coprime d) (hhM : h.Coprime M)
    (ha : Function.Periodic F d) (r : ℕ) :
    (∑ n ∈ range (d*h), if h ∣ r+M*n then F n else 0) =
      ∑ j ∈ range d, F j := by
  rw [round_blocks]
  apply sum_congr rfl
  intro j _
  obtain ⟨i,hi,he⟩ := affine_unique hh hhd hhM r j
  rw [sum_eq_single_of_mem i hi]
  · rw [ite_eq_left ((he i hi).mpr rfl),Nat.mul_comm d i]
    exact ha.nat_mul i j
  · intro k hk hn
    exact ite_eq_right (fun hd => hn ((he k hk).mp hd))
end

def thinDiff (h M r : ℕ) (A : ℕ → ℂ) (n : ℕ) :=
  (if h ∣ r+M*n then A n else 0) - A n / (h:ℂ)

theorem thinDiff_periodic (ha : Function.Periodic A d) (h M r : ℕ) :
    Function.Periodic (thinDiff h M r A) (d*h) := by
  have hq : Function.Periodic A (d*h) := by
    rw [Nat.mul_comm]
    exact ha.nat_mul h
  have he : h ∣ M*(d*h) := dvd_mul_of_dvd_right (Nat.dvd_mul_left ..) _
  intro n
  rw [thinDiff,thinDiff,hq n,Nat.mul_add,← Nat.add_assoc]
  simp only [← Nat.dvd_add_iff_left he]

theorem thinDiff_sum (hh : 0 < h) (hhd : h.Coprime d) (hhM : h.Coprime M)
    (ha : Function.Periodic A d) (r : ℕ) :
    (∑ n ∈ range (d*h), thinDiff h M r A n) = 0 := by
  unfold thinDiff
  simp only [div_eq_mul_inv]
  rw [sum_sub_distrib,periodic_thin_block hh hhd hhM ha r,← sum_mul,periodic_block ha,
    nsmul_eq_mul,mul_comm (h:ℂ),mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hh.ne'),
    mul_one,sub_self]

theorem thinDiff_norm (hh : 0 < h) (hhd : h.Coprime d) (hhM : h.Coprime M)
    (ha : Function.Periodic A d) (r : ℕ) :
    (∑ n ∈ range (d*h), ‖thinDiff h M r A n‖) ≤ 2*∑ j ∈ range d, ‖A j‖ := by
  have hnorm : Function.Periodic (fun n => ‖A n‖) d :=
    fun n => congrArg norm (ha n)
  have hu (n : ℕ) (_ : n ∈ range (d*h)) :
      ‖thinDiff h M r A n‖ ≤
        (if h ∣ r+M*n then ‖A n‖ else 0) + ‖A n‖*(h:ℝ)⁻¹ := by
    unfold thinDiff
    apply (norm_sub_le ..).trans_eq
    rw [norm_div,Complex.norm_natCast,div_eq_mul_inv]
    split <;> simp
  apply (sum_le_sum hu).trans_eq
  rw [sum_add_distrib,periodic_thin_block hh hhd hhM hnorm r,← sum_mul,periodic_block hnorm,
    nsmul_eq_mul,mul_comm (h:ℝ),mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hh.ne'),
    mul_one,two_mul]

theorem thinDiff_phase (h M r J : ℕ) (A : ℕ → ℂ) (β : ℝ) :
    (∑ n ∈ range J, thinDiff h M r A n * phase (n*β)) =
      (∑ n ∈ range J, if h ∣ r+M*n then A n * phase (n*β) else 0) -
      (∑ n ∈ range J, A n * phase (n*β)) / (h:ℂ) := by
  rw [div_eq_mul_inv,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [thinDiff,sub_mul,div_eq_mul_inv,mul_right_comm (A n) (h:ℂ)⁻¹]
  split <;> simp

theorem round_thin_sharp (hd : 0 < d) (hh : 0 < h) (hhd : h.Coprime d) (hhM : h.Coprime M)
    (ha : Function.Periodic A d) (hb : ∀ n, ‖A n‖ ≤ B) (hB : 0 ≤ B) (r J : ℕ) (β : ℝ) :
    ‖(∑ n ∈ range J, if h ∣ r+M*n then A n * phase (n*β) else 0) -
      (∑ n ∈ range J, A n * phase (n*β)) / (h:ℂ)‖ ≤
      16*B*d*(1+(J:ℝ)*|β|) := by
  have hw : (∑ n ∈ range (d*h), ‖thinDiff h M r A n‖) ≤ 2*B*d := by
    apply (thinDiff_norm hh hhd hhM ha r).trans
    have he : (∑ j ∈ range d, ‖A j‖) ≤ d*B :=
      (sum_le_sum (s := range d) (fun j _ => hb j)).trans_eq
        (by rw [sum_const,card_range,nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  rw [← thinDiff_phase]
  apply (round_zero (Nat.mul_pos hd hh) (thinDiff_periodic ha h M r)
    (thinDiff_sum hh hhd hhM ha r) hw J β).trans
  linarith [mul_nonneg hB (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

theorem round_thin (hd : 0 < d) (hh : 0 < h) (hhd : h.Coprime d) (hhM : h.Coprime M)
    (ha : Function.Periodic A d) (hb : ∀ n, ‖A n‖ ≤ B) (hB : 0 ≤ B) (r J : ℕ) (β : ℝ) :
    ‖(∑ n ∈ range J, if h ∣ r+M*n then A n * phase (n*β) else 0) -
      (∑ n ∈ range J, A n * phase (n*β)) / (h:ℂ)‖ ≤
      128*B*d*h*(1+(J:ℝ)*|β|) := by
  apply (round_thin_sharp hd hh hhd hhM ha hb hB r J β).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh' : (1:ℝ) ≤ h := Nat.one_le_cast.mpr hh
  have hx := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 128*B*d) hh'
  exact le_trans (by linarith [mul_nonneg hB (Nat.cast_nonneg d : (0:ℝ) ≤ d)]) hx

end
end GN06.Arc
