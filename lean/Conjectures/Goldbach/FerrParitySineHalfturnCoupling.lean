import Mathlib
open Finset
namespace FSine
noncomputable section
def a (N k x : ℕ) := 2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ)
lemma vanish (N m : ℕ) (hm : 0 < m) (hlt : m < N) :
    (∑ k ∈ range N, Real.cos (a N k m)) = 0 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hl : (m:ℝ) < N := by exact_mod_cast hlt
  have hn : (0:ℝ) < N := hp.trans hl
  let t := 2 * Real.pi * (m:ℝ) / N
  have ht : t / 2 < Real.pi := by
    unfold t
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2),div_lt_iff₀ hn]
    nlinarith [mul_lt_mul_of_pos_left hl Real.pi_pos]
  have hz : Real.sin (t/2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by unfold t; positivity) ht).ne'
  have h := Real.sin_mul_sum_cos N t 0
  rw [show (N:ℝ)*t/2 = m*Real.pi by unfold t; field_simp,
    Real.sin_nat_mul_pi,zero_mul] at h
  refine Eq.trans (b := ∑ k ∈ range N, Real.cos (t*k+0)) ?_ ((mul_eq_zero.mp h).resolve_left hz)
  apply sum_congr rfl
  intro k _
  unfold a t
  ring_nf
lemma diff (N x y : ℕ) (hx : x < N) (hy : y < N) (h : x ≠ y) :
    (∑ k ∈ range N, Real.cos (a N k x - a N k y)) = 0 := by
  rcases lt_or_gt_of_ne h with l|l
  · refine Eq.trans ?_ (vanish N (y-x) (by omega) (by omega))
    apply sum_congr rfl
    intro k _
    rw [← Real.cos_neg]
    unfold a
    rw [Nat.cast_sub l.le]
    ring_nf
  · refine Eq.trans ?_ (vanish N (x-y) (by omega) (by omega))
    apply sum_congr rfl
    intro k _
    unfold a
    rw [Nat.cast_sub l.le]
    ring_nf
lemma ortho (N x y : ℕ) (hx : x ∈ Ico 1 (N/2)) (hy : y ∈ Ico 1 (N/2)) :
    (∑ k ∈ range N, 2 * Real.sin (a N k x) * Real.sin (a N k y)) =
    if y = x then (N:ℝ) else 0 := by
  obtain ⟨hx,hx'⟩ := mem_Ico.mp hx
  obtain ⟨hy,hy'⟩ := mem_Ico.mp hy
  have h (k : ℕ) : 2 * Real.sin (a N k x) * Real.sin (a N k y) =
      Real.cos (a N k x - a N k y) - Real.cos (a N k (x+y)) := by
    rw [show a N k (x+y) = a N k x + a N k y by unfold a;push_cast;ring,
      Real.cos_add, Real.cos_sub]
    ring
  simp_rw [h]
  rw [sum_sub_distrib,vanish N (x+y) (by omega) (by omega),sub_zero]
  split
  · subst y; simp
  · exact diff N x y (by omega) (by omega) (by omega)
end
end FSine
open FSine

theorem Conjectures.Goldbach.FerrParitySineHalfturnCoupling : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let d := fun x : ℕ => P x - P (N-x)
    let S := fun (w : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, w x * d x * Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ))
    ∀ u v : ℕ → ℝ,
    2 * (∑ k ∈ K, (-1:ℝ)^k * S u k * S v k) =
      -(N:ℝ) * ∑ x ∈ X, u x * d x * v (N/2-x) * d (N/2-x)) := by
  classical
  intro N hN he X K P d S u v
  have hn : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have half : 2 * (↑(N/2) : ℝ) = N := by
    obtain ⟨m,hm⟩ := he
    exact_mod_cast (by omega : 2 * (N/2) = N)
  have refl (x : ℕ) (hx : x ∈ X) (k : ℕ) :
      (-1:ℝ)^k * Real.sin (a N k x) = -Real.sin (a N k (N/2-x)) := by
    have hx' := (mem_Ico.mp hx).2
    have e : a N k (N/2-x) = (k:ℝ)*Real.pi - a N k x := by
      unfold a
      rw [Nat.cast_sub hx'.le]
      field_simp
      linear_combination (k:ℝ) * half
    rw [e,Real.sin_nat_mul_pi_sub, neg_neg]
  change 2 * (∑ k ∈ range N, (-1:ℝ)^k * (∑ x ∈ X, u x * d x * Real.sin (a N k x)) *
      (∑ y ∈ X, v y * d y * Real.sin (a N k y))) = _
  simp only [mul_sum, sum_mul]
  conv_lhs => arg 2; ext k; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have hh := mem_Ico.mp hx
  have hz : N/2-x ∈ X := mem_Ico.mpr ⟨by omega,by omega⟩
  rw [sum_comm]
  let z := N/2-x
  have term (y : ℕ) (hy : y ∈ X) :
      (∑ k ∈ range N, 2 * ((-1:ℝ)^k * (u x * d x * Real.sin (a N k x)) *
        (v y * d y * Real.sin (a N k y)))) =
        -(u x*d x*v y*d y) * (if y = z then (N:ℝ) else 0) := by
    rw [← ortho N z y hz hy, mul_sum]
    apply sum_congr rfl
    intro k _
    unfold z
    linear_combination (2 * u x * d x * v y * d y * Real.sin (a N k y)) * refl x hx k
  rw [sum_eq_single_of_mem z hz]
  · rw [term z hz,if_pos rfl]
    unfold z
    ring
  · intro y hy h
    rw [term y hy,if_neg h,mul_zero]
