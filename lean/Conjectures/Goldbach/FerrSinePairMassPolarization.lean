import Mathlib

theorem Conjectures.Goldbach.FerrSinePairMassPolarization : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let d := fun x : ℕ => P x - P (N-x)
    let S := fun (w : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, w x * d x * Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ))
    ∀ u v : ℕ → ℝ,
    2 * (∑ k ∈ K, S u k * S v k) = (N:ℝ) *
      ∑ x ∈ X, u x * v x * (P x + P (N-x) - 2 * P x * P (N-x))) := by
  classical
  intro N hN he X K P d S u v
  have np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let t := fun k x : ℕ => 2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ)
  have cz (m : ℕ) (hm : 0 < m) (hl : m < N) :
      ∑ k ∈ K, Real.cos (t k m) = 0 := by
    let a := 2 * Real.pi * m / N
    have mp : (0:ℝ) < m := by exact_mod_cast hm
    have ml : (m:ℝ) < N := by exact_mod_cast hl
    have lp : a/2 < Real.pi := by
      unfold a
      rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2), div_lt_iff₀ np]
      nlinarith [Real.pi_pos]
    have sp := Real.sin_pos_of_pos_of_lt_pi (by unfold a; positivity : 0 < a/2) lp
    have b := Real.sin_mul_sum_cos N a 0
    rw [show (N:ℝ)*a/2 = m*Real.pi by unfold a;field_simp, Real.sin_nat_mul_pi,zero_mul] at b
    have eq (k : ℕ) : t k m = a*k+0 := by unfold t a;ring
    simp_rw [eq]
    exact (mul_eq_zero.mp b).resolve_left sp.ne'
  have diff (x y : ℕ) (hx : x ∈ X) (hy : y ∈ X) (h : y < x) :
      ∑ k ∈ K, Real.cos (t k x - t k y) = 0 := by
    have hi := Finset.mem_Ico.mp hx
    have eq (k) : t k x - t k y = t k (x-y) := by
      unfold t
      rw [Nat.cast_sub h.le]
      ring
    simp_rw [eq]
    exact cz _ (by omega) (by omega)
  have orth (x y : ℕ) (hx : x ∈ X) (hy : y ∈ X) :
      2 * (∑ k ∈ K, Real.sin (t k x)*Real.sin (t k y)) = if x=y then (N:ℝ) else 0 := by
    have a := Finset.mem_Ico.mp hx
    have b := Finset.mem_Ico.mp hy
    have eq (k) : 2 * (Real.sin (t k x)*Real.sin (t k y)) =
        Real.cos (t k x - t k y) - Real.cos (t k (x+y)) := by
      rw [show t k (x+y) = t k x + t k y by unfold t;push_cast;ring,Real.cos_sub,Real.cos_add]
      ring
    rw [Finset.mul_sum]
    simp_rw [eq]
    rw [Finset.sum_sub_distrib,cz _ (by omega) (by omega),sub_zero]
    split
    · subst y; simp [K]
    · rename_i ne
      rcases lt_or_gt_of_ne ne with h|h
      · simp_rw [show ∀ k, Real.cos (t k x - t k y) = Real.cos (t k y - t k x) from
          fun k => by rw [← Real.cos_neg,neg_sub]]
        exact diff y x hy hx h
      exact diff x y hx hy h
  have inner (x : ℕ) (hx : x ∈ X) :
      2 * (∑ k ∈ K, Real.sin (t k x) * S v k) = (N:ℝ) * (v x*d x) := by
    unfold S
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single_of_mem x hx]
    · have eq (k : ℕ) : 2 * (Real.sin (t k x) * (v x*d x*Real.sin (t k x))) =
          v x*d x*(2*(Real.sin (t k x)*Real.sin (t k x))) := by ring
      change (∑ k ∈ K, 2 * (Real.sin (t k x) * (v x*d x*Real.sin (t k x)))) = _
      simp_rw [eq]
      rw [← Finset.mul_sum,← Finset.mul_sum,orth x x hx hx,if_pos rfl,mul_comm]
    · intro y hy ne
      have eq (k : ℕ) : 2 * (Real.sin (t k x) * (v y*d y*Real.sin (t k y))) =
          v y*d y*(2*(Real.sin (t k x)*Real.sin (t k y))) := by ring
      change (∑ k ∈ K, 2 * (Real.sin (t k x) * (v y*d y*Real.sin (t k y)))) = _
      simp_rw [eq]
      rw [← Finset.mul_sum,← Finset.mul_sum,orth x y hx hy,if_neg (Ne.symm ne),mul_zero]
  change 2 * (∑ k ∈ K, (∑ x ∈ X, u x*d x*Real.sin (t k x))*S v k) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp_rw [mul_assoc (u x*d x)]
  rw [← Finset.mul_sum,mul_left_comm,inner x hx]
  unfold d P
  split_ifs <;> ring
