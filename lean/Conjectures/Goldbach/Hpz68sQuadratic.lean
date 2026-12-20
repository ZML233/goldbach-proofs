import Mathlib
import ResearchSupport.Defs

private theorem dotQuadraticBound (S : Finset ℤ) (x y : ℤ → ℝ) (N : ℤ)
    (hn : ∀ i ∈ S, 0 ≤ x i ∧ 0 ≤ y i) (hmass : (∑ i ∈ S, x i) = ∑ i ∈ S, y i) :
    let P := fun (f : ℤ → ℝ) (t : ℤ) => ∑ i ∈ S.filter (fun i => i ≤ t), f i
    let w := fun i => x i-y i
    |∑ i ∈ S, w i * P w (N-i)| ≤ (∑ i ∈ S, x i)^2 := by
  classical
  let P := fun (f : ℤ → ℝ) (t : ℤ) => ∑ i ∈ S.filter (fun i => i ≤ t), f i
  let w := fun i => x i-y i
  let m := ∑ i ∈ S, x i
  change |∑ i ∈ S, w i * P w (N-i)| ≤ m^2
  by_cases hS : S.Nonempty
  · have hx : ∀ i ∈ S, 0 ≤ x i := fun i hi => (hn i hi).1
    have hy : ∀ i ∈ S, 0 ≤ y i := fun i hi => (hn i hi).2
    have hPnon (f : ℤ → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (t : ℤ) : 0 ≤ P f t := by
      unfold P
      apply Finset.sum_nonneg
      intro i hi
      exact hf i (Finset.mem_filter.mp hi).1
    have hPupper (f : ℤ → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (t : ℤ) :
        P f t ≤ ∑ i ∈ S, f i := by
      unfold P
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _ => hf i hi)
    have hPmono (f : ℤ → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (s t : ℤ) (hst : s ≤ t) :
        P f s ≤ P f t := by
      unfold P
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hiS,his⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hiS,his.trans hst⟩
      · intro i hi _
        exact hf i (Finset.mem_filter.mp hi).1
    have hPw (t : ℤ) : P w t = P x t - P y t := by
      simp only [P,w,Finset.sum_sub_distrib]
    have hyupper (t : ℤ) : P y t ≤ m := by
      change P y t ≤ ∑ i ∈ S,x i
      rw [hmass]
      exact hPupper y hy t
    have hrange (s t : ℤ) : P w s - P w t ≤ m := by
      rw [hPw s,hPw t]
      rcases le_total s t with hst | hts
      · linarith [hPmono x hx s t hst,hPnon y hy s,hyupper t]
      · have hu : P x s ≤ m := hPupper x hx s
        linarith [hPmono y hy t s hts,hPnon x hx t,hu]
    obtain ⟨i0,hi0,hmin⟩ := Finset.exists_min_image S (fun i => P w (N-i)) hS
    let g := fun i => P w (N-i)-P w (N-i0)
    have hg (i : ℤ) (hi : i ∈ S) : 0 ≤ g i ∧ g i ≤ m :=
      ⟨sub_nonneg.mpr (hmin i hi),hrange (N-i) (N-i0)⟩
    have hQ : (∑ i ∈ S, w i * P w (N-i)) =
        (∑ i ∈ S,x i*g i) - ∑ i ∈ S,y i*g i := by
      calc
        _ = ∑ i ∈ S, (x i*g i-y i*g i+(x i-y i)*P w (N-i0)) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp [w,g]
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
            Finset.sum_sub_distrib,hmass]
          ring
    have hx0 : 0 ≤ ∑ i ∈ S,x i*g i :=
      Finset.sum_nonneg (fun i hi => mul_nonneg (hx i hi) (hg i hi).1)
    have hy0 : 0 ≤ ∑ i ∈ S,y i*g i :=
      Finset.sum_nonneg (fun i hi => mul_nonneg (hy i hi) (hg i hi).1)
    have hx1 : (∑ i ∈ S,x i*g i) ≤ m^2 := by
      calc
        _ ≤ ∑ i ∈ S,x i*m := Finset.sum_le_sum
          (fun i hi => mul_le_mul_of_nonneg_left (hg i hi).2 (hx i hi))
        _ = _ := by rw [← Finset.sum_mul,pow_two] <;> rfl
    have hy1 : (∑ i ∈ S,y i*g i) ≤ m^2 := by
      calc
        _ ≤ ∑ i ∈ S,y i*m := Finset.sum_le_sum
          (fun i hi => mul_le_mul_of_nonneg_left (hg i hi).2 (hy i hi))
        _ = _ := by rw [← Finset.sum_mul,← hmass,pow_two] <;> rfl
    rw [hQ]
    apply abs_le.mpr
    constructor <;> linarith
  · have hS0 := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp [m]

theorem Conjectures.Goldbach.Hpz68sQuadratic : by
  classical
  exact
    ∀ (S : Finset ℤ) (z x y : ℤ → ℝ) (N : ℤ),
      (∀ i ∈ S, 0 ≤ x i ∧ 0 ≤ y i) → (∑ i ∈ S, x i) = (∑ i ∈ S, y i) →
      let P := fun (f : ℤ → ℝ) (t : ℤ) => ∑ i ∈ S.filter (fun i => i ≤ t), f i
      let T := fun f : ℤ → ℝ => ∑ i ∈ S, f i * P f (N-i)
      |T (fun i => z i+x i-y i) - T z -
        2 * (∑ i ∈ S, (x i-y i)*P z (N-i))| ≤ (∑ i ∈ S, x i)^2 := by
  classical
  intro S z x y N hn hmass
  let P := fun (f : ℤ → ℝ) (t : ℤ) => ∑ i ∈ S.filter (fun i => i ≤ t), f i
  let B := fun (f g : ℤ → ℝ) => ∑ i ∈ S,f i * P g (N-i)
  let w : ℤ → ℝ := fun i => x i-y i
  change |B (fun i => z i+x i-y i) (fun i => z i+x i-y i) -
    B z z - 2*B w z| ≤ (∑ i ∈ S,x i)^2
  have hBsplit (f g : ℤ → ℝ) :
      B f g = ∑ i ∈ S, ∑ j ∈ S, if j ≤ N-i then f i*g j else 0 := by
    unfold B P
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j ≤ N-i <;> simp [h]
  have hBsym (f g : ℤ → ℝ) : B f g = B g f := by
    calc
      B f g = ∑ i ∈ S, ∑ j ∈ S, if j ≤ N-i then f i*g j else 0 := hBsplit f g
      _ = ∑ j ∈ S, ∑ i ∈ S, if j ≤ N-i then f i*g j else 0 := Finset.sum_comm
      _ = ∑ j ∈ S, ∑ i ∈ S, if i ≤ N-j then g j*f i else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        have heq : j ≤ N-i ↔ i ≤ N-j := by omega
        by_cases h : j ≤ N-i
        · simp [h,heq.mp h,mul_comm]
        · have h' : ¬ i ≤ N-j := fun h' => h (heq.mpr h')
          simp [h,h']
      _ = B g f := (hBsplit g f).symm
  have hBaddL (f g h : ℤ → ℝ) : B (f+g) h = B f h + B g h := by
    simp only [B,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  have hBaddR (f g h : ℤ → ℝ) : B f (g+h) = B f g + B f h := by
    rw [hBsym f (g+h),hBaddL,hBsym g f,hBsym h f]
  have heq : (fun i => z i+x i-y i) = z+w := by
    funext i
    simp only [Pi.add_apply,w]
    ring
  have hExpand : B (z+w) (z+w) - B z z - 2*B w z = B w w := by
    simp only [hBaddL,hBaddR,hBsym z w]
    ring
  rw [heq,hExpand]
  exact dotQuadraticBound S x y N hn hmass
