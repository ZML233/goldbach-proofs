import Mathlib

theorem Conjectures.Goldbach.Hpz69mResidual : (by
  classical
  exact
    ∀ (J : ℕ) (x : ℝ), 0 < J → 0 ≤ x → x ≤ 1 →
      let c := fun i : ℕ => (Nat.choose (2*i) i : ℝ) / 4^i
      let t := 1-x^2
      let p := x * ∑ i ∈ Finset.range J, c i * t^i
      let a := 2*c J
      x ≤ p ∧ p ≤ 1 ∧ a*t^J ≤ 1-p^2 ∧ 1-p^2 ≤ (a+(1-a)*t)*t^J) := by
  classical
  intro J x hj hx hx1 c t p a
  let I := Finset.range J
  let S (z : ℝ) := ∑ i ∈ I, c i * z^i
  let D (z : ℝ) := ∑ i ∈ I, c i * (i*z^(i-1))
  let b (i : ℕ) := 2 * J * c J * c i / ((J:ℝ)+i)
  let F (z : ℝ) := ∑ i ∈ I, b i * z^(J+i)
  have jo : (0:ℝ) < J := by exact_mod_cast hj
  have c0 : c 0 = 1 := by simp [c]
  have recu (i : ℕ) : 2*((i:ℝ)+1)*c (i+1) = (2*i+1)*c i := by
    have e : ((i:ℝ)+1)*(Nat.centralBinom (i+1):ℝ) =
        2*(2*i+1)*(Nat.centralBinom i:ℝ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ i
    change 2*((i:ℝ)+1)*((Nat.centralBinom (i+1):ℝ)/4^(i+1)) =
        (2*i+1)*((Nat.centralBinom i:ℝ)/4^i)
    rw [pow_succ]
    field_simp
    nlinarith
  have ds (z : ℝ) : HasDerivAt S (D z) z := by
    unfold S D
    exact HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pow i z).const_mul (c i))
  have ode (z : ℝ) : S z - 2*(1-z)*D z = 2*J*c J*z^(J-1) := by
    let f (i : ℕ) := 2*(i:ℝ)*c i*z^(i-1)
    unfold S D
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    calc
      _ = ∑ i ∈ Finset.range J, (f (i+1)-f i) := by
        apply Finset.sum_congr rfl
        intro i _
        have aux : (i:ℝ)*z^(i-1)*z = i*z^i := by
          cases i with
          | zero => simp
          | succ j => rw [Nat.succ_sub_one,pow_succ, mul_assoc]
        simp only [f,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
        rw [recu]
        linear_combination 2*c i * aux
      _ = _ := by rw [Finset.sum_range_sub];simp [f]
  have df (z : ℝ) : HasDerivAt F (2*J*c J*z^(J-1)*S z) z := by
    have e : 2*J*c J*z^(J-1)*S z =
        ∑ i ∈ I, b i * (((J+i:ℕ):ℝ)*z^(J+i-1)) := by
      unfold S
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show J+i-1=J-1+i by omega,pow_add,Nat.cast_add]
      unfold b
      have h : (J:ℝ)+i ≠ 0 := by positivity
      field_simp
    rw [e]
    unfold F
    exact HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pow (J+i) z).const_mul (b i))
  let G := fun z : ℝ => (1-z)*S z^2+F z
  have dg (z : ℝ) : HasDerivAt G 0 z := by
    have h := (((hasDerivAt_id' z).const_sub (1:ℝ)).mul ((ds z).pow 2)).add (df z)
    convert h using 1
    simp
    linear_combination S z * ode z
  have z0 : 0 ∈ I := Finset.mem_range.mpr hj
  have split (f : ℕ → ℝ) : (∑ i ∈ I, f i) = (∑ i ∈ I.erase 0, f i) + f 0 :=
    (Finset.sum_erase_add _ _ z0).symm
  have s0 : S 0 = 1 := by
    unfold S
    rw [split,Finset.sum_eq_zero]
    · simp [c0]
    · intro i hi
      simp [zero_pow (Finset.mem_erase.mp hi).1]
  have f0 : F 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [zero_pow (show J+i ≠ 0 by omega)]
  have idn (z : ℝ) : 1-(1-z)*S z^2=F z := by
    have h := is_const_of_deriv_eq_zero (f:=G) (fun y => (dg y).differentiableAt)
      (fun y => (dg y).deriv) z 0
    unfold G at h
    rw [s0,f0] at h
    linarith
  have bc (i : ℕ) : 0 ≤ b i := by unfold b c; positivity
  have b0 : b 0 = a := by
    unfold b a
    rw [c0]
    push_cast
    field_simp
    ring
  have one : (∑ i ∈ I.erase 0, b i) = 1-a := by
    have h := idn 1
    unfold F at h
    simp only [one_pow,mul_one,sub_self,zero_mul,sub_zero] at h
    rw [split,b0] at h
    linarith
  have tp : 0 ≤ t := by unfold t; nlinarith
  have tq : t ≤ 1 := by unfold t; nlinarith
  have mass : 1-p^2 = ((∑ i ∈ I.erase 0, b i*t^i)+a)*t^J := by
    calc
      1-p^2 = 1-(1-t)*S t^2 := by
        change 1-(x*S t)^2 = _
        rw [mul_pow,show 1-t=x^2 by unfold t;ring]
      _ = _ := by
        rw [idn]
        have e : F t = (∑ i ∈ I, b i*t^i)*t^J := by
          unfold F
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
        rw [e,split,b0,pow_zero,mul_one]
  have low : x ≤ p := by
    have e : 1 ≤ S t := by
      unfold S
      rw [split,c0,pow_zero]
      have h : 0 ≤ ∑ i ∈ I.erase 0, c i*t^i := Finset.sum_nonneg
        (fun i _ => by unfold c; positivity)
      linarith
    exact le_mul_of_one_le_right hx e
  have left : a*t^J ≤ 1-p^2 := by
    rw [mass]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (Finset.sum_nonneg fun i _ => mul_nonneg (bc i) (pow_nonneg tp i))) (pow_nonneg tp J)
  refine ⟨low,?_,left,?_⟩
  · have z : 0 ≤ a*t^J := by unfold a c; positivity
    nlinarith
  · rw [mass,add_comm a,←one]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg tp J)
    apply add_le_add_left
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have m : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp hi).1
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_of_le_one tp tq m) (bc i)
