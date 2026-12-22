import Mathlib

theorem Conjectures.M08.tay85 (x R : ℝ) (h : |x| ≤ R) :
    |Real.exp x - 1 - x| ≤ x^2 * Real.exp R := by
  have h1 := Real.add_one_le_exp x
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.exp x - 1 - x)]
  have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  rcases le_total 0 x with hx | hx
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((le_abs_self x).trans h)) (sq_nonneg x))
    linarith only [h2, mul_le_mul_of_nonneg_left h2 hx]
  · have hR := Real.one_le_exp ((abs_nonneg x).trans h)
    linarith only [h2, mul_le_mul_of_nonpos_left h1 hx, mul_le_mul_of_nonneg_left hR (sq_nonneg x)]

theorem Conjectures.M08.avg85 {I : Type} [Fintype I] [Nonempty I] {z w : I → ℝ}
    {f Z b J : ℝ} (hj : 1 ≤ J) (hf : 0 ≤ f) (hz : ∀ i, |z i| ≤ Z)
    (hw : ∀ i, |w i| ≤ b) (hw0 : ∑ i, w i = 0)
    (hzw : ∑ i, z i * w i ≤ (Fintype.card I : ℝ) * f)
    (tay : ∀ x R : ℝ, |x| ≤ R → |Real.exp x - 1 - x| ≤ x^2 * Real.exp R) :
    (∑ i, Real.exp (z i/J) * w i) ≤ (∑ i, Real.exp (z i/J)) *
      (f/J + (2*Z)^2 * Real.exp (2*Z) * b / J^2) := by
  have hJ : 0 < J := by linarith
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hZ : 0 ≤ Z := (abs_nonneg _).trans (hz i₀)
  have hb : 0 ≤ b := (abs_nonneg _).trans (hw i₀)
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by unfold N; positivity
  let m := (∑ i, z i) / N
  have hm : |m| ≤ Z := by
    rw [abs_div,abs_of_pos hN,div_le_iff₀ hN]
    calc
      _ ≤ ∑ i, |z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : I, Z := Finset.sum_le_sum (fun i _ => hz i)
      _ = Z * N := by simp [N,mul_comm]
  have sum_div (g : I → ℝ) : (∑ i, g i) / J = ∑ i, g i / J := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  let x (i : I) := (z i-m)/J
  have hx0 : ∑ i, x i = 0 := by
    unfold x
    rw [← sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change ((∑ i, z i) - N * ((∑ i,z i)/N)) / J = 0
    rw [mul_div_cancel₀ _ hN.ne',sub_self,zero_div]
  have hden : N ≤ ∑ i, Real.exp (x i) := by
    calc
      N = ∑ i, (x i+1) := by simp [Finset.sum_add_distrib,hx0,N]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => Real.add_one_le_exp _)
  have hlin : (∑ i, x i * w i) ≤ N * (f / J) := by
    simp only [x,div_mul_eq_mul_div,sub_mul]
    rw [← sum_div,Finset.sum_sub_distrib, ← Finset.mul_sum, hw0, mul_zero, sub_zero,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hzw hJ.le
  let D := (2*Z)^2 * Real.exp (2*Z) * b / J^2
  have hD : 0 ≤ D := by unfold D; positivity
  have he (i : I) : Real.exp (x i) * w i ≤ w i + x i * w i + D := by
    have hp : |x i| ≤ 2 * Z / J := by
      unfold x
      rw [abs_div,abs_of_pos hJ]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [hz i])) hJ.le
    have ht := tay (x i) (2*Z) (hp.trans (div_le_self (by positivity) hj))
    have hq : x i ^ 2 ≤ (2*Z/J)^2 := by
      rw [← sq_abs (x i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hp 2
    have he' : (Real.exp (x i) - 1 - x i) * w i ≤ D := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      calc
        _ ≤ ((2*Z/J)^2 * Real.exp (2*Z)) * b :=
          mul_le_mul (ht.trans (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le))
            (hw i) (abs_nonneg _) (by positivity)
        _ = D := by unfold D; rw [div_pow]; ring
    linarith
  have ht : (∑ i, Real.exp (x i) * w i) ≤ (∑ i, Real.exp (x i)) * (f/J+D) := by
    calc
      _ ≤ ∑ i, (w i + x i * w i + D) := Finset.sum_le_sum (fun i _ => he i)
      _ ≤ N * (f/J + D) := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hw0,zero_add,
          Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_add]
        exact add_le_add hlin le_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hden (by positivity)
  have ex (i : I) : Real.exp (z i/J) = Real.exp (m/J) * Real.exp (x i) := by
    rw [← Real.exp_add]
    congr 1
    unfold x
    ring
  simp only [ex,mul_assoc,← Finset.mul_sum]
  simpa only [D,mul_assoc] using mul_le_mul_of_nonneg_left ht (Real.exp_pos (m/J)).le

theorem Conjectures.M08.log85 {I : Type} [Fintype I] [Nonempty I] (v w : I → ℝ)
    (b t A : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hw : ∀ i, |w i| ≤ b)
    (avg : (∑ i, Real.exp (v i) * w i) ≤ (∑ i, Real.exp (v i)) * A)
    (tay : ∀ x R : ℝ, |x| ≤ R → |Real.exp x - 1 - x| ≤ x^2 * Real.exp R) :
    Real.log (∑ i, Real.exp (v i + t*w i)) - Real.log (∑ i, Real.exp (v i))
      ≤ t * A + t^2 * b^2 * Real.exp b := by
  let C := t^2 * b^2 * Real.exp b
  have bound (i : I) : Real.exp (v i + t * w i) ≤
      Real.exp (v i) * (1 + C) + (Real.exp (v i) * w i) * t := by
    have ha : |t * w i| ≤ b := by
      rw [abs_mul, abs_of_pos ht]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht1).trans (hw i)
    have hs : (t*w i)^2 ≤ t^2 * b^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hw i).trans (le_abs_self b))) (sq_nonneg t)
    have he : Real.exp (t*w i) - 1 - t*w i ≤ C :=
      ((le_abs_self _).trans (tay _ _ ha)).trans
        (mul_le_mul_of_nonneg_right hs (Real.exp_pos b).le)
    rw [Real.exp_add]
    linear_combination mul_le_mul_of_nonneg_left he (Real.exp_pos (v i)).le
  have h0 : 0 < ∑ i, Real.exp (v i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have h1 : 0 < ∑ i, Real.exp (v i + t*w i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  rw [← Real.log_div h1.ne' h0.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos h1 h0)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ h0]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  apply hsum.trans
  change _ ≤ (t*A+C+1) * _
  linear_combination mul_le_mul_of_nonneg_right avg ht.le

theorem Conjectures.Bsd.ClosureSupbsdUpper : (by classical exact ∀ {I : Type} [Fintype I] [Nonempty I] {z w : I → ℝ} {f Z b : ℝ} {U s J L c : ℝ}, 0 < U → 0 < s → s ≤ 1 → 1 ≤ J → J ^ 2 ≤ L → 0 ≤ c → 0 ≤ f → (∀ i, |z i| ≤ Z) → (∀ i, |w i| ≤ b) → (∑ i, w i = 0) → (∑ i, z i * w i ≤ (Fintype.card I : ℝ) * f) → let loss : ℝ → ℝ → ℝ := fun Z b => b ^ 2 * Real.exp b + (2 * Z) ^ 2 * Real.exp (2 * Z) * b; let lse : ℝ → (I → ℝ) → ℝ := fun d a => d * Real.log (∑ i, Real.exp (a i / d)); let H := U / s * L * J; let a := fun i => U / s * L * z i; let budget := U / J * (f + (loss Z b + c) / Real.sqrt J); ∃ u : ℝ, 1 ≤ u ∧ lse H (fun i => a i + u * (U * w i)) - lse H a + U / s * c ≤ u * budget) := by
  classical
  intro I _ _ z w f Z b U s J L c hu hs hs1 hj hl hc hf hz hw hw0 hzw loss lse H a budget
  let r := Real.sqrt J
  have jp : 0 < J := by linarith
  have rp : 0 < r := Real.sqrt_pos.2 jp
  have r2 : r^2 = J := Real.sq_sqrt jp.le
  have r1 : 1 ≤ r := by nlinarith
  have rj : r ≤ J := by nlinarith
  have lp : 0 < L := lt_of_lt_of_le (pow_pos jp _) hl
  let t := r/L
  let u := J*r/s
  have tp : 0 < t := by unfold t; positivity
  have t1 : t ≤ 1 := (div_le_iff₀ lp).mpr (by nlinarith)
  have hp : 0 < H := by unfold H;positivity
  have up : 0 < u := by unfold u;positivity
  have bp : 0 ≤ b := (abs_nonneg _).trans (hw (Classical.arbitrary I))
  let B := b^2 * Real.exp b
  let E := (2*Z)^2 * Real.exp (2*Z) * b
  let A := f/J + E/J^2
  have avg := Conjectures.M08.avg85 hj hf hz hw hw0 hzw Conjectures.M08.tay85
  have logb := Conjectures.M08.log85 (fun i => z i/J) w b t A tp t1 hw avg Conjectures.M08.tay85
  have e1 : E/J^2 ≤ E/(J*r) :=
    div_le_div_of_nonneg_left (by unfold E;positivity) (by positivity) (by nlinarith)
  have e2 : t*B ≤ B/(J*r) := by
    rw [div_eq_mul_inv,mul_comm B]
    apply mul_le_mul_of_nonneg_right _ (by unfold B;positivity)
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : 0 < J*r)).mpr
    unfold t
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ lp).mpr
    rw [one_mul,show r*(J*r)=J^2 by rw [← mul_assoc,mul_comm r J,mul_assoc,← pow_two,r2,pow_two]]
    exact hl
  have cap : t*A + t^2*b^2*Real.exp b ≤ t*(f/J+(E+B)/(J*r)) := by
    have e : t*A + t^2*b^2*Real.exp b = t*(A+t*B) := by unfold B;ring
    rw [e,add_div E B]
    exact mul_le_mul_of_nonneg_left (by unfold A;linarith only [e1,e2]) tp.le
  refine ⟨u,(le_div_iff₀ hs).mpr (by nlinarith),?_⟩
  have id1 (i) : (a i + u*(U*w i))/H = z i/J + t*w i := by
    unfold a u H t
    field_simp
  have id2 (i) : a i/H = z i/J := by
    unfold a H
    field_simp
  unfold lse
  simp_rw [id1,id2]
  rw [← mul_sub]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (logb.trans cap) hp.le) _).trans ?_
  apply le_of_eq
  unfold t H budget u E B loss r
  field_simp
  ring
