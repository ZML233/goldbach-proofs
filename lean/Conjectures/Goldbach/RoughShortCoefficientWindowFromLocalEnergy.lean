import Mathlib

noncomputable section
namespace ShortEnergy
open Finset intervalIntegral
open scoped ComplexConjugate


def freq (n : ℕ) : ℂ := n*(2*Real.pi*Complex.I)
def e (n : ℕ) (x : ℝ) := Complex.exp (freq n * x)
def P (S : Finset ℕ) (f : ℕ → ℂ) (x : ℝ) := ∑ n ∈ S, f n * e n x

lemma ec (n) : Continuous (e n) := by unfold e; fun_prop
lemma pc (S f) : Continuous (P S f) := continuous_finsetSum _ fun i _ => continuous_const.mul (ec i)

lemma unit (n x) : ‖e n x‖ = 1 := by
  convert Complex.norm_exp_ofReal_mul_I (2*Real.pi*n*x) using 3
  unfold e freq
  congr 1
  push_cast
  ring

lemma orth (m n) :
    (∫ x in (0:ℝ)..1, e m x * conj (e n x)) = if m = n then 1 else 0 := by
  have eq (x) : e m x * conj (e n x) =
      Complex.exp ((freq m - freq n) * x) := by
    rw [e,e,← Complex.exp_conj,← Complex.exp_add]
    congr 1
    simp [freq,map_ofNat]
    ring
  simp_rw [eq]
  split
  · next h => simp [h,intervalIntegral.integral_const]
  next h =>
    have hn : freq m - freq n ≠ 0 := by
      unfold freq
      rw [← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h))
        (mul_ne_zero (by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)) Complex.I_ne_zero)
    rw [integral_exp_mul_complex hn,Complex.ofReal_one,mul_one,Complex.exp_sub]
    simp [freq,Complex.exp_nat_mul_two_pi_mul_I]

lemma pick (S : Finset ℕ) (b : ℕ → ℂ) (s : ℕ) (h : s ∈ S) :
    (∫ x in (0:ℝ)..1, P S b x * conj (e s x)) = b s := by
  simp only [P,sum_mul,mul_assoc]
  rw [integral_finsetSum (by
    intro n _
    exact (continuous_const.mul ((ec n).mul (ec s).star)).intervalIntegrable ..)]
  simp_rw [integral_const_mul,orth]
  simp [h]

lemma test (B : Finset ℕ) (w : ℕ → ℂ) {F : ℝ → ℂ} (hf : Continuous F)
    (h : ∀ s ∈ B, (∫ x in (0:ℝ)..1, F x * conj (e s x)) = w s) :
    (∫ x in (0:ℝ)..1, F x * conj (P B w x)) = ((∑ s ∈ B, ‖w s‖^2 : ℝ) : ℂ) := by
  simp only [P,map_sum,map_mul,mul_sum,← mul_assoc]
  rw [integral_finsetSum (by
    intro n _
    exact ((hf.mul continuous_const).mul (ec n).star).intervalIntegrable ..),Complex.ofReal_sum]
  refine sum_congr rfl fun s hs => ?_
  simp_rw [mul_right_comm (F _) (conj (w s))]
  rw [integral_mul_const,h _ hs,Complex.mul_conj,Complex.sq_norm]

lemma parseval (S f) : (∫ x in (0:ℝ)..1, ‖P S f x‖^2) = ∑ n ∈ S, ‖f n‖^2 := by
  apply Complex.ofReal_injective
  rw [← test S f (pc S f) (pick S f),← integral_ofReal]
  simp only [Complex.mul_conj,Complex.sq_norm]


lemma add (m n : ℕ) (x) : e (m+n) x = e m x * e n x := by
  rw [e,e,e,← Complex.exp_add]
  congr 1
  unfold freq
  push_cast
  ring

lemma coeff (S : Finset ℕ) (f a : ℕ → ℂ) (s : ℕ) :
    (∫ x in (0:ℝ)..1, P S f x * P S a x * conj (e s x)) =
      ∑ n ∈ S, ∑ k ∈ S, if n+k=s then f n * a k else 0 := by
  have eq (x) : P S f x * P S a x * conj (e s x) =
      ∑ n ∈ S, ∑ k ∈ S, f n * a k * (e (n+k) x * conj (e s x)) := by
    unfold P
    rw [sum_mul,sum_mul]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [add]
    ring
  have ct (n k) : Continuous (fun x => f n * a k * (e (n+k) x * conj (e s x))) :=
    continuous_const.mul ((ec _).mul (ec s).star)
  simp_rw [eq]
  rw [integral_finsetSum (fun n _ => (continuous_finsetSum _ fun k _ => ct n k).intervalIntegrable ..)]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum (fun k _ => (ct n k).intervalIntegrable ..)]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul,orth]
  split <;> simp

def df (v : ℕ → ℂ) (i : ℕ) := v i * freq i

lemma derivative (S v x) : HasDerivAt (P S v) (P S (df v) x) x := by
  unfold P
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((hasDerivAt_id' x).ofReal_comp.const_mul (freq i)).cexp.const_mul (v i)
  rw [Complex.ofReal_one,mul_one,← mul_assoc,mul_right_comm] at h
  exact h

lemma band (v : ℕ → ℂ) (T : ℕ) :
    (∫ x in (0:ℝ)..1, ‖P (range T) (df v) x‖^2) ≤
      (2*Real.pi*T)^2 * (∑ i ∈ range T, ‖v i‖^2) := by
  rw [parseval,mul_sum]
  apply sum_le_sum
  intro i hi
  have h : (i:ℝ) ≤ T := Nat.cast_le.mpr (mem_range.mp hi).le
  have he : ‖freq i‖ ≤ 2*Real.pi*T := by
    simp [freq]
    nlinarith [Real.pi_pos]
  rw [df,norm_mul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) he _) (sq_nonneg _)


def variation (G D : ℝ → ℂ) (x : ℝ) := 2 * (‖G x‖ * ‖D x‖)
lemma varCont {G D} (g : Continuous G) (d : Continuous D) : Continuous (variation G D) :=
  continuous_const.mul (g.norm.mul d.norm)

lemma osc {G D : ℝ → ℂ} (g : Continuous G) (d : Continuous D)
    (hd : ∀ x, HasDerivAt G (D x) x)
    {a b x y} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    ‖G x‖^2 ≤ ‖G y‖^2 + ∫ t in a..b, variation G D t := by
  let V := fun t => 2 * inner ℝ (G t) (D t)
  have cv : Continuous V := continuous_const.mul (g.inner d)
  have cp := varCont g d
  have step {l r} (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) :
      |‖G r‖^2 - ‖G l‖^2| ≤ ∫ t in a..b, variation G D t := by
    have he : (∫ t in l..r, V t) = ‖G r‖^2 - ‖G l‖^2 :=
      integral_eq_sub_of_hasDerivAt (f:=fun t => ‖G t‖^2)
        (fun t _ => (hd t).norm_sq) (cv.intervalIntegrable ..)
    rw [← he,← Real.norm_eq_abs]
    apply le_trans (norm_integral_le_integral_norm hlr)
    apply le_trans _ (integral_mono_interval hl hlr hr
      (Filter.Eventually.of_forall fun t => by unfold variation; positivity) (cp.intervalIntegrable ..))
    apply integral_mono_on hlr (cv.norm.intervalIntegrable ..) (cp.intervalIntegrable ..)
    intro t _
    change ‖(2:ℝ) * inner ℝ (G t) (D t)‖ ≤ 2 * (‖G t‖ * ‖D t‖)
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm ..) (by norm_num)
  rcases le_total y x with h|h
  · linarith [(abs_le.mp (step hy.1 h hx.2)).2]
  · linarith [(abs_le.mp (step hx.1 h hy.2)).1]

lemma local_bound {F G D : ℝ → ℂ} (f : Continuous F) (g : Continuous G) (d : Continuous D)
    (hd : ∀ x, HasDerivAt G (D x) x)
    {a b T M : ℝ} (hT : 0 < T) (hab : b-a = 1/T)
    (hf : (∫ x in a..b, ‖F x‖^2) ≤ M) :
    (∫ x in a..b, ‖F x‖^2 * ‖G x‖^2) ≤
      M * ∫ x in a..b, T * ‖G x‖^2 + variation G D x := by
  have le : a ≤ b := sub_nonneg.mp (hab.symm ▸ (show 0 ≤ 1/T by positivity))
  let C := ∫ x in a..b, T * ‖G x‖^2 + variation G D x
  have bound (x) (hx : x ∈ Set.Icc a b) : ‖G x‖^2 ≤ C := by
    let J := ∫ t in a..b, variation G D t
    have h := integral_mono_on (μ:=MeasureTheory.volume) le
      ((show Continuous (fun _ : ℝ => ‖G x‖^2-J) from continuous_const).intervalIntegrable ..)
      ((show Continuous (fun y => ‖G y‖^2) from g.norm.pow 2).intervalIntegrable ..) fun y hy =>
        sub_le_iff_le_add.mpr (osc g d hd hx hy)
    rw [integral_const,smul_eq_mul,hab,one_div,inv_mul_le_iff₀ hT] at h
    unfold C
    rw [integral_add ((show Continuous fun x => T * ‖G x‖^2 from continuous_const.mul (g.norm.pow 2)).intervalIntegrable ..)
      ((varCont g d).intervalIntegrable ..),integral_const_mul]
    exact sub_le_iff_le_add.mp h
  have hc := (sq_nonneg _).trans (bound a ⟨le_rfl,le⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf hc)
  rw [← integral_mul_const]
  exact integral_mono_on le (((f.norm.pow 2).mul (g.norm.pow 2)).intervalIntegrable ..)
    (((f.norm.pow 2).mul continuous_const).intervalIntegrable ..)
    (fun x hx => mul_le_mul_of_nonneg_left (bound _ hx) (sq_nonneg _))


lemma young {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    2 * c * (∫ x in (0:ℝ)..1, f x * g x) ≤
      c^2 * (∫ x in (0:ℝ)..1, f x^2) + ∫ x in (0:ℝ)..1, g x^2 := by
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((show Continuous (fun x => c^2 * f x^2) by fun_prop).intervalIntegrable ..)
    ((show Continuous (fun x => g x^2) by fun_prop).intervalIntegrable ..)]
  refine integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..) ?_
  intro x _
  linarith [sq_nonneg (c * f x - g x)]

lemma cs {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in (0:ℝ)..1, f x * g x)^2 ≤
      (∫ x in (0:ℝ)..1, f x^2) * (∫ x in (0:ℝ)..1, g x^2) := by
  let A := ∫ x in (0:ℝ)..1, f x^2
  let B := ∫ x in (0:ℝ)..1, g x^2
  let C := ∫ x in (0:ℝ)..1, f x * g x
  have hh (r) : 2*r*C ≤ r^2*A + B := young hf hg r
  change C^2 ≤ A*B
  have ha : 0 ≤ A := integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  rcases ha.eq_or_lt with ha|ha
  · by_contra! h
    rw [← ha,zero_mul] at h
    have hc : C ≠ 0 := by intro he; simp [he] at h
    have v := hh ((B+1)/C)
    rw [← ha,mul_zero,zero_add,mul_assoc,div_mul_cancel₀ _ hc] at v
    have hb : 0 ≤ B := integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    linarith
  have v := hh (C/A)
  field_simp at v
  linarith

lemma join (T : ℕ) (ht : 0 < T) (F : ℝ → ℝ) (hf : Continuous F) :
    (∑ j ∈ range T, ∫ x in (j:ℝ)/T..((j:ℝ)+1)/T, F x) =
      ∫ x in (0:ℝ)..1, F x := by
  have h := sum_integral_adjacent_intervals (a:=fun j : ℕ => (j:ℝ)/T)
    (n:=T) (μ:=MeasureTheory.volume) (f:=F) (fun _ _ => hf.intervalIntegrable ..)
  simpa [div_self (Nat.cast_ne_zero.mpr ht.ne' : (T:ℝ) ≠ 0)] using h


lemma weighted (T : ℕ) (ht : 0 < T) (M : ℝ) (hm : 0 ≤ M) (F : ℝ → ℂ) (f : Continuous F)
    (hf : ∀ j : ℕ, j < T → (∫ x in (j:ℝ)/T..((j:ℝ)+1)/T, ‖F x‖^2) ≤ M)
    (v : ℕ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖F x‖^2 * ‖P (range T) v x‖^2) ≤
      (1+4*Real.pi)*T*M * ∑ i ∈ range T, ‖v i‖^2 := by
  let G := P (range T) v
  let D := P (range T) (df v)
  let B := ∑ i ∈ range T, ‖v i‖^2
  have ht' : 0 < (T:ℝ) := by positivity
  have g := pc (range T) v
  have d := pc (range T) (df v)
  have bound (j) (hj : j ∈ range T) :
      (∫ x in (j:ℝ)/T..((j:ℝ)+1)/T, ‖F x‖^2 * ‖G x‖^2) ≤
        M * ∫ x in (j:ℝ)/T..((j:ℝ)+1)/T, (T:ℝ) * ‖G x‖^2 + variation G D x :=
    local_bound f g d (derivative _ _) ht' (by ring) (hf j (mem_range.mp hj))
  have h := sum_le_sum bound
  have cv : Continuous (variation G D) := varCont g d
  have cg : Continuous (fun x => (T:ℝ)*‖G x‖^2) := continuous_const.mul (g.norm.pow 2)
  rw [← mul_sum,join T ht (fun x => ‖F x‖^2 * ‖G x‖^2) ((f.norm.pow 2).mul (g.norm.pow 2)),
    join T ht (fun x => (T:ℝ)*‖G x‖^2 + variation G D x) (cg.add cv),integral_add (cg.intervalIntegrable ..) (cv.intervalIntegrable ..),
    integral_const_mul] at h
  let r := 2*Real.pi*T
  have hr : 0 < r := by unfold r; positivity
  have p : (∫ x in (0:ℝ)..1, ‖G x‖^2) = B := parseval ..
  have q : (∫ x in (0:ℝ)..1, ‖D x‖^2) ≤ r^2*B := band v T
  have h' : 2*r*(∫ x in (0:ℝ)..1, ‖G x‖*‖D x‖) ≤
      r^2*(∫ x in (0:ℝ)..1, ‖G x‖^2) + ∫ x in (0:ℝ)..1, ‖D x‖^2 := young g.norm d.norm r
  rw [p] at h h'
  have hv : (∫ x in (0:ℝ)..1, variation G D x) ≤ 2*r*B := by
    unfold variation
    rw [integral_const_mul]
    apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [h',q]
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hv) hm).trans_eq ?_)
  unfold B r
  ring

end ShortEnergy
end

open ShortEnergy Finset intervalIntegral in
open scoped ComplexConjugate in
theorem Conjectures.Goldbach.RoughShortCoefficientWindowFromLocalEnergy : (by
  classical
  exact
    ∀ (S : Finset ℕ) (f a : ℕ → ℂ) (T u : ℕ) (M : ℝ),
    1 ≤ T → 0 ≤ M →
    let F := fun x : ℝ => ∑ n ∈ S, f n *
      Complex.exp (((2 * Real.pi * n * x : ℝ) : ℂ) * Complex.I)
    (∀ j : ℕ, j < T →
      (∫ x in (j:ℝ)/T..((j:ℝ)+1)/T, ‖F x‖^2) ≤ M) →
    let W := fun s : ℕ =>
      ∑ n ∈ S, ∑ k ∈ S, if n+k=s then f n * a k else 0
    (∑ s ∈ Finset.Ico u (u+T), ‖W s‖^2) ≤
      (1+4*Real.pi) * T * M * ∑ k ∈ S, ‖a k‖^2) := by
  classical
  intro S f a T u M ht hm F hf W
  have hF : F = P S f := by
    funext x
    apply sum_congr rfl
    intro i _
    unfold e freq
    push_cast
    congr 2
    ring
  let v := fun i => W (u+i)
  let B := ∑ i ∈ range T, ‖v i‖^2
  let A := P S a
  let G := P (range T) v
  let H := fun x => F x * A x * conj (e u x)
  have fc : Continuous F := hF.symm ▸ pc S f
  have ac : Continuous A := pc S a
  have gc : Continuous G := pc ..
  have hc : Continuous H := (fc.mul ac).mul (ec u).star
  have testH (i) (_ : i ∈ range T) :
      (∫ x in (0:ℝ)..1, H x * conj (e i x)) = v i := by
    unfold H v A W
    rw [hF,← coeff S f a (u+i)]
    simp only [ShortEnergy.add,map_mul,mul_assoc]
  have he : (∫ x in (0:ℝ)..1, H x * conj (G x)) = (B:ℂ) :=
    ShortEnergy.test (range T) v hc testH
  have hb : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  have int : B ≤ ∫ x in (0:ℝ)..1, (‖F x‖ * ‖G x‖) * ‖A x‖ := by
    have h := norm_integral_le_integral_norm (f:=fun x => H x * conj (G x))
      (μ:=MeasureTheory.volume) (show (0:ℝ) ≤ 1 by norm_num)
    rw [he,Complex.norm_real,Real.norm_of_nonneg hb] at h
    apply h.trans_eq
    refine integral_congr fun x _ => ?_
    simp only [H,norm_mul,RCLike.norm_conj,Complex.norm_conj,unit,mul_one]
    ring
  have csq : (∫ x in (0:ℝ)..1, (‖F x‖ * ‖G x‖) * ‖A x‖)^2 ≤
      (∫ x in (0:ℝ)..1, (‖F x‖ * ‖G x‖)^2) * ∫ x in (0:ℝ)..1, ‖A x‖^2 :=
    cs (fc.norm.mul gc.norm) ac.norm
  simp only [mul_pow] at csq
  unfold A at csq
  rw [parseval] at csq
  have hp := (pow_le_pow_left₀ hb int 2).trans csq
  have ht' : (∫ x in (0:ℝ)..1, ‖F x‖^2 * ‖G x‖^2) ≤
      (1+4*Real.pi)*T*M * B := weighted T ht M hm F fc hf v
  have hh := hp.trans (mul_le_mul_of_nonneg_right ht' (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  change B ≤ _
  rcases hb.eq_or_lt with he|he
  · rw [← he]; exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  apply (mul_le_mul_iff_right₀ he).mp
  linarith only [hh]
