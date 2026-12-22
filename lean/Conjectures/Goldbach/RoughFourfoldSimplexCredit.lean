import Mathlib

section
noncomputable section
namespace Four
def up := fun (y : Fin 3 → ℝ) (i : Fin 4) =>
      if hi : i.val < 3 then y ⟨i.val, hi⟩ else 1 - ∑ j, y j
def bary := fun t : Fin 4 → ℝ => (∀ i, 0 < t i) ∧ (∑ i, t i) = 1
def lin := fun (t v : Fin 4 → ℝ) => ∑ i, t i * v i
def atPoint := fun (p : Matrix (Fin 4) (Fin 4) ℝ) (t : Fin 4 → ℝ) =>
      fun j => lin t (fun i => p i j)
def moment := fun fs : List (Fin 4 → ℝ) =>
      (fs.foldr
        (fun v (F : (Fin 4 → ℕ) → ℝ) (a : Fin 4 → ℕ) =>
          ∑ i, v i * F (fun j => a j + if j = i then 1 else 0))
        (fun a : Fin 4 → ℕ => ∏ i, (Nat.factorial (a i) : ℝ)))
        (fun _ => 0) / (Nat.factorial (3 + fs.length) : ℝ)

def D : Set (Fin 3 → ℝ) := {y | ∀ i, 0 < up y i}
end Four

end
end

section

open MeasureTheory Set

namespace Four

theorem beta (u : ℝ) (a b : ℕ) :
    (∫ x in (0:ℝ)..u, x^a * (u-x)^b) =
      u^(a+b+1) * a.factorial * b.factorial / ((a+b+1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, zero_pow (Nat.succ_ne_zero a), sub_zero,
      Nat.add_zero, Nat.factorial_zero, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add]
    have ha : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  | succ b ih =>
    have ha : ∀ x ∈ Set.uIcc (0:ℝ) u, HasDerivAt (fun t : ℝ => t^(a+1))
        (((a:ℝ)+1)*x^a) x := by
      intro x _
      simpa using hasDerivAt_pow (a+1) x
    have hb : ∀ x ∈ Set.uIcc (0:ℝ) u, HasDerivAt (fun t : ℝ => (u-t)^(b+1))
        ((-((b:ℝ)+1))*(u-x)^b) x := by
      intro x _
      convert ((hasDerivAt_id' x).const_sub u).pow (b+1) using 1
      norm_num
      ring
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul ha hb
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    have h1 (x : ℝ) : x^(a+1) * (-((b:ℝ)+1) * (u-x)^b) =
        (-((b:ℝ)+1)) * (x^(a+1)*(u-x)^b) := by ring
    simp only [sub_self, zero_pow (Nat.succ_ne_zero b), zero_pow (Nat.succ_ne_zero a),
      zero_mul, mul_zero, sub_zero, h1, mul_assoc, intervalIntegral.integral_const_mul,
      zero_sub, ih (a+1)] at h
    rw [show a+(b+1)+1 = a+1+b+1 by omega,
        Nat.factorial_succ b, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [Nat.factorial_succ a, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
    apply mul_left_cancel₀ (show (a:ℝ)+1 ≠ 0 by positivity)
    linear_combination h

end Four

end

section

open MeasureTheory Finset Set

noncomputable section
namespace Four

def domain (n : ℕ) (u : ℝ) : Set (Fin n → ℝ) :=
  {y | (∀ i, 0 < y i) ∧ ∑ i, y i < u}

theorem domain_open (n : ℕ) (u : ℝ) : IsOpen (domain n u) := by
  have ho : IsOpen {y : Fin n → ℝ | ∀ i, 0 < y i} := by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  exact ho.inter (isOpen_lt (by fun_prop : Continuous (fun y : Fin n → ℝ => ∑ i, y i))
    continuous_const)

theorem domain_integrable {n : ℕ} {u : ℝ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (domain n u) := by
  apply (hf.continuousOn.integrableOn_compact
    (isCompact_Icc (a := fun _ => (0:ℝ)) (b := fun _ => u))).mono_set
  intro y hy
  exact ⟨fun i => (hy.1 i).le, fun i => (Finset.single_le_sum (f:=y)
    (fun j _ => (hy.1 j).le) (mem_univ i)).trans hy.2.le⟩

def mono {n : ℕ} (a : Fin n → ℕ) (b : ℕ) (u : ℝ) (y : Fin n → ℝ) : ℝ :=
  (∏ i, y i ^ a i) * (u - ∑ i, y i)^b

def massI {n : ℕ} (a : Fin n → ℕ) (b : ℕ) (u : ℝ) :=
  ∫ y in domain n u, mono a b u y

theorem massI_step {n : ℕ} (a : Fin (n+1) → ℕ) (b : ℕ) (u : ℝ) :
    massI a b u = ∫ x in Ioo (0:ℝ) u,
      x^(a 0) * massI (fun i : Fin n => a i.succ) b (u-x) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  let a' : Fin n → ℕ := fun i => a i.succ
  let F : ℝ × (Fin n → ℝ) → ℝ := fun p =>
    if 0 < p.1 ∧ p.1 < u then
      p.1^(a 0) * ((domain n (u-p.1)).indicator (mono a' b (u-p.1)) p.2)
    else 0
  have heq : F ∘ e = (domain (n+1) u).indicator (mono a b u) := by
    funext y
    let w := fun i : Fin n => y i.succ
    change (if 0 < y 0 ∧ y 0 < u then y 0 ^ (a 0) *
      ((domain n (u-y 0)).indicator (mono a' b (u-y 0)) w) else 0) = _
    have hequiv : y ∈ domain (n+1) u ↔ (0 < y 0 ∧ y 0 < u) ∧ w ∈ domain n (u-y 0) := by
      simp only [domain, Set.mem_setOf_eq, Fin.forall_fin_succ, Fin.sum_univ_succ, w]
      constructor
      · rintro ⟨⟨h0,h1⟩, h2⟩
        have h3 := sum_nonneg (s := univ) (f := fun i : Fin n => y i.succ) (fun i _ => (h1 i).le)
        exact ⟨⟨h0, by linarith⟩, h1, by linarith⟩
      · rintro ⟨⟨h0,_⟩, h1,h2⟩
        exact ⟨⟨h0,h1⟩,by linarith⟩
    rw [Set.indicator_apply, Set.indicator_apply, hequiv]
    by_cases hx : 0 < y 0 ∧ y 0 < u
    · by_cases hw : w ∈ domain n (u-y 0)
      · simp only [hx,hw,and_self,ite_true,mono,Fin.prod_univ_succ,Fin.sum_univ_succ,
          a',w,← sub_sub,mul_assoc]
      · simp [hx,hw]
    · simp [hx]
  have hi : Integrable F (volume.prod volume) := by
    apply (he.integrable_comp_emb e.measurableEmbedding).mp
    rw [heq, integrable_indicator_iff (domain_open _ _).measurableSet]
    exact domain_integrable (by unfold mono; fun_prop)
  unfold massI
  rw [← integral_indicator (domain_open _ _).measurableSet, ← heq, Function.comp_def, he.integral_comp' F,
    integral_prod _ hi, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : 0 < x ∧ x < u
  · simp only [F, hx, and_self, ite_true, Set.indicator_apply (s := Ioo _ _), Set.mem_Ioo]
    rw [integral_const_mul, integral_indicator (domain_open _ _).measurableSet]
  · simp [F, hx, Set.indicator_apply]

end Four

end
end

section

open MeasureTheory Finset Set
namespace Four

theorem massI_formula {n : ℕ} (a : Fin n → ℕ) (b : ℕ) (u : ℝ) (hu : 0 < u) :
    massI a b u = u^(n + (∑ i, a i) + b) * ((∏ i, ((a i).factorial : ℝ)) * b.factorial) /
      ((n + (∑ i, a i) + b).factorial : ℝ) := by
  induction n generalizing u with
  | zero =>
    rw [massI, ← integral_indicator (domain_open _ _).measurableSet,
      Measure.volume_pi_eq_dirac (fun _ : Fin 0 => (0 : ℝ)), integral_dirac]
    simp [domain, mono, hu]
    exact (mul_div_cancel_right₀ _ (by positivity : (b.factorial : ℝ) ≠ 0)).symm
  | succ n ih =>
    let al := fun i : Fin n => a i.succ
    let N := n + (∑ i, al i) + b
    let c : ℝ := ((∏ i, ((al i).factorial : ℝ)) * b.factorial) / (N.factorial : ℝ)
    have h : massI a b u = (∫ x in Ioo (0:ℝ) u, x^(a 0) * (u-x)^N) * c := by
      rw [massI_step, ← integral_mul_const]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      change x^(a 0) * massI al b (u-x) = x^(a 0) * (u-x)^N * c
      rw [ih al (u-x) (sub_pos.mpr hx.2)]
      unfold c N
      ring
    have hN : n + 1 + (∑ i, a i) + b = a 0 + N + 1 := by
      rw [Fin.sum_univ_succ]
      unfold N al
      omega
    rw [h, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hu.le, beta, hN, Fin.prod_univ_succ]
    have hfac : (N.factorial : ℝ) ≠ 0 := by positivity
    unfold c al
    field_simp

end Four

end

section
open MeasureTheory Finset
namespace Four

private theorem up_cs (y : Fin 3 → ℝ) (i : Fin 3) : up y i.castSucc = y i := by
  unfold up
  rw [dif_pos (show i.castSucc.val < 3 from i.isLt)]
  apply congrArg y
  exact Fin.ext rfl

theorem domain_eq_D : D = domain 3 1 := by
  ext y
  change (∀ i, 0 < up y i) ↔ (∀ i, 0 < y i) ∧ ∑ i, y i < 1
  constructor
  · intro h
    refine ⟨fun i => by rw [← up_cs y i]; exact h i.castSucc, ?_⟩
    have hl := h (Fin.last 3)
    change 0 < 1 - ∑ i, y i at hl
    exact sub_pos.mp hl
  · rintro ⟨h,hs⟩ i
    unfold up
    split
    · exact h _
    · exact sub_pos.mpr hs

theorem on_D {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) : IntegrableOn f D := by
  rw [domain_eq_D]
  exact domain_integrable hf

theorem up_cont : Continuous up := by
  apply continuous_pi
  intro i
  unfold up
  by_cases hi : i.val < 3
  · simp only [dif_pos hi]; fun_prop
  · simp only [dif_neg hi]; fun_prop

theorem monomial (a : Fin 4 → ℕ) :
    (∫ y in D, ∏ i, (up y i) ^ a i) =
      (∏ i, ((a i).factorial : ℝ)) / ((3 + ∑ i, a i).factorial : ℝ) := by
  let al : Fin 3 → ℕ := fun i => a i.castSucc
  have h : (fun y : Fin 3 → ℝ => ∏ i, (up y i) ^ a i) = mono al (a (Fin.last 3)) 1 := by
    funext y
    rw [Fin.prod_univ_castSucc]
    simp only [up_cs]
    rfl
  rw [domain_eq_D, h, ← massI, massI_formula _ _ _ one_pos, one_pow, one_mul,
    Fin.prod_univ_castSucc (fun i : Fin 4 => ((a i).factorial : ℝ)),
    Fin.sum_univ_castSucc a, ← add_assoc]

end Four

end

section
noncomputable section
open MeasureTheory Finset
namespace Four

private def value (fs : List (Fin 4 → ℝ)) (y : Fin 3 → ℝ) :=
  (fs.map (fun v => lin (up y) v)).prod

private def powerVal (a : Fin 4 → ℕ) (y : Fin 3 → ℝ) :=
  ∏ i, up y i ^ a i

private def numVal (fs : List (Fin 4 → ℝ)) :=
  fs.foldr
    (fun v (F : (Fin 4 → ℕ) → ℝ) (a : Fin 4 → ℕ) =>
      ∑ i, v i * F (fun j => a j + if j = i then 1 else 0))
    (fun a : Fin 4 → ℕ => ∏ i, (Nat.factorial (a i) : ℝ))

private lemma val_cont (fs : List (Fin 4 → ℝ)) : Continuous (value fs) := by
  induction fs with
  | nil =>
    change Continuous (fun _ : Fin 3 → ℝ => (1:ℝ))
    exact continuous_const
  | cons v fs ih =>
    change Continuous (fun y => lin (up y) v * value fs y)
    apply Continuous.mul _ ih
    unfold lin
    exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp up_cont).mul continuous_const)

theorem moment_integrable (fs : List (Fin 4 → ℝ)) :
    IntegrableOn (fun y => (fs.map (fun v => lin (up y) v)).prod) D :=
  on_D (val_cont fs)

set_option maxHeartbeats 1400000 in
private lemma integrated (fs : List (Fin 4 → ℝ)) (a : Fin 4 → ℕ) :
    (∫ y in D, powerVal a y * value fs y) =
      numVal fs a / ((3 + fs.length + ∑ i, a i).factorial : ℝ) := by
  induction fs generalizing a with
  | nil =>
    simpa [powerVal,value,numVal] using monomial a
  | cons v fs ih =>
    let bump (i j : Fin 4) := a j + if j = i then 1 else 0
    have hpow (i : Fin 4) (y : Fin 3 → ℝ) :
        powerVal (bump i) y = powerVal a y * up y i := by
      simp only [powerVal,bump,pow_add,prod_mul_distrib]
      congr 1
      rw [prod_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    have hb (i : Fin 4) : (∑ j, bump i j) = (∑ j, a j) + 1 := by
      simp [bump,sum_add_distrib]
    have heq : (fun y => powerVal a y * value (v :: fs) y) =
        fun y => ∑ i, v i * (powerVal (bump i) y * value fs y) := by
      funext y
      change powerVal a y * ((∑ i, up y i * v i) * value fs y) = _
      rw [sum_mul,mul_sum]
      exact sum_congr rfl fun i _ => by rw [hpow]; ring
    have hint (i : Fin 4) (_ : i ∈ (univ : Finset (Fin 4))) :
        IntegrableOn (fun y => v i * (powerVal (bump i) y * value fs y)) D := by
      apply on_D
      refine continuous_const.mul (Continuous.mul ?_ (val_cont fs))
      refine continuous_finsetProd (f := fun j y => up y j ^ bump i j) univ ?_
      intro j _
      exact ((continuous_apply j).comp up_cont).pow (bump i j)
    rw [heq,integral_finsetSum univ hint]
    change _ = (∑ i, v i * numVal fs (bump i)) /
      ((3 + (v::fs).length + ∑ i, a i).factorial : ℝ)
    rw [Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, ih, hb, List.length_cons, ← mul_div_assoc,
      show 3 + fs.length + ((∑ j, a j) + 1) = 3 + (fs.length + 1) + ∑ j, a j by omega]

theorem moment_integral (fs : List (Fin 4 → ℝ)) :
    (∫ y in D, (fs.map (fun v => lin (up y) v)).prod) = moment fs := by
  simpa [powerVal,value,numVal,moment] using integrated fs (fun _ => 0)
end Four
end

end

section
noncomputable section
open MeasureTheory
namespace Four
abbrev PMat := Matrix (Fin 4) (Fin 4) ℝ
def F (P : PMat) (y : Fin 3 → ℝ) (j : Fin 3) := atPoint P (up y) j.castSucc

theorem sum_up (y : Fin 3 → ℝ) : (∑ i, up y i) = 1 := by
  rw [Fin.sum_univ_castSucc]
  change (∑ i, y i) + (1 - ∑ i, y i) = 1
  ring

theorem open_D : IsOpen D := by
  unfold D
  simp only [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_lt continuous_const
  unfold up
  by_cases hi : i.val < 3
  · simp only [dif_pos hi]; fun_prop
  · simp only [dif_neg hi]; fun_prop

theorem up_F (P : PMat) (hP : ∀ i, (∑ j, P i j) = 1) (y : Fin 3 → ℝ) :
    up (F P y) = atPoint P (up y) := by
  have ht : (∑ j, atPoint P (up y) j) = 1 := by
    unfold atPoint lin
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hP, mul_one, sum_up]
  rw [Fin.sum_univ_castSucc] at ht
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact sub_eq_of_eq_add' ht.symm
  · rw [up, dif_pos (show j.castSucc.val < 3 from j.isLt)]
    rfl

private def A (P : PMat) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j i => P i.castSucc j.castSucc - P 3 j.castSucc
private def B (P : PMat) (j : Fin 3) := P 3 j.castSucc

private theorem F_eq (P : PMat) :
    F P = fun y => (A P).toLin' y + B P := by
  funext y j
  change (∑ i, up y i * P i j.castSucc) =
    (∑ i : Fin 3, (P i.castSucc j.castSucc - P 3 j.castSucc) * y i) + P 3 j.castSucc
  rw [Fin.sum_univ_castSucc]
  change (∑ i : Fin 3, y i * P i.castSucc j.castSucc) +
    (1 - ∑ i, y i) * P 3 j.castSucc = _
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [mul_comm (P _ _)]
  ring

private theorem detA (P : PMat) (hP : ∀ i, (∑ j, P i j) = 1) :
    (A P).det = P.det := by
  have hc (i : Fin 4) : P i 3 = 1 - (P i 0 + P i 1 + P i 2) := by
    have h := hP i
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at h
    change P i 0 + (P i 1 + (P i 2 + P i 3)) = 1 at h
    linarith
  rw [Matrix.det_succ_column P 3, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, A, Matrix.of_apply]
  change ((P 0 0 - P 3 0)*(P 1 1 - P 3 1)*(P 2 2 - P 3 2) - (P 0 0 - P 3 0)*(P 2 1 - P 3 1)*(P 1 2 - P 3 2) - (P 1 0 - P 3 0)*(P 0 1 - P 3 1)*(P 2 2 - P 3 2) + (P 1 0 - P 3 0)*(P 2 1 - P 3 1)*(P 0 2 - P 3 2) + (P 2 0 - P 3 0)*(P 0 1 - P 3 1)*(P 1 2 - P 3 2) - (P 2 0 - P 3 0)*(P 1 1 - P 3 1)*(P 0 2 - P 3 2)) =
    (-1 : ℝ)^(0+3) * P 0 3 * (P 1 0*P 2 1*P 3 2 - P 1 0*P 2 2*P 3 1 - P 1 1*P 2 0*P 3 2 + P 1 1*P 2 2*P 3 0 + P 1 2*P 2 0*P 3 1 - P 1 2*P 2 1*P 3 0) +
    ((-1 : ℝ)^(1+3) * P 1 3 * (P 0 0*P 2 1*P 3 2 - P 0 0*P 2 2*P 3 1 - P 0 1*P 2 0*P 3 2 + P 0 1*P 2 2*P 3 0 + P 0 2*P 2 0*P 3 1 - P 0 2*P 2 1*P 3 0) +
    ((-1 : ℝ)^(2+3) * P 2 3 * (P 0 0*P 1 1*P 3 2 - P 0 0*P 1 2*P 3 1 - P 0 1*P 1 0*P 3 2 + P 0 1*P 1 2*P 3 0 + P 0 2*P 1 0*P 3 1 - P 0 2*P 1 1*P 3 0) +
    (-1 : ℝ)^(3+3) * P 3 3 * (P 0 0*P 1 1*P 2 2 - P 0 0*P 1 2*P 2 1 - P 0 1*P 1 0*P 2 2 + P 0 1*P 1 2*P 2 0 + P 0 2*P 1 0*P 2 1 - P 0 2*P 1 1*P 2 0)))
  rw [hc 0, hc 1, hc 2, hc 3]
  ring

theorem cont_F (P : PMat) : Continuous (F P) := by
  rw [F_eq]
  exact (A P).toLin'.continuous_of_finiteDimensional.add continuous_const

theorem inj_F (P : PMat) (hP : ∀ i, (∑ j, P i j) = 1) (hd : P.det ≠ 0) :
    Function.Injective (F P) := by
  rw [F_eq]
  exact fun _ _ he => Matrix.mulVec_injective_of_det_ne_zero
    (show (A P).det ≠ 0 by rwa [detA P hP]) (add_right_cancel he)

theorem open_F (P : PMat) (hP : ∀ i, (∑ j, P i j) = 1) (hd : P.det ≠ 0) :
    IsOpenMap (F P) := by
  rw [F_eq]
  have hi : Function.Injective (A P).toLin' := Matrix.mulVec_injective_of_det_ne_zero
    (show (A P).det ≠ 0 by rwa [detA P hP])
  have hs := LinearMap.injective_iff_surjective.mp hi
  exact (Homeomorph.addRight (B P)).isOpenMap.comp
    ((A P).toLin'.isOpenMap_of_finiteDimensional hs)

theorem int_F (P : PMat) (hP : ∀ i, (∑ j, P i j) = 1) (hd : P.det ≠ 0)
    (hD : MeasurableSet D) (mass : (Fin 3 → ℝ) → ℝ) :
    (∫ y in (F P) '' D, mass y) = |P.det| * ∫ y in D, mass (F P y) := by
  have hf : ∀ y ∈ D, HasFDerivWithinAt (F P) (A P).toLin'.toContinuousLinearMap D y := by
    intro y _
    rw [F_eq]
    exact ((A P).toLin'.toContinuousLinearMap.hasFDerivAt.add_const (B P)).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hD hf (inj_F P hP hd).injOn]
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', detA P hP,
    smul_eq_mul, integral_const_mul]

theorem integ_F (P : PMat) (hP : ∀ i, (∑ j, P i j) = 1) (hd : P.det ≠ 0)
    (hD : MeasurableSet D) (mass : (Fin 3 → ℝ) → ℝ) (hi : Integrable mass) :
    IntegrableOn (fun y => mass (F P y)) D := by
  have hf : ∀ y ∈ D, HasFDerivWithinAt (F P) (A P).toLin'.toContinuousLinearMap D y := by
    intro y _
    rw [F_eq]
    exact ((A P).toLin'.toContinuousLinearMap.hasFDerivAt.add_const (B P)).hasFDerivWithinAt

  have hi' := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume hD hf (inj_F P hP hd).injOn mass).mp hi.integrableOn
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', detA P hP,
    smul_eq_mul, IntegrableOn] at hi'
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (abs_ne_zero.mpr hd))
    (fun y => mass (F P y))).mp hi'
end Four

end
end

section
noncomputable section
open Topology Filter
namespace Four

private theorem perturb (U : Set (Fin 3 → ℝ)) (hu : IsOpen U) (x : Fin 3 → ℝ)
    (hx : x ∈ U) (v : Fin 3 → ℝ) : ∃ t : ℝ, 0 < t ∧ (fun j => x j + t * v j) ∈ U := by
  have hc : Continuous (fun t : ℝ => fun j => x j + t * v j) := by fun_prop
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), (fun j => x j + t * v j) ∈ U :=
    (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).eventually
      (hu.eventually_mem (by simpa using hx))
  exact (eventually_mem_nhdsWithin.and he).exists

theorem strict_F (P : PMat) (hP : ∀ i, (∑ j, P i j) = 1) (hd : P.det ≠ 0)
    (hs : ∀ t, bary t → let x := atPoint P t
                       0 < x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ 1/2)
    (y : Fin 3 → ℝ) (hy : y ∈ D) :
    let x := atPoint P (up y)
    0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3 ∧ x 3 < 1/2 := by
  let U := F P '' D
  have hu : IsOpen U := open_F P hP hd D open_D
  have h (z : Fin 3 → ℝ) (hz : z ∈ U) :
      0 < z 0 ∧ z 0 ≤ z 1 ∧ z 1 ≤ z 2 ∧ z 2 ≤ 1 - (z 0 + (z 1 + z 2)) ∧
        1 - (z 0 + (z 1 + z 2)) ≤ 1/2 := by
    have hz' : 0 < up z 0 ∧ up z 0 ≤ up z 1 ∧ up z 1 ≤ up z 2 ∧
        up z 2 ≤ up z 3 ∧ up z 3 ≤ 1/2 := by
      obtain ⟨w,hw,rfl⟩ := hz
      rw [up_F P hP]
      exact hs (up w) ⟨hw, sum_up w⟩
    change 0 < z 0 ∧ z 0 ≤ z 1 ∧ z 1 ≤ z 2 ∧ z 2 ≤ 1 - ∑ i, z i ∧
        1 - ∑ i, z i ≤ 1/2 at hz'
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at hz'
    exact hz'
  let z := F P y
  have hz : z ∈ U := ⟨y,hy,rfl⟩
  obtain ⟨t,ht,hm⟩ := perturb U hu z hz ![3,2,1]
  obtain ⟨r,hr,hn⟩ := perturb U hu z hz ![-1,0,0]
  have ha := h _ hm
  have hb := h _ hn
  norm_num at ha hb
  rw [← up_F P hP y]
  change 0 < z 0 ∧ z 0 < z 1 ∧ z 1 < z 2 ∧ z 2 < 1 - ∑ i, z i ∧
    1 - ∑ i, z i < 1/2
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  change 0 < z 0 ∧ z 0 < z 1 ∧ z 1 < z 2 ∧ z 2 < 1 - (z 0 + (z 1 + z 2)) ∧
    1 - (z 0 + (z 1 + z 2)) < 1/2
  refine ⟨(h z hz).1, ?_, ?_, ?_, ?_⟩ <;> linarith
end Four

end
end

section
namespace Four
open MeasureTheory
private lemma unperm {x y : Fin 4 → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (s t : Equiv.Perm (Fin 4)) (h : x ∘ s = y ∘ t) : s = t ∧ x = y := by
  have e (i : Fin 4) : y (t (s.symm i)) = x i := by
    simpa [Function.comp] using (congrFun h (s.symm i)).symm
  have m : StrictMono (fun i => t (s.symm i)) := by
    intro i j hij
    apply hy.lt_iff_lt.mp
    change y (t (s.symm i)) < y (t (s.symm j))
    rw [e,e]
    exact hx hij
  have he (i : Fin 4) : t (s.symm i) = i := congrFun m.eq_id i
  constructor
  · apply Equiv.ext; intro i; simpa using (he (s i)).symm
  · funext i; simpa only [he] using (e i).symm

theorem collect {n : ℕ} (P : Fin n → Matrix (Fin 4) (Fin 4) ℝ)
    (G : (Fin 4 → ℝ) → ℝ) (mass : (Fin 3 → ℝ) → ℝ)
    (hm : ∀ y, mass y = if ∀ i, 0 < up y i ∧ up y i < 1/2 then G (up y) else 0)
    (hp : ∀ k i, (∑ j, P k i j) = 1) (hd : ∀ k, (P k).det ≠ 0)
    (hs : ∀ k t, bary t → let x := atPoint (P k) t
      0 < x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ 1/2)
    (hne : ∀ k l, k ≠ l → ∀ t u, bary t → bary u → atPoint (P k) t ≠ atPoint (P l) u)
    (hg : ∀ (x : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)), G (x ∘ σ) = G x)
    (hn : ∀ y, 0 ≤ mass y) (hi : Integrable mass) :
    (∑ k, |(P k).det| * ∫ y in D, G (atPoint (P k) (up y))) ≤ (∫ y, mass y) / 24 := by
  classical
  let Q := fun a : Fin n × Equiv.Perm (Fin 4) => (P a.1).submatrix (Equiv.refl _) a.2
  have hq (a) (i) : (∑ j, Q a i j) = 1 := (Equiv.sum_comp a.2 (P a.1 i)).trans (hp a.1 i)
  have hdet (a) : |(Q a).det| = |(P a.1).det| :=
    Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) a.2 (P a.1)
  have hdn (a) : (Q a).det ≠ 0 := abs_pos.mp (by rw [hdet]; exact abs_pos.mpr (hd _))
  have ev (a) (y) : up (F (Q a) y) = atPoint (P a.1) (up y) ∘ a.2 :=
    up_F (Q a) (hq a) y
  have inc (k y) (hy : y ∈ D) : StrictMono (atPoint (P k) (up y)) ∧
      ∀ i, 0 < atPoint (P k) (up y) i ∧ atPoint (P k) (up y) i < 1/2 := by
    obtain ⟨l,u,v,w,r⟩ := strict_F (P k) (hp k) (hd k) (hs k) y hy
    constructor
    · apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact u
      · exact v
      · exact w
    · intro i
      fin_cases i
      · exact ⟨l,u.trans (v.trans (w.trans r))⟩
      · exact ⟨l.trans u,v.trans (w.trans r)⟩
      · exact ⟨l.trans (u.trans v),w.trans r⟩
      · exact ⟨l.trans (u.trans (v.trans w)),r⟩
  let A := fun a => (F (Q a)) '' D
  have op (a) : MeasurableSet (A a) := (open_F (Q a) (hq a) (hdn a) D open_D).measurableSet
  have dis : Pairwise (fun a b => Disjoint (A a) (A b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,hz'⟩
    have e := congrArg up hz'
    rw [ev,ev] at e
    obtain ⟨es,ex⟩ := unperm (inc b.1 z hz).1 (inc a.1 y hy).1 b.2 a.2 e
    apply hab
    apply Prod.ext _ es.symm
    exact Classical.byContradiction fun h => hne _ _ h _ _ ⟨hy,sum_up y⟩ ⟨hz,sum_up z⟩ ex.symm
  have each (a) : (∫ y in A a, mass y) =
      |(P a.1).det| * ∫ y in D, G (atPoint (P a.1) (up y)) := by
    unfold A
    rw [int_F (Q a) (hq a) (hdn a) open_D.measurableSet mass, hdet]
    congr 1
    apply setIntegral_congr_fun open_D.measurableSet
    intro y hy
    change mass (F (Q a) y) = G (atPoint (P a.1) (up y))
    rw [hm, ev]
    split
    · exact hg _ _
    · rename_i hn0
      exact (hn0 (fun i => (inc a.1 y hy).2 (a.2 i))).elim
  have tot := setIntegral_le_integral (s := ⋃ a, A a) hi (Filter.Eventually.of_forall hn)
  rw [integral_iUnion_fintype op dis (fun _ => hi.integrableOn)] at tot
  simp_rw [each] at tot
  rw [Fintype.sum_prod_type] at tot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at tot
  norm_num [Nat.factorial] at tot
  linarith
end Four

end

open Four MeasureTheory
set_option maxHeartbeats 1600000 in

theorem Conjectures.Goldbach.RoughFourfoldSimplexCredit : (by
  classical
  exact
    let up := fun (y : Fin 3 → ℝ) (i : Fin 4) =>
      if hi : i.val < 3 then y ⟨i.val, hi⟩ else 1 - ∑ j, y j
    let bary := fun t : Fin 4 → ℝ => (∀ i, 0 < t i) ∧ (∑ i, t i) = 1
    let lin := fun (t v : Fin 4 → ℝ) => ∑ i, t i * v i
    let atPoint := fun (p : Matrix (Fin 4) (Fin 4) ℝ) (t : Fin 4 → ℝ) =>
      fun j => lin t (fun i => p i j)
    let moment := fun fs : List (Fin 4 → ℝ) =>
      (fs.foldr
        (fun v (F : (Fin 4 → ℕ) → ℝ) (a : Fin 4 → ℕ) =>
          ∑ i, v i * F (fun j => a j + if j = i then 1 else 0))
        (fun a : Fin 4 → ℕ => ∏ i, (Nat.factorial (a i) : ℝ)))
        (fun _ => 0) / (Nat.factorial (3 + fs.length) : ℝ)
    ∀ (n : ℕ) (P : Fin n → Matrix (Fin 4) (Fin 4) ℝ)
      (L W : Fin n → Fin 4 → ℝ) (G : (Fin 4 → ℝ) → ℝ),
      let mass := fun y : Fin 3 → ℝ =>
        if ∀ i, 0 < up y i ∧ up y i < 1/2 then G (up y) else 0
      (∀ k i, (∑ j, P k i j) = 1) →
      (∀ k, (P k).det ≠ 0) →
      (∀ k (t : Fin 4 → ℝ), bary t →
        let x := atPoint (P k) t
        0 < x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3 ∧ x 3 ≤ 1/2) →
      (∀ k l : Fin n, k ≠ l → ∀ t u, bary t → bary u →
        atPoint (P k) t ≠ atPoint (P l) u) →
      (∀ (x : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)), G (x ∘ σ) = G x) →
      (∀ y, 0 ≤ mass y) →
      MeasureTheory.Integrable mass →
      (∀ k t, bary t →
        let x := atPoint (P k) t
        2 * lin t (L k) * lin t (W k) - (lin t (W k))^2 * (∏ j, x j) ≤ G x) →
      (∑ k, |(P k).det| *
        (2 * moment [L k, W k] -
          moment [W k, W k, (fun i => P k i 0), (fun i => P k i 1),
            (fun i => P k i 2), (fun i => P k i 3)])) ≤
        (∫ y, mass y) / 24) := by
  intro up0 bary0 lin0 at0 mom0 n P L W G mass hp hd hs hne hg hn hi hc
  refine le_trans ?_ (Four.collect P G mass (fun _ => rfl) hp hd hs hne hg hn hi)
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  let l := [L k,W k]
  let w := [W k,W k, (fun i => P k i 0), (fun i => P k i 1),
      (fun i => P k i 2), (fun i => P k i 3)]
  have he (y : Fin 3 → ℝ) (hy : y ∈ D) :
      mass (F (P k) y) = G (atPoint (P k) (up y)) := by
    obtain ⟨a,b,c,d,e⟩ := strict_F (P k) (hp k) (hd k) (hs k) y hy
    change (if ∀ i, 0 < up (F (P k) y) i ∧ up (F (P k) y) i < 1/2 then G (up (F (P k) y)) else 0) = _
    rw [up_F (P k) (hp k)]
    apply if_pos
    intro i
    fin_cases i
    · exact ⟨a,b.trans (c.trans (d.trans e))⟩
    · exact ⟨a.trans b,c.trans (d.trans e)⟩
    · exact ⟨a.trans (b.trans c),d.trans e⟩
    · exact ⟨a.trans (b.trans (c.trans d)),e⟩
  have ei : (∫ y in D, mass (F (P k) y)) = ∫ y in D, G (atPoint (P k) (up y)) :=
    setIntegral_congr_fun open_D.measurableSet he
  change 2 * moment l - moment w ≤ _
  rw [← ei, ← moment_integral l, ← moment_integral w, ← integral_const_mul,
      ← integral_sub ((moment_integrable l).const_mul 2) (moment_integrable w)]
  apply setIntegral_mono_on (((moment_integrable l).const_mul 2).sub (moment_integrable w))
    (integ_F (P k) (hp k) (hd k) open_D.measurableSet mass hi) open_D.measurableSet
  intro y hy
  rw [he y hy]
  refine le_trans (le_of_eq ?_) (hc k (up y) ⟨hy,sum_up y⟩)
  change 2 * (l.map (fun v => lin (up y) v)).prod - (w.map (fun v => lin (up y) v)).prod =
    2 * lin (up y) (L k) * lin (up y) (W k) - lin (up y) (W k)^2 * ∏ j, atPoint (P k) (up y) j
  simp only [l,w,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Fin.prod_univ_four,atPoint]
  ring
