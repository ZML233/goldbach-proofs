import Conjectures.Goldbach.RoughOddPositiveTailCap.Definitions
import Conjectures.Goldbach.RoughWeightedDifferenceEnergy

/-! # Weighted Cauchy inequality and radial disintegration -/

section OAMapPart

/- Adapted from the RAbs projection argument by the Ubuntu coordinator
   (ABase, APMap), and the coordinate symmetry argument by Sol (ASMap, ASym). -/
noncomputable section
namespace OTail.OA
open Finset
variable {l k : ℕ}
def B (y : Fin k → ℝ) :=
  let x := vec y
  if ∀ i, 0 < x i then |v x| / (((k+1).factorial:ℝ) * ∏ i, x i) else 0

def marked (y : Fin k → ℝ) := (1 - ∑ i, y i) * B y

def projected (s : ℝ) (y : Fin l → ℝ) := s^l * marked (s • vec y)

end OTail.OA
end

noncomputable section
open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
namespace OTail.OA

def apJoin {l : ℕ} (p : ℝ × (Fin l → ℝ)) : Fin (l+1) → ℝ :=
  Fin.snoc p.2 (p.1 - ∑ i,p.2 i)

lemma apJoin_sum {l : ℕ} (p : ℝ × (Fin l → ℝ)) : ∑ i, apJoin p i = p.1 := by
  rw [Fin.sum_univ_castSucc]
  simp [apJoin]

def apJoinEquiv (l : ℕ) : (ℝ × (Fin l → ℝ)) ≃ᵐ (Fin (l+1) → ℝ) where
  toEquiv :=
    { toFun := apJoin
      invFun := fun w => (∑ i,w i,fun i => w i.castSucc)
      left_inv := by intro p; ext <;> simp [apJoin]
      right_inv := by
        intro w
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [apJoin,Fin.snoc_last]
          change (∑ i,w i) - ∑ i : Fin l,w i.castSucc = w (Fin.last l)
          rw [Fin.sum_univ_castSucc]
          ring
        · simp [apJoin] }
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [apJoin]
      fun_prop
    · simp [apJoin]
      fun_prop
  measurable_invFun := by
    change Measurable (fun w : Fin (l+1) → ℝ => (∑ i,w i,fun i : Fin l => w i.castSucc))
    fun_prop

lemma apJoin_measure (l : ℕ) : MeasurePreserving (apJoinEquiv l) volume volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l+1) => ℝ) (Fin.last l)
  let h : (Fin l → ℝ) × ℝ → (Fin l → ℝ) × ℝ :=
    fun p => (p.1,p.2-(∑ j,p.1 j))
  have hm : MeasurePreserving h volume volume := by
    exact (MeasurePreserving.id (volume : Measure (Fin l → ℝ))).skew_product
      (g := fun y t => t-(∑ j,y j)) (by fun_prop)
      (Eventually.of_forall fun y => (by simpa only [sub_eq_add_neg] using (measurePreserving_add_right (volume : Measure ℝ) (-(∑ j,y j))).map_eq))
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
  have h₁ : MeasurePreserving (Prod.swap : ℝ × (Fin l → ℝ) → (Fin l → ℝ) × ℝ) volume volume :=
    Measure.measurePreserving_swap
  have h₂ : MeasurePreserving (Prod.swap : (Fin l → ℝ) × ℝ → ℝ × (Fin l → ℝ)) volume volume :=
    Measure.measurePreserving_swap
  have ht := (he.symm e).comp (h₂.comp (hm.comp h₁))
  convert ht using 1
  funext p i
  change Fin.snoc (α := fun _ => ℝ) p.2 (p.1-∑ j,p.2 j) i =
    Fin.insertNth (α := fun _ => ℝ) (Fin.last l) (p.1-∑ j,p.2 j) p.2 i
  rw [Fin.insertNth_last]
  simp

lemma apVec_continuous {k : ℕ} (i : Fin (k+1)) : Continuous (fun y : Fin k → ℝ => vec y i) := by
  by_cases hi : i.val < k
  · simp only [vec,hi,dite_true]
    fun_prop
  · simp only [vec,hi,dite_false]
    fun_prop

lemma apMarked_measurable (k : ℕ) : Measurable (marked (k := k)) := by
  have hvec (i : Fin (k+1)) := (apVec_continuous i).measurable
  have hv : Measurable (fun y : Fin k → ℝ => v (vec y)) := by
    unfold v
    apply Finset.measurable_sum
    intro J hJ
    apply Measurable.const_mul
    apply Measurable.pow_const
    apply Measurable.max
    · apply Measurable.const_sub
      apply Measurable.const_mul
      exact Finset.measurable_sum _ (fun i _ => hvec i)
    · exact measurable_const
  have hB : Measurable (B (k := k)) := by
    unfold B
    apply Measurable.ite
    · have he : {y : Fin k → ℝ | ∀ i, 0 < vec y i} =
          ⋂ i : Fin (k+1), {y | 0 < vec y i} := by ext y; simp
      rw [he]
      exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (hvec i))
    · have hprod : Measurable (fun y : Fin k → ℝ => ∏ i : Fin (k+1), vec y i) :=
        Finset.measurable_prod univ (fun i _ => hvec i)
      exact hv.abs.div (measurable_const.mul hprod)
    · exact measurable_const
  unfold marked
  exact (measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)).mul hB

end OTail.OA

end
noncomputable section
open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
namespace OTail.OA

def asSwap {k : ℕ} (i : Fin k) (y : Fin k → ℝ) : Fin k → ℝ :=
  Function.update y i (1 - ∑ j, y j)

@[simp] lemma asSwap_self {k : ℕ} (i : Fin k) (y : Fin k → ℝ) :
    asSwap i y i = 1 - ∑ j, y j := by simp [asSwap]

lemma asSwap_other {k : ℕ} {i j : Fin k} (h : j ≠ i) (y : Fin k → ℝ) :
    asSwap i y j = y j := by simp [asSwap,h]

lemma asSwap_sum {k : ℕ} (i : Fin k) (y : Fin k → ℝ) :
    ∑ j, asSwap i y j = 1-y i := by
  have he : ∑ j ∈ univ.erase i, asSwap i y j = ∑ j ∈ univ.erase i, y j := by
    apply sum_congr rfl
    intro j hj
    exact asSwap_other (mem_erase.mp hj).1 y
  have h₁ := sum_erase_add univ (asSwap i y) (mem_univ i)
  have h₂ := sum_erase_add univ y (mem_univ i)
  rw [he,asSwap_self] at h₁
  linarith

lemma asSwap_involutive {k : ℕ} (i : Fin k) : Function.Involutive (asSwap i) := by
  intro y
  funext j
  by_cases h : j=i
  · subst j
    rw [asSwap_self,asSwap_sum]
    ring
  · rw [asSwap_other h,asSwap_other h]

lemma asSwap_measurable {k : ℕ} (i : Fin k) : Measurable (asSwap i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j=i
  · subst j
    simp only [asSwap_self]
    fun_prop
  · simp only [asSwap_other h]
    fun_prop

def asSwapEquiv {k : ℕ} (i : Fin k) : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) where
  toEquiv := ⟨asSwap i,asSwap i,asSwap_involutive i,asSwap_involutive i⟩
  measurable_toFun := asSwap_measurable i
  measurable_invFun := asSwap_measurable i

lemma asSwap_measure {k : ℕ} (i : Fin k) : MeasurePreserving (asSwapEquiv i) volume volume := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
    let s : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ :=
      fun p => (p.1,1- (∑ j,p.1 j)-p.2)
    have hs : MeasurePreserving s volume volume := by
      exact (MeasurePreserving.id (volume : Measure (Fin n → ℝ))).skew_product
        (g := fun y t => 1-(∑ j,y j)-t) (by fun_prop)
        (Eventually.of_forall fun y => ((volume : Measure ℝ).measurePreserving_sub_left (1-∑ j,y j)).map_eq)
    have he : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove _ i
    have h₁ : MeasurePreserving (Prod.swap : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ) volume volume :=
      Measure.measurePreserving_swap
    have h₂ : MeasurePreserving (Prod.swap : (Fin n → ℝ) × ℝ → ℝ × (Fin n → ℝ)) volume volume :=
      Measure.measurePreserving_swap
    have hm := (he.symm e).comp (h₂.comp (hs.comp (h₁.comp he)))
    convert hm using 1
    funext y j
    have hsum : ∑ a, y a = y i + ∑ a, y (i.succAbove a) := Fin.sum_univ_succAbove y i
    change asSwap i y j = Fin.insertNth (α := fun _ => ℝ) i (1-(∑ a,y (i.succAbove a))-y i) (fun a => y (i.succAbove a)) j
    revert j
    rw [i.forall_iff_succAbove]
    constructor
    · rw [asSwap_self,Fin.insertNth_apply_same,hsum]
      ring
    · intro a
      rw [asSwap_other (Fin.succAbove_ne _ _),Fin.insertNth_apply_succAbove]

end OTail.OA

end
noncomputable section
open Finset MeasureTheory Real Set Filter
open scoped Classical BigOperators Topology
namespace OTail.OA

lemma asV_perm {k : ℕ} (x : Fin (k+1) → ℝ) (σ : Equiv.Perm (Fin (k+1))) :
    v (x ∘ σ) = v x := by
  unfold v
  rw [Finset.powerset_univ]
  apply Fintype.sum_equiv σ.finsetCongr
  intro J
  simp [Finset.sum_map]

lemma asSwap_vec {k : ℕ} (i : Fin k) (y : Fin k → ℝ) :
    vec (asSwap i y) = vec y ∘ Equiv.swap i.castSucc (Fin.last k) := by
  funext j
  refine Fin.lastCases ?_ (fun l => ?_) j
  · rw [Function.comp_apply,Equiv.swap_apply_right,vec_last,vec_cast,asSwap_sum]
    ring
  · by_cases hl : l=i
    · subst l
      rw [Function.comp_apply,Equiv.swap_apply_left,vec_cast,vec_last,asSwap_self]
    · rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (by
        intro he
        exact hl (Fin.castSucc_injective _ he)) (Fin.castSucc_ne_last _),vec_cast,vec_cast,asSwap_other hl]

lemma asB_swap {k : ℕ} (i : Fin k) (y : Fin k → ℝ) : B (asSwap i y) = B y := by
  unfold B
  simp only [asSwap_vec,asV_perm,Function.comp_apply]
  let σ := Equiv.swap i.castSucc (Fin.last k)
  have hp : (∀ j, 0 < vec y (σ j)) ↔ (∀ j, 0 < vec y j) := by
    constructor
    · intro h j
      simpa using h (σ.symm j)
    · exact fun h j => h _
  have hprod : (∏ j, vec y (σ j)) = ∏ j, vec y j :=
    Fintype.prod_equiv σ _ _ (fun _ => rfl)
  change (if ∀ j, 0 < vec y (σ j) then |v (vec y)| / (((k+1).factorial:ℝ)*∏ j, vec y (σ j)) else 0) =
    (if ∀ j, 0 < vec y j then |v (vec y)| / (((k+1).factorial:ℝ)*∏ j, vec y j) else 0)
  simp only [hp,hprod]

def asWeighted {k : ℕ} (j : Fin (k+1)) (y : Fin k → ℝ) : ℝ := vec y j * B y

lemma asWeighted_last {k : ℕ} :
    asWeighted (Fin.last k) = marked (k := k) := by
  funext y
  simp [asWeighted,marked]

lemma asWeighted_cast {k : ℕ} (i : Fin k) :
    asWeighted i.castSucc = marked ∘ asSwapEquiv i := by
  funext y
  change vec y i.castSucc*B y = (1-∑ j, asSwap i y j)*B (asSwap i y)
  rw [vec_cast,asSwap_sum,asB_swap]
  ring

lemma asWeighted_integrable {k : ℕ} (hi : Integrable (marked (k := k))) (j : Fin (k+1)) :
    Integrable (asWeighted j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rwa [asWeighted_last]
  · rw [asWeighted_cast]
    exact (asSwap_measure i).integrable_comp_of_integrable hi

lemma asWeighted_integral {k : ℕ} (j : Fin (k+1)) :
    (∫ y : Fin k → ℝ, asWeighted j y) = ∫ y : Fin k → ℝ, marked y := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [asWeighted_last]
  · rw [asWeighted_cast]
    exact (asSwap_measure i).integral_comp' marked

lemma asWeighted_sum {k : ℕ} (y : Fin k → ℝ) : (∑ j, asWeighted j y) = B y := by
  unfold asWeighted
  rw [← sum_mul,vec_sum,one_mul]

lemma symmetry {k : ℕ} (_hk : 6 ≤ k) (hi : Integrable (marked (k := k))) :
    Integrable (B (k := k)) ∧ (∫ y : Fin k → ℝ, B y) = ((k:ℝ)+1) * ∫ y : Fin k → ℝ, marked y := by
  have he : B (k := k) = fun y => ∑ j : Fin (k+1), asWeighted j y := funext fun y => (asWeighted_sum y).symm
  have hweights : ∀ j : Fin (k+1), Integrable (asWeighted j) := asWeighted_integrable hi
  rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hweights j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hweights j)]
  simp [asWeighted_integral,nsmul_eq_mul]

end OTail.OA

end

end OAMapPart

section OARadPart

/- Generalized from the Ubuntu coordinator's RAbs.ADRad scaling argument.
   The integrand need not be a product or invariant under permutations. -/
noncomputable section
namespace OTail.OA
open MeasureTheory Set Filter
open scoped Classical

variable {l : ℕ}

abbrev ray : Measure ℝ := volume.restrict (Ioi 0)

def radial (f : (Fin (l+1) → ℝ) → ℝ) (y : Fin l → ℝ) :=
  ∫ s in Ioi (0:ℝ), s^l * f (s • vec y)

lemma join_scale (s : ℝ) (y : Fin l → ℝ) :
    apJoinEquiv l (s,s • y) = s • vec y := by
  funext i
  change apJoin (s,s • y) i = s * vec y i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [apJoin,Finset.mul_sum,mul_sub]
  · simp [apJoin]

lemma scale_slice (f : (Fin (l+1) → ℝ) → ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ y : Fin l → ℝ, s^l * f (s • vec y)) =
      ∫ y, f (apJoinEquiv l (s,y)) := by
  have e := Measure.integral_comp_smul_of_nonneg volume
    (fun y : Fin l → ℝ => f (apJoinEquiv l (s,y))) s (hR := hs.le)
  rw [Module.finrank_pi, Fintype.card_fin, smul_eq_mul] at e
  simp only [join_scale] at e
  rw [integral_const_mul,e,mul_inv_cancel_left₀ (pow_ne_zero l hs.ne')]

lemma polar {f : (Fin (l+1) → ℝ) → ℝ} (hm : Measurable f) (hi : Integrable f)
    (hz : ∀ x, (∑ i, x i) ≤ 0 → f x = 0) :
    Integrable (radial f) ∧ (∫ y, radial f y) = ∫ x, f x := by
  let F (p : ℝ × (Fin l → ℝ)) := p.1^l * f (p.1 • vec p.2)
  have hvec : Measurable (vec (l:=l)) :=
    measurable_pi_iff.mpr fun i => (apVec_continuous i).measurable
  have hm' : Measurable F := by unfold F; fun_prop
  have hj : Integrable (f ∘ apJoinEquiv l) ((volume : Measure ℝ).prod volume) :=
    (apJoin_measure l).integrable_comp_of_integrable hi
  have hy := (integrable_prod_iff hj.aestronglyMeasurable).mp hj
  have hF : Integrable F (ray.prod volume) := by
    refine (integrable_prod_iff hm'.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae hy.1] with s hs hi'
      have h := (hi'.comp_smul (show s ≠ 0 from ne_of_gt hs)).const_mul (s^l)
      simpa only [Function.comp_apply,join_scale,F] using h
    · refine hy.2.integrableOn.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      change (∫ y, ‖f (apJoinEquiv l (s,y))‖) = ∫ y : Fin l → ℝ, ‖s^l * f (s • vec y)‖
      simp only [norm_mul,Real.norm_of_nonneg (pow_nonneg (le_of_lt hs) l)]
      exact (scale_slice (fun x => ‖f x‖) hs).symm
  refine ⟨hF.integral_prod_right,?_⟩
  change (∫ y, ∫ s, F (s,y) ∂ray) = _
  rw [← integral_prod_symm F hF,integral_prod F hF,← (apJoin_measure l).integral_comp' f]
  change _ = ∫ p, (f ∘ apJoinEquiv l) p ∂(volume : Measure ℝ).prod volume
  rw [integral_prod _ hj]
  refine (setIntegral_congr_fun measurableSet_Ioi (fun s hs => scale_slice f hs)).trans ?_
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  have he (y : Fin l → ℝ) : f (apJoinEquiv l (s,y)) = 0 := by
    apply hz
    change (∑ i, apJoin (s,y) i) ≤ 0
    rw [apJoin_sum]
    exact le_of_not_gt hs
  simp [he]

end OTail.OA
end

end OARadPart

section OALawPart

/- The radial Gamma integral follows the Ubuntu coordinator's RAbs.ADGamma.
   We keep the full direction-dependent weight throughout both transformations. -/
noncomputable section
namespace OTail.OA
open MeasureTheory Real Filter
open scoped Classical

variable {k l : ℕ} {W : (Fin k → ℝ) → ℝ}

lemma orthant (k : ℕ) : MeasurableSet {x : Fin k → ℝ | ∀ i, 0 < x i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

lemma gpM (hw : okWeight W) : Measurable (gp W) := by
  unfold gp
  refine Measurable.ite (orthant k) (hw.1.mul ?_) measurable_const
  exact Finset.measurable_prod _ fun _ _ => by fun_prop

lemma spM (hw : okWeight W) : Measurable (sp W) := by
  unfold sp
  refine Measurable.ite (orthant k) (hw.1.inv.mul ?_) measurable_const
  exact Finset.measurable_prod _ fun _ _ => by fun_prop

lemma gpPos (hw : okWeight W) (x : Fin k → ℝ) : 0 ≤ gp W x := by
  unfold gp
  split
  next hx =>
    exact mul_nonneg (hw.2.1 _ hx).le (Finset.prod_nonneg fun i _ =>
      div_nonneg (exp_pos _).le (hx i).le)
  exact le_rfl

lemma spPos (hw : okWeight W) (x : Fin k → ℝ) : 0 ≤ sp W x := by
  unfold sp
  split
  next hx =>
    exact mul_nonneg (inv_nonneg.mpr (hw.2.1 _ hx).le) (Finset.prod_nonneg fun i _ =>
      div_nonneg (by positivity) (hx i).le)
  exact le_rfl

variable {U : (Fin (l+1) → ℝ) → ℝ}

lemma sum_pos {x : Fin (l+1) → ℝ} (hx : ∀ i, 0 < x i) : 0 < ∑ i, x i :=
  Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty

lemma gp_polar (hw : okWeight U) :
    Integrable (radial (gp U)) ∧ (∫ y, radial (gp U) y) = ∫ x, gp U x := by
  refine polar (gpM hw) hw.2.2.2.1 fun x hx => ?_
  rw [gp,ite_eq_right (show ¬ ∀ i, 0 < x i from fun h => not_lt.mpr hx (sum_pos h))]

lemma sp_polar (hw : okWeight U) :
    Integrable (radial (sp U)) ∧ (∫ y, radial (sp U) y) = ∫ x, sp U x := by
  refine polar (spM hw) hw.2.2.2.2 fun x hx => ?_
  rw [sp,ite_eq_right (show ¬ ∀ i, 0 < x i from fun h => not_lt.mpr hx (sum_pos h))]

lemma radial_nn {f : (Fin (l+1) → ℝ) → ℝ} (h : ∀ x, 0 ≤ f x) (y : Fin l → ℝ) :
    0 ≤ radial f y := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_nonneg (pow_nonneg (le_of_lt hs) _) (h _)

lemma gp_formula (hw : okWeight U) {y : Fin l → ℝ} (hy : ∀ i, 0 < vec y i) :
    radial (gp U) y = U (vec y) / (∏ i, vec y i) * 24 := by
  have e : (∫ s : ℝ in Set.Ioi 0, exp (-s) * s^4) = 24 := by
    have h := Gamma_eq_integral (by norm_num : (0:ℝ) < 5)
    rw [show (5:ℝ) - 1 = ((4:ℕ):ℝ) by norm_num] at h
    simp_rw [rpow_natCast] at h
    rw [← h]
    convert Gamma_nat_eq_factorial 4 using 1
    all_goals norm_num [Nat.factorial]
  rw [radial,← e,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  have hp : ∀ i, 0 < (s • vec y) i := fun i => mul_pos hs' (hy i)
  have hprod : 0 < ∏ i, vec y i := Finset.prod_pos fun i _ => hy i
  rw [gp,ite_eq_left hp,hw.2.2.1 _ _ hy hs',Finset.prod_div_distrib,
    ← Real.exp_sum,Finset.sum_neg_distrib]
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,vec_sum,mul_one,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ s l]
  field_simp

lemma sp_formula (hw : okWeight U) {y : Fin l → ℝ} (hy : ∀ i, 0 < vec y i) :
    radial (sp U) y = (U (vec y) * ∏ i, vec y i)⁻¹ *
      ∫ s in Set.Ioi (0:ℝ), (∏ i, (4 * sin (s * vec y i)^2)) / s^6 := by
  rw [radial,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  have hp : ∀ i, 0 < (s • vec y) i := fun i => mul_pos hs' (hy i)
  have hprod : 0 < ∏ i, vec y i := Finset.prod_pos fun i _ => hy i
  have hw' := hw.2.1 _ hy
  rw [sp,ite_eq_left hp,hw.2.2.1 _ _ hy hs',Finset.prod_div_distrib]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,pow_succ s l]
  field_simp

end OTail.OA
end

end OALawPart

section OAProjectPart

/- Adapted from Ptolemy's RAbs.AT one-coordinate projection and the
   RDelta.EF finite-difference lemmas in RoughWeightedDifferenceEnergy
   by Ptolemy and the Ubuntu coordinator (Codex). -/
noncomputable section
namespace OTail.OA.AT
open RDelta RDelta.EF
open Finset MeasureTheory

lemma subsets {n : ℕ} (f : Finset (Fin (n+1)) → ℝ) :
    (∑ J ∈ (univ : Finset (Fin (n+1))).powerset, f J) =
    ∑ J ∈ (univ : Finset (Fin n)).powerset,
      (f (J.map Fin.castSuccEmb) + f (insert (Fin.last n) (J.map Fin.castSuccEmb))) := by
  let e := (mapEmbedding (Fin.castSuccEmb (n:=n))).toEmbedding
  have hm : (univ.map (Fin.castSuccEmb (n:=n))).powerset =
      (univ : Finset (Fin n)).powerset.map e := by
    symm
    apply eq_of_subset_of_card_le
    · intro s hs
      obtain ⟨J,hJ,rfl⟩ := mem_map.mp hs
      apply mem_powerset.mpr
      intro i hi
      obtain ⟨a,_,rfl⟩ := mem_map.mp hi
      exact mem_map.mpr ⟨a,mem_univ _,rfl⟩
    · simp only [card_map,card_powerset,le_refl]
  have hn : Fin.last n ∉ univ.map (Fin.castSuccEmb (n:=n)) := by simp [map_eq_image]
  rw [Fin.univ_castSuccEmb n,cons_eq_insert,sum_powerset_insert hn,hm,
    sum_map,sum_map,← sum_add_distrib]
  rfl

def z (s : ℝ) := s⁻¹ - 1

lemma z_eq {s : ℝ} (hs : 0 < s) : s*z s = 1-s := by
  rw [z,mul_sub,mul_inv_cancel₀ hs.ne',mul_one]

variable {l : ℕ} (y : Fin l → ℝ)

lemma vec_scaled (s : ℝ) : ∑ i, (s • vec y) i = s := by
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,vec_sum,mul_one]

lemma scaled_v (hk : 6 ≤ l+1) (he : Even (l+1)) {s : ℝ} (hs : 0 < s) :
    v (vec (s • vec y)) = 2*s^2*T (vec y) (z s) := by
  have heq : v (vec (s • vec y)) =
      s^2 * (T (vec y) (z s) - T (vec y) (-(z s))) := by
    rw [v,subsets,T,T,vec_sum,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun J _ => ?_
    have hn : Fin.last (l+1) ∉ J.map Fin.castSuccEmb := by simp [map_eq_image]
    have h₁ : (∑ i ∈ J.map Fin.castSuccEmb, vec (s • vec y) i) = s * ∑ i ∈ J, vec y i := by
      simp [sum_map,mul_sum]
    rw [card_insert_of_notMem hn,sum_insert hn,h₁,card_map,vec_last,vec_scaled,pow_succ]
    let b := ∑ i ∈ J, vec y i
    have h₂ : 1-2*(s*b) = s*(z s+1-2*b) := by
      linear_combination -z_eq hs
    have h₃ : 1-2*(1-s+s*b) = s*(-z s+1-2*b) := by
      linear_combination z_eq hs
    have hm (a : ℝ) : max (s*a) 0 = s*max a 0 := by
      rw [mul_max_of_nonneg _ _ hs.le,mul_zero]
    rw [h₂,h₃,hm,hm]
    ring
  rw [heq,T_odd (vec y) hk he]
  ring

end OTail.OA.AT

end
noncomputable section
namespace OTail.OA.AT
open RDelta RDelta.EF
open MeasureTheory Set

variable {l : ℕ} (y : Fin l → ℝ)

def c := 2 / (((l+2).factorial:ℝ) * ∏ i, vec y i)
def p (s : ℝ) := |T (vec y) (z s)| / s

lemma positive {s : ℝ} (hs : 0 < s) :
    (∀ i, 0 < vec (s • vec y) i) ↔ (∀ i, 0 < vec y i) ∧ s < 1 := by
  constructor
  · intro h
    constructor
    · intro i
      have hh := h i.castSucc
      rw [vec_cast,Pi.smul_apply,smul_eq_mul] at hh
      exact pos_of_mul_pos_right hh hs.le
    · have hh := h (Fin.last (l+1))
      rw [vec_last,vec_scaled] at hh
      exact sub_pos.mp hh
  · rintro ⟨hy,ht⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [vec_last,vec_scaled]
      exact sub_pos.mpr ht
    · rw [vec_cast,Pi.smul_apply,smul_eq_mul]
      exact mul_pos hs (hy j)

lemma proj_zero {s : ℝ} (hs : 0 < s) (hh : ¬ ((∀ i, 0 < vec y i) ∧ s < 1)) :
    projected s y = 0 := by
  have h := mt (positive y hs).mp hh
  simp [projected,marked,B,h]

lemma proj_value (hk : 6 ≤ l+1) (he : Even (l+1)) (hy : ∀ i, 0 < vec y i)
    {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    projected s y = c y * (s^2 * p y s) := by
  have hh := (positive y hs).mpr ⟨hy,ht⟩
  have hprod : (∏ i, vec (s • vec y) i) =
      (s^(l+1) * ∏ i, vec y i) * (1-s) := by
    rw [Fin.prod_univ_castSucc,vec_last,vec_scaled]
    simp only [vec_cast,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hu := sub_pos.mpr ht
  unfold projected marked B
  simp only [vec_scaled,ite_eq_left hh,hprod,scaled_v y hk he hs]
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*s^2),c,p,pow_succ s l]
  have hp : 0 < ∏ i, vec y i := Finset.prod_pos fun i _ => hy i
  field_simp

lemma proj_indicator (hk : 6 ≤ l+1) (he : Even (l+1)) (hy : ∀ i, 0 < vec y i) :
    EqOn (fun s => projected s y)
      ((Ioc (1/2:ℝ) 1).indicator fun s => c y * (s^2 * p y s)) (Ioi 0) := by
  intro s hs
  change 0 < s at hs
  change projected s y = _
  rcases lt_or_ge s 1 with h|h
  · rw [proj_value y hk he hy hs h]
    by_cases hlo : 1/2 < s
    · rw [indicator_of_mem (show s ∈ Ioc (1/2:ℝ) 1 from ⟨hlo,h.le⟩)]
    · have hz : 1 ≤ z s := by
        apply le_of_mul_le_mul_left _ hs
        rw [z_eq hs]
        linarith
      rw [indicator_of_notMem (by exact fun h' => hlo h'.1 : s ∉ Ioc (1/2:ℝ) 1)]
      simp [p,T_out (vec y) hk hy (vec_sum y) (.inr hz)]
  · rw [proj_zero y hs (fun h' => not_lt_of_ge h h'.2)]
    rcases h.eq_or_lt with h|h
    · subst s
      have hz := T_odd (vec y) hk he 0
      rw [neg_zero] at hz
      have hh : T (vec y) 0 = 0 := by linarith
      rw [indicator_of_mem (by norm_num : (1:ℝ) ∈ Ioc (1/2:ℝ) 1)]
      simp [p,z,hh]
    · rw [indicator_of_notMem (show s ∉ Ioc (1/2:ℝ) 1 from fun h' => not_le.mpr h h'.2)]

end OTail.OA.AT

end
noncomputable section
namespace OTail.OA.AT
open RDelta RDelta.EF
open MeasureTheory Set Real Filter

variable {l : ℕ} (y : Fin l → ℝ)

lemma pos_half {s : ℝ} (hs : s ∈ Icc (1/2:ℝ) 1) : 0 < s :=
  lt_of_lt_of_le (by norm_num) hs.1

lemma p_cont : ContinuousOn (p y) (Icc (1/2:ℝ) 1) := by
  have hz : ContinuousOn z (Icc (1/2:ℝ) 1) :=
    (continuousOn_id.inv₀ fun _ h => (pos_half h).ne').sub continuousOn_const
  exact ((T_cont (vec y)).comp_continuousOn hz).abs.div continuousOn_id
    (fun _ h => (pos_half h).ne')

lemma p_sq :
    (∫ s in Ioc (1/2:ℝ) 1, p y s ^ 2) =
      ∫ t in Ioc (0:ℝ) 1, T (vec y) t ^ 2 := by
  have he : uIcc (1/2:ℝ) 1 = Icc (1/2:ℝ) 1 := uIcc_of_le (by norm_num)
  have hd : ∀ s ∈ uIcc (1/2:ℝ) 1, HasDerivAt z (-(s^2)⁻¹) s := by
    rw [he]
    exact fun s hs => (hasDerivAt_inv (pos_half hs).ne').sub_const 1
  have hc : ContinuousOn (fun s : ℝ => -(s^2)⁻¹) (uIcc (1/2:ℝ) 1) := by
    rw [he]
    exact ((continuousOn_id.pow 2).inv₀ (fun _ h => pow_ne_zero _ (pos_half h).ne')).neg
  have h := intervalIntegral.integral_comp_mul_deriv (f:=z) (f':=fun s => -(s^2)⁻¹)
    (g:=fun t => T (vec y) t ^ 2) hd hc ((T_cont (vec y)).pow 2)
  simp only [Function.comp_apply,mul_neg,intervalIntegral.integral_neg,
    show z (1/2) = 1 by norm_num [z],show z 1 = 0 by norm_num [z]] at h
  rw [intervalIntegral.integral_symm 0 1,neg_inj,intervalIntegral.integral_of_le
    (by norm_num : (1/2:ℝ) ≤ 1),intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] at h
  simpa only [p,mul_pow,inv_pow,sq_abs,div_eq_mul_inv] using h

lemma fourth :
    (∫ s in Ioc (1/2:ℝ) 1, (s^2)^2) = 31/160 := by
  simp only [← pow_mul]
  rw [← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1),integral_pow]
  norm_num

lemma mem_two {f : ℝ → ℝ} (hc : ContinuousOn f (Icc (1/2:ℝ) 1)) :
    MemLp f (ENNReal.ofReal 2) (volume.restrict (Ioc (1/2:ℝ) 1)) := by
  rw [ENNReal.ofReal_ofNat,memLp_two_iff_integrable_sq
    ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)]
  exact (hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma cs (hi : IntegrableOn (fun t => (T (vec y) t)^2) (Ioi (0:ℝ))) :
    (∫ s in Ioc (1/2:ℝ) 1, s^2 * p y s) ≤
      sqrt (31/160) * sqrt (∫ t in Ioi (0:ℝ), (T (vec y) t)^2) := by
  have hf : ContinuousOn (fun s : ℝ => s^2) (Icc (1/2:ℝ) 1) := by fun_prop
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (1/2:ℝ) 1)] p y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact div_nonneg (abs_nonneg _) (pos_half (Ioc_subset_Icc_self hs)).le
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun s => sq_nonneg s) hp (mem_two hf) (mem_two (p_cont y))
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow,fourth,p_sq] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  apply setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
  exact Eventually.of_forall fun _ h => h.1

end OTail.OA.AT

end
noncomputable section
namespace OTail.OA
open RDelta
open MeasureTheory Finset Real
open scoped Classical

lemma projectedBound {l : ℕ} (hk : 6 ≤ l+1) (he : Even (l+1)) (y : Fin l → ℝ)
    (hi : (∀ i, 0 < vec y i) → IntegrableOn (fun t => (T (vec y) t)^2) (Set.Ioi (0:ℝ))) :
    IntegrableOn (fun s => projected s y) (Set.Ioi (0:ℝ)) ∧
    (∫ s in Set.Ioi (0:ℝ), projected s y) ≤
      if ∀ i, 0 < vec y i then
        2 / (((l+2).factorial:ℝ) * ∏ i, vec y i) *
          (Real.sqrt (31/160) * Real.sqrt (∫ t in Set.Ioi (0:ℝ), (T (vec y) t)^2))
      else 0 := by
  by_cases hy : ∀ i, 0 < vec y i
  · have heq := AT.proj_indicator y hk he hy
    have hsub : Set.Ioc (1/2:ℝ) 1 ⊆ Set.Ioi (0:ℝ) := fun _ hs =>
      lt_trans (by norm_num : (0:ℝ) < 1/2) hs.1
    rw [ite_eq_left hy,integrableOn_congr_fun heq measurableSet_Ioi,
      setIntegral_congr_fun measurableSet_Ioi heq,setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right hsub,integral_const_mul]
    constructor
    · have hc : ContinuousOn (fun s => AT.c y * (s^2 * AT.p y s)) (Set.Icc (1/2:ℝ) 1) :=
        continuousOn_const.mul ((continuousOn_id.pow 2).mul (AT.p_cont y))
      exact ((integrable_indicator_iff measurableSet_Ioc).mpr
        (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).integrableOn
    · have hp : 0 < ∏ i, vec y i := prod_pos fun i _ => hy i
      exact mul_le_mul_of_nonneg_left (AT.cs y (hi hy)) (by unfold AT.c; positivity)
  · have heq : Set.EqOn (fun s => projected s y) (fun _ => (0:ℝ)) (Set.Ioi (0:ℝ)) :=
      fun _ hs => AT.proj_zero y hs (fun h => hy h.1)
    rw [ite_eq_right hy,integrableOn_congr_fun heq measurableSet_Ioi,
      setIntegral_congr_fun measurableSet_Ioi heq]
    simp

end OTail.OA

end

end OAProjectPart

section OAPricePart

noncomputable section
namespace OTail.OA
open MeasureTheory Real Filter
open scoped Classical

def price (k : ℕ) : ℝ := sqrt ((31/160) / (3 * π * (k.factorial:ℝ)^2))

lemma price_nn (k : ℕ) : 0 ≤ price k := sqrt_nonneg _

lemma cancel (k : ℕ) {m w z : ℝ} (hm : 0 < m) (hw : 0 < w) (hz : 0 ≤ z) :
    ((k:ℝ)+1) * (2 / (((k+1).factorial:ℝ) * m) *
      (sqrt (31/160) * sqrt (2/π * z))) =
    price k * (sqrt (w / m * 24) * sqrt ((w*m)⁻¹ * z)) := by
  have hf : 0 < (k.factorial:ℝ) := by positivity
  rw [price,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 31/160),
    Real.sq_sqrt (show 0 ≤ 2/π*z by positivity),
    Real.sq_sqrt (show 0 ≤ w/m*24 by positivity),
    Real.sq_sqrt (show 0 ≤ (w*m)⁻¹*z by positivity),
    Real.sq_sqrt (show 0 ≤ (31/160)/(3*π*(k.factorial:ℝ)^2) by positivity)]
  field_simp
  ring

lemma price_bound {l : ℕ} (hk : 6 ≤ l+1) (he : Even (l+1))
    {U : (Fin (l+1) → ℝ) → ℝ} (hw : okWeight U) (y : Fin l → ℝ) :
    (((l+1:ℕ):ℝ)+1) * radial marked y ≤ price (l+1) *
      (sqrt (radial (gp U) y) * sqrt (radial (sp U) y)) := by
  have h := (projectedBound hk he y (fun hy =>
    (RDelta.energyFT hk he (vec y) hy (vec_sum y)).1)).2
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ ((l+1:ℕ):ℝ)+1)).trans ?_
  by_cases hy : ∀ i, 0 < vec y i
  · rw [ite_eq_left hy,(RDelta.energyFT hk he _ hy (vec_sum y)).2,
      gp_formula hw hy,sp_formula hw hy]
    have hm : 0 < ∏ i, vec y i := Finset.prod_pos fun i _ => hy i
    apply le_of_eq
    refine cancel (l+1) hm (hw.2.1 _ hy) ?_
    exact integral_nonneg fun s => div_nonneg (Finset.prod_nonneg fun i _ => by positivity)
      (by positivity)
  · rw [ite_eq_right hy,mul_zero]
    exact mul_nonneg (price_nn _) (by positivity)

lemma sqrt_L2 {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    MemLp (fun x => sqrt (f x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable)).mpr
  simpa only [Real.sq_sqrt (hn _)] using hi

lemma cs_total {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hi : Integrable f μ) (hj : Integrable g μ) (hn : ∀ x, 0 ≤ f x) (hm : ∀ x, 0 ≤ g x) :
    Integrable (fun x => sqrt (f x) * sqrt (g x)) μ ∧
      (∫ x, sqrt (f x) * sqrt (g x) ∂μ) ≤ sqrt (∫ x, f x ∂μ) * sqrt (∫ x, g x ∂μ) := by
  have h := sqrt_L2 hi hn
  have h' := sqrt_L2 hj hm
  refine ⟨h.integrable_mul h',?_⟩
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) (f:=fun x => sqrt (f x))
    (g:=fun x => sqrt (g x)) Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ => sqrt_nonneg _) (Eventually.of_forall fun _ => sqrt_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact h) (by rw [ENNReal.ofReal_ofNat]; exact h')
  simpa only [Real.rpow_two,Real.sq_sqrt (hn _),Real.sq_sqrt (hm _),← Real.sqrt_eq_rpow] using hc

end OTail.OA
end

end OAPricePart

section OAPart

noncomputable section
namespace OTail
open MeasureTheory Real Filter
open scoped Classical
namespace OA

lemma marked_int {k : ℕ} (hi : Integrable (absolute k)) :
    Integrable (marked (k:=k)) := by
  apply hi.mono' (apMarked_measurable k).aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  change ‖(1-∑ i,y i) * B y‖ ≤ B y
  unfold B
  dsimp only
  split
  next hy =>
    have hh := hy (Fin.last k)
    rw [vec_last] at hh
    have h0 : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => by
      simpa using (hy i.castSucc).le
    have hprod := Finset.prod_pos (s:=Finset.univ) (fun i _ => hy i)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (sub_le_self _ h0)
  simp

lemma marked_zero {k : ℕ} (hk : 6 ≤ k) (y : Fin k → ℝ) (hy : (∑ i,y i) ≤ 0) :
    marked y = 0 := by
  have hn : ¬ ∀ i, 0 < vec y i := by
    intro hh
    have hk' : 0 < k := by omega
    have : Nonempty (Fin k) := ⟨⟨0,hk'⟩⟩
    exact not_lt.mpr hy (Finset.sum_pos (fun i _ => by simpa using hh i.castSucc)
      Finset.univ_nonempty)
  simp [marked,B,hn]

lemma bound {l : ℕ} (hk : 6 ≤ l+1) (he : Even (l+1)) {W : (Fin (l+1) → ℝ) → ℝ}
    (hw : okWeight W) (hi : Integrable (absolute (l+1))) :
    (∫ y, absolute (l+1) y) ≤ price (l+1) * (sqrt (∫ x, gp W x) * sqrt (∫ x, sp W x)) := by
  have hmi := marked_int hi
  obtain ⟨hri,hre⟩ := polar (apMarked_measurable (l+1)) hmi (marked_zero hk)
  obtain ⟨hgi,hge⟩ := gp_polar hw
  obtain ⟨hsi,hse⟩ := sp_polar hw
  obtain ⟨hci,hce⟩ := cs_total hgi hsi (radial_nn (gpPos hw)) (radial_nn (spPos hw))
  change (∫ y : Fin (l+1) → ℝ, B y) ≤ _
  rw [(symmetry hk hmi).2,← hre,← integral_const_mul]
  refine (integral_mono (hri.const_mul _) (hci.const_mul (price (l+1)))
    (price_bound hk he hw)).trans ?_
  rw [integral_const_mul,← hge,← hse]
  exact mul_le_mul_of_nonneg_left hce (price_nn _)

end OA

theorem weighted : WeightedBound := by
  intro k hk he W hw
  by_cases hi : Integrable (absolute k)
  · cases k with
    | zero => omega
    | succ l =>
      have hg := integral_nonneg (μ:=volume) (OA.gpPos hw)
      have hs := integral_nonneg (μ:=volume) (OA.spPos hw)
      refine (OA.bound (by omega) he hw hi).trans_eq ?_
      rw [OA.price,← Real.sqrt_mul hg,← Real.sqrt_mul' (hy := mul_nonneg hg hs),← mul_assoc _ _ (∫ x, sp W x)]
  · rw [integral_undef hi]
    exact Real.sqrt_nonneg _

end OTail
end

end OAPart
