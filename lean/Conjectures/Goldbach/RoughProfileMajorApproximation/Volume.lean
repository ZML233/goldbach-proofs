import Conjectures.Goldbach.RoughProfileMajorApproximation.Weights
import Conjectures.Goldbach.RoughTwoThreeSimplexMasses

/-! # Evaluation and truncation of the four simplex integrals -/

section RPMassPlanePart

/- The planar Fubini computation follows the big-coordinate decomposition in
   Conjectures.Goldbach.RoughTwoThreeSimplexMasses (wquietshadow). -/
open MeasureTheory Filter Topology Finset Real
open scoped Classical BigOperators
noncomputable section
namespace RPM
namespace MP

abbrev Pt := ℝ × ℝ

def z (p : Pt) := 1 - p.1 - p.2
def tri (p : Pt) : Prop := 0 < p.1 ∧ 0 < p.2 ∧ 0 < z p
def cutTri (p : Pt) : Prop := a₀ ≤ p.1 ∧ a₀ ≤ p.2 ∧ a₀ ≤ z p

def box := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1

lemma tri_box {p : Pt} (h : tri p) : p ∈ box := by
  rcases h with ⟨hx,hy,hz⟩
  unfold z at hz
  exact ⟨⟨hx.le,by linarith⟩,⟨hy.le,by linarith⟩⟩

lemma cut_tri {p : Pt} (h : cutTri p) : tri p := by
  have ha : 0 < a₀ := by norm_num [a₀]
  exact ⟨ha.trans_le h.1,ha.trans_le h.2.1,ha.trans_le h.2.2⟩

lemma bounded_int {f : Pt → ℝ} (hf : Measurable f) {M : ℝ} (_hM : 0 ≤ M)
    (hb : ∀ p, 0 ≤ f p ∧ f p ≤ M) (hs : ∀ p, p ∉ box → f p = 0) : Integrable f := by
  have hm : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hfin : volume box ≠ ⊤ := by
    unfold box
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Icc_lt_top.ne measure_Icc_lt_top.ne
  have hi : Integrable (box.indicator (fun _ : Pt => M)) :=
    (integrableOn_const (hs := hfin)).integrable_indicator hm
  refine hi.mono' hf.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ box
  · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (hb p).1]
    exact (hb p).2
  · rw [Set.indicator_of_notMem hp, hs p hp, norm_zero]

def bx (p : Pt) : ℝ := if tri p ∧ 1/2 ≤ p.1 then 4/(3*p.1) else 0
def byy (p : Pt) : ℝ := if tri p ∧ 1/2 ≤ p.2 then 4/(3*p.2) else 0
def bz (p : Pt) : ℝ := if tri p ∧ 1/2 ≤ z p then 4/(3*z p) else 0
def big (p : Pt) : ℝ := bx p + byy p + bz p

lemma z_meas : Measurable z := by unfold z; fun_prop
lemma tri_meas : MeasurableSet {p : Pt | tri p} := by
  unfold tri
  simp only [Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_const z_meas))

lemma bx_int : Integrable bx := by
  apply bounded_int (M:=8/3)
  · unfold bx
    apply Measurable.ite
    · exact tri_meas.inter (measurableSet_le measurable_const measurable_fst)
    · fun_prop
    · exact measurable_const
  · norm_num
  · intro p
    unfold bx
    split_ifs with h
    · have hp : 0 < p.1 := h.1.1
      refine ⟨by positivity, ?_⟩
      apply (div_le_iff₀ (by positivity : 0 < 3*p.1)).2
      linarith [h.2]
    · norm_num
  · intro p hp
    unfold bx
    exact ite_eq_right (fun h => hp (tri_box h.1))

lemma byy_int : Integrable byy := by
  apply bounded_int (M:=8/3)
  · unfold byy
    apply Measurable.ite
    · exact tri_meas.inter (measurableSet_le measurable_const measurable_snd)
    · fun_prop
    · exact measurable_const
  · norm_num
  · intro p
    unfold byy
    split_ifs with h
    · have hp : 0 < p.2 := h.1.2.1
      refine ⟨by positivity, ?_⟩
      apply (div_le_iff₀ (by positivity : 0 < 3*p.2)).2
      linarith [h.2]
    · norm_num
  · intro p hp
    unfold byy
    exact ite_eq_right (fun h => hp (tri_box h.1))

lemma bz_int : Integrable bz := by
  apply bounded_int (M:=8/3)
  · unfold bz
    apply Measurable.ite
    · exact tri_meas.inter (measurableSet_le measurable_const z_meas)
    · unfold z; fun_prop
    · exact measurable_const
  · norm_num
  · intro p
    unfold bz
    split_ifs with h
    · have hp : 0 < z p := h.1.2.2
      refine ⟨by positivity, ?_⟩
      apply (div_le_iff₀ (by positivity : 0 < 3*z p)).2
      linarith [h.2]
    · norm_num
  · intro p hp
    unfold bz
    exact ite_eq_right (fun h => hp (tri_box h.1))

lemma big_int : Integrable big := (bx_int.add byy_int).add bz_int

lemma bx_mass : (∫ p, bx p) = 4/3*(log 2-1/2) := by
  rw [Measure.volume_eq_prod, integral_prod bx (by rw [← Measure.volume_eq_prod]; exact bx_int)]
  have hinner (x : ℝ) : (∫ y : ℝ, bx (x,y)) =
      if x ∈ Set.Ico (1/2:ℝ) 1 then 4/3*(1/x-1) else 0 := by
    by_cases hx : x ∈ Set.Ico (1/2:ℝ) 1
    · rw [ite_eq_left hx]
      have heq : (fun y : ℝ => bx (x,y)) = (Set.Ioo 0 (1-x)).indicator (fun _ => 4/(3*x)) := by
        ext y
        have hh : (tri (x,y) ∧ 1/2 ≤ x) ↔ y ∈ Set.Ioo 0 (1-x) := by
          unfold tri z
          simp only [Set.mem_Ioo]
          constructor
          · rintro ⟨⟨_,hy,hz⟩,_⟩; exact ⟨hy,by linarith⟩
          · rintro ⟨hy,hz⟩; exact ⟨⟨by linarith [hx.1],hy,by linarith⟩,hx.1⟩
        simp only [bx,Set.indicator,hh]
      rw [heq, integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,Measure.real_def,
        Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith [hx.2])]
      field_simp [show x ≠ 0 by linarith [hx.1]]
      ring
    · rw [ite_eq_right hx]
      have h0 : ∀ y : ℝ, bx (x,y) = 0 := by
        intro y; unfold bx
        apply ite_eq_right
        intro h
        exact hx ⟨h.2,by unfold tri z at h; linarith [h.1.2.1,h.1.2.2]⟩
      simp [h0]
  simp_rw [hinner]
  have heq : (fun x : ℝ => if x ∈ Set.Ico (1/2:ℝ) 1 then 4/3*(1/x-1) else 0) =
      (Set.Ico (1/2:ℝ) 1).indicator (fun x => 4/3*(1/x-1)) := by
    ext x; simp [Set.indicator]
  rw [heq]
  rw [integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hd : ∀ x ∈ Set.uIcc (1/2:ℝ) 1,
      HasDerivAt (fun t : ℝ => 4/3*(log t-t)) (4/3*(1/x-1)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simpa [one_div] using (((Real.hasDerivAt_log (show x ≠ 0 by linarith [hx.1])).sub
      (hasDerivAt_id' x)).const_mul (4/3:ℝ))
  have hi : IntervalIntegrable (fun x : ℝ => 4/3*(1/x-1)) volume (1/2) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    exact continuousOn_const.mul ((continuousOn_const.div continuousOn_id (fun x hx => by dsimp; linarith [hx.1])).sub continuousOn_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, log_one,
    show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,log_inv]
  ring

lemma byy_mass : (∫ p, byy p) = ∫ p, bx p := by
  rw [Measure.volume_eq_prod, integral_prod_symm byy (by rw [← Measure.volume_eq_prod]; exact byy_int),
    integral_prod bx (by rw [← Measure.volume_eq_prod]; exact bx_int)]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  have heq : (tri (y,x) ∧ 1/2 ≤ x) ↔ (tri (x,y) ∧ 1/2 ≤ x) := by
    unfold tri z
    constructor <;> rintro ⟨⟨hu,hv,hw⟩,ht⟩ <;> exact ⟨⟨hv,hu,by linarith⟩,ht⟩
  simp only [byy,bx,heq]

lemma bz_mass : (∫ p, bz p) = ∫ p, bx p := by
  rw [Measure.volume_eq_prod, integral_prod_symm bz (by rw [← Measure.volume_eq_prod]; exact bz_int),
    integral_prod_symm bx (by rw [← Measure.volume_eq_prod]; exact bx_int)]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  rw [← integral_sub_left_eq_self (fun x : ℝ => bz (x,y)) volume (1-y)]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hz : z (1-y-x,y) = x := by unfold z; ring
  have heq : (tri (1-y-x,y) ∧ 1/2 ≤ x) ↔ (tri (x,y) ∧ 1/2 ≤ x) := by
    unfold tri
    rw [hz]
    unfold z
    constructor <;> rintro ⟨⟨hu,hv,hw⟩,ht⟩ <;> exact ⟨⟨by linarith,hv,by linarith⟩,ht⟩
  simp only [bz,bx,hz,heq]

lemma big_mass : (∫ p, big p) = 4*log 2-2 := by
  unfold big
  erw [integral_add (bx_int.add byy_int) bz_int,integral_add bx_int byy_int]
  rw [byy_mass,bz_mass,bx_mass]
  ring

end MP
end RPM
end

end RPMassPlanePart

section RPMassAlgebraPart

open MeasureTheory Filter Topology Finset Real
open scoped Classical BigOperators
noncomputable section
namespace RPM
namespace MP

def w3 (a b c : ℝ) : ℝ :=
  1 - (max (1-2*a) 0)^2 - (max (1-2*b) 0)^2 - (max (1-2*c) 0)^2 +
    (max (2*c-1) 0)^2 + (max (2*a-1) 0)^2 + (max (2*b-1) 0)^2

lemma lift0 (y : Fin 2 → ℝ) : lift 2 y 0 = y 0 := by simp [lift]
lemma lift1 (y : Fin 2 → ℝ) : lift 2 y 1 = y 1 := by simp [lift]
lemma lift2 (y : Fin 2 → ℝ) : lift 2 y 2 = z (y 0,y 1) := by
  simp [lift, z, Fin.sum_univ_two]; ring

lemma v3 (y : Fin 2 → ℝ) : v (lift 2 y) = w3 (y 0) (y 1) (z (y 0,y 1)) := by
  let a := y 0
  let b := y 1
  let c := z (a,b)
  have hs : a+b+c=1 := by unfold c z; ring
  unfold v
  have hpow : (Finset.univ : Finset (Fin 3)).powerset =
      {∅, {0}, {1}, {2}, {0,1}, {1,2}, {0,2}, {0,1,2}} := by decide
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hcards : ({0,1}:Finset (Fin 3)).card = 2 ∧ ({1,2}:Finset (Fin 3)).card = 2 ∧
      ({0,2}:Finset (Fin 3)).card = 2 ∧ ({0,1,2}:Finset (Fin 3)).card = 3 := by decide
  simp only [Finset.card_empty,Finset.sum_empty,Finset.card_singleton,Finset.sum_singleton,
    hcards.1,hcards.2.1,hcards.2.2.1,hcards.2.2.2,lift0,lift1,lift2]
  change _ = w3 a b c
  have h1 : 1-2*(a+b)=2*c-1 := by linarith
  have h2 : 1-2*(b+c)=2*a-1 := by linarith
  have h3 : 1-2*(a+c)=2*b-1 := by linarith
  have h4 : ∑ i ∈ ({0,1,2}:Finset (Fin 3)), lift 2 y i = 1 := by
    rw [Finset.sum_insert (by decide : (0:Fin 3) ∉ ({1,2}:Finset (Fin 3))),
      Finset.sum_pair (by decide : (1:Fin 3) ≠ 2),lift0,lift1,lift2]
    linarith
  simp only [← show a = y 0 from rfl, ← show b = y 1 from rfl, ← show c = z (a,b) from rfl]
  rw [h1,h2,h3,h4]
  unfold w3
  norm_num
  ring

lemma w3_x {a b c : ℝ} (ha : 1/2 ≤ a) (hb : 0 < b) (hc : 0 < c) (hs : a+b+c=1) :
    w3 a b c = 8*b*c := by
  unfold w3
  rw [max_eq_right (by linarith : 1-2*a ≤ 0),max_eq_left (by linarith : 0 ≤ 1-2*b),
    max_eq_left (by linarith : 0 ≤ 1-2*c),max_eq_right (by linarith : 2*c-1 ≤ 0),
    max_eq_left (by linarith : 0 ≤ 2*a-1),max_eq_right (by linarith : 2*b-1 ≤ 0)]
  rw [show a = 1-b-c by linarith]
  ring

lemma w3_swap (a b c : ℝ) : w3 a b c = w3 b a c := by unfold w3; ring
lemma w3_rotate (a b c : ℝ) : w3 a b c = w3 c a b := by unfold w3; ring

lemma w3_small {a b c : ℝ} (ha : a ≤ 1/2) (hb : b ≤ 1/2) (hc : c ≤ 1/2) :
    w3 a b c = 2-4*(a^2+b^2+c^2) ↔ a+b+c=1 := by
  unfold w3
  rw [max_eq_left (by linarith : 0 ≤ 1-2*a),max_eq_left (by linarith : 0 ≤ 1-2*b),
    max_eq_left (by linarith : 0 ≤ 1-2*c),max_eq_right (by linarith : 2*c-1 ≤ 0),
    max_eq_right (by linarith : 2*a-1 ≤ 0),max_eq_right (by linarith : 2*b-1 ≤ 0)]
  constructor <;> intro h <;> nlinarith

-- The uncut density in the approved two/three-factor mass calculation.
def full (p : Pt) : ℝ := if tri p then max (w3 p.1 p.2 (z p)) 0 / (6*p.1*p.2*z p) else 0

def cut (f : Pt → ℝ) (p : Pt) : ℝ := if cutTri p then f p else 0

lemma full_ge (p : Pt) : 0 ≤ full p := by
  unfold full
  split_ifs with h
  · have hx := h.1; have hy := h.2.1; have hz := h.2.2
    positivity
  · exact le_rfl

lemma big_eq_full {p : Pt} (ht : tri p) (hb : 1/2 ≤ p.1 ∨ 1/2 ≤ p.2 ∨ 1/2 ≤ z p) : big p = full p := by
  have hx := ht.1; have hy := ht.2.1; have hz := ht.2.2
  have hs : p.1+p.2+z p=1 := by unfold z; ring
  unfold big bx byy bz full
  rcases hb with h | h | h
  · rw [ite_eq_left ⟨ht,h⟩,ite_eq_right (show ¬ (tri p ∧ 1/2 ≤ p.2) by intro h'; linarith [h'.2]),
      ite_eq_right (show ¬ (tri p ∧ 1/2 ≤ z p) by intro h'; linarith [h'.2]),ite_eq_left ht,
      w3_x h hy hz hs, max_eq_left (by positivity)]
    field_simp
    ring
  · rw [ite_eq_right (show ¬ (tri p ∧ 1/2 ≤ p.1) by intro h'; linarith [h'.2]),ite_eq_left ⟨ht,h⟩,
      ite_eq_right (show ¬ (tri p ∧ 1/2 ≤ z p) by intro h'; linarith [h'.2]),ite_eq_left ht,
      w3_swap, w3_x h hx hz (by linarith),max_eq_left (by positivity)]
    field_simp
    ring
  · rw [ite_eq_right (show ¬ (tri p ∧ 1/2 ≤ p.1) by intro h'; linarith [h'.2]),
      ite_eq_right (show ¬ (tri p ∧ 1/2 ≤ p.2) by intro h'; linarith [h'.2]),ite_eq_left ⟨ht,h⟩,
      ite_eq_left ht,w3_rotate,w3_x h hx hy (by linarith),max_eq_left (by positivity)]
    field_simp
    ring

lemma big_zero {p : Pt} (h : ¬ (1/2 ≤ p.1 ∨ 1/2 ≤ p.2 ∨ 1/2 ≤ z p)) : big p = 0 := by
  unfold big bx byy bz
  rw [ite_eq_right (fun h' => h (Or.inl h'.2)),ite_eq_right (fun h' => h (Or.inr (Or.inl h'.2))),
    ite_eq_right (fun h' => h (Or.inr (Or.inr h'.2)))]
  norm_num

lemma big_off {p : Pt} (h : ¬ tri p) : big p = 0 := by simp [big,bx,byy,bz,h]

lemma big_le_full (p : Pt) : 0 ≤ big p ∧ big p ≤ full p := by
  by_cases ht : tri p
  · by_cases hb : 1/2 ≤ p.1 ∨ 1/2 ≤ p.2 ∨ 1/2 ≤ z p
    · rw [big_eq_full ht hb]; exact ⟨full_ge _,le_rfl⟩
    · rw [big_zero hb]; exact ⟨le_rfl,full_ge _⟩
  · rw [big_off ht]; exact ⟨le_rfl,full_ge _⟩

private lemma small_num {a b c : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ha' : a ≤ 1/2) (hb' : b ≤ 1/2) (hc' : c ≤ 1/2) (hs : a+b+c=1) : 1-2*a ≤ 8*b*c := by
  rcases le_total b c with h | h
  · have hc4 : 1/4 ≤ c := by linarith
    nlinarith [mul_nonneg hb (show 0 ≤ 4*c-1 by linarith)]
  · have hb4 : 1/4 ≤ b := by linarith
    nlinarith [mul_nonneg hc (show 0 ≤ 4*b-1 by linarith)]

lemma full_bd (p : Pt) : full p ≤ 8 := by
  by_cases ht : tri p
  · have hx := ht.1; have hy := ht.2.1; have hz := ht.2.2
    have hs : p.1+p.2+z p=1 := by unfold z; ring
    by_cases hb : 1/2 ≤ p.1 ∨ 1/2 ≤ p.2 ∨ 1/2 ≤ z p
    · rw [← big_eq_full ht hb]
      unfold big bx byy bz
      split_ifs <;> norm_num <;> try linarith
      all_goals apply (div_le_iff₀ (by positivity)).2; linarith
    · push Not at hb
      unfold full
      rw [ite_eq_left ht, (w3_small hb.1.le hb.2.1.le hb.2.2.le).2 hs]
      have h1 := small_num hx.le hy.le hz.le hb.1.le hb.2.1.le hb.2.2.le hs
      have h2 := small_num hy.le hx.le hz.le hb.2.1.le hb.1.le hb.2.2.le (by linarith)
      have h3 := small_num hz.le hx.le hy.le hb.2.2.le hb.1.le hb.2.1.le (by linarith)
      apply (div_le_iff₀ (by positivity : 0 < 6*p.1*p.2*z p)).2
      apply max_le
      · nlinarith [mul_le_mul_of_nonneg_left h1 hx.le, mul_le_mul_of_nonneg_left h2 hy.le,
          mul_le_mul_of_nonneg_left h3 hz.le]
      · positivity
  · simp [full,ht]

lemma full_meas : Measurable full := by
  unfold full
  apply Measurable.ite tri_meas
  · unfold w3 z; fun_prop
  · exact measurable_const

lemma full_int : Integrable full := bounded_int full_meas (by norm_num)
  (fun p => ⟨full_ge p,full_bd p⟩) (fun p hp => by simp [full,show ¬ tri p from fun h => hp (tri_box h)])

end MP
end RPM
end

end RPMassAlgebraPart

section RPMassLossPart

open MeasureTheory Filter Topology Finset Real
open scoped Classical BigOperators
noncomputable section
namespace RPM
namespace MP

def sx (p : Pt) : ℝ := if tri p ∧ p.1 ≤ a₀ then 8 else 0
def sy (p : Pt) : ℝ := if tri p ∧ p.2 ≤ a₀ then 8 else 0
def sz (p : Pt) : ℝ := if tri p ∧ z p ≤ a₀ then 8 else 0
def loss (p : Pt) := sx p + sy p + sz p

lemma sx_int : Integrable sx := by
  apply bounded_int (M:=8)
  · exact Measurable.ite (tri_meas.inter (measurableSet_le measurable_fst measurable_const)) measurable_const measurable_const
  · norm_num
  · intro p; unfold sx; split_ifs <;> norm_num
  · intro p hp; exact ite_eq_right (fun h => hp (tri_box h.1))
lemma sy_int : Integrable sy := by
  apply bounded_int (M:=8)
  · exact Measurable.ite (tri_meas.inter (measurableSet_le measurable_snd measurable_const)) measurable_const measurable_const
  · norm_num
  · intro p; unfold sy; split_ifs <;> norm_num
  · intro p hp; exact ite_eq_right (fun h => hp (tri_box h.1))
lemma sz_int : Integrable sz := by
  apply bounded_int (M:=8)
  · exact Measurable.ite (tri_meas.inter (measurableSet_le z_meas measurable_const)) measurable_const measurable_const
  · norm_num
  · intro p; unfold sz; split_ifs <;> norm_num
  · intro p hp; exact ite_eq_right (fun h => hp (tri_box h.1))
lemma loss_int : Integrable loss := (sx_int.add sy_int).add sz_int

lemma sx_mass : (∫ p, sx p) ≤ 8*a₀ := by
  let Q : Set Pt := Set.Icc 0 a₀ ×ˢ Set.Icc 0 1
  have hQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hvol : volume Q = ENNReal.ofReal a₀ := by
    unfold Q
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,Real.volume_Icc]
    norm_num
  have hint : Integrable (Q.indicator (fun _ => (8:ℝ))) :=
    (integrableOn_const (hs := by rw [hvol]; exact ENNReal.ofReal_ne_top)).integrable_indicator hQ
  calc
    _ ≤ ∫ p, Q.indicator (fun _ => (8:ℝ)) p := by
      apply integral_mono sx_int hint
      intro p
      unfold sx
      by_cases h : tri p ∧ p.1 ≤ a₀
      · rw [ite_eq_left h, Set.indicator_of_mem (show p ∈ Q from
          ⟨⟨h.1.1.le,h.2⟩,(tri_box h.1).2⟩)]
      · rw [ite_eq_right h]
        exact Set.indicator_nonneg (fun _ _ => by norm_num) _
    _ = 8*a₀ := by
      rw [integral_indicator hQ,setIntegral_const,smul_eq_mul,Measure.real_def,hvol,
        ENNReal.toReal_ofReal (by norm_num [a₀])]
      ring

lemma sy_mass : (∫ p, sy p) = ∫ p, sx p := by
  rw [Measure.volume_eq_prod,integral_prod_symm sy (by rw [← Measure.volume_eq_prod]; exact sy_int),
    integral_prod sx (by rw [← Measure.volume_eq_prod]; exact sx_int)]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  have heq : (tri (y,x) ∧ x ≤ a₀) ↔ (tri (x,y) ∧ x ≤ a₀) := by
    unfold tri z
    constructor <;> rintro ⟨⟨hu,hv,hw⟩,ht⟩ <;> exact ⟨⟨hv,hu,by linarith⟩,ht⟩
  simp only [sy,sx,heq]

lemma sz_mass : (∫ p, sz p) = ∫ p, sx p := by
  rw [Measure.volume_eq_prod,integral_prod_symm sz (by rw [← Measure.volume_eq_prod]; exact sz_int),
    integral_prod_symm sx (by rw [← Measure.volume_eq_prod]; exact sx_int)]
  apply integral_congr_ae (Eventually.of_forall fun y => ?_)
  rw [← integral_sub_left_eq_self (fun x : ℝ => sz (x,y)) volume (1-y)]
  apply integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hz : z (1-y-x,y) = x := by unfold z; ring
  have heq : (tri (1-y-x,y) ∧ x ≤ a₀) ↔ (tri (x,y) ∧ x ≤ a₀) := by
    unfold tri
    rw [hz]
    unfold z
    constructor <;> rintro ⟨⟨hu,hv,hw⟩,ht⟩ <;> exact ⟨⟨by linarith,hv,by linarith⟩,ht⟩
  simp only [sz,sx,hz,heq]

lemma loss_mass : (∫ p, loss p) ≤ 24*a₀ := by
  unfold loss
  erw [integral_add (sx_int.add sy_int) sz_int,integral_add sx_int sy_int]
  rw [sy_mass,sz_mass]
  linarith [sx_mass]

lemma cut_meas : MeasurableSet {p : Pt | cutTri p} := by
  unfold cutTri
  simp only [Set.ofPred_and]
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter (measurableSet_le measurable_const z_meas))

lemma cut_int {f : Pt → ℝ} (hf : Integrable f) : Integrable (cut f) := by
  have heq : cut f = ({p : Pt | cutTri p}).indicator f := by ext p; rfl
  rw [heq]
  exact hf.indicator cut_meas

lemma cut_mono {f : Pt → ℝ} (hf : ∀ p, 0 ≤ f p) (p : Pt) : cut f p ≤ f p := by
  unfold cut
  split_ifs
  · exact le_rfl
  · exact hf _

lemma cut_lower {f : Pt → ℝ} (hf : ∀ p, 0 ≤ f p ∧ f p ≤ full p) (p : Pt) :
    f p ≤ cut f p + loss p := by
  have hnn : 0 ≤ sx p ∧ 0 ≤ sy p ∧ 0 ≤ sz p := by
    unfold sx sy sz
    repeat' constructor <;> split_ifs <;> norm_num
  by_cases h : cutTri p
  · unfold cut loss
    rw [ite_eq_left h]
    linarith [hnn.1,hnn.2.1,hnn.2.2]
  · unfold cut
    rw [ite_eq_right h,zero_add]
    by_cases ht : tri p
    · have h1 := (hf p).2.trans (full_bd p)
      unfold cutTri at h
      push Not at h
      unfold loss
      by_cases hx : p.1 ≤ a₀
      · rw [sx,ite_eq_left ⟨ht,hx⟩]
        linarith [hnn.2.1,hnn.2.2]
      · by_cases hy : p.2 ≤ a₀
        · rw [sy,ite_eq_left ⟨ht,hy⟩]
          linarith [hnn.1,hnn.2.2]
        · have hz : z p ≤ a₀ := (h (le_of_lt (lt_of_not_ge hx)) (le_of_lt (lt_of_not_ge hy))).le
          rw [sz,ite_eq_left ⟨ht,hz⟩]
          linarith [hnn.1,hnn.2.1]
    · have hf0 : f p ≤ 0 := by simpa [full,ht] using (hf p).2
      unfold loss
      linarith [hnn.1,hnn.2.1,hnn.2.2]

lemma cut_bounds {f : Pt → ℝ} (hi : Integrable f) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ full p) :
    (∫ p, f p) - 24*a₀ ≤ ∫ p, cut f p ∧ (∫ p, cut f p) ≤ ∫ p, f p := by
  have hc := cut_int hi
  refine ⟨?_,integral_mono hc hi (cut_mono fun p => (hf p).1)⟩
  have hm := integral_mono hi (hc.add loss_int) (cut_lower hf)
  erw [integral_add hc loss_int] at hm
  linarith [loss_mass]

end MP
end RPM
end

end RPMassLossPart

section RPMassTriplePart

open MeasureTheory Filter Topology Finset Real
open scoped Classical BigOperators
noncomputable section
namespace RPM
namespace MP

lemma cut_lift (y : Fin 2 → ℝ) : (∀ j, a₀ ≤ lift 2 y j) ↔ cutTri (y 0,y 1) := by
  constructor
  · intro h
    exact ⟨by simpa only [lift0] using h 0,by simpa only [lift1] using h 1,by simpa only [lift2] using h 2⟩
  · intro h j
    fin_cases j
    · change _ ≤ lift 2 y 0; rw [lift0]; exact h.1
    · change _ ≤ lift 2 y 1; rw [lift1]; exact h.2.1
    · change _ ≤ lift 2 y 2; rw [lift2]; exact h.2.2

lemma big_lift (y : Fin 2 → ℝ) : (∃ j, 1/2 ≤ lift 2 y j) ↔
    (1/2 ≤ y 0 ∨ 1/2 ≤ y 1 ∨ 1/2 ≤ z (y 0,y 1)) := by
  constructor
  · rintro ⟨j,hj⟩
    fin_cases j
    · change _ ≤ lift 2 y 0 at hj; rw [lift0] at hj; exact Or.inl hj
    · change _ ≤ lift 2 y 1 at hj; rw [lift1] at hj; exact Or.inr (Or.inl hj)
    · change _ ≤ lift 2 y 2 at hj; rw [lift2] at hj; exact Or.inr (Or.inr hj)
  · rintro (h|h|h)
    · exact ⟨0,by simpa only [lift0] using h⟩
    · exact ⟨1,by simpa only [lift1] using h⟩
    · exact ⟨2,by simpa only [lift2] using h⟩

lemma pos_lift (y : Fin 2 → ℝ) : (∀ j, 0 < lift 2 y j) ↔ tri (y 0,y 1) := by
  constructor
  · intro h
    exact ⟨by simpa only [lift0] using h 0,by simpa only [lift1] using h 1,by simpa only [lift2] using h 2⟩
  · intro h j
    fin_cases j
    · change _ < lift 2 y 0; rw [lift0]; exact h.1
    · change _ < lift 2 y 1; rw [lift1]; exact h.2.1
    · change _ < lift 2 y 2; rw [lift2]; exact h.2.2

lemma denom_lift (y : Fin 2 → ℝ) :
    ((3:ℕ).factorial:ℝ) * (∏ j, lift 2 y j) = 6*y 0*y 1*z (y 0,y 1) := by
  rw [Fin.prod_univ_three,lift0,lift1,lift2]
  norm_num [Nat.factorial]
  ring

lemma density_one (y : Fin 2 → ℝ) : density 2 1 y = cut big (y 0,y 1) := by
  unfold density shape cut
  simp only [Nat.reduceAdd, show (1:ℕ) ≠ 3 by decide, show (1:ℕ) ≠ 0 by decide,
    false_or, true_iff, ite_false, cut_lift,big_lift,denom_lift,v3]
  by_cases hc : cutTri (y 0,y 1)
  · rw [ite_eq_left hc,ite_eq_left hc]
    have ht := cut_tri hc
    by_cases hb : 1/2 ≤ y 0 ∨ 1/2 ≤ y 1 ∨ 1/2 ≤ z (y 0,y 1)
    · rw [ite_eq_left hb,big_eq_full ht hb,full,ite_eq_left ht]
    · rw [ite_eq_right hb,big_zero hb,zero_div]
  · rw [ite_eq_right hc,ite_eq_right hc,zero_div]

lemma density_two (y : Fin 2 → ℝ) : density 2 2 y = cut (full-big) (y 0,y 1) := by
  unfold density shape cut
  simp only [Nat.reduceAdd, show (2:ℕ) ≠ 3 by decide, show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide,
    false_or, false_iff, ite_false, cut_lift,big_lift,denom_lift,v3]
  by_cases hc : cutTri (y 0,y 1)
  · rw [ite_eq_left hc,ite_eq_left hc]
    have ht := cut_tri hc
    by_cases hb : 1/2 ≤ y 0 ∨ 1/2 ≤ y 1 ∨ 1/2 ≤ z (y 0,y 1)
    · simp only [hb,not_true_eq_false,ite_false,zero_div,Pi.sub_apply,big_eq_full ht hb,sub_self]
    · simp only [hb,not_false_eq_true,ite_true,Pi.sub_apply,big_zero (p:=(y 0,y 1)) hb,sub_zero,full,ht,ite_true]
  · rw [ite_eq_right hc,ite_eq_right hc,zero_div]

lemma plane_integral (f : Pt → ℝ) : (∫ y : Fin 2 → ℝ, f (y 0,y 1)) = ∫ p, f p := by
  change (∫ y, f ((MeasurableEquiv.finTwoArrow (α:=ℝ)) y)) = _
  exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).integral_comp' (g:=f)

lemma full_mass : (∫ p, full p) = 4*log 2 - π^2/6 := by
  have ht := Conjectures.Goldbach.RoughTwoThreeSimplexMasses
  dsimp only at ht
  have h := ht.2.2.2.1
  change (∫ y : Fin 2 → ℝ, if ∀ i, 0 < lift 2 y i then
    max (v (lift 2 y)) 0 / (((3:ℕ).factorial:ℝ)*(∏ i, lift 2 y i)) else 0) = _ at h
  simp only [pos_lift,v3,denom_lift] at h
  change (∫ y : Fin 2 → ℝ, full (y 0,y 1)) = _ at h
  rwa [plane_integral] at h

end MP

lemma b1 : 0.7725 ≤ mass 2 1 ∧ mass 2 1 ≤ 3 := by
  unfold mass
  simp_rw [MP.density_one]
  rw [MP.plane_integral]
  have h := MP.cut_bounds MP.big_int MP.big_le_full
  rw [MP.big_mass] at h
  have hlogl := Real.log_two_gt_d9
  have hlogu := Real.log_two_lt_d9
  unfold a₀ at h
  constructor <;> linarith [h.1,h.2]

lemma b2 : 0.355 ≤ mass 2 2 ∧ mass 2 2 ≤ 3 := by
  unfold mass
  simp_rw [MP.density_two]
  rw [MP.plane_integral]
  have h := MP.cut_bounds (MP.full_int.sub MP.big_int) (fun p =>
    ⟨sub_nonneg.mpr (MP.big_le_full p).2, sub_le_self _ (MP.big_le_full p).1⟩)
  erw [integral_sub MP.full_int MP.big_int] at h
  rw [MP.full_mass,MP.big_mass] at h
  have hpil := Real.pi_gt_d6
  have hpiu := Real.pi_lt_d6
  unfold a₀ at h
  constructor <;> nlinarith [h.1,h.2,Real.pi_pos]

end RPM
end

end RPMassTriplePart

section RPMassPairPart

open MeasureTheory Filter Topology Finset Real
open scoped Classical BigOperators
noncomputable section
namespace RPM
namespace MPair

lemma lift0 (y : Fin 1 → ℝ) : lift 1 y 0 = y 0 := by simp [lift]
lemma lift1 (y : Fin 1 → ℝ) : lift 1 y 1 = 1-y 0 := by simp [lift]

lemma pair_cut (y : Fin 1 → ℝ) : (∀ j, a₀ ≤ lift 1 y j) ↔ y 0 ∈ Set.Icc a₀ (1-a₀) := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    rw [lift0] at h0; rw [lift1] at h1
    exact ⟨h0,by linarith⟩
  · intro h j
    fin_cases j
    · change _ ≤ lift 1 y 0; rw [lift0]; exact h.1
    · change _ ≤ lift 1 y 1; rw [lift1]; linarith [h.2]

lemma v2 (y : Fin 1 → ℝ) (_h0 : 0 ≤ y 0) (_h1 : y 0 ≤ 1) : v (lift 1 y) = 4*y 0*(1-y 0) := by
  unfold v
  have hpow : (Finset.univ : Finset (Fin 2)).powerset = {∅,{0},{1},{0,1}} := by decide
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hcard : ({0,1}:Finset (Fin 2)).card=2 := by decide
  simp only [Finset.card_empty,Finset.sum_empty,Finset.card_singleton,Finset.sum_singleton,hcard,lift0,lift1]
  rw [Finset.sum_pair (by decide : (0:Fin 2) ≠ 1),lift0,lift1]
  have heq : y 0+(1-y 0)=1 := by ring
  rw [heq]
  by_cases ht : y 0 ≤ 1/2
  · rw [max_eq_left (by linarith : 0 ≤ 1-2*y 0), max_eq_right (by linarith : 1-2*(1-y 0) ≤ 0)]
    norm_num
    ring
  · rw [max_eq_right (by linarith : 1-2*y 0 ≤ 0), max_eq_left (by linarith : 0 ≤ 1-2*(1-y 0))]
    norm_num
    ring

lemma pair_denom (y : Fin 1 → ℝ) : ((2:ℕ).factorial:ℝ)*(∏ i,lift 1 y i) = 2*y 0*(1-y 0) := by
  rw [Fin.prod_univ_two,lift0,lift1]
  norm_num [Nat.factorial]
  ring

lemma pair_int (f : ℝ → ℝ) : (∫ y : Fin 1 → ℝ, f (y 0)) = ∫ t, f t := by
  change (∫ y, f ((MeasurableEquiv.funUnique (Fin 1) ℝ) y)) = _
  exact (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp' (g:=f)

lemma density_zero (y : Fin 1 → ℝ) : density 1 0 y = (Set.Icc a₀ (1-a₀)).indicator (fun _ => (2:ℝ)) (y 0) := by
  unfold density shape
  simp only [Nat.reduceAdd,show (0:ℕ) ≠ 3 by decide,ite_false,true_or,ite_true,pair_cut,pair_denom,Set.indicator]
  by_cases h : y 0 ∈ Set.Icc a₀ (1-a₀)
  · rw [ite_eq_left h,ite_eq_left h]
    have ha : 0 < a₀ := by norm_num [a₀]
    have h0 : 0 < y 0 := ha.trans_le h.1
    have h1 : y 0 < 1 := by linarith [h.2]
    rw [v2 y h0.le h1.le,max_eq_left (by positivity : 0 ≤ 4*y 0*(1-y 0))]
    field_simp
    norm_num
  · rw [ite_eq_right h,ite_eq_right h,zero_div]

lemma pair_min (y : Fin 1 → ℝ) : univ.inf' univ_nonempty (lift 1 y) = min (y 0) (1-y 0) := by
  apply le_antisymm
  · apply le_min
    · have h := Finset.inf'_le (s:=(univ : Finset (Fin 2))) (lift 1 y) (Finset.mem_univ (0:Fin 2))
      simpa only [lift0] using h
    · have h := Finset.inf'_le (s:=(univ : Finset (Fin 2))) (lift 1 y) (Finset.mem_univ (1:Fin 2))
      simpa only [lift1] using h
  · apply Finset.le_inf'
    intro i _
    fin_cases i
    · change _ ≤ lift 1 y 0; rw [lift0]; exact min_le_left _ _
    · change _ ≤ lift 1 y 1; rw [lift1]; exact min_le_right _ _

def jdens (t : ℝ) : ℝ := if t ∈ Set.Icc a₀ (1-a₀) then jfun (min t (1-t))/(2*t*(1-t)) else 0

def lowfun (t : ℝ) : ℝ := jfun t / (t*(1-t))
def lower (t : ℝ) : ℝ := (Set.Icc a₀ (1/2)).indicator lowfun t

lemma density_three (y : Fin 1 → ℝ) : density 1 3 y = jdens (y 0) := by
  unfold density shape jdens
  simp only [Nat.reduceAdd,ite_true,pair_cut,pair_denom,pair_min]
  split_ifs <;> simp

lemma lowfun_cont : ContinuousOn lowfun (Set.Icc a₀ (1/2)) := by
  have hj : Continuous jfun := by
    unfold jfun
    exact ((continuous_const.mul ((continuous_id.div_const _).min continuous_const)).add
      (continuous_const.mul continuous_id)).pow _
  unfold lowfun
  apply hj.continuousOn.div (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn
  intro t ht
  have h0 : 0 < t := lt_of_lt_of_le (by norm_num [a₀]) ht.1
  have h1 : 0 < 1-t := by linarith [ht.2]
  exact (mul_pos h0 h1).ne'

lemma lower_int : Integrable lower := by
  unfold lower
  apply (lowfun_cont.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc

lemma jdens_eq (t : ℝ) (hne : t ≠ 1/2) : jdens t = (lower t + lower (1-t))/2 := by
  have ha : a₀ ≤ 1/2 := by norm_num [a₀]
  unfold jdens lower lowfun
  by_cases ht : t < 1/2
  · have hoff : 1-t ∉ Set.Icc a₀ (1/2) := by intro h; linarith [h.2]
    rw [Set.indicator_of_notMem hoff,add_zero]
    by_cases hc : a₀ ≤ t
    · rw [ite_eq_left (show t ∈ Set.Icc a₀ (1-a₀) from ⟨hc,by linarith⟩),
        Set.indicator_of_mem (show t ∈ Set.Icc a₀ (1/2) from ⟨hc,ht.le⟩),min_eq_left (by linarith)]
      rw [show 2*t*(1-t) = (t*(1-t))*2 by ring, div_mul_eq_div_div]
    · rw [ite_eq_right (show t ∉ Set.Icc a₀ (1-a₀) from fun h => hc h.1),
        Set.indicator_of_notMem (show t ∉ Set.Icc a₀ (1/2) from fun h => hc h.1)]
      norm_num
  · have ht' : 1/2 < t := lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm hne)
    have hoff : t ∉ Set.Icc a₀ (1/2) := by intro h; linarith [h.2]
    rw [Set.indicator_of_notMem hoff,zero_add]
    by_cases hc : a₀ ≤ 1-t
    · rw [ite_eq_left (show t ∈ Set.Icc a₀ (1-a₀) from ⟨by linarith,by linarith⟩),
        Set.indicator_of_mem (show 1-t ∈ Set.Icc a₀ (1/2) from ⟨hc,by linarith⟩),min_eq_right (by linarith)]
      rw [show 2*t*(1-t) = ((1-t)*(1-(1-t)))*2 by ring, div_mul_eq_div_div]
    · rw [ite_eq_right (show t ∉ Set.Icc a₀ (1-a₀) by intro h; exact hc (by linarith [h.2])),
        Set.indicator_of_notMem (show 1-t ∉ Set.Icc a₀ (1/2) from fun h => hc h.1)]
      norm_num

lemma jdens_integral : (∫ t, jdens t) = ∫ t in a₀..(1/2), lowfun t := by
  have hri : Integrable (fun t : ℝ => lower (1-t)) := lower_int.comp_sub_left 1
  calc
    _ = ∫ t : ℝ, (lower t+lower (1-t))/2 := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (1/2:ℝ)] with t ht
      exact jdens_eq t ht
    _ = ∫ t, lower t := by
      rw [integral_div, integral_add lower_int hri, integral_sub_left_eq_self]
      ring
    _ = _ := by
      unfold lower
      rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num [a₀])]

end MPair

lemma b0 : 1.99999 ≤ mass 1 0 ∧ mass 1 0 ≤ 3 := by
  unfold mass
  simp_rw [MPair.density_zero]
  rw [MPair.pair_int,integral_indicator measurableSet_Icc,setIntegral_const,
    smul_eq_mul,Measure.real_def,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num [a₀])]
  norm_num [a₀]

end RPM
end

end RPMassPairPart

section RPMassJPart

open MeasureTheory Filter Topology Finset Real
open scoped Classical BigOperators
noncomputable section
namespace RPM
namespace MPair

private def b : ℝ := 0.249
private def A : ℝ := (0.2/b+1.6)^2
private def F (x : ℝ) : ℝ := -x-log (1-x)
private def G (x : ℝ) : ℝ := 0.04*log x-3.24*log (1-x)-2.56*x

private lemma dF {x : ℝ} (hx : x < 1) : HasDerivAt F (x/(1-x)) x := by
  have h := (hasDerivAt_id' x).neg.sub (((hasDerivAt_id' x).const_sub 1).log (sub_ne_zero.mpr hx.ne'))
  unfold F
  convert h using 1
  field_simp
  ring

private lemma dG {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt G (0.04/x+3.24/(1-x)-2.56) x := by
  have h := (((Real.hasDerivAt_log h0.ne').const_mul (0.04:ℝ)).sub
    ((((hasDerivAt_id' x).const_sub 1).log (sub_ne_zero.mpr h1.ne')).const_mul (3.24:ℝ))).sub
      ((hasDerivAt_id' x).const_mul (2.56:ℝ))
  unfold G
  convert h using 1
  ring

private lemma left_formula {x : ℝ} (hx : x ∈ Set.Icc a₀ b) : lowfun x = A*(x/(1-x)) := by
  have h0 : 0 < x := lt_of_lt_of_le (by norm_num [a₀]) hx.1
  have h1 : x < 1 := lt_of_le_of_lt hx.2 (by norm_num [b])
  unfold lowfun jfun A b
  rw [min_eq_left ((div_le_one (by norm_num : 0 < (0.249:ℝ))).2 hx.2)]
  field_simp

private lemma right_formula {x : ℝ} (hx : x ∈ Set.Icc b (1/2)) :
    lowfun x = 0.04/x+3.24/(1-x)-2.56 := by
  have h0 : 0 < x := lt_of_lt_of_le (by norm_num [b]) hx.1
  have h1 : x < 1 := lt_of_le_of_lt hx.2 (by norm_num)
  unfold lowfun jfun
  rw [min_eq_right ((le_div_iff₀ (by norm_num : 0 < (0.249:ℝ))).2 (by simpa [b] using hx.1))]
  field_simp
  ring

private lemma left_int : (∫ x in a₀..b, lowfun x) = A*(F b-F a₀) := by
  have hab : a₀ ≤ b := by norm_num [a₀,b]
  have hcon : (∫ x in a₀..b, lowfun x) = ∫ x in a₀..b, A*(x/(1-x)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact left_formula hx
  rw [hcon, intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact dF (lt_of_le_of_lt hx.2 (by norm_num [b]))
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    apply continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    intro x hx
    have hh := hx.2
    change 1-x ≠ 0
    norm_num [b] at hh
    linarith

private lemma right_int : (∫ x in b..(1/2), lowfun x) = G (1/2)-G b := by
  have hb : b ≤ 1/2 := by norm_num [b]
  have hcon : (∫ x in b..(1/2), lowfun x) = ∫ x in b..(1/2), (0.04/x+3.24/(1-x)-2.56) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    exact right_formula hx
  rw [hcon]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [Set.uIcc_of_le hb] at hx
    exact dG (lt_of_lt_of_le (by norm_num [b]) hx.1) (lt_of_le_of_lt hx.2 (by norm_num))
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hb]
    have h1 : ContinuousOn (fun x : ℝ => 0.04/x) (Set.Icc b (1/2)) := by
      apply continuousOn_const.div continuousOn_id
      intro x hx
      exact (lt_of_lt_of_le (by norm_num [b]) hx.1).ne'
    have h2 : ContinuousOn (fun x : ℝ => 3.24/(1-x)) (Set.Icc b (1/2)) := by
      apply continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      intro x hx
      change 1-x ≠ 0
      linarith [hx.2]
    exact (h1.add h2).sub continuousOn_const

private lemma jexact : (∫ x in a₀..(1/2), lowfun x) = A*(F b-F a₀)+G (1/2)-G b := by
  have hi1 : IntervalIntegrable lowfun volume a₀ b := lowfun_cont.mono
      (show Set.uIcc a₀ b ⊆ Set.Icc a₀ (1/2) by
        rw [Set.uIcc_of_le (by norm_num [a₀,b])]; exact Set.Icc_subset_Icc_right (by norm_num [b])) |>.intervalIntegrable
  have hi2 : IntervalIntegrable lowfun volume b (1/2) := lowfun_cont.mono
      (show Set.uIcc b (1/2) ⊆ Set.Icc a₀ (1/2) by
        rw [Set.uIcc_of_le (by norm_num [b])]; exact Set.Icc_subset_Icc_left (by norm_num [a₀,b])) |>.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,left_int,right_int]
  ring

private lemma log_small : -0.000001001 ≤ log (1-a₀) ∧ log (1-a₀) ≤ -0.000000999 := by
  have h := Real.abs_log_sub_add_sum_range_le (x:=a₀) (by norm_num [a₀]) 1
  rw [abs_le] at h
  norm_num [a₀,Finset.sum_range_succ] at h ⊢
  constructor <;> linarith [h.1,h.2]

private lemma log_mid : -0.2863497 ≤ log (1-b) ∧ log (1-b) ≤ -0.2863495 := by
  have h := Real.abs_log_sub_add_sum_range_le (x:=b) (by norm_num [b]) 12
  rw [abs_le] at h
  norm_num [b,Finset.sum_range_succ] at h ⊢
  constructor <;> linarith [h.1,h.2]

private lemma log_b : -1.390303 ≤ log b ∧ log b ≤ -1.390302 := by
  have h := Real.abs_log_sub_add_sum_range_le (x:=0.004) (by norm_num) 3
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ] at h
  have heq : log b = log (0.996:ℝ) - 2*log 2 := by
    rw [show b = (0.996:ℝ)/4 by norm_num [b],Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
  rw [heq]
  constructor <;> linarith [h.1,h.2,Real.log_two_gt_d9,Real.log_two_lt_d9]

lemma j_bound : 0.919 ≤ (∫ x in a₀..(1/2), lowfun x) ∧ (∫ x in a₀..(1/2), lowfun x) ≤ 3 := by
  rw [jexact]
  have hl := log_small
  have hm := log_mid
  have hb := log_b
  have h1 : log (1/2:ℝ) = -log 2 := by rw [one_div,Real.log_inv]
  unfold F G A
  rw [show (1:ℝ)-1/2=1/2 by norm_num,h1]
  norm_num [a₀,b] at hl hm hb ⊢
  constructor <;> linarith [hl.1,hl.2,hm.1,hm.2,hb.1,hb.2,Real.log_two_gt_d9,Real.log_two_lt_d9]

end MPair

lemma b3 : 0.919 ≤ mass 1 3 ∧ mass 1 3 ≤ 3 := by
  unfold mass
  simp_rw [MPair.density_three]
  rw [MPair.pair_int, MPair.jdens_integral]
  exact MPair.j_bound

end RPM
end

end RPMassJPart
