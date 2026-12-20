import Conjectures.BrownianBuriedPoints.ContinuousFront.RecordTip
import Conjectures.BrownianBuriedPoints.ContinuousFront.Seal

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {x y : ℂ} {f g : Ω} {a b h r t : ℝ} {S : Set ℂ}

def embed (x : ℂ) (r : ℝ) (z : ℂ) := x - (r:ℂ)*z
def project (x : ℂ) (r : ℝ) (z : ℂ) := (x-z)/(r:ℂ)

lemma embed_re (x z : ℂ) (r : ℝ) : (embed x r z).re = x.re - r*z.re := by simp [embed]

lemma embed_dist (x z : ℂ) (hr : 0 < r) :
    dist (embed x r z) (x-r) = r * dist z 1 := by
  rw [dist_eq_norm,embed,show x - (r:ℂ)*z - (x-r) = (r:ℂ)*(1-z) by ring,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le,norm_sub_rev,← dist_eq_norm]

lemma embed_inj (x : ℂ) (hr : 0 < r) : Function.Injective (embed x r) := by
  intro u v he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (sub_right_inj.mp he)

lemma project_norm (hr : 0 < r) (x z : ℂ) :
    ‖project x r z‖ = dist z x / r := by
  rw [project,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,← dist_eq_norm,dist_comm]

lemma advance (ht : 0 ≤ t) (hx : x ∈ reach (T f t) (bank b)) (hb : x.re < b)
    (hh : 0 < h) (hr : 0 < r)
    (hp : present (package h) S) (hm : MapsTo (embed x r) S (T f t)) :
    front f b t ≤ x.re - r*(1+10*h) := by
  let a := x.re - r*(1+10*h)
  have hab : a < b := (sub_lt_self _ (by positivity : 0 < r*(1+10*h))).trans hb
  refine front_le_of_cross (c := a) ht ?_
  by_contra hn
  obtain ⟨F,U,V,hu,hv,hd,hcov,hU,hV⟩ := sep_of_fail ht (closed_bank b) (closed_west a)
    (shores hab).symm hn
  obtain ⟨E,he⟩ := pull_finite F (embed_inj x hr)
  obtain ⟨C,hc,hbar,z,hz,hz'⟩ := hp E
  have hsub : embed x r '' C ⊆ T f t \ (F : Set ℂ) := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨hm (hc hw).1,fun h' => (hc hw).2 (he w h')⟩
  have hzero : infDist x (ContinuousFrontFoundation.reach (T f t) (bank b)) < h/2*r :=
    (infDist_zero_of_mem hx).trans_lt (by positivity)
  obtain ⟨D,hD,hBD,hDV,u,hu',hu''⟩ :=
    near_shore (bank_ne b) (convex_halfSpace_re_ge b).isPreconnected hzero hu hv hd hcov hU
  obtain ⟨v,hv',hv''⟩ := far_shore b (A := bank b) (fun _ h' => h'.ge) x (5*h*r)
  have h₁ : ‖project x r u‖ ≤ h/2 := by
    rw [project_norm hr,div_le_iff₀ hr]
    exact hu''
  have h₂ : 5*h ≤ ‖project x r v‖ := by
    rw [project_norm hr,le_div_iff₀ hr]
    linarith [mul_pos hh hr]
  have hcont : Continuous (project x r) := by unfold project; fun_prop
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := hbar.2 _ (hD.image _ hcont.continuousOn)
    _ (mem_image_of_mem _ hu') h₁ _ (mem_image_of_mem _ (hBD hv')) h₂
  have hwm : w ∈ embed x r '' C := ⟨_,hw',by
    rw [embed,project,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'),sub_sub_cancel]⟩
  have hwu : w ∈ U := (hDV hw).elim (fun h' => hU ⟨h',hsub hwm⟩) id
  have hzm := mem_image_of_mem (embed x r) hz
  have hzw : embed x r z ∈ west a := by
    change (embed x r z).re ≤ a
    rw [embed_re]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hz' hr.le) _
  have hemb : Continuous (embed x r) := by unfold embed; fun_prop
  exact disjoint_left.mp hd ((hbar.1.image _ hemb.continuousOn).subset_left_of_subset_union
    hu hv hd (hsub.trans hcov) ⟨_,hwm,hwu⟩ hzm) (hV ⟨hzw,hsub hzm⟩)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
