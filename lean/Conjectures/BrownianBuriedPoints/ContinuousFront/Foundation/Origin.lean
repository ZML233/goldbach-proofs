import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.First
import Conjectures.BrownianBuriedPoints.FiniteContact.Perform
import Conjectures.BrownianBuriedPoints.InfiniteArms.Loops

/-
SPDX-License-Identifier: Apache-2.0
The finite mesh proof is adapted from FiniteContact.Topology.
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

private lemma finite_mesh {S : Set ℂ} (hs : IsCompact S)
    (hsep : ∀ a b : ℂ, b ∈ RSep S a → a = b) {ε : ℝ} (he : 0 < ε) :
    ∃ D : Set ℂ, D.Finite ∧ ∀ C ⊆ S \ D, IsPreconnected C →
      ∀ a ∈ C, ∀ b ∈ C, dist a b < ε := by
  classical
  let E := (S ×ˢ S) ∩ {z : ℂ × ℂ | ε ≤ dist z.1 z.2}
  have hc : IsCompact E := (hs.prod hs).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hp (z : E) : ∃ r : ℝ, 0 < r ∧ ∃ D : Finset ℂ,
      FinSepSet S (ball z.val.1 r) (ball z.val.2 r) D := by
    by_contra! hh
    have hz := z.property
    have h := hsep z.val.1 z.val.2 ⟨hz.1.1,hz.1.2,Or.inr
      (fun r hr _ h => by obtain ⟨D,_,hD⟩ := h; exact hh r hr D hD)⟩
    have hd : ε ≤ dist z.val.1 z.val.2 := hz.2
    rw [h,dist_self] at hd
    exact he.not_ge hd
  choose r hr D hD using hp
  let U (z : E) := ball z.val.1 (r z) ×ˢ ball z.val.2 (r z)
  obtain ⟨I, hi⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball.prod isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr _),mem_ball_self (hr _)⟩)
  refine ⟨⋃ i ∈ I, (D i : Set ℂ), I.finite_toSet.biUnion (fun i _ => (D i).finite_toSet), ?_⟩
  intro C hcS hC a ha b hb
  by_contra! hab
  have hm : (a,b) ∈ E := ⟨⟨(hcS ha).1,(hcS hb).1⟩,hab⟩
  obtain ⟨i,hi',ha',hb'⟩ := mem_iUnion₂.mp (hi hm)
  obtain ⟨U,V,hu,hv,hd,hcov,hau,hbv⟩ := hD i
  have hsub : C ⊆ S \ (D i : Set ℂ) := fun _ hz =>
    ⟨(hcS hz).1, fun h => (hcS hz).2 (mem_biUnion hi' h)⟩
  have hcu : C ⊆ U := hC.subset_left_of_subset_union hu hv hd (hsub.trans hcov)
    ⟨a,ha,hau ⟨ha',hsub ha⟩⟩
  exact disjoint_left.mp hd (hcu hb) (hbv ⟨hb',hsub hb⟩)

variable {P : Measure F} [IsProbabilityMeasure P] {a b : ℝ}

lemma scaled_unbounded {f : Ω} {c : ℝ≥0} (hc : 0 < (c:ℝ))
    (hab : a < b) (h : active a b f c) : ¬BoundedOrder (T (scaleMap2 c f) 1) := by
  intro hb
  let k : ℂ := (Real.sqrt c)⁻¹
  have hk : k ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne')
  have hm : MapsTo (fun z => k*z) (T f c) (T (scaleMap2 c f) 1) := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨t/c,⟨div_nonneg ht.1 hc.le,(div_le_one hc).mpr ht.2⟩,?_⟩
    rw [X_scaleMap2 c f (div_nonneg ht.1 hc.le),mul_div_cancel₀ _ hc.ne']
  obtain ⟨D,hD,hmesh⟩ := finite_mesh (compact_trace (scaleMap2 c f) 1)
    (fun x y hy => hb x y ((RClass_eq_RSep (continuous_X _) zero_le_one x).symm ▸ hy))
    (mul_pos (norm_pos_iff.mpr hk) (sub_pos.mpr hab))
  obtain ⟨E,he⟩ := pull_finite hD.toFinset (mul_right_injective₀ hk)
  obtain ⟨g,hg,hg',h0,h1⟩ := avoid_cut E (h _)
  let C := (fun z => k*z) '' (g '' I_unit)
  have hs : C ⊆ T (scaleMap2 c f) 1 \ D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hm (hg' hz).1,fun h' => (hg' hz).2 (he _ (hD.mem_toFinset.mpr h'))⟩
  have hp : IsPreconnected C := (isPreconnected_Icc.image _ hg).image _ (by fun_prop)
  have hl := hmesh C hs hp _ (mem_image_of_mem _ (mem_image_of_mem g one_mem_I_unit))
    _ (mem_image_of_mem _ (mem_image_of_mem g zero_mem_I_unit))
  rw [dist_eq_norm,← mul_sub,norm_mul] at hl
  apply hl.not_ge
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (show b-a ≤ (g 1-g 0).re by rw [Complex.sub_re]; exact sub_le_sub h1 h0).trans
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))

def happens (a b : ℝ) := {f : Ω | ∃ t, 0 ≤ t ∧ active a b f t}

lemma get_lock (hB : IsBrownianReal (fun t (x : F) => x t) P) (hab : a < b)
    (h : 0 < (P.prod P) (happens a b)) : Nonempty (Lock (P.prod P)) := by
  apply lock_exists hB
  by_contra! hn
  have hb : ∀ᵐ f ∂P.prod P, BoundedOrder (T f 1) := ae_iff.mpr (nonpos_iff_eq_zero.mp hn)
  let c (n : ℕ) : ℝ≥0 := n+1
  have he (n : ℕ) : ∀ᵐ f ∂P.prod P, BoundedOrder (T (scaleMap2 (c n) f) 1) :=
    (measurePreserving_scaleMap2 hB.toIsPreBrownianReal (show c n ≠ 0 by unfold c; positivity)).quasiMeasurePreserving.ae hb
  obtain ⟨f,⟨t,_,ht⟩,hf⟩ := sample_pos h (ae_all_iff.mpr he)
  obtain ⟨n,hn'⟩ := exists_nat_ge t
  have hcn : t ≤ (c n : ℝ) := by simp [c]; linarith
  exact scaled_unbounded (by simp [c]; positivity : 0 < (c n : ℝ)) hab
    (active_mono a b f hcn ht) (hf n)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
