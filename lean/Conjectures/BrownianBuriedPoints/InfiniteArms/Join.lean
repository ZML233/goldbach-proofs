import Conjectures.BrownianBuriedPoints.InfiniteArms.Cut

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community BrownianBuriedPoints modules, in particular
FiniteContact, FrozenTargets, Excursions and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.InfiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceAnnulusExit
noncomputable section

/-- A connected set meeting every crossing of the indicated annulus. -/
def barrier (a b : ℝ) (C : Set ℂ) :=
  IsPreconnected C ∧ ∀ D : Set ℂ, IsPreconnected D →
    ∀ x ∈ D, ‖x‖ ≤ a → ∀ y ∈ D, b ≤ ‖y‖ → (D ∩ C).Nonempty

def containsBand (a b : ℝ) (S : Set ℂ) :=
  ∃ C ⊆ S, barrier a b C ∧ ∀ z ∈ C, a < ‖z‖ ∧ ‖z‖ < b

def bridge (a b : ℝ) (S : Set ℂ) :=
  ∀ F : Finset ℂ, F.card < 2 → ∃ C ⊆ S \ (F : Set ℂ), barrier a b C

variable {r a b c d R : ℝ} {S U : Set ℂ}

lemma containsBand.mono (h : containsBand a b S) (hs : S ⊆ U) (ha : c ≤ a) (hb : b ≤ d) :
    containsBand c d U := by
  obtain ⟨C,hC,hbar,hn⟩ := h
  exact ⟨C,hC.trans hs,⟨hbar.1,fun D hd x hx hx' y hy hy' =>
    hbar.2 D hd x hx (hx'.trans ha) y hy (hb.trans hy')⟩,
    fun z hz => ⟨ha.trans_lt (hn z hz).1,(hn z hz).2.trans_le hb⟩⟩

lemma bridge.mono (h : bridge a b S) (hs : S ⊆ U) : bridge a b U := by
  intro F hf
  obtain ⟨C,hC,h⟩ := h F hf
  exact ⟨C,hC.trans (sdiff_subset_sdiff hs Subset.rfl),h⟩

lemma two_bands (hab : a ≤ b) (hbc : b ≤ c)
    (h : containsBand a b S) (h' : containsBand b c S) : bridge a c S := by
  obtain ⟨A,hA,ha,hn⟩ := h
  obtain ⟨B,hB,hb,hm⟩ := h'
  intro F hf
  by_cases he : ∃ x ∈ A, x ∈ F
  · obtain ⟨x,hx,hx'⟩ := he
    refine ⟨B,fun y hy => ⟨hB hy,fun e => ?_⟩,hb.1,fun D hd u hu hu' v hv hv' =>
      hb.2 D hd u hu (hu'.trans hab) v hv hv'⟩
    have hyx : x = y := Finset.card_le_one_iff.mp (by omega : F.card ≤ 1) hx' e
    exact (hn x hx).2.not_ge (hyx.symm ▸ (hm y hy).1.le)
  exact ⟨A,fun x hx => ⟨hA hx,fun e => he ⟨x,hx,e⟩⟩,ha.1,fun D hd u hu hu' v hv hv' =>
    ha.2 D hd u hu hu' v hv (hbc.trans hv')⟩

lemma one_survives (h : cross r b 2 S) (F : Finset ℂ) (hf : F.card < 2) :
    ∃ D ⊆ S \ (F : Set ℂ), IsPreconnected D ∧ (∃ x ∈ D, ‖x‖ = r) ∧ ∃ y ∈ D, ‖y‖ = b := by
  obtain ⟨γ,hγ,hd⟩ := h
  have hsel : ∃ i, ∀ z ∈ γ i '' I_unit, z ∉ F := by
    by_contra! hn
    obtain ⟨x,hx,hx'⟩ := hn 0
    obtain ⟨y,hy,hy'⟩ := hn 1
    have he := Finset.card_le_one_iff.mp (by omega : F.card ≤ 1) hx' hy'
    exact disjoint_left.mp (hd 0 1 (by decide)) hx (he.symm ▸ hy)
  obtain ⟨i,hi⟩ := hsel
  exact ⟨_,fun z hz => ⟨(hγ i).2.2.1.image_subset hz,hi z hz⟩,
    isPreconnected_Icc.image _ (hγ i).1,
    ⟨_,mem_image_of_mem _ zero_mem_I_unit,onSphere.mp (hγ i).2.2.2.1⟩,
    _,mem_image_of_mem _ one_mem_I_unit,onSphere.mp (hγ i).2.2.2.2⟩

theorem join_arms {z : ℂ} {f : Ω} (hr : r ≤ a) (hab : a < b) (hb : b ≤ R/2)
    (h : cross r b 2 (run z R f)) (hg : bridge a b (run z R f))
    (h' : cross a (R/2) 2 (run z R f)) : cross r (R/2) 2 (run z R f) := by
  have hdis : Disjoint (Metric.sphere (0:ℂ) r) (Metric.sphere 0 (R/2)) :=
    disjoint_left.mpr fun _ hx hy => (show r < R/2 by linarith).ne
      ((onSphere.mp hx).symm.trans (onSphere.mp hy))
  by_contra hn
  obtain ⟨F,hf,U,V,hu,hv,hd,hcov,hA,hB⟩ :=
    (peano_menger_closed ((continuous_const (y := z)).add (continuous_X f))
      (first (rim R) z f).2 Metric.isClosed_sphere Metric.isClosed_sphere hdis 2).mp hn
  obtain ⟨C,hc,hpc⟩ := hg F hf
  obtain ⟨D,hD,hpd,⟨x,hx,hx'⟩,y,hy,hy'⟩ := one_survives h F hf
  obtain ⟨E,hE,hpe,⟨u,hue,hue'⟩,v,hve,hve'⟩ := one_survives h' F hf
  have hdc := hpc.2 D hpd x hx (hx'.trans_le hr) y hy hy'.ge
  have hec := hpc.2 E hpe u hue hue'.le v hve (hb.trans_eq hve'.symm)
  have hun := (hpd.union' hdc hpc.1).union' (show ((D ∪ C) ∩ E).Nonempty from
    hec.imp fun _ h0 => ⟨Or.inr h0.2,h0.1⟩) hpe
  have hl := hun.subset_left_of_subset_union hu hv hd
    ((union_subset (union_subset hD hc) hE).trans hcov)
    ⟨x,Or.inl (Or.inl hx),hA ⟨onSphere.mpr hx',hD hx⟩⟩
  exact disjoint_left.mp hd (hl (Or.inr hve)) (hB ⟨onSphere.mpr hve',hE hve⟩)

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
