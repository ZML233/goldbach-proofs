import Conjectures.BrownianBuriedPoints.FiniteContact.Barrier

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules FrozenTargets, Splice and Intersection, Apache-2.0.
-/

open Set Topology Filter Metric
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open FrozenTargets ExcursionsBrownianBase IntersectionAux
noncomputable section

def Good (S : Set ℂ) : Prop := ∀ x y : ℂ, x ∉ S → y ∉ S →
    ∃ g : ℝ → ℂ, ContinuousOn g I_unit ∧ g 0 = x ∧ g 1 = y ∧ (g '' I_unit ∩ S).Finite

def BoundedOrder (S : Set ℂ) : Prop := ∀ a b : ℂ, b ∈ RClass S a → a = b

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

theorem good_of_bounded {f : Ω} (h : BoundedOrder (T f 1)) : Good (T f 1) := by
  intro x y hx hy
  let S := T f 1
  have hs : IsCompact S := isCompact_Icc.image (continuous_X f)
  have hsep (a b : ℂ) (hb : b ∈ RSep S a) : a = b :=
    h a b ((RClass_eq_RSep (continuous_X f) zero_le_one a).symm ▸ hb)
  obtain ⟨r,hr,hrx⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl x hx
  obtain ⟨s,hs',hsy⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl y hy
  let ε := min r s / 2
  have he : 0 < ε := half_pos (lt_min hr hs')
  obtain ⟨D,hd,hsmall⟩ := finite_mesh hs hsep he
  have hp : PathIn (Sᶜ ∪ D) x y := by
    by_contra hn
    obtain ⟨A,ha,has,hb⟩ := obstacle_of_not_path hx hy hd hn
    obtain ⟨C,hc,hcp,hcb⟩ := connected_obstacle isOpen_univ convex_univ
      ⟨mem_univ _,fun e => hx (has e).1⟩ ha hb
    have hcs := hc.trans has
    apply hcb
    rcases C.eq_empty_or_nonempty with hem | ⟨z,hz⟩
    · rw [hem, sdiff_empty]
      exact isPreconnected_univ.subset_connectedComponentIn (mem_univ x) Subset.rfl (mem_univ y)
    · have hzx : r ≤ dist x z := le_of_not_gt fun h' =>
        hrx (mem_ball.mpr (by rwa [dist_comm])) (hcs hz).1
      have hzy : s ≤ dist y z := le_of_not_gt fun h' =>
        hsy (mem_ball.mpr (by rwa [dist_comm])) (hcs hz).1
      have hxe : ε < dist x z := (half_lt_self (lt_min hr hs')).trans_le
        ((min_le_left _ _).trans hzx)
      have hye : ε < dist y z := (half_lt_self (lt_min hr hs')).trans_le
        ((min_le_right _ _).trans hzy)
      exact (isConnected_compl_closedBall z he.le).isPreconnected.subset_connectedComponentIn
        (F := univ \ C) (show x ∈ {w | ε < dist w z} from hxe)
        (fun w hw => ⟨mem_univ _, fun h' => (hsmall C hcs hcp w h' z hz).not_ge (le_of_lt hw)⟩)
        hye
  obtain ⟨g,hg,hm,h0,h1⟩ := hp
  refine ⟨g,hg,h0,h1,hd.subset ?_⟩
  rintro _ ⟨⟨t,ht,rfl⟩,hs'⟩
  exact (hm ht).resolve_left (fun hn => hn hs')

theorem disconnected_of_bounded {f : Ω} (h : BoundedOrder (T f 1)) :
    IsTotallyDisconnected (KSet (T f 1)) := by
  intro C hC hc a ha b hb
  have hm : b ∈ DComp f 1 a := hc.subset_connectedComponentIn ha hC hb
  have hr := DComp_subset_RSep f zero_le_one (hC ha) hm
  exact h a b ((RClass_eq_RSep (continuous_X f) zero_le_one a).symm ▸ hr)

theorem conclusions_of_bounded {μ : MeasureTheory.Measure Ω}
    (h : ∀ᶠ f in MeasureTheory.ae μ, BoundedOrder (T f 1)) :
    (∀ᶠ f in MeasureTheory.ae μ, Good (T f 1)) ∧
      μ {f | ¬ IsTotallyDisconnected (KSet (T f 1))} = 0 :=
  ⟨h.mono (fun _ hf => good_of_bounded hf),
    MeasureTheory.ae_iff.mp (h.mono (fun _ hf => disconnected_of_bounded hf))⟩

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
