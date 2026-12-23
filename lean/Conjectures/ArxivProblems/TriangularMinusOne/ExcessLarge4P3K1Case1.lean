import Conjectures.ArxivProblems.TriangularMinusOne.ExcessLarge4P3K1Star

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

/-- Ordered opposite-sign matching after deletion of the critical edge. -/
structure P3Pair (H : HomotopyDiskPlane D V) (c d x y : V) : Prop where
  cd : c ≠ d
  xy : x ≠ y
  dc : H.deg c = 7
  dd : H.deg d = 7
  dx : H.deg x = 5
  dy : H.deg y = 5
  only : ∀ w, H.deg w ≠ 6 → w = c ∨ w = d ∨ w = x ∨ w = y
  apart : ¬ H.toPlaneTri.adj c d
  cx : H.toPlaneTri.adj c x
  dyEdge : H.toPlaneTri.adj d y

/-- If neither surviving negative touches a surviving positive, every
original degree-four vertex would miss both independent positives. -/
lemma p3_no_disjoint (G : PhysPlane D V) (H : HomotopyDiskPlane D V)
    {c d x y : V} (hcd : c ≠ d) (hxy : x ≠ y)
    (hc : G.deg c = 7) (hd : G.deg d = 7) (hno : ¬ G.toPlaneTri.adj c d)
    (hneg : ∀ z, H.deg z = 5 → G.deg z < 6)
    (hfour : ∀ z, G.deg z = 4 → H.deg z = 5)
    (hcx : ∀ z, G.toPlaneTri.adj c z → H.toPlaneTri.adj c z)
    (hdy : ∀ z, G.toPlaneTri.adj d z → H.toPlaneTri.adj d z)
    (hx : H.deg x = 5) (hy : H.deg y = 5)
    (honly : ∀ w, H.deg w ≠ 6 → w = c ∨ w = d ∨ w = x ∨ w = y)
    (hc1 : ¬ H.toPlaneTri.adj c x) (hc2 : ¬ H.toPlaneTri.adj c y)
    (hd1 : ¬ H.toPlaneTri.adj d x) (hd2 : ¬ H.toPlaneTri.adj d y) : False := by
  have h5 : ∀ z, 5 ≤ G.deg z := by
    intro z
    by_contra h
    have hz : G.deg z = 4 := by have := G.deg_ge_four z; omega
    have hz' := hfour z hz
    rcases honly z (by omega) with rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact G.deg4_disj_two_pos_impossible (by omega) (by omega) hcd hno hz
        (fun h => hc1 (hcx _ (G.toPlaneTri.adj_symm h)))
        (fun h => hd1 (hdy _ (G.toPlaneTri.adj_symm h)))
    · exact G.deg4_disj_two_pos_impossible (by omega) (by omega) hcd hno hz
        (fun h => hc2 (hcx _ (G.toPlaneTri.adj_symm h)))
        (fun h => hd2 (hdy _ (G.toPlaneTri.adj_symm h)))
  exact no_nonadj_pair_disj_7755 G h5 hcd hxy (by omega) (by omega)
    (hneg x hx) (hneg y hy) hno (hc1 ∘ hcx x) (hc2 ∘ hcx y) (hd1 ∘ hdy x) (hd2 ∘ hdy y)

theorem p3_pair_of_flip (G : PhysPlane D V) (H : HomotopyDiskPlane D V)
    {c d : V} (hcd : c ≠ d) (hc : G.deg c = 7) (hd : G.deg d = 7)
    (hno : ¬ G.toPlaneTri.adj c d) (hno' : ¬ H.toPlaneTri.adj c d)
    (hc' : H.deg c = 7) (hd' : H.deg d = 7)
    (hP : H.toPlaneTri.totalP = 2) (h5 : ∀ z, 5 ≤ H.deg z)
    (hneg : ∀ z, H.deg z = 5 → G.deg z < 6)
    (hfour : ∀ z, G.deg z = 4 → H.deg z = 5)
    (hcx : ∀ z, G.toPlaneTri.adj c z → H.toPlaneTri.adj c z)
    (hdy : ∀ z, G.toPlaneTri.adj d z → H.toPlaneTri.adj d z) :
    ∃ x y, P3Pair H c d x y := by
  have hN : H.toPlaneTri.totalN = 2 := H.toPlaneTri.totalP_eq_totalN.symm.trans hP
  obtain ⟨x, hx⟩ : ∃ x, H.deg x = 5 := by
    by_contra! h
    have hz : H.toPlaneTri.totalN = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      unfold PlaneTri.negExc
      have := h5 x
      specialize h x
      omega
    omega
  obtain ⟨y, hyc, hyd, hyx, hy, hall⟩ :=
    second_deg5_of_flip H hP h5 hcd hc' hd' hx
  have hxc : x ≠ c := fun h => by rw [h] at hx; omega
  have hxd : x ≠ d := fun h => by rw [h] at hx; omega
  have swap : ∀ w, H.deg w ≠ 6 → w = c ∨ w = d ∨ w = y ∨ w = x :=
    fun w hw => (hall w hw).imp_right (Or.imp_right Or.symm)
  by_cases h1 : H.toPlaneTri.adj c x
  · exact ⟨x, y, hcd, hyx.symm, hc', hd', hx, hy, hall, hno', h1,
      lemma_pairs H c d x y hcd hxc.symm hyc.symm hxd.symm hyd.symm hyx.symm hc' hd' hx hy hall h1⟩
  by_cases h2 : H.toPlaneTri.adj c y
  · exact ⟨y, x, hcd, hyx, hc', hd', hy, hx, swap, hno', h2,
      lemma_pairs H c d y x hcd hyc.symm hxc.symm hyd.symm hxd.symm hyx hc' hd' hy hx swap h2⟩
  have hd1 : ¬ H.toPlaneTri.adj d x := fun h =>
    h2 (lemma_pairs H d c x y hcd.symm hxd.symm hyd.symm hxc.symm hyc.symm hyx.symm hd' hc' hx hy
      (fun w hw => or_left_comm.mp (hall w hw)) h)
  have hd2 : ¬ H.toPlaneTri.adj d y := fun h =>
    h1 (lemma_pairs H d c y x hcd.symm hyd.symm hxd.symm hyc.symm hxc.symm hyx hd' hc' hy hx
      (fun w hw => or_left_comm.mp (swap w hw)) h)
  exact False.elim (p3_no_disjoint G H hcd hyx.symm hc hd hno hneg hfour hcx hdy
    hx hy hall h1 h2 hd1 hd2)

end Conjectures.ArxivProblems.TriangularMinusOneAux
