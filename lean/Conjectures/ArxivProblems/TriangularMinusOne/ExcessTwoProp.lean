import Conjectures.ArxivProblems.TriangularMinusOne.ExcessTwo

/-
Copyright (c) 2026 Antigravity. All rights reserved.
Released under Apache 2.0 license.

Section 6.4b (`ExcessTwoProp`):
- **Proposition 6.6 (`prop_p2` and `prop_p2_glued`)**: complete classification of `totalP = 2`
  into **Fan `(8, 5, 5)`** or **Zigzag `(7, 7, 5, 5)`** (with physicality of the central
  vertices and zigzag diagonal dart on `gluedPhysPlane`).

Following G. Wang, J. Yue, and X. Zeng (arXiv:2612.21789v1), Section 6.4.
-/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

section ExcessTwoProp

variable {D V : Type*}

/-- **Proposition 6.6 (`p2`)** of Wang–Yue–Zeng (arXiv:2612.21789v1):
on a `HomotopyDiskPlane` with underlying `PhysPlane`, `deg ≥ 4`, and `totalP = 2`,
the exceptional structure is either:
- **Fan `(8, 5, 5)`**: one degree-8 vertex adjacent to two degree-5 vertices separated by 4 CW steps, OR
- **Zigzag `(7, 7, 5, 5)`**: adjacent degree-7 vertices `u₁ ~ u₂` with `u₁ ~ v₁`, `u₂ ~ v₂` (`deg 5`)
  and exact CW gaps `(5, 2)` or `(2, 5)`. -/
theorem prop_p2 (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri)
    (hdeg4 : ∀ v : V, 4 ≤ G.deg v)
    (hP2 : G.toPlaneTri.totalP = 2) :
    (∃ (O v₁ v₂ : V),
      O ≠ v₁ ∧ O ≠ v₂ ∧ v₁ ≠ v₂ ∧
      G.deg O = 8 ∧ G.deg v₁ = 5 ∧ G.deg v₂ = 5 ∧
      (∀ v : V, G.deg v ≠ 6 ↔ v = O ∨ v = v₁ ∨ v = v₂) ∧
      ∃ d₁ d₂ : D,
        G.T.vert d₁ = O ∧ G.T.head d₁ = v₁ ∧
        G.T.vert d₂ = O ∧ G.T.head d₂ = v₂ ∧
        G.T.rotVInv^[4] d₁ = d₂) ∨
    (∃ (u₁ u₂ v₁ v₂ : V),
      u₁ ≠ u₂ ∧ u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ ∧ v₁ ≠ v₂ ∧
      G.deg u₁ = 7 ∧ G.deg u₂ = 7 ∧ G.deg v₁ = 5 ∧ G.deg v₂ = 5 ∧
      (∀ v : V, G.deg v ≠ 6 ↔ v = u₁ ∨ v = u₂ ∨ v = v₁ ∨ v = v₂) ∧
      ∃ e e₁ e₂ : D,
        G.T.vert e = u₁ ∧ G.T.head e = u₂ ∧
        G.T.vert e₁ = u₁ ∧ G.T.head e₁ = v₁ ∧
        G.T.vert e₂ = u₂ ∧ G.T.head e₂ = v₂ ∧
        ((G.T.rotVInv^[5] e₁ = e ∧ G.T.rotVInv^[2] (G.T.twin e) = e₂) ∨
         (G.T.rotVInv^[2] e₁ = e ∧ G.T.rotVInv^[5] (G.T.twin e) = e₂))) := by
  by_cases hcard4 : (G.suppV.filter (fun v => G.deg v ≠ 6)).card < 4
  · exact Or.inl (lemma_concentrated G hdeg4 hP2 hcard4)
  · right
    push Not at hcard4
    have hN2 : G.toPlaneTri.totalN = 2 := G.toPlaneTri.totalP_eq_totalN.symm.trans hP2
    set Pset := G.suppV.filter (fun v => 6 < G.deg v)
    set Nset := G.suppV.filter (fun v => G.deg v < 6)
    have hPN_disj : Disjoint Pset Nset := Finset.disjoint_left.mpr fun v h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hPN_union : Pset ∪ Nset = G.suppV.filter (fun v => G.deg v ≠ 6) := by
      ext v; simp only [Pset, Nset, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨hv, hne⟩; by_cases hlt : 6 < G.deg v
        · exact Or.inl ⟨hv, hlt⟩
        · exact Or.inr ⟨hv, by omega⟩
    have hcard_sum : Pset.card + Nset.card = (G.suppV.filter (fun v => G.deg v ≠ 6)).card := by
      rw [← Finset.card_union_of_disjoint hPN_disj, hPN_union]
    have hsumP : ∑ v ∈ Pset, G.toPlaneTri.posExc v = 2 := by
      rw [← hP2]; unfold PlaneTri.totalP
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
      have : ¬ 6 < G.deg v := fun h => hnot (Finset.mem_filter.mpr ⟨hv, h⟩)
      unfold PlaneTri.posExc; omega
    have hsumN : ∑ v ∈ Nset, G.toPlaneTri.negExc v = 2 := by
      rw [← hN2]; unfold PlaneTri.totalN
      refine Finset.sum_subset (Finset.filter_subset _ _) fun v hv hnot => ?_
      have : ¬ G.deg v < 6 := fun h => hnot (Finset.mem_filter.mpr ⟨hv, h⟩)
      unfold PlaneTri.negExc; omega
    have hP_le : Pset.card ≤ 2 := by
      have h1 : ∑ v ∈ Pset, 1 ≤ ∑ v ∈ Pset, G.toPlaneTri.posExc v :=
        Finset.sum_le_sum fun v hv => by have := (Finset.mem_filter.mp hv).2; unfold PlaneTri.posExc; omega
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1; omega
    have hN_le : Nset.card ≤ 2 := by
      have h1 : ∑ v ∈ Nset, 1 ≤ ∑ v ∈ Nset, G.toPlaneTri.negExc v :=
        Finset.sum_le_sum fun v hv => by have := (Finset.mem_filter.mp hv).2; unfold PlaneTri.negExc; omega
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1; omega
    have hP_c2 : Pset.card = 2 := by omega
    have hN_c2 : Nset.card = 2 := by omega
    obtain ⟨u₁, u₂, hu12, hPeq⟩ := Finset.card_eq_two.mp hP_c2
    obtain ⟨v₁, v₂, hv12, hNeq⟩ := Finset.card_eq_two.mp hN_c2
    have hu1_P : u₁ ∈ Pset := by rw [hPeq]; simp
    have hu2_P : u₂ ∈ Pset := by rw [hPeq]; simp
    have hv1_N : v₁ ∈ Nset := by rw [hNeq]; simp
    have hv2_N : v₂ ∈ Nset := by rw [hNeq]; simp
    have hu1v1 : u₁ ≠ v₁ := fun h => Finset.disjoint_left.mp hPN_disj hu1_P (h ▸ hv1_N)
    have hu1v2 : u₁ ≠ v₂ := fun h => Finset.disjoint_left.mp hPN_disj hu1_P (h ▸ hv2_N)
    have hu2v1 : u₂ ≠ v₁ := fun h => Finset.disjoint_left.mp hPN_disj hu2_P (h ▸ hv1_N)
    have hu2v2 : u₂ ≠ v₂ := fun h => Finset.disjoint_left.mp hPN_disj hu2_P (h ▸ hv2_N)
    rw [hPeq, Finset.sum_pair hu12] at hsumP
    rw [hNeq, Finset.sum_pair hv12] at hsumN
    have hu1_gt := (Finset.mem_filter.mp hu1_P).2
    have hu2_gt := (Finset.mem_filter.mp hu2_P).2
    have hv1_lt := (Finset.mem_filter.mp hv1_N).2
    have hv2_lt := (Finset.mem_filter.mp hv2_N).2
    have hdu1 : G.deg u₁ = 7 := by unfold PlaneTri.posExc at hsumP; omega
    have hdu2 : G.deg u₂ = 7 := by unfold PlaneTri.posExc at hsumP; omega
    have hdv1 : G.deg v₁ = 5 := by unfold PlaneTri.negExc at hsumN; omega
    have hdv2 : G.deg v₂ = 5 := by unfold PlaneTri.negExc at hsumN; omega
    have honly_iff : ∀ v : V, G.deg v ≠ 6 ↔ v = u₁ ∨ v = u₂ ∨ v = v₁ ∨ v = v₂ := by
      intro v; constructor
      · intro hne
        have hv_s : v ∈ G.suppV := by by_contra hn; exact hne (G.deg_eq_six_of_notMem v hn)
        have hv_u : v ∈ Pset ∪ Nset := by rw [hPN_union]; exact Finset.mem_filter.mpr ⟨hv_s, hne⟩
        rw [hPeq, hNeq] at hv_u
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv_u
        tauto
      · rintro (rfl | rfl | rfl | rfl) <;> omega
    have honly : ∀ v : V, G.deg v ≠ 6 → v = u₁ ∨ v = u₂ ∨ v = v₁ ∨ v = v₂ := fun v h => (honly_iff v).mp h
    obtain ⟨u, hu, v, hv, huv⟩ := lemma_nopair G G_p hG u₁ u₂ v₁ v₂ hu12 hv12 hdu1 hdu2 hdv1 hdv2 honly
    have hfinish : ∀ (a₁ a₂ b₁ b₂ : V),
        a₁ ≠ a₂ → a₁ ≠ b₁ → a₁ ≠ b₂ → a₂ ≠ b₁ → a₂ ≠ b₂ → b₁ ≠ b₂ →
        G.deg a₁ = 7 → G.deg a₂ = 7 → G.deg b₁ = 5 → G.deg b₂ = 5 →
        (∀ w : V, G.deg w ≠ 6 ↔ w = a₁ ∨ w = a₂ ∨ w = b₁ ∨ w = b₂) →
        G.toPlaneTri.adj a₁ b₁ →
        ∃ (a₁' a₂' b₁' b₂' : V),
          a₁' ≠ a₂' ∧ a₁' ≠ b₁' ∧ a₁' ≠ b₂' ∧ a₂' ≠ b₁' ∧ a₂' ≠ b₂' ∧ b₁' ≠ b₂' ∧
          G.deg a₁' = 7 ∧ G.deg a₂' = 7 ∧ G.deg b₁' = 5 ∧ G.deg b₂' = 5 ∧
          (∀ w : V, G.deg w ≠ 6 ↔ w = a₁' ∨ w = a₂' ∨ w = b₁' ∨ w = b₂') ∧
          ∃ e e₁ e₂ : D,
            G.T.vert e = a₁' ∧ G.T.head e = a₂' ∧
            G.T.vert e₁ = a₁' ∧ G.T.head e₁ = b₁' ∧
            G.T.vert e₂ = a₂' ∧ G.T.head e₂ = b₂' ∧
            ((G.T.rotVInv^[5] e₁ = e ∧ G.T.rotVInv^[2] (G.T.twin e) = e₂) ∨
             (G.T.rotVInv^[2] e₁ = e ∧ G.T.rotVInv^[5] (G.T.twin e) = e₂)) := by
      intro a₁ a₂ b₁ b₂ ha12 ha1b1 ha1b2 ha2b1 ha2b2 hb12 hda1 hda2 hdb1 hdb2 hao hpair1
      have hpair2 := lemma_pairs G a₁ a₂ b₁ b₂ ha12 ha1b1 ha1b2 ha2b1 ha2b2 hb12 hda1 hda2 hdb1 hdb2 (fun w h => (hao w).mp h) hpair1
      obtain ⟨e₁, he1v, he1h⟩ := hpair1
      obtain ⟨e₂, he2v, he2h⟩ := hpair2
      obtain ⟨e, hev, heh⟩ := no_nonadj_7755 G G_p hG a₁ a₂ b₁ b₂ ha12 ha1b1 ha1b2 ha2b1 ha2b2 hb12
        hda1 hda2 hdb1 hdb2 (fun w h => (hao w).mp h) e₁ e₂ he1v he1h he2v he2h
      have hshort : IsShortestDartPath G.T a₁ a₂ [e] :=
        ⟨⟨by simp, fun ⟨i, hi⟩ => by simp at hi⟩, hev, heh,
         fun Q hQ _ _ => by simp only [List.length_singleton]; exact Nat.pos_of_ne_zero (by intro h; exact hQ.1 (List.eq_nil_of_length_eq_zero h))⟩
      obtain ⟨_, _, _, hgaps⟩ := lemma_strip G a₁ a₂ b₁ b₂ ha12 ha1b1 ha1b2 ha2b1 ha2b2 hb12
        hda1 hda2 hdb1 hdb2 (fun w h => (hao w).mp h) e₁ e₂ he1v he1h he2v he2h [e] hshort
      exact ⟨a₁, a₂, b₁, b₂, ha12, ha1b1, ha1b2, ha2b1, ha2b2, hb12, hda1, hda2, hdb1, hdb2, hao,
        e, e₁, e₂, hev, heh, he1v, he1h, he2v, he2h, by simpa using hgaps⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at huv
    · exact hfinish u₁ u₂ v₁ v₂ hu12 hu1v1 hu1v2 hu2v1 hu2v2 hv12 hdu1 hdu2 hdv1 hdv2 honly_iff huv
    · exact hfinish u₁ u₂ v₂ v₁ hu12 hu1v2 hu1v1 hu2v2 hu2v1 hv12.symm hdu1 hdu2 hdv2 hdv1
        (fun w => (honly_iff w).trans (by tauto)) huv
    · exact hfinish u₂ u₁ v₁ v₂ hu12.symm hu2v1 hu2v2 hu1v1 hu1v2 hv12 hdu2 hdu1 hdv1 hdv2
        (fun w => (honly_iff w).trans (by tauto)) huv
    · exact hfinish u₂ u₁ v₂ v₁ hu12.symm hu2v2 hu2v1 hu1v2 hu1v1 hv12.symm hdu2 hdu1 hdv2 hdv1
        (fun w => (honly_iff w).trans (by tauto)) huv

/-- **Proposition 6.6 (`p2`) on `gluedPhysPlane P`**: in addition to the Fan `(8, 5, 5)` or
Zigzag `(7, 7, 5, 5)` structure, in the Zigzag case both `oppLeft e` and `oppRight e` lie in
`gluedPhysV C`, and the central zigzag diagonal dart `e` is physical! -/
theorem prop_p2_glued {C : ContainerData} (P : PhysicalComplex C)
    (hP2 : (gluedPlaneTri P).totalP = 2) :
    let G := gluedHomotopyDiskPlane P
    (∃ (O v₁ v₂ : GluedVert C),
      O ≠ v₁ ∧ O ≠ v₂ ∧ v₁ ≠ v₂ ∧
      G.deg O = 8 ∧ G.deg v₁ = 5 ∧ G.deg v₂ = 5 ∧
      (∀ v : GluedVert C, G.deg v ≠ 6 ↔ v = O ∨ v = v₁ ∨ v = v₂) ∧
      ∃ d₁ d₂ : GluedDart C P,
        G.T.vert d₁ = O ∧ G.T.head d₁ = v₁ ∧
        G.T.vert d₂ = O ∧ G.T.head d₂ = v₂ ∧
        G.T.rotVInv^[4] d₁ = d₂) ∨
    (∃ (u₁ u₂ v₁ v₂ : GluedVert C),
      u₁ ≠ u₂ ∧ u₁ ≠ v₁ ∧ u₁ ≠ v₂ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂ ∧ v₁ ≠ v₂ ∧
      G.deg u₁ = 7 ∧ G.deg u₂ = 7 ∧ G.deg v₁ = 5 ∧ G.deg v₂ = 5 ∧
      (∀ v : GluedVert C, G.deg v ≠ 6 ↔ v = u₁ ∨ v = u₂ ∨ v = v₁ ∨ v = v₂) ∧
      ∃ e e₁ e₂ : GluedDart C P,
        G.T.vert e = u₁ ∧ G.T.head e = u₂ ∧
        G.T.vert e₁ = u₁ ∧ G.T.head e₁ = v₁ ∧
        G.T.vert e₂ = u₂ ∧ G.T.head e₂ = v₂ ∧
        G.toPlaneTri.oppLeft e ∈ gluedPhysV C ∧
        G.toPlaneTri.oppRight e ∈ gluedPhysV C ∧
        (∃ dp : PhysDart C P, e = .phys dp) ∧
        ((G.T.rotVInv^[5] e₁ = e ∧ G.T.rotVInv^[2] (G.T.twin e) = e₂) ∨
         (G.T.rotVInv^[2] e₁ = e ∧ G.T.rotVInv^[5] (G.T.twin e) = e₂))) := by
  let G := gluedHomotopyDiskPlane P
  let Gp := gluedPhysPlane P
  rcases prop_p2 G Gp rfl (glued_deg_ge_four P) hP2 with hfan | ⟨u₁, u₂, v₁, v₂, hu12, hu1v1, hu1v2, hu2v1, hu2v2, hv12,
      hdu1, hdu2, hdv1, hdv2, honly, e, e₁, e₂, hev, heh, he1v, he1h, he2v, he2h, hgaps⟩
  · exact Or.inl hfan
  · right
    have hu1_p : u₁ ∈ gluedPhysV C := Gp.supp_sub_phys (by by_contra h; have := Gp.deg_eq_six_of_notMem u₁ h; change G.deg u₁ = 6 at this; omega)
    have hu2_p : u₂ ∈ gluedPhysV C := Gp.supp_sub_phys (by by_contra h; have := Gp.deg_eq_six_of_notMem u₂ h; change G.deg u₂ = 6 at this; omega)
    have hv1_p : v₁ ∈ gluedPhysV C := Gp.supp_sub_phys (by by_contra h; have := Gp.deg_eq_six_of_notMem v₁ h; change G.deg v₁ = 6 at this; omega)
    have hv2_p : v₂ ∈ gluedPhysV C := Gp.supp_sub_phys (by by_contra h; have := Gp.deg_eq_six_of_notMem v₂ h; change G.deg v₂ = 6 at this; omega)
    have hphys_of_3 : ∀ w a b c : GluedVert C, a ∈ gluedPhysV C → b ∈ gluedPhysV C → c ∈ gluedPhysV C →
        a ≠ b → a ≠ c → b ≠ c →
        G.toPlaneTri.adj w a → G.toPlaneTri.adj w b → G.toPlaneTri.adj w c → w ∈ gluedPhysV C := by
      intro w a b c ha hb hc hab hac hbc hwa hwb hwc
      by_contra hnot
      have hle2 := glued_ext_vert_phys_nbrs_le_two P w hnot {a, b, c}
        (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption)
      have hc3 : ({a, b, c} : Finset (GluedVert C)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      omega
    let hGS : SimplePlaneTri (GluedDart C P) (GluedVert C) := gluedSimplePlaneTri P
    have hm12 : G.toPlaneTri.oppLeft e ∈ gluedPhysV C ∧ G.toPlaneTri.oppRight e ∈ gluedPhysV C := by
      rcases hgaps with ⟨hg1, hg2⟩ | ⟨hg1, hg2⟩
      · have hte_eq : G.T.rotVInv^[5] e₂ = G.T.twin e := by
          have h2 := congrArg (G.T.rotVInv^[5]) hg2
          rw [← Function.iterate_add_apply, show 5 + 2 = G.deg (G.T.vert (G.T.twin e)) by
            rw [show G.T.vert (G.T.twin e) = u₂ from heh, hdu2], rotVInv_pow_deg] at h2
          exact h2.symm
        have hoR_adj_v1 : G.toPlaneTri.adj (G.toPlaneTri.oppRight e) v₁ := by
          have := oppRight_eq_nbr7 hGS (u := u₁) (e₀ := e₁) hdu1 he1v 5
          change G.toPlaneTri.oppRight (G.T.rotVInv^[5] e₁) = nbr7 G.T e₁ ((5 : Fin 7) + 1) at this
          rw [hg1] at this; rw [this]
          have h60 : (5 : Fin 7) + 1 = 6 := by decide
          rw [h60, show v₁ = nbr7 G.T e₁ 0 by unfold nbr7; exact he1h.symm]
          exact (nbr7_adj_iff hGS (u := u₁) (e₀ := e₁) hdu1 he1v 6 0).mpr (Or.inl (by decide))
        have hoL_adj_v2 : G.toPlaneTri.adj (G.toPlaneTri.oppLeft e) v₂ := by
          have := oppRight_eq_nbr7 hGS (u := u₂) (e₀ := e₂) hdu2 he2v 5
          change G.toPlaneTri.oppRight (G.T.rotVInv^[5] e₂) = nbr7 G.T e₂ ((5 : Fin 7) + 1) at this
          rw [hte_eq, oppRight_twin] at this; rw [this]
          have h60 : (5 : Fin 7) + 1 = 6 := by decide
          rw [h60, show v₂ = nbr7 G.T e₂ 0 by unfold nbr7; exact he2h.symm]
          exact (nbr7_adj_iff hGS (u := u₂) (e₀ := e₂) hdu2 he2v 6 0).mpr (Or.inl (by decide))
        refine ⟨hphys_of_3 _ u₁ u₂ v₂ hu1_p hu2_p hv2_p hu12 hu1v2 hu2v2
            (G.toPlaneTri.adj_symm (hev ▸ G.toPlaneTri.adj_vert_oppLeft e))
            (G.toPlaneTri.adj_symm (heh ▸ G.toPlaneTri.adj_head_oppLeft e)) hoL_adj_v2,
          hphys_of_3 _ u₁ u₂ v₁ hu1_p hu2_p hv1_p hu12 hu1v1 hu2v1
            (G.toPlaneTri.adj_symm (hev ▸ G.toPlaneTri.adj_vert_oppRight e))
            (G.toPlaneTri.adj_symm (heh ▸ G.toPlaneTri.adj_head_oppRight e)) hoR_adj_v1⟩
      · have hte_eq : G.T.rotVInv^[2] e₂ = G.T.twin e := by
          have h2 := congrArg (G.T.rotVInv^[2]) hg2
          rw [← Function.iterate_add_apply, show 2 + 5 = G.deg (G.T.vert (G.T.twin e)) by
            rw [show G.T.vert (G.T.twin e) = u₂ from heh, hdu2], rotVInv_pow_deg] at h2
          exact h2.symm
        have hoL_adj_v1 : G.toPlaneTri.adj (G.toPlaneTri.oppLeft e) v₁ := by
          have := oppLeft_eq_nbr7 hGS (u := u₁) (e₀ := e₁) hdu1 he1v 2
          change G.toPlaneTri.oppLeft (G.T.rotVInv^[2] e₁) = nbr7 G.T e₁ ((2 : Fin 7) + 6) at this
          rw [hg1] at this; rw [this]
          have h10 : (2 : Fin 7) + 6 = 1 := by decide
          rw [h10, show v₁ = nbr7 G.T e₁ 0 by unfold nbr7; exact he1h.symm]
          exact (nbr7_adj_iff hGS (u := u₁) (e₀ := e₁) hdu1 he1v 1 0).mpr (Or.inr (by decide))
        have hoR_adj_v2 : G.toPlaneTri.adj (G.toPlaneTri.oppRight e) v₂ := by
          have := oppLeft_eq_nbr7 hGS (u := u₂) (e₀ := e₂) hdu2 he2v 2
          change G.toPlaneTri.oppLeft (G.T.rotVInv^[2] e₂) = nbr7 G.T e₂ ((2 : Fin 7) + 6) at this
          rw [hte_eq, oppLeft_twin] at this; rw [this]
          have h10 : (2 : Fin 7) + 6 = 1 := by decide
          rw [h10, show v₂ = nbr7 G.T e₂ 0 by unfold nbr7; exact he2h.symm]
          exact (nbr7_adj_iff hGS (u := u₂) (e₀ := e₂) hdu2 he2v 1 0).mpr (Or.inr (by decide))
        refine ⟨hphys_of_3 _ u₁ u₂ v₁ hu1_p hu2_p hv1_p hu12 hu1v1 hu2v1
            (G.toPlaneTri.adj_symm (hev ▸ G.toPlaneTri.adj_vert_oppLeft e))
            (G.toPlaneTri.adj_symm (heh ▸ G.toPlaneTri.adj_head_oppLeft e)) hoL_adj_v1,
          hphys_of_3 _ u₁ u₂ v₂ hu1_p hu2_p hv2_p hu12 hu1v2 hu2v2
            (G.toPlaneTri.adj_symm (hev ▸ G.toPlaneTri.adj_vert_oppRight e))
            (G.toPlaneTri.adj_symm (heh ▸ G.toPlaneTri.adj_head_oppRight e)) hoR_adj_v2⟩
    have he_phys : ∃ dp : PhysDart C P, e = .phys dp :=
      glued_dart_is_phys_of_three_phys_verts P e (hev ▸ hu1_p) (heh ▸ hu2_p) hm12.1
    exact ⟨u₁, u₂, v₁, v₂, hu12, hu1v1, hu1v2, hu2v1, hu2v2, hv12,
      hdu1, hdu2, hdv1, hdv2, honly, e, e₁, e₂, hev, heh, he1v, he1h, he2v, he2h,
      hm12.1, hm12.2, he_phys, hgaps⟩

end ExcessTwoProp

end Conjectures.ArxivProblems.TriangularMinusOneAux
