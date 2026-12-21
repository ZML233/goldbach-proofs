module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.UniformLeafIso
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.General

section

public section

namespace DiameterSix
open SimpleGraph Graph UniformLeafColoring
noncomputable section
universe u v

theorem order_eq {U : Type u} {V : Type v} [Fintype U] [Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V} (g : G.IsTree) (h : H.IsTree)
    (hx : OrdinaryCSFEq G H) : Fintype.card U = Fintype.card V := by
  classical
  exact order_eq_of_signedPowerCoeff_eq (signedPowerCoeff_eq_of_ordinaryCSFEq g h hx)

theorem adj_iff_ne {W : Type*} [Fintype W] {T : SimpleGraph W} (c : T.Connected) (d : T.diam ≤ 1)
      (a b : W) : T.Adj a b ↔ a ≠ b := by
    refine ⟨Adj.ne, fun hn => dist_eq_one_iff_adj.mp ?_⟩
    letI : Nonempty W := c.nonempty
    have hl := dist_le_diam (u := a) (v := b) (connected_iff_ediam_ne_top.mp c)
    have hp := Nat.pos_of_ne_zero (fun he => hn (c.dist_eq_zero_iff.mp he))
    omega

theorem reconstruct_diam_le_one {U : Type u} {V : Type v} [Fintype U] [Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V} (g : G.IsTree) (h : H.IsTree)
    (hd : G.diam ≤ 1) (hx : OrdinaryCSFEq G H) : Nonempty (G ≃g H) := by
  classical
  have hdH : H.diam ≤ 1 := (diam_eq_of_ordinaryCSFEq g h hx) ▸ hd
  let i := Fintype.equivOfCardEq (order_eq g h hx)
  exact ⟨⟨i, by intro a b; rw [adj_iff_ne h.connected hdH, adj_iff_ne g.connected hd, i.injective.ne_iff]⟩⟩

theorem reconstruct_diam_four {U : Type u} {V : Type v} [Fintype U] [Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V} (g : G.IsTree) (h : H.IsTree)
    (hd : G.diam = 4) (hx : OrdinaryCSFEq G H) : Nonempty (G ≃g H) := by
  classical
  haveI : Nontrivial U := by
    by_contra! hs
    letI : Subsingleton U := hs
    letI : Nonempty U := g.connected.nonempty
    obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
    rw [Subsingleton.elim b a, dist_self] at hab
    omega
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
    ((order_eq g h hx) ▸ Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial U from inferInstance))
  have g' := attachLeaves_isTree G (Prod.fst : U × Fin 1 → U) g
  have h' := attachLeaves_isTree H (Prod.fst : V × Fin 1 → V) h
  have d' : (extend G 1).diam = 6 := by rw [extend_diam g (by decide : 0 < 1), hd]
  obtain ⟨i⟩ := diameterSix_against_arbitrary _ _ g' h' d' (preserve 1 hx)
  exact iso_reflect g.connected h.connected (by decide) i


theorem diam_lt_card {W : Type*} [Fintype W] {T : SimpleGraph W}
    (c : T.Connected) : T.diam < Fintype.card W := by
  letI : Nonempty W := c.nonempty
  obtain ⟨a,b,hab⟩ := T.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := c.exists_walk_length_eq_dist a b
  have hl := (p.isPath_of_length_eq_dist hp).length_lt_natCard
  simpa only [Nat.card_eq_fintype_card, hp, hab] using hl

theorem reconstruct_diam_two {U : Type u} {V : Type v} [Fintype U] [Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V} (g : G.IsTree) (h : H.IsTree)
    (hd : G.diam = 2) (hx : OrdinaryCSFEq G H) : Nonempty (G ≃g H) := by
  classical
  have hg := diam_lt_card g.connected
  haveI : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
    ((order_eq g h hx) ▸ Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial U from inferInstance))
  have g' := attachLeaves_isTree G (Prod.fst : U × Fin 1 → U) g
  have h' := attachLeaves_isTree H (Prod.fst : V × Fin 1 → V) h
  have d' : (extend G 1).diam = 4 := by rw [extend_diam g (by decide : 0 < 1), hd]
  obtain ⟨i⟩ := reconstruct_diam_four g' h' d' (preserve 1 hx)
  exact iso_reflect g.connected h.connected (by decide) i

end
end DiameterSix
end
end
