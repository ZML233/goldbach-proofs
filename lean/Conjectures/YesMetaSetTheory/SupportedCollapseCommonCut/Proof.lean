import YesMetaZFC.SetTheory.Collapse.TransitiveImage

/-! # Finite support and the common part of the collapsing maps

Neeman, Claim 4.5.3. The two support hulls have the same trace on a transitive
cut. Their collapse maps coincide there, and the images of the trace form
the same transitive set in both collapses.
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- Sets whose members lie in the common cut have the same collapse value
relative to either hull. The set itself may have rank at the boundary of the cut. -/
theoremₛ mc_value_subsets_on_common_cut_l (K : M.Models KPi) {H H' T a y : M.Domain}
    (hT : M.TransitiveSet T)
    (agree : ∀ x, M.mem x T → (M.mem x H ↔ M.mem x H'))
    (hsub : M.MemberSubset a T) : Mc_value_d H a y ↔ Mc_value_d H' a y := by
  let ext := (KPi.models_iff_l.mp K).1.1
  let ρ := ((mc_env_l H).push H').push T
  let φ : UnarySchema 3 := { code := closedₛ (.forallE
    (.imp (Formula.subset (.bound 1) (.bound 2))
      (.iff (mc_value_m (.bound 4) (.bound 1) .newest)
        (mc_value_m (.bound 3) (.bound 1) .newest)))) }
  have sat x : φ.denote ρ x ↔ ∀ z, M.MemberSubset x T →
      (Mc_value_d H x z ↔ Mc_value_d H' x z) := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_subset_iff, Formula.satisfies_iff_iff, mc_value_sat_l ext] <;> rfl
  apply (sat a).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ a) y hsub
  intro a ih
  apply (sat a).mpr
  intro v ha
  have equal {p q : M.Domain} (hp : Mc_value_d H a p) (hq : Mc_value_d H' a q) : p = q := by
    apply ext.eq_of_same_members
    intro z
    rw [mc_value_equation_l K hp z, mc_value_equation_l K hq z]
    constructor
    · rintro ⟨b, hb, bh, bz⟩
      have bt := ha b hb
      exact ⟨b, hb, (agree b bt).mp bh, ((sat b).mp (ih b hb) z (hT b bt)).mp bz⟩
    · rintro ⟨b, hb, bh, bz⟩
      have bt := ha b hb
      exact ⟨b, hb, (agree b bt).mpr bh, ((sat b).mp (ih b hb) z (hT b bt)).mpr bz⟩
  constructor
  · intro hv
    obtain ⟨q, hq⟩ := mc_value_exists_l K H' a
    exact (equal hv hq).symm ▸ hq
  · intro hv
    obtain ⟨p, hp⟩ := mc_value_exists_l K H a
    exact (equal hp hv) ▸ hp

/-- The actual collapse of the common trace lies in both collapse ranges.
Its graph is the restriction of either collapse graph, so a point in the
common collapsed segment also has the same image under both inverse maps. -/
theoremₛ Mc_iso_d.common_cut_l (K : M.Models KPi) {H H' B B' F F' T : M.Domain}
    (left : Mc_iso_d H B F) (right : Mc_iso_d H' B' F')
    (hB : M.TransitiveSet B) (hB' : M.TransitiveSet B') (hT : M.TransitiveSet T)
    (agree : ∀ x, M.mem x T → (M.mem x H ↔ M.mem x H')) :
    ∃ A C G, (∀ x, M.mem x A ↔ M.mem x H ∧ M.mem x T) ∧ M.TransitiveSet C ∧
      Mc_iso_d A C G ∧ M.MemberSubset C B ∧ M.MemberSubset C B' ∧
      (∀ x y, Rd_entry_d x y G ↔ M.mem x T ∧ Rd_entry_d x y F) ∧
      (∀ x y, Rd_entry_d x y G ↔ M.mem x T ∧ Rd_entry_d x y F') := by
  let k := (KPi.models_iff_l.mp K).1
  obtain ⟨A, hA⟩ := KP.intersection_exists_d k H T
  have extA : Mc_ext_d A := by
    intro a ha b hb same
    have ha' := (hA a).mp ha
    have hb' := (hA b).mp hb
    apply left.source_ext_l k hB a ha'.1 b hb'.1
    intro z zh
    exact ⟨fun za => (same z ((hA z).mpr ⟨zh, hT a ha'.2 z za⟩)).mp za,
      fun zb => (same z ((hA z).mpr ⟨zh, hT b hb'.2 z zb⟩)).mpr zb⟩
  obtain ⟨C, G, hC, collapse, _⟩ := mc_collapse_l K extA
  have restrict {X Y J : M.Domain} (iso : Mc_iso_d X Y J) (hY : M.TransitiveSet Y)
      (trace : ∀ x, M.mem x T → (M.mem x A ↔ M.mem x X)) :
      ∀ x y, Rd_entry_d x y G ↔ M.mem x T ∧ Rd_entry_d x y J := by
    intro x y
    constructor
    · intro xy
      have xa := (collapse.function.bound_l xy).1
      have xt := ((hA x).mp xa).2
      obtain ⟨z, _, xz⟩ := iso.function.2.1 x ((trace x xt).mp xa)
      have hy := (mc_value_subsets_on_common_cut_l K hT trace (hT x xt)).mp
        (collapse.toMc_map_d.canonical_l K hC xy)
      have eq := mc_value_unique_l K hy (iso.toMc_map_d.canonical_l K hY xz)
      exact ⟨xt, eq.symm ▸ xz⟩
    · rintro ⟨xt, xy⟩
      have xa := (trace x xt).mpr (iso.function.bound_l xy).1
      obtain ⟨z, _, xz⟩ := collapse.function.2.1 x xa
      have hy := (mc_value_subsets_on_common_cut_l K hT trace (hT x xt)).mpr
        (iso.toMc_map_d.canonical_l K hY xy)
      have eq := mc_value_unique_l K hy (collapse.toMc_map_d.canonical_l K hC xz)
      exact eq.symm ▸ xz
  have trace_left x (hx : M.mem x T) : M.mem x A ↔ M.mem x H :=
    ⟨fun a => ((hA x).mp a).1, fun h => (hA x).mpr ⟨h, hx⟩⟩
  have read_left := restrict left hB trace_left
  have read_right := restrict right hB' (fun x hx => (trace_left x hx).trans (agree x hx))
  refine ⟨A, C, G, hA, hC, collapse, ?_, ?_, read_left, read_right⟩
  · intro y hy
    obtain ⟨x, xy⟩ := collapse.onto y hy
    exact (left.function.bound_l ((read_left x y).mp xy).2).2
  · intro y hy
    obtain ⟨x, xy⟩ := collapse.onto y hy
    exact (right.function.bound_l ((read_right x y).mp xy).2).2

end YesMetaZFC.SetTheory
