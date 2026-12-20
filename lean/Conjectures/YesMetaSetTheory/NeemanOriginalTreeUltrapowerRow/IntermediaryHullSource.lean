import YesMetaZFC.Model.SetTheory.Embedding.Range
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence

/-! # The source of a successor step after a drop in the witness

In Diagram 15 of Neeman §4.2, the map from (P_\zeta\parallel\theta_\zeta)
to (K_\zeta) is obtained by taking the unique inverse image along the hull
uncollapse. For finite powers of the critical point, the common low rank
and the fixed points of the uncollapse give agreement with the owner map.
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Build the internal graph of the factor through the hull uncollapse from
    range containment. The same graph agrees with the owner map on every
    finite-power test used by the extender copy. -/
theoremₛ it_intermediary_hull_source_l
    {ω κ K X R Y N α V a b c π k σ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a c X N π) (uncollapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b c Y N k)
    (range : ∀ x y, Rd_entry_d x y π → ∃ v, Rd_entry_d v y k)
    (hV : M.mem V X) (rank : Vr_d X α V) (limit : M.IsLimitOrdinal α)
    (κV : M.mem κ V)
    (fixed : ∀ x y, M.mem x V → Rd_entry_d x y π → Rd_entry_d y y k)
    (agree : ∀ x y, M.mem x V → Rd_entry_d x y π → Rd_entry_d x y σ) :
    ∃ φ, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a b X Y φ ∧
      (∀ x v, Rd_entry_d x v φ ↔ ∃ y, Rd_entry_d x y π ∧ Rd_entry_d v y k) ∧
      It_comp_d φ k π ∧ Ea_maps_d ω κ X φ σ := by
  obtainₛ φ, graph, read := ⟪x ∈ X ↦ v ∈ Y |
    ∃ y, rd_entry0_sat_l(x,y,π) ∧ rd_entry0_sat_l(v,y,k)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    obtain ⟨y, _, xy⟩ := left.1.1.2.2 x hx
    obtain ⟨v, vy⟩ := range x y xy
    exact ⟨v, y, xy, vy⟩
  case unique =>
    rintro x _ v w ⟨y, xy, vy⟩ ⟨z, xz, wz⟩
    have same := left.1.1.1.2 x y z xy xz
    exact uncollapse.1.2 v w z (same ▸ vy) wz
  case bound =>
    rintro x v _ ⟨y, _, vy⟩
    exact uncollapse.1.1.input_mem_of_pairMember vy
  have spec x v : Rd_entry_d x v φ ↔ ∃ y, Rd_entry_d x y π ∧ Rd_entry_d v y k :=
    (read x v).trans ⟨And.right, fun ⟨y, xy, vy⟩ =>
      ⟨left.1.1.input_mem_of_pairMember xy, y, xy, vy⟩⟩
  have commute x v y (xv : Rd_entry_d x v φ) (vy : Rd_entry_d v y k) : Rd_entry_d x y π := by
    obtain ⟨z, xz, vz⟩ := (spec x v).mp xv
    exact uncollapse.1.1.1.2 v z y vz vy ▸ xz
  have elementary := smap_factor_l (kp_pair_l (ZF.modelsKP Z)) Z left uncollapse graph commute
  refine ⟨φ, elementary, spec, ⟨left.1.1.1.1, fun x y => ⟨?_, ?_⟩⟩, ?_⟩
  · intro xy
    obtain ⟨v, vy⟩ := range x y xy
    exact ⟨v, (spec x v).mpr ⟨y, xy, vy⟩, vy⟩
  · rintro ⟨v, xv, vy⟩
    exact commute x v y xv vy
  · intro n D A B hn space hA sub hAB
    have low := (source.rank_agree_l Z hV rank limit κV n D A hn space sub).mpr hA
    obtain ⟨y, Ay, By⟩ := (spec A B).mp hAB
    have eq := uncollapse.1.2 y B y (fixed A y low Ay) By
    exact eq ▸ agree A y low Ay

end YesMetaZFC.SetTheory.LargeCardinal
