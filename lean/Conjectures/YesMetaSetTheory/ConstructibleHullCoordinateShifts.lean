import YesMetaZFC.Model.SetTheory.EM.ElementaryShifts
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.SetTheory.InnerModel.GCH.Model
import YesMetaZFC.SetTheory.Collapse.Mostowski
import Conjectures.YesMetaSetTheory.ConstructibleHullCoordinateShifts.CoordinateGraphs

theorem Conjectures.YesMetaSetTheory.ConstructibleHullCoordinateShifts :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {C : M.Domain} {ι : Type _}
  (ZC : M.Models YesMetaZFC.SetTheory.ZFC) {κ ω c R B u : M.Domain}
  (hn : Nonempty {x : M.Domain // M.mem x C})
  (γ : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain)
  (e : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain →
    (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain)
  (lt : ι → ι → Prop) (U : ι → M.Domain),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC))
  M.IsOmega ω →
  YesMetaZFC.SetTheory.Internal.Omega_std_d ω →
  M.IsCardinal I κ → M.mem ω κ →
  YesMetaZFC.SetTheory.InnerModel.Jh_value_d κ C →
  (∀ x, M.IsOrdinal x → (M.mem x C ↔ M.mem x κ)) →
  M.IsOrdinal γ.val →
  @YesMetaZFC.SetTheory.Pe_d (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn)
    (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn) e →
  M.mem γ.val (e γ).val →
  (∀ x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain, M.mem x.val γ.val → e x = x) →
  (∀ p (x : (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain), M.mem x.val (U p) → e x = x) →
  (∀ p, M.MemberSubset (U p) C) →
  (∀ p q, lt p q → M.MemberSubset (U q) (U p)) →
  (∀ p, M.CardinalLessOrEqual I κ (U p)) →
  (∀ p q, lt p q → ∀ x, M.mem x (U q) →
    M.IsCardinal I x ∧ ∃ A, M.MemberSubset A (U p) ∧ M.MemberSubset A x ∧
      M.CardinalLessOrEqual I x A) →
  (∀ p q, p = q ∨ lt p q ∨ lt q p) →
  YesMetaZFC.SetTheory.Internal.Smem_d I c C R →
  M.MemberSubset B γ.val → M.mem u γ.val →
  (∀ p q, lt p q →
    ∃ X Y F G, M.MemberSubset (U p) X ∧ M.MemberSubset γ.val Y ∧ M.MemberSubset (U q) Y ∧
      M.MemberSubset Y X ∧ M.MemberSubset X C ∧ ¬ M.mem γ.val X ∧
      YesMetaZFC.SetTheory.Mc_iso_d X C F ∧ M.IsSetBijectionFromTo I G C X ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω c c C C G ∧
      (∀ x y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y G ↔
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y x F) ∧
      ∀ x, M.mem x Y → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x G) ∧
  (∃ s : ι → (YesMetaZFC.SetTheory.InnerModel.rt_model_l C hn).Domain,
    (∀ p, M.IsOrdinal (s p).val ∧ M.mem γ.val (s p).val) ∧
    (∀ p q, lt p q → M.mem (s p).val (s q).val) ∧
    ∀ H : M.Domain, (∀ x, M.mem x H ↔ ∃ p, (s p).val = x) →
      YesMetaZFC.SetTheory.Internal.Mc_shift_d I ω c C B u H ∧
      YesMetaZFC.SetTheory.Internal.Mc_indiscernible_d I ω c C B u H) := by
  intro M C ι ZC κ ω c R B u hn γ e lt U I
    hw standard card wκ layer height ordγ elem moved fixedLower fixedTail contained descending
    full dense compare model param default
  let z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  have tails : YesMetaZFC.SetTheory.InnerModel.SharpDevlinTails_d ZC hn lt κ ω γ e U :=
    ⟨hw, card, wκ, layer, height, ordγ, elem, moved, fixedLower, fixedTail, descending, full,
      dense, fun a _ p =>
        YesMetaZFC.SetTheory.InnerModel.sharp_ordinal_hull_exists_l
          z hw standard card.1 layer a (contained p)⟩
  refine ⟨?_, tails.coordinate_shifts_l ZC compare standard model param default⟩
  intro p q pq
  obtain ⟨X, Y, F, G, hp, hq, sub, iso, inv, map, reverse, fixed⟩ :=
    YesMetaZFC.SetTheory.InnerModel.sharp_nested_hull_graph_l ZC hw standard model card wκ
      layer height γ ordγ (contained p) (descending p q pq) (full p) (dense p q pq)
  have omitted : ¬ M.mem γ.val X := by
    intro hit
    have same := hp.fixed_l elem fixedLower (fixedTail p) γ hit
    rw [same] at moved
    exact YesMetaZFC.SetTheory.KP.mem_irrefl_d (YesMetaZFC.SetTheory.ZF.modelsKP z) γ.val moved
  exact ⟨X, Y, F, G, hp.tail, hq.lower, hq.tail, sub, hp.subset, omitted, iso, inv, map, reverse, fixed⟩
