import YesMetaZFC.SetTheory.Card.Aleph.Basic
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import Conjectures.YesMetaSetTheory.SharpBoundedPredicateTraceAndCode.SeedPredicateShift
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.ActivePredicate
import Conjectures.YesMetaSetTheory.SharpMomegaRelativeExtenderDoubleSuccessor.SequencePredicateReadback
import Conjectures.YesMetaSetTheory.SharpMomegaRelativeExtenderDoubleSuccessor.SequenceDoubleSuccessor

theorem Conjectures.YesMetaSetTheory.SharpMomegaRelativeExtenderDoubleSuccessor :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF) {E : M.Domain},
  let L := YesMetaZFC.SetTheory.InnerModel.ja_model_l Z E
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.InnerModel.ja_model_zf_l Z E))
  ∀ {ω S a X F zero one A : M.Domain}
    (c d α k : L.Domain)
    (first : L.IsCardinalSuccessor I d c) (second : L.IsCardinalSuccessor I α d)
    (hw : M.IsOmega ω) (tc : YesMetaZFC.SetTheory.Tc_d E S)
    (coordinates : ∀ p, M.mem p E → ∃ i x y b T,
      M.IsOrdinal i ∧ YesMetaZFC.SetTheory.InnerModel.Rd_triple_d p i x y ∧
        M.IsOrdinal b ∧ YesMetaZFC.SetTheory.InnerModel.Ja_value_d E b T ∧ M.mem x T ∧ M.mem y T)
    (oa : M.IsOrdinal a) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d E a X)
    (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d α.val X)
    (active : YesMetaZFC.SetTheory.InnerModel.Momega_active_predicate_d X E F zero one A)
    {ι : Type _} (C Y β g : ι → M.Domain)
    (stage : ∀ i, YesMetaZFC.SetTheory.InnerModel.Relative.SharpSeedLayerMap_d Z S (C i) (Y i) (β i) (g i))
    (compatible : ∀ i j a b c,
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b (g i) →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c (g j) → b = c)
    (domainCofinal : ∀ t, M.IsOrdinal t → ∃ i, M.mem t (C i))
    (imageC : ∃ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d c.val k.val (g i)) (movesC : c ≠ k),
    ∃ (e : L.Domain → L.Domain) (s p : L.Domain),
      YesMetaZFC.SetTheory.Pe_d (M := L) (N := L) e ∧
      (∀ x y : L.Domain, e x = y ↔ ∃ i, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x.val y.val (g i)) ∧
      s.val = E ∧ e s = s ∧ e c = k ∧
      L.IsCardinalSuccessor I (e d) k ∧ L.IsCardinalSuccessor I (e α) (e d) ∧
      YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d E α.val p.val ∧
      YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d E (e α).val (e p).val ∧
      YesMetaZFC.SetTheory.InnerModel.Ja_value_d p.val a X ∧
      YesMetaZFC.SetTheory.InnerModel.Momega_active_predicate_d X p.val F zero one A ∧
      ∀ i x y t, YesMetaZFC.SetTheory.InnerModel.Rd_triple_d t i x y →
        (M.mem t (e p).val ↔ M.mem t E ∧ M.mem i (e α).val) := by
  intro M Z E
  dsimp only
  intro ω S a X F zero one A c d α k first second hw tc coordinates oa level height active
    ι C Y β g stage compatible domainCofinal imageC movesC
  exact YesMetaZFC.SetTheory.InnerModel.sharp4MOmega_sequence_double_successor_l
    Z (E := E) c d α k first second hw tc coordinates oa level height active
    C Y β g stage compatible domainCofinal imageC movesC
