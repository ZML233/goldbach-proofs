import Conjectures.YesMetaSetTheory.NeemanPenaltyCriticalSchedule.TreePrefixRead
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxDirectedLimitHeight
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit

theorem Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l C))
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let map := YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  let appliesBefore := fun (β i : M.Domain) => ∃ j, M.mem j β ∧ M.SuccessorOf j i
  let tables := fun (a α T Q G E A K N L D : M.Domain) =>
    YesMetaZFC.SetTheory.LargeCardinal.It_order_d α T ∧ M.mem a α ∧
    (∀ i j, (M.mem j a ∨ j = a) → M.mem i j → entry i j T) ∧
    M.IsSetFunction I Q ∧ M.IsDomainOf I α Q ∧ M.IsSetFunction I G ∧
    (∀ i j f, map G i j f → entry i j T) ∧
    (∀ i j f r, map G i j f → (M.mem r a ∨ r = a) → entry i r T → entry r j T → i = r) ∧
    M.IsSetFunction I E ∧
    (∀ i, (∃ p, entry i p E) ↔ (i = a ∨ M.mem a i) ∧ appliesBefore α i) ∧
    M.IsSetFunction I A ∧ (∀ j b, entry j b A → M.mem j α ∧ M.mem a j) ∧
    M.IsSetFunction I K ∧ M.IsDomainOf I α K ∧ M.IsSetFunction I N ∧
    (∀ i, (∃ ν, entry i ν N) ↔ appliesBefore α i) ∧ M.IsSetFunction I L ∧
    (∀ i, (∃ lambdaValue, entry i lambdaValue L) ↔ appliesBefore α i) ∧
    (∀ i, M.mem i D → M.mem i α ∧ M.mem a i) ∧
    (∀ i j f r, map G i j f → M.mem r D → entry i r T → entry r j T → r = i)
  ∀ {a α T Q G E A K N L D β : M.Domain},
    tables a α T Q G E A K N L D → M.mem β α → M.mem a β →
    ∃ U Q' G' E' A' K' N' L' D',
      tables a β U Q' G' E' A' K' N' L' D' ∧
      (∀ i j, entry i j U ↔ entry i j T ∧ M.mem j β) ∧
      (∀ i c, entry i c Q' ↔ M.mem i β ∧ entry i c Q) ∧
      (∀ i j f, map G' i j f ↔ M.mem j β ∧ map G i j f) ∧
      (∀ i p, entry i p E' ↔ appliesBefore β i ∧ entry i p E) ∧
      (∀ j b, entry j b A' ↔ M.mem j β ∧ entry j b A) ∧
      (∀ j k, entry j k K' ↔ M.mem j β ∧ entry j k K) ∧
      (∀ i ν, entry i ν N' ↔ appliesBefore β i ∧ entry i ν N) ∧
      (∀ i lambdaValue, entry i lambdaValue L' ↔ appliesBefore β i ∧ entry i lambdaValue L) ∧
      (∀ i, M.mem i D' ↔ M.mem i D ∧ M.mem i β) ∧
      (∀ i, M.SuccessorOf β i →
        ∃ k c b d p, YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k β ∧
          entry i c Q' ∧ entry k b Q' ∧ entry β d Q ∧ entry i p E ∧
          (∀ x, ¬ entry i x E') ∧ (k = i ∨ M.mem k i) ∧
          (M.mem k i → ∀ ν lambdaValue, entry k ν N → entry k lambdaValue L → entry k ν N' ∧ entry k lambdaValue L')) ∧
      (∀ {ω Ω d Y S : M.Domain}, M.IsLimitOrdinal β → M.IsOmega ω →
        (∀ i j f c X R e V W, map G i j f → entry i c Q → entry j e Q →
          YesMetaZFC.SetTheory.Internal.Smdl_d I c X R → YesMetaZFC.SetTheory.Internal.Smdl_d I e V W →
          YesMetaZFC.SetTheory.Internal.Smap_d I ω c e X V f) →
        (∀ i j, entry i j T →
          (∀ r, entry i r T → entry r j T → r ≠ i → ¬ (M.mem r a ∨ r = a ∨ M.mem r D)) →
          ∃ f, map G i j f) →
        (∀ i j k f g h, map G i j f → map G j k g → map G i k h →
          ∀ x y z, entry x y f → entry y z g → entry x z h) →
        M.mem ω Ω → M.IsRegularCardinal I Ω → M.mem β Ω → entry β d Q →
        YesMetaZFC.SetTheory.Internal.Smem_d I d Y S → M.TransitiveSet Y →
        (∀ i c, entry i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c) →
        (∀ i c X R, M.mem i β → entry i c Q → pair c X R → ¬ M.mem Ω X) →
        (∀ y, M.mem y Y → ∃ i f x, M.mem i β ∧ map G i β f ∧ entry x y f) →
        ¬ M.mem Ω Y) := by
  intro M C
  dsimp only
  intro a α T Q G E A K N L D β original hβ ha
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  obtain ⟨order, lastRoot, rootOrder, qf, qd, gf, mapOrder, mapRoot, ef, ed, af, ab, kf, kd, nf, nd,
    lf, ld, db, mapDrop⟩ := original
  have tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a α T Q G E A K N L D :=
    ⟨order, lastRoot, rootOrder, qf, qd, gf, mapOrder, mapRoot, ef, ed, af, ab, kf, kd, nf, nd,
      lf, ld, db, mapDrop⟩
  obtain ⟨U, Q', G', E', A', K', N', L', D', prefixTree, cut⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d.prefix_l Z tree hβ ha
  refine ⟨U, Q', G', E', A', K', N', L', D',
    ⟨prefixTree.order, prefixTree.last_root, prefixTree.root_order, prefixTree.models, prefixTree.model_domain, prefixTree.maps,
      prefixTree.map_order, prefixTree.map_root, prefixTree.moves, prefixTree.move_domain, prefixTree.applied, prefixTree.applied_bound,
      prefixTree.degrees, prefixTree.degree_domain, prefixTree.nus, prefixTree.nu_domain, prefixTree.lambdas,
      prefixTree.lambda_domain, prefixTree.drop_bound, prefixTree.map_drop⟩,
    cut.order, cut.model, cut.map, cut.move, cut.applied, cut.degree, cut.nu, cut.lambda, cut.drop, ?_, ?_⟩
  · intro i succ
    obtain ⟨_, Q₀, _, E₀, _, _, N₀, L₀, _, k, c, b, d, p, _, oldCut, pred, ic, kb, target,
      operation, missing, comparison, exchanges⟩ :=
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d.successor_prefix_l Z tree hβ ha succ
    refine ⟨k, c, b, d, p, pred, (cut.model i c).mpr ((oldCut.model i c).mp ic),
      (cut.model k b).mpr ((oldCut.model k b).mp kb), target, operation, ?_, comparison, ?_⟩
    · intro x ix
      exact missing x ((oldCut.move i x).mpr ((cut.move i x).mp ix))
    · intro before ν lambdaValue νrow lambdaRow
      obtain ⟨νread, lambdaRead⟩ := exchanges before ν lambdaValue νrow lambdaRow
      exact ⟨(cut.nu k ν).mpr ((oldCut.nu k ν).mp νread),
        (cut.lambda k lambdaValue).mpr ((oldCut.lambda k lambdaValue).mp lambdaRead)⟩
  · intro ω Ω d Y S _ hw typed available commute wΩ regular short row target ty literal earlier coverage
    have maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T Q G D :=
      ⟨hw, typed, available, commute⟩
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_prefix_limit_height_le_l
      C tree prefixTree cut maps wΩ regular short row target ty literal earlier coverage
