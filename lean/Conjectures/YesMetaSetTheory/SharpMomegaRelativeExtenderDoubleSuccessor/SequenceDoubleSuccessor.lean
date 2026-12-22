import YesMetaZFC.SetTheory.Card.Aleph.Basic
import Conjectures.YesMetaSetTheory.SharpMomegaRelativeExtenderDoubleSuccessor.SequencePredicateReadback

/-! # Steel §3.2 的原双后继基数截点

从实际种子图的 c 到 k 这条边读取相对移位。用同一个 L[E] 内部的两次
基数后继识别截点及其像，读回两边原扩张子记录，其中图的源和靶均使用 E。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Stacking
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF) {E : M.Domain}

private theorem momega_sequence_cardinal_successor_image_l {e : (ja_model_l Z E).Domain → (ja_model_l Z E).Domain}
    (elem : Pe_d (M := (ja_model_l Z E)) (N := (ja_model_l Z E)) e) (c d : (ja_model_l Z E).Domain) :
    (ja_model_l Z E).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z E))) d c ↔ (ja_model_l Z E).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z E))) (e d) (e c) := by
  let ρ : Env (ja_model_l Z E) 2 := ⟨Fin.cases d (fun _ => c), fun _ => d⟩
  let φ : Formula 1 2 := Formula.isCardinalSuccessor kpair_convention_l .newest (.bound 1)
  have closed : φ.FreeClosed := Formula.isCardinalSuccessor_freeClosed _ _ _ rfl rfl
  exact (Formula.satisfies_isCardinalSuccessor_iff (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z E))) (ZF.modelsKP (ja_model_zf_l Z E)).1 ρ .newest (.bound 1)).symm.trans
    ((elem φ closed ρ).trans
      (Formula.satisfies_isCardinalSuccessor_iff (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z E))) (ZF.modelsKP (ja_model_zf_l Z E)).1 (image_env_l e ρ) .newest (.bound 1)))

/-- 对 Steel 的 α=(c⁺⁺)^(ja_model_l Z E)[E]，在原局部移位把 c 送到 k 时，
    由同一张全类移位图得到像截点 (k⁺⁺)^(ja_model_l Z E)[E] 及其实际扩张子初段。
    初段在源主动层仍使用原测度图及原带标签集合。 -/
theoremₛ sharp4MOmega_sequence_double_successor_l
    {ω S a X F zero one A : M.Domain}
    (c d α k : (ja_model_l Z E).Domain) (first : (ja_model_l Z E).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z E))) d c)
    (second : (ja_model_l Z E).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z E))) α d) (hw : M.IsOmega ω) (tc : Tc_d E S)
    (coordinates : ∀ p, M.mem p E → ∃ i x y b T,
      M.IsOrdinal i ∧ Rd_triple_d p i x y ∧ M.IsOrdinal b ∧ Ja_value_d E b T ∧
        M.mem x T ∧ M.mem y T)
    (oa : M.IsOrdinal a) (level : Ja_value_d E a X) (height : Ra_height_d α.val X)
    (active : Momega_active_predicate_d X E F zero one A)
    {ι : Type v} (C Y β g : ι → M.Domain)
    (stage : ∀ i, Relative.SharpSeedLayerMap_d Z S (C i) (Y i) (β i) (g i))
    (compatible : ∀ i j a b c, Rd_entry_d a b (g i) → Rd_entry_d a c (g j) → b = c)
    (domainCofinal : ∀ t, M.IsOrdinal t → ∃ i, M.mem t (C i))
    (imageC : ∃ i, Rd_entry_d c.val k.val (g i)) (movesC : c ≠ k) :
    ∃ (e : (ja_model_l Z E).Domain → (ja_model_l Z E).Domain) (s p : (ja_model_l Z E).Domain),
      Pe_d (M := (ja_model_l Z E)) (N := (ja_model_l Z E)) e ∧
      (∀ x y : (ja_model_l Z E).Domain, e x = y ↔ ∃ i, Rd_entry_d x.val y.val (g i)) ∧
      s.val = E ∧ e s = s ∧ e c = k ∧
      (ja_model_l Z E).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z E))) (e d) k ∧ (ja_model_l Z E).IsCardinalSuccessor (kp_pair_l (ZF.modelsKP (ja_model_zf_l Z E))) (e α) (e d) ∧
      Je_seq_passive_cut_d E α.val p.val ∧ Je_seq_passive_cut_d E (e α).val (e p).val ∧
      Ja_value_d p.val a X ∧ Momega_active_predicate_d X p.val F zero one A ∧
      ∀ i x y t, Rd_triple_d t i x y → (M.mem t (e p).val ↔ M.mem t E ∧ M.mem i (e α).val) := by
  let v : (ja_model_l Z E).Domain → M.Domain := Subtype.val
  have inj : Function.Injective v := fun _ _ eq => Subtype.ext eq
  have ord (x : (ja_model_l Z E).Domain) : (ja_model_l Z E).IsOrdinal x ↔ M.IsOrdinal x.val :=
    KP.kp_ord_image_l (ZF.modelsKP (ja_model_zf_l Z E)) (ZF.modelsKP Z) v inj (ja_full_l Z E)
  have oc : M.IsOrdinal c.val := (ord c).mp (first.1.1.mem first.2.1)
  have oα : M.IsOrdinal α.val := (ord α).mp second.1.1
  have different : k.val ≠ c.val := fun eq => movesC (Subtype.ext eq.symm)
  have moved : ∃ i t u, M.IsOrdinal t ∧ Rd_entry_d t u (g i) ∧ u ≠ t := by
    obtain ⟨i, edge⟩ := imageC
    exact ⟨i, c.val, k.val, oc, edge, different⟩
  obtain_dep ⟨e, s, p, elem, graph, name, fixed, _, cut, image, lev, act, rows, _⟩ :=
    sharp4MOmega_sequence_sharp_at_stage_l Z hw tc coordinates oa level oα height active
      C Y β g stage compatible domainCofinal moved
  have ec : e c = k := (graph c k).mpr imageC
  have firstImage := (momega_sequence_cardinal_successor_image_l Z elem c d).mp first
  have secondImage := (momega_sequence_cardinal_successor_image_l Z elem d α).mp second
  have same : (⟨α.val, ja_member_ordinal_l Z E oα⟩ : (ja_model_l Z E).Domain) = α := Subtype.ext rfl
  refine ⟨e, s, p, elem, graph, name, fixed, ec, ec ▸ firstImage, secondImage,
    cut, ?_, lev, act, ?_⟩
  · simpa only [same] using image
  · simpa only [same] using rows

end YesMetaZFC.SetTheory.InnerModel

