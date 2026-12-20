import Conjectures.YesMetaSetTheory.WeakStableHistoryPayoff.RoundSystem
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Projection

/-! # 稳定弱迭代轮次的实际直极限

从内部模型表与相邻轮次的映射表构造带标号的一步图。规范直极限兼容原表中的
每条相邻过渡，更远的过渡由实际路径图确定。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theorem round_map_value_l {G i j f x y : M.Domain}
    (maps : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G) (hf : It_map_d G i j f) :
    It_arrow_d G i j x y ↔ Rd_entry_d x y f := by
  constructor
  · rintro ⟨g, ⟨a, ha, ag⟩, xy⟩
    obtain ⟨b, hb, bf⟩ := hf
    exact maps.2 a g f ag (kpair_unique_l M Z.1 hb ha ▸ bf) ▸ xy
  · exact fun xy => ⟨f, hf, xy⟩

/-- 一局从稳定轮次起的模型表与完整一步迭代映射给出规范直极限。
    任意相邻轮次原图上的同一元素，经两条极限投影得到同一商成员。 -/
theorem it_weak_round_limit_l {ω D Q G n : M.Domain} (hω : M.IsOmega ω)
    (rounds : ∀ i, M.mem i D ↔ M.mem i ω ∧ (n = i ∨ M.mem n i))
    (modelFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q) (modelDomain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) D Q)
    (models : ∀ i c, Rd_entry_d i c Q → ∃ X S, Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S)
    (mapFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G)
    (maps : ∀ i j, M.mem i D → M.mem j D → M.SuccessorOf j i → ∃ f, It_map_d G i j f)
    (embeds : ∀ i j f c X S d Y V,
      M.SuccessorOf j i → It_map_d G i j f → Rd_entry_d i c Q → Rd_entry_d j d Q →
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S → Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y V → M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y ∧
        ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f → (Rd_entry_d x y S ↔ Rd_entry_d u v V)) :
    ∃ L A p H R q C S, It_tag_d D Q A p R ∧ Di_system_d D L A p H R ∧
      (∀ i j, Rd_entry_d i j L ↔ M.mem i D ∧ M.mem j D ∧ (i = j ∨ M.mem i j)) ∧
      Di_limit_d A p H R q C S ∧ Di_classes_d A H q ∧
      ∀ a b i j x y c d, KPair_d M a i x → KPair_d M b j y →
        M.SuccessorOf j i → It_arrow_d G i j x y → Rd_entry_d a c q → Rd_entry_d b d q → c = d := by
  obtain ⟨B, family⟩ := it_model_family_l (ZF.modelsKP Z) modelFunction modelDomain
  obtain ⟨A, p, R, tags⟩ := it_tags_l Z D Q
  obtainₛ E, _graph, entries := ⟪a, b ∈ A |
    ∃ i j x y, KPair_d(a, i, x) ∧ KPair_d(b, j, y) ∧
      KP.succ0_sat_l(j, i) ∧ It_arrow_d(G, i, j, x, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have read (a b i j x y : M.Domain) (ta : KPair_d M a i x) (tb : KPair_d M b j y) :
      Rd_entry_d a b E ↔ M.mem a A ∧ M.mem b A ∧ M.SuccessorOf j i ∧ It_arrow_d G i j x y := by
    refine (entries a b).trans ⟨?_, ?_⟩
    · rintro ⟨ha, hb, i', j', x', y', ta', tb', succ, edge⟩
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M ta' ta
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M tb' tb
      exact ⟨ha, hb, succ, edge⟩
    · rintro ⟨ha, hb, succ, edge⟩
      exact ⟨ha, hb, i, j, x, y, ta, tb, succ, edge⟩
  have tagged (a b : M.Domain) (ab : Rd_entry_d a b E) :
      ∃ i j, Rd_entry_d a i p ∧ Rd_entry_d b j p ∧ M.SuccessorOf j i := by
    obtain ⟨ha, hb, i, j, x, y, ta, tb, succ, _⟩ := (entries a b).mp ab
    exact ⟨i, j, (tags.index a i x ta).mpr ha, (tags.index b j y tb).mpr hb, succ⟩
  have model {i : M.Domain} (hi : M.mem i D) : ∃ c X S, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S := by
    obtain ⟨c, ic⟩ := (modelDomain i).mp hi
    obtain ⟨X, S, ms⟩ := models i c ic
    exact ⟨c, X, S, ic, ms⟩
  have total (a i j : M.Domain) (ai : Rd_entry_d a i p) (hj : M.mem j D) (succ : M.SuccessorOf j i) :
      ∃ b, Rd_entry_d b j p ∧ Rd_entry_d a b E := by
    have ha := (tags.projection.bound_l ai).1
    have hi := (tags.projection.bound_l ai).2
    obtain ⟨x, ta, own⟩ := tags.label_l ai
    obtain ⟨c, X, S, ic, source⟩ := model hi
    obtain ⟨d, Y, V, jd, target⟩ := model hj
    obtain ⟨f, hf⟩ := maps i j hi hj succ
    have hx := (ep_at_read_l family ic source.1).mp own
    obtain ⟨y, hy, xy⟩ := (embeds i j f c X S d Y V succ hf ic jd source target).1.1.2.2 x hx
    obtain ⟨b, tb⟩ := ((kp_pair_l (ZF.modelsKP Z))).total j y
    have hb := (tags.nodes b).mpr ⟨j, y, hj, tb, (ep_at_read_l family jd target.1).mpr hy⟩
    exact ⟨b, (tags.index b j y tb).mpr hb, (read a b i j x y ta tb).mpr ⟨ha, hb, succ, f, hf, xy⟩⟩
  have tagEq {a b i x y : M.Domain} (ta : KPair_d M a i x) (tb : KPair_d M b i y) :
      a = b ↔ x = y :=
    ⟨fun eq => (kpair_injective_l M (eq ▸ ta) tb).2, fun eq => ((kp_pair_l (ZF.modelsKP Z))).unique (eq ▸ ta) tb⟩
  have tagRel {a b i x y c X S : M.Domain}
      (ta : KPair_d M a i x) (tb : KPair_d M b i y) (ai : Rd_entry_d a i p) (bi : Rd_entry_d b i p)
      (ic : Rd_entry_d i c Q) (ms : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S) : Rd_entry_d a b R ↔ Rd_entry_d x y S :=
    (tags.relation_l ta tb).trans ⟨fun h => (ep_rel_read_l family ic ms.1).mp h.2.2,
      fun h => ⟨(tags.projection.bound_l ai).1, (tags.projection.bound_l bi).1,
        (ep_rel_read_l family ic ms.1).mpr h⟩⟩
  have atom (a b i u v j : M.Domain) (ai : Rd_entry_d a i p) (bi : Rd_entry_d b i p)
      (uj : Rd_entry_d u j p) (vj : Rd_entry_d v j p) (au : Rd_entry_d a u E) (bv : Rd_entry_d b v E) :
      (a = b ↔ u = v) ∧ (Rd_entry_d a b R ↔ Rd_entry_d u v R) := by
    obtain ⟨x, ta, _⟩ := tags.label_l ai
    obtain ⟨y, tb, _⟩ := tags.label_l bi
    obtain ⟨s, tu, _⟩ := tags.label_l uj
    obtain ⟨t, tv, _⟩ := tags.label_l vj
    obtain ⟨_, _, succ, f, hf, xs⟩ := (read a u i j x s ta tu).mp au
    have yt := (round_map_value_l Z mapFunction hf).mp ((read b v i j y t tb tv).mp bv).2.2.2
    obtain ⟨c, X, S, ic, source⟩ := model (tags.projection.bound_l ai).2
    obtain ⟨d, Y, V, jd, target⟩ := model (tags.projection.bound_l uj).2
    obtain ⟨inject, relation⟩ := embeds i j f c X S d Y V succ hf ic jd source target
    have valueEq : x = y ↔ s = t :=
      ⟨fun eq => inject.1.1.2 y s t (eq ▸ xs) yt,
       fun eq => inject.2 x y t (eq ▸ xs) yt⟩
    exact ⟨(tagEq ta tb).trans (valueEq.trans (tagEq tu tv).symm),
      (tagRel ta tb ai bi ic source).trans ((relation x y s t xs yt).trans (tagRel tu tv uj vj jd target).symm)⟩
  have locality (a b : M.Domain) (ab : Rd_entry_d a b R) :
      ∃ i, Rd_entry_d a i p ∧ Rd_entry_d b i p := by
    obtain ⟨ha, hb, i, x, y, ta, tb, _⟩ := (tags.relations a b).mp ab
    exact ⟨i, (tags.index a i x ta).mpr ha, (tags.index b i y tb).mpr hb⟩
  obtain ⟨L, H, system, order, extend⟩ := di_round_system_l Z hω rounds tags.projection tagged total atom locality
  obtain ⟨q, C, S, limit, classes⟩ := di_canonical_limit_l (ZF.modelsKP Z) system
  refine ⟨L, A, p, H, R, q, C, S, tags, system, order, limit, classes, ?_⟩
  intro a b i j x y c d ta tb succ edge ac bd
  have ab := (read a b i j x y ta tb).mpr ⟨(limit.projection.bound_l ac).1,
    (limit.projection.bound_l bd).1, succ, edge⟩
  exact Di_limit_d.commute_l system limit (extend a b ab) ac bd

end YesMetaZFC.SetTheory.LargeCardinal
