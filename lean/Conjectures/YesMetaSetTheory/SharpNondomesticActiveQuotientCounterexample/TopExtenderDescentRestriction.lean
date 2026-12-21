import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectHull
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 关系商下降图及主动谓词的限制映射 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原关系结构可以尚未良基。外层映射固定内部自然数，因此下降图在小载体
    上仍是实际函数图。沿原限制映射逐项复合恰好恢复大载体中的下降图。 -/
theoremₛ ep_descending_restriction_l
    {ω H R b K U S u J π a a' X' R' f₀ f}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K H R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω J U S)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) b H R) (mu : Smem_d (kp_pair_l (ZF.modelsKP Z)) u U S) (outer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b u H U π)
    (aa' : Rd_entry_d a a' π) (ff : Rd_entry_d f₀ f π)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) a' X' R') (fn : Fn0_d ω X' f) (desc : Wf_desc_d R' f) :
    ∃ X R₀ p, Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X R₀ ∧ Rd_entry_d X X' π ∧ Rd_entry_d R₀ R' π ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) p π X ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a a' X X' p ∧
      Fn0_d ω X f₀ ∧ Wf_desc_d R₀ f₀ ∧
      (∀ n y, Rd_entry_d n y f ↔ ∃ x, Rd_entry_d n x f₀ ∧ Rd_entry_d x y p) := by
  have hw := source.omega
  have ht := source.transitive
  have ut := target.transitive
  obtain_dep ⟨X, R₀, small, xx', rr'⟩ := ep_set_model_pull_l Z hw ht ut mh mu outer aa' model
  obtain_dep ⟨p, restriction, map⟩ := ep_set_restriction_l Z source target mh mu outer small model xx' rr'
  have fixed := outer.omega_l (kp_pair_l (ZF.modelsKP Z)) Z hw ht ut mh mu source.omega_mem
  have numbers := outer.natural_l Z hw ht ut mh mu source.omega_mem
  have smallFn := (outer.function_l Z hw ht ut mh mu fixed xx' ff).mpr fn
  have image {n x y : M.Domain} (nx : Rd_entry_d n x f₀) (xy : Rd_entry_d x y p) : Rd_entry_d n y f :=
    (outer.entry_l Z hw ht ut mh mu (numbers n (smallFn.bound_l nx).1)
      ((restriction.2 x y).mp xy).2 ff).mp nx
  refine ⟨X, R₀, p, small, xx', rr', restriction, map, smallFn, ?_, ?_⟩
  · intro n m x y successor nx my
    obtain_dep ⟨x', _, hx⟩ := map.1.1.2.2 x (smallFn.bound_l nx).2
    obtain_dep ⟨y', _, hy⟩ := map.1.1.2.2 y (smallFn.bound_l my).2
    exact (map.relation_l (kp_pair_l (ZF.modelsKP Z)) Z hw small model hy hx).mpr (desc n m x' y' successor (image nx hx) (image my hy))
  · intro n y
    constructor
    · intro ny
      obtain_dep ⟨x, hx, nx⟩ := smallFn.2.1 n (fn.bound_l ny).1
      obtain_dep ⟨y', _, xy'⟩ := map.1.1.2.2 x hx
      have same := (fn0_function_l (ZF.modelsKP Z) fn).1.2 n y' y (image nx xy') ny
      exact ⟨x, nx, same ▸ xy'⟩
    · rintro ⟨x, nx, xy⟩
      exact image nx xy

/-- 拉回扩充关系码及原谓词。实际限制图对整个扩充语言初等，且在小载体上
    每个对角关系条目等价于所属谓词的读数。 -/
theoremₛ ep_predicate_restriction_l
    {ω H R b K U S u J π a a' X' P P' R'}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K H R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω J U S)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP Z)) b H R) (mu : Smem_d (kp_pair_l (ZF.modelsKP Z)) u U S) (outer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b u H U π)
    (aa' : Rd_entry_d a a' π) (pp' : Rd_entry_d P P' π) (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) a' X' P' R') :
    ∃ X R₀ p, Spred_d (kp_pair_l (ZF.modelsKP Z)) a X P R₀ ∧ Rd_entry_d X X' π ∧ Rd_entry_d R₀ R' π ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) p π X ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a a' X X' p := by
  have hw := source.omega
  have ht := source.transitive
  have ut := target.transitive
  obtain_dep ⟨X, R₀, small, xx', rr'⟩ := ep_set_model_pull_l Z hw ht ut mh mu outer aa' model.1
  obtain_dep ⟨p, restriction, map⟩ := ep_set_restriction_l Z source target mh mu outer small model.1 xx' rr'
  have subset := (outer.subset_l Z hw ht ut mh mu pp' xx').mpr model.2.1
  have read {x y : M.Domain} (hx : M.mem x X) (hy : M.mem y X) :
      Rd_entry_d x y R₀ ↔ M.mem x y ∨ x = y ∧ M.mem x P := by
    obtain_dep ⟨x', _, hxx⟩ := map.1.1.2.2 x hx
    obtain_dep ⟨y', _, hyy⟩ := map.1.1.2.2 y hy
    have ox := ((restriction.2 x x').mp hxx).2
    have oy := ((restriction.2 y y').mp hyy).2
    have point : x = y ↔ x' = y' :=
      ⟨fun e => outer.1.1.1.2 y x' y' (e ▸ ox) oy, fun e => outer.1.2 x y y' (e ▸ ox) oy⟩
    have rel := map.relation_l (kp_pair_l (ZF.modelsKP Z)) Z hw small model.1 hxx hyy
    exact rel.trans ((model.2.2 x' y').trans
      ((and_iff_right (map.1.1.output_mem_of_pairMember hxx)).trans
        ((and_iff_right (map.1.1.output_mem_of_pairMember hyy)).trans
          (or_congr (outer.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mh mu ox oy).symm
            (and_congr point.symm (outer.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mh mu ox pp').symm)))))
  refine ⟨X, R₀, p, ⟨small, subset, ?_⟩, xx', rr', restriction, map⟩
  intro x y
  constructor
  · intro xy
    obtain ⟨hx, hy⟩ := small.2.2.2 x y xy
    exact ⟨hx, hy, (read hx hy).mp xy⟩
  · rintro ⟨hx, hy, edge⟩
    exact (read hx hy).mpr edge

end YesMetaZFC.SetTheory.LargeCardinal
