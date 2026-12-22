import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxTablesPrefix
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxDirectedLimitHeight

/-! # 多根原树的有定义极限腿

在原 phalanx 的实际映射表分离极限入腿。两条有定义的入腿之间，较早腿的
区间已经排除根与模型下降。因此原树给出中间映射，足以进行 4.8 的高度计算。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

/-- 原图的类型、可定义区间和交换律，供极限处读取实际腿。 -/
structure Js_phalanx_actual_maps_d (Z : M.Models ZF) (ω a T Q G D : M.Domain) : Prop where
  omega : M.IsOmega ω
  typed : ∀ i j f c X R d Y S, It_map_d G i j f → Rd_entry_d i c Q → Rd_entry_d j d Q →
    Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R → Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S →
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f
  available : ∀ i j, Rd_entry_d i j T →
    (∀ r, Rd_entry_d i r T → Rd_entry_d r j T → r ≠ i → ¬ (M.mem r a ∨ r = a ∨ M.mem r D)) →
    ∃ f, It_map_d G i j f
  commute : ∀ i j k f g h, It_map_d G i j f → It_map_d G j k g → It_map_d G i k h →
    ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z g → Rd_entry_d x z h

variable (C : M.Models ZFC)

/-- 消费原极限直极限的实际满性。极限的计数只使用该直极限中已有的腿，
    前驱无需跨越根段或下降。所有阶段模型通过先行表读回到原树。 -/
theoremₛ js_phalanx_prefix_limit_height_le_l
    {ω Ω a α T Q G E A K N L D s U Q' G' E' A' K' N' L' D' d Y S : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l C) a α T Q G E A K N L D)
    (prefixTree : Js_phalanx_tables_d (ZFC.models_zf_l C) a s U Q' G' E' A' K' N' L' D')
    (cut : Js_phalanx_restriction_d s T Q G E A K N L D U Q' G' E' A' K' N' L' D')
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l C) ω a T Q G D)
    (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Ω) (short : M.mem s Ω)
    (row : Rd_entry_d s d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) d Y S) (ty : M.TransitiveSet Y)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c)
    (earlier : ∀ i c X R, M.mem i s → Rd_entry_d i c Q → KPair_d M c X R → ¬ M.mem Ω X)
    (coverage : ∀ y, M.mem y Y → ∃ i f x, M.mem i s ∧ It_map_d G i s f ∧ Rd_entry_d x y f) :
    ¬ M.mem Ω Y := by
  obtainₛ B, readB := ⟪i ∈ s | ∃ f, It_map_d(G, i, s, f)⟫
  obtainₛ R, _range, P, fn, legs := ⟪i ∈ B ↦ f | It_map_d(G, i, s, f)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  case unique =>
    intro i _ f g hf hg
    obtain_dep ⟨r, rt, rf⟩ := hf
    obtain_dep ⟨t, tt, tg⟩ := hg
    exact tree.maps.2 r f g rf (kpair_unique_l M (ZFC.models_zf_l C).1 tt rt ▸ tg)
  have inside : M.MemberSubset B s := fun i hi => ((readB i).mp hi).1
  have chain i j (hi : M.mem i B) (hj : M.mem j B) : Rd_entry_d i j U ∨ Rd_entry_d j i U := by
    obtain_dep ⟨f, hf⟩ := ((readB i).mp hi).2
    obtain_dep ⟨g, hg⟩ := ((readB j).mp hj).2
    rcases tree.order.chain i j s (tree.map_order i s f hf) (tree.map_order j s g hg) with ij | ji
    · exact Or.inl ((cut.order i j).mpr ⟨ij, inside j hj⟩)
    · exact Or.inr ((cut.order j i).mpr ⟨ji, inside i hi⟩)
  have source i (hi : M.mem i B) : ∃ c X R, Rd_entry_d i c Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R := by
    obtain_dep ⟨c, ic⟩ := (prefixTree.model_domain i).mp (inside i hi)
    obtain_dep ⟨X, R, mx, _⟩ := literal i c ((cut.model i c).mp ic).2
    exact ⟨c, X, R, ic, mx.1⟩
  have cone : It_cone_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω B Q' G' d Y S P := by
    refine ⟨⟨target.1, fn.1, fn.2.1, ?_, ?_⟩, ?_⟩
    · intro i f c X R hf ic mx
      exact maps.typed i s f c X R d Y S ((legs i f).mp hf).2 ((cut.model i c).mp ic).2 row mx target.1
    · intro i j f u v ij iu jv x y z xy yz
      exact maps.commute i j s f v u ((cut.map i j f).mp ij).2 ((legs j v).mp jv).2
        ((legs i u).mp iu).2 x y z xy yz
    · intro y hy
      obtain_dep ⟨i, f, x, hi, leg, xy⟩ := coverage y hy
      exact ⟨i, f, x, (legs i f).mpr ⟨(readB i).mpr ⟨hi, f, leg⟩, leg⟩, xy⟩
  refine js_phalanx_directed_cone_ordinal_height_le_l C maps.omega wΩ regular short prefixTree.order
    inside chain cone target ty source ?_ ?_
  · intro i j f g x y ij hf hg xy
    obtain ⟨hi, iLeg⟩ := (legs i f).mp hf
    obtain ⟨hj, jLeg⟩ := (legs j g).mp hg
    have js := tree.map_order j s g jLeg
    obtain_dep ⟨v, vv⟩ := maps.available i j ((cut.order i j).mp ij).1 (by
      intro r ir rj different blocked
      have rs := tree.order.trans r j s rj js
      rcases blocked with ra | eq | drop
      · exact different (tree.map_root i s f r iLeg (Or.inl ra) ir rs).symm
      · exact different (tree.map_root i s f r iLeg (Or.inr eq) ir rs).symm
      · exact different (tree.map_drop i s f r iLeg drop ir rs))
    obtain_dep ⟨c, X, R, ic, mx⟩ := source i hi
    obtain_dep ⟨e, V, W, je, my⟩ := source j hj
    have fx := cone.elementary i f c X R hf ic mx
    have gx := cone.elementary j g e V W hg je my
    have vx := maps.typed i j v c X R e V W vv ((cut.model i c).mp ic).2 ((cut.model j e).mp je).2 mx my
    obtain_dep ⟨z, vz, xz⟩ := vx.1.1.2.2 x (fx.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨y', _, zy⟩ := gx.1.1.2.2 z vz
    have same := fx.1.1.1.2 x y' y (maps.commute i j s v g f vv jLeg iLeg x z y' xz zy) xy
    exact ⟨z, same ▸ zy⟩
  · intro i c X R hi ic model
    have old := ((cut.model i c).mp ic).2
    obtain_dep ⟨X₀, R₀, mx, tx⟩ := literal i c old
    obtain ⟨ex, er⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) mx.1 model
    subst X₀ R₀
    exact ⟨mx, tx, earlier i c X R (inside i hi) old model.1⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
