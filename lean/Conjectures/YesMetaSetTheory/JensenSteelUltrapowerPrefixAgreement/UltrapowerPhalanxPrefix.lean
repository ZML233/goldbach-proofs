import Conjectures.YesMetaSetTheory.JensenSteelUltrapowerPrefixAgreement.UltrapowerExchangePiece
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # 交换截点下的共同带谓词层

Jensen–Steel §5，定义 5.13 与断言 5.14 的低段一致性。读出一个真正较低层的序数高度和谓词截迹，
把它们沿原常值图搬运到两份坍塌。带谓词层的共同性覆盖其全部元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_exchange_layer_read_l
    {ω X R Y S c d j E U C α F V D η : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (pred : Rd_entry_d E F j) (layer : Rd_entry_d U V j)
    (trace : Rd_entry_d C D j) (ordinal : Rd_entry_d α η j)
    (cut : Ra_cut_d E U C) (trU : M.TransitiveSet U) (height : Ra_height_d α U) :
    Ra_cut_d F V D ∧ M.TransitiveSet V ∧ Ra_height_d η V := by
  let φ : Formula 1 4 := .conj (ra_cut_m (.bound 3) (.bound 2) (.bound 1))
    (.conj (Formula.isTransitive (.bound 2))
      (.conj (Formula.forallMem (.bound 0) (.conj (.mem .newest (.bound 3)) (KP.ord0_m .newest)))
        (Formula.forallMem (.bound 2) (.imp (KP.ord0_m .newest) (.mem .newest (.bound 1))))))
  let ρ (A U C α : M.Domain) : Env M 4 :=
    ⟨Fin.cases α (Fin.cases C (Fin.cases U (fun _ => A))), fun _ => α⟩
  have read (A U C α : M.Domain) : Formula.satisfies (ρ A U C α) φ ↔
      Ra_cut_d A U C ∧ M.TransitiveSet U ∧ Ra_height_d α U := by
    simp only [φ, ra_cut_sat_l, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_isTransitive_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_imp_iff, KP.ord0_sat_l (ZF.modelsKP Z),
      Term.eval_bound, Term.eval_bound_one_push,
      Term.eval_bound_three_push]
    change (Ra_cut_d A U C ∧ M.TransitiveSet U ∧ (∀ x, M.mem x α → M.mem x U ∧ M.IsOrdinal x) ∧
      (∀ x, M.mem x U → M.IsOrdinal x → M.mem x α)) ↔ _
    constructor
    · rintro ⟨cut, tr, sub, inOrdinal⟩
      exact ⟨cut, tr, fun x => ⟨sub x, fun hx => inOrdinal x hx.1 hx.2⟩⟩
    · rintro ⟨cut, tr, height⟩
      exact ⟨cut, tr, fun x hx => (height x).mp hx,
        fun x hx ho => (height x).mpr ⟨hx, ho⟩⟩
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trX trY hm hn map φ
    (by simp -implicitDefEqProofs [φ, ra_cut_m, Formula.isTransitive, Definitional.Formula.FreeClosed])
    (.conj (ra_cut_delta_l ..) (.conj (Formula.isTransitive_delta0 _)
      (.conj (.forallMem _ (.conj (.mem ..) (KP.ord0_delta_l _)))
        (.forallMem _ (.imp (KP.ord0_delta_l _) (.mem ..))))))
    (ρ E U C α) (ρ F V D η) (Fin.cases ordinal (Fin.cases trace (Fin.cases layer (fun _ => pred))))
  exact (read F V D η).mp (transfer.mp ((read E U C α).mpr ⟨cut, trU, height⟩))

/-- 从原截点以前的带谓词层得到两份实际坍塌的同一低层、序数高度和
    谓词截迹。右边的原图读取交换截点，左边只需要较低那一层。 -/
theoremₛ js_ultrapower_phalanx_prefix_l
    {ω κ K K' L F X R X' R' c c' d d' Y S Y' S' j j' B B₀ B₁
      E E' A A' U C α exchangePoint Λ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (source' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X' R')
    (family : Em_source_d ω κ L X F) (agree : Ea_agree_d ω κ X X')
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (hm' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' X' R')
    (hn : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (hn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c d j) (ultra' : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c' d' j')
    (hB : M.mem B X) (hB' : M.mem B X') (trB : M.TransitiveSet B)
    (common : ∀ n D f, M.mem n ω → Ep_space_d κ n D → Fn0_d D B f →
      (M.mem f X ↔ M.mem f X'))
    (image : Rd_entry_d B B₀ j) (image' : Rd_entry_d B B₁ j')
    (leftPred : Rd_entry_d E A j) (rightPred : Rd_entry_d E' A' j')
    (layer : M.mem U B) (trace : M.mem C B) (index : M.mem α B)
    (trU : M.TransitiveSet U) (height : Ra_height_d α U)
    (leftCut : Ra_cut_d E U C) (rightCut : Ra_cut_d E' U C)
    (exchangeOrdinal : M.IsOrdinal exchangePoint) (low : M.mem α exchangePoint) (exchange : Rd_entry_d exchangePoint Λ j') :
    ∃ V D η, Rd_entry_d U V j ∧ Rd_entry_d U V j' ∧
      Rd_entry_d C D j ∧ Rd_entry_d C D j' ∧
      Rd_entry_d α η j ∧ Rd_entry_d α η j' ∧
      M.mem V B₀ ∧ M.mem V B₁ ∧ M.mem V Y ∧ M.mem V Y' ∧
      M.mem η Λ ∧ M.IsOrdinal η ∧ M.TransitiveSet V ∧ Ra_height_d η V ∧
      Ra_cut_d A V D ∧ Ra_cut_d A' V D ∧
      ∀ x, M.mem x V → (M.mem x A ↔ M.mem x A') := by
  obtain_dep ⟨same, entry⟩ := js_ultrapower_exchange_piece_l Z source source' family agree
    hm hm' hn hn' ultra ultra' hB hB' trB common image image'
  have map := ultra.elementary_l Z hm.1 hn.1
  have map' := ultra'.elementary_l Z hm'.1 hn'.1
  have trY := ultra.transitive_l Z hn.1
  have trY' := ultra'.transitive_l Z hn'.1
  obtain_dep ⟨V, hV, uV⟩ := map.1.1.2.2 U (source.transitive B hB U layer)
  obtain_dep ⟨D, _, cD⟩ := map.1.1.2.2 C (source.transitive B hB C trace)
  obtain_dep ⟨η, _, aη⟩ := map.1.1.2.2 α (source.transitive B hB α index)
  have uV' := (entry U V layer).mp uV
  have cD' := (entry C D trace).mp cD
  have aη' := (entry α η index).mp aη
  have inB₀ := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega hm hn map uV image).mp layer
  have etaBelow := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source'.omega hm' hn' map' aη' exchange).mp low
  have oΛ := map'.ordinal_l Z source'.omega source'.transitive trY' hm' hn' exchange exchangeOrdinal
  obtain_dep ⟨cut, tr, height'⟩ := js_exchange_layer_read_l Z source.omega source.transitive
    trY hm hn map leftPred uV cD aη leftCut trU height
  obtain_dep ⟨other, _, _⟩ := js_exchange_layer_read_l Z source'.omega source'.transitive
    trY' hm' hn' map' rightPred uV' cD' aη' rightCut trU height
  refine ⟨V, D, η, uV, uV', cD, cD', aη, aη', inB₀, same ▸ inB₀, hV,
    map'.1.1.output_mem_of_pairMember uV', etaBelow, oΛ.mem etaBelow, tr, height', cut, other, ?_⟩
  intro x hx
  exact ((ra_cut_iff_l.mp cut x).trans (and_iff_right hx)).symm.trans
    ((ra_cut_iff_l.mp other x).trans (and_iff_right hx))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
