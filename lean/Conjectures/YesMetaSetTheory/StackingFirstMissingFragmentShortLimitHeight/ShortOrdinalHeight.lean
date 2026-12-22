import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.Card.Cofinality.Basic

/-! # 短超幂的序数高度

把目标序数放入某个原传递界的像中。原界的序数部分仍在源层，且
其像等于目标界的序数部分。于是原主图在源序数高度上的限制是
实际的共尾序列，其值域的并就是短载体的序数高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ stacking_height_image_l
    {X A Y B c R d S j U V E F : M.Domain}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (uv : Rd_entry_d U V j) (ef : Rd_entry_d E F j)
    (height : Ra_height_d E U) : Ra_height_d F V := by
  let φ : Formula 1 2 := .conj (Formula.subset (.newest : Term 2) (.bound 1))
    (Formula.forallMem (.bound 1) (.iff (.mem .newest (.bound 1)) (KP.ord0_m .newest)))
  let ρ (D C : M.Domain) : Env M 2 := ⟨Fin.cases D (fun _ => C), fun _ => D⟩
  have read (D C : M.Domain) : Formula.satisfies (ρ D C) φ ↔ Ra_height_d D C := by
    simp only [φ, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff, KP.ord0_sat_l (ZF.modelsKP Z)]
    change (M.MemberSubset D C ∧ ∀ x, M.mem x C → (M.mem x D ↔ M.IsOrdinal x)) ↔ _
    exact ⟨fun ⟨sub, cut⟩ x => ⟨fun xd => ⟨sub x xd, (cut x (sub x xd)).mp xd⟩,
      fun ⟨xc, ox⟩ => (cut x xc).mpr ox⟩,
      fun cut => ⟨fun x xd => ((cut x).mp xd).1,
        fun x xc => (cut x).trans (and_iff_right xc)⟩⟩
  have delta : φ.IsDelta0 := .conj (.atom ..)
    (.forallMem _ (.iff (.mem ..) (KP.ord0_delta_l _)))
  have closed : φ.FreeClosed := by
    simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed, Formula.subset_freeClosed_iff]
  exact (read F V).mp ((f.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) sx sy trX trY delta closed (ρ E U) (ρ F V)
    (Fin.cases ef (fun _ => uv))).mp ((read E U).mpr height))

/-- 从同一共尾图取得序数限制。其上确界是目标实际的 `Ord` 截面。 -/
theoremₛ stacking_cofinal_ordinal_restriction_l
    {a A E V B c R d S p τ : M.Domain}
    (lim : M.IsLimitOrdinal a) (lev : Ja_value_d E a A) (heightA : Ra_height_d τ A)
    (trV : M.TransitiveSet V) (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c A E R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d V B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S p sx.1 sy.1) (cof : Ra_cofinal_d V p) :
    ∃ θ q, Ra_height_d θ V ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) q p τ ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) q τ θ := by
  let L := ZF.models_kpi_l Z
  have trA := ja_value_trans_l L lev
  have checks := f.fin_map_l (ZF.modelsKP Z) sx sy trA trV
  obtain_dep ⟨u, ou, heightU⟩ := KP.ordinal_part_l (ZF.modelsKP Z) trA
  have oτ : M.IsOrdinal τ := (Z.1.eq_of_same_members u τ
    (fun x => (heightU x).trans (heightA x).symm)) ▸ ou
  obtain_dep ⟨θ, oθ, heightV⟩ := KP.ordinal_part_l (ZF.modelsKP Z) trV
  have cover {y : M.Domain} (yθ : M.mem y θ) : ∃ x z, M.mem x τ ∧ Rd_entry_d x z p ∧ M.mem y z := by
    obtain ⟨yV, oy⟩ := (heightV y).mp yθ
    obtain_dep ⟨C, D, cd, yd⟩ := cof y yV
    obtain_dep ⟨T, tA, trT, ct⟩ := ja_transitive_enclosure_l Z lev (f.inject.1.input_mem_of_pairMember cd)
    obtain_dep ⟨W, _, tw⟩ := f.inject.1.2.2 T tA
    have yw := (checks.transitive tw trT) D ((checks.member cd tw).mp ct) y yd
    obtain_dep ⟨x, xA, cut⟩ := ja_ordinal_part_l Z lim.1 lev tA
    have ox := KP.ordinal_of_transitive_l (ZF.modelsKP Z)
      (fun t ht s hs => (cut s).mpr ⟨trT t ((cut t).mp ht).1 s hs, ((cut t).mp ht).2.mem hs⟩)
      (fun t ht => ((cut t).mp ht).2)
    obtain_dep ⟨z, _, xz⟩ := f.inject.1.2.2 x xA
    have image := stacking_height_image_l Z sx sy f trA trV tw xz cut
    exact ⟨x, z, (heightA x).mpr ⟨xA, ox⟩, xz, (image y).mpr ⟨yw, oy⟩⟩
  have τA : M.MemberSubset τ A := fun x h => ((heightA x).mp h).1
  obtainₛ q, restriction := ⟪p ↾ τ⟫ using (kp_pair_l (ZF.modelsKP Z))
  have qFn := restriction.isSetFunctionFromTo f.inject.1 τA
  have imageOrdinal {x z : M.Domain} (xτ : M.mem x τ) (xz : Rd_entry_d x z p) : M.IsOrdinal z :=
    (Spred_s0map_d.ordinal_l (ZF.modelsKP Z) sx sy f trA trV xz).mp ((heightA x).mp xτ).2
  have valueMem {x z : M.Domain} (xz : Rd_entry_d x z q) : M.mem z θ := by
    obtain ⟨xτ, atP⟩ := (restriction.2 x z).mp xz
    exact (heightV z).mpr ⟨f.inject.1.output_mem_of_pairMember atP, imageOrdinal xτ atP⟩
  have values : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP Z)) q τ :=
    ⟨⟨oτ, qFn.1, qFn.2.1⟩, fun x hx z xz => imageOrdinal hx ((restriction.2 x z).mp xz).2⟩
  have increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) q τ := by
    refine ⟨values, ?_⟩
    intro x _ y _ xy u v xu yv
    exact (checks.member ((restriction.2 x u).mp xu).2 ((restriction.2 y v).mp yv).2).mp xy
  have higher (y : M.Domain) (yθ : M.mem y θ) : ∃ x z, Rd_entry_d x z q ∧ M.mem y z := by
    obtain_dep ⟨x, z, xτ, xz, yz⟩ := cover yθ
    exact ⟨x, z, (restriction.2 x z).mpr ⟨xτ, xz⟩, yz⟩
  have nonempty : ∃ z, M.mem z θ := by
    obtain ⟨x, xa⟩ := lim.2.1
    have xτ := (heightA x).mpr ⟨ja_value_ordinals_l L lim.1 lev x xa, lim.1.mem xa⟩
    obtain_dep ⟨z, _, xz⟩ := qFn.2.2 x xτ
    exact ⟨z, valueMem xz⟩
  have limθ : M.IsLimitOrdinal θ := ⟨oθ, nonempty, fun y yθ => by
    obtain_dep ⟨_, z, xz, yz⟩ := higher y yθ
    exact ⟨z, valueMem xz, yz⟩⟩
  obtainₛ H, range := ⟪ranₛ(q)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have sup : M.IsUnionOf θ H := fun y => ⟨fun yθ => by
    obtain_dep ⟨x, z, xz, yz⟩ := higher y yθ
    exact ⟨z, (range z).mpr ⟨x, xz⟩, yz⟩,
    fun ⟨z, zh, yz⟩ => by
      obtain ⟨x, xz⟩ := (range z).mp zh
      exact oθ.transitive z (valueMem xz) y yz⟩
  exact ⟨θ, q, heightV, restriction,
    ⟨limθ, increasing, ⟨oθ, values, H, range, sup⟩, fun _ _ _ xz => valueMem xz⟩⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
