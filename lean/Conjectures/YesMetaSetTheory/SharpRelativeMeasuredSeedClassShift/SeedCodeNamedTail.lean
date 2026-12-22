import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintSourceStretch
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.MeasuredRemarkableTerms

/-! # 带名 EM 项在同一正规测度的分离尾块上回归 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω B α T : M.Domain}

/-- 头部、尾段、名字各用原项语言中的实际生成元。 -/
def sharp_seed_named_slots_l {r n m : Nat}
    (head : Fin r → (fun X : M.Domain => {x // M.mem x X}) α) (tail : Fin n → (fun X : M.Domain => {x // M.mem x X}) α) (params : Fin m → (fun X : M.Domain => {x // M.mem x X}) B) :
    Fin (r + n + m) → (fun X : M.Domain => {x // M.mem x X}) B ⊕ (fun X : M.Domain => {x // M.mem x X}) α :=
  Fin.addCases (Fin.addCases (Sum.inr ∘ head) (Sum.inr ∘ tail)) (Sum.inl ∘ params)

noncomputable def sharp_seed_named_term_l {r n m : Nat}
    (head : Fin r → (fun X : M.Domain => {x // M.mem x X}) α) (tail : Fin n → (fun X : M.Domain => {x // M.mem x X}) α) (params : Fin m → (fun X : M.Domain => {x // M.mem x X}) B)
    (t : Wt_term_m (Fin (r + n + m)) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) :=
  t.subst (fun i => .gen (sharp_seed_named_slots_l head tail params i))

section Tail
variable {c X R C S D L H θ E κ J Δ Cf Qf S₀ P Tf A Ff V : M.Domain}
  (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D L) (BX : M.MemberSubset B X)
  (HX : M.MemberSubset H X) (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ord : M.IsOrdinal κ)
  (κX : M.MemberSubset κ X) (cap : M.MemberSubset H κ)
  (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
  (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Qf S₀ P Tf J A Ff)
  (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ) (cover : M.MemberSubset ω θ)
  (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H) (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)
  (witness : Bl_witness_d (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1))
  (base : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) (measure : Nm_measure_d κ V) (hH : M.mem H V)

include src tr weak BX HX hw oa ord κX cap ind family bp cover en inc witness base measure hH in
/-- 两段在同一个有限赋值中读取。正规测度保持低于原尾首点的实际值，
    因此原长项商中的等号直接由相同的实际值见证。 -/
theoremₛ sharp_seed_named_tail_quotient_l
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ)) {r n m : Nat}
    (head : Fin r → (fun X : M.Domain => {x // M.mem x X}) α) (early late : Fin (n + 1) → (fun X : M.Domain => {x // M.mem x X}) α) (params : Fin m → (fun X : M.Domain => {x // M.mem x X}) B)
    (headOrder : ∀ i j, i < j → M.mem (head i).val (head j).val)
    (earlyOrder : ∀ i j, i < j → M.mem (early i).val (early j).val)
    (lateOrder : ∀ i j, i < j → M.mem (late i).val (late j).val)
    (headEarly : ∀ i j, M.mem (head i).val (early j).val)
    (earlyLate : ∀ i j, M.mem (early i).val (late j).val)
    (t : Wt_term_m (Fin (r + (n + 1) + m)) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T))
    (below : qM.model.mem (qM.term (sharp_seed_named_term_l Z head late params t))
      (qM.term ((fun i : (fun X : M.Domain => {x // M.mem x X}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0)))) :
    qM.term (sharp_seed_named_term_l Z head early params t) =
      qM.term (sharp_seed_named_term_l Z head late params t) := by
  let Eval := bl_finite_source_l Z src tr weak BX HX hw oa ord κX cap ind family bp cover en inc witness base
  let old := sharp_seed_named_term_l Z head late params t
  let new := sharp_seed_named_term_l Z head early params t
  let names := (List.ofFn head ++ List.ofFn early) ++ List.ofFn late
  let rows := old :: new :: names.map (fun i : (fun X : M.Domain => {x // M.mem x X}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)))
  obtain ⟨p, hp⟩ := Eval.place rows
  have place : Bl_finite_place_d Z Subtype.val H rows p := hp
  have supported (a : (fun X : M.Domain => {x // M.mem x X}) α) (ha : a ∈ names) : a ∈ bl_support_l Z rows :=
    (bl_support_iff_l Z).mpr
      ⟨(fun i : (fun X : M.Domain => {x // M.mem x X}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) a, List.mem_cons.mpr (Or.inr (List.mem_cons.mpr
          (Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩)))),
        by simp [Wt_term_m.ord_support]⟩
  have hh (i : Fin r) : head i ∈ bl_support_l Z rows :=
    supported _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩)))))
  have ha (i : Fin (n + 1)) : early i ∈ bl_support_l Z rows :=
    supported _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩)))))
  have hb (i : Fin (n + 1)) : late i ∈ bl_support_l Z rows :=
    supported _ (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  have lowerPlace : Eval.valid [old, (fun i : (fun X : M.Domain => {x // M.mem x X}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0)] p := by
    apply Eval.restrict _ hp
    intro x hx
    rcases (show x = old ∨ x = (fun i : (fun X : M.Domain => {x // M.mem x X}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0) from by simpa using hx) with rfl | rfl
    · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_map.mpr
        ⟨late 0, List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨0, rfl⟩)), rfl⟩))))
  let x := Eval.value p old
  have lower : M.mem x.val (p (late 0)).val := by
    have h := (smem_member_l (kp_pair_l (ZF.modelsKP Z)) src.1 src.2 _ _).mp
      ((Eval.mem_iff old ((fun i : (fun X : M.Domain => {x // M.mem x X}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0)) lowerPlace).mp ((qM.mem_iff old ((fun i : (fun X : M.Domain => {x // M.mem x X}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0))).mp below))
    change M.mem x.val (bl_value_l Z src weak BX hw p ((fun i : (fun X : M.Domain => {x // M.mem x X}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0))).val at h
    rwa [bl_value_gen_l] at h
  let val (v : (fun X : M.Domain => {x // M.mem x X}) α) := (p v).val
  let named (b : (fun X : M.Domain => {x // M.mem x X}) B) := b.val
  let assignment := Subtype.val ∘ bl_seed_value_l Z src BX p
  have slots (v : Fin (n + 1) → (fun X : M.Domain => {x // M.mem x X}) α) :
      assignment ∘ sharp_seed_named_slots_l head v params =
        Fin.addCases (Fin.addCases (val ∘ head) (val ∘ v)) (named ∘ params) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Function.comp_apply, sharp_seed_named_slots_l, Fin.addCases_left] <;> rfl
      · simp only [Function.comp_apply, sharp_seed_named_slots_l, Fin.addCases_left, Fin.addCases_right] <;> rfl
    · simp only [Function.comp_apply, sharp_seed_named_slots_l, Fin.addCases_right] <;> rfl
  have read (v : Fin (n + 1) → (fun X : M.Domain => {x // M.mem x X}) α) :
      Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) L assignment (St_realize_m (kp_pair_l (ZF.modelsKP Z)) (sharp_seed_named_term_l Z head v params t)) x.val ↔
      Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) L (Fin.addCases (Fin.addCases (val ∘ head) (val ∘ v)) (named ∘ params))
        (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) x.val := by
    have h := st_eval_rename_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 (sharp_seed_named_slots_l head v params) assignment t x.val
    rw [slots v] at h
    exact h
  have oldValue := (read late).mp (bl_value_spec_l Z src weak BX hw p old)
  have replay := sharp_measured_tail_eval_l Z hw ord src tr κX BX weak measure hH ind
    (val ∘ head) (val ∘ early) (val ∘ late) (named ∘ params)
    (fun i => place.1 _ (hh i)) (fun i => place.1 _ (ha i)) (fun i => place.1 _ (hb i))
    (fun i => (params i).property)
    (fun i j ij => place.2 _ _ (hh i) (hh j) (headOrder i j ij))
    (fun i j ij => place.2 _ _ (ha i) (ha j) (earlyOrder i j ij))
    (fun i j ij => place.2 _ _ (hb i) (hb j) (lateOrder i j ij))
    (fun i j => place.2 _ _ (hh i) (ha j) (headEarly i j))
    (fun i j => place.2 _ _ (ha i) (hb j) (earlyLate i j)) t (Or.inr ⟨lower, oldValue⟩)
  have equal : Eval.value p new = x :=
    Subtype.ext (wt_eval_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 _ _
      (bl_value_spec_l Z src weak BX hw p new) ((read early).mpr replay.1))
  have both : Eval.valid [new, old] p := by
    apply Eval.restrict _ hp
    intro z hz
    rcases (show z = new ∨ z = old from by simpa using hz) with rfl | rfl
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    · exact List.mem_cons.mpr (Or.inl rfl)
  exact (qM.eq_iff new old).mpr ((Eval.eq_iff new old both).mpr equal)

end Tail
end YesMetaZFC.SetTheory.InnerModel
