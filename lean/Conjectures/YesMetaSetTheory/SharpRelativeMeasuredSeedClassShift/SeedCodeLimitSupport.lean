import Conjectures.YesMetaSetTheory.SharpRelativeMeasuredSeedClassShift.SeedCodeNamedTail
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullTermCofinality

/-! # 相对原码的极限生成元之前的有限支撑 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {ω B α T : M.Domain}

private theorem sharp_seed_split_at_l (i : (fun X : M.Domain => {x // M.mem x X}) α) (b : List ((fun X : M.Domain => {x // M.mem x X}) α))
    (order : b.Pairwise (fun a c => M.mem a.val c.val)) (hit : i ∈ b) :
    ∃ h t, b = h ++ i :: t ∧ ∀ a ∈ h, M.mem a.val i.val := by
  induction b with
  | nil => simp at hit
  | cons a b ih =>
    obtain ⟨above, tail⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp hit with rfl | inside
    · exact ⟨[], b, rfl, by simp⟩
    · obtain ⟨h, t, split, low⟩ := ih tail inside
      refine ⟨a :: h, t, congrArg (List.cons a) split, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact above i inside
      · exact low c hc

private theoremₛ sharp_seed_reindex_slots_l {d : Nat} (slots : Fin d → (fun X : M.Domain => {x // M.mem x X}) B ⊕ (fun X : M.Domain => {x // M.mem x X}) α)
    (term : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)) (base : ∀ a ∈ term.base_support, ∃ j, slots j = .inl a)
    (ord : ∀ a ∈ term.ord_support, ∃ j, slots j = .inr a) :
    ∃ t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T), t.subst (fun j => .gen (slots j)) = term := by
  induction term with
  | gen a =>
    cases a with
    | inl a =>
      obtain ⟨j, hj⟩ := base a (by simp [Wt_term_m.base_support])
      exact ⟨.gen j, congrArg Wt_term_m.gen hj⟩
    | inr a =>
      obtain ⟨j, hj⟩ := ord a (by simp [Wt_term_m.ord_support])
      exact ⟨.gen j, congrArg Wt_term_m.gen hj⟩
  | app l n ts ih =>
    have base' (i : Fin n) (a : (fun X : M.Domain => {x // M.mem x X}) B) (ha : a ∈ (ts i).base_support) : ∃ j, slots j = .inl a :=
      base a (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ha⟩)
    have ord' (i : Fin n) (a : (fun X : M.Domain => {x // M.mem x X}) α) (ha : a ∈ (ts i).ord_support) : ∃ j, slots j = .inr a :=
      ord a (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ha⟩)
    obtain ⟨us, hs⟩ := wt_collect_l (fun i => ih i (base' i) (ord' i))
    exact ⟨.app l n us, congrArg (Wt_term_m.app l n) (funext hs)⟩

/-- 每个低于极限生成元的原长项商元素都有严格较早的项表示。
    依据同一正规测度搬运实际尾段，保留原有限基集常元和全部函数标签。 -/
theoremₛ sharp_seed_named_limit_support_l
    {c X R C S D L H θ E κ J Δ Cf Qf S₀ P Tf A Ff V : M.Domain}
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
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
    (i : (fun X : M.Domain => {x // M.mem x X}) α) (limit : M.IsLimitOrdinal i.val) (s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))
    (below : qM.model.mem (qM.term s) (qM.term ((fun i : (fun X : M.Domain => {x // M.mem x X}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i))) :
    ∃ t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T), Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) i.val t ∧ qM.term t = qM.term s := by
  obtain ⟨b, order, tracks⟩ := wt_ordinal_sort_l Z.1 oa (i :: s.ord_support)
  obtain ⟨h, t, split, headLow⟩ :=
    sharp_seed_split_at_l i b order ((tracks i).mpr (List.mem_cons.mpr (Or.inl rfl)))
  subst b
  let head : Fin h.length → (fun X : M.Domain => {x // M.mem x X}) α := h.get
  let late : Fin (t.length + 1) → (fun X : M.Domain => {x // M.mem x X}) α := (i :: t).get
  have lateFirst : late 0 = i := rfl
  obtain ⟨hOrder, tOrder, _⟩ := List.pairwise_append.mp order
  have headOrder (j k : Fin h.length) (lt : j < k) : M.mem (head j).val (head k).val :=
    (List.pairwise_iff_getElem.mp hOrder) j.val k.val j.isLt k.isLt lt
  have lateOrder (j k : Fin (t.length + 1)) (lt : j < k) : M.mem (late j).val (late k).val :=
    (List.pairwise_iff_getElem.mp tOrder) j.val k.val j.isLt k.isLt lt
  obtain ⟨d, di, above⟩ := sharp_finite_upper_l (ZF.modelsKP Z) (fun _ hx => limit.1.mem hx) limit.2.1
    limit.2.2 (fun j => (head j).val) (fun j => headLow (head j) (List.get_mem h j))
  obtain ⟨a, first, ai, increasing⟩ :=
    em_tail_exists_l (fun _ hx => limit.1.mem hx) limit.2.2 t.length di
  let early (j : Fin (t.length + 1)) : (fun X : M.Domain => {x // M.mem x X}) α :=
    ⟨a j, oa.transitive i.val i.property (a j) (ai j)⟩
  have headEarly (j : Fin h.length) (k : Fin (t.length + 1)) : M.mem (head j).val (early k).val := by
    by_cases zero : k = 0
    · rw [zero]
      change M.mem (head j).val (a 0)
      rw [first]
      exact above j
    · have pos : (0 : Fin (t.length + 1)) < k := Nat.pos_of_ne_zero (fun eq => zero (Fin.ext eq))
      exact (limit.1.mem (ai k)).transitive (a 0) (increasing 0 k pos) _
        (first.symm ▸ above j)
  have earlyLate (j k : Fin (t.length + 1)) : M.mem (early j).val (late k).val := by
    by_cases zero : k = 0
    · rw [zero, lateFirst]
      exact ai j
    · have pos : (0 : Fin (t.length + 1)) < k := Nat.pos_of_ne_zero (fun eq => zero (Fin.ext eq))
      exact (oa.mem (late k).property).transitive i.val (lateFirst ▸ lateOrder 0 k pos) _ (ai j)
  let params : Fin s.base_support.length → (fun X : M.Domain => {x // M.mem x X}) B := s.base_support.get
  let slots := sharp_seed_named_slots_l head late params
  have named (x : (fun X : M.Domain => {x // M.mem x X}) B) (hx : x ∈ s.base_support) : ∃ j, slots j = .inl x := by
    obtain ⟨j, hj⟩ := List.get_of_mem hx
    exact ⟨j.natAdd (h.length + (t.length + 1)),
      by simpa only [slots, sharp_seed_named_slots_l, Fin.addCases_right, Function.comp_apply, params]
        using congrArg Sum.inl hj⟩
  have ordinals (x : (fun X : M.Domain => {x // M.mem x X}) α) (hx : x ∈ s.ord_support) : ∃ j, slots j = .inr x := by
    have within := (tracks x).mpr (List.mem_cons.mpr (Or.inr hx))
    rcases List.mem_append.mp within with headX | tailX
    · obtain ⟨j, hj⟩ := List.get_of_mem headX
      exact ⟨(j.castAdd (t.length + 1)).castAdd s.base_support.length,
        by simpa only [slots, sharp_seed_named_slots_l, Fin.addCases_left, Function.comp_apply, head]
          using congrArg Sum.inr hj⟩
    · obtain ⟨j, hj⟩ := List.get_of_mem tailX
      exact ⟨(j.natAdd h.length).castAdd s.base_support.length,
        by simpa only [slots, sharp_seed_named_slots_l, Fin.addCases_left, Fin.addCases_right,
          Function.comp_apply, late] using congrArg Sum.inr hj⟩
  obtain ⟨f, read⟩ := sharp_seed_reindex_slots_l Z slots s named ordinals
  have oldValue : qM.model.mem (qM.term (sharp_seed_named_term_l Z head late params f))
      (qM.term ((fun i : (fun X : M.Domain => {x // M.mem x X}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0))) := by
    change qM.model.mem (qM.term (f.subst (fun j => .gen (slots j)))) (qM.term ((fun i : (fun X : M.Domain => {x // M.mem x X}) α => (Wt_term_m.gen (.inr i) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0)))
    rwa [read, lateFirst]
  have same := sharp_seed_named_tail_quotient_l Z src tr weak BX HX hw oa ord κX cap ind family bp cover
    en inc witness base measure hH qM head early late params headOrder increasing lateOrder
    headEarly earlyLate f oldValue
  refine ⟨sharp_seed_named_term_l Z head early params f, ?_, same.trans (congrArg qM.term read)⟩
  apply f.ord_support_rename_l (sharp_seed_named_slots_l head early params) (fun x => M.mem x.val i.val)
  intro j x
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · simp only [sharp_seed_named_slots_l, Fin.addCases_left, Function.comp_apply, Sum.inr.injEq]
      rintro rfl
      exact headLow (head a) (List.get_mem h a)
    · simp only [sharp_seed_named_slots_l, Fin.addCases_left, Fin.addCases_right,
        Function.comp_apply, Sum.inr.injEq]
      rintro rfl
      exact ai a
  · simp [sharp_seed_named_slots_l]

end YesMetaZFC.SetTheory.InnerModel
