import Conjectures.YesMetaSetTheory.SharpEmCollapseGeneratorAgreement.BlueprintSourceStretch
import YesMetaZFC.Model.SetTheory.EM.TailRegression
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullTermCofinality
import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.MeasuredRemarkableTerms
import Conjectures.YesMetaSetTheory.SharpMeasuredRealNotConstructible.RemarkableTerms
import Conjectures.YesMetaSetTheory.SharpMeasuredSameSourceFullLTwoSuccessors.TermPrefixCardinality

/-! # 同一 EM 蓝图中极限生成元以下的较早项支撑 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ sharp_em_split_at_l {α : M.Domain}
    (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (L : List ((fun a : M.Domain => {x : M.Domain // M.mem x a}) α))
    (order : L.Pairwise (fun a b => M.mem a.val b.val)) (hit : i ∈ L) :
    ∃ h t, L = h ++ i :: t ∧ ∀ a ∈ h, M.mem a.val i.val := by
  induction L with
  | nil => simp at hit
  | cons a L ih =>
    obtain ⟨above, tail⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp hit with eq | inside
    · subst a
      exact ⟨[], L, rfl, by simp⟩
    · obtain ⟨h, t, split, low⟩ := ih tail inside
      refine ⟨a :: h, t, congrArg (List.cons a) split, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact above i inside
      · exact low b hb

private abbrev sharp_em_slots_m {D : Type u} {m n : Nat}
    (head : Fin m → D) (tail : Fin n → D) : Fin (m + n) → D :=
  Fin.addCases (motive := fun _ => D) head tail

theoremₛ sharp_em_join_order_l {α : M.Domain} {m n : Nat}
    {h : Fin m → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α} {t : Fin n → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α}
    (left : ∀ i j, i < j → M.mem (h i).val (h j).val)
    (right : ∀ i j, i < j → M.mem (t i).val (t j).val)
    (across : ∀ i j, M.mem (h i).val (t j).val) :
    ∀ i j, i < j → M.mem (sharp_em_slots_m h t i).val (sharp_em_slots_m h t j).val := by
  intro i j
  refine Fin.addCases (fun i j => ?_) (fun i j => ?_) i j
  · refine Fin.addCases (fun j lt => ?_) (fun j _ => ?_) j
    · simpa only [sharp_em_slots_m, Fin.addCases_left] using left i j (show i.val < j.val from lt)
    · simpa only [sharp_em_slots_m, Fin.addCases_left, Fin.addCases_right] using across i j
  · refine Fin.addCases (fun j lt => ?_) (fun j lt => ?_) j
    · have impossible : m + i.val < j.val := lt
      omega
    · have index : m + i.val < m + j.val := lt
      simpa only [sharp_em_slots_m, Fin.addCases_right] using right i j (show i.val < j.val by omega)

variable {ω B α T : M.Domain}

private theoremₛ sharp_em_pure_reindex_l {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α)
    (empty : ∀ x, ¬ M.mem x B) (s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))
    (covered : ∀ a, a ∈ s.ord_support → ∃ i, v i = a) :
    ∃ t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T), (fun {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) => t.subst (fun i => (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (v i))) v t = s := by
  induction s with
  | gen a =>
    cases a with
    | inl b => exact (empty b.val b.property).elim
    | inr b =>
      obtain ⟨i, hi⟩ := covered b (by simp [Wt_term_m.ord_support])
      exact ⟨.gen i, congrArg (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) hi⟩
  | app l n ss ih =>
    have sub (i : Fin n) (a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (ha : a ∈ (ss i).ord_support) :
        a ∈ (Wt_term_m.app l n ss).ord_support := by
      simp only [Wt_term_m.ord_support, List.mem_flatten, List.mem_ofFn]
      exact ⟨_, ⟨i, rfl⟩, ha⟩
    obtain ⟨ts, read⟩ := wt_collect_l (fun i => ih i (fun a ha => covered a (sub i a ha)))
    exact ⟨.app l n ts, congrArg (Wt_term_m.app l n) (funext read)⟩

private theoremₛ sharp_em_expanded_support_l {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α)
    (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T))
    {a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α} (ha : a ∈ ((fun {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) => t.subst (fun i => (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (v i))) v t).ord_support) : ∃ i, v i = a :=
  t.ord_support_rename_l (fun i => (Sum.inr (v i) : (fun a : M.Domain => {x : M.Domain // M.mem x a}) B ⊕ (fun a : M.Domain => {x : M.Domain // M.mem x a}) α))
    (fun a => ∃ i, v i = a) (fun i _ h => ⟨i, Sum.inr.inj h⟩) a ha

private theoremₛ sharp_em_assign_slots_l {α : M.Domain} {D : Type u} {n : Nat}
    (v : Fin n → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (unique : Function.Injective v)
    (f : Fin n → D) (default : D) :
    ∃ p : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α → D, ∀ i, p (v i) = f i := by
  classical
  have choices (x : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) : ∃ y : D, ∀ i, v i = x → y = f i := by
    by_cases hit : ∃ i, v i = x
    · obtain ⟨i, hi⟩ := hit
      exact ⟨f i, fun j hj => congrArg f (unique (hi.trans hj.symm))⟩
    · exact ⟨default, fun i hi => (hit ⟨i, hi⟩).elim⟩
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice choices
  exact ⟨p, fun i => hp (v i) i rfl⟩

section Source
variable {c X R C S D K H θ E κ J Δ Cf Q S₀ P Tf A Ff : M.Domain}
  (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (tr : M.TransitiveSet X)
  (weak : Wsk_d (kp_pair_l (ZF.modelsKP Z)) ω c X B C S T D K) (BX : M.MemberSubset B X)
variable {nx : Nonempty {x // M.mem x X}}

include tr in
private theoremₛ sharp_em_native_expansion_l
    (hw : M.IsOmega ω) {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (p : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)
    (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) (x : ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain) :
    St_term_native_d (N := (rt_model_l X nx)) (kp_pair_l (ZF.modelsKP Z)) (p ∘ v) ⟨B, weak.point⟩ t x ↔
      Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Subtype.val ∘ bl_seed_value_l Z src BX p)
        (St_realize_m (kp_pair_l (ZF.modelsKP Z)) ((fun {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) => t.subst (fun i => (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (v i))) v t)) x.val := by
  let b : ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain := ⟨B, weak.point⟩
  let ρ : Env ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) (d + 2) := ((⟨p ∘ v, fun _ => b⟩ : Env ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)) d).push b).push x
  let η : Env ((rt_model_l X nx)) (d + 2) := ⟨ρ.bound, ρ.free⟩
  let args (i : Fin d) : Term (d + 2) := .bound i.succ.succ
  let default : Term (d + 2) := .bound (0 : Fin (d + 1)).succ
  let φ : Formula 0 (d + 2) := st_term_m (kp_pair_l (ZF.modelsKP Z)) t args default .newest
  have native : Definitional.Semantics.satisfies Semantics.interpretation η φ ↔
      St_term_native_d (N := (rt_model_l X nx)) (kp_pair_l (ZF.modelsKP Z)) (p ∘ v) ⟨B, weak.point⟩ t x :=
    st_term_native_sat_l (kp_pair_l (ZF.modelsKP Z)) (rt_model_ext_l Z.1 tr nx) t η args default .newest
  have actual : Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔
      Wt_eval_d (kp_pair_l (ZF.modelsKP Z)) K (Subtype.val ∘ p ∘ v) (St_realize_m (kp_pair_l (ZF.modelsKP Z)) t) x.val :=
    st_term_sat_l (kp_pair_l (ZF.modelsKP Z)) Z hw src.1 b weak (smem_ext_l (kp_pair_l (ZF.modelsKP Z)) src.1 src.2 tr Z.1)
      t ρ args default .newest rfl
  exact native.symm.trans ((pure_raise_sat_l φ η).symm.trans
    ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) src nx (pure_raise_m φ) η).trans
      ((pure_raise_sat_l φ ρ).trans (actual.trans
        (st_eval_rename_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 (fun i => Sum.inr (v i))
          (Subtype.val ∘ bl_seed_value_l Z src BX p) t x.val).symm))))

variable (HX : M.MemberSubset H X)
  (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (ord : M.IsOrdinal κ)
  (cap : M.MemberSubset H κ)
  (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H)
  (family : Mc_family_d (ZF.modelsKP Z) ω κ c X B B Cf Q S₀ P Tf J A Ff)
  (bp : Bp_set_d (kp_pair_l (ZF.modelsKP Z)) ω c X B B H J Δ)
  (cover : M.MemberSubset ω θ) (en : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) E θ H)
  (inc : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) E θ)

/-- Regression for the original standard term on separated blocks of generators. -/
def Sharp_em_tail_preservation_d (H : M.Domain) (b : ((rt_model_l X nx)).Domain) : Prop :=
  ∀ {r n : Nat} (head : Fin r → ((rt_model_l X nx)).Domain) (early late : Fin (n + 1) → ((rt_model_l X nx)).Domain),
    (∀ i, M.mem (head i).val H) → (∀ i, M.mem (early i).val H) → (∀ i, M.mem (late i).val H) →
    (∀ i j, i < j → M.mem (head i).val (head j).val) →
    (∀ i j, i < j → M.mem (early i).val (early j).val) →
    (∀ i j, i < j → M.mem (late i).val (late j).val) →
    (∀ i j, M.mem (head i).val (early j).val) → (∀ i j, M.mem (early i).val (late j).val) →
    ∀ (t : Wt_term_m (Fin (r + (n + 1))) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) {x : ((rt_model_l X nx)).Domain},
      M.mem x.val (early 0).val →
      St_term_native_d (N := (rt_model_l X nx)) (kp_pair_l (ZF.modelsKP Z)) (sharp_em_slots_m head early) b t x →
      St_term_native_d (N := (rt_model_l X nx)) (kp_pair_l (ZF.modelsKP Z)) (sharp_em_slots_m head late) b t x


include ord cap in
private theoremₛ sharp_em_tail_of_remarkable_l (empty : ∀ x, ¬ M.mem x B)
    (remarkable : SharpRemarkable_d (kp_pair_l (ZF.modelsKP Z)) ω T (fun x : ((rt_model_l X nx)).Domain => M.mem x.val H)) :
    (Sharp_em_tail_preservation_d Z (ω := ω) (T := T) (nx := nx) H ⟨B, weak.point⟩) := by
  intro r n head early late _ earlyIn lateIn _ earlyOrder lateOrder headEarly earlyLate t x lower value
  have defaultLow : M.mem B (early 0).val :=
    (ord.mem (cap _ (earlyIn 0))).empty_mem_of_nonempty (ZF.modelsKP Z) ⟨x.val, lower⟩ empty
  exact (@remarkable r n head early late t earlyIn lateIn earlyOrder lateOrder earlyLate
    (fun i => headEarly i 0) ⟨B, weak.point⟩ x defaultLow lower value).1

include src tr BX HX hw ord ind in
private theoremₛ sharp_em_tail_of_measure_l {U : M.Domain}
    (measure : Nm_measure_d κ U) (hH : M.mem H U) : (Sharp_em_tail_preservation_d Z (ω := ω) (T := T) (nx := nx) H ⟨B, weak.point⟩) := by
  have sub : M.MemberSubset κ X := by
    intro y hy
    obtain_dep ⟨z, hz, yz⟩ := nm_large_unbounded_l Z ord measure.ultra
      measure.nonprincipal measure.complete hH y hy
    exact tr z (HX z hz) y yz
  intro r n head early late hh ha hb ih ia ib headEarly earlyLate t x lower value
  exact sharp_measured_tail_native_l Z (nx := nx) hw ord src tr sub BX weak measure hH ind
    head early late hh ha hb ih ia ib headEarly earlyLate t lower value

include src tr weak BX HX hw oa ord cap ind family bp cover en inc

/-- 原蓝图的成员原子可在较早尾块读取。沿相隔尾块保持该值后，等号原子由
    包含两段坐标的同一个赋值读回。 -/
private theoremₛ sharp_em_move_tail_l
    (preserve : (Sharp_em_tail_preservation_d Z (ω := ω) (T := T) (nx := nx) H ⟨B, weak.point⟩))
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ)) {r n : Nat}
    (head : Fin r → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (early late : Fin (n + 1) → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α)
    (oldOrder : ∀ i j, i < j →
      M.mem (sharp_em_slots_m head late i).val (sharp_em_slots_m head late j).val)
    (newOrder : ∀ i j, i < j →
      M.mem (sharp_em_slots_m head early i).val (sharp_em_slots_m head early j).val)
    (across : ∀ i j, M.mem (early i).val (late j).val)
    (t : Wt_term_m (Fin (r + (n + 1))) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T))
    (below : qM.model.mem (qM.term ((fun {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) => t.subst (fun i => (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (v i))) (sharp_em_slots_m head late) t)) (qM.term ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0)))) :
    qM.term ((fun {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) => t.subst (fun i => (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (v i))) (sharp_em_slots_m head early) t) = qM.term ((fun {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) => t.subst (fun i => (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (v i))) (sharp_em_slots_m head late) t) := by
  let old := sharp_em_slots_m head late
  let new := sharp_em_slots_m head early
  let s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := (fun {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) => t.subst (fun i => (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (v i))) old t
  let s' : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T) := (fun {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) => t.subst (fun i => (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (v i))) new t
  let eval := bl_value_l Z src weak BX hw (α := α)
  have atomRead (q : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α → ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain) (s t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))
      (valid : Bl_finite_place_d Z Subtype.val H [s, t] q) (member : Bool) :
      Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ member s t ↔
        if member then M.PairMember (kp_pair_l (ZF.modelsKP Z)) (eval q s).val (eval q t).val R
        else (eval q s).val = (eval q t).val := by
    have used (a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (ha : a ∈ s.ord_support ∨ a ∈ t.ord_support) :
        a ∈ bl_support_l Z [s, t] :=
      (bl_support_iff_l Z).mpr (ha.elim (fun h => ⟨s, by simp, h⟩) (fun h => ⟨t, by simp, h⟩))
    exact bl_assigned_l Z hw ord oa src tr weak BX HX cap family bp ind member s t
      (Subtype.val ∘ bl_seed_value_l Z src BX q) (fun _ => rfl)
      (fun a ha => valid.1 a (used a ha))
      (fun a b ha hb ab => valid.2 a b (used a ha) (used b hb) ab)
      (bl_value_spec_l Z src weak BX hw q s) (bl_value_spec_l Z src weak BX hw q t)
  let names := List.ofFn old ++ List.ofFn new
  let rows := names.map (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T)))
  obtain ⟨p, placed⟩ := bl_place_from_length_l Z src weak HX hw oa cover en inc rows
  have allNames (a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (ha : a ∈ names) : a ∈ bl_support_l Z rows :=
    (bl_support_iff_l Z).mpr ⟨(fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) a, List.mem_map.mpr ⟨a, ha, rfl⟩, by simp [Wt_term_m.ord_support]⟩
  have was (i : Fin (r + (n + 1))) : old i ∈ bl_support_l Z rows :=
    allNames _ (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  have now (i : Fin (r + (n + 1))) : new i ∈ bl_support_l Z rows :=
    allNames _ (List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  have hSupport (i : Fin r) : head i ∈ bl_support_l Z rows := by
    simpa only [old, sharp_em_slots_m, Fin.addCases_left] using was (i.castAdd (n + 1))
  have eSupport (i : Fin (n + 1)) : early i ∈ bl_support_l Z rows := by
    simpa only [new, sharp_em_slots_m, Fin.addCases_right] using now (i.natAdd r)
  have lSupport (i : Fin (n + 1)) : late i ∈ bl_support_l Z rows := by
    simpa only [old, sharp_em_slots_m, Fin.addCases_right] using was (i.natAdd r)
  have reflects (i j : Fin (r + (n + 1))) (rel : M.mem (old i).val (old j).val) : i < j := by
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · exact lt
    · obtain rfl := Fin.ext eq
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ rel).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((oa.mem (old j).property).transitive _ rel _
        (oldOrder j i gt))).elim
  have injective : Function.Injective old := by
    intro i j eq
    rcases Nat.lt_trichotomy i.val j.val with lt | e | gt
    · have loop : M.mem (old j).val (old j).val :=
        Eq.mp (congrArg (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => M.mem a.val (old j).val) eq) (oldOrder i j lt)
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ loop).elim
    · exact Fin.ext e
    · have loop : M.mem (old j).val (old j).val :=
        Eq.mp (congrArg (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => M.mem (old j).val a.val) eq) (oldOrder j i gt)
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ loop).elim
  obtain ⟨q, read⟩ := sharp_em_assign_slots_l old injective (p ∘ new) (⟨B, weak.point⟩ : ((smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) src.1.2.1)).Domain)
  have supportS {a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α} (ha : a ∈ s.ord_support) : ∃ i, old i = a :=
    sharp_em_expanded_support_l Z old t ha
  have supportS' {a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α} (ha : a ∈ s'.ord_support) : ∃ i, new i = a :=
    sharp_em_expanded_support_l Z new t ha
  have used (a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (ha : a ∈ bl_support_l Z [s, (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0)]) : ∃ i, old i = a := by
    obtain ⟨v, hv, hit⟩ := (bl_support_iff_l Z).mp ha
    rcases List.mem_cons.mp hv with rfl | hv
    · exact supportS hit
    · have same : v = (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0) := by simpa using hv
      subst v
      have sameName : a = late 0 := by simpa only [Wt_term_m.ord_support, List.mem_singleton] using hit
      exact ⟨(0 : Fin (n + 1)).natAdd r, by
        simpa only [old, sharp_em_slots_m, Fin.addCases_right] using sameName.symm⟩
  have valid : Bl_finite_place_d Z Subtype.val H [s, (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0)] q := by
    constructor
    · intro a ha
      obtain ⟨i, rfl⟩ := used a ha
      rw [read i]
      exact placed.1 _ (now i)
    · intro a b ha hb ab
      obtain ⟨i, rfl⟩ := used a ha
      obtain ⟨j, rfl⟩ := used b hb
      rw [read i, read j]
      exact placed.2 _ _ (now i) (now j) (newOrder i j (reflects i j ab))
  let x := eval q s
  have movedCut : q (late 0) = p (early 0) := by
    simpa only [old, new, sharp_em_slots_m, Fin.addCases_right, Function.comp_apply] using
      read ((0 : Fin (n + 1)).natAdd r)
  have sourceBelow := (atomRead q s ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0)) valid true).mp
    ((qM.mem_iff s ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0))).mp below)
  have cutVal : eval q ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0)) = p (early 0) :=
    (bl_value_gen_l Z src weak BX hw q (late 0)).trans movedCut
  have lower : M.mem x.val (p (early 0)).val := by
    rw [cutVal] at sourceBelow
    exact ((src.2 _ _).mp sourceBelow).2.2
  have applySlots (v : Fin (n + 1) → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) :
      p ∘ sharp_em_slots_m head v = sharp_em_slots_m (p ∘ head) (p ∘ v) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Function.comp_apply, sharp_em_slots_m, Fin.addCases_left, Fin.addCases_right]
  have mapped : q ∘ old = sharp_em_slots_m (p ∘ head) (p ∘ early) :=
    (funext read).trans (applySlots early)
  have earlyValue : St_term_native_d (N := (rt_model_l X nx)) (kp_pair_l (ZF.modelsKP Z))
      (sharp_em_slots_m (p ∘ head) (p ∘ early)) ⟨B, weak.point⟩ t x :=
    mapped ▸ (sharp_em_native_expansion_l Z src tr weak BX (nx := nx) hw old q t x).mpr
      (bl_value_spec_l Z src weak BX hw q s)
  have laterValue := preserve (p ∘ head) (p ∘ early) (p ∘ late)
    (fun i => placed.1 _ (hSupport i)) (fun i => placed.1 _ (eSupport i))
    (fun i => placed.1 _ (lSupport i))
    (fun i j lt => placed.2 _ _ (hSupport i) (hSupport j) (by
      simpa only [sharp_em_slots_m, Fin.addCases_left] using
        newOrder (i.castAdd (n + 1)) (j.castAdd (n + 1)) (show i.val < j.val from lt)))
    (fun i j lt => placed.2 _ _ (eSupport i) (eSupport j) (by
      simpa only [sharp_em_slots_m, Fin.addCases_right] using newOrder (i.natAdd r) (j.natAdd r)
        (show r + i.val < r + j.val by omega)))
    (fun i j lt => placed.2 _ _ (lSupport i) (lSupport j) (by
      simpa only [sharp_em_slots_m, Fin.addCases_right] using oldOrder (i.natAdd r) (j.natAdd r)
        (show r + i.val < r + j.val by omega)))
    (fun i j => placed.2 _ _ (hSupport i) (eSupport j) (by
      simpa only [sharp_em_slots_m, Fin.addCases_left, Fin.addCases_right] using
        newOrder (i.castAdd (n + 1)) (j.natAdd r)
          (show i.val < r + j.val from Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r j.val))))
    (fun i j => placed.2 _ _ (eSupport i) (lSupport j) (across i j)) t lower earlyValue
  have valueAt (v : Fin (n + 1) → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α)
      (value : St_term_native_d (N := (rt_model_l X nx)) (kp_pair_l (ZF.modelsKP Z)) (sharp_em_slots_m (p ∘ head) (p ∘ v)) ⟨B, weak.point⟩ t x) :
      eval p ((fun {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) => t.subst (fun i => (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (v i))) (sharp_em_slots_m head v) t) = x := by
    have actual := (sharp_em_native_expansion_l Z src tr weak BX (nx := nx) hw
      (sharp_em_slots_m head v) p t x).mp ((applySlots v).symm ▸ value)
    exact Subtype.ext (wt_eval_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 weak.graph.1 _ _
      (bl_value_spec_l Z src weak BX hw p ((fun {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) => t.subst (fun i => (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (v i))) (sharp_em_slots_m head v) t)) actual)
  have inside (a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (ha : a ∈ bl_support_l Z [s', s]) : a ∈ bl_support_l Z rows := by
    obtain ⟨v, hv, hit⟩ := (bl_support_iff_l Z).mp ha
    rcases List.mem_cons.mp hv with rfl | hv
    · obtain ⟨i, rfl⟩ := supportS' hit
      exact now i
    · have same : v = s := by simpa using hv
      subst v
      obtain ⟨i, rfl⟩ := supportS hit
      exact was i
  have both : Bl_finite_place_d Z Subtype.val H [s', s] p := ⟨fun a ha => placed.1 _ (inside a ha),
    fun a b ha hb ab => placed.2 _ _ (inside a ha) (inside b hb) ab⟩
  exact (qM.eq_iff s' s).mpr ((atomRead p s' s both false).mpr
    (congrArg Subtype.val ((valueAt early earlyValue).trans (valueAt late laterValue).symm)))

theoremₛ sharp_em_limit_support_of_tail_preservation_l
    (empty : ∀ x, ¬ M.mem x B) (preserve : (Sharp_em_tail_preservation_d Z (ω := ω) (T := T) (nx := nx) H ⟨B, weak.point⟩))
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
    (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (limit : M.IsLimitOrdinal i.val) (s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))
    (below : qM.model.mem (qM.term s) (qM.term ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i))) :
    ∃ t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T), Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) i.val t ∧ qM.term t = qM.term s := by
  obtain ⟨b, order, tracks⟩ := wt_ordinal_sort_l Z.1 oa (i :: s.ord_support)
  obtain ⟨h, t, split, headLow⟩ :=
    sharp_em_split_at_l i b order ((tracks i).mpr (List.mem_cons.mpr (Or.inl rfl)))
  subst b
  let head : Fin h.length → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α := h.get
  let late : Fin (t.length + 1) → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α := (i :: t).get
  have lateFirst : late 0 = i := rfl
  obtain ⟨hOrder, tOrder, cross⟩ := List.pairwise_append.mp order
  have headOrder (j k : Fin h.length) (lt : j < k) : M.mem (head j).val (head k).val :=
    (List.pairwise_iff_getElem.mp hOrder) j.val k.val j.isLt k.isLt lt
  have lateOrder (j k : Fin (t.length + 1)) (lt : j < k) : M.mem (late j).val (late k).val :=
    (List.pairwise_iff_getElem.mp tOrder) j.val k.val j.isLt k.isLt lt
  have headLate (j : Fin h.length) (k : Fin (t.length + 1)) : M.mem (head j).val (late k).val :=
    cross _ (List.get_mem h j) _ (List.get_mem (i :: t) k)
  obtain ⟨d, di, above⟩ := sharp_finite_upper_l (ZF.modelsKP Z) (fun _ hx => limit.1.mem hx) limit.2.1
    limit.2.2 (fun j => (head j).val) (fun j => headLow (head j) (List.get_mem h j))
  obtain ⟨a, first, ai, increasing⟩ :=
    em_tail_exists_l (fun _ hx => limit.1.mem hx) limit.2.2 t.length di
  let early (j : Fin (t.length + 1)) : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α :=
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
  let v := sharp_em_slots_m head late
  let v' := sharp_em_slots_m head early
  have slots (x : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (hx : x ∈ s.ord_support) : ∃ j, v j = x := by
    have within := (tracks x).mpr (List.mem_cons.mpr (Or.inr hx))
    rcases List.mem_append.mp within with headX | tailX
    · obtain ⟨j, hj⟩ := List.get_of_mem headX
      exact ⟨j.castAdd (t.length + 1), by simpa only [v, head, sharp_em_slots_m, Fin.addCases_left] using hj⟩
    · obtain ⟨j, hj⟩ := List.get_of_mem tailX
      exact ⟨j.natAdd h.length, by simpa only [v, late, sharp_em_slots_m, Fin.addCases_right] using hj⟩
  obtain ⟨f, reads⟩ := sharp_em_pure_reindex_l Z v empty s slots
  have lowBefore : qM.model.mem (qM.term ((fun {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) => t.subst (fun i => (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (v i))) v f)) (qM.term ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (late 0))) := by
    rw [reads, lateFirst]
    exact below
  have same := sharp_em_move_tail_l Z src tr weak BX (nx := nx) HX hw oa ord cap ind family bp cover en inc
    preserve qM head early late (sharp_em_join_order_l headOrder lateOrder headLate)
    (sharp_em_join_order_l headOrder increasing headEarly) earlyLate f lowBefore
  refine ⟨(fun {d : Nat} (v : Fin d → (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (t : Wt_term_m (Fin d) (St_label_m (kp_pair_l (ZF.modelsKP Z)) ω T)) => t.subst (fun i => (fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) (v i))) v' f, ?_, same.trans (congrArg qM.term reads)⟩
  intro x hx
  obtain ⟨j, rfl⟩ := sharp_em_expanded_support_l Z v' f hx
  refine Fin.addCases (motive := fun j => M.mem (v' j).val i.val) ?_ ?_ j
  · intro k
    simpa only [v', sharp_em_slots_m, Fin.addCases_left] using headLow (head k) (List.get_mem h k)
  · intro k
    simpa only [v', sharp_em_slots_m, Fin.addCases_right] using ai k

/-- 极限指标前有容纳全部头部及一份完整尾块的空间。连同截口生成元重编号后，
    原商中低于该生成元的值有严格较早的项支撑。 -/
theoremₛ sharp_em_limit_support_l
    (empty : ∀ x, ¬ M.mem x B)
    (remarkable : SharpRemarkable_d (kp_pair_l (ZF.modelsKP Z)) ω T (fun x : ((rt_model_l X nx)).Domain => M.mem x.val H))
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
    (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (limit : M.IsLimitOrdinal i.val) (s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))
    (below : qM.model.mem (qM.term s) (qM.term ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i))) :
    ∃ t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T), Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) i.val t ∧ qM.term t = qM.term s :=
  sharp_em_limit_support_of_tail_preservation_l Z src tr weak BX (nx := nx) HX hw oa ord cap ind family bp cover en inc
    empty (sharp_em_tail_of_remarkable_l Z weak (nx := nx) ord cap empty remarkable) qM i limit s below

/-- 对给定的原项商读取测度支撑缩短，可直接用于同一坍塌的递增枚举。 -/
theoremₛ sharp_em_limit_support_of_measure_l {V : M.Domain}
    (empty : ∀ x, ¬ M.mem x B) (measure : Nm_measure_d κ V) (hH : M.mem H V)
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
    (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) (limit : M.IsLimitOrdinal i.val) (s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))
    (below : qM.model.mem (qM.term s) (qM.term ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i))) :
    ∃ t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T), Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) i.val t ∧ qM.term t = qM.term s := by
  let nx : Nonempty {x // M.mem x X} := ⟨⟨B, weak.point⟩⟩
  have preserve : (Sharp_em_tail_preservation_d Z (ω := ω) (T := T) (nx := nx) H ⟨B, weak.point⟩) := sharp_em_tail_of_measure_l Z src tr weak BX (nx := nx) HX hw ord ind measure hH
  exact sharp_em_limit_support_of_tail_preservation_l Z src tr weak BX (nx := nx) HX hw oa ord cap
    ind family bp cover en inc empty preserve qM i limit s below

omit src tr BX HX hw oa ord cap ind family bp cover en inc in
theoremₛ sharp_em_prefix_cover_l
    {Enum B₀ A₀ W F o p U g : M.Domain}
    (empty : ∀ x, ¬ M.mem x B)
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
    {nu : Nonempty {x // M.mem x U}} (j : qM.model.Domain → (rt_model_l U nu).Domain)
    (onto : Function.Surjective j)
    (mem : ∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y))
    (transitive : M.TransitiveSet U)
    (base : ∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B)
    (alphabet : Ep_alphabet_d α B₀ A₀ o p)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω A₀ W) (terms : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) F T W)
    (values : Fn0_d F U g)
    (read : ∀ a l w s, M.mem a F → KPair_d M a l w → Bl_code_d Z o p l w s →
      Rd_entry_d a (j (qM.term s)).val g)
    (coordinate : ∀ (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) a, Rd_entry_d i.val a Enum →
      (j (qM.term ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i))).val = a)
    (shorten : ∀ (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α), M.IsLimitOrdinal i.val → ∀ s : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T),
      qM.model.mem (qM.term s) (qM.term ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i)) →
      ∃ t : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T), Bp_supported_d (kp_pair_l (ZF.modelsKP Z)) i.val t ∧ qM.term t = qM.term s) :
    Sharp_em_prefix_cover_d Z ω α Enum := by
  refine ⟨c, X, B, C, S, T, D, K, Δ, B₀, A₀, W, F, o, p, U, g, weak, empty, base,
    alphabet, words, terms, values, qM, nu, j, read, coordinate, ?_⟩
  intro i limit x hx
  let target := j (qM.term ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i))
  obtain ⟨y, hy⟩ := onto (⟨x, transitive target.val target.property x hx⟩ : (rt_model_l U nu).Domain)
  have value : (j y).val = x := congrArg Subtype.val hy
  obtain ⟨s, rfl⟩ := qM.onto y
  have below : qM.model.mem (qM.term s) (qM.term ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i)) := by
    apply (mem _ _).mpr
    change M.mem (j (qM.term s)).val target.val
    rw [value]
    exact hx
  obtain ⟨t, support, same⟩ := shorten i limit s below
  exact ⟨t, support, (congrArg (fun z => (j z).val) same).trans value⟩

/-- 实际 EM 坍塌沿同一个取值图读出较早支撑。该证书直接供同层锐锋唯一性使用。 -/
theoremₛ sharp_em_prefix_cover_of_remarkable_l
    {Enum B₀ A₀ W F o p U g : M.Domain}
    (empty : ∀ x, ¬ M.mem x B)
    (remarkable : SharpRemarkable_d (kp_pair_l (ZF.modelsKP Z)) ω T (fun x : ((rt_model_l X nx)).Domain => M.mem x.val H))
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
    {nu : Nonempty {x // M.mem x U}} (j : qM.model.Domain → (rt_model_l U nu).Domain)
    (onto : Function.Surjective j)
    (mem : ∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y))
    (transitive : M.TransitiveSet U)
    (base : ∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B)
    (alphabet : Ep_alphabet_d α B₀ A₀ o p)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω A₀ W) (terms : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) F T W)
    (values : Fn0_d F U g)
    (read : ∀ a l w s, M.mem a F → KPair_d M a l w → Bl_code_d Z o p l w s →
      Rd_entry_d a (j (qM.term s)).val g)
    (coordinate : ∀ (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) a, Rd_entry_d i.val a Enum →
      (j (qM.term ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i))).val = a) :
    Sharp_em_prefix_cover_d Z ω α Enum :=
  sharp_em_prefix_cover_l Z weak empty qM (nu := nu) j onto mem transitive base alphabet words terms
    values read coordinate (sharp_em_limit_support_l Z src tr weak BX (nx := nx) HX hw oa ord cap
      ind family bp cover en inc empty remarkable qM)

/-- 同一正规测度一的不可分辨集直接给出实际 EM 坍塌的极限支撑证书。 -/
theoremₛ sharp_em_prefix_cover_of_measure_l
    {Enum B₀ A₀ W F o p V U g : M.Domain}
    (empty : ∀ x, ¬ M.mem x B)
    (measure : Nm_measure_d κ V) (hH : M.mem H V)
    (qM : Bl_model_m (Bp_atom_d (kp_pair_l (ZF.modelsKP Z)) ω B α T Δ))
    {nu : Nonempty {x // M.mem x U}} (j : qM.model.Domain → (rt_model_l U nu).Domain)
    (onto : Function.Surjective j)
    (mem : ∀ x y, qM.model.mem x y ↔ (rt_model_l U nu).mem (j x) (j y))
    (transitive : M.TransitiveSet U)
    (base : ∀ x, M.mem x B₀ ↔ M.mem x B ∨ x = B)
    (alphabet : Ep_alphabet_d α B₀ A₀ o p)
    (words : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω A₀ W) (terms : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) F T W)
    (values : Fn0_d F U g)
    (read : ∀ a l w s, M.mem a F → KPair_d M a l w → Bl_code_d Z o p l w s →
      Rd_entry_d a (j (qM.term s)).val g)
    (coordinate : ∀ (i : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α) a, Rd_entry_d i.val a Enum →
      (j (qM.term ((fun a : (fun a : M.Domain => {x : M.Domain // M.mem x a}) α => (Wt_term_m.gen (.inr a) : (Bp_term_m (kp_pair_l (ZF.modelsKP Z)) ω B α T))) i))).val = a) :
    Sharp_em_prefix_cover_d Z ω α Enum := by
  let nx : Nonempty {x // M.mem x X} := ⟨⟨B, weak.point⟩⟩
  have preserve : (Sharp_em_tail_preservation_d Z (ω := ω) (T := T) (nx := nx) H ⟨B, weak.point⟩) := sharp_em_tail_of_measure_l Z src tr weak BX (nx := nx) HX hw ord ind measure hH
  exact sharp_em_prefix_cover_l Z weak empty qM (nu := nu) j onto mem transitive base alphabet words terms
    values read coordinate (sharp_em_limit_support_of_tail_preservation_l Z src tr weak BX (nx := nx) HX hw oa ord cap
      ind family bp cover en inc empty preserve qM)

end Source
end YesMetaZFC.SetTheory.InnerModel
