import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveRestrictedQuery
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullWitnessSelection
import YesMetaZFC.SetTheory.Card.SmallEnumeration
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # 受限主动查询的见证与逆坍塌

含顶谓词的量词使用内部有限枚举作为显式证书。见证查询用原选择图中的
公式和实参，返回原记录语言的五个字段。记录及各字段沿同一张逆坍塌图回读。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (ext : Extensional M) in
set_predicate Momega_finite_bound_d / momega_finite_bound_m (ω G n f) in M using ext :=
  ⟪n ∈ ω ∧ fn0_sat_l(n, G, f) ∧ ∀ x ∈ G, ∃ i ∈ n, rd_entry0_sat_l(i, x, f)⟫

noncomputable def MomegaBounded.finiteGuard {d} (ω G n f : Fin d) : MomegaBounded d :=
  .pure (momega_finite_bound_m (.bound ω) (.bound G) (.bound n) (.bound f))
    (.conj (.mem ..) (.conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))))
    (momega_finite_bound_m_freeClosed _ _ _ _ rfl rfl rfl rfl)

theoremₛ MomegaBounded.finiteGuard_sat_l (ext : Extensional M) {d} (ρ : Env M d) (ω G n f : Fin d)
    (seq : M.Domain → Prop) (top : M.Domain → M.Domain → Prop) :
    (MomegaBounded.finiteGuard ω G n f).sat seq top ρ ↔
      Momega_finite_bound_d (ρ.bound ω) (ρ.bound G) (ρ.bound n) (ρ.bound f) :=
  momega_finite_bound_sat_l ext ρ (.bound ω) (.bound G) (.bound n) (.bound f)

/-- 任意被动有界量词可围绕序列原子。 -/
inductive MomegaPassiveBounded : {d : Nat} → MomegaBounded d → Prop where
  | pure {d} (p : Formula 1 d) (h : p.IsDelta0) (c : p.FreeClosed) : MomegaPassiveBounded (.pure p h c)
  | sequence {d} (x : Fin d) : MomegaPassiveBounded (.sequence x)
  | neg {d} {p : MomegaBounded d} : MomegaPassiveBounded p → MomegaPassiveBounded (.neg p)
  | conj {d} {p q : MomegaBounded d} :
      MomegaPassiveBounded p → MomegaPassiveBounded q → MomegaPassiveBounded (.conj p q)
  | disj {d} {p q : MomegaBounded d} :
      MomegaPassiveBounded p → MomegaPassiveBounded q → MomegaPassiveBounded (.disj p q)
  | all {d} (s : Fin d) {p : MomegaBounded (d + 1)} : MomegaPassiveBounded p → MomegaPassiveBounded (.all s p)
  | some {d} (s : Fin d) {p : MomegaBounded (d + 1)} : MomegaPassiveBounded p → MomegaPassiveBounded (.some s p)

/-- 主动矩阵接受有限枚举证书版的有界量词。空界和非标准的内部有限界
用同一条函数图核验。 -/
inductive MomegaRestrictedBounded : {d : Nat} → MomegaBounded d → Prop where
  | passive {d} {p : MomegaBounded d} : MomegaPassiveBounded p → MomegaRestrictedBounded p
  | measure {d} (a T : Fin d) : MomegaRestrictedBounded (.measure a T)
  | neg {d} {p : MomegaBounded d} : MomegaRestrictedBounded p → MomegaRestrictedBounded (.neg p)
  | conj {d} {p q : MomegaBounded d} :
      MomegaRestrictedBounded p → MomegaRestrictedBounded q → MomegaRestrictedBounded (.conj p q)
  | disj {d} {p q : MomegaBounded d} :
      MomegaRestrictedBounded p → MomegaRestrictedBounded q → MomegaRestrictedBounded (.disj p q)
  | allFinite {d} (ω G n f : Fin d) {p : MomegaBounded (d + 1)} :
      MomegaRestrictedBounded p → MomegaRestrictedBounded (.conj (MomegaBounded.finiteGuard ω G n f) (.all G p))
  | someFinite {d} (ω G n f : Fin d) {p : MomegaBounded (d + 1)} :
      MomegaRestrictedBounded p → MomegaRestrictedBounded (.conj (MomegaBounded.finiteGuard ω G n f) (.some G p))

/-- 一个无界存在槽，随后是经核验的受限矩阵。 -/
structure MomegaRestrictedSigmaOne (d : Nat) where
  matrix : MomegaBounded (d + 1)
  restricted : MomegaRestrictedBounded matrix

theoremₛ momega_finite_bound_cert_l (Z : M.Models ZF) {ω X G : M.Domain}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (gX : M.mem G X)
    (nat : M.MemberSubset ω X) :
    Finite_d (kp_pair_l (ZF.modelsKP Z)) ω G ↔
      ∃ n f, M.mem n X ∧ M.mem f X ∧ Momega_finite_bound_d ω G n f := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  constructor
  · rintro ⟨l, lw, bound⟩
    obtain_dep ⟨n, f, nw, _, bij⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) lw bound
    have fX := rd_finite_seq_mem_l Z hw cl gX nw (bij.1.1.mono_target_l I (tr G gX))
    exact ⟨n, f, nat n nw, fX, nw, fn0_of_function_l k bij.1.1, bij.2⟩
  · rintro ⟨n, f, _, _, nw, fn, onto⟩
    exact ZF.finite_image_l I Z hw ⟨n, nw, ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
      (fn0_function_l k fn) onto

variable (Z : M.Models ZF)

private theoremₛ momega_restricted_native_query_l {ω α X E F A c R zero one H : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sub : M.MemberSubset H X)
    (zeroH : M.mem zero H) (oneH : M.mem one H) {d}
    (p : MomegaBounded (d + 1)) (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (inside : ∀ l, M.mem (ρ.bound l).val H) :
    ∃ a n N r i b s, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n N r ∧ M.mem i ω ∧ M.mem b ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b H ∧ ∀ x : {v // M.mem v X},
        Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s x.val ↔
          p.sat (fun a => M.mem a E) (fun a T => ∃ U, Rd_entry_d a U F ∧ M.mem T U)
            (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) (ρ.push x)) := by
  have tx := ja_value_trans_l (ZF.models_kpi_l Z) source
  let z : {v // M.mem v X} := ⟨zero, sub zero zeroH⟩
  let o : {v // M.mem v X} := ⟨one, sub one oneH⟩
  let η := (ρ.push z).push o
  have within : ∀ l, M.mem (η.bound l).val H := Fin.cases oneH (Fin.cases zeroH inside)
  obtain_dep ⟨a, n, N, r, i, b, s, ha, iw, bw, fs, read⟩ :=
    pr_s1_query_l Z hw hs tx sub zeroH (pr_momega_restricted_query_sigma1_l p)
      (pr_momega_restricted_query_closed_l p) η within
  exact ⟨a, n, N, r, i, b, s, ha, iw, bw, fs, fun x =>
    (read x).trans (pr_momega_active_query_sat_l Z oa source active ne hs ρ z o x rfl rfl p)⟩

/-- 原选择图对双谓词公式选取原良序上第一个满足矩阵的值。 -/
theoremₛ momega_restricted_hull_row_l {ω α X E F zero one A c R W C T S G H : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (codes : ∀ a, M.mem a C ↔ ∃ n N r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n N r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (params : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (table : ∀ p y, Rd_entry_d p y G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p y)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) (zeroH : M.mem zero H) (oneH : M.mem one H) {d}
    (p : MomegaRestrictedSigmaOne d) (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (inside : ∀ l, M.mem (ρ.bound l).val H) :
    let witness (x : {v // M.mem v X}) :=
      p.matrix.sat (fun a => M.mem a E) (fun a T => ∃ U, Rd_entry_d a U F ∧ M.mem T U)
        (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) (ρ.push x))
    ∃ key, ∀ x : {v // M.mem v X},
      (Rd_entry_d key x.val G ↔ witness x ∧
        ∀ y : {v // M.mem v X}, Rd_entry_d y.val x.val W → ¬ witness y) ∧
      (Rd_entry_d key x.val G → M.mem x.val H) := by
  intro witness
  obtain_dep ⟨a, n, N, r, i, b, s, ha, iw, bw, fs, read⟩ :=
    momega_restricted_native_query_l Z hw oa source active ne hs hull.2.1 zeroH oneH p.matrix ρ inside
  obtain_dep ⟨t, label⟩ := (kp_pair_l (ZF.modelsKP Z)).total a i
  obtain_dep ⟨key, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total t s
  have tT := (labels t).mpr ⟨a, (codes a).mpr ⟨n, N, r, ha⟩, i, iw, label⟩
  have sS := (params s).mpr ⟨b, bw, fs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull.2.1⟩
  refine ⟨key, fun x => ⟨(momega_active_row_iff_l Z table x.property tT sS tag label).trans ?_, ?_⟩⟩
  · refine and_congr (read x) ⟨fun h y yx yes => ?_, fun h y yX yx yes => ?_⟩
    · exact h y.val y.property yx ((read y).mpr yes)
    · exact h ⟨y, yX⟩ yx ((read ⟨y, yX⟩).mp yes)
  · intro entry
    exact hull.2.2.1 x.val ⟨b, s, t, key, bw, fs, tT, tag, entry⟩

/-- 有界记录核验式沿逆坍塌反射，五个源字段的图像逐项等于原记录字段。 -/
theoremₛ momega_witness_record_inverse_l {B D X A j c R e S u₀ a₀ i₀ s₀ w₀ u a i s w}
    (tb : M.TransitiveSet B) (tx : M.TransitiveSet X)
    (hb : Spred_d (kp_pair_l (ZF.modelsKP Z)) e B D S) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (emb : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) e S c R j hb.1 hs.1)
    (uu : Rd_entry_d u₀ u j) (aa : Rd_entry_d a₀ a j) (ii : Rd_entry_d i₀ i j)
    (ss : Rd_entry_d s₀ s j) (ww : Rd_entry_d w₀ w j) {v : Fin 5 → M.Domain}
    (original : Momega_witness_record_d (ZF.modelsKP Z) A u a i s w v) :
    ∃ v₀ : Fin 5 → M.Domain, Momega_witness_record_d (ZF.modelsKP Z) D u₀ a₀ i₀ s₀ w₀ v₀ ∧
      ∀ l, Rd_entry_d (v₀ l) (v l) j := by
  let f := emb.inject.1
  let b (x y) (e : Rd_entry_d x y j) : {v // M.mem v B} := ⟨x, f.input_mem_of_pairMember e⟩
  let t (x y) (e : Rd_entry_d x y j) : {v // M.mem v X} := ⟨y, f.output_mem_of_pairMember e⟩
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) hb.1.2.1) 4 :=
    ⟨fun l => [b u₀ u uu, b a₀ a aa, b i₀ i ii, b s₀ s ss].get l, fun _ => b u₀ u uu⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 4 :=
    ⟨fun l => [t u₀ u uu, t a₀ a aa, t i₀ i ii, t s₀ s ss].get l, fun _ => t u₀ u uu⟩
  have args : ∀ l, Rd_entry_d ((ρ.push (b w₀ w ww)).bound l).val ((η.push (t w₀ w ww)).bound l).val j :=
    Fin.cases ww (Fin.cases uu (Fin.cases aa (Fin.cases ii (Fin.cases ss (fun l => Fin.elim0 l)))))
  have replay := emb.source _ pr_momega_witness_record_closed_l (.bounded pr_momega_witness_record_delta_l)
    (ρ.push (b w₀ w ww)) (η.push (t w₀ w ww)) args
  have hit := (pr_momega_witness_record_sat_l (ZF.modelsKP Z) hs tx η (t w₀ w ww)).mpr ⟨v, original⟩
  obtain ⟨v₀, record₀⟩ := (pr_momega_witness_record_sat_l (ZF.modelsKP Z) hb tb ρ (b w₀ w ww)).mp (replay.mpr hit)
  have cert : Momega_witness_record_d (ZF.modelsKP Z) D u₀ a₀ i₀ s₀ w₀ v₀ := record₀
  obtain_dep ⟨P, q, tag, _, tuple, _, _⟩ := original
  obtain_dep ⟨P₀, q₀, tag₀, members, tuple₀, _, _⟩ := record₀
  have pq := tag₀.mem_l M tb (f.input_mem_of_pairMember ww)
  obtain_dep ⟨P', _, pp⟩ := f.2.2 P₀ pq.1
  obtain_dep ⟨q', _, qq⟩ := f.2.2 q₀ pq.2
  have tag' := (emb.s0_l.kpair_l (ZF.modelsKP Z) hb hs tb tx pp qq ww).mp tag₀
  have eqQ := (kpair_injective_l M tag' tag).2
  have images (l : Fin 5) := f.2.2 (v₀ l) (tb P₀ pq.1 (v₀ l) (members l))
  let v' : Fin 5 → M.Domain := fun l => Classical.choose (images l)
  have edges (l : Fin 5) : Rd_entry_d (v₀ l) (v' l) j := (Classical.choose_spec (images l)).2
  let V (fields : Fin 5 → M.Domain) (code : M.Domain) : Env M 6 :=
    ⟨Fin.lastCases code fields, fun _ => code⟩
  let slots (l : Fin 5) : Term 6 := .bound l.castSucc
  let form := rt_tuple0_m slots (.bound (Fin.last 5))
  have read (fields : Fin 5 → M.Domain) (code : M.Domain) :
      Formula.satisfies (V fields code) form ↔ Rt_tuple_d fields code := by
    simpa only [form, V, slots, Definitional.Term.eval, Fin.lastCases_castSucc, Fin.lastCases_last] using
      rt_tuple0_sat_l (ZF.modelsKP Z).1 (V fields code) slots (.bound (Fin.last 5))
  have rep (l : Fin 6) : Rd_entry_d ((V v₀ q₀).bound l) ((V v' q').bound l) j := by
    refine Fin.lastCases ?_ (fun h => ?_) l
    · have entry : Rd_entry_d q₀ q' j := qq
      simpa only [V, Fin.lastCases_last] using entry
    · simpa only [V, Fin.lastCases_castSucc] using edges h
  have transfer := emb.s0_l.base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hb hs tb tx (p := form) (rt_tuple0_delta_l ..)
    (rt_tuple0_closed_l _ _ (fun _ => rfl) rfl) (V v₀ q₀) (V v' q') rep
  have tuple' : Rt_tuple_d v' q := eqQ ▸ ((read v' q').mp (transfer.mp ((read v₀ q₀).mpr tuple₀)))
  have eq := rt_tuple_inj_l tuple' tuple
  exact ⟨v₀, cert, eq ▸ edges⟩

/-- 单一受限存在查询读入原选择图，再用同一图上的有界记录查询返回实际见证。
记录首字段满足原双谓词矩阵，五个字段均由原逆坍塌读取。 -/
theoremₛ momega_restricted_hull_witness_l
    {ω α β X E F zero one A c R W C T S dom G H B D j : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (codes : ∀ a, M.mem a C ↔ ∃ n N r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n N r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (params : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) G dom X)
    (table : ∀ p y, Rd_entry_d p y G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p y)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T G ω H) (rud : Rd_closed_d H) (tb : M.TransitiveSet B)
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B H)
    (zeroH : M.mem zero H) (oneH : M.mem one H) {d}
    (p : MomegaRestrictedSigmaOne d) (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (inside : ∀ l, M.mem (ρ.bound l).val H) :
    let witness (x : {v // M.mem v X}) :=
      p.matrix.sat (fun x => M.mem x E) (fun a T => ∃ U, Rd_entry_d a U F ∧ M.mem T U)
        (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) (ρ.push x))
    ∃ a n N r i b s, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n N r ∧ M.mem i ω ∧ M.mem b ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b H ∧
      (∀ x : {v // M.mem v X}, Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s x.val ↔ witness x) ∧
      ((∃ x, witness x) ↔ ∃ (key : M.Domain) (w : {v // M.mem v X}) (v : Fin 5 → M.Domain)
        (w₀ u₀ a₀ i₀ s₀ : M.Domain) (v₀ : Fin 5 → M.Domain)
        (ξ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 4),
        M.mem w.val H ∧ Rd_entry_d key w.val G ∧ Momega_witness_record_d (ZF.modelsKP Z) A zero a i s w.val v ∧
        Rd_entry_d w₀ w.val j ∧ Rd_entry_d u₀ zero j ∧ Rd_entry_d a₀ a j ∧ Rd_entry_d i₀ i j ∧
        Rd_entry_d s₀ s j ∧ Momega_witness_record_d (ZF.modelsKP Z) D u₀ a₀ i₀ s₀ w₀ v₀ ∧
        (∀ l, Rd_entry_d (v₀ l) (v l) j) ∧
        (∀ l, (ξ.bound l).val = [zero, a, i, s].get l) ∧
        ∀ y : {v // M.mem v X}, Formula.satisfies ((ξ.push ⟨zero, hull.2.1 zero zeroH⟩).push y)
          (pr_momega_bounded_row_m pr_momega_witness_record_m) ↔ Rd_entry_d key y.val G) := by
  intro witness
  let tx := ja_value_trans_l (ZF.models_kpi_l Z) source
  let z : {v // M.mem v X} := ⟨zero, hull.2.1 zero zeroH⟩
  obtain_dep ⟨a, n, N, r, i, b, s, ha, iw, bw, fs, value⟩ :=
    momega_restricted_native_query_l Z hw oa source active ne hs hull.2.1 zeroH oneH p.matrix ρ inside
  refine ⟨a, n, N, r, i, b, s, ha, iw, bw, fs, value, ?_⟩
  constructor
  · rintro ⟨x, yes⟩
    obtain_dep ⟨key, w, v, wH, row, record, _, _, exactRow, _⟩ :=
      momega_hull_select_witness_record_l Z hw oa source ob whole active ne hs amen codes labels params
        graph table hull rud tb emb bij zeroH ha iw bw fs x.property ((value x).mpr yes)
    let aH := rd_sformula_mem_l Z hw rud hull.1 ha.1
    let sH := rd_finite_seq_mem_l Z hw rud zeroH bw fs
    let ξ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 4 :=
      ⟨fun l => [z, ⟨a, hull.2.1 a aH⟩, ⟨i, hull.2.1 i (hull.1 i iw)⟩, ⟨s, hull.2.1 s sH⟩].get l, fun _ => z⟩
    obtain_dep ⟨w₀, _, ww⟩ := bij.2 w.val wH
    obtain_dep ⟨u₀, _, uu⟩ := bij.2 zero zeroH
    obtain_dep ⟨a₀, _, aa⟩ := bij.2 a aH
    obtain_dep ⟨i₀, _, ii⟩ := bij.2 i (hull.1 i iw)
    obtain_dep ⟨s₀, _, ss⟩ := bij.2 s sH
    obtain_dep ⟨e, S₀, c', R', hb, hs', hj⟩ := emb
    obtain ⟨sameCode, sameRel⟩ := spred_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hs' hs
    subst c'
    subst R'
    obtain ⟨v₀, record₀, same⟩ := momega_witness_record_inverse_l Z tb tx hb hs hj uu aa ii ss ww record
    have ξSlots : ∀ l, (ξ.bound l).val = [zero, a, i, s].get l :=
      Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun l => Fin.elim0 l))))
    exact ⟨key, w, v, w₀, u₀, a₀, i₀, s₀, v₀, ξ, wH, row, record, ww, uu, aa, ii, ss,
      record₀, same, ξSlots, exactRow⟩
  · rintro ⟨key, w, v, w₀, u₀, a₀, i₀, s₀, v₀, ξ, _, _, record, _⟩
    obtain ⟨vX, native⟩ := momega_witness_record_value_l Z hw source hs ha iw w.property record
    exact ⟨⟨v 0, vX⟩, (value ⟨v 0, vX⟩).mp native⟩

end YesMetaZFC.SetTheory.InnerModel
