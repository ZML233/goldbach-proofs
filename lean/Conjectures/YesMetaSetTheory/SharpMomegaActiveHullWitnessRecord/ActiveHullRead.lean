import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullOrder
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullWitnessRecord.ActiveHullEarlier
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 固定有界查询的实际选择行

在同一被动规范良序初段内检验固定有界查询，所得返回值正是原主动选择图的取值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private def momega_row_args_l {d} (n : Nat) (x : Fin ((d + 2) + n)) : Fin (d + 1) → Term ((d + 2) + n) :=
  Fin.cases (.bound x) (fun j => .bound ⟨n + j.succ.succ.val, by omega⟩)

private theoremₛ momega_row_args_sat_l {N : Structure.{u}} {d n} {φ : Formula 1 (d + 1)}
    (cp : φ.FreeClosed) (ρ : Env N d) (σ : Env N ((d + 2) + n)) {x : Fin ((d + 2) + n)} {y : N.Domain}
    (xy : σ.bound x = y) (old : ∀ j : Fin d, σ.bound ⟨n + j.succ.succ.val, by omega⟩ = ρ.bound j) :
    Formula.satisfies σ (φ.bind (momega_row_args_l n x)) ↔ Formula.satisfies (ρ.push y) φ := by
  refine (Formula.satisfies_bind σ (momega_row_args_l n x) φ).trans (Formula.closed_env_l φ cp ?_)
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact xy
  · exact old i

private noncomputable def pr_momega_row_earlier_m {d} (φ : Formula 1 (d + 1)) : Formula 1 ((d + 2) + 8) :=
  pr_all_m (.bound 7) (.imp (pr_base_m (rd_entry0_m .newest (.bound 9) (.bound 7)))
    (.neg (φ.bind (momega_row_args_l 9 0))))

private noncomputable def pr_momega_row_mat_m {d} (φ : Formula 1 (d + 1)) : Formula 1 ((d + 2) + 8) :=
  .conj (pr_momega_order_mat_m (.bound 9) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest (.bound 7) (.bound 6))
    (.conj (pr_mem_m (.bound 8) (.bound 7)) (.conj (φ.bind (momega_row_args_l 8 8)) (pr_momega_row_earlier_m φ)))

/-- 固定有界查询的最小返回值式。两个新槽依次为序列的标签和返回值。 -/
noncomputable def pr_momega_bounded_row_m {d} (φ : Formula 1 (d + 1)) : Formula 1 (d + 2) :=
  rt_exists_m 8 (pr_momega_row_mat_m φ)

theoremₛ pr_momega_bounded_row_sigma1_l {d} {φ : Formula 1 (d + 1)} (hφ : Pr_delta_d φ) :
    Pr_sigma1_d (pr_momega_bounded_row_m φ) := by
  have earlier : Pr_delta_d (pr_momega_row_earlier_m φ) :=
    .all _ (.imp (.pure (rd_entry0_delta_l ..)) (.neg (hφ.bind_l (momega_row_args_l 9 0))))
  have body : Pr_delta_d (pr_momega_row_mat_m φ) :=
    .conj (pr_momega_order_mat_delta_l ..) (.conj (.member ..) (.conj (hφ.bind_l (momega_row_args_l 8 8)) earlier))
  exact .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .bounded body

theoremₛ pr_momega_bounded_row_closed_l {d} {φ : Formula 1 (d + 1)} (cp : φ.FreeClosed) :
    (pr_momega_bounded_row_m φ).FreeClosed := by
  change (rt_exists_m 8 (pr_momega_row_mat_m φ)).FreeClosed
  apply (rt_exists_closed_l _).mpr
  have closed (n) (x : Fin ((d + 2) + n)) : (φ.bind (momega_row_args_l n x)).FreeClosed := by
    apply (Definitional.Formula.freeClosed_bind_iff_of_closed _ ?_ φ).mpr cp
    intro j
    exact Fin.cases rfl (fun _ => rfl) j
  have earlier : (pr_momega_row_earlier_m φ).FreeClosed :=
    pr_all_closed_l _ _ rfl ⟨pr_base_closed_l _ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl), closed 9 0⟩
  exact ⟨pr_momega_order_mat_closed_l _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    pr_mem_closed_l _ _ rfl rfl, closed 8 8, earlier⟩

private theoremₛ pr_momega_row_earlier_sat_l {c X A R} (k : M.Models KP)
    (hs : Spred_d (kp_pair_l k) c X A R) (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) {φ : Formula 1 (d + 1)}
    (cp : φ.FreeClosed) (zero x : {y // M.mem y X}) (v : Fin 8 → {y // M.mem y X}) :
    Formula.satisfies (rt_push_d ((ρ.push zero).push x) 8 v) (pr_momega_row_earlier_m φ) ↔
      ∀ y : {y // M.mem y X}, M.mem y.val (v 7).val → Rd_entry_d y.val x.val (v 6).val →
        ¬ Formula.satisfies (ρ.push y) φ := by
  let J := kp_pair_l k
  let η := (ρ.push zero).push x
  let σ := rt_push_d η 8 v
  let row : Formula 1 (((d + 2) + 8) + 1) := rd_entry0_m .newest (.bound 9) (.bound 7)
  have seg : σ.bound 7 = v 7 := rt_push_new_l η v 7
  have order : σ.bound 6 = v 6 := rt_push_new_l η v 6
  have input : σ.bound 8 = x := rt_push_old_l η v 0
  have query (y : {z // M.mem z X}) :
      Formula.satisfies (σ.push y) (φ.bind (momega_row_args_l 9 0)) ↔ Formula.satisfies (ρ.push y) φ := by
    apply momega_row_args_sat_l (n := 9) (x := 0) cp ρ (σ.push y) rfl
    intro j
    have eq : (⟨9 + j.succ.succ.val, by omega⟩ : Fin (((d + 2) + 8) + 1)) =
        (⟨8 + j.succ.succ.val, by omega⟩ : Fin ((d + 2) + 8)).succ := by
      apply Fin.ext
      change 9 + j.succ.succ.val = (8 + j.succ.succ.val) + 1
      omega
    rw [eq]
    exact rt_push_old_l η v j.succ.succ
  have entry (y : {z // M.mem z X}) : Formula.satisfies (σ.push y) (pr_base_m row) ↔
      Rd_entry_d y.val x.val (v 6).val := by
    let δ := pr_env_l J (hs := hs) (σ.push y)
    refine (pr_base_sat_l J k hs tr (σ.push y) row (rd_entry0_delta_l ..)).trans
      ((rd_entry0_sat_l k.1 δ .newest (.bound 9) (.bound 7)).trans ?_)
    change Rd_entry_d y.val (σ.bound 8).val (σ.bound 6).val ↔ _
    rw [input, order]
  refine (pr_all_sat_l J k hs σ (.bound 7) _).trans (forall_congr' fun y => ?_)
  change (M.mem y.val (σ.bound 7).val → _) ↔ _
  rw [seg]
  apply imp_congr Iff.rfl
  exact (Formula.satisfies_imp_iff (σ.push y) _ _).trans (imp_congr (entry y)
    ((Formula.satisfies_neg_iff (σ.push y) _).trans (not_congr (query y))))

private theoremₛ pr_momega_row_mat_sat_l {c X A R} (k : M.Models KP)
    (hs : Spred_d (kp_pair_l k) c X A R) (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) {φ : Formula 1 (d + 1)}
    (cp : φ.FreeClosed) (zero x : {y // M.mem y X}) (v : Fin 8 → {y // M.mem y X}) :
    Formula.satisfies (rt_push_d ((ρ.push zero).push x) 8 v) (pr_momega_row_mat_m φ) ↔
      Ra_momega_order_d A zero.val (v 5).val (v 4).val (v 3).val (v 2).val (v 1).val (v 0).val (v 7).val (v 6).val ∧
      M.mem x.val (v 7).val ∧ Formula.satisfies (ρ.push x) φ ∧
      ∀ y : {y // M.mem y X}, M.mem y.val (v 7).val → Rd_entry_d y.val x.val (v 6).val →
        ¬ Formula.satisfies (ρ.push y) φ := by
  let η := (ρ.push zero).push x
  let σ := rt_push_d η 8 v
  let seg : Formula 1 ((d + 2) + 8) := pr_momega_order_mat_m (.bound 9) (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest (.bound 7) (.bound 6)
  let member : Formula 1 ((d + 2) + 8) := pr_mem_m (.bound 8) (.bound 7)
  let query := φ.bind (momega_row_args_l 8 8)
  let earlier := pr_momega_row_earlier_m φ
  let fields (i : Fin 8) : M.Domain := (σ.bound ⟨i.val, by omega⟩).val
  let values (i : Fin 8) : M.Domain := (v i).val
  have fieldValue : fields = values :=
    funext fun i => congrArg Subtype.val (rt_push_new_l η v i)
  have input : σ.bound 8 = x := rt_push_old_l η v 0
  have zeroSlot : σ.bound 9 = zero := rt_push_old_l η v 1
  have hSeg : Formula.satisfies σ seg ↔
      Ra_momega_order_d A zero.val (v 5).val (v 4).val (v 3).val (v 2).val (v 1).val (v 0).val (v 7).val (v 6).val := by
    refine (pr_momega_order_mat_sat_l k hs tr σ (.bound 9) (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest (.bound 7) (.bound 6)).trans ?_
    let read (z : M.Domain) (f : Fin 8 → M.Domain) : Prop :=
      Ra_momega_order_d A z (f 5) (f 4) (f 3) (f 2) (f 1) (f 0) (f 7) (f 6)
    have zeroValue : (σ.bound 9).val = zero.val := congrArg Subtype.val zeroSlot
    change read (σ.bound 9).val fields ↔ read zero.val values
    exact Iff.of_eq ((congrArg (fun z => read z fields) zeroValue).trans (congrArg (read zero.val) fieldValue))
  have hMember : Formula.satisfies σ member ↔ M.mem x.val (v 7).val := by
    refine (pr_mem_sat_l (kp_pair_l k) k hs σ (.bound 8) (.bound 7)).trans ?_
    have inputValue : (σ.bound 8).val = x.val := congrArg Subtype.val input
    change M.mem (σ.bound 8).val (fields 7) ↔ M.mem x.val (values 7)
    exact Iff.of_eq ((congrArg (fun y => M.mem y (fields 7)) inputValue).trans
      (congrArg (M.mem x.val) (congrFun fieldValue 7)))
  have hQuery : Formula.satisfies σ query ↔ Formula.satisfies (ρ.push x) φ :=
    momega_row_args_sat_l (n := 8) (x := 8) cp ρ σ input (fun j => rt_push_old_l η v j.succ.succ)
  have hEarlier := pr_momega_row_earlier_sat_l k hs tr ρ cp zero x v
  refine (Formula.satisfies_conj_iff σ seg (.conj member (.conj query earlier))).trans (and_congr hSeg ?_)
  refine (Formula.satisfies_conj_iff σ member (.conj query earlier)).trans (and_congr hMember ?_)
  exact (Formula.satisfies_conj_iff σ query earlier).trans (and_congr hQuery hEarlier)

include Z in
private theoremₛ pr_momega_bounded_row_read_l {α β X E F zero one A c R W}
    (oa : M.IsOrdinal α) (hX : Ja_value_d E α X) (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    {d} {φ : Formula 1 (d + 1)} (cp : φ.FreeClosed)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d) (zeroX : M.mem zero X) (x : {y // M.mem y X}) :
    Formula.satisfies ((ρ.push ⟨zero, zeroX⟩).push x) (pr_momega_bounded_row_m φ) ↔
      Formula.satisfies (ρ.push x) φ ∧ ∀ y : {y // M.mem y X}, Rd_entry_d y.val x.val W →
        ¬ Formula.satisfies (ρ.push y) φ := by
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hX
  have mat v := pr_momega_row_mat_sat_l (ZF.modelsKP Z) hs tr ρ cp ⟨zero, zeroX⟩ x v
  refine (rt_exists_sat_l ((ρ.push ⟨zero, zeroX⟩).push x) (pr_momega_row_mat_m φ)).trans ?_
  constructor
  · rintro ⟨v, row⟩
    obtain ⟨hist, xU, yes, earlier⟩ := (mat v).mp row
    have read := ra_momega_order_mat_read_l Z (S := (v 6).val) oa hX active ne zeroX (v 7).property
    obtain_dep ⟨b, ob', seg⟩ := read.mp ⟨v 5, v 4, v 3, v 2, v 1, v 0, hist⟩
    have sub := ra_order_inside_l K ob' ob seg whole (v 7).property
    exact ⟨yes, fun y yx => let h := (sub.2 y.val x.val xU).mp yx; earlier y h.1 h.2⟩
  · rintro ⟨yes, earlier⟩
    obtain_dep ⟨b, U, uX, S, ob', seg, xU⟩ := ja_order_cover_l Z oa hX x.property
    have sub := ra_order_inside_l K ob' ob seg whole uX
    have sX : M.mem S X := by
      obtain_dep ⟨p, hp, tag⟩ := seg
      obtain_dep ⟨V, vX, tv, pV, _⟩ := ra_order_history_in_l K (ja_value_closed_l K oa hX) tr uX ob' hp tag
      exact tr V vX S (tag.mem_l M tv pV).2
    obtain_dep ⟨b', p, T, D, L, Q, hist⟩ :=
      (ra_momega_order_mat_read_l Z (S := S) oa hX active ne zeroX uX).mpr ⟨b, ob', seg⟩
    let v : Fin 8 → {y // M.mem y X} := fun j => [Q, L, D, T, p, b', ⟨S, sX⟩, ⟨U, uX⟩].get j
    have least (y : {x // M.mem x X}) (yU : M.mem y.val U) (yx : Rd_entry_d y.val x.val S) :
        ¬ Formula.satisfies (ρ.push y) φ := earlier y ((sub.2 y.val x.val xU).mpr ⟨yU, yx⟩)
    exact ⟨v, (mat v).mpr ⟨hist, xU, yes, least⟩⟩

/-- 对固定有界查询，原层的 Σ₁ 式直接读取同一张实际主动选择图。 -/
theoremₛ pr_momega_bounded_row_of_table_l {ω α β X E F zero one A c R W T S G p t s a i}
    (oa : M.IsOrdinal α) (hX : Ja_value_d E α X) (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (tT : M.mem t T) (sS : M.mem s S) (tag : KPair_d M p t s) (label : KPair_d M t a i)
    {d} {φ : Formula 1 (d + 1)} (hφ : Pr_delta_d φ) (cp : φ.FreeClosed)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d) (zeroX : M.mem zero X)
    (query : ∀ y : {y // M.mem y X}, Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero a i s y.val ↔ Formula.satisfies (ρ.push y) φ) :
    Pr_sigma1_d (pr_momega_bounded_row_m φ) ∧ (pr_momega_bounded_row_m φ).FreeClosed ∧
      ∀ x : {y // M.mem y X}, Formula.satisfies ((ρ.push ⟨zero, zeroX⟩).push x) (pr_momega_bounded_row_m φ) ↔ Rd_entry_d p x.val G := by
  refine ⟨pr_momega_bounded_row_sigma1_l hφ, pr_momega_bounded_row_closed_l cp, fun x => ?_⟩
  refine (pr_momega_bounded_row_read_l Z oa hX ob whole active ne hs cp ρ zeroX x).trans ?_
  refine (and_congr (query x).symm ?_).trans (momega_active_row_iff_l Z table x.property tT sS tag label).symm
  exact ⟨fun earlier y yX h => fun yes => earlier ⟨y, yX⟩ h ((query ⟨y, yX⟩).mp yes),
    fun earlier y h => fun yes => earlier y.val y.property h ((query y).mpr yes)⟩

/-- 编译一个固定有界查询，并沿原公式表和实参列找到同一选择图的实际键。 -/
theoremₛ momega_bounded_query_table_l {ω α β X E F zero one A c R W C T S G H}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hX : Ja_value_d E α X)
    (ob : M.IsOrdinal β) (whole : Ra_order_value_d E β X W)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (codes : ∀ a, M.mem a C ↔ ∃ n P r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n P r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (params : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (sub : M.MemberSubset H X) (zeroH : M.mem zero H)
    {d} {φ : Formula 1 (d + 1)} (hφ : Pr_delta_d φ) (cp : φ.FreeClosed)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d) (inside : ∀ j, M.mem (ρ.bound j).val H) :
    ∃ p t s a i b, KPair_d M p t s ∧ KPair_d M t a i ∧ M.mem t T ∧ M.mem s S ∧ M.mem b ω ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b H ∧ Pr_sigma1_d (pr_momega_bounded_row_m φ) ∧
      (pr_momega_bounded_row_m φ).FreeClosed ∧
      ∀ x : {y // M.mem y X}, Formula.satisfies ((ρ.push ⟨zero, sub zero zeroH⟩).push x) (pr_momega_bounded_row_m φ) ↔
        Rd_entry_d p x.val G := by
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hX
  obtain_dep ⟨a, n, P, r, i, b, s, ha, iw, bw, fs, query⟩ := pr_s1_query_l Z hw hs tr sub zeroH (.bounded hφ) cp ρ inside
  obtain_dep ⟨t, label⟩ := (kp_pair_l (ZF.modelsKP Z)).total a i
  obtain_dep ⟨p, tag⟩ := (kp_pair_l (ZF.modelsKP Z)).total t s
  have tT := (labels t).mpr ⟨a, (codes a).mpr ⟨n, P, r, ha⟩, i, iw, label⟩
  have sS := (params s).mpr ⟨b, bw, fs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) sub⟩
  exact ⟨p, t, s, a, i, b, tag, label, tT, sS, bw, fs,
    pr_momega_bounded_row_of_table_l Z oa hX ob whole active ne hs table tT sS tag label hφ cp ρ (sub zero zeroH) query⟩

end YesMetaZFC.SetTheory.InnerModel
