import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullReplay
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRunFormulaCode
import Conjectures.YesMetaSetTheory.SharpMomegaRecordProgramStageRereading.ActiveHullRecordCall

/-! # 原主动壳程序的逐行有界核验

调用行保存同一原生公式码、同一索引和同一实参图。有界证书逐项核验较早阶段，
并核验规范良序中最早真记录码的首字段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable (k : M.Models KP) in
set_predicate Momega_run_call_cert0_d / momega_run_call_cert0_m (A u U a i s y) in M using k, k.1 :=
  ⟪∃ w ∈ U, ∃ L ∈ U, ∃ S ∈ U, ∃ b ∈ U, ∃ p ∈ U, ∃ T ∈ U, ∃ D ∈ U, ∃ J ∈ U, ∃ Q ∈ U,
    Momega_record_call_check_d(A, u, a, i, s, y, w, L, S, b, p, T, D, J, Q)⟫

theoremₛ momega_run_call_cert0_delta_l {d} (A u U a i s y : Term d) :
    (momega_run_call_cert0_m A u U a i s y).IsDelta0 := by
  unfold momega_run_call_cert0_m
  repeat apply Formula.IsDelta0.existsMem
  exact momega_record_call_check_delta_l ..

theoremₛ Momega_run_call_cert0_d.trace_l {k : M.Models KP} {A A' u U a i s y : M.Domain}
    (h : Momega_run_call_cert0_d k A u U a i s y) (tr : M.TransitiveSet U)
    (same : ∀ x, M.mem x U → (M.mem x A ↔ M.mem x A')) : Momega_run_call_cert0_d k A' u U a i s y := by
  obtain_dep ⟨w, wU, L, lU, S, sU, b, hB, p, pU, T, tU, D, dU, J, jU, Q, qU, check⟩ := h
  exact ⟨w, wU, L, lU, S, sU, b, hB, p, pU, T, tU, D, dU, J, jU, Q, qU,
    (momega_record_call_check_trace_l tr same wU lU jU).mp check⟩

theoremₛ Momega_run_call_cert0_d.mono_l {k : M.Models KP} {A u U V a i s y : M.Domain}
    (h : Momega_run_call_cert0_d k A u U a i s y) (sub : M.MemberSubset U V) :
    Momega_run_call_cert0_d k A u V a i s y := by
  obtain_dep ⟨w, wU, L, lU, S, sU, b, hB, p, pU, T, tU, D, dU, J, jU, Q, qU, check⟩ := h
  exact ⟨w, sub _ wU, L, sub _ lU, S, sub _ sU, b, sub _ hB, p, sub _ pU,
    T, sub _ tU, D, sub _ dU, J, sub _ jU, Q, sub _ qU, check⟩

/-- 原图边的完整性只用于构造实际运行的调用证书。 -/
def Momega_run_call_complete_d (k : M.Models KP) (ω X G A u : M.Domain) : Prop :=
  ∀ {p t a i s y}, KPair_d M p t s → KPair_d M t a i → Rd_entry_d p y G →
    M.mem i ω ∧ (∃ n F r, Ss1_formula_d (kp_pair_l k) ω a n F r) ∧
      ∃ U, M.mem U X ∧ Momega_run_call_cert0_d k A u U a i s y

/-- 读回要求每份获准的局部证书能够核验同一原图边。 -/
def Momega_run_call_sound_d (k : M.Models KP) (ω X G A u : M.Domain) : Prop :=
  ∀ {U a i s y p t b}, M.mem U X → M.mem y X → M.mem i ω →
    M.mem b ω → M.IsSetFunctionFromTo (kp_pair_l k) s b X →
    (∃ n F r, Ss1_formula_d (kp_pair_l k) ω a n F r) →
    KPair_d M p t s → KPair_d M t a i → Momega_run_call_cert0_d k A u U a i s y →
    Rd_entry_d p y G

private set_predicate Momega_run_lower0_d / momega_run_lower0_m (U R q j) in M :=
  ⟪∃ e ∈ U, ∃ f ∈ U, rd_entry0_sat_l(q, e, R) ∧ rd_entry0_sat_l(j, f, R) ∧ e ∈ f⟫

private theoremₛ momega_run_lower0_delta_l {d} (U R q j : Term d) :
    (momega_run_lower0_m U R q j).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))

private theoremₛ momega_run_lower0_iff_l {U R q j : M.Domain}
    (tr : M.TransitiveSet U) (rU : M.mem R U) :
    Momega_run_lower0_d U R q j ↔ Ra_sp_lower_d R q j := by
  constructor
  · rintro ⟨a, _, b, _, qa, jb, ab⟩
    exact ⟨a, b, qa, jb, ab⟩
  · rintro ⟨a, b, qa, jb, ab⟩
    exact ⟨a, (rd_entry_transitive_l tr rU qa).2, b, (rd_entry_transitive_l tr rU jb).2, qa, jb, ab⟩

private set_predicate Momega_run_args0_d / momega_run_args0_m (U n V R j b s w) in M :=
  ⟪Fn0_d(b, n, w) ∧ Fn0_d(b, U, s) ∧
    ∀ l ∈ b, ∀ q ∈ n, rd_entry0_sat_l(l, q, w) → ∃ x ∈ U,
      rd_entry0_sat_l(l, x, s) ∧ rd_entry0_sat_l(q, x, V) ∧ Momega_run_lower0_d(U, R, q, j)⟫

private theoremₛ momega_run_args0_delta_l {d} (U n V R j b s w : Term d) :
    (momega_run_args0_m U n V R j b s w).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (momega_run_lower0_delta_l ..))))))))

variable (k : M.Models KP) in
private set_predicate Momega_run_call0_d / momega_run_call0_m (A u U n V R j y d) in M using k, k.1 :=
  ⟪∃ z ∈ U, ∃ e ∈ U, ∃ i ∈ U, ∃ c ∈ U, ∃ a ∈ U, ∃ w ∈ U, ∃ b ∈ U, ∃ s ∈ U, ∃ t ∈ U, ∃ p ∈ U,
    Momega_run_pair0_d(U, z, e, d) ∧ Momega_run_pair0_d(U, i, c, e) ∧
    Momega_run_formula0_d(U, a, z) ∧ Momega_run_seq0_d(U, w, c) ∧
    Momega_run_args0_d(U, n, V, R, j, b, s, w) ∧ kpair0_sat_l(t, a, i) ∧ kpair0_sat_l(p, t, s) ∧
    Momega_run_call_cert0_d(A, u, U, a, i, s, y)⟫

private theoremₛ momega_run_call0_delta_l {d} (A u U n V R j y data : Term d) :
    (momega_run_call0_m A u U n V R j y data).IsDelta0 := by
  unfold momega_run_call0_m
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (momega_run_pair0_delta_l ..) <| .conj (momega_run_pair0_delta_l ..) <|
    .conj (momega_run_formula0_delta_l ..) <| .conj (momega_run_seq0_delta_l ..) <|
    .conj (momega_run_args0_delta_l ..) <| .conj (kpair0_delta_l ..) <|
    .conj (kpair0_delta_l ..) (momega_run_call_cert0_delta_l ..)

variable (k : M.Models KP) in
set_predicate Momega_run_row0_d / momega_run_row0_m (A u U n P R V j) in M using k, k.1 :=
  ⟪Formula.satisfies_isTransitive_iff(U) ∧ R ∈ U ∧
    ∃ y ∈ U, ∃ q ∈ U, ∃ tag ∈ U, ∃ d ∈ U, rd_entry0_sat_l(j, y, V) ∧ rd_entry0_sat_l(j, q, P) ∧
    Momega_run_pair0_d(U, tag, d, q) ∧
    ((num0_sat_l[0] (tag) ∧ KP.n0_sat_l(d) ∧ Formula.satisfies_extensionalEq_iff_eq(y, d)) ∨
      (num0_sat_l[1] (tag) ∧ Momega_run_call0_d(A, u, U, n, V, R, j, y, d)))⟫

theoremₛ momega_run_row0_delta_l {d} (A u U n P R V j : Term d) :
    (momega_run_row0_m A u U n P R V j).IsDelta0 := by
  refine .conj (Formula.isTransitive_delta0 _) (.conj (.mem ..) ?_)
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (momega_run_pair0_delta_l ..) <|
    .disj (.conj (num0_delta_l ..) (.conj (KP.n0_delta_l _) (.atom ..)))
      (.conj (num0_delta_l ..) (momega_run_call0_delta_l ..))

theoremₛ Momega_run_row0_d.trace_l {k : M.Models KP} {A A' u U n P R V j : M.Domain}
    (h : Momega_run_row0_d k A u U n P R V j)
    (same : ∀ x, M.mem x U → (M.mem x A ↔ M.mem x A')) : Momega_run_row0_d k A' u U n P R V j := by
  obtain_dep ⟨tr, rU, y, yU, q, qU, tag, tU, d, dU, jy, jq, pair, step⟩ := h
  refine ⟨tr, rU, y, yU, q, qU, tag, tU, d, dU, jy, jq, pair, ?_⟩
  rcases step with seed | ⟨one, call⟩
  · exact .inl seed
  · obtain_dep ⟨z, zU, e, eU, i, iU, c, cU, a, aU, w, wU, b, bU, s, sU, t, tU, p, pU,
      outer, inner, form, args, deps, label, key, cert⟩ := call
    exact .inr ⟨one, z, zU, e, eU, i, iU, c, cU, a, aU, w, wU, b, bU, s, sU, t, tU, p, pU,
      outer, inner, form, args, deps, label, key, cert.trace_l tr same⟩

include Z in
theoremₛ Momega_run_row0_d.sound_l {ω X G A u U n P R V j : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (uX : M.mem U X)
    (read : Momega_run_call_sound_d (ZF.modelsKP Z) ω X G A u) (h : Momega_run_row0_d (ZF.modelsKP Z) A u U n P R V j) :
    ∃ y q, Rd_entry_d j y V ∧ Rd_entry_d j q P ∧ Momega_hull_row_d (ZF.modelsKP Z) ω X G n V R j y q := by
  obtain_dep ⟨tr, rU, y, yU, q, _, tag, _, d, _, jy, jq, pair, step⟩ := h
  refine ⟨y, q, jy, jq, tag, d, (pair.sound_l Z hw).2.2.2, ?_⟩
  rcases step with ⟨zero, nd, eq⟩ | ⟨one, call⟩
  · exact .inl ⟨zero, (momega_run_nat_l Z hw d).mp nd, eq⟩
  · obtain_dep ⟨z, _, e, _, i, _, c, _, a, _, w, _, b, _, s, _, t, _, p, _,
      outer, inner, form, args, deps, label, key, cert⟩ := call
    obtain ⟨fw, fs, dep⟩ := deps
    obtain_dep ⟨argCode, _, m, mw, fwn⟩ := args.sound_l Z hw
    have same := fwn.2.1.eq Z.1 (fn0_function_l (ZF.modelsKP Z) fw).2.1
    have bw : M.mem b ω := same ▸ mw
    have fS := (fn0_function_l (ZF.modelsKP Z) fs).mono_target_l (kp_pair_l (ZF.modelsKP Z)) (trX U uX)
    obtain ⟨formCode, legal⟩ := form.sound_l Z hw tr
    have check := read uX (trX U uX y yU) (inner.sound_l Z hw).1 bw fS legal key label cert
    refine .inr ⟨one, z, e, i, c, a, w, b, s, t, p, (outer.sound_l Z hw).2.2.2,
      (inner.sound_l Z hw).2.2.2, formCode, argCode, fn0_function_l (ZF.modelsKP Z) fw, ?_, fS, label, key, check⟩
    intro l q lq
    obtain_dep ⟨x, _, lx, qx, low⟩ := dep l (fw.bound_l lq).1 q (fw.bound_l lq).2 lq
    exact ⟨x, lx, qx, (momega_run_lower0_iff_l tr rU).mp low⟩

include Z in
theoremₛ momega_run_row0_exists_l {ω E α X G A u n P R V j y q : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (natX : M.MemberSubset ω X) (rX : M.mem R X) (yX : M.mem y X)
    (nw : M.mem n ω) (fp : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) P n ω)
    (jy : Rd_entry_d j y V) (jq : Rd_entry_d j q P)
    (complete : Momega_run_call_complete_d (ZF.modelsKP Z) ω X G A u)
    (row : Momega_hull_row_d (ZF.modelsKP Z) ω X G n V R j y q) :
    ∃ U, M.mem U X ∧ Momega_run_row0_d (ZF.modelsKP Z) A u U n P R V j := by
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1
  have qw := fp.output_mem_of_pairMember jq
  obtain_dep ⟨tag, d, pair, step⟩ := row
  rcases step with ⟨zero, dw, eq⟩ | ⟨one, call⟩
  · have tw := num_mem_l Z.1 hw zero
    obtain_dep ⟨B, bX, code⟩ := momega_run_pair0_exists_l Z hw oa source natX tw dw pair
    obtain_dep ⟨U, uX, tr, mem⟩ := momega_run_enclose_l Z oa source yX [R, y, q, tag, d, B]
      (by simpa using ⟨rX, yX, natX q qw, natX tag tw, natX d dw, bX⟩)
    exact ⟨U, uX, tr, mem R (by simp), y, mem y (by simp), q, mem q (by simp),
      tag, mem tag (by simp), d, mem d (by simp), jy, jq, code.mono_l (tr _ (mem B (by simp))),
      .inl ⟨zero, (momega_run_nat_l Z hw d).mpr dw, eq⟩⟩
  · obtain_dep ⟨z, e, i, c, a, w, b, s, t, p, outer, inner, form, args, fw, deps, fs, label, key, edge⟩ := call
    obtain_dep ⟨iw, legal, B, bX, checked⟩ := complete key label edge
    have bw : M.mem b ω := by
      obtain_dep ⟨m, _, mw, seq, _, _⟩ := args
      exact (fw.2.1.eq Z.1 seq.1.2.2).symm ▸ mw
    have fwn := fw.mono_target_l (kp_pair_l (ZF.modelsKP Z)) (hw.transitive (ZF.modelsKP Z) n nw)
    have cw := oc_seq_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw fwn args
    have zw := sc_num_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw form
    have ew := oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw iw cw inner
    have dw := oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw zw ew outer
    have tw := num_mem_l Z.1 hw one
    have aX : M.mem a X := by
      obtain_dep ⟨_, _, _, _, _, form, _⟩ := form
      exact rd_sformula_mem_l Z hw cl natX form
    have wX := rd_finite_seq_mem_l Z hw cl yX bw (fwn.mono_target_l (kp_pair_l (ZF.modelsKP Z)) natX)
    have sX := rd_finite_seq_mem_l Z hw cl yX bw fs
    have tX := cl .opair a i a aX (natX i iw) aX t (rd_opair_value_l Z.1 label)
    have pX := cl .opair t s t tX sX tX p (rd_opair_value_l Z.1 key)
    obtain_dep ⟨U₁, h₁X, h₁⟩ := momega_run_pair0_exists_l Z hw oa source natX tw dw pair
    obtain_dep ⟨U₂, h₂X, h₂⟩ := momega_run_pair0_exists_l Z hw oa source natX zw ew outer
    obtain_dep ⟨U₃, h₃X, h₃⟩ := momega_run_pair0_exists_l Z hw oa source natX iw cw inner
    obtain_dep ⟨U₄, h₄X, tr₄, h₄⟩ := momega_run_formula0_exists_l Z hw oa source natX form legal
    obtain_dep ⟨U₅, h₅X, h₅⟩ := momega_run_seq0_exists_l Z hw oa source (natX c cw) bw fwn args
    let fields : List {x // M.mem x X} :=
      [⟨R, rX⟩, ⟨y, yX⟩, ⟨q, natX q qw⟩, ⟨tag, natX tag tw⟩, ⟨d, natX d dw⟩,
       ⟨z, natX z zw⟩, ⟨e, natX e ew⟩, ⟨i, natX i iw⟩, ⟨c, natX c cw⟩, ⟨a, aX⟩, ⟨w, wX⟩,
       ⟨b, natX b bw⟩, ⟨s, sX⟩, ⟨t, tX⟩, ⟨p, pX⟩, ⟨U₁, h₁X⟩, ⟨U₂, h₂X⟩,
       ⟨U₃, h₃X⟩, ⟨U₄, h₄X⟩, ⟨U₅, h₅X⟩, ⟨B, bX⟩]
    obtain_dep ⟨U, uX, tr, mem⟩ := momega_run_enclose_l Z oa source yX (fields.map Subtype.val) (by
      intro x hx
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
      exact x.property)
    have rU := mem R (by simp [fields])
    have sU := mem s (by simp [fields])
    have arg : Momega_run_args0_d U n V R j b s w :=
      ⟨fn0_of_function_l (ZF.modelsKP Z) fw, (fn0_of_function_l (ZF.modelsKP Z) fs).retarget_l
        (fun _ _ lx => (rd_entry_transitive_l tr sU lx).2), fun l _ q _ lq => by
        obtain_dep ⟨x, lx, qx, low⟩ := deps l q lq
        exact ⟨x, (rd_entry_transitive_l tr sU lx).2, lx, qx, (momega_run_lower0_iff_l tr rU).mpr low⟩⟩
    exact ⟨U, uX, tr, rU, y, mem y (by simp [fields]), q, mem q (by simp [fields]),
      tag, mem tag (by simp [fields]), d, mem d (by simp [fields]), jy, jq,
      h₁.mono_l (tr _ (mem U₁ (by simp [fields]))),
      .inr ⟨one, z, mem z (by simp [fields]), e, mem e (by simp [fields]), i, mem i (by simp [fields]),
        c, mem c (by simp [fields]), a, mem a (by simp [fields]), w, mem w (by simp [fields]),
        b, mem b (by simp [fields]), s, sU, t, mem t (by simp [fields]), p, mem p (by simp [fields]),
        h₂.mono_l (tr _ (mem U₂ (by simp [fields]))), h₃.mono_l (tr _ (mem U₃ (by simp [fields]))),
        h₄.mono_l tr₄ tr (tr _ (mem U₄ (by simp [fields]))), h₅.mono_l (tr _ (mem U₅ (by simp [fields]))),
        arg, label, key, checked.mono_l (tr _ (mem B (by simp [fields])))⟩⟩

end YesMetaZFC.SetTheory.InnerModel
