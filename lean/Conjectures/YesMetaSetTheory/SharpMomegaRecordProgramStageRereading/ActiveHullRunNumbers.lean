import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNaturalCode

/-! # 原主动壳程序的自然数头部证书

单槽列中的两次规范序数配对确定程序表码、阶段表码和根。自然数方块和原折叠历史核验两条表码。
所有局部证件都能在同一 Jensen 层中取到。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
theoremₛ momega_run_nat_l {ω : M.Domain} (hw : M.IsOmega ω) (a : M.Domain) :
    KP.N0_d a ↔ M.mem a ω := by
  obtain_dep ⟨v, hv, read⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  exact (hv.eq_l Z.1 hw) ▸ (read a).symm

include Z in
theoremₛ momega_run_enclose_l {E α X x : M.Domain}
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X) (xX : M.mem x X)
    (fields : List M.Domain) (inside : ∀ a ∈ fields, M.mem a X) :
    ∃ U, M.mem U X ∧ M.TransitiveSet U ∧ ∀ a ∈ fields, M.mem a U := by
  obtain_dep ⟨T, tX, tr, _⟩ := ja_transitive_enclosure_l Z source xX
  obtain_dep ⟨U, uX, tu, _, fieldsU⟩ :=
    rd_finite_enclosed_l (ZF.modelsKP Z) (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1 tX tr fields
      (fun a ha => ja_transitive_enclosure_l Z source (inside a ha))
  exact ⟨U, uX, tu, fieldsU⟩

variable (k : M.Models KP) in
set_predicate Momega_run_pair0_d / momega_run_pair0_m (U a b c) in M using k, k.1 :=
  ⟪∃ t ∈ U, ∃ S ∈ U, ∃ η ∈ U, ∃ Q ∈ U, KP.n0_sat_l(t) ∧
    Oc_square_d(t, S, η, Q) ∧ a ∈ t ∧ b ∈ t ∧ Oc_sq_entry_d(S, Q, a, b, c)⟫

theoremₛ momega_run_pair0_delta_l {d} (U a b c : Term d) :
    (momega_run_pair0_m U a b c).IsDelta0 := by
  unfold momega_run_pair0_m
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (KP.n0_delta_l _) <| .conj (oc_square_delta_l ..) <|
    .conj (.mem ..) (.conj (.mem ..) (oc_sq_entry_delta_l ..))

theoremₛ Momega_run_pair0_d.mono_l {U V a b c : M.Domain}
    (h : Momega_run_pair0_d U a b c) (sub : M.MemberSubset U V) :
    Momega_run_pair0_d V a b c := by
  obtain_dep ⟨t, tU, S, sU, η, ηU, Q, qU, cert⟩ := h
  exact ⟨t, sub _ tU, S, sub _ sU, η, sub _ ηU, Q, sub _ qU, cert⟩

include Z in
theoremₛ Momega_run_pair0_d.sound_l {ω U a b c : M.Domain} (hw : M.IsOmega ω)
    (h : Momega_run_pair0_d U a b c) :
    M.mem a ω ∧ M.mem b ω ∧ M.mem c ω ∧ Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b c := by
  obtain_dep ⟨t, _, S, _, η, _, Q, _, nt, aSquare, aT, bT, row⟩ := h
  have tw := (momega_run_nat_l Z hw t).mp nt
  have aw := hw.transitive (ZF.modelsKP Z) t tw a aT
  have bw := hw.transitive (ZF.modelsKP Z) t tw b bT
  have code := (aSquare.entry_l Z aT bT).mp row
  exact ⟨aw, bw, oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw aw bw code, code⟩

include Z in
theoremₛ momega_run_pair0_exists_l {ω E α X a b c : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (natX : M.MemberSubset ω X) (aw : M.mem a ω) (bw : M.mem b ω)
    (code : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) a b c) :
    ∃ U, M.mem U X ∧ Momega_run_pair0_d U a b c := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨m, hm⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ow aw bw
  obtain_dep ⟨t, ht, tw⟩ := hw.1.2 m (hm.mem aw bw)
  have aT : M.mem a t :=
    (ht a).mpr (hm.left_mem_or_eq.elim Or.inl (fun e => .inr (e ▸ fun _ => Iff.rfl)))
  have bT : M.mem b t :=
    (ht b).mpr (hm.right_mem_or_eq.elim Or.inl (fun e => .inr (e ▸ fun _ => Iff.rfl)))
  obtainₛ S, prod := ⟪t × t⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨η, Q, aSquare⟩ := oc_square_exists_l Z (ow.mem tw) prod
  obtain ⟨sX, ηX, qX⟩ := rd_nat_square_mem_l Z hw (ja_value_trans_l (ZF.models_kpi_l Z) source)
    (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1 natX tw aSquare
  obtain_dep ⟨U, uX, _, mem⟩ := momega_run_enclose_l Z oa source (natX t tw) [t, S, η, Q]
    (by simpa using ⟨natX t tw, sX, ηX, qX⟩)
  exact ⟨U, uX, t, mem t (by simp), S, mem S (by simp), η, mem η (by simp), Q, mem Q (by simp),
    (momega_run_nat_l Z hw t).mpr tw, aSquare, aT, bT, (aSquare.entry_l Z aT bT).mpr code⟩

variable (k : M.Models KP) in
set_predicate Momega_run_seq0_d / momega_run_seq0_m (U s c) in M using k, k.1 :=
  ⟪∃ t ∈ U, ∃ S ∈ U, ∃ η ∈ U, ∃ Q ∈ U, ∃ H ∈ U, Oc_nat_seq_d(t, S, η, Q, H, s, c)⟫

theoremₛ momega_run_seq0_delta_l {d} (U s c : Term d) :
    (momega_run_seq0_m U s c).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (oc_nat_seq_delta_l ..)))))

theoremₛ Momega_run_seq0_d.mono_l {U V s c : M.Domain}
    (h : Momega_run_seq0_d U s c) (sub : M.MemberSubset U V) :
    Momega_run_seq0_d V s c := by
  obtain_dep ⟨t, tU, S, sU, η, ηU, Q, qU, H, hU, cert⟩ := h
  exact ⟨t, sub _ tU, S, sub _ sU, η, sub _ ηU, Q, sub _ qU, H, sub _ hU, cert⟩

include Z in
theoremₛ Momega_run_seq0_d.sound_l {ω U s c : M.Domain} (hw : M.IsOmega ω)
    (h : Momega_run_seq0_d U s c) :
    Oc_seq_d (kp_pair_l (ZF.modelsKP Z)) ω s c ∧ M.mem c ω ∧ ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n ω := by
  obtain_dep ⟨t, _, S, _, η, _, Q, _, H, _, cert⟩ := h
  obtain ⟨code, cw⟩ := cert.sound_l Z hw
  have tw := (momega_run_nat_l Z hw t).mp cert.1
  obtain_dep ⟨n, nt, m, _, _, fn, _⟩ := cert.2.2
  exact ⟨code, cw, n, hw.transitive (ZF.modelsKP Z) t tw n nt,
    (fn0_function_l (ZF.modelsKP Z) fn).mono_target_l (kp_pair_l (ZF.modelsKP Z)) (hw.transitive (ZF.modelsKP Z) t tw)⟩

include Z in
theoremₛ momega_run_seq0_exists_l {ω E α X n s c : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (cX : M.mem c X) (nw : M.mem n ω) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n ω) (code : Oc_seq_d (kp_pair_l (ZF.modelsKP Z)) ω s c) :
    ∃ U, M.mem U X ∧ Momega_run_seq0_d U s c := by
  obtain_dep ⟨t, S, η, Q, H, tX, sX, ηX, qX, hX, cert⟩ := ja_nat_seq_cert_l Z hw oa source cX fn nw code
  obtain_dep ⟨U, uX, _, mem⟩ := momega_run_enclose_l Z oa source cX [t, S, η, Q, H]
    (by simpa using ⟨tX, sX, ηX, qX, hX⟩)
  exact ⟨U, uX, t, mem t (by simp), S, mem S (by simp), η, mem η (by simp), Q, mem Q (by simp),
    H, mem H (by simp), cert⟩

variable (k : M.Models KP) in
set_predicate Momega_run_head0_d / momega_run_head0_m (U F x n P R j V) in M using k, k.1 :=
  ⟪Formula.satisfies_isTransitive_iff(U) ∧ KP.n0_sat_l(n) ∧
    Fn0_d(n, U, P) ∧ Fn0_d(n, U, R) ∧ Fn0_d(n, U, V) ∧ rd_entry0_sat_l(j, x, V) ∧
    ∃ e ∈ U, ∃ o ∈ U, ∃ z ∈ U, ∃ p ∈ U, ∃ r ∈ U, ∃ d ∈ U,
    num0_sat_l[0] (e) ∧ num0_sat_l[1] (o) ∧ Fn0_d(o, U, F) ∧ rd_entry0_sat_l(e, z, F) ∧
    Momega_run_pair0_d(U, p, d, z) ∧ Momega_run_pair0_d(U, r, j, d) ∧
    Momega_run_seq0_d(U, P, p) ∧ Momega_run_seq0_d(U, R, r)⟫

theoremₛ momega_run_head0_delta_l {d} (U F x n P R j V : Term d) :
    (momega_run_head0_m U F x n P R j V).IsDelta0 := by
  refine .conj (Formula.isTransitive_delta0 _) <| .conj (KP.n0_delta_l _) <|
    .conj (fn0_delta_l ..) <| .conj (fn0_delta_l ..) <| .conj (fn0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) ?_
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (num0_delta_l ..) <| .conj (num0_delta_l ..) <| .conj (fn0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) <| .conj (momega_run_pair0_delta_l ..) <|
    .conj (momega_run_pair0_delta_l ..) <| .conj (momega_run_seq0_delta_l ..) (momega_run_seq0_delta_l ..)

/-- 运行关系的原头部，保留程序表、阶段表、根索引和值表。 -/
def Momega_run_head_d (k : M.Models KP) (ω X F x n P R j V : M.Domain) : Prop :=
  let J := kp_pair_l k
  ∃ e o z p r d, Num_d 0 e ∧ Num_d 1 o ∧ M.IsSetFunctionFromTo J F o ω ∧ Rd_entry_d e z F ∧
    Oc_pair_d J p d z ∧ Oc_pair_d J r j d ∧ Oc_seq_d J ω P p ∧ Oc_seq_d J ω R r ∧
    M.mem n ω ∧ M.IsSetFunctionFromTo J P n ω ∧ M.IsSetFunctionFromTo J R n ω ∧
    M.IsSetFunctionFromTo J V n X ∧ Rd_entry_d j x V

include Z in
theoremₛ Momega_run_head0_d.sound_l {ω X U F x n P R j V : M.Domain} (hw : M.IsOmega ω)
    (h : Momega_run_head0_d U F x n P R j V) (sub : M.MemberSubset U X) :
    Momega_run_head_d (ZF.modelsKP Z) ω X F x n P R j V := by
  obtain_dep ⟨_, nn, fp, fr, fv, jx, e, _, o, _, z, _, p, _, r, _, d, _,
    he, ho, fF, ez, pz, rj, hp, hr⟩ := h
  obtain ⟨_, _, zw, hpz⟩ := pz.sound_l Z hw
  obtain ⟨_, _, _, hrj⟩ := rj.sound_l Z hw
  obtain_dep ⟨pCode, _, m, _, fpw⟩ := hp.sound_l Z hw
  obtain_dep ⟨rCode, _, l, _, frw⟩ := hr.sound_l Z hw
  have pn := fpw.2.1.eq Z.1 (fn0_function_l (ZF.modelsKP Z) fp).2.1
  have rn := frw.2.1.eq Z.1 (fn0_function_l (ZF.modelsKP Z) fr).2.1
  have fn := fn0_function_l (ZF.modelsKP Z) fF
  have fin : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) F o ω := by
    refine ⟨fn.1, fn.2.1, fun i hi => ?_⟩
    obtain_dep ⟨b, hb, succ⟩ := ho
    have same : i = e := by
      rcases (succ i).mp hi with ib | eq
      · exact (hb i ib).elim
      · exact (Z.1.eq_of_same_members i b eq).trans (Z.1.eq_of_empty_l hb he)
    exact ⟨z, zw, same.symm ▸ ez⟩
  exact ⟨e, o, z, p, r, d, he, ho, fin, ez, hpz, hrj, pCode, rCode, (momega_run_nat_l Z hw n).mp nn,
    pn ▸ fpw, rn ▸ frw, (fn0_function_l (ZF.modelsKP Z) fv).mono_target_l (kp_pair_l (ZF.modelsKP Z)) sub, jx⟩

include Z in
theoremₛ Momega_run_head_d.enclosed_l {ω E α X F x n P R j V : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (natX : M.MemberSubset ω X) (fX : M.mem F X)
    (h : Momega_run_head_d (ZF.modelsKP Z) ω X F x n P R j V) :
    ∃ U, M.mem U X ∧ Momega_run_head0_d U F x n P R j V := by
  obtain_dep ⟨e, o, z, p, r, d, he, ho, fF, ez, pz, rj, hp, hr, nw, fp, fr, fv, jx⟩ := h
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1
  have ew := num_mem_l Z.1 hw he
  have ow := num_mem_l Z.1 hw ho
  have zw := fF.output_mem_of_pairMember ez
  have pw := oc_seq_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw fp hp
  have rw := oc_seq_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw fr hr
  have jw := hw.transitive (ZF.modelsKP Z) n nw j (fv.input_mem_of_pairMember jx)
  have dw := oc_pair_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw rw jw rj
  have pX := rd_finite_seq_mem_l Z hw cl fX nw (fp.mono_target_l (kp_pair_l (ZF.modelsKP Z)) natX)
  have rX := rd_finite_seq_mem_l Z hw cl fX nw (fr.mono_target_l (kp_pair_l (ZF.modelsKP Z)) natX)
  have vX := rd_finite_seq_mem_l Z hw cl fX nw fv
  obtain_dep ⟨U₁, u₁X, pair₁⟩ := momega_run_pair0_exists_l Z hw oa source natX pw dw pz
  obtain_dep ⟨U₂, u₂X, pair₂⟩ := momega_run_pair0_exists_l Z hw oa source natX rw jw rj
  obtain_dep ⟨U₃, u₃X, seq₁⟩ := momega_run_seq0_exists_l Z hw oa source (natX p pw) nw fp hp
  obtain_dep ⟨U₄, u₄X, seq₂⟩ := momega_run_seq0_exists_l Z hw oa source (natX r rw) nw fr hr
  obtain_dep ⟨U, uX, tu, mem⟩ := momega_run_enclose_l Z oa source fX
    [F, P, R, V, e, o, z, p, r, d, U₁, U₂, U₃, U₄] (by simpa using
      ⟨fX, pX, rX, vX, natX e ew, natX o ow, natX z zw, natX p pw, natX r rw, natX d dw,
        u₁X, u₂X, u₃X, u₄X⟩)
  have retarget {f a X' : M.Domain} (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f a X') (hfU : M.mem f U) :
      Fn0_d a U f :=
    (fn0_of_function_l (ZF.modelsKP Z) hf).retarget_l (fun _ _ h => (rd_entry_transitive_l tu hfU h).2)
  exact ⟨U, uX, tu, (momega_run_nat_l Z hw n).mpr nw, retarget fp (mem P (by simp)),
    retarget fr (mem R (by simp)), retarget fv (mem V (by simp)), jx,
    e, mem e (by simp), o, mem o (by simp), z, mem z (by simp), p, mem p (by simp),
    r, mem r (by simp), d, mem d (by simp), he, ho, retarget fF (mem F (by simp)), ez,
    pair₁.mono_l (tu _ (mem U₁ (by simp))), pair₂.mono_l (tu _ (mem U₂ (by simp))),
    seq₁.mono_l (tu _ (mem U₃ (by simp))), seq₂.mono_l (tu _ (mem U₄ (by simp)))⟩

theoremₛ Momega_run_head0_d.mono_l {U W F x n P R j V : M.Domain}
    (h : Momega_run_head0_d U F x n P R j V) (tr : M.TransitiveSet W) (sub : M.MemberSubset U W) :
    Momega_run_head0_d W F x n P R j V := by
  obtain_dep ⟨_, nn, fp, fr, fv, jx, e, eU, o, oU, z, zU, p, pU, r, rU, d, dU,
    he, ho, fF, ez, hz, hd, hp, hr⟩ := h
  exact ⟨tr, nn, fp.mono_target_l sub, fr.mono_target_l sub, fv.mono_target_l sub, jx,
    e, sub e eU, o, sub o oU, z, sub z zU, p, sub p pU, r, sub r rU, d, sub d dU, he, ho,
    fF.mono_target_l sub, ez, hz.mono_l sub, hd.mono_l sub, hp.mono_l sub, hr.mono_l sub⟩

end YesMetaZFC.SetTheory.InnerModel
