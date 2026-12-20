import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth
import YesMetaZFC.Model.SetTheory.Relations.BoundedInterpretation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInitialAgreement

/-! # 带谓词的第一核缺失集回读

原 Jensen 层包含一个载体及其谓词迹时，整个编码关系图也在原层内。
任意外部公式在固定关系图上的解释是有界的，故该层含有结构的相应定义子集。
将它应用于逆坍塌，可以排除同时在原层中的第一核载体和谓词迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theoremₛ ja_predicate_definable_l (Z : M.Models ZF) {A α C d U D R}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (uC : M.mem U C) (dC : M.mem D C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) d U D R)
    {n} (φ : UnarySchema n)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) n) :
    ∃ V, M.mem V C ∧ ∀ x, M.mem x V ↔ ∃ hx : M.mem x U, φ.denote η ⟨x, hx⟩ := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let S := smdl_structure_l I (R := R) hs.1.2.1
  have rC := ja_rel_mem_l Z oa hC uC dC hs
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  let ρ : Env M (n + 2) := ((image_env_l (M := S) (N := M) Subtype.val η).push R).push U
  let slots : Fin (n + 1) → Term (n + 3) := Fin.cases .newest (fun i => .bound i.succ.succ.succ)
  let q := rr_rel0_m φ.code.erase (.bound 1) (.bound 2) slots
  have cq : q.FreeClosed := rr_rel0_closed_l φ.code.erase φ.code.closed
    (.bound 1) (.bound 2) slots rfl rfl (Fin.cases rfl (fun _ => rfl))
  let ψ : Delta0UnarySchema (n + 2) := {
    code := closedₛ[cq] q
    delta0 := (rr_rel0_delta_l φ.code.erase (.bound 1) (.bound 2) slots).of_open_l cq }
  have args : ∀ i, M.mem (ρ.bound i) C :=
    Fin.cases uC (Fin.cases rC (fun i => tr U uC _ (η.bound i).property))
  obtain_dep ⟨V, vC, cut⟩ := ja_separation_l Z oa hC uC ψ ρ args
  have read (x : S.Domain) : ψ.toUnarySchema.denote ρ x.val ↔ φ.denote η x := by
    have env : ∀ i, (slots i).eval (ρ.push x.val) = ((η.push x).bound i).val :=
      Fin.cases rfl (fun _ => rfl)
    exact (UnarySchema.read_open q cq ρ x.val).trans
      ((rr_rel0_sat_l Z.1 I φ.code.erase φ.code.closed (ρ.push x.val) (.bound 1) (.bound 2) slots).trans
        ((rr_rel_anchor_sat_l I ⟨φ.code.erase, φ.code.closed⟩ (ρ.push x.val)
          (.bound 1) (.bound 2) slots).symm.trans
          ((rr_rel_sat_l I hs.1.2.1 φ.code.erase φ.code.closed (η.push x) (ρ.push x.val)
            (.bound 1) (.bound 2) slots rfl rfl env).trans (UnarySchema.denote_iff φ η x).symm)))
  exact ⟨V, vC, fun x => (cut x).trans
    ⟨fun ⟨hx, hxψ⟩ => ⟨hx, (read ⟨x, hx⟩).mp hxψ⟩,
      fun ⟨hx, hxφ⟩ => ⟨hx, (read ⟨x, hx⟩).mpr hxφ⟩⟩⟩

/-- 第一核若连同谓词迹都属于原层，任何搬运回核的缺失集都会出现在原层。 -/
theoremₛ Ra_c1_d.missing_readback_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b W a n F r i e s}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (bC : M.mem B C) (dC : M.mem D C)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (iw : M.mem i ω) (ew : M.mem e ω)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s e ρ)
    (spec : ∀ x, M.mem x W ↔ M.mem x ρ ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C p a i s x) :
    M.mem W C := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have trB := ja_value_trans_l K h.level.2.1
  have trC := ja_value_trans_l K hC
  obtain_dep ⟨u, d, S, hS, up, back⟩ := h.truth_l Z hw oa hC hs hρ
  have uB := h.range.1.1.input_mem_of_pairMember up
  have low : M.MemberSubset ρ B := fun x hx => h.range.1.1.input_mem_of_pairMember (h.fixed x hx)
  obtain_dep ⟨T, cl, inc, fix⟩ := h.fixed_rud_l Z hw oa hC hs hρ.1.transitive
  have nt : M.MemberSubset ω T := fun x hx => inc x (ja_pr1_omega_l Z hw oa hC hρ x hx)
  have aT := rd_sformula_mem_l Z hw cl nt ha.1
  have aB := h.range.1.1.input_mem_of_pairMember (fix a aT)
  have iB := h.range.1.1.input_mem_of_pairMember (fix i (nt i iw))
  have sT := rd_finite_seq_mem_l Z hw cl (nt i iw) ew (fn.mono_target_l I inc)
  have sB := h.range.1.1.input_mem_of_pairMember (fix s sT)
  let η : Env (smdl_structure_l I (R := S) hS.1.2.1) 4 := ⟨fun k =>
    [⟨u, uB⟩, ⟨a, aB⟩, ⟨i, iB⟩, ⟨s, sB⟩].get k, fun _ => ⟨u, uB⟩⟩
  let ψ : UnarySchema 4 := { code := closedₛ[pr_swt_closed_l] pr_swt_m }
  have sat (x : {y // M.mem y B}) : ψ.denote η x ↔ Ssk_wit_d I ω d B u a i s x.val := by
    refine (UnarySchema.denote_iff ψ η x).trans ?_
    simp only [ψ, Definitional.ClosedFormula.erase_of_open]
    exact pr_swt_read_l Z hw h.level.1 h.level.2.1 hS (fun _ _ => Iff.rfl) (η.push x) ha iw
  obtain_dep ⟨V, vC, v⟩ := ja_predicate_definable_l Z oa hC bC dC hS ψ η
  have read x : M.mem x V ↔ M.mem x B ∧ Ssk_wit_d I ω d B u a i s x :=
    (v x).trans ⟨fun ⟨hx, t⟩ => ⟨hx, (sat ⟨x, hx⟩).mp t⟩,
      fun ⟨hx, t⟩ => ⟨hx, (sat ⟨x, hx⟩).mpr t⟩⟩
  have hit x (xr : M.mem x ρ) : M.mem x V ↔ M.mem x W :=
    ((read x).trans ((and_iff_right (low x xr)).trans (back xr ha iw ew fn))).trans
      (((spec x).trans (and_iff_right xr)).symm)
  classical
  by_cases ρB : M.mem ρ B
  · let φ : Delta0UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem .. }
    let σ : Env M 1 := ⟨fun _ => ρ, fun _ => ρ⟩
    obtain_dep ⟨J, jC, cut⟩ := ja_separation_l Z oa hC vC φ σ (fun _ => trC B bC ρ ρB)
    have mark x : M.mem x J ↔ M.mem x V ∧ M.mem x ρ := (cut x).trans (and_congr_right fun _ => by
      simp only [φ, σ, schema_read, Formula.satisfies_mem_iff]
      rfl)
    have eq : J = W := Z.1.eq_of_same_members J W fun x => (mark x).trans
      ⟨fun ⟨xv, xr⟩ => (hit x xr).mp xv, fun xw => by
        have xr := ((spec x).mp xw).1
        exact ⟨(hit x xr).mpr xw, xr⟩⟩
    exact eq ▸ jC
  · have ord x (xb : M.mem x B) (ox : M.IsOrdinal x) : M.mem x ρ := by
      rcases KP.ordinal_trichotomy_l k ox hρ.1 with eq | lt | lt
      · exact (ρB (eq ▸ xb)).elim
      · exact lt
      · exact (ρB (trB x xb ρ lt)).elim
    let φ : Delta0UnarySchema 0 := { code := closedₛ KP.ord0_m .newest, delta0 := deltaₛ KP.ord0_delta_l _ }
    let σ : Env M 0 := ⟨Fin.elim0, fun _ => B⟩
    obtain_dep ⟨J, jC, cut⟩ := ja_separation_l Z oa hC vC φ σ (fun i => i.elim0)
    have mark x : M.mem x J ↔ M.mem x V ∧ M.IsOrdinal x :=
      (cut x).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l k _ _)
    have eq : J = W := Z.1.eq_of_same_members J W fun x => (mark x).trans
      ⟨fun ⟨xv, ox⟩ => (hit x (ord x ((read x).mp xv).1 ox)).mp xv, fun xw => by
        have xr := ((spec x).mp xw).1
        exact ⟨(hit x xr).mpr xw, hρ.1.mem xr⟩⟩
    exact eq ▸ jC

/-- 核的谓词在载体上与原谓词一致时，第一核保持高度和载体。 -/
theoremₛ Ra_c1_d.height_of_trace_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (trace : Ra_cut_d A B D) : b = α ∧ B = C := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have same x (hx : M.mem x B) : M.mem x D ↔ M.mem x A :=
    ((ra_cut_iff_l.mp trace) x).trans (and_iff_right hx)
  have lev := ja_value_congr_l K h.level.1 h.level.2.1 same
  rcases KP.ordinal_trichotomy_l k h.level.1 oa with eq | lt | lt
  · exact ⟨eq, ja_value_unique_l K (eq ▸ lev) hC⟩
  · exfalso
    have bC := ja_value_mem_l K lt lev hC
    have dC := (ja_value_closed_l K oa hC).2 B bC D trace
    obtain_dep ⟨_, _, W, no, _, a, n, F, r, i, iw, e, ew, he, ha, spec⟩ := hp.2.1
    have emp := Structure.IsSequenceOfLength.empty I he
    have fn : M.IsSetFunctionFromTo I e e ρ := ⟨emp.2.1, emp.2.2, fun x hx => (he x hx).elim⟩
    apply no
    exact h.missing_readback_l Z hw oa hC hs hp.1 bC dC ha iw ew fn
      (fun x => (spec x).trans (and_congr_right fun _ => Iff.rfl))
  · exact (KP.mem_irrefl_d k α (h.level.2.2 α lt)).elim

end YesMetaZFC.SetTheory.InnerModel

/-! # 投影达到序数高度时的第一核

投影是核载体的序数高度时，逆坍塌固定核的全部序数。把它与原层的恒等图
比较，可沿 Jensen 的逐层生成识别核载体与谓词截口。原层的第一投影达到其
序数高度时，逆坍塌也不能把投影作为核内元素。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 核中没有投影序数作为元素时，原层与核是同一带谓词结构。 -/
theoremₛ Ra_c1_d.sound_at_core_height_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (outside : ¬ M.mem ρ B) :
    b = α ∧ B = C ∧ D = A ∧ H = C ∧ (∀ x, M.mem x C → Rd_entry_d x x j) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have trB := ja_value_trans_l K h.level.2.1
  have trC := ja_value_trans_l K hC
  obtain_dep ⟨_, _, _, _, src, dst, f⟩ := h.embedding
  obtain_dep ⟨g, ig, identity⟩ := spred_s1_identity_l k dst
  have ord x y (ox : M.IsOrdinal x) (xy : Rd_entry_d x y j) : Rd_entry_d x y g := by
    have xB := f.inject.1.input_mem_of_pairMember xy
    have xρ : M.mem x ρ := by
      rcases KP.ordinal_trichotomy_l k ox hp.1.1 with eq | lt | lt
      · exact (outside (eq ▸ xB)).elim
      · exact lt
      · exact (outside (trB x xB ρ lt)).elim
    have xx := h.fixed x xρ
    exact (identity x y).mpr
      ⟨f.inject.1.output_mem_of_pairMember xx, f.inject.1.1.2 x x y xx xy⟩
  obtain_dep ⟨_, agrees, same⟩ := (f.s0_l I).agrees_on_initial_l Z hw h.level.1 oa
    h.level.2.1 hC src dst dst (ig.s0_l I) trC ord
  have trace : Ra_cut_d A B D := ra_cut_iff_l.mpr fun x => ⟨fun dx =>
    let xb := src.2.1 x dx
    ⟨xb, (same x xb).mp dx⟩, fun ⟨xb, ax⟩ => (same x xb).mpr ax⟩
  obtain ⟨be, bc⟩ := h.height_of_trace_l Z hw oa hC hs hp trace
  have fix x (xb : M.mem x B) : Rd_entry_d x x j := by
    obtain_dep ⟨y, _, xy⟩ := h.range.1.1.2.2 x xb
    exact ((identity x y).mp (agrees x y xy)).2.symm ▸ xy
  have de : D = A := Z.1.eq_of_same_members D A fun x => ((ra_cut_iff_l.mp trace) x).trans
    ⟨And.right, fun ax => ⟨bc.symm ▸ hs.2.1 x ax, ax⟩⟩
  have he : H = C := by
    refine Z.1.eq_of_same_members H C fun x => ⟨?_, ?_⟩
    · intro hx
      obtain_dep ⟨y, _, yx⟩ := h.range.2 x hx
      exact f.inject.1.output_mem_of_pairMember yx
    · intro hx
      exact h.range.1.1.output_mem_of_pairMember (fix x (bc.symm ▸ hx))
  exact ⟨be, bc, de, he, fun x hx => fix x (bc.symm ▸ hx)⟩

/-- 只从原层投影达到序数高度推出第一度健全。谓词可在整个载体上取值。 -/
theoremₛ Ra_c1_d.sound_at_ordinal_height_l (Z : M.Models ZF)
    {ω A α c C R ρ p H B D j b}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p)
    (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (outside : ¬ M.mem ρ C) :
    b = α ∧ B = C ∧ D = A ∧ H = C ∧ (∀ x, M.mem x C → Rd_entry_d x x j) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  apply h.sound_at_core_height_l Z hw oa hC hs hp
  intro ρB
  obtain_dep ⟨_, _, _, _, src, dst, f⟩ := h.embedding
  obtain_dep ⟨t, tC, edge⟩ := f.inject.1.2.2 ρ ρB
  have trC := ja_value_trans_l K hC
  have ot := ((f.s0_l I).ordinal_l k src dst (ja_value_trans_l K h.level.2.1) trC edge).mp hp.1.1
  rcases KP.ordinal_trichotomy_l k hp.1.1 ot with eq | lt | lt
  · exact outside (eq.symm ▸ tC)
  · exact outside (trC t tC ρ lt)
  · exact outside ((f.inject.2 ρ t t edge (h.fixed t lt)).symm ▸ tC)

end YesMetaZFC.SetTheory.InnerModel
