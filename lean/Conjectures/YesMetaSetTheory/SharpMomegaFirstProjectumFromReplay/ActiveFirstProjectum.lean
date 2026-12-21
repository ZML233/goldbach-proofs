import Conjectures.YesMetaSetTheory.SharpMomegaFirstProjectumFromReplay.ActiveHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNaturalCode
import Conjectures.YesMetaSetTheory.SharpMomegaFirstProjectumFromReplay.PredicateWitnessCuts
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalSubstitution
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 主动壳的自然数程序与第一投影

把内部有限自然数程序压成单个内部自然数。在坍塌壳上，用程序的输出
定义对角子集。每个壳内实数只需有一个唯一指向它的程序。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)

/-- 在逐个主动截面成集时，以同一个有界矩阵核验实际主动壳见证表的正输出。 -/
theoremₛ sharp4MOmega_positive_witness_row_l
    {ω E α X A c R zero W C T S G p x : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (zeroX : M.mem zero X)
    (amen : ∀ U, M.mem U X → M.TransitiveSet U → ∀ D, Ra_cut_d A U D → M.mem D X)
    (codes : ∀ a, M.mem a C ↔ ∃ n F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (labels : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T C ω) (params : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X S)
    (table : ∀ p x, Rd_entry_d p x G ↔ Ra_s1_select_d (kp_pair_l (ZF.modelsKP Z)) ω c X zero W T S p x)
    (entry : Rd_entry_d p x G) :
    ∃ t s a i, KPair_d M p t s ∧ KPair_d M t a i ∧
      (∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) ∧
      ∃ U D Q V : {y // M.mem y X}, Ra_cut_d A U.val D.val ∧
        Ra_swc_d (ZF.modelsKP Z) x U.val D.val Q.val V.val zero a i s := by
  obtain_dep ⟨xX, t, tT, s, sS, a, i, tag, key, yes, _⟩ := (table p x).mp entry
  obtain_dep ⟨a', aC, i', iw, key'⟩ := (labels t).mp tT
  obtain ⟨sameFormula, sameIndex⟩ := kpair_injective_l M key' key
  subst a'
  subst i'
  obtain_dep ⟨n, F, r, ha⟩ := (codes a).mp aC
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) source
  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1
  obtain_dep ⟨w, hw', nat⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  have nX : M.MemberSubset ω X := fun v vw =>
    ja_natural_mem_l Z source zeroX ((nat v).mp ((hw'.eq_l Z.1 hw).symm ▸ vw))
  have aX := rd_sformula_mem_l Z hw cl nX ha.1
  obtain_dep ⟨U, D, Q, V, cert⟩ := (ja_s1_witness_cert_of_cuts_l Z hw oa source hs amen ha aX zeroX iw xX).mp yes
  exact ⟨t, s, a, i, tag, key, (params s).mp sS, U, D, Q, V, cert⟩

include Z in
private theoremₛ rd_omega_cut_subset_mem_l {ω B n D : M.Domain} (hw : M.IsOmega ω)
    (cl : Rd_closed_d B) (nat : M.MemberSubset ω B) (nw : M.mem n ω)
    (sub : M.MemberSubset D n) : M.mem D B := by
  obtain_dep ⟨e, _, ew⟩ := hw.1.1
  have hfin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω n := ⟨n, nw, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (fun _ h => h)⟩
  exact rd_finite_mem_l Z hw cl (nat e ew) (ZF.finite_subset_l (kp_pair_l (ZF.modelsKP Z)) Z hfin sub)
    (fun x hx => nat x (hw.transitive (ZF.modelsKP Z) n nw x (sub x hx)))

/-- 若每个层内实数有一个单值的自然数名字，则对角子集见证第一投影。 -/
theoremₛ spred_projectum_at_omega_of_names_l {ω c B D R : M.Domain}
    (hw : M.IsOmega ω) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (tr : M.TransitiveSet B)
    (cl : Rd_closed_d B) (nat : M.MemberSubset ω B)
    {d} {p : Formula 1 (d + 2)} (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (names : ∀ x : {v // M.mem v B}, M.MemberSubset x.val ω →
      ∃ z : {v // M.mem v B}, M.mem z.val ω ∧ Formula.satisfies ((η.push z).push x) p ∧
        ∀ y : {v // M.mem v B}, Formula.satisfies ((η.push z).push y) p → y = x) :
    ∃ E, ¬ M.mem E B ∧ Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c B ω E ∧ Ra_pr1_d (ZF.modelsKP Z) ω c B ω := by
  classical
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1
  obtain_dep ⟨e, _, ew⟩ := hw.1.1
  let guard : Formula 1 (d + 2) := .neg (.mem (.bound 1) .newest)
  have dg : guard.IsDelta0 := .neg (.mem ..)
  have cg : guard.FreeClosed := ⟨rfl, rfl⟩
  obtain ⟨q, hq, cq, read⟩ :=
    pr_s1_guard_l (.pure dg) (pr_base_closed_l guard cg) hp cp
  obtain_dep ⟨a, n, F, r, i, b, s, ha, iw, bw, fs, run⟩ :=
    pr_s1_query_l Z hw hs tr (fun _ h => h) (nat e ew) (.existsE hq) cq η
      (fun j => (η.bound j).property)
  have row (z x : N.Domain) : Formula.satisfies ((η.push z).push x) q ↔
      ¬ M.mem z.val x.val ∧ Formula.satisfies ((η.push z).push x) p := by
    refine (read ((η.push z).push x)).trans (and_congr ?_ Iff.rfl)
    rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hs tr _ _ dg]
    simp only [guard, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, pr_eval_l] <;> rfl
  have test (z : N.Domain) : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c B e a i s z.val ↔
      ∃ x : N.Domain, ¬ M.mem z.val x.val ∧ Formula.satisfies ((η.push z).push x) p :=
    (run z).trans ((Formula.satisfies_exists_iff ..).trans (exists_congr (row z)))
  obtainₛ E, marks := ⟪z ∈ ω | Ssk_wit_d(ω, c, B, e, a, i, s, z)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have subE : M.MemberSubset E ω := fun z hz => ((marks z).mp hz).1
  have missing : ¬ M.mem E B := by
    intro eB
    let x : N.Domain := ⟨E, eB⟩
    obtain ⟨z, zw, zx, unique⟩ := names x subE
    have diag : M.mem z.val E ↔ ¬ M.mem z.val E := by
      refine ((marks z.val).trans (and_iff_right zw)).trans ((test z).trans ⟨?_, ?_⟩)
      · rintro ⟨y, no, zy⟩
        have eq := unique y zy
        change ¬ M.mem z.val x.val
        simpa only [eq] using no
      · intro no
        exact ⟨x, no, zx⟩
    by_cases hit : M.mem z.val E
    · exact diag.mp hit hit
    · exact hit (diag.mpr hit)
  have defE : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c B ω E :=
    ⟨a, n, F, r, b, s, e, i, ha, bw, fs, nat e ew, iw, marks⟩
  obtain_dep ⟨ρ, hρ, _⟩ := ra_pr1_exists_l Z hw hs tr
  have eq : ρ = ω := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) hρ.1 (hw.isOrdinal (ZF.modelsKP Z)) with eq | low | high
    · exact eq
    · obtain_dep ⟨Q, no, defQ⟩ := hρ.2.1
      obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, readQ⟩ := defQ
      exact (no (rd_omega_cut_subset_mem_l Z hw cl nat low
        (fun x hx => ((readQ x).mp hx).1))).elim
    · exact (hρ.2.2 ω high ⟨E, missing, defE⟩).elim
  exact ⟨E, missing, defE, eq ▸ hρ⟩

/-- 在传递且 rudimentary 闭合的载体内，把有限自然数程序的求值编译成
单个自然数输入的 Σ₁ 式。解码沿用原折叠历史及其有限方块证书。 -/
theoremₛ spred_natural_program_code_l {ω c B D R : M.Domain} (hw : M.IsOmega ω)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c B D R) (tr : M.TransitiveSet B) (cl : Rd_closed_d B)
    (nat : M.MemberSubset ω B)
    {d} {p : Formula 1 (d + 2)} (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d) :
    ∃ q : Formula 1 (d + 2), Pr_sigma1_d q ∧ q.FreeClosed ∧
      ∀ z x : {v // M.mem v B}, Formula.satisfies ((η.push z).push x) q ↔
        ∃ S : {v // M.mem v B}, Oc_seq_d (kp_pair_l (ZF.modelsKP Z)) ω S.val z.val ∧
          (∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) S.val n ω) ∧
          Formula.satisfies ((η.push S).push x) p := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1
  let matrix : Formula 1 ((d + 2) + 6) :=
    oc_nat_seq_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest (.bound 5) (.bound 7)
  let arg : Fin (d + 2) → Term ((d + 2) + 6) :=
    fun j => .bound (Fin.cases 6 (Fin.cases 5
      (fun i : Fin d => ⟨6 + i.succ.succ.val, by
        have hi := i.isLt
        omega⟩)) j)
  have dm : matrix.IsDelta0 := oc_nat_seq_delta_l ..
  have cm : matrix.FreeClosed := by
    dsimp only [matrix]
    balance [oc_nat_seq_m_freeClosed, Eq.refl]
  obtain_dep ⟨q, hq, cq, read⟩ := pr_s1_guard_l (.pure dm) (pr_base_closed_l matrix cm)
    (hp.bind_l arg) ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) p).mpr cp)
  refine ⟨rt_exists_m 6 q, .existsE (.existsE (.existsE (.existsE (.existsE (.existsE hq))))),
    (rt_exists_closed_l q).mpr cq, fun z x => ?_⟩
  let σ (v : Fin 6 → N.Domain) := rt_push_d ((η.push z).push x) 6 v
  have row (v : Fin 6 → N.Domain) : Formula.satisfies (σ v) q ↔
      Oc_nat_seq_d (v 4).val (v 3).val (v 2).val (v 1).val (v 0).val (v 5).val z.val ∧
        Formula.satisfies ((η.push (v 5)).push x) p := by
    refine (read (σ v)).trans (and_congr ?_ ?_)
    · rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hs tr _ _ dm]
      dsimp only [matrix]
      rw [oc_nat_seq_sat_l (ZF.modelsKP Z)] <;> rfl
    · rw [Formula.satisfies_bind]
      apply Formula.closed_env_l p cp
      funext j
      refine Fin.cases ?_ (Fin.cases ?_ (fun i => ?_)) j
      · exact rt_push_old_l ((η.push z).push x) v 0
      · exact rt_push_new_l ((η.push z).push x) v (5 : Fin 6)
      · exact rt_push_old_l ((η.push z).push x) v i.succ.succ
  change Formula.satisfies ((η.push z).push x) (rt_exists_m 6 q) ↔ _
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨cert, sat⟩ := (row v).mp h
    obtain_dep ⟨ω', hw', natMem⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
    have tw : M.mem (v 4).val ω := hw'.eq_l Z.1 hw ▸ (natMem _).mpr cert.1
    obtain_dep ⟨n, nt, _, _, _, fn, _⟩ := cert.2.2
    exact ⟨v 5, (cert.sound_l Z hw).1,
      ⟨n, hw.transitive (ZF.modelsKP Z) _ tw n nt, (fn0_function_l (ZF.modelsKP Z) fn).mono_target_l (kp_pair_l (ZF.modelsKP Z))
        (hw.transitive (ZF.modelsKP Z) _ tw)⟩, sat⟩
  · rintro ⟨S, code, ⟨n, nw, fs⟩, sat⟩
    obtain_dep ⟨t, X, θ, P, H, tw, cert⟩ := code.finite_certificate_l Z hw fs nw
    obtain ⟨xB, θB, pB⟩ := rd_nat_square_mem_l Z hw tr cl nat tw cert.2.1
    have hB : M.mem H B := by
      obtain_dep ⟨_, _, m, mt, _, _, fh, _⟩ := cert.2.2
      exact rd_finite_seq_mem_l Z hw cl S.property (hw.transitive (ZF.modelsKP Z) t tw m mt)
        ((fn0_function_l (ZF.modelsKP Z) fh).mono_target_l (kp_pair_l (ZF.modelsKP Z)) (fun y yt => nat y (hw.transitive (ZF.modelsKP Z) t tw y yt)))
    let v : Fin 6 → N.Domain :=
      fun j => [⟨H, hB⟩, ⟨P, pB⟩, ⟨θ, θB⟩, ⟨X, xB⟩, ⟨t, nat t tw⟩, S].get j
    exact ⟨v, (row v).mpr ⟨cert, sat⟩⟩

include Z in
private theoremₛ spred_s1_rud_pullback_l {B D X A j : M.Domain}
    (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j) (tb : M.TransitiveSet B) (tx : M.TransitiveSet X)
    (cl : Rd_closed_d X) : Rd_closed_d B := by
  obtain_dep ⟨c, R, d, S, hs, ht, hj⟩ := emb
  let fn := hj.inject.1
  intro r a b c' ha hb hc v val
  obtain_dep ⟨a', ha', ea⟩ := fn.2.2 a ha
  obtain_dep ⟨b', hb', eb⟩ := fn.2.2 b hb
  obtain_dep ⟨z', hz', ez⟩ := fn.2.2 c' hc
  let ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 3 :=
    ⟨Fin.cases ⟨a, ha⟩ (Fin.cases ⟨b, hb⟩ (fun _ => ⟨c', hc⟩)), fun _ => ⟨a, ha⟩⟩
  let η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) ht.1.2.1) 3 :=
    ⟨Fin.cases ⟨a', ha'⟩ (Fin.cases ⟨b', hb'⟩ (fun _ => ⟨z', hz'⟩)), fun _ => ⟨a', ha'⟩⟩
  let φ := jc_rud_s r
  have read (s : Env M 3) x : φ.toUnarySchema.denote s x ↔
      Rd_fun_d r (s.bound 0) (s.bound 1) (s.bound 2) x := by
    simp only [schema_read, φ, jc_rud_s, rd_graph_sat_l (ZF.modelsKP Z)] <;> rfl
  obtain_dep ⟨w, wX, result⟩ := cl.exists_l (ZF.modelsKP Z) r ha' hb' hz'
  have preserves := hj.source (.existsE (pr_base_m φ.code.erase))
    (pr_base_closed_l _ φ.code.closed) (.existsE (.bounded (.pure φ.delta0)))
    ρ η (Fin.cases ea (Fin.cases eb (fun _ => ez)))
  have hit := (pr_exists_base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) ht tx η φ).mpr ⟨w, wX,
    (read (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := ht) η) w).mpr result⟩
  obtain_dep ⟨u, uB, hu⟩ := (pr_exists_base_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) hs tb ρ φ).mp (preserves.mpr hit)
  exact rd_fun_unique_l Z.1 ((read (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := hs) ρ) u).mp hu) val ▸ uB

/-- 在 `sharp4MOmega_active_hull_l` 的实际逆坍塌上搬运同一个 Σ₁ 程序式。
只需在原主动层读出名字，而单值性只需在逆坍塌的像上成立。 -/
theoremₛ sharp4MOmega_active_hull_projectum_of_program_l
    {ω E α X A c R H B D j : M.Domain} (hw : M.IsOmega ω)
    (oa : M.IsOrdinal α) (source : Ja_value_d E α X) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (tb : M.TransitiveSet B) (emb : Spred_s1_emb_d (kp_pair_l (ZF.modelsKP Z)) B D X A j)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) j B H)
    (fixed : ∀ n, M.mem n ω → M.PairMember (kp_pair_l (ZF.modelsKP Z)) n n j)
    {d} {p : Formula 1 (d + 2)} (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (inside : ∀ i, M.mem (η.bound i).val H)
    (replay : ∀ x : {v // M.mem v X}, M.mem x.val H →
      ∃ S : {v // M.mem v X},
        (∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) S.val n ω) ∧
        Formula.satisfies ((η.push S).push x) p ∧
        ∀ y : {v // M.mem v X}, M.mem y.val H →
          Formula.satisfies ((η.push S).push y) p → y = x) :
    ∃ c' R' Q, Spred_d (kp_pair_l (ZF.modelsKP Z)) c' B D R' ∧ ¬ M.mem Q B ∧
      Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c' B ω Q ∧ Ra_pr1_d (ZF.modelsKP Z) ω c' B ω := by
  classical
  let K := ZF.models_kpi_l Z
  have tx := ja_value_trans_l K source
  have cl := (ja_value_closed_l K oa source).1
  have bClosed := spred_s1_rud_pullback_l Z emb tb tx cl
  obtain_dep ⟨c', R', c₀, R₀, hb, hx, hj⟩ := emb
  obtain ⟨sameCode, sameRel⟩ := spred_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hx hs
  subst c₀
  subst R₀
  let NX := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1
  let NB := smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R') hb.1.2.1
  have natX : M.MemberSubset ω X := fun n hn => hj.inject.1.output_mem_of_pairMember (fixed n hn)
  have natB : M.MemberSubset ω B := fun n hn => hj.inject.1.input_mem_of_pairMember (fixed n hn)
  obtain_dep ⟨q, hq, cq, read⟩ := spred_natural_program_code_l Z hw hs tx cl natX hp cp η
  have named (x : NX.Domain) (xH : M.mem x.val H) : ∃ z : NX.Domain,
      M.mem z.val ω ∧ Formula.satisfies ((η.push z).push x) q ∧
        ∀ y : NX.Domain, M.mem y.val H → Formula.satisfies ((η.push z).push y) q → y = x := by
    obtain ⟨S, ⟨n, nw, fn⟩, sat, unique⟩ := replay x xH
    have ord : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP Z)) S.val n :=
      ⟨⟨(hw.isOrdinal (ZF.modelsKP Z)).mem nw, fn.1, fn.2.1⟩, fun _ _ a ha =>
        (hw.isOrdinal (ZF.modelsKP Z)).mem (fn.output_mem_of_pairMember ha)⟩
    obtain_dep ⟨z, code⟩ := oc_seq_exists_l (kp_pair_l (ZF.modelsKP Z)) Z nw ord
    have zw := oc_seq_natural_l (kp_pair_l (ZF.modelsKP Z)) Z hw fn code
    let z' : NX.Domain := ⟨z, natX z zw⟩
    refine ⟨z', zw, (read z' x).mpr ⟨S, code, ⟨n, nw, fn⟩, sat⟩, fun y yH yes => ?_⟩
    obtain ⟨T, code', _, yt⟩ := (read z' y).mp yes
    have eq : S = T := Subtype.ext (oc_seq_injective_l (kp_pair_l (ZF.modelsKP Z)) Z hw code code')
    exact unique y yH (eq.symm ▸ yt)
  obtain_dep ⟨e, _, ew⟩ := hw.1.1
  have arg i := bij.2 (η.bound i).val (inside i)
  let ρ : Env NB d := ⟨fun i => ⟨Classical.choose (arg i), (Classical.choose_spec (arg i)).1⟩,
    fun _ => ⟨e, natB e ew⟩⟩
  have graph i : M.PairMember (kp_pair_l (ZF.modelsKP Z)) (ρ.bound i).val (η.bound i).val j := (Classical.choose_spec (arg i)).2
  have preserving (z : NX.Domain) (zw : M.mem z.val ω) (x : NB.Domain) (y : NX.Domain)
      (xy : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x.val y.val j) :
      Formula.satisfies ((ρ.push ⟨z.val, natB z.val zw⟩).push x) q ↔
        Formula.satisfies ((η.push z).push y) q :=
    hj.source q cq hq _ _ (Fin.cases xy (Fin.cases (fixed _ zw) graph))
  obtain_dep ⟨Q, missing, defQ, proj⟩ := spred_projectum_at_omega_of_names_l Z hw hb tb
    bClosed natB hq cq ρ (by
      intro x _
      obtain_dep ⟨u, uH, xu⟩ := bij.1.1.2.2 x.val x.property
      let y : NX.Domain := ⟨u, hj.inject.1.output_mem_of_pairMember xu⟩
      obtain ⟨z, zw, sat, unique⟩ := named y uH
      refine ⟨⟨z.val, natB z.val zw⟩, zw, (preserving z zw x y xu).mpr sat, ?_⟩
      intro x' sat'
      obtain_dep ⟨v, vH, xv⟩ := bij.1.1.2.2 x'.val x'.property
      let y' : NX.Domain := ⟨v, hj.inject.1.output_mem_of_pairMember xv⟩
      have eq := congrArg Subtype.val (unique y' vH ((preserving z zw x' y' xv).mp sat'))
      have aligned : M.PairMember (kp_pair_l (ZF.modelsKP Z)) x'.val u j :=
        Eq.mp (congrArg (fun b : M.Domain => M.PairMember (kp_pair_l (ZF.modelsKP Z)) x'.val b j) eq) xv
      exact Subtype.ext (hj.inject.2 x'.val x.val u aligned xu))
  exact ⟨c', R', Q, hb, missing, defQ, proj⟩

end YesMetaZFC.SetTheory.InnerModel
