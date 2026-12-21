import Conjectures.YesMetaSetTheory.SharpNondomesticCountableTreeNoWfBranch.TopExtenderLimitActiveRead
import Conjectures.YesMetaSetTheory.SharpNondomesticCountableCofinalMovingLegsExplicit.TopExtenderLimitMeasure

/-! # 可数反射壳中的旧顶迭代活动边 -/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)

/-- 旧施加使用同一反射壳里的测度族和原坍塌超幂。 -/
noncomputable def nd_old_top_m : Formula 1 8 :=
  .conj (em_source_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3))
    (it_ultra_m (.bound 7) (.bound 6) (.bound 5) (.bound 3) (.bound 2) (.bound 1) .newest)

theoremₛ nd_old_top_closed_l : nd_old_top_m.FreeClosed := by
  simp -implicitDefEqProofs [nd_old_top_m, Definitional.Formula.FreeClosed]

/-- 将极限前的原坍塌超幂沿外层图读回为指定小边。旧操作列的原载荷同时
    保持临界点、支撑和测度图，两个模型码与箭头也由调用者指定。 -/
theoremₛ Nd_top_predicate_history_d.reflected_old_step_active_l
    {ω c₀ α T Q G E C i j c d f p H Rₕ b Jₕ Y Rᵧ y Jᵧ L V π cₛ dₛ fₛ pₛ}
    (h : Nd_top_predicate_history_d (ZFC.models_zf_l CM) ω c₀ α T Q G E C) (lim : M.IsLimitOrdinal α)
    (hj : M.mem j α) (succ : M.SuccessorOf j i)
    (ic : Rd_entry_d i c Q) (jd : Rd_entry_d j d Q) (edge : It_map_d G i j f) (ip : Rd_entry_d i p E)
    (sh : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω Jₕ H Rₕ) (sy : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω ω Jᵧ Y Rᵧ)
    (mh : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b H Rₕ) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) y Y Rᵧ) (outer : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω b y H Y π)
    (read : Fs_read_d ω L) (lv : Rd_entry_d L V π) (reflect : Lr_reflect_d nd_old_top_m V)
    (hc : M.mem cₛ L) (hd : M.mem dₛ L) (hf : M.mem fₛ L) (hp : M.mem pₛ L)
    (cc : Rd_entry_d cₛ c π) (dd : Rd_entry_d dₛ d π) (ff : Rd_entry_d fₛ f π) (pp : Rd_entry_d pₛ p π) :
    ∃ κₛ Λₛ Fₛ, It_payload_d pₛ κₛ Λₛ Fₛ ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κₛ Λₛ Fₛ cₛ dₛ fₛ ∧
      It_active_d (ZFC.models_zf_l CM) ω cₛ cₛ dₛ fₛ pₛ := by
  have hw := h.tree.omega
  have hi := lim.1.transitive j hj i succ.predecessor_mem
  obtain_dep ⟨κ, iκ⟩ := (h.criticals.1.2.2 i).mp hi
  obtain_dep ⟨X, R, mx, tx, _⟩ := h.stages i κ c iκ ic
  obtain_dep ⟨_, Λ, F, q, iq, payload, source, family, _, _, _, _, _, _, ultra⟩ :=
    h.top i j κ c d X R f succ iκ ic jd mx edge
  have qp := h.tree.move_function.2 i q p iq ip
  subst q
  have locality := h.limit_payload_owned_l (ZFC.models_zf_l CM) lim ic mx tx ip payload
  have owned := locality
  obtain_dep ⟨_, _, hΛ, hF, _⟩ := owned
  obtain_dep ⟨_, base⟩ := source.rebase_l source.omega_mem (fun _ hn => hn)
    (source.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) mx source.omega_mem source.below)
  obtain_dep ⟨κₛ, Λₛ, Fₛ, payloadₛ, πκ, πΛ, πF⟩ :=
    it_payload_pull_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my outer pp payload
  obtain_dep ⟨Xₛ, Rₛ, _, σ, mxₛ, smallBase, xx, restriction, map⟩ :=
    ep_set_source_pull_l (ZFC.models_zf_l CM) sh sy mh my outer cc mx base
  have fixed := outer.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my sh.omega_mem
  have lift {a a' : M.Domain} (aa : Rd_entry_d a a' π) (ha : M.mem a' X) : Rd_entry_d a a' σ :=
    (restriction.2 a a').mpr ⟨(outer.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM) hw mh my aa xx).mpr ha, aa⟩
  have localₛ := It_local_d.pull_l (ZFC.models_zf_l CM) hw mxₛ.1 mx.1 map (lift fixed source.omega_mem)
    (lift πκ source.cardinal_mem) (lift πΛ hΛ) (lift πF hF) locality
  have ordinal := (localₛ.ordinals_l (ZF.modelsKP (ZFC.models_zf_l CM)) smallBase.transitive ⟨cₛ, mxₛ⟩).1
  obtain_dep ⟨_, hasκ, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ⟨cₛ, mxₛ⟩).mp localₛ
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  obtain_dep ⟨_, small⟩ := smallBase.rebase_l hasκ (ordinal.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l (ZFC.models_zf_l CM) hw smallBase.transitive mxₛ smallBase.theory hasκ ordinal)
  have coherentₛ := localₛ.coherent_l (ZFC.models_zf_l CM) (small.read_source_l (ZFC.models_zf_l CM)) ⟨cₛ, mxₛ⟩
  obtain_dep ⟨r, pr, inner⟩ := payloadₛ
  have outerCoordinates := pr.mem_l M read.transitive hp
  have innerCoordinates := inner.mem_l M read.transitive outerCoordinates.2
  have sourceCoordinates := mxₛ.1.1.mem_l M read.transitive hc
  let nl : Nonempty {x // M.mem x L} := ⟨⟨ω, read.omega_mem⟩⟩
  let parameters : Fin 8 → {v : (rt_model_l L nl).Domain × M.Domain // Rd_entry_d v.1.val v.2 π} :=
    fun index =>
      [⟨(⟨fₛ, hf⟩, f), ff⟩, ⟨(⟨dₛ, hd⟩, d), dd⟩, ⟨(⟨cₛ, hc⟩, c), cc⟩,
       ⟨(⟨Fₛ, innerCoordinates.2⟩, F), πF⟩, ⟨(⟨Xₛ, sourceCoordinates.1⟩, X), xx⟩,
       ⟨(⟨Λₛ, innerCoordinates.1⟩, Λ), πΛ⟩, ⟨(⟨κₛ, outerCoordinates.1⟩, κ), πκ⟩,
       ⟨(⟨ω, read.omega_mem⟩, ω), fixed⟩].get index
  let ρ : Env (rt_model_l L nl) 8 := ⟨fun index => (parameters index).val.1, fun _ => ⟨ω, read.omega_mem⟩⟩
  let η : Env M 8 := ⟨fun index => (parameters index).val.2, fun _ => ω⟩
  have big : Formula.satisfies η nd_old_top_m := by
    simp only [nd_old_top_m, Formula.satisfies_conj_iff, em_source_sat_l (ZFC.models_zf_l CM).1, it_ultra_sat_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (ZFC.models_zf_l CM).1]
    exact ⟨family, ultra⟩
  have smallTruth := (outer.reflected_l (ZFC.models_zf_l CM) hw sh.transitive sy.transitive mh my read.transitive nl lv
    nd_old_top_m nd_old_top_closed_l reflect ρ η (fun index => (parameters index).property)).mpr big
  simp only [nd_old_top_m, Formula.satisfies_conj_iff] at smallTruth
  have ext := rt_model_ext_l (ZFC.models_zf_l CM).1 read.transitive nl
  have familyₛ : Em_source_d ω κₛ Λₛ Xₛ Fₛ :=
    read.measure_family_read_l (ZFC.models_zf_l CM) nl (ρ.bound 7) (ρ.bound 6) (ρ.bound 5) (ρ.bound 4) (ρ.bound 3)
      rfl ((em_source_sat_l ext ρ ..).mp smallTruth.1)
  have ultraₛ : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κₛ Λₛ Fₛ cₛ dₛ fₛ :=
    it_ultra_read_l CM read nl ρ (.bound 7) (.bound 6) (.bound 5) (.bound 3) (.bound 2) (.bound 1) .newest
      rfl small mxₛ familyₛ coherentₛ smallTruth.2
  obtain_dep ⟨p₀, pay₀, active⟩ := ultraₛ.active_l (ZFC.models_zf_l CM) (small.read_source_l (ZFC.models_zf_l CM)) mxₛ small.theory small mxₛ
    localₛ (fun _ _ _ _ _ _ => Iff.rfl) familyₛ coherentₛ
  obtain_dep ⟨r₀, p₀r, r₀f⟩ := pay₀
  have er := kpair_unique_l M (ZFC.models_zf_l CM).1 r₀f inner
  have ep := kpair_unique_l M (ZFC.models_zf_l CM).1 (er ▸ p₀r) pr
  exact ⟨κₛ, Λₛ, Fₛ, ⟨r, pr, inner⟩, ultraₛ, ep ▸ active⟩

end YesMetaZFC.SetTheory.LargeCardinal
