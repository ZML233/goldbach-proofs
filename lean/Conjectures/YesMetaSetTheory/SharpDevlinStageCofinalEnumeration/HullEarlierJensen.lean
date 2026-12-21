import Conjectures.YesMetaSetTheory.SharpMeasurablePureRealUniqueFromSources.HullExistence

/-! # Devlin 最小层论证使用的原语言层识别

用传递性、rudimentary 闭合与有证书的微层覆盖识别实际 Jensen 层。这个
有界公式在传递环境中绝对。由有限坐标定义的界因而可以确定一个更早的层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private noncomputable def sharp_jensen_level_body_m : Formula 1 1 :=
  .conj (Formula.isTransitive .newest) (.conj (rd_step_m .newest .newest)
    (Formula.forallMem .newest js_access_s.code.erase))

private theoremₛ sharp_jensen_level_closed_l : sharp_jensen_level_body_m.FreeClosed :=
  ⟨Formula.isTransitive_freeClosed _ rfl, rd_step_m_freeClosed _ _ rfl rfl,
    ⟨rfl, rfl⟩, js_access_s.code.closed⟩

private noncomputable def sharp_jensen_level_s : Delta0UnarySchema 0 where
  code := closedₛ[sharp_jensen_level_closed_l] sharp_jensen_level_body_m
  delta0 := deltaₛ .conj (Formula.isTransitive_delta0 _)
    (.conj (rd_step_delta_l ..) (.forallMem _ js_access_s.delta0))

private theoremₛ sharp_jensen_level_background_l (K : M.Models KPi) (ρ : Env M 0) (D : M.Domain) :
    sharp_jensen_level_s.toUnarySchema.denote ρ D ↔ ∃ β, J_d β D := by
  let k := (KPi.models_iff_l.mp K).1
  have shape : Formula.satisfies (ρ.push D) (rd_step_m .newest .newest) ↔ Rd_closed_d D := by
    refine (rd_step_sat_l k (ρ.push D) .newest .newest).trans ?_
    exact ⟨fun h j a b c ha hb hc t ht => (h t).mpr (Or.inr ⟨j, a, b, c, ha, hb, hc, ht⟩),
      fun h t => ⟨Or.inl, fun ht => ht.elim id (fun ⟨j, a, b, c, ha, hb, hc, v⟩ =>
        h j a b c ha hb hc t v)⟩⟩
  have read (tr : M.TransitiveSet D) (closed : Rd_closed_d D) (x : M.Domain) :
      Formula.satisfies ((ρ.push D).push x) js_access_s.code.erase ↔ Js_access_d D x :=
    (UnarySchema.denote_iff _ _ _).symm.trans (js_access_sat_l K closed tr ρ x)
  refine (UnarySchema.read_open sharp_jensen_level_body_m sharp_jensen_level_closed_l ρ D).trans ?_
  simp only [sharp_jensen_level_body_m, Formula.satisfies_conj_iff,
    Formula.satisfies_isTransitive_iff, Formula.satisfies_forallMem_iff, shape, Definitional.Term.eval_newest]
  constructor
  · rintro ⟨tr, closed, cover⟩
    exact jc_cut_l K closed tr (fun x hx => (read tr closed x).mp (cover x hx))
  · rintro ⟨β, ord, level⟩
    have tr := jh_value_transitive_l K level
    have closed := jh_value_closed_l K ord level
    exact ⟨tr, closed, fun x hx => (read tr closed x).mpr
      (js_rep_access_l K closed (jh_order_rep_l K ord level) x hx)⟩

variable {C : M.Domain} {hn : Nonempty {x // M.mem x C}}

private theoremₛ sharp_jensen_level_local_l (K : M.Models KPi) (tr : M.TransitiveSet C)
    (ρ : Env ((rt_model_l C hn)) 0) (D : ((rt_model_l C hn)).Domain) :
    sharp_jensen_level_s.toUnarySchema.denote ρ D ↔ ∃ β, J_d β D.val := by
  let η := image_env_l (M := (rt_model_l C hn)) (N := M) Subtype.val ρ
  have slots : (image_env_l (M := (rt_model_l C hn)) (N := M) Subtype.val (ρ.push D)).bound = (η.push D.val).bound :=
    funext (Fin.cases rfl (fun i => i.elim0))
  exact (UnarySchema.denote_iff _ ρ D).trans
    ((rt_model_delta_l tr hn sharp_jensen_level_s.delta0 (ρ.push D)).trans
      ((Formula.closed_env_l _ sharp_jensen_level_s.code.closed slots).trans
        ((UnarySchema.denote_iff _ η D.val).symm.trans (sharp_jensen_level_background_l K η D.val))))

/-- 在极限 Jensen 层内，从参数 `x` 唯一确定一个包含它的严格较早层。
    Jensen 序选择的值与其原公式图式一同返回。 -/
theoremₛ sharp_earlier_jensen_from_parameter_l (K : M.Models KPi) {α : M.Domain}
    (lim : M.IsLimitOrdinal α) (layer : Jh_value_d α C) (x : ((rt_model_l C hn)).Domain) :
    ∃ (D : ((rt_model_l C hn)).Domain) (β : M.Domain), M.mem β α ∧ Jh_value_d β D.val ∧ M.mem x.val D.val ∧
      ∃ ψ : UnarySchema 1, ∀ Y, ψ.denote ⟨fun _ => x, fun _ => x⟩ Y ↔ Y = D := by
  let k := (KPi.models_iff_l.mp K).1
  have tr := jh_value_transitive_l K layer
  let level := sharp_jensen_level_s.toUnarySchema
  let f : Formula 1 2 :=
    .conj (.mem (.bound 1) .newest) (pred_m level Fin.elim0 .newest)
  have closed : f.FreeClosed := ⟨⟨rfl, rfl⟩, pred_m_freeClosed level _ _ (fun i => i.elim0) rfl⟩
  let φ : UnarySchema 1 := { code := closedₛ[closed] f }
  let ρ : Env ((rt_model_l C hn)) 1 := ⟨fun _ => x, fun _ => x⟩
  have read (D : ((rt_model_l C hn)).Domain) : φ.denote ρ D ↔ M.mem x.val D.val ∧ ∃ β, J_d β D.val := by
    have memberRead : Formula.satisfies (ρ.push D) (.mem (.bound 1) .newest) ↔ M.mem x.val D.val :=
      Formula.satisfies_mem_iff (ρ.push D) (.bound 1) .newest
    have levelRead : Formula.satisfies (ρ.push D) (pred_m level Fin.elim0 .newest) ↔ ∃ β, J_d β D.val :=
      (pred_sat_l (rt_model_l C hn) level (ρ.push D) Fin.elim0 .newest).trans (sharp_jensen_level_local_l K tr _ D)
    exact (UnarySchema.read_open f closed ρ D).trans
      ((Formula.satisfies_conj_iff (ρ.push D) (.mem (.bound 1) .newest)
        (pred_m level Fin.elim0 .newest)).trans (and_congr memberRead levelRead))
  obtain_dep ⟨γ, γα, U, hU, xu⟩ := (jh_limit_l K lim layer x.val).mp x.property
  let W : ((rt_model_l C hn)).Domain := ⟨U, jh_value_mem_l K γα hU layer⟩
  obtain_dep ⟨D, witness, ψ, unique⟩ := sharp_jensen_least_l K lim.1 layer hn φ ρ
    ⟨W, (read W).mpr ⟨xu, γ, lim.1.mem γα, hU⟩⟩
  obtain_dep ⟨xd, β, oβ, hβ⟩ := (read D).mp witness
  have βα : M.mem β α := by
    rcases KP.ordinal_trichotomy_l k oβ lim.1 with eq | lt | gt
    · have hα : Jh_value_d α D.val :=
        Eq.mp (congrArg (fun i : M.Domain => Jh_value_d i D.val) eq) hβ
      have same : D.val = C := jh_value_unique_l K hα layer
      have selfMem : M.mem C C := Eq.mp (congrArg (fun U : M.Domain => M.mem U C) same) D.property
      exact (KP.mem_irrefl_d k C selfMem).elim
    · exact lt
    · have CD := jh_value_mem_l K gt layer hβ
      exact (KP.mem_irrefl_d k C (tr D.val D.property C CD)).elim
  exact ⟨D, β, βα, hβ, xd, ψ, unique⟩

/-- 后继 Jensen 层中的最大 Jensen 子层由无参数的原语言公式唯一确定。 -/
theoremₛ sharp_predecessor_jensen_fixed_l (K : M.Models KPi) {α β D : M.Domain}
    (ob : M.IsOrdinal β) (step : M.SuccessorOf α β)
    (layer : Jh_value_d α C) (old : Jh_value_d β D)
    {e : ((rt_model_l C hn)).Domain → ((rt_model_l C hn)).Domain} (elem : Pe_d e) :
    e ⟨D, jh_value_mem_l K step.predecessor_mem old layer⟩ =
      ⟨D, jh_value_mem_l K step.predecessor_mem old layer⟩ := by
  let k := (KPi.models_iff_l.mp K).1
  let d : ((rt_model_l C hn)).Domain := ⟨D, jh_value_mem_l K step.predecessor_mem old layer⟩
  have tr := jh_value_transitive_l K layer
  have classify (Y : ((rt_model_l C hn)).Domain) (recognized : ∃ γ, J_d γ Y.val) :
      Y = d ∨ M.mem Y.val D := by
    obtain ⟨γ, oγ, hγ⟩ := recognized
    have γα : M.mem γ α := by
      rcases KP.ordinal_trichotomy_l k oγ (KP.successor_isOrdinal k ob step) with eq | lt | gt
      · have hα : Jh_value_d α Y.val := by
          rw [← eq]
          exact hγ
        have same : Y.val = C := jh_value_unique_l K hα layer
        have selfMem : M.mem C C := Eq.mp (congrArg (fun U : M.Domain => M.mem U C) same) Y.property
        exact (KP.mem_irrefl_d k C selfMem).elim
      · exact lt
      · exact (KP.mem_irrefl_d k C (tr Y.val Y.property C (jh_value_mem_l K gt layer hγ))).elim
    rcases (step γ).mp γα with small | same
    · exact Or.inr (jh_value_mem_l K small hγ old)
    · have eq : γ = β := k.1.eq_of_same_members γ β same
      have hβ : Jh_value_d β Y.val := by
        rw [← eq]
        exact hγ
      exact Or.inl (Subtype.ext (jh_value_unique_l K hβ old))
  let level := sharp_jensen_level_s.toUnarySchema
  let tail : Formula 1 2 := .imp (pred_m level Fin.elim0 .newest) (.neg (.mem (.bound 1) .newest))
  let φ : Formula 1 1 := .conj (pred_m level Fin.elim0 .newest) (.forallE tail)
  have closed : φ.FreeClosed :=
    ⟨pred_m_freeClosed level _ _ (fun i => i.elim0) rfl,
      ⟨pred_m_freeClosed level _ _ (fun i => i.elim0) rfl, ⟨rfl, rfl⟩⟩⟩
  have levelRead {n : Nat} (η : Env ((rt_model_l C hn)) (n + 1)) :
      Formula.satisfies η (pred_m level Fin.elim0 .newest) ↔ ∃ γ, J_d γ (η.bound 0).val :=
    (pred_sat_l (rt_model_l C hn) level η Fin.elim0 .newest).trans (sharp_jensen_level_local_l K tr _ (η.bound 0))
  have read (η : Env ((rt_model_l C hn)) 1) : Formula.satisfies η φ ↔
      (∃ γ, J_d γ (η.bound 0).val) ∧
        ∀ Y : ((rt_model_l C hn)).Domain, (∃ γ, J_d γ Y.val) → ¬ M.mem (η.bound 0).val Y.val := by
    refine (Formula.satisfies_conj_iff η (pred_m level Fin.elim0 .newest) (.forallE tail)).trans
      (and_congr (levelRead η) ?_)
    refine (Formula.satisfies_forall_iff η tail).trans (forall_congr' fun Y => ?_)
    refine (Formula.satisfies_imp_iff (η.push Y) (pred_m level Fin.elim0 .newest)
      (.neg (.mem (.bound 1) .newest))).trans (imp_congr (levelRead (η.push Y)) ?_)
    exact (Formula.satisfies_neg_iff (η.push Y) (.mem (.bound 1) .newest)).trans
      (not_congr (Formula.satisfies_mem_iff (η.push Y) (.bound 1) .newest))
  have own : ∃ γ, J_d γ d.val := ⟨β, ob, old⟩
  have maximal (Y : ((rt_model_l C hn)).Domain) (recognized : ∃ γ, J_d γ Y.val) : ¬ M.mem d.val Y.val := by
    intro hdY
    rcases classify Y recognized with same | below
    · rw [same] at hdY
      exact KP.mem_irrefl_d k D hdY
    · exact KP.mem_irrefl_d k D (jh_value_transitive_l K old Y.val below D hdY)
  let ρ : Env ((rt_model_l C hn)) 1 := ⟨fun _ => d, fun _ => d⟩
  have hit : Formula.satisfies ρ φ := (read ρ).mpr ⟨own, maximal⟩
  have image := (read (image_env_l e ρ)).mp ((elem φ closed ρ).mp hit)
  rcases classify (e d) image.1 with same | below
  · exact same
  · exact (image.2 d own below).elim

end YesMetaZFC.SetTheory.InnerModel
