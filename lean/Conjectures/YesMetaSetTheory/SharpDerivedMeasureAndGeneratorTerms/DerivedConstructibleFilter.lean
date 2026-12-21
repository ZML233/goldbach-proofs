import YesMetaZFC.Model.SetTheory.ProjectEmbedding
import YesMetaZFC.SetTheory.Definitional.Project.Predicate
import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.SetTheory.InnerModel.Jensen.ZF.Model

/-! # Devlin V.4.4 的派生相对超滤

在背景模型中，沿原嵌入的实际集合图从 L 的临界点幂集中分离测度。
超滤律只量化这一个内部幂集；原图给出在临界点处的成员判据。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project FilterZF
universe u
variable {S N : Structure.{u}} {e : S.Domain → N.Domain}

/-- 分离方程沿原初等嵌入搬运，量词读取目标中实际出现的全部成员。 -/
theoremₛ sharp_separation_image_l (elem : Pe_d e) {n : Nat} (ψ : UnarySchema n)
    (ρ : Env S n) {D A : S.Domain}
    (spec : ∀ x, S.mem x A ↔ S.mem x D ∧ ψ.denote ρ x) :
    ∀ x, N.mem x (e A) ↔ N.mem x (e D) ∧ ψ.denote (image_env_l e ρ) x := by
  let args (i : Fin n) : Term (n+3) := .bound i.succ.succ.succ
  let φ : Formula 1 (n+2) := .forallE (.iff (.mem .newest (.bound 1))
    (.conj (.mem .newest (.bound 2)) (pred_m ψ args .newest)))
  have closed : φ.FreeClosed :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, pred_m_freeClosed ψ args _ (fun _ => rfl) rfl⟩
  have read {T : Structure.{u}} (η : Env T n) (d a : T.Domain) :
      Formula.satisfies ((η.push d).push a) φ ↔
        ∀ x, T.mem x a ↔ T.mem x d ∧ ψ.denote η x := by
    change Formula.satisfies ((η.push d).push a) (.forallE _) ↔ _
    rw [Formula.satisfies_forall_iff]
    refine forall_congr' fun x => ?_
    rw [Formula.satisfies_iff_iff, Formula.satisfies_conj_iff]
    exact iff_congr (Formula.satisfies_mem_iff _ .newest (.bound 1))
      (and_congr (Formula.satisfies_mem_iff _ .newest (.bound 2))
        (pred_sat_l T ψ _ args .newest))
  have h := (elem φ closed ((ρ.push D).push A)).mp ((read ρ D A).mpr spec)
  rw [image_env_push_l, image_env_push_l] at h
  exact (read (image_env_l e ρ) (e D) (e A)).mp h

private theoremₛ sharp_derived_subset_image_l (elem : Pe_d e) {a b : S.Domain}
    (sub : S.MemberSubset a b) : N.MemberSubset (e a) (e b) := by
  let ρ : Env S 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  let φ : Formula 1 2 := Formula.subset .newest (.bound 1)
  have closed : φ.FreeClosed := (Formula.subset_freeClosed_iff _ _).mpr ⟨rfl, rfl⟩
  exact (Formula.satisfies_subset_iff (image_env_l e ρ) .newest (.bound 1)).mp
    ((elem φ closed ρ).mp ((Formula.satisfies_subset_iff ρ .newest (.bound 1)).mpr sub))

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一个临界点、原初等嵌入、(l_model_l (ZF.models_kpi_l Z)) 的幂集以及背景中的派生测度。 -/
structure SharpDerivedLMeasure_m (j : (l_model_l (ZF.models_kpi_l Z)).Domain → (l_model_l (ZF.models_kpi_l Z)).Domain) (κ : (l_model_l (ZF.models_kpi_l Z)).Domain) where
  elementary : Pe_d j
  critical_ordinal : M.IsOrdinal κ.val
  critical_move : (l_model_l (ZF.models_kpi_l Z)).mem κ (j κ)
  critical_fixed : ∀ x, (l_model_l (ZF.models_kpi_l Z)).mem x κ → j x = x
  power : (l_model_l (ZF.models_kpi_l Z)).Domain
  power_spec : (l_model_l (ZF.models_kpi_l Z)).IsPowerSetOf power κ
  measure : M.Domain
  admissible : M.MemberSubset measure power.val
  read : ∀ A : (l_model_l (ZF.models_kpi_l Z)).Domain, M.mem A.val measure ↔ (l_model_l (ZF.models_kpi_l Z)).mem A power ∧ (l_model_l (ZF.models_kpi_l Z)).mem κ (j A)

variable {Z} {j : (l_model_l (ZF.models_kpi_l Z)).Domain → (l_model_l (ZF.models_kpi_l Z)).Domain} {κ : (l_model_l (ZF.models_kpi_l Z)).Domain}

namespace SharpDerivedLMeasure_m

theoremₛ mem_iff_l (d : SharpDerivedLMeasure_m Z j κ) {A : (l_model_l (ZF.models_kpi_l Z)).Domain}
    (sub : (l_model_l (ZF.models_kpi_l Z)).MemberSubset A κ) : M.mem A.val d.measure ↔ (l_model_l (ZF.models_kpi_l Z)).mem κ (j A) :=
  (d.read A).trans (and_iff_right ((d.power_spec A).mpr sub))

/-- 用 (l_model_l (ZF.models_kpi_l Z)) 中的差集和交集把 (l_model_l (ZF.models_kpi_l Z)) 的幂集解释为背景中的实际集合代数。 -/
private theoremₛ field_l (d : SharpDerivedLMeasure_m Z j κ) : Field_d κ.val d.power.val := by
  let cast (A : M.Domain) (hA : M.mem A d.power.val) : (l_model_l (ZF.models_kpi_l Z)).Domain :=
    ⟨A, l_transitive_l (ZF.models_kpi_l Z) d.power.property hA⟩
  have f : Field_d κ d.power := field_power_l (l_model_kp_l (ZF.models_kpi_l Z)) d.power_spec
  refine ⟨?_, f.top, ?_, ?_⟩
  · intro A hA x hx
    exact f.bounds (cast A hA) hA ⟨x, l_transitive_l (ZF.models_kpi_l Z) (cast A hA).property hx⟩ hx
  · intro A hA
    obtain ⟨C, hC, spec⟩ := f.diff (cast A hA) hA
    exact ⟨C.val, hC, fun x =>
      ⟨fun hx => (spec ⟨x, l_transitive_l (ZF.models_kpi_l Z) C.property hx⟩).mp hx,
        fun hx => (spec ⟨x, l_transitive_l (ZF.models_kpi_l Z) κ.property hx.1⟩).mpr hx⟩⟩
  · intro A B hA hB
    obtain ⟨C, hC, spec⟩ := f.inter (cast A hA) (cast B hB) hA hB
    exact ⟨C.val, hC, fun x =>
      ⟨fun hx => (spec ⟨x, l_transitive_l (ZF.models_kpi_l Z) C.property hx⟩).mp hx,
        fun hx => (spec ⟨x, l_transitive_l (ZF.models_kpi_l Z) (cast A hA).property hx.1⟩).mpr hx⟩⟩

/-- 4.4(ii)，两个大集的实际交仍然属于背景测度。 -/
theoremₛ inter_l (d : SharpDerivedLMeasure_m Z j κ) {A B : M.Domain}
    (ha : M.mem A d.measure) (hb : M.mem B d.measure) :
    ∃ C, M.mem C d.measure ∧ ∀ x, M.mem x C ↔ M.mem x A ∧ M.mem x B := by
  let cast (A : M.Domain) (hA : M.mem A d.power.val) : (l_model_l (ZF.models_kpi_l Z)).Domain :=
    ⟨A, l_transitive_l (ZF.models_kpi_l Z) d.power.property hA⟩
  let env (B : (l_model_l (ZF.models_kpi_l Z)).Domain) : Env (l_model_l (ZF.models_kpi_l Z)) 1 := ⟨fun _ => B, fun _ => B⟩
  let a := cast A (d.admissible A ha)
  let b := cast B (d.admissible B hb)
  obtain ⟨C, hc, spec⟩ := d.field_l.inter A B (d.admissible A ha) (d.admissible B hb)
  let c := cast C hc
  let ψ : UnarySchema 1 := ⟨closedₛ .mem .newest (.bound 1)⟩
  have read (v x : (l_model_l (ZF.models_kpi_l Z)).Domain) : ψ.denote (env v) x ↔ (l_model_l (ZF.models_kpi_l Z)).mem x v :=
    (UnarySchema.denote_iff ψ (env v) x).trans (Formula.satisfies_mem_iff _ .newest (.bound 1))
  have cut (x : (l_model_l (ZF.models_kpi_l Z)).Domain) : (l_model_l (ZF.models_kpi_l Z)).mem x c ↔ (l_model_l (ZF.models_kpi_l Z)).mem x a ∧ ψ.denote (env b) x :=
    (spec x.val).trans (and_congr Iff.rfl (read b x).symm)
  have moved := sharp_separation_image_l d.elementary ψ (env b) cut κ
  have both : (l_model_l (ZF.models_kpi_l Z)).mem κ (j c) := moved.mpr
    ⟨((d.read a).mp ha).2, (read (j b) κ).mpr ((d.read b).mp hb).2⟩
  exact ⟨C, (d.read c).mpr ⟨hc, both⟩, spec⟩

/-- 4.4(i–iv)，给出背景真滤子条件和 (l_model_l (ZF.models_kpi_l Z)) 内部的补集二择。 -/
theoremₛ ultra_l (d : SharpDerivedLMeasure_m Z j κ) : Rel_ultra_d κ.val d.power.val d.measure := by
  let cast (A : M.Domain) (hA : M.mem A d.power.val) : (l_model_l (ZF.models_kpi_l Z)).Domain :=
    ⟨A, l_transitive_l (ZF.models_kpi_l Z) d.power.property hA⟩
  let env (B : (l_model_l (ZF.models_kpi_l Z)).Domain) : Env (l_model_l (ZF.models_kpi_l Z)) 1 := ⟨fun _ => B, fun _ => B⟩
  have top : M.mem κ.val d.measure := (d.read κ).mpr ⟨d.field_l.top, d.critical_move⟩
  have meet A B (ha : M.mem A d.measure) (hb : M.mem B d.measure) :
      ∃ C, M.mem C d.measure ∧ M.MemberSubset C A ∧ M.MemberSubset C B := by
    obtain ⟨C, hc, spec⟩ := d.inter_l ha hb
    exact ⟨C, hc, fun x hx => ((spec x).mp hx).1, fun x hx => ((spec x).mp hx).2⟩
  refine ⟨d.field_l, ⟨fun A ha => d.field_l.bounds A (d.admissible A ha), top, meet⟩,
    d.admissible, ?_, ?_, ?_⟩
  · intro A B ha hb sub
    let a := cast A (d.admissible A ha)
    let b := cast B hb
    have sub' : (l_model_l (ZF.models_kpi_l Z)).MemberSubset a b := fun x hx => sub x.val hx
    exact (d.read b).mpr ⟨hb, sharp_derived_subset_image_l d.elementary sub' κ ((d.read a).mp ha).2⟩
  · intro A hA
    let a := cast A (d.admissible A hA)
    let ρ := env a
    let φ : Formula 1 1 := .existsE (.mem .newest (.bound 1))
    have closed : φ.FreeClosed := ⟨rfl, rfl⟩
    have read (v : (l_model_l (ZF.models_kpi_l Z)).Domain) : Formula.satisfies (env v) φ ↔ ∃ x, (l_model_l (ZF.models_kpi_l Z)).mem x v := by
      change Formula.satisfies (env v) (.existsE _) ↔ _
      rw [Formula.satisfies_exists_iff]
      exact exists_congr fun _ => Formula.satisfies_mem_iff _ .newest (.bound 1)
    obtain ⟨x, hx⟩ := (read a).mp ((d.elementary φ closed ρ).mpr
      ((read (j a)).mpr ⟨κ, ((d.read a).mp hA).2⟩))
    exact ⟨x.val, hx⟩
  · intro A C hA hC hc
    let a := cast A hA
    let c := cast C hC
    let ψ : UnarySchema 1 := ⟨closedₛ .neg (.mem .newest (.bound 1))⟩
    have read (v x : (l_model_l (ZF.models_kpi_l Z)).Domain) : ψ.denote (env v) x ↔ ¬ (l_model_l (ZF.models_kpi_l Z)).mem x v := by
      rw [UnarySchema.denote_iff]
      change Formula.satisfies ((env v).push x) (.neg _) ↔ _
      rw [Formula.satisfies_neg_iff]
      exact not_congr (Formula.satisfies_mem_iff _ .newest (.bound 1))
    have cut (x : (l_model_l (ZF.models_kpi_l Z)).Domain) : (l_model_l (ZF.models_kpi_l Z)).mem x c ↔ (l_model_l (ZF.models_kpi_l Z)).mem x κ ∧ ψ.denote (env a) x :=
      (hc x.val).trans (and_congr Iff.rfl (read a x).symm)
    by_cases positive : (l_model_l (ZF.models_kpi_l Z)).mem κ (j a)
    · exact Or.inl ((d.read a).mpr ⟨hA, positive⟩)
    · have image := sharp_separation_image_l d.elementary ψ (env a) cut κ
      exact Or.inr ((d.read c).mpr ⟨hC, image.mpr ⟨d.critical_move, (read (j a) κ).mpr positive⟩⟩)

/-- 临界点以下的每个单元素集都是零集。 -/
theoremₛ singleton_not_mem_l (d : SharpDerivedLMeasure_m Z j κ) {A x : M.Domain}
    (below : M.mem x κ.val) (single : M.IsSingletonOf A x) : ¬ M.mem A d.measure := by
  intro h
  let a : (l_model_l (ZF.models_kpi_l Z)).Domain := ⟨A, l_transitive_l (ZF.models_kpi_l Z) d.power.property (d.admissible A h)⟩
  let b : (l_model_l (ZF.models_kpi_l Z)).Domain := ⟨x, l_transitive_l (ZF.models_kpi_l Z) κ.property below⟩
  let env (s y : (l_model_l (ZF.models_kpi_l Z)).Domain) : Env (l_model_l (ZF.models_kpi_l Z)) 2 := ⟨Fin.cases s (fun _ => y), fun _ => s⟩
  let φ : Formula 1 2 := Formula.isSingleton .newest (.bound 1)
  have closed : φ.FreeClosed := Formula.isSingleton_freeClosed _ _ rfl rfl
  have read (s y : (l_model_l (ZF.models_kpi_l Z)).Domain) : Formula.satisfies (env s y) φ ↔ (l_model_l (ZF.models_kpi_l Z)).IsSingletonOf s y :=
    Formula.satisfies_isSingleton_iff (l_model_ext_l (ZF.models_kpi_l Z)) _ .newest (.bound 1)
  have source : (l_model_l (ZF.models_kpi_l Z)).IsSingletonOf a b := fun y =>
    (single y.val).trans ⟨(fun h => Subtype.ext (by simpa [b] using h)), congrArg Subtype.val⟩
  have image := (read (j a) (j b)).mp
    ((d.elementary φ closed (env a b)).mp ((read a b).mpr source))
  have eq : κ = j b := (image κ).mp ((d.read a).mp h).2
  rw [d.critical_fixed b below] at eq
  have hmem : (l_model_l (ZF.models_kpi_l Z)).mem b κ := by exact below
  rw [← eq] at hmem
  exact KP.mem_irrefl_d (l_model_kp_l (ZF.models_kpi_l Z)) κ hmem

end SharpDerivedLMeasure_m

/-- 在背景 ZF 中，沿原嵌入覆盖其 (l_model_l (ZF.models_kpi_l Z)) 内部幂集的集合图分离出派生测度。 -/
theoremₛ sharp_l_derived_measure_l (Z : M.Models ZF) {j : (l_model_l (ZF.models_kpi_l Z)).Domain → (l_model_l (ZF.models_kpi_l Z)).Domain}
    {κ P : (l_model_l (ZF.models_kpi_l Z)).Domain} {G : M.Domain}
    (elem : Pe_d j) (ord : M.IsOrdinal κ.val) (move : (l_model_l (ZF.models_kpi_l Z)).mem κ (j κ))
    (fixed : ∀ x, (l_model_l (ZF.models_kpi_l Z)).mem x κ → j x = x) (power : (l_model_l (ZF.models_kpi_l Z)).IsPowerSetOf P κ)
    (graph : ∀ A : (l_model_l (ZF.models_kpi_l Z)).Domain, (l_model_l (ZF.models_kpi_l Z)).mem A P → ∀ y, Rd_entry_d A.val y G ↔ y = (j A).val) :
    Nonempty (SharpDerivedLMeasure_m Z j κ) := by
  let p := P.val
  let k := κ.val
  obtainₛ U, hU := ⟪A ∈ p | ∃ y, rd_entry0_sat_l(A, y, G) ∧ k ∈ y⟫
  refine ⟨⟨elem, ord, move, fixed, P, power, U, fun A ha => ((hU A).mp ha).1, ?_⟩⟩
  intro A
  refine (hU A.val).trans (and_congr_right fun hA => ?_)
  exact ⟨fun ⟨y, edge, hit⟩ => by
      have hy : y = (j A).val := (graph A hA y).mp edge
      change M.mem κ.val (j A).val
      exact hy ▸ hit,
    fun hit => ⟨(j A).val, (graph A hA (j A).val).mpr rfl, hit⟩⟩

end YesMetaZFC.SetTheory.InnerModel
