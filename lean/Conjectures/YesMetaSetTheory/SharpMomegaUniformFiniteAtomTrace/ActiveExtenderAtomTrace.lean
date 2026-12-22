import Conjectures.YesMetaSetTheory.SharpMomegaUniformFiniteAtomTrace.ActiveExtenderSignedQuery
import YesMetaZFC.SetTheory.Card.SmallEnumeration

/-! # 内部有限扩张子查询的原正索引集

在背景 ZF 中按原顶扩张子的三元关系分离正索引。结果是自然数段的子集，
可经内部有限枚举及原层的值域运算返回源层。在同一原顶扩张子上给出
这个正索引集的被动 Σ₁ 核验。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Momega_positive_row_d / momega_positive_row_m (ω κ L X F A G B i) in M using k, k.1 :=
  ⟪∃ a ∈ X, ∃ t ∈ X, ∃ ξ ∈ X,
    rd_entry0_sat_l(i, a, A) ∧ rd_entry0_sat_l(i, t, G) ∧ rd_entry0_sat_l(i, ξ, B) ∧
    Momega_extender_atom_d(ω, κ, L, X, F, a, t, ξ)⟫

variable (Z : M.Models ZF)

/-- 原主动原子的内部有限真值集属于同一 Jensen 源层。 -/
theoremₛ sharp4MOmega_extender_atom_trace_l {ω κ L X E α F A G B n one : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    (ωX : M.mem ω X) (oneX : M.mem one X) (hn : M.mem n ω)
    (queriesA : Fn0_d n X A) (queriesG : Fn0_d n X G) (queriesB : Fn0_d n X B) :
    ∃ Pos, M.mem Pos X ∧ M.MemberSubset Pos n ∧
      ∀ i a t ξ, Rd_entry_d i a A → Rd_entry_d i t G → Rd_entry_d i ξ B →
        (Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F a t ξ ↔ M.mem i Pos) := by
  let ρ : Env M 8 := ⟨fun j => [B, G, A, F, X, L, κ, ω].get j, fun _ => X⟩
  let φ : UnarySchema 8 := {
    code := closedₛ (momega_positive_row_m (.bound 8) (.bound 7) (.bound 6) (.bound 5)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have sat i : φ.denote ρ i ↔ Momega_positive_row_d (ZF.modelsKP Z) ω κ L X F A G B i :=
    readₛ momega_positive_row_sat_l (ZF.modelsKP Z) ..
  obtain_dep ⟨Pos, trace⟩ := ZF.separation_exists_d Z φ ρ n
  have sub : M.MemberSubset Pos n := fun i iPos => ((trace i).mp iPos).1
  have inc := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) sub
  obtain_dep ⟨m, f, mw, _, bij⟩ := ZF.small_enumeration_l (kp_pair_l (ZF.modelsKP Z)) Z (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw) hn inc
  let K := ZF.models_kpi_l Z
  have tx := ja_value_trans_l K source
  have cl := (ja_value_closed_l K oa source).1
  have posInside : M.MemberSubset Pos X := fun i iPos => tx n (tx ω ωX n hn) i (sub i iPos)
  have fX := rd_finite_seq_mem_l Z hw cl oneX mw (bij.1.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) posInside)
  obtain_dep ⟨R, rX, range⟩ := cl.exists_l (ZF.modelsKP Z) .range fX fX fX
  have ran : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) R f := range
  have eq : R = Pos := (ZF.modelsKP Z).1.eq_of_same_members R Pos fun i =>
    ⟨fun iR => ((ran i).mp iR).elim fun j edge => bij.1.1.output_mem_of_pairMember edge,
      fun iPos => (ran i).mpr ((bij.2 i iPos).imp fun _ h => h.2)⟩
  refine ⟨Pos, eq ▸ rX, sub, ?_⟩
  intro i a t ξ ia it iξ
  constructor
  · intro atom
    obtain ⟨hi, aX⟩ := queriesA.bound_l ia
    exact (trace i).mpr ⟨hi, (sat i).mpr ⟨a, aX, t, (queriesG.bound_l it).2, ξ,
      (queriesB.bound_l iξ).2, ia, it, iξ, atom⟩⟩
  · intro iPos
    obtain_dep ⟨a', _, t', _, ξ', _, ia', it', iξ', atom⟩ := (sat i).mp ((trace i).mp iPos).2
    have eqA := (fn0_function_l (ZF.modelsKP Z) queriesA).1.2 i a' a ia' ia
    have eqG := (fn0_function_l (ZF.modelsKP Z) queriesG).1.2 i t' t it' it
    have eqB := (fn0_function_l (ZF.modelsKP Z) queriesB).1.2 i ξ' ξ iξ' iξ
    simpa only [eqA, eqG, eqB] using atom

/-- 由原三元查询图形成实际正索引集，并用同一扩张子片段在被动语言核验。 -/
theoremₛ sharp4MOmega_atom_trace_query_l
    {ω E P B α β μ X Y j κ k K R L S₀ F zero one A c R₀ n A₀ G₀ B₀ : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y)
    (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S₀ F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (oneX : M.mem one X) (limL : M.IsLimitOrdinal L) (heightL : Ra_height_d L X)
    (passive : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X E R₀) (hn : M.mem n ω)
    (queriesA : Fn0_d n X A₀) (queriesG : Fn0_d n X G₀) (queriesB : Fn0_d n X B₀) :
    ∃ (Pos : M.Domain) (posX : M.mem Pos X) (aX : M.mem A₀ X) (gX : M.mem G₀ X) (bX : M.mem B₀ X)
      (D b δ : {x // M.mem x X}),
      M.MemberSubset Pos n ∧
      (∀ i a t ξ, Rd_entry_d i a A₀ → Rd_entry_d i t G₀ → Rd_entry_d i ξ B₀ →
        (Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F a t ξ ↔ M.mem i Pos)) ∧
      Momega_extender_atom_d (ZF.modelsKP Z) ω κ L X F D.val b.val δ.val ∧
      Formula.satisfies
        (⟨fun i => [⟨ω, sourceCode.omega_mem⟩, ⟨κ, crit.source⟩, D, b, δ,
          ⟨n, sourceCode.transitive ω sourceCode.omega_mem n hn⟩, ⟨Pos, posX⟩,
          ⟨A₀, aX⟩, ⟨G₀, gX⟩, ⟨B₀, bX⟩].get i, fun _ => ⟨ω, sourceCode.omega_mem⟩⟩ :
          Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R₀) passive.1.2.1) 10) pr_momega_signed_query_m := by
  obtain_dep ⟨Pos, posX, sub, exactTrace⟩ := sharp4MOmega_extender_atom_trace_l Z sourceCode.omega lim.1
    source sourceCode.omega_mem oneX hn queriesA queriesG queriesB
  obtain_dep ⟨aX, gX, bX, D, b, δ, atom, verified⟩ :=
    (sharp4MOmega_signed_atoms_query_l Z lim ob ab source target sourceCode acceptable height μY
      large emb crit derived family active ne oneX limL heightL passive hn posX queriesA queriesG queriesB).mp exactTrace
  exact ⟨Pos, posX, aX, gX, bX, D, b, δ, sub, exactTrace, atom, verified⟩

end YesMetaZFC.SetTheory.InnerModel
