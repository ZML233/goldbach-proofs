import Conjectures.YesMetaSetTheory.SharpMomegaSmallTestsRecordReadback.ActiveHullWeakTraceIndex
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.ActivePredicate

/-! # 原主动顶谓词在有界支撑和临界点长测试列上的迹 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable (ext : Extensional M) in
private set_predicate Momega_trace_test_d / momega_trace_test_m (S C κ ω ξ g Q p) in M using ext :=
  ⟪∃ a ∈ S, ∃ T ∈ C, ∃ i ∈ κ, ∃ n ∈ ω,
    kpair0_sat_l(p, a, T) ∧ rd_entry0_sat_l(i, T, g) ∧ rd_entry0_sat_l(a, i, Q) ∧
    fn0_sat_l(n, ξ, a) ∧ ∀ s ∈ T, fn0_sat_l(n, κ, s)⟫

/-- 对实际顶扩张子和实际主动谓词，分离出指定有界支撑与指定测试列上的同层谓词迹。 -/
theoremₛ sharp4MOmega_weak_top_trace_l
    {ω E P B α β μ X Y j κ k K R ξ L S₀ F zero one A g C : M.Domain}
    (lim : M.IsLimitOrdinal α) (ob : M.IsOrdinal β) (ab : M.mem α β)
    (source : Ja_value_d E α X) (target : Ja_value_d E β Y) (sourceCode : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) E β) (height : Ra_height_d μ X) (μY : M.mem μ Y)
    (large : ∀ θ, M.mem θ μ → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f μ θ)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X P Y B j) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j κ k)
    (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j κ L S₀ F) (family : Em_source_d ω κ L X F)
    (active : Momega_active_predicate_d X E F zero one A) (ne : zero ≠ one)
    (oneX : M.mem one X) (ξX : M.mem ξ X) (support : M.MemberSubset ξ L)
    (gX : M.mem g X) (cX : M.mem C X) (gfn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g κ C)
    (onto : ∀ T, M.mem T C → ∃ i, M.mem i κ ∧ Rd_entry_d i T g) :
    ∃ V D, M.mem V X ∧ M.mem D X ∧ Ra_cut_d A V D ∧
      ∀ p, M.mem p V ↔ ∃ a T q, (∃ n, M.mem n ω ∧ Fn0_d n ξ a) ∧
        M.mem T C ∧ KPair_d M p one q ∧ KPair_d M q a T := by
  let KpI := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l KpI lim.1 source).1
  have tx := sourceCode.transitive
  obtain_dep ⟨S, sX, space⟩ := (sourceCode.sequences_l (ZF.modelsKP Z)).1 ξ ξX
  obtain_dep ⟨Q, qX, index⟩ := momega_weak_trace_index_l Z sourceCode.omega lim ob ab
    source target acceptable height μY large emb crit sX gX cX gfn
  have measure {a i T U n} (ha : M.mem a S) (hi : M.mem i κ) (edge : Rd_entry_d i T g)
      (fn : Fn0_d n ξ a) (row : Rd_entry_d a U F) :
      M.mem T U ↔ (∀ s, M.mem s T → Fn0_d n κ s) ∧ Rd_entry_d a i Q := by
    obtain_dep ⟨_, m, D, fn', part, filter⟩ := (derived.2.2 a U).mp row
    have eq := fn'.domain_eq_l Z.1 (fn.mono_target_l support)
    subst m
    exact (filter T).trans (and_congr
      ⟨fun h s hs => (part s).mp (h s hs), fun h s hs => (part s).mpr (h s hs)⟩
      (index a i T ha hi edge).symm)
  obtain_dep ⟨W, wX, prod⟩ := ja_prod_l (ZF.modelsKP Z) cl sX cX
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ momega_trace_test_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
        (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
          (.conj (fn0_delta_l ..) (.forallMem _ (fn0_delta_l ..))))))))) }
  let ρ : Env M 7 := ⟨fun i => [S, C, κ, ω, ξ, g, Q].get i, fun _ => Q⟩
  have sat p : φ.toUnarySchema.denote ρ p ↔ Momega_trace_test_d S C κ ω ξ g Q p := by
    simp only [φ, ρ, schema_read, momega_trace_test_sat_l Z.1] <;> rfl
  have inside : ∀ i, M.mem (ρ.bound i) X :=
    Fin.cases sX (Fin.cases cX (Fin.cases crit.source (Fin.cases sourceCode.omega_mem
      (Fin.cases ξX (Fin.cases gX (Fin.cases qX (fun i => i.elim0)))))))
  obtain_dep ⟨D₀, d₀X, read⟩ := ja_separation_l Z lim.1 source wX φ ρ inside
  have fragment {q a T} (pair : KPair_d M q a T) (aS : M.mem a S) (tC : M.mem T C) :
      M.mem q D₀ ↔ ∃ U, Rd_entry_d a U F ∧ M.mem T U := by
    constructor
    · intro h
      obtain_dep ⟨a', _, T', _, i, hi, n, hn, tag, it, ai, fn, sub⟩ := (sat q).mp ((read q).mp h).2
      have coordinates := kpair_injective_l M tag pair
      have tested : Rd_entry_d i T g := coordinates.2 ▸ it
      have marked : Rd_entry_d a i Q := coordinates.1 ▸ ai
      have supportFn : Fn0_d n ξ a := coordinates.1 ▸ fn
      have testsSmall : ∀ s, M.mem s T → Fn0_d n κ s := coordinates.2 ▸ sub
      obtain_dep ⟨U, row⟩ := family.total n a hn (supportFn.mono_target_l support)
      exact ⟨U, row, (measure aS hi tested supportFn row).mpr ⟨testsSmall, marked⟩⟩
    · rintro ⟨U, row, hit⟩
      obtain_dep ⟨i, hi, it⟩ := onto T tC
      obtain_dep ⟨n, hn, f⟩ := (space a).mp aS
      have fn := fn0_of_function_l (ZF.modelsKP Z) f
      obtain ⟨sub, ai⟩ := (measure aS hi it fn row).mp hit
      exact (read q).mpr ⟨(prod q).mpr ⟨a, aS, T, tC, pair⟩,
        (sat q).mpr ⟨a, aS, T, tC, i, hi, n, hn, pair, it, ai, fn, sub⟩⟩
  obtain_dep ⟨O, oX, sing⟩ := cl.exists_l (ZF.modelsKP Z) .pair oneX oneX oneX
  obtain_dep ⟨V, vX, query⟩ := ja_prod_l (ZF.modelsKP Z) cl oX wX
  obtain_dep ⟨D, dX, tags⟩ := ja_prod_l (ZF.modelsKP Z) cl oX d₀X
  have mark p : M.mem p V ↔ ∃ a T q, M.mem a S ∧ M.mem T C ∧
      KPair_d M p one q ∧ KPair_d M q a T := by
    constructor
    · intro hp
      obtain_dep ⟨o, ho, q, qw, tag⟩ := (query p).mp hp
      obtain_dep ⟨a, aS, T, tC, pair⟩ := (prod q).mp qw
      have eq : o = one := ((sing o).mp ho).elim id id
      exact ⟨a, T, q, aS, tC, eq ▸ tag, pair⟩
    · rintro ⟨a, T, q, aS, tC, tag, pair⟩
      exact (query p).mpr ⟨one, (sing one).mpr (.inl rfl), q, (prod q).mpr ⟨a, aS, T, tC, pair⟩, tag⟩
  have cut : Ra_cut_d A V D := ra_cut_iff_l.mpr (fun p => by
    constructor
    · intro hp
      obtain_dep ⟨o, ho, q, qD, tag⟩ := (tags p).mp hp
      have eq : o = one := ((sing o).mp ho).elim id id
      subst o
      obtain_dep ⟨a, aS, T, tC, pair⟩ := (prod q).mp ((read q).mp qD).1
      obtain_dep ⟨U, row, hit⟩ := (fragment pair aS tC).mp qD
      have pV := (mark p).mpr ⟨a, T, q, aS, tC, tag, pair⟩
      exact ⟨pV, (active.measure_l ne family row (tx V vX p pV) (tx S sX a aS)
        (tx C cX T tC) tag pair).mpr hit⟩
    · rintro ⟨pV, pA⟩
      obtain_dep ⟨a, T, q, aS, tC, tag, pair⟩ := (mark p).mp pV
      obtain_dep ⟨n, hn, f⟩ := (space a).mp aS
      have fn := fn0_of_function_l (ZF.modelsKP Z) f
      obtain_dep ⟨U, row⟩ := family.total n a hn (fn.mono_target_l support)
      have hit := (active.measure_l ne family row (tx V vX p pV) (tx S sX a aS)
        (tx C cX T tC) tag pair).mp pA
      exact (tags p).mpr ⟨one, (sing one).mpr (.inl rfl), q, (fragment pair aS tC).mpr ⟨U, row, hit⟩, tag⟩)
  refine ⟨V, D, vX, dX, cut, fun p => (mark p).trans ?_⟩
  constructor
  · rintro ⟨a, T, q, aS, tC, tag, pair⟩
    obtain_dep ⟨n, hn, f⟩ := (space a).mp aS
    exact ⟨a, T, q, ⟨n, hn, fn0_of_function_l (ZF.modelsKP Z) f⟩, tC, tag, pair⟩
  · rintro ⟨a, T, q, ⟨n, hn, fn⟩, tC, tag, pair⟩
    exact ⟨a, T, q, (space a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) fn⟩, tC, tag, pair⟩

end YesMetaZFC.SetTheory.InnerModel
