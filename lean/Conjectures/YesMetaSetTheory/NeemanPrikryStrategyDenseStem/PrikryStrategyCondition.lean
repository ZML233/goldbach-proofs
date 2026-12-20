import YesMetaZFC.SetTheory.Descriptive.Game.GameAttemptRank
import Conjectures.YesMetaSetTheory.NeemanPrikryBranchRefinement.PrikryForcing

/-! # Neeman 4.6.7 的测度一选集策略

给定模型内从节点选取测度一集合的策略图，分离在原树中遵循该图的节点。
每个茎以上节点的后继集精确等于策略选出的集合，因而形成一个实际力迫条件。
稠密性在这棵树上给出一个能作为终止证据的节点。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u
variable {M : Structure.{u}}

section
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate PrikryStrategyNode_d / prikry_strategy_node_m (ω T c J t) in M using I :=
  ⟪t ⊆ c ∨ (c ⊆ t ∧ ∀ r ∈ T, ∀ v ∈ T, c ⊆ r → v ⊆ t →
    ∀ x, fseq_end_sat_l(ω, v, r, x) → ∃ A,
      Formula.satisfies_orderedPairMem_iff(r, A, J) ∧ x ∈ A)⟫

private theorem prikry_append_strict_l (k : M.Models KP) {ω s t x : M.Domain}
    (step : Fseq_end_d I ω t s x) : ¬ M.MemberSubset t s := by
  intro ts
  obtain ⟨m, n, endAt⟩ := step
  obtain ⟨p, code, hp⟩ := endAt.last_value
  have hs : M.PairMember I n x s := ⟨p, code, ts p hp⟩
  exact KP.mem_irrefl_d k n ((endAt.prefix_restriction.2 n x).mp hs).1

end

variable (Z : M.Models ZF)

/-- 从实际选集策略图分离子树，每个仍可行动的节点保留策略给出的整个测度一集合。 -/
theoremₛ prikry_strategy_condition_l {ω X F T B G c J : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G) (hc : M.mem c T) (graph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) J)
    (choose : ∀ s, M.mem s T → M.MemberSubset c s → ∃ U A,
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) s U G ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) s A J ∧ M.mem A U) :
    ∃ C, PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G c C ∧
      ∀ t, M.mem t C ↔ M.mem t T ∧ PrikryStrategyNode_d (kp_pair_l (ZF.modelsKP Z)) ω T c J t := by
  classical
  obtainₛ C, read := ⟪t ∈ T | prikry_strategy_node_sat_l(ω, T, c, J, t)⟫ using (kp_pair_l (ZF.modelsKP Z))
  let k := ZF.modelsKP Z
  have ordinal := hw.isOrdinal k
  have tree : Tree_d F C := by
    refine ⟨fun t ht => pair.tree.1 t ((read t).mp ht).1, ?_⟩
    intro t ht u hu ut
    obtain ⟨htT, tc | ⟨ct, rules⟩⟩ := (read t).mp ht
    · exact (read u).mpr ⟨pair.tree.2 t htT u hu ut, Or.inl (fun y hy => tc y (ut y hy))⟩
    · obtain ⟨i, hi, fc⟩ := (space c).mp (pair.tree.1 c hc)
      obtain ⟨j, hj, fu⟩ := (space u).mp hu
      obtain ⟨_, _, ft⟩ := (space t).mp (pair.tree.1 t htT)
      refine (read u).mpr ⟨pair.tree.2 t htT u hu ut, ?_⟩
      rcases ds_prefix_compare_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ordinal hi hj fc fu ft.1 ct ut with cu | uc
      · exact Or.inr ⟨cu, fun r hr v hv cr vu x e => rules r hr v hv cr (fun y hy => ut y (vu y hy)) x e⟩
      · exact Or.inl uc
  have hcC : M.mem c C := (read c).mpr ⟨hc, Or.inl (fun _ h => h)⟩
  refine ⟨C, ⟨⟨tree, fun t ht => ((read t).mp ht).1, hcC,
    fun t ht => (((read t).mp ht).2).elim Or.inr (fun h => Or.inl h.1)⟩, ?_⟩, read⟩
  intro s hs cs
  have hsT := ((read s).mp hs).1
  obtain ⟨U, A, g, JA, large⟩ := choose s hsT cs
  obtain ⟨D, _, V, succ, _, gV, measure⟩ := pair.row s hsT
  have eqMeasure := pair.measures.2 s U V g gV
  subst V
  refine ⟨U, A, g, ?_, large⟩
  intro x
  constructor
  · intro hx
    obtain ⟨t, ht, step⟩ := (succ x).mp (measure.base.bounds A large x hx)
    have st := Fseq_end_d.subset_l (kp_pair_l (ZF.modelsKP Z)) step
    refine ⟨t, (read t).mpr ⟨ht, Or.inr ⟨fun y hy => st y (cs y hy), ?_⟩⟩, step⟩
    intro r hr v hv cr vt y incoming
    by_cases tv : M.MemberSubset t v
    · have eq := Z.1.eq_of_same_members v t (fun z => ⟨vt z, tv z⟩)
      subst v
      obtain ⟨er, ey⟩ := fseq_end_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 incoming step
      subst r y
      exact ⟨A, JA, hx⟩
    · obtain ⟨n, hn, fs⟩ := (space s).mp (pair.tree.1 s hsT)
      have vs := ds_before_end_l Z hw space hn fs step (pair.tree.1 v hv) vt tv
      rcases ((read s).mp hs).2 with sc | ⟨_, rules⟩
      · exact (prikry_append_strict_l (kp_pair_l (ZF.modelsKP Z)) k incoming (fun z hz => cr z (sc z (vs z hz)))).elim
      · exact rules r hr v hv cr vs y incoming
  · rintro ⟨t, ht, step⟩
    obtain ⟨htT, tc | ⟨_, rules⟩⟩ := (read t).mp ht
    · exact (prikry_append_strict_l (kp_pair_l (ZF.modelsKP Z)) k step (fun y hy => cs y (tc y hy))).elim
    · obtain ⟨A', JA', hx⟩ := rules s hsT t htT cs (fun _ h => h) x step
      exact graph.2 s A' A JA' JA ▸ hx

/-- 给定稠密集，在沿选集策略能到达的节点中取得稠密条件的实际终止茎。 -/
theorem prikry_strategy_dense_stem_l {ω X F T B G c J P R D : M.Domain}
    (hw : M.IsOmega ω) (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (pair : PrikryPair_d (kp_pair_l (ZF.modelsKP Z)) ω F T B G) (hc : M.mem c T) (graph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) J)
    (choose : ∀ s, M.mem s T → M.MemberSubset c s → ∃ U A,
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) s U G ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) s A J ∧ M.mem A U)
    (members : ∀ p, M.mem p P ↔ ∃ d C, KPair_d M p d C ∧ PrikryCondition_d (kp_pair_l (ZF.modelsKP Z)) ω F T G d C)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p P ∧ M.mem q P ∧ PrikryLe_d p q)
    (dense : ∀ p, M.mem p P → ∃ r, Below_d M P R P r p ∧ M.mem r D) :
    ∃ p t E, M.mem p P ∧ M.mem p D ∧ KPair_d M p t E ∧
      M.MemberSubset c t ∧ PrikryStrategyNode_d (kp_pair_l (ZF.modelsKP Z)) ω T c J t := by
  obtain ⟨C, condition, cut⟩ := prikry_strategy_condition_l Z hw space pair hc graph choose
  obtain ⟨q, code⟩ := ((kp_pair_l (ZF.modelsKP Z))).total c C
  have hq := (members q).mpr ⟨c, C, code, condition⟩
  obtain ⟨p, below, inD⟩ := dense q hq
  obtain ⟨t, E, c', C', pc, qc, ext, shrink⟩ := ((order p q).mp below.2.2).2.2
  obtain ⟨ec, eC⟩ := kpair_injective_l M qc code
  subst c' C'
  obtain ⟨d, H, dcode, hp⟩ := (members p).mp below.1
  obtain ⟨ed, eH⟩ := kpair_injective_l M dcode pc
  subst d H
  exact ⟨p, t, E, below.1, inD, pc, ext, ((cut t).mp (shrink t hp.1.2.2.1)).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
