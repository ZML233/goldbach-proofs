import Conjectures.YesMetaSetTheory.StackingThreadDoddSupportBoundsAndPreimages.ThreadIndexOrder
import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax

/-! # 贯穿壳的共同有限支撑界

每行有限支撑有严格在后的贯穿指标。先在对象模型内收集各行的
最小指标，再用栈高的不可数共尾度取得整列共同的贯穿指标。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}}

private set_predicate Thread_support_bound_d / thread_support_bound_m (F i b) in M :=
  ⟪∃ a, rd_entry_sat_l(i, a, F) ∧ ∀ n x, rd_entry_sat_l(n, x, a) → x ∈ b⟫

/-- 对象可数列中的全部内部有限支撑可由一个贯穿指标严格界住。 -/
theoremₛ stacking_thread_support_bound_l (Z : M.Models ZF) {ω κ ν B S F : M.Domain}
    (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ ν)
    (small : M.mem ω κ) (club : Oc_club_d ν B)
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω ν S)
    (seq : Fn0_d ω S F) :
    ∃ j, M.mem j B ∧ ∀ i a n x, Rd_entry_d i a F → Rd_entry_d n x a → M.mem x j := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain ⟨_, cofinal⟩ := cf.hasCofinalSequence
  let hν := cofinal.isLimitOrdinal.1
  let ρ : Env M 2 := ⟨Fin.cases B (fun _ => F), fun _ => F⟩
  let φ : BinarySchema 2 := {
    code := closedₛ .conj (.mem .newest (.bound 2)) (thread_support_bound_m (.bound 3) (.bound 1) .newest) }
  have sat i b : φ.denote ρ i b ↔ M.mem b B ∧ Thread_support_bound_d F i b := by
    simp only [φ, ρ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      thread_support_bound_sat_l Z.1]
    rfl
  obtain ⟨G, gf, spec⟩ := zf_least_in_ordinal_l Z φ ρ hν (fun i hi => by
    obtain ⟨a, ha, ia⟩ := seq.2.1 i hi
    obtain ⟨m, hm, ff⟩ := (finite a).mp ha
    obtainₛ R, range := ⟪ranₛ(a)⟫ using I via ff
    have mk : M.mem m κ := cf.isCardinal.1.transitive ω small m hm
    obtain ⟨b, bν, upper⟩ := (cf.range_bounded_of_domain_mem Z I mk ff range).exists_bound
    obtain ⟨c, cB, bc⟩ := club.2 b bν
    have cν := club.1.1 c cB
    refine ⟨c, cν, (sat i c).mpr ⟨cB, a, ia, fun n x nx => ?_⟩⟩
    rcases upper x ((range x).mpr ⟨n, nx⟩) with eq | xb
    · exact eq.symm ▸ bc
    · exact (hν.mem cν).transitive b bc x xb)
  have gB : Fn0_d ω B G := gf.retarget_l (fun i c ic => ((sat i c).mp (spec i c ic).2.2).1)
  obtain ⟨j, jB, advance⟩ := stacking_thread_indices_advance_l Z cf small club gB
  refine ⟨j, jB, fun i a n x ia nx => ?_⟩
  obtain ⟨c, _, ic⟩ := gB.2.1 i (seq.bound_l ia).1
  obtain ⟨a', ia', read⟩ := ((sat i c).mp (spec i c ic).2.2).2
  have eq := (fn0_function_l K seq).1.2 i a' a ia' ia
  have xc := read n x (eq.symm ▸ nx)
  exact (hν.mem (club.1.1 j jB)).transitive c (advance i c ic) x xc

end YesMetaZFC.SetTheory.Ideal
