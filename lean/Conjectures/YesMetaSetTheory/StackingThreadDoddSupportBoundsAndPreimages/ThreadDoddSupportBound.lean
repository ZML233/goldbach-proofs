import Conjectures.YesMetaSetTheory.StackingThreadDoddSupportBoundsAndPreimages.ThreadSupportBound
import YesMetaZFC.SetTheory.Card.FiniteSequenceRecursion
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.JointFiber

/-! # 含 Dodd 参数的整列支撑有共同贯穿界

取低坐标原值，把其余坐标投到同一个低序数。将实际复合图收集成
内部序列后，贯穿界适用于原列的全部低坐标，高坐标仍属于同一参数。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal LargeCardinal

universe u
variable {M : Structure.{u}}

/-- 在给定栈高以下的界之后选择共同贯穿指标，保留原列上的 Dodd 参数。 -/
theoremₛ stacking_thread_dodd_support_bound_l (Z : M.Models ZF) {ω κ ν B L J d F ξ : M.Domain}
    (hw : M.IsOmega ω) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ ν)
    (small : M.mem ω κ) (club : Oc_club_d ν B) (after : M.mem ξ ν)
    (supports : ∀ a, M.mem a J → Ei_d ω L a) (seq : Fn0_d ω J F)
    (split : ∀ i a n x, Rd_entry_d i a F → Rd_entry_d n x a → M.mem x ν ∨ M.mem x d) :
    ∃ j, M.mem j B ∧ M.mem ξ j ∧
      (∀ i a n x, Rd_entry_d i a F → Rd_entry_d n x a → M.mem x ν → M.mem x j) ∧
      ∀ i a n x, Rd_entry_d i a F → Rd_entry_d n x a → M.mem x j ∨ M.mem x d := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain ⟨_, cofinal⟩ := cf.hasCofinalSequence
  have hν := cofinal.isLimitOrdinal.1
  obtain ⟨z, zν⟩ := cofinal.isLimitOrdinal.2.1
  obtainₛ h, hf, read := ⟪x ∈ L ↦ y ∈ ν | (x ∈ ν ∧ y = x) ∨ (x ∉ ν ∧ y = z)⟫ using I
  case total =>
    intro x _
    by_cases hx : M.mem x ν
    · exact ⟨x, Or.inl ⟨hx, rfl⟩⟩
    · exact ⟨z, Or.inr ⟨hx, rfl⟩⟩
  case unique =>
    intro x _ y w hy hw'
    by_cases hx : M.mem x ν
    · exact (hy.resolve_right (fun v => v.1 hx)).2.trans (hw'.resolve_right (fun v => v.1 hx)).2.symm
    · exact (hy.resolve_left (fun v => hx v.1)).2.trans (hw'.resolve_left (fun v => hx v.1)).2.symm
  case bound =>
    rintro _ _ _ (⟨hx, rfl⟩ | ⟨_, rfl⟩)
    · exact hx
    · exact zν
  have f := fn0_of_function_l K hf
  obtain ⟨S, space⟩ := ZF.fseq_space_exists_l I Z hw ν
  obtainₛ G, gf, graph := ⟪i ∈ ω ↦ b ∈ S |
    ∃ a n, Rd_entry_d(i,a,F) ∧ n ∈ ω ∧ Fn0_d(n,L,a) ∧ Cp0_d(n,L,ν,a,h,b)⟫ using I
  case total =>
    intro i hi
    obtain ⟨a, inJ, ia⟩ := seq.2.1 i hi
    obtain ⟨n, nw, af, _⟩ := supports a inJ
    obtain ⟨b, comp⟩ := cp0_exists_l K af f
    exact ⟨b, a, n, ia, nw, af, comp⟩
  case unique =>
    rintro i _ b c ⟨a, n, ia, _, af, hb⟩ ⟨a', n', ia', _, af', hc⟩
    have eq := (fn0_function_l K seq).1.2 i a a' ia ia'
    subst a'
    have en := af'.domain_eq_l Z.1 af
    subst n'
    exact cp0_unique_l Z.1 af f hb hc
  case bound =>
    rintro i b _ ⟨a, n, ia, nw, af, comp⟩
    exact (space b).mpr ⟨n, nw, fn0_function_l K comp.1⟩
  obtain ⟨b, bB, bound⟩ := stacking_thread_support_bound_l Z cf small club space (fn0_of_function_l K gf)
  have bν := club.1.1 b bB
  obtain ⟨j, jB, ξj, bj⟩ : ∃ j, M.mem j B ∧ M.mem ξ j ∧ M.mem b j := by
    rcases hν.compare_eq_l Z.1 after bν with eq | ξb | bξ
    · obtain ⟨j, jB, bj⟩ := club.2 b bν
      exact ⟨j, jB, eq.symm ▸ bj, bj⟩
    · obtain ⟨j, jB, bj⟩ := club.2 b bν
      exact ⟨j, jB, (hν.mem (club.1.1 j jB)).transitive b bj ξ ξb, bj⟩
    · obtain ⟨j, jB, ξj⟩ := club.2 ξ after
      exact ⟨j, jB, ξj, (hν.mem (club.1.1 j jB)).transitive ξ ξj b bξ⟩
  have low i a n x (ia : Rd_entry_d i a F) (nx : Rd_entry_d n x a) (xν : M.mem x ν) : M.mem x j := by
    obtain ⟨t, _, it⟩ := gf.2.2 i (seq.bound_l ia).1
    obtain ⟨a', m, ia', _, af, comp⟩ := ((graph i t).mp it).2
    have eq := (fn0_function_l K seq).1.2 i a' a ia' ia
    subst a'
    have xx : Rd_entry_d x x h := (read x x).mpr ⟨(af.bound_l nx).2, Or.inl ⟨xν, rfl⟩⟩
    have nt := (comp.entry_l af f).mpr ⟨x, nx, xx⟩
    exact (hν.mem (club.1.1 j jB)).transitive b bj x (bound i t n x it nt)
  exact ⟨j, jB, ξj, low, fun i a n x ia nx => (split i a n x ia nx).imp (low i a n x ia nx) id⟩

end YesMetaZFC.SetTheory.Ideal
