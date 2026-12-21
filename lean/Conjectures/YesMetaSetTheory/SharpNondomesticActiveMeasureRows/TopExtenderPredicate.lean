import Conjectures.YesMetaSetTheory.SharpNondomesticActiveMeasureRows.TopExtenderCoherence
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # 从实际测度图构造主动谓词

Stacking mice §0 的顶扩张子以有限支撑测度行呈示。每个标记是被动载体中的
一个有序对，第二坐标属于第一坐标指定的测度。测度图可以在更大的传递源中，
其中两次取并给出有界分离所需的坐标界。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private noncomputable def nd_top_test_s : UnarySchema 3 where
  code := closedₛ Formula.existsMem (.bound 1)
    (Formula.existsMem (.bound 2) (Formula.existsMem (.bound 4)
      (.conj (kpair0_m (.bound 3) (.bound 2) (.bound 1))
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 6)) (.mem (.bound 1) .newest)))))

private theorem nd_top_test_delta_l : Definitional.Project.Formula.IsDelta0 nd_top_test_s.code.erase := by
  simp only [nd_top_test_s, schema_read]
  exact .existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..)))))

private def nd_top_test_env (D V F : M.Domain) : Env M 3 :=
  ⟨Fin.cases D (Fin.cases V (fun _ => F)), fun _ => F⟩

private theoremₛ nd_top_test_read_l (ext : Extensional M) (D V F p : M.Domain) :
    nd_top_test_s.denote (nd_top_test_env D V F) p ↔
      ∃ a, M.mem a D ∧ ∃ B, M.mem B D ∧ ∃ U, M.mem U V ∧
        KPair_d M p a B ∧ Rd_entry_d a U F ∧ M.mem B U := by
  simp only [nd_top_test_s, schema_eval, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, kpair0_sat_l ext, rd_entry0_sat_l ext,
    Formula.satisfies_mem_iff, Definitional.Term.eval_newest] <;> rfl

/-- 在包含被动载体与同一测度图的传递源内分离出实际主动谓词。 -/
theoremₛ nd_top_predicate_in_l {ω μ K H R X F : M.Domain}
    (host : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K H R) (hX : M.mem X H) (hF : M.mem F H) :
    ∃ A, M.mem A H ∧ Nd_top_predicate_d X F A := by
  obtain_dep ⟨c, model⟩ := host.code
  have algebra := host.algebra_l (ZF.modelsKP Z)
  obtain_dep ⟨D₀, d₀, unD₀⟩ := algebra.union X hX
  obtain_dep ⟨D, dH, unD⟩ := algebra.union D₀ d₀
  obtain_dep ⟨V₀, v₀, unV₀⟩ := algebra.union F hF
  obtain_dep ⟨V, vH, unV⟩ := algebra.union V₀ v₀
  obtain_dep ⟨A, aH, read⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z host.omega host.transitive
    model host.theory nd_top_test_s nd_top_test_delta_l (nd_top_test_env D V F)
    (Fin.cases dH (Fin.cases vH (fun _ => hF))) hX
  refine ⟨A, aH, fun p => (read p).trans (and_congr_right fun inX => ?_)⟩
  refine (nd_top_test_read_l Z.1 D V F p).trans ⟨?_, ?_⟩
  · rintro ⟨a, _, B, _, U, _, tag, row, yes⟩
    exact ⟨a, B, U, tag, row, yes⟩
  · rintro ⟨a, B, U, tag, row, yes⟩
    have ab := rd_entry_bound_l unD₀ unD (show Rd_entry_d a B X from ⟨p, tag, inX⟩)
    have uV := (rd_entry_bound_l unV₀ unV row).2
    exact ⟨a, ab.1, B, ab.2, U, uV, tag, row, yes⟩

/-- 同一支撑的测度行由函数性确定。任意实际编码的测试对据此读回测度判定。 -/
theoremₛ nd_top_predicate_test_l {ω κ L X F A a U p B : M.Domain}
    (family : Em_source_d ω κ L X F) (trace : Nd_top_predicate_d X F A)
    (pa : KPair_d M p a B) (pX : M.mem p X) (row : Rd_entry_d a U F) :
    M.mem p A ↔ M.mem B U := by
  constructor
  · intro yes
    obtain_dep ⟨_, a₀, B₀, V, tag, rv, bv⟩ := (trace p).mp yes
    obtain_dep ⟨eq₁, eq₂⟩ := kpair_injective_l M tag pa
    subst a₀
    subst B₀
    exact family.function a V U rv row ▸ bv
  · intro yes
    exact (trace p).mpr ⟨pX, a, B, U, pa, row, yes⟩

/-- 目标主动结构取同一测度图的分离结果。每个目标内的有限支撑及测试
有实际配对，编码中的对角边恰好读回该行的测度判定。 -/
theoremₛ nd_top_active_target_l {ω μ K H R κ K' X S F L : M.Domain}
    (host : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K H R) (dst : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' X S)
    (hX : M.mem X H) (hF : M.mem F H) (family : Em_source_d ω κ L X F) :
    ∃ A c Rₐ, M.mem A H ∧ Nd_top_predicate_d X F A ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A Rₐ ∧
      ∀ n a, M.mem n ω → Fn0_d n L a → M.mem a X →
        ∃ U, Rd_entry_d a U F ∧ ∀ B, M.mem B X →
          ∃ p, M.mem p X ∧ KPair_d M p a B ∧ (Rd_entry_d p p Rₐ ↔ M.mem B U) := by
  obtain_dep ⟨A, aH, trace⟩ := nd_top_predicate_in_l Z host hX hF
  have sub : M.MemberSubset A X := fun p hp => ((trace p).mp hp).1
  obtain_dep ⟨c, Rₐ, code⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨ω, dst.omega_mem⟩ sub
  refine ⟨A, c, Rₐ, aH, trace, code, ?_⟩
  intro n a nω support aX
  obtain_dep ⟨U, row⟩ := family.total n a nω support
  refine ⟨U, row, fun B bX => ?_⟩
  obtain_dep ⟨p, pX, pair⟩ := dst.kpair_l Z aX bX
  exact ⟨p, pX, pair, (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) code p p).1.trans
    (nd_top_predicate_test_l family trace pair pX row)⟩

end YesMetaZFC.SetTheory.LargeCardinal
