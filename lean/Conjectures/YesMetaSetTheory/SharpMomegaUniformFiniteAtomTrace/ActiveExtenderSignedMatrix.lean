import Conjectures.YesMetaSetTheory.SharpMomegaOriginalExtenderFiniteFragments.ActiveExtenderLocalPiece
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight

/-! # 有限正负扩张子原子的被动核验

原查询与选出的正片段逐项比较。负行的非法查询可以用源层的序数测试及
传递容器中的函数图测试判定。其余负行比较同一扩张子上唯一的实际片段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Momega_signed_comparison_d / momega_signed_comparison_m
    (κ U P i a t ξ S g η) in M using k, k.1 :=
  ⟪(i ∈ P ∧ Formula.satisfies_extensionalEq_iff_eq(S, a) ∧
      Formula.satisfies_extensionalEq_iff_eq(g, t) ∧ Formula.satisfies_extensionalEq_iff_eq(η, ξ)) ∨
    (¬ (i ∈ P) ∧ (¬ KP.ord0_sat_l(ξ) ∨ ¬ fn0_sat_l(κ, U, t) ∨
      (Formula.satisfies_extensionalEq_iff_eq(g, t) ∧ Formula.satisfies_extensionalEq_iff_eq(η, ξ) ∧
        ¬ Formula.satisfies_extensionalEq_iff_eq(S, a))))⟫

theoremₛ momega_signed_comparison_delta_l {d} (κ U P i a t ξ S g η : Term d) :
    (momega_signed_comparison_m κ U P i a t ξ S g η).IsDelta0 :=
  .disj (.conj (.mem ..) (.conj (.atom ..) (.conj (.atom ..) (.atom ..))))
    (.conj (.neg (.mem ..)) (.disj (.neg (KP.ord0_delta_l _))
      (.disj (.neg (fn0_delta_l ..)) (.conj (.atom ..) (.conj (.atom ..) (.neg (.atom ..)))))))

variable (k : M.Models KP) in
set_predicate Momega_signed_family_d / momega_signed_family_m (κ U P n A G B D H Q) in M using k, k.1 :=
  ⟪Formula.satisfies_isTransitive_iff(U) ∧ A ∈ U ∧ G ∈ U ∧ B ∈ U ∧ D ∈ U ∧ H ∈ U ∧ Q ∈ U ∧
    ∀ i ∈ n, ∀ a ∈ U, ∀ t ∈ U, ∀ ξ ∈ U, ∀ S ∈ U, ∀ g ∈ U, ∀ η ∈ U,
      (rd_entry0_sat_l(i, a, A) ∧ rd_entry0_sat_l(i, t, G) ∧ rd_entry0_sat_l(i, ξ, B) ∧
        rd_entry0_sat_l(i, S, D) ∧ rd_entry0_sat_l(i, g, H) ∧ rd_entry0_sat_l(i, η, Q)) →
        Momega_signed_comparison_d(κ, U, P, i, a, t, ξ, S, g, η)⟫

theoremₛ momega_signed_family_delta_l {d} (κ U P n A G B D H Q : Term d) :
    (momega_signed_family_m κ U P n A G B D H Q).IsDelta0 := by
  refine .conj (Formula.isTransitive_delta0 _) (.conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..)
    (.conj (.mem ..) (.conj (.mem ..) (.conj (.mem ..) ?_))))))
  refine .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.forallMem _ (.imp ?_ (momega_signed_comparison_delta_l ..))))))))
  exact .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

/-- 在被动序列语言中同时检查所有正负行。 -/
noncomputable def pr_momega_signed_family_m {d} (κ U P n A G B D H Q : Term d) : Formula 1 d :=
  pr_base_m (momega_signed_family_m κ U P n A G B D H Q)

theoremₛ pr_momega_signed_family_sat_l (k : M.Models KP) {c X E R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c X E R) (tr : M.TransitiveSet X) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d)
    (κ U P n A G B D H Q : Term d) :
    Formula.satisfies ρ (pr_momega_signed_family_m κ U P n A G B D H Q) ↔
      Momega_signed_family_d (κ.eval ρ).val (U.eval ρ).val (P.eval ρ).val (n.eval ρ).val
        (A.eval ρ).val (G.eval ρ).val (B.eval ρ).val (D.eval ρ).val (H.eval ρ).val (Q.eval ρ).val := by
  let I := kp_pair_l k
  exact (pr_base_sat_l I k hs tr ρ _ (momega_signed_family_delta_l ..)).trans (by
    simp only [momega_signed_family_sat_l k, pr_eval_l I (hs := hs)])

theoremₛ Momega_signed_family_d.row_l {κ U P n A G B D H Q i a t ξ S g η : M.Domain}
    (h : Momega_signed_family_d κ U P n A G B D H Q) (hi : M.mem i n)
    (ia : Rd_entry_d i a A) (it : Rd_entry_d i t G) (iξ : Rd_entry_d i ξ B)
    (iS : Rd_entry_d i S D) (ig : Rd_entry_d i g H) (iη : Rd_entry_d i η Q) :
    Momega_signed_comparison_d κ U P i a t ξ S g η := by
  obtain_dep ⟨tr, aU, gU, bU, dU, hU, qU, rows⟩ := h
  exact rows i hi a (rd_entry_transitive_l tr aU ia).2 t (rd_entry_transitive_l tr gU it).2
    ξ (rd_entry_transitive_l tr bU iξ).2 S (rd_entry_transitive_l tr dU iS).2
    g (rd_entry_transitive_l tr hU ig).2 η (rd_entry_transitive_l tr qU iη).2 ⟨ia, it, iξ, iS, ig, iη⟩

private theoremₛ momega_test_function_iff_l (k : M.Models KP) {κ U t : M.Domain}
    (tr : M.TransitiveSet U) (tU : M.mem t U) :
    Fn0_d κ U t ↔ M.IsSetFunction (kp_pair_l k) t ∧ M.IsDomainOf (kp_pair_l k) κ t := by
  constructor
  · intro h
    have f := fn0_function_l k h
    exact ⟨f.1, f.2.1⟩
  · rintro ⟨fn, dom⟩
    apply fn0_of_function_l k
    refine ⟨fn, dom, fun i hi => ?_⟩
    obtain_dep ⟨y, edge⟩ := (dom i).mp hi
    exact ⟨y, (rd_entry_transitive_l tr tU edge).2, edge⟩

/-- 在源序数高度处，否定原论域的四项由两个有界测试读取。 -/
theoremₛ momega_invalid_test_iff_l (k : M.Models KP) {κ L X U t ξ : M.Domain}
    (height : Ra_height_d L X) (tr : M.TransitiveSet U)
    (tU : M.mem t U) (tX : M.mem t X) (ξX : M.mem ξ X) :
    (¬ M.mem ξ L ∨ ¬ M.mem t X ∨ ¬ M.IsSetFunction (kp_pair_l k) t ∨
      ¬ M.IsDomainOf (kp_pair_l k) κ t) ↔ (¬ M.IsOrdinal ξ ∨ ¬ Fn0_d κ U t) := by
  have f := momega_test_function_iff_l (κ := κ) k tr tU
  constructor
  · rintro (bad | bad | bad | bad)
    · exact .inl (fun ord => bad ((height ξ).mpr ⟨ξX, ord⟩))
    · exact (bad tX).elim
    · exact .inr (fun map => bad ((f.mp map).1))
    · exact .inr (fun map => bad ((f.mp map).2))
  · rintro (bad | bad)
    · exact .inl (fun ξL => bad ((height ξ).mp ξL).2)
    · classical
      by_cases fn : M.IsSetFunction (kp_pair_l k) t
      · exact .inr (.inr (.inr (fun dom => bad (f.mpr ⟨fn, dom⟩))))
      · exact .inr (.inr (.inl fn))

/-- 有界比较与同一实际正片段决定原三元原子的极性。 -/
theoremₛ Momega_signed_comparison_d.atom_l (k : M.Models KP)
    {ω κ L X F U P i a t ξ S g η : M.Domain}
    (height : Ra_height_d L X) (tr : M.TransitiveSet U) (tU : M.mem t U)
    (tX : M.mem t X) (ξX : M.mem ξ X)
    (good : Momega_extender_atom_d k ω κ L X F S g η)
    (comparison : Momega_signed_comparison_d κ U P i a t ξ S g η) :
    Momega_extender_atom_d k ω κ L X F a t ξ ↔ M.mem i P := by
  rcases comparison with ⟨iP, rfl, rfl, rfl⟩ | ⟨no, bad | bad | ⟨rfl, rfl, diff⟩⟩
  · exact ⟨fun _ => iP, fun _ => good⟩
  · exact ⟨fun atom => (bad ((height ξ).mp atom.1).2).elim, fun h => (no h).elim⟩
  · refine ⟨fun atom => ?_, fun h => (no h).elim⟩
    obtain_dep ⟨_, _, C, fn, _, _⟩ := atom
    exact (bad (fn.retarget_l (fun _ _ edge => (rd_entry_transitive_l tr tU edge).2))).elim
  · exact ⟨fun atom => (diff (good.unique_l k atom)).elim, fun h => (no h).elim⟩

end YesMetaZFC.SetTheory.InnerModel
