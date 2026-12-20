import YesMetaZFC.SetTheory.Filter.Relative
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # Neeman 4.6.3 的部分测度完全延伸

以容许代数中测度一的集合表示二值部分测度。向上闭包中的每个集合
都带有一个原测度一见证。完全延伸条件恰好使这个实际闭包成为超滤。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project

universe u
variable {M : Structure.{u}}

set_predicate PrikryLarge_d / prikry_large_m (U A) in M :=
  ⟪∃ W ∈ U, W ⊆ A⟫

set_predicate PrikryMeasureComplete_d / prikry_measure_complete_m (D U) in M :=
  ⟪∀ A, A ⊆ D → PrikryLarge_d(U, A) ∨
    ∃ W ∈ U, ∀ x ∈ W, x ∈ D ∧ x ∉ A⟫

theorem PrikryLarge_d.mono_l {U A B : M.Domain}
    (large : PrikryLarge_d U A) (sub : M.MemberSubset A B) :
    PrikryLarge_d U B := by
  obtain ⟨W, hW, WA⟩ := large
  exact ⟨W, hW, fun x hx => sub x (WA x hx)⟩

/-- 两个测度一见证的公共细化仍见证实际交集的大性。 -/
theorem PrikryLarge_d.inter_l {D U A B C : M.Domain}
    (base : FilterZF.Base_d D U) (left : PrikryLarge_d U A) (right : PrikryLarge_d U B)
    (cut : ∀ x, M.mem x C ↔ M.mem x A ∧ M.mem x B) : PrikryLarge_d U C := by
  obtain ⟨V, hV, VA⟩ := left
  obtain ⟨W, hW, WB⟩ := right
  obtain ⟨E, hE, EV, EW⟩ := base.meet V W hV hW
  exact ⟨E, hE, fun x hx => (cut x).mpr ⟨VA x (EV x hx), WB x (EW x hx)⟩⟩

/-- 由分离得到生成的实际超滤，保留每个成员的原测度一见证。 -/
theoremₛ prikry_measure_extension_l (Z : M.Models ZF) {D U : M.Domain}
    (base : FilterZF.Base_d D U) (proper : FilterZF.Proper_d U)
    (complete : PrikryMeasureComplete_d D U) :
    ∃ V, FilterZF.Maximal_d D V ∧
      ∀ A, M.mem A V ↔ M.MemberSubset A D ∧ PrikryLarge_d U A := by
  let k := ZF.modelsKP Z
  obtainₛ V, read := ⟪A ∈ 𝒫(D) | PrikryLarge_d(U, A)⟫
  have filt : FilterZF.IsFilter_d D V := by
    refine ⟨fun A hA => ((read A).mp hA).1, (read D).mpr ⟨fun _ h => h,
      D, base.top, fun _ h => h⟩, ?_, ?_⟩
    · intro A B hA AB BD
      exact (read B).mpr ⟨BD, ((read A).mp hA).2.mono_l AB⟩
    · intro A B hA hB
      obtain ⟨C, cut⟩ := KP.intersection_exists_d k A B
      have CD : M.MemberSubset C D := fun x hx => ((read A).mp hA).1 x ((cut x).mp hx).1
      have hC := PrikryLarge_d.inter_l base ((read A).mp hA).2 ((read B).mp hB).2 cut
      exact ⟨C, (read C).mpr ⟨CD, hC⟩, fun x hx => ((cut x).mp hx).1,
        fun x hx => ((cut x).mp hx).2⟩
  have hf : FilterZF.Proper_d V := by
    intro A hA
    obtain ⟨W, hW, WA⟩ := ((read A).mp hA).2
    obtain ⟨x, hx⟩ := proper W hW
    exact ⟨x, WA x hx⟩
  refine ⟨V, FilterZF.maximal_of_decides_d k filt hf ?_, read⟩
  intro A C AD comp
  rcases complete A AD with large | ⟨W, hW, wc⟩
  · exact Or.inl ((read A).mpr ⟨AD, large⟩)
  · exact Or.inr ((read C).mpr
      ⟨fun x hx => ((comp x).mp hx).1, W, hW, fun x hx => (comp x).mpr (wc x hx)⟩)

/-- 4.6.6 的单轮应答值域包含原测度一集合。每个合法出招都能得到
    属于出招集合和应答值域的同一个点。 -/
theorem prikry_response_range_large_l {D U Y : M.Domain}
    (complete : PrikryMeasureComplete_d D U) (sub : M.MemberSubset Y D)
    (response : ∀ W, M.mem W U → ∃ x, M.mem x W ∧ M.mem x Y) : PrikryLarge_d U Y := by
  rcases complete Y sub with large | ⟨W, hW, outside⟩
  · exact large
  · obtain ⟨x, hx, hY⟩ := response W hW
    exact ((outside x hx).2 hY).elim

/-- 给定实际单轮应答图，从其值域分离出可由原部分测度查询的子集。
    在该子集取到一个点时，可回读使应答取该值的合法出招。 -/
theoremₛ prikry_response_image_l (Z : M.Models ZF) {D U H : M.Domain}
    (complete : PrikryMeasureComplete_d D U)
    (response : M.IsSetFunctionFromTo (InnerModel.kp_pair_l (ZF.modelsKP Z)) H U D)
    (legal : ∀ A x, M.PairMember (InnerModel.kp_pair_l (ZF.modelsKP Z)) A x H → M.mem x A) :
    ∃ Y, (∀ x, M.mem x Y ↔ ∃ A, M.mem A U ∧
      M.PairMember (InnerModel.kp_pair_l (ZF.modelsKP Z)) A x H) ∧ PrikryLarge_d U Y := by
  let I := InnerModel.kp_pair_l (ZF.modelsKP Z)
  obtainₛ Y, sep := ⟪x ∈ D | ∃ A ∈ U, ⟨A, x⟩[_] ∈ H⟫ using I
  have read x : M.mem x Y ↔ ∃ A, M.mem A U ∧ M.PairMember I A x H :=
    (sep x).trans ⟨And.right, fun ⟨A, hA, Ax⟩ => ⟨response.output_mem_of_pairMember Ax, A, hA, Ax⟩⟩
  have large := prikry_response_range_large_l complete (fun x hx => ((sep x).mp hx).1)
    (fun A hA => (response.2.2 A hA).elim fun x hx => ⟨x, legal A x hx.2, (read x).mpr ⟨A, hA, hx.2⟩⟩)
  exact ⟨Y, read, large⟩

end YesMetaZFC.SetTheory.LargeCardinal
