import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceProjection
import YesMetaZFC.SetTheory.Filter.OntoProjection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasurePush

/-! # 所属模型内的单坐标测度推前

用所属模型内的实际幂集分离推前超滤，并证明源模型中的极大性。
每个测度测试精确使用原分量中的逆像。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 双射下每个源内集合都有一个源内像，取逆像恢复同一个集合。 -/
theoremₛ js_phalanx_coordinate_image_l {ω c P R D κ f B : M.Domain}
    (hω : M.IsOmega ω) (ht : M.TransitiveSet P) (code : Smem_d (kp_pair_l (ZF.modelsKP Z)) c P R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω P R) (hκ : M.mem κ P) (hf : M.mem f P)
    (bf : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D κ) (hB : M.mem B P) (sub : M.MemberSubset B D) :
    ∃ A, M.mem A P ∧ M.MemberSubset A κ ∧ Pull_d D f A B := by
  let ρ : Env M 2 := ⟨Fin.cases f (fun _ => B), fun _ => κ⟩
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m .newest (.bound 1) (.bound 2)) }
  have read x : φ.denote ρ x ↔ ∃ s, M.mem s B ∧ Rd_entry_d s x f := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨A, hA, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω ht code theory φ
    (by simp only [schema_read, φ]; exact .existsMem _ (rd_entry0_delta_l ..))
    ρ (Fin.cases hf (fun _ => hB)) hκ
  have ff := fn0_of_function_l (ZF.modelsKP Z) bf.1.1
  refine ⟨A, hA, fun x hx => ((spec x).mp hx).1, fun s => ⟨?_, ?_⟩⟩
  · intro hs
    obtain_dep ⟨x, hx, sx⟩ := ff.2.1 s (sub s hs)
    exact ⟨sub s hs, x, (spec x).mpr ⟨hx, (read x).mpr ⟨s, hs, sx⟩⟩, sx⟩
  · rintro ⟨_, x, hx, sx⟩
    obtain_dep ⟨t, htB, tx⟩ := (read x).mp ((spec x).mp hx).2
    exact bf.1.2 t s x tx sx ▸ htB

/-- 一坐标列空间的相对幂集经实际关系纤维给出同一源中 κ 的相对幂集。 -/
theoremₛ js_phalanx_project_power_l {ω c P R D κ f S : M.Domain}
    (hω : M.IsOmega ω) (ht : M.TransitiveSet P) (code : Smem_d (kp_pair_l (ZF.modelsKP Z)) c P R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω P R) (hκ : M.mem κ P) (hD : M.mem D P) (hf : M.mem f P)
    (bf : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D κ) (hS : M.mem S P) (power : Source_d P D S) :
    ∃ Q, M.mem Q P ∧ Source_d P κ Q := by
  let ρ : Env M 1 := ⟨fun _ => f, fun _ => f⟩
  let φ : BinarySchema 1 := {
    code := closedₛ Formula.existsMem .newest (rd_entry0_m .newest (.bound 2) (.bound 3)) }
  have read x B : φ.denote ρ x B ↔ ∃ s, M.mem s B ∧ Rd_entry_d s x f := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨G, hG, _, spec⟩ := sc_relation_source_l Z hω ht code theory φ
    (by simp only [schema_read, φ]; exact .existsMem _ (rd_entry0_delta_l ..)) ρ (fun _ => hf) hκ hS
  obtain_dep ⟨Q, hQ, fibers⟩ := (theory.algebra_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) ht code).fibers G S hG hS
  refine ⟨Q, hQ, fun A => ⟨?_, ?_⟩⟩
  · intro hA
    obtain_dep ⟨B, _, fiber⟩ := (fibers A).mp hA
    exact ⟨ht Q hQ A hA, fun x hx => ((spec x B).mp ((fiber x).mp hx)).1⟩
  · rintro ⟨hA, sub⟩
    obtain_dep ⟨B, hB, pb⟩ := sc_pull_l (kp_pair_l (ZF.modelsKP Z)) Z hω ht code theory hD hf hA
    have hBS := (power B).mpr ⟨hB, fun s hs => ((pb s).mp hs).1⟩
    have ff := fn0_of_function_l (ZF.modelsKP Z) bf.1.1
    refine (fibers A).mpr ⟨B, hBS, fun x => ⟨?_, ?_⟩⟩
    · intro hx
      obtain_dep ⟨s, _, sx⟩ := bf.2 x (sub x hx)
      exact (spec x B).mpr ⟨sub x hx, hBS, (read x B).mpr ⟨s, (pb.value_l ff sx).mpr hx, sx⟩⟩
    · intro hx
      obtain_dep ⟨s, hs, sx⟩ := (read x B).mp ((spec x B).mp hx).2.2
      exact (pb.value_l ff sx).mp hs

/-- 投影保留同一测度分量的完整成员方程及所属模型内的极大性。 -/
theoremₛ js_phalanx_project_ultra_l {ω c P R D κ f V S Q : M.Domain}
    (hω : M.IsOmega ω) (ht : M.TransitiveSet P) (code : Smem_d (kp_pair_l (ZF.modelsKP Z)) c P R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω P R) (hκ : M.mem κ P) (hD : M.mem D P) (hf : M.mem f P)
    (bf : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D κ) (hV : M.mem V P)
    (hS : M.mem S P) (sourcePower : Source_d P D S)
    (hQ : M.mem Q P) (targetPower : Source_d P κ Q)
    (maximal : Maximal_d (ℳ := rt_model_l P ⟨⟨κ, hκ⟩⟩) ⟨D, hD⟩ ⟨V, hV⟩) :
    ∃ U, ∃ hU : M.mem U P, Ed_push_d D κ V f U ∧
      Maximal_d (ℳ := rt_model_l P ⟨⟨κ, hκ⟩⟩) ⟨κ, hκ⟩ ⟨U, hU⟩ := by
  let nx : Nonempty {x // M.mem x P} := ⟨⟨κ, hκ⟩⟩
  let N := rt_model_l P nx
  have ultra := sf_maximal_relative_l Z hω ht code theory nx ⟨D, hD⟩ ⟨V, hV⟩ ⟨S, hS⟩ sourcePower maximal
  let ρ : Env M 3 := ⟨Fin.cases V (Fin.cases D (fun _ => f)), fun _ => κ⟩
  let φ : UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.forallMem (.bound 3)
      (.iff (.mem .newest (.bound 1)) (Formula.existsMem (.bound 2)
        (rd_entry0_m (.bound 1) .newest (.bound 6))))) }
  have read A : φ.denote ρ A ↔ ∃ B, M.mem B V ∧ ∀ s, M.mem s D →
      (M.mem s B ↔ ∃ x, M.mem x A ∧ Rd_entry_d s x f) := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨U, hU, us⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω ht code theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_entry0_delta_l ..)))))
    ρ (Fin.cases hV (Fin.cases hD (fun _ => hf))) hQ
  have law A : M.mem A U ↔ M.mem A Q ∧ ∃ B, M.mem B V ∧ Pull_d D f A B := by
    refine (us A).trans (and_congr_right fun _ => (read A).trans ⟨?_, ?_⟩)
    · rintro ⟨B, hBV, hb⟩
      exact ⟨B, hBV, fun s => ⟨fun hs =>
        ⟨ultra.base.bounds B hBV s hs, (hb s (ultra.base.bounds B hBV s hs)).mp hs⟩,
        fun ⟨hs, hx⟩ => (hb s hs).mpr hx⟩⟩
    · rintro ⟨B, hB, hb⟩
      exact ⟨B, hB, fun s hs => (hb s).trans (and_iff_right hs)⟩
  have ff := fn0_of_function_l (ZF.modelsKP Z) bf.1.1
  have image {B : M.Domain} (hBX : M.mem B P) (sub : M.MemberSubset B D) :
      ∃ A, M.mem A Q ∧ Pull_d D f A B := by
    obtain_dep ⟨A, hAX, aκ, pb⟩ := js_phalanx_coordinate_image_l Z hω ht code theory hκ hf bf hBX sub
    exact ⟨A, (targetPower A).mpr ⟨hAX, aκ⟩, pb⟩
  have push : Ed_push_d D κ V f U := by
    intro A
    refine ⟨fun ha => ⟨((targetPower A).mp ((law A).mp ha).1).2, ((law A).mp ha).2⟩, ?_⟩
    rintro ⟨sub, B, hBV, pb⟩
    obtain_dep ⟨A', hA', pb'⟩ := image (ht V hV B hBV) (ultra.base.bounds B hBV)
    have eq : A' = A := Z.1.eq_of_same_members A' A fun x => by
      by_cases hx : M.mem x κ
      · obtain_dep ⟨s, _, sx⟩ := bf.2 x hx
        exact (pb'.value_l ff sx).symm.trans (pb.value_l ff sx)
      · exact iff_of_false (fun h => hx (((targetPower A').mp hA').2 x h)) (fun h => hx (sub x h))
    exact (law A).mpr ⟨eq ▸ hA', B, hBV, pb⟩
  obtain_dep ⟨S', sourcePower', field⟩ := sc_source_field_l (kp_pair_l (ZF.modelsKP Z)) Z hω ht code theory hD
  have eqS := Z.1.eq_of_same_members S' S fun B => (sourcePower' B).trans (sourcePower B).symm
  have rel : Rel_ultra_d D S V := ⟨eqS ▸ field, ultra.base,
    fun B hB => (sourcePower B).mpr ⟨ht V hV B hB, ultra.base.bounds B hB⟩,
    fun B C hB hC inc => ultra.upward B C hB ((sourcePower C).mp hC).1 ((sourcePower C).mp hC).2 inc,
    ultra.proper, fun B C hB hC diff => ultra.decides B C ((sourcePower B).mp hB).1
      ((sourcePower B).mp hB).2 ((sourcePower C).mp hC).1 diff⟩
  have projected : Rel_ultra_d κ Q U := rel_ultra_pull_onto_l Z.1 ff
    (fun x hx => (bf.2 x hx).imp fun _ h => h.2) (fun A hA => ((targetPower A).mp hA).2)
    (fun B hB => image ((sourcePower B).mp hB).1 ((sourcePower B).mp hB).2)
    (fun A hA => by
      obtain_dep ⟨B, hBX, pb⟩ := sc_pull_l (kp_pair_l (ZF.modelsKP Z)) Z hω ht code theory hD hf ((targetPower A).mp hA).1
      exact ⟨B, (sourcePower B).mpr ⟨hBX, fun s hs => ((pb s).mp hs).1⟩, pb⟩)
    (fun A hA => ((law A).mp hA).1)
    (fun A B hA pb => push.member_l Z.1 ((targetPower A).mp hA).2 pb) rel
  let κ' : N.Domain := ⟨κ, hκ⟩
  let U' : N.Domain := ⟨U, hU⟩
  have subset (A B : N.Domain) : N.MemberSubset A B ↔ M.MemberSubset A.val B.val :=
    ⟨fun h x hx => h ⟨x, ht A.val A.property x hx⟩ hx, fun h x hx => h x.val hx⟩
  have isFilter : IsFilter_d (ℳ := N) κ' U' := by
    refine ⟨fun A ha => (subset A κ').mpr (projected.base.bounds A.val ha), projected.base.top, ?_, ?_⟩
    · intro A B hA inc Bκ
      exact projected.upward A.val B.val hA ((targetPower B.val).mpr ⟨B.property, (subset B κ').mp Bκ⟩)
        ((subset A B).mp inc)
    · intro A B hA hB
      obtain_dep ⟨C, hC, ca, cb⟩ := projected.base.meet A.val B.val hA hB
      let C' : N.Domain := ⟨C, ht U hU C hC⟩
      exact ⟨C', hC, (subset C' A).mpr ca, (subset C' B).mpr cb⟩
  have proper : Proper_d (ℳ := N) U' := by
    intro A hA
    obtain_dep ⟨a, ha⟩ := projected.proper A.val hA
    exact ⟨⟨a, ht A.val A.property a ha⟩, ha⟩
  refine ⟨U, hU, push, isFilter, proper, ?_⟩
  intro W isW properW incl A hA
  have hAQ := (targetPower A.val).mpr ⟨A.property, (subset A κ').mp (isW.1 A hA)⟩
  obtain_dep ⟨B, hB, diff⟩ := projected.field.diff A.val hAQ
  rcases projected.decides A.val B hAQ hB diff with hAU | hBU
  · exact hAU
  · let B' : N.Domain := ⟨B, ((targetPower B).mp hB).1⟩
    obtain_dep ⟨C, hC, ca, cb⟩ := isW.2.2.2 A B' hA (incl B' hBU)
    obtain_dep ⟨x, hx⟩ := properW C hC
    exact (((diff x.val).mp (cb x hx)).2 (ca x hx)).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
