import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOwnerMeasure.PhalanxMeasureProjection

/-! # 同一坐标投影的非主性与短交

把原拥有者内的短函数列沿坐标图一次送回原分量。原分量给出的交集经同一
坐标图得到目标短交。单点集的逆像仍是单点集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_phalanx_project_nonprincipal_l {P D κ f V U : M.Domain}
    (ht : M.TransitiveSet P) (hκ : M.mem κ P) (hD : M.mem D P) (hV : M.mem V P) (hU : M.mem U P)
    (bf : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D κ) (push : Ed_push_d D κ V f U)
    (maximal : Maximal_d (ℳ := rt_model_l P ⟨⟨κ, hκ⟩⟩) ⟨D, hD⟩ ⟨V, hV⟩)
    (free : Ed_nonprincipal_d (M := rt_model_l P ⟨⟨κ, hκ⟩⟩) ⟨V, hV⟩) :
    Ed_nonprincipal_d (M := rt_model_l P ⟨⟨κ, hκ⟩⟩) ⟨U, hU⟩ := by
  let N := rt_model_l P ⟨⟨κ, hκ⟩⟩
  intro x A single hA
  obtain_dep ⟨_, B, hBV, pb⟩ := (push A.val).mp hA
  let B' : N.Domain := ⟨B, ht V hV B hBV⟩
  obtain_dep ⟨s, hs⟩ := maximal.2.1 B' hBV
  have value (t : N.Domain) (htB : N.mem t B') : Rd_entry_d t.val x.val f := by
    obtain_dep ⟨_, y, hy, ty⟩ := (pb t.val).mp htB
    have eq := (single ⟨y, ht A.val A.property y hy⟩).mp hy
    exact (congrArg Subtype.val eq) ▸ ty
  apply free s B' ?_ hBV
  exact fun t => ⟨fun htB => Subtype.ext (bf.1.2 t.val s.val x.val (value t htB) (value s hs)),
    fun eq => eq.symm ▸ hs⟩

theoremₛ js_phalanx_project_complete_l {ω c P R D κ f V U : M.Domain}
    (hω : M.IsOmega ω) (ht : M.TransitiveSet P) (code : Smem_d (kp_pair_l (ZF.modelsKP Z)) c P R)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω P R) (hκ : M.mem κ P) (hD : M.mem D P) (hf : M.mem f P)
    (bf : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D κ) (hV : M.mem V P) (hU : M.mem U P)
    (push : Ed_push_d D κ V f U)
    (complete : Ed_complete_d (M := rt_model_l P ⟨⟨κ, hκ⟩⟩) ⟨κ, hκ⟩ ⟨D, hD⟩ ⟨V, hV⟩) :
    Ed_complete_d (M := rt_model_l P ⟨⟨κ, hκ⟩⟩) ⟨κ, hκ⟩ ⟨κ, hκ⟩ ⟨U, hU⟩ := by
  let nx : Nonempty {x // M.mem x P} := ⟨⟨κ, hκ⟩⟩
  let N := rt_model_l P nx
  let v : N.Domain := ⟨V, hV⟩
  let u : N.Domain := ⟨U, hU⟩
  intro μ hμ g gg
  have bf' := fn0_of_function_l (ZF.modelsKP Z) bf.1.1
  have gg' := (rt_fn_l ht nx Z.1 μ u g).mp gg
  let ρ : Env M 4 := ⟨Fin.cases g.val (Fin.cases U (Fin.cases D (fun _ => f))), fun _ => D⟩
  let φ : BinarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 3) (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (Formula.forallMem (.bound 5) (.iff (.mem .newest (.bound 2)) (Formula.existsMem (.bound 1)
        (rd_entry0_m (.bound 1) .newest (.bound 8)))))) }
  have read i B : φ.denote ρ i B ↔ ∃ A, M.mem A U ∧ Rd_entry_d i A g.val ∧
      ∀ s, M.mem s D → (M.mem s B ↔ ∃ x, M.mem x A ∧ Rd_entry_d s x f) := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_forallMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨G, hG, gG, select⟩ := sc_uniform_source_l Z hω ht code theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..)
        (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_entry0_delta_l ..))))))
    ρ (Fin.cases g.property (Fin.cases hU (Fin.cases hD (fun _ => hf)))) μ.property hV
    (fun i hi => by
      obtain_dep ⟨A, hAU, ia⟩ := gg'.2.1 i hi
      obtain_dep ⟨_, B, hBV, pb⟩ := (push A).mp hAU
      exact ⟨B, hBV, (read i B).mpr ⟨A, hAU, ia, fun s hs => (pb s).trans (and_iff_right hs)⟩⟩)
  let G' : N.Domain := ⟨G, hG⟩
  have gG' := (rt_fn_l ht nx Z.1 μ v G').mpr gG
  have coordinate {s x : M.Domain} (sx : Rd_entry_d s x f) {i A B : N.Domain}
      (ig : Rd_entry_d i A g) (iG : Rd_entry_d i B G') : M.mem s B.val ↔ M.mem x A.val := by
    have ia := (rt_entry_l ht nx Z.1 i A g).mp ig
    have ib := (rt_entry_l ht nx Z.1 i B G').mp iG
    obtain_dep ⟨A', _, ia', sel⟩ := (read i.val B.val).mp (select i.val B.val ib)
    have same := (fn0_function_l (ZF.modelsKP Z) gg').1.2 i.val A' A.val ia' ia
    subst A'
    refine (sel s (bf'.bound_l sx).1).trans ⟨?_, fun hx => ⟨x, hx, sx⟩⟩
    rintro ⟨y, hy, sy⟩
    exact (fn0_function_l (ZF.modelsKP Z) bf').1.2 s y x sy sx ▸ hy
  obtain_dep ⟨B, hB, spec⟩ := complete μ hμ G' gG'
  have sub : M.MemberSubset B.val D := fun s hs => ((spec ⟨s, ht B.val B.property s hs⟩).mp hs).1
  obtain_dep ⟨A, hA, aκ, pb⟩ := js_phalanx_coordinate_image_l Z hω ht code theory hκ hf bf B.property sub
  refine ⟨⟨A, hA⟩, (push.member_l Z.1 aκ pb).mpr hB, fun x => ⟨?_, ?_⟩⟩
  · intro xA
    have xκ := aκ x.val xA
    obtain_dep ⟨s, hs, sx⟩ := bf.2 x.val xκ
    let s' : N.Domain := ⟨s, ht D hD s hs⟩
    have sB := (pb.value_l bf' sx).mpr xA
    refine ⟨xκ, fun i hi C hCU ic => ?_⟩
    obtain_dep ⟨E, hEV, ie⟩ := gG.2.1 i.val hi
    let E' : N.Domain := ⟨E, ht V hV E hEV⟩
    have ie' := (rt_entry_l ht nx Z.1 i E' G').mpr ie
    exact (coordinate sx ic ie').mp (((spec s').mp sB).2 i hi E' hEV ie')
  · rintro ⟨xκ, all⟩
    obtain_dep ⟨s, hs, sx⟩ := bf.2 x.val xκ
    let s' : N.Domain := ⟨s, ht D hD s hs⟩
    apply (pb.value_l bf' sx).mp
    refine (spec s').mpr ⟨hs, fun i hi E hEV ie => ?_⟩
    obtain_dep ⟨A, hAU, ia⟩ := gg'.2.1 i.val hi
    let A' : N.Domain := ⟨A, ht U hU A hAU⟩
    have ia' := (rt_entry_l ht nx Z.1 i A' g).mpr ia
    exact (coordinate sx ia' ie).mpr (all i hi A' hAU ia')

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
