import Conjectures.YesMetaSetTheory.SharpMomegaUniformFiniteAtomTrace.ActiveExtenderSignedMatrix
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite
import YesMetaZFC.SetTheory.Card.FiniteChoice

/-! # 内部有限个扩张子原子见证的收集

背景 ZF 先选片段、再选函数、最后选序数。后续选择读取前次选择的原图，
因此最终三列在每行仍给出同一个正见证，也核验原查询的指定极性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Momega_witness_row_d / momega_witness_row_m (ω κ L X F U P A G B i S g η) in M using k, k.1 :=
  ⟪Momega_extender_atom_d(ω, κ, L, X, F, S, g, η) ∧
    ∃ a ∈ X, ∃ t ∈ X, ∃ ξ ∈ X,
      rd_entry0_sat_l(i, a, A) ∧ rd_entry0_sat_l(i, t, G) ∧ rd_entry0_sat_l(i, ξ, B) ∧
      Momega_signed_comparison_d(κ, U, P, i, a, t, ξ, S, g, η)⟫

variable (k : M.Models KP) in
private set_predicate Momega_choose_piece_d / momega_choose_piece_m
    (ω κ L X F U P A G B i S) in M using k, k.1 :=
  ⟪∃ g ∈ X, ∃ η ∈ X, Momega_witness_row_d(ω, κ, L, X, F, U, P, A, G, B, i, S, g, η)⟫

variable (k : M.Models KP) in
private set_predicate Momega_choose_test_d / momega_choose_test_m
    (ω κ L X F U P A G B D i g) in M using k, k.1 :=
  ⟪∃ S ∈ X, ∃ η ∈ X, rd_entry0_sat_l(i, S, D) ∧
    Momega_witness_row_d(ω, κ, L, X, F, U, P, A, G, B, i, S, g, η)⟫

variable (k : M.Models KP) in
private set_predicate Momega_choose_bound_d / momega_choose_bound_m
    (ω κ L X F U P A G B D H i η) in M using k, k.1 :=
  ⟪∃ S ∈ X, ∃ g ∈ X, rd_entry0_sat_l(i, S, D) ∧ rd_entry0_sat_l(i, g, H) ∧
    Momega_witness_row_d(ω, κ, L, X, F, U, P, A, G, B, i, S, g, η)⟫

variable (Z : M.Models ZF)

/-- 从各行的存在性构造原源层的三张有限图，允许背景模型内部的非标准有限界。 -/
theoremₛ sharp4MOmega_choose_signed_rows_l {E α ω κ L X F U P A G B n : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (source : Ja_value_d E α X)
    {one : M.Domain} (oneX : M.mem one X) (hn : M.mem n ω)
    (each : ∀ i, M.mem i n → ∃ S, M.mem S X ∧ ∃ g, M.mem g X ∧ ∃ η, M.mem η X ∧
      Momega_witness_row_d (ZF.modelsKP Z) ω κ L X F U P A G B i S g η) :
    ∃ D H Q, M.mem D X ∧ M.mem H X ∧ M.mem Q X ∧ Fn0_d n X D ∧ Fn0_d n X H ∧ Fn0_d n X Q ∧
      ∀ i S g η, Rd_entry_d i S D → Rd_entry_d i g H → Rd_entry_d i η Q →
        Momega_witness_row_d (ZF.modelsKP Z) ω κ L X F U P A G B i S g η := by
  let ρ : Env M 10 := ⟨fun j => [B, G, A, P, U, F, X, L, κ, ω].get j, fun _ => X⟩
  let piece : BinarySchema 10 := {
    code := closedₛ (momega_choose_piece_m (.bound 11) (.bound 10) (.bound 9) (.bound 8)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have pieceSat i S : piece.denote ρ i S ↔ Momega_choose_piece_d (ZF.modelsKP Z) ω κ L X F U P A G B i S :=
    readₛ momega_choose_piece_sat_l (ZF.modelsKP Z) ..
  obtain_dep ⟨D, df, selectedPiece⟩ := ZF.finite_uniformize_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn piece ρ (Y := X) (by
    intro i hi
    obtain_dep ⟨S, sX, rest⟩ := each i hi
    exact ⟨S, sX, (pieceSat i S).mpr rest⟩)

  let σ := ρ.push D
  let test : BinarySchema 11 := {
    code := closedₛ (momega_choose_test_m (.bound 12) (.bound 11) (.bound 10) (.bound 9)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have testSat i g : test.denote σ i g ↔ Momega_choose_test_d (ZF.modelsKP Z) ω κ L X F U P A G B D i g :=
    readₛ momega_choose_test_sat_l (ZF.modelsKP Z) ..
  obtain_dep ⟨H, hf, selectedTest⟩ := ZF.finite_uniformize_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn test σ (Y := X) (by
    intro i hi
    obtain_dep ⟨S, sX, iS⟩ := df.2.2 i hi
    obtain_dep ⟨g, gX, η, ηX, row⟩ := (pieceSat i S).mp (selectedPiece i S iS)
    exact ⟨g, gX, (testSat i g).mpr ⟨S, sX, η, ηX, iS, row⟩⟩)

  let τ := σ.push H
  let bound : BinarySchema 12 := {
    code := closedₛ (momega_choose_bound_m (.bound 13) (.bound 12) (.bound 11) (.bound 10)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have boundSat i η : bound.denote τ i η ↔ Momega_choose_bound_d (ZF.modelsKP Z) ω κ L X F U P A G B D H i η :=
    readₛ momega_choose_bound_sat_l (ZF.modelsKP Z) ..
  obtain_dep ⟨Q, qf, selectedBound⟩ := ZF.finite_uniformize_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn bound τ (Y := X) (by
    intro i hi
    obtain_dep ⟨g, gX, ig⟩ := hf.2.2 i hi
    obtain_dep ⟨S, sX, η, ηX, iS, row⟩ := (testSat i g).mp (selectedTest i g ig)
    exact ⟨η, ηX, (boundSat i η).mpr ⟨S, sX, g, gX, iS, ig, row⟩⟩)

  have cl := (ja_value_closed_l (ZF.models_kpi_l Z) oa source).1
  refine ⟨D, H, Q, rd_finite_seq_mem_l Z hw cl oneX hn df, rd_finite_seq_mem_l Z hw cl oneX hn hf,
    rd_finite_seq_mem_l Z hw cl oneX hn qf, fn0_of_function_l (ZF.modelsKP Z) df, fn0_of_function_l (ZF.modelsKP Z) hf,
    fn0_of_function_l (ZF.modelsKP Z) qf, ?_⟩
  intro i S g η iS ig iη
  obtain_dep ⟨S', _, g', _, iS', ig', row⟩ := (boundSat i η).mp (selectedBound i η iη)
  have eqS := df.1.2 i S' S iS' iS
  have eqg := hf.1.2 i g' g ig' ig
  simpa only [eqS, eqg] using row

end YesMetaZFC.SetTheory.InnerModel
