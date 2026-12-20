import Conjectures.MathEncyclopedia.TransGammaReciprocal.Transfer

-- SPDX-License-Identifier: Apache-2.0
/-!
# A nontrivial dilation of the Tate period

The cyclotomic character over ℚ surjects onto the 2-adic units.
Some positive power of a lift of 3 fixes the given number field.
We read this character on the multiplicative group, using the
matrix argument of TransCatalan.Frames (Apache-2.0) at log(1) = 0.
-/

noncomputable section
namespace GammaReciprocal
open Matrix
open OAI.NumberTheory.Transcendence Arith.Local Curves Drive MixedTate.Hoffman.Arithmetic
open scoped ComplexConjugate

variable (K : IntermediateField ℚ ℂ)

private theorem choose_dilation [NumberField K] :
    ∃ (s : GK K) (D : ℕ), 1 < D ∧ (cycQ 2 s.val).val = (D : ℤ_[2]) := by
  have hu : IsUnit ((3:ℕ) : ℤ_[2]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
  obtain ⟨g,hg⟩ := cycQ_surjective 2 hu.unit
  obtain ⟨d,hd,-,hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := GK K) Subgroup.FiniteIndex.index_ne_zero g
  refine ⟨⟨g^d,hm⟩, 3^d, one_lt_pow₀ (by decide) hd.ne', ?_⟩
  change (cycQ 2 (g^d)).val = _
  rw [map_pow, hg, Units.val_pow_eq_pow_val, hu.unit_spec, Nat.cast_pow]

private def trivialLog : PadicLogarithms.LogData K Unit where
  alpha _ := 1
  mem _ := K.one_mem
  ell _ := 0
  exp_ell _ := by simp

variable {K}

private theorem tate_entry (V : Vertex K (Word Unit 1)) (s : GK K)
    (hg : ∀ (n : ℕ) [NeZero n],
      (GeneralLinearGroup.map (ZHat.mod n) (V.gal s)).val =
        Matrix.reindex GM.wordEquiv GM.wordEquiv
          !![(modCyc n s.val).val, (trivialLog K).kum n s (); 0, 1]) :
    proj2 ((V.gal s).val GM.letter GM.letter) = (cycQ 2 s.val).val := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have entry (m : ℕ) [NeZero m] (f : ℤ_[2] →+* ZMod m) :
      f (proj2 ((V.gal s).val GM.letter GM.letter)) = (modCyc m s.val).val := by
    erw [← RingHom.comp_apply, ZHat.eq_mod m (f.comp proj2), ← GeneralLinearGroup.map_apply, hg]
    simp
  rw [entry (2^n), cycQ_toZModPow]

private theorem tate_edge (V : Vertex K (Word Unit 1)) (s : GK K) (D : ℕ)
    (hp : V.P = (GM.matrix 0).P)
    (hg : proj2 ((V.gal s).val GM.letter GM.letter) = (D : ℤ_[2]))
    (e : ℤ_[2] →+* ℂ) (G : Graph) (h : Action V s e G) :
    G.edge tatePeriod (tatePeriod * D) := by
  have a := h GM.letter GM.letter
  rw [hp, Units.val_mul, Matrix.mul_apply, GM.sumWord] at a
  simpa [GM.matrix_apply, GeneralLinearGroup.map_apply, RingHom.comp_apply, hg] using a

theorem joint_dilation [NumberField K] {ι : Type} [DecidableEq ι] [Fintype ι]
    (hI : Complex.I ∈ K) (V : Vertex K ι)
    (hV : V.Ready False) (hc : Continuous V.gal) (e : ℤ_[2] →+* ℂ) :
    ∃ (s : GK K) (D : ℕ) (G H : Graph), 1 < D ∧ Fixes K G ∧ Fixes K H ∧
      Action V s e G ∧ Action V s ((starRingEnd ℂ).comp e) H ∧
      H.edge tatePeriod (tatePeriod * D) := by
  have : CurveTopo := CurveTopo.assembled
  have : Curves.Perfect := Curves.Perfect.assembled
  have : FreeLine := FreeLine.assembled
  have : ProGalois := ProGalois.assembled
  have : CoverReadyQual := CoverReadyQual.assembled
  obtain ⟨s,D,hD,hχ⟩ := choose_dilation K
  obtain ⟨G,hG,aG,-⟩ := joint Drive.Closure.assembled LoopD.DQual.assembled V V
    hV hV hc hc s e
  obtain ⟨U,-,-,-,hp,hg⟩ := GM.exists_frame (trivialLog K) () (fun _ => rfl)
  have hl := (tate_entry (U.vertex 1) s (fun n _ => hg n s)).trans hχ
  have hU : (U.vertex 1).Ready False :=
    CoverReady.ready (dense_of_I_mem hI) (Cover.unit (GM.line K)) U 1
  obtain ⟨H,hH,aH,aU⟩ := joint Drive.Closure.assembled LoopD.DQual.assembled V (U.vertex 1)
    hV hU hc (U.continuous_gal 1) s ((starRingEnd ℂ).comp e)
  exact ⟨s,D,G,H,hD,hG,hH,aG,aH,tate_edge _ _ _ hp hl _ H aU⟩

end GammaReciprocal
