import Conjectures.MathEncyclopedia.TransGammaReciprocal.Circuit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part114HoffmanBasis

-- SPDX-License-Identifier: Apache-2.0
/-!
# Reading arbitrary forms in comparison coordinates

A regular form gives a row by its expansion in any de Rham basis.
The normalized conjugacy on loops extends to all complex Betti columns
because integral loop columns span and are fixed by conjugation.
-/

noncomputable section
namespace GammaReciprocal
open Complex Matrix KaehlerDifferential
open OAI.NumberTheory.Transcendence Curves
open scoped ComplexConjugate

variable {K : IntermediateField ℚ ℂ} {A : Type} [CommRing A] [Algebra K A]
  {α : Type} [Fintype α] [DecidableEq α]

def letter (i : α) : Word α 1 := ⟨[i], le_rfl⟩

def reading {ω : α → Ω[A⁄K]} (hw : IsFormBasis ω) (w : Ω[A⁄K])
    (P : Matrix (Word α 1) (Word α 1) ℂ) : (Word α 1 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ i, (algebraMap K ℂ) (hw.basis.repr (classOf K A w) i) * (P *ᵥ v) (letter i)
  map_add' v u := by simp only [mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

omit [DecidableEq α] in
lemma reading_apply {ω : α → Ω[A⁄K]} (hw : IsFormBasis ω) (w : Ω[A⁄K])
    (P : Matrix (Word α 1) (Word α 1) ℂ) (v : Word α 1 → ℂ) :
    reading hw w P v = ∑ i,
      (algebraMap K ℂ) (hw.basis.repr (classOf K A w) i) * (P *ᵥ v) (letter i) := rfl

omit [DecidableEq α] in
lemma reading_mul {ω : α → Ω[A⁄K]} (hw : IsFormBasis ω) (w : Ω[A⁄K])
    (P M : Matrix (Word α 1) (Word α 1) ℂ) (v : Word α 1 → ℂ) :
    reading hw w (P*M) v = reading hw w P (M *ᵥ v) := by
  simp only [reading_apply, mulVec_mulVec]

omit [Fintype α] [DecidableEq α] in
lemma real_betti (b : PathBasis (Points K A) α) {x : Points K A} (γ : πpath x x) (i) :
    (b.betti ℂ 1 γ).coeff i = ((b.betti ℤ 1 γ).coeff i : ℂ) := by
  rw [← b.map_betti (Int.castRingHom ℂ)]
  simp only [Series.coeff_eq, Series.map_apply, Int.coe_castRingHom]

omit [Fintype α] [DecidableEq α] in
lemma conj_betti (b : PathBasis (Points K A) α) {x : Points K A} (γ : πpath x x) :
    conj ∘ (b.betti ℂ 1 γ).coeff = (b.betti ℂ 1 γ).coeff := by
  funext i
  rw [Function.comp_apply, real_betti b γ i, map_intCast]

section
variable [SmoothCurve K A]
variable (b : PathBasis (Points K A) α) {ω : α → Ω[A⁄K]} (hw : IsFormBasis ω)
  {x : Points K A}

lemma reading_loop (w : Ω[A⁄K]) (γ : πpath x x) :
    reading hw w (b.compGL ω 1 x x).val (b.betti ℂ 1 γ).coeff = regularWord γ [w] := by
  have : Curves.Perfect := Curves.Perfect.assembled
  have : CurveTopo := CurveTopo.assembled
  have : IsAnalyticCurve (Points K A) := analyticCurve
  have col (i : α) :
      ((b.compGL ω 1 x x).val *ᵥ (b.betti ℂ 1 γ).coeff) (letter i) =
        regularWord γ [ω i] := by
    rw [b.compGL_betti hw, Series.coeff_eq, regularHolonomy_apply _ _ (letter i).isLe]
    rfl
  rw [reading_apply]
  simp_rw [col]
  have he := congrArg ((LoopChar.eval γ).comp (HdR.integral x))
    (hw.basis.sum_repr (classOf K A w))
  simpa only [LinearMap.comp_apply, map_sum, map_smulₛₗ, IsFormBasis.basis_apply,
    LoopChar.eval_apply, LoopChar.smul_apply, smul_eq_mul, HdR.integral_classOf] using he

lemma conjugate_columns (w w' : Ω[A⁄K]) (z z' : ℂ)
    (h : ∀ γ : πpath x x, conj (regularWord γ [w] / z) = regularWord γ [w'] / z')
    (v : Word α 1 → ℂ) :
    conj (reading hw w (b.compGL ω 1 x x).val v / z) =
      reading hw w' (b.compGL ω 1 x x).val (conj ∘ v) / z' := by
  let P := (b.compGL ω 1 x x).val
  obtain ⟨f, rfl⟩ := Series.coeffEquiv.surjective v
  refine b.betti_induction x x (R := ℂ) (n := 1)
    (P := fun g => conj (reading hw w P g.coeff / z) =
      reading hw w' P (conj ∘ g.coeff) / z') ?_ ?_ ?_ f
  · intro g t hg ht
    have hc : (g+t).coeff = g.coeff + t.coeff := by
      funext i; simp only [Series.coeff_eq, Series.add_apply, Pi.add_apply]
    have hv : conj ∘ (g.coeff + t.coeff) = conj ∘ g.coeff + conj ∘ t.coeff := by
      funext i; simp only [Function.comp_apply, Pi.add_apply, map_add]
    rw [hc,hv,map_add,map_add,add_div,add_div,map_add,hg,ht]
  · intro r g hg
    have hc : (r • g).coeff = r • g.coeff := by
      funext i; simp only [Series.coeff_eq, Series.smul_apply, Pi.smul_apply]
    have hv : conj ∘ (r • g.coeff) = conj r • (conj ∘ g.coeff) := by
      funext i; simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [hc,hv,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_div_assoc,mul_div_assoc,map_mul,hg]
  · intro γ
    unfold P
    rw [conj_betti, reading_loop, reading_loop]
    exact h γ

end
end GammaReciprocal
