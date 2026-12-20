import Conjectures.BenGreen.U4Rank
import Conjectures.BenGreen.U4Transfer

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical BigOperators
open Conjectures.BenGreen.U4Transfer.QuadLift

abbrev V (p n : ℕ) := Fin n → ZMod p
abbrev Mat (p n : ℕ) := V p n →ₗ[ZMod p] V p n

variable {p n : ℕ} [Fact p.Prime]

lemma cardV (p n : ℕ) [Fact p.Prime] : Fintype.card (V p n) = p^n := by
  simp [V, ZMod.card]

lemma cardVR (p n : ℕ) [Fact p.Prime] : (Fintype.card (V p n) : ℝ) = (p : ℝ)^n := by
  rw [cardV, Nat.cast_pow]

def rk (A : Mat p n) := (Module.finrank (ZMod p) (LinearMap.range A) : ℝ)

lemma rk_nonneg (A : Mat p n) : 0 ≤ rk A := Nat.cast_nonneg _

lemma rk_add (A B : Mat p n) : rk (A+B) ≤ rk A + rk B := by
  unfold rk
  exact_mod_cast ((Submodule.finrank_mono (LinearMap.range_add_le A B)).trans
    (finrank_sup_le_add _ _) :
    Module.finrank (ZMod p) (LinearMap.range (A+B)) ≤
      Module.finrank (ZMod p) (LinearMap.range A) + Module.finrank (ZMod p) (LinearMap.range B))

lemma rk_neg (A : Mat p n) : rk (-A) = rk A := by rw [rk, LinearMap.range_neg]; rfl

lemma rk_sub (A B : Mat p n) : rk (A-B) ≤ rk A + rk B := by
  rw [sub_eq_add_neg]
  exact (rk_add _ _).trans_eq (by rw [rk_neg])

lemma rk_comm (A B : Mat p n) : rk (A-B) = rk (B-A) := by
  rw [← rk_neg, neg_sub]

def Sym (M : Mat p n) := ∀ x y, dotV (M x) y = dotV (M y) x

def symmMap (p n : ℕ) : Mat p n →ₗ[ZMod p] Mat p n :=
  { toFun := symmetrizeLinear
    map_add' := by
      intro A B
      apply LinearMap.ext
      intro x
      funext i
      simp only [symmetrizeLinear, transposeLinear, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dotV_add_left]
      ring
    map_smul' := by
      intro c A
      apply LinearMap.ext
      intro x
      funext i
      simp only [symmetrizeLinear, transposeLinear, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dotV_smul_left, RingHom.id_apply]
      ring }

omit [Fact p.Prime] in
lemma symmMap_symm (M : Mat p n) : Sym (symmMap p n M) := symmetrizeLinear_symm M

lemma symmMap_error (hp : 5 ≤ p) {M : Mat p n} (h : Sym M) (A : Mat p n) :
    rk (M - symmMap p n A) ≤ 2 * rk (M - A) := by
  unfold rk
  exact_mod_cast finrank_sub_symmetrize_le hp M A h

def RankStability (C : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (n : ℕ) (G : Type) [AddCommGroup G]
    [Fintype G] [Module (ZMod p) G] (F : G → Mat p n), ∃ L : G →ₗ[ZMod p] Mat p n,
      (𝔼 x, rk (F x - L x)) ≤ C * (𝔼 x, 𝔼 y, rk (F x + F y - F (x+y)))

private lemma matrix_rk (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    (M.rank : ℝ) = rk (Matrix.toLin' M) := rfl

theorem rank_stability : ∃ C : ℝ, 0 < C ∧ RankStability C := by
  obtain ⟨C, hc, H⟩ := Conjectures.BenGreen.U4Rank
  refine ⟨C, hc, ?_⟩
  intro p _ hp n G _ _ _ F
  obtain ⟨L, hL⟩ := H p hp n n G (fun x => LinearMap.toMatrix' (F x))
  let T : G →ₗ[ZMod p] Mat p n :=
    (Matrix.toLin'.toAddEquiv.toAddMonoidHom.comp L).toZModLinearMap p
  refine ⟨T, ?_⟩
  have hT (x : G) : Matrix.toLin' (L x) = T x := rfl
  simp only [matrix_rk, map_add, map_sub, Matrix.toLin'_toMatrix', hT] at hL
  simp only [Fintype.expect_eq_sum_div_card, ← sum_div]
  have hg : (0:ℝ) < Fintype.card G := by positivity
  field_simp
  linarith only [hL]

end
end GreenDilation
