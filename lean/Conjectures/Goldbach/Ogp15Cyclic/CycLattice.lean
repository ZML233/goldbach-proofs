import Conjectures.Goldbach.Ogp15Cyclic.CycBase

noncomputable section
namespace Cyc
open Matrix Module ProfiniteInt SiegelSpace

variable {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]

variable {j : Matrix κ κ ℝ} {J : Matrix I I ℝ} {v : κ → ℤ} {n : ℕ}

def HasExactPeriod (n : ℕ) (v : κ → ℤ) : Prop :=
  ∀ m : ℤ, (∃ w : κ → ℤ, m • v = n • w) → (n : ℤ) ∣ m

structure LatticeTest (j : Matrix κ κ ℝ) (J : Matrix I I ℝ) (n : ℕ) (v : κ → ℤ) where
  a : Matrix I κ ℤ
  b : Matrix κ I ℤ
  p : Matrix I I ℤ
  ha : IsComplexTorusHom j J a
  hb : IsComplexTorusHom J j b
  hp : IsComplexTorusHom J J p
  split : b * a = 1
  lands : a * b * p = p
  reach : ∃ u, p *ᵥ u = a *ᵥ v
  small : ∀ x, ∃ k : ℤ, ∃ w : κ → ℤ, b *ᵥ (p *ᵥ x) = k • v + n • w

omit [Fintype κ] [DecidableEq κ] in
lemma lattice_killed (m : ℤ) (h : ∀ i, (n : ℤ) ∣ m * v i) :
    ∃ w : κ → ℤ, m • v = n • w := by
  choose w hw using h
  refine ⟨w, ?_⟩
  funext i
  simpa only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] using hw i

omit [Fintype κ] in
lemma scalar_multiple [Nontrivial κ] (hv : HasExactPeriod n v)
    {m : ℤ} (h : ∀ z : κ → ℤ, ∃ k : ℤ, ∃ w : κ → ℤ, m • z = k • v + n • w) :
    (n : ℤ) ∣ m := by
  apply hv m
  apply lattice_killed
  intro i
  obtain ⟨t, ne⟩ := exists_ne i
  obtain ⟨k, w, hw⟩ := h (Pi.single t 1)
  have h₁ := congrFun hw t
  have h₂ := congrFun hw i
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.add_apply,
    nsmul_eq_mul] at h₁
  simp only [Pi.smul_apply, Pi.single_eq_of_ne ne.symm, smul_eq_mul, mul_zero,
    Pi.add_apply, nsmul_eq_mul] at h₂
  simp only [Pi.mul_apply, Pi.natCast_apply] at h₁ h₂
  refine ⟨w t * v i - w i * v t, ?_⟩
  linear_combination v i * h₁ - v t * h₂

namespace LatticeTest
variable (T : LatticeTest j J n v)

omit [DecidableEq I] in
theorem eigen {z : Matrix I I ℤ} (h : Commute T.p z) :
    ∃ k : ℤ, ∃ y : I → ℤ, z *ᵥ (T.a *ᵥ v) = k • (T.a *ᵥ v) + n • y := by
  obtain ⟨x, hx⟩ := T.reach
  obtain ⟨k, w, hw⟩ := T.small (z *ᵥ x)
  refine ⟨k, T.a *ᵥ w, ?_⟩
  rw [← mulVec_smul, ← mulVec_smul, ← mulVec_add, ← hw,
    mulVec_mulVec _ T.b, mulVec_mulVec _ T.a, ← Matrix.mul_assoc, T.lands,
    ← hx, mulVec_mulVec, mulVec_mulVec, h.eq]

omit [DecidableEq I] in
theorem extract (hv : HasExactPeriod n v) {d : ℕ}
    (h : ∃ w : I → ℤ, d • (T.a *ᵥ v) = n • w) : n ∣ d := by
  obtain ⟨w, hw⟩ := h
  have eq := congrArg (T.b *ᵥ ·) hw
  rw [mulVec_smul, mulVec_mulVec, T.split, one_mulVec, mulVec_smul] at eq
  exact Int.natCast_dvd_natCast.mp (hv d ⟨T.b *ᵥ w, by simpa using eq⟩)

omit [DecidableEq I] in
theorem trace_factor (y : Matrix I I ℤ) :
    (y * T.p).trace = (T.b * T.p * y * T.a).trace := by
  rw [trace_mul_comm (T.b * T.p * y) T.a]
  simp only [← Matrix.mul_assoc, T.lands, trace_mul_comm y T.p]

omit [DecidableEq I] in
theorem trace_div [Nontrivial κ] (hv : HasExactPeriod n v) (hs : MatScalar j)
    {y : Matrix I I ℤ} (hy : IsComplexTorusHom J J y) :
    (n : ℤ) ∣ (y * T.p).trace := by
  obtain ⟨m, he⟩ := hs _ (((T.hb.mul T.hp).mul hy).mul T.ha)
  have hm : (n : ℤ) ∣ m := by
    apply scalar_multiple hv
    intro x
    simpa only [← mulVec_mulVec, smul_mulVec, one_mulVec] using
      (show ∃ k : ℤ, ∃ w : κ → ℤ, (m • (1 : Matrix κ κ ℤ)) *ᵥ x = k • v + n • w from by
        rw [← he]
        simp only [← mulVec_mulVec]
        exact T.small _)
  rw [T.trace_factor y, he, trace_smul, smul_eq_mul]
  exact dvd_mul_of_dvd_left hm _

theorem low [Nontrivial κ] (hv : HasExactPeriod n v) (hs : MatScalar j)
    {N : ℕ} {R : Subring (Matrix I I ℤ)} (den : Matrix.HasTraceDenominator R N)
    (mem : T.p ∈ R) (hom : ∀ z ∈ R, IsComplexTorusHom J J z) : n ∣ N := by
  apply Int.natCast_dvd_natCast.mp
  apply hv N
  apply lattice_killed
  intro i
  obtain ⟨u, hu⟩ := T.reach
  let X := vecMulVec u (Pi.single i (1 : ℤ)) * T.b
  obtain ⟨y, hy, eq⟩ := den.exists_projection X
  have hd := T.trace_div hv hs (hom y hy)
  have step : (X * T.p).trace = v i := by
    rw [trace_mul_comm X T.p]
    dsimp only [X]
    rw [← Matrix.mul_assoc, trace_mul_comm _ T.b, mul_vecMulVec, mul_vecMulVec, hu,
      mulVec_mulVec, T.split, one_mulVec, trace_vecMulVec, dotProduct_single, mul_one]
  rwa [eq _ mem, step] at hd

end LatticeTest
end Cyc
