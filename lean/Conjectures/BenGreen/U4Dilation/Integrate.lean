import Conjectures.BenGreen.U4Dilation.Direction

namespace GreenDilation
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate Pointwise
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

variable {p n : ℕ} [Fact p.Prime] {P C : ℝ}
open Conjectures.BenGreen.U4Transfer
open Conjectures.BenGreen.U4Transfer.U4IntegrationBridge

def Correlates (f : V p n → ℂ) (c : ℝ) : Prop :=
  ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
    c ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V p n, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖

lemma Correlates.mono {f : V p n → ℂ} {c d : ℝ} (h : Correlates f c) (hd : d ≤ c) :
    Correlates f d := by
  obtain ⟨ψ,hψ,hc⟩ := h
  exact ⟨ψ,hψ,hd.trans hc⟩

lemma integrate_dense (hp : 5 ≤ p) {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (S : Mat p n) (T : V p n →ₗ[ZMod p] Mat p n) (b : V p n) (L : Mat p n)
    (D : Finset (V p n)) (hs : ∀ x, Sym (S + T x))
    {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (hd : (Fintype.card (V p n) : ℝ) * θ ≤ D.card)
    (hm : ∀ x ∈ D, η ≤ ‖fourierCoeff (quadMod (centeredDeriv f x) (S + T x)) (b + L x)‖) :
    Correlates f (θ^216 * η^432) := by
  let c := (2:ZMod p)⁻¹
  let U := c • T
  let R := c • L
  let e : V p n ≃ V p n := Equiv.smulRight (Reflection.two_ne hp)
  have he (x : V p n) : c • e x = x := inv_smul_smul₀ (Reflection.two_ne hp) x
  have hu (x : V p n) : U x = T (c • x) := (map_smul T c x).symm
  have hl (x : V p n) : R x = L (c • x) := (map_smul L c x).symm
  have hs' (x : V p n) : Sym (S + U x) := by rw [hu]; exact hs _
  obtain ⟨ψ,hψ,hcorr⟩ := u4_integration_bridge p hp n f hf S U b R hs'
  refine ⟨ψ,hψ,le_trans ?_ hcorr⟩
  apply l2_avg_pow_216_ge_of_dense_set _ (D.image e) hθ hη
  · rw [card_image_of_injective D e.injective, ← cardVR]
    exact hd
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  rw [← fourierCoeff_quadMod_eq_u4IntCoeff, hu, hl, he]
  exact hm _ hx

def totalExp (C : ℝ) := 1125 * 216 + amplitudeExp C * 432

theorem large_core {q : ℝ} (h : Large p (boost (q^128)) P) (hq : 2 ≤ q)
    (hc : 0 < C) (hs : RankStability C) {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hu : 4*q⁻¹ ≤ rawFourth f) :
    Correlates f (P^totalExp C)⁻¹ := by
  have hk : 2 ≤ q^128 := hq.trans (base_le hq (by decide))
  obtain ⟨H,A,φ,M,hd,hr⟩ := make_rows h hq (le_boost hk) hf hu
  obtain ⟨S,T,b,L,D,hsym,hD,hm⟩ := strong_derivatives h hk hc hs hf hd hr
  have h0 := h.pos
  have hd' : (Fintype.card (V p n) : ℝ) * (P^1125)⁻¹ ≤ D.card := by
    rw [mul_comm, inv_mul_le_iff₀ (by positivity)]
    exact hD
  have hi := integrate_dense h.primeBound hf S T b L D hsym
    (by positivity : 0 ≤ (P^1125)⁻¹) (by positivity : 0 ≤ (P^amplitudeExp C)⁻¹) hd' hm
  rw [inv_pow, inv_pow, ← mul_inv, ← pow_mul, ← pow_mul, ← pow_add] at hi
  exact hi

end
end GreenDilation
