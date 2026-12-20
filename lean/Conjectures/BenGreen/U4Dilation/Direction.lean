import Conjectures.BenGreen.U4Dilation.Mode
import Conjectures.BenGreen.U4Dilation.Pigeon

namespace GreenDilation
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate Pointwise
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

variable {p n : ℕ} [Fact p.Prime] {P K C η : ℝ}

lemma affine_frequency (S : Mat p n) (T : V p n →ₗ[ZMod p] Mat p n)
    (z : Five (V p n)) (j : Five (Model p n)) :
    ∃ (b : V p n) (L : Mat p n), ∀ x,
      alt5 (fun i => atPoint (j i) x - (S + T x) (z i)) = b + L x := by
  refine ⟨alt5 (fun i => (j i).2 - S (z i)),alt5 (fun i => (j i).1 - T.flip (z i)),?_⟩
  intro x
  simp only [alt5, atPoint, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply]
  abel

theorem common_mode (hp : 0 < P) (f : V p n → ℂ) (S : Mat p n)
    (T : V p n →ₗ[ZMod p] Mat p n) (J : V p n → Finset (Model p n)) (H : Finset (V p n))
    (hH : (Fintype.card (V p n) : ℝ) ≤ P^640 * H.card)
    (hJ : ∀ m, ((J m).card : ℝ) ≤ P^54)
    (hm : ∀ x ∈ H, (Fintype.card (V p n) : ℝ)^5 ≤ P^215 *
      ((univ.filter (modeGood f (S + T x) x J η)).card : ℝ)) :
    ∃ (b : V p n) (L : Mat p n) (D : Finset (V p n)),
      (Fintype.card (V p n) : ℝ) ≤ P^1125 * D.card ∧
      ∀ x ∈ D, η ≤ ‖fourierCoeff (quadMod (centeredDeriv f x) (S + T x)) (b + L x)‖ := by
  have h1 (x) (hx : x ∈ H) :
      (Fintype.card (Five (V p n)) : ℝ) ≤ P^215 *
        ((univ.filter (modeGood f (S + T x) x J η)).card : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact hm x hx
  obtain ⟨z,W,_,hW,hz⟩ := fix_positions
    (fun x => modeGood f (S + T x) x J η) H hp hH h1
  let R (x : V p n) (j : Five (Model p n)) :=
    η ≤ ‖fourierCoeff (quadMod (centeredDeriv f x) (S + T x))
      (alt5 (fun i => atPoint (j i) x - (S + T x) (z i)))‖
  obtain ⟨j,D,hD,hj⟩ := fix_models R W hp hW (fun i => J (z i)) (fun i => hJ _) hz
  obtain ⟨b,L,he⟩ := affine_frequency S T z j
  exact ⟨b,L,D,hD,fun x hx => by rw [← he]; exact hj x hx⟩

def amplitudeExp (C : ℝ) := 160 * rankExp C + 135 + 7

theorem strong_derivatives (h : Large p (boost K) P) (hk : 2 ≤ K) (hc : 0 < C)
    (hs : RankStability C) {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {H : Finset (V p n)} {A : V p n → Finset (V p n)} {φ : V p n → V p n → V p n}
    {M : V p n → Mat p n} (hH : (Fintype.card (V p n) : ℝ) ≤ K * H.card)
    (hr : ∀ a ∈ H, Row K P (centeredDeriv f a) (A a) (φ a) (M a)) :
    ∃ (S : Mat p n) (T : V p n →ₗ[ZMod p] Mat p n) (b : V p n) (L : Mat p n)
      (D : Finset (V p n)), (∀ x, Sym (S + T x)) ∧
      (Fintype.card (V p n) : ℝ) ≤ P^1125 * D.card ∧
      ∀ x ∈ D, (P^amplitudeExp C)⁻¹ ≤
        ‖fourierCoeff (quadMod (centeredDeriv f x) (S + T x)) (b + L x)‖ := by
  obtain ⟨H',J,B,h1,hd,hcov⟩ := cover_rows h hk hf hH
  obtain ⟨S,T,U,hU,hu,hsym,hq⟩ :=
    fit_rows h hk hc hs hf hd (fun x hx => hr x (h1 hx))
  obtain ⟨x,hx⟩ := dense_ne hd
  have hkp := (le_boost hk).trans h.le
  obtain ⟨b,L,D,hD,hm⟩ := common_mode h.pos f S T J U hu (hcov x hx).count
    (fun a ha => row_modes h.primeBound hk hkp hf (hr a (h1 (hU ha))) (hcov a (hU ha))
      (hsym a) (hq a ha))
  exact ⟨S,T,b,L,D,hsym,hD,hm⟩

end
end GreenDilation
