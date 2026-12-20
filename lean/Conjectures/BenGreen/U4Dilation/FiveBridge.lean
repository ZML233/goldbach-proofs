import Conjectures.BenGreen.U4Five
import Conjectures.BenGreen.U4Dilation.Shear
import Conjectures.BenGreen.U4Dilation.FiveParams

namespace GreenDilation
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate Pointwise
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

variable {p n : ℕ} [Fact p.Prime] {K P : ℝ} {r : ℕ}

abbrev Five (X : Type) := Fin 5 → X

def alt5 {X : Type} [AddCommGroup X] (x : Five X) : X :=
  x 0 - x 1 + x 2 - x 3 + x 4

def fiveGood (g : V p n → ℂ) (A : Finset (V p n × V p n)) (B : Finset (V p n))
    (e d : ℝ) (z : Five (V p n)) : Prop :=
  ∃ ξ : Five (V p n), (∀ i, i ≠ 2 → (z i,ξ i) ∈ A) ∧ z 2 ∉ B ∧
    e ≤ ‖wigner g (z 2) (ξ 2)‖ ∧ d ≤ ‖fourierCoeff g (alt5 ξ)‖

private lemma raw_five (hp : 5 ≤ p) {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (A : Finset (V p n × V p n)) (k : ℝ) (ha : A.Nonempty)
    (hs : (A.card : ℝ) ≤ Fintype.card (V p n)) (hk : 1 ≤ k)
    (hadd : ((A+A).card : ℝ) ≤ k * Fintype.card (V p n))
    (t : ℝ) (ht : 0 < t) (hw : ∀ z ∈ A, t ≤ ‖wigner g z.1 z.2‖) :
    let N := (Fintype.card (V p n) : ℝ)
    let u := t * A.card / N
    let M := ((A.image Prod.snd).card : ℝ)
    let e := u^4 / (16 * Real.sqrt k)
    ∀ B : Finset (V p n), (B.card : ℝ) ≤ u^8 * N / 256 → (∀ z ∈ A, z.1 ∉ B) →
    u^4 * e^10 * N^5 / 8 ≤ ((univ.filter (fiveGood g A B e (u^2 / (2*Real.sqrt M)))).card : ℝ) := by
  simp only [cardVR, add_def, wigner, dotV, eChar_std] at hs hadd hw
  unfold fiveGood
  simp only [cardVR, wigner, Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge.fourierCoeff,
    alt5, dotV, eChar_std]
  exact Conjectures.BenGreen.U4Five p hp n g hg A k ha hs hk hadd t ht hw

/-- Application with polynomial peak threshold and a separate frequency cost. -/
lemma apply_five (hp : 5 ≤ p) (hk : 2 ≤ K) (hkp : K ≤ P)
    {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    (A : Finset (V p n × V p n)) (B : Finset (V p n))
    (hs : (A.card : ℝ) ≤ Fintype.card (V p n))
    (hl : (Fintype.card (V p n) : ℝ) ≤ K^2 * A.card)
    (hadd : ((A+A).card : ℝ) ≤ K^2 * Fintype.card (V p n))
    (hw : ∀ z ∈ A, K⁻¹ ≤ ‖wigner g z.1 z.2‖)
    (hm : ((A.image Prod.snd).card : ℝ) ≤ P^r)
    (hb : K^40 * B.card ≤ (Fintype.card (V p n) : ℝ)) (hab : ∀ z ∈ A, z.1 ∉ B) :
    (K^215)⁻¹ * (Fintype.card (V p n) : ℝ)^5 ≤
      ((univ.filter (fiveGood g A B (K^20)⁻¹ (P^(r+7))⁻¹)).card : ℝ) := by
  let N := (Fintype.card (V p n) : ℝ)
  let M := ((A.image Prod.snd).card : ℝ)
  let u := K⁻¹ * A.card / N
  let e := u^4 / (16 * Real.sqrt (K^2))
  have h0 : 0 < K := by linarith
  have hn : 0 < N := by unfold N; positivity
  have ha : A.Nonempty := by
    by_contra! h
    rw [h, card_empty,Nat.cast_zero,mul_zero] at hl
    exact hn.not_ge hl
  have hm0 : 0 < M := Nat.cast_pos.mpr (ha.image _).card_pos
  have hu : (K^3)⁻¹ ≤ u := five_density hk hn hl
  have he : (K^20)⁻¹ ≤ e := five_epsilon hk hu
  have hd := five_amplitude hk hkp hu hm hm0
  have h1 := raw_five hp hg A (K^2) ha hs (one_le_pow₀ (by linarith)) hadd K⁻¹
    (by positivity) hw B (five_bad hk hn hu hb (by positivity)) hab
  refine (five_number hk hn hu he).trans (h1.trans (Nat.cast_le.mpr (card_le_card ?_)))
  intro z hz
  obtain ⟨hz,ξ,hξ,hb',he',hd'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,ξ,hξ,hb',he.trans he',hd.trans hd'⟩

end
end GreenDilation
