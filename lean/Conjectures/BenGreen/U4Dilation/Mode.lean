import Conjectures.BenGreen.U4Dilation.FiveBridge

namespace GreenDilation
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate Pointwise
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

variable {p n : ℕ} [Fact p.Prime] {K P : ℝ} {r : ℕ}

def modeGood (f : V p n → ℂ) (Q : Mat p n) (a : V p n) (J : V p n → Finset (Model p n))
    (η : ℝ) (z : Five (V p n)) : Prop :=
  ∃ j : Five (Model p n), (∀ i, j i ∈ J (z i)) ∧
    η ≤ ‖fourierCoeff (quadMod (centeredDeriv f a) Q)
      (alt5 (fun i => atPoint (j i) a - Q (z i)))‖

variable {f : V p n → ℂ} {a : V p n} {J : V p n → Finset (Model p n)}
    {S B : Finset (V p n)} {φ : V p n → V p n} {M Q : Mat p n}

private lemma get_mode (hp : 5 ≤ p) (hk : 2 ≤ K)
    (hr : Row K P (centeredDeriv f a) S φ M) (hc : Covered K P f a J B)
    (hs : Sym Q) {z : Five (V p n)} {η : ℝ}
    (hz : fiveGood (quadMod (centeredDeriv f a) Q) (trimmed S B φ Q) B (K^20)⁻¹ η z) :
    modeGood f Q a J η z := by
  obtain ⟨ξ,hξ,hb,he,hd⟩ := hz
  have h0 : 0 < K := by linarith
  have h (i : Fin 5) : ∃ j ∈ J (z i), ξ i = atPoint j a - Q (z i) := by
    by_cases hi : i = 2
    · subst i
      rw [wigner_quadMod hp _ _ hs] at he
      obtain ⟨j,hj,hj'⟩ := hc.hit (z 2) hb _ he
      exact ⟨j,hj,by rw [← hj',add_sub_cancel_right]⟩
    obtain ⟨hz,hb',he'⟩ := mem_trimmed.mp (hξ i hi)
    have hl : (K^20)⁻¹ ≤ ‖wigner (centeredDeriv f a) (z i) (φ (z i))‖ :=
      (inv_anti₀ h0 (base_le hk (by decide))).trans (hr.peak _ hz)
    obtain ⟨j,hj,hj'⟩ := hc.hit (z i) hb' _ hl
    exact ⟨j,hj,by rw [← hj']; exact he'⟩
  choose j hj hj' using h
  exact ⟨j,hj,by rw [← funext hj']; exact hd⟩

theorem row_modes (hp : 5 ≤ p) (hk : 2 ≤ K) (hkp : K ≤ P)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hr : Row K P (centeredDeriv f a) S φ M)
    (hc : Covered K P f a J B) (hs : Sym Q) (hq : price (M-Q) ≤ P^r) :
    (Fintype.card (V p n) : ℝ)^5 ≤ P^215 *
      ((univ.filter (modeGood f Q a J (P^(r+135+7))⁻¹)).card : ℝ) := by
  let A := trimmed S B φ Q
  let g := quadMod (centeredDeriv f a) Q
  have h0 : 0 < K := by linarith
  have hp' := h0.trans_le hkp
  have h1 : (A.card : ℝ) ≤ Fintype.card (V p n) := by
    rw [trimmed_size]
    exact Nat.cast_le.mpr (card_le_univ _)
  have h2 : (Fintype.card (V p n) : ℝ) ≤ K^2 * A.card := by
    rw [trimmed_size]
    exact delete_size hk hr.chunk.size hc.few (by positivity)
      (by exact_mod_cast (card_le_card_sdiff_add_card (s := S) (t := B))) (by positivity)
  have h3 (z) (hz : z ∈ A) : K⁻¹ ≤ ‖wigner g z.1 z.2‖ := by
    obtain ⟨h,_,he⟩ := mem_trimmed.mp hz
    unfold g
    rw [wigner_quadMod hp _ Q hs, he, sub_add_cancel]
    exact hr.peak _ h
  have h4 := apply_five hp hk hkp (quadMod_norm_le (centeredDeriv_norm_le hf a) Q) A B h1 h2
    (trimmed_add B Q hr.chunk) h3 (trimmed_frequencies B hr hq) hc.few
    (fun _ hx => (mem_trimmed.mp hx).2.1)
  rw [inv_mul_le_iff₀ (by positivity)] at h4
  refine h4.trans (mul_le_mul (pow_le_pow_left₀ h0.le hkp _) (Nat.cast_le.mpr
    (card_le_card ?_)) (by positivity) (by positivity))
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _,get_mode hp hk hr hc hs (mem_filter.mp hz).2⟩

end
end GreenDilation
