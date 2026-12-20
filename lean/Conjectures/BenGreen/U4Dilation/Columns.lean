import Conjectures.BenGreen.U4Dilation.Cover
import Conjectures.BenGreen.U4Dilation.Counting
import Conjectures.BenGreen.U4Dilation.Fit

namespace GreenDilation
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate Pointwise
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

variable {p n : ℕ} [Fact p.Prime] {K P C : ℝ}

structure Covered (K P : ℝ) (f : V p n → ℂ) (a : V p n)
    (J : V p n → Finset (Model p n)) (B : Finset (V p n)) : Prop where
  count : ∀ m, ((J m).card : ℝ) ≤ P^54
  few : K^40 * B.card ≤ (Fintype.card (V p n) : ℝ)
  hit : ∀ m ∉ B, ∀ ξ, (K^20)⁻¹ ≤ ‖wigner (centeredDeriv f a) m ξ‖ →
    ∃ j ∈ J m, ξ = atPoint j a

theorem cover_rows (h : Large p (boost K) P) (hk : 2 ≤ K)
    {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) {H : Finset (V p n)}
    (hH : (Fintype.card (V p n) : ℝ) ≤ K * H.card) :
    ∃ (H' : Finset (V p n)) (J : V p n → Finset (Model p n)) (B : V p n → Finset (V p n)),
      H' ⊆ H ∧ (Fintype.card (V p n) : ℝ) ≤ K^2 * H'.card ∧
      ∀ a ∈ H', Covered K P f a J (B a) := by
  choose J R hJ hR he using fun m => column_cover h hk (midProd_norm_le hf m)
  obtain ⟨H',hs,hd,hb⟩ := prune_rows hk R hH hR
  let B (a : V p n) := univ.filter fun m => a ∈ R m
  refine ⟨H',J,B,hs,hd,fun a ha => ⟨hJ,hb a ha,?_⟩⟩
  intro m hm ξ hξ
  rw [wigner_centeredDeriv_eq_wigner_midProd] at hξ
  exact he m a (fun h' => hm (mem_filter.mpr ⟨mem_univ _,h'⟩)) ξ hξ

variable {H : Finset (V p n)} {S : V p n → Finset (V p n)}
  {φ : V p n → V p n → V p n} {M : V p n → Mat p n} {f : V p n → ℂ}

def errorList (H : Finset (V p n)) (S : V p n → Finset (V p n))
    (φ : V p n → V p n → V p n) (M : V p n → Mat p n) (a : V p n) :=
  if a ∈ H then residuals (S a) (φ a) (M a) else ∅

lemma column_matches (h : Large p (boost K) P) (hk : 2 ≤ K)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hr : ∀ a ∈ H, Row K P (centeredDeriv f a) (S a) (φ a) (M a))
    {m : V p n} (hm : (Fintype.card (V p n) : ℝ) ≤ K^4 * (H.filter fun a => m ∈ S a).card) :
    ∃ (U : Submodule (ZMod p) (V p n)) (D : Finset (V p n)) (c : ZMod p),
      D ⊆ H ∧ Matches M (errorList H S φ M) m D ∧
      (Fintype.card (V p n) : ℝ) ≤ P^160 * Fintype.card U ∧
      ∀ v : U, (Fintype.card (V p n) : ℝ)^3 ≤ P^160 * (reps D c v.val).card := by
  let A := H.filter fun a => m ∈ S a
  let g (a : V p n) := φ a m
  have h0 : 0 < K := by linarith
  have hk' : K ≤ K^128 := base_le hk (by decide)
  have h1 : (Fintype.card (V p n) : ℝ) ≤ K^128 * A.card :=
    hm.trans (mul_le_mul_of_nonneg_right (base_pow hk (by decide)) (by positivity))
  have h2 (a) (ha : a ∈ A) : (K^128)⁻¹ ≤ ‖wigner (midProd f m) a (g a)‖ := by
    rw [← wigner_centeredDeriv_eq_wigner_midProd]
    obtain ⟨ha,hm⟩ := mem_filter.mp ha
    exact (inv_anti₀ h0 hk').trans ((hr a ha).peak m hm)
  obtain ⟨W,hw,hc⟩ := peak_chunk h.primeBound (midProd_norm_le hf m) (hk.trans hk') A g h1 h2
  obtain ⟨U,L,b,D,c,hD,he,_,hu,hd⟩ := chunk_probes h hc
  refine ⟨U,D,c,hD.trans (hw.trans (filter_subset _ _)),⟨L,b,?_⟩,?_,?_⟩
  · intro a ha
    obtain ⟨ha',hm'⟩ := mem_filter.mp (hw (hD ha))
    rw [errorList, ite_eq_left ha', ← he _ ha]
    exact mem_image_of_mem (fun x => M a x - φ a x) hm'
  · exact hu.trans (mul_le_mul_of_nonneg_right (base_pow h.twoP (by decide)) (by positivity))
  · intro v
    exact (hd v).trans (mul_le_mul_of_nonneg_right (base_pow h.twoP (by decide)) (by positivity))

theorem fit_rows (h : Large p (boost K) P) (hk : 2 ≤ K) (hc : 0 < C) (hs : RankStability C)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hH : (Fintype.card (V p n) : ℝ) ≤ K^2 * H.card)
    (hr : ∀ a ∈ H, Row K P (centeredDeriv f a) (S a) (φ a) (M a)) :
    ∃ (U : Mat p n) (T : V p n →ₗ[ZMod p] Mat p n) (B : Finset (V p n)),
      B ⊆ H ∧ (Fintype.card (V p n) : ℝ) ≤ P^640 * B.card ∧
      (∀ x, Sym (U + T x)) ∧
      ∀ x ∈ B, price (M x - (U + T x)) ≤ P^(160*rankExp C) := by
  obtain ⟨A,hA,ha⟩ := dense_columns hk S hH (fun a ha => (hr a ha).chunk.size)
  have hkp := (le_boost hk).trans h.le
  have h0 : 0 < K := by linarith
  have hp := h.pos
  have hP : P ≤ P^160 := base_le h.twoP (by decide)
  have h1 : (Fintype.card (V p n) : ℝ) ≤ P^160 * A.card :=
    hA.trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ h0.le hkp 4).trans
      (base_pow h.twoP (by decide))) (by positivity))
  have h2 (x) : ((errorList H S φ M x).card : ℝ) ≤ P^160 := by
    by_cases hx : x ∈ H
    · rw [errorList, ite_eq_left hx]
      exact (hr x hx).small.trans (base_pow h.twoP (by decide))
    rw [errorList, ite_eq_right hx,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨U,T,B,hB,hd,hu,he⟩ := fit_columns M (errorList H S φ M) A H hc hs h.primeBound
    (h.twoP.trans hP) (h.p_le.trans hP) h1 h2 (fun x hx => (hr x hx).symm)
      (fun m hm => column_matches h hk hf hr (ha m hm))
  rw [← pow_mul] at hd
  exact ⟨U,T,B,hB,hd,hu,fun x hx => (he x hx).trans_eq (pow_mul _ _ _).symm⟩

end
end GreenDilation
