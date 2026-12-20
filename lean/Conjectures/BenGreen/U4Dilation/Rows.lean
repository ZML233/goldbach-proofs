import Conjectures.BenGreen.U4Dilation.Peaks
import Conjectures.BenGreen.U4Dilation.SmallGraph
import Conjectures.BenGreen.U4Dilation.Probes

namespace GreenDilation
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate Pointwise
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

variable {p n : ℕ} [Fact p.Prime] {q K P T : ℝ}

def residuals (S : Finset (V p n)) (φ : V p n → V p n) (M : Mat p n) :=
  S.image fun x => M x - φ x

lemma residual_count (S : Finset (V p n)) (φ : V p n → V p n) (M : Mat p n)
    (b : V p n) {D : Finset (V p n)} (hd : D ⊆ S) (he : ∀ x ∈ D, φ x = M x + b) :
    (residuals S φ M).card * D.card ≤ (pairs S φ - pairs S φ).card := by
  let E := residuals S φ M
  have h (e) (h : e ∈ E) : ∃ x ∈ S, M x - φ x = e := mem_image.mp h
  choose! w hw hw' using h
  let F (x : V p n) := (x,φ x)
  let A (t : V p n × V p n) := F (w t.1) - F t.2
  let B (z : V p n × V p n) := M z.1 - z.2
  have hb (t : V p n × V p n) (ht : t ∈ E ×ˢ D) : B (A t) = t.1 + b := by
    obtain ⟨h1,h2⟩ := mem_product.mp ht
    change M (w t.1 - t.2) - (φ (w t.1) - φ t.2) = _
    rw [map_sub, he _ h2]
    conv_rhs => rw [← hw' _ h1]
    abel
  rw [← card_product]
  refine card_le_card_of_injOn A ?_ ?_
  · intro t ht
    obtain ⟨h1,h2⟩ := mem_product.mp ht
    exact sub_mem_sub (mem_pairs (hw _ h1)) (mem_pairs (hd h2))
  intro t ht u hu e
  have hh : t.1 = u.1 := add_right_cancel ((hb t ht).symm.trans ((congrArg B e).trans (hb u hu)))
  have hi : w t.1 - t.2 = w u.1 - u.2 := congrArg Prod.fst e
  rw [hh] at hi
  exact Prod.ext hh (sub_right_injective hi)

structure Row (K P : ℝ) (g : V p n → ℂ) (S : Finset (V p n)) (φ : V p n → V p n)
    (M : Mat p n) : Prop where
  chunk : Chunk K S φ
  peak : ∀ x ∈ S, K⁻¹ ≤ ‖wigner g x (φ x)‖
  symm : Sym M
  small : ((residuals S φ M).card : ℝ) ≤ P^135

lemma row_of_chunk (h : Large p T P) (hK : K ≤ T) (hk : 2 ≤ K)
    {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) {S : Finset (V p n)} {φ : V p n → V p n}
    (hs : Chunk K S φ) (hφ : ∀ x ∈ S, K⁻¹ ≤ ‖wigner g x (φ x)‖) :
    ∃ M, Row K P g S φ M := by
  have h0 := h.pos
  have hK0 : 0 < K := by linarith
  have hkp := hK.trans h.le
  obtain ⟨U,L,b,D,c,hD,hL,hsize,_⟩ := chunk_probes h (hs.mono hK)
  have h1 (x) (hx : x ∈ D) : P⁻¹ ≤ ‖wigner g x (L x + b)‖ := by
    rw [← hL x hx]
    exact (inv_anti₀ hK0 hkp).trans (hφ x (hD hx))
  rw [cardVR, ← inv_mul_le_iff₀ (by positivity : 0 < P^14)] at hsize
  obtain ⟨M,a,A,hM,ha,he,hA⟩ := symmetrize_affine_graph h.primeBound hg D L b
    (inv_pos.mpr h0) (by positivity : 0 < (P^14)⁻¹) hsize h1
  have hs' (x) (hx : x ∈ A) : φ x = M x + a := (hL x (ha hx)).trans (he x hx)
  have hh := residual_count S φ M a (ha.trans hD) hs'
  rw [inv_pow, inv_pow, ← mul_inv, ← pow_mul, ← pow_add, inv_mul_le_iff₀ (by positivity),
    ← cardVR] at hA
  have hN : (0:ℝ) < Fintype.card (V p n) := by positivity
  refine ⟨M, hs, hφ, hM, ?_⟩
  apply le_of_mul_le_mul_right _ hN
  calc
    _ ≤ ((residuals S φ M).card : ℝ) * (P^134 * A.card) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    _ = P^134 * ((residuals S φ M).card * (A.card : ℝ)) := by ring
    _ ≤ P^134 * ((pairs S φ - pairs S φ).card : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by positivity)
    _ ≤ P^134 * (P * Fintype.card (V p n)) := mul_le_mul_of_nonneg_left
      ((hs.mono hkp).diff.trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast card_le_univ S) h0.le)) (by positivity)
    _ = _ := by ring

theorem make_rows (h : Large p T P) (hq : 2 ≤ q) (ht : q^128 ≤ T)
    {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hu : 4*q⁻¹ ≤ rawFourth f) :
    ∃ (H : Finset (V p n)) (S : V p n → Finset (V p n)) (φ : V p n → V p n → V p n)
      (M : V p n → Mat p n), (Fintype.card (V p n) : ℝ) ≤ q^128 * H.card ∧
      ∀ a ∈ H, Row (q^128) P (centeredDeriv f a) (S a) (φ a) (M a) := by
  obtain ⟨H,hH,ha⟩ := peak_rows h.primeBound hf hq hu
  have hq' : q ≤ q^128 := base_le hq (by decide)
  have hh (a) (ha' : a ∈ H) : ∃ S φ M, Row (q^128) P (centeredDeriv f a) S φ M := by
    obtain ⟨D,φ,hd,hφ⟩ := ha a ha'
    obtain ⟨S,hs,hc⟩ := peak_chunk h.primeBound (centeredDeriv_norm_le hf a) hq D φ hd hφ
    refine ⟨S,φ,row_of_chunk h ht (hq.trans hq') (centeredDeriv_norm_le hf a) hc ?_⟩
    intro x hx
    exact (inv_anti₀ (by linarith : 0 < q) hq').trans (hφ x (hs hx))
  choose! S φ M hM using hh
  exact ⟨H,S,φ,M,hH.trans (mul_le_mul_of_nonneg_right hq' (by positivity)),hM⟩

end
end GreenDilation
