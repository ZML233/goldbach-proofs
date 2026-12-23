import Conjectures.Goldbach.Ogp16DarmonImage.ResidueContract
import Conjectures.Goldbach.Ogp16DarmonImage.ResidueCoords

noncomputable section
namespace Large
open Matrix NumberField Module

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {L : Type} [Field L] {j : Matrix κ κ ℝ}
    {R : Subring (RingOfIntegers L)}
    {k : Type} [Field k] {p : ℕ}

namespace Residual

variable [Fact p.Prime] [Algebra (ZMod p) k]

lemma lift_inverse (p n : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] (hn : (n : ZMod p) ≠ 0) :
    ∃ m : ℕ, (m : ZMod p) * n = 1 ∧ (m : k) * n = 1 := by
  let m := ((n : ZMod p)⁻¹).val
  have he : (m : ZMod p) * n = 1 := by
    dsimp only [m]
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hn]
  refine ⟨m, he, ?_⟩
  simpa only [map_mul, map_one, map_natCast] using congrArg (algebraMap (ZMod p) k) he

lemma surj_order (π : RingOfIntegers L →+* k) (hs : Function.Surjective π)
    {n : ℕ} (hn : (n : ZMod p) ≠ 0) (hr : ∀ a : RingOfIntegers L, n • a ∈ R) :
    Function.Surjective (fun r : R => π r.val) := by
  obtain ⟨m, _, hm⟩ := lift_inverse (k := k) p n hn
  intro z
  obtain ⟨a, rfl⟩ := hs z
  refine ⟨⟨m • n • a, R.nsmul_mem (hr a) _⟩, ?_⟩
  change π (m • n • a) = π a
  rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, hm, one_mul]

lemma projector [Finite k] {ι : Type} [Fintype ι] {B : Basis ι ℤ (RingOfIntegers L)}
    {D : ι → R} {w : ℕ} {e : R ≃+* RM.End j} {π : RingOfIntegers L →+* k}
    (data : DualData B D w e) (hs : Function.Surjective (fun r : R => π r.val))
    (hw : (w : ZMod p) ≠ 0) :
    ∃ δ : R, π δ.val = 1 ∧ (∀ x, redMat p e δ *ᵥ x ∈ fiber p e π) ∧
      (redMat p e δ).trace = (2 * finrank (ZMod p) k : ZMod p) := by
  obtain ⟨m, hm, hmk⟩ := lift_inverse (k := k) p w hw
  let T := Algebra.trace (ZMod p) k
  let r := weighted π B D T
  let δ := m • r
  have fix : π δ.val = 1 := by
    change π (m • r.val) = 1
    rw [map_nsmul, nsmul_eq_mul, show π r.val = (w : k) from weighted_pi π data hs, hmk]
  have red_nsmul (z : R) : redMat p e (m • z) = m • redMat p e z :=
    map_nsmul (redHom p e) m z
  refine ⟨δ, fix, ?_, ?_⟩
  · intro x t ht
    rw [mulVec_mulVec, red_comm, ← red_mul]
    have he : redMat p e (r * t) = 0 := weighted_annihilates π data T ht
    unfold δ
    rw [smul_mul_assoc, red_nsmul, he, smul_zero, zero_mulVec]
  · have he : (redMat p e r).trace = (2 * (w : ZMod p)) * finrank (ZMod p) k :=
      weighted_trace π data
    unfold δ
    rw [red_nsmul, Matrix.trace_smul, he, nsmul_eq_mul, ← mul_assoc, mul_left_comm _ 2,
      hm, mul_one]

end Residual

open Residual

theorem static_bound (L : Type) [Field L] [NumberField L] :
    ∃ N : ℕ, ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ}
      {R : Subring (RingOfIntegers L)} (e : R ≃+* RM.End j),
      Fintype.card κ = 2 * finrank ℚ L → ∀ {p : ℕ} [Fact p.Prime], N < p →
      (∃ n : ℕ, Nat.Coprime p n ∧ ∀ a : RingOfIntegers L, n • a ∈ R) →
      ∀ {k : Type} [Field k] [Finite k] [CharP k p] (π : RingOfIntegers L →+* k),
      Function.Surjective π → ResidueData p e π := by
  classical
  obtain ⟨d, hd, hd'⟩ := clear_dual L
  choose U hU using hd'
  refine ⟨max d (2 * finrank ℚ L), ?_⟩
  intro κ _ _ j R e card p hp hbd hn k _ _ _ π hs
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  obtain ⟨n, hc, hm⟩ := hn
  have hn' : (n : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact hp.out.coprime_iff_not_dvd.mp hc
  have hnpos : 0 < n := Nat.pos_of_ne_zero (fun eq => hn' (by rw [eq, Nat.cast_zero]))
  have hd' : (d : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact Nat.not_dvd_of_pos_of_lt hd ((le_max_left _ _).trans_lt hbd)
  have hw : ((n * d : ℕ) : ZMod p) ≠ 0 := by rw [Nat.cast_mul]; exact mul_ne_zero hn' hd'
  let D : Idx L → R := fun i => ⟨n • U i, hm _⟩
  have hD (i) : algebraMap R L (D i) = (n * d) • (integralBasis L).traceDual i := by
    change algebraMap (RingOfIntegers L) L (n • U i) = _
    rw [map_nsmul, hU, mul_smul]
  have data := dual_data e card ⟨n, hnpos, hm⟩ D (n * d) hD
  have surj := surj_order π hs hn' hm
  obtain ⟨δ, hδ, lands, tr⟩ := projector data surj hw
  have hcard : Fintype.card κ < p := card.trans_lt ((le_max_right _ _).trans_lt hbd)
  have hdeg : finrank (ZMod p) k ≤ finrank ℚ L := by
    rw [Module.finrank_eq_card_basis (integralBasis L)]
    exact bound_degree π (RingOfIntegers.basis L) hs
  have hk : 2 * finrank (ZMod p) k < p :=
    (Nat.mul_le_mul_left 2 hdeg).trans_lt (card ▸ hcard)
  have dim := rank_of_projection hδ lands tr hcard hk
  exact ⟨surj, ⟨δ, hδ, lands⟩, coords surj hδ lands dim, red_full surj hδ lands⟩

end Large
end
