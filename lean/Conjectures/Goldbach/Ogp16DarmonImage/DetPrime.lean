import Conjectures.Goldbach.Ogp16DarmonImage.KReal
import Conjectures.Goldbach.Ogp16DarmonImage.KReduction
import Conjectures.Goldbach.Ogp16DarmonImage.ResidueDefs

noncomputable section
namespace Large
open Matrix NumberField ProfiniteInt

theorem det_on_fiber {κ : Type} [Fintype κ] [DecidableEq κ]
    {L : Type} [Field L] {R : Subring (RingOfIntegers L)} {j : Matrix κ κ ℝ}
    {e : R ≃+* RM.End j} {U : Matrix κ κ ProfiniteInt} {μ : ProfiniteInt}
    {E : Matrix κ κ ℤ} (h : Polar (fun a => (e a).val) U μ E) (he : E.det ≠ 0)
    (hc : ∀ r : R, Commute U ((e r).val.map (Int.cast : ℤ → ProfiniteInt)))
    {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {k : Type} [Field k] [CharP k p] {π : RingOfIntegers L →+* k}
    (D : ResidueData p e π) :
    letI : Algebra (ZMod p) k := ZMod.algebra _ _
    ∀ v : (κ → ZMod p) →ₗ[ZMod p] (Fin 2 → k),
    Set.BijOn v (fiber p e π) Set.univ →
    (∀ x ∈ fiber p e π, ∀ a : R, v (redMat p e a *ᵥ x) = π a.val • v x) →
    ∀ M : Matrix (Fin 2) (Fin 2) k,
    (∀ x ∈ fiber p e π, v (U.map (reduce p) *ᵥ x) = M *ᵥ v x) →
    M.det = algebraMap (ZMod p) k (reduce p μ) := by
  let _ : Algebra (ZMod p) k := ZMod.algebra _ _
  intro v hv hvr M hM
  obtain ⟨d, hd, hdw⟩ := D.δ
  have hfix (x) (hx : x ∈ fiber p e π) : redMat p e d *ᵥ x = x := by
    have hz : π (d - 1).val = 0 := by
      change π (d.val - 1) = 0
      rw [map_sub, map_one, hd, sub_self]
    have eq := mem_fiber.mp hx (d - 1) hz
    have sub : redMat p e (d - 1) = redMat p e d - 1 := by
      unfold redMat
      rw [map_sub, map_one]
      change ((e d).val - 1).map (Int.cast : ℤ → ZMod p) = _
      rw [Matrix.map_sub _ Int.cast_sub, Matrix.map_one _ Int.cast_zero Int.cast_one]
    rw [sub, sub_mulVec, one_mulVec, sub_eq_zero] at eq
    exact eq
  have hi : IsIdempotentElem (redMat p e d) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← mulVec_mulVec, hfix _ (hdw x)]
  have hn : redMat p e d ≠ 0 := by
    intro eq
    obtain ⟨x, hx, h1⟩ := hv.surjOn (Set.mem_univ (1 : Fin 2 → k))
    have hx0 := hfix x hx
    rw [eq, zero_mulVec] at hx0
    rw [← hx0, map_zero] at h1
    exact zero_ne_one h1
  have commute (a : R) : (e a).val * (e d).val = (e d).val * (e a).val := by
    change (e a * e d).val = (e d * e a).val
    rw [← map_mul, ← map_mul, mul_comm]
  obtain ⟨B, hs, hsim, hbal, x, y, hnz⟩ := residual_form h he d commute (hc d) hi hn
  have mem {T : Matrix κ κ (ZMod p)} (ht : T * redMat p e d = redMat p e d * T)
      (z) (hz : z ∈ fiber p e π) : T *ᵥ z ∈ fiber p e π := by
    rw [← hfix z hz, mulVec_mulVec, ht, ← mulVec_mulVec]
    exact hdw _
  have two : (2 : ZMod p) ≠ 0 := by
    have ht := mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    simpa using ht
  refine coord_det two _ v hv hs hsim (mem (reduce_comm (hc d)).eq) hM ?_
    ⟨_, hdw x, _, hdw y, hnz⟩
  intro a
  obtain ⟨r, rfl⟩ := D.πsurj a
  have hr : redMat p e r * redMat p e d = redMat p e d * redMat p e r := by
    unfold redMat
    rw [← map_mul_intCast, ← map_mul_intCast, commute]
  exact ⟨_, hbal r, fun z hz => ⟨mem hr z hz, hvr z hz r⟩⟩

theorem det_prime {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (A : AbelianVariety K)
    {L : Type} [Field L] [NumberField L] [IsTotallyReal L] {R : Subring (RingOfIntegers L)}
    (hr : RM.Full R) (e : R ≃+* RM.End A.periodMap.complexStructure)
    (σ : Gal(ℂ/K))
    (hc : ∀ r : R, Commute (A.tateRepresentation σ) ((e r).val.map (Int.cast : ℤ → ProfiniteInt)))
    {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {k : Type} [Field k] [Finite k] [CharP k p] {π : RingOfIntegers L →+* k}
    (D : ResidueData p e π) :
    letI : Algebra (ZMod p) k := ZMod.algebra _ _
    ∀ v : (A.PeriodIndex → ZMod p) →ₗ[ZMod p] (Fin 2 → k),
    Set.BijOn v (fiber p e π) Set.univ →
    (∀ x ∈ fiber p e π, ∀ a : R, v (redMat p e a *ᵥ x) = π a.val • v x) →
    ∀ M : Matrix (Fin 2) (Fin 2) k,
    (∀ x ∈ fiber p e π, v ((A.tateRepresentation σ).map (reduce p) *ᵥ x) = M *ᵥ v x) →
    M.det = algebraMap (ZMod p) k (reduce p (cyclotomic σ.toRingEquiv)) := by
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  have hE := f.ample.isRiemannForm
  have h : Polar (fun a => (e a).val) (A.tateRepresentation σ)
      (cyclotomic σ.toRingEquiv) f.riemannForm :=
    ⟨hE.transpose_eq, fun r => balanced hr e hE (e r).property, (f.isTorusMarking σ).map_form⟩
  exact det_on_fiber h hE.det_ne_zero hc hp D

end Large
end
