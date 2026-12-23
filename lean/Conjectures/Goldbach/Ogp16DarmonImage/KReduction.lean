import Conjectures.Goldbach.Ogp16DarmonImage.KPlane
import Conjectures.Goldbach.Ogp16DarmonImage.KSaturate

noncomputable section
namespace Large
open Matrix NumberField ProfiniteInt

variable {κ : Type} [Fintype κ] [DecidableEq κ] {p : ℕ}

omit [DecidableEq κ] [Fintype κ] in
theorem reduce_cast (p : ℕ) [NeZero p] (D : Matrix κ κ ℤ) :
    (D.map (Int.cast : ℤ → ProfiniteInt)).map (reduce p) =
      D.map (Int.cast : ℤ → ZMod p) := by
  ext i j
  exact map_intCast (reduce p) _

omit [DecidableEq κ] in
theorem reduce_comm [NeZero p] {U : Matrix κ κ ProfiniteInt} {D : Matrix κ κ ℤ}
    (h : Commute U (D.map (Int.cast : ℤ → ProfiniteInt))) :
    Commute (U.map (reduce p)) (D.map (Int.cast : ℤ → ZMod p)) := by
  simpa only [Commute, SemiconjBy, Matrix.map_mul, reduce_cast] using congrArg (fun M => M.map (reduce p)) h.eq

theorem projected_nonzero {F : Type} [Field F] {D B : Matrix κ κ F}
    (h : Dᵀ * B = B * D) (hi : IsIdempotentElem D) (hn : B * D ≠ 0) :
    ∃ x y : κ → F, (D *ᵥ x) ⬝ᵥ B *ᵥ (D *ᵥ y) ≠ 0 := by
  by_contra! hz
  apply hn
  ext i j
  have eq := hz (Pi.single i 1) (Pi.single j 1)
  rw [form_twist, mulVec_mulVec, h, Matrix.mul_assoc, hi.eq,
    mulVec_single_one, single_dotProduct, one_mul] at eq
  exact eq

theorem residual_form [hp : Fact p.Prime] {I : Type}
    {a : I → Matrix κ κ ℤ} {U : Matrix κ κ ProfiniteInt} {μ : ProfiniteInt}
    {E : Matrix κ κ ℤ} (h : Polar a U μ E) (he : E.det ≠ 0)
    (d : I) (hcomm : ∀ i, a i * a d = a d * a i)
    (hU : Commute U ((a d).map (Int.cast : ℤ → ProfiniteInt)))
    (hi : IsIdempotentElem ((a d).map (Int.cast : ℤ → ZMod p)))
    (hn : (a d).map (Int.cast : ℤ → ZMod p) ≠ 0) :
    ∃ B : Matrix κ κ (ZMod p), Bᵀ = -B ∧
      (U.map (reduce p))ᵀ * B * U.map (reduce p) = reduce p μ • B ∧
      (∀ i, ((a i).map (Int.cast : ℤ → ZMod p))ᵀ * B = B * (a i).map (Int.cast : ℤ → ZMod p)) ∧
      ∃ x y : κ → ZMod p, ((a d).map Int.cast *ᵥ x) ⬝ᵥ B *ᵥ ((a d).map Int.cast *ᵥ y) ≠ 0 := by
  obtain ⟨C, hc, hz⟩ := saturated_forms (p := p) (Polar a U μ)
    (Polar.divide (by exact_mod_cast hp.out.ne_zero)) h he
    (fun _ hB => hB.twist d hcomm hU) hi hn
  let B := C.map (Int.cast : ℤ → ZMod p)
  have hadj (i : I) : ((a i).map (Int.cast : ℤ → ZMod p))ᵀ * B =
      B * (a i).map (Int.cast : ℤ → ZMod p) := by
    simpa only [map_mul_intCast, transpose_map] using
      congrArg (fun M => M.map (Int.cast : ℤ → ZMod p)) (hc.sym i)
  refine ⟨B, ?_, ?_, hadj, projected_nonzero (hadj d) hi hz⟩
  · unfold B
    rw [← transpose_map, hc.skew]
    exact Matrix.map_neg _ Int.cast_neg _
  · have eq := congrArg (fun M => M.map (reduce p)) hc.sim
    have hs : (μ • C.map (Int.cast : ℤ → ProfiniteInt)).map (reduce p) =
        reduce p μ • B := by
      unfold B
      rw [Matrix.map_smulₛₗ (reduce p) (reduce p) μ (map_mul (reduce p) μ), reduce_cast]
    simpa only [hs, Matrix.map_mul, reduce_cast, transpose_map] using eq

end Large
end
