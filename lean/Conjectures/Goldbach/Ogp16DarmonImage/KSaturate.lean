import Mathlib
import Conjectures.Goldbach.Ogp16DarmonIndex

noncomputable section
namespace Large
open Matrix NumberField ProfiniteInt

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A nonzero residual projector cannot send a saturated lattice of forms
containing a nonsingular form entirely into p times that lattice. -/
theorem saturated_forms {p : ℕ} [hp : Fact p.Prime] (S : Matrix κ κ ℤ → Prop)
    (saturate : ∀ B, S ((p : ℤ) • B) → S B)
    {E : Matrix κ κ ℤ} (hE : S E) (hne : E.det ≠ 0)
    {D : Matrix κ κ ℤ} (twist : ∀ B, S B → S (B * D))
    (hi : IsIdempotentElem (D.map (Int.cast : ℤ → ZMod p)))
    (hn : D.map (Int.cast : ℤ → ZMod p) ≠ 0) :
    ∃ B, S B ∧ B.map (Int.cast : ℤ → ZMod p) * D.map (Int.cast : ℤ → ZMod p) ≠ 0 := by
  by_contra! hz
  have step (B : Matrix κ κ ℤ) (hB : S B) : ∃ C, B * D = (p : ℤ) • C ∧ S C := by
    have eq := hz B hB
    rw [← map_mul_intCast] at eq
    have hv (i j : κ) : (p : ℤ) ∣ (B * D) i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg (fun M => M i j) eq)
    choose c hc using hv
    let C := Matrix.of c
    have he : B * D = (p : ℤ) • C := by
      ext i j
      rw [Matrix.smul_apply, zsmul_eq_mul]
      exact hc i j
    exact ⟨C, he, saturate C (he ▸ twist B hB)⟩
  have many (n : ℕ) : ∃ B, E * D ^ n = (p : ℤ) ^ n • B ∧ S B := by
    induction n with
    | zero => exact ⟨E, by simp, hE⟩
    | succ n ih =>
      obtain ⟨B, hB, hb⟩ := ih
      obtain ⟨C, he, hc⟩ := step B hb
      refine ⟨C, ?_, hc⟩
      rw [pow_succ, ← Matrix.mul_assoc, hB, Matrix.smul_mul, he, smul_smul, pow_succ]
  let n := E.det.natAbs
  obtain ⟨B, hb, _⟩ := many n
  have hmod : (D ^ n).map (Int.cast : ℤ → ZMod p) ≠ 0 := by
    change (D ^ n).map (Int.castRingHom (ZMod p)) ≠ 0
    rw [Matrix.map_pow]
    change D.map (Int.cast : ℤ → ZMod p) ^ n ≠ 0
    rw [hi.pow_eq (Int.natAbs_ne_zero.mpr hne : n ≠ 0)]
    exact hn
  obtain ⟨i, j, hij⟩ : ∃ i j, ((D ^ n) i j : ZMod p) ≠ 0 := by
    by_contra! h
    exact hmod (Matrix.ext h)
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)
  have hc : IsCoprime (p : ℤ) ((D ^ n) i j) :=
    hp'.coprime_iff_not_dvd.mpr (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hij)
  have hd := congrArg (fun X => E.adjugate * X) hb
  rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul] at hd
  have hdiv : (p : ℤ) ^ n ∣ E.det :=
    hc.pow_left.dvd_of_dvd_mul_right ⟨(E.adjugate * B) i j, by
      simpa only [Matrix.smul_apply, zsmul_eq_mul, Int.cast_id] using congrArg (fun X => X i j) hd⟩
  have le : p ^ n ≤ n := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero hdiv hne
  exact (Nat.lt_two_pow_self (n := n)).not_ge ((Nat.pow_le_pow_left hp.out.two_le n).trans le)

variable {I : Type} {a : I → Matrix κ κ ℤ} {U : Matrix κ κ ProfiniteInt} {μ : ProfiniteInt}

/-- Integral skew forms with the given adjoints and similitude. -/
structure Polar (a : I → Matrix κ κ ℤ) (U : Matrix κ κ ProfiniteInt)
    (μ : ProfiniteInt) (B : Matrix κ κ ℤ) : Prop where
  skew : Bᵀ = -B
  sym : ∀ i, (a i)ᵀ * B = B * a i
  sim : Uᵀ * B.map (Int.cast : ℤ → ProfiniteInt) * U = μ • B.map (Int.cast : ℤ → ProfiniteInt)

omit [DecidableEq κ] in
theorem Polar.twist {B : Matrix κ κ ℤ} (h : Polar a U μ B)
    (d : I) (hcomm : ∀ i, a i * a d = a d * a i)
    (hU : Commute U ((a d).map (Int.cast : ℤ → ProfiniteInt))) :
    Polar a U μ (B * a d) where
  skew := by rw [transpose_mul, h.skew, Matrix.mul_neg, h.sym]
  sym i := by rw [← Matrix.mul_assoc, h.sym, Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  sim := by
    rw [map_mul_intCast, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ U, ← hU.eq,
      ← Matrix.mul_assoc, h.sim, Matrix.smul_mul]

theorem Polar.divide {q : ℤ} (hq : q ≠ 0) (B : Matrix κ κ ℤ)
    (h : Polar a U μ (q • B)) : Polar a U μ B where
  skew := by
    apply (smul_right_inj hq).mp
    rw [← transpose_smul, h.skew, smul_neg]
  sym i := by
    apply (smul_right_inj hq).mp
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, h.sym]
  sim := by
    apply (smul_right_inj hq).mp
    have hqB : (q • B).map (Int.cast : ℤ → ProfiniteInt) = q • B.map (Int.cast : ℤ → ProfiniteInt) :=
      map_zsmul (Int.castRingHom ProfiniteInt).mapMatrix q B
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_comm q μ, ← hqB, h.sim]

end Large
end
