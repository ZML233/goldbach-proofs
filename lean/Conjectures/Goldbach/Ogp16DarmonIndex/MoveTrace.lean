import Conjectures.Goldbach.Ogp16DarmonIndex.RealTrace
import Conjectures.Goldbach.Ogp16DarmonIndex.OrderExtension
import Conjectures.Goldbach.Ogp16DarmonIndex.TracePair

noncomputable section
namespace RM
open Matrix Module NumberField
variable {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
variable {L : Type} [Field L] [NumberField L] {R : Subring (RingOfIntegers L)}
  {j : Matrix κ κ ℝ} {J : Matrix I I ℝ} {S : Set (Matrix I I ℤ)}
  {n : ℕ} {v : κ → ℤ}

omit [DecidableEq κ] [Fintype κ] in
theorem real_rat (x : Matrix κ κ ℤ) :
    real (rat x) = x.map (Int.cast : ℤ → ℝ) := by
  ext i k
  simp [real, rat]

theorem scaled_commute {B : Type} [Ring B] [Algebra ℚ B] {x y : B}
    {m : ℕ} (hm : 0 < m) (h : Commute x (m • y)) : Commute x y := by
  have he : (m : ℚ) • (x*y) = (m : ℚ) • (y*x) := by
    simpa only [mul_smul_comm, smul_mul_assoc, Nat.cast_smul_eq_nsmul] using h.eq
  change x*y = y*x
  have hn : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  simpa only [inv_smul_smul₀ hn] using congrArg (fun a : B => (m : ℚ)⁻¹ • a) he

theorem compressed_comm (T : Cyc.LatticeTest j J n v) {s : Matrix I I ℤ}
    (hs : s ∈ S) {x : Matrix κ κ ℤ} (hx : T.a * x * T.b ∈ Subring.centralizer S) :
    Commute (T.b * s * T.a) x := by
  have e := congrArg (fun y => T.b * y * T.a) (hx s hs)
  change _ * x = x * _
  simp only [← Matrix.mul_assoc] at e
  rw [Matrix.mul_assoc _ T.b T.a, T.split, mul_one, one_mul] at e
  simpa only [Matrix.mul_assoc] using e

theorem commute_order (h : Full R) (e : R ≃+* End j)
    (φ : L →ₐ[ℚ] Matrix κ κ ℚ)
    (he : ∀ r : R, φ (algebraMap R L r) = rat (e r).val)
    (x : Matrix κ κ ℤ) (hx : ∀ z ∈ End j, Commute x z) (t : L) :
    Commute (rat x) (φ t) := by
  obtain ⟨m, hm, r, hr⟩ := full_clear h t
  apply scaled_commute hm
  rw [← map_nsmul, hr, he]
  exact (hx (e r).val (e r).property).map ((Int.castRingHom ℚ).mapMatrix)

theorem commute_j (h : Full R) (e : R ≃+* End j)
    (φ : L →ₐ[ℚ] Matrix κ κ ℚ)
    (he : ∀ r : R, φ (algebraMap R L r) = rat (e r).val) (t : L) :
    Commute j (real (φ t)) := by
  obtain ⟨m, hm, r, hr⟩ := full_clear h t
  apply scaled_commute hm
  let g : Matrix κ κ ℚ →+* Matrix κ κ ℝ := (Rat.castHom ℝ).mapMatrix
  change Commute j (m • g (φ t))
  rw [← map_nsmul, ← map_nsmul, hr, he]
  change Commute j (real (rat _))
  rw [real_rat]
  exact (e r).property

theorem trace_compression [IsTotallyReal L]
    (h : Full R) (e : R ≃+* End j)
    (card : Fintype.card κ = 2 * Module.finrank ℚ L) (hj : j*j = -1)
    (T : Cyc.LatticeTest j J n v) (inc : End J ≤ Subring.centralizer S)
    {a b : Matrix I I ℤ} (ha : a ∈ S) (hb : b ∈ S)
    (hne : ¬ Commute (T.b * a * T.a) (T.b * b * T.a))
    (x : Matrix I I ℤ) (hx : x ∈ Subring.centralizer S) :
    (j * (T.b * x * T.a).map (Int.cast : ℤ → ℝ)).trace = 0 := by
  obtain ⟨φ, he⟩ := extension h e
  have hc := commute_j h e φ he
  have hs (s : Matrix I I ℤ) (hS : s ∈ S) (t : L) :
      Commute (rat (T.b * s * T.a)) (φ t) := by
    apply commute_order h e φ he
    intro z hz
    exact compressed_comm T hS (inc ((T.ha.mul hz).mul T.hb))
  have hq : T.a * T.b ∈ Subring.centralizer S := inc (T.ha.mul T.hb)
  have hw : T.a * (T.b * x * T.a) * T.b ∈ Subring.centralizer S := by
    simpa only [Matrix.mul_assoc] using mul_mem (mul_mem hq hx) hq
  have step (s) (hS : s ∈ S) : Commute (rat (T.b * x * T.a)) (rat (T.b * s * T.a)) :=
    (compressed_comm T hS hw).symm.map ((Int.castRingHom ℚ).mapMatrix)
  have ne : ¬ Commute (rat (T.b * a * T.a)) (rat (T.b * b * T.a)) := by
    intro eh
    exact hne (Commute.of_map (f := (Int.castRingHom ℚ).mapMatrix)
      (Matrix.map_injective Int.cast_injective) eh)
  rw [← real_rat]
  exact trace_of_pair φ card (hs a ha) (hs b hb) ne (step a ha) (step b hb) hc
    (trace_zero φ hj hc)

end RM
end
