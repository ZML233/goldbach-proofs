import Conjectures.Goldbach.Ogp15Cyclic.CycControl
import Conjectures.Erdos.MerelSimpleStableCyclic.MoreDefs
import Conjectures.Erdos.MerelSimpleStableCyclic.LowTrace

noncomputable section
namespace Cyc

open Matrix
variable {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
variable {j : Matrix κ κ ℝ} {J : Matrix I I ℝ} {v : κ → ℤ} {n : ℕ}

omit [Fintype κ] [DecidableEq κ] in
theorem HasExactPeriod.powers (hv : HasExactPeriod n v)
    (N k : ℕ) (h : ∀ i, (n : ℤ) ∣ ((N : ℤ) * v i) ^ k) : n ∣ N ^ k := by
  by_cases hn : n = 0
  · apply Int.natCast_dvd_natCast.mp
    apply hv
    apply lattice_killed
    intro i
    have hi := h i
    rw [hn, Nat.cast_zero, zero_dvd_iff] at hi ⊢
    rw [Nat.cast_pow]
    by_cases hk : k = 0
    · simp [hk] at hi
    obtain l | r := mul_eq_zero.mp (eq_zero_of_pow_eq_zero hi)
    · rw [l, zero_pow hk, zero_mul]
    · rw [r, mul_zero]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p e hp he
  by_cases h0 : e = 0
  · simp [h0]
  have pn : p ∣ n := dvd_trans (dvd_pow_self p h0) he
  have good : ∃ i, ¬ (p : ℤ) ∣ v i := by
    by_contra! bad
    obtain ⟨m, hm⟩ := pn
    have hmpos : 0 < m := Nat.pos_of_ne_zero (by intro heq; simp [heq] at hm; exact hn hm)
    have hmn : n ∣ m := by
      apply Int.natCast_dvd_natCast.mp
      apply hv
      apply lattice_killed
      intro i
      obtain ⟨u, hu⟩ := bad i
      refine ⟨u, ?_⟩
      rw [hu, hm, Nat.cast_mul]
      ring
    have lt : m < n := by
      rw [hm]
      exact lt_mul_of_one_lt_left hmpos hp.one_lt
    exact lt.not_ge (Nat.le_of_dvd hmpos hmn)
  obtain ⟨i, hi⟩ := good
  have cop : p.Coprime (v i).natAbs := hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hi)
  apply ((cop.pow_left e).pow_right k).dvd_of_dvd_mul_right
  apply dvd_trans he
  simpa [Int.natAbs_pow, Int.natAbs_mul, mul_pow] using Int.natCast_dvd.mp (h i)

namespace LatticeTest

omit [DecidableEq I] in
theorem rank_one_mod (T : LatticeTest j J n v) (y : Matrix I I ℤ) :
    ∃ w : κ → ℤ, ∃ z : Matrix κ κ ℤ,
      T.b * T.p * y * T.a = vecMulVec v w + n • z := by
  have col (i : κ) : ∃ k : ℤ, ∃ u : κ → ℤ,
      (T.b * T.p * y * T.a).col i = k • v + n • u := by
    rw [← mulVec_single_one]
    simp only [← mulVec_mulVec]
    exact T.small _
  choose w u hu using col
  refine ⟨w, Matrix.of fun i t => u t i, ?_⟩
  ext i t
  simpa only [Matrix.col_apply, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
    Matrix.smul_apply, of_apply, vecMulVec_apply, smul_eq_mul, mul_comm] using congrFun (hu t) i

theorem low_power [Nontrivial κ] (T : LatticeTest j J n v)
    (hv : HasExactPeriod n v) (hd : MatDiv j) (hs : MatSmall j)
    {N : ℕ} {R : Subring (Matrix I I ℤ)} (den : Matrix.HasTraceDenominator R N)
    (mem : T.p ∈ R) (hom : ∀ z ∈ R, IsComplexTorusHom J J z) : n ∣ N ^ Fintype.card κ := by
  apply hv.powers
  intro i
  obtain ⟨u, hu⟩ := T.reach
  let X := vecMulVec u (Pi.single i (1 : ℤ)) * T.b
  obtain ⟨y, hy, eq⟩ := den.exists_projection X
  obtain ⟨w, z, hr⟩ := T.rank_one_mod y
  have h := low_trace_strong hd hs (((T.hb.mul T.hp).mul (hom _ hy)).mul T.ha)
    (n := n) ⟨v, w, z, hr⟩
  have step : (X * T.p).trace = v i := by
    rw [trace_mul_comm X T.p]
    dsimp only [X]
    rw [← Matrix.mul_assoc, trace_mul_comm _ T.b, mul_vecMulVec, mul_vecMulVec, hu,
      mulVec_mulVec, T.split, one_mulVec, trace_vecMulVec, dotProduct_single, mul_one]
  rw [← T.trace_factor y, eq _ mem, step] at h
  exact h

end LatticeTest

theorem controlled_simple [Nontrivial κ] (hd : MatDiv j) (hs : MatSmall j) : Controlled j := by
  constructor
  · intro I _ _ J n v hv T N R den mem hom
    exact T.low_power hv hd hs den mem hom
  · intro ι _ _ τ τ' S N ne copies ring mem lie
    exact DivCase.no_common ne hd copies ring mem lie

end Cyc
end
