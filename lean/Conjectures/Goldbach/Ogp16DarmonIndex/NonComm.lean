import Conjectures.Goldbach.Ogp16DarmonIndex.RealBase

namespace RM
open Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {τ τ' : SiegelSpace ι} {j : Matrix κ κ ℝ}
    {S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)} {N : ℕ}

/-- Every copy intertwines the original action with the same compression.
Thus commutativity on the selected copy would force it on the full space. -/
theorem noncomm (ne : τ ≠ τ') (copies : Cyc.Copies j τ.complexStructure)
    (h : τ.IsAveragingRing N (Subring.centralizer S))
    (um : τ.complexStructure - τ'.complexStructure ∈ Cyc.generatedReal S)
    (lie : ∀ v ∈ Cyc.generatedReal S,
      v * τ.complexStructure - τ.complexStructure * v ∈ Cyc.generatedReal S)
    {n : ℕ} {v : κ → ℤ} (T : Cyc.LatticeTest j τ.complexStructure n v) :
    ∃ r ∈ S, ∃ s ∈ S, ¬ Commute (T.b * r * T.a) (T.b * s * T.a) := by
  by_contra none
  have commuteS (r) (hr : r ∈ S) (s) (hs : s ∈ S) : r * s = s * r := by
    have hc : Commute (T.b * r * T.a) (T.b * s * T.a) :=
      Classical.byContradiction fun hn => none ⟨r, hr, s, hs, hn⟩
    apply sub_eq_zero.mp
    apply copies
    intro a b ha _
    have intertwine (z) (hz : z ∈ S) : z * a = a * (T.b * z * T.a) := by
      have eq := Subring.mem_centralizer_iff.mp (h.le (ha.mul T.hb)) z hz
      simpa only [Matrix.mul_assoc, T.split, Matrix.mul_one] using
        congrArg (fun m => m * T.a) eq
    have eq : r * s * a = s * r * a := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc s, intertwine s hs, intertwine r hr,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc s, intertwine r hr, intertwine s hs,
        Matrix.mul_assoc a, Matrix.mul_assoc a, hc.eq]
    rw [Matrix.mul_assoc, Matrix.sub_mul, eq, sub_self, Matrix.mul_zero]
  apply ne
  apply Cyc.eq_of_commuting_displacement (Cyc.generatedReal S) um lie
  intro x hx y hy
  apply Commute.eq
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy
  rintro _ ⟨r, hr, rfl⟩
  apply Commute.symm
  apply Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx
  rintro _ ⟨s, hs, rfl⟩
  rw [commute_iff_eq, ← Matrix.map_mul_intCast, ← Matrix.map_mul_intCast, commuteS r hr s hs]

end RM
