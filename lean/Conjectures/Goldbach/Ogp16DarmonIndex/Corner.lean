import Conjectures.Goldbach.Ogp16DarmonIndex.RealBase

noncomputable section
namespace RM
open Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {τ : SiegelSpace ι} {j : Matrix κ κ ℝ}
  {S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)} {N : ℕ}

omit [DecidableEq ι] in
private lemma corner_comm {s J X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    (hs : Commute s X) (hd : Commute (s * J - J * s) X) :
    Commute s (J * X - X * J) := by
  have e := hd.eq
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc J s X, hs.eq,
    ← Matrix.mul_assoc J X s, ← Matrix.mul_assoc X s J, ← hs.eq,
    Matrix.mul_assoc s X J, ← Matrix.mul_assoc X J s] at e
  change s * (J * X - X * J) = (J * X - X * J) * s
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc s J X]
  rw [sub_eq_sub_iff_add_eq_add] at e ⊢
  exact e.trans (add_comm _ _)

private lemma corner_span
    (lie : ∀ v ∈ Cyc.generatedReal S,
      v * τ.complexStructure - τ.complexStructure * v ∈ Cyc.generatedReal S)
    {x : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hx : x ∈ Subring.centralizer S) :
    τ.complexStructure * x.map (Int.cast : ℤ → ℝ) - x.map (Int.cast : ℤ → ℝ) * τ.complexStructure ∈
      spanOver ℤ ℝ (Subring.centralizer S) := by
  have comm := (mem_centralizer_iff_forall_mem_adjoin ℝ).mp hx
  apply mem_spanOver_centralizer
  intro s hs
  have ht : s.map (Int.cast : ℤ → ℝ) ∈ Cyc.generatedReal S :=
    Algebra.subset_adjoin ⟨s, hs, rfl⟩
  exact corner_comm (comm _ ht) (comm _ (lie _ ht))

theorem corner (h : τ.IsAveragingRing N (Subring.centralizer S))
    (lie : ∀ v ∈ Cyc.generatedReal S,
      v * τ.complexStructure - τ.complexStructure * v ∈ Cyc.generatedReal S)
    {n : ℕ} {v : κ → ℤ} (T : Cyc.LatticeTest j τ.complexStructure n v)
    (vanish : ∀ x ∈ Subring.centralizer S,
      (j * (T.b * x * T.a).map (Int.cast : ℤ → ℝ)).trace = 0) :
    ∀ x ∈ Subring.centralizer S, T.b * x * T.a ∈ End j := by
  let q := T.a * T.b
  have hq : IsComplexTorusHom τ.complexStructure τ.complexStructure q := T.ha.mul T.hb
  have qc : q ∈ Subring.centralizer S := h.le hq
  have trl (z) (hz : z ∈ Subring.centralizer S) :
      (τ.complexStructure * (q * z).map (Int.cast : ℤ → ℝ)).trace = 0 := by
    have e := vanish z hz
    have ha := T.ha
    unfold IsComplexTorusHom at ha
    rw [map_mul_intCast, map_mul_intCast, Matrix.trace_mul_cycle', ← Matrix.mul_assoc, ← ha,
      Matrix.mul_assoc, ← Matrix.mul_assoc (T.a.map _), ← map_mul_intCast, ← map_mul_intCast] at e
    exact e
  have trr (z) (hz : z ∈ Subring.centralizer S) :
      (τ.complexStructure * (z * q).map (Int.cast : ℤ → ℝ)).trace = 0 := by
    unfold IsComplexTorusHom at hq
    rw [map_mul_intCast, Matrix.trace_mul_cycle', ← Matrix.mul_assoc, ← hq, Matrix.mul_assoc,
      ← map_mul_intCast]
    exact trl z hz
  intro x hx
  let X := q * x * q
  have hX : X ∈ Subring.centralizer S := mul_mem (mul_mem qc hx) qc
  have hom : IsComplexTorusHom τ.complexStructure τ.complexStructure X := by
    apply sub_eq_zero.mp
    apply h.toHasTraceDenominator.eq_of_trace_mul_eq (corner_span lie hX) (Submodule.zero_mem _)
    intro w hw
    rw [Matrix.zero_mul, Matrix.trace_zero, Matrix.sub_mul, Matrix.trace_sub,
      Matrix.mul_assoc τ.complexStructure, ← map_mul_intCast, Matrix.trace_mul_cycle,
      Matrix.trace_mul_comm (_ * _) τ.complexStructure, ← map_mul_intCast]
    have e₁ : X * w = q * (x * q * w) := by simp only [X, Matrix.mul_assoc]
    have e₂ : w * X = (w * q * x) * q := by simp only [X, Matrix.mul_assoc]
    rw [e₁, e₂, trl _ (mul_mem (mul_mem hx qc) hw), trr _ (mul_mem (mul_mem hw qc) hx), sub_zero]
  have eq₁ : T.b * q = T.b := by simp only [q, ← Matrix.mul_assoc, T.split, Matrix.one_mul]
  have eq₂ : q * T.a = T.a := by simp only [q, Matrix.mul_assoc, T.split, Matrix.mul_one]
  have e := (T.hb.mul hom).mul T.ha
  unfold X at e
  rw [← Matrix.mul_assoc T.b, ← Matrix.mul_assoc T.b, eq₁,
    Matrix.mul_assoc (T.b * x) q T.a, eq₂] at e
  exact e

end RM
end
