import Conjectures.Erdos.MerelAllDimensions.M084

/- The two commutator identities for the centralizer specialize
   Ogp16DarmonIndex.Corner. Here both projections are needed. -/
noncomputable section
namespace Subq
open Matrix SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {τ ξ : SiegelSpace ι} {S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)} {N M : ℕ}

abbrev algR (S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)) :=
  Algebra.adjoin ℝ ((·.map (Int.cast : ℤ → ℝ)) '' S)

omit [DecidableEq ι] in
private theorem comm_bracket {s J X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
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

private theorem span_bracket
    (lie : ∀ v ∈ algR S, v * τ.complexStructure - τ.complexStructure * v ∈ algR S)
    {x : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hx : x ∈ Subring.centralizer S) :
    τ.complexStructure * x.map (Int.cast : ℤ → ℝ) - x.map (Int.cast : ℤ → ℝ) * τ.complexStructure ∈
      spanOver ℤ ℝ (Subring.centralizer S) := by
  have comm := (mem_centralizer_iff_forall_mem_adjoin ℝ).mp hx
  apply mem_spanOver_centralizer
  intro s hs
  have ht : s.map (Int.cast : ℤ → ℝ) ∈ algR S := Algebra.subset_adjoin ⟨s, hs, rfl⟩
  exact comm_bracket (comm _ ht) (comm _ (lie _ ht))

omit [DecidableEq ι] in
theorem skew_trace (J x w : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    ((J*x-x*J)*w).trace = -(x*(J*w-w*J)).trace := by
  rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, neg_sub,
    Matrix.mul_assoc x J, Matrix.mul_assoc J, trace_mul_comm J, Matrix.mul_assoc x w]

theorem same_bracket (h : τ.complexStructure - ξ.complexStructure ∈ algR S)
    {x : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (hx : x ∈ Subring.centralizer S) :
    τ.complexStructure * x.map (Int.cast : ℤ → ℝ) - x.map (Int.cast : ℤ → ℝ) * τ.complexStructure =
    ξ.complexStructure * x.map (Int.cast : ℤ → ℝ) - x.map (Int.cast : ℤ → ℝ) * ξ.complexStructure := by
  have eq := ((mem_centralizer_iff_forall_mem_adjoin ℝ).mp hx _ h).eq
  rw [Matrix.sub_mul, Matrix.mul_sub] at eq
  rw [sub_eq_sub_iff_add_eq_add] at eq ⊢
  exact eq.trans (add_comm _ _)

theorem end_le_of_slice (av : τ.IsAveragingRing N (Subring.centralizer S))
    (h : τ.complexStructure - ξ.complexStructure ∈ algR S) :
    τ.endomorphismRing ≤ ξ.endomorphismRing := by
  intro x hx
  exact sub_eq_zero.mp ((same_bracket h (av.le hx)).symm.trans (sub_eq_zero.mpr hx))

theorem pull_trace (av : τ.IsAveragingRing N (Subring.centralizer S))
    (lie : ∀ v ∈ algR S, v * τ.complexStructure - τ.complexStructure * v ∈ algR S)
    (h : τ.complexStructure - ξ.complexStructure ∈ algR S)
    (den : HasTraceDenominator ξ.endomorphismRing M) :
    HasTraceDenominator τ.endomorphismRing (N*M) := by
  refine ⟨Nat.mul_pos av.pos den.pos, fun x ↦ ?_⟩
  obtain ⟨z, hz, tz⟩ := den.exists_projection x
  obtain ⟨y, hy, ty⟩ := av.exists_projection z
  refine ⟨y, ?_, fun w hw ↦ ?_⟩
  · apply sub_eq_zero.mp
    apply av.toHasTraceDenominator.eq_of_trace_mul_eq (span_bracket lie hy) (Submodule.zero_mem _)
    intro w hw
    have eqz : ξ.complexStructure * z.map (Int.cast : ℤ → ℝ) - z.map (Int.cast : ℤ → ℝ) * ξ.complexStructure = 0 :=
      sub_eq_zero.mpr hz
    rw [Matrix.zero_mul, trace_zero, skew_trace, trace_mul_eq_of_mem_span ty (span_bracket lie hw),
      same_bracket h hw]
    have tz0 := skew_trace ξ.complexStructure (z.map (Int.cast : ℤ → ℝ)) (w.map (Int.cast : ℤ → ℝ))
    rw [eqz, Matrix.zero_mul, trace_zero, eq_comm, neg_eq_zero] at tz0
    simp [tz0]
  · rw [ty _ (av.le hw), tz _ (end_le_of_slice av h hw), Nat.cast_mul, mul_assoc]

end Subq
end
