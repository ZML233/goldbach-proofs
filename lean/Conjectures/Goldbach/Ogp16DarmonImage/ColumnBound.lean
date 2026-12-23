import Conjectures.Goldbach.Ogp16DarmonImage.LiftRelation

noncomputable section
namespace Large
open Matrix Module NumberField ProfiniteInt Cyc
variable {κ : Type} [Fintype κ] [DecidableEq κ]
variable {L : Type} [Field L] [NumberField L]
variable {j : Matrix κ κ ℝ} {R : Subring (RingOfIntegers L)}
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
variable {p : ℕ} [Fact p.Prime]

abbrev rho (p : ℕ) [Fact p.Prime] (A : AbelianVariety K) (σ : Gal(ℂ/K)) :=
  (A.tateRepresentation σ).map (reduce p)

/-- All additive relations stable under a subgroup of small index in the Galois group
    contain a full column of geometric maps as soon as the first projection is nonzero.
    In particular this applies to the graph of an equivariant additive endomorphism. -/
def HasColumns (p : ℕ) [Fact p.Prime] (j : Matrix κ κ ℝ) (e : R ≃+* RM.End j)
    {Γ : Type} [Group Γ] (U : Γ → Matrix κ κ (ZMod p)) (m : ℕ) : Prop :=
  ∀ H : Subgroup Γ, H.index ∈ Set.Icc 1 m →
  ∀ V : AddSubgroup ((κ → ZMod p) × (κ → ZMod p)),
    (∀ σ ∈ H, ∀ x y, (x,y) ∈ V → (U σ *ᵥ x, U σ *ᵥ y) ∈ V) →
    ∀ x y, (x,y) ∈ V → x ≠ 0 →
    ∃ z w : R, redMat p e z ≠ 0 ∧ ∀ t, (redMat p e z *ᵥ t, redMat p e w *ᵥ t) ∈ V

theorem column_bound (L : Type) [Field L] [NumberField L] [IsTotallyReal L] (d m : ℕ) :
    ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ],
      finrank ℚ K ≤ d → ∀ A : AbelianVariety K, A.dim = finrank ℚ L →
      ∀ R : Subring (RingOfIntegers L), RM.Full R →
      ∀ e : R ≃+* RM.End A.periodMap.complexStructure, ∀ p : ℕ, [Fact p.Prime] →
      B < p → HasColumns p A.periodMap.complexStructure e (rho p A) m := by
  obtain ⟨B, bound⟩ := projection_bound L (m * d)
  refine ⟨B, ?_⟩
  intro K _ _ _ degree A dim R full e p _ big H idx V stable x y hxy hx
  let D := V.comap (pairRed p A.PeriodIndex)
  have multiple (a) : p • a ∈ D :=
    AddSubgroup.mem_comap.mpr (by rw [pairRed_multiple]; exact V.zero_mem)
  have act (σ) (hσ : σ ∈ H) (a) (ha : a ∈ D) : ∃ b ∈ D, MulVecModEq p
      (fromBlocks (A.tateRepresentation σ) 0 0 (A.tateRepresentation σ)) a b := by
    obtain ⟨b, hb⟩ := exists_mulVecModEq p
      (fromBlocks (A.tateRepresentation σ) 0 0 (A.tateRepresentation σ)) a
    refine ⟨b, AddSubgroup.mem_comap.mpr ?_, hb⟩
    rw [pairRed_move hb]
    exact stable σ hσ _ _ (AddSubgroup.mem_comap.mp ha)
  obtain ⟨τ, red, fixed, copies, ⟨T⟩⟩ := double_pair degree A multiple H idx act
  let ι := PairIndex (A.PeriodIndex ⊕ A.PeriodIndex)
  have card : Fintype.card A.PeriodIndex = 2 * finrank ℚ L := by simp [dim, two_mul]
  have size : Fintype.card ι = 32 * finrank ℚ L := by
    simp only [ι, PairIndex, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card]
    omega
  have ne : Nonempty ι := Fintype.card_pos_iff.mp (by have := finrank_pos (R := ℚ) (M := L); omega)
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  obtain ⟨N, le, C, den, inc, cut⟩ := bound A.PeriodIndex card _
    f.ample.isRiemannForm.mul_self R full e ι ne size.le τ red fixed copies T.first
  exact lift_relation V T (le.trans_lt big) den inc cut e hxy hx

end Large
end
