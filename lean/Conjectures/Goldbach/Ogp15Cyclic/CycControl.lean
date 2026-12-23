import Conjectures.Goldbach.Ogp15Cyclic.CycPair
import Conjectures.Goldbach.Ogp15Cyclic.CycDichotomy
import Conjectures.Goldbach.Ogp15Cyclic.UniformAnnihilator
import Conjectures.Goldbach.Ogp15Cyclic.NoCommon

noncomputable section
namespace Cyc
open Matrix Module ProfiniteInt SiegelSpace

variable {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]

variable {j : Matrix κ κ ℝ} {v : κ → ℤ} {n : ℕ}

def ControlsLow (j : Matrix κ κ ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {J : Matrix I I ℝ}
    {n : ℕ} {v : κ → ℤ}, HasExactPeriod n v → ∀ T : LatticeTest j J n v,
    ∀ {N : ℕ} {R : Subring (Matrix I I ℤ)}, HasTraceDenominator R N →
    T.p ∈ R → (∀ z ∈ R, IsComplexTorusHom J J z) → n ∣ N ^ Fintype.card κ

def ControlsMotion (j : Matrix κ κ ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {τ τ' : SiegelSpace ι}
    {S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)} {N : ℕ}, τ ≠ τ' →
    Copies j τ.complexStructure → τ.IsAveragingRing N (Subring.centralizer S) →
    τ.complexStructure - τ'.complexStructure ∈ generatedReal S →
    (∀ v ∈ generatedReal S,
      v * τ.complexStructure - τ.complexStructure * v ∈ generatedReal S) →
    ∀ x : ι ⊕ ι → ℚ, (∀ a ∈ Subring.closure S, ∀ b ∈ Subring.closure S,
      (a * b - b * a).map (Int.cast : ℤ → ℚ) *ᵥ x = 0) → x = 0

def Controlled (j : Matrix κ κ ℝ) : Prop := ControlsLow j ∧ ControlsMotion j

theorem MatScalar.controlled [Nontrivial κ] (hs : MatScalar j) : Controlled j := by
  constructor
  · intro I _ _ J n v hv T N R den mem hom
    exact dvd_pow (T.low hv hs den mem hom) Fintype.card_pos.ne'
  · intro ι _ _ τ τ' S N ne copies ring mem lie
    exact no_common ne hs copies ring mem lie

theorem main_bound (g d : ℕ) :
    ∃ B : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] [Nontrivial κ],
      Fintype.card κ ≤ 2 * g → ∀ (j : Matrix κ κ ℝ), Controlled j →
      ∀ (n : ℕ) (v : κ → ℤ), HasExactPeriod n v →
      ∀ τ : SiegelSpace (PairIndex κ), τ.IsReduced → (τ.levelStabilizer 1).index ∈ Set.Icc 1 d →
      Copies j τ.complexStructure → LatticeTest j τ.complexStructure n v → n ≤ B := by
  let σ := (GrowthScale.ackermann 4 le_rfl).polySameDim (d + 1)
  have hσ : σ.DimAbsorbs (ack 4) := (GrowthScale.absorbs_ackermann le_rfl).dimAbsorbs.polySameDim _
  let s := ack 5 (16 * g + 80)
  have hdeg : d ≤ σ s :=
    le_trans (Nat.le_succ _) (GrowthScale.le_polySameDim ..)
  obtain ⟨M, pos, kills⟩ := uniform_annihilator (32 * g) (σ (s + 53))
  refine ⟨max ((σ (s + 123)) ^ (2 * g)) M, ?_⟩
  intro κ _ _ _ card j hj n v hv τ reduced index copies T
  have card_pair : Fintype.card (PairIndex κ) ≤ 16 * g := by
    simp only [PairIndex, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    omega
  have ack_le : ack 5 (ack 5 (Fintype.card (PairIndex κ) + 80)) ≤ σ.dim s :=
    ack_mono_right 5 (ack_mono_right 5 (Nat.add_le_add_right card_pair _))
  obtain ⟨N, le, den⟩ | moving := Siegel.cyc_dichotomy reduced hσ.two_pow_of_ack ack_le
    (Set.Icc_subset_Icc_right hdeg index)
  · have h := hj.1 hv T den T.hp (fun _ h => h)
    exact le_max_of_le_left ((Nat.le_of_dvd (pow_pos den.pos _) h).trans
      ((Nat.pow_le_pow_left le _).trans (Nat.pow_le_pow_right (σ.one_le _) card)))
  · obtain ⟨τ', ne, S, u, bound, ⟨N, ring⟩, mem, lie⟩ := moving
    have card' : Fintype.card (PairIndex κ ⊕ PairIndex κ) ≤ 32 * g := by
      rw [Fintype.card_sum]
      omega
    apply le_max_of_le_right
    apply Nat.le_of_dvd pos
    apply T.extract hv
    apply kills _ card' S u bound (hj.2 ne.symm copies ring mem lie)
    intro z hz
    have hc : T.p ∈ Subring.centralizer S := ring.le T.hp
    exact T.eigen (hc z hz).symm

end Cyc
