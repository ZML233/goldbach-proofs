import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
import Conjectures.Bsd.ClosureExportRadcomZFacts2.Profile

noncomputable section

open MeasureTheory Filter Topology Set
open scoped Quaternion
open scoped Classical
open scoped ENNReal

namespace Conjectures.Bsd.SeedC04

open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.SeedC08

variable {G : QGroup}

namespace Band
variable (I : Band)

/-- Frequency strip of a band in phase space. -/
def strip : Set (Z G) := Z.t ⁻¹' I.carrier

@[simp] lemma mem_strip {z : Z G} : z ∈ I.strip ↔ z.t ∈ I.carrier := Iff.rfl

lemma isCompact_preimage_t {S : Set ℝ} (hS : IsCompact S) :
    IsCompact (Z.t ⁻¹' S : Set (Z G)) := by
  have hprod : IsCompact (S ×ˢ (Set.univ : Set G)) :=
    hS.prod (isCompact_univ : IsCompact (Set.univ : Set G))
  have h2 : IsCompact ((Z.equivProd (G := G)) ⁻¹' (S ×ˢ (Set.univ : Set G))) :=
    (Z.equivProd (G := G)).toHomeomorph.isCompact_preimage.mpr hprod
  convert h2 using 1
  ext z
  simp [Z.equivProd, Z.equivProdAux]

lemma isOpen_strip : IsOpen (I.strip (G := G)) := isOpen_Ioo.preimage Z.continuous_t

lemma measurableSet_strip : MeasurableSet (I.strip (G := G)) := I.isOpen_strip.measurableSet

lemma isBounded_strip : Bornology.IsBounded (I.strip (G := G)) :=
  (isCompact_preimage_t (G := G) isCompact_Icc).isBounded.subset
    (preimage_mono Ioo_subset_Icc_self)

lemma strip_mono : Monotone (strip (G := G)) := fun _ _ h => preimage_mono (Ioo_subset_Ioo h.1 h.2)

lemma Disj.disjoint_strip {I J : Band} (h : I.Disj J) :
    Disjoint (I.strip (G := G)) J.strip := by
  refine disjoint_left.mpr (fun z h1 h2 => ?_)
  rcases h with h | h
  · exact h.not_gt (h2.1.trans h1.2)
  · exact h.not_gt (h1.1.trans h2.2)

lemma nuLo_lt_R {z : Z G} (hz : z ∈ I.strip) : I.nuLo < z.R :=
  Real.exp_lt_exp.mpr hz.1

lemma R_lt_nuHi {z : Z G} (hz : z ∈ I.strip) : z.R < I.nuHi :=
  Real.exp_lt_exp.mpr hz.2

@[simp] lemma kappa_real_strip : (kappa G).real I.strip = I.ell := by
  rw [strip, carrier,
    (kappa_time (G := G)).measureReal_preimage measurableSet_Ioo.nullMeasurableSet,
    Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr I.lo_lt_hi.le), ell]

end Band

namespace Box
variable (B : Box)

/-- Step profile on the box. -/
def profile : Profile G := Profile.step B.strip B.h

/-- Step on the sector U of the box. -/
def sector (U : Set G) : Profile G := B.profile.piece (Z.g ⁻¹' U)

lemma profile_apply (z : Z G) :
    B.profile z = B.strip.indicator (fun _ => B.h) z :=
  Profile.step_apply_of_nonneg B.measurableSet_strip B.isBounded_strip B.h_nonneg _

lemma profile_of_mem {z : Z G} (h : z ∈ B.strip) : B.profile z = B.h := by
  rw [profile_apply, indicator_of_mem h]

lemma profile_of_notMem {z : Z G} (h : z ∉ B.strip) : B.profile z = 0 := by
  rw [profile_apply, indicator_of_notMem h]

lemma profile_le (z : Z G) : B.profile z ≤ B.h := by
  by_cases h : z ∈ B.strip
  · exact (B.profile_of_mem h).le
  · exact (B.profile_of_notMem h).le.trans B.h_nonneg

lemma support_profile_subset : (B.profile (G := G)).support ⊆ B.strip :=
  fun _ hz => by_contra (fun h => hz (B.profile_of_notMem h))

lemma support_profile (h : 0 < B.h) : (B.profile (G := G)).support = B.strip :=
  B.support_profile_subset.antisymm
    fun _ hz => B.profile.mem_support.mpr ((B.profile_of_mem hz).symm ▸ h)

lemma le_profile_iff {P : Profile G} :
    P ≤ B.profile ↔ P.support ⊆ B.strip ∧ ∀ z, P z ≤ B.h := by
  constructor
  · intro h
    exact ⟨fun z hz => B.support_profile_subset
      (B.profile.mem_support.mpr ((P.mem_support.mp hz).trans_le (h z))),
      fun z => (h z).trans (B.profile_le z)⟩
  · rintro ⟨hs, h⟩ z
    by_cases hz : P z = 0
    · exact hz.le.trans (B.profile.nonneg z)
    · exact (h z).trans (B.profile_of_mem (hs hz)).ge

lemma profile_mono : Monotone (profile (G := G)) := by
  intro A B h
  exact B.le_profile_iff.mpr
    ⟨A.support_profile_subset.trans (Band.strip_mono h.1),
      fun z => (A.profile_le z).trans h.2⟩

lemma hypo_profile :
    (B.profile (G := G)).hypo = B.strip ×ˢ Ico 0 B.h := by
  ext x
  simp only [Profile.mem_hypo, mem_prod, mem_Ico]
  by_cases h : x.1 ∈ B.strip <;> simp [h, B.profile_of_mem, B.profile_of_notMem]

variable {U : Set G}

lemma sector_apply (hU : MeasurableSet U) (z : Z G) :
    B.sector U z = (B.strip ∩ Z.g ⁻¹' U).indicator (fun _ => B.h) z := by
  classical
  rw [sector, Profile.piece_apply _ (Z.measurable_g hU)]
  simp only [indicator, mem_inter_iff, profile_apply, ite_and]
  split_ifs <;> rfl

lemma sector_le_profile (U : Set G) : B.sector U ≤ B.profile := by
  rw [sector, Profile.piece]
  split
  · exact indicator_le_self' (fun z _ => B.profile.nonneg z)
  · exact fun z => B.profile.nonneg z

/-- Testing mask at a level. -/
def zone (B : Box) (P : Profile G) (s : ℝ) : Set (Z G) :=
  B.strip ∩ {z | s ≤ P z}

end Box

namespace SeedC08

/-- Phase separator supply in terms of a profile charge. -/
def Separates (charge : Box → Profile G → EReal) : Prop :=
  ∀ ⦃F U : Set G⦄, IsCompact F → IsOpen U → F ⊆ U →
    ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ∃ C : ℝ, 0 < C ∧
      ∀ B : Box, B.ell = ℓ →
        ∃ P : Profile G, P.Lsc ∧ B.sector F ≤ P ∧ P ≤ B.sector U ∧
          charge B P ≤ ↑(C * B.nuLo * B.h^2 : ℝ)

end SeedC08

end Conjectures.Bsd.SeedC04
