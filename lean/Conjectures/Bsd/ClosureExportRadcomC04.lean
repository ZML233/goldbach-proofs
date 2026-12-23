import Mathlib
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2
import Conjectures.Goldbach.BsdClosureExportRadcomC02

/-!
BSD desk export of RADCOM C04 vocabulary, built on the verified Goldbach C03 V2 and C02 modules.
Carrier: Band.le_or_disj from C04/Slot/BoxBasic.lean, inlined as an interval-order statement.
Exports under Conjectures.Bsd.SeedC04: GoodSet with SetLike, PartialOrder, Infinite and exists_mem;
Band, Box and their basic API; QMat/QRow/HMat with HMat.diagId; the Sep.CatSep predicate.
Deep C04 structures remain disclosed gaps; see REPORT.
-/

noncomputable section

open MeasureTheory Filter Topology Set

namespace Conjectures.Bsd

/-- Carrier: a band avoiding both endpoints of another band is contained in it or disjoint from it. -/
theorem ClosureExportRadcomC04 :
    ∀ {a b c d : ℝ}, a < b → c < d → ¬ (a < c ∧ c < b) → ¬ (a < d ∧ d < b) → ((c ≤ a ∧ b ≤ d) ∨ b ≤ c ∨ d ≤ a) := by
  intro a b c d hab hcd h1 h2
  by_cases hca : c ≤ a
  · by_cases hbd : b ≤ d
    · exact Or.inl ⟨hca, hbd⟩
    · have hdb : d < b := lt_of_not_ge hbd
      have hda : d ≤ a := by
        by_contra h
        exact h2 ⟨lt_of_not_ge h, hdb⟩
      exact Or.inr (Or.inr hda)
  · have hac : a < c := lt_of_not_ge hca
    have hbc : b ≤ c := by
      by_contra h
      exact h1 ⟨hac, lt_of_not_ge h⟩
    exact Or.inr (Or.inl hbc)

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC04

/-- A cofinite set of rational primes, the good primes. -/
structure GoodSet where
  carrier : Set Nat.Primes
  cofinite : carrierᶜ.Finite

namespace GoodSet

instance : SetLike GoodSet Nat.Primes where
  coe := carrier
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

lemma ext {s t : GoodSet} (h : ∀ p : Nat.Primes, p ∈ s ↔ p ∈ t) : s = t :=
  SetLike.ext h

instance : PartialOrder GoodSet := .ofSetLike GoodSet

lemma mem_cofinite (s : GoodSet) : (s : Set Nat.Primes) ∈ Filter.cofinite := s.cofinite

lemma eventually_mem (s : GoodSet) : ∀ᶠ p in Filter.cofinite, p ∈ s := s.cofinite

lemma infinite (s : GoodSet) : (s : Set Nat.Primes).Infinite := by
  change s.carrier.Infinite
  simpa using s.cofinite.infinite_compl

instance (s : GoodSet) : Infinite s := s.infinite.to_subtype

lemma exists_mem (s : GoodSet) : ∃ p : Nat.Primes, p ∈ s := s.infinite.nonempty

lemma exists_mem_ne (s : GoodSet) (p : Nat.Primes) : ∃ q : Nat.Primes, q ∈ s ∧ q ≠ p :=
  (s.eventually_mem.and (Filter.eventually_cofinite_ne p)).exists

end GoodSet

/-- An open interval of log frequencies of allowed bandwidth. -/
structure Band where
  lo : ℝ
  hi : ℝ
  lo_lt_hi : lo < hi
  small : hi - lo ≤ 0.54

/-- A frequency band with a nonnegative thickness parameter. -/
structure Box extends band : Band where
  h : ℝ
  h_nonneg : 0 ≤ h

namespace Band

variable {I J K : Band} {x : ℝ}

lemma ext {I J : Band} (hlo : I.lo = J.lo) (hhi : I.hi = J.hi) : I = J := by
  cases I; cases J; simp_all

def carrier (I : Band) : Set ℝ := Set.Ioo I.lo I.hi

def oc (I : Band) : Set ℝ := Set.Ioc I.lo I.hi

def ell (I : Band) : ℝ := I.hi - I.lo

def nuLo (I : Band) : ℝ := Real.exp I.lo

def nuHi (I : Band) : ℝ := Real.exp I.hi

def dNu (I : Band) : ℝ := I.nuHi - I.nuLo

def avgNu (I : Band) : ℝ := I.dNu / I.ell

lemma mem_carrier : x ∈ I.carrier ↔ I.lo < x ∧ x < I.hi := Iff.rfl

lemma mem_oc : x ∈ I.oc ↔ I.lo < x ∧ x ≤ I.hi := Iff.rfl

lemma carrier_subset : I.carrier ⊆ I.oc := Set.Ioo_subset_Ioc_self

lemma hi_mem_oc (I : Band) : I.hi ∈ I.oc := ⟨I.lo_lt_hi, le_rfl⟩

lemma carrier_nonempty (I : Band) : I.carrier.Nonempty := Set.nonempty_Ioo.mpr I.lo_lt_hi

lemma oc_nonempty (I : Band) : I.oc.Nonempty := ⟨_, I.hi_mem_oc⟩

lemma ell_pos : 0 < I.ell := sub_pos.mpr I.lo_lt_hi
lemma ell_le : I.ell ≤ 0.54 := I.small
lemma nuLo_pos : 0 < I.nuLo := Real.exp_pos _
lemma nuHi_pos : 0 < I.nuHi := Real.exp_pos _
lemma nuLo_lt_nuHi : I.nuLo < I.nuHi := Real.exp_lt_exp.mpr I.lo_lt_hi
lemma dNu_pos : 0 < I.dNu := sub_pos.mpr I.nuLo_lt_nuHi
lemma avgNu_pos : 0 < I.avgNu := div_pos I.dNu_pos I.ell_pos

/-- The order is inclusion. -/
instance : PartialOrder Band where
  le I J := J.lo ≤ I.lo ∧ I.hi ≤ J.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1, h.2.trans g.2⟩
  le_antisymm _ _ h g := Band.ext (le_antisymm g.1 h.1) (le_antisymm h.2 g.2)

lemma le_def {I J : Band} : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Iff.rfl

/-- Translate in log frequency. -/
def translate (I : Band) (t : ℝ) : Band where
  lo := I.lo + t
  hi := I.hi + t
  lo_lt_hi := by simpa using add_lt_add_right I.lo_lt_hi t
  small := by simpa using I.small

@[simp] lemma lo_translate (t : ℝ) : (I.translate t).lo = I.lo + t := rfl
@[simp] lemma hi_translate (t : ℝ) : (I.translate t).hi = I.hi + t := rfl
@[simp] lemma ell_translate (t : ℝ) : (I.translate t).ell = I.ell := by simp [ell]

@[simp] lemma translate_zero : I.translate 0 = I := by
  apply Band.ext <;> simp

lemma translate_translate (s t : ℝ) : (I.translate s).translate t = I.translate (s + t) := by
  apply Band.ext <;> simp [add_assoc]

/-- Bands are disjoint. Endpoints may touch. -/
def Disj (I J : Band) : Prop := I.hi ≤ J.lo ∨ J.hi ≤ I.lo

lemma Disj.symm {I J : Band} (h : I.Disj J) : J.Disj I := Or.symm h

lemma not_disj : ¬ I.Disj J ↔ J.lo < I.hi ∧ I.lo < J.hi := by
  rw [Disj, not_or, not_le, not_le]

@[simp] lemma not_disj_self (I : Band) : ¬ I.Disj I := not_disj.mpr ⟨I.lo_lt_hi, I.lo_lt_hi⟩

/-- A band avoiding two endpoints is either contained in their interval or outside it. -/
lemma le_or_disj (lo : J.lo ∉ I.carrier) (hi : J.hi ∉ I.carrier) :
    I ≤ J ∨ I.Disj J := by
  by_cases hca : J.lo ≤ I.lo
  · by_cases hbd : I.hi ≤ J.hi
    · exact Or.inl ⟨hca, hbd⟩
    · have hdb : J.hi < I.hi := lt_of_not_ge hbd
      have hda : J.hi ≤ I.lo := by
        by_contra h
        exact hi ⟨lt_of_not_ge h, hdb⟩
      exact Or.inr (Or.inr hda)
  · have hac : I.lo < J.lo := lt_of_not_ge hca
    have hbc : I.hi ≤ J.lo := by
      by_contra h
      exact lo ⟨hac, lt_of_not_ge h⟩
    exact Or.inr (Or.inl hbc)

/-- Nondegenerate intersection. -/
def inter (I J : Band) (h : ¬ I.Disj J) : Band where
  lo := max I.lo J.lo
  hi := min I.hi J.hi
  lo_lt_hi := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨I.lo_lt_hi, (not_disj.mp h).2⟩, (not_disj.mp h).1, J.lo_lt_hi⟩
  small :=
    (sub_le_sub (min_le_left ..) (le_max_left ..)).trans I.small

@[simp] lemma lo_inter (h : ¬ I.Disj J) : (I.inter J h).lo = max I.lo J.lo := rfl
@[simp] lemma hi_inter (h : ¬ I.Disj J) : (I.inter J h).hi = min I.hi J.hi := rfl

lemma inter_le_left (h : ¬ I.Disj J) : I.inter J h ≤ I := ⟨le_max_left .., min_le_left ..⟩
lemma inter_le_right (h : ¬ I.Disj J) : I.inter J h ≤ J := ⟨le_max_right .., min_le_right ..⟩

lemma carrier_inter (h : ¬ I.Disj J) : (I.inter J h).carrier = I.carrier ∩ J.carrier :=
  Set.Ioo_inter_Ioo.symm

lemma oc_inter (h : ¬ I.Disj J) : (I.inter J h).oc = I.oc ∩ J.oc :=
  Set.Ioc_inter_Ioc.symm

/-- Partition of a half-open interval into half-open bands. -/
structure Partition (a b : ℝ) {ι : Type*} (f : ι → Band) : Prop where
  disj : Pairwise (fun i j ↦ (f i).Disj (f j))
  union_oc : (⋃ i, (f i).oc) = Set.Ioc a b

/-- Subdivision of a band as a half-open interval. -/
abbrev Subdivision {ι : Type*} (I : Band) (f : ι → Band) := Partition I.lo I.hi f

/-- Make a Band with given lower endpoint and length. -/
def ofEll (lo e : ℝ) (he : 0 < e) (hes : e ≤ 0.54) : Band where
  lo := lo
  hi := lo + e
  lo_lt_hi := by simpa using he
  small := by simpa using hes

@[simp] lemma lo_ofEll (x e : ℝ) (he : 0 < e) (hes : e ≤ 0.54) : (ofEll x e he hes).lo = x := rfl
@[simp] lemma hi_ofEll (x e : ℝ) (he : 0 < e) (hes : e ≤ 0.54) : (ofEll x e he hes).hi = x + e := rfl
@[simp] lemma ell_ofEll (x e : ℝ) (he : 0 < e) (hes : e ≤ 0.54) : (ofEll x e he hes).ell = e := by simp [ell]

instance : Inhabited Band := ⟨ofEll 0 0.54 (by norm_num) le_rfl⟩

/-- Make a box of given thickness, clipping negative thickness to zero. -/
def box (I : Band) (t : ℝ) : Box := ⟨I, max t 0, le_max_right ..⟩

@[simp] lemma band_box (I : Band) (t : ℝ) : (I.box t).band = I := rfl
@[simp] lemma h_box (I : Band) (t : ℝ) : (I.box t).h = max t 0 := rfl
lemma h_box_of_nonneg (I : Band) {t : ℝ} (ht : 0 ≤ t) : (I.box t).h = t := max_eq_left ht

end Band

namespace Box

variable (B : Box)

lemma ext {A B : Box} (h : A.band = B.band) (hh : A.h = B.h) : A = B := by
  cases A; cases B; simp_all

/-- Box mass. -/
def mass : ℝ := B.h * B.ell

def vol : ℝ := B.h * B.dNu

lemma mass_nonneg : 0 ≤ B.mass := mul_nonneg B.h_nonneg B.ell_pos.le
lemma vol_nonneg : 0 ≤ B.vol := mul_nonneg B.h_nonneg B.dNu_pos.le
lemma mass_pos : 0 < B.mass ↔ 0 < B.h := mul_pos_iff_of_pos_right B.ell_pos
lemma vol_pos : 0 < B.vol ↔ 0 < B.h := mul_pos_iff_of_pos_right B.dNu_pos

/-- The product order on band and thickness. -/
instance : PartialOrder Box where
  le A B := A.band ≤ B.band ∧ A.h ≤ B.h
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩
  le_antisymm _ _ h g := Box.ext (le_antisymm h.1 g.1) (le_antisymm h.2 g.2)

lemma le_def {A B : Box} : A ≤ B ↔ A.band ≤ B.band ∧ A.h ≤ B.h := Iff.rfl

instance : Inhabited Box := ⟨⟨default, 0, le_rfl⟩⟩

@[simp] lemma max_h_zero : max B.h 0 = B.h := max_eq_left B.h_nonneg

@[simp] lemma box_h : B.band.box B.h = B := Box.ext rfl (max_eq_left B.h_nonneg)

/-- Change band, for example restrict to a subband. -/
def withBand (I : Band) : Box := {B with band := I}

@[simp] lemma band_withBand (I : Band) : (B.withBand I).band = I := rfl
@[simp] lemma h_withBand (I : Band) : (B.withBand I).h = B.h := rfl
@[simp] lemma withBand_band : B.withBand B.band = B := rfl

lemma withBand_le {I : Band} (h : I ≤ B.band) : B.withBand I ≤ B := ⟨h, le_rfl⟩

end Box

abbrev QMat (ι κ : Type) := Conjectures.Bsd.SeedC03.QMat ι κ

abbrev QRow (ι : Type) := Conjectures.Bsd.SeedC03.QRow ι

abbrev HMat (ι : Type) := Conjectures.Bsd.SeedC03.HMat ι

namespace HMat

variable {ι : Type}

/-- Identity on a finite set of axes. -/
def diagId (s : Finset ι) : HMat ι := Conjectures.Bsd.SeedC03.HMat.diagId s

@[simp] theorem mat_diagId (s : Finset ι) :
    (diagId s).mat = Conjectures.Bsd.SeedC03.QMat.diagId s := rfl

end HMat

namespace Sep

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet

/-- Category separation predicate, inherited from the verified C02 module. -/
abbrev CatSep (D₀ : ℕ → ℕ) (C : Sheet) [C.Length] : Prop :=
  Conjectures.Bsd.SeedC02.Sep.CatSep D₀ C

end Sep

end Conjectures.Bsd.SeedC04
