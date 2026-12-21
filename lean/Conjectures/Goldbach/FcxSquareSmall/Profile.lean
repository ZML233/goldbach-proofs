import Conjectures.Erdos.Oai14OrderTriple.Stability

/-
SPDX-License-Identifier: Apache-2.0
Isolated double readings on [1,2). Adapted from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple, specifically
SmallPrimes, Covers, FourthRoots, Column and Stability, under Apache-2.0.
-/

noncomputable section
namespace OrderTriple
open Real MeasureTheory OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open scoped OAI.NumberTheory.Beal.Cyclic

/-- The order is two on the first unit interval and zero elsewhere. -/
inductive CoverIso
  | first
  deriving DecidableEq

def CoverIso.fee (_ : CoverIso) : ℝ := (7*log 2 - 3*log 3 - Γ)/2

theorem feeIso_lt (k : CoverIso) : k.fee < -0.429449 := by
  unfold CoverIso.fee
  linarith only [log_two_lt_d9, log_three_gt_d9, gamma_lower]

def gainIso (s w c d : ℝ) :=
  (∫ t in log 1..log 2, two w c d t) - s*w

def OfferIso (s c d : ℝ) (_ : CoverIso) (_ : ℕ) (g : ℝ) : Prop :=
  ∃ w ≥ 0, g ≤ gainIso s w c d

namespace OfferIso
variable {s c d g g' : ℝ} {p : ℕ} {i : CoverIso}

lemma mono (h : OfferIso s c d i p g) (hg : g' ≤ g) : OfferIso s c d i p g' := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨w,hw,hg.trans he⟩

lemma zero (i : CoverIso) (s : ℝ) (p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    OfferIso s 0 (-t) i p (-t/2) := by
  refine ⟨0, le_rfl, ?_⟩
  rw [gainIso, zero_two (by norm_num) (by norm_num) ht]
  exact le_of_eq (by ring)

lemma trivial (i : CoverIso) (s : ℝ) (p : ℕ) : OfferIso s 0 0 i p 0 := by
  simpa using zero i s p (le_refl (0:ℝ))

end OfferIso

section
variable {p : ℕ} [Fact p.Prime]

def NetIso (k : CoverIso) (w u : PadicAlgCl p) (g : ℝ) : Prop :=
  ∃ (F : Spectral.Flag) (c d r : ℝ),
    0 ≤ c ∧ d ≤ c ∧ F.pivot (Shape.hex.row w u) ≠ 0 ∧
    JBound (F.slope (Shape.hex.row w u)) c d ∧
    OfferIso (Shape.hex.penalty F) c d k p r ∧
    g ≤ r + Shape.hex.corr w u / log p

lemma NetIso.mono {k : CoverIso} {w u : PadicAlgCl p} {g g' : ℝ}
    (h : NetIso k w u g) (hle : g' ≤ g) : NetIso k w u g' := by
  obtain ⟨F,c,d,r,hc,hd,hp,hj,ho,hr⟩ := h
  exact ⟨F,c,d,r,hc,hd,hp,hj,ho,hle.trans hr⟩

def LocalIso (k : CoverIso) (w a b : PadicAlgCl p) (g : ℝ) : Prop :=
  ∀ u : PadicAlgCl p, u^3 = a/b →
    NetIso k w u (g - min (padVal a) (padVal b) / 3)

lemma LocalIso.mono {k : CoverIso} {w a b : PadicAlgCl p} {g g' : ℝ}
    (h : LocalIso k w a b g) (hle : g' ≤ g) : LocalIso k w a b g' :=
  fun u hu => (h u hu).mono (sub_le_sub hle le_rfl)

def ComparisonIso (k : CoverIso) : Prop :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι]
    (w : Qbar) (a b : ι → Qbar) (H : ℝ) (g : Nat.Primes → ℝ),
    Shape.hex.Root w →
    (∀ j, a j ≠ 0 ∧ b j ≠ 0) →
    (∀ j u, u^3 = a j/b j → Nonrational w u ∧ Quadratic.Found (Quadratic.slope w u)) →
    g.HasFiniteSupport →
    (∀ σ : Qbar →+* ℂ, ∑ j, termInfinity (σ (a j)) (σ (b j)) ≤ Fintype.card ι * H) →
    (∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ, (∀ j, LocalIso k (σ w) (σ (a j)) (σ (b j)) (d j)) ∧
        Fintype.card ι * g p ≤ ∑ j, d j) →
    primeSum g ≤ H + log 3/4 + k.fee
end

namespace Energy
open OAI.NumberTheory.Beal.Weighted OAI.NumberTheory.Transcendence.Arith

def RIso (_ : CoverIso) : ℝ := 1

theorem mass_posIso (k : CoverIso) : 0 < RIso k := zero_lt_one

def archIso (_ : CoverIso) := same DH + reflection DH DH

lemma archIso_eq (k : CoverIso) : archIso k = 7*log 2 - 3*log 3 - Γ := by
  norm_num [archIso,same,reflection,DH,F]
  simp (disch := norm_num) only [log_div,log_one]
  ring

def overlapIso (_ : CoverIso) (q : ℝ) := intersection DH DH q

lemma largeIso {q : ℝ} (k : CoverIso) (hq : 2 ≤ q) : overlapIso k q = 0 := by
  have hl : (1:ℝ)/q ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith : 0 < q)]
    linarith
  change DH.hi / q ≤ DH.lo at hl
  rw [overlapIso,intersection,max_eq_left (sub_nonpos.mpr
      ((min_le_left ..).trans (hl.trans (le_max_right ..)))),mul_zero]

def contactIso (k : CoverIso) (p : Nat.Primes) :=
  log p.val * (∑ᶠ i : ℕ, overlapIso k (p.val^(i+1) : ℕ))

lemma contactIso_zero (k : CoverIso) (p : Nat.Primes) : contactIso k p = 0 := by
  have h (i : ℕ) : overlapIso k (p.val^(i+1) : ℕ) = 0 :=
    largeIso k (by exact_mod_cast p.prop.two_le.trans (Nat.le_self_pow (by omega : i+1 ≠ 0) _))
  simp only [contactIso,h,finsum_zero,mul_zero]

def CIso (_ : CoverIso) : ℝ := 0

lemma total_contactIso (K : Type) [Field K] [NumberField K] (k : CoverIso) :
    Total (fun v : FinPlace K => contactIso k v.resPrime) (CIso k) := by
  have h : (contactIso k).HasFiniteSupport := by
    simp [Function.HasFiniteSupport, Function.support, contactIso_zero]
  have ht := total_resPrime K h
  simpa [CIso,contactIso_zero] using ht

end Energy

namespace Column
open OAI.NumberTheory.Beal.Jets Energy
variable {p : Nat.Primes} {s : ℂ_[p]} {c d w S g : ℝ} {k : CoverIso}

def PayIso (F : Fontaine p) (s : ℂ_[p]) (_ : CoverIso) (w g : ℝ) : Prop :=
  ∃ f, Segment (Two F s) w 1 2 f ∧ g ≤ amount 1 2 f

lemma one_chargeIso (hs : VBound p s c) (hc : 0 ≤ c)
    (hd : ∀ F : Fontaine p, VBound p (F.D s) d)
    (h : OfferIso S c d k p.val g) :
    ∃ w ≥ 0, ∀ F : Fontaine p, PayIso F s k w (g*Energy.RIso k+S*w) := by
  obtain ⟨w, hw, hg⟩ := h
  refine ⟨w,hw,fun F => ⟨_,two_seg F hs (hd F) hc hw _ _,?_⟩⟩
  unfold gainIso at hg
  rw [RIso,mul_one]
  exact le_sub_iff_add_le.mp hg

def BIso (_ : CoverIso) : ℝ := 2*log 2

def scalarIso (_ : CoverIso) (_ : Nat.Primes) : ℝ := 0

lemma envelopeIso {F : Fontaine p} (hs : VExact p s c) (_hc : 0 ≤ c)
    (hw : 0 ≤ w) (h : PayIso F s k w g) :
    g ≤ scalarIso k p+BIso k/2*w ∧ g ≤ scalarIso k p+RIso k*c-BIso k/2*w := by
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨h₁,h₂⟩ := caps_two hs (by norm_num) (by norm_num) hw hf
  norm_num [BIso,RIso,scalarIso] at h₁ h₂ ⊢
  constructor <;> linarith

end Column

open Energy
lemma fee_eqIso (k : CoverIso) : (archIso k + CIso k)/(2*RIso k) = k.fee := by
  rw [archIso_eq,CIso,RIso,CoverIso.fee,add_zero,mul_one]

end OrderTriple
end
