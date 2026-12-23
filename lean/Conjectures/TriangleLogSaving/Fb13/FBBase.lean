import Conjectures.TriangleLogSaving.Pf17.Setup

noncomputable section
namespace FB
open scoped Classical
open Finset Filter
open Real (log exp)

def ev (X : ℕ) := (Ico X (2*X)).filter Even
def rare (P : ℕ → Prop) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ X : ℕ in atTop,
    (((ev X).filter fun n => ¬ P n).card:ℝ) < η*X
def typical : Filter ℕ where
  sets := {s | rare (fun n => n ∈ s)}
  univ_sets := by
    intro η hη
    filter_upwards [eventually_gt_atTop 0] with X hX
    simp only [Set.mem_univ, not_true_eq_false, filter_false, card_empty, Nat.cast_zero]
    positivity
  sets_of_superset := by
    intro s t h hst η hη
    filter_upwards [h η hη] with X hX
    have hi : ((ev X).filter fun n => n ∉ t) ⊆ ((ev X).filter fun n => n ∉ s) := by
      intro n hn
      obtain ⟨hm,ht⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hm, fun hu => ht (hst hu)⟩
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hi)) hX
  inter_sets := by
    intro s t hs ht η hη
    filter_upwards [hs (η/2) (half_pos hη), ht (η/2) (half_pos hη)] with X hX hY
    let A := (ev X).filter fun n => n ∉ s
    let B := (ev X).filter fun n => n ∉ t
    refine lt_of_le_of_lt (b := ((A.card + B.card : ℕ) : ℝ)) ?_ ?_
    · refine Nat.cast_le.mpr ((card_le_card ?_).trans (card_union_le A B))
      intro n hn
      let di : DecidablePred (fun n => n ∉ s ∩ t) := fun n => @instDecidableNot (n ∈ s ∩ t) (Classical.propDecidable _)
      have hboth : n ∈ ev X ∧ n ∉ s ∩ t := (@Finset.mem_filter ℕ (fun n => n ∉ s ∩ t) di (ev X) n).mp hn
      obtain ⟨hne, hn⟩ := hboth
      by_cases hi : n ∈ s
      · exact mem_union_right _ (mem_filter.mpr ⟨hne,fun h' => hn ⟨hi,h'⟩⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hne, hi⟩)
    · rw [Nat.cast_add]
      unfold A B
      linarith

theorem typical_iff (P : ℕ → Prop) : (∀ᶠ n : ℕ in typical, P n) ↔ rare P := Iff.rfl

theorem typical_le : typical ≤ (atTop : Filter ℕ) := by
  apply Filter.le_def.mpr
  intro s hs
  obtain ⟨N,hN⟩ := mem_atTop_sets.mp hs
  intro η hη
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with X hX hx
  have h : ((ev X).filter fun n => n ∉ s) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨he,h⟩ := mem_filter.mp hn
    exact h (hN n (hX.trans (mem_Ico.mp (mem_filter.mp he).1).1))
  rw [h, card_empty, Nat.cast_zero]
  positivity

def lo (n : ℕ) := (n-1)/4
def hi (n : ℕ) := (n-1)/2
def window (n : ℕ) := Ioc (lo n) (hi n)
def pairs (n : ℕ) := (window n).filter fun x => Nat.Prime x ∧ Nat.Prime (n-x)
def pc (n : ℕ) : ℝ := (pairs n).card
def lgMean (n : ℕ) : ℝ := (∑ x ∈ pairs n, log ((x:ℝ)/n)) / pc n
def theta (x : ℕ) : ℝ := if Nat.Prime x then log x else 0
def primeInd (x : ℕ) : ℝ := if Nat.Prime x then 1 else 0
def psum (n a b : ℕ) : ℝ := ∑ x ∈ Ioc a b, theta x * theta (n-x)
def pcount (n a b : ℕ) : ℝ := ((Ioc a b).filter fun x => Nat.Prime x ∧ Nat.Prime (n-x)).card
def Uniform (w : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in typical, ∃ S : ℝ, 1/2 ≤ S ∧
    ∀ a b : ℕ, lo n ≤ a → a ≤ b → b ≤ hi n →
      |w n a b - S*((b:ℝ) - a)| ≤ ε*S*n
def PrimeWeighted : Prop := Uniform psum
def PrimePlain : Prop := Uniform (fun n a b => pcount n a b * (log n)^2)
def Many : Prop := ∀ᶠ n : ℕ in typical, (n:ℝ) ≤ 20 * pc n * (log n)^2
def LogMean : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in typical, |lgMean n + 1| ≤ ε

def center : ℝ := 1/(1+2*exp (-((1+log 2)/4)))
def slope : ℝ := 9/2 - 4/(1-center)
def factor : ℝ := 4/(center*(1-center))
def shift : ℝ := slope/factor
def level (α b : ℝ) (n : ℕ) := ⌊exp (α * log n + b)⌋₊ + 1
def small (n : ℕ) := Nat.nthRoot 3 n + 1
def coeff (C x : ℕ) : ℝ := ∑ p ∈ (Icc C (x/C)).filter Nat.Prime, 1/(p:ℝ)
def roughInd (C x : ℕ) : ℝ := if C ≤ x.minFac then 1 else 0
def rem (C x : ℕ) : ℝ := roughInd C x - (1+coeff C x)*primeInd x
def count (n C : ℕ) : ℝ :=
  ((window n).filter fun x => (n-x).Prime ∧ C ≤ x.minFac).card
def model (n C : ℕ) : ℝ := ∑ x ∈ pairs n, (1+coeff C x)
def Ratio (c : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in typical,
    |log n * (count n (c n) - model n (c n))| ≤ ε * pc n
def WeightLimit : Prop := ∀ b : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ x ∈ window n,
    |log n * (3*(1+coeff (small n) x) - 4*(1+coeff (level center b n) x)) -
       (slope * log ((x:ℝ)/n) + factor*b)| ≤ ε
def Cross : Prop := ∀ b : ℝ, b ≠ shift → ∀ᶠ n : ℕ in typical,
   0 < (b - shift) * (3*count n (small n) - 4*count n (level center b n))
def Harmonic : Prop :=
   ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ M → M ≤ N^6 →
     |(∑ p ∈ (Icc N M).filter Nat.Prime, 1/(p:ℝ)) -
       (log (log M) - log (log N))| ≤ 1/(log N)^2
def Admissible (c : ℕ → ℕ) : Prop := MonotoneOn c (Set.Ici 2) ∧
   ∀ᶠ n : ℕ in atTop, small n ≤ c n ∧ 4 * c n ^ 2 ≤ n

end FB
end
