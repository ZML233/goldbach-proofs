import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Conjectures.BenGreen.BinaryStepCount.Pack019
import Conjectures.BenGreen.BinaryStepCount.Pack028
import Conjectures.BenGreen.BinaryStepCount.Pack034

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/FourthPhaseMoment.lean
section
open scoped BigOperators
namespace Green17

def fourthPhase (q : Fin 4) : ℂ :=
  if q = 0 then 1 else if q = 1 then -1 else if q = 2 then Complex.I else -Complex.I

theorem fourthPhase_scalar (a b : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) :
    (∑ q : Fin 4, fourthPhase q ^ a * star (fourthPhase q) ^ b) =
      if a = b then 4 else 0 := by
  interval_cases a <;> interval_cases b <;>
    simp [Fin.sum_univ_four, fourthPhase, pow_succ, Complex.conj_I,
      Complex.I_mul_I] <;> ring

def phaseMultiplicity {ι : Type*} [DecidableEq ι] (i j x : ι) : ℕ :=
  (if x = i then 1 else 0) + (if x = j then 1 else 0)

theorem phaseMultiplicity_le {ι : Type*} [DecidableEq ι] (i j x : ι) :
    phaseMultiplicity i j x ≤ 2 := by
  unfold phaseMultiplicity
  split <;> split <;> decide

theorem phaseMultiplicity_count {ι : Type*} [DecidableEq ι] (i j x : ι) :
    phaseMultiplicity i j x = Multiset.count x (i ::ₘ j ::ₘ (0 : Multiset ι)) := by
  simp [phaseMultiplicity, Multiset.count_cons, Multiset.count_singleton, add_comm]

theorem product_phaseMultiplicity {ι : Type*} [DecidableEq ι] [Fintype ι]
    {R : Type*} [CommMonoid R] (g : ι → R) (i j : ι) :
    (∏ x, g x ^ phaseMultiplicity i j x) = g i * g j := by
  have h (x a : ι) : g x ^ (if x = a then 1 else 0 : ℕ) = if x = a then g x else 1 := by
    split <;> simp
  simp only [phaseMultiplicity, pow_add, h, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true]

 
noncomputable def fourthPhaseExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Fin 4) → ℂ) : ℂ :=
  (∑ ω, f ω) / (4 : ℂ) ^ Fintype.card ι

theorem fourthPhase_moment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j k l : ι) :
    fourthPhaseExpect (fun ω => fourthPhase (ω i) * fourthPhase (ω j) *
      star (fourthPhase (ω k) * fourthPhase (ω l))) =
      if (i ::ₘ j ::ₘ (0 : Multiset ι)) = k ::ₘ l ::ₘ 0 then 1 else 0 := by
  let g (x : ι) (q : Fin 4) :=
    fourthPhase q ^ phaseMultiplicity i j x * star (fourthPhase q) ^ phaseMultiplicity k l x
  have h (ω : ι → Fin 4) :
      (∏ x, g x (ω x)) = fourthPhase (ω i) * fourthPhase (ω j) *
        star (fourthPhase (ω k) * fourthPhase (ω l)) := by
    unfold g
    rw [Finset.prod_mul_distrib, product_phaseMultiplicity, product_phaseMultiplicity]
    simp
  have factored :
      (∑ ω : ι → Fin 4, ∏ x, g x (ω x)) = ∏ x, ∑ q : Fin 4, g x q := by
    simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset Finset.univ g
  have scalar (x : ι) :
      (∑ q, g x q) = if phaseMultiplicity i j x = phaseMultiplicity k l x then 4 else 0 :=
    fourthPhase_scalar _ _ (phaseMultiplicity_le _ _ _) (phaseMultiplicity_le _ _ _)
  have den : (4 : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold fourthPhaseExpect
  simp only [← h, factored, scalar]
  by_cases he : (i ::ₘ j ::ₘ (0 : Multiset ι)) = k ::ₘ l ::ₘ 0
  · have hh (x : ι) : phaseMultiplicity i j x = phaseMultiplicity k l x := by
      simp only [phaseMultiplicity_count, he]
    simp only [ite_eq_left he, hh, ite_true, Finset.prod_const, Finset.card_univ, div_self den]
  · have hbad : ∃ x, phaseMultiplicity i j x ≠ phaseMultiplicity k l x := by
      simpa only [Multiset.ext, ← phaseMultiplicity_count, not_forall] using he
    obtain ⟨x, hx⟩ := hbad
    have hz : (∏ y : ι, (if phaseMultiplicity i j y = phaseMultiplicity k l y then (4 : ℂ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)
    rw [ite_eq_right he, hz, zero_div]

theorem phasePair_eq_iff {ι : Type*} [DecidableEq ι] (i j k l : ι) :
    (i ::ₘ j ::ₘ (0 : Multiset ι)) = k ::ₘ l ::ₘ 0 ↔
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  by_cases h : i = k
  · subst k
    simp only [Multiset.cons_inj_right, Multiset.cons_inj_left, true_and]
    exact ⟨Or.inl, fun h => h.elim id (fun q => q.2.trans q.1)⟩
  · constructor
    · intro he
      have ik : i ∈ k ::ₘ l ::ₘ (0 : Multiset ι) := by rw [← he]; simp
      have il : i = l := by simpa [h] using ik
      subst l
      have eq : i ::ₘ j ::ₘ (0 : Multiset ι) = i ::ₘ k ::ₘ 0 := by
        rw [← Multiset.cons_swap k i]
        exact he
      exact Or.inr ⟨rfl, by simpa using eq⟩
    · rintro (⟨hn, _⟩ | ⟨rfl,rfl⟩)
      · exact (h hn).elim
      · exact Multiset.cons_swap _ _ _

theorem phasePair_contract {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ι → ι → ℂ) (i j : ι) :
    (∑ k, ∑ l, if (i ::ₘ j ::ₘ (0 : Multiset ι)) = k ::ₘ l ::ₘ 0 then K i j k l else 0) =
      K i j i j + if i = j then 0 else K i j j i := by
  simp only [phasePair_eq_iff]
  by_cases hij : i = j
  · subst j
    have disj (k l : ι) : (i = k ∧ i = l) ∨ (i = l ∧ i = k) ↔ (i = k ∧ i = l) := by tauto
    simp_rw [disj, ite_and, ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, add_zero]
  · have point (k l : ι) :
        (if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then K i j k l else 0) =
        (if i = k ∧ j = l then K i j k l else 0) +
        (if j = k ∧ i = l then K i j k l else 0) := by
      by_cases a : i = k ∧ j = l <;> by_cases b : j = k ∧ i = l
      · exact (hij (a.1.trans b.1.symm)).elim
      · rw [ite_eq_left a, ite_eq_right b, add_zero]
        exact ite_eq_left (Or.inl a)
      · rw [ite_eq_right a, ite_eq_left b, zero_add]
        exact ite_eq_left (Or.inr ⟨b.2,b.1⟩)
      · have nb : ¬(i=l ∧ j=k) := fun q => b ⟨q.2,q.1⟩
        simp [a,b,nb]
    simp_rw [point, Finset.sum_add_distrib, ite_and, ← Finset.ite_sum_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_eq_right hij]

theorem fourthPhaseExpect_sum {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T]
    (f : T → (ι → Fin 4) → ℂ) :
    fourthPhaseExpect (fun ω => ∑ t, f t ω) = ∑ t, fourthPhaseExpect (f t) := by
  unfold fourthPhaseExpect
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem fourthPhaseExpect_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (f : (ι → Fin 4) → ℂ) :
    fourthPhaseExpect (fun ω => c * f ω) = c * fourthPhaseExpect f := by
  simp only [fourthPhaseExpect, ← Finset.mul_sum, mul_div_assoc]

 
theorem fourthPhase_weightedPairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ι → ι → ℂ) :
    fourthPhaseExpect (fun ω => ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      K i j k l * (fourthPhase (ω i) * fourthPhase (ω j) *
        star (fourthPhase (ω k) * fourthPhase (ω l)))) =
       ∑ i : ι, ∑ j : ι, (K i j i j + (if i = j then 0 else K i j j i)) := by
  simp_rw [fourthPhaseExpect_sum, fourthPhaseExpect_mul_left, fourthPhase_moment,
    mul_ite, mul_one, mul_zero, phasePair_contract]

 
theorem fourthPhase_weightedPairs_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ι → ι → ℂ) (symm : ∀ i j, K i j j i = K i j i j) :
    fourthPhaseExpect (fun ω => ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      K i j k l * (fourthPhase (ω i) * fourthPhase (ω j) *
        star (fourthPhase (ω k) * fourthPhase (ω l)))) =
      (∑ i, K i i i i) + 2 * (∑ i, ∑ j, if i = j then 0 else K i j i j) := by
  rw [fourthPhase_weightedPairs]
  have h (i : ι) : (∑ j, K i j i j) = K i i i i + (∑ j, if i = j then 0 else K i j i j) := by
    have hp (j : ι) : K i j i j =
        (if i = j then K i j i j else 0) + (if i = j then 0 else K i j i j) := by
      split <;> simp
    calc
      _ = ∑ j, ((if i = j then K i j i j else 0) + (if i = j then 0 else K i j i j)) :=
        Finset.sum_congr rfl fun j _ => hp j
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
  simp_rw [symm, Finset.sum_add_distrib, h]
  rw [Finset.sum_add_distrib]
  ring

end Green17
end

-- Green17/SwapPhaseExpansion.lean
section
open scoped BigOperators
namespace Green17

 
noncomputable def phaseMix {ι X : Type*} [Fintype ι]
    (h : ι → X → ℂ) (ω : ι → Fin 4) (x : X) : ℂ :=
  ∑ i, fourthPhase (ω i) * h i x

theorem phaseMix_fourPoint_expand {ι X : Type*} [Fintype ι]
    (h : ι → X → ℂ) (ω : ι → Fin 4) (a b c d : X) :
    phaseMix h ω a * phaseMix h ω b * star (phaseMix h ω c * phaseMix h ω d) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        (h i a * h j b * star (h k c * h l d)) *
          (fourthPhase (ω i) * fourthPhase (ω j) * star (fourthPhase (ω k) * fourthPhase (ω l))) := by
  have expand (f g u v : ι → ℂ) :
      (∑ i, f i) * (∑ j, g j) * ((∑ k, u k) * (∑ l, v l)) =
        ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, (f i * (g j * (u k * v l))) := by
    simp only [mul_assoc]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hm : star (phaseMix h ω c * phaseMix h ω d) =
      (∑ k : ι, star (fourthPhase (ω k) * h k c)) *
        (∑ l : ι, star (fourthPhase (ω l) * h l d)) := by
    simp [phaseMix, mul_comm]
  rw [hm]
  unfold phaseMix
  rw [expand]
  apply Finset.sum_congr rfl fun i _ => ?_
  apply Finset.sum_congr rfl fun j _ => ?_
  apply Finset.sum_congr rfl fun k _ => ?_
  apply Finset.sum_congr rfl fun l _ => ?_
  simp only [star_mul']
  ring

theorem swapJointMean_sum_phase {I S T : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype T] (W : ((I → S) × (I → S)) → ℂ)
    (F : T → ((I → S) × (I → S)) → ((I → S) × (I → S)) → ℂ) :
    swapJointMean W (fun p q => ∑ t, F t p q) = ∑ t, swapJointMean W (F t) := by
  simp only [swapJointMean, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ((I → S) × (I → S))))
    (t := (Finset.univ : Finset T))]
  rw [Finset.sum_comm]

theorem swapJointMean_mul_right_phase {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (W : ((I → S) × (I → S)) → ℂ)
    (F : ((I → S) × (I → S)) → ((I → S) × (I → S)) → ℂ) (c : ℂ) :
    swapJointMean W (fun p q => F p q * c) = swapJointMean W F * c := by
  simp only [swapJointMean, ← mul_assoc, ← Finset.sum_mul]
  ring

theorem wordSwapFour_phaseMix_expand {I S ι : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype ι] (w : I → S → ℝ) (h : ι → (I → S) → ℂ) (ω : ι → Fin 4) :
    wordSwapFour w (phaseMix h ω) (phaseMix h ω) (phaseMix h ω) (phaseMix h ω) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        wordSwapFour w (h i) (h j) (h k) (h l) *
          (fourthPhase (ω i) * fourthPhase (ω j) * star (fourthPhase (ω k) * fourthPhase (ω l))) := by
  simp_rw [wordSwapFour_eq_swapJointMean, phaseMix_fourPoint_expand,
    swapJointMean_sum_phase, swapJointMean_mul_right_phase]

theorem wordSwapEnergy_phaseMix_expected {I S ι : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype ι] [DecidableEq ι] (w : I → S → ℝ) (h : ι → (I → S) → ℂ) :
    fourthPhaseExpect (fun ω => (wordSwapEnergy w (phaseMix h ω) (phaseMix h ω) : ℂ)) =
      ∑ i : ι, ∑ j : ι, (wordSwapFour w (h i) (h j) (h i) (h j) +
        if i = j then 0 else wordSwapFour w (h i) (h j) (h j) (h i)) := by
  simp_rw [← wordSwapFour_repeated, wordSwapFour_phaseMix_expand]
  exact fourthPhase_weightedPairs _

theorem wordSwapFour_conjugate_exchange_phase {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (a b c d : (I → S) → ℂ) :
    wordSwapFour w a b d c = wordSwapFour w a b c d := by
  unfold wordSwapFour
  apply Finset.sum_congr rfl
  intro p _
  have e := swapAverage_precompose_exchangePair (fun q => c q.1 * d q.2) Finset.univ p
  simp only [exchangePair_univ, Prod.fst_swap, Prod.snd_swap] at e
  have e' : swapAverage (fun q => d q.1 * c q.2) p = swapAverage (fun q => c q.1 * d q.2) p := by
    simpa only [mul_comm] using e
  rw [e']

theorem wordSwapFour_first_exchange_phase {I S : Type*} [Fintype I] [DecidableEq I]
    [Fintype S] (w : I → S → ℝ) (a b c d : (I → S) → ℂ) :
    wordSwapFour w b a c d = wordSwapFour w a b c d := by
  unfold wordSwapFour
  apply Fintype.sum_equiv (Equiv.prodComm (I → S) (I → S))
  intro p
  have e := swapAverage_exchangePair (fun q => c q.1 * d q.2) Finset.univ p
  simp only [exchangePair_univ] at e
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, e]
  ring

 
theorem wordSwapEnergy_phaseMix_ordered {I S ι : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype ι] [DecidableEq ι] (w : I → S → ℝ) (h : ι → (I → S) → ℂ) :
    fourthPhaseExpect (fun ω => (wordSwapEnergy w (phaseMix h ω) (phaseMix h ω) : ℂ)) =
      (∑ i, wordSwapFour w (h i) (h i) (h i) (h i)) +
      2 * (∑ i, ∑ j, if i = j then 0 else wordSwapFour w (h i) (h j) (h i) (h j)) := by
  simp_rw [← wordSwapFour_repeated, wordSwapFour_phaseMix_expand]
  exact fourthPhase_weightedPairs_symmetric _ fun i j =>
    wordSwapFour_conjugate_exchange_phase w (h i) (h j) (h i) (h j)

theorem orderedPairs_twice_lt_phase {ι : Type*} [Fintype ι] [LinearOrder ι]
    (K : ι → ι → ℂ) (symm : ∀ i j, K j i = K i j) :
    (∑ i, ∑ j, if i = j then 0 else K i j) =
      2 * (∑ i, ∑ j, if i < j then K i j else 0) := by
  have split (i j : ι) : (if i = j then 0 else K i j) =
      (if i < j then K i j else 0) + (if j < i then K i j else 0) := by
    rcases lt_trichotomy i j with a | rfl | b
    · simp [a, a.ne, not_lt_of_ge a.le]
    · simp
    · simp [b, b.ne.symm, not_lt_of_ge b.le]
  simp_rw [split, Finset.sum_add_distrib]
  have he : (∑ i, ∑ j, if j < i then K i j else 0) =
      ∑ i, ∑ j, if i < j then K i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl fun i _ => ?_
    apply Finset.sum_congr rfl fun j _ => ?_
    rw [symm i j]
  rw [he]
  ring

 
theorem wordSwapEnergy_phaseMix_lt {I S ι : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype ι] [LinearOrder ι] (w : I → S → ℝ) (h : ι → (I → S) → ℂ) :
    fourthPhaseExpect (fun ω => (wordSwapEnergy w (phaseMix h ω) (phaseMix h ω) : ℂ)) =
      (∑ i, wordSwapFour w (h i) (h i) (h i) (h i)) +
      4 * (∑ i, ∑ j, if i < j then wordSwapFour w (h i) (h j) (h i) (h j) else 0) := by
  rw [wordSwapEnergy_phaseMix_ordered]
  rw [orderedPairs_twice_lt_phase]
  · ring
  · intro i j
    exact (wordSwapFour_first_exchange_phase w (h i) (h j) (h j) (h i)).trans
      (wordSwapFour_conjugate_exchange_phase w (h i) (h j) (h i) (h j))

theorem wordSwapFour_scale_phase {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (a b c d : (I → S) → ℂ) (α β γ δ : ℂ) :
    wordSwapFour w (fun x => α * a x) (fun x => β * b x)
        (fun x => γ * c x) (fun x => δ * d x) =
      wordSwapFour w a b c d * (α * β * star (γ * δ)) := by
  simp only [wordSwapFour_eq_swapJointMean]
  rw [← swapJointMean_mul_right_phase]
  congr 1
  funext p q
  simp only [star_mul']
  ring

 
theorem wordSwapEnergy_phaseMix_coeff_lt {I S ι : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype ι] [LinearOrder ι] (w : I → S → ℝ) (h : ι → (I → S) → ℂ) (u : ι → ℂ) :
    fourthPhaseExpect (fun ω => (wordSwapEnergy w
      (phaseMix (fun i x => u i * h i x) ω) (phaseMix (fun i x => u i * h i x) ω) : ℂ)) =
      (∑ i, wordSwapFour w (h i) (h i) (h i) (h i) * (u i * u i * star (u i * u i))) +
      4 * (∑ i, ∑ j, if i < j then wordSwapFour w (h i) (h j) (h i) (h j) *
        (u i * u j * star (u i * u j)) else 0) := by
  rw [wordSwapEnergy_phaseMix_lt]
  simp only [wordSwapFour_scale_phase]

end Green17
end

-- Green17/ProductOverlapProbe.lean
section
open scoped BigOperators
namespace Green17

theorem wordProductOverlapSq_probe_freeze {A J S : Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S]
    (u : A → ℝ) (v : J → S → ℝ)
    (F : A → (J → S) → ℂ) (H : (J → S) → ℂ)
    (g : A → ℂ) (c : ℂ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ j a, 0 ≤ v j a) (hv₁ : ∀ j, ∑ a, v j a = 1)
    (hg : (∑ x, u x * ‖g x‖^2) = 1)
    (h : ∀ P : (J → S) → ℂ,
      finiteWeightedInner (fun z : A × (J → S) => u z.1 * ∏ j, v j (z.2 j))
        (fun z => F z.1 z.2) (fun z => g z.1 * P z.2) =
      c * finiteWeightedInner (fun y : J → S => ∏ j, v j (y j)) H P) :
    wordProductOverlapSq v H * ‖c‖^2 ≤ ∑ x, u x * wordProductOverlapSq v (F x) := by
  by_cases hc : c = 0
  · simp only [hc,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hu x) (wordProductOverlapSq_nonneg _ _ hv hv₁)
  · have hc₂ : 0 < ‖c‖^2 := pow_pos (norm_pos_iff.mpr hc) _
    apply (le_div_iff₀ hc₂).mp
    unfold wordProductOverlapSq at ⊢
    apply csSup_le
    · exact ⟨_,fun _ _ => 1,wordProductOverlapSq_factor_one v hv₁,rfl⟩
    · rintro _ ⟨q,hq,rfl⟩
      apply (le_div_iff₀ hc₂).mpr
      let w (y : J → S) := ∏ j, v j (y j)
      let G (x : A) := finiteWeightedInner w (F x) (wordProductTest q)
      have hG : finiteWeightedInner u G g =
          c * finiteWeightedInner w H (wordProductTest q) := by
        rw [← finiteWeightedInner_rect_right u w F g (wordProductTest q)]
        exact h _
      have hb := finiteWeightedInner_norm_sq_le_weightedSq u G g hu
      rw [hG, hg, mul_one, norm_mul, mul_pow, mul_comm] at hb
      refine hb.trans ?_
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (wordProductOverlapSq_test_le v (F x) hv q hq) (hu x)

end Green17
end

-- Green17/LowResidualPhaseGain.lean
section
open scoped BigOperators
namespace Green17

theorem wordSwapFour_scaled_pair_real {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    (w : I → S → ℝ) (f g : (I → S) → ℂ) (c d : ℝ) :
    wordSwapFour w (fun x => (c:ℂ)*f x) (fun x => (d:ℂ)*g x)
      (fun x => (c:ℂ)*f x) (fun x => (d:ℂ)*g x) =
        ((c^2*d^2*wordSwapEnergy w f g : ℝ):ℂ) := by
  rw [wordSwapFour_scale_phase, wordSwapFour_repeated]
  have hc : star (c:ℂ) = (c:ℂ) := Complex.conj_ofReal _
  have hd : star (d:ℂ) = (d:ℂ) := Complex.conj_ofReal _
  simp only [star_mul,hc,hd,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem phase_mix_mean_real {I S K : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype K] [DecidableEq K] (w : I → S → ℝ) (b : K → (I → S) → ℂ) (c : K → ℝ) :
    let h (i : K) (x : I → S) := (c i:ℂ)*b i x
    let p (i : K) := c i^2
    let A (i j : K) := wordSwapEnergy w (b i) (b j)
    (∑ ω : K → Fin 4, wordSwapEnergy w (phaseMix h ω) (phaseMix h ω)) /
      (4:ℝ)^Fintype.card K = spectralDiagonal p A+2*spectralOffDiagonal p A := by
  dsimp only
  let h (i : K) (x : I → S) := (c i:ℂ)*b i x
  let p (i : K) := c i^2
  let A (i j : K) := wordSwapEnergy w (b i) (b j)
  have H := wordSwapEnergy_phaseMix_ordered w h
  have hscale (i j : K) : wordSwapFour w (h i) (h j) (h i) (h j) =
      ((p i*p j*A i j : ℝ):ℂ) := wordSwapFour_scaled_pair_real w _ _ _ _
  have hdiag (i : K) : wordSwapFour w (h i) (h i) (h i) (h i) =
      ((p i^2*A i i : ℝ):ℂ) := by
    rw [hscale, pow_two]
  have hoff (i j : K) :
      (if i = j then (0:ℂ) else wordSwapFour w (h i) (h j) (h i) (h j)) =
      ((if i = j then 0 else p i*p j*A i j : ℝ):ℂ) := by
    by_cases h' : i = j <;> simp [h',hscale]
  apply Complex.ofReal_injective
  unfold fourthPhaseExpect at H
  simp_rw [hdiag,hoff] at H
  simpa only [h,p,A,spectralDiagonal,spectralOffDiagonal,Complex.ofReal_div,
    Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_add,Complex.ofReal_mul] using H

 
theorem phase_mix_exists_of_score {I S K : Type*} [Fintype I] [DecidableEq I] [Fintype S]
    [Fintype K] [DecidableEq K] (w : I → S → ℝ) (b : K → (I → S) → ℂ) (c : K → ℝ)
    (M : ℝ) (hM : M ≤ spectralDiagonal (fun i => c i^2) (fun i j => wordSwapEnergy w (b i) (b j)) +
      2*spectralOffDiagonal (fun i => c i^2) (fun i j => wordSwapEnergy w (b i) (b j))) :
    ∃ ω : K → Fin 4, M ≤ wordSwapEnergy w
      (phaseMix (fun i x => (c i:ℂ)*b i x) ω) (phaseMix (fun i x => (c i:ℂ)*b i x) ω) := by
  let D (ω : K → Fin 4) := wordSwapEnergy w
    (phaseMix (fun i x => (c i:ℂ)*b i x) ω) (phaseMix (fun i x => (c i:ℂ)*b i x) ω)
  obtain ⟨ω,_,hω⟩ := Finset.exists_max_image (Finset.univ : Finset (K → Fin 4)) D Finset.univ_nonempty
  refine ⟨ω,?_⟩
  have H := phase_mix_mean_real w b c
  change (∑ ω, D ω)/(4:ℝ)^Fintype.card K = _ at H
  rw [← H] at hM
  refine hM.trans ?_
  apply (div_le_iff₀ (by positivity : 0 < (4:ℝ)^Fintype.card K)).2
  calc
    _ ≤ ∑ _ : K → Fin 4, D ω := Finset.sum_le_sum fun a _ => hω a (Finset.mem_univ a)
    _ = _ := by
      change (∑ _ : K → Fin 4,D ω) = D ω*(4:ℝ)^Fintype.card K
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
        Nat.cast_pow,Nat.cast_ofNat]
      ring

end Green17
end

-- Green17/PhaseSchmidtTransport.lean
section
open scoped BigOperators
namespace Green17

theorem phaseSchmidt_column {A B K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (F : A → B → ℂ) (a : K → A → ℂ) (b : K → B → ℂ)
    (c : K → ℝ) (T : Finset K) (β : ↥T → ℂ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (z : B) :
    finiteWeightedInner u (fun x => F x z)
      (fun x => ∑ i : ↥T, (((√(Fintype.card (↥T) : ℝ))⁻¹ : ℝ):ℂ) * star (β i) * a i.val x) =
    (((√(Fintype.card (↥T) : ℝ))⁻¹ : ℝ):ℂ) *
      (∑ i : ↥T, ((c i.val : ℂ)*β i)*b i.val z) := by
  rw [finiteWeightedInner_sum_right]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [schmidt_exact_column_component u F a b c ha hF i.val z]
  have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [star_mul,star_star,hstar]
  ring

theorem normalize_phaseSchmidt_column {A J S K : Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S]
    [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : J → S → ℝ) (F : A → (J → S) → ℂ)
    (a : K → A → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (T : Finset K) [Nonempty (↥T)] (β : ↥T → ℂ) (ρ M Q : ℝ)
    (hv : ∀ i x, 0 ≤ v i x) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun x : J → S => ∏ k, v k (x k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hc : ∀ i, 0 < c i) (hβ : ∀ i, ‖β i‖ = 1)
    (hc₁ : ∑ i : ↥T, c i.val^2 ≤ 1)
    (hBound : ∀ (i : ↥T) x, ‖b i.val x‖ ≤ M/c i.val)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y))
    (hQ : ρ^4 ≤ Q)
    (hgain : let H (x : J → S) := ∑ i : ↥T, ((c i.val:ℂ)*β i)*b i.val x
      Q ≤ wordSwapEnergy v H H) :
    ∃ (G : A → ℂ) (H : (J → S) → ℂ) (d : ℝ),
      (∑ x, u x * ‖G x‖^2) = 1 ∧ wordL2Energy v H = 1 ∧
      Q ≤ wordSwapEnergy v H H ∧
      (∀ x, ‖H x‖ ≤ (Fintype.card (↥T) : ℝ)*M/ρ) ∧
      ρ/√(Fintype.card (↥T) : ℝ) ≤ d ∧
      ∀ y, finiteWeightedInner u (fun x => F x y) G = (d : ℂ)*H y := by
  classical
  let n : ℝ := Fintype.card (↥T)
  let G (x : A) := ∑ i : ↥T, (((√n)⁻¹ : ℝ):ℂ)*star (β i)*a i.val x
  let H (x : J → S) := ∑ i : ↥T, ((c i.val:ℂ)*β i)*b i.val x
  have ha' (i j : ↥T) : finiteWeightedInner u (a i.val) (a j.val) = if i=j then 1 else 0 := by
    by_cases he : i.val = j.val
    · have h : i = j := Subtype.ext he
      simpa [he,h] using ha i.val j.val
    · have h : i ≠ j := fun h => he (congrArg Subtype.val h)
      simpa [he,h] using ha i.val j.val
  have hb' (i j : ↥T) : finiteWeightedInner (fun x : J → S => ∏ k, v k (x k)) (b i.val) (b j.val) =
      if i=j then 1 else 0 := by
    by_cases he : i.val = j.val
    · have h : i = j := Subtype.ext he
      simpa [he,h] using hb i.val j.val
    · have h : i ≠ j := fun h => he (congrArg Subtype.val h)
      simpa [he,h] using hb i.val j.val
  let E : ℝ := wordL2Energy v H
  let s := √E
  have hh := retained_phase_right_bounds (fun x : J → S => ∏ k, v k (x k))
    (fun i : ↥T => b i.val) (fun i => c i.val) β M hb' (fun i => hc i.val) hβ hc₁ hBound
  have hE₁ : E ≤ 1 := hh.1
  have hn : 0 < n := by
    dsimp only [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (↥T))
  have hE₀ : 0 ≤ E := wordL2Energy_nonneg v H hv
  have hs₂ : s^2 = E := Real.sq_sqrt hE₀
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hES : wordSwapEnergy v H H ≤ E^2 := by
    simpa only [E,wordL2Energy,pow_two] using wordSwapEnergy_le_norm_products v H H hv
  have hsρ : ρ ≤ s := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hs₀
    calc
      ρ^4 ≤ wordSwapEnergy v H H := hQ.trans hgain
      _ ≤ E^2 := hES
      _ = s^4 := by rw [← hs₂]; ring
  have hs : 0 < s := hρ.trans_le hsρ
  have hs₁ : s ≤ 1 := by nlinarith
  let H' (x : J → S) := ((s⁻¹ : ℝ):ℂ)*H x
  have hG : (∑ x, u x * ‖G x‖^2) = 1 := by
    let Amax := ∑ x : A, ∑ i : ↥T, ‖a i.val x‖
    have hmax : ∀ i : ↥T, ∀ x, ‖a i.val x‖ ≤ Amax := by
      intro i x
      exact (Finset.single_le_sum (fun j _ => norm_nonneg (a j.val x)) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun j _ => norm_nonneg (a j.val y))
          (Finset.mem_univ x))
    exact (retained_phase_left_bounds u (fun i : ↥T => a i.val) β Amax ha' hβ
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hmax).1
  refine ⟨G,H',s/√n,hG,?_,?_,?_,?_,?_⟩
  · change wordL2Energy v (fun x => ((s⁻¹ : ℝ):ℂ)*H x) = 1
    rw [wordL2Energy_scale]
    change s⁻¹ ^ 2 * E = 1
    rw [← hs₂, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hs.ne')]
  · change Q ≤ wordSwapEnergy v (fun x => ((s⁻¹ : ℝ):ℂ)*H x) (fun x => ((s⁻¹ : ℝ):ℂ)*H x)
    rw [wordSwapEnergy_scale]
    have hInv : 1 ≤ s⁻¹ ^ 4 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (one_le_inv₀ hs |>.2 hs₁) 4
    exact hgain.trans (le_mul_of_one_le_left (wordSwapEnergy_nonneg v _ _ hv) hInv)
  · intro x
    change ‖((s⁻¹ : ℝ):ℂ)*H x‖ ≤ n*M/ρ
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hs.le)]
    calc
      _ ≤ s⁻¹*(n*M) := mul_le_mul_of_nonneg_left (hh.2 x) (inv_nonneg.mpr hs.le)
      _ = (n*M)/s := by ring
      _ ≤ (n*M)/ρ := div_le_div_of_nonneg_left (mul_nonneg hn.le hM) hρ hsρ
  · exact div_le_div_of_nonneg_right hsρ (Real.sqrt_nonneg _)
  · intro y
    rw [phaseSchmidt_column u F a b c T β ha hF y]
    change (((√n)⁻¹ : ℝ):ℂ) * H y = _
    unfold H'
    push_cast
    field_simp [hs.ne',ne_of_gt (Real.sqrt_pos.mpr hn)]

end Green17
end

-- Green17/SchmidtProbeSelection.lean
section
open scoped BigOperators
namespace Green17

theorem norm_fourthPhase (a : Fin 4) : ‖fourthPhase a‖ = 1 := by
  fin_cases a <;> simp [fourthPhase]

theorem normalized_schmidt_diagonal_probe {A J S K : Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S] [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : J → S → ℝ) (F : A → (J → S) → ℂ)
    (a : K → A → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i=j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun x : J → S => ∏ k, v k (x k)) (b i) (b j) =
      if i=j then 1 else 0)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y)) (i : K) :
    (∑ x, u x * ‖a i x‖^2) = 1 ∧ wordL2Energy v (b i) = 1 ∧
      ∀ y, finiteWeightedInner u (fun x => F x y) (a i) = (c i : ℂ)* b i y := by
  have hA := ha i i
  have hB := hb i i
  simp only [ite_true,finiteWeightedInner_self] at hA hB
  refine ⟨?_,?_,schmidt_exact_column_component u F a b c ha hF i⟩
  · exact_mod_cast hA
  · unfold wordL2Energy
    exact_mod_cast hB

theorem normalized_schmidt_spectral_mix_probe {A J S K : Type*}
    [Fintype A] [Fintype J] [DecidableEq J] [Fintype S]
    [Fintype K] [DecidableEq K]
    (u : A → ℝ) (v : J → S → ℝ) (F : A → (J → S) → ℂ)
    (a : K → A → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (T : Finset K) (ρ M Q : ℝ)
    (hv : ∀ i x, 0 ≤ v i x) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (ha : ∀ i j, finiteWeightedInner u (a i) (a j) = if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun x : J → S => ∏ k, v k (x k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hc : ∀ i, 0 < c i) (hc₁ : ∑ i : ↥T, c i.val^2 ≤ 1)
    (hBound : ∀ (i : ↥T) x, ‖b i.val x‖ ≤ M/c i.val)
    (hF : ∀ x y, F x y = ∑ i, (c i : ℂ) * (a i x * b i y))
    (hQ : ρ^4 ≤ Q)
    (hmix : let p (i : ↥T) := c i.val^2
      let E (i j : ↥T) := wordSwapEnergy v (b i.val) (b j.val)
      Q ≤ spectralDiagonal p E+2*spectralOffDiagonal p E) :
    ∃ (G : A → ℂ) (H : (J → S) → ℂ) (d : ℝ),
      (∑ x, u x * ‖G x‖^2) = 1 ∧ wordL2Energy v H = 1 ∧
      Q ≤ wordSwapEnergy v H H ∧
      (∀ x, ‖H x‖ ≤ (Fintype.card (↥T) : ℝ)*M/ρ) ∧
      ρ/√(Fintype.card (↥T) : ℝ) ≤ d ∧
      ∀ y, finiteWeightedInner u (fun x => F x y) G = (d : ℂ)*H y := by
  classical
  have hQpos : 0 < Q := (pow_pos hρ 4).trans_le hQ
  let : Nonempty (↥T) := by
    by_contra! h
    let : IsEmpty (↥T) := h
    unfold spectralDiagonal spectralOffDiagonal at hmix
    simp at hmix
    exact (not_le_of_gt hQpos) hmix
  obtain ⟨ω,hω⟩ := phase_mix_exists_of_score v (fun i : ↥T => b i.val)
    (fun i => c i.val) Q hmix
  apply normalize_phaseSchmidt_column u v F a b c T (fourthPhase ∘ ω) ρ M Q
    hv hρ hM ha hb hc (fun i => norm_fourthPhase (ω i)) hc₁ hBound hF hQ
  have he : phaseMix (fun (i : ↥T) x => (c i.val : ℂ)*b i.val x) ω =
      fun x => ∑ i : ↥T, ((c i.val:ℂ)*fourthPhase (ω i))*b i.val x := by
    funext x
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he] at hω
  exact hω

end Green17
end

-- Green17/LowResidualRightProbe.lean
section
open scoped BigOperators
namespace Green17

theorem low_residual_right_probe {I J S K : Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : I ⊕ J → S → ℝ) (f F : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (T : Finset K) (δ ρ M : ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hρ : 0 < ρ)
    (hM : 0 ≤ M)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun y : J → S => ∏ k, w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hfull : ∀ x y, f (Sum.elim x y) = ∑ i, (c i : ℂ) * (a i x*b i y))
    (hF : ∀ x, F x = ∑ i : ↥T, (c i.val : ℂ) *
      a i.val (fun j => x (Sum.inl j))*b i.val (fun j => x (Sum.inr j)))
    (hc : ∀ i, 0 < c i) (hcs : ∀ i : ↥T, c i.val^2 ≤ 1-δ)
    (hct : ∑ i : ↥T, c i.val^2 ≤ 1)
    (hBound : ∀ (i : ↥T) x, ‖b i.val x‖ ≤ M/c i.val)
    (hQ : ρ^4 ≤ wordSwapEnergy w f f)
    (hsmall : wordSwapFourthNorm w (f-F) ≤ (δ/48)*wordSwapFourthNorm w f) :
    let v (j : J) := w (Sum.inr j)
    let u (x : I → S) := ∏ i, w (Sum.inl i) (x i)
    let l := √(δ*ρ^4/10)
    let n := (Fintype.card (↥T) : ℝ)
    ∃ (G : (I → S) → ℂ) (H : (J → S) → ℂ) (d : ℝ),
      (∑ x, u x*‖G x‖^2) = 1 ∧ wordL2Energy v H = 1 ∧
      (1+δ/6)*wordSwapEnergy w f f ≤ wordSwapEnergy v H H ∧
      (∀ x, ‖H x‖ ≤ M/l + n*M/ρ) ∧
      min l (ρ/√n) ≤ d ∧ 0 < d ∧
      ∀ y, finiteWeightedInner u (fun x => f (Sum.elim x y)) G = (d : ℂ)*H y := by
  classical
  let v (j : J) := w (Sum.inr j)
  let u (x : I → S) := ∏ i, w (Sum.inl i) (x i)
  let Z (x : I → S) (y : J → S) := f (Sum.elim x y)
  let l := √(δ*ρ^4/10)
  let n := (Fintype.card (↥T) : ℝ)
  let Q := wordSwapEnergy w f f
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hl : 0 < l := Real.sqrt_pos.mpr (by positivity)
  have hv (j x) : 0 ≤ v j x := hw (Sum.inr j) x
  have hq : 0 < Q := (pow_pos hρ _).trans_le hQ
  have haT (i j : ↥T) : finiteWeightedInner u (a i.val) (a j.val) =
      if i = j then 1 else 0 := by
    by_cases he : i = j
    · subst j; simpa using ha i.val i.val
    · have hv : i.val ≠ j.val := fun h => he (Subtype.ext h)
      simpa [he,hv] using ha i.val j.val
  have hbT (i : ↥T) : wordL2Energy v (b i.val) = 1 :=
    (normalized_schmidt_diagonal_probe u v Z a b c ha hb hfull i.val).2.1
  have H := low_residual_word_spectrum w f F (fun i : ↥T => a i.val) (fun i => b i.val)
    (fun i => c i.val) δ hw haT hbT hF hδ hδ₁ hq hcs hct hsmall
  have hInc : ρ^4 ≤ (1+δ/6)*Q :=
    hQ.trans (le_mul_of_one_le_left hq.le (by linarith))
  rcases H with ⟨i,hi,hgain⟩ | hm
  · obtain ⟨hunitA,hunitB,hcol⟩ := normalized_schmidt_diagonal_probe u v Z a b c ha hb hfull i.val
    have hd : l ≤ c i.val := by
      rw [Real.sqrt_le_iff]
      refine ⟨(hc i.val).le,?_⟩
      exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hδ.le) (by norm_num)).trans hi.le)
    refine ⟨a i.val,b i.val,c i.val,hunitA,hunitB,?_,?_,(min_le_left _ _).trans hd,hc _,hcol⟩
    · exact (mul_le_mul_of_nonneg_right (by linarith : 1+δ/6 ≤ 1+δ/2) hq.le).trans hgain
    · intro x
      exact (hBound i x).trans ((div_le_div_of_nonneg_left hM hl hd).trans
        (le_add_of_nonneg_right (div_nonneg (mul_nonneg hn hM) hρ.le)))
  · obtain ⟨g,h,d,hunitG,hunitH,hgain,hBound',hd,hcol⟩ :=
      normalized_schmidt_spectral_mix_probe u v Z a b c T ρ M ((1+δ/6)*Q)
        hv hρ hM ha hb hc hct hBound hfull hInc hm
    have hT : 0 < n := by
      by_contra! h
      have h0 : n = 0 := le_antisymm h hn
      change (Fintype.card (↥T) : ℝ) = 0 at h0
      have he : Fintype.card (↥T) = 0 := by exact_mod_cast h0
      let : IsEmpty (↥T) := Fintype.card_eq_zero_iff.mp he
      unfold spectralDiagonal spectralOffDiagonal at hm
      simp at hm
      exact (not_le_of_gt (hInc.trans_lt' (pow_pos hρ 4))) hm
    exact ⟨g,h,d,hunitG,hunitH,hgain,fun x => (hBound' x).trans
      (le_add_of_nonneg_left (div_nonneg hM hl.le)),(min_le_right _ _).trans hd,
      (div_pos hρ (Real.sqrt_pos.mpr hT)).trans_le hd,hcol⟩

end Green17
end

-- Green17/DominantSchmidtProbe.lean
section
open scoped BigOperators
namespace Green17

theorem dominant_schmidt_probe {I J S K : Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : I ⊕ J → S → ℝ) (f : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (hw : ∀ i x, 0 ≤ w i x)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun y : J → S => ∏ k, w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hf : ∀ x y, f (Sum.elim x y) = ∑ i, (c i : ℂ) * (a i x*b i y))
    (hcs : ∑ i, c i^2 ≤ 1) (j : K) (hc : 0 < c j)
    (ρ : ℝ) (hρ : 0 < ρ) (hq : ρ^4 ≤ wordSwapEnergy w f f)
    (hq₁ : wordSwapEnergy w f f ≤ 981/1000) (hdom : 1-(ρ/1000)^2 ≤ c j^2) :
    let u (i : I) := w (Sum.inl i)
    let v (i : J) := w (Sum.inr i)
    wordL2Energy u (a j) = 1 ∧ wordL2Energy v (b j) = 1 ∧
    (((1001:ℝ)/1000*wordSwapEnergy w f f ≤ wordSwapEnergy u (a j) (a j) ∧
        ∀ x, finiteWeightedInner (fun y : J → S => ∏ i, v i (y i))
           (fun y => f (Sum.elim x y)) (b j) = (c j : ℂ)*a j x) ∨
      ((1001:ℝ)/1000*wordSwapEnergy w f f ≤ wordSwapEnergy v (b j) (b j) ∧
        ∀ y, finiteWeightedInner (fun x : I → S => ∏ i, u i (x i))
           (fun x => f (Sum.elim x y)) (a j) = (c j : ℂ)*b j y)) := by
  dsimp only
  let u (x : I → S) := ∏ i, w (Sum.inl i) (x i)
  let v (y : J → S) := ∏ i, w (Sum.inr i) (y i)
  let F (x : I → S) (y : J → S) := f (Sum.elim x y)
  have herr := rect_schmidt_peel_energy u v F a b c ha hb hf j
  have hL : wordL2Energy w (f-(c j:ℂ) • splitProductTest (a j) (b j)) =
      (∑ i, c i^2)-c j^2 := by
    rw [wordL2Energy_split]
    simpa only [u,v,F,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,splitProductTest,
      Sum.elim_inl,Sum.elim_inr] using herr
  have hρ' : ρ ≤ wordSwapFourthNorm w f := by
    apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (wordSwapFourthNorm_nonneg w f)
    rwa [wordSwapFourthNorm_pow_four _ _ hw]
  have hD : wordL2Energy w (f-(c j:ℂ) • splitProductTest (a j) (b j)) ≤
      (wordSwapFourthNorm w f/1000)^2 := by
    rw [hL]
    refine (show (∑ i, c i^2)-c j^2 ≤ (ρ/1000)^2 by linarith).trans ?_
    exact pow_le_pow_left₀ (div_nonneg hρ.le (by norm_num))
      (div_le_div_of_nonneg_right hρ' (by norm_num)) 2
  have hcs' : c j^2 ≤ 1 :=
    (Finset.single_le_sum (fun i _ => sq_nonneg (c i)) (Finset.mem_univ j)).trans hcs
  have hq' : 0 < wordSwapEnergy w f f := (pow_pos hρ 4).trans_le hq
  have ⟨hA,hB,hcol⟩ := normalized_schmidt_diagonal_probe u (fun i => w (Sum.inr i)) F
    a b c ha hb hf j
  refine ⟨hA,hB,?_⟩
  rcases dominant_rank_component_swap_gain w f (a j) (b j) (c j) hw hcs' hq' hq₁ hD with h | h
  · exact Or.inl ⟨h,schmidt_exact_row_component v F a b c hb hf j⟩
  · exact Or.inr ⟨h,hcol⟩

end Green17
end

-- Green17/SchmidtSwapBoost.lean
section
open scoped BigOperators
namespace Green17

def HasBoostedFactor {A J S : Type*} [Fintype A] [Fintype J]
    [DecidableEq J] [Fintype S] (u : A → ℝ) (v : J → S → ℝ)
    (F : A → (J → S) → ℂ) (Q M d₀ : ℝ) : Prop :=
  ∃ (G : A → ℂ) (H : (J → S) → ℂ) (d : ℝ),
    (∑ x, u x*‖G x‖^2) = 1 ∧ wordL2Energy v H = 1 ∧
    Q ≤ wordSwapEnergy v H H ∧ (∀ x, ‖H x‖ ≤ M) ∧
    d₀ ≤ d ∧ 0 < d ∧
    ∀ y, finiteWeightedInner u (fun x => F x y) G = (d : ℂ)*H y

theorem low_residual_schmidt_boost {I J S K : Type*}
    [Fintype I] [Fintype J] [Fintype S] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (w : I ⊕ J → S → ℝ) (f F : (I ⊕ J → S) → ℂ)
    (a : K → (I → S) → ℂ) (b : K → (J → S) → ℂ) (c : K → ℝ)
    (T : Finset K) (ρ M : ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hw₁ : ∀ i, ∑ x, w i x = 1)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hM : 0 ≤ M) (hMf : ∀ x, ‖f x‖ ≤ M)
    (ha : ∀ i j, finiteWeightedInner (fun x : I → S => ∏ k, w (Sum.inl k) (x k)) (a i) (a j) =
      if i = j then 1 else 0)
    (hb : ∀ i j, finiteWeightedInner (fun y : J → S => ∏ k, w (Sum.inr k) (y k)) (b i) (b j) =
      if i = j then 1 else 0)
    (hfull : ∀ x y, f (Sum.elim x y) = ∑ i, (c i : ℂ) * (a i x*b i y))
    (hF : ∀ x, F x = ∑ i : ↥T, (c i.val : ℂ) *
      a i.val (fun j => x (Sum.inl j))*b i.val (fun j => x (Sum.inr j)))
    (hc : ∀ i, 0 < c i) (hct : ∑ i, c i^2 ≤ 1)
    (hQ : ρ^4 ≤ wordSwapEnergy w f f) (hQ₁ : wordSwapEnergy w f f ≤ 981/1000)
    (hsmall : wordSwapFourthNorm w (f-F) ≤ ((ρ/1000)^2/48)*wordSwapFourthNorm w f) :
    let u (i : I) := w (Sum.inl i)
    let v (i : J) := w (Sum.inr i)
    let δ := (ρ/1000)^2
    let l := √(δ*ρ^4/10)
    let n := (Fintype.card (↥T) : ℝ)
    let m := 2*M + (M/l + n*M/ρ)
    let d₀ := min (1/2) (min l (ρ/√n))
    let Q := (1+δ/6)*wordSwapEnergy w f f
    HasBoostedFactor (fun y : J → S => ∏ j, v j (y j)) u
      (fun y x => f (Sum.elim x y)) Q m d₀ ∨
    HasBoostedFactor (fun x : I → S => ∏ i, u i (x i)) v
      (fun x y => f (Sum.elim x y)) Q m d₀ := by
  classical
  let u (i : I) := w (Sum.inl i)
  let v (i : J) := w (Sum.inr i)
  let δ := (ρ/1000)^2
  let l := √(δ*ρ^4/10)
  let n := (Fintype.card (↥T) : ℝ)
  let m := 2*M+(M/l+n*M/ρ)
  let Q := wordSwapEnergy w f f
  let aW (x : I → S) := ∏ i, u i (x i)
  let bW (y : J → S) := ∏ j, v j (y j)
  let G (x : I → S) (y : J → S) := f (Sum.elim x y)
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ (1:ℝ)/1000000 := by
    dsimp [δ]
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ ρ/1000)
      (div_le_div_of_nonneg_right hρ₁ (by norm_num : (0:ℝ) ≤ 1000)) 2).trans (by norm_num)
  have hfacts (i : K) : (∀ x, ‖a i x‖ ≤ M/c i) ∧ ∀ y, ‖b i y‖ ≤ M/c i :=
    schmidt_factor_sup_bound aW bW G a b c
      (fun x => Finset.prod_nonneg fun j _ => hw _ _)
      (fun x => Finset.prod_nonneg fun j _ => hw _ _)
      (wordProductMass_total u (fun i => hw₁ (Sum.inl i)))
      (wordProductMass_total v (fun i => hw₁ (Sum.inr i)))
      ha hb hfull i (hc i) M hM (fun _ _ => hMf _)
  by_cases hdom : ∃ j, 1-δ ≤ c j^2
  · obtain ⟨j,hj⟩ := hdom
    have hD : (1:ℝ)/2 ≤ c j := by
      nlinarith [show 0 ≤ c j from (hc j).le]
    have hM' : M/c j ≤ m := by
      have H := div_le_div_of_nonneg_left hM (show 0 < (1:ℝ)/2 by norm_num) hD
      calc
        _ ≤ M/(1/2) := H
        _ = 2*M := by ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    obtain ⟨hA,hB,hGain⟩ := dominant_schmidt_probe w f a b c hw ha hb hfull hct j
      (hc j) ρ hρ hQ hQ₁ hj
    have hgain : (1+δ/6)*Q ≤ ((1001:ℝ)/1000)*Q :=
      mul_le_mul_of_nonneg_right (by linarith) ((pow_nonneg hρ.le 4).trans hQ)
    rcases hGain with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨b j,a j,c j,hB,hA,hgain.trans h1,fun x => (hfacts j).1 x |>.trans hM',
        (min_le_left _ _).trans hD,hc j,h2⟩
    · exact Or.inr ⟨a j,b j,c j,hA,hB,hgain.trans h1,fun x => (hfacts j).2 x |>.trans hM',
        (min_le_left _ _).trans hD,hc j,h2⟩
  · have ht : ∑ i : ↥T, c i.val^2 ≤ 1 := by
      rw [Finset.sum_coe_sort T (fun i => c i^2)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _ => sq_nonneg _)).trans hct
    obtain ⟨g,h,d,hG,hH,hgain,hBound,hd,hpos,hcol⟩ :=
      low_residual_right_probe w f F a b c T δ ρ M hw hδ (by linarith) hρ hM ha hb hfull hF hc
        (fun i => (lt_of_not_ge (fun hi => hdom ⟨i.val,hi⟩)).le) ht
        (fun i => (hfacts i.val).2) hQ hsmall
    exact Or.inr ⟨g,h,d,hG,hH,hgain,fun x => (hBound x).trans
      (le_add_of_nonneg_left (by positivity)),(min_le_right _ _).trans hd,hpos,hcol⟩

end Green17
end

-- Green17/SchmidtProbeFreezeBridge.lean
section
open scoped BigOperators
namespace Green17

theorem columnProbe_rect_inner {A D : Type*} [Fintype A] [Fintype D]
    (u : A → ℝ) (v : D → ℝ) (F : A → D → ℂ) (G : A → ℂ) (P : D → ℂ) :
    finiteWeightedInner (fun z : A × D => u z.1 * v z.2)
      (fun z => F z.1 z.2) (fun z => G z.1 * P z.2) =
      finiteWeightedInner v (fun y => finiteWeightedInner u (fun x => F x y) G) P := by
  rw [finiteWeightedInner_rect_right]
  unfold finiteWeightedInner
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem boostedFactor_freeze_slice {A J S : Type*} [Fintype A] [Fintype J]
    [DecidableEq J] [Fintype S] (u : A → ℝ) (v : J → S → ℝ)
    (F : A → (J → S) → ℂ) (H : (J → S) → ℂ) (G : A → ℂ) (d : ℂ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ i a, 0 ≤ v i a) (h1 : ∀ i, ∑ a, v i a = 1)
    (hG : ∑ x, u x*‖G x‖^2 = 1)
    (hcol : ∀ y, finiteWeightedInner u (fun x => F x y) G = d*H y)
    (p : J → Prop) [DecidablePred p] (z : {i : J // ¬p i} → S) :
    wordProductOverlapSq (fun i : {i : J // p i} => v i.val) (maskSlice p H z) * ‖d‖^2 ≤
      ∑ x, u x * wordProductOverlapSq (fun i : {i : J // p i} => v i.val) (maskSlice p (F x) z) := by
  apply wordProductOverlapSq_probe_freeze u (fun i : {i : J // p i} => v i.val)
    (fun x => maskSlice p (F x) z) (maskSlice p H z) G d hu (fun i => hv i.val)
    (fun i => h1 i.val) hG
  intro P
  rw [columnProbe_rect_inner u (fun y : {i : J // p i} → S => ∏ j, v j.val (y j))
    (fun x => maskSlice p (F x) z) G P]
  have h (y : {i : J // p i} → S) :
      finiteWeightedInner u (fun x => maskSlice p (F x) z y) G = d*maskSlice p H z y :=
    hcol (fun i => if hp : p i then y ⟨i,hp⟩ else z ⟨i,hp⟩)
  simp_rw [h]
  exact finiteWeightedInner_scale_left _ _ _ _

end Green17
end
