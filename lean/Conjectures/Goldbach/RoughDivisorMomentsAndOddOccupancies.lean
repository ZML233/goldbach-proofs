import Mathlib

noncomputable section
open Finset ArithmeticFunction
namespace OddWords
variable {P : Finset ℕ} {j : ℕ}

/- Expand the j-th moment over words. For each fixed word the Euler
product for the Möbius sum projects onto odd multiplicities. Then union
bound over injections assigning one distinct position to every prime. -/

abbrev Letter (P : Finset ℕ) := Option ↥P
abbrev Word (P : Finset ℕ) (j : ℕ) := Fin j → Letter P
def freq (f : Word P j) (p : ↥P) := (univ.filter fun i => f i = some p).card
def selected (f : Word P j) := ∀ p, Odd (freq f p)
def sgn (a : Letter P) (p : ℕ) : ℝ := if a.map Subtype.val = some p then -1 else 1
def chi (d : ℕ) (a : Letter P) := ∏ p ∈ d.primeFactors, sgn a p

lemma norm_sum (w : ℕ → ℝ) (z : ℝ) (hz : z = 1 - ∑ p ∈ P, w p)
    (d : ℕ) (hd : d.primeFactors ⊆ P) :
    (∑ a : Letter P, (a.elim z (fun p => w p.val)) * chi d a) =
      1 - 2 * ∑ p ∈ d.primeFactors, w p := by
  have h (p : P) : w p * chi d (some p) =
      w p - 2 * (if p.val ∈ d.primeFactors then w p else 0) := by
    simp only [chi,sgn,Option.map_some,Option.some.injEq,prod_ite_eq]
    split <;> ring
  rw [Fintype.sum_option]
  have ee : chi d (none : Letter P) = 1 := by simp [chi,sgn]
  rw [ee]
  change z * 1 + (∑ a : P, w a.val * chi d (some a)) = _
  rw [sum_congr rfl (fun i _ => h i),sum_sub_distrib,←mul_sum]
  have hs (f : ℕ → ℝ) : (∑ a : P, f a) = ∑ p ∈ P, f p := P.sum_attach f
  rw [hs w,hs (fun p => if p ∈ d.primeFactors then w p else 0),sum_ite_mem,inter_eq_right.mpr hd,hz]
  ring

lemma sprod (f : Word P j) (p : ↥P) : (∏ i, sgn (f i) p.val) = (-1:ℝ) ^ freq f p := by
  have e (a : Letter P) : sgn a p.val = if a = some p then -1 else 1 := by
    cases a <;> simp only [sgn,Option.map_some,Option.map_none,reduceCtorEq,Option.some.injEq,Subtype.ext_iff,↓reduceIte]
  simp only [e,← prod_filter,prod_const,freq]

open scoped Classical in
lemma projector {n : ℕ} (hn : 0 < n) (f : Word n.primeFactors j) :
    (∑ d ∈ n.divisors, (moebius d : ℝ) * ∏ i, chi d (f i)) =
    if selected f then (2:ℝ)^n.primeFactors.card else 0 := by
  classical
  let g : ℕ → ℝ := fun p => ∏ i, sgn (f i) p
  have h := (IsMultiplicative.prodPrimeFactors g).prodPrimeFactors_one_sub
    (prodPrimeFactors g) hn.ne'
  have hd (d : ℕ) (h : d ∈ n.divisors) : (prodPrimeFactors g) d = ∏ i, chi d (f i) := by
    have hne := (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors h) hn).ne'
    rw [prodPrimeFactors_apply hne]
    exact prod_comm
  rw [sum_congr (s₁:=n.divisors) rfl
    (fun d h => congrArg (fun y : ℝ => (moebius d : ℝ) * y) (hd d h).symm), ←h]
  let P := n.primeFactors
  have e (p : P) : (prodPrimeFactors g) p.val = (-1:ℝ)^freq f p := by
    have hp := Nat.prime_of_mem_primeFactors p.property
    rw [prodPrimeFactors_apply hp.ne_zero,hp.primeFactors,prod_singleton]
    exact sprod f p
  rw [← prod_attach]
  change (∏ p : P, (1 - (prodPrimeFactors g) p.val)) = _
  split
  · rename_i h
    rw [prod_congr rfl (g := fun _ => (2:ℝ)) (by
      intro p _
      rw [e,(h p).neg_one_pow]
      norm_num),prod_const,card_univ,Fintype.card_coe]
  · rename_i h
    unfold selected at h
    push Not at h
    obtain ⟨p,hp⟩ := h
    apply prod_eq_zero (mem_univ p)
    rw [e,hp.neg_one_pow, sub_self]

open scoped Classical

def choices (P : Finset ℕ) (j : ℕ) := (univ : Finset (Word P j)).filter selected

lemma mark (f : Word P j) (h : selected f) :
    ∃ e : P ↪ Fin j, ∀ p, f (e p) = some p := by
  have hit (p : P) : ∃ i, f i = some p := by
    have h' := (h p).pos
    obtain ⟨i,hi⟩ := card_pos.mp h'
    exact ⟨i,(mem_filter.mp hi).2⟩
  choose e he using hit
  have hi : Function.Injective e :=
    fun p q hp => Option.some.inj ((he p).symm.trans ((congrArg f hp).trans (he q)))
  exact ⟨⟨e,hi⟩, he⟩

def marked (W : Letter P → ℝ) (e : P ↪ Fin j) (i : Fin j) (a : Letter P) :=
  if ∀ p, e p = i → a = some p then W a else 0

lemma total (W : Letter P → ℝ) (hs : (∑ a, W a) = 1) (e : P ↪ Fin j) :
    (∑ f : Word P j, ∏ i, marked W e i (f i)) = ∏ p : P, W (some p) := by
  rw [← Fintype.prod_sum (marked W e),← prod_subset (s₁:=univ.image e) (subset_univ _) ?_,
    prod_image e.injective.injOn]
  · refine prod_congr rfl fun p _ => ?_
    have h (a) : marked W e (e p) a = if a = some p then W a else 0 := by
      simp [marked,e.injective.eq_iff]
    simp only [h,sum_ite_eq',mem_univ,↓reduceIte]
  · intro i _ hi
    have hq : ∀ p, e p ≠ i := fun p hp => hi (mem_image.mpr ⟨p,mem_univ _,hp⟩)
    simpa [marked,hq] using hs

lemma upper (j : ℕ) (W : Letter P → ℝ) (hw : ∀ a, 0 ≤ W a) (hs : (∑ a, W a) = 1) :
    (∑ f ∈ choices P j, ∏ i, W (f i)) ≤ (j.descFactorial P.card : ℝ) * ∏ p : P, W (some p) := by
  have hn (e : P ↪ Fin j) (f : Word P j) : 0 ≤ ∏ i, marked W e i (f i) := by
    apply prod_nonneg
    intro i _
    unfold marked
    split <;> simp [hw]
  calc
    _ ≤ ∑ f ∈ choices P j, ∑ e : P ↪ Fin j, ∏ i, marked W e i (f i) := by
      refine sum_le_sum fun f hf => ?_
      obtain ⟨e,he⟩ := mark f (mem_filter.mp hf).2
      refine le_trans (le_of_eq ?_) (single_le_sum (f:=fun e => ∏ i, marked W e i (f i))
        (fun e _ => hn e f) (mem_univ e))
      exact prod_congr rfl fun i _ => (ite_eq_left (fun p hp => hp ▸ he p)).symm
    _ ≤ ∑ f : Word P j, ∑ e : P ↪ Fin j, ∏ i, marked W e i (f i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => sum_nonneg fun e _ => hn e f)
    _ = _ := by
      rw [sum_comm]
      simp only [total W hs,sum_const,card_univ,nsmul_eq_mul,Fintype.card_embedding_eq,
        Fintype.card_fin,Fintype.card_coe]

open scoped Classical

lemma identity {n : ℕ} (hn : 0 < n) (j : ℕ) (w : ℕ → ℝ) (z : ℝ)
    (hz : z = 1 - ∑ p ∈ n.primeFactors, w p)
    (W : Letter n.primeFactors → ℝ) (he : ∀ a, W a = a.elim z (fun p => w p.val)) :
    (∑ d ∈ n.divisors, (moebius d : ℝ) * (1-2*∑ p ∈ d.primeFactors, w p)^j) =
      (2:ℝ)^n.primeFactors.card * ∑ f ∈ choices n.primeFactors j, ∏ i, W (f i) := by
  have hd (d : ℕ) (h : d ∈ n.divisors) :
      (1-2*∑ p ∈ d.primeFactors, w p)^j =
      ∑ f : Word n.primeFactors j, (∏ i, W (f i)) * ∏ i, chi d (f i) := by
    rw [← norm_sum w z hz d (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors h) hn.ne'),
      Fintype.sum_pow]
    simp only [prod_mul_distrib,he]
  rw [sum_congr (s₁:=n.divisors) rfl (fun d h => congrArg
    (fun y : ℝ => (moebius d : ℝ) * y) (hd d h))]
  simp only [mul_sum]
  rw [sum_comm,choices,sum_filter]
  apply sum_congr rfl
  intro f _
  simp only [mul_left_comm (moebius _ : ℝ),← mul_sum,projector hn f]
  split <;> simp [mul_comm]

lemma parityZero {n : ℕ} (W : Letter n.primeFactors → ℝ) (hw : W none = 0)
    (hpar : ¬ Even (j + n.primeFactors.card)) :
    (∑ f ∈ choices n.primeFactors j, ∏ i, W (f i)) = 0 := by
  apply sum_eq_zero
  intro f hf
  have h : selected f := (mem_filter.mp hf).2
  by_cases hn : ∃ i, f i = none
  · obtain ⟨i,hi⟩ := hn
    exact prod_eq_zero (mem_univ i) (by rw [hi,hw])
  have a (i) : chi n (f i) = -1 := by
    cases e : f i with
    | none => exact (hn ⟨i,e⟩).elim
    | some p => simp [chi,sgn,prod_ite_eq,p.property]
  have key : (-1:ℝ)^j = (-1:ℝ)^n.primeFactors.card := by
    calc
      _ = ∏ i, chi n (f i) := by simp [a]
      _ = ∏ p : n.primeFactors, ∏ i, sgn (f i) p.val := by
        unfold chi
        rw [prod_comm,← prod_attach]
        rfl
      _ = _ := by
        rw [prod_congr rfl (g := fun _ => (-1:ℝ)) (fun p _ =>
          (sprod f p).trans (h p).neg_one_pow), prod_const,card_univ,Fintype.card_coe]
  have hneg := (Nat.not_even_iff_odd.mp hpar).neg_one_pow (α := ℝ)
  rw [pow_add,key, ← pow_two, pow_right_comm,neg_one_sq,one_pow] at hneg
  norm_num at hneg

end OddWords
end

open OddWords

theorem Conjectures.Goldbach.RoughDivisorMomentsAndOddOccupancies : (by
  classical
  exact
    ∀ n j : ℕ, 0 < n →
    let P := n.primeFactors
    ∀ w : ℕ → ℝ, (∀ p ∈ P, 0 ≤ w p) → (∑ p ∈ P, w p) ≤ 1 →
    let z := 1 - ∑ p ∈ P, w p
    let W : Option ↥P → ℝ := fun b => b.elim z (fun p => w p.val)
    let M := ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        (1 - 2 * ∑ p ∈ d.primeFactors, w p)^j
    let F := (Finset.univ : Finset (Fin j → Option ↥P)).filter (fun f =>
      ∀ p : ↥P, Odd (Finset.univ.filter (fun i => f i = some p)).card)
    M = (2 : ℝ)^P.card * (∑ f ∈ F, ∏ i, W (f i)) ∧
    0 ≤ M ∧
    M ≤ (2 : ℝ)^P.card * (j.descFactorial P.card : ℝ) * (∏ p ∈ P, w p) ∧
    (P.card > j → M = 0) ∧
    (z = 0 → ¬ Even (j + P.card) → M = 0)) := by
  classical
  intro n j hn P w hw hs z W M F
  have hn' (a : Letter P) : 0 ≤ W a := by
    cases a with
    | none => exact sub_nonneg.mpr hs
    | some p => exact hw _ p.property
  have ht : (∑ a, W a) = 1 := by
    rw [Fintype.sum_option]
    change z + ∑ p : P, w p.val = 1
    rw [show (∑ p : P, w p.val) = ∑ p ∈ P, w p from P.sum_attach w]
    exact sub_add_cancel _ _
  have hF : F = choices P j := by
    ext f
    simp only [F,choices,Finset.mem_filter,selected,freq]
  have key : M = (2:ℝ)^P.card * ∑ f ∈ choices P j, ∏ i, W (f i) :=
    OddWords.identity hn j w z rfl W (fun _ => rfl)
  have nn : 0 ≤ M := by
    rw [key]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hn' _)
  have ub : M ≤ (2:ℝ)^P.card * (j.descFactorial P.card : ℝ) * (∏ p ∈ P, w p) := by
    rw [key, mul_assoc, ←Finset.prod_attach]
    exact mul_le_mul_of_nonneg_left (upper j W hn' ht) (by positivity)
  refine ⟨by rwa [hF],nn,ub,?_,?_⟩
  · intro h
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr h,Nat.cast_zero,mul_zero,zero_mul] at ub
    exact le_antisymm ub nn
  · intro hz hp
    rw [key,parityZero W hz hp,mul_zero]
