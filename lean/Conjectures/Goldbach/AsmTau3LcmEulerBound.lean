import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset ArithmeticFunction
namespace Rank130
noncomputable section

def E (p : ℕ) := 1 + 6 / ((p:ℝ)*(p-1)) + 3 / ((p:ℝ)*(p-1)^2)
def P (K : ℕ) := (Icc 1 K).filter Nat.Prime
def V (A : Finset ℕ) := ∏ p ∈ A, ((p:ℝ)-1)
def W (A B : Finset ℕ) :=
  (3:ℝ)^(A ∪ B).card / ((∏ p ∈ A ∪ B, (p:ℝ)) * V A * V B)

theorem expand (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∑ a ∈ s.powerset, ∑ b ∈ s.powerset, W a b = ∏ p ∈ s, E p := by
  induction s using Finset.induction_on with
  | empty => simp [W,V]
  | @insert p s hp ih =>
    have pp := hs p (mem_insert_self _ _)
    have pos : (1:ℝ) < p := by exact_mod_cast pp.one_lt
    rw [prod_insert hp,← ih (fun q hq => hs q (mem_insert_of_mem hq)),sum_powerset_insert hp,
      ← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_powerset_insert hp,sum_powerset_insert hp,← sum_add_distrib,← sum_add_distrib,
      ← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have na : p ∉ a := fun h => hp (mem_powerset.mp ha h)
    have nb : p ∉ b := fun h => hp (mem_powerset.mp hb h)
    have nab : p ∉ a ∪ b := by simp [na,nb]
    simp only [W, V, insert_union, union_insert,insert_idem,card_insert_of_notMem nab,
      prod_insert na,prod_insert nb,prod_insert nab,pow_succ,E,div_eq_mul_inv,mul_inv_rev]
    ring
def val (a b : ℕ) : ℝ :=
  (moebius a : ℝ)^2 * (moebius b : ℝ)^2 * 3^(Nat.lcm a b).primeFactors.card /
    ((Nat.lcm a b : ℝ) * (Nat.totient a:ℝ) * (Nat.totient b:ℝ))

lemma phi {a : ℕ} (ha : Squarefree a) : (Nat.totient a : ℝ) = V a.primeFactors := by
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree ha,
      Nat.div_self (Nat.pos_of_ne_zero ha.ne_zero),one_mul,Nat.cast_prod]
  apply prod_congr rfl
  intro x hx
  rw [Nat.cast_sub (Nat.mem_primeFactors.mp hx).1.one_lt.le, Nat.cast_one]

lemma factors {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors,mem_union]
  by_cases h : p.Prime
  · simp [h,h.dvd_lcm,ha.ne_zero,hb.ne_zero,Nat.lcm_ne_zero ha.ne_zero hb.ne_zero]
  · simp [h]

lemma term {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    val a b ≤ W a.primeFactors b.primeFactors := by
  have hm {n : ℕ} (h : Squarefree n) : (moebius n:ℝ)^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree h
  unfold val W
  rw [hm ha,hm hb,one_mul,one_mul,← phi ha,← phi hb,← factors ha hb,← Nat.cast_prod]
  have hp := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  have hpos : 0 < ∏ p ∈ (Nat.lcm a b).primeFactors, p :=
    Finset.prod_pos fun p h => (Nat.mem_primeFactors.mp h).1.pos
  have pa := Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha.ne_zero)
  have pb := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hb.ne_zero)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hp) (Nat.prod_primeFactors_dvd _)

def S (K : ℕ) := (Icc 1 K).filter Squarefree

lemma transfer (k : ℕ) (f : Finset ℕ → ℝ)
    (hf : ∀ s ∈ (P k).powerset, 0 ≤ f s) :
    (∑ a ∈ S k, f a.primeFactors) ≤ ∑ s ∈ (P k).powerset, f s := by
  have hi : Set.InjOn Nat.primeFactors (S k : Set ℕ) := by
    intro a ha b hb e
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp ha).2,
        ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hb).2,e]
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨pp,d,hn⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d).trans
      (mem_Icc.mp (mem_filter.mp ha).1).2⟩,pp⟩
  · exact fun i h _ => hf _ h

lemma wpos {k : ℕ} {s t : Finset ℕ} (hs : s ∈ (P k).powerset) (ht : t ∈ (P k).powerset) :
    0 ≤ W s t := by
  have pos {a : Finset ℕ} (h : a ∈ (P k).powerset) : 0 ≤ V a := by
    apply prod_nonneg
    intro p hp
    exact sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp (mem_powerset.mp h hp)).2.one_lt.le)
  unfold W
  have := pos hs
  have := pos ht
  positivity

lemma main (k : ℕ) :
    ∑ a ∈ Icc 1 k, ∑ b ∈ Icc 1 k, val a b ≤ ∑ s ∈ (P k).powerset, ∑ t ∈ (P k).powerset, W s t := by
  have sub : S k ⊆ Icc 1 k := filter_subset _ _
  have sc : ∀ a ∈ S k, a.primeFactors ∈ (P k).powerset := by
    intro a ha
    apply mem_powerset.mpr
    intro p hp
    obtain ⟨pp,d,hn⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.pos,(Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d).trans
      (mem_Icc.mp (mem_filter.mp ha).1).2⟩,pp⟩
  have z (a : ℕ) (h : a ∈ Icc 1 k) (g : a ∉ S k) : moebius a = 0 :=
    moebius_eq_zero_of_not_squarefree (fun e => g (mem_filter.mpr ⟨h,e⟩))
  rw [← sum_subset sub (fun a h g => by simp [val,z a h g])]
  refine le_trans ?_ (transfer k (fun s => ∑ t ∈ (P k).powerset, W s t)
    (fun s hs => sum_nonneg fun t ht => wpos hs ht))
  apply sum_le_sum
  intro a ha
  rw [← sum_subset sub (fun b h g => by simp [val,z b h g])]
  refine le_trans ?_ (transfer k (W a.primeFactors) (fun t ht => wpos (sc a ha) ht))
  exact sum_le_sum fun b hb => term (mem_filter.mp ha).2 (mem_filter.mp hb).2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma init : ∏ p ∈ P 199, E p ≤ 24*(1-6/(199:ℝ)) := by
  have e : P 199 = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199} := by
    unfold P
    decide +kernel
  rw [e]
  norm_num [prod_insert,E]

lemma one {p : ℕ} (h : p.Prime) : 1 ≤ E p := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast h.one_lt
  unfold E
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma step (n : ℕ) (hn : 199 ≤ n) :
    24*(1-6/(n:ℝ))*E (n+1) ≤ 24*(1-6/((n:ℝ)+1)) := by
  have h : (199:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  unfold E
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  field_simp
  nlinarith

lemma upper (k : ℕ) (h : 199 ≤ k) : ∏ p ∈ P k, E p ≤ 24*(1-6/(k:ℝ)) := by
  induction k, h using Nat.le_induction with
  | base => exact init
  | succ n hn ih =>
    have e : P (n+1) = if (n+1).Prime then insert (n+1) (P n) else P n := by
      ext x
      simp only [P,mem_filter,mem_Icc]
      split <;> simp only [mem_insert, mem_filter,mem_Icc] <;>
        by_cases ex : x = n+1 <;> first | subst x; simp_all | grind
    have w := step n hn
    rw [Nat.cast_add,Nat.cast_one,e]
    split
    next ht =>
      rw [prod_insert (by simp [P]),mul_comm]
      exact (mul_le_mul_of_nonneg_right ih (zero_le_one.trans (one ht))).trans w
    next =>
      refine ih.trans ?_
      have h : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      have := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6) h (by linarith : (n:ℝ) ≤ n+1)
      linarith

lemma cap (k : ℕ) : ∏ p ∈ P k, E p ≤ 24 := by
  let t := max k 199
  have sub : P k ⊆ P t := by
    simp only [P]
    exact filter_subset_filter _ (Icc_subset_Icc_right (le_max_left _ _))
  refine (prod_le_prod_of_subset_of_one_le₀ sub ?_ ?_).trans ((upper t (le_max_right _ _)).trans ?_)
  · exact fun p h => zero_le_one.trans (one (mem_filter.mp h).2)
  · exact fun p h _ => one (mem_filter.mp h).2
  · have : 0 ≤ 6/(t:ℝ) := by positivity
    linarith
end
end Rank130

theorem Conjectures.Goldbach.AsmTau3LcmEulerBound : (by
  classical
  exact (
∀ (K : Nat), 1 ≤ K →
  let lhs : Real := Finset.sum (Finset.Icc 1 K) (fun k1 =>
    Finset.sum (Finset.Icc 1 K) (fun k2 =>
      (((ArithmeticFunction.moebius k1 : Real) ^ 2) *
        ((ArithmeticFunction.moebius k2 : Real) ^ 2) *
        ((3 : Real) ^ (Nat.lcm k1 k2).primeFactors.card)) /
      ((Nat.lcm k1 k2 : Real) * (Nat.totient k1 : Real) * (Nat.totient k2 : Real))));
  let ep : Real := Finset.prod ((Finset.Icc 1 K).filter Nat.Prime) (fun p =>
    1 + 6 / ((p : Real) * ((p : Real) - 1)) +
        3 / ((p : Real) * (((p : Real) - 1) ^ 2)));
  lhs ≤ ep ∧ ep ≤ (24 : Real)
)) := by
  classical
  intro k _
  exact ⟨(Rank130.main k).trans (Rank130.expand (Rank130.P k)
    (fun p hp => (Finset.mem_filter.mp hp).2)).le,Rank130.cap k⟩
