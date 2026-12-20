import Conjectures.ArxivProblems.StrongFour.Alternating
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Set.Card

/- Alternating the first copy within each fibre enforces all block constraints.
   The averaging group has order prime to five. -/

namespace FourBlocks
open Finset Function Equiv
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

variable {V : Type}

def stabilizers (p : V → V) : Subgroup (Perm V) where
  carrier := {σ | ∀ i, p (σ i) = p i}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ i
    exact (hσ (τ i)).trans (hτ i)
  inv_mem' := by
    intro σ hσ i
    exact (hσ (σ⁻¹ i)).symm.trans (by simp)

def restrictBlock (p : V → V) (i : V) :
    stabilizers p →* Perm {j // p j = p i} where
  toFun σ := σ.val.subtypePerm (p := fun j => p j = p i) (by
    intro j
    rw [show p (σ.val j) = p j from σ.property j])
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

variable [Fintype V] [DecidableEq V]

theorem group_size (p : V → V) (hp : ∀ i, {j | p j = p i}.ncard = 4)
    [Fintype (stabilizers p)] : (Fintype.card (stabilizers p) : R) ≠ 0 := by
  intro h
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card (G := stabilizers p) 5
    ((ZMod.natCast_eq_zero_iff _ 5).mp h)
  have he : σ = 1 := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    let ρ := restrictBlock p i
    have hs : Fintype.card {j // p j = p i} = 4 := by
      rw [← Nat.card_eq_fintype_card]
      exact (Nat.card_coe_set_eq {j | p j = p i}).trans (hp i)
    have ha : orderOf (ρ σ) ∣ 5 := hσ ▸ orderOf_map_dvd ρ σ
    have hb : orderOf (ρ σ) ∣ 24 := by
      have hh := orderOf_dvd_card (x := ρ σ)
      rw [Fintype.card_perm, hs] at hh
      exact hh
    have hρ : ρ σ = 1 := orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_one (show orderOf (ρ σ) ∣ Nat.gcd 5 24 from Nat.dvd_gcd ha hb))
    exact congrArg (fun τ : Perm {j // p j = p i} => (τ ⟨i,rfl⟩).val) hρ
  rw [he, orderOf_one] at hσ
  contradiction

def parity (σ : Perm V) : R := ((Perm.sign σ : ℤ) : R)

lemma parity_left_swap {i j : V} (h : i ≠ j) (σ : Perm V) :
    parity (Equiv.swap i j * σ) = -parity σ := by
  simp [parity, Perm.sign_mul, Perm.sign_swap h]

lemma test_perm {F : Form V} (h : Good F) (σ : Perm V) :
    parity σ * test (relabel F σ) = test F := by
  induction σ using Perm.swap_induction_on with
  | one => simpa [parity] using (show test (relabel F 1) = test F from rfl)
  | swap_mul σ i j hij ih =>
    rw [parity_left_swap hij]
    change -parity σ * test (relabel (relabel F σ) (Equiv.swap i j)) = _
    rw [test_swap (h.relabelled σ) hij, neg_mul_neg, ih]

omit [Fintype V] in
lemma stable_swap {p : V → V} {i j : V} (he : p i = p j) :
    Equiv.swap i j ∈ stabilizers p := by
  intro k
  by_cases hi : k = i
  · subst k
    simpa using he.symm
  by_cases hj : k = j
  · subst k
    simpa using he
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

lemma cancel_collision (F : Form V) (p : V → V) [Fintype (stabilizers p)]
    (x y : V → R) {i j : V} (hne : i ≠ j) (he : p i = p j) (hc : x i = x j) :
    (∑ σ : stabilizers p, parity σ.val * relabel F σ.val x y) = 0 := by
  let τ : stabilizers p := ⟨Equiv.swap i j,stable_swap he⟩
  let f (σ : stabilizers p) := parity σ.val * relabel F σ.val x y
  have hx : x ∘ Equiv.swap i j = x := by
    funext k
    by_cases hi : k = i
    · subst k
      simpa using hc.symm
    by_cases hj : k = j
    · subst k
      simpa using hc
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h (σ : stabilizers p) : f (τ * σ) = -f σ := by
    change parity (Equiv.swap i j * σ.val) * F ((x ∘ Equiv.swap i j) ∘ σ.val) y = _
    rw [parity_left_swap hne, hx, neg_mul]
    rfl
  have hh := Equiv.sum_comp (Equiv.mulLeft τ) f
  change (∑ σ, f (τ * σ)) = ∑ σ, f σ at hh
  simp only [h, sum_neg_distrib] at hh
  exact (show ∀ r : R, -r = r → r = 0 by decide +kernel) _ hh

theorem choose_blocks {F : Form V} (h : Good F) (ht : test F ≠ 0)
    (p : V → V) (hp : ∀ i, {j | p j = p i}.ncard = 4) :
    ∃ x y : V → R, F x y ≠ 0 ∧ (∀ i, x i ≠ 0) ∧
      ∀ i j, i ≠ j → p i = p j → x i ≠ x j := by
  classical
  let H := stabilizers p
  let _ : Fintype H := Fintype.ofFinite H
  let A (σ : H) : Form V := fun x y => parity σ.val * relabel F σ.val x y
  have hv : test (fun x y => ∑ σ, A σ x y) ≠ 0 := by
    rw [test_sum]
    simp only [A, test_smul, test_perm h, sum_const, card_univ, nsmul_eq_mul]
    exact mul_ne_zero (group_size p hp) ht
  unfold test total at hv
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hv
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  have hx0 : ∀ i, x i ≠ 0 := by
    intro i hi
    have hz := prod_ne_zero_iff.mp (left_ne_zero_of_mul hy) i (mem_univ _)
    simp [skew,hi] at hz
  have ha := right_ne_zero_of_mul hy
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero ha
  refine ⟨x ∘ σ.val, y, right_ne_zero_of_mul hσ, fun i => hx0 _, ?_⟩
  intro i j hij he hc
  have he' : p (σ.val i) = p (σ.val j) :=
    (σ.property i).trans (he.trans (σ.property j).symm)
  exact ha (cancel_collision F p x y (σ.val.injective.ne hij) he' hc)

end FourBlocks
