import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.Order.Ring.Pow

/-!
A finite sieve, specialized from the author's GN06 one-way-factor
development (Centers, Grouped, Dyadic, LineSieve). No unproved statement
or structural property of the one-way walk is used.
-/

namespace Drift.Realize
def modulus (s : Finset ℕ) : ℕ := ∏ q ∈ s, q
variable {s : Finset ℕ} {v : ℕ → ℕ}

theorem crt_residue (hs : ∀ q ∈ s, Nat.Prime q) (v : ℕ → ℕ) :
    ∃ r < modulus s, ∀ q ∈ s, r % q = v q % q := by
  have nz : ∀ q ∈ s, q ≠ 0 := fun q hq => (hs q hq).ne_zero
  have co : Set.Pairwise (s : Set ℕ) Nat.Coprime :=
    fun _ hp _ hq hne => (Nat.coprime_primes (hs _ hp) (hs _ hq)).mpr hne
  let t := Nat.chineseRemainderOfFinset v (fun q => q) s nz co
  exact ⟨t.val, Nat.chineseRemainderOfFinset_lt_prod v (fun q => q) nz co, t.property⟩

variable {p q u ell a : ℕ}
namespace GroupSieve
open Finset

variable {I J : Finset ℕ} {B : ℕ → Finset ℕ} {d v : ℕ}

def atom (B : ℕ → Finset ℕ) (I : Finset ℕ) (u : ℕ) : ℚ :=
  if ∀ p ∈ I, u % p ∈ B p then 1 else 0

def density (B : ℕ → Finset ℕ) (I : Finset ℕ) : ℚ := ∏ p ∈ I, ((B p).card : ℚ) / p

def weight (B : ℕ → Finset ℕ) (I : Finset ℕ) : ℚ := ∏ p ∈ I, ((B p).card : ℚ)

def interval (ell : ℕ) : Finset ℕ := Ico ell (2 * ell)

theorem interval_error (ell v : ℕ) (hd : 0 < d) :
    |(((interval ell).filter (fun i => i ≡ v [MOD d])).card : ℚ) - (ell : ℚ) / d| ≤ 1 := by
  let a := ((ell : ℚ) - v) / d
  let b := (((2*ell : ℕ) : ℚ) - v) / d
  have hab : a ≤ b := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact sub_le_sub (Nat.cast_le.mpr (by omega)) le_rfl
  have hc : 0 ≤ ⌈b⌉ - ⌈a⌉ := sub_nonneg.mpr (Int.ceil_mono hab)
  have he : (((interval ell).filter (fun i => i ≡ v [MOD d])).card : ℤ) = ⌈b⌉ - ⌈a⌉ :=
    (Nat.Ico_filter_modEq_card ell (2*ell) hd v).trans (max_eq_left hc)
  have hm : b - a = (ell : ℚ) / d := by
    simp only [a, b, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [← Int.cast_natCast, he, Int.cast_sub, ← hm, abs_le]
  constructor
  · linarith [Int.le_ceil b, Int.ceil_lt_add_one a]
  · linarith [Int.le_ceil a, Int.ceil_lt_add_one b]

theorem mod_product_iff (hp : ∀ p ∈ I, Nat.Prime p) :
    u ≡ v [MOD modulus I] ↔ ∀ p ∈ I, u ≡ v [MOD p] := by
  induction I using Finset.induction_on with
  | empty => simp [modulus, Nat.ModEq, Nat.mod_one]
  | @insert p I hi ih =>
    have hq (q : ℕ) (hq : q ∈ I) := hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (modulus I) := by
      apply Nat.Coprime.prod_right
      intro q hq'
      exact (Nat.coprime_primes (hp p (mem_insert_self p I)) (hq q hq')).mpr
        (by rintro rfl; exact hi hq')
    rw [show modulus (insert p I) = p * modulus I from prod_insert hi,
      ← Nat.modEq_and_modEq_iff_modEq_mul hc, ih hq, Finset.forall_mem_insert]

theorem card_choices (I : Finset ℕ) (B : ℕ → Finset ℕ) :
    (I.pi (β := fun _ => ℕ) B).card = ∏ p ∈ I, (B p).card :=
  Multiset.card_pi (β := fun _ => ℕ) I.val (fun p => (B p).val)

theorem atom_error (ell : ℕ) (hp : ∀ p ∈ I, Nat.Prime p)
    (hr : ∀ p ∈ I, B p ⊆ range p) :
    |(∑ u ∈ interval ell, atom B I u) - ell * density B I| ≤ weight B I := by
  classical
  let J := I.pi (β := fun _ => ℕ) B
  let all (f : ∀ p, p ∈ I → ℕ) (p : ℕ) := if h : p ∈ I then f p h else 0
  let res (f : ∀ p, p ∈ I → ℕ) := (crt_residue hp (all f)).choose
  have hspec (f : ∀ p, p ∈ I → ℕ) (hf : f ∈ J) (p : ℕ) (hi : p ∈ I) :
      res f % p = f p hi := by
    have hs := (crt_residue hp (all f)).choose_spec.2 p hi
    have hlt : f p hi < p := mem_range.mp (hr p hi (mem_pi.mp hf p hi))
    simpa [res, all, hi, Nat.mod_eq_of_lt hlt] using hs
  have hsplit (u : ℕ) : atom B I u = ∑ f ∈ J, if u ≡ res f [MOD modulus I] then (1 : ℚ) else 0 := by
    unfold atom
    split
    · rename_i h
      let g (p : ℕ) (_ : p ∈ I) := u % p
      have hg : g ∈ J := mem_pi.mpr h
      rw [sum_eq_single_of_mem g hg]
      · exact (ite_eq_left ((mod_product_iff hp).mpr
          (fun p hi => (hspec g hg p hi).symm))).symm
      · intro f hf he
        apply ite_eq_right
        intro hmod
        apply he
        funext p hi
        exact (hspec f hf p hi).symm.trans (((mod_product_iff hp).mp hmod p hi).symm)
    · rename_i h
      symm
      apply sum_eq_zero
      intro f hf
      apply ite_eq_right
      intro hmod
      apply h
      intro p hi
      have he : u % p = f p hi := Eq.trans ((mod_product_iff hp).mp hmod p hi) (hspec f hf p hi)
      rw [he]
      exact mem_pi.mp hf p hi
  have hweight : weight B I = (J.card : ℚ) := by
    rw [weight, show J.card = _ from card_choices I B, Nat.cast_prod]
  have hdensity : density B I = (J.card : ℚ) / modulus I := by
    rw [density, prod_div_distrib, ← hweight, weight, modulus, Nat.cast_prod]
  have hsum : (ell : ℚ) * density B I = ∑ _f ∈ J, (ell : ℚ) / modulus I := by
    rw [hdensity, sum_const, nsmul_eq_mul]
    ring
  have hpos : 0 < modulus I := Finset.prod_pos (fun p hi => (hp p hi).pos)
  simp_rw [hsplit]
  rw [sum_comm, hsum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _f ∈ J, (1 : ℚ) := by
      apply sum_le_sum
      intro f _
      rw [sum_boole]
      exact interval_error ell (res f) hpos
    _ = _ := by simp [hweight]

end GroupSieve


namespace GroupSieve

open Finset

variable {I G P : Finset ℕ} {B : ℕ → Finset ℕ} {f : ℕ → ℚ} {m e : ℚ}

theorem atom_union (I G : Finset ℕ) (B : ℕ → Finset ℕ) (u : ℕ) :
    atom B (I ∪ G) u = atom B I u * atom B G u := by
  simp only [atom, forall_mem_union]
  split_ifs <;> simp_all

theorem density_union (h : Disjoint I G) :
    density B (I ∪ G) = density B I * density B G := prod_union h

theorem weight_union (h : Disjoint I G) :
    weight B (I ∪ G) = weight B I * weight B G := prod_union h

/-- A linear combination of intersection indicators. With density
one obtains the independent residue model. With weight and absolute
coefficients one obtains an integer bound for all rounding errors. -/
def poly (G : Finset ℕ) (coeff model : Finset ℕ → ℚ) : ℚ :=
  ∑ A ∈ G.powerset, coeff A * model A

def sample (B : ℕ → Finset ℕ) (G : Finset ℕ) (coeff : Finset ℕ → ℚ) (i : ℕ) : ℚ :=
  poly G coeff (fun A => atom B A i)

def volume (B : ℕ → Finset ℕ) (G : Finset ℕ) (coeff : Finset ℕ → ℚ) : ℚ :=
  poly G (fun A => |coeff A|) (weight B)

/-- Preserve the error estimate after imposing any further intersection
on primes disjoint from the processed groups. -/
def Control (B : ℕ → Finset ℕ) (P : Finset ℕ) (ell : ℕ)
    (I : Finset ℕ) (f : ℕ → ℚ) (m e : ℚ) : Prop :=
  ∀ S ⊆ P, Disjoint I S →
    |(∑ i ∈ interval ell, f i * atom B S i) - ell * m * density B S| ≤ e * weight B S

theorem control_one (ell : ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, B p ⊆ range p) : Control B P ell ∅ (fun _ => 1) 1 1 := by
  intro S hs _
  simpa only [one_mul, mul_one] using
    atom_error ell (fun p h => hp p (hs h)) (fun p h => hr p (hs h))

theorem Control.estimate (h : Control B P ell I f m e) :
    |(∑ u ∈ interval ell, f u) - ell * m| ≤ e := by
  have ht := h ∅ (empty_subset P) (by simp)
  simpa [density, weight, atom] using ht

theorem Control.group (h : Control B P ell I f m e) (hg : G ⊆ P) (hi : Disjoint G I)
    (c : Finset ℕ → ℚ) :
    Control B P ell (G ∪ I) (fun i => sample B G c i * f i)
      (poly G c (density B) * m) (volume B G c * e) := by
  intro S hs hd
  obtain ⟨hgs, his⟩ := disjoint_union_left.mp hd
  have part (A : Finset ℕ) (ha : A ∈ G.powerset) :
      |(∑ i ∈ interval ell, f i * atom B A i * atom B S i) -
        ell * m * (density B A * density B S)| ≤ e * (weight B A * weight B S) := by
    have hA := mem_powerset.mp ha
    have h' := h (A ∪ S) (union_subset (Subset.trans hA hg) hs)
      (disjoint_union_right.mpr ⟨hi.symm.mono_right hA, his⟩)
    have hds := hgs.mono_left hA
    rw [density_union hds, weight_union hds] at h'
    simp_rw [atom_union, mul_assoc] at h' ⊢
    exact h'
  have hsum : (∑ i ∈ interval ell, sample B G c i * f i * atom B S i) =
      ∑ A ∈ G.powerset, c A * (∑ i ∈ interval ell, f i * atom B A i * atom B S i) := by
    simp only [sample, poly, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro A _
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  have hmain : ell * (poly G c (density B) * m) * density B S =
      ∑ A ∈ G.powerset, c A * (ell * m * (density B A * density B S)) := by
    simp only [poly, sum_mul, mul_sum]
    exact sum_congr rfl (fun A _ => by ring)
  rw [hsum, hmain, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [volume, poly, sum_mul]
  apply sum_le_sum
  intro A ha
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (part A ha) (abs_nonneg _)).trans_eq (by ring)

end GroupSieve


namespace GroupSieve
open Finset

variable {I G P : Finset ℕ} {B : ℕ → Finset ℕ} {h : ℕ}

def upper (h : ℕ) (A : Finset ℕ) : ℚ :=
  if A.card ≤ h then (-1 : ℚ) ^ A.card else 0

def gap (h : ℕ) (A : Finset ℕ) : ℚ := if A.card = h then 1 else 0

theorem gap_nonneg (h u : ℕ) (A : Finset ℕ) :
    0 ≤ gap h A * atom B A u := by
  unfold gap atom
  split_ifs <;> simp

/-- Pair a subset not containing p with the subset obtained by
adjoining p. When p fails the sieve, only the last even layer survives. -/
theorem upper_at_failure (hh : Even h) (hp : p ∈ G) (hu : u % p ∈ B p) :
    sample B G (upper h) u = sample B (G.erase p) (gap h) u := by
  conv_lhs => rw [← insert_erase hp]
  rw [sample, poly, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, sample, poly]
  apply sum_congr rfl
  intro A hA
  have hpA : p ∉ A := fun h => (notMem_erase p G) (mem_powerset.mp hA h)
  have ha : atom B (insert p A) u = atom B A u := by
    simp [atom, hu]
  rw [ha, upper, upper, gap, card_insert_of_notMem hpA]
  by_cases h1 : A.card < h
  · rw [ite_eq_left h1.le, ite_eq_left (by omega : A.card + 1 ≤ h),
      ite_eq_right h1.ne, pow_succ]
    ring
  by_cases h2 : A.card = h
  · rw [h2, ite_eq_left le_rfl, ite_eq_right (by omega : ¬ h + 1 ≤ h),
      ite_eq_left rfl, hh.neg_one_pow]
    ring
  · rw [ite_eq_right (by omega : ¬ A.card ≤ h), ite_eq_right (by omega : ¬ A.card + 1 ≤ h),
      ite_eq_right h2]
    ring

theorem upper_at_success (h : ℕ) (hu : ∀ p ∈ G, u % p ∉ B p) :
    sample B G (upper h) u = 1 := by
  rw [sample, poly, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset G))]
  · simp [upper, atom]
  intro A hA hne
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hne
  have hf : ¬ ∀ q ∈ A, u % q ∈ B q := fun h => hu p (mem_powerset.mp hA hp) (h p hp)
  simp [atom, hf]

theorem sample_nonneg (B : ℕ → Finset ℕ) (u : ℕ) (G : Finset ℕ) (hh : Even h) :
    0 ≤ sample B G (upper h) u := by
  by_cases hu : ∀ p ∈ G, u % p ∉ B p
  · rw [upper_at_success h hu]
    exact zero_le_one
  push Not at hu
  obtain ⟨p,hp,hu⟩ := hu
  rw [upper_at_failure hh hp hu]
  exact sum_nonneg (fun A _ => gap_nonneg _ _ _)

theorem le_gap (hh : Even h) (hp : p ∈ G) (hu : u % p ∈ B p) :
    sample B G (upper h) u ≤ sample B G (gap h) u := by
  rw [upper_at_failure hh hp hu]
  exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr (erase_subset _ _))
    (fun A _ _ => gap_nonneg _ _ _)
end GroupSieve
namespace Dyadic
open Finset GroupSieve
variable {G P : Finset ℕ} {B : ℕ → Finset ℕ} {e h w K : ℕ}

def rate (B : ℕ → Finset ℕ) (p : ℕ) := ((B p).card : ℚ) / p

def budget (B : ℕ → Finset ℕ) (G : Finset ℕ) : ℚ :=
  ∏ p ∈ G, (1 + 2 * rate B p)

def clean (B : ℕ → Finset ℕ) (G : Finset ℕ) : ℚ :=
  ∏ p ∈ G, (1 - rate B p)

theorem rate_nonneg (B : ℕ → Finset ℕ) (p : ℕ) : 0 ≤ rate B p :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem density_nn (B : ℕ → Finset ℕ) (G : Finset ℕ) : 0 ≤ density B G :=
  prod_nonneg (fun p _ => rate_nonneg B p)

theorem budget_ge (B : ℕ → Finset ℕ) (G : Finset ℕ) : 1 ≤ budget B G := by
  calc
    _ = ∏ _ ∈ G, (1 : ℚ) := (prod_const_one).symm
    _ ≤ budget B G := prod_le_prod₀ (by simp) (fun p _ =>
      le_add_of_nonneg_right (mul_nonneg (by decide) (rate_nonneg B p)))

theorem clean_bound (hp : ∀ p ∈ G, 0 < p ∧ 2 * (B p).card ≤ p) :
    1 ≤ clean B G * budget B G := by
  rw [clean, budget, ← prod_mul_distrib]
  calc
    _ = ∏ _ ∈ G, (1 : ℚ) := (prod_const_one).symm
    _ ≤ _ := by
      refine prod_le_prod₀ (by simp) ?_
      intro p h
      have h0 := rate_nonneg B p
      have h1 : 2 * rate B p ≤ 1 := by
        rw [rate, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr (hp p h).1), one_mul]
        exact_mod_cast (hp p h).2
      nlinarith

theorem budget_sum (B : ℕ → Finset ℕ) (G : Finset ℕ) :
    budget B G = ∑ A ∈ G.powerset, (2 : ℚ)^A.card * density B A := by
  rw [budget, prod_one_add]
  exact sum_congr rfl (fun A _ => by rw [prod_mul_distrib, prod_const]; rfl)

theorem clean_sum (B : ℕ → Finset ℕ) (G : Finset ℕ) :
    clean B G = ∑ A ∈ G.powerset, (-1 : ℚ)^A.card * density B A := by
  have h : clean B G = ∏ p ∈ G, (1 + (-1 : ℚ) * rate B p) :=
    prod_congr rfl fun p _ => by ring
  rw [h, prod_one_add]
  exact sum_congr rfl (fun A _ => by rw [prod_mul_distrib, prod_const]; rfl)

/-- The omitted tail and the last retained layer have the same
geometric upper bound. -/
theorem tail_bound (B : ℕ → Finset ℕ) (G : Finset ℕ) (h : ℕ) :
    2^h * |poly G (upper h) (density B) - clean B G| ≤ budget B G := by
  rw [poly, clean_sum, ← sum_sub_distrib, budget_sum]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [mul_sum]
  apply sum_le_sum
  intro A _
  have hn := density_nn B A
  rw [upper]
  split
  · rw [sub_self, abs_zero, mul_zero]
    positivity
  · rename_i hh
    rw [zero_mul, zero_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) (by omega)) hn

theorem gap_bound (B : ℕ → Finset ℕ) (G : Finset ℕ) (h : ℕ) :
    2^h * poly G (gap h) (density B) ≤ budget B G := by
  rw [poly, mul_sum, budget_sum]
  apply sum_le_sum
  intro A _
  have hn := density_nn B A
  rw [gap]
  split
  · rename_i he
    rw [one_mul, he]
  · simp only [zero_mul, mul_zero]
    positivity

/-- The rounding bound only pays for the largest included modulus
per prime, once per selected prime in a term. -/
theorem volume_bound {c : Finset ℕ → ℚ} (hc : c = upper h ∨ c = gap h)
    (hw : ∀ p ∈ G, 0 < p ∧ p ≤ 2^w) :
    volume B G c ≤ 2^(w*h) * budget B G := by
  rw [volume, poly, budget_sum, mul_sum]
  apply sum_le_sum
  intro A hA
  have ha := mem_powerset.mp hA
  have hpos : ∀ p ∈ A, 0 < (p : ℚ) := fun p hp => Nat.cast_pos.mpr (hw p (ha hp)).1
  have hweight : weight B A = density B A * ∏ p ∈ A, (p : ℚ) := by
    rw [weight, density, prod_div_distrib, div_mul_cancel₀ _ (prod_pos hpos).ne']
  have hd := density_nn B A
  by_cases hlt : A.card ≤ h
  · have hcoeff : |c A| ≤ 1 := by
      rcases hc with rfl | rfl <;> simp only [upper, gap] <;> split_ifs <;> simp
    have hprod : (∏ p ∈ A, (p : ℚ)) ≤ 2^(w*h) := by
      calc
        _ ≤ ∏ _ ∈ A, (2 : ℚ)^w := prod_le_prod₀ (fun _ h => (hpos _ h).le)
          (fun p hp => by exact_mod_cast (hw p (ha hp)).2)
        _ = 2 ^ (w*A.card) := by rw [prod_const, pow_mul]
        _ ≤ _ := pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _ hlt)
    have hb : 1 ≤ (2 : ℚ)^A.card := one_le_pow₀ (by decide)
    rw [hweight]
    calc
      _ ≤ (2 : ℚ)^A.card * (density B A * (2:ℚ)^(w*h)) :=
        mul_le_mul (hcoeff.trans hb) (mul_le_mul_of_nonneg_left hprod hd)
          (mul_nonneg hd (prod_pos hpos).le) (by positivity)
      _ = _ := by ring
  · have hz : c A = 0 := by
      rcases hc with rfl | rfl
      · exact ite_eq_right hlt
      · exact ite_eq_right (by omega : ¬ A.card = h)
    rw [hz, abs_zero, zero_mul]
    positivity

/-- The first truncation loses at most one half of the elementary
lower bound on the clean density. -/
theorem main_lower {h e : ℕ} (hp : ∀ p ∈ G, 0 < p ∧ 2 * (B p).card ≤ p)
    (he : budget B G ≤ 2^e) (hh : 2*e+1 ≤ h) :
    1 ≤ (2:ℚ)^(e+1) * poly G (upper h) (density B) := by
  have hd := clean_bound hp
  have hb := budget_ge B G
  have hm : 0 ≤ clean B G :=
    nonneg_of_mul_nonneg_left ((by decide : (0:ℚ) ≤ 1).trans hd) (by linarith)
  have hd' := hd.trans (mul_le_mul_of_nonneg_left he hm)
  have ht := (tail_bound B G h).trans he
  have hpow : (2:ℚ)^e * 2^(e+1) ≤ 2^h := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have hlow := (mul_le_mul_of_nonneg_right hpow (abs_nonneg _)).trans ht
  rw [mul_assoc] at hlow
  have hlow' := le_of_mul_le_mul_left (hlow.trans_eq (mul_one _).symm) (by positivity)
  have hdiff := (mul_le_mul_of_nonneg_left
    (neg_le_abs (poly G (upper h) (density B) - clean B G)) (by positivity : 0 ≤ (2:ℚ)^(e+1))).trans hlow'
  rw [pow_succ] at hdiff ⊢
  linarith

end Dyadic

namespace Dyadic
open Finset GroupSieve
variable {G P : Finset ℕ} {B : ℕ → Finset ℕ} {j e h w K : ℕ}

theorem small_exp (m : ℕ) (hm : 0 < m) : (1 + 1 / (m:ℚ))^m ≤ 4 := by
  let x := 1 / (m:ℚ)
  have mp : 0 < (m:ℚ) := by exact_mod_cast hm
  have mx : (m:ℚ)*x = 1 := mul_div_cancel₀ _ mp.ne'
  have x0 : 0 ≤ x := by unfold x; positivity
  have x1 : x ≤ 1 := (div_le_iff₀ mp).mpr (by rw [one_mul]; exact_mod_cast hm)
  have hb := one_add_mul_le_pow (show -2 ≤ -x/2 by linarith) m
  have hl : 1/2 ≤ (1 + -x/2)^m := by linarith
  have ht : (1+x) * (1 + -x/2)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 3-x by linarith)]
  have hu := pow_le_pow_left₀
    (mul_nonneg (show 0 ≤ 1+x by linarith) (sq_nonneg _)) ht m
  rw [one_pow, mul_pow, ← pow_mul, Nat.mul_comm 2 m, pow_mul] at hu
  have hy : 1/4 ≤ ((1 + -x/2)^m)^2 := by nlinarith
  change (1+x)^m ≤ 4
  linarith [mul_le_mul_of_nonneg_left hy (pow_nonneg (show 0 ≤ 1+x by linarith) m)]

/-- A primorial bound suffices on a single dyadic interval. -/
theorem slice_card (hp : ∀ p ∈ G, p.Prime ∧ 2^j ≤ p ∧ p < 2^(j+1)) :
    j*G.card ≤ 4*2^j := by
  have hsub : G ⊆ (range (2^(j+1)+1)).filter Nat.Prime := by
    intro p h
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (hp p h).2.2; omega), (hp p h).1⟩
  have hd : (∏ p ∈ G, p) ∣ primorial (2^(j+1)) :=
    prod_dvd_prod_of_subset _ _ (fun x => x) hsub
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = (2^j)^G.card := by rw [pow_mul]
    _ ≤ ∏ p ∈ G, p := pow_card_le_prod _ _ _ fun p h => (hp p h).2.1
    _ ≤ primorial (2^(j+1)) := Nat.le_of_dvd (primorial_pos _) hd
    _ ≤ 4^(2^(j+1)) := primorial_le_four_pow _
    _ = 2^(4*2^j) := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, pow_succ 2 j]
      congr 1
      ring

theorem slice_budget (ha : a ≤ j)
    (hp : ∀ p ∈ G, p.Prime ∧ 2^j ≤ p ∧ p < 2^(j+1))
    (hn : ∀ p ∈ G, (B p).card ≤ K) :
    (budget B G)^a ≤ 2^(16*K) := by
  let m := 2^j
  have hm : 0 < m := by unfold m; positivity
  have hms : 0 < (m:ℚ) := by exact_mod_cast hm
  have hx : 1 ≤ 1 + 1/(m:ℚ) := le_add_of_nonneg_right (by positivity)
  have hrat (p : ℕ) (h : p ∈ G) : 1 + 2*rate B p ≤ (1 + 1/(m:ℚ))^(2*K) := by
    have hh : rate B p ≤ (K:ℚ)/m :=
      div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hn p h)) hms
        (Nat.cast_le.mpr (hp p h).2.1)
    apply le_trans _ (one_add_mul_le_pow (show -2 ≤ 1/(m:ℚ) by linarith) (2*K))
    rw [Nat.cast_mul, Nat.cast_ofNat]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith
  have hc : a*G.card ≤ 4*m :=
    le_trans (Nat.mul_le_mul_right G.card ha) (slice_card hp)
  calc
    _ ≤ (∏ _ ∈ G, (1 + 1/(m:ℚ))^(2*K))^a := by
      exact pow_le_pow_left₀ ((by decide : (0:ℚ) ≤ 1).trans (budget_ge _ _))
        (prod_le_prod₀ (fun p _ => by have := rate_nonneg B p; positivity) hrat) _
    _ = (1 + 1/(m:ℚ))^((2*K)*G.card*a) := by rw [prod_const, ← pow_mul, ← pow_mul, Nat.mul_assoc (2*K)]
    _ ≤ (1 + 1/(m:ℚ))^(m*(8*K)) := by
      apply pow_le_pow_right₀ hx
      calc
        _ = a*G.card*(2*K) := by ring
        _ ≤ 4*m*(2*K) := Nat.mul_le_mul_right _ hc
        _ = m*(8*K) := by ring
    _ ≤ (4:ℚ)^(8*K) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ ((by decide : (0:ℚ) ≤ 1).trans
        (one_le_pow₀ hx)) (small_exp m hm) _
    _ = 2^(16*K) := by
      rw [show (4:ℚ) = 2^2 by decide, ← pow_mul]
      congr 1
      ring

/-- Compress the dyadic intervals from 2^a up to 2^(2a). -/
theorem budget_bound (ha : 0 < a)
    (hp : ∀ p ∈ G, p.Prime ∧ 2^a ≤ p ∧ p < 2^(2*a))
    (hn : ∀ p ∈ G, (B p).card ≤ K) :
    budget B G ≤ 2^(16*K) := by
  have aux (s : ℕ) (H : Finset ℕ) (hs : H ⊆ G) (hl : ∀ p ∈ H, p < 2^(a+s)) :
      (budget B H)^a ≤ ((2:ℚ)^(16*K))^s := by
    induction s generalizing H with
    | zero =>
      have he : H = ∅ := eq_empty_iff_forall_notMem.mpr fun p h =>
        (Nat.not_lt_of_ge (hp p (hs h)).2.1) (hl p h)
      simp [he, budget]
    | succ s ih =>
      let A := H.filter (fun p => p < 2^(a+s))
      let D := H.filter (fun p => ¬p < 2^(a+s))
      have hA := ih A ((filter_subset ..).trans hs) (fun p h => (mem_filter.mp h).2)
      have hD : (budget B D)^a ≤ (2:ℚ)^(16*K) := by
        refine slice_budget (j := a+s) (by omega) ?_ (fun p h =>
          hn p (hs (mem_filter.mp h).1))
        intro p h
        have ⟨h1,h2⟩ := mem_filter.mp h
        exact ⟨(hp p (hs h1)).1, le_of_not_gt h2, hl p h1⟩
      have he : budget B H = budget B A * budget B D :=
        (prod_filter_mul_prod_filter_not H (fun p => p < 2^(a+s)) _).symm
      rw [he, mul_pow, pow_succ _ s]
      exact mul_le_mul hA hD (pow_nonneg
        ((by decide : (0:ℚ) ≤ 1).trans (budget_ge _ _)) _) (by positivity)
  apply (pow_le_pow_iff_left₀ ((by decide : (0:ℚ) ≤ 1).trans (budget_ge _ _))
    (by positivity) ha.ne').mp
  exact aux a G (Subset.refl G) fun p h => by rw [← two_mul]; exact (hp p h).2.2

end Dyadic
namespace LineSieve
open Finset GroupSieve

variable {P : Finset ℕ} {B : ℕ → Finset ℕ} {a m K w e ell h : ℕ}

/-- Each doubling of the exponent adds at most 16 K bits to the budget. -/
theorem budget_blocks (ha : 0 < a)
    (hp : ∀ p ∈ P, p.Prime ∧ 2^a ≤ p ∧ p < 2^(2^m*a))
    (hb : ∀ p ∈ P, (B p).card ≤ K) :
    Dyadic.budget B P ≤ (2:ℚ)^(16*K*m) := by
  induction m generalizing P with
  | zero =>
    have he : P = ∅ := eq_empty_iff_forall_notMem.mpr fun p h => by
      have ht := (hp p h).2.2
      rw [pow_zero, one_mul] at ht
      exact (Nat.not_lt_of_ge (hp p h).2.1) ht
    simp [he, Dyadic.budget]
  | succ m ih =>
    let A := P.filter (fun p => p < 2^(2^m*a))
    let D := P.filter (fun p => ¬p < 2^(2^m*a))
    have hA : Dyadic.budget B A ≤ (2:ℚ)^(16*K*m) := by
      refine ih ?_ (fun p h => hb p (mem_filter.mp h).1)
      intro p h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      exact ⟨(hp p h1).1, (hp p h1).2.1, h2⟩
    have hD : Dyadic.budget B D ≤ (2:ℚ)^(16*K) := by
      refine Dyadic.budget_bound (a := 2^m*a) (by positivity) ?_
        (fun p h => hb p (mem_filter.mp h).1)
      intro p h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      refine ⟨(hp p h1).1, le_of_not_gt h2, ?_⟩
      rw [← mul_assoc, ← pow_succ']
      exact (hp p h1).2.2
    have he : Dyadic.budget B P = Dyadic.budget B A * Dyadic.budget B D :=
      (prod_filter_mul_prod_filter_not P (fun p => p < 2^(2^m*a)) _).symm
    rw [he, Nat.mul_succ, pow_add]
    exact mul_le_mul hA hD (zero_le_one.trans (Dyadic.budget_ge B D)) (by positivity)

/-- At a failed residue the gap dominates the upper truncation. At a
successful residue the latter equals one and the gap is nonnegative. -/
theorem sample_difference (P : Finset ℕ) (B : ℕ → Finset ℕ) (ell : ℕ) (hh : Even h) :
    (∑ i ∈ interval ell, sample B P (upper h) i) -
      (∑ i ∈ interval ell, sample B P (gap h) i) ≤
      (((interval ell).filter (fun i => ∀ p ∈ P, i % p ∉ B p)).card : ℚ) := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ interval ell, if ∀ p ∈ P, i % p ∉ B p then (1:ℚ) else 0 := by
      apply sum_le_sum
      intro i _
      split
      · rename_i hgood
        rw [upper_at_success h hgood]
        exact sub_le_self _ (sum_nonneg (fun A _ => gap_nonneg _ _ _))
      · rename_i hbad
        push Not at hbad
        obtain ⟨p,hp,hu⟩ := hbad
        exact sub_nonpos.mpr (le_gap hh hp hu)
    _ = _ := by rw [sum_boole]

private theorem arithmetic {L A E u g M R c : ℚ}
    (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hU : 1 ≤ A * u) (hG : (A * 2) * g ≤ 1)
    (hE : A * 2 * E * 4 ≤ L)
    (hu : -E ≤ M - L * u) (hg : R - L * g ≤ E)
    (hc : M - R ≤ c) :
    L ≤ A * 2 * 2 * c := by
  linarith only [mul_le_mul_of_nonneg_left hU hL, mul_le_mul_of_nonneg_left hG hL,
    mul_le_mul_of_nonneg_left hu hA, mul_le_mul_of_nonneg_left hg hA,
    mul_le_mul_of_nonneg_left hc hA, hE]

/-- The gap and the two rounding errors together use at most three
quarters of the proved lower bound for the even truncation. -/
theorem interval_bound
    (hp : ∀ p ∈ P, p.Prime ∧ 2 * (B p).card ≤ p ∧ p ≤ 2^w)
    (hr : ∀ p ∈ P, B p ⊆ range p)
    (he : Dyadic.budget B P ≤ (2:ℚ)^e)
    (hl : 2^(e+2 + (w*(2*(e+1))+e) + 2) ≤ ell) :
    ell ≤ 2^(e+3) * ((interval ell).filter (fun i => ∀ p ∈ P, i % p ∉ B p)).card := by
  let h := 2*(e+1)
  have hu : 1 ≤ (2:ℚ)^(e+1) * poly P (upper h) (density B) :=
    Dyadic.main_lower (fun p ht => ⟨(hp p ht).1.pos, (hp p ht).2.1⟩)
      he (by unfold h; omega)
  have hg : (2:ℚ)^(e+1) * 2 * poly P (gap h) (density B) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^e)
    rw [← pow_succ, ← mul_assoc, ← pow_add, show e+(e+1+1) = h by unfold h; omega, mul_one]
    exact (Dyadic.gap_bound ..).trans he
  have hc (c : Finset ℕ → ℚ) (hcut : c = upper h ∨ c = gap h) :
      |(∑ i ∈ interval ell, sample B P c i) - ell * poly P c (density B)| ≤
        (2:ℚ)^(w*h+e) := by
    have hs := ((control_one ell (fun p ht => (hp p ht).1) hr).group
      (Subset.refl P) (by simp) c).estimate
    simp only [mul_one] at hs
    rw [pow_add]
    exact hs.trans ((Dyadic.volume_bound hcut
      (fun p ht => ⟨(hp p ht).1.pos, (hp p ht).2.2⟩)).trans
        (mul_le_mul_of_nonneg_left he (by positivity)))
  have hE : (2:ℚ)^(e+1) * 2 * 2^(w*h+e) * 4 ≤ ell := by
    rw [show (4:ℚ) = 2^2 by decide, ← pow_succ, ← pow_add, ← pow_add]
    exact_mod_cast hl
  have ht := arithmetic (by positivity) (Nat.cast_nonneg ell) hu hg hE
    (abs_le.mp (hc _ (Or.inl rfl))).1 (abs_le.mp (hc _ (Or.inr rfl))).2
    (sample_difference P B ell (even_two_mul (e+1)))
  rw [← pow_succ, ← pow_succ] at ht
  exact_mod_cast ht

end LineSieve
end Drift.Realize
