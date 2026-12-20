import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Grouped
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.Order.Ring.Pow

/-!
A finite, explicit sieve for the terminal multiplier interval.

Group i contains primes whose binary logarithms lie between k * 2^i
and k * 2^(i+1). Only the first three groups can involve high sources
of the old segment. A geometrically increasing allowance for discarded
terms makes the total rounding cost linear in k * 2^k bits.

The segment application is `Dyadic.sifted_of_bounds`. It uses no
asymptotic sieve result and imposes no condition on the CRT residue.
-/

namespace GN06.Segments
open GN06.Centers GN06.Obstruction
variable {b k k₀ C a p q r ρ Q M ell u W : ℕ} {S : Segment} {T U : Tree}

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

namespace Dyadic
open Finset GroupSieve
variable {P : Finset ℕ} {B : ℕ → Finset ℕ} {i j : ℕ}

def lo (k i : ℕ) := k * 2^i

def groups (P : Finset ℕ) (k i : ℕ) :=
  P.filter fun p => 2^(lo k i) ≤ p ∧ p < 2^(lo k (i+1))

def count (k i : ℕ) := if i < 3 then 4096 * copies k else 64

def e (k i : ℕ) := 16 * count k i

def height (k i : ℕ) := 2 * (e k i + (k-i) + 2)

theorem lo_succ (k i : ℕ) : lo k (i+1) = 2 * lo k i := by
  unfold lo
  rw [pow_succ]
  ring

theorem lo_mono (h : i ≤ j) : lo k i ≤ lo k j :=
  Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide) h)

theorem height_even (k i : ℕ) : Even (height k i) :=
  even_two_mul _

theorem split_groups (hp : ∀ p ∈ P, 2^k ≤ p ∧ p < 2^(cost k)) :
    (range k).biUnion (groups P k) = P := by
  ext p
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hi).1
  intro h
  have aux (j : ℕ) (hj : p < 2^(lo k j)) : p ∈ (range j).biUnion (groups P k) := by
    induction j with
    | zero =>
      have hl := (hp p h).1
      simp [lo] at hj
      omega
    | succ j ih =>
      by_cases ht : p < 2^(lo k j)
      · obtain ⟨i,hi,hip⟩ := mem_biUnion.mp (ih ht)
        exact mem_biUnion.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)), hip⟩
      · exact mem_biUnion.mpr ⟨j, mem_range.mpr (Nat.lt_succ_self _),
          mem_filter.mpr ⟨h, le_of_not_gt ht, hj⟩⟩
  exact aux k (hp p h).2

theorem disjoint_groups (P : Finset ℕ) (k : ℕ) :
    (range k : Set ℕ).PairwiseDisjoint (groups P k) := by
  have aux (i j : ℕ) (h : i < j) : Disjoint (groups P k i) (groups P k j) := by
    apply disjoint_left.mpr
    intro p hp hq
    have h1 := (mem_filter.mp hp).2.2
    have h2 := (mem_filter.mp hq).2.1
    exact (Nat.not_lt_of_ge (le_trans (Nat.pow_le_pow_right (by decide)
      (lo_mono (k := k) h)) h2)) h1
  intro i _ j _ hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact aux i j h
  · exact (aux j i h).symm

structure Inputs (P : Finset ℕ) (B : ℕ → Finset ℕ) (k : ℕ) : Prop where
  four : 4 ≤ k
  prime : ∀ p ∈ P, p.Prime
  rangeB : ∀ p ∈ P, B p ⊆ range p
  lower : ∀ p ∈ P, 10000 * copies k ≤ p
  upper : ∀ p ∈ P, p < 2^(cost k)
  small : ∀ p ∈ P, (B p).card ≤ 4096 * copies k
  large : ∀ p ∈ P, 2 * scale k ≤ p → (B p).card ≤ 64

theorem Inputs.partition (hs : Inputs P B k) : (range k).biUnion (groups P k) = P :=
  split_groups fun p h => ⟨(Nat.le_mul_of_pos_left _ (by decide : 0 < 10000)).trans
    (hs.lower p h), hs.upper p h⟩

theorem Inputs.half (hs : Inputs P B k) (hp : p ∈ groups P k i) :
    0 < p ∧ 2 * (B p).card ≤ p := by
  have h := (mem_filter.mp hp).1
  have h1 := hs.lower p h
  have h2 := hs.small p h
  exact ⟨(hs.prime p h).pos,by omega⟩

theorem Inputs.size (hs : Inputs P B k) (hp : p ∈ groups P k i) :
    0 < p ∧ p ≤ 2^(lo k (i+1)) :=
  ⟨(hs.prime p (mem_filter.mp hp).1).pos, (mem_filter.mp hp).2.2.le⟩

theorem Inputs.budget (hs : Inputs P B k) (i : ℕ) :
    Dyadic.budget B (groups P k i) ≤ 2^(e k i) := by
  have hk := hs.four
  refine budget_bound (a := lo k i) (by unfold lo; positivity) ?_ ?_
  · intro p hp
    obtain ⟨h,h1,h2⟩ := mem_filter.mp hp
    rw [lo_succ] at h2
    exact ⟨hs.prime p h,h1,h2⟩
  intro p hp
  obtain ⟨h,h1,_⟩ := mem_filter.mp hp
  unfold count
  split
  · exact hs.small p h
  · rename_i hc
    apply hs.large p h
    apply le_trans _ h1
    unfold scale
    rw [← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    have hm := lo_mono (k := k) (show 3 ≤ i by omega)
    unfold lo at hm ⊢
    omega

end Dyadic

namespace Dyadic
open Finset GroupSieve
variable {P : Finset ℕ} {B : ℕ → Finset ℕ} {i j : ℕ}

def densityBits (k : ℕ) := ∑ i ∈ range k, (e k i + 1)

def errorBits (k : ℕ) := ∑ i ∈ range k, (e k i + lo k (i+1) * height k i)

theorem Inputs.lower_factor (hs : Inputs P B k) (i : ℕ) :
    1 ≤ (2:ℚ)^(e k i + 1) * poly (groups P k i) (GroupSieve.upper (height k i)) (density B) :=
  main_lower (fun _ hp => hs.half hp) (hs.budget i) (by unfold height; omega)

theorem Inputs.nn (hs : Inputs P B k) (i : ℕ) :
    0 ≤ poly (groups P k i) (GroupSieve.upper (height k i)) (density B) :=
  nonneg_of_mul_nonneg_right ((by decide : (0:ℚ) ≤ 1).trans (hs.lower_factor i)) (by positivity)

/-- A single replaced factor takes at most 2^i / 2^(k+2) of the full density. -/
theorem Inputs.relative (hs : Inputs P B k) (i : ℕ) :
    (2:ℚ)^(k+2) * poly (groups P k i) (gap (height k i)) (density B) ≤
      2^i * poly (groups P k i) (GroupSieve.upper (height k i)) (density B) := by
  let U := poly (groups P k i) (GroupSieve.upper (height k i)) (density B)
  let D := poly (groups P k i) (gap (height k i)) (density B)
  have hu : 0 ≤ U := hs.nn i
  have hd : (2:ℚ)^(height k i)*D ≤ 2^(e k i) :=
    (gap_bound ..).trans (hs.budget i)
  have he : k+2 + e k i + (e k i + 1) ≤ height k i + i := by
    unfold height
    omega
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^(height k i))
  calc
    _ = (2:ℚ)^(k+2) * (2^(height k i) * D) := by ring
    _ ≤ 2^(k+2) * (2:ℚ)^(e k i) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ 2^(k+2) * (2:ℚ)^(e k i) * (2^(e k i+1) * U) :=
      le_mul_of_one_le_right (by positivity) (hs.lower_factor i)
    _ = 2^(k+2+e k i+(e k i+1)) * U := by
      rw [← pow_add, ← mul_assoc, ← pow_add]
    _ ≤ 2^(height k i + i) * U :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) he) hu
    _ = _ := by rw [pow_add _ (height k i), mul_assoc]

theorem Inputs.with_gap (hs : Inputs P B k) (hi : i ∈ range k) :
    (2:ℚ)^(k+2) * main (range k) (groups P k) B (height k) (some i) ≤
      2^i * main (range k) (groups P k) B (height k) none := by
  unfold main
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ (fun j =>
    poly (groups P k j) (coefficients (height k) none j) (density B)) hi]
  have he :
      (∏ j ∈ (range k).erase i, poly (groups P k j)
        (coefficients (height k) (some i) j) (density B)) =
      ∏ j ∈ (range k).erase i, poly (groups P k j)
        (coefficients (height k) none j) (density B) := by
    apply prod_congr rfl
    intro j hj
    simp [coefficients, (mem_erase.mp hj).1.symm]
  rw [he, ← mul_assoc, ← mul_assoc]
  simp only [coefficients, ↓reduceIte, reduceCtorEq]
  exact mul_le_mul_of_nonneg_right (hs.relative i) (prod_nonneg fun j _ => hs.nn j)

theorem Inputs.main_bound (hs : Inputs P B k) :
    1 ≤ (2:ℚ)^(densityBits k) * main (range k) (groups P k) B (height k) none := by
  rw [densityBits, ← prod_pow_eq_pow_sum, main, ← prod_mul_distrib]
  calc
    _ = ∏ _ ∈ range k, (1:ℚ) := prod_const_one.symm
    _ ≤ _ := prod_le_prod₀ (by simp) (fun i _ => by
      simpa only [coefficients, reduceCtorEq, ↓reduceIte] using hs.lower_factor i)

theorem Inputs.rounding (hs : Inputs P B k) (x : Option ℕ) :
    error (range k) (groups P k) B (height k) x ≤ (2:ℚ)^(errorBits k) := by
  rw [errorBits, ← prod_pow_eq_pow_sum, error]
  refine prod_le_prod₀ ?_ ?_
  · intro i _
    unfold volume poly weight
    exact sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  intro i _
  have hc : coefficients (height k) x i = GroupSieve.upper (height k i) ∨
      coefficients (height k) x i = gap (height k i) := by unfold coefficients; split <;> simp
  rw [pow_add, mul_comm]
  exact (volume_bound hc (fun _ hp => hs.size hp)).trans
    (mul_le_mul_of_nonneg_left (hs.budget i) (by positivity))

end Dyadic

namespace Dyadic
open Finset GroupSieve
variable {P : Finset ℕ} {B : ℕ → Finset ℕ}

theorem geom_le (k : ℕ) : (∑ i ∈ range k, (2:ℕ)^i) ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

theorem Inputs.main_pos (hs : Inputs P B k) :
    0 < main (range k) (groups P k) B (height k) none :=
  pos_of_mul_pos_right ((by decide : (0:ℚ) < 1).trans_le hs.main_bound) (by positivity)

theorem Inputs.gap_sum (hs : Inputs P B k) :
    4 * (∑ i ∈ range k, main (range k) (groups P k) B (height k) (some i)) ≤
      main (range k) (groups P k) B (height k) none := by
  have ht := sum_le_sum (fun i h => hs.with_gap (i := i) h)
  rw [← mul_sum, ← sum_mul] at ht
  have hg : (∑ i ∈ range k, (2:ℚ)^i) ≤ 2^k := by exact_mod_cast geom_le k
  have h := ht.trans (mul_le_mul_of_nonneg_right hg hs.main_pos.le)
  rw [pow_add, show (2:ℚ)^2 = 4 by decide, mul_assoc] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem Inputs.rounding_sum (hs : Inputs P B k)
    (hl : 2^(densityBits k + errorBits k + k + 2) ≤ ell) :
    4 * ((∑ i ∈ range k, error (range k) (groups P k) B (height k) (some i)) +
      error (range k) (groups P k) B (height k) none) ≤
        ell * main (range k) (groups P k) B (height k) none := by
  let U := main (range k) (groups P k) B (height k) none
  have ht := sum_le_sum (s := range k) (fun i _ => hs.rounding (some i))
  rw [sum_const, card_range, nsmul_eq_mul] at ht
  have hh : (k:ℚ)+1 ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  have hℓ : (2:ℚ)^(densityBits k + errorBits k + k + 2) ≤ ell := by exact_mod_cast hl
  calc
    _ ≤ 4 * ((k:ℚ) * 2^(errorBits k) + 2^(errorBits k)) :=
      mul_le_mul_of_nonneg_left (add_le_add ht (hs.rounding none)) (by decide)
    _ = 4 * ((k:ℚ)+1) * 2^(errorBits k) := by ring
    _ ≤ 4 * (2:ℚ)^k * 2^(errorBits k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by decide)) (by positivity)
    _ ≤ 4 * (2:ℚ)^k * 2^(errorBits k) * (2^(densityBits k) * U) :=
      le_mul_of_one_le_right (by positivity) hs.main_bound
    _ = 2^(densityBits k + errorBits k + k + 2) * U := by
      rw [pow_add _ _ 2, pow_add _ _ k, pow_add _ (densityBits k)]
      ring
    _ ≤ ell * U := mul_le_mul_of_nonneg_right hℓ hs.main_pos.le

theorem Inputs.positive (hs : Inputs P B k)
    (hl : 2^(densityBits k + errorBits k + k + 2) ≤ ell) :
    Positive (range k) (groups P k) (height k) B ell := by
  have hep : 0 < ell := lt_of_lt_of_le (by positivity) hl
  have h := mul_le_mul_of_nonneg_left hs.gap_sum (Nat.cast_nonneg (α := ℚ) ell)
  have ht := mul_pos (Nat.cast_pos.mpr hep) hs.main_pos
  unfold Positive
  rw [sum_add_distrib, ← mul_sum]
  linarith only [ht, h, hs.rounding_sum hl]

end Dyadic

namespace Dyadic
open Finset GroupSieve

theorem slope (k : ℕ) : (∑ i ∈ range k, 2^i * (k-i)) ≤ 2 * 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (∑ i ∈ range k, 2^i * (k+1-i)) =
        (∑ i ∈ range k, 2^i * (k-i)) + ∑ i ∈ range k, (2:ℕ)^i := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show k+1-i = k-i+1 by omega, Nat.mul_add, Nat.mul_one]
    rw [sum_range_succ, h, show k+1-k = 1 by omega, Nat.mul_one, pow_succ]
    have := geom_le k
    omega

theorem e_sum (k : ℕ) : (∑ i ∈ range k, e k i) ≤ 65536 * cost k := by
  have hm : 0 < copies k := by unfold copies; positivity
  calc
    _ ≤ ∑ _ ∈ range k, 65536 * copies k := by
      apply sum_le_sum
      intro i _
      unfold e count
      split <;> omega
    _ = _ := by rw [sum_const, card_range, smul_eq_mul, cost]; ring

/-- Only the first three groups pay for the high sources in the old template. -/
theorem weighted_e (k : ℕ) : (∑ i ∈ range k, 2^i * e k i) ≤ 459776 * copies k := by
  have he (i : ℕ) :
      2^i * e k i = if i < 3 then 2^i * (65536 * copies k) else 2^i * 1024 := by
    unfold e count
    split <;> ring
  have hA : (∑ i ∈ (range k).filter fun i => i < 3, (2:ℕ)^i) ≤ 7 :=
    (sum_le_sum_of_subset (t := range 3) (fun _ hi => mem_range.mpr
      (mem_filter.mp hi).2)).trans (by decide)
  have hD : (∑ i ∈ (range k).filter fun i => ¬ i < 3, (2:ℕ)^i) ≤ 2^k :=
    (sum_le_sum_of_subset (filter_subset ..)).trans (geom_le k)
  simp_rw [he]
  rw [sum_ite, ← sum_mul, ← sum_mul]
  exact (add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hD)).trans
    (by unfold copies; omega)

theorem cost_bound (k : ℕ) :
    (∑ i ∈ range k, lo k (i+1) * height k i) ≤ 1839120 * cost k := by
  have he (i : ℕ) : lo k (i+1) * height k i =
      (2^i * e k i + 2^i * (k-i) + 2^i * 2) * (4*k) := by
    rw [lo_succ]
    unfold lo height
    ring
  simp_rw [he]
  rw [← sum_mul, sum_add_distrib, sum_add_distrib, ← sum_mul]
  have hh := add_le_add (add_le_add (weighted_e k) (slope k))
    (Nat.mul_le_mul_right 2 (geom_le k))
  exact (Nat.mul_le_mul_right (4*k) hh).trans (by unfold cost copies; exact le_of_eq (by ring))

theorem total_bound (hk : 4 ≤ k) :
    densityBits k + errorBits k + k + 2 ≤ 3000000 * cost k := by
  have hm : 0 < copies k := by unfold copies; positivity
  have hb : k ≤ cost k := Nat.le_mul_of_pos_right _ hm
  rw [densityBits, errorBits, sum_add_distrib, sum_add_distrib, sum_const, card_range,
    smul_eq_mul, Nat.mul_one]
  have := e_sum k
  have := cost_bound k
  omega

end Dyadic

namespace Dyadic
open Finset GroupSieve
variable {P : Finset ℕ} {B : ℕ → Finset ℕ} {F : Gate.Plan}

theorem Inputs.survivor (hs : Inputs P B k)
    (hl : 2^(3000000 * cost k) ≤ ell) :
    ∃ u ∈ interval ell, ∀ p ∈ P, u % p ∉ B p :=
  GroupSieve.survivor hs.prime hs.rangeB hs.partition (disjoint_groups P k)
    (fun i _ => height_even k i) (hs.positive <|
      le_trans (Nat.pow_le_pow_right (by decide) (total_bound hs.four)) hl)

theorem cap_bound (hk : 4 ≤ k) : 2 * scale k ≤ 2^(cost k) := by
  unfold scale cost
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have hm : 16 ≤ copies k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have := Nat.mul_le_mul_left k hm
  omega

/-- The sieve works for every residue r, even before solving the CRT for the
new labels. No primality estimates beyond the primorial bound are used. -/
theorem segment_inputs (hk : 4 ≤ k) (hcut : 10000 * copies k ≤ cut b k)
    (hS : S.Fits b k) (hm : modulus (S.oddSet b k) ∣ M) (h2 : 2 ∣ M)
    (hW : W ≤ 2^(cost k)) :
    Inputs (Residues.omitted M (max W (2 * scale k)))
      (Residues.banned (S.template b k ρ) T U M ell r W) k := by
  refine ⟨hk, fun _ hp => (Residues.mem_omitted.mp hp).2.1,
    fun _ _ => Residues.banned_subset, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨_,hpr,hn⟩ := Residues.mem_omitted.mp hp
    by_contra hl
    have hne : p ≠ 2 := fun he => hn (he.symm ▸ h2)
    exact hn (dvd_trans ((hS.odd_dvd_iff hpr).mpr
      (S.small_odd_mem hpr hne ((le_of_not_ge hl).trans hcut))) hm)
  · intro p hp
    exact lt_of_lt_of_le (Residues.mem_omitted.mp hp).1 (max_le hW (cap_bound hk))
  · intro p hp
    have hm' : 0 < copies k := by unfold copies; positivity
    exact (Residues.banned_segment (ρ := ρ) (T := T) (U := U)
      (ell := ell) (r := r) hS hp).trans (by omega)
  · intro p hp hg
    exact (Residues.banned_large (D := S.template b k ρ) (T := T) (U := U)
      (ell := ell) (r := r) (W := W) hp hg).trans (by decide)

theorem rejected_of_bounds (hk : 4 ≤ k) (hcut : 10000 * copies k ≤ cut b k)
    (hS : S.Fits b k) (hm : modulus (S.oddSet b k) ∣ M) (h2 : 2 ∣ M)
    (hW : W ≤ 2^(cost k)) (hell : 2^(3000000 * cost k) ≤ ell) :
    (rejected (S.template b k ρ) T U M ell r W).card < ell := by
  obtain ⟨u,hu,havoid⟩ := (segment_inputs (ρ := ρ) (T := T) (U := U) (r := r)
    hk hcut hS hm h2 hW).survivor hell
  exact rejected_lt_iff.mpr ⟨u, mem_Ico.mp hu, (Residues.survives_iff
    (D := S.template b k ρ) (T := T) (U := U) (M := M) (ell := ell)
    (r := r) (u := u) (W := W)).mpr havoid⟩

theorem sifted_of_bounds (hk : 4 ≤ k) (hcut : 10000 * copies k ≤ cut b k)
    (hS : S.Fits b k) (hs : F.Sound (S.template b k ρ) (100 * (scale k)^2))
    (hW : F.W ≤ 2^(cost k)) (hell : 2^(3000000 * cost k) ≤ F.ell) :
    F.Sifted (S.template b k ρ) := by
  intro r _ _
  exact rejected_of_bounds (ρ := ρ) (T := F.right) (U := F.left)
    (M := 2 * F.oddPart S.input₁) (r := r) hk hcut hS (dvd_trans hs.1
      (Gate.base_dvd F.N (F.assignments S.input₁)))
    (dvd_mul_right _ _) hW hell

end Dyadic
end GN06.Segments
