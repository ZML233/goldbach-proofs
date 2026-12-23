import Mathlib

-- ===== Digits =====

namespace Smith

/-- Sum of the decimal digits. -/
def S (n : ℕ) := (Nat.digits 10 n).sum

@[simp] theorem S_zero : S 0 = 0 := by simp [S]

theorem S_rec (n : ℕ) : S n = n % 10 + S (n / 10) := by
  rcases n with _ | n
  · simp
  · unfold S
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.succ_pos n), List.sum_cons]

theorem S_append {a b k : ℕ} (h : b < 10^k) : S (a*10^k+b) = S a + S b := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero] at h
    have hb : b = 0 := by omega
    simp [hb]
  | succ k ih =>
    rw [pow_succ] at h ⊢
    rw [← mul_assoc, S_rec (a * 10 ^ k * 10 + b), S_rec b]
    have hmod : (a * 10 ^ k * 10 + b) % 10 = b % 10 := by omega
    have hdiv : (a * 10 ^ k * 10 + b) / 10 = a * 10 ^ k + b / 10 := by omega
    rw [hmod, hdiv, ih (b := b / 10) (by omega)]
    omega

theorem S_ten (a k : ℕ) : S (a*10^k) = S a := by
  simpa using S_append (a := a) (b := 0) (k := k) (by positivity)

theorem S_bound {a k : ℕ} (h : a < 10^k) : S a ≤ 9*k := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at h
    have ha : a = 0 := by omega
    simp [ha]
  | succ k ih =>
    rw [pow_succ] at h
    have := ih (a := a / 10) (by omega)
    rw [S_rec a]
    omega

end Smith

-- ===== Factor =====

namespace Smith

/-- The sum of the decimal digit sums of prime factors, counted with multiplicity. -/
def F (n : ℕ) := (n.primeFactorsList.map S).sum

theorem F_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : F (a*b) = F a + F b := by
  simpa [F] using ((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').map S).sum_eq

theorem F_pow {a : ℕ} (ha : 0 < a) (k : ℕ) : F (a^k) = k*F a := by
  induction k with
  | zero => simp [F]
  | succ k ih => rw [pow_succ, F_mul (pow_pos ha k) ha, ih, Nat.succ_mul]

theorem F_prime {p : ℕ} (hp : p.Prime) : F p = S p := by
  simp [F, Nat.primeFactorsList_prime hp]

private theorem S_digit {d : ℕ} (hd : d < 10) : S d = d := by
  by_cases hz : d = 0
  · simp [hz, S]
  simp [S, Nat.digits_of_lt 10 d hz hd]

theorem F_ten : F 10 = 7 := by
  rw [show (10 : ℕ) = 2*5 from rfl, F_mul (a := 2) (b := 5) (by decide) (by decide),
    F_prime (p := 2) (by decide), F_prime (p := 5) (by decide), S_digit (d := 2) (by decide), S_digit (d := 5) (by decide)]

private theorem prefix_bound {q : ℕ} (hq : 9 ≤ q) : (q+1)^9 ≤ 10*q^9 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (9 : ℕ)^9 by decide)
  calc
    9^9 * (q+1)^9 = (9*(q+1))^9 := (mul_pow ..).symm
    _ ≤ (10*q)^9 := Nat.pow_le_pow_left (by omega) 9
    _ = 10^9*q^9 := mul_pow ..
    _ ≤ (9^9*10)*q^9 := Nat.mul_le_mul_right _ (by decide)
    _ = 9^9*(10*q^9) := mul_assoc ..

/-- The only possible exceptions to the digit bound have every digit equal to nine.
It suffices to remember their divisibility by nine. -/
private theorem digit_bound (n : ℕ) (hn : 2 ≤ n) :
    10^(S n) ≤ n^9 ∨ (9 ∣ n ∧ 10^(S n) ≤ (n+1)^9) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 10
    · rw [S_digit small]
      interval_cases n <;> decide
    let q := n / 10
    let r := n % 10
    have hr : r < 10 := by unfold r; omega
    have eq : n = q*10 + r := by unfold q r; omega
    have dig : S n = S q + r := by
      conv => lhs; rw [eq]
      exact (S_append (a := q) (b := r) (k := 1) hr).trans (by rw [S_digit hr])
    rw [dig, pow_add]
    have er : 10^r ≤ (10 : ℕ)^9 := Nat.pow_le_pow_right (by decide) (by omega)
    by_cases hq : q = 1
    · left
      rw [hq, S_digit (d := 1) (by decide)]
      by_cases he : r = 9
      · rw [he]
        exact (show 10^1 * (10:ℕ)^9 ≤ 19^9 by decide).trans
          (Nat.pow_le_pow_left (by omega) _)
      calc
        10^1 * 10^r ≤ 10^1 * (10:ℕ)^8 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = (10:ℕ)^9 := by decide
        _ ≤ n^9 := Nat.pow_le_pow_left (by omega) _
    rcases ih q (by unfold q; omega) (by unfold q; omega) with good | ⟨bad, est⟩
    · left
      calc
        10^S q * 10^r ≤ q^9*10^9 := Nat.mul_le_mul good er
        _ = (q*10)^9 := (mul_pow ..).symm
        _ ≤ n^9 := Nat.pow_le_pow_left (by omega) _
    by_cases he : r = 9
    · right
      refine ⟨by omega, ?_⟩
      calc
        10^S q * 10^r ≤ (q+1)^9*10^9 := Nat.mul_le_mul est er
        _ = ((q+1)*10)^9 := (mul_pow ..).symm
        _ = (n+1)^9 := by rw [show (q+1)*10 = n+1 by omega]
    left
    calc
      10^S q * 10^r ≤ (10*q^9)*10^8 := Nat.mul_le_mul
        (est.trans (prefix_bound (by unfold q at *; omega)))
        (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (q*10)^9 := by rw [mul_pow]; ring
      _ ≤ n^9 := Nat.pow_le_pow_left (by omega) _

private theorem list_bound (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) :
    10^((l.map S).sum) ≤ l.prod^9 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p (by simp)
    have step : 10^S p ≤ p^9 := by
      rcases digit_bound p hp.two_le with h | ⟨h, _⟩
      · exact h
      rcases (Nat.dvd_prime hp).mp h with impossible | eq
      · contradiction
      · subst p; exact absurd hp (by decide)
    rw [List.map_cons, List.sum_cons, List.prod_cons, pow_add, mul_pow]
    exact Nat.mul_le_mul step (ih (fun p h ↦ hl p (by simp [h])))

theorem F_bound {a k : ℕ} (ha : 0 < a) (h : a < 10^k) : F a ≤ 9*k := by
  have est := list_bound a.primeFactorsList (fun _ hp ↦ Nat.prime_of_mem_primeFactorsList hp)
  rw [Nat.prod_primeFactorsList ha.ne'] at est
  have bound := est.trans (Nat.pow_le_pow_left h.le 9)
  rw [← pow_mul, Nat.mul_comm k 9] at bound
  exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 10)).mp bound

end Smith

-- ===== Aggregate =====

namespace Smith

private theorem factorial_weight (e : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (n.primeFactorsList.map e).sum) =
      (N.factorial.primeFactorsList.map e).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      ((Nat.perm_primeFactorsList_mul (Nat.succ_ne_zero N)
        (Nat.factorial_ne_zero N)).map e).sum_eq,
      List.map_append, List.sum_append, add_comm]

private theorem list_weight (e : ℕ → ℝ) (t : Finset ℕ) (l : List ℕ)
    (hl : ∀ p ∈ l, p ∈ t) :
    (l.map e).sum = ∑ p ∈ t, (l.count p : ℝ) * e p := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hl a (by simp)
    rw [List.map_cons, List.sum_cons, ih (fun p hp => hl p (by simp [hp])), add_comm]
    simp only [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]

private theorem factorial_weight_bound (N p : ℕ) (hp : p.Prime) :
    (N.factorial.factorization p : ℝ) * (p : ℝ) ≤ 2 * (N : ℝ) := by
  have hmul := Nat.mul_le_mul_right (p-1) (Nat.factorization_factorial_le_div_pred hp N)
  have h := hmul.trans (Nat.div_mul_le_self N (p-1))
  have h' : N.factorial.factorization p * p ≤ 2 * N := by
    calc
      _ ≤ N.factorial.factorization p * (2 * (p-1)) :=
        Nat.mul_le_mul_left _ (by have := hp.two_le; omega)
      _ = 2 * (N.factorial.factorization p * (p-1)) := by ring
      _ ≤ 2 * N := Nat.mul_le_mul_left _ h
  exact_mod_cast h'

/-- Summing the weights of prime factors with multiplicity over a whole interval
reduces to the valuations of a factorial. -/
theorem aggregate (e : ℕ → ℝ) (he : ∀ p, 0 ≤ e p) (N : ℕ) :
    (∑ n ∈ Finset.range N, (n.primeFactorsList.map e).sum) ≤
      2 * (N : ℝ) * (∑ p ∈ Finset.Icc 2 N, e p / (p : ℝ)) := by
  calc
    _ ≤ ∑ n ∈ Finset.range (N + 1), (n.primeFactorsList.map e).sum := by
      rw [Finset.sum_range_succ]
      apply le_add_of_nonneg_right
      apply List.sum_nonneg
      intro x hx
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      exact he p
    _ = ∑ p ∈ N.factorial.primeFactorsList.toFinset,
        (N.factorial.factorization p : ℝ) * e p := by
      rw [factorial_weight, list_weight e N.factorial.primeFactorsList.toFinset _
        (fun _ hp => List.mem_toFinset.mpr hp)]
      simp only [Nat.primeFactorsList_count_eq]
    _ ≤ ∑ p ∈ N.factorial.primeFactorsList.toFinset,
        2 * (N : ℝ) * (e p / (p : ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have prime := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hp)
      rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast prime.pos : 0 < (p : ℝ)),
        mul_right_comm]
      exact mul_le_mul_of_nonneg_right (factorial_weight_bound N p prime) (he p)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        have hm := List.mem_toFinset.mp hp
        have prime := Nat.prime_of_mem_primeFactorsList hm
        exact Finset.mem_Icc.mpr ⟨prime.two_le,
          prime.dvd_factorial.mp (Nat.dvd_of_mem_primeFactorsList hm)⟩
      · intro p _ _
        have := he p
        positivity

end Smith

-- ===== Power =====

namespace Smith

def Powerful (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n

theorem square_powerful (m : ℕ) : Powerful (m^2) := by
  intro p hp h
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

theorem other_powerful (m : ℕ) (hm : 0 < m) :
    Powerful (27*m^2) ∧ ¬ IsSquare (27*m^2) := by
  constructor
  · intro p hp h
    rcases hp.dvd_mul.mp h with h | h
    · have h3 : p ∣ 3 := hp.dvd_of_dvd_pow (n := 3) (show p ∣ (3:ℕ)^3 from h)
      have he := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3
      have : p = 3 := he.resolve_left hp.ne_one
      subst p
      exact dvd_mul_of_dvd_left (by decide : (3:ℕ)^2 ∣ 27) _
    · exact dvd_mul_of_dvd_right (square_powerful m p hp h) _
  · rintro ⟨k, hk⟩
    rw [← sq] at hk
    have h := congrArg (fun n : ℕ => n.factorization 3) hk
    have h27 : Nat.factorization 27 3 = 3 := by
      rw [show (27 : ℕ) = 3^3 by decide, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul, (by decide : Nat.Prime 3).factorization_self]
    change (27*m^2).factorization 3 = (k^2).factorization 3 at h
    rw [Nat.factorization_mul (by decide) (pow_ne_zero 2 hm.ne'), Finsupp.add_apply, h27,
        Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul] at h
    omega

theorem both_composite (m : ℕ) (hm : 1 < m) :
    ¬ Nat.Prime (m^2) ∧ ¬ Nat.Prime (27*m^2) := by
  have h : m < m^2 := by nlinarith
  constructor
  · intro hp
    have hd : m ∣ m^2 := by rw [sq]; exact dvd_mul_right _ _
    exact (ne_of_lt h) (((Nat.dvd_prime hp).mp hd).resolve_left (ne_of_gt hm))
  · intro hp
    have hd : 27 ∣ 27*m^2 := dvd_mul_right _ _
    have := ((Nat.dvd_prime hp).mp hd).resolve_left (by decide)
    omega

end Smith

-- ===== Shift =====

namespace Smith

theorem shift {a : ℕ} (ha : 0 < a) (h : F a ≤ S a) (hmod : S a % 14 = F a % 14) :
    ∃ j : ℕ, F (a * 10^(2*j)) = S (a * 10^(2*j)) := by
  refine ⟨(S a - F a) / 14, ?_⟩
  rw [F_mul ha (by positivity), F_pow (by decide : 0 < 10), F_ten, S_ten]
  omega

theorem F_101 : F 101 = 2 := by
  rw [F_prime (by decide : Nat.Prime 101), S_rec 101]
  norm_num
  rw [S_rec 10]
  norm_num
  rw [S_rec 1]
  norm_num

theorem correct {D t k m i : ℕ} (hd : 0 < D) (ht : 0 < t)
    (hk : 0 < k) (hcost : F D + 2 * F t ≤ 2*k)
    (hm : F m ≤ 45000*k+k)
    (hs : 90008*k ≤ S (D * t^2 * (101^k * m)^2))
    (hi : i = (2 * (2*k + F m)) % 14)
    (hres : S (D * t^2 * (101^k * m)^2) % 14 =
      (F D + 2 * F t + i) % 14) :
    ∃ x : ℕ, k < x ∧ F (D*x^2) = S (D*x^2) := by
  have hmp : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hs
    omega
  have hf : F (D * t^2 * (101^k * m)^2) =
      F D + 2 * F t + 2 * (2*k + F m) := by
    rw [F_mul (by positivity) (by positivity), F_mul hd (by positivity), F_pow ht,
      F_pow (by positivity), F_mul (by positivity) hmp,
      F_pow (by decide : 0 < 101), F_101]
    ring
  obtain ⟨j, hj⟩ := shift (a := D * t^2 * (101^k * m)^2) (by positivity)
    (by omega) (by rw [hres, hf, hi, Nat.add_mod_mod])
  refine ⟨t * (101^k * m) * 10^j, ?_, ?_⟩
  · have hk' : k < 101^k := Nat.lt_pow_self (by decide : 1 < 101)
    exact hk'.trans_le ((Nat.le_mul_of_pos_right _ hmp).trans
      ((Nat.le_mul_of_pos_left _ ht).trans (Nat.le_mul_of_pos_right _ (by positivity))))
  · rw [show D * (t * (101^k * m) * 10^j)^2 =
      D * t^2 * (101^k * m)^2 * 10^(2*j) by ring]
    exact hj

end Smith


-- ===== Intersect =====

namespace Smith

open Filter Finset

theorem inter {R : ℕ → ℕ} {f g : ℕ → ℕ → Prop} {h : Fin 14 → ℕ → ℕ → Prop}
    [∀ k, DecidablePred (f k)] [∀ k, DecidablePred (g k)] [∀ i k, DecidablePred (h i k)]
    (hf : Filter.Tendsto (fun k : ℕ => (((Finset.range (R k)).filter (f k)).card : ℝ) / (R k : ℝ)) Filter.atTop (nhds ((1:ℝ)/14^14)))
    (hg : Filter.Tendsto (fun k : ℕ => (((Finset.range (R k)).filter (g k)).card : ℝ) / (R k : ℝ)) Filter.atTop (nhds 0))
    (hh : ∀ i, Filter.Tendsto (fun k : ℕ => (((Finset.range (R k)).filter (h i k)).card : ℝ) / (R k : ℝ)) Filter.atTop (nhds 0)) :
    ∀ᶠ k in Filter.atTop, ∃ m, f k m ∧ ¬ g k m ∧ ∀ i, ¬ h i k m := by
  have ht : Tendsto (fun k => ∑ i, (((range (R k)).filter (h i k)).card : ℝ) / (R k : ℝ))
      atTop (nhds (∑ _i : Fin 14, (0 : ℝ))) :=
    tendsto_finsetSum _ (fun i _ => hh i)
  have lt : (0 : ℝ) + (∑ _i : Fin 14, (0 : ℝ)) < 1 / 14^14 := by simp
  filter_upwards [(hg.add ht).eventually_lt hf lt] with k hk
  by_contra! hn
  let S := range (R k)
  let H := fun i => S.filter (h i k)
  have sub : S.filter (f k) ⊆ (S.filter (g k) ∪ univ.biUnion H) := by
    intro m hm
    obtain ⟨ms, mf⟩ := mem_filter.mp hm
    apply mem_union.mpr
    by_cases mg : g k m
    · exact Or.inl (mem_filter.mpr ⟨ms, mg⟩)
    obtain ⟨i, mi⟩ := hn m mf mg
    exact Or.inr (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨ms, mi⟩⟩)
  have bound : (S.filter (f k)).card ≤ (S.filter (g k)).card + ∑ i, (H i).card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le) _))
  have br : ((S.filter (f k)).card : ℝ) ≤ ((S.filter (g k)).card : ℝ) + ∑ i, ((H i).card : ℝ) := by
    exact_mod_cast bound
  change ((S.filter (g k)).card : ℝ) / (R k : ℝ) + (∑ i, ((H i).card : ℝ) / (R k : ℝ)) <
    ((S.filter (f k)).card : ℝ) / (R k : ℝ) at hk
  rw [← Finset.sum_div, ← add_div] at hk
  exact (not_le.mpr hk) (div_le_div_of_nonneg_right br (Nat.cast_nonneg _))

end Smith


-- ===== Combine =====

open Filter

namespace Smith

/-- The decimal-modulus offsets assigned to fourteen different multipliers. -/
def target (D : ℕ) (t : Fin 14 → ℕ) (i : Fin 14) : ℕ :=
  (F D + 2 * F (t i) + i.val) % 14

theorem combine (D : ℕ) (hd : 0 < D)
    (t : Fin 14 → ℕ) (ht : ∀ i, (t i).Prime)
    (hj : Tendsto (fun k : ℕ =>
       (((Finset.range (10^(10000*k))).filter (fun m =>
          ∀ i, S (D * t i ^ 2 * (101^k * m)^2) % 14 = target D t i)).card : ℝ)
         / ((10:ℝ)^(10000*k))) atTop (nhds ((1:ℝ)/14^14)))
    (hg : Tendsto (fun k : ℕ =>
       (((Finset.range (10^(10000*k))).filter (fun m =>
           45000*k+k < F m)).card : ℝ) / ((10:ℝ)^(10000*k))) atTop (nhds 0))
    (hh : ∀ i, Tendsto (fun k : ℕ =>
       (((Finset.range (10^(10000*k))).filter (fun m =>
          S (D * t i ^ 2 * (101^k * m)^2) < 90008*k)).card : ℝ)
          / ((10:ℝ)^(10000*k))) atTop (nhds 0)) :
    ∀ M : ℕ, ∃ x : ℕ, M < x ∧ F (D*x^2) = S (D*x^2) := by
  let f := fun k m : ℕ => ∀ i, S (D * t i ^ 2 * (101^k * m)^2) % 14 = target D t i
  let g := fun k m : ℕ => 45000*k+k < F m
  let h := fun (i : Fin 14) (k m : ℕ) => S (D * t i ^ 2 * (101^k * m)^2) < 90008*k
  have he := inter (R := fun k : ℕ => 10^(10000*k)) (f := f) (g := g) (h := h)
    (by simpa [f] using hj) (by simpa [g] using hg) (by simpa [h] using hh)
  intro M
  have hev : ∀ᶠ k : ℕ in atTop, ∀ i, F D + 2 * F (t i) ≤ k :=
    eventually_all.mpr (fun _ => eventually_ge_atTop _)
  obtain ⟨k, ⟨m, hf, hg', hh'⟩, hcost, hk⟩ :=
    (he.and (hev.and (eventually_gt_atTop M))).exists
  let i : Fin 14 := ⟨(2 * (2*k + F m)) % 14, Nat.mod_lt _ (by decide)⟩
  obtain ⟨x, hx, heq⟩ := correct (i := i.val) hd (ht i).pos (k := k) (by omega)
      ((hcost i).trans (by omega)) (le_of_not_gt hg') (le_of_not_gt (hh' i)) rfl (hf i)
  exact ⟨x, hk.trans hx, heq⟩

end Smith

-- ===== Families =====

namespace Smith

def SmithNumber (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime ∧ F n = S n

theorem families (h : ∀ D : ℕ, D = 1 ∨ D = 27 → ∀ M : ℕ, ∃ x : ℕ, M < x ∧ F (D*x^2) = S (D*x^2)) :
    Set.Infinite {n : ℕ | SmithNumber n ∧ Powerful n ∧ IsSquare n} ∧
    Set.Infinite {n : ℕ | SmithNumber n ∧ Powerful n ∧ ¬ IsSquare n} := by
  constructor
  · intro fin
    obtain ⟨M, hM⟩ := fin.bddAbove
    obtain ⟨x, hx, eq⟩ := h 1 (Or.inl rfl) (M+1)
    rw [one_mul] at eq
    have hxx : x < x^2 := by nlinarith
    have hmem : SmithNumber (x^2) ∧ Powerful (x^2) ∧ IsSquare (x^2) :=
      ⟨⟨by omega, (both_composite x (by omega)).1, eq⟩, square_powerful x, x, sq x⟩
    exact (not_le.mpr (show M < x^2 by omega)) (hM (a := x^2) hmem)
  · intro fin
    obtain ⟨M, hM⟩ := fin.bddAbove
    obtain ⟨x, hx, eq⟩ := h 27 (Or.inr rfl) (M+1)
    have hxx : x < x^2 := by nlinarith
    have hmem : SmithNumber (27*x^2) ∧ Powerful (27*x^2) ∧ ¬ IsSquare (27*x^2) :=
      ⟨⟨by omega, (both_composite x (by omega)).2, eq⟩, other_powerful x (by omega)⟩
    exact (not_le.mpr (show M < 27*x^2 by omega)) (hM (a := 27*x^2) hmem)

theorem multipliers : ∃ t : Fin 14 → ℕ, (∀ i, (t i).Prime) ∧ (∀ i, 5 < t i) ∧ Function.Injective t := by
  refine ⟨![7,11,13,17,19,23,29,31,37,41,43,47,53,59], ?_, ?_, ?_⟩
  · decide
  · decide
  · unfold Function.Injective
    decide

end Smith


-- ===== Examples =====

namespace Smith

theorem square_digits : S 68644 = 28 ∧ F 68644 = 14 := by
  constructor
  · norm_num [show S 68644 = _ from S_rec 68644, S_rec 6864, S_rec 686, S_rec 68, S_rec 6]
  · rw [show 68644 = (2*131)^2 by decide, F_pow (by decide : 0 < 2*131),
        F_mul (by decide : 0 < 2) (by decide : 0 < 131),
        F_prime (by decide : Nat.Prime 2), F_prime (by decide : Nat.Prime 131)]
    norm_num [S_rec 2, S_rec 131, S_rec 13, S_rec 1]

theorem nonsquare_digits : S 275427 = 27 ∧ F 275427 = 13 := by
  constructor
  · norm_num [S_rec 275427, S_rec 27542, S_rec 2754, S_rec 275, S_rec 27, S_rec 2]
  · rw [show 275427 = 3^3*101^2 by decide, F_mul (by decide : 0 < 3^3) (by decide : 0 < 101^2),
        F_pow (by decide : 0 < 3), F_pow (by decide : 0 < 101),
        F_prime (by decide : Nat.Prime 3), F_101]
    norm_num [S_rec 3]

theorem examples :
    (SmithNumber 6864400 ∧ Powerful 6864400 ∧ IsSquare 6864400) ∧
    (SmithNumber 27542700 ∧ Powerful 27542700 ∧ ¬ IsSquare 27542700) := by
  have step (n : ℕ) (hn : 0<n) (h : S n = F n + 14) : F (n * 10^2) = S (n * 10^2) := by
    rw [F_mul hn (by decide), F_pow (by decide : 0 < 10), F_ten, S_ten, h]
  constructor
  · rw [show 6864400 = 2620^2 by decide]
    refine ⟨⟨by decide, (both_composite 2620 (by decide)).1, ?_⟩, square_powerful 2620,
           2620, sq 2620⟩
    exact step 68644 (by decide) (by rw [square_digits.1, square_digits.2])
  · rw [show 27542700 = 27*1010^2 by decide]
    refine ⟨⟨by decide, (both_composite 1010 (by decide)).2, ?_⟩, other_powerful 1010 (by decide)⟩
    exact step 275427 (by decide) (by rw [nonsquare_digits.1, nonsquare_digits.2])

theorem form_infinite {D : ℕ} (hd : D = 1 ∨ D = 27)
    (h : ∀ M : ℕ, ∃ x : ℕ, M < x ∧ F (D*x^2) = S (D*x^2)) :
    Set.Infinite {n : ℕ | SmithNumber n ∧ ∃ x : ℕ, 0 < x ∧ n = D*x^2} := by
  intro hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  obtain ⟨x, hx, heq⟩ := h (M+1)
  have hx1 : 1 < x := by omega
  have hsq : x < x^2 := by nlinarith
  have hc : ¬ (D*x^2).Prime := by
    rcases hd with rfl|rfl
    · simpa using (both_composite x hx1).1
    · exact (both_composite x hx1).2
  have hxD : x^2 ≤ D*x^2 := Nat.le_mul_of_pos_left _ (by omega)
  exact (not_le.mpr (show M < D*x^2 by omega))
    (hM (a:=D*x^2) ⟨⟨by omega,hc,heq⟩,x,by omega,rfl⟩)

end Smith

-- ===== Moment =====

namespace Smith

open Finset

private lemma decimal_blocks (m : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ range (m * 10), f a) =
      ∑ n ∈ range m, ∑ r ∈ range 10, f (n * 10 + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ _ m, ih]

private lemma next_digit (n r k : ℕ) (hr : r < 10) :
    2 * (S (n * 10 + r) : ℝ) - 9 * ((k+1 : ℕ) : ℝ) =
      (2 * (S n : ℝ) - 9 * (k : ℝ)) + (2 * (r : ℝ) - 9) := by
  rw [S_rec (n * 10 + r), show (n * 10 + r) % 10 = r by omega,
      show (n * 10 + r) / 10 = n by omega]
  push_cast
  ring

private lemma digit_two (x : ℝ) :
    (∑ r ∈ range 10, (x + (2 * (r : ℝ) - 9)) ^ 2) = 10 * x^2 + 330 := by
  norm_num [sum_range_succ]
  ring

private lemma digit_four (x : ℝ) :
    (∑ r ∈ range 10, (x + (2 * (r : ℝ) - 9)) ^ 4) =
      10 * x^4 + 1980 * x^2 + 19338 := by
  norm_num [sum_range_succ]
  ring

private lemma moment_step (k d : ℕ) :
    (∑ n ∈ range (10^(k+1)), (2 * (S n : ℝ) - 9 * ((k+1 : ℕ) : ℝ)) ^ d) =
      ∑ n ∈ range (10^k), ∑ r ∈ range 10,
        ((2 * (S n : ℝ) - 9 * (k : ℝ)) + (2 * (r : ℝ) - 9)) ^ d := by
  rw [pow_succ, decimal_blocks]
  refine sum_congr rfl (fun n _ => sum_congr rfl (fun r hr => ?_))
  rw [next_digit n r k (mem_range.mp hr)]

private theorem moment_two (k : ℕ) :
    (∑ n ∈ range (10^k), (2 * (S n : ℝ) - 9 * (k : ℝ)) ^ 2) =
      33 * (k : ℝ) * (10 : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [moment_step]
    simp only [digit_two, sum_add_distrib, ← mul_sum, ih, sum_const, card_range, nsmul_eq_mul]
    push_cast
    rw [pow_succ (10 : ℝ) k]
    ring

/-- Fourth moment for twice the centred decimal digit sum. -/
theorem moment_four (k : ℕ) :
    (∑ n ∈ range (10^k), (2 * (S n : ℝ) - 9 * (k : ℝ)) ^ 4) ≤
      10000 * (k : ℝ)^2 * (10 : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [moment_step]
    simp only [digit_four, sum_add_distrib, ← mul_sum, moment_two, sum_const, card_range,
      nsmul_eq_mul]
    push_cast
    rw [pow_succ (10 : ℝ) k]
    have h : 0 ≤ (k : ℝ) * (10 : ℝ)^k := by positivity
    have h' : 0 ≤ (10 : ℝ)^k := by positivity
    linarith only [ih, h, h']

end Smith

-- ===== Excess =====

open Filter Topology

namespace Smith

/-- The positive excess over the linear digit-sum threshold. -/
noncomputable def excess (n : ℕ) : ℝ := max 0 ((S n : ℝ) - (4.5 + 1/20000 : ℝ) * (Nat.log 10 n : ℝ))

private theorem excess_bound_real (k x : ℝ) (hk : 200000 ≤ k) :
    max 0 (x - (4.5 + 1/20000 : ℝ) * k) ≤
      20000^3 / k^3 * (2*x-9*(k+1))^4 := by
  have kpos : 0 < k := by linarith
  apply max_le
  · positivity
  by_cases h : x - (4.5 + 1/20000 : ℝ) * k ≤ 0
  · exact h.trans (by positivity)
  have hpos : 0 ≤ 2*x-9*(k+1) := by linarith
  have hbound : k^3 ≤ (20000*(2*x-9*(k+1)))^3 :=
    pow_le_pow_left₀ kpos.le (by linarith) 3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2*x-9*(k+1)) * (20000*(2*x-9*(k+1)))^3 :=
      mul_le_mul (by linarith) hbound (by positivity) hpos
    _ = _ := by ring

private theorem excess_bound (k n : ℕ) (hk : 200000 ≤ k)
    (hn : n ∈ Finset.Ico (10^k) (10^(k+1))) :
    excess n / (n:ℝ) ≤
      (20000^3 / (k:ℝ)^3 / (10:ℝ)^k) * (2 * (S n : ℝ) - 9 * ((k+1 : ℕ) : ℝ)) ^ 4 := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hn
  have heq : Nat.log 10 n = k := Nat.log_eq_of_pow_le_of_lt_pow hl hu
  have hpow : (10:ℝ)^k ≤ (n:ℝ) := by exact_mod_cast hl
  unfold excess
  rw [heq, Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) (excess_bound_real k (S n) (by exact_mod_cast hk))
    (by positivity) hpow

private theorem excess_bound_sum
    (k : ℕ) (hk : 200000 ≤ k) :
    (∑ n ∈ Finset.Ico (10^k) (10^(k+1)), excess n / (n : ℝ)) ≤
      (20000^3 * 10000 * 4 * 10 : ℝ) / (k : ℝ) := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have kp : 0 < (k : ℝ) := by linarith
  have sq : ((k : ℝ)+1)^2 ≤ 4 * (k : ℝ)^2 := by
    calc
      _ ≤ (2 * (k : ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  calc
    _ ≤ ∑ n ∈ Finset.Ico (10^k) (10^(k+1)),
        (20000^3 / (k:ℝ)^3 / (10:ℝ)^k) * (2 * (S n : ℝ) - 9 * ((k+1 : ℕ) : ℝ)) ^ 4 :=
          Finset.sum_le_sum fun n hn => excess_bound k n hk hn
    _ ≤ (20000^3 / (k:ℝ)^3 / (10:ℝ)^k) * (10000 * ((k+1 : ℕ) : ℝ)^2 * (10:ℝ)^(k+1)) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (moment_four (k+1))
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun n hn => Finset.mem_range.mpr (Finset.mem_Ico.mp hn).2
      · intro n _ _
        positivity
    _ ≤ (20000^3 / (k:ℝ)^3 / (10:ℝ)^k) * (10000 * (4 * (k : ℝ)^2) * (10:ℝ)^(k+1)) := by
      rw [Nat.cast_add, Nat.cast_one]
      gcongr
    _ = _ := by
      rw [pow_succ]
      field_simp
      ring

theorem excess_avg :
    Tendsto (fun k : ℕ => (∑ n ∈ Finset.Ico (10^k) (10^(k+1)), excess n / (n : ℝ)))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => (20000^3 * 10000 * 4 * 10 : ℝ) / (k : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ ht
  · exact Eventually.of_forall fun k => Finset.sum_nonneg fun n _ =>
      div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)
  · exact (eventually_ge_atTop 200000).mono fun k hk => excess_bound_sum k hk

end Smith

-- ===== FactorTail =====

namespace Smith
open Finset Filter

private theorem log_sum_prod (l : List ℕ) (hl : ∀ p ∈ l, p ≠ 0) :
    10^(l.map (Nat.log 10)).sum ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 10 (hl p (by simp)))
      (ih (fun q h => hl q (by simp [h])))

private theorem F_major (e : ℕ → ℝ)
    (he : ∀ p, (S p : ℝ) ≤ (4.5 + 1/20000 : ℝ) * (Nat.log 10 p : ℝ) + e p)
    (l : List ℕ) :
    ((l.map S).sum : ℝ) ≤ (4.5 + 1/20000 : ℝ) * ((l.map (Nat.log 10)).sum : ℝ) +
      (l.map e).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith [he p]

private theorem map_nonneg (e : ℕ → ℝ) (he : ∀ p, 0 ≤ e p) (l : List ℕ) :
    0 ≤ (l.map e).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (he p) ih

private theorem F_tail_count (e : ℕ → ℝ)
    (he : ∀ p, (S p : ℝ) ≤ (4.5 + 1/20000 : ℝ) * (Nat.log 10 p : ℝ) + e p)
    (hne : ∀ p, 0 ≤ e p) (k : ℕ) :
    (((range (10^(10000*k))).filter (fun m => 45000*k+k < F m)).card : ℝ) * (k:ℝ) / 2 ≤
      ∑ n ∈ range (10^(10000*k)), (n.primeFactorsList.map e).sum := by
  let T := (range (10^(10000*k))).filter (fun m => 45000*k+k < F m)
  calc
    _ = ∑ _m ∈ T, (k:ℝ)/2 := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
    _ ≤ ∑ m ∈ T, (m.primeFactorsList.map e).sum := by
      apply sum_le_sum
      intro m hm
      obtain ⟨h, hF⟩ := mem_filter.mp hm
      have hmpos : m ≠ 0 := by
        intro hz
        simp [hz, F] at hF
      have hlog : (m.primeFactorsList.map (Nat.log 10)).sum ≤ 10000*k := by
        have b := log_sum_prod m.primeFactorsList
          (fun _ hx => (Nat.pos_of_mem_primeFactorsList hx).ne')
        rw [Nat.prod_primeFactorsList hmpos] at b
        exact (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 10)).mp
          (b.trans (mem_range.mp h).le)
      have hf : (45000:ℝ)*k+k < ((m.primeFactorsList.map S).sum : ℝ) := by
        unfold F at hF
        exact_mod_cast hF
      have hl : ((m.primeFactorsList.map (Nat.log 10)).sum : ℝ) ≤ (10000:ℝ)*k := by
        exact_mod_cast hlog
      linarith [F_major e he m.primeFactorsList]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun m _ _ => map_nonneg e hne m.primeFactorsList)

private theorem decades (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range k, ∑ n ∈ Ico (10^i) (10^(i+1)), f n) = ∑ n ∈ Ico 1 (10^k), f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    apply sum_Ico_consecutive
    · exact Nat.one_le_pow _ _ (by decide)
    · exact Nat.pow_le_pow_right (by decide) (by omega)

theorem F_sparse_aux (e : ℕ → ℝ)
    (he : ∀ p, (S p : ℝ) ≤ (4.5 + 1/20000 : ℝ) * (Nat.log 10 p : ℝ) + e p)
    (hne : ∀ p, 0 ≤ e p)
    (agg : ∀ N : ℕ, (∑ n ∈ Finset.range N, (n.primeFactorsList.map e).sum) ≤
      2 * (N:ℝ) * (∑ p ∈ Finset.Icc 2 N, e p / (p:ℝ)))
    (avg : Tendsto (fun k : ℕ => (∑ n ∈ Finset.Ico (10^k) (10^(k+1)),
      e n / (n : ℝ))) atTop (nhds 0)) :
    Tendsto (fun k : ℕ => (((Finset.range (10^(10000*k))).filter
      (fun m => 45000*k+k < F m)).card : ℝ) / (10:ℝ)^(10000*k)) atTop (nhds 0) := by
  have t : Tendsto (fun k : ℕ => 10000*k+1) atTop atTop := by
    exact tendsto_atTop_mono (f := fun k : ℕ => k) (fun k => by omega) tendsto_id
  have lim := (avg.cesaro.comp t).const_mul (40004:ℝ)
  rw [mul_zero] at lim
  refine squeeze_zero' (Eventually.of_forall (fun k => by positivity)) ?_ lim
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Function.comp_apply]
  rw [decades (fun n => e n / (n : ℝ))]
  let N : ℕ := 10^(10000*k)
  let T := (range N).filter (fun m => 45000*k+k < F m)
  let A : ℝ := ∑ n ∈ Ico 1 (10^(10000*k+1)), e n / (n : ℝ)
  have b : (∑ p ∈ Icc 2 N, e p / (p:ℝ)) ≤ A := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp2, hpN⟩ := mem_Icc.mp hp
      exact mem_Ico.mpr ⟨by omega, lt_of_le_of_lt hpN
        (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 10) (Nat.lt_succ_self _))⟩
    · exact fun p _ _ => div_nonneg (hne p) (Nat.cast_nonneg _)
  have h : (T.card : ℝ) * (k:ℝ) / 2 ≤ 2 * (N:ℝ) * A :=
    (F_tail_count e he hne k).trans ((agg N).trans
      (mul_le_mul_of_nonneg_left b (by positivity)))
  have hN : 0 < (N:ℝ) := by unfold N; positivity
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hK : (0:ℝ) < 10000*k+1 := by positivity
  rw [show (10 : ℝ)^(10000*k) = (N : ℝ) by unfold N; norm_cast]
  change (T.card : ℝ) / (N:ℝ) ≤ 40004 * (((10000*k+1 : ℕ) : ℝ)⁻¹ * A)
  push_cast
  rw [inv_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ hN hK]
  linarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α := ℝ) T.card)]

end Smith


-- ===== FactorSparse =====

namespace Smith
open Filter

theorem F_sparse : Tendsto (fun k : ℕ => (((Finset.range (10^(10000*k))).filter
    (fun m => 45000*k+k < F m)).card : ℝ) / (10:ℝ)^(10000*k)) atTop (nhds 0) := by
  have hn : ∀ p, 0 ≤ excess p := fun p => le_max_left _ _
  apply F_sparse_aux excess _ hn (aggregate excess hn) excess_avg
  intro p
  exact sub_le_iff_le_add'.mp (le_max_right _ _)

end Smith


-- ===== JointParams =====
namespace Smith
open Filter
namespace J
def A (k : ℕ) := 101^(2*k)
def N (k : ℕ) := 10^(10000*k)
def R (k : ℕ) := 10^(9900*k)
def B (k : ℕ) := 10^(6000*k)
def G (k : ℕ) := 10^k
def L (k : ℕ) := 10^(1000*k)
def K (s : ℕ) := 10^s
def W (s k : ℕ) := 10^(3900*k-s)
def V (s k : ℕ) := B k * W s k
def q (s k : ℕ) := 100*k + Nat.log 10 (A k) + 2*s
def Q (s k : ℕ) := 10^(q s k)
def U (s k : ℕ) := Q s k * W s k
def P (h k : ℕ) := 2*A k*h
def C (b s k : ℕ) := 2*A k*b*K s
def D (h b s k : ℕ) := C b s k*h
end J
end Smith

-- ===== JointRate =====

namespace Smith.J
open Filter Topology

private theorem rateAux (a b l g q u n : ℝ) (ha : 0 < a) (hl : 0 < l)
    (hn : 0 < n) (hg : 0 < g) (hu : 0 < u)
    (h₁ : b*l*g ≤ n) (h₂ : (q*g*g)^2 ≤ l) (h₃ : a*l*(q*g*g)^2 ≤ u) :
    2*b*l/n + 3*(100/g + 100*q*g*Real.sqrt (1/l + 2*a*l/u)) ≤ 902/g := by
  have h₄ : (q*g*g*Real.sqrt (1/l + 2*a*l/u))^2 ≤ 3 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, ← mul_div_assoc, ← mul_div_assoc]
    have hl' : (q*g*g)^2 * 1 / l ≤ 1 := by rw [div_le_iff₀ hl]; simpa using h₂
    have hu' : (q*g*g)^2 * (2*a*l) / u ≤ 2 := by rw [div_le_iff₀ hu]; linarith
    linarith
  have h₅ : q*g*g*Real.sqrt (1/l + 2*a*l/u) ≤ 2 := by nlinarith
  have h₆ : 2*b*l/n*g ≤ 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ hn]; linarith
  rw [le_div_iff₀ hg, add_mul, mul_assoc 3, add_mul, div_mul_cancel₀ _ hg.ne']
  linarith

theorem growK : Tendsto K atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (10:ℕ))

theorem growN : Tendsto N atTop atTop := by
  refine tendsto_atTop_mono (f := K) ?_ growK
  intro k
  exact Nat.pow_le_pow_right (by decide : 0 < 10) (show k ≤ 10000*k by omega)

theorem growq (s : ℕ) : Tendsto (q s) atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro k
  simp only [id, q]
  omega

private theorem g_limit (c : ℝ) : Tendsto (fun k => c/(G k : ℝ)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_natCast_atTop_atTop.comp growK

theorem vanR : Tendsto (fun k => (R k : ℝ) / N k) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (g_limit 1)
    (fun k => by positivity) ?_
  intro k
  have hk : R k * G k ≤ N k := by
    unfold R G N
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [div_le_div_iff₀ (by unfold N; positivity) (by unfold G; positivity), one_mul]
  exact_mod_cast hk

private theorem paramAux (k s : ℕ) (hs : s ≤ k) :
    B k * L k * G k ≤ N k ∧ (Q s k * G k * G k)^2 ≤ L k ∧
      A k * L k * (Q s k * G k * G k)^2 ≤ U s k := by
  have ha : A k ≤ 10^(5*k) := by
    unfold A
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) k
  have hal : Nat.log 10 (A k) ≤ 5*k := by
    have h := Nat.pow_log_le_self 10 (show A k ≠ 0 by unfold A; positivity)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp (h.trans ha)
  have hq : q s k ≤ 107*k := by unfold q; omega
  constructor
  · unfold B L G N
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · unfold Q G L
    rw [← pow_add, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)) ?_
    unfold U Q W G L
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rate (s : ℕ) :
    Tendsto (fun k => 2*(B k:ℝ)*L k/N k + 3*(100/(G k:ℝ) +
      100*(Q s k:ℝ)*G k*Real.sqrt (1/(L k:ℝ)+(2*(A k:ℝ))*L k/U s k))) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (g_limit 902)
    (Eventually.of_forall fun k => by positivity) ?_
  filter_upwards [eventually_ge_atTop s] with k hk
  obtain ⟨h₁, h₂, h₃⟩ := paramAux k s hk
  apply rateAux
  · unfold A; positivity
  · unfold L; positivity
  · unfold N; positivity
  · unfold G; positivity
  · unfold U Q W; positivity
  · exact_mod_cast h₁
  · exact_mod_cast h₂
  · exact_mod_cast h₃

end Smith.J


-- ===== JointVdc =====
open Filter Topology ComplexConjugate Finset
namespace Smith
namespace Vdc

noncomputable def av (n : ℕ) (g : ℕ → ℂ) := (n : ℂ)⁻¹ * ∑ m ∈ range n, g m
noncomputable def energy (n : ℕ) (g : ℕ → ℂ) := (n : ℝ)⁻¹ * ∑ m ∈ range n, ‖g m‖ ^ 2

theorem bound (n d : ℕ) (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) :
    ‖av n (fun m => f (m + d)) - av n f‖ ≤ 2 * ((d : ℝ) / n) := by
  have help (j : ℕ) : ‖∑ m ∈ range d, f (j + m)‖ ≤ (d : ℝ) := by
    apply le_trans (norm_sum_le _ _)
    simpa using sum_le_sum (s := range d) (fun m _ => hf (j + m))
  have e : (∑ m ∈ range n, f (m + d)) - ∑ m ∈ range n, f m =
      (∑ m ∈ range d, f (n + m)) - ∑ m ∈ range d, f (0 + m) := by
    have h := sum_range_add f d n
    rw [Nat.add_comm d n, sum_range_add f n d] at h
    simp only [Nat.zero_add]
    simp_rw [Nat.add_comm _ d]
    linear_combination -h
  unfold av
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, e]
  calc
    _ ≤ (n : ℝ)⁻¹ * ((d : ℝ) + d) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (help _) (help _))) (by positivity)
    _ = _ := by ring

variable (N R : ℕ → ℕ) (f : ℕ → ℕ → ℂ)
    (hf : ∀ k m, ‖f k m‖ ≤ 1)
    (hr : Tendsto (fun k => (R k : ℝ) / N k) atTop (𝓝 0))
    (hc : ∀ b : ℕ, 0 < b → Tendsto (fun k => av (N k) (fun m =>
      f k m * conj (f k (m + b * R k)))) atTop (𝓝 0))

include hf hr in
theorem shift (i : ℕ) :
    Tendsto (fun k => av (N k) (fun m => f k (m + i * R k)) - av (N k) (f k)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun k => bound (N k) (i * R k) (f k) (hf k))
  simpa only [Nat.cast_mul, mul_div_assoc, mul_zero] using
    (hr.const_mul (i : ℝ)).const_mul (2 : ℝ)

theorem energy_le (n : ℕ) (g : ℕ → ℂ) (hg : ∀ m, ‖g m‖ ≤ 1) : energy n g ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn, energy]
  have h : ∑ m ∈ range n, ‖g m‖ ^ 2 ≤ (n : ℝ) := by
    have j (m : ℕ) : ‖g m‖ ^ 2 ≤ 1 := by nlinarith [hg m, norm_nonneg (g m)]
    simpa using sum_le_sum (s := range n) (fun m _ => j m)
  unfold energy
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq
    (inv_mul_cancel₀ (by exact_mod_cast hn))

theorem energy_add (n : ℕ) (u g : ℕ → ℂ) :
    energy n (fun m => u m + g m) = energy n u + energy n g +
      2 * (av n (fun m => u m * conj (g m))).re := by
  have h (m : ℕ) : ‖u m + g m‖ ^ 2 =
      ‖u m‖ ^ 2 + ‖g m‖ ^ 2 + 2 * (u m * conj (g m)).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  unfold energy av
  simp_rw [h, sum_add_distrib, ← mul_sum]
  rw [show (n : ℂ)⁻¹ = ((n : ℝ)⁻¹ : ℝ) by simp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum]
  ring

theorem mean_sq_le (n : ℕ) (u : ℕ → ℂ) : ‖av n u‖ ^ 2 ≤ energy n u := by
  unfold av energy
  rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  have h : ‖∑ m ∈ range n, u m‖ ^ 2 ≤ (n : ℝ) * ∑ m ∈ range n, ‖u m‖ ^ 2 := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
    simpa using sq_sum_le_card_mul_sum_sq (s := range n) (f := fun m => ‖u m‖)
  apply le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  exact le_of_eq (by field_simp)

noncomputable def block (H k m : ℕ) : ℂ := ∑ i ∈ range H, f k (m + i * R k)

include hf hr in
theorem avg_block (H : ℕ) :
    Tendsto (fun k => av (N k) (block R f H k) - H * av (N k) (f k)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (range H) (fun i _ => shift N R f hf hr i)
  suffices ∀ k, av (N k) (block R f H k) - H * av (N k) (f k) =
      ∑ i ∈ range H, (av (N k) (fun m => f k (m + i * R k)) - av (N k) (f k)) by
    simp_rw [this]
    simpa using h
  intro k
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  unfold block av
  rw [sum_comm (s := range (N k)), mul_sum]

include hf hr hc
theorem cross (H : ℕ) :
    Tendsto (fun k => av (N k) (fun m => block R f H k m * conj (f k (m + H * R k))))
      atTop (𝓝 0) := by
  have g (i : ℕ) (hi : i ∈ range H) :
      Tendsto (fun k => av (N k) (fun m => f k (m + i * R k) * conj (f k (m + H * R k))))
        atTop (𝓝 0) := by
    have hpos : 0 < H-i := Nat.sub_pos_of_lt (mem_range.mp hi)
    have hh := shift N R (fun k m => f k m * conj (f k (m + (H-i) * R k)))
      (by
        intro k m
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hf k _)).trans (hf k m)) hr i
    have he (m k : ℕ) : m + i * R k + (H-i) * R k = m + H * R k := by
      rw [add_assoc, ← add_mul, Nat.add_sub_of_le (Nat.le_of_lt (mem_range.mp hi))]
    simpa only [he, sub_add_cancel, zero_add] using hh.add (hc (H-i) hpos)
  have hh := tendsto_finsetSum (range H) g
  simp only [sum_const_zero] at hh
  convert hh using 1
  funext k
  unfold block av
  simp_rw [sum_mul]
  rw [sum_comm (s := range (N k)), mul_sum]

theorem ev_energy (H : ℕ) :
    ∀ᶠ k in atTop, energy (N k) (block R f H k) ≤ 2 * H := by
  induction H with
  | zero => exact Eventually.of_forall (by intro k; simp [energy, block])
  | succ H ih =>
    have h := (cross N R f hf hr hc H).norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 1/2 by simp))
    filter_upwards [ih, h] with k hk hck
    have e : block R f (H + 1) k = fun m => block R f H k m + f k (m + H * R k) := by
      funext m
      simp only [block, sum_range_succ]
    rw [e, energy_add, Nat.cast_succ]
    have hh := energy_le (N k) (fun m => f k (m + H * R k)) (fun m => hf k _)
    have hc' := Complex.re_le_norm (av (N k) (fun m =>
      block R f H k m * conj (f k (m + H * R k))))
    linarith

theorem single :
    Tendsto (fun k => av (N k) (f k)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨H, hH⟩ := exists_nat_gt (2 / (ε/2)^2)
  have hp : 0 < (H:ℝ) := lt_trans (by positivity) hH
  have h1 : 2 * (H:ℝ) < ((H:ℝ) * (ε/2))^2 := by
    have j := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity)).mp hH) hp
    nlinarith
  have h2 := (avg_block N R f hf hr H).norm.eventually
    (gt_mem_nhds (show ‖(0:ℂ)‖ < (H:ℝ) * (ε/2) by rw [norm_zero]; positivity))
  filter_upwards [ev_energy N R f hf hr hc H, h2] with k hk h
  simp only [dist_zero_right]
  have j := (mean_sq_le _ _).trans_lt (lt_of_le_of_lt hk h1)
  have l' := norm_sub_norm_le ((H:ℂ) * av (N k) (f k)) (av (N k) (block R f H k))
  rw [norm_sub_rev, norm_mul, Complex.norm_natCast] at l'
  apply lt_of_mul_lt_mul_left _ hp.le
  have h3 : ‖av (N k) (block R f H k)‖ < (H:ℝ) * (ε/2) := by
    exact lt_of_not_ge (fun hh => j.not_ge (pow_le_pow_left₀ (by positivity) hh 2))
  linarith

end Vdc
open Vdc

theorem vdc (f : ℕ → ℕ → ℂ) (N R : ℕ → ℕ) (hf : ∀ k m, ‖f k m‖ ≤ 1)
    (hN : Tendsto N atTop atTop) (hR : Tendsto (fun k => (R k : ℝ) / (N k : ℝ)) atTop (nhds 0))
    (hc : ∀ h b : ℕ, 0 < h → 0 < b → Tendsto (fun k => (N k : ℂ)⁻¹ * ∑ m ∈ Finset.range (N k),
      f k m * conj (f k (m+h)) * conj (f k (m+b*R k)) * f k (m+h+b*R k)) atTop (nhds 0)) :
    Tendsto (fun k => (N k : ℂ)⁻¹ * ∑ m ∈ Finset.range (N k), f k m) atTop (nhds 0) := by
  apply single N (fun _ => 1) f hf
  · simp only [Nat.cast_one, one_div]
    exact (tendsto_natCast_atTop_atTop.comp hN : Tendsto (fun k => (N k : ℝ)) atTop atTop).inv_tendsto_atTop
  intro h hh
  simp only [mul_one]
  refine single N R (fun k m => f k m * conj (f k (m+h))) ?_ hR ?_
  · intro k m
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hf k _)).trans (hf k m)
  · intro b hb
    have he (m k : ℕ) : m + b * R k + h = m + h + b * R k := by omega
    simpa only [av, map_mul, starRingEnd_apply, star_star, he, ← mul_assoc] using hc h b hh hb
end Smith


-- ===== JointFourier =====
open Filter Topology
namespace Smith

private abbrev V := Fin 14 → ZMod 14

private noncomputable def evalPhase (a x : V) : ℂ :=
  ZMod.stdAddChar (∑ i, a i * x i)

private theorem sum_phase (x : V) :
    (∑ a : V, evalPhase a x) = if x = 0 then (14 : ℂ)^14 else 0 := by
  classical
  split_ifs with h
  · subst x
    simp [evalPhase, ZMod.card]
    norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! q
      exact h (funext q)
    have hi' : ZMod.stdAddChar (x i) ≠ 1 := by
      intro he
      apply hi
      apply ZMod.injective_stdAddChar
      simpa using he
    let e : V := fun j => if i = j then 1 else 0
    have hh : (∑ a : V, evalPhase a x) = ZMod.stdAddChar (x i) * ∑ a : V, evalPhase a x := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (-e)) _ _ ?_
      intro a
      change evalPhase a x = ZMod.stdAddChar (x i) * evalPhase (-e + a) x
      have hs : (∑ j, (-e + a) j * x j) = -(x i) + ∑ j, a j * x j := by
        simp [e, add_mul, Finset.sum_add_distrib, ite_mul]
      unfold evalPhase
      rw [hs, ← AddChar.map_add_eq_mul, add_neg_cancel_left]
    exact (mul_eq_zero.mp (show (ZMod.stdAddChar (x i) - 1) * (∑ a : V, evalPhase a x) = 0 by
      rw [sub_mul, one_mul, ← hh, sub_self])).resolve_left (sub_ne_zero.mpr hi')

private theorem indicator_phase (x v : V) :
    (if x = v then (1 : ℂ) else 0) =
    ((14 : ℂ)^14)⁻¹ * ∑ a : V, evalPhase a (-v) * evalPhase a x := by
  have hp (a : V) : evalPhase a (-v) * evalPhase a x = evalPhase a (x-v) := by
    unfold evalPhase
    rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
    simp [mul_add, sub_eq_neg_add]
  simp_rw [hp]
  simp only [sum_phase, sub_eq_zero]
  split <;> simp

private theorem phase_limit
    (f : ℕ → ℕ → V) (N : ℕ → ℕ) (pos : ∀ k, 0 < N k)
    (v : V)
    (vanish : ∀ a : V, a ≠ 0 → Tendsto (fun k : ℕ =>
       ((N k : ℂ)⁻¹ * ∑ m ∈ Finset.range (N k), evalPhase a (f k m))) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (((Finset.range (N k)).filter (fun m => f k m = v)).card : ℝ)
      / (N k : ℝ)) atTop (𝓝 ((1:ℝ)/14^14)) := by
  classical
  have ha (a : V) : Tendsto (fun k : ℕ =>
       evalPhase a (-v) * ((N k : ℂ)⁻¹ * ∑ m ∈ Finset.range (N k), evalPhase a (f k m)))
       atTop (𝓝 (if a = 0 then (1:ℂ) else 0)) := by
    by_cases h : a = 0
    · subst a
      have hn (k : ℕ) : (N k : ℂ) ≠ 0 := by exact_mod_cast (pos k).ne'
      simp [evalPhase, hn]
    · simpa [h] using (vanish a h).const_mul (evalPhase a (-v))
  have h' := (tendsto_finsetSum Finset.univ (fun a _ => ha a)).const_mul ((14:ℂ)^14)⁻¹
  have identity (k : ℕ) :
      ((14 : ℂ)^14)⁻¹ * (∑ a : V, evalPhase a (-v) *
       ((N k : ℂ)⁻¹ * ∑ m ∈ Finset.range (N k), evalPhase a (f k m))) =
      (((Finset.range (N k)).filter (fun m => f k m = v)).card : ℂ) / (N k : ℂ) := by
    have cnt : (((Finset.range (N k)).filter (fun m => f k m = v)).card : ℂ) =
       ∑ m ∈ Finset.range (N k), if f k m = v then (1 : ℂ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [cnt, div_eq_mul_inv]
    simp_rw [indicator_phase, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hc : Tendsto (fun k : ℕ =>
      (((Finset.range (N k)).filter (fun m => f k m = v)).card : ℂ) / (N k : ℂ))
      atTop (𝓝 ((1:ℂ)/14^14)) := by
    simp only [identity, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one] at h'
    simpa [one_div] using h'
  have hreal := (Complex.continuous_re.tendsto _).comp hc
  simpa only [Function.comp_def, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
    Complex.ofReal_re] using hreal

theorem joint_of_vanish (D : ℕ) (hD : D = 1 ∨ D = 27) (t : Fin 14 → ℕ)
    (ht : ∀ i, (t i).Prime) (hlt : ∀ i, 5 < t i) (hi : Function.Injective t)
    (v : Fin 14 → ℕ) (hv : ∀ i, v i < 14)
    (vanish : ∀ a : Fin 14 → ZMod 14, a ≠ 0 → Filter.Tendsto (fun k : ℕ =>
      (((10^(10000*k) : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (10^(10000*k)),
      ZMod.stdAddChar (∑ i, a i * (S (D * t i ^ 2 * (101^k * m)^2) : ZMod 14))))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ => (((Finset.range (10^(10000*k))).filter
      (fun m => ∀ i, S (D * t i ^ 2 * (101^k * m)^2) % 14 = v i)).card : ℝ) /
      ((10:ℝ)^(10000*k))) Filter.atTop (nhds ((1:ℝ)/14^14)) := by
  let f : ℕ → ℕ → V := fun k m i => S (D * t i ^ 2 * (101^k * m)^2)
  have hh (k m : ℕ) : f k m = (fun i => (v i : ZMod 14)) ↔
        ∀ i, S (D * t i ^ 2 * (101^k * m)^2) % 14 = v i := by
    rw [funext_iff]
    exact forall_congr' fun i => by
      simp only [f, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (hv i)]
  simpa only [hh, Nat.cast_pow, Nat.cast_ofNat] using
    phase_limit f (fun k => 10^(10000*k)) (by intro k; positivity) (fun i => v i) vanish

end Smith




-- ===== JointCarry =====

namespace Smith

set_option maxHeartbeats 800000 in
private theorem carry_split (n M V e : ℕ)
    (pM : ∃ j : ℕ, M = 10^j) (pV : ∃ j : ℕ, V = 10^j)
    (h : n % M * V + e < M * V) :
    S (n * V + e) = S (n/M) + S (n % M * V + e) := by
  have eq : n * V + e = n/M * (M*V) + (n % M * V + e) := by
    calc
      _ = (n % M + M * (n/M)) * V + e := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [eq]
  obtain ⟨i, rfl⟩ := pM
  obtain ⟨j, rfl⟩ := pV
  rw [← pow_add] at h ⊢
  exact S_append h

set_option maxHeartbeats 800000 in
private theorem carry_simple (n M : ℕ) (pM : ∃ j : ℕ, M = 10^j)
    (hM : 0 < M) : S n = S (n/M) + S (n % M) := by
  simpa using carry_split n M 1 0 pM ⟨0,rfl⟩ (by simpa using Nat.mod_lt n hM)

set_option maxHeartbeats 800000 in
private theorem carry_pair (p q M V e : ℕ)
    (pM : ∃ j : ℕ, M = 10^j) (pV : ∃ j : ℕ, V = 10^j)
    (hM : 0 < M) (hpq : p % M = q % M) (hp : p % M * V + e < M * V) :
    S (p * V + e) + S q = S (q * V + e) + S p := by
  have hq := hp
  rw [hpq] at hq
  rw [carry_split p M V e pM pV hp, carry_split q M V e pM pV hq,
      carry_simple p M pM hM, carry_simple q M pM hM, hpq]
  omega

set_option maxHeartbeats 800000 in
private theorem carry_high (c Q r u t : ℕ) (pq : ∃ n : ℕ, Q = 10^n)
    (hq : 0 < Q) (eq : r % Q = u % Q)
    (h : u % Q + t < Q) (hc : (c*u) % Q + c*t < Q) :
    S (c*(r+t)) + S (c*(u % Q)) = S (c*r) + S (c*((u+t) % Q)) := by
  have ec : (c*r) % Q = (c*(u % Q)) % Q := by
    rw [Nat.mul_mod_mod, Nat.mul_mod c r Q, Nat.mul_mod c u Q, eq]
  have h' : (c*r) % Q + c*t < Q := by
    rw [ec, Nat.mul_mod_mod]
    exact hc
  have ep := carry_pair (c*r) (c*(u % Q)) Q 1 (c*t) pq ⟨0,rfl⟩ hq ec
    (by simpa using h')
  simp only [mul_one] at ep
  rw [← Nat.mod_add_mod u Q t, Nat.mod_eq_of_lt h, mul_add, mul_add c (u % Q), add_comm (S (c*r))]
  exact ep

set_option maxHeartbeats 800000 in
private theorem carry_low (c V K r w u e : ℕ)
    (pv : ∃ n : ℕ, V = 10^n) (pk : ∃ n : ℕ, K = 10^n)
    (hv : 0 < V) (hk : 0 < K) (hr : r % K = u % K) (hw : K ∣ w)
    (hu : c*u % K + 4*c < K) (he : e < 4*V) :
    S (c*(r*V+e)) + S (c*(r+w)) = S (c*((r+w)*V+e)) + S (c*r) := by
  have ec : (c*r) % K = (c*u) % K := by
    rw [Nat.mul_mod c r K, Nat.mul_mod c u K, hr]
  have ee : (c*r) % K = (c*(r+w)) % K := by
    rw [mul_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hw c), add_zero,
        Nat.mod_mod]
  have hh : (c*r) % K * V + c*e < K * V := by
    rw [ec]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right hu hv)
    rw [add_mul, mul_assoc 4 c, mul_left_comm 4 c]
    exact add_le_add le_rfl (Nat.mul_le_mul_left c he.le)
  rw [mul_add c, mul_add c ((r+w)*V), ← mul_assoc c r V, ← mul_assoc c (r+w) V]
  exact carry_pair _ _ K V _ pk pv hk ee hh

set_option maxHeartbeats 800000 in
theorem joint_carry (c V K Q x y z d X Y Z D : ℕ)
    (hv : 0 < V) (hk : 0 < K) (hq : 0 < Q) (hKQ : K ∣ Q)
    (hz : V*K ∣ z) (hd : d = V*D) (hD : K ∣ D) (hX : X = x/V % Q)
    (hY : Y*V ≤ y) (hy : y < (Y+2)*V) (hZ : Z = z/V % Q)
    (hh : ∀ u ∈ [X,X+Z], (u % Q)+Y+D+4 < Q ∧ (c*u) % Q+c*(Y+D+4)<Q)
    (hl : ∀ u ∈ [X,X+Y], c*u % K+4*c<K)
    (pv : ∃ n : ℕ, V = 10^n) (pk : ∃ n : ℕ, K = 10^n)
    (pq : ∃ n : ℕ, Q = 10^n) :
    S (c*x) + S (c*(x+y+z+d)) + S (c*((X+Y) % Q)) + S (c*((X+Z) % Q)) =
    S (c*(x+y)) + S (c*(x+z)) + S (c*X) + S (c*((X+Y+Z+D) % Q)) := by
  have hXlt : X < Q := by rw [hX]; exact Nat.mod_lt _ hq
  obtain ⟨ha,ha'⟩ := hh X (by simp)
  obtain ⟨hb,hb'⟩ := hh (X+Z) (by simp)
  have h0 := carry_high c Q (x/V) X Y pq hq
    (by rw [hX, Nat.mod_mod]) (by omega)
    (by rw [mul_add, mul_add c Y] at ha'; omega)
  rw [Nat.mod_eq_of_lt hXlt] at h0
  have h1 := carry_high c Q (x/V+z/V) (X+Z) (Y+D) pq hq
    (by rw [hX,hZ,← Nat.add_mod]) (by omega)
    (by rw [mul_add c (Y+D) 4] at hb'; omega)
  rw [show X+Z+(Y+D) = X+Y+Z+D by omega] at h1
  have hzx : K ∣ z/V := by
    obtain ⟨w, hw⟩ := hz
    rw [hw, mul_assoc, Nat.mul_div_cancel_left _ hv]
    exact dvd_mul_right _ _
  have hzr : z/V * V = z := Nat.div_mul_cancel (dvd_trans (dvd_mul_right V K) hz)
  have hx : x/V % K = X % K := by rw [hX, Nat.mod_mod_of_dvd _ hKQ]
  have hxm := Nat.mod_lt x hv
  have he : x/V*V + x % V = x := by rw [mul_comm, add_comm, Nat.mod_add_div]
  have h2 := carry_low c V K (x/V) (z/V) X (x % V) pv pk hv hk hx hzx
    (hl X (by simp)) (by omega)
  rw [show (x/V+z/V)*V + x % V = x+z by rw [add_mul,hzr]; omega, he] at h2
  have h3 := carry_low c V K (x/V+Y) (z/V+D) (X+Y) (x % V+(y-Y*V))
    pv pk hv hk (by rw [Nat.add_mod (x/V), Nat.add_mod X, hx])
    (dvd_add hzx hD) (hl (X+Y) (by simp)) (by rw [add_mul] at hy; omega)
  rw [show (x/V+Y+(z/V+D))*V + (x % V+(y-Y*V)) = x+y+z+d by
        rw [add_mul,add_mul,add_mul,hzr,hd,mul_comm V D]; omega,
      show (x/V+Y)*V + (x % V+(y-Y*V)) = x+y by rw [add_mul]; omega,
      show x/V+Y+(z/V+D) = x/V+z/V+(Y+D) by omega] at h3
  omega

end Smith


-- ===== JointBad =====

namespace Smith
open Finset

def Safe (c K Q X Y Z D : ℕ) : Prop :=
  X % Q+Y+D+4<Q ∧ (X+Z) % Q+Y+D+4<Q ∧
  c*X % Q+c*(Y+D+4)<Q ∧ c*(X+Z) % Q+c*(Y+D+4)<Q ∧
  c*X % K+4*c<K ∧ c*(X+Y) % K+4*c<K

instance (c K Q X Y Z D : ℕ) : Decidable (Safe c K Q X Y Z D) := by
  unfold Safe
  infer_instance

private lemma count_residues (c K Q A T : ℕ)
    (hK : 0<K) (hQ : 0<Q) (hd : K∣Q) (hc : Nat.Coprime c Q) :
    (((range Q).filter (fun X => ¬ c*(X+A) % K+T<K)).card : ℝ)
      ≤ Q * (T:ℝ) / K := by
  let f (X : ℕ) := (c*(X+A) % Q / K, c*(X+A) % K)
  have bound : ((range Q).filter (fun X => ¬ c*(X+A) % K+T<K)).card ≤
      ((range (Q/K)) ×ˢ (Ico (K-T) K)).card := by
    apply card_le_card_of_injOn f
    · intro X hX
      have h := (mem_filter.mp hX).2
      apply mem_product.mpr
      constructor
      · apply mem_range.mpr
        change c*(X+A) % Q / K < Q/K
        rw [Nat.div_lt_iff_lt_mul hK, Nat.div_mul_cancel hd]
        exact Nat.mod_lt _ hQ
      · exact mem_Ico.mpr ⟨by change K-T ≤ c*(X+A) % K; omega, Nat.mod_lt _ hK⟩
    · intro X hx Y hy e
      have ex := (mem_range.mp (mem_filter.mp hx).1)
      have ey := (mem_range.mp (mem_filter.mp hy).1)
      have eqdiv : c*(X+A) % Q / K = c*(Y+A) % Q / K := congrArg Prod.fst e
      have eqmod : c*(X+A) % K = c*(Y+A) % K := congrArg Prod.snd e
      have hmul : c*(X+A) ≡ c*(Y+A) [MOD Q] := by
        change c*(X+A) % Q = c*(Y+A) % Q
        calc
          _ = c*(X+A) % K + K * (c*(X+A) % Q/K) := by
            simpa only [Nat.mod_mod_of_dvd _ hd] using (Nat.mod_add_div (c*(X+A) % Q) K).symm
          _ = c*(Y+A) % K + K * (c*(Y+A) % Q/K) := by rw [eqdiv,eqmod]
          _ = _ := by
            simpa only [Nat.mod_mod_of_dvd _ hd] using Nat.mod_add_div (c*(Y+A) % Q) K
      have ha : X+A ≡ Y+A [MOD Q] := Nat.ModEq.cancel_left_of_coprime hc.symm hmul
      have hxy : X ≡ Y [MOD Q] := Nat.ModEq.add_right_cancel' A ha
      change X % Q=Y % Q at hxy
      simpa only [Nat.mod_eq_of_lt ex, Nat.mod_eq_of_lt ey] using hxy
  rw [card_product, card_range, Nat.card_Ico] at bound
  apply (le_div_iff₀ (by exact_mod_cast hK : (0:ℝ)<K)).mpr
  have h : ((range Q).filter (fun X => ¬ c*(X+A) % K+T<K)).card * K ≤ Q * T := by
    apply (Nat.mul_le_mul_right K bound).trans
    rw [mul_right_comm, Nat.div_mul_cancel hd]
    exact Nat.mul_le_mul_left _ (by omega)
  exact_mod_cast h

private lemma count_pair (Q : ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    (((range Q).filter (fun X => ¬ (p X ∧ q X))).card : ℝ) ≤
      (((range Q).filter (fun X => ¬ p X)).card : ℝ) +
      (((range Q).filter (fun X => ¬ q X)).card : ℝ) := by
  have h : ((range Q).filter (fun X => ¬ (p X ∧ q X))) ⊆
      ((range Q).filter (fun X => ¬ p X)) ∪ ((range Q).filter (fun X => ¬ q X)) := by
    intro X
    simp only [mem_union, mem_filter]
    tauto
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

theorem joint_bad (c K Q Y Z D : ℕ) (hK : 0<K) (hQ : 0<Q) (hd : K∣Q) (hc : Nat.Coprime c Q) :
    (((Finset.range Q).filter (fun X => ¬Safe c K Q X Y Z D)).card : ℝ) / Q ≤
      2*(c+1:ℝ)*((Y:ℝ)+D+4)/Q + 8*c/(K:ℝ) := by
  have high (b A T : ℕ) (hb : Nat.Coprime b Q) :
      (((range Q).filter (fun X => ¬ b*(X+A) % Q+T<Q)).card : ℝ) ≤ (T:ℝ) := by
    apply (count_residues b Q Q A T hQ hQ dvd_rfl hb).trans
    rw [mul_comm, mul_div_cancel_right₀ _ (by positivity : (Q:ℝ) ≠ 0)]
  have base := high 1 0 (Y+D+4) (Nat.coprime_one_left _)
  have shifted := high 1 Z (Y+D+4) (Nat.coprime_one_left _)
  have mult := high c 0 (c*(Y+D+4)) hc
  have shiftmult := high c Z (c*(Y+D+4)) hc
  have low := count_residues c K Q 0 (4*c) hK hQ hd hc
  have shiftlow := count_residues c K Q Y (4*c) hK hQ hd hc
  simp only [Nat.add_zero, one_mul, ← Nat.add_assoc] at base shifted mult low
  push_cast at base shifted mult shiftmult low shiftlow
  unfold Safe
  apply (div_le_iff₀ (by positivity : (0:ℝ) < Q)).mpr
  refine ((count_pair Q _ _).trans (add_le_add base
    ((count_pair Q _ _).trans (add_le_add shifted
    ((count_pair Q _ _).trans (add_le_add mult
    ((count_pair Q _ _).trans (add_le_add shiftmult
    ((count_pair Q _ _).trans (add_le_add low shiftlow)))))))))).trans ?_
  field_simp
  ring_nf
  exact le_rfl

end Smith

-- ===== JointCombo =====

open Filter ComplexConjugate Finset
namespace Smith.J

noncomputable def phase (c : Fin 14 → ℕ) (a : Fin 14 → ZMod 14) (x : ℕ) : ℂ :=
  ZMod.stdAddChar (∑ i, a i * (S (c i * x) : ZMod 14))

def corr (f : ℕ → ℂ) (h r m : ℕ) : ℂ :=
  f m * conj (f (m+h)) * conj (f (m+r)) * f (m+h+r)

def cyc (f : ℕ → ℂ) (q x y z d : ℕ) : ℂ :=
  f x * conj (f ((x+y) % q)) * conj (f ((x+z) % q)) * f ((x+z+y+d) % q)

theorem pass (c : Fin 14 → ℕ) (a : Fin 14 → ZMod 14)
    (A B V K Q R h b J m j : ℕ)
    (hv : 0 < V) (hk : 0 < K) (hq : 0 < Q)
    (hKQ : K ∣ Q) (hr : K*V = R) (hqb : Q ∣ B) (hqr : Q ∣ R)
    (hy : 2*A*h*(Q+B*J) + A*h^2 < V)
    (hj : j < J)
    (pv : ∃ n : ℕ, V = 10^n) (pk : ∃ n : ℕ, K = 10^n)
    (pq : ∃ n : ℕ, Q = 10^n)
    (safe : ∀ i, Safe (c i) K Q (A*(m+B*j)^2/V % Q)
      (2*A*h*(m/Q)*Q/V) (2*A*b*K*m) (2*A*b*K*h)) :
    corr (fun n => phase c a (A*n^2)) h (b*R) (m+B*j) =
    cyc (phase c a) Q (A*(m+B*j)^2/V % Q)
      (2*A*h*(m/Q)*Q/V) (2*A*b*K*m) (2*A*b*K*h) := by
  let x := A*(m+B*j)^2
  let y := 2*A*h*(m+B*j)+A*h^2
  let z := 2*A*b*R*(m+B*j) + A*(b*R)^2
  let d := V*(2*A*b*K*h)
  let X := x/V % Q
  let Y := 2*A*h*(m/Q)*Q/V
  let Z := 2*A*b*K*m
  let D := 2*A*b*K*h
  have hy1 : Y*V ≤ y := by
    apply (Nat.div_mul_le_self _ V).trans
    have hm := Nat.div_mul_le_self m Q
    have := Nat.mul_le_mul_left (2*A*h) hm
    unfold y
    rw [mul_assoc (2*A*h) (m/Q) Q, mul_add (2*A*h) m]
    omega
  have hy2 : y < (Y+2)*V := by
    have hh := Nat.mod_add_div m Q
    have he : y = 2*A*h*(m/Q)*Q + (2*A*h*(m % Q+B*j)+A*h^2) := by
      unfold y
      calc
        _ = 2*A*h*((m % Q+Q*(m/Q))+B*j)+A*h^2 := by rw [hh]
        _ = _ := by ring
    have hsmall := Nat.mul_le_mul_left (2*A*h) (Nat.add_le_add (Nat.le_of_lt (Nat.mod_lt m hq)) (Nat.mul_le_mul_left B hj.le))
    have hdiv : 2*A*h*(m/Q)*Q < (Y+1)*V := (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self _)
    rw [he, show (Y+2)*V = (Y+1)*V+V by ring]
    omega
  have ez : z = V*(Z + (2*A*b*K*j)*B + (A*b^2*K)*R) := by
    unfold z Z
    rw [← hr]
    ring
  have hz : V*K ∣ z := by
    refine ⟨2*A*b*(m+B*j)+A*b^2*R, ?_⟩
    unfold z
    rw [← hr]
    ring
  have hZ : Z % Q = z/V % Q := by
    rw [ez, Nat.mul_div_cancel_left _ hv,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hqr _), add_zero, Nat.mod_mod,
      Nat.add_mod Z, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hqb _), add_zero, Nat.mod_mod]
  have hel (i : Fin 14) :
      S (c i*x) + S (c i*(x+y+z+d)) + S (c i*((X+Y) % Q)) + S (c i*((X+Z) % Q)) =
      S (c i*(x+y)) + S (c i*(x+z)) + S (c i*X) + S (c i*((X+Z+Y+D) % Q)) := by
    have si : Safe (c i) K Q X Y Z D := safe i
    unfold Safe at si
    obtain ⟨s1,s2,s3,s4,s5,s6⟩ := si
    have e₁ : (X+Z % Q) % Q = (X+Z) % Q := Nat.add_mod_mod _ _ _
    have e₂ : (c i*(X+Z % Q)) % Q = (c i*(X+Z)) % Q := by
      rw [Nat.mul_mod, e₁, ← Nat.mul_mod]
    have e₃ : (X+Y+Z % Q+D) % Q = (X+Z+Y+D) % Q := by
      rw [Nat.add_mod, Nat.add_mod_mod (X+Y) Z Q, ← Nat.add_mod, add_right_comm X Y Z]
    have u := joint_carry (c i) V K Q x y z d X Y (Z % Q) D hv hk hq hKQ hz rfl
      (show K ∣ 2*A*b*K*h by exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      rfl hy1 hy2 hZ (by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact ⟨s1,s3⟩
        · rw [e₁,e₂]
          exact ⟨s2,s4⟩) (by
        intro u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact s5
        · exact s6) pv pk pq
    rwa [e₁,e₃] at u
  have hx : A*(m+B*j+h)^2 = x+y := by unfold x y; ring
  have hxr : A*(m+B*j+b*R)^2 = x+z := by unfold x z; ring
  have hxyr : A*(m+B*j+h+b*R)^2 = x+y+z+d := by
    unfold x y z d
    rw [← hr]
    ring
  unfold corr cyc phase
  dsimp only
  rw [hx,hxr,hxyr]
  change ZMod.stdAddChar (∑ i, a i * (S (c i*x) : ZMod 14)) * _ * _ * _ = _
  have hs : (∑ i, a i * (S (c i*x) : ZMod 14)) -
      (∑ i, a i * (S (c i*(x+y)) : ZMod 14)) -
      (∑ i, a i * (S (c i*(x+z)) : ZMod 14)) +
      (∑ i, a i * (S (c i*(x+y+z+d)) : ZMod 14)) =
      (∑ i, a i * (S (c i*X) : ZMod 14)) -
      (∑ i, a i * (S (c i*((X+Y) % Q)) : ZMod 14)) -
      (∑ i, a i * (S (c i*((X+Z) % Q)) : ZMod 14)) +
      (∑ i, a i * (S (c i*((X+Z+Y+D) % Q)) : ZMod 14)) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have h := congrArg (fun n : ℕ => (n : ZMod 14)) (hel i)
    push_cast at h
    linear_combination a i * h
  have hh := congrArg ZMod.stdAddChar hs
  simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj] at hh
  exact hh
end Smith.J


-- ===== JointAuto =====
open Finset ComplexConjugate
namespace Smith
namespace Auto
noncomputable def ft (Q : ℕ) (f : ℕ → ℂ) (z : ℂ) := ∑ x ∈ range Q, f x * z^x

lemma shift (Q x : ℕ) (hx : x < Q) (f : ℕ → ℂ) :
    ∑ y ∈ range Q, f ((x+y) % Q) = ∑ y ∈ range Q, f y := by
  apply sum_bij' (fun y _ => (x+y) % Q) (fun t _ => (Q-x+t) % Q)
  · intros; exact mem_range.mpr (Nat.mod_lt _ (by omega))
  · intros; exact mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro y hy
    rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.sub_add_cancel hx.le, Nat.add_mod_left,
      Nat.mod_eq_of_lt (mem_range.mp hy)]
  · intro t ht
    rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_sub_of_le hx.le, Nat.add_mod_left,
      Nat.mod_eq_of_lt (mem_range.mp ht)]
  · intros; rfl

lemma cnj (z : ℂ) (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

lemma orth (Q : ℕ) (z : ℂ) (hz : IsPrimitiveRoot z Q) (hn : ‖z‖ = 1)
    (x y : ℕ) (hx : x < Q) (hy : y < Q) :
    ∑ j ∈ range Q, (z^j)^x * conj ((z^j)^y) = if x = y then (Q:ℂ) else 0 := by
  split
  · subst y
    have H (j : ℕ) : (z^j)^x * conj ((z^j)^x) = 1 := cnj _ (by simp [norm_pow,hn])
    simp only [H]; simp
  · rename_i h
    have hne : z^x * conj (z^y) ≠ 1 := by
      intro he
      apply h
      apply hz.pow_inj hx hy
      calc
        z^x = z^x * (conj (z^y) * z^y) := by rw [mul_comm (conj _), cnj _ (by simp [norm_pow,hn]), mul_one]
        _ = z^y := by rw [← mul_assoc, he, one_mul]
    have hp : (z^x * conj (z^y))^Q = 1 := by
      rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, Nat.mul_comm x Q, Nat.mul_comm y Q,
        pow_mul, pow_mul, hz.pow_eq_one]; simp
    calc
      _ = ∑ j ∈ range Q, (z^x * conj (z^y))^j := by
        apply sum_congr rfl
        intro j _
        rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm x j, Nat.mul_comm y j]
      _ = 0 := by rw [geom_sum_eq hne, hp, sub_self, zero_div]

lemma parseval (Q : ℕ) (z : ℂ) (hz : IsPrimitiveRoot z Q) (hn : ‖z‖ = 1)
    (f : ℕ → ℂ) : ∑ j ∈ range Q, ‖ft Q f (z^j)‖^2 = Q * ∑ x ∈ range Q, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  have conv (u : ℂ) : ((‖u‖^2 : ℝ) : ℂ) = u * conj u := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [Complex.ofReal_sum, conv, ft, map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm]
  calc
    _ = ∑ y ∈ range Q, (f y * conj (f x)) * (∑ j ∈ range Q, (z^j)^y * conj ((z^j)^x)) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_eq_single_of_mem x hx]
      · rw [orth Q z hz hn x x (mem_range.mp hx) (mem_range.mp hx), if_pos rfl]
        ring
      · intro y hy hne
        rw [orth Q z hz hn y x (mem_range.mp hy) (mem_range.mp hx), if_neg hne, mul_zero]

noncomputable def corr (Q : ℕ) (f : ℕ → ℂ) (w : ℂ) (y : ℕ) :=
  ∑ x ∈ range Q, f x * conj (f ((x+y) % Q)) * w^x

lemma corr_ft (Q : ℕ) (f : ℕ → ℂ) (w z : ℂ) (hz : z^Q = 1) (hn : ‖z‖ = 1) :
    ft Q (corr Q f w) z = ft Q (fun x => f x * w^x) (conj z) * conj (ft Q f (conj z)) := by
  have h (x y : ℕ) : (conj z)^x * z^((x+y) % Q) = z^y := by
    have ha : z^((x+y) % Q) = z^(x+y) := by
      calc
        _ = z^((x+y) % Q + Q*((x+y)/Q)) := by rw [pow_add, pow_mul z Q, hz, one_pow, mul_one]
        _ = _ := by rw [Nat.mod_add_div]
    rw [ha, pow_add, ← mul_assoc, ← mul_pow, mul_comm (conj z), cnj _ hn, one_pow, one_mul]
  simp only [ft, corr, sum_mul, map_sum, map_mul, map_pow, starRingEnd_self_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← shift Q x (mem_range.mp hx) (fun t => conj (f t) * z^t), mul_sum]
  apply sum_congr rfl
  intro y _
  linear_combination -f x * w^x * conj (f ((x+y) % Q)) * h x y

end Auto
open Auto
theorem joint_auto (Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℂ) (hf : ∀ x < Q, ‖f x‖ ≤ 1)
    (ε : ℝ) (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖((Q:ℂ)⁻¹ * ∑ x ∈ Finset.range Q, f x * z^x)‖ ≤ ε)
    (w : ℂ) (hw : ‖w‖ = 1) :
    (Q:ℝ)⁻¹ * (∑ y ∈ Finset.range Q, ‖((Q:ℂ)⁻¹ * ∑ x ∈ Finset.range Q,
      f x * conj (f ((x+y) % Q)) * w^x)‖^2) ≤ ε^2 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / Q)
  have hz : IsPrimitiveRoot z Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  have hn : ‖z‖ = 1 := hz.norm'_eq_one hQ.ne'
  have hp : 0 < (Q:ℝ) := by exact_mod_cast hQ
  let g := fun x : ℕ => f x * w^x
  have hg : (∑ x ∈ range Q, ‖g x‖^2) ≤ (Q:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ range Q, (1:ℝ)^2 := by
        apply sum_le_sum
        intro x hx
        simp only [g, norm_mul, norm_pow, hw, one_pow, mul_one]
        simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x (mem_range.mp hx)) 2
      _ = _ := by simp
  have hs : (Q:ℝ) * (∑ y ∈ range Q, ‖corr Q f w y‖^2) ≤ (Q*ε)^2 * (Q*Q:ℝ) := by
    rw [← parseval Q z hz hn]
    calc
      _ ≤ (Q*ε)^2 * ∑ j ∈ range Q, ‖ft Q g ((conj z)^j)‖^2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        have hj : ‖z^j‖ = 1 := by simp [norm_pow, hn]
        have hj' : (z^j)^Q = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
        have hbb := hb (conj (z^j)) (by simpa using hj)
        rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hp] at hbb
        rw [corr_ft Q f w _ hj' hj, norm_mul, Complex.norm_conj, mul_pow, ← map_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hbb 2) (sq_nonneg _)
      _ ≤ _ := by
        rw [parseval Q (conj z) (hz.map_of_injective (starRingEnd ℂ).injective) (by simpa using hn)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hp.le) (sq_nonneg _)
  simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum]
  change (Q:ℝ)⁻¹ * ((Q:ℝ)⁻¹ ^ 2 * ∑ y ∈ range Q, ‖corr Q f w y‖^2) ≤ ε^2
  field_simp
  apply le_of_mul_le_mul_left _ hp
  convert hs using 1 <;> ring
end Smith


-- ===== JointSubchar =====

open ComplexConjugate

namespace Smith

theorem subchar (d : ℕ) (hd : 0 < d) :
    ∃ z : ℕ → ℂ, (∀ i, ‖z i‖ = 1) ∧ ∀ x t : ℕ,
      (∑ i ∈ Finset.range d, (z i)^x * conj ((z i)^t)) =
        if t % d = x % d then (d:ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hw : IsPrimitiveRoot w d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hu : ‖w‖ = 1 := by
    have hp : ‖w‖ ^ d = 1 := by rw [← norm_pow, hw.pow_eq_one, norm_one]
    exact (pow_left_strictMonoOn₀ hd.ne').injOn (norm_nonneg w) zero_le_one (hp.trans (one_pow d).symm)
  refine ⟨fun i => w ^ i, fun i => by simp [norm_pow, hu], ?_⟩
  intro x t
  have un : w^t * conj (w^t) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, norm_pow, hu]
    simp
  have he : w^x * conj (w^t) = 1 ↔ t % d = x % d := by
    rw [← show w^x = w^t ↔ w^x * conj (w^t) = 1 from by
      constructor
      · intro h
        rwa [h]
      · intro h
        exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one un) (h.trans un.symm)]
    have reduce (n : ℕ) : w^n = w^(n % d) := by
      conv => lhs; rw [← Nat.mod_add_div n d, pow_add, pow_mul, hw.pow_eq_one, one_pow, mul_one]
    rw [eq_comm, reduce t, reduce x]
    exact ⟨hw.pow_inj (Nat.mod_lt t hd) (Nat.mod_lt x hd), congrArg (fun n : ℕ => w^n)⟩
  change (∑ i ∈ Finset.range d, (w^i)^x * conj ((w^i)^t)) = _
  simp_rw [← pow_mul, Nat.mul_comm _ x, Nat.mul_comm _ t, pow_mul, map_pow, ← mul_pow]
  rw [← map_pow (starRingEnd ℂ) w t]
  split
  · next h => rw [he.mpr h]; simp
  · next h =>
      apply (mul_eq_zero.mp (show (∑ i ∈ Finset.range d, (w^x * conj (w^t))^i) * (w^x * conj (w^t) - 1) = 0 by
        rw [geom_sum_mul, mul_pow, ← map_pow, ← pow_mul, ← pow_mul,
          Nat.mul_comm x d, Nat.mul_comm t d, pow_mul, pow_mul, hw.pow_eq_one]
        simp)).resolve_right (sub_ne_zero.mpr (mt he.mp h))

end Smith



-- ===== JointSubindex =====

namespace Smith

private theorem shiftSum (q c x : ℕ) (hq : 0 < q) (hc : q.Coprime c)
    (g : ℕ → ℂ) :
    (∑ i ∈ Finset.range q, g ((x+c*i) % q)) = ∑ i ∈ Finset.range q, g i := by
  let f : Fin q → Fin q := fun i => ⟨(x+c*i.val) % q, Nat.mod_lt _ hq⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' : x+c*i.val ≡ x+c*j.val [MOD q] := congrArg Fin.val he
    have h : i.val ≡ j.val [MOD q] := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel (Nat.ModEq.refl x) he')
    change i.val % q = j.val % q at h
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h
    exact Fin.ext h
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)) (fun i => g i.val)

private theorem splitSum399 (a b : ℕ) (g : ℕ → ℂ) :
    (∑ i ∈ Finset.range (a*b), g i) = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, g (i*b+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem subindexAux (d q c x : ℕ) (hd : 0 < d) (hq : 0 < q)
    (hc : q.Coprime c) (g : ℕ → ℂ) :
    (∑ m ∈ Finset.range (q*d), g ((x+c*d*m)%(q*d))) =
      ∑ t ∈ Finset.range (q*d), if t % d = x % d then (d : ℂ) * g t else 0 := by
  have key (m : ℕ) : (x+c*d*m) % (q*d) = (x/d+c*m) % q*d+x % d := by
    have h : x+c*d*m = (x/d+c*m)/q * (q*d) + ((x/d+c*m) % q*d+x % d) := by
      calc
        _ = (x/d+c*m)*d+x % d := by
          have := Nat.div_add_mod x d
          linear_combination -this
        _ = _ := by
          conv_lhs => rw [← Nat.div_add_mod (x/d+c*m) q]
          ring
    have hl : (x/d+c*m) % q*d+x % d < q*d := by
      have h₁ := Nat.mul_le_mul_right d (Nat.mod_lt (x/d+c*m) hq)
      rw [Nat.succ_mul] at h₁
      exact lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt x hd) _) h₁
    rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  conv_lhs => rw [Nat.mul_comm q d, splitSum399]
  conv_rhs => rw [splitSum399]
  calc
    _ = ∑ _j ∈ Finset.range d, ∑ i ∈ Finset.range q, g (i*d+x % d) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← shiftSum q c (x/d+c*(j*q)) hq hc (fun i => g (i*d+x % d))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Nat.mul_comm d q, key, Nat.mul_add c, Nat.add_assoc]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single_of_mem (x % d) (Finset.mem_range.mpr (Nat.mod_lt _ hd))]
      · simp [Nat.add_comm (i*d)]
      · intro j hj hne
        rw [Nat.add_comm (i*d), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp hj), if_neg hne]

theorem subindex (Q : ℕ) (hQ : 0 < Q) (C x : ℕ) (g : ℕ → ℂ) :
    (∑ m ∈ Finset.range Q, g ((x+C*m) % Q)) =
    ∑ t ∈ Finset.range Q, if t % (Nat.gcd C Q) = x % (Nat.gcd C Q) then (Nat.gcd C Q : ℂ) * g t else 0 := by
  have hd := Nat.gcd_pos_of_pos_right C hQ
  have hq := Nat.div_pos (Nat.le_of_dvd hQ (Nat.gcd_dvd_right C Q)) hd
  have hs := subindexAux _ _ _ x hd hq (Nat.coprime_div_gcd_div_gcd hd).symm g
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right C Q), Nat.div_mul_cancel (Nat.gcd_dvd_left C Q)] at hs

end Smith

-- ===== JointTwist =====

open Finset ComplexConjugate
namespace Smith
noncomputable section

private def corrT (Q : ℕ) (f : ℕ → ℂ) (z : ℂ) (y : ℕ) : ℂ :=
  (Q:ℂ)⁻¹ * ∑ x ∈ range Q, f x * conj (f ((x+y) % Q)) * z^x

private theorem corrT_shift (Q : ℕ) (f : ℕ → ℂ) (z : ℂ) (D : ℕ) :
    (∑ y ∈ range Q, ‖corrT Q f z (y+D)‖^2) =
    ∑ y ∈ range Q, ‖corrT Q f z y‖^2 := by
  let g := fun y => ‖corrT Q f z y‖^2
  have hg : ∀ y, g (Q+y) = g y := by
    intro y
    simp only [g, corrT, show ∀ x, (x+(Q+y)) % Q = (x+y) % Q from by
      intro x
      rw [show x+(Q+y) = x+y+Q by omega, Nat.add_mod_right]]
  change ∑ y ∈ range Q, g (y+D) = ∑ y ∈ range Q, g y
  simp_rw [show ∀ y, y+D = D+y from fun y => Nat.add_comm y D]
  have h := sum_range_add g D Q
  rw [Nat.add_comm D Q, sum_range_add g Q D] at h
  simp_rw [hg] at h
  linarith

private theorem corrT_factor (Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℂ) (y C D : ℕ)
    (z : ℕ → ℂ)
    (hz : ∀ x t : ℕ, (∑ i ∈ range (Nat.gcd C Q), (z i)^x * conj ((z i)^t)) =
      if t % (Nat.gcd C Q) = x % (Nat.gcd C Q) then (Nat.gcd C Q:ℂ) else 0) :
    ((Q:ℂ)⁻¹ * (∑ x ∈ range Q, (Q:ℂ)⁻¹ * ∑ m ∈ range Q,
      f x * conj (f ((x+y) % Q)) * conj (f ((x+C*m) % Q)) * f ((x+C*m+y+D) % Q))) =
    ∑ i ∈ range (Nat.gcd C Q), corrT Q f (z i) y * conj (corrT Q f (z i) (y+D)) := by
  let d := Nat.gcd C Q
  let g := fun x => f x * conj (f ((x+y) % Q))
  let h := fun t => f t * conj (f ((t+(y+D)) % Q))
  have e (x m : ℕ) :
      f x * conj (f ((x+y) % Q)) * conj (f ((x+C*m) % Q)) * f ((x+C*m+y+D) % Q)
        = g x * conj (h ((x+C*m) % Q)) := by
    simp only [g,h,map_mul,starRingEnd_self_apply,Nat.mod_add_mod]
    rw [← Nat.add_assoc (x+C*m) y D]
    ring
  simp_rw [e, ← mul_sum, subindex Q hQ C _ (fun t => conj (h t))]
  have H (x t : ℕ) : (if t % d = x % d then (d:ℂ) * conj (h t) else 0) =
      ∑ i ∈ range d, (z i)^x * conj ((z i)^t) * conj (h t) := by
    rw [← sum_mul, hz]
    split <;> simp_all only [d,zero_mul]
  change (Q:ℂ)⁻¹ * ((Q:ℂ)⁻¹ * ∑ x ∈ range Q, (g x * ∑ t ∈ range Q,
    if t % d = x % d then (d:ℂ) * conj (h t) else 0)) = _
  simp_rw [H, mul_sum]
  rw [sum_comm]
  -- reorder index i before both x and t
  simp only [corrT,map_mul,map_sum,map_inv₀, map_natCast, mul_sum,sum_mul]
  -- normalize the three sums
  have perm (a : ℕ → ℕ → ℕ → ℂ) :
      (∑ t ∈ range Q, ∑ x ∈ range Q, ∑ i ∈ range d, a t x i) =
      ∑ i ∈ range d, ∑ x ∈ range Q, ∑ t ∈ range Q, a t x i := by
    rw [sum_comm]
    simp_rw [show ∀ x, (∑ t ∈ range Q, ∑ i ∈ range d, a t x i) =
      ∑ i ∈ range d, ∑ t ∈ range Q, a t x i from fun _ => sum_comm]
    rw [sum_comm]
  rw [perm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro t _
  simp only [g,h,map_mul]
  ring

theorem joint_twist (Q : ℕ) (hQ : 0 < Q) (f : ℕ → ℂ) (hf : ∀ x < Q, ‖f x‖ ≤ 1)
    (ε : ℝ) (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖((Q:ℂ)⁻¹ * ∑ x ∈ range Q, f x * z^x)‖ ≤ ε)
    (C D : ℕ) :
    (Q:ℝ)⁻¹ * (∑ y ∈ range Q, ‖((Q:ℂ)⁻¹ * (∑ x ∈ range Q, (Q:ℂ)⁻¹ * ∑ m ∈ range Q,
      f x * conj (f ((x+y) % Q)) * conj (f ((x+C*m) % Q)) * f ((x+C*m+y+D) % Q)))‖) ≤
      (Nat.gcd C Q : ℝ)* ε^2 := by
  obtain ⟨z,hz,hh⟩ := subchar (Nat.gcd C Q) (Nat.gcd_pos_of_pos_right C hQ)
  simp_rw [corrT_factor Q hQ f _ C D z hh]
  calc
    _ ≤ (Q:ℝ)⁻¹ * (∑ y ∈ range Q, ∑ i ∈ range (Nat.gcd C Q),
        (‖corrT Q f (z i) y‖^2 + ‖corrT Q f (z i) (y+D)‖^2)/2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro y _
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖corrT Q f (z i) y‖ - ‖corrT Q f (z i) (y+D)‖)]
    _ = ∑ i ∈ range (Nat.gcd C Q), (Q:ℝ)⁻¹ * ∑ y ∈ range Q, ‖corrT Q f (z i) y‖^2 := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← sum_div,sum_add_distrib,corrT_shift]
      ring
    _ ≤ ∑ _i ∈ range (Nat.gcd C Q), ε^2 := by
      exact sum_le_sum fun i _ => joint_auto Q hQ f hf ε hb (z i) (hz i)
    _ = _ := by simp
end
end Smith


-- ===== JointY =====

open Finset ComplexConjugate
namespace Smith

private theorem y_fiber (P V Q L y : ℕ) (hp : 0 < P) (hv : 0 < V) (hq : 0 < Q)
    (hpq : P*Q ≤ V) :
    ((range L).filter (fun j => P*j*Q/V = y)).card * (P*Q) ≤ 2*V := by
  let a := P*Q
  have ha : 0 < a := Nat.mul_pos hp hq
  have hex : ∃ i : ℕ, y*V ≤ i*a := ⟨y*V, Nat.le_mul_of_pos_right _ ha⟩
  let lo := Nat.find hex
  let hi := (y+1)*V/a
  have sub : (range L).filter (fun j => P*j*Q/V = y) ⊆ Ico lo (hi+1) := by
    intro j hj
    have he := (mem_filter.mp hj).2
    rw [show P*j*Q = j*a by dsimp [a]; ring] at he
    have hd := Nat.div_mul_le_self (j*a) V
    have hb := Nat.mod_lt (j*a) hv
    have hm := Nat.mod_add_div (j*a) V
    rw [Nat.mul_comm V,he] at hm
    rw [he] at hd
    apply mem_Ico.mpr
    constructor
    · exact Nat.find_min' hex hd
    · apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le ha).mpr
      rw [Nat.add_mul, one_mul]
      omega
  have hc := Nat.mul_le_mul_right a (card_le_card sub)
  rw [Nat.card_Ico, Nat.sub_mul, Nat.add_mul, one_mul] at hc
  have hb := Nat.div_mul_le_self ((y+1)*V) a
  change hi*a ≤ (y+1)*V at hb
  rw [Nat.add_mul,one_mul] at hb
  have hm : y*V ≤ lo*a := Nat.find_spec hex

  have hr := Nat.mod_lt (y*V) ha
  change hi*a ≤ _ at hb

  change a ≤ V at hpq
  apply hc.trans
  rw [Nat.sub_le_iff_le_add]
  omega

private theorem y_blocks (f : ℕ → ℂ) (L Q : ℕ) :
    ∑ m ∈ range (L*Q), f m = ∑ j ∈ range L, ∑ r ∈ range Q, f (j*Q+r) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem y_sum (P V Q L : ℕ) (hp : 0 < P) (hv : 0 < V) (hq : 0 < Q)
    (hpq : P*Q ≤ V) (hpn : P*(L*Q) < V*Q) (F : ℕ → ℂ) :
    ‖∑ j ∈ range L, F (P*j*Q/V)‖ ≤
      2*(V:ℝ)/((P:ℝ)*Q) * ∑ y ∈ range Q, ‖F y‖ := by
  have he : ∑ j ∈ range L, ‖F (P*j*Q/V)‖ =
      ∑ y ∈ range Q, ((range L).filter (fun j => P*j*Q/V = y)).card * ‖F y‖ := by
    calc
      _ = ∑ j ∈ range L, ∑ y ∈ range Q, if P*j*Q/V = y then ‖F y‖ else 0 := by
        apply sum_congr rfl
        intro j hj
        have hmem : P*j*Q/V ∈ range Q := by
          rw [mem_range, Nat.div_lt_iff_lt_mul hv, Nat.mul_comm Q V, mul_assoc P]
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (mem_range.mp hj).le)) hpn
        simp [hmem]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        rw [← sum_filter]
        simp
  apply (norm_sum_le _ _).trans
  rw [he, mul_sum]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (le_div_iff₀ (by positivity : 0 < (P:ℝ)*Q)).mpr
  exact_mod_cast y_fiber P V Q L y hp hv hq hpq

theorem joint_y (N P V Q : ℕ) (hn : 0 < N) (hp : 0 < P) (hv : 0 < V) (hq : 0 < Q)
    (hd : Q ∣ N) (hpn : P*N < V*Q) (hpq : P*Q ≤ V)
    (f : ℕ → ℂ) (hf : ∀ x < Q, ‖f x‖ ≤ 1) (ε : ℝ)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖((Q:ℂ)⁻¹ * ∑ x ∈ range Q, f x * z^x)‖ ≤ ε)
    (C D : ℕ)
    :
    ‖((N:ℂ)⁻¹ * ∑ m ∈ range N, (Q:ℂ)⁻¹ * ∑ x ∈ range Q,
      f x * conj (f ((x+P*(m/Q)*Q/V) % Q)) * conj (f ((x+C*m) % Q)) *
      f ((x+C*m+P*(m/Q)*Q/V+D) % Q))‖ ≤ 2*(V:ℝ)*Q/(P*N)*(Nat.gcd C Q)*ε^2 := by
  have ht := joint_twist Q hq f hf ε hb C D
  let H (y x m : ℕ) := f x * conj (f ((x+y) % Q)) * conj (f ((x+C*m) % Q)) * f ((x+C*m+y+D) % Q)
  let F (y : ℕ) := (Q:ℂ)⁻¹ * (∑ x ∈ range Q, (Q:ℂ)⁻¹ * ∑ m ∈ range Q, H y x m)
  change (Q:ℝ)⁻¹ * (∑ y ∈ range Q, ‖F y‖) ≤ _ at ht
  let L := N/Q
  have hl : L*Q = N := Nat.div_mul_cancel hd
  have hq' : (Q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : (∑ m ∈ range N, (Q:ℂ)⁻¹ * ∑ x ∈ range Q, H (P*(m/Q)*Q/V) x m) =
      (Q:ℂ) * ∑ j ∈ range L, F (P*j*Q/V) := by
    rw [← hl, y_blocks, mul_sum]
    apply sum_congr rfl
    intro j _
    change _ = (Q:ℂ) * ((Q:ℂ)⁻¹ * _)
    rw [mul_inv_cancel_left₀ hq', ← mul_sum, sum_comm]
    simp only [← mul_sum]
    congr 1
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro r hr
    have hdiv : (j*Q+r)/Q = j := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt (mem_range.mp hr), zero_add]
    have he (u : ℕ) : (x + C*(j*Q+r)+u) % Q = (x+C*r+u) % Q := by
      rw [show x+C*(j*Q+r)+u = x+C*r+u + C*j*Q by ring, Nat.add_mul_mod_self_right]
    have he' : (x+C*(j*Q+r)) % Q = (x+C*r) % Q := by simpa using he 0
    dsimp only [H]
    rw [hdiv,he', Nat.add_assoc (x+C*(j*Q+r)), he, ← Nat.add_assoc]
  change ‖((N:ℂ)⁻¹ * ∑ m ∈ range N, (Q:ℂ)⁻¹ * ∑ x ∈ range Q, H (P*(m/Q)*Q/V) x m)‖ ≤ _
  rw [e,norm_mul,norm_inv,Complex.norm_natCast,norm_mul,Complex.norm_natCast]
  have hs := y_sum P V Q L hp hv hq hpq (by rwa [hl]) F
  calc
    _ ≤ (N:ℝ)⁻¹ * (Q * (2*(V:ℝ)/((P:ℝ)*Q) * ∑ y ∈ range Q, ‖F y‖)) := by gcongr
    _ = 2*(V:ℝ)*Q/(P*N) * ((Q:ℝ)⁻¹ * (∑ y ∈ range Q, ‖F y‖)) := by
      field_simp
    _ ≤ 2*(V:ℝ)*Q/(P*N) * ((Nat.gcd C Q : ℝ)*ε^2) := by gcongr
    _ = _ := by ring
end Smith

-- ===== JointExpand =====
open Finset Filter
namespace Smith.Decay
abbrev I := Fin 14
noncomputable def ph (a : I → ZMod 14) (w : I → ℕ) : ℂ :=
  ZMod.stdAddChar (∑ i, a i * (S (w i) : ZMod 14))
@[simp] theorem ph_norm (a : I → ZMod 14) (w : I → ℕ) : ‖ph a w‖ = 1 := by
  simp [ph]
theorem ph_add (a : I → ZMod 14) (w v : I → ℕ) (k : ℕ) (h : ∀ i, v i < 10^k) :
    ph a (fun i => w i*10^k+v i) = ph a w * ph a v := by
  simp only [ph, S_append (h _), Nat.cast_add, mul_add, sum_add_distrib, AddChar.map_add_eq_mul]
noncomputable def T (a : I → ZMod 14) (c p : I → ℕ) (z : ℂ) (k : ℕ) :=
  ∑ x ∈ range (10^k), ph a (fun i => c i*x+p i) * z^x

theorem sum_blocks (m n : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ range (m*n), f i = ∑ y ∈ range m, ∑ x ∈ range n, f (y*n+x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem expand (a : I → ZMod 14) (c p : I → ℕ) (z : ℂ) (L k : ℕ) :
    T a c p z (L+k) = ∑ x ∈ range (10^L),
       ph a (fun i => (c i*x+p i) % 10^L) * z^x *
       T a c (fun i => (c i*x+p i)/10^L) (z^(10^L)) k := by
  unfold T
  rw [pow_add, mul_comm (10^L : ℕ), sum_blocks, Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e : (fun i => c i*(y*10^L+x)+p i) =
      fun i => (c i*y + (c i*x+p i)/10^L)*10^L + (c i*x+p i) % 10^L := by
    funext i
    rw [add_mul, add_assoc, mul_comm (_ / _), Nat.div_add_mod]
    ring
  rw [e, ph_add a _ _ L (fun i => Nat.mod_lt _ (by positivity)), pow_add, mul_comm y, pow_mul]
  ring
end Smith.Decay

-- ===== JointTriple =====

namespace Smith

theorem joint_triple (N r s : ℕ) (hr : 0 < r) (hrs : r < s) (hs : s < N)
    (f : ℕ → ℂ) (M δ : ℝ) (h : ∀ i < N, ‖f i‖ ≤ M)
    (ht : ‖f 0 + f r + f s‖ ≤ (3-δ)*M) :
    ‖∑ i ∈ Finset.range N, f i‖ ≤ (N-δ)*M := by
  let A : Finset ℕ := {0, r, s}
  have h0r : 0 ≠ r := by omega
  have h0s : 0 ≠ s := by omega
  have hrs' : r ≠ s := by omega
  have hA : A ⊆ Finset.range N := by
    intro i hi
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hi
    exact Finset.mem_range.mpr (by omega)
  have cardA : A.card = 3 := by simp [A, h0r, h0s, hrs']
  have sumA : ∑ i ∈ A, f i = f 0 + f r + f s := by
    simp [A, h0r, h0s, hrs', add_assoc]
  have card : (((Finset.range N \ A).card : ℕ) : ℝ) + 3 = N := by
    have e := Finset.card_sdiff_add_card_eq_card hA
    rw [cardA, Finset.card_range] at e
    exact_mod_cast e
  rw [← Finset.sum_sdiff hA, sumA]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp
      (Finset.mem_sdiff.mp hi).1)))) ht).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by linear_combination M * card)

end Smith

-- ===== JointStep =====
open Finset Filter
namespace Smith.Decay
def B (a : I → ZMod 14) (c : I → ℕ) (k : ℕ) (M : ℝ) : Prop :=
  ∀ p : I → ℕ, (∀ i, p i < c i) → ∀ z : ℂ, ‖z‖ = 1 → ‖T a c p z k‖ ≤ (10:ℝ)^k*M

theorem base (a : I → ZMod 14) (c : I → ℕ) (k : ℕ) : B a c k 1 := by
  intro p hp z hz
  apply le_trans (norm_sum_le _ _)
  simp [hz]

theorem step (a : I → ZMod 14) (c : I → ℕ) (r L b : ℕ) (hb : 1 < b)
    (hr : ∀ i, c i < 10^r) (hl : ∀ i, c i*(b*10^r)+c i < 10^L) (hL : b*10^r < 10^L)
    (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1)
    (gap : ∀ z : ℂ, ‖z‖ = 1 → ‖1 + ph a c*z + ph a (fun i => c i*b)*z^b‖ ≤ 3-δ)
    (k : ℕ) (M : ℝ) (hM : 0 < M) (h : B a c k M) :
    B a c (L+k) ((1 - δ/(10:ℝ)^L)*M) := by
  intro p hp z hz
  have hz' : ‖z^(10^L)‖ = 1 := by simp [hz]
  let f := fun x : ℕ => ph a (fun i => (c i*x+p i) % 10^L) * z^x *
       T a c (fun i => (c i*x+p i)/10^L) (z^(10^L)) k
  have hf (x : ℕ) (hx : x < 10^L) : ‖f x‖ ≤ 10^k*M := by
    simp only [f, norm_mul, ph_norm, norm_pow, hz, one_pow, one_mul]
    apply h _ _ _ hz'
    intro i
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    calc
      _ < c i*x+c i := Nat.add_lt_add_left (hp i) _
      _ = c i*(x+1) := by ring
      _ ≤ c i*10^L := Nat.mul_le_mul_left _ hx
  let t := T a c (fun _ => 0) (z^(10^L)) k
  have hh (j : ℕ) (hj : j ≤ b) :
      f (j*10^r) = (ph a (fun i => c i*j) * (z^(10^r))^j) * (ph a p * t) := by
    have hab (i : I) : c i*(j*10^r)+p i < 10^L := by
      exact lt_trans (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj)) (hp i)) (hl i)
    have he : (fun i => (c i*(j*10^r)+p i) % 10^L) = fun i => c i*j*10^r+p i := by
      funext i
      rw [Nat.mod_eq_of_lt (hab i), mul_assoc]
    have he' : (fun i => (c i*(j*10^r)+p i)/10^L) = fun _ => 0 := by
      exact funext fun i => Nat.div_eq_of_lt (hab i)
    unfold f
    rw [he, he', ph_add a _ p r (fun i => lt_trans (hp i) (hr i)), mul_comm j, pow_mul]
    unfold t
    ring
  have h0 := hh 0 (by omega)
  have h1 := hh 1 (by omega)
  have pu : ph a (fun _ => 0) = 1 := by simp [ph]
  simp [pu] at h0
  simp at h1
  have ht : ‖f 0 + f (10^r) + f (b*10^r)‖ ≤ (3-δ)*(10^k*M) := by
    have ht' := h (fun _ => 0) (fun i => Nat.zero_lt_of_lt (hp i)) _ hz'
    rw [h0,h1,hh b le_rfl]
    have he : ph a p * t + ph a c * z^(10^r) * (ph a p * t) +
      ph a (fun i => c i*b) * (z^(10^r))^b * (ph a p * t) =
      (1 + ph a c * z^(10^r) + ph a (fun i => c i*b) * (z^(10^r))^b) * (ph a p * t) := by ring
    rw [he,norm_mul,norm_mul,ph_norm,one_mul]
    exact mul_le_mul (gap _ (by simp [hz])) ht' (norm_nonneg _) (by linarith)
  rw [expand]
  apply le_trans (joint_triple _ (10^r) (b*10^r) (by positivity)
      (by simpa using Nat.mul_lt_mul_of_pos_right hb (show 0 < 10^r by positivity))
      hL f _ δ hf ht)
  push_cast
  rw [pow_add]
  exact le_of_eq (by field_simp)
end Smith.Decay



-- ===== JointIter =====

open Filter

namespace Smith

theorem joint_iter (F : ℕ → ℝ → Prop) (base : ∀ k, F k 1)
    (L : ℕ) (hL : 0 < L) (q : ℝ) (hq : 0 < q) (h1 : q < 1)
    (step : ∀ k M, 0 < M → F k M → F (L+k) (q*M))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop, ∃ M : ℝ, 0 < M ∧ M < ε ∧ F k M := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
  have iterate : ∀ i k : ℕ, F (L * i + k) (q ^ i) := by
    intro i
    induction i with
    | zero => simpa using base
    | succ i ih =>
      intro k
      rw [Nat.mul_succ, pow_succ', Nat.add_comm (L * i) L, Nat.add_assoc]
      exact step _ _ (pow_pos hq i) (ih k)
  filter_upwards [eventually_ge_atTop (L * n)] with k hk
  refine ⟨q ^ n, pow_pos hq n, hn, ?_⟩
  simpa only [Nat.add_sub_of_le hk] using iterate n (k - L * n)

end Smith

-- ===== JointStable =====
namespace Smith
private theorem stable_digit {k c d n : ℕ} (hc : 0 < c)
    (hnd : ¬ c ∣ d) (hb : c*d < 10^k) (hn : 10^k ∣ (c*n+1)) :
    S (d*(n+1)) + S (d*n % 10^k) = S (d*n) + S (d*n % 10^k + d) := by
  have hr := Nat.mod_lt (d*n) (by positivity : 0 < (10:ℕ)^k)
  have hs : d*n % 10^k + d < 10^k := by
    by_contra! h
    let t := 10^k - d*n % 10^k
    have ht : t ≤ d := by unfold t; omega
    have ht' : d*n % 10^k + t = 10^k := by unfold t; omega
    have hdiv : 10^k ∣ d*n + t := by
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, ht', Nat.mod_self]
    have e : c*t ≡ d [MOD 10^k] := by
      have h1 : c * (d*n+t) ≡ 0 [MOD 10^k] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdiv c)
      have h2 : d * (c*n+1) ≡ 0 [MOD 10^k] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hn d)
      apply Nat.ModEq.add_left_cancel' (c*d*n)
      convert h1.trans h2.symm using 1 <;> ring
    have hct := lt_of_le_of_lt (Nat.mul_le_mul_left c ht) hb
    have hd' := lt_of_le_of_lt (Nat.le_mul_of_pos_left d hc) hb
    unfold Nat.ModEq at e
    rw [Nat.mod_eq_of_lt hct, Nat.mod_eq_of_lt hd'] at e
    exact hnd ⟨t, e.symm⟩
  have he : d*n / 10^k * 10^k + d*n % 10^k = d*n := by rw [mul_comm, Nat.div_add_mod]
  have he' : d*n / 10^k * 10^k + (d*n % 10^k + d) = d*(n+1) := by
    rw [← add_assoc, he, mul_add, mul_one]
  have h1 := S_append (a := d*n / 10^k) hr
  have h2 := S_append (a := d*n / 10^k) hs
  rw [he] at h1
  rw [he'] at h2
  omega
theorem stable {k c d n m : ℕ} (hc : 0 < c) (_hd : 0 < d) (hnd : ¬ c ∣ d)
    (hb : c*d < 10^k) (hu : Nat.Coprime c 10) (hn : 10^k ∣ (c*n+1)) (hm : 10^k ∣ (c*m+1)) :
    S (d*(n+1)) + S (d*m) = S (d*n) + S (d*(m+1)) := by
  have h : c*n+1 ≡ c*m+1 [MOD 10^k] :=
    (Nat.modEq_zero_iff_dvd.mpr hn).trans (Nat.modEq_zero_iff_dvd.mpr hm).symm
  have h' : n ≡ m [MOD 10^k] :=
    Nat.ModEq.cancel_left_of_coprime (hu.pow_right k).symm (Nat.ModEq.add_right_cancel' 1 h)
  have e : d*n % 10^k = d*m % 10^k := h'.mul_left d
  have a := stable_digit hc hnd hb hn
  have b := stable_digit hc hnd hb hm
  rw [e] at a
  omega
end Smith

