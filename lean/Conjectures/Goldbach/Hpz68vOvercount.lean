import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring
private lemma stirlingSecond_le_choose_mul_pow :
    ∀ n k : ℕ,
      Nat.stirlingSecond n k ≤ Nat.choose n k * k ^ (n - k) := by
  intro n
  induction n with
  | zero =>
      intro k
      by_cases hk : k = 0
      · subst k
        simp
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simp
  | succ n ih =>
      intro k
      by_cases hk0 : k = 0
      · subst k
        simp
      · by_cases hkn : k ≤ n
        · rw [Nat.stirlingSecond_succ_left n k hk0]
          have h1 := ih k
          have h2 := ih (k - 1)
          have hpow1 : k * (Nat.choose n k * k ^ (n - k)) =
              Nat.choose n k * k ^ (n + 1 - k) := by
            have hsub : n + 1 - k = (n - k) + 1 := by omega
            rw [hsub, Nat.pow_succ]
            ring
          have hpow2 : (k - 1) ^ (n - (k - 1)) ≤ k ^ (n + 1 - k) := by
            have hsub : n - (k - 1) = n + 1 - k := by omega
            rw [hsub]
            exact Nat.pow_le_pow_left (by omega : k - 1 ≤ k) _
          have h2mul : Nat.choose n (k - 1) * (k - 1) ^ (n - (k - 1)) ≤
              Nat.choose n (k - 1) * k ^ (n + 1 - k) :=
            Nat.mul_le_mul_left _ hpow2
          calc
            k * Nat.stirlingSecond n k + Nat.stirlingSecond n (k - 1)
                ≤ k * (Nat.choose n k * k ^ (n - k)) +
                    Nat.choose n (k - 1) * (k - 1) ^ (n - (k - 1)) := by
                  exact Nat.add_le_add (Nat.mul_le_mul_left k h1) h2
            _ = Nat.choose n k * k ^ (n + 1 - k) +
                    Nat.choose n (k - 1) * (k - 1) ^ (n - (k - 1)) := by
                  rw [hpow1]
            _ ≤ Nat.choose n k * k ^ (n + 1 - k) +
                    Nat.choose n (k - 1) * k ^ (n + 1 - k) := by
                  exact Nat.add_le_add_left h2mul _
            _ = Nat.choose (n + 1) k * k ^ (n + 1 - k) := by
                  rw [Nat.choose_succ_left n k (Nat.pos_of_ne_zero hk0)]
                  ring
        · by_cases hk : k = n + 1
          · subst k
            rw [Nat.stirlingSecond_self]
            simp
          · have hnk : n + 1 < k := by omega
            rw [Nat.stirlingSecond_eq_zero_of_lt hnk]
            exact Nat.zero_le _

private def altSum (s k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ) *
    ((s - j : ℕ) : ℤ)^k

private lemma altSum_succ (s k : ℕ) (hs : 0 < s) :
    altSum s (k+1) = (s : ℤ) * (altSum s k + altSum (s-1) k) := by
  dsimp only [altSum]
  have hsplit : ∀ j ∈ Finset.range (s+1),
      (-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^(k+1)
        = (s : ℤ) * ((-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^k)
          - (j : ℤ) * ((-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^k) := by
    intro j hj
    have hjs : j ≤ s := by
      have := Finset.mem_range.mp hj
      omega
    have hcast : ((s - j : ℕ) : ℤ) = (s : ℤ) - (j : ℤ) := Nat.cast_sub hjs
    rw [hcast]
    ring
  have hmain : (∑ j ∈ Finset.range (s+1),
        (-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^(k+1))
      = (s : ℤ) * (∑ j ∈ Finset.range (s+1),
          (-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^k)
        - ∑ j ∈ Finset.range (s+1),
          (j : ℤ) * ((-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^k) := by
    calc
      (∑ j ∈ Finset.range (s+1),
          (-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^(k+1))
          = ∑ j ∈ Finset.range (s+1),
              ((s : ℤ) * ((-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^k)
                - (j : ℤ) * ((-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^k)) := by
                apply Finset.sum_congr rfl
                intro j hj
                exact hsplit j hj
      _ = (s : ℤ) * (∑ j ∈ Finset.range (s+1),
            (-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^k)
          - ∑ j ∈ Finset.range (s+1),
            (j : ℤ) * ((-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^k) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsecond : (∑ j ∈ Finset.range (s+1),
        (j : ℤ) * ((-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^k))
      = - (s : ℤ) * (∑ l ∈ Finset.range s,
          (-1 : ℤ)^l * (Nat.choose (s-1) l : ℤ) * ((s - 1 - l : ℕ) : ℤ)^k) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ l ∈ Finset.range s,
        ((l + 1 : ℕ) : ℤ) * ((-1 : ℤ)^(l+1) * (Nat.choose s (l+1) : ℤ) *
            ((s - (l+1) : ℕ) : ℤ)^k)
          = - (s : ℤ) * ((-1 : ℤ)^l * (Nat.choose (s-1) l : ℤ) *
              ((s - 1 - l : ℕ) : ℤ)^k) := by
      intro l hl
      have hls : l < s := Finset.mem_range.mp hl
      have hsub : s - (l + 1) = s - 1 - l := by omega
      have hchoose : Nat.choose s (l+1) * (l+1) = s * Nat.choose (s-1) l := by
        have h := Nat.choose_mul (n := s) (k := l+1) (s := 1) (by omega : 1 ≤ l+1)
        rw [Nat.choose_one_right, Nat.choose_one_right] at h
        simpa [mul_comm] using h
      have hpow : (-1 : ℤ)^(l+1) = - (-1 : ℤ)^l := by rw [pow_succ]; ring
      rw [hsub, hpow]
      have hchooseZ : (Nat.choose s (l+1) : ℤ) * ((l+1 : ℕ) : ℤ) =
          (s : ℤ) * (Nat.choose (s-1) l : ℤ) := by
        exact_mod_cast hchoose
      -- rearrange
      calc
        ((l + 1 : ℕ) : ℤ) * (-(-1 : ℤ)^l * (Nat.choose s (l + 1) : ℤ) *
              ((s - 1 - l : ℕ) : ℤ)^k)
            = - (((l + 1 : ℕ) : ℤ) * (Nat.choose s (l + 1) : ℤ)) *
                ((-1 : ℤ)^l * ((s - 1 - l : ℕ) : ℤ)^k) := by ring
        _ = - ((s : ℤ) * (Nat.choose (s-1) l : ℤ)) *
                ((-1 : ℤ)^l * ((s - 1 - l : ℕ) : ℤ)^k) := by
                rw [mul_comm ((l + 1 : ℕ) : ℤ) (Nat.choose s (l + 1) : ℤ), hchooseZ]
        _ = - (s : ℤ) * ((-1 : ℤ)^l * (Nat.choose (s-1) l : ℤ) *
                ((s - 1 - l : ℕ) : ℤ)^k) := by ring
    calc
      (∑ l ∈ Finset.range s,
          ((l + 1 : ℕ) : ℤ) * ((-1 : ℤ)^(l+1) * (Nat.choose s (l+1) : ℤ) *
            ((s - (l+1) : ℕ) : ℤ)^k))
          = ∑ l ∈ Finset.range s,
              (- (s : ℤ) * ((-1 : ℤ)^l * (Nat.choose (s-1) l : ℤ) *
                ((s - 1 - l : ℕ) : ℤ)^k)) := by
                apply Finset.sum_congr rfl
                intro l hl
                exact hterm l hl
      _ = - (s : ℤ) * (∑ l ∈ Finset.range s,
            (-1 : ℤ)^l * (Nat.choose (s-1) l : ℤ) * ((s - 1 - l : ℕ) : ℤ)^k) := by
            rw [← Finset.mul_sum]
  rw [hmain, hsecond]
  rw [show (s - 1) + 1 = s by omega]
  ring

private lemma alt_binom_zero (s : ℕ) (hs : 0 < s) :
    (∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ)) = 0 := by
  have hpow : (1 + (-1 : ℤ)) ^ s = 0 := by
    rw [show (1 + (-1 : ℤ)) = 0 by ring]
    exact zero_pow (by omega : s ≠ 0)
  have hsum : (∑ m ∈ Finset.range (s+1),
      (-1 : ℤ)^(s - m) * (Nat.choose s m : ℤ)) = 0 := by
    have h := add_pow (1 : ℤ) (-1) s
    rw [hpow] at h
    have h' : (0 : ℤ) = ∑ m ∈ Finset.range (s+1),
        (-1 : ℤ)^(s - m) * (Nat.choose s m : ℤ) := by
      simpa only [one_pow, one_mul, Nat.cast_mul, Nat.cast_pow] using h
    exact h'.symm
  let f : ℕ → ℤ := fun j => (-1 : ℤ)^(s - j) * (Nat.choose s j : ℤ)
  have hrefl := Finset.sum_range_reflect f (s+1)
  have hleft : (∑ j ∈ Finset.range (s+1), f ((s+1) - 1 - j)) =
      ∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjs : j ≤ s := by
      have := Finset.mem_range.mp hj
      omega
    have hsub : s - ((s+1) - 1 - j) = j := by omega
    have hchoose : Nat.choose s ((s+1) - 1 - j) = Nat.choose s j := by
      have harg : (s+1) - 1 - j = s - j := by omega
      rw [harg]
      exact Nat.choose_symm hjs
    dsimp only [f]
    rw [hsub, hchoose]
  have hright : (∑ j ∈ Finset.range (s+1), f j) =
      ∑ j ∈ Finset.range (s+1), (-1 : ℤ)^(s - j) * (Nat.choose s j : ℤ) := rfl
  rw [hright] at hrefl
  rw [hsum] at hrefl
  rw [← hleft]
  exact hrefl

private lemma altSum_zero (s : ℕ) :
    altSum s 0 = (Nat.factorial s : ℤ) * (Nat.stirlingSecond 0 s : ℤ) := by
  by_cases hs : s = 0
  · subst s
    simp [altSum]
  · have hB := alt_binom_zero s (Nat.pos_of_ne_zero hs)
    have h0 : altSum s 0 =
        ∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ) := by
      dsimp only [altSum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_zero, mul_one]
    rw [h0, hB]
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
    simp

private lemma altSum_eq_factorial_stirling (k : ℕ) :
    ∀ s : ℕ, altSum s k = (Nat.factorial s : ℤ) * (Nat.stirlingSecond k s : ℤ) := by
  induction k with
  | zero =>
      intro s
      exact altSum_zero s
  | succ k ih =>
      intro s
      by_cases hs : s = 0
      · subst s
        have h0 : altSum 0 (k+1) = 0 := by
          dsimp only [altSum]
          simp [zero_pow (Nat.succ_ne_zero k)]
        rw [h0, Nat.stirlingSecond_succ_zero]
        simp
      · have hs' : 0 < s := Nat.pos_of_ne_zero hs
        rw [altSum_succ s k hs']
        rw [ih s, ih (s-1)]
        rw [Nat.stirlingSecond_succ_left k s hs]
        have hfact : (Nat.factorial s : ℤ) = (s : ℤ) * (Nat.factorial (s-1) : ℤ) := by
          have h := Nat.factorial_succ (s-1)
          rw [show s - 1 + 1 = s by omega] at h
          exact_mod_cast h
        rw [hfact]
        push_cast
        ring

private lemma sum_powersetCard_compl (n t : ℕ) (ht : t ≤ n) (f : Fin n → ℤ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
        ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, f i)
      = ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - t),
        ∏ i ∈ S, f i := by
  classical
  let I : Finset (Fin n) := Finset.univ
  have hI : I.card = n := by simp [I]
  apply Finset.sum_bij (fun S _ => I \ S)
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hS.1, hI, hS.2]
  · intro S1 hS1 S2 hS2 h
    rw [Finset.mem_powersetCard] at hS1 hS2
    have hcomp := congrArg (fun U => I \ U) h
    rwa [Finset.sdiff_sdiff_eq_self hS1.1, Finset.sdiff_sdiff_eq_self hS2.1] at hcomp
  · intro U hU
    rw [Finset.mem_powersetCard] at hU
    refine ⟨I \ U, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset, ?_⟩
      rw [Finset.card_sdiff_of_subset hU.1, hI, hU.2]
      omega
    · rw [Finset.sdiff_sdiff_eq_self hU.1]
  · intro S hS
    rfl

private lemma prod_X_add_C_expand (n s : ℕ) (q : Fin n → ℕ) :
    (∏ i : Fin n, (Polynomial.X + Polynomial.C (q i : ℤ)))
      = ∑ k ∈ Finset.range (n+1), Polynomial.C (
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∏ i ∈ (Finset.univ : Finset (Fin n)) \ T, ((q i : ℤ) - (s : ℤ))) *
        (Polynomial.X + Polynomial.C (s : ℤ))^k := by
  classical
  let I : Finset (Fin n) := Finset.univ
  have hIcard : I.card = n := by simp [I]
  change (∏ i ∈ I, (Polynomial.X + Polynomial.C (q i : ℤ))) = _
  have hprod_step : (∏ i ∈ I, (Polynomial.X + Polynomial.C (q i : ℤ)))
      = ∑ T ∈ I.powerset,
          (∏ i ∈ T, (Polynomial.X + Polynomial.C (s : ℤ))) *
          ∏ i ∈ I \ T, Polynomial.C ((q i : ℤ) - (s : ℤ)) := by
    have hrew : (∏ i ∈ I, (Polynomial.X + Polynomial.C (q i : ℤ)))
        = ∏ i ∈ I, ((Polynomial.X + Polynomial.C (s : ℤ)) +
            Polynomial.C ((q i : ℤ) - (s : ℤ))) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Polynomial.C_sub]
      ring
    rw [hrew]
    exact Finset.prod_add (fun i => Polynomial.X + Polynomial.C (s : ℤ))
      (fun i => Polynomial.C ((q i : ℤ) - (s : ℤ))) I
  rw [hprod_step, Finset.sum_powerset]
  simp only [hIcard]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    (∑ T ∈ Finset.powersetCard k I,
        (∏ i ∈ T, (Polynomial.X + Polynomial.C (s : ℤ))) *
          ∏ i ∈ I \ T, Polynomial.C ((q i : ℤ) - (s : ℤ)))
        = ∑ T ∈ Finset.powersetCard k I,
            (Polynomial.X + Polynomial.C (s : ℤ))^k *
              Polynomial.C (∏ i ∈ I \ T, ((q i : ℤ) - (s : ℤ))) := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [Finset.mem_powersetCard] at hT
          rw [Finset.prod_const, hT.2]
          rw [← map_prod Polynomial.C (fun i => ((q i : ℤ) - (s : ℤ))) (I \ T)]
    _ = (Polynomial.X + Polynomial.C (s : ℤ))^k *
          ∑ T ∈ Finset.powersetCard k I,
            Polynomial.C (∏ i ∈ I \ T, ((q i : ℤ) - (s : ℤ))) := by
          rw [Finset.mul_sum]
    _ = (Polynomial.X + Polynomial.C (s : ℤ))^k *
          Polynomial.C (∑ T ∈ Finset.powersetCard k I,
            ∏ i ∈ I \ T, ((q i : ℤ) - (s : ℤ))) := by
          rw [← map_sum Polynomial.C]
    _ = Polynomial.C (∑ T ∈ Finset.powersetCard k I,
            ∏ i ∈ I \ T, ((q i : ℤ) - (s : ℤ))) *
          (Polynomial.X + Polynomial.C (s : ℤ))^k := by ring

private lemma E0_eq_sum (n s : ℕ) (q : Fin n → ℕ) (hs : s ≤ n) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, (q i : ℤ))
      = ∑ k ∈ Finset.range (n+1),
          (Nat.choose k s : ℤ) * (s : ℤ)^(k - s) *
            (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, ((q i : ℤ) - (s : ℤ))) := by
  classical
  let P : Polynomial ℤ :=
    ∏ i : Fin n, (Polynomial.X + Polynomial.C (q i : ℤ))
  have hPcoeff : P.coeff s =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, (q i : ℤ) := by
    have h := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin n))
      (fun i => (q i : ℤ)) (k := s) (by simpa using hs)
    have hcomp := sum_powersetCard_compl n s hs (fun i => (q i : ℤ))
    dsimp only [P]
    rw [h]
    simpa using hcomp.symm
  have hPexpand := prod_X_add_C_expand n s q
  calc
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, (q i : ℤ))
        = P.coeff s := hPcoeff.symm
    _ = (∑ k ∈ Finset.range (n+1), Polynomial.C (
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∏ i ∈ (Finset.univ : Finset (Fin n)) \ T, ((q i : ℤ) - (s : ℤ))) *
        (Polynomial.X + Polynomial.C (s : ℤ))^k).coeff s := by
          rw [← hPexpand]
    _ = ∑ k ∈ Finset.range (n+1),
          (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∏ i ∈ (Finset.univ : Finset (Fin n)) \ T, ((q i : ℤ) - (s : ℤ))) *
            ((Polynomial.X + Polynomial.C (s : ℤ))^k).coeff s := by
          rw [Polynomial.finsetSum_coeff]
          apply Finset.sum_congr rfl
          intro k hk
          rw [Polynomial.coeff_C_mul]
    _ = ∑ k ∈ Finset.range (n+1),
          (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∏ i ∈ (Finset.univ : Finset (Fin n)) \ T, ((q i : ℤ) - (s : ℤ))) *
            ((s : ℤ)^(k - s) * (Nat.choose k s : ℤ)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Polynomial.coeff_X_add_C_pow]
    _ = ∑ k ∈ Finset.range (n+1),
          (Nat.choose k s : ℤ) * (s : ℤ)^(k - s) *
            (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, ((q i : ℤ) - (s : ℤ))) := by
          apply Finset.sum_congr rfl
          intro k hk
          ring

private lemma prod_sub_eq_sum_E (n s j : ℕ) (q : Fin n → ℕ) (hjs : j ≤ s) :
    (∏ i : Fin n, ((q i : ℤ) - (j : ℤ)))
      = ∑ k ∈ Finset.range (n+1),
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, ((q i : ℤ) - (s : ℤ))) *
          ((s - j : ℕ) : ℤ)^k := by
  classical
  let I : Finset (Fin n) := Finset.univ
  have hIcard : I.card = n := by simp [I]
  have hcast : ((s : ℤ) - (j : ℤ)) = ((s - j : ℕ) : ℤ) := (Nat.cast_sub hjs).symm
  change (∏ i ∈ I, ((q i : ℤ) - (j : ℤ))) = _
  have hstep : (∏ i ∈ I, ((q i : ℤ) - (j : ℤ)))
      = ∏ i ∈ I, (((s - j : ℕ) : ℤ) + ((q i : ℤ) - (s : ℤ))) := by
    apply Finset.prod_congr rfl
    intro i hi
    have h' : ((q i : ℤ) - (j : ℤ)) =
        ((s : ℤ) - (j : ℤ)) + ((q i : ℤ) - (s : ℤ)) := by ring
    rw [h', hcast]
  rw [hstep]
  have hprod := Finset.prod_add (fun i => (((s - j : ℕ) : ℤ)))
    (fun i => ((q i : ℤ) - (s : ℤ))) I
  rw [hprod, Finset.sum_powerset]
  simp only [hIcard]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    (∑ T ∈ Finset.powersetCard k I,
        (∏ i ∈ T, ((s - j : ℕ) : ℤ)) * ∏ i ∈ I \ T, ((q i : ℤ) - (s : ℤ)))
        = ∑ T ∈ Finset.powersetCard k I,
            ((s - j : ℕ) : ℤ)^k * ∏ i ∈ I \ T, ((q i : ℤ) - (s : ℤ)) := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [Finset.mem_powersetCard] at hT
          rw [Finset.prod_const, hT.2]
    _ = ((s - j : ℕ) : ℤ)^k *
          ∑ T ∈ Finset.powersetCard k I,
            ∏ i ∈ I \ T, ((q i : ℤ) - (s : ℤ)) := by
          rw [Finset.mul_sum]
    _ = (∑ T ∈ Finset.powersetCard k I,
          ∏ i ∈ I \ T, ((q i : ℤ) - (s : ℤ))) * ((s - j : ℕ) : ℤ)^k := by ring

private lemma C_eq_sum (n s : ℕ) (q : Fin n → ℕ) :
    (∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ) *
        ∏ i : Fin n, ((q i : ℤ) - (j : ℤ)))
      = ∑ k ∈ Finset.range (n+1), altSum s k *
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∏ i ∈ (Finset.univ : Finset (Fin n)) \ S, ((q i : ℤ) - (s : ℤ))) := by
  classical
  let I : Finset (Fin n) := Finset.univ
  let Ek : ℕ → ℤ := fun k =>
    ∑ S ∈ I.powersetCard k, ∏ i ∈ I \ S, ((q i : ℤ) - (s : ℤ))
  change (∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ) *
      ∏ i : Fin n, ((q i : ℤ) - (j : ℤ)))
    = ∑ k ∈ Finset.range (n+1), altSum s k * Ek k
  calc
    (∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ) *
        ∏ i : Fin n, ((q i : ℤ) - (j : ℤ)))
        = ∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ) *
            (∑ k ∈ Finset.range (n+1), Ek k * ((s - j : ℕ) : ℤ)^k) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [prod_sub_eq_sum_E n s j q (by
            have := Finset.mem_range.mp hj
            omega)]
    _ = ∑ j ∈ Finset.range (s+1), ∑ k ∈ Finset.range (n+1),
          (-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^k * Ek k := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring
    _ = ∑ k ∈ Finset.range (n+1), ∑ j ∈ Finset.range (s+1),
          (-1 : ℤ)^j * (Nat.choose s j : ℤ) * ((s - j : ℕ) : ℤ)^k * Ek k := by
          rw [Finset.sum_comm]
    _ = ∑ k ∈ Finset.range (n+1), altSum s k * Ek k := by
          apply Finset.sum_congr rfl
          intro k hk
          dsimp only [altSum]
          rw [Finset.sum_mul]

theorem Conjectures.Goldbach.Hpz68vOvercount : (by
  classical
  exact
    ∀ (n s : ℕ) (q : Fin n → ℕ), (∀ i, 0 < q i ∧ s ≤ q i) →
      let I := (Finset.univ : Finset (Fin n))
      let E := fun (t h : ℕ) => ∑ S ∈ I.powersetCard t, ∏ i ∈ I \ S, ((q i : ℤ) - (h : ℤ))
      let C := ∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ) *
        ∏ i, ((q i : ℤ)-(j : ℤ))
      0 ≤ C ∧ C + (Nat.factorial s : ℤ) * (Nat.choose (s+1) 2 : ℤ) * E (s+1) s ≤
        (Nat.factorial s : ℤ) * E s 0) := by
  classical
  intro n s q hq
  dsimp only
  let I : Finset (Fin n) := Finset.univ
  let E : ℕ → ℕ → ℤ := fun t h =>
    ∑ S ∈ I.powersetCard t, ∏ i ∈ I \ S, ((q i : ℤ) - (h : ℤ))
  let C : ℤ := ∑ j ∈ Finset.range (s+1), (-1 : ℤ)^j * (Nat.choose s j : ℤ) *
    ∏ i, ((q i : ℤ) - (j : ℤ))
  change 0 ≤ C ∧ C + (Nat.factorial s : ℤ) * (Nat.choose (s+1) 2 : ℤ) * E (s+1) s ≤
    (Nat.factorial s : ℤ) * E s 0
  have hIcard : I.card = n := by simp [I]
  have hE_nonneg : ∀ k, 0 ≤ E k s := by
    intro k
    dsimp only [E]
    apply Finset.sum_nonneg
    intro S hS
    apply Finset.prod_nonneg
    intro i hi
    have hqi := hq i
    have hsi : (s : ℤ) ≤ (q i : ℤ) := by exact_mod_cast hqi.2
    exact sub_nonneg.mpr hsi
  have hC_expand : C = ∑ k ∈ Finset.range (n+1), altSum s k * E k s := by
    dsimp only [C, E, I]
    exact C_eq_sum n s q
  have hC_nonneg : 0 ≤ C := by
    rw [hC_expand]
    apply Finset.sum_nonneg
    intro k hk
    have halt : 0 ≤ altSum s k := by
      rw [altSum_eq_factorial_stirling k s]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact mul_nonneg halt (hE_nonneg k)
  have hcoeff_le : ∀ k : ℕ, altSum s k ≤
      (Nat.factorial s : ℤ) * ((Nat.choose k s : ℤ) * (s : ℤ)^(k - s)) := by
    intro k
    have hS := stirlingSecond_le_choose_mul_pow k s
    have hSint : (Nat.stirlingSecond k s : ℤ) ≤
        (Nat.choose k s : ℤ) * (s : ℤ)^(k - s) := by
      exact_mod_cast hS
    rw [altSum_eq_factorial_stirling k s]
    exact mul_le_mul_of_nonneg_left hSint (Nat.cast_nonneg _)
  have hE0_expand : s ≤ n → E s 0 =
      ∑ k ∈ Finset.range (n+1),
        (Nat.choose k s : ℤ) * (s : ℤ)^(k - s) * E k s := by
    intro hs
    dsimp only [E, I]
    simpa only [Nat.cast_zero, sub_zero] using E0_eq_sum n s q hs
  by_cases hns : n < s
  · have hC_zero : C = 0 := by
      rw [hC_expand]
      apply Finset.sum_eq_zero
      intro k hk
      have hkr := Finset.mem_range.mp hk
      have hks : k < s := by omega
      rw [altSum_eq_factorial_stirling k s, Nat.stirlingSecond_eq_zero_of_lt hks]
      ring
    have hE0_zero : E s 0 = 0 := by
      dsimp only [E]
      have hempty : I.powersetCard s = ∅ := by
        rw [Finset.powersetCard_eq_empty]
        rw [hIcard]
        omega
      rw [hempty]
      simp
    have hE1_zero : E (s+1) s = 0 := by
      dsimp only [E]
      have hempty : I.powersetCard (s+1) = ∅ := by
        rw [Finset.powersetCard_eq_empty]
        rw [hIcard]
        omega
      rw [hempty]
      simp
    refine ⟨hC_nonneg, ?_⟩
    rw [hC_zero, hE0_zero, hE1_zero]
    simp
  · have hsn : s ≤ n := by omega
    have hE0 := hE0_expand hsn
    by_cases hneq : n = s
    · have hE1_zero : E (s+1) s = 0 := by
        dsimp only [E]
        have hempty : I.powersetCard (s+1) = ∅ := by
          rw [Finset.powersetCard_eq_empty]
          rw [hIcard, hneq]
          omega
        rw [hempty]
        simp
      have hle : C ≤ (Nat.factorial s : ℤ) * E s 0 := by
        rw [hC_expand, hE0, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        have hlecoef := hcoeff_le k
        have hE := hE_nonneg k
        calc
          altSum s k * E k s ≤ ((Nat.factorial s : ℤ) *
              ((Nat.choose k s : ℤ) * (s : ℤ)^(k - s))) * E k s :=
                mul_le_mul_of_nonneg_right hlecoef hE
          _ = (Nat.factorial s : ℤ) *
              ((Nat.choose k s : ℤ) * (s : ℤ)^(k - s) * E k s) := by ring
      refine ⟨hC_nonneg, ?_⟩
      rw [hE1_zero, mul_zero, add_zero]
      exact hle
    · have hsn_lt : s < n := by omega
      have hExtra : (Nat.factorial s : ℤ) * (Nat.choose (s+1) 2 : ℤ) * E (s+1) s =
          ∑ k ∈ Finset.range (n+1),
            (if k = s+1 then (Nat.factorial s : ℤ) * (Nat.choose (s+1) 2 : ℤ) else 0) * E k s := by
        rw [Finset.sum_eq_single (s+1)]
        · simp
        · intro k hk hne
          simp [hne]
        · intro hnot
          rw [Finset.mem_range] at hnot
          omega
      have hcoeff_eq : altSum s (s+1) + (Nat.factorial s : ℤ) * (Nat.choose (s+1) 2 : ℤ) =
          (Nat.factorial s : ℤ) * ((Nat.choose (s+1) s : ℤ) * (s : ℤ)^((s+1) - s)) := by
        rw [altSum_eq_factorial_stirling (s+1) s, Nat.stirlingSecond_succ_self_left s]
        have hchoose : Nat.choose (s+1) s = s+1 := Nat.choose_succ_self_right s
        have hsub : (s+1) - s = 1 := by omega
        have hchoose2 : (2 : ℤ) * (Nat.choose (s+1) 2 : ℤ) = ((s+1 : ℕ) : ℤ) * (s : ℤ) := by
          have h := Nat.choose_mul (n := s+1) (k := 2) (s := 1) (by omega : 1 ≤ 2)
          rw [Nat.choose_one_right, Nat.choose_one_right] at h
          have h1 : s + 1 - 1 = s := by omega
          have h2 : 2 - 1 = 1 := by omega
          rw [h1, h2, Nat.choose_one_right] at h
          have hZ : ((Nat.choose (s+1) 2 : ℕ) : ℤ) * (2 : ℤ) =
              ((s+1 : ℕ) : ℤ) * (s : ℤ) := by
            exact_mod_cast h
          simpa [mul_comm] using hZ
        rw [hchoose, hsub, pow_one]
        rw [← hchoose2]
        ring
      have hle : C + (Nat.factorial s : ℤ) * (Nat.choose (s+1) 2 : ℤ) * E (s+1) s ≤
          (Nat.factorial s : ℤ) * E s 0 := by
        rw [hC_expand, hE0, hExtra, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro k hk
        by_cases hk1 : k = s+1
        · subst k
          rw [ite_eq_left rfl, ← add_mul, hcoeff_eq]
          apply le_of_eq
          ring
        · simp only [ite_eq_right hk1, zero_mul, add_zero]
          have hlecoef := hcoeff_le k
          have hE := hE_nonneg k
          calc
            altSum s k * E k s ≤ ((Nat.factorial s : ℤ) *
                ((Nat.choose k s : ℤ) * (s : ℤ)^(k - s))) * E k s :=
                  mul_le_mul_of_nonneg_right hlecoef hE
            _ = (Nat.factorial s : ℤ) *
                ((Nat.choose k s : ℤ) * (s : ℤ)^(k - s) * E k s) := by ring
      refine ⟨hC_nonneg, hle⟩
