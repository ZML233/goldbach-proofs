import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Hpi18sWindowPairingAux

open Finset

private lemma real_sum_comm {α β : Type*} [DecidableEq α] (s : Finset α) (t : Finset β)
    (f : α → β → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
      rw [Finset.sum_insert hau, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_insert hau]

private lemma real_sum_nonneg {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ ∑ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      rw [Finset.sum_insert hat]
      exact add_nonneg (hf a (Finset.mem_insert_self a t))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma real_sum_le_sum {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℝ)
    (h : ∀ a ∈ s, f a ≤ g a) : ∑ a ∈ s, f a ≤ ∑ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      exact add_le_add (h a (Finset.mem_insert_self a t))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma real_abs_sum_le {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    |∑ a ∈ s, f a| ≤ ∑ a ∈ s, |f a| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      exact le_trans (abs_add_le _ _) (add_le_add (le_refl _) ih)

private lemma real_prod_nonneg {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ ∏ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      rw [Finset.prod_insert hat]
      exact mul_nonneg (hf a (Finset.mem_insert_self a t))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma real_sum_mul_sq_le (s : Finset ℕ) (u v : ℕ → ℝ) :
    (∑ r ∈ s, u r * v r) ^ 2 ≤ (∑ r ∈ s, u r ^ 2) * (∑ r ∈ s, v r ^ 2) := by
  have hnonneg : 0 ≤ ∑ r ∈ s, ∑ q ∈ s, (u r * v q - u q * v r) ^ 2 :=
    real_sum_nonneg s _ fun r _ => real_sum_nonneg s _ fun q _ => sq_nonneg _
  have hterm : ∀ r ∈ s, ∀ q ∈ s,
      (u r * v q - u q * v r) ^ 2 =
        (u r ^ 2 * v q ^ 2 + u q ^ 2 * v r ^ 2) - 2 * ((u r * v r) * (u q * v q)) := by
    intro r _ q _
    ring
  have hexp :
      (∑ r ∈ s, ∑ q ∈ s, (u r * v q - u q * v r) ^ 2) =
        2 * ((∑ r ∈ s, u r ^ 2) * (∑ r ∈ s, v r ^ 2) - (∑ r ∈ s, u r * v r) ^ 2) := by
    have h1 : (∑ r ∈ s, ∑ q ∈ s, (u r * v q - u q * v r) ^ 2) =
        (∑ r ∈ s, ∑ q ∈ s, u r ^ 2 * v q ^ 2) +
        (∑ r ∈ s, ∑ q ∈ s, u q ^ 2 * v r ^ 2) -
        2 * (∑ r ∈ s, ∑ q ∈ s, (u r * v r) * (u q * v q)) := by
      calc ∑ r ∈ s, ∑ q ∈ s, (u r * v q - u q * v r) ^ 2
          = ∑ r ∈ s, ∑ q ∈ s,
              ((u r ^ 2 * v q ^ 2 + u q ^ 2 * v r ^ 2) - 2 * ((u r * v r) * (u q * v q))) :=
            Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun q hq => hterm r hr q hq
        _ = ∑ r ∈ s, ((∑ q ∈ s, (u r ^ 2 * v q ^ 2 + u q ^ 2 * v r ^ 2)) -
              ∑ q ∈ s, 2 * ((u r * v r) * (u q * v q))) :=
            Finset.sum_congr rfl fun r _ => Finset.sum_sub_distrib _ _
        _ = (∑ r ∈ s, ∑ q ∈ s, (u r ^ 2 * v q ^ 2 + u q ^ 2 * v r ^ 2)) -
              ∑ r ∈ s, ∑ q ∈ s, 2 * ((u r * v r) * (u q * v q)) :=
            Finset.sum_sub_distrib _ _
        _ = ((∑ r ∈ s, ∑ q ∈ s, u r ^ 2 * v q ^ 2) +
              ∑ r ∈ s, ∑ q ∈ s, u q ^ 2 * v r ^ 2) -
              2 * ∑ r ∈ s, ∑ q ∈ s, (u r * v r) * (u q * v q) := by
            congr 1
            · calc ∑ r ∈ s, ∑ q ∈ s, (u r ^ 2 * v q ^ 2 + u q ^ 2 * v r ^ 2)
                  = ∑ r ∈ s, ((∑ q ∈ s, u r ^ 2 * v q ^ 2) + ∑ q ∈ s, u q ^ 2 * v r ^ 2) :=
                    Finset.sum_congr rfl fun r _ => Finset.sum_add_distrib
                _ = (∑ r ∈ s, ∑ q ∈ s, u r ^ 2 * v q ^ 2) + ∑ r ∈ s, ∑ q ∈ s, u q ^ 2 * v r ^ 2 :=
                    Finset.sum_add_distrib
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
    have ha : (∑ r ∈ s, ∑ q ∈ s, u r ^ 2 * v q ^ 2) =
        (∑ r ∈ s, u r ^ 2) * (∑ q ∈ s, v q ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
    have hb : (∑ r ∈ s, ∑ q ∈ s, u q ^ 2 * v r ^ 2) =
        (∑ r ∈ s, u r ^ 2) * (∑ q ∈ s, v q ^ 2) := by
      rw [real_sum_comm]
      exact ha
    have hc : (∑ r ∈ s, ∑ q ∈ s, (u r * v r) * (u q * v q)) =
        (∑ r ∈ s, u r * v r) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
    rw [h1, ha, hb, hc]
    ring
  rw [hexp] at hnonneg
  linarith

private lemma nat_prod_pos (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) : 0 < ∏ p ∈ P, p := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
      rw [Finset.prod_insert hpS]
      exact Nat.mul_pos (hP p (Finset.mem_insert_self p S))
        (ih fun q hq => hP q (Finset.mem_insert_of_mem hq))

private lemma nat_dvd_prod_of_mem (P : Finset ℕ) {p : ℕ} (hp : p ∈ P) :
    p ∣ ∏ q ∈ P, q := by
  induction P using Finset.induction_on with
  | empty => cases hp
  | insert q S hqS ih =>
      rw [Finset.prod_insert hqS]
      rcases Finset.mem_insert.mp hp with rfl | hS
      · exact dvd_mul_right p _
      · exact dvd_mul_of_dvd_right (ih hS) q

private lemma prime_coprime_prod {p : ℕ} (hp : Nat.Prime p) (P : Finset ℕ)
    (hpP : p ∉ P) (hP : ∀ q ∈ P, Nat.Prime q) :
    Nat.Coprime p (∏ q ∈ P, q) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert q S hqS ih =>
      have hq : Nat.Prime q := hP q (Finset.mem_insert_self q S)
      have hp_ne_q : p ≠ q := fun h => hpP (h ▸ Finset.mem_insert_self q S)
      have hp_not_S : p ∉ S := fun h => hpP (Finset.mem_insert_of_mem h)
      have hS : ∀ r ∈ S, Nat.Prime r := fun r hr => hP r (Finset.mem_insert_of_mem hr)
      have hcop_pq : Nat.Coprime p q := by
        refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
        rcases hq.eq_one_or_self_of_dvd p hdvd with h1 | heq
        · exact hp.ne_one h1
        · exact hp_ne_q heq
      rw [Finset.prod_insert hqS]
      exact hcop_pq.mul_right (ih hp_not_S hS)

private lemma sum_range_mul_prod {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q)
    (hcop : Nat.Coprime p Q) (fp fQ : ℕ → ℝ)
    (hfp : ∀ x : ℕ, fp x = fp (x % p))
    (hfQ : ∀ x : ℕ, fQ x = fQ (x % Q)) :
    (∑ x ∈ Finset.range (p * Q), fp x * fQ x) =
      (∑ a ∈ Finset.range p, fp a) * (∑ b ∈ Finset.range Q, fQ b) := by
  have hprod : (∑ a ∈ Finset.range p, fp a) * (∑ b ∈ Finset.range Q, fQ b) =
      ∑ ab ∈ Finset.range p ×ˢ Finset.range Q, fp ab.1 * fQ ab.2 := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  rw [hprod]
  refine Finset.sum_bij (fun x _ => (x % p, x % Q)) ?_ ?_ ?_ ?_
  · intro x _
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨Nat.mod_lt x hp, Nat.mod_lt x hQ⟩
  · intro x hx y hy hxy
    rw [Finset.mem_range] at hx hy
    have hp_eq : x % p = y % p := congrArg Prod.fst hxy
    have hQ_eq : x % Q = y % Q := congrArg Prod.snd hxy
    have hmod : x ≡ y [MOD p * Q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp_eq, hQ_eq⟩
    change x % (p * Q) = y % (p * Q) at hmod
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hmod
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
    rcases hab with ⟨ha, hb⟩
    let z := Nat.chineseRemainder hcop a b
    have hzp : z.1 % p = a := Eq.trans z.2.1 (Nat.mod_eq_of_lt ha)
    have hzQ : z.1 % Q = b := Eq.trans z.2.2 (Nat.mod_eq_of_lt hb)
    let x := z.1 % (p * Q)
    have hxp : x % p = a := by
      dsimp [x]
      rw [Nat.mod_mod_of_dvd z.1 (dvd_mul_right p Q)]
      exact hzp
    have hxQ : x % Q = b := by
      dsimp [x]
      rw [Nat.mod_mod_of_dvd z.1 (dvd_mul_left Q p)]
      exact hzQ
    exact ⟨x, Finset.mem_range.mpr (Nat.mod_lt z.1 (Nat.mul_pos hp hQ)), Prod.ext hxp hxQ⟩
  · intro x _
    rw [← hfp x, ← hfQ x]

private lemma crt_sum_prod (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (φ : ℕ → ℕ → ℝ) (hφ : ∀ p ∈ S, ∀ x : ℕ, φ p x = φ p (x % p)) :
    (∑ r ∈ Finset.range (∏ p ∈ S, p), ∏ p ∈ S, φ p r) =
      ∏ p ∈ S, ∑ r ∈ Finset.range p, φ p r := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
      have hp : Nat.Prime p := hS p (Finset.mem_insert_self p T)
      have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hφT : ∀ q ∈ T, ∀ x : ℕ, φ q x = φ q (x % q) :=
        fun q hq => hφ q (Finset.mem_insert_of_mem hq)
      have hih := ih hT hφT
      let Q : ℕ := ∏ q ∈ T, q
      have hQ_pos : 0 < Q := nat_prod_pos T fun q hq => (hT q hq).pos
      have hcop : Nat.Coprime p Q := prime_coprime_prod hp T hpT hT
      have hfp : ∀ x : ℕ, φ p x = φ p (x % p) := hφ p (Finset.mem_insert_self p T)
      have hfQ : ∀ x : ℕ, (∏ q ∈ T, φ q x) = ∏ q ∈ T, φ q (x % Q) := by
        intro x
        refine Finset.prod_congr rfl fun q hq => ?_
        have hmod : (x % Q) % q = x % q :=
          Nat.mod_mod_of_dvd x (nat_dvd_prod_of_mem T hq)
        rw [hφT q hq x, hφT q hq (x % Q), hmod]
      rw [Finset.prod_insert hpT, Finset.prod_insert hpT]
      have hrewrite :
          (∑ r ∈ Finset.range (p * Q), ∏ q ∈ insert p T, φ q r) =
            ∑ r ∈ Finset.range (p * Q), φ p r * ∏ q ∈ T, φ q r :=
        Finset.sum_congr rfl fun r _ => Finset.prod_insert hpT
      rw [hrewrite, sum_range_mul_prod hp.pos hQ_pos hcop (φ p) (fun r => ∏ q ∈ T, φ q r) hfp hfQ, hih]

private lemma single_prime_orthog {p : ℕ} (hp : 0 < p) (x y : ℕ) :
    (∑ r ∈ Finset.range p,
        ((if x % p = r % p then (p : ℝ) else 0) - 1) *
        ((if y % p = r % p then (p : ℝ) else 0) - 1)) =
      (p : ℝ) * ((if x % p = y % p then (p : ℝ) else 0) - 1) := by
  have h1 :
      (∑ r ∈ Finset.range p,
          ((if x % p = r % p then (p : ℝ) else 0) - 1) *
          ((if y % p = r % p then (p : ℝ) else 0) - 1)) =
        ∑ r ∈ Finset.range p,
          (((if x % p = r ∧ y % p = r then (p : ℝ) ^ 2 else 0) + 1) -
            ((if x % p = r then (p : ℝ) else 0) + (if y % p = r then (p : ℝ) else 0))) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrp : r % p = r := Nat.mod_eq_of_lt (Finset.mem_range.mp hr)
    rw [hrp]
    by_cases hx : x % p = r <;> by_cases hy : y % p = r
    · simp [hx, hy]; ring
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hx_mem : x % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt x hp)
  have hy_mem : y % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt y hp)
  have hsum_x : (∑ r ∈ Finset.range p, if x % p = r then (p : ℝ) else 0) = (p : ℝ) := by
    simp [hx_mem]
  have hsum_y : (∑ r ∈ Finset.range p, if y % p = r then (p : ℝ) else 0) = (p : ℝ) := by
    simp [hy_mem]
  have hsum_1 : (∑ _r ∈ Finset.range p, (1 : ℝ)) = (p : ℝ) := by
    simp
  have hsum_xy : (∑ r ∈ Finset.range p, if x % p = r ∧ y % p = r then (p : ℝ) ^ 2 else 0) =
      if x % p = y % p then (p : ℝ) ^ 2 else 0 := by
    by_cases hxy : x % p = y % p
    · have hcond : ∀ r ∈ Finset.range p,
          (if x % p = r ∧ y % p = r then (p : ℝ) ^ 2 else 0) =
            if x % p = r then (p : ℝ) ^ 2 else 0 := by
        intro r _
        rw [← hxy]
        simp
      rw [Finset.sum_congr rfl hcond]
      simp [hxy, hy_mem]
    · have hcond : ∀ r ∈ Finset.range p,
          (if x % p = r ∧ y % p = r then (p : ℝ) ^ 2 else 0) = 0 := by
        intro r _
        have : ¬ (x % p = r ∧ y % p = r) := fun ⟨h1, h2⟩ => hxy (h1.trans h2.symm)
        simp [this]
      rw [Finset.sum_congr rfl hcond]
      simp [hxy]
  rw [hsum_xy, hsum_1, hsum_x, hsum_y]
  by_cases hxy : x % p = y % p
  · simp [hxy]; ring
  · simp [hxy]

private lemma mod_lt_two_mul {x p : ℕ} (hx : x < 2 * p) :
    x % p = if x < p then x else x - p := by
  by_cases h : x < p
  · simp [h, Nat.mod_eq_of_lt h]
  · simp [h]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma mul_two_mod_eq_iff {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (a b : ℕ) :
    (2 * a) % p = (2 * b) % p ↔ a % p = b % p := by
  have hp_pos : 0 < p := hp.pos
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  constructor
  · intro heq
    have ha : a % p < p := Nat.mod_lt a hp_pos
    have hb : b % p < p := Nat.mod_lt b hp_pos
    have h1 : (2 * (a % p)) % p = (2 * (b % p)) % p := by
      calc (2 * (a % p)) % p = (2 * a) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = (2 * b) % p := heq
        _ = (2 * (b % p)) % p := by symm; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have ha' := mod_lt_two_mul (x := 2 * (a % p)) (p := p) (by omega)
    have hb' := mod_lt_two_mul (x := 2 * (b % p)) (p := p) (by omega)
    rw [ha', hb'] at h1
    split_ifs at h1 <;> omega
  · intro h
    calc (2 * a) % p = (2 % p * (a % p)) % p := Nat.mul_mod 2 a p
      _ = (2 % p * (b % p)) % p := by rw [h]
      _ = (2 * b) % p := (Nat.mul_mod 2 b p).symm

private lemma prod_sub_eq_sum_powerset (P : Finset ℕ) (α β : ℕ → ℝ) :
    (∏ p ∈ P, (α p - β p)) =
      ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * (∏ p ∈ P \ S, α p) * (∏ p ∈ S, β p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
      rw [Finset.prod_insert hpT, ih, Finset.powerset_insert]
      have hdisj : Disjoint T.powerset (T.powerset.image (insert p)) := by
        rw [Finset.disjoint_left]
        intro S hS1 hS2
        rw [Finset.mem_powerset] at hS1
        rw [Finset.mem_image] at hS2
        rcases hS2 with ⟨U, _, rfl⟩
        exact hpT (hS1 (Finset.mem_insert_self p U))
      rw [Finset.sum_union hdisj]
      have hinj : Set.InjOn (insert p) (T.powerset : Set (Finset ℕ)) := by
        intro S1 hS1 S2 hS2 heq
        have hp1 : p ∉ S1 := fun h => hpT (Finset.mem_powerset.mp hS1 h)
        have hp2 : p ∉ S2 := fun h => hpT (Finset.mem_powerset.mp hS2 h)
        have h1 : (insert p S1).erase p = S1 := Finset.erase_insert hp1
        have h2 : (insert p S2).erase p = S2 := Finset.erase_insert hp2
        rw [← h1, ← h2, heq]
      rw [Finset.sum_image hinj]
      have hsum1 :
          (∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card * (∏ q ∈ insert p T \ S, α q) * (∏ q ∈ S, β q)) =
            α p * ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card * (∏ q ∈ T \ S, α q) * (∏ q ∈ S, β q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hpS : p ∉ S := fun h => hpT (Finset.mem_powerset.mp hS h)
        have hsdiff : insert p T \ S = insert p (T \ S) := by
          ext q
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hqT, hqS⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hqT, hqS⟩
          · rintro (rfl | ⟨hqT, hqS⟩)
            · exact ⟨Or.inl rfl, hpS⟩
            · exact ⟨Or.inr hqT, hqS⟩
        have hpTS : p ∉ T \ S := fun h => hpT (Finset.mem_sdiff.mp h).1
        rw [hsdiff, Finset.prod_insert hpTS]
        ring
      have hsum2 :
          (∑ S ∈ T.powerset,
              (-1 : ℝ) ^ (insert p S).card *
                (∏ q ∈ insert p T \ insert p S, α q) * (∏ q ∈ insert p S, β q)) =
            -(β p * ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card * (∏ q ∈ T \ S, α q) * (∏ q ∈ S, β q)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hpS : p ∉ S := fun h => hpT (Finset.mem_powerset.mp hS h)
        have hsdiff : insert p T \ insert p S = T \ S := by
          ext q
          simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
          constructor
          · rintro ⟨rfl | hqT, hqp, hqS⟩
            · exact (hqp rfl).elim
            · exact ⟨hqT, hqS⟩
          · rintro ⟨hqT, hqS⟩
            exact ⟨Or.inr hqT, fun h => hpT (h ▸ hqT), hqS⟩
        rw [hsdiff, Finset.card_insert_of_notMem hpS, Finset.prod_insert hpS, pow_succ]
        ring
      rw [hsum1, hsum2]
      ring

end Hpi18sWindowPairingAux

theorem Conjectures.Goldbach.Hpi18sWindowPairing : (by
  classical
  exact
    ∀ P A : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) →
    let Q := ∏ p ∈ P, p
    let G := fun t : ℕ => (A.filter (fun a => ∀ p ∈ P, (2 * t) % p ≠ a % p)).card
    let E := fun (S X : Finset ℕ) => ∑ a ∈ X, ∑ b ∈ X,
      ∏ p ∈ S, ((if a % p = b % p then (p : ℝ) else 0) - 1)
    let c := fun S : Finset ℕ => ∏ p ∈ P \ S, ((p : ℝ) - 1)

    ∀ T : Finset ℕ,
    |(Q : ℝ) * (∑ t ∈ T, (G t : ℝ)) - (A.card : ℝ) * T.card * c ∅| ≤
      ∑ S ∈ P.powerset.erase ∅, c S * Real.sqrt (E S A * E S T)) := by
  classical
  intro P A hP Q G E c T
  have hP_prime : ∀ p ∈ P, Nat.Prime p := fun p hp => (hP p hp).1
  let K : Finset ℕ → ℕ → ℕ → ℝ := fun S x y =>
    ∏ p ∈ S, ((if x % p = y % p then (p : ℝ) else 0) - 1)
  have hfactor : ∀ t a : ℕ,
      (if ∀ p ∈ P, (2 * t) % p ≠ a % p then (Q : ℝ) else 0) =
        ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * c S * K S a (2 * t) := by
    intro t a
    have hprod_eq :
        (if ∀ p ∈ P, (2 * t) % p ≠ a % p then (Q : ℝ) else 0) =
          ∏ p ∈ P, (((p : ℝ) - 1) - ((if a % p = (2 * t) % p then (p : ℝ) else 0) - 1)) := by
      split_ifs with hall
      · dsimp [Q]
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hne : a % p ≠ (2 * t) % p := Ne.symm (hall p hp)
        simp [hne]
      · rw [not_forall] at hall
        rcases hall with ⟨p0, hp0⟩
        rw [not_imp, not_ne_iff] at hp0
        rcases hp0 with ⟨hp0, heq⟩
        symm
        refine Finset.prod_eq_zero hp0 ?_
        have heq' : a % p0 = (2 * t) % p0 := heq.symm
        simp [heq']
    rw [hprod_eq]
    exact Hpi18sWindowPairingAux.prod_sub_eq_sum_powerset P
      (fun p => (p : ℝ) - 1) (fun p => (if a % p = (2 * t) % p then (p : ℝ) else 0) - 1)
  have hmain_expand :
      (Q : ℝ) * (∑ t ∈ T, (G t : ℝ)) =
        ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * c S * (∑ a ∈ A, ∑ t ∈ T, K S a (2 * t)) := by
    have h1 : (Q : ℝ) * (∑ t ∈ T, (G t : ℝ)) =
        ∑ t ∈ T, ∑ a ∈ A, if ∀ p ∈ P, (2 * t) % p ≠ a % p then (Q : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp [G]
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hcond : ∀ p ∈ P, (2 * t) % p ≠ a % p <;> simp [hcond]
    calc (Q : ℝ) * (∑ t ∈ T, (G t : ℝ))
        = ∑ t ∈ T, ∑ a ∈ A,
            ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * c S * K S a (2 * t) := by
          rw [h1]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => hfactor t a
      _ = ∑ t ∈ T, ∑ S ∈ P.powerset,
            ∑ a ∈ A, (-1 : ℝ) ^ S.card * c S * K S a (2 * t) :=
          Finset.sum_congr rfl fun t _ => Hpi18sWindowPairingAux.real_sum_comm A P.powerset _
      _ = ∑ S ∈ P.powerset, ∑ t ∈ T,
            ∑ a ∈ A, (-1 : ℝ) ^ S.card * c S * K S a (2 * t) :=
          Hpi18sWindowPairingAux.real_sum_comm T P.powerset _
      _ = ∑ S ∈ P.powerset, ∑ a ∈ A,
            ∑ t ∈ T, (-1 : ℝ) ^ S.card * c S * K S a (2 * t) :=
          Finset.sum_congr rfl fun S _ => Hpi18sWindowPairingAux.real_sum_comm T A _
      _ = ∑ S ∈ P.powerset, (-1 : ℝ) ^ S.card * c S * (∑ a ∈ A, ∑ t ∈ T, K S a (2 * t)) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  have hdiff :
      (Q : ℝ) * (∑ t ∈ T, (G t : ℝ)) - (A.card : ℝ) * T.card * c ∅ =
        ∑ S ∈ P.powerset.erase ∅,
          (-1 : ℝ) ^ S.card * c S * (∑ a ∈ A, ∑ t ∈ T, K S a (2 * t)) := by
    rw [hmain_expand]
    have hsplit := Finset.add_sum_erase P.powerset
      (fun S => (-1 : ℝ) ^ S.card * c S * (∑ a ∈ A, ∑ t ∈ T, K S a (2 * t)))
      (Finset.empty_mem_powerset P)
    have hempty :
        (-1 : ℝ) ^ (∅ : Finset ℕ).card * c ∅ * (∑ a ∈ A, ∑ t ∈ T, K ∅ a (2 * t)) =
          (A.card : ℝ) * T.card * c ∅ := by
      simp only [Finset.card_empty, pow_zero, one_mul, K, Finset.prod_empty,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    linarith
  have hbound_S : ∀ S ∈ P.powerset.erase ∅,
      |∑ a ∈ A, ∑ t ∈ T, K S a (2 * t)| ≤ Real.sqrt (E S A * E S T) := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
    have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp => hP_prime p (hSP hp)
    let d : ℕ := ∏ p ∈ S, p
    have hd_pos_nat : 0 < d := Hpi18sWindowPairingAux.nat_prod_pos S fun p hp => (hS_prime p hp).pos
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
    let u : ℕ → ℝ := fun r => ∑ a ∈ A, K S a r
    let v : ℕ → ℝ := fun r => ∑ t ∈ T, K S (2 * t) r
    have hK_orthog : ∀ x y : ℕ,
        (∑ r ∈ Finset.range d, K S x r * K S y r) = (d : ℝ) * K S x y := by
      intro x y
      let φ : ℕ → ℕ → ℝ := fun p r =>
        ((if x % p = r % p then (p : ℝ) else 0) - 1) *
        ((if y % p = r % p then (p : ℝ) else 0) - 1)
      have hφ : ∀ p ∈ S, ∀ r : ℕ, φ p r = φ p (r % p) := by
        intro p _ r
        dsimp [φ]
        rw [Nat.mod_mod]
      have hprod_mul : ∀ r : ℕ, K S x r * K S y r = ∏ p ∈ S, φ p r := by
        intro r
        dsimp [K, φ]
        rw [← Finset.prod_mul_distrib]
      calc ∑ r ∈ Finset.range d, K S x r * K S y r
          = ∑ r ∈ Finset.range d, ∏ p ∈ S, φ p r :=
            Finset.sum_congr rfl fun r _ => hprod_mul r
        _ = ∏ p ∈ S, ∑ r ∈ Finset.range p, φ p r :=
            Hpi18sWindowPairingAux.crt_sum_prod S hS_prime φ hφ
        _ = ∏ p ∈ S, ((p : ℝ) * ((if x % p = y % p then (p : ℝ) else 0) - 1)) :=
            Finset.prod_congr rfl fun p hp =>
              Hpi18sWindowPairingAux.single_prime_orthog (hS_prime p hp).pos x y
        _ = (∏ p ∈ S, (p : ℝ)) * K S x y := Finset.prod_mul_distrib
        _ = (d : ℝ) * K S x y := by dsimp [d]; rw [Nat.cast_prod]
    have huv :
        (∑ r ∈ Finset.range d, u r * v r) =
          (d : ℝ) * ∑ a ∈ A, ∑ t ∈ T, K S a (2 * t) := by
      calc ∑ r ∈ Finset.range d, u r * v r
          = ∑ r ∈ Finset.range d, ∑ a ∈ A, ∑ t ∈ T, K S a r * K S (2 * t) r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp [u, v]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
        _ = ∑ a ∈ A, ∑ r ∈ Finset.range d, ∑ t ∈ T, K S a r * K S (2 * t) r :=
            Hpi18sWindowPairingAux.real_sum_comm (Finset.range d) A _
        _ = ∑ a ∈ A, ∑ t ∈ T, ∑ r ∈ Finset.range d, K S a r * K S (2 * t) r :=
            Finset.sum_congr rfl fun a _ => Hpi18sWindowPairingAux.real_sum_comm (Finset.range d) T _
        _ = ∑ a ∈ A, ∑ t ∈ T, (d : ℝ) * K S a (2 * t) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => hK_orthog a (2 * t)
        _ = (d : ℝ) * ∑ a ∈ A, ∑ t ∈ T, K S a (2 * t) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    have huu : (∑ r ∈ Finset.range d, u r ^ 2) = (d : ℝ) * E S A := by
      calc ∑ r ∈ Finset.range d, u r ^ 2
          = ∑ r ∈ Finset.range d, ∑ a ∈ A, ∑ b ∈ A, K S a r * K S b r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp [u]
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
        _ = ∑ a ∈ A, ∑ r ∈ Finset.range d, ∑ b ∈ A, K S a r * K S b r :=
            Hpi18sWindowPairingAux.real_sum_comm (Finset.range d) A _
        _ = ∑ a ∈ A, ∑ b ∈ A, ∑ r ∈ Finset.range d, K S a r * K S b r :=
            Finset.sum_congr rfl fun a _ => Hpi18sWindowPairingAux.real_sum_comm (Finset.range d) A _
        _ = ∑ a ∈ A, ∑ b ∈ A, (d : ℝ) * K S a b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hK_orthog a b
        _ = (d : ℝ) * E S A := by
            dsimp [E, K]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    have hvv : (∑ r ∈ Finset.range d, v r ^ 2) = (d : ℝ) * E S T := by
      have hK2 : ∀ t1 t2 : ℕ, K S (2 * t1) (2 * t2) = K S t1 t2 := by
        intro t1 t2
        dsimp [K]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpP := hP p (hSP hp)
        simp only [Hpi18sWindowPairingAux.mul_two_mod_eq_iff hpP.1 hpP.2 t1 t2]
      calc ∑ r ∈ Finset.range d, v r ^ 2
          = ∑ r ∈ Finset.range d, ∑ t1 ∈ T, ∑ t2 ∈ T, K S (2 * t1) r * K S (2 * t2) r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp [v]
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t1 _ => by rw [Finset.mul_sum]
        _ = ∑ t1 ∈ T, ∑ r ∈ Finset.range d, ∑ t2 ∈ T, K S (2 * t1) r * K S (2 * t2) r :=
            Hpi18sWindowPairingAux.real_sum_comm (Finset.range d) T _
        _ = ∑ t1 ∈ T, ∑ t2 ∈ T, ∑ r ∈ Finset.range d, K S (2 * t1) r * K S (2 * t2) r :=
            Finset.sum_congr rfl fun t1 _ => Hpi18sWindowPairingAux.real_sum_comm (Finset.range d) T _
        _ = ∑ t1 ∈ T, ∑ t2 ∈ T, (d : ℝ) * K S (2 * t1) (2 * t2) :=
            Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ =>
              hK_orthog (2 * t1) (2 * t2)
        _ = ∑ t1 ∈ T, ∑ t2 ∈ T, (d : ℝ) * K S t1 t2 :=
            Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => by rw [hK2 t1 t2]
        _ = (d : ℝ) * E S T := by
            dsimp [E, K]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t1 _ => by rw [Finset.mul_sum]
    have hcs := Hpi18sWindowPairingAux.real_sum_mul_sq_le (Finset.range d) u v
    rw [huv, huu, hvv] at hcs
    have hsq_le : (∑ a ∈ A, ∑ t ∈ T, K S a (2 * t)) ^ 2 ≤ E S A * E S T := by
      have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos hd_pos
      have hcs' : (d : ℝ) ^ 2 * (∑ a ∈ A, ∑ t ∈ T, K S a (2 * t)) ^ 2 ≤
          (d : ℝ) ^ 2 * (E S A * E S T) := by
        linarith
      exact le_of_mul_le_mul_left hcs' hd2_pos
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  rw [hdiff]
  refine le_trans (Hpi18sWindowPairingAux.real_abs_sum_le _ _) ?_
  refine Hpi18sWindowPairingAux.real_sum_le_sum _ _ _ fun S hS => ?_
  have hc_nonneg : 0 ≤ c S := by
    dsimp [c]
    refine Hpi18sWindowPairingAux.real_prod_nonneg _ _ fun p hp => ?_
    have hp3 : 3 ≤ p := (hP p (Finset.mem_sdiff.mp hp).1).2
    have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hc_nonneg]
  exact mul_le_mul_of_nonneg_left (hbound_S S hS) hc_nonneg
