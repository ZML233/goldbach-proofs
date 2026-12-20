import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace Hpi18sLagCylinderAux

open Finset

private lemma nat_sum_comm {α β : Type*} [DecidableEq α] (s : Finset α) (t : Finset β)
    (f : α → β → ℕ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
      rw [Finset.sum_insert hau, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_insert hau]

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

private lemma card_range_mul_filter {p Q : ℕ} (hp : 0 < p) (hQ : 0 < Q)
    (hcop : Nat.Coprime p Q) (Wp WQ : ℕ → Prop)
    [DecidablePred Wp] [DecidablePred WQ]
    (hWp : ∀ x : ℕ, Wp x ↔ Wp (x % p))
    (hWQ : ∀ x : ℕ, WQ x ↔ WQ (x % Q)) :
    ((Finset.range (p * Q)).filter (fun x => Wp x ∧ WQ x)).card =
      ((Finset.range p).filter Wp).card * ((Finset.range Q).filter WQ).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => (x % p, x % Q)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range,
      Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt x hp, (hWp x).mp hx.2.1⟩, ⟨Nat.mod_lt x hQ, (hWQ x).mp hx.2.2⟩⟩
  · intro x hx y hy hxy
    rw [Finset.mem_filter, Finset.mem_range] at hx hy
    have hp_eq : x % p = y % p := congrArg Prod.fst hxy
    have hQ_eq : x % Q = y % Q := congrArg Prod.snd hxy
    have hmod : x ≡ y [MOD p * Q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp_eq, hQ_eq⟩
    change x % (p * Q) = y % (p * Q) at hmod
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmod
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range,
      Finset.mem_filter, Finset.mem_range] at hab
    rcases hab with ⟨⟨ha, hWa⟩, ⟨hb, hWb⟩⟩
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
    refine ⟨x, ?_, Prod.ext hxp hxQ⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt z.1 (Nat.mul_pos hp hQ), ?_, ?_⟩
    · exact (hWp x).mpr (by rwa [hxp])
    · exact (hWQ x).mpr (by rwa [hxQ])

private lemma crt_filter_card (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (W : ℕ → ℕ → Prop) [∀ p, DecidablePred (W p)]
    (hW : ∀ p ∈ S, ∀ x : ℕ, W p x ↔ W p (x % p)) :
    ((Finset.range (∏ p ∈ S, p)).filter (fun x => ∀ p ∈ S, W p x)).card =
      ∏ p ∈ S, ((Finset.range p).filter (W p)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
      have hp : Nat.Prime p := hS p (Finset.mem_insert_self p T)
      have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hWT : ∀ q ∈ T, ∀ x : ℕ, W q x ↔ W q (x % q) :=
        fun q hq => hW q (Finset.mem_insert_of_mem hq)
      have hih := ih hT hWT
      let Q : ℕ := ∏ q ∈ T, q
      have hQ_pos : 0 < Q := nat_prod_pos T fun q hq => (hT q hq).pos
      have hcop : Nat.Coprime p Q := prime_coprime_prod hp T hpT hT
      have hWp : ∀ x : ℕ, W p x ↔ W p (x % p) := hW p (Finset.mem_insert_self p T)
      have hWQ : ∀ x : ℕ, (∀ q ∈ T, W q x) ↔ (∀ q ∈ T, W q (x % Q)) := by
        intro x
        constructor <;> intro hx q hq
        · have hmod : (x % Q) % q = x % q :=
            Nat.mod_mod_of_dvd x (nat_dvd_prod_of_mem T hq)
          exact (hWT q hq (x % Q)).mpr (hmod.symm ▸ (hWT q hq x).mp (hx q hq))
        · have hmod : (x % Q) % q = x % q :=
            Nat.mod_mod_of_dvd x (nat_dvd_prod_of_mem T hq)
          exact (hWT q hq x).mpr (hmod ▸ (hWT q hq (x % Q)).mp (hx q hq))
      have hprod_eq : ∏ q ∈ insert p T, q = p * Q := Finset.prod_insert hpT
      have hfilt_eq :
          (Finset.range (∏ q ∈ insert p T, q)).filter (fun x => ∀ q ∈ insert p T, W q x) =
            (Finset.range (p * Q)).filter (fun x => W p x ∧ ∀ q ∈ T, W q x) := by
        rw [hprod_eq]
        refine Finset.filter_congr fun x _ => by simp
      rw [hfilt_eq, card_range_mul_filter hp.pos hQ_pos hcop (W p) (fun x => ∀ q ∈ T, W q x) hWp hWQ,
        hih, Finset.prod_insert hpT]

private lemma mod_lt_two_mul {x p : ℕ} (hx : x < 2 * p) :
    x % p = if x < p then x else x - p := by
  by_cases h : x < p
  · simp [h, Nat.mod_eq_of_lt h]
  · simp [h]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma add_right_mod_unique {p c u v : ℕ} (hp : 0 < p) (hu : u < p) (hv : v < p)
    (heq : (u + c) % p = (v + c) % p) : u = v := by
  have hc : c % p < p := Nat.mod_lt c hp
  have h1 : (u + c % p) % p = (v + c % p) % p := by
    rw [Nat.add_mod_mod, Nat.add_mod_mod]
    exact heq
  have hu' : (u + c % p) % p = if u + c % p < p then u + c % p else u + c % p - p :=
    mod_lt_two_mul (by omega)
  have hv' : (v + c % p) % p = if v + c % p < p then v + c % p else v + c % p - p :=
    mod_lt_two_mul (by omega)
  rw [hu', hv'] at h1
  split_ifs at h1 <;> omega

private lemma single_prime_eq_card {p : ℕ} (hp : 0 < p) (b : ℕ) :
    ((Finset.range p).filter (fun t => t % p = b % p)).card = 1 := by
  have heq : (Finset.range p).filter (fun t => t % p = b % p) = {b % p} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, hmod⟩
      rwa [Nat.mod_eq_of_lt ht] at hmod
    · rintro rfl
      exact ⟨Nat.mod_lt b hp, Nat.mod_mod b p⟩
  rw [heq, Finset.card_singleton]

private lemma single_prime_avoid_card {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (a y h : ℕ) :
    ((Finset.range p).filter (fun t => (2 * t) % p ≠ a % p ∧ (2 * (t + h)) % p ≠ y % p)).card =
      p - 2 + if (a + 2 * h) % p = y % p then 1 else 0 := by
  classical
  have hp_pos : 0 < p := hp.pos
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hbij :
      ((Finset.range p).filter (fun t => (2 * t) % p ≠ a % p ∧ (2 * (t + h)) % p ≠ y % p)).card =
        ((Finset.range p).filter (fun u => u ≠ a % p ∧ (u + 2 * h) % p ≠ y % p)).card := by
    refine Finset.card_bij (fun t _ => (2 * t) % p) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_range] at ht ⊢
      have hmod2 : ((2 * t) % p + 2 * h) % p = (2 * (t + h)) % p := by
        rw [Nat.mod_add_mod, Nat.mul_add]
      exact ⟨Nat.mod_lt (2 * t) hp_pos, ht.2.1, by rw [hmod2]; exact ht.2.2⟩
    · intro t1 ht1 t2 ht2 heq
      rw [Finset.mem_filter, Finset.mem_range] at ht1 ht2
      have h1 := mod_lt_two_mul (x := 2 * t1) (p := p) (by omega)
      have h2 := mod_lt_two_mul (x := 2 * t2) (p := p) (by omega)
      rw [h1, h2] at heq
      split_ifs at heq <;> omega
    · intro u hu
      rw [Finset.mem_filter, Finset.mem_range] at hu
      rcases hu with ⟨hu_lt, hu_ne1, hu_ne2⟩
      let t : ℕ := if u % 2 = 0 then u / 2 else (u + p) / 2
      have ht_lt : t < p := by
        dsimp [t]
        split_ifs <;> omega
      have h2t : (2 * t) % p = u := by
        dsimp [t]
        by_cases hev : u % 2 = 0
        · simp only [hev, ↓reduceIte]
          have hmul : 2 * (u / 2) = u := by omega
          rw [hmul, Nat.mod_eq_of_lt hu_lt]
        · simp only [hev, ↓reduceIte]
          have hmul : 2 * ((u + p) / 2) = u + p := by omega
          rw [hmul, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
      refine ⟨t, ?_, h2t⟩
      rw [Finset.mem_filter, Finset.mem_range]
      have hmod2 : (2 * (t + h)) % p = (u + 2 * h) % p := by
        rw [Nat.mul_add, ← Nat.mod_add_mod, h2t]
      exact ⟨ht_lt, h2t.symm ▸ hu_ne1, hmod2.symm ▸ hu_ne2⟩
  rw [hbij]
  let u0 : ℕ := a % p
  let u1 : ℕ := (p + y % p - (2 * h) % p) % p
  have hu0_lt : u0 < p := Nat.mod_lt a hp_pos
  have hu1_lt : u1 < p := Nat.mod_lt _ hp_pos
  have h2h_lt : (2 * h) % p < p := Nat.mod_lt (2 * h) hp_pos
  have hu1_mod : (u1 + 2 * h) % p = y % p := by
    dsimp [u1]
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod]
    have hsum : p + y % p - (2 * h) % p + (2 * h) % p = p + y % p := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_mod]
  have hfilt_sdiff :
      (Finset.range p).filter (fun u => u ≠ a % p ∧ (u + 2 * h) % p ≠ y % p) =
        Finset.range p \ ({u0, u1} : Finset ℕ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hu_lt, hne0, hne1⟩
      refine ⟨hu_lt, hne0, ?_⟩
      intro heq
      apply hne1
      rw [heq]
      exact hu1_mod
    · rintro ⟨hu_lt, hne0, hne1⟩
      refine ⟨hu_lt, hne0, ?_⟩
      intro hmod
      apply hne1
      exact add_right_mod_unique hp_pos hu_lt hu1_lt (hmod.trans hu1_mod.symm)
  have hsub : ({u0, u1} : Finset ℕ) ⊆ Finset.range p := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rw [Finset.mem_range]
    rcases hu with rfl | rfl
    · exact hu0_lt
    · exact hu1_lt
  rw [hfilt_sdiff, Finset.card_sdiff_of_subset hsub, Finset.card_range]
  by_cases hcond : (a + 2 * h) % p = y % p
  · have hu_eq : u0 = u1 := by
      apply add_right_mod_unique hp_pos hu0_lt hu1_lt
      dsimp [u0]
      rw [Nat.mod_add_mod, hcond, hu1_mod]
    have hpair : ({u0, u1} : Finset ℕ).card = 1 := by simp [hu_eq]
    rw [hpair]
    simp only [hcond, ↓reduceIte]
    omega
  · have hu_ne : u0 ≠ u1 := by
      intro heq
      apply hcond
      calc (a + 2 * h) % p = (u0 + 2 * h) % p := by dsimp [u0]; rw [Nat.mod_add_mod]
        _ = (u1 + 2 * h) % p := by rw [heq]
        _ = y % p := hu1_mod
    have hpair : ({u0, u1} : Finset ℕ).card = 2 := Finset.card_pair hu_ne
    rw [hpair]
    simp only [hcond, ↓reduceIte]
    omega

end Hpi18sLagCylinderAux

theorem Conjectures.Goldbach.Hpi18sLagCylinder : (by
  classical
  exact
    ∀ P A : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) →
    let Q := ∏ p ∈ P, p
    let G := fun t : ℕ => (A.filter (fun a => ∀ p ∈ P, (2 * t) % p ≠ a % p)).card

    ∀ D : Finset ℕ, D ⊆ P → ∀ b h : ℕ,
    let U := fun t : ℕ => A.filter (fun a => ∀ p ∈ D, (2 * t) % p ≠ a % p)
    (∑ t ∈ (Finset.range Q).filter (fun t => ∀ p ∈ D, t % p = b % p), G t * G (t + h)) =
      ∑ a ∈ U b, ∑ y ∈ U (b + h), ∏ p ∈ P \ D,
        (p - 2 + if (a + 2 * h) % p = y % p then 1 else 0)) := by
  classical
  intro P A hP Q G D hDP b h U
  have hP_prime : ∀ p ∈ P, Nat.Prime p := fun p hp => (hP p hp).1
  let Tb : Finset ℕ := (Finset.range Q).filter (fun t => ∀ p ∈ D, t % p = b % p)
  have hG_mul : ∀ t : ℕ,
      G t * G (t + h) =
        ∑ a ∈ A, ∑ y ∈ A,
          if (∀ p ∈ P, (2 * t) % p ≠ a % p) ∧ (∀ p ∈ P, (2 * (t + h)) % p ≠ y % p)
          then 1 else 0 := by
    intro t
    dsimp [G]
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp_all
  have hlhs_swap :
      (∑ t ∈ Tb, G t * G (t + h)) =
        ∑ a ∈ A, ∑ y ∈ A,
          (Tb.filter (fun t =>
            (∀ p ∈ P, (2 * t) % p ≠ a % p) ∧ (∀ p ∈ P, (2 * (t + h)) % p ≠ y % p))).card := by
    calc ∑ t ∈ Tb, G t * G (t + h)
        = ∑ t ∈ Tb, ∑ a ∈ A, ∑ y ∈ A,
            if (∀ p ∈ P, (2 * t) % p ≠ a % p) ∧ (∀ p ∈ P, (2 * (t + h)) % p ≠ y % p)
            then 1 else 0 := Finset.sum_congr rfl fun t _ => hG_mul t
      _ = ∑ a ∈ A, ∑ t ∈ Tb, ∑ y ∈ A,
            if (∀ p ∈ P, (2 * t) % p ≠ a % p) ∧ (∀ p ∈ P, (2 * (t + h)) % p ≠ y % p)
            then 1 else 0 := Hpi18sLagCylinderAux.nat_sum_comm Tb A _
      _ = ∑ a ∈ A, ∑ y ∈ A, ∑ t ∈ Tb,
            if (∀ p ∈ P, (2 * t) % p ≠ a % p) ∧ (∀ p ∈ P, (2 * (t + h)) % p ≠ y % p)
            then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => Hpi18sLagCylinderAux.nat_sum_comm Tb A _
      _ = ∑ a ∈ A, ∑ y ∈ A,
            (Tb.filter (fun t =>
              (∀ p ∈ P, (2 * t) % p ≠ a % p) ∧ (∀ p ∈ P, (2 * (t + h)) % p ≠ y % p))).card := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.card_filter]
  have hmod_mul2 : ∀ p t : ℕ, t % p = b % p →
      (2 * t) % p = (2 * b) % p ∧ (2 * (t + h)) % p = (2 * (b + h)) % p := by
    intro p t htb
    have h1 : (2 * t) % p = (2 * b) % p := by
      calc (2 * t) % p = (2 % p * (t % p)) % p := Nat.mul_mod 2 t p
        _ = (2 % p * (b % p)) % p := by rw [htb]
        _ = (2 * b) % p := (Nat.mul_mod 2 b p).symm
    have h2 : (2 * (t + h)) % p = (2 * (b + h)) % p := by
      calc (2 * (t + h)) % p = (2 * t + 2 * h) % p := by rw [Nat.mul_add]
        _ = ((2 * t) % p + 2 * h) % p := (Nat.mod_add_mod (2 * t) p (2 * h)).symm
        _ = ((2 * b) % p + 2 * h) % p := by rw [h1]
        _ = (2 * b + 2 * h) % p := Nat.mod_add_mod (2 * b) p (2 * h)
        _ = (2 * (b + h)) % p := by rw [Nat.mul_add]
    exact ⟨h1, h2⟩
  have hzero_outside : ∀ a ∈ A, ∀ y ∈ A, (a ∉ U b ∨ y ∉ U (b + h)) →
      (Tb.filter (fun t =>
        (∀ p ∈ P, (2 * t) % p ≠ a % p) ∧ (∀ p ∈ P, (2 * (t + h)) % p ≠ y % p))).card = 0 := by
    intro a ha y hy hout
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht ⟨hP1, hP2⟩
    have hD : ∀ p ∈ D, t % p = b % p := (Finset.mem_filter.mp ht).2
    rcases hout with ha_out | hy_out
    · apply ha_out
      rw [Finset.mem_filter]
      refine ⟨ha, fun p hp => ?_⟩
      rw [← (hmod_mul2 p t (hD p hp)).1]
      exact hP1 p (hDP hp)
    · apply hy_out
      rw [Finset.mem_filter]
      refine ⟨hy, fun p hp => ?_⟩
      rw [← (hmod_mul2 p t (hD p hp)).2]
      exact hP2 p (hDP hp)
  have hcount_inside : ∀ a ∈ U b, ∀ y ∈ U (b + h),
      (Tb.filter (fun t =>
        (∀ p ∈ P, (2 * t) % p ≠ a % p) ∧ (∀ p ∈ P, (2 * (t + h)) % p ≠ y % p))).card =
      ∏ p ∈ P \ D, (p - 2 + if (a + 2 * h) % p = y % p then 1 else 0) := by
    intro a ha y hy
    have haD : ∀ p ∈ D, (2 * b) % p ≠ a % p := (Finset.mem_filter.mp ha).2
    have hyD : ∀ p ∈ D, (2 * (b + h)) % p ≠ y % p := (Finset.mem_filter.mp hy).2
    let W : ℕ → ℕ → Prop := fun p t =>
      if p ∈ D then t % p = b % p
      else (2 * t) % p ≠ a % p ∧ (2 * (t + h)) % p ≠ y % p
    have hfilt_eq :
        Tb.filter (fun t =>
          (∀ p ∈ P, (2 * t) % p ≠ a % p) ∧ (∀ p ∈ P, (2 * (t + h)) % p ≠ y % p)) =
        (Finset.range Q).filter (fun t => ∀ p ∈ P, W p t) := by
      ext t
      simp only [Tb, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨htQ, htD⟩, hP1, hP2⟩
        refine ⟨htQ, fun p hp => ?_⟩
        dsimp [W]
        by_cases hpD : p ∈ D
        · simp only [hpD, ↓reduceIte]
          exact htD p hpD
        · simp only [hpD, ↓reduceIte]
          exact ⟨hP1 p hp, hP2 p hp⟩
      · rintro ⟨htQ, htW⟩
        have htD : ∀ p ∈ D, t % p = b % p := by
          intro p hpD
          have h1 := htW p (hDP hpD)
          dsimp [W] at h1
          simp only [hpD, ↓reduceIte] at h1
          exact h1
        refine ⟨⟨htQ, htD⟩, ?_, ?_⟩
        · intro p hp
          by_cases hpD : p ∈ D
          · rw [(hmod_mul2 p t (htD p hpD)).1]
            exact haD p hpD
          · have h1 := htW p hp
            dsimp [W] at h1
            simp only [hpD, ↓reduceIte] at h1
            exact h1.1
        · intro p hp
          by_cases hpD : p ∈ D
          · rw [(hmod_mul2 p t (htD p hpD)).2]
            exact hyD p hpD
          · have h1 := htW p hp
            dsimp [W] at h1
            simp only [hpD, ↓reduceIte] at h1
            exact h1.2
    have hW_per : ∀ p ∈ P, ∀ x : ℕ, W p x ↔ W p (x % p) := by
      intro p _ x
      dsimp [W]
      by_cases hpD : p ∈ D
      · simp only [hpD, ↓reduceIte, Nat.mod_mod]
      · simp only [hpD, ↓reduceIte]
        have h1 : (2 * (x % p)) % p = (2 * x) % p := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h2 : (2 * (x % p + h)) % p = (2 * (x + h)) % p := by
          rw [Nat.mul_add, Nat.mul_add, ← Nat.mod_add_mod, h1, Nat.mod_add_mod]
        rw [h1, h2]
    rw [hfilt_eq]
    dsimp [Q]
    rw [Hpi18sLagCylinderAux.crt_filter_card P hP_prime W hW_per]
    rw [← Finset.prod_sdiff hDP]
    have hD_one : (∏ p ∈ D, ((Finset.range p).filter (W p)).card) = 1 := by
      refine Finset.prod_eq_one fun p hpD => ?_
      have hWp_eq : (Finset.range p).filter (W p) =
          (Finset.range p).filter (fun t => t % p = b % p) := by
        refine Finset.filter_congr fun t _ => ?_
        dsimp [W]
        simp [hpD]
      rw [hWp_eq]
      exact Hpi18sLagCylinderAux.single_prime_eq_card (hP_prime p (hDP hpD)).pos b
    rw [hD_one, mul_one]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    have hpD : p ∉ D := (Finset.mem_sdiff.mp hp).2
    have hWp_eq : (Finset.range p).filter (W p) =
        (Finset.range p).filter (fun t => (2 * t) % p ≠ a % p ∧ (2 * (t + h)) % p ≠ y % p) := by
      refine Finset.filter_congr fun t _ => ?_
      dsimp [W]
      simp [hpD]
    rw [hWp_eq]
    exact Hpi18sLagCylinderAux.single_prime_avoid_card (hP p hpP).1 (hP p hpP).2 a y h
  rw [hlhs_swap]
  have hsub1 : U b ⊆ A := Finset.filter_subset _ A
  have hsub2 : U (b + h) ⊆ A := Finset.filter_subset _ A
  rw [← Finset.sum_subset hsub1]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_subset hsub2]
    · exact Finset.sum_congr rfl fun y hy => hcount_inside a ha y hy
    · intro y hy hy_not
      exact hzero_outside a (hsub1 ha) y hy (Or.inr hy_not)
  · intro a ha ha_not
    refine Finset.sum_eq_zero fun y hy => ?_
    exact hzero_outside a ha y hy (Or.inl ha_not)
