import Mathlib

open scoped BigOperators

namespace Conjectures.Goldbach.Hpz73sRowsAux

private lemma count_congruence {d u y : ℕ} (hd : 0 < d) (hu : Nat.Coprime u d) :
    ((Finset.range d).filter (fun t => d ∣ u * t + y)).card = 1 := by
  classical
  haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let unit : (ZMod d)ˣ := ZMod.unitOfCoprime u hu
  have hunit : (unit : ZMod d) = (u : ZMod d) := ZMod.coe_unitOfCoprime u hu
  let inv : ZMod d := ((unit⁻¹ : (ZMod d)ˣ) : ZMod d)
  have hinv : inv * (u : ZMod d) = 1 := by
    have h : ((unit⁻¹ : (ZMod d)ˣ) : ZMod d) * (unit : ZMod d) = 1 := Units.inv_mul unit
    simpa [inv, hunit] using h
  let x0 : ZMod d := inv * (-(y : ZMod d))
  have hZ : ((Finset.univ : Finset (ZMod d)).filter
      (fun x => (u : ZMod d) * x + (y : ZMod d) = 0)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨x0, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      calc x = (1 : ZMod d) * x := by ring
        _ = (inv * (u : ZMod d)) * x := by rw [hinv]
        _ = inv * ((u : ZMod d) * x) := by ring
        _ = inv * (-(y : ZMod d)) := by
          have hx' : (u : ZMod d) * x = -(y : ZMod d) := by
            rw [eq_neg_iff_add_eq_zero]
            exact hx
          rw [hx']
        _ = x0 := rfl
    · intro hx
      rw [hx]
      dsimp [x0]
      calc (u : ZMod d) * (inv * (-(y : ZMod d))) + (y : ZMod d)
          = (inv * (u : ZMod d)) * (-(y : ZMod d)) + (y : ZMod d) := by ring
        _ = 1 * (-(y : ZMod d)) + (y : ZMod d) := by rw [hinv]
        _ = 0 := by ring
  have hiff (t : ℕ) : ((u : ZMod d) * (t : ZMod d) + (y : ZMod d) = 0) ↔ d ∣ u * t + y := by
    have hcast : (u : ZMod d) * (t : ZMod d) + (y : ZMod d) = ((u * t + y : ℕ) : ZMod d) := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast]
    exact ZMod.natCast_eq_zero_iff (u * t + y) d
  have hcard : ((Finset.range d).filter (fun t => d ∣ u * t + y)).card =
      ((Finset.univ : Finset (ZMod d)).filter
        (fun x => (u : ZMod d) * x + (y : ZMod d) = 0)).card := by
    refine Finset.card_bij (fun t _ => (t : ZMod d)) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, (hiff t).mpr ht.2⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := congrArg ZMod.val heq
      simp only [ZMod.val_natCast] at h1
      have ht₁' := (Finset.mem_filter.mp ht₁).1
      have ht₂' := (Finset.mem_filter.mp ht₂).1
      rw [Finset.mem_range] at ht₁' ht₂'
      rw [Nat.mod_eq_of_lt ht₁', Nat.mod_eq_of_lt ht₂'] at h1
      exact h1
    · intro x hx
      refine ⟨x.val, ?_, by rw [ZMod.natCast_zmod_val]⟩
      have hx' := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩
      rw [← hiff, ZMod.natCast_zmod_val]
      exact hx'
  exact hcard.trans hZ

private lemma sum_range_mul {d n : ℕ} (hn : 0 < n) (g : ℕ → ℕ) :
    (∑ a ∈ Finset.range (d * n), g a) =
    ∑ t ∈ Finset.range d, ∑ r ∈ Finset.range n, g (r + n * t) := by
  classical
  rw [← Finset.sum_product (Finset.range d) (Finset.range n)
    (fun p : ℕ × ℕ => g (p.2 + n * p.1))]
  refine Finset.sum_bij (fun a _ => (a / n, a % n)) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have ha' := Finset.mem_range.mp ha
    constructor
    · exact (Nat.div_lt_iff_lt_mul hn).mpr (by simpa [Nat.mul_comm] using ha')
    · exact Nat.mod_lt a hn
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 : a₁ / n = a₂ / n := congrArg Prod.fst heq
    have h2 : a₁ % n = a₂ % n := congrArg Prod.snd heq
    calc
      a₁ = n * (a₁ / n) + a₁ % n := (Nat.div_add_mod a₁ n).symm
      _ = n * (a₂ / n) + a₂ % n := by rw [h1, h2]
      _ = a₂ := Nat.div_add_mod a₂ n
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    refine ⟨p.2 + n * p.1, ?_, ?_⟩
    · rw [Finset.mem_range]
      calc
        p.2 + n * p.1 < n + n * p.1 := Nat.add_lt_add_right hp.2 _
        _ = n * (p.1 + 1) := by ring
        _ ≤ n * d := Nat.mul_le_mul_left n (Nat.succ_le_iff.mpr hp.1)
        _ = d * n := Nat.mul_comm n d
    · ext
      · simp only
        rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hp.2, Nat.zero_add]
      · simp only
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2]
  · intro a _
    simp only
    calc
      g a = g (n * (a / n) + a % n) := congrArg g (Nat.div_add_mod a n).symm
      _ = g (a % n + n * (a / n)) := congrArg g (Nat.add_comm (n * (a / n)) (a % n))

private lemma sum_congruence {d u y : ℕ} (hd : 0 < d) (hu : Nat.Coprime u d) :
    (∑ t ∈ Finset.range d, if d ∣ u * t + y then (1 : ℕ) else 0) = 1 := by
  rw [← Finset.card_filter]
  exact count_congruence hd hu

end Conjectures.Goldbach.Hpz73sRowsAux

namespace Conjectures.Goldbach

open scoped BigOperators

theorem Hpz73sRows : (by
  classical
  exact
    ∀ (p e h : ℕ), Nat.Prime p → Odd p → 0 < e →
      let q := p^e
      0 < h → h < q →
      let d := Nat.gcd h q
      d * (∑ a ∈ Finset.range q, ((Finset.range 2).filter fun c => d ∣ (2*a*h/q + c)).card) = 2*q) := by
  classical
  intro p e h hp hpodd he
  dsimp only
  intro hpos hlt
  let q := p ^ e
  let d := Nat.gcd h q
  change d * (∑ a ∈ Finset.range q,
    ((Finset.range 2).filter fun c => d ∣ (2*a*h/q + c)).card) = 2*q
  let n := q / d
  let m := h / d
  have hqpos : 0 < q := by dsimp [q]; exact pow_pos hp.pos e
  have hdvdq : d ∣ q := by dsimp [d]; exact Nat.gcd_dvd_right h q
  have hdvdh : d ∣ h := by dsimp [d]; exact Nat.gcd_dvd_left h q
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvdh hpos
  have hnpos : 0 < n := by
    dsimp [n]
    exact Nat.div_pos (Nat.le_of_dvd hqpos hdvdq) hdpos
  have hqdn : q = d * n := (Nat.mul_div_cancel' hdvdq).symm
  have hmden : h = d * m := (Nat.mul_div_cancel' hdvdh).symm
  have hcopmn : m.Coprime n := by
    dsimp [m, n, d]
    exact Nat.coprime_div_gcd_div_gcd hdpos
  have hqodd : Odd q := by dsimp [q]; exact hpodd.pow
  have hdodd : Odd d := Odd.of_dvd_nat hqodd hdvdq
  have h2d : Nat.Coprime 2 d := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2dvd
    rcases hdodd with ⟨t, ht⟩
    rcases h2dvd with ⟨s, hs⟩
    omega
  obtain ⟨k, hke, hdk⟩ := (Nat.dvd_prime_pow hp).mp hdvdq
  have hklt : k < e := by
    rcases Nat.lt_or_ge k e with hlt | hge
    · exact hlt
    · have hkeq : k = e := le_antisymm hke hge
      have hdq : d = q := by rw [hdk, hkeq]
      have hle : d ≤ h := Nat.le_of_dvd hpos hdvdh
      omega
  have hn_eq : n = p ^ (e - k) := by
    dsimp [n, q]
    rw [hdk]
    exact Nat.pow_div hke hp.pos
  have hp_not_dvd_m : ¬ p ∣ m := by
    intro hpm
    have hpn : p ∣ n := by
      rw [hn_eq]
      exact dvd_pow_self p (Nat.ne_of_gt (Nat.sub_pos_of_lt hklt))
    have hg := Nat.dvd_gcd hpm hpn
    rw [Nat.coprime_iff_gcd_eq_one.mp hcopmn] at hg
    exact hp.ne_one (Nat.dvd_one.mp hg)
  have hmd : m.Coprime d := by
    have hmp : p.Coprime m := (hp.coprime_iff_not_dvd).mpr hp_not_dvd_m
    rw [hdk]
    exact (hmp.symm).pow_right k
  have hu_cop : Nat.Coprime (2 * m) d := h2d.mul_left hmd
  have hfloor : ∀ t r : ℕ,
      (2 * (r + n * t) * h) / q = 2 * t * m + (2 * r * m) / n := by
    intro t r
    rw [hqdn, hmden]
    have hqdn_pos : 0 < d * n := Nat.mul_pos hdpos hnpos
    have hnum : 2 * (r + n * t) * (d * m) =
        (d * n) * (2 * t * m) + d * (2 * r * m) := by ring
    rw [hnum, Nat.mul_add_div hqdn_pos,
      Nat.mul_div_mul_left (2 * r * m) n hdpos]
  let G : ℕ → ℕ := fun a =>
    ((Finset.range 2).filter fun c => d ∣ (2*a*h/q + c)).card
  have hinner : ∀ r : ℕ,
      (∑ t ∈ Finset.range d, G (r + n * t)) = 2 := by
    intro r
    dsimp [G]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hc : ∀ c ∈ Finset.range 2,
        (∑ t ∈ Finset.range d,
          if d ∣ (2 * (r + n * t) * h / q + c) then (1:ℕ) else 0) = 1 := by
      intro c hc
      have hfun : (fun t : ℕ =>
          if d ∣ (2 * (r + n * t) * h / q + c) then (1:ℕ) else 0) =
          (fun t : ℕ =>
          if d ∣ (2 * m) * t + ((2 * r * m) / n + c) then (1:ℕ) else 0) := by
        funext t
        rw [hfloor t r]
        have harg : 2 * t * m + (2 * r * m) / n + c =
            (2 * m) * t + ((2 * r * m) / n + c) := by ring
        rw [harg]
      rw [hfun]
      exact Hpz73sRowsAux.sum_congruence hdpos hu_cop
    calc
      (∑ c ∈ Finset.range 2,
          ∑ t ∈ Finset.range d,
            if d ∣ (2 * (r + n * t) * h / q + c) then (1:ℕ) else 0)
          = ∑ c ∈ Finset.range 2, (1:ℕ) := Finset.sum_congr rfl hc
      _ = 2 := by simp
  change d * (∑ a ∈ Finset.range q, G a) = 2 * q
  rw [hqdn]
  rw [Hpz73sRowsAux.sum_range_mul hnpos (fun a => G a)]
  rw [Finset.sum_comm]
  have hinner' : ∀ r ∈ Finset.range n, (∑ t ∈ Finset.range d, G (r + n * t)) = 2 := by
    intro r hr
    exact hinner r
  rw [Finset.sum_congr rfl hinner']
  simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

end Conjectures.Goldbach
