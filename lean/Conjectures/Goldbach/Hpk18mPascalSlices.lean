import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Hpk18mPascalSlicesAux

private def M {p : ℕ} (A : Finset ℕ) (f : ℕ → ZMod p) (j : ℕ) : ZMod p :=
  ∑ a ∈ A, f a * (Nat.choose a j : ZMod p)

private lemma sum_comm_zmod {α β : Type*} {p : ℕ} (s : Finset α) (t : Finset β)
    (f : α → β → ZMod p) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, Finset.sum_add_distrib]

private lemma sum_range_mul_split {M_add : Type*} [AddCommMonoid M_add]
    (p q : ℕ) (f : ℕ → M_add) :
    (∑ a ∈ Finset.range (p * q), f a) =
      ∑ r ∈ Finset.range p, ∑ b ∈ Finset.range q, f (r * q + b) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma zmod_mul_eq_zero {p : ℕ} [Fact (Nat.Prime p)] {a b : ZMod p}
    (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hp : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have ha : (a.val : ZMod p) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod p) = b := ZMod.natCast_zmod_val b
  have hab : ((a.val * b.val : ℕ) : ZMod p) = 0 := by
    simpa [Nat.cast_mul, ha, hb] using h
  have hdvd : p ∣ a.val * b.val := (ZMod.natCast_eq_zero_iff _ p).mp hab
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · left; rw [← ha]; exact (ZMod.natCast_eq_zero_iff _ p).mpr h1
  · right; rw [← hb]; exact (ZMod.natCast_eq_zero_iff _ p).mpr h2

private lemma zmod_mul_inv_cancel {p : ℕ} [Fact (Nat.Prime p)] {a : ZMod p} (ha : a ≠ 0) :
    a * a⁻¹ = 1 := by
  have hp : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hval_lt : a.val < p := ZMod.val_lt a
  have hval_ne : a.val ≠ 0 := by
    intro h0
    apply ha
    rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero]
  have hndvd : ¬ p ∣ a.val := by
    intro hdvd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hval_ne) hdvd
    omega
  have hcop : Nat.Coprime a.val p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  rw [ZMod.mul_inv_eq_gcd, hcop.gcd_eq_one, Nat.cast_one]

private lemma lucas_step {p : ℕ} [Fact (Nat.Prime p)] (a b : ℕ) :
    (Nat.choose a b : ZMod p) =
      (Nat.choose (a % p) (b % p) : ZMod p) * (Nat.choose (a / p) (b / p) : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a) (k := b)
  have hz : (Nat.choose a b : ZMod p) =
      ((Nat.choose (a % p) (b % p) * Nat.choose (a / p) (b / p) : ℕ) : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
  simpa [Nat.cast_mul] using hz

private lemma lucas_pow {p : ℕ} [Fact (Nat.Prime p)] :
    ∀ (k r b d c : ℕ), b < p ^ k → c < p ^ k →
      (Nat.choose (r * p ^ k + b) (d * p ^ k + c) : ZMod p) =
        (Nat.choose r d : ZMod p) * (Nat.choose b c : ZMod p) := by
  intro k
  induction k with
  | zero =>
    intro r b d c hb hc
    have hb0 : b = 0 := by simpa using hb
    have hc0 : c = 0 := by simpa using hc
    subst hb0; subst hc0
    simp
  | succ k ih =>
    intro r b d c hb hc
    have hp : 0 < p := (Fact.out : Nat.Prime p).pos
    have hpow : p ^ (k + 1) = p ^ k * p := pow_succ p k
    have hA_mod : (r * p ^ (k + 1) + b) % p = b % p := by
      have : r * p ^ (k + 1) + b = (r * p ^ k) * p + b := by rw [hpow]; ring
      rw [this, Nat.mul_add_mod_self_right]
    have hB_mod : (d * p ^ (k + 1) + c) % p = c % p := by
      have : d * p ^ (k + 1) + c = (d * p ^ k) * p + c := by rw [hpow]; ring
      rw [this, Nat.mul_add_mod_self_right]
    have hA_div : (r * p ^ (k + 1) + b) / p = r * p ^ k + b / p := by
      have : r * p ^ (k + 1) + b = b + p * (r * p ^ k) := by rw [hpow]; ring
      rw [this, Nat.add_mul_div_left _ _ hp, add_comm]
    have hB_div : (d * p ^ (k + 1) + c) / p = d * p ^ k + c / p := by
      have : d * p ^ (k + 1) + c = c + p * (d * p ^ k) := by rw [hpow]; ring
      rw [this, Nat.add_mul_div_left _ _ hp, add_comm]
    have hb_div : b / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa [hpow] using hb
    have hc_div : c / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa [hpow] using hc
    rw [lucas_step (r * p ^ (k + 1) + b) (d * p ^ (k + 1) + c),
      hA_mod, hB_mod, hA_div, hB_div, ih r (b / p) d (c / p) hb_div hc_div]
    rw [lucas_step b c]
    ring

private lemma choose_moments_zero_implies_zero {p : ℕ} (m : ℕ) (h : ℕ → ZMod p)
    (hM : ∀ i < m, ∑ b ∈ Finset.range m, h b * (Nat.choose b i : ZMod p) = 0) :
    ∀ b < m, h b = 0 := by
  have hdown : ∀ t ≤ m, ∀ b < m, m - t ≤ b → h b = 0 := by
    intro t
    induction t with
    | zero =>
      intro _ b hb hle
      omega
    | succ t ih =>
      intro htm b hb hle
      by_cases hgt : m - t ≤ b
      · exact ih (by omega) b hb hgt
      · have hzero : ∑ a ∈ Finset.range m, h a * (Nat.choose a b : ZMod p) = 0 := hM b hb
        have hterm : ∀ a ∈ Finset.range m,
            h a * (Nat.choose a b : ZMod p) = if a = b then h b else 0 := by
          intro a ha
          have ha' : a < m := Finset.mem_range.mp ha
          split_ifs with hab
          · subst hab; simp
          · by_cases hlt : a < b
            · simp [Nat.choose_eq_zero_of_lt hlt]
            · have ha_ge : m - t ≤ a := by omega
              have ha0 : h a = 0 := ih (by omega) a ha' ha_ge
              simp [ha0]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hzero
        simpa [Finset.mem_range, hb] using hzero
  intro b hb
  exact hdown m (le_refl m) b hb (by omega)

private lemma mul_choose_zmod {p : ℕ} (r t : ℕ) (x : ZMod p) :
    ((r : ZMod p) - x) * (Nat.choose r t : ZMod p) =
      ((t + 1 : ℕ) : ZMod p) * (Nat.choose r (t + 1) : ZMod p) +
        ((t : ZMod p) - x) * (Nat.choose r t : ZMod p) := by
  have hnat : r * Nat.choose r t = (t + 1) * Nat.choose r (t + 1) + t * Nat.choose r t := by
    have h1 := Nat.choose_succ_right_eq r t
    by_cases hrt : t ≤ r
    · have h2 : Nat.choose r t * (r - t) + Nat.choose r t * t = Nat.choose r t * r := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hrt]
      have h3 : Nat.choose r (t + 1) * (t + 1) + Nat.choose r t * t = Nat.choose r t * r := by
        rw [h1]; exact h2
      have : r * Nat.choose r t = Nat.choose r t * r := mul_comm _ _
      have : (t + 1) * Nat.choose r (t + 1) = Nat.choose r (t + 1) * (t + 1) := mul_comm _ _
      have : t * Nat.choose r t = Nat.choose r t * t := mul_comm _ _
      omega
    · have hc1 : Nat.choose r t = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : Nat.choose r (t + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc1, hc2]
  have hz : (r : ZMod p) * (Nat.choose r t : ZMod p) =
      ((t + 1 : ℕ) : ZMod p) * (Nat.choose r (t + 1) : ZMod p) +
        (t : ZMod p) * (Nat.choose r t : ZMod p) := by
    have := congrArg (fun n : ℕ => (n : ZMod p)) hnat
    simpa [Nat.cast_add, Nat.cast_mul] using this
  calc ((r : ZMod p) - x) * (Nat.choose r t : ZMod p)
      = (r : ZMod p) * (Nat.choose r t : ZMod p) - x * (Nat.choose r t : ZMod p) := by ring
    _ = ((t + 1 : ℕ) : ZMod p) * (Nat.choose r (t + 1) : ZMod p) +
          (t : ZMod p) * (Nat.choose r t : ZMod p) - x * (Nat.choose r t : ZMod p) := by rw [hz]
    _ = ((t + 1 : ℕ) : ZMod p) * (Nat.choose r (t + 1) : ZMod p) +
          ((t : ZMod p) - x) * (Nat.choose r t : ZMod p) := by ring

private lemma list_prod_sub_expand {p : ℕ} (L : List (ZMod p)) :
    ∃ c : ℕ → ZMod p, ∀ r : ℕ,
      (L.map (fun x => (r : ZMod p) - x)).prod =
        (Nat.factorial L.length : ZMod p) * (Nat.choose r L.length : ZMod p) +
          ∑ t ∈ Finset.range L.length, c t * (Nat.choose r t : ZMod p) := by
  induction L with
  | nil =>
    refine ⟨fun _ => 0, fun r => ?_⟩
    simp
  | cons x L ih =>
    rcases ih with ⟨c, hc⟩
    let m := L.length
    let c' : ℕ → ZMod p := fun t =>
      (if t = m then (Nat.factorial m : ZMod p) * ((m : ZMod p) - x)
        else c t * ((t : ZMod p) - x)) +
      (if t = 0 then 0 else c (t - 1) * (t : ZMod p))
    refine ⟨c', fun r => ?_⟩
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [hc r]
    have hlead : ((r : ZMod p) - x) *
        ((Nat.factorial m : ZMod p) * (Nat.choose r m : ZMod p)) =
        (Nat.factorial (m + 1) : ZMod p) * (Nat.choose r (m + 1) : ZMod p) +
          (Nat.factorial m : ZMod p) * ((m : ZMod p) - x) * (Nat.choose r m : ZMod p) := by
      have hf : (Nat.factorial (m + 1) : ZMod p) =
          (Nat.factorial m : ZMod p) * ((m + 1 : ℕ) : ZMod p) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
      rw [hf]
      calc ((r : ZMod p) - x) * ((Nat.factorial m : ZMod p) * (Nat.choose r m : ZMod p))
          = (Nat.factorial m : ZMod p) * (((r : ZMod p) - x) * (Nat.choose r m : ZMod p)) := by ring
        _ = (Nat.factorial m : ZMod p) *
              (((m + 1 : ℕ) : ZMod p) * (Nat.choose r (m + 1) : ZMod p) +
                ((m : ZMod p) - x) * (Nat.choose r m : ZMod p)) := by rw [mul_choose_zmod]
        _ = (Nat.factorial m : ZMod p) * ((m + 1 : ℕ) : ZMod p) * (Nat.choose r (m + 1) : ZMod p) +
              (Nat.factorial m : ZMod p) * ((m : ZMod p) - x) * (Nat.choose r m : ZMod p) := by ring
    have htail : ((r : ZMod p) - x) *
        (∑ t ∈ Finset.range m, c t * (Nat.choose r t : ZMod p)) =
        (∑ t ∈ Finset.range m, c t * ((t + 1 : ℕ) : ZMod p) * (Nat.choose r (t + 1) : ZMod p)) +
          (∑ t ∈ Finset.range m, c t * ((t : ZMod p) - x) * (Nat.choose r t : ZMod p)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      calc ((r : ZMod p) - x) * (c t * (Nat.choose r t : ZMod p))
          = c t * (((r : ZMod p) - x) * (Nat.choose r t : ZMod p)) := by ring
        _ = c t * (((t + 1 : ℕ) : ZMod p) * (Nat.choose r (t + 1) : ZMod p) +
              ((t : ZMod p) - x) * (Nat.choose r t : ZMod p)) := by rw [mul_choose_zmod]
        _ = c t * ((t + 1 : ℕ) : ZMod p) * (Nat.choose r (t + 1) : ZMod p) +
              c t * ((t : ZMod p) - x) * (Nat.choose r t : ZMod p) := by ring
    have hsum_c' :
        ∑ t ∈ Finset.range (m + 1), c' t * (Nat.choose r t : ZMod p) =
          (Nat.factorial m : ZMod p) * ((m : ZMod p) - x) * (Nat.choose r m : ZMod p) +
            (∑ t ∈ Finset.range m, c t * ((t : ZMod p) - x) * (Nat.choose r t : ZMod p)) +
            (∑ t ∈ Finset.range m, c t * ((t + 1 : ℕ) : ZMod p) * (Nat.choose r (t + 1) : ZMod p)) := by
      have hsplit : ∑ t ∈ Finset.range (m + 1), c' t * (Nat.choose r t : ZMod p) =
          (∑ t ∈ Finset.range (m + 1),
            (if t = m then (Nat.factorial m : ZMod p) * ((m : ZMod p) - x)
              else c t * ((t : ZMod p) - x)) * (Nat.choose r t : ZMod p)) +
          (∑ t ∈ Finset.range (m + 1),
            (if t = 0 then 0 else c (t - 1) * (t : ZMod p)) * (Nat.choose r t : ZMod p)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [c']
        ring
      have hpart1 :
          (∑ t ∈ Finset.range (m + 1),
            (if t = m then (Nat.factorial m : ZMod p) * ((m : ZMod p) - x)
              else c t * ((t : ZMod p) - x)) * (Nat.choose r t : ZMod p)) =
            (∑ t ∈ Finset.range m, c t * ((t : ZMod p) - x) * (Nat.choose r t : ZMod p)) +
              (Nat.factorial m : ZMod p) * ((m : ZMod p) - x) * (Nat.choose r m : ZMod p) := by
        rw [Finset.sum_range_succ]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : t ≠ m := Nat.ne_of_lt (Finset.mem_range.mp ht)
        simp [hne]
      have hpart2 :
          (∑ t ∈ Finset.range (m + 1),
            (if t = 0 then 0 else c (t - 1) * (t : ZMod p)) * (Nat.choose r t : ZMod p)) =
            ∑ t ∈ Finset.range m, c t * ((t + 1 : ℕ) : ZMod p) * (Nat.choose r (t + 1) : ZMod p) := by
        rw [Finset.sum_range_succ']
        simp
      rw [hsplit, hpart1, hpart2]
      ring
    rw [mul_add, hlead, htail, hsum_c']
    ring

private lemma factorial_ne_zero_zmod {p d : ℕ} [Fact (Nat.Prime p)] (hd : d < p) :
    (Nat.factorial d : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ Nat.factorial d := (ZMod.natCast_eq_zero_iff (Nat.factorial d) p).mp h0
  have hle : p ≤ d := (Fact.out : Nat.Prime p).dvd_factorial.mp hdvd
  omega

private lemma single_digit_support_lb {p d : ℕ} [Fact (Nat.Prime p)] (hd : d < p)
    (s : ℕ → ZMod p)
    (hzero : ∀ t < d, ∑ r ∈ Finset.range p, s r * (Nat.choose r t : ZMod p) = 0)
    (hne : ∑ r ∈ Finset.range p, s r * (Nat.choose r d : ZMod p) ≠ 0) :
    d + 1 ≤ ((Finset.range p).filter (fun r => s r ≠ 0)).card := by
  classical
  set S := (Finset.range p).filter (fun r => s r ≠ 0)
  by_contra hlt
  have hle : S.card ≤ d := by omega
  let L : List (ZMod p) :=
    (S.toList.map (fun r : ℕ => (r : ZMod p))) ++ List.replicate (d - S.card) 0
  have hlen : L.length = d := by
    simp [L, Finset.length_toList]
    omega
  rcases list_prod_sub_expand (p := p) L with ⟨c, hc⟩
  have hvanish : ∀ r ∈ Finset.range p, s r * (L.map (fun x => (r : ZMod p) - x)).prod = 0 := by
    intro r hr
    by_cases hsr : s r = 0
    · simp [hsr]
    · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hr, hsr⟩
      have hmemL : (r : ZMod p) ∈ L := by
        apply List.mem_append_left
        exact List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hrS, rfl⟩
      have hmem0 : (0 : ZMod p) ∈ L.map (fun x => (r : ZMod p) - x) :=
        List.mem_map.mpr ⟨(r : ZMod p), hmemL, sub_self _⟩
      have hprod0 : (L.map (fun x => (r : ZMod p) - x)).prod = 0 := List.prod_eq_zero hmem0
      simp [hprod0]
  have hsum0 : ∑ r ∈ Finset.range p, s r * (L.map (fun x => (r : ZMod p) - x)).prod = 0 :=
    Finset.sum_eq_zero hvanish
  have hexp :
      ∑ r ∈ Finset.range p, s r * (L.map (fun x => (r : ZMod p) - x)).prod =
        (Nat.factorial d : ZMod p) * (∑ r ∈ Finset.range p, s r * (Nat.choose r d : ZMod p)) := by
    have h1 :
        ∑ r ∈ Finset.range p, s r * (L.map (fun x => (r : ZMod p) - x)).prod =
          ∑ r ∈ Finset.range p,
            (s r * ((Nat.factorial d : ZMod p) * (Nat.choose r d : ZMod p)) +
              ∑ t ∈ Finset.range d, s r * (c t * (Nat.choose r t : ZMod p))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hc r, hlen, mul_add, Finset.mul_sum]
    rw [h1, Finset.sum_add_distrib]
    have h2 :
        ∑ r ∈ Finset.range p, ∑ t ∈ Finset.range d, s r * (c t * (Nat.choose r t : ZMod p)) = 0 := by
      rw [sum_comm_zmod]
      refine Finset.sum_eq_zero fun t ht => ?_
      have hrearr :
          ∑ r ∈ Finset.range p, s r * (c t * (Nat.choose r t : ZMod p)) =
            c t * ∑ r ∈ Finset.range p, s r * (Nat.choose r t : ZMod p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hrearr, hzero t (Finset.mem_range.mp ht), mul_zero]
    rw [h2, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hexp] at hsum0
  have hfac := factorial_ne_zero_zmod (p := p) hd
  exact hne ((zmod_mul_eq_zero hsum0).resolve_left hfac)

private lemma factorial_choose_monic_expand {p : ℕ} (d : ℕ) :
    ∃ c : ℕ → ZMod p, ∀ r : ℕ,
      (Nat.factorial d : ZMod p) * (Nat.choose r d : ZMod p) =
        (r : ZMod p) ^ d + ∑ m ∈ Finset.range d, c m * (r : ZMod p) ^ m := by
  induction d with
  | zero =>
    refine ⟨fun _ => 0, fun r => ?_⟩
    simp
  | succ d ih =>
    rcases ih with ⟨c, hc⟩
    let c' : ℕ → ZMod p := fun m =>
      (if m = d then -(d : ZMod p) else -(d : ZMod p) * c m) +
      (if m = 0 then 0 else c (m - 1))
    refine ⟨c', fun r => ?_⟩
    have hrec : (Nat.factorial (d + 1) : ZMod p) * (Nat.choose r (d + 1) : ZMod p) =
        ((r : ZMod p) - (d : ZMod p)) *
          ((Nat.factorial d : ZMod p) * (Nat.choose r d : ZMod p)) := by
      have hf : (Nat.factorial (d + 1) : ZMod p) =
          (Nat.factorial d : ZMod p) * ((d + 1 : ℕ) : ZMod p) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
      have hm := mul_choose_zmod (p := p) r d (d : ZMod p)
      rw [sub_self, zero_mul, add_zero] at hm
      rw [hf]
      calc (Nat.factorial d : ZMod p) * ((d + 1 : ℕ) : ZMod p) * (Nat.choose r (d + 1) : ZMod p)
          = (Nat.factorial d : ZMod p) *
              (((d + 1 : ℕ) : ZMod p) * (Nat.choose r (d + 1) : ZMod p)) := by ring
        _ = (Nat.factorial d : ZMod p) * (((r : ZMod p) - (d : ZMod p)) * (Nat.choose r d : ZMod p)) := by
            rw [← hm]
        _ = ((r : ZMod p) - (d : ZMod p)) *
              ((Nat.factorial d : ZMod p) * (Nat.choose r d : ZMod p)) := by ring
    rw [hrec, hc r]
    have hsum_c' :
        ∑ m ∈ Finset.range (d + 1), c' m * (r : ZMod p) ^ m =
          (-(d : ZMod p)) * (r : ZMod p) ^ d +
            (∑ m ∈ Finset.range d, (-(d : ZMod p)) * c m * (r : ZMod p) ^ m) +
            (∑ m ∈ Finset.range d, c m * (r : ZMod p) ^ (m + 1)) := by
      have hsplit : ∑ m ∈ Finset.range (d + 1), c' m * (r : ZMod p) ^ m =
          (∑ m ∈ Finset.range (d + 1),
            (if m = d then -(d : ZMod p) else -(d : ZMod p) * c m) * (r : ZMod p) ^ m) +
          (∑ m ∈ Finset.range (d + 1),
            (if m = 0 then 0 else c (m - 1)) * (r : ZMod p) ^ m) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [c']
        ring
      have h1 :
          (∑ m ∈ Finset.range (d + 1),
            (if m = d then -(d : ZMod p) else -(d : ZMod p) * c m) * (r : ZMod p) ^ m) =
            (∑ m ∈ Finset.range d, (-(d : ZMod p)) * c m * (r : ZMod p) ^ m) +
              (-(d : ZMod p)) * (r : ZMod p) ^ d := by
        rw [Finset.sum_range_succ]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        have hne : m ≠ d := Nat.ne_of_lt (Finset.mem_range.mp hm)
        simp [hne]
      have h2 :
          (∑ m ∈ Finset.range (d + 1),
            (if m = 0 then 0 else c (m - 1)) * (r : ZMod p) ^ m) =
            ∑ m ∈ Finset.range d, c m * (r : ZMod p) ^ (m + 1) := by
        rw [Finset.sum_range_succ']
        simp
      rw [hsplit, h1, h2]
      ring
    have hmul_sum :
        ((r : ZMod p) - (d : ZMod p)) * (∑ m ∈ Finset.range d, c m * (r : ZMod p) ^ m) =
          (∑ m ∈ Finset.range d, c m * (r : ZMod p) ^ (m + 1)) +
            (∑ m ∈ Finset.range d, (-(d : ZMod p)) * c m * (r : ZMod p) ^ m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ]
      ring
    rw [mul_add, hmul_sum, hsum_c', pow_succ]
    ring

private lemma exists_divided_diff_pow {p : ℕ} [Fact (Nat.Prime p)] :
    ∀ (h : ℕ) (T : Finset ℕ), T ⊆ Finset.range p → T.card = h + 1 →
      ∃ s : ℕ → ZMod p,
        (∀ d < h, ∑ r ∈ T, s r * (r : ZMod p) ^ d = 0) ∧
        ∑ r ∈ T, s r * (r : ZMod p) ^ h = 1 := by
  classical
  intro h
  induction h with
  | zero =>
    intro T _ hcard
    rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
    refine ⟨fun _ => 1, fun d hd => by omega, ?_⟩
    simp
  | succ h ih =>
    intro T hTsub hcard
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    rcases hTne with ⟨a, haT⟩
    set T' := T.erase a
    have hT'sub : T' ⊆ Finset.range p := Finset.Subset.trans (Finset.erase_subset a T) hTsub
    have hT'card : T'.card = h + 1 := by
      rw [Finset.card_erase_of_mem haT, hcard]
      omega
    rcases ih T' hT'sub hT'card with ⟨s', hs'_zero, hs'_one⟩
    have ha_lt : a < p := Finset.mem_range.mp (hTsub haT)
    let s : ℕ → ZMod p := fun r =>
      if r = a then -(∑ x ∈ T', s' x * ((x : ZMod p) - (a : ZMod p))⁻¹)
      else s' r * ((r : ZMod p) - (a : ZMod p))⁻¹
    have hT_split : T = insert a T' := (Finset.insert_erase haT).symm
    have ha_not_T' : a ∉ T' := Finset.notMem_erase a T
    have hshifted : ∀ d ≤ h + 1,
        ∑ r ∈ T, s r * ((r : ZMod p) - (a : ZMod p)) ^ d = if d = h + 1 then 1 else 0 := by
      intro d hd
      cases d with
      | zero =>
        simp only [pow_zero, mul_one, (Nat.succ_ne_zero h).symm, ↓reduceIte]
        rw [hT_split, Finset.sum_insert ha_not_T']
        have htail : ∑ x ∈ T', s x = ∑ x ∈ T', s' x * ((x : ZMod p) - (a : ZMod p))⁻¹ := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ a := (Finset.mem_erase.mp hx).1
          simp [s, hne]
        rw [htail]
        simp [s]
      | succ k =>
        have hk : k ≤ h := by omega
        have hdrop : ∑ r ∈ T, s r * ((r : ZMod p) - (a : ZMod p)) ^ (k + 1) =
            ∑ r ∈ T', s' r * ((r : ZMod p) - (a : ZMod p)) ^ k := by
          rw [hT_split, Finset.sum_insert ha_not_T']
          simp only [sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero, zero_add]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hne : r ≠ a := (Finset.mem_erase.mp hr).1
          have hr_lt : r < p := Finset.mem_range.mp (hT'sub hr)
          have hsub_ne : (r : ZMod p) - (a : ZMod p) ≠ 0 := by
            intro h0
            have heq : (r : ZMod p) = (a : ZMod p) := sub_eq_zero.mp h0
            have hmod : r % p = a % p := (ZMod.natCast_eq_natCast_iff' r a p).mp heq
            rw [Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt ha_lt] at hmod
            exact hne hmod
          have hinv := zmod_mul_inv_cancel hsub_ne
          dsimp only [s]
          simp only [hne, ↓reduceIte]
          rw [pow_succ]
          calc s' r * ((r : ZMod p) - (a : ZMod p))⁻¹ *
                (((r : ZMod p) - (a : ZMod p)) ^ k * ((r : ZMod p) - (a : ZMod p)))
              = s' r * ((r : ZMod p) - (a : ZMod p)) ^ k *
                  (((r : ZMod p) - (a : ZMod p)) * ((r : ZMod p) - (a : ZMod p))⁻¹) := by ring
            _ = s' r * ((r : ZMod p) - (a : ZMod p)) ^ k := by rw [hinv, mul_one]
        rw [hdrop]
        have hexp : ∑ r ∈ T', s' r * ((r : ZMod p) - (a : ZMod p)) ^ k =
            ∑ m ∈ Finset.range (k + 1),
              ((-(a : ZMod p)) ^ (k - m) * (Nat.choose k m : ZMod p)) *
                (∑ r ∈ T', s' r * (r : ZMod p) ^ m) := by
          have h1 : ∑ r ∈ T', s' r * ((r : ZMod p) - (a : ZMod p)) ^ k =
              ∑ r ∈ T', ∑ m ∈ Finset.range (k + 1),
                s' r * ((r : ZMod p) ^ m * (-(a : ZMod p)) ^ (k - m) * (Nat.choose k m : ZMod p)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
          rw [h1, sum_comm_zmod]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hexp]
        by_cases hkh : k = h
        · subst hkh
          simp only [↓reduceIte]
          rw [Finset.sum_range_succ]
          have hlow : ∑ m ∈ Finset.range k,
              ((-(a : ZMod p)) ^ (k - m) * (Nat.choose k m : ZMod p)) *
                (∑ r ∈ T', s' r * (r : ZMod p) ^ m) = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            rw [hs'_zero m (Finset.mem_range.mp hm), mul_zero]
          rw [hlow, zero_add, hs'_one]
          simp
        · have hklt : k < h := by omega
          have hne_succ : k + 1 ≠ h + 1 := by omega
          simp only [hne_succ, ↓reduceIte]
          refine Finset.sum_eq_zero fun m hm => ?_
          have hm_lt : m < h := by
            have := Finset.mem_range.mp hm
            omega
          rw [hs'_zero m hm_lt, mul_zero]
    refine ⟨s, ?_, ?_⟩
    · intro d hd
      have hexp : ∑ r ∈ T, s r * (r : ZMod p) ^ d =
          ∑ m ∈ Finset.range (d + 1),
            ((a : ZMod p) ^ (d - m) * (Nat.choose d m : ZMod p)) *
              (∑ r ∈ T, s r * ((r : ZMod p) - (a : ZMod p)) ^ m) := by
        have h1 : ∑ r ∈ T, s r * (r : ZMod p) ^ d =
            ∑ r ∈ T, ∑ m ∈ Finset.range (d + 1),
              s r * (((r : ZMod p) - (a : ZMod p)) ^ m * (a : ZMod p) ^ (d - m) *
                (Nat.choose d m : ZMod p)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr_eq : (r : ZMod p) = ((r : ZMod p) - (a : ZMod p)) + (a : ZMod p) := by ring
          conv_lhs => rw [hr_eq]
          rw [add_pow, Finset.mul_sum]
        rw [h1, sum_comm_zmod]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hexp]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_lt : m < h + 1 := by
        have := Finset.mem_range.mp hm
        omega
      rw [hshifted m (le_of_lt hm_lt)]
      simp [Nat.ne_of_lt hm_lt]
    · have hexp : ∑ r ∈ T, s r * (r : ZMod p) ^ (h + 1) =
          ∑ m ∈ Finset.range (h + 2),
            ((a : ZMod p) ^ (h + 1 - m) * (Nat.choose (h + 1) m : ZMod p)) *
              (∑ r ∈ T, s r * ((r : ZMod p) - (a : ZMod p)) ^ m) := by
        have h1 : ∑ r ∈ T, s r * (r : ZMod p) ^ (h + 1) =
            ∑ r ∈ T, ∑ m ∈ Finset.range (h + 2),
              s r * (((r : ZMod p) - (a : ZMod p)) ^ m * (a : ZMod p) ^ (h + 1 - m) *
                (Nat.choose (h + 1) m : ZMod p)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hr_eq : (r : ZMod p) = ((r : ZMod p) - (a : ZMod p)) + (a : ZMod p) := by ring
          conv_lhs => rw [hr_eq]
          rw [add_pow, Finset.mul_sum]
        rw [h1, sum_comm_zmod]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hexp, Finset.sum_range_succ]
      have hlow : ∑ m ∈ Finset.range (h + 1),
          ((a : ZMod p) ^ (h + 1 - m) * (Nat.choose (h + 1) m : ZMod p)) *
            (∑ r ∈ T, s r * ((r : ZMod p) - (a : ZMod p)) ^ m) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm_lt : m < h + 1 := Finset.mem_range.mp hm
        rw [hshifted m (le_of_lt hm_lt)]
        simp [Nat.ne_of_lt hm_lt]
      rw [hlow, zero_add, hshifted (h + 1) (le_refl _)]
      simp

private lemma exists_fiber_weights {p h : ℕ} [Fact (Nat.Prime p)] (hh : h < p)
    (T : Finset ℕ) (hTsub : T ⊆ Finset.range p) (hcard : T.card = h + 1) :
    ∃ s : ℕ → ZMod p,
      (∀ r, r ∉ T → s r = 0) ∧
      (∀ d < h, ∑ r ∈ T, s r * (Nat.choose r d : ZMod p) = 0) ∧
      ∑ r ∈ T, s r * (Nat.choose r h : ZMod p) = 1 := by
  classical
  rcases exists_divided_diff_pow h T hTsub hcard with ⟨s0, hs0_zero, hs0_one⟩
  let s : ℕ → ZMod p := fun r => if r ∈ T then (Nat.factorial h : ZMod p) * s0 r else 0
  refine ⟨s, fun r hr => by simp [s, hr], ?_, ?_⟩
  · intro d hd
    have hfac_ne : (Nat.factorial d : ZMod p) ≠ 0 := factorial_ne_zero_zmod (lt_trans hd hh)
    rcases factorial_choose_monic_expand (p := p) d with ⟨c, hc⟩
    have hmul : (Nat.factorial d : ZMod p) * (∑ r ∈ T, s0 r * (Nat.choose r d : ZMod p)) = 0 := by
      have h1 : (Nat.factorial d : ZMod p) * (∑ r ∈ T, s0 r * (Nat.choose r d : ZMod p)) =
          ∑ r ∈ T, (s0 r * (r : ZMod p) ^ d +
            ∑ m ∈ Finset.range d, s0 r * (c m * (r : ZMod p) ^ m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        calc (Nat.factorial d : ZMod p) * (s0 r * (Nat.choose r d : ZMod p))
            = s0 r * ((Nat.factorial d : ZMod p) * (Nat.choose r d : ZMod p)) := by ring
          _ = s0 r * ((r : ZMod p) ^ d + ∑ m ∈ Finset.range d, c m * (r : ZMod p) ^ m) := by
              rw [hc r]
          _ = s0 r * (r : ZMod p) ^ d + ∑ m ∈ Finset.range d, s0 r * (c m * (r : ZMod p) ^ m) := by
              rw [mul_add, Finset.mul_sum]
      rw [h1, Finset.sum_add_distrib, hs0_zero d hd, zero_add, sum_comm_zmod]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_lt : m < h := lt_trans (Finset.mem_range.mp hm) hd
      have hrearr : ∑ r ∈ T, s0 r * (c m * (r : ZMod p) ^ m) =
          c m * ∑ r ∈ T, s0 r * (r : ZMod p) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hrearr, hs0_zero m hm_lt, mul_zero]
    have h0 : ∑ r ∈ T, s0 r * (Nat.choose r d : ZMod p) = 0 :=
      (zmod_mul_eq_zero hmul).resolve_left hfac_ne
    have hs_eq : ∑ r ∈ T, s r * (Nat.choose r d : ZMod p) =
        (Nat.factorial h : ZMod p) * ∑ r ∈ T, s0 r * (Nat.choose r d : ZMod p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [s, hr, ↓reduceIte]
      ring
    rw [hs_eq, h0, mul_zero]
  · rcases factorial_choose_monic_expand (p := p) h with ⟨c, hc⟩
    have h1 : ∑ r ∈ T, s r * (Nat.choose r h : ZMod p) =
        ∑ r ∈ T, (s0 r * (r : ZMod p) ^ h +
          ∑ m ∈ Finset.range h, s0 r * (c m * (r : ZMod p) ^ m)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [s, hr, ↓reduceIte]
      calc (Nat.factorial h : ZMod p) * s0 r * (Nat.choose r h : ZMod p)
          = s0 r * ((Nat.factorial h : ZMod p) * (Nat.choose r h : ZMod p)) := by ring
        _ = s0 r * ((r : ZMod p) ^ h + ∑ m ∈ Finset.range h, c m * (r : ZMod p) ^ m) := by
            rw [hc r]
        _ = s0 r * (r : ZMod p) ^ h + ∑ m ∈ Finset.range h, s0 r * (c m * (r : ZMod p) ^ m) := by
            rw [mul_add, Finset.mul_sum]
    rw [h1, Finset.sum_add_distrib, hs0_one, sum_comm_zmod]
    have h2 : ∑ m ∈ Finset.range h, ∑ r ∈ T, s0 r * (c m * (r : ZMod p) ^ m) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hrearr : ∑ r ∈ T, s0 r * (c m * (r : ZMod p) ^ m) =
          c m * ∑ r ∈ T, s0 r * (r : ZMod p) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hrearr, hs0_zero m (Finset.mem_range.mp hm), mul_zero]
    rw [h2, add_zero]

end Hpk18mPascalSlicesAux

theorem Conjectures.Goldbach.Hpk18mPascalSlices : (by
  classical
  exact
    ∀ (p k : ℕ), Nat.Prime p →
    let q := p^k
    let M := fun (A : Finset ℕ) (f : ℕ → ZMod p) (j : ℕ) =>
      ∑ a ∈ A, f a * (Nat.choose a j : ZMod p)
    let D := fun (A : Finset ℕ) (n : ℕ) =>
      (Finset.range n).filter (fun j => ∃ f : ℕ → ZMod p,
        (∀ i : ℕ, i < j → M A f i = 0) ∧ M A f j ≠ 0)

    ∀ A : Finset ℕ, A ⊆ Finset.range (p*q) → ∀ h : ℕ, h < p →
    let R := (Finset.range q).filter (fun x => h < (A.filter (fun a => a % q = x)).card)
    ∀ i : ℕ, i < q → (h*q+i ∈ D A (p*q) ↔ i ∈ D R q)) := by
  classical
  intro p k hp
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro q M D A hAsub h hh R i hi
  have hq_pos : 0 < q := pow_pos hp.pos k
  have hhq_lt : h * q + i < p * q := by
    have : (h + 1) * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
    rw [Nat.succ_mul] at this
    omega
  have hM_ind : ∀ (f : ℕ → ZMod p) (d i' : ℕ), i' < q →
      M A f (d * q + i') =
        ∑ b ∈ Finset.range q,
          (∑ r ∈ Finset.range p,
            (if r * q + b ∈ A then f (r * q + b) else 0) * (Nat.choose r d : ZMod p)) *
          (Nat.choose b i' : ZMod p) := by
    intro f d i' hi'
    dsimp only [M]
    have hpad : (∑ a ∈ A, f a * (Nat.choose a (d * q + i') : ZMod p)) =
        ∑ a ∈ Finset.range (p * q),
          (if a ∈ A then f a else 0) * (Nat.choose a (d * q + i') : ZMod p) := by
      have hsub := Finset.sum_subset hAsub (f := fun a =>
          (if a ∈ A then f a else 0) * (Nat.choose a (d * q + i') : ZMod p)) (by
        intro a _ ha
        simp [ha])
      rw [← hsub]
      refine Finset.sum_congr rfl fun a ha => by simp [ha]
    rw [hpad, Hpk18mPascalSlicesAux.sum_range_mul_split p q]
    have hstep :
        ∑ r ∈ Finset.range p, ∑ b ∈ Finset.range q,
          (if r * q + b ∈ A then f (r * q + b) else 0) *
            (Nat.choose (r * q + b) (d * q + i') : ZMod p) =
        ∑ r ∈ Finset.range p, ∑ b ∈ Finset.range q,
          ((if r * q + b ∈ A then f (r * q + b) else 0) * (Nat.choose r d : ZMod p)) *
            (Nat.choose b i' : ZMod p) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b hb => ?_
      rw [Hpk18mPascalSlicesAux.lucas_pow k r b d i' (Finset.mem_range.mp hb) hi']
      ring
    rw [hstep, Hpk18mPascalSlicesAux.sum_comm_zmod]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]
  have hfiber_card : ∀ b ∈ Finset.range q,
      ((Finset.range p).filter (fun r => r * q + b ∈ A)).card =
        (A.filter (fun a => a % q = b)).card := by
    intro b hb
    have hb_lt : b < q := Finset.mem_range.mp hb
    have himg : ((Finset.range p).filter (fun r => r * q + b ∈ A)).image (fun r => r * q + b) =
        A.filter (fun a => a % q = b) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨r, ⟨_, hra⟩, rfl⟩
        exact ⟨hra, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb_lt]⟩
      · rintro ⟨haA, hamod⟩
        have ha_lt : a < p * q := Finset.mem_range.mp (hAsub haA)
        have hr_lt : a / q < p := by
          rw [Nat.div_lt_iff_lt_mul hq_pos]
          simpa [mul_comm] using ha_lt
        refine ⟨a / q, ⟨hr_lt, ?_⟩, ?_⟩
        · have heq : a / q * q + b = a := by
            rw [← hamod, mul_comm]
            exact Nat.div_add_mod a q
          rwa [heq]
        · rw [← hamod, mul_comm]
          exact Nat.div_add_mod a q
    rw [← himg, Finset.card_image_of_injOn]
    intro r₁ _ r₂ _ heq
    have hmul : r₁ * q = r₂ * q := Nat.add_right_cancel heq
    exact Nat.eq_of_mul_eq_mul_right hq_pos hmul
  simp only [D, Finset.mem_filter, Finset.mem_range, hhq_lt, hi, true_and]
  constructor
  · rintro ⟨f, hf_zero, hf_ne⟩
    let g : ℕ → ℕ → ZMod p := fun d b =>
      ∑ r ∈ Finset.range p,
        (if r * q + b ∈ A then f (r * q + b) else 0) * (Nat.choose r d : ZMod p)
    have hg_zero : ∀ d < h, ∀ b < q, g d b = 0 := by
      intro d hd
      apply Hpk18mPascalSlicesAux.choose_moments_zero_implies_zero q (g d)
      intro i' hi'
      have hilt : d * q + i' < h * q + i := by
        have : (d + 1) * q ≤ h * q := Nat.mul_le_mul_right q (by omega)
        rw [Nat.succ_mul] at this
        omega
      have h0 := hf_zero (d * q + i') hilt
      rw [hM_ind f d i' hi'] at h0
      exact h0
    have hsupp : ∀ b ∈ Finset.range q, g h b ≠ 0 → b ∈ R := by
      intro b hb hgb_ne
      have hb_lt : b < q := Finset.mem_range.mp hb
      have hlb := Hpk18mPascalSlicesAux.single_digit_support_lb hh
        (fun r => if r * q + b ∈ A then f (r * q + b) else 0)
        (fun t ht => hg_zero t ht b hb_lt) hgb_ne
      have hsub : (Finset.range p).filter (fun r => (if r * q + b ∈ A then f (r * q + b) else 0) ≠ 0) ⊆
          (Finset.range p).filter (fun r => r * q + b ∈ A) := by
        intro r hr
        simp only [Finset.mem_filter] at hr ⊢
        refine ⟨hr.1, ?_⟩
        by_contra hnotA
        exact hr.2 (by simp [hnotA])
      have hcard_le : h + 1 ≤ (A.filter (fun a => a % q = b)).card := by
        rw [← hfiber_card b hb]
        exact le_trans hlb (Finset.card_le_card hsub)
      exact Finset.mem_filter.mpr ⟨hb, by omega⟩
    have hMR_eq : ∀ i' < q, M R (g h) i' = M A f (h * q + i') := by
      intro i' hi'
      rw [hM_ind f h i' hi']
      dsimp only [M]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro b hb hbnotR
      by_cases hgb : g h b = 0
      · simp [hgb]
      · exact False.elim (hbnotR (hsupp b hb hgb))
    refine ⟨g h, ?_, ?_⟩
    · intro i' hi'
      rw [hMR_eq i' (lt_trans hi' hi)]
      exact hf_zero (h * q + i') (by omega)
    · rw [hMR_eq i hi]
      exact hf_ne
  · rintro ⟨u, hu_zero, hu_ne⟩
    have hex_fiber : ∀ b : ℕ, b ∈ R →
        ∃ s : ℕ → ZMod p,
          (∀ r, r ∈ Finset.range p → s r ≠ 0 → r * q + b ∈ A) ∧
          (∀ d < h, ∑ r ∈ Finset.range p, s r * (Nat.choose r d : ZMod p) = 0) ∧
          ∑ r ∈ Finset.range p, s r * (Nat.choose r h : ZMod p) = 1 := by
      intro b hbR
      have hb_range : b ∈ Finset.range q := (Finset.mem_filter.mp hbR).1
      have hcard_ge : h + 1 ≤ ((Finset.range p).filter (fun r => r * q + b ∈ A)).card := by
        rw [hfiber_card b hb_range]
        have := (Finset.mem_filter.mp hbR).2
        omega
      rcases Finset.exists_subset_card_eq hcard_ge with ⟨T, hTsub_filt, hTcard⟩
      have hTsub_range : T ⊆ Finset.range p := Finset.Subset.trans hTsub_filt (Finset.filter_subset _ _)
      rcases Hpk18mPascalSlicesAux.exists_fiber_weights hh T hTsub_range hTcard with
        ⟨s, hs_out, hs_zero, hs_one⟩
      refine ⟨s, ?_, ?_, ?_⟩
      · intro r _ hsr
        have hrT : r ∈ T := by
          by_contra hrnot
          exact hsr (hs_out r hrnot)
        exact (Finset.mem_filter.mp (hTsub_filt hrT)).2
      · intro d hd
        have hsub : ∑ r ∈ T, s r * (Nat.choose r d : ZMod p) =
            ∑ r ∈ Finset.range p, s r * (Nat.choose r d : ZMod p) := by
          refine Finset.sum_subset hTsub_range ?_
          intro r _ hrnot
          simp [hs_out r hrnot]
        rw [← hsub, hs_zero d hd]
      · have hsub : ∑ r ∈ T, s r * (Nat.choose r h : ZMod p) =
            ∑ r ∈ Finset.range p, s r * (Nat.choose r h : ZMod p) := by
          refine Finset.sum_subset hTsub_range ?_
          intro r _ hrnot
          simp [hs_out r hrnot]
        rw [← hsub, hs_one]
    let fiberW : ℕ → ℕ → ZMod p := fun b =>
      if hb : b ∈ R then Classical.choose (hex_fiber b hb) else fun _ => 0
    let f : ℕ → ZMod p := fun a => u (a % q) * fiberW (a % q) (a / q)
    have hf_moment : ∀ d i', d ≤ h → i' < q →
        M A f (d * q + i') = if d = h then M R u i' else 0 := by
      intro d i' hd hi'
      rw [hM_ind f d i' hi']
      have hterm : ∀ b ∈ Finset.range q,
          (∑ r ∈ Finset.range p,
            (if r * q + b ∈ A then f (r * q + b) else 0) * (Nat.choose r d : ZMod p)) =
          if b ∈ R then (if d = h then u b else 0) else 0 := by
        intro b hb
        have hb_lt : b < q := Finset.mem_range.mp hb
        by_cases hbR : b ∈ R
        · simp only [hbR, ↓reduceIte]
          have hspec := Classical.choose_spec (hex_fiber b hbR)
          have hs_eq : ∀ r ∈ Finset.range p,
              (if r * q + b ∈ A then f (r * q + b) else 0) =
                u b * Classical.choose (hex_fiber b hbR) r := by
            intro r hr
            have hdiv_rb : (r * q + b) / q = r := by
              rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt hb_lt, zero_add]
            have hmod_rb : (r * q + b) % q = b := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb_lt]
            by_cases hrA : r * q + b ∈ A
            · have hfW : fiberW b = Classical.choose (hex_fiber b hbR) := dif_pos hbR
              simp only [hrA, ↓reduceIte, f, hdiv_rb, hmod_rb, hfW]
            · simp only [hrA, ↓reduceIte]
              have hs0 : Classical.choose (hex_fiber b hbR) r = 0 := by
                by_contra hne
                exact hrA (hspec.1 r hr hne)
              simp [hs0]
          have hsum_eq :
              (∑ r ∈ Finset.range p,
                (if r * q + b ∈ A then f (r * q + b) else 0) * (Nat.choose r d : ZMod p)) =
              u b * ∑ r ∈ Finset.range p,
                Classical.choose (hex_fiber b hbR) r * (Nat.choose r d : ZMod p) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [hs_eq r hr]
            ring
          rw [hsum_eq]
          by_cases hdh : d = h
          · subst hdh
            rw [hspec.2.2]
            simp
          · have hdlt : d < h := by omega
            rw [hspec.2.1 d hdlt]
            simp [hdh]
        · simp only [hbR, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hmod_rb : (r * q + b) % q = b := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb_lt]
          simp [f, fiberW, hbR, hmod_rb]
      rw [Finset.sum_congr rfl fun b hb => by rw [hterm b hb]]
      by_cases hdh : d = h
      · subst hdh
        simp only [↓reduceIte]
        dsimp only [M]
        symm
        have hRsub : R ⊆ Finset.range q := Finset.filter_subset _ _
        have hsub := Finset.sum_subset hRsub (f := fun b =>
          (if b ∈ R then u b else 0) * (Nat.choose b i' : ZMod p)) (by
            intro b _ hbnotR; simp [hbnotR])
        rw [← hsub]
        refine Finset.sum_congr rfl fun b hbR => by simp [hbR]
      · simp [hdh]
    refine ⟨f, ?_, ?_⟩
    · intro t ht
      have ht_split : t = (t / q) * q + t % q := by
        rw [mul_comm]; exact (Nat.div_add_mod t q).symm
      have ht_mod : t % q < q := Nat.mod_lt t hq_pos
      have ht_div_le : t / q ≤ h := by
        by_contra hgt
        have hge : h + 1 ≤ t / q := by omega
        have hmul : (h + 1) * q ≤ (t / q) * q := Nat.mul_le_mul_right q hge
        rw [Nat.succ_mul] at hmul
        omega
      rw [ht_split, hf_moment (t / q) (t % q) ht_div_le ht_mod]
      by_cases hdh : t / q = h
      · have hmod_lt : t % q < i := by
          rw [hdh] at ht_split
          omega
        simp [hdh, hu_zero (t % q) hmod_lt]
      · simp [hdh]
    · rw [hf_moment h i (le_refl h) hi]
      simp [hu_ne]
