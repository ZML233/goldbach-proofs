import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Hpk18mPascalSupportAux

private def M {p : ℕ} (A : Finset ℕ) (f : ℕ → ZMod p) (j : ℕ) : ZMod p :=
  ∑ a ∈ A, f a * (Nat.choose a j : ZMod p)

private lemma sum_comm_zmod {α β : Type*} {p : ℕ} (s : Finset α) (t : Finset β)
    (f : α → β → ZMod p) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, Finset.sum_add_distrib]

private lemma sum_comm_nat {α β : Type*} (s : Finset α) (t : Finset β) (f : α → β → ℕ) :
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

private lemma lucas_step {p : ℕ} [Fact (Nat.Prime p)] (a b : ℕ) :
    (Nat.choose a b : ZMod p) =
      (Nat.choose (a % p) (b % p) : ZMod p) * (Nat.choose (a / p) (b / p) : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a) (k := b)
  have hz : (Nat.choose a b : ZMod p) = ((Nat.choose (a % p) (b % p) * Nat.choose (a / p) (b / p) : ℕ) : ZMod p) :=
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
          · subst hab
            simp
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

private lemma zmod_mul_ne_zero {p : ℕ} [Fact (Nat.Prime p)] {a b : ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases zmod_mul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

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
  let L : List (ZMod p) := (S.toList.map (fun r : ℕ => (r : ZMod p))) ++ List.replicate (d - S.card) 0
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
      have hmem0 : (0 : ZMod p) ∈ L.map (fun x => (r : ZMod p) - x) := by
        exact List.mem_map.mpr ⟨(r : ZMod p), hmemL, sub_self _⟩
      have hprod0 : (L.map (fun x => (r : ZMod p) - x)).prod = 0 :=
        List.prod_eq_zero hmem0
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

private def extDigit (p d r : ℕ) : ZMod p :=
  if r ≤ d then ((-1 : ZMod p) ^ (d - r)) * (Nat.choose d r : ZMod p) else 0

private lemma choose_ne_zero_zmod {p d r : ℕ} [Fact (Nat.Prime p)] (hd : d < p) (hr : r ≤ d) :
    (Nat.choose d r : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ Nat.choose d r := (ZMod.natCast_eq_zero_iff (Nat.choose d r) p).mp h0
  have hfac : Nat.choose d r * Nat.factorial r * Nat.factorial (d - r) = Nat.factorial d :=
    Nat.choose_mul_factorial_mul_factorial hr
  have hdvd_fac : p ∣ Nat.factorial d := by
    rw [← hfac]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  have hle : p ≤ d := (Fact.out : Nat.Prime p).dvd_factorial.mp hdvd_fac
  omega

private lemma neg_one_pow_ne_zero_zmod {p : ℕ} [Fact (Nat.Prime p)] (m : ℕ) :
    (-1 : ZMod p) ^ m ≠ 0 := by
  induction m with
  | zero =>
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : Nat.Prime p).ne_one
    simp
  | succ m ih =>
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : Nat.Prime p).ne_one
    rw [pow_succ]
    exact zmod_mul_ne_zero ih (neg_ne_zero.mpr one_ne_zero)

private lemma extDigit_ne_zero_iff {p d r : ℕ} [Fact (Nat.Prime p)] (hd : d < p) :
    extDigit p d r ≠ 0 ↔ r ≤ d := by
  unfold extDigit
  split_ifs with hr
  · constructor
    · intro _; exact hr
    · intro _
      exact zmod_mul_ne_zero (neg_one_pow_ne_zero_zmod (d - r)) (choose_ne_zero_zmod hd hr)
  · simp [hr]

private lemma extDigit_card {p d : ℕ} [Fact (Nat.Prime p)] (hd : d < p) :
    ((Finset.range p).filter (fun r => extDigit p d r ≠ 0)).card = d + 1 := by
  have hfilt : (Finset.range p).filter (fun r => extDigit p d r ≠ 0) = Finset.range (d + 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, extDigit_ne_zero_iff hd]
    omega
  rw [hfilt, Finset.card_range]

private lemma extDigit_moment {p d t : ℕ} [Fact (Nat.Prime p)] (hd : d < p) :
    ∑ r ∈ Finset.range p, extDigit p d r * (Nat.choose r t : ZMod p) =
      if t = d then 1 else 0 := by
  have htrunc' :
      ∑ r ∈ Finset.range p, extDigit p d r * (Nat.choose r t : ZMod p) =
        ∑ r ∈ Finset.range (d + 1),
          ((-1 : ZMod p) ^ (d - r)) * (Nat.choose d r : ZMod p) * (Nat.choose r t : ZMod p) := by
    have hsub :
        ∑ r ∈ Finset.range (d + 1), extDigit p d r * (Nat.choose r t : ZMod p) =
          ∑ r ∈ Finset.range p, extDigit p d r * (Nat.choose r t : ZMod p) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ p)) ?_
      intro r _ hrnot
      have hgt : ¬ r ≤ d := by
        simp only [Finset.mem_range] at hrnot
        omega
      simp [extDigit, hgt]
    rw [← hsub]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hle : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp [extDigit, hle]
  rw [htrunc']
  by_cases htd : t = d
  · subst htd
    simp only [↓reduceIte]
    have hsingle : ∀ r ∈ Finset.range (t + 1),
        ((-1 : ZMod p) ^ (t - r)) * (Nat.choose t r : ZMod p) * (Nat.choose r t : ZMod p) =
          if r = t then 1 else 0 := by
      intro r hr
      have hle : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      split_ifs with hrt
      · subst hrt; simp
      · have hlt : r < t := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
    simp
  · simp only [htd, ↓reduceIte]
    by_cases hgt : d < t
    · refine Finset.sum_eq_zero fun r hr => ?_
      have hlt : r < t := by
        have := Finset.mem_range.mp hr
        omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · have hlt : t < d := by omega
      have hsplit : d + 1 = t + (d - t + 1) := by omega
      have hrew :
          ∑ r ∈ Finset.range (d + 1),
            ((-1 : ZMod p) ^ (d - r)) * (Nat.choose d r : ZMod p) * (Nat.choose r t : ZMod p) =
          ∑ r ∈ Finset.range (t + (d - t + 1)),
            ((-1 : ZMod p) ^ (d - r)) * (Nat.choose d r : ZMod p) * (Nat.choose r t : ZMod p) := by
        rw [← hsplit]
      rw [hrew, Finset.sum_range_add]
      have hlow :
          ∑ r ∈ Finset.range t,
            ((-1 : ZMod p) ^ (d - r)) * (Nat.choose d r : ZMod p) * (Nat.choose r t : ZMod p) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]
      rw [hlow, zero_add]
      have hshift :
          ∑ u ∈ Finset.range (d - t + 1),
            ((-1 : ZMod p) ^ (d - (t + u))) * (Nat.choose d (t + u) : ZMod p) *
              (Nat.choose (t + u) t : ZMod p) =
          (Nat.choose d t : ZMod p) *
            ∑ u ∈ Finset.range (d - t + 1),
              (1 : ZMod p) ^ u * (-1 : ZMod p) ^ (d - t - u) * (Nat.choose (d - t) u : ZMod p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu_le : u ≤ d - t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have htu_le : t + u ≤ d := by omega
        have hmul_nat : Nat.choose d (t + u) * Nat.choose (t + u) t =
            Nat.choose d t * Nat.choose (d - t) u := by
          have h := Nat.choose_mul (n := d) (k := t + u) (s := t) (Nat.le_add_right t u)
          simpa [Nat.add_sub_cancel_left] using h
        have hmul_z : (Nat.choose d (t + u) : ZMod p) * (Nat.choose (t + u) t : ZMod p) =
            (Nat.choose d t : ZMod p) * (Nat.choose (d - t) u : ZMod p) := by
          have := congrArg (fun n : ℕ => (n : ZMod p)) hmul_nat
          simpa [Nat.cast_mul] using this
        have hexp : d - (t + u) = d - t - u := Nat.sub_add_eq d t u
        rw [hexp, one_pow, one_mul, mul_assoc, hmul_z]
        ring
      rw [hshift, ← add_pow (1 : ZMod p) (-1 : ZMod p) (d - t)]
      have hpos : d - t ≠ 0 := by omega
      simp [hpos]

private lemma digit_prod_succ (p k j : ℕ) (hp : 0 < p) (hj : j < p ^ (k + 1)) :
    (∏ i ∈ Finset.range (k + 1), (j / p ^ i % p + 1)) =
      (∏ i ∈ Finset.range k, ((j % p ^ k) / p ^ i % p + 1)) * (j / p ^ k + 1) := by
  rw [Finset.prod_range_succ]
  have htop : j / p ^ k % p = j / p ^ k := by
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp k)]
    simpa [pow_succ'] using hj
  rw [htop]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hpi : 0 < p ^ i := pow_pos hp i
  have hdiv : j = (j / p ^ k) * p ^ k + j % p ^ k := by
    rw [mul_comm]; exact (Nat.div_add_mod j (p ^ k)).symm
  have hpow_split : p ^ k = p ^ i * (p * p ^ (k - 1 - i)) := by
    have : k = i + (1 + (k - 1 - i)) := by omega
    conv_lhs => rw [this]
    rw [pow_add, pow_add, pow_one]
  have hdigit : j / p ^ i % p = (j % p ^ k) / p ^ i % p := by
    set qk := j / p ^ k
    set rk := j % p ^ k
    have hstep : j / p ^ i = rk / p ^ i + (qk * p ^ (k - 1 - i)) * p := by
      have heq : j = rk + p ^ i * ((qk * p ^ (k - 1 - i)) * p) := by
        calc j = qk * p ^ k + rk := hdiv
        _ = qk * (p ^ i * (p * p ^ (k - 1 - i))) + rk := by rw [hpow_split]
        _ = rk + p ^ i * ((qk * p ^ (k - 1 - i)) * p) := by ring
      conv_lhs => rw [heq]
      rw [Nat.add_mul_div_left _ _ hpi]
    rw [hstep, Nat.add_mul_mod_self_right]
  rw [hdigit]

private lemma main_ind (p : ℕ) [Fact (Nat.Prime p)] :
    ∀ (k j : ℕ), j < p ^ k →
      let q := p ^ k
      let L := ∏ i ∈ Finset.range k, (j / p ^ i % p + 1)
      let A := Finset.range q
      let ok := fun f : ℕ → ZMod p => (∀ i : ℕ, i < j → M A f i = 0) ∧ M A f j ≠ 0
      let N := fun f : ℕ → ZMod p => (A.filter (fun x => f x ≠ 0)).card
      (∀ f : ℕ → ZMod p, ok f → L ≤ N f) ∧ ∃ f : ℕ → ZMod p, ok f ∧ N f = L := by
  classical
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : Nat.Prime p).ne_one
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    constructor
    · intro f hok
      dsimp only
      have hf0 : f 0 ≠ 0 := by
        simpa [M] using hok.2
      have hfilt : (Finset.range 1).filter (fun x => f x ≠ 0) = {0} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, _⟩; omega
        · rintro rfl; exact ⟨by omega, hf0⟩
      rw [pow_zero, hfilt]
      simp
    · refine ⟨fun _ => 1, ?_, ?_⟩
      · refine ⟨fun i hi => by omega, ?_⟩
        simp [M]
      · dsimp only
        have hfilt : (Finset.range 1).filter (fun _ => (1 : ZMod p) ≠ 0) = {0} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, _⟩; omega
          · rintro rfl; exact ⟨by omega, one_ne_zero⟩
        rw [pow_zero, hfilt]
        simp
  | succ k ih =>
    intro j hj
    set q' := p ^ k
    have hq'_pos : 0 < q' := pow_pos hp k
    have hq_eq : p ^ (k + 1) = p * q' := pow_succ' p k
    set d0 := j / q'
    set j' := j % q'
    have hd0_lt : d0 < p := by
      rw [Nat.div_lt_iff_lt_mul hq'_pos]
      simpa [hq_eq, mul_comm] using hj
    have hj'_lt : j' < q' := Nat.mod_lt j hq'_pos
    have hj_split : j = d0 * q' + j' := by
      rw [mul_comm]; exact (Nat.div_add_mod j q').symm
    have hL_eq : (∏ i ∈ Finset.range (k + 1), (j / p ^ i % p + 1)) =
        (∏ i ∈ Finset.range k, (j' / p ^ i % p + 1)) * (d0 + 1) :=
      digit_prod_succ p k j hp hj
    have hIH := ih j' hj'_lt
    constructor
    · intro f hok
      let g : ℕ → ℕ → ZMod p := fun d b =>
        ∑ r ∈ Finset.range p, f (r * q' + b) * (Nat.choose r d : ZMod p)
      have hM_split : ∀ d i', i' < q' →
          M (Finset.range (p ^ (k + 1))) f (d * q' + i') =
            M (Finset.range q') (g d) i' := by
        intro d i' hi'
        unfold M
        rw [hq_eq, sum_range_mul_split p q']
        have hstep :
            ∑ r ∈ Finset.range p, ∑ b ∈ Finset.range q',
              f (r * q' + b) * (Nat.choose (r * q' + b) (d * q' + i') : ZMod p) =
            ∑ r ∈ Finset.range p, ∑ b ∈ Finset.range q',
              (f (r * q' + b) * (Nat.choose r d : ZMod p)) * (Nat.choose b i' : ZMod p) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b hb => ?_
          rw [lucas_pow k r b d i' (Finset.mem_range.mp hb) hi']
          ring
        rw [hstep, sum_comm_zmod]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul]
      have hg_zero : ∀ d < d0, ∀ b < q', g d b = 0 := by
        intro d hd
        apply choose_moments_zero_implies_zero q' (g d)
        intro i' hi'
        have hilt : d * q' + i' < j := by
          rw [hj_split]
          have : (d + 1) * q' ≤ d0 * q' := Nat.mul_le_mul_right q' (by omega)
          rw [Nat.succ_mul] at this
          omega
        have := hok.1 (d * q' + i') hilt
        rw [hM_split d i' hi'] at this
        exact this
      have hgd0_ok : (∀ i' < j', M (Finset.range q') (g d0) i' = 0) ∧
          M (Finset.range q') (g d0) j' ≠ 0 := by
        constructor
        · intro i' hi'
          have hilt : d0 * q' + i' < j := by rw [hj_split]; omega
          have := hok.1 (d0 * q' + i') hilt
          rw [hM_split d0 i' (lt_trans hi' hj'_lt)] at this
          exact this
        · have := hok.2
          rw [hj_split, hM_split d0 j' hj'_lt] at this
          exact this
      set B := (Finset.range q').filter (fun b => g d0 b ≠ 0)
      have hB_lb : (∏ i ∈ Finset.range k, (j' / p ^ i % p + 1)) ≤ B.card :=
        hIH.1 (g d0) hgd0_ok
      have hfiber_lb : ∀ b ∈ B,
          d0 + 1 ≤ ((Finset.range p).filter (fun r => f (r * q' + b) ≠ 0)).card := by
        intro b hb
        have hb_lt : b < q' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have hgb_ne : g d0 b ≠ 0 := (Finset.mem_filter.mp hb).2
        exact single_digit_support_lb hd0_lt (fun r => f (r * q' + b))
          (fun t ht => hg_zero t ht b hb_lt) hgb_ne
      have hcard_eq :
          ((Finset.range (p ^ (k + 1))).filter (fun x => f x ≠ 0)).card =
            ∑ b ∈ Finset.range q',
              ((Finset.range p).filter (fun r => f (r * q' + b) ≠ 0)).card := by
        rw [Finset.card_filter, hq_eq, sum_range_mul_split p q', sum_comm_nat]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_filter]
      dsimp only
      rw [hL_eq, hcard_eq]
      calc (∏ i ∈ Finset.range k, (j' / p ^ i % p + 1)) * (d0 + 1)
          ≤ B.card * (d0 + 1) := Nat.mul_le_mul_right (d0 + 1) hB_lb
        _ = ∑ _b ∈ B, (d0 + 1) := by simp
        _ ≤ ∑ b ∈ B, ((Finset.range p).filter (fun r => f (r * q' + b) ≠ 0)).card :=
            Finset.sum_le_sum hfiber_lb
        _ ≤ ∑ b ∈ Finset.range q', ((Finset.range p).filter (fun r => f (r * q' + b) ≠ 0)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    · rcases hIH.2 with ⟨f', hf'_ok, hf'_card⟩
      let f : ℕ → ZMod p := fun a => extDigit p d0 (a / q') * f' (a % q')
      refine ⟨f, ?_, ?_⟩
      · have hM_prod : ∀ i < p ^ (k + 1),
            M (Finset.range (p ^ (k + 1))) f i =
              (if i / q' = d0 then 1 else 0) * M (Finset.range q') f' (i % q') := by
          intro i _
          have hi_split : i = (i / q') * q' + i % q' := by
            rw [mul_comm]; exact (Nat.div_add_mod i q').symm
          have hi'_lt : i % q' < q' := Nat.mod_lt i hq'_pos
          unfold M
          rw [hq_eq, sum_range_mul_split p q']
          have hstep :
              ∑ r ∈ Finset.range p, ∑ b ∈ Finset.range q',
                f (r * q' + b) * (Nat.choose (r * q' + b) i : ZMod p) =
              ∑ r ∈ Finset.range p, ∑ b ∈ Finset.range q',
                (extDigit p d0 r * (Nat.choose r (i / q') : ZMod p)) *
                  (f' b * (Nat.choose b (i % q') : ZMod p)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b hb => ?_
            have hb_lt : b < q' := Finset.mem_range.mp hb
            have hdiv_rb : (r * q' + b) / q' = r := by
              rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hq'_pos, Nat.div_eq_of_lt hb_lt, zero_add]
            have hmod_rb : (r * q' + b) % q' = b := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb_lt]
            have hluc : (Nat.choose (r * q' + b) i : ZMod p) =
                (Nat.choose r (i / q') : ZMod p) * (Nat.choose b (i % q') : ZMod p) := by
              conv_lhs => rw [hi_split]
              exact lucas_pow k r b (i / q') (i % q') hb_lt hi'_lt
            dsimp only [f]
            rw [hdiv_rb, hmod_rb, hluc]
            ring
          rw [hstep, ← Finset.sum_mul_sum, extDigit_moment hd0_lt]
        constructor
        · intro i hi
          rw [hM_prod i (lt_trans hi hj)]
          by_cases hdi : i / q' = d0
          · have hi'_lt_j' : i % q' < j' := by
              have hi_split : i = (i / q') * q' + i % q' := by
                rw [mul_comm]; exact (Nat.div_add_mod i q').symm
              rw [hdi] at hi_split
              omega
            simp [hdi, hf'_ok.1 (i % q') hi'_lt_j']
          · simp [hdi]
        · rw [hM_prod j hj]
          simp [d0, j', hf'_ok.2]
      · dsimp only
        rw [Finset.card_filter, hq_eq, sum_range_mul_split p q']
        have hstep :
            ∑ r ∈ Finset.range p, ∑ b ∈ Finset.range q', (if f (r * q' + b) ≠ 0 then 1 else 0) =
              ∑ r ∈ Finset.range p, ∑ b ∈ Finset.range q',
                (if extDigit p d0 r ≠ 0 then 1 else 0) * (if f' b ≠ 0 then 1 else 0) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b hb => ?_
          have hb_lt : b < q' := Finset.mem_range.mp hb
          have hdiv_rb : (r * q' + b) / q' = r := by
            rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ hq'_pos, Nat.div_eq_of_lt hb_lt, zero_add]
          have hmod_rb : (r * q' + b) % q' = b := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb_lt]
          have hiff : extDigit p d0 r * f' b ≠ 0 ↔ extDigit p d0 r ≠ 0 ∧ f' b ≠ 0 := by
            constructor
            · intro h
              exact ⟨fun h1 => h (by simp [h1]), fun h2 => h (by simp [h2])⟩
            · rintro ⟨h1, h2⟩
              exact zmod_mul_ne_zero h1 h2
          simp only [f, hdiv_rb, hmod_rb, hiff]
          split_ifs <;> simp_all
        dsimp only at hf'_card
        rw [hstep, ← Finset.sum_mul_sum, ← Finset.card_filter, ← Finset.card_filter,
          extDigit_card hd0_lt, hf'_card, hL_eq, mul_comm]

end Hpk18mPascalSupportAux

theorem Conjectures.Goldbach.Hpk18mPascalSupport : (by
  classical
  exact
    ∀ (p k : ℕ), Nat.Prime p →
    let q := p^k
    let M := fun (A : Finset ℕ) (f : ℕ → ZMod p) (j : ℕ) =>
      ∑ a ∈ A, f a * (Nat.choose a j : ZMod p)

    ∀ j : ℕ, j < q →
    let L := ∏ i ∈ Finset.range k, (j / p^i % p + 1)
    let A := Finset.range q
    let ok := fun f : ℕ → ZMod p => (∀ i : ℕ, i < j → M A f i = 0) ∧ M A f j ≠ 0
    let N := fun f : ℕ → ZMod p => (A.filter (fun x => f x ≠ 0)).card
    (∀ f : ℕ → ZMod p, ok f → L ≤ N f) ∧ ∃ f : ℕ → ZMod p, ok f ∧ N f = L) := by
  classical
  intro p k hp
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro q M j hj L A ok N
  exact Hpk18mPascalSupportAux.main_ind p k j hj
