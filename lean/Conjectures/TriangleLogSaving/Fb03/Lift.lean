import Conjectures.TriangleLogSaving.Fb03.Layers

noncomputable section
namespace Rect
open Finset Filter Real
open scoped Classical BigOperators

theorem atom_mod {q d n a b : ℕ} (h : q ∣ d) :
    atom q n a b = atom q (n % d) (a % d) (b % d) := by
  unfold atom
  split
  · refine prod_congr rfl fun p hp => ?_
    have hpd := dvd_trans (Nat.mem_primeFactors.mp hp).2.1 h
    have hn : n % d % p = n % p := (Nat.mod_modEq n d).of_dvd hpd
    have hab : (a % d * (b % d)) % p = (a*b) % p :=
      ((Nat.mod_modEq a d).mul (Nat.mod_modEq b d)).of_dvd hpd
    simp only [loc, hn, hab]
  · rfl

private theorem gram_mod_lift {q r d : ℕ} (hd : d = Nat.lcm q r) (n a b : ℕ) :
    gram q r n a b = gram q r (n % d) (a % d) (b % d) := by
  subst d
  unfold gram
  refine expect_congr rfl fun m hm => ?_
  have he := Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hm).1)
  rw [atom_mod (Nat.dvd_lcm_left q r), atom_mod (Nat.dvd_lcm_right q r), he]

private theorem liftAverage {s t : Finset ℕ} {d : ℕ} {K : ℝ}
    (hm : ∀ x ∈ s, x % d ∈ t)
    (hb : ∀ i ∈ t, ((s.filter fun x => x % d = i).card:ℝ) * t.card ≤ K)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ x ∈ s, f (x % d)) ≤ K * 𝔼 i ∈ t, f i := by
  rw [← sum_fiberwise_of_maps_to hm, expect_eq_sum_div_card, ← mul_div_assoc,
    ← div_mul_eq_mul_div, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have e : (∑ x ∈ s.filter (fun x => x % d = i), f (x % d)) =
      ∑ _x ∈ s.filter (fun x => x % d = i), f i :=
    sum_congr rfl fun _ hx => congrArg f (mem_filter.mp hx).2
  rw [e, sum_const, nsmul_eq_mul]
  have ht : (0:ℝ) < t.card := by exact_mod_cast card_pos.mpr ⟨i, hi⟩
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ ht).mpr (hb i hi)) (hf i)

private theorem liftRangeCard {X d : ℕ} (hdX : d ≤ X) (i : ℕ) :
    ((E X).filter fun n => n % d = i).card * d ≤ 3*X := by
  calc
    _ ≤ (range (2*X/d+1)).card * d := by
      refine Nat.mul_le_mul_right d (card_le_card_of_injOn (fun n => n/d) ?_ ?_)
      · intro n hn
        have he := (mem_filter.mp hn).1
        have hlt := (mem_Ico.mp (mem_filter.mp he).1).2
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le))
      · intro n hn m hm h
        have he : n % d = m % d := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
        change n / d = m / d at h
        rw [← Nat.mod_add_div n d, ← Nat.mod_add_div m d, he, h]
    _ ≤ 3*X := by
      rw [card_range, Nat.add_mul, one_mul]
      have h := Nat.div_mul_le_self (2*X) d
      omega

private theorem liftRange {X d : ℕ} (hd : 0 < d) (hdX : d ≤ X) (f : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    (∑ x ∈ E X, f (x % d)) ≤ (3*X:ℝ) * 𝔼 i ∈ range d, f i := by
  refine liftAverage (fun x _ => mem_range.mpr (Nat.mod_lt x hd)) ?_ f hf
  intro i _
  rw [card_range]
  exact_mod_cast liftRangeCard hdX i

private theorem liftPool {X d : ℕ} (hX : Prepared X) (hd : 0 < d) (hdQ : d ≤ (limitQ X)^2)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ x ∈ pool X, f (x % d)) ≤ (8*(Y X:ℝ) / log X) * 𝔼 i ∈ reduced d, f i := by
  obtain ⟨hl, _, _, _, _, _, hp, _, hu⟩ := hX
  refine liftAverage ?_ ?_ f hf
  · intro p h
    have hpd : d < p := lt_of_le_of_lt hdQ (hp p h).1
    have hc := Nat.coprime_of_lt_prime hd.ne' hpd (mem_filter.mp h).2
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
    rwa [Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq p d).gcd_eq, ← Nat.coprime_iff_gcd_eq_one]
  · intro i hi
    have he : (reduced d).card = d.totient := by
      rw [reduced, Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp only [mem_filter, Nat.coprime_comm]
    rw [he, le_div_iff₀ (lt_of_lt_of_le zero_lt_one hl)]
    exact (hu d hd hdQ i hi).2

private theorem liftPoolPair {X d : ℕ} (hX : Prepared X) (hd : 0 < d)
    (hdQ : d ≤ (limitQ X)^2) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    (∑ a ∈ pool X, ∑ b ∈ pool X, f (a % d) (b % d)) ≤
      (8*(Y X:ℝ) / log X) * ((8*(Y X:ℝ) / log X) *
        (𝔼 a ∈ reduced d, 𝔼 b ∈ reduced d, f a b)) := by
  have hl : 0 < log X := lt_of_lt_of_le zero_lt_one hX.1
  refine (liftPool hX hd hdQ (fun a => ∑ b ∈ pool X, f a (b % d))
    (fun a => sum_nonneg (fun _ _ => hf a _))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_expect]
  exact expect_le_expect fun a _ => liftPool hX hd hdQ (f a) (hf a)

theorem gram_lift : GramBound := by
  intro X hX q r hq hq' hr hr'
  let d := Nat.lcm q r
  have hd : 0 < d := Nat.lcm_pos hq hr
  have hdQ : d ≤ (limitQ X)^2 := by
    rw [sq]
    exact (Nat.le_of_dvd (Nat.mul_pos hq hr) (Nat.lcm_dvd_mul q r)).trans
      (Nat.mul_le_mul hq' hr')
  have hdX : d ≤ X := hdQ.trans hX.2.2.2.1
  let K := 8*(Y X:ℝ) / log X
  have hm : 0 ≤ mass q r := by
    unfold mass
    exact expect_nonneg fun _ _ => expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => abs_nonneg _
  calc
    _ = ∑ n ∈ E X, ∑ a ∈ pool X, ∑ b ∈ pool X, |gram q r (n % d) (a % d) (b % d)| := by
      refine sum_congr rfl fun n _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      exact congrArg abs (gram_mod_lift (d := d) rfl n a b)
    _ ≤ (3*X:ℝ) * (𝔼 i ∈ range d, ∑ a ∈ pool X, ∑ b ∈ pool X, |gram q r i (a % d) (b % d)|) :=
      liftRange hd hdX (fun i => ∑ a ∈ pool X, ∑ b ∈ pool X, |gram q r i (a % d) (b % d)|)
        (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ (3*X:ℝ) * (K * (K * mass q r)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [mass]
      rw [mul_expect, mul_expect]
      exact expect_le_expect fun i _ => liftPoolPair hX hd hdQ
        (fun a b => |gram q r i a b|) (fun _ _ => abs_nonneg _)
    _ = 192 * X * ((Y X:ℝ) / log X)^2 * mass q r := by unfold K; ring
    _ ≤ _ := by gcongr; norm_num

end Rect
end
