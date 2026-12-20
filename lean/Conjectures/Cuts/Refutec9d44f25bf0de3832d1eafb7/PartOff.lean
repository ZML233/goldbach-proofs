import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxCorr
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private def multipleAtom (d m a : ℕ) : ℝ :=
  if m ∣ a then atom d a else 0

private lemma divError (n d : ℕ) (hd : 0 < d) :
    |((n / d : ℕ) : ℝ) - (n : ℝ) * (1 / d)| ≤ 1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have lower : ((n / d : ℕ) : ℝ) * d ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n d
  have upper : (n : ℝ) < d * (((n / d : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ n hd
  rw [← mul_div_assoc, mul_one, abs_sub_le_iff]
  have hlo := (le_div_iff₀ hd').mpr lower
  have hhi := (div_lt_iff₀ hd').mpr (by rwa [mul_comm] at upper :
    (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * d)
  constructor <;> linarith

private lemma prefixBound (N d m : ℕ) (hd : 0 < d) (hc : d.Coprime m) :
    |∑ a ∈ Ioc 0 N, multipleAtom d m a| ≤ 1 := by
  have both : ((Ioc 0 N).filter (fun a => m ∣ a)).filter (fun a => d ∣ a) =
      (Ioc 0 N).filter (fun a => m * d ∣ a) := by
    ext a
    simp only [mem_filter, and_assoc]
    exact and_congr_right fun _ => ⟨fun h => hc.symm.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨dvd_trans (dvd_mul_right m d) h, dvd_trans (dvd_mul_left d m) h⟩⟩
  unfold multipleAtom
  rw [← sum_filter]
  unfold atom
  rw [sum_sub_distrib, sum_boole, both, sum_const, nsmul_eq_mul,
    Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div,
    ← Nat.div_div_eq_div_mul]
  exact divError (N / m) d hd

private lemma intervalBound (L R d m : ℕ) (hd : 0 < d) (hc : d.Coprime m) :
    |∑ a ∈ Ioc L R, multipleAtom d m a| ≤ 2 := by
  by_cases h : L ≤ R
  · have sub : Ioc 0 L ⊆ Ioc 0 R := by
      intro a ha
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1, (mem_Ioc.mp ha).2.trans h⟩
    have diff : Ioc L R = Ioc 0 R \ Ioc 0 L := by
      ext a
      rw [Finset.mem_sdiff, mem_Ioc, mem_Ioc, mem_Ioc]
      omega
    rw [diff, sum_sdiff_eq_sub sub]
    exact (abs_sub _ _).trans ((add_le_add (prefixBound R d m hd hc)
      (prefixBound L d m hd hc)).trans (by norm_num))
  · rw [Ioc_eq_empty_of_le (le_of_not_ge h), sum_empty, abs_zero]
    norm_num

private lemma oddBound (L R d k : ℕ) (hd : 0 < d) (hdo : Odd d)
    (hko : Odd k) (hc : d.Coprime k) :
    |∑ a ∈ (Ioc L R).filter Odd, multipleAtom d k a| ≤ 4 := by
  have diff : (∑ a ∈ (Ioc L R).filter Odd, multipleAtom d k a) =
      (∑ a ∈ Ioc L R, multipleAtom d k a) -
        ∑ a ∈ Ioc L R, multipleAtom d (2 * k) a := by
    rw [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : Odd a
    · have h : ¬2 * k ∣ a := fun h =>
        Nat.not_even_iff_odd.mpr ha (even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right 2 k) h))
      simp [multipleAtom, ha, h]
    · have h2 : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ha)
      have h : 2 * k ∣ a ↔ k ∣ a :=
        ⟨fun h => dvd_trans (dvd_mul_left k 2) h,
          (Nat.coprime_two_left.mpr hko).mul_dvd_of_dvd_of_dvd h2⟩
      simp [multipleAtom, ha, h]
  rw [diff]
  have hc' := (Nat.coprime_two_right.mpr hdo).mul_right hc
  exact (abs_sub _ _).trans ((add_le_add (intervalBound L R d k hd hc)
    (intervalBound L R d (2*k) hd hc')).trans (by norm_num))

private lemma trCoprime (A b p q d k : ℕ) (hp : 0 < p) (hd : 0 < d)
    (hdo : Odd d) (hko : Odd k) (hc : d.Coprime k) :
    tr A b p q d k ≤ 10 := by
  let L := max A ((k^16 - b*q - 1) / p)
  have interval : (aa A).filter (fun a => k^16 ≤ a*p + b*q) =
      (Ioc L (4*A)).filter Odd := by
    ext a
    simp only [aa, mem_filter, mem_Ioc, L, max_lt_iff, Nat.div_lt_iff_lt_mul hp]
    by_cases ha : A < a
    · have hap : 0 < a * p := Nat.mul_pos (by omega) hp
      have ht : k^16 ≤ a*p + b*q ↔ k^16 - b*q - 1 < a*p := by omega
      rw [ht]
      tauto
    · simp [ha]
  have eq : tr A b p q d k =
      (∑ a ∈ (Ioc L (4*A)).filter Odd, multipleAtom d k a) * mob k := by
    rw [← interval, sum_mul, sum_filter]
    unfold tr
    refine sum_congr rfl fun a _ => ?_
    by_cases ht : k^16 ≤ a*p + b*q <;> by_cases ha : k ∣ a <;>
      simp [term, multipleAtom, ht, ha]
  have hm : |mob k| ≤ 1 := by
    unfold mob
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
  rw [eq]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul (oddBound L (4*A) d k hd hdo hko hc) hm
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

private lemma cutoff {Y d k : ℕ} (hy : 0 < Y)
    (hd : 9*Y^300/20 < d) (hk : 3*d ≤ k) :
    32 * Y^4800 < k^16 := by
  have h : 27 * Y^300 ≤ 20 * k := by omega
  apply (Nat.mul_lt_mul_left (show 0 < 20^16 by decide)).mp
  calc
    20^16 * (32 * Y^4800) = (20^16 * 32) * (Y^300)^16 := by
      rw [← mul_assoc, ← pow_mul]
    _ < 27^16 * (Y^300)^16 :=
      Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = (27 * Y^300)^16 := (mul_pow _ _ _).symm
    _ ≤ (20 * k)^16 := Nat.pow_le_pow_left h _
    _ = 20^16 * k^16 := mul_pow _ _ _

private lemma largeMultiple {d k : ℕ} (hk : 0 < k) (hko : Odd k)
    (hdvd : d ∣ k) (hne : k ≠ d) : 3*d ≤ k := by
  obtain ⟨t, rfl⟩ := hdvd
  have ht : 3 ≤ t := by
    by_contra! h
    interval_cases t
    · simp at hk
    · simp at hne
    · exact Nat.not_even_iff_odd.mpr hko ⟨d, mul_two d⟩
  rw [mul_comm 3 d]
  exact Nat.mul_le_mul_left d ht

private lemma productUpper {X Z a p : ℕ} (ha : a ≤ 4*X) (hp : p ≤ 4*Z) :
    a*p ≤ 16*(X*Z) := by
  calc
    a*p ≤ 4*X*(4*Z) := Nat.mul_le_mul ha hp
    _ = 16*(X*Z) := by ring

private lemma oddPrimeInRange {Y n d : ℕ} (hbig : 10^10 ≤ Y) (hn : n ≠ 0)
    (hd : d ∈ (Ioc (9*Y^n/20) (Y^n)).filter Nat.Prime) : Odd d := by
  apply (mem_filter.mp hd).2.odd_of_ne_two
  have hdLower := (mem_Ioc.mp (mem_filter.mp hd).1).1
  have hY := Nat.le_self_pow hn Y
  omega

theorem offDiag {Y A B P Q : ℕ} (s : Scale Y A B P Q) {b p q : ℕ} (hb : b ∈ pr B) (hp : p ∈ pr P) (hq : q ∈ pr Q) {d : ℕ} (hd : d ∈ primesD Y) {k : ℕ} (hk : k ∈ kg Y) (hne : k ≠ d)  : tr A b p q d k ≤ 10 := by
  obtain ⟨hdInt, hdPrime⟩ := mem_filter.mp hd
  have hdLower := (mem_Ioc.mp hdInt).1
  by_cases hko : Odd k
  · by_cases hdiv : d ∣ k
    · have hk3 := largeMultiple (mem_Icc.mp hk).1 hko hdiv hne
      have hy : 0 < Y := lt_of_lt_of_le (by decide) s.big
      have hcut := cutoff hy hdLower hk3
      have hbq := productUpper (mem_Ioc.mp (mem_filter.mp hb).1).2
        (mem_Ioc.mp (mem_filter.mp hq).1).2
      rw [s.bq] at hbq
      unfold tr
      apply le_trans (b := (0 : ℝ)) _ (by norm_num)
      apply le_of_eq
      refine sum_eq_zero fun a ha => ?_
      have hap := productUpper (mem_Ioc.mp (mem_filter.mp ha).1).2
        (mem_Ioc.mp (mem_filter.mp hp).1).2
      rw [s.ap] at hap
      have h : ¬ k^16 ≤ a*p + b*q := by omega
      simp [term, h]
    · have hdo := oddPrimeInRange (n := 300) s.big (by decide) hd
      exact trCoprime A b p q d k (mem_filter.mp hp).2.pos hdPrime.pos
        hdo hko (hdPrime.coprime_iff_not_dvd.mpr hdiv)
  · unfold tr
    apply le_trans (b := (0 : ℝ)) _ (by norm_num)
    apply le_of_eq
    refine sum_eq_zero fun a ha => ?_
    have h2 : 2 ∣ k := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hko)
    have h : ¬ k ∣ a := fun h =>
      Nat.not_even_iff_odd.mpr (mem_filter.mp ha).2 (even_iff_two_dvd.mpr (dvd_trans h2 h))
    simp [term, h]

end Mx
