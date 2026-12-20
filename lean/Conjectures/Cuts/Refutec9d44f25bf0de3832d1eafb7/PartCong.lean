import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxWalk
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx

private theorem reduceProduct {r m n : ℕ} (h : r ∣ m * n) :
    r ∣ m.gcd r * n := by
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd h (Nat.dvd_mul_right r n)

private theorem gcdProduct {r m n : ℕ} (h : r ∣ m * n) :
    r ∣ m.gcd r * n.gcd r := by
  have h' := reduceProduct h
  rw [mul_comm] at h'
  rw [mul_comm]
  exact reduceProduct h'

private theorem absDiff (h f : ℕ) : ((h : ℤ) - f).natAbs = h.dist f := by
  rcases le_total h f with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle, ← Int.natAbs_neg, neg_sub,
      ← Nat.cast_sub hle, Int.natAbs_natCast]
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle, ← Nat.cast_sub hle,
      Int.natAbs_natCast]

private theorem dividesDiff {b c e f h d k : ℕ} (hk : k ∣ e * h)
    (hr : k ∣ (rr b c e f h d).natAbs) :
    (k : ℤ) ∣ (c : ℤ) * b * (h - (f : ℤ)) := by
  have hk' : (k : ℤ) ∣ (e : ℤ) * h := by exact_mod_cast hk
  have ht := dvd_sub (dvd_mul_of_dvd_left hk' ((b : ℤ) - d)) (Int.natCast_dvd.mpr hr)
  unfold rr at ht
  rwa [sub_sub_cancel] at ht

private theorem hCoprime {b c e f h d : ℕ}
    (hb : b.Prime) (hf : f.Prime) (hh : h.Prime) (hc : 0 < c) (hch : c < h)
    (hbh : b ≠ h) (hhf : h ≠ f) :
    h.Coprime (rr b c e f h d).natAbs := by
  apply hh.coprime_iff_not_dvd.mpr
  intro hr
  have ht := dividesDiff (Nat.dvd_mul_left h e) hr
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
    Int.natAbs_natCast] at ht
  have hcb := (hh.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc hch)).mul_right
    ((Nat.coprime_primes hh hb).mpr hbh.symm)
  have hdif := Int.natCast_dvd.mpr (hcb.dvd_of_dvd_mul_left ht)
  have hdv := dvd_sub (dvd_refl (h : ℤ)) hdif
  rw [sub_sub_cancel, Int.natCast_dvd_natCast] at hdv
  exact (hh.coprime_iff_not_dvd.mp ((Nat.coprime_primes hh hf).mpr hhf)) hdv

private theorem gcdFactor {b c e f h d : ℕ}
    (hb : b.Prime) (he : 0 < e) (heb : e < b) :
    e.gcd (rr b c e f h d).natAbs ∣ factor c e f h := by
  let k := e.gcd (rr b c e f h d).natAbs
  have hke : k ∣ e := Nat.gcd_dvd_left _ _
  have hkr : k ∣ (rr b c e f h d).natAbs := Nat.gcd_dvd_right _ _
  have ht := dividesDiff (dvd_mul_of_dvd_left hke h) hkr
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
    Int.natAbs_natCast, absDiff, mul_right_comm] at ht
  have hkb : k.Coprime b := by
    apply Nat.Coprime.symm
    apply hb.coprime_iff_not_dvd.mpr
    exact fun hbk => Nat.not_dvd_of_pos_of_lt he heb (dvd_trans hbk hke)
  apply dvd_trans (gcdProduct (hkb.dvd_of_dvd_mul_right ht))
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_gcd_of_dvd_right c hke)
    (Nat.gcd_dvd_gcd_of_dvd_right _ hke)

private theorem detDiff {b c e f h d g a a' m : ℕ} (hle : a ≤ a')
    (ha : m ∣ (det4 b c e f h d g a).natAbs)
    (ha' : m ∣ (det4 b c e f h d g a').natAbs) :
    m ∣ (a' - a) * d * e * h := by
  have ht := dvd_sub (Int.natCast_dvd.mpr ha') (Int.natCast_dvd.mpr ha)
  unfold det4 at ht
  rw [sub_sub_sub_cancel_right, ← sub_mul, ← sub_mul, ← sub_mul,
    ← Nat.cast_sub hle] at ht
  exact_mod_cast ht

private theorem gapDvd {r d e h p u v : ℕ}
    (hp : p ∣ r) (hd : d.Coprime r) (hh : h.Coprime r)
    (hg : e.gcd r ∣ v) (hu : r / p ∣ u * d * e * h) :
    r ∣ u * (p * v) := by
  have hu' := Nat.mul_dvd_mul hu (dvd_refl p)
  rw [Nat.div_mul_cancel hp, show u * d * e * h * p = e * (u * p) * (d * h) by ring] at hu'
  have hk := (hd.symm.mul_right hh.symm).dvd_of_dvd_mul_right hu'
  rw [← mul_assoc, mul_comm (u * p)]
  exact dvd_trans (reduceProduct hk) (Nat.mul_dvd_mul hg (dvd_refl _))

private theorem gapCount (S : Finset ℕ) {r m L : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hL : ∀ a ∈ S, a ≤ L)
    (hgap : ∀ a ∈ S, ∀ a' ∈ S, a < a' → r ∣ (a' - a) * m) :
    (S.card : ℝ) ≤ 1 + (L : ℝ) * m / r := by
  let j (a : ℕ) := a * m / r
  have hmono : StrictMonoOn j (S : Set ℕ) := by
    intro a ha a' ha' hlt
    have hstep := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt hlt) hm) (hgap a ha a' ha' hlt)
    have hadd : a * m + r ≤ a' * m := by
      calc
        _ ≤ a * m + (a' - a) * m := Nat.add_le_add_left hstep _
        _ = a' * m := by rw [← add_mul, Nat.add_sub_of_le hlt.le]
    apply Nat.succ_le_iff.mp
    change a * m / r + 1 ≤ a' * m / r
    rw [← Nat.add_div_right _ hr]
    exact Nat.div_le_div_right hadd
  have hmaps : Set.MapsTo j (S : Set ℕ) (Iic (L * m / r) : Finset ℕ) := by
    intro a ha
    exact mem_Iic.mpr (Nat.div_le_div_right (Nat.mul_le_mul_right m (hL a ha)))
  have hnum := card_le_card_of_injOn j hmaps hmono.injOn
  rw [Nat.card_Iic, add_comm] at hnum
  calc
    _ ≤ ((1 + L * m / r : ℕ) : ℝ) := Nat.cast_le.mpr hnum
    _ ≤ _ := by
      rw [Nat.cast_add, Nat.cast_one, ← Nat.cast_mul]
      exact add_le_add_right Nat.cast_div_le _

private theorem smallLtPr {Y A B P Q t v : ℕ} (s : Scale Y A B P Q)
    (ht : t ∈ smallA A) (hv : v ∈ pr B) : t < v := by
  have hy : 4 ≤ Y := le_trans (by decide : 4 ≤ (10 : ℕ)^10) s.big
  calc
    t ≤ 4 * A := (mem_Ioc.mp ht).2
    _ ≤ Y * Y^1597 := Nat.mul_le_mul hy s.ah
    _ = Y^1598 := by rw [mul_comm, ← pow_succ]
    _ ≤ B := s.bl
    _ < v := (mem_Ioc.mp (mem_filter.mp hv).1).1

private theorem possibleCount {Y A B P Q : ℕ} (s : Scale Y A B P Q)
    {b c e f h : ℕ} (hb : b ∈ pr B) (hc : c ∈ smallA A) (he : e ∈ smallA A)
    (hf : f ∈ pr B) (hh : h ∈ pr B) {d g p : ℕ} (hd : d ∈ validD B b c e f h)
    (hp : p ∈ subD Y b c e f h d) (hbh : b ≠ h) (hhf : h ≠ f)
    (hnd : ¬ d ∣ (rr b c e f h d).natAbs) :
    ((possibilities Y A b c e f h d g p).card : ℝ) ≤
      1 + ((4 * A : ℕ) : ℝ) * (p * factor c e f h : ℕ) / (rr b c e f h d).natAbs := by
  obtain ⟨hdB, _, hr⟩ := mem_filter.mp hd
  obtain ⟨_, hprime, _, hpr⟩ := mem_filter.mp hp
  have hepos := Nat.zero_lt_of_lt (mem_Ioc.mp he).1
  have hcpos := Nat.zero_lt_of_lt (mem_Ioc.mp hc).1
  have hfac : 0 < factor c e f h := Nat.mul_pos (Nat.gcd_pos_of_pos_right c hepos)
    (Nat.gcd_pos_of_pos_right _ hepos)
  have hcop := hCoprime (e := e) (d := d) (mem_filter.mp hb).2 (mem_filter.mp hf).2
    (mem_filter.mp hh).2 hcpos (smallLtPr s hc hh) hbh hhf
  have dcop := (mem_filter.mp hdB).2.coprime_iff_not_dvd.mpr hnd
  have hg := gcdFactor (d := d) (f := f) (h := h) (c := c) (mem_filter.mp hb).2
    hepos (smallLtPr s he hb)
  apply gapCount _ (Int.natAbs_pos.mpr hr) (Nat.mul_pos hprime.pos hfac)
  · intro a ha
    exact (mem_Ioc.mp (mem_filter.mp ha).1).2
  · intro a ha a' ha' hlt
    exact gapDvd hpr dcop hcop hg (detDiff hlt.le (mem_filter.mp ha).2 (mem_filter.mp ha').2)

private theorem scaledCount {Y A B P Q : ℕ} (s : Scale Y A B P Q)
    {b c e f h : ℕ} (hb : b ∈ pr B) (hc : c ∈ smallA A) (he : e ∈ smallA A)
    (hf : f ∈ pr B) (hh : h ∈ pr B) {d g p : ℕ} (hd : d ∈ validD B b c e f h)
    (hp : p ∈ subD Y b c e f h d) (hbh : b ≠ h) (hhf : h ≠ f)
    (hnd : ¬ d ∣ (rr b c e f h d).natAbs) {n : ℕ} (hap : A * p ≤ 4 * Y^n) :
    ((possibilities Y A b c e f h d g p).card : ℝ) ≤
      1 + 16 * (Y : ℝ)^n * factor c e f h / (rr b c e f h d).natAbs := by
  refine (possibleCount s hb hc he hf hh hd hp hbh hhf hnd).trans ?_
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hu : 4 * A * (p * factor c e f h) ≤ 16 * Y^n * factor c e f h := by
    calc
      _ = 4 * (A * p) * factor c e f h := by ring
      _ ≤ 4 * (4 * Y^n) * factor c e f h :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hap)
      _ = _ := by ring
  exact_mod_cast hu

theorem possibleBound {Y A B P Q : ℕ} (s : Scale Y A B P Q)
    {b c e f h : ℕ} (hb : b ∈ pr B) (hc : c ∈ smallA A) (he : e ∈ smallA A)
    (hf : f ∈ pr B) (hh : h ∈ pr B) {d g p : ℕ} (hd : d ∈ validD B b c e f h)
    (hp : p ∈ subD Y b c e f h d) (hbh : b ≠ h) (hhf : h ≠ f)
    (hnd : ¬ d ∣ (rr b c e f h d).natAbs) :
    ((possibilities Y A b c e f h d g p).card : ℝ) ≤
      1 + 16 * (Y : ℝ)^4801 * factor c e f h / (rr b c e f h d).natAbs := by
  apply scaledCount s hb hc he hf hh hd hp hbh hhf hnd
  have hpmax := (mem_Icc.mp (mem_filter.mp hp).1).2
  calc
    A * p ≤ Y^1597 * (4 * Y^3204) := Nat.mul_le_mul s.ah hpmax
    _ = 4 * Y^4801 := by rw [mul_left_comm, ← pow_add]

theorem Cong.possibleBoundOfLe {Y A B P Q : ℕ} (s : Scale Y A B P Q)
    {b c e f h : ℕ} (hb : b ∈ pr B) (hc : c ∈ smallA A) (he : e ∈ smallA A)
    (hf : f ∈ pr B) (hh : h ∈ pr B) {d g p : ℕ} (hd : d ∈ validD B b c e f h)
    (hp : p ∈ subD Y b c e f h d) (hbh : b ≠ h) (hhf : h ≠ f)
    (hnd : ¬ d ∣ (rr b c e f h d).natAbs) (hpP : p ≤ 4 * P) :
    ((possibilities Y A b c e f h d g p).card : ℝ) ≤
      1 + 16 * (Y : ℝ)^4800 * factor c e f h / (rr b c e f h d).natAbs := by
  apply scaledCount s hb hc he hf hh hd hp hbh hhf hnd
  calc
    A * p ≤ A * (4 * P) := Nat.mul_le_mul_left _ hpP
    _ = 4 * Y^4800 := by rw [mul_left_comm, s.ap]

end Mx
