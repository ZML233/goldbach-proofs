import Conjectures.TriangleLogSaving.Fb05.Terminal

noncomputable section
namespace Band
open Finset Filter
open scoped Classical

private def fnQ (n : ℕ) (s : Finset ℕ) := s.image (fun x => n-x)
private def fnWin (n : ℕ) := (range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
private abbrev fnRough (n x : ℕ) :=
  ∀ p ∈ Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
private abbrev fnHit (n x : ℕ) :=
  ∃ p ∈ Icc 2 n, Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ x

private theorem fn_bounds {n x : ℕ} (hx : x ∈ pool n) :
    0 < x ∧ x ≤ n ∧ n < 2*(n-x) ∧ 4*(n-x) ≤ 3*n := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  omega

private theorem fn_inj {n : ℕ} {s : Finset ℕ} (hs : s ⊆ pool n) :
    Set.InjOn (fun x => n-x) (s:Set ℕ) := by
  intro x hx y hy he
  have h₁ := (fn_bounds (hs hx)).2.1
  have h₂ := (fn_bounds (hs hy)).2.1
  dsimp only at he
  omega

private theorem fn_win {n : ℕ} {s : Finset ℕ} (hn : Even n) (hs : s ⊆ pool n) :
    ∀ q ∈ fnQ n s, q ∈ fnWin n ∧ Odd q := by
  intro q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  obtain ⟨hpos,hxn,h₁,h₂⟩ := fn_bounds (hs hx)
  refine ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),h₁,h₂⟩, Nat.odd_iff.mpr ?_⟩
  have hodd := Nat.odd_iff.mp (mem_filter.mp (hs hx)).2
  have heven := Nat.even_iff.mp hn
  omega

private theorem fn_rough {n x : ℕ} (hn : 8 ≤ n) (hx : x ∈ pool n) :
    fnRough n x ↔ rough n x := by
  have hxx := fn_bounds hx
  have hne : x ≠ 1 := by omega
  have hp := Nat.minFac_prime hne
  have hle := (Nat.minFac_le hxx.1).trans hxx.2.1
  unfold rough A
  rw [Nat.succ_le_iff, Nat.nthRoot_lt_iff (by decide)]
  constructor
  · intro h
    exact lt_of_not_ge fun hpow =>
      h _ (mem_Icc.mpr ⟨hp.two_le,hle⟩) hp hpow (Nat.minFac_dvd x)
  · intro h p _ hprime hpow hd
    exact h.not_ge ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hprime.two_le hd) 3).trans hpow)

private theorem fn_hit {n x : ℕ} (hn : 8 ≤ n) (hx : x ∈ pool n) (hr : rough n x) :
    fnHit n x ↔ hit n x := by
  have hxx := fn_bounds hx
  have hne : x ≠ 1 := by omega
  have hp := Nat.minFac_prime hne
  have hle := (Nat.minFac_le hxx.1).trans hxx.2.1
  unfold hit B
  rw [Nat.lt_succ_iff, Nat.le_nthRoot_iff (by decide)]
  constructor
  · rintro ⟨p,_,hprime,_,hpow,hd⟩
    exact (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hprime.two_le hd) 5).trans hpow
  · intro hpow
    have hr' : n < x.minFac^3 := (Nat.nthRoot_lt_iff (by decide)).mp hr
    exact ⟨x.minFac,mem_Icc.mpr ⟨hp.two_le,hle⟩,hp,hr',hpow,Nat.minFac_dvd x⟩

private theorem fn_count {n : ℕ} {s : Finset ℕ} (hs : s ⊆ pool n)
    (u : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (he : ∀ x ∈ s, P (n-x) ↔ x ∈ u) :
    (((fnQ n s).filter P).card:ℝ) = amount s u := by
  have he' : s.filter (fun x => P (n-x)) = s ∩ u :=
    (filter_congr he).trans filter_mem_eq_inter
  unfold fnQ amount
  rw [filter_image, he', card_image_of_injOn (fn_inj (inter_subset_left.trans hs))]

private def fnKeep (n : ℕ) (s : Finset ℕ) := s.filter fun q => fnRough n (n-q)
private def fnHits (n : ℕ) (s : Finset ℕ) := (fnKeep n s).filter fun q => fnHit n (n-q)

private theorem fn_keep {n : ℕ} {s : Finset ℕ} (hn : 8 ≤ n) (hs : s ⊆ pool n) :
    ((fnKeep n (fnQ n s)).card:ℝ) = amount s (R n) := by
  unfold fnKeep
  apply fn_count hs
  intro x hx
  have hp := hs hx
  rw [Nat.sub_sub_self (fn_bounds hp).2.1, fn_rough hn hp, R, mem_filter, and_iff_right hp]

private theorem fn_hits {n : ℕ} {s : Finset ℕ} (hn : 8 ≤ n) (hs : s ⊆ pool n) :
    ((fnHits n (fnQ n s)).card:ℝ) = amount s (H n) := by
  unfold fnHits fnKeep
  rw [filter_filter]
  apply fn_count hs
  intro x hx
  have hp := hs hx
  rw [Nat.sub_sub_self (fn_bounds hp).2.1, fn_rough hn hp, H, R, mem_filter,
    mem_filter, and_iff_right hp]
  exact and_congr_right fun hr => fn_hit hn hp hr

private theorem fn_sample {n : ℕ} {s : Finset ℕ} (hs : s ⊆ pool n) (d : ℕ) :
    (fnQ n s).filter (fun q => d ∣ n-q) = fnQ n (sample s d) := by
  unfold fnQ sample
  rw [filter_image]
  apply congrArg (image _)
  exact filter_congr fun x hx => by rw [Nat.sub_sub_self (fn_bounds (hs hx)).2.1]

private theorem fn_sample_card {n : ℕ} {s : Finset ℕ} (hs : s ⊆ pool n) (d : ℕ) :
    ((fnQ n s).filter (fun q => d ∣ n-q)).card = (sample s d).card := by
  have hi : sample s d ⊆ pool n := (filter_subset _ _).trans hs
  rw [fn_sample hs, fnQ, card_image_of_injOn (fn_inj hi)]

private theorem fn_signed {n d : ℕ} {s : Finset ℕ} (hs : s ⊆ pool n) (hd : 1 ≤ d) :
    |∑ q ∈ (fnQ n s).filter (fun q => d ∣ n-q), lam ((n-q)/d)| =
      |∑ x ∈ sample s d, lam x| := by
  have hi : sample s d ⊆ pool n := (filter_subset _ _).trans hs
  rw [fn_sample hs, fnQ, sum_image (fn_inj hi)]
  have he : lam d * (∑ x ∈ sample s d, lam ((n-(n-x))/d)) =
      ∑ x ∈ sample s d, lam x := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hxx := fn_bounds (hi hx)
    have hm : d ∣ x := (mem_filter.mp hx).2
    have hq := Nat.div_pos (Nat.le_of_dvd hxx.1 hm) hd
    rw [Nat.sub_sub_self hxx.2.1, ← lam_mul hd hq, Nat.mul_div_cancel' hm]
  rw [← he, abs_mul, lam_abs, one_mul]

theorem fb05_of_ready (h : Ready) :
open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let hit := fun n q : ℕ => ∃ p ∈ Finset.Icc 2 n,
 Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q
let scale := fun n : ℕ => (n:ℝ)/(Real.log n)^2
let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n-q)
let r := fun n S => ((keep n S).card:ℝ)
let hits := fun n S => (keep n S).filter (hit n)
let margin := fun n S => r n S - 4*((hits n S).card:ℝ)
let liou := fun t : ℕ => (-1:ℝ)^t.primeFactorsList.length
let signed := fun (n d : ℕ) (S : Finset ℕ) =>
 ∑ q ∈ S.filter (fun q => d ∣ n-q), liou ((n-q)/d)
let main := fun n : ℕ => ∫ t in ((n:ℝ)/2)..(3*(n:ℝ)/4), 1/Real.log t
let err := fun (n d : ℕ) (S : Finset ℕ) =>
 |((S.filter fun q => d ∣ n-q).card:ℝ) - main n / (Nat.totient d:ℝ)|
∃ c : ℝ, 0 < c ∧ ∃ Q : ℕ → Finset ℕ,
 ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 11 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
 let n : ℕ := 2^k
 let S := Q k
 (∀ q ∈ S, q ∈ win n ∧ Odd q) ∧ c*scale n ≤ r n S ∧ margin n S ≤ -(c*r n S) ∧
 (∀ d ∈ Finset.Icc 1 n, Odd d → d^2 ≤ n →
    err n d S ≤ C*n/((d:ℝ)*(Real.log n)^K)) ∧
 (∀ d ∈ Finset.Icc 1 n, Odd d → d^3 ≤ n →
    |signed n d S| ≤ C*n/((d:ℝ)*(Real.log n)^K)) := by
  obtain ⟨U,hU⟩ := h
  refine ⟨1/10000, by norm_num, fun k => fnQ (2^k) (U (2^k)), ?_⟩
  intro K
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hU K)
  refine ⟨1, one_pos, max 11 N, le_max_left _ _, ?_⟩
  intro k hk
  let n : ℕ := 2^k
  have hn : k < n := Nat.lt_two_pow_self
  have h₁ := (le_max_left 11 N).trans hk
  have h₂ := (le_max_right 11 N).trans hk
  have hn' : 8 ≤ n := by omega
  have he : Even n := Nat.even_pow.mpr ⟨by decide, by omega⟩
  obtain ⟨hs,hr,hm,ha,hb⟩ := hN n (h₂.trans hn.le)
  refine ⟨fn_win he hs, ?_, ?_, ?_, ?_⟩
  · change 1/10000 * scale n ≤ ((fnKeep n (fnQ n (U n))).card:ℝ)
    rw [fn_keep hn' hs]
    linarith only [hr]
  · change ((fnKeep n (fnQ n (U n))).card:ℝ) -
        4 * ((fnHits n (fnQ n (U n))).card:ℝ) ≤
        -(1/10000 * ((fnKeep n (fnQ n (U n))).card:ℝ))
    rw [fn_keep hn' hs, fn_hits hn' hs]
    linarith only [hm]
  · intro d _ hd hd'
    change |(((fnQ n (U n)).filter (fun q => d ∣ n-q)).card:ℝ) - li n / d.totient| ≤
      1 * (n:ℝ) / ((d:ℝ)*(Real.log n)^K)
    rw [fn_sample_card hs, one_mul]
    exact ha d hd hd'
  · intro d hd hd' hd''
    change |∑ q ∈ (fnQ n (U n)).filter (fun q => d ∣ n-q), lam ((n-q)/d)| ≤
      1 * (n:ℝ) / ((d:ℝ)*(Real.log n)^K)
    rw [fn_signed hs (mem_Icc.mp hd).1, one_mul]
    exact hb d hd' hd''

end Band
end
