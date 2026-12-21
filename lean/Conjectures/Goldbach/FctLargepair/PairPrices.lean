import Mathlib
import Conjectures.Goldbach.FctLargepair.Foundation

/-
SPDX-License-Identifier: Apache-2.0
Bounds and finite certificates for the primitive equation with powers 2,j,k.
The comparison and mask arguments adapt the registered FctQuartic and
OpenAI NumberTheory Beal and OrderTriple constructions to these signatures.
All arithmetic checks use closed natural number expressions.
-/

-- OrderJoin
noncomputable section
namespace Quartic.OrderFive
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OrderTriple Shape DegreeSix

variable {A J C : ℕ} {X Y : ℤ} {s : Bool}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma assemble {G : Nat.Primes → ℝ} (h : PrimitiveSum A J C)
    (hf : Full (Active.order s) A)
    (hon : ∀ p : Nat.Primes, p.val ∣ A →
      G p ≤ Active.target s p (A.factorization p.val))
    (hoff : ∀ {X Y : ℤ}, X.natAbs=A → Y.natAbs=J → Y-X=C →
      ∀ (p : Nat.Primes), ¬p.val ∣ A → ∀ {ω x y a b : PadicAlgCl p.val}, hex.Root ω →
        x^2=X → y^2=Y → a^2=y+x → b^2=y-x → OrderTriple.Local .X ω a b (G p)) :
    LocalPairWith A J C G := by
  intro X Y hX hY hd p ω x y a b hw hx hy ha hb
  by_cases hA : p.val ∣ A
  · obtain ⟨f,g,hf',hg',ht⟩ := Active.measured p h hf hA hX hY hd hw hx hy ha hb
    exact ⟨f,g,hf',hg',by linarith only [ht,hon p hA]⟩
  · exact ⟨G p,G p,hoff hX hY hd p hA hw hx hy ha hb,
      hoff hX hY hd p hA hw hx hy (by rw [neg_sq,ha] : (-a)^2=y+x) hb,
      by linarith⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma active_cost (p : Nat.Primes) {β : ℝ} (hA : p.val ∣ A)
    (hc : 2 ∣ A → Active.cost2 s ≤ β) :
    Active.cost2 s*w p + Active.cost3 s*Hex.w3 p ≤ β*w p + 5/36*Hex.w3 p := by
  apply add_le_add
  · by_cases hp : p.val=2
    · have h2 := hc (by rwa [hp] at hA)
      simpa [w,hp] using h2
    · simp [w,hp]
  · apply mul_le_mul_of_nonneg_right _ (Hex.bounds3 p).1
    cases s <;> norm_num [Active.cost3]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma inactive_odd (p : Nat.Primes) (hp : p.val ≠ 2) (β : ℝ) :
    0-β*w p-5/36*Hex.w3 p ≤ Off.base p.val := by
  by_cases h3 : p.val=3 <;> norm_num [w,Hex.w3,Off.base,hp,h3]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def OffTwo (C : ℕ) (β : ℝ) : Prop :=
  1/6 ≤ β ∨ (2 ∣ C ∧ -β ≤ min (1/6) (((C.factorization 2:ℝ)-8)/12))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma off_seven (hc : Full 7 C) (he : 2 ∣ C) : OffTwo C (1/12) := by
  have hn : (7:ℝ) ≤ C.factorization 2 := by exact_mod_cast hc _ Nat.prime_two he
  exact .inr ⟨he,le_min (by norm_num) (by linarith)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma five_pair {β : ℝ} (h : PrimitiveSum A J C) (ha : Full 5 A)
    (hj : Full 2 J) (hc : Full 6 C)
    (hon : 2 ∣ A → 0.3025 ≤ β) (hoff : ¬ 2 ∣ A → OffTwo C β) :
    LocalPairWith A J C ((fivePrice β).gain A C) := by
  refine assemble (s:=false) h ha ?_ ?_
  · intro p hA
    have hl := active_cost (s:=false) p hA (β:=β) hon
    simp only [fivePrice,Pricing.gain,Active.target,Active.rate,Bool.false_eq_true,
      ite_false,zero_mul,sub_zero]
    linarith only [hl]
  · intro X Y hX hY hd p hA ω x y a b hw hx hy ha' hb
    have hzero := Nat.factorization_eq_zero_of_not_dvd hA
    have hbase := Off.unmeasured_six p h hj hc hA hX hY hd hw hx hy ha' hb
    by_cases hp : p.val=2
    · have hn : ¬ 2 ∣ A := by rwa [hp] at hA
      rcases hoff hn with hβ | ⟨hC,hβ⟩
      · apply hbase.mono
        norm_num [fivePrice,Pricing.gain,hzero,w,Hex.w3,Off.base,hp,
          Nat.factorization_eq_zero_of_not_dvd hn]
        <;> linarith
      · have hm : 5 ≤ C.factorization p.val := by
          rw [hp]
          exact le_trans (by decide : 5 ≤ 6) (hc _ Nat.prime_two hC)
        apply (Off.unmeasured_two_div p hp h hm hA hX hd hw hx hy ha' hb).mono
        simpa [fivePrice,Pricing.gain,w,Hex.w3,hp,Nat.factorization_eq_zero_of_not_dvd hn]
          using hβ
    · apply hbase.mono
      simpa only [fivePrice,Pricing.gain,hzero,Nat.cast_zero,mul_zero,zero_mul,sub_zero]
        using inactive_odd p hp β

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma debit_le (n : ℕ) : Off.debit n ≤ 1/60*(n:ℝ) := by
  unfold Off.debit
  split
  next hn => rw [hn]; norm_num
  next => positivity

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma seven_pair {γ : ℝ} (h : PrimitiveSum A J C) (ha : Full 7 A)
    (hj : Full 2 J) (hc : Full 5 C)
    (hon : 2 ∣ A → 0.2476 ≤ γ) (hoff : ¬ 2 ∣ A → 1/6 ≤ γ) :
    LocalPairWith A J C ((sevenPrice γ).gain A C) := by
  refine assemble (s:=true) h ha ?_ ?_
  · intro p hA
    have hl := active_cost (s:=true) p hA (β:=γ) hon
    simp only [sevenPrice,Pricing.gain,Active.target,Active.rate,ite_true]
    linarith only [hl,show 0 ≤ (1:ℝ)/60*(C.factorization p.val:ℝ) by positivity]
  · intro X Y hX hY hd p hA ω x y a b hw hx hy ha' hb
    apply (Off.unmeasured p h hj hc hA hX hY hd hw hx hy ha' hb).mono
    apply sub_le_sub _ (debit_le _)
    have hzero := Nat.factorization_eq_zero_of_not_dvd hA
    simp only [sevenPrice,Pricing.gain,hzero,Nat.cast_zero,mul_zero]
    by_cases hp : p.val=2
    · have hγ := hoff (by rwa [hp] at hA)
      norm_num [w,Hex.w3,Off.base,hp] <;> linarith
    · exact inactive_odd p hp γ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma conservative (h : PrimitiveSum A J C) (ha : Full 5 A)
    (hj : Full 2 J) (hc : Full 6 C) : LocalPair A J C := by
  intro X Y hX hY hd p ω x y a b hw hx hy ha' hb
  obtain ⟨f,g,hf,hg,hfg⟩ := five_pair (β:=0.3025) h ha hj hc
    (fun _ => le_rfl) (fun _ => Or.inl (by norm_num)) hX hY hd p hw hx hy ha' hb
  refine ⟨f,g,hf,hg,?_⟩
  change 2*(0.092747*(A.factorization p.val:ℝ)-0.3025*w p-5/36*Hex.w3 p-
    0*(C.factorization p.val:ℝ)) ≤ f+g at hfg
  change 2*(0.0925*(A.factorization p.val:ℝ)-0.315*w p-0.14*Hex.w3 p) ≤ f+g
  rw [zero_mul,sub_zero] at hfg
  linarith only [hfg,(w_bounds p).1,(Hex.bounds3 p).1,
    show 0 ≤ (A.factorization p.val:ℝ) by positivity]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem fifth_dominates {y x z k : ℕ} (hy : 0 < y) (hz : 0 < z) (hk : 6 ≤ k)
    (h : PrimitiveSum (y^5) (x^2) (z^k)) (hc : z^k ≤ y^5) :
    max (y^5) (max (x^2) (z^k)) < 2^117 := by
  have hj := square_full (J:=x^2) ⟨x,sq x⟩ h.b_pos
  exact dominant_fifth hy hz hk
    (conservative h (Full.pow hy _) hj ((Full.pow hz _).mono hk)) h hc

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def bothPrices (A C : ℕ) : ℝ × ℝ :=
  if 2 ∣ A then (0.3025,1/6)
  else if 2 ∣ C then (1/12,0.2476)
  else (1/6,1/6)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma weighted_pair (h : PrimitiveSum A J C) (ha : Full 5 A)
    (hj : Full 2 J) (hc : Full 7 C) :
    LocalPairWith A J C ((fivePrice (bothPrices A C).1).gain A C) ∧
    LocalPairWith C J A ((sevenPrice (bothPrices A C).2).gain C A) := by
  have hc6 : Full 6 C := hc.mono (by decide)
  by_cases hA : 2 ∣ A
  · have hC : ¬ 2 ∣ C := by
      intro hC
      have hg := Nat.dvd_gcd hA hC
      rw [h.ac.gcd_eq_one] at hg
      omega
    rw [bothPrices,if_pos hA]
    exact ⟨five_pair h ha hj hc6 (fun _ => le_rfl) (fun hn => (hn hA).elim),
      seven_pair h.cba hc hj ha (fun hp => (hC hp).elim) (fun _ => le_rfl)⟩
  by_cases hC : 2 ∣ C
  · rw [bothPrices,if_neg hA,if_pos hC]
    exact ⟨five_pair h ha hj hc6 (fun hp => (hA hp).elim) (fun _ => off_seven hc hC),
      seven_pair h.cba hc hj ha (fun _ => le_rfl) (fun hn => (hn hC).elim)⟩
  · rw [bothPrices,if_neg hA,if_neg hC]
    exact ⟨five_pair h ha hj hc6 (fun hp => (hA hp).elim) (fun _ => .inl le_rfl),
      seven_pair h.cba hc hj ha (fun hp => (hC hp).elim) (fun _ => le_rfl)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem both_or_small {y x z k : ℕ} (hy : 0 < y) (hz : 0 < z)
    (hk : 7 ≤ k) (ho : Odd k) (h : PrimitiveSum (y^5) (x^2) (z^k)) :
    max (y^5) (max (x^2) (z^k)) < 2^117 ∨
      (y^5 ≤ z^k ∧
        Estimates (fivePrice (bothPrices (y^5) (z^k)).1) (y^5) (x^2) (z^k) ∧
        Estimates (sevenPrice (bothPrices (y^5) (z^k)).2) (z^k) (x^2) (y^5)) := by
  rcases le_total (z^k) (y^5) with he | he
  · exact .inl (fifth_dominates hy hz (by omega) h he)
  have hj := square_full (J:=x^2) ⟨x,sq x⟩ h.b_pos
  obtain ⟨hl,hr⟩ := weighted_pair h (Full.pow hy 5) hj ((Full.pow hz _).mono hk)
  exact (two_sided (P:=fivePrice (bothPrices (y^5) (z^k)).1)
    (Q:=sevenPrice (bothPrices (y^5) (z^k)).2) hl hr h ⟨x,sq x⟩ ((Full.pow hy 5).mono (by decide))
    (full_ten_of_odd hz (by omega) ho) he).imp_right (fun hr' => ⟨he,hr'⟩)

end Quartic.OrderFive
end
