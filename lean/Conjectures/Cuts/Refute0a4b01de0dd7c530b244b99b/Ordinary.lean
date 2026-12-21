import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Columns
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Cover
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Charts

/-
SPDX-License-Identifier: Apache-2.0
The ordinary primes and the decomposition of a cube-full integer.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
Rational lower estimates for diagonal payments.
-/
noncomputable section
namespace Neighbours
open OrderTriple OrderTriple.Column Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral Jets

private lemma priceS_2500_1071 : 847697939/1000000000 ≤ log ((2500:ℝ)/1071) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 2500 1071 847697939 847697942 (by decide) (by decide +kernel)).1

lemma baseS2 : 11/9*0.310092 ≤ income (fee true) (1071/2500) (1) (1) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=2500/1071),cut_eval (z:=2500/1071),cut_eval (z:=18/5)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_short,priceS_2500_1071,priceS_2500_1071,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma priceS_5000_1311 : 1338647706/1000000000 ≤ log ((5000:ℝ)/1311) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 5000 1311 1338647706 1338647709 (by decide) (by decide +kernel)).1

lemma baseS3 : 11/9*0.249024 ≤ income (fee true) (3933/10000) (3/2) (1/2) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=10/7),cut_eval (z:=18/5),cut_eval (z:=5000/1311)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_short,priceS_5000_1311,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma priceS_625_409 : 424036492/1000000000 ≤ log ((625:ℝ)/409) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 625 409 424036492 424036495 (by decide) (by decide +kernel)).1

private lemma priceS_4375_1227 : 1271334353/1000000000 ≤ log ((4375:ℝ)/1227) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 4375 1227 1271334353 1271334356 (by decide) (by decide +kernel)).1

lemma baseS5 : 11/9*0.628922 ≤ income (fee true) (1227/1250) (5/2) (3/2) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=625/409),cut_eval (z:=4375/1227),cut_eval (z:=18/5)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_short,priceS_625_409,priceS_4375_1227,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma priceS_20000_12117 : 501122847/1000000000 ≤ log ((20000:ℝ)/12117) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 20000 12117 501122847 501122850 (by decide) (by decide +kernel)).1

private lemma priceS_40000_12117 : 1194270027/1000000000 ≤ log ((40000:ℝ)/12117) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 40000 12117 1194270027 1194270030 (by decide) (by decide +kernel)).1

lemma baseS6 : 11/9*0.810003 ≤ income (fee true) (12117/10000) (3) (2) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=20000/12117),cut_eval (z:=40000/12117),cut_eval (z:=18/5)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_short,priceS_20000_12117,priceS_40000_12117,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma priceS_25000_14369 : 553802715/1000000000 ≤ log ((25000:ℝ)/14369) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 25000 14369 553802715 553802718 (by decide) (by decide +kernel)).1

private lemma priceS_45000_14369 : 1141589380/1000000000 ≤ log ((45000:ℝ)/14369) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 45000 14369 1141589380 1141589383 (by decide) (by decide +kernel)).1

lemma baseS7 : 11/9*0.983047 ≤ income (fee true) (14369/10000) (7/2) (5/2) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=25000/14369),cut_eval (z:=45000/14369),cut_eval (z:=18/5)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_short,priceS_25000_14369,priceS_45000_14369,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma priceS_1875_1037 : 592276729/1000000000 ≤ log ((1875:ℝ)/1037) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 1875 1037 592276729 592276732 (by decide) (by decide +kernel)).1

private lemma priceS_3125_1037 : 1103102352/1000000000 ≤ log ((3125:ℝ)/1037) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 3125 1037 1103102352 1103102355 (by decide) (by decide +kernel)).1

lemma baseS8 : 11/9*1.151329 ≤ income (fee true) (1037/625) (4) (3) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=1875/1037),cut_eval (z:=3125/1037),cut_eval (z:=18/5)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_short,priceS_1875_1037,priceS_3125_1037,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma priceS_40000_20987 : 644976254/1000000000 ≤ log ((40000:ℝ)/20987) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 40000 20987 644976254 644976257 (by decide) (by decide +kernel)).1

private lemma priceS_60000_20987 : 1050441362/1000000000 ≤ log ((60000:ℝ)/20987) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 60000 20987 1050441362 1050441365 (by decide) (by decide +kernel)).1

lemma baseS10 : 11/9*1.479644 ≤ income (fee true) (20987/10000) (5) (4) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=40000/20987),cut_eval (z:=60000/20987),cut_eval (z:=18/5)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_short,priceS_40000_20987,priceS_60000_20987,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

end Neighbours
end

/-
Rational lower estimates for diagonal payments.
-/
noncomputable section
namespace Neighbours
open OrderTriple OrderTriple.Column Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral Jets

private lemma priceL_2000_651 : 1122392816/1000000000 ≤ log ((2000:ℝ)/651) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 2000 651 1122392816 1122392819 (by decide) (by decide +kernel)).1

lemma baseL2 : 11/9*0.141736 ≤ income (fee false) (651/2000) (1) (1) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=2000/651),cut_eval (z:=2000/651),cut_eval (z:=18/5)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_long,priceL_2000_651,priceL_2000_651,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma priceL_5000_2101 : 867024489/1000000000 ≤ log ((5000:ℝ)/2101) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 5000 2101 867024489 867024492 (by decide) (by decide +kernel)).1

private lemma priceL_25000_6303 : 1377850113/1000000000 ≤ log ((25000:ℝ)/6303) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 25000 6303 1377850113 1377850116 (by decide) (by decide +kernel)).1

lemma baseL5 : 11/9*0.281464 ≤ income (fee false) (6303/10000) (5/2) (3/2) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=5000/2101),cut_eval (z:=18/5),cut_eval (z:=25000/6303)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_long,priceL_5000_2101,priceL_25000_6303,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma priceL_20000_7973 : 919671439/1000000000 ≤ log ((20000:ℝ)/7973) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 20000 7973 919671439 919671442 (by decide) (by decide +kernel)).1

private lemma priceL_30000_7973 : 1325136547/1000000000 ≤ log ((30000:ℝ)/7973) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 30000 7973 1325136547 1325136550 (by decide) (by decide +kernel)).1

lemma baseL6 : 11/9*0.359255 ≤ income (fee false) (7973/10000) (3) (2) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=20000/7973),cut_eval (z:=18/5),cut_eval (z:=30000/7973)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_long,priceL_20000_7973,priceL_30000_7973,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma priceL_25000_9629 : 954096445/1000000000 ≤ log ((25000:ℝ)/9629) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 25000 9629 954096445 954096448 (by decide) (by decide +kernel)).1

private lemma priceL_35000_9629 : 1290568682/1000000000 ≤ log ((35000:ℝ)/9629) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 35000 9629 1290568682 1290568685 (by decide) (by decide +kernel)).1

lemma baseL7 : 11/9*0.434678 ≤ income (fee false) (9629/10000) (7/2) (5/2) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=25000/9629),cut_eval (z:=18/5),cut_eval (z:=35000/9629)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_long,priceL_25000_9629,priceL_35000_9629,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma priceL_30000_11443 : 963819191/1000000000 ≤ log ((30000:ℝ)/11443) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 30000 11443 963819191 963819194 (by decide) (by decide +kernel)).1

lemma baseL8 : 11/9*0.508975 ≤ income (fee false) (11443/10000) (4) (3) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=30000/11443),cut_eval (z:=18/5),cut_eval (z:=18/5)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_long,priceL_30000_11443,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma priceL_700_267 : 963831675/1000000000 ≤ log ((700:ℝ)/267) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 700 267 963831675 963831678 (by decide) (by decide +kernel)).1

lemma baseL9 : 11/9*0.583198 ≤ income (fee false) (267/200) (9/2) (7/2) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=700/267),cut_eval (z:=18/5),cut_eval (z:=18/5)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_long,priceL_700_267,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

private lemma priceL_40000_15257 : 963841038/1000000000 ≤ log ((40000:ℝ)/15257) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,div_one] using
    (enclose 40000 15257 963841038 963841041 (by decide) (by decide +kernel)).1

lemma baseL10 : 11/9*0.657421 ≤ income (fee false) (15257/10000) (5) (4) := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=40000/15257),cut_eval (z:=18/5),cut_eval (z:=18/5)] <;> norm_num [log_midPN,log_endPN]
  linarith only [fee_long,priceL_40000_15257,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

end Neighbours
end

/-
Rates for the two directions on the simple sheet.
-/
noncomputable section
namespace Neighbours
open OrderTriple Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p : Nat.Primes} {m g : ℝ}

lemma lease_three (hg : g ≤ 1.16925) : Lease (Bid p) 3 g := by
  rw [Lease,show (3:ℝ)-1=2 by norm_num]
  exact ⟨_,_,Bid.of_income (by norm_num) baseS6,Bid.of_income (by norm_num) baseL6,
    by linarith⟩

lemma lease_four (hg : g ≤ 1.6603) : Lease (Bid p) 4 g := by
  rw [Lease,show (4:ℝ)-1=3 by norm_num]
  exact ⟨_,_,Bid.of_income (by norm_num) baseS8,Bid.of_income (by norm_num) baseL8,
    by linarith⟩

lemma lease_five (hm : 5 ≤ m) (hg : g ≤ 2.13706+0.45182*(m-5)) :
    Lease (Bid p) m g := by
  have hs := bid_increment (p:=p) (by norm_num) (by norm_num) baseS10 baseS2 (m-5) (by linarith)
  have hl := bid_increment (p:=p) (by norm_num) (by norm_num) baseL10 baseL2 (m-5) (by linarith)
  rw [show 5+(m-5)=m by ring,show 4+(m-5)=m-1 by ring] at hs hl
  exact ⟨_,_,hs,hl,by linarith⟩

lemma lease_base (m : ℕ) (hm : 3 ≤ m) : Lease (Bid p) m (1.16925*m/3) := by
  rcases show m=3 ∨ m=4 ∨ 5 ≤ m by omega with h|h|h
  · subst m; norm_num; exact lease_three (by norm_num)
  · subst m; norm_num; exact lease_four (by norm_num)
  have hv : (5:ℝ) ≤ m := by exact_mod_cast h
  exact lease_five hv (by linarith)

lemma tri_three (hg : g ≤ 1.030488) : Lease3 (Bid p) 3 g := by
  rw [Lease3,show (3:ℝ)-3/2=3/2 by norm_num,show (3:ℝ)-1/2=5/2 by norm_num,
    show (3:ℝ)/2-1=1/2 by norm_num,show (5:ℝ)/2-1=3/2 by norm_num]
  exact ⟨_,_,Bid.of_income (by norm_num) baseS3,Bid.of_income (by norm_num) baseL5,
    by linarith⟩

lemma tri_four (hg : g ≤ 1.5636) : Lease3 (Bid p) 4 g := by
  rw [Lease3,show (4:ℝ)-3/2=5/2 by norm_num,show (4:ℝ)-1/2=7/2 by norm_num,
    show (5:ℝ)/2-1=3/2 by norm_num,show (7:ℝ)/2-1=5/2 by norm_num]
  exact ⟨_,_,Bid.of_income (by norm_num) baseS5,Bid.of_income (by norm_num) baseL7,
    by linarith⟩

lemma tri_five (hm : 5 ≤ m) (hg : g ≤ 2.066245+0.45182*(m-5)) :
    Lease3 (Bid p) m g := by
  have hs := bid_increment (p:=p) (by norm_num) (by norm_num) baseS7 baseS2 (m-5) (by linarith)
  have hl := bid_increment (p:=p) (by norm_num) (by norm_num) baseL9 baseL2 (m-5) (by linarith)
  rw [show 7/2+(m-5)=m-3/2 by ring,show 5/2+(m-5)=m-3/2-1 by ring] at hs
  rw [show 9/2+(m-5)=m-1/2 by ring,show 7/2+(m-5)=m-1/2-1 by ring] at hl
  exact ⟨_,_,hs,hl,by linarith⟩

end Neighbours
end

/-
Decomposing a cube-full neighbour into powers at two and three, a cube, a fourth and a fifth power.
-/
noncomputable section
namespace Neighbours
open OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

variable {p n m : ℕ}

def part (n : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∏ p ∈ n.primeFactors, p ^ f p (n.factorization p)

lemma part_pos (n : ℕ) (f : ℕ → ℕ → ℕ) : 0 < part n f :=
  Finset.prod_pos fun _ h => pow_pos (Nat.prime_of_mem_primeFactors h).pos _

lemma part_val (n p : ℕ) (f : ℕ → ℕ → ℕ) (hf : f p 0 = 0) :
    (part n f).factorization p = f p (n.factorization p) := by
  unfold part
  rw [Nat.factorization_prod_apply (fun _ h =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors h).ne_zero)]
  calc
    _ = ∑ q ∈ n.primeFactors, if q = p then f p (n.factorization p) else 0 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow,Finsupp.single_apply]
      split <;> simp_all
    _ = _ := by
      by_cases h : p ∈ n.primeFactors
      · simp [h]
      have hz : n.factorization p = 0 := by
        simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using h
      simp [hz,hf]

lemma by_val {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ p, p.Prime → a.factorization p = b.factorization p) : a = b := by
  have he : a.factorization = b.factorization := by
    ext p
    by_cases hp : p.Prime
    · exact h _ hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [← Nat.prod_factorization_pow_eq_self ha.ne',
    ← Nat.prod_factorization_pow_eq_self hb.ne',he]

/-- The orders at primes two and three. -/
def small (a b : ℕ) := 2^a * 3^b

lemma small_pos (a b : ℕ) : 0 < small a b := by unfold small; positivity

lemma small_val (a b p : ℕ) : (small a b).factorization p =
    (if 2=p then a else 0) + (if 3=p then b else 0) := by
  rw [small,Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,Finsupp.add_apply]
  simp [Finsupp.single_apply]

def core (n : ℕ) (f : ℕ → ℕ) := part n (fun p e => if 5 ≤ p then f e else 0)

lemma core_pos (n : ℕ) (f : ℕ → ℕ) : 0 < core n f := part_pos _ _

lemma core_val (n p : ℕ) (f : ℕ → ℕ) (hf : f 0 = 0) :
    (core n f).factorization p = if 5 ≤ p then f (n.factorization p) else 0 :=
  part_val _ _ _ (by simp [hf])

lemma core_coprime (n : ℕ) (f : ℕ → ℕ) (hf : f 0 = 0) :
    (core n f).Coprime 6 := by
  have hv (p : ℕ) (hp : p.Prime) (hl : p < 5) : ¬p ∣ core n f := by
    intro hd
    have hs := hp.factorization_pos_of_dvd (core_pos n f).ne' hd
    rw [core_val _ _ _ hf,ite_eq_right (not_le.mpr hl)] at hs
    exact lt_irrefl _ hs
  rw [show 6 = 2*3 by decide,Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (hv _ Nat.prime_two (by decide))).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr (hv _ Nat.prime_three (by decide))).symm⟩

def body (k m : ℕ) := (m-k) / k
def tailAt (k i m : ℕ) := if k ≤ m ∧ m % k = i then 1 else 0

def whole (k m : ℕ) := if m % k = 0 then m/k else body k m

lemma full3_piece (e : ℕ) (h : e = 0 ∨ 3 ≤ e) :
    3*whole 3 e + 4*tailAt 3 1 e + 5*tailAt 3 2 e = e := by
  unfold whole tailAt body
  split_ifs <;> omega

lemma ordersFull {k n p : ℕ} (f : Full k n) (hp : p.Prime) :
    n.factorization p = 0 ∨ k ≤ n.factorization p := by
  by_cases h : p ∣ n
  · exact Or.inr (f _ hp h)
  exact Or.inl (Nat.factorization_eq_zero_of_not_dvd h)

lemma val_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (p : ℕ) :
    (m*n).factorization p = m.factorization p + n.factorization p := by
  rw [Nat.factorization_mul hm.ne' hn.ne',Finsupp.add_apply]

lemma val_pow {m k : ℕ} (p : ℕ) :
    (m^k).factorization p = k*m.factorization p := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

structure Form3 (n a b x y z : ℕ) : Prop where
  va : n.factorization 2 = a
  vb : n.factorization 3 = b
  ca : a = 0 ∨ 3 ≤ a
  cb : b = 0 ∨ 3 ≤ b
  cox : core n (whole 3) = x
  coy : core n (tailAt 3 1) = y
  coz : core n (tailAt 3 2) = z
  xpos : 0 < x
  xcop : x.Coprime 6
  ypos : 0 < y
  ycop : y.Coprime 6
  zpos : 0 < z
  zcop : z.Coprime 6
  sq : Squarefree (y*z)
  prod : n = small a b * x^3 * y^4 * z^5

theorem form3 (hn : 0 < n) (f : Full 3 n) :
    ∃ x y z, Form3 n (n.factorization 2) (n.factorization 3) x y z := by
  let x := core n (whole 3)
  have hx : 0 < x := core_pos _ _
  have vx (r : ℕ) : x.factorization r = if 5 ≤ r then whole 3 (n.factorization r) else 0 :=
    core_val n r (whole 3) (by decide)
  let y := core n (tailAt 3 1)
  have hy : 0 < y := core_pos _ _
  have vy (r : ℕ) : y.factorization r = if 5 ≤ r then tailAt 3 1 (n.factorization r) else 0 :=
    core_val n r (tailAt 3 1) (by decide)
  let z := core n (tailAt 3 2)
  have hz : 0 < z := core_pos _ _
  have vz (r : ℕ) : z.factorization r = if 5 ≤ r then tailAt 3 2 (n.factorization r) else 0 :=
    core_val n r (tailAt 3 2) (by decide)
  refine ⟨x,y,z,rfl,rfl,ordersFull f Nat.prime_two,ordersFull f Nat.prime_three,
    rfl,rfl,rfl,
    hx,core_coprime _ _ (by decide),
    hy,core_coprime _ _ (by decide),
    hz,core_coprime _ _ (by decide),?_,?_⟩
  · apply (Nat.squarefree_iff_factorization_le_one (by positivity)).mpr
    intro p
    simp (disch := positivity) only [val_mul,vy,vz]
    by_cases hl : 5 ≤ p
    · simp only [hl,↓reduceIte]
      unfold tailAt
      split_ifs <;> omega
    · simp [hl]
  · symm
    apply by_val (mul_pos (by have := small_pos (n.factorization 2) (n.factorization 3); positivity)
      (by positivity)) hn
    intro p hp
    have hs := small_pos (n.factorization 2) (n.factorization 3)
    simp (disch := positivity) only [val_mul,val_pow,small_val,vx,vy,vz]
    have : Fact p.Prime := ⟨hp⟩
    rcases prime_cases p with h|h|h
    · simp [h]
    · simp [h]
    · simp only [h,↓reduceIte,ite_eq_right (show 2 ≠ p by omega),
        ite_eq_right (show 3 ≠ p by omega),zero_add]
      exact full3_piece _ (ordersFull f hp)

end Neighbours
end

/-
Counting the simple sheet by the products of linear factors.
-/
noncomputable section
namespace Neighbours
open Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
open SquareProfile (val align)

variable {p : ℕ} [Fact p.Prime] {w y : PadicAlgCl p} {R : Rate}
  {t u : Sheet → PadicAlgCl p} {x m g a b r s z : ℝ}

lemma value_prod {a : Sheet → PadicAlgCl p} (I : Finset Sheet) (ha : ∀ j, a j ≠ 0) :
    VExact p (∏ j ∈ I, a j) (∑ j ∈ I, padVal (a j)) := by
  induction I using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact VExact.one
  | insert j I hj ih =>
    rw [prod_insert hj,sum_insert hj]
    exact (val (ha j)).mul ih

lemma Family.sum_one (f : Family y t u) (e : Entry y x m) (h₂ : VExact p (2:PadicAlgCl p) z) :
    ∑ j, padVal (t j-1) = 6*z+m := by
  have hv := value_prod univ fun j => ((f.pt j).neqs e.cube.val.ne).1
  rw [f.one] at hv
  exact hv.unique ((v64 h₂).mul e.cube.val)

lemma Family.sum_root (f : Family y t u) (hp : p = 3) :
    ∑ j, padVal (t j) = 6 := by
  have hv := value_prod univ fun j => (f.pt j).nz
  rw [f.prod] at hv
  simpa using hv.unique (v729 (threeAt hp))

lemma earn_equal (he : ∀ j, Pair R w (u j) a) (ht : g ≤ 12*a) : Earn R w u g := by
  apply earn (f:=fun _ => a) he
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  linarith

lemma earn_single {D : Sheet → ℝ} (hne : r ≠ s) (hs : ∑ j, D j = r+3*s)
    (he : ∀ j, (D j = r ∧ Pair R w (u j) a) ∨ (D j = s ∧ Pair R w (u j) b))
    (ht : g ≤ 3*(a+3*b)) : Earn R w u g := by
  let f (j : Sheet) := if D j = r then a else b
  apply earn (f:=f)
  · intro j
    rcases he j with ⟨h,hj⟩|⟨h,hj⟩
    · simpa [f,h] using hj
    simpa [f,h,hne.symm] using hj
  have heq (j : Sheet) : (r-s)*f j = (a-b)*D j + (r*b-s*a) := by
    unfold f
    rcases he j with ⟨h,_⟩|⟨h,_⟩ <;> simp [h,hne.symm] <;> ring
  have hh := sum_congr (s₁:=univ) rfl (fun j _ => heq j)
  rw [← mul_sum,sum_add_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hv : ∑ j, f j = a+3*b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hh
  rwa [hv]

lemma Pair.net_of_both {z : PadicAlgCl p} (h₀ : Net R w z a) (h₁ : Net R w (-z) a) :
    Pair R w z (2*a) := h₀.pair h₁ (by linarith)

end Neighbours
end

/-
The ordinary places only charge the simple sheet at positive cube order.
-/
noncomputable section
namespace Neighbours
open Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : ℕ} [Fact p.Prime] {w y t u : PadicAlgCl p} {R : Rate}
  {x m g a b : ℝ}

lemma Point.regular (h : Point y t u) (hw : hex.Root w) (hp : 5 ≤ p)
    (ht : JExact t 0 0) (hr : ∀ s, R s 0 0 0) : Net R w u 0 := by
  have hv := h.jcubed (d:=0) (r:=0) (by simpa using ht) (twoOdd (by omega))
  have hz : JExact (u^3) 0 0 := by simpa using hv
  obtain ⟨s,hs⟩ := passive hw (by omega) hz
  exact hs.net le_rfl le_rfl (hr s) (by norm_num)

lemma Point.pair_regular (h : Point y t u) (hw : hex.Root w) (hp : 5 ≤ p)
    (ht : JExact t 0 0) (hr : ∀ s, R s 0 0 0) : Pair R w u 0 :=
  (h.regular hw hp ht hr).pair (h.minus.regular hw hp ht hr) (by norm_num)

lemma Point.ordinary_A (h : Point y t u)
    (hp : p ≠ 2) (o : Order t 0 m 0) (e : Entry y 0 m) (hm : 0 < m) :
    JBound (u^3-1) m (m-1) ∨ JBound ((-u)^3-1) m (m-1) := by
  have hs := cube_odd_A o e h.toRoot hp
  simpa using h.active o.root (twoOdd hp) hs (by linarith) le_rfl (by norm_num)

lemma Family.good {t u : Sheet → PadicAlgCl p} (f : Family y t u) (hw : hex.Root w)
    (hp : 5 ≤ p) (e : Entry y x 0) (hr : ∀ s, R s 0 0 0) : Earn R w u 0 := by
  apply earn_equal (a:=0) _ (by norm_num)
  intro j
  have h := f.pt j
  have o := orders e h.toRoot
  obtain ⟨hd,hv⟩ := o.large e h.toRoot hp
  have hb : padVal (t j-9) = 0 := by rcases hv with h|h <;> linarith [h.2]
  rw [hd,hb] at o
  exact h.pair_regular hw hp (square_ordinary o e h.toRoot (by omega)) hr

lemma Family.large {t u : Sheet → PadicAlgCl p} (f : Family y t u) (hw : hex.Root w)
    (hp : 5 ≤ p) (e : Entry y x m) (hm : 0 < m) (hr : ∀ s, R s 0 0 0)
    (hl : Lease R m a) (hg : g ≤ 3*a) : Earn R w u g := by
  have he := e.xpos hm
  subst x
  have h₂ := twoOdd (by omega : p ≠ 2)
  have h₃ : VExact p (3:PadicAlgCl p) 0 := by
    simpa [show p ≠ 3 by omega] using SquareProfile.threes (p:=p)
  apply earn_single (r:=m) (s:=0) (a:=a) (b:=0) (D:=fun j => padVal (t j-1))
    hm.ne' (by simpa using f.sum_one e h₂) _ (by linarith)
  intro j
  have h := f.pt j
  have o := orders e h.toRoot
  obtain ⟨hd,⟨ha,hb⟩|⟨ha,hb⟩⟩ := o.large e h.toRoot hp
  · rw [hd,ha,hb] at o
    exact .inl ⟨ha,hl.use hw (by omega) hm (h.ordinary_A (by omega) o e hm)⟩
  rw [hd,ha,hb] at o
  have ho : Order (t j) (2*0) 0 (2*0+m/3) := by simpa
  have hv := cube_odd_B ho e h.toRoot (by omega) h₃ le_rfl
  exact .inr ⟨ha,h.pair_regular hw hp (by simpa using hv) hr⟩

end Neighbours
end

/-
The residual contributions of the cube part and the fourth and fifth powers.
-/
noncomputable section
namespace Neighbours
open Real OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

def score (m : ℕ) := 13*whole 3 m+25*tailAt 3 1 m+36*tailAt 3 2 m

lemma score_upper (m : ℕ) : 3*score m ≤ 13*m+43 := by
  unfold score whole tailAt body
  split_ifs <;> omega

def margin : ℝ := 0.16925*3/13

lemma lease_standard {p : Nat.Primes} (m : ℕ) (hm : 3 ≤ m) :
    Lease (Bid p) m ((m+margin*score m)/3) := by
  rcases show m=3 ∨ m=4 ∨ 5 ≤ m by omega with h|h|h
  · subst m
    rw [Nat.cast_ofNat,show score 3 = 13 by decide]
    exact lease_three (by norm_num [margin])
  · subst m
    rw [Nat.cast_ofNat,show score 4 = 25 by decide]
    exact lease_four (by norm_num [margin])
  have hv : (5:ℝ) ≤ m := by exact_mod_cast h
  have hu : 3*(score m:ℝ) ≤ 13*m+43 := by exact_mod_cast score_upper m
  exact lease_five hv (by unfold margin; linarith only [hu,hv])

lemma earn_standard {p : Nat.Primes} {w y : PadicAlgCl p.val}
    {t u : Sheet → PadicAlgCl p.val} {x : ℝ}
    (hp : 5 ≤ p.val) (hw : hex.Root w) (f : Family y t u)
    {m : ℕ} (hm : m = 0 ∨ 3 ≤ m) (e : Entry y x m) :
    Earn (Bid p) w u (m+margin*score m) := by
  rcases hm with h|h
  · subst m
    rw [Nat.cast_zero] at e
    rw [show score 0 = 0 by decide,Nat.cast_zero,mul_zero,add_zero]
    exact f.good hw hp e bid_flat
  exact f.large hw hp e (by exact_mod_cast (show 0 < m by omega)) bid_flat
    (lease_standard m h) (by linarith)

def load (k i j : ℕ) := k^13*i^25*j^36

variable {n a b k i j : ℕ}

lemma Form3.load_pos (f : Form3 n a b k i j) : 0 < load k i j := by
  have := f.xpos
  have := f.ypos
  have := f.zpos
  unfold load
  positivity

lemma Form3.load_val (f : Form3 n a b k i j) (p : ℕ) :
    (load k i j).factorization p = if 5 ≤ p then score (n.factorization p) else 0 := by
  have := f.xpos
  have := f.ypos
  have := f.zpos
  simp (disch := positivity) only [load,val_mul,val_pow]
  rw [← f.cox,← f.coy,← f.coz,core_val _ _ _ (by decide),core_val _ _ _ (by decide),
    core_val _ _ _ (by decide)]
  split <;> simp [score]

end Neighbours
end
