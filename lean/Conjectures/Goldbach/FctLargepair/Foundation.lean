import Mathlib
import Conjectures.Goldbach.FctCube9.APDescent
import Conjectures.Goldbach.FctCube9.AP3Strict
import Conjectures.Goldbach.FctCube7
import Conjectures.Goldbach.FctCube9
import Conjectures.Goldbach.FctLargepair.Bridge.QHexBox
import Conjectures.Goldbach.FctLargepair.Bridge.QBoxes
import Conjectures.Goldbach.FctLargepair.Bridge.QDyadic
import Conjectures.Goldbach.FctQuartic.Part2Split
import Conjectures.Goldbach.FctLargepair.Bridge.QFctQuartic
import Conjectures.Goldbach.FctQuartic.Part5Base
import Conjectures.Goldbach.FctQuartic.Part6Odd
import Conjectures.Goldbach.Fermat1640InfiniteDescentX4MinusY4
import Mathlib.NumberTheory.PythagoreanTriples
import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2
import Conjectures.Erdos.Oai14OrderTriple.ShortRows

/-
SPDX-License-Identifier: Apache-2.0
Bounds and finite certificates for the primitive equation with powers 2,j,k.
The comparison and mask arguments adapt the registered FctQuartic and
OpenAI NumberTheory Beal and OrderTriple constructions to these signatures.
All arithmetic checks use closed natural number expressions.
-/

-- SlimHeight
namespace LargePairReview
open OAI.NumberTheory.Beal Real

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem full133 {A J C : ℕ} (h : PrimitiveSum A J C)
    (hA : Full 7 A) (hJ : Full 2 J) (hC : Full 7 C) (hc : C ≤ A) :
    A ≤ 2^133 := by
  have data : Quartic.Hex.Data (1/6) A J C :=
    ⟨h, le_rfl, fun p hp => .inl (hA _ p.property hp),
      fun p hp => .inl (hC _ p.property hp),
      fun p hp => .inl (hJ _ p.property hp)⟩
  refine Quartic.Hex.bound (d := 133) data hc (by decide) ?_
  push_cast
  linarith [log_two_gt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem full113 {A J C : ℕ} (h : PrimitiveSum A J C)
    (hA : Full 11 A) (hJ : Full 2 J) (hC : Full 4 C) (hc : C ≤ A) :
    A ≤ 2^113 := by
  have data : Quartic.Conditions 11 0.287 0 A J C :=
    ⟨h, Quartic.eleven, hC, hA.mono (by decide), le_rfl,
      fun p hp => .inl (hA _ p.property hp),
      fun p hp => .inl (hJ _ p.property hp)⟩
  refine Quartic.double_bound (t := 113) data (by norm_num) ?_ hc ?_
  all_goals push_cast <;> linarith [log_two_gt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Eqn (x y z j k : ℕ) : Prop :=
  x^2 + y^j = z^k ∨ x^2 + z^k = y^j ∨ y^j + z^k = x^2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem height133 {x y z j k : ℕ} (hj : 7 ≤ j) (hk : 7 ≤ k)
    (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z)
    (he : Eqn x y z j k) : max (y^j) (z^k) ≤ 2^133 := by
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  have hz0 : 0 < z := by omega
  have h : PrimitiveSum (y^j) (x^2) (z^k) := by
    refine ⟨pow_pos hy0 _, pow_pos hx0 _, pow_pos hz0 _, hxy.symm.pow _ _,
      hxz.pow _ _, hyz.pow _ _, ?_⟩
    unfold Eqn at he
    omega
  have a : Full 7 (y^j) := (Full.pow hy0 j).mono hj
  have c : Full 7 (z^k) := (Full.pow hz0 k).mono hk
  have b : Full 2 (x^2) := Full.pow hx0 2
  rcases le_total (z^k) (y^j) with hc | ha
  · rw [max_eq_left hc]
    exact full133 h a b c hc
  · rw [max_eq_right ha]
    exact full133 h.cba c b a ha

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Cut (j k : ℕ) : Prop :=
  ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y →
  Nat.Coprime x z → Nat.Coprime y z → Eqn x y z j k →
  max (x^2) (max (y^j) (z^k)) ≤ 902576261010649

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem quartic_multiple {j k : ℕ} (hj : 5 ≤ j) (hk : j ≤ k)
    (h4 : 4 ∣ k) : Cut j k := by
  obtain ⟨d, rfl⟩ := h4
  intro x y z hx hy hz hxy hxz hyz he
  have hd : d ≠ 0 := by omega
  have hzw : 1 < z^d := Nat.one_lt_pow hd hz
  have h := LargePairReview.quarticBound j hj x (z^d) y hx hzw hy
    (hxz.pow_right d) hxy (hyz.symm.pow_left d)
  have hz4 : (z^d)^4 = z^(4*d) := by rw [← pow_mul, Nat.mul_comm d 4]
  rw [hz4] at h
  rw [max_comm (y^j) (z^(4*d))]
  apply h
  unfold Eqn at he
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem swap_cut {j k : ℕ} (h : Cut j k) : Cut k j := by
  intro x y z hx hy hz hxy hxz hyz he
  have e : Eqn x z y j k := by
    unfold Eqn at he ⊢
    omega
  rw [max_comm (y^k) (z^j)]
  exact h x z y hx hz hy hxz hxy hyz.symm e

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem raise_right {j k m : ℕ} (h : Cut j k) (hk : k ∣ m) (hm : 0 < m) : Cut j m := by
  obtain ⟨d, hd⟩ := hk
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  intro x y z hx hy hz hxy hxz hyz he
  unfold Eqn at he
  rw [hd, Nat.mul_comm k d, pow_mul] at he ⊢
  exact h x y (z^d) hx hy (Nat.one_lt_pow hd0 hz) hxy
    (hxz.pow_right d) (hyz.pow_right d) he

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem cube_to_six {k : ℕ} (h : Cut 3 k) : Cut 6 k :=
  swap_cut (raise_right (swap_cut h) (by decide : 3 ∣ 6) (by decide))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def FiniteSeven : Prop :=
  ∀ j k x y z : ℕ, 7 ≤ j → j ≤ k → 1 < x → 1 < y → 1 < z →
    Nat.Coprime y z → max (y^j) (z^k) ≤ 2^133 → Eqn x y z j k → False

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem cubes_sum {a b c : ℕ} (hc : 0 < c)
    (he : a^3 + b^3 = 2*c^3) : a = b := by
  have eq : (a:ℤ)^3 + (b:ℤ)^3 = 2*(c:ℤ)^3 := by exact_mod_cast he
  have hs := FctCube9.AP.ap3 FctCube9.norm_cube_param a b c eq
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem cubes_diff {a b c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (he : a^3 = b^3 + 2*c^3) : False := by
  have eq : (a:ℤ)^3 = (b:ℤ)^3 + 2*(c:ℤ)^3 := by exact_mod_cast he
  have e : (a:ℤ)^3 + (-(b:ℤ))^3 = 2*(c:ℤ)^3 := by rw [eq]; ring
  have hs := FctCube9.AP.ap3 FctCube9.norm_cube_param a (-(b:ℤ)) c e
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem no_six_diff {u v y z : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hy : 1 < y) (hz : 1 < z)
    (huv : Nat.Coprime u v) (he : v^2 + z^6 = u^2)
    (hc : u = y^3 ∨ v = y^3) : False := by
  have hlt : v < u := by
    have pos : 0 < z^6 := pow_pos (by omega) 6
    by_contra! hle
    exact (Nat.pow_le_pow_left hle 2).not_gt (by omega)
  rcases FctQuarticProof.split_diff hu hv hz (by decide : 5 ≤ (6:ℕ)) huv he with
    ⟨a,b,hab,ha,hb,h₁,h₂,_⟩ | ⟨a,b,hab,ha,hzab,h⟩
  · have ha0 : 0 < a := by have := Nat.odd_iff.mp ha; omega
    have e : a^6+b^6 = 2*y^3 ∨ a^6 = b^6+2*y^3 := by omega
    have ar : (a^2)^3 = a^6 := by rw [← pow_mul]
    have br : (b^2)^3 = b^6 := by rw [← pow_mul]
    rw [← ar, ← br] at e
    rcases e with e | e
    · have eq := cubes_sum (by omega) e
      have eq' := congrArg (fun t : ℕ => t^3) eq
      change (a^2)^3 = (b^2)^3 at eq'
      rw [ar,br] at eq'
      omega
    · exact cubes_diff (by positivity) (by omega) e
  · have ha0 : 0 < a := by have := Nat.odd_iff.mp ha; omega
    have hb : 0 < b := by
      by_contra! hf
      have hb0 : b = 0 := by omega
      rw [hb0,mul_zero] at hzab
      omega
    norm_num at h
    have e : a^6+16*b^6=y^3 ∨ a^6=y^3+16*b^6 ∨ 16*b^6=y^3+a^6 := by omega
    have copAB : (a^6).Coprime (16*b^6) := by
      rw [show (16:ℕ) = 2^4 by decide]
      exact ((ha.coprime_two_right.pow_right _).mul_right (hab.pow_right _)).pow_left _
    have prim : PrimitiveSum (a^6) (y^3) (16*b^6) :=
      Quartic.primitive (by positivity) (by positivity) (by positivity) copAB e
    have ac := prim.ab
    rw [Nat.coprime_pow_left_iff (by decide : 0 < (6:ℕ)),
        Nat.coprime_pow_right_iff (by decide : 0 < (3:ℕ))] at ac
    have cop : Nat.Coprime (a^2) y := ac.pow_left 2
    have ar : (a^2)^3 = a^6 := by rw [← pow_mul]
    have br : 2*(2*b^2)^3 = 16*b^6 := by ring
    rw [← ar, ← br] at e
    rcases e with e | e | e
    · exact cubes_diff (by omega) (by positivity) e.symm
    · exact cubes_diff (by positivity) (by positivity) e
    · have ay : y = a^2 := cubes_sum (by positivity) e.symm
      have hyy : Nat.Coprime y y := by rw [← ay] at cop; exact cop
      have hy1 : y = 1 := by simpa [Nat.Coprime] using hyy
      omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem six_six : Cut 6 6 := by
  intro x y z hx hy hz hxy hxz hyz he
  exfalso
  have yr : (y^3)^2 = y^6 := by rw [← pow_mul]
  have zr : (z^3)^2 = z^6 := by rw [← pow_mul]
  rcases he with he | he | he
  · exact no_six_diff (by positivity) (by omega) hz hy (hxz.symm.pow_left 3)
      (by rw [zr,he]) (.inl rfl)
  · exact no_six_diff (by positivity) (by omega) hy hz (hxy.symm.pow_left 3)
      (by rw [yr,he]) (.inl rfl)
  · exact no_six_diff (by omega) (by positivity) hy hz (hxy.pow_right 3)
      (by rw [yr,he]) (.inr rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem odd_six {a b y k : ℕ} (ha : Odd a) (hb : Odd b) (hy : 1 < y)
    (hab : Nat.Coprime a b) (hk : 11 ≤ k)
    (hs : a^k + b^k = 2*y^3 ∨ a^k = 2*y^3 + b^k) (hlt : b^k < a^k) :
    k ≤ 80 ∧ a^k ≤ 2^127 := by
  have ha0 : 0 < a := by have := Nat.odd_iff.mp ha; omega
  have hb0 : 0 < b := by have := Nat.odd_iff.mp hb; omega
  have h : PrimitiveSum (a^k) (2*y^3) (b^k) :=
    Quartic.primitive (pow_pos ha0 k) (pow_pos hb0 k) (by positivity)
      (hab.pow k k) (by omega)

  have fa := Full.pow ha0 k
  have cond : Quartic.Conditions 11 0.287 (1/2) (a^k) (2*y^3) (b^k) := by
    refine ⟨h, Quartic.eleven, (Full.pow hb0 k).mono (by omega), fa.mono (by omega), by norm_num,
      fun p hp => .inl ((fa.mono hk) _ p.property hp), ?_⟩
    intro p hp
    rcases p.property.dvd_or_dvd hp with h2 | h3
    · exact .inr ⟨(Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp h2, le_rfl⟩
    left
    rw [Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply]
    have f : Full 2 (y^3) := (Full.pow (show 0 < y by omega) 3).mono (by decide)
    exact le_trans (f _ p.property h3) (Nat.le_add_left ..)

  have upper : a^k ≤ 2^127 := by
    refine Quartic.double_bound (t := 127) cond (by norm_num) ?_ hlt.le ?_
    all_goals push_cast <;> linarith [log_two_gt_d9]
  refine ⟨?_,upper⟩
  by_contra! h81
  have ha1 : 1 < a := by
    by_contra! h1
    have la := Nat.pow_le_pow_left h1 k
    rw [one_pow] at la
    have lb := pow_pos hb0 k
    omega
  have ha3 : 3 ≤ a := by have := Nat.odd_iff.mp ha; omega
  have lower : (3:ℕ)^81 ≤ a^k :=
    (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show 81 ≤ k by omega)).trans
      (Nat.pow_le_pow_left ha3 k)
  exact (by decide : (2:ℕ)^127 < 3^81).not_ge (lower.trans upper)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem dyadic_six {a b y k : ℕ} (ha : Odd a) (hb : 0 < b) (hy : 1 < y)
    (hab : Nat.Coprime a b) (hk : 11 ≤ k)
    (hs : a^k + 2^(k-2)*b^k = y^3 ∨ a^k = y^3 + 2^(k-2)*b^k ∨
      2^(k-2)*b^k = y^3 + a^k) :
    k ≤ 135 ∧ max (a^k) (2^(k-2)*b^k) ≤ 2^133 := by
  have ha0 : 0 < a := by have := Nat.odd_iff.mp ha; omega
  let B := 2^(k-2)*b^k
  have hc : (a^k).Coprime B :=
    ((ha.coprime_two_right.pow_right _).mul_right (hab.pow_right _)).pow_left _
  have h : PrimitiveSum (a^k) (y^3) B :=
    Quartic.primitive (pow_pos ha0 k) (by unfold B; positivity) (by positivity) hc hs
  have fA := Full.pow ha0 k
  have fJ : Full 2 (y^3) := (Full.pow (show 0 < y by omega) 3).mono (by decide)
  have fB (n : ℕ) (hn : n ≤ k - 2) : Full n B := by
    intro p hp hd
    unfold B at hd ⊢
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
    rcases hp.dvd_or_dvd hd with h2 | hb'
    · exact le_trans (((Full.pow (by decide : 0 < (2:ℕ)) (k-2)).mono hn) p hp h2)
        (Nat.le_add_right ..)
    · have f : Full n (b^k) := (Full.pow hb k).mono (by omega)
      exact le_trans (f p hp hb') (Nat.le_add_left ..)

  have fa : Full 7 (a^k) := fA.mono (by omega)
  have fb := fB 7 (by omega)
  have bound : max (a^k) B ≤ 2^133 := by
    rcases le_total B (a^k) with hle | hle
    · rw [max_eq_left hle]
      exact full133 h fa fJ fb hle
    · rw [max_eq_right hle]
      exact full133 h.cba fb fJ fa hle
  refine ⟨?_,bound⟩
  by_contra! h136
  have lower : (2:ℕ)^134 ≤ B :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 134 ≤ k-2 by omega)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hb k))
  exact (by decide : (2:ℕ)^133 < 2^134).not_ge
    (lower.trans ((le_max_right _ _).trans bound))

structure SixthFull : Prop where
  direct : ∀ p x y z : ℕ, 11 ≤ p → p ≤ 113 → 1 < x → 1 < y → 1 < z →
    Nat.Coprime y z → y^6 ≤ z^p → z^p ≤ 2^113 → Eqn x y z 6 p → False
  odd : ∀ p a b y : ℕ, 11 ≤ p → p ≤ 80 → Odd a → Odd b →
    1 < y → Nat.Coprime a b → b^p < a^p → a^p ≤ 2^127 →
    (a^p + b^p = 2*y^3 ∨ a^p = 2*y^3 + b^p) → False
  dyadic : ∀ p a b y : ℕ, 11 ≤ p → p ≤ 135 → Odd a → 0 < b →
    1 < y → Nat.Coprime a b → max (a^p) (2^(p-2)*b^p) ≤ 2^133 →
    (a^p + 2^(p-2)*b^p = y^3 ∨ a^p = y^3 + 2^(p-2)*b^p ∨
      2^(p-2)*b^p = y^3 + a^p) → False

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem checks_diff (tests : SixthFull) {u v y z p : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hy : 1 < y) (hz : 1 < z)
    (hk : 11 ≤ p)
    (huv : Nat.Coprime u v) (he : v^2 + z^p = u^2)
    (hc : u = y^3 ∨ v = y^3) : False := by
  have hlt : v < u := by
    have pos : 0 < z^p := pow_pos (by omega) p
    by_contra! hle
    exact (Nat.pow_le_pow_left hle 2).not_gt (by omega)
  rcases FctQuarticProof.split_diff hu hv hz (by omega) huv he with
    ⟨a,b,hab,ha,hb,h₁,h₂,_⟩ | ⟨a,b,hab,ha,hzab,h⟩
  · have eq : a^p + b^p = 2*y^3 ∨ a^p = 2*y^3 + b^p := by omega
    have ord : b^p < a^p := by omega
    obtain ⟨lo,bd⟩ := odd_six ha hb hy hab hk eq ord
    exact tests.odd p a b y hk lo ha hb hy hab ord bd eq
  · have hb : 0 < b := by
      by_contra! hf
      have hb0 : b = 0 := by omega
      rw [hb0,mul_zero] at hzab
      omega
    have h2 : (2:ℕ)^(p-1)*b^p = 2*(2^(p-2)*b^p) := by
      rw [show p-1 = (p-2)+1 by omega, pow_succ]
      ring
    rw [h2] at h
    have eq : a^p + 2^(p-2)*b^p = y^3 ∨ a^p = y^3 + 2^(p-2)*b^p ∨
        2^(p-2)*b^p = y^3 + a^p := by omega
    obtain ⟨lo,bd⟩ := dyadic_six ha hb hy hab hk eq
    exact tests.dyadic p a b y hk lo ha hb hy hab bd eq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem six_full (tests : SixthFull) {k : ℕ} (hk : 11 ≤ k) : Cut 6 k := by
  intro x y z hx hy hz hxy hxz hyz he
  exfalso
  have yr : (y^3)^2 = y^6 := by rw [← pow_mul]
  by_cases ord : y^6 ≤ z^k
  · have h : PrimitiveSum (z^k) (x^2) (y^6) :=
      ⟨by positivity,by positivity,by positivity,hxz.symm.pow _ _,hxy.pow _ _,
        hyz.symm.pow _ _,by unfold Eqn at he; omega⟩
    have bound := full113 h ((Full.pow (show 0 < z by omega) k).mono hk)
      (Full.pow (by omega) 2) ((Full.pow (show 0 < y by omega) 6).mono (by decide)) ord
    have h113 : k ≤ 113 := by
      by_contra! hn
      have hb : (2:ℕ)^k ≤ z^k := Nat.pow_le_pow_left (show 2 ≤ z by omega) k
      exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) hn).not_ge (hb.trans bound)
    exact tests.direct k x y z hk h113 hx hy hz hyz ord bound he
  · rcases he with e | e | e
    · omega
    · exact checks_diff tests (by positivity) (by omega) hy hz hk (hxy.symm.pow_left 3)
        (by rw [yr,e]) (.inl rfl)
    · exact checks_diff tests (by omega) (by positivity) hy hz hk (hxy.pow_right 3)
        (by rw [yr,e]) (.inr rfl)

end LargePairReview

-- FiveFive
namespace LargePairReview.FiveFive

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma positive_square {a b t : ℤ} (ha : 0 < a) (hc : IsCoprime a b)
    (ht : a*b=t^2) : ∃ r : ℤ, 0 < r ∧ a=r^2 := by
  obtain ⟨r,hr⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) ht
  rcases hr with hr | hr
  · refine ⟨|r|, abs_pos.mpr ?_, by rw [sq_abs, ← hr]⟩
    intro h
    rw [h] at hr
    norm_num at hr
    omega
  · nlinarith [sq_nonneg r]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma odd_root {x : ℤ} (h : x^2 % 2 = 1) : x % 2 = 1 := by
  rw [sq, Int.mul_emod] at h
  by_contra h'
  rw [show x % 2 = 0 by omega] at h
  norm_num at h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma odd_sq {x : ℤ} (h : x % 2 = 1) : x^2 % 2 = 1 := by
  rw [sq, Int.mul_emod, h]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma cp_sum_diff {m n : ℤ} (h : IsCoprime m n) (ho : (m+n) % 2=1) :
    IsCoprime (m+n) (m-n) := by
  have h2 : IsCoprime (m+n) 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr ho)
  have h1 : IsCoprime (m+n) m := by
    simpa [add_comm] using h.symm.add_mul_left_left 1
  have hc : IsCoprime (m+n) (2*m+(m+n)*(-1)) := (h2.mul_right h1).add_mul_left_right _
  rwa [show 2*m+(m+n)*(-1)=m-n by ring] at hc

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma odd_four {a : ℤ} (ho : a % 2=1) : a^4 % 16=1 := by
  have h := FctQuarticProof.odd_sq8 ho
  obtain ⟨q,hq⟩ : 8 ∣ a^2-1 := by omega
  have e : a^4 = 16*(4*q^2+q)+1 := by
    linear_combination (a^2+1+8*q)*hq
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma odd_leg {c d h t : ℤ} (hc : 0 < c) (hd : 0 < d)
    (hh : 0 < h) (ho : h % 2=1) (hco : c % 2=1) (hdo : d % 2=0)
    (hcp : IsCoprime c d) (hpy : c^2+d^2=h^4) (hs : 2*c*d=5*t^2) : False := by
  have hc2 : IsCoprime c 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr hco)
  have hcd := hc2.mul_right hcp
  have root : ∃ e : ℤ, 0 < e ∧ c=e^2 := by
    by_cases h5 : 5 ∣ c
    · obtain ⟨w,rfl⟩ := h5
      have hw : 0 < w := by omega
      have he : w*(2*d)=t^2 := by nlinarith
      obtain ⟨e,_,ee⟩ := positive_square hw hcd.of_mul_left_right he
      have heo : e % 2=1 := odd_root (by omega)
      have hh4 := odd_four ho
      have he4 := odd_four heo
      obtain ⟨j,hj⟩ : 2 ∣ d := by omega
      rw [hj,ee] at hpy
      have hq : 25*e^4+4*(j*j)=h^4 := by linear_combination hpy
      have hj4 := Int.sq_ne_two_mod_four j
      omega
    · have hp : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      have hc5 : IsCoprime c 5 := (hp.coprime_iff_not_dvd.mpr h5).symm
      exact positive_square hc (hc5.mul_right hcd) (t := 5*t) (by linear_combination 5*hs)
  obtain ⟨e,he,ee⟩ := root
  apply Conjectures.Goldbach.Fermat1640InfiniteDescentX4MinusY4 h.toNat e.toNat d.toNat
    (by omega) (by omega) (by omega)
  have hint : (h.toNat : ℤ)^4 = (e.toNat : ℤ)^4 + (d.toNat : ℤ)^2 := by
    rw [Int.toNat_of_nonneg hh.le,Int.toNat_of_nonneg he.le,Int.toNat_of_nonneg hd.le]
    rw [ee] at hpy
    linear_combination -hpy
  exact_mod_cast hint

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem fourth_obstruction {h t H : ℤ} (hh : 0 < h) (ho : h % 2=1)
    (ht : t % 2=0) (hc : IsCoprime h (5*t)) (he : H^2+(5*t^2)^2=h^8) :
    t=0 := by
  by_contra hn
  have hct : IsCoprime h (5*t^2) := hc.of_mul_right_left.mul_right hc.of_mul_right_right.pow_right
  have hcp : IsCoprime H (5*t^2) := by
    have h' : IsCoprime (H^2+(5*t^2)*(5*t^2)) (5*t^2) := by
      rw [← sq (5*t^2), he]
      exact hct.pow_left
    have h'' := IsCoprime.of_add_mul_left_left h'
    rw [sq] at h''
    exact h''.of_mul_left_left
  have hHo : H % 2=1 := by
    have ho' : h^8 % 2=1 := by
      rw [show h^8=((h^2)^2)^2 by ring]
      exact odd_sq (odd_sq (odd_sq ho))
    have ht' : (5*t^2)^2 % 2=0 := by
      obtain ⟨k,hk⟩ : 2 ∣ t := by omega
      rw [hk,show (5*(2*k)^2)^2=2*(200*k^4) by ring]
      omega
    exact odd_root (by omega)
  have htri : PythagoreanTriple H (5*t^2) (h^4) := by
    unfold PythagoreanTriple
    linear_combination he
  obtain ⟨c,d,_,ey,ez,hcd,hpar,hc0⟩ :=
    htri.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hcp) hHo (by positivity)
  have hc' : 0 < c := by
    by_contra hh'
    rw [show c=0 by omega] at ey
    nlinarith [sq_pos_of_ne_zero hn]
  have hd : 0 < d := by nlinarith [sq_pos_of_ne_zero hn]
  have hp := Int.isCoprime_iff_gcd_eq_one.mpr hcd
  rcases hpar with ⟨hce,hdo⟩ | ⟨hco,hde⟩
  · exact odd_leg hd hc' hh ho hdo hce hp.symm (by linear_combination -ez)
      (t := t) (by linear_combination -ey)
  · exact odd_leg hc' hd hh ho hco hde hp ez.symm ey.symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma cancel_weight {b s u H a : ℤ} (hb : 0 < b) (hbo : b % 2=1)
    (hso : s % 2=1) (huo : u % 2=1) (hsu : IsCoprime s u)
    (hd5 : 5 ∣ s-u)
    (hd : 2*(s-u)*(s+u)=5*b^2*(b^2-a^2)) (he : H^2+(s-u)^4=25*b^8) :
    s=u := by
  let g : ℤ := Int.gcd b (s-u)
  obtain ⟨h,eh⟩ : g ∣ b := Int.gcd_dvd_left b (s-u)
  obtain ⟨v,ev⟩ : g ∣ s-u := Int.gcd_dvd_right b (s-u)
  have hg0 : 0 ≤ g := by unfold g; positivity
  have hg : 0 < g := by
    by_contra h'
    rw [show g=0 by omega] at eh
    simp at eh
    omega
  have hh : 0 < h := by nlinarith
  have hc : IsCoprime h v := by
    refine ⟨Int.gcdA b (s-u),Int.gcdB b (s-u),?_⟩
    apply mul_left_cancel₀ hg.ne'
    have e : g=b*Int.gcdA b (s-u)+(s-u)*Int.gcdB b (s-u) :=
      Int.gcd_eq_gcd_ab _ _
    linear_combination -e-Int.gcdA b (s-u)*eh-Int.gcdB b (s-u)*ev
  have hgcd : IsCoprime (s-u) u := by
    simpa [sub_eq_add_neg] using hsu.add_mul_left_left (-1)
  have hb2 : IsCoprime b 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr hbo)
  rw [eh] at hb2
  have h5u : IsCoprime 5 u := hgcd.of_isCoprime_of_dvd_left hd5
  have hgu : IsCoprime g u := hgcd.of_isCoprime_of_dvd_left ⟨v,ev⟩
  have h52 : IsCoprime (5:ℤ) 2 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  have hg2 : IsCoprime g 2 := hb2.of_mul_left_left
  have h5s : IsCoprime 5 (s+u) := by
    obtain ⟨l,el⟩ := hd5
    rw [show s+u=2*u+5*l by omega]
    exact (h52.mul_right h5u).add_mul_left_right _
  have hgs : IsCoprime g (s+u) := by
    rw [show s+u=2*u+g*v by omega]
    exact (hg2.mul_right hgu).add_mul_left_right _
  have hdiv : 5*g^2 ∣ s-u := by
    have hcp : IsCoprime (5*g^2) (2*(s+u)) :=
      (h52.mul_left hg2.pow_left).mul_right (h5s.mul_left hgs.pow_left)
    apply hcp.dvd_of_dvd_mul_left
    refine ⟨h^2*(b^2-a^2),?_⟩
    calc
      _ = 5*b^2*(b^2-a^2) := by linear_combination hd
      _ = _ := by rw [eh]; ring
  obtain ⟨t,et⟩ := hdiv
  have heq : v=g*(5*t) := by
    apply mul_left_cancel₀ hg.ne'
    linear_combination et-ev
  rw [heq] at hc
  have hho : h % 2=1 := Int.odd_iff.mp (Int.isCoprime_two_right.mp hb2.of_mul_left_right)
  have hgo : g % 2=1 := Int.odd_iff.mp (Int.isCoprime_two_right.mp hg2)
  have hto : t % 2=0 := by
    have et' : (5*g^2*t) % 2=0 := by omega
    rw [Int.mul_emod, Int.mul_emod 5, odd_sq hgo] at et'
    norm_num at et'
    omega
  have hp : H^2=(5*g^4)^2*(h^8-(5*t^2)^2) := by
    rw [et,eh] at he
    linear_combination he
  obtain ⟨H',eH⟩ : 5*g^4 ∣ H := by
    rw [← Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)]
    exact ⟨_,hp⟩
  have hpy : H'^2+(5*t^2)^2=h^8 := by
    rw [eH,mul_pow] at hp
    have hne : (5*g^4)^2 ≠ 0 := by positivity
    have hh' := mul_left_cancel₀ hne hp
    linarith
  have ht := fourth_obstruction hh hho hto hc.of_mul_right_right hpy
  rw [ht] at et
  simp at et
  exact sub_eq_zero.mp et

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem simultaneous {a b r u : ℤ} (hb : 0 < b) (hbo : b % 2=1)
    (hro : r % 2=1) (huo : u % 2=1) (hru : IsCoprime r u)
    (hr : 4*r^2=5*b^4-a^4) (hu : 4*u^2=10*a^2*b^2-a^4-5*b^4) :
    r^2=u^2 := by
  have hd : 2*(r-u)*(r+u)=5*b^2*(b^2-a^2) := by
    have h : 2*(2*(r-u)*(r+u))=2*(5*b^2*(b^2-a^2)) := by linear_combination hr-hu
    linarith
  have h5 : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have h5' : 5 ∣ (r-u)*(r+u) := by
    have h52 : IsCoprime (5:ℤ) 2 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
    apply h52.dvd_of_dvd_mul_left
    rw [← mul_assoc,hd]
    exact ⟨b^2*(b^2-a^2),by ring⟩
  obtain ⟨s,hso,hsu,es,hs5⟩ :
      ∃ s : ℤ, s % 2=1 ∧ IsCoprime s u ∧ s^2=r^2 ∧ 5 ∣ s-u := by
    rcases h5.dvd_or_dvd h5' with h | h
    · exact ⟨r,hro,hru,rfl,h⟩
    · exact ⟨-r,by omega,hru.neg_left,by ring,by simpa [sub_eq_add_neg,add_comm] using dvd_neg.mpr h⟩
  have hs : 4*s^2=5*b^4-a^4 := by rw [es,hr]
  have hd' : 2*(s-u)*(s+u)=5*b^2*(b^2-a^2) := by
    linear_combination hd+2*es
  let H := a^2*u+s*(5*b^2-a^2)
  have he : H^2+(s-u)^4=25*b^8 := by
    have hA : a^4+(2*s)^2=5*b^4 := by linear_combination hs
    have hB : 4*u^2+(5*b^2-a^2)^2=20*b^4 := by linear_combination hu
    have hC : a^2*(5*b^2-a^2)-4*s*u=2*(s-u)^2 := by
      have e : 2*(a^2*(5*b^2-a^2)-4*s*u)=2*(2*(s-u)^2) := by
        linear_combination -hs-hu
      linarith
    have ht : 4*(H^2+(s-u)^4)=4*(25*b^8) := by
      dsimp [H]
      linear_combination (4*u^2+(5*b^2-a^2)^2)*hA + 5*b^4*hB -
        (a^2*(5*b^2-a^2)-4*s*u+2*(s-u)^2)*hC
    linarith
  rw [← es, cancel_weight hb hbo hso huo hsu hs5 hd' he]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma fourth_mod (z : ℤ) : z^4 % 8=0 ∨ z^4 % 8=1 := by
  by_cases he : 2 ∣ z
  · obtain ⟨k,rfl⟩ := he
    left
    rw [show (2*k)^4=8*(2*k^4) by ring]
    omega
  · have ho := odd_four (show z % 2=1 by omega)
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma extract_fourth {A B v : ℤ} (hc : IsCoprime A B)
    (he : A*B=v^4) (ho : A % 8=1) : ∃ a : ℤ, 0 < a ∧ a % 2=1 ∧ A=a^4 := by
  obtain ⟨a,ha⟩ := exists_associated_pow_of_mul_eq_pow' hc he
  rcases Int.associated_iff.mp ha.symm with e|e
  · have h1 : a % 2=1 := by
      apply odd_root
      apply odd_root
      rw [show (a^2)^2=a^4 by ring]
      omega
    refine ⟨|a|,abs_pos.mpr (by omega),by rw [abs_eq_max_neg]; omega,?_⟩
    rw [show |a|^4=(|a|^2)^2 by ring, sq_abs,e]
    ring
  · have h := fourth_mod a
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma split_odd {A B r v : ℤ} (hr : IsCoprime r 5) (hrv : IsCoprime r v)
    (h1 : A-B=4*r^2) (h2 : A*B=5*v^4) (hao : A % 8=5) (hbo : B % 8=1) :
    ∃ a b : ℤ, 0 < b ∧ b % 2=1 ∧ A=5*b^4 ∧ B=a^4 ∧ v^2=a^2*b^2 := by
  have hcp : IsCoprime r (A*B) := by
    rw [h2]
    exact hr.mul_right hrv.pow_right
  have ha2 : IsCoprime 2 A := Int.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have hca : IsCoprime (4*r^2) A := by
    rw [show (4:ℤ)=2*2 by norm_num]
    exact (ha2.mul_left ha2).mul_left hcp.of_mul_right_left.pow_left
  have hab : IsCoprime A B := by
    have hc : IsCoprime (4*r^2+A*(-1)) A := hca.add_mul_left_left _
    rw [show 4*r^2+A*(-1) = -B by linarith] at hc
    simpa using hc.symm.neg_right
  have h5a : 5 ∣ A := by
    by_contra hn
    have h5 : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have hh : IsCoprime A (5^3*B) :=
      ((h5.coprime_iff_not_dvd.mpr hn).symm.pow_right).mul_right hab
    have ee : A*(5^3*B)=(5*v)^4 := by linear_combination 125*h2
    obtain ⟨w,hw⟩ := exists_associated_pow_of_mul_eq_pow' hh ee
    have hv := fourth_mod w
    rcases Int.associated_iff.mp hw.symm with e|e <;> omega
  obtain ⟨C,eC⟩ := h5a
  have hC : C % 8=1 := by omega
  have hCB : IsCoprime C B := by rw [eC] at hab; exact hab.of_mul_left_right
  have e : C*B=v^4 := by rw [eC] at h2; nlinarith
  obtain ⟨b,hb,hbo',eb⟩ := extract_fourth hCB e hC
  obtain ⟨a,_,_,ea⟩ := extract_fourth hCB.symm ((mul_comm _ _).trans e) hbo
  refine ⟨a,b,hb,hbo',by rw [eC,eb],ea,?_⟩
  have hh : (a^2*b^2)^2=(v^2)^2 := by rw [eb,ea] at e; linear_combination e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with heq|heq
  · exact heq.symm
  · linarith only [heq,sq_nonneg v,show 0 ≤ a^2*b^2 by positivity]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem odd_branch {r u v : ℤ} (hro : r % 2=1) (huo : u % 2=1) (hvo : v % 2=1)
    (hr5 : IsCoprime r 5) (hru : IsCoprime r u) (hrv : IsCoprime r v)
    (he : r^4=u^4-5*u^2*v^2+5*v^4) :
    r^4=(u*v)^2 := by
  let A := 2*r^2-2*u^2+5*v^2
  let B := -2*r^2-2*u^2+5*v^2
  have hr8 := FctQuarticProof.odd_sq8 hro
  have hu8 := FctQuarticProof.odd_sq8 huo
  have hv8 := FctQuarticProof.odd_sq8 hvo
  have h1 : A-B=4*r^2 := by dsimp [A,B]; ring
  have h2 : A*B=5*v^4 := by dsimp [A,B]; linear_combination -4*he
  obtain ⟨a,b,hb,hbo,ea,eb,ev⟩ :=
    split_odd hr5 hrv h1 h2 (by dsimp [A]; omega) (by dsimp [B]; omega)
  dsimp [A] at ea
  dsimp [B] at eb
  have hu : r^2=u^2 := simultaneous hb hbo hro huo hru (a:=a)
    (by linear_combination ea-eb) (by linear_combination -ea-eb+10*ev)
  have huv : 5*v^2*(u^2-v^2)=0 := by linear_combination he-(r^2+u^2)*hu
  have hv : u^2=v^2 := sub_eq_zero.mp ((mul_eq_zero.mp huv).resolve_left
    (by have hn : v ≠ 0 := by omega
        positivity))
  rw [show r^4=(r^2)^2 by ring,hu,mul_pow,← hv,sq (u^2)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem untwisted_odd {m n r t : ℤ} (hm : m=r^2) (hc : IsCoprime m n)
    (h5 : IsCoprime 5 m) (hn : n ≠ 0) (hmo : m % 2=1) (hno : n % 2=1)
    (he : t^2=m^4+10*m^2*n^2+5*n^4) : m^2=n^2 := by
  obtain ⟨u,v,hnuv,hs⟩ := FctQuarticProof.OddFive.thirdSplit hc h5 hn he
  have huv : (u*v) % 2=1 := odd_root (by rw [← hnuv]; exact odd_sq hno)
  have hc2 : IsCoprime (u*v) 2 := Int.isCoprime_two_right.mpr (Int.odd_iff.mpr huv)
  have huo := Int.odd_iff.mp (Int.isCoprime_two_right.mp hc2.of_mul_left_left)
  have hvo := Int.odd_iff.mp (Int.isCoprime_two_right.mp hc2.of_mul_left_right)
  have hcp : IsCoprime m (n^2) := hc.pow_right
  rw [hm,hnuv,IsCoprime.pow_left_iff (by decide : 0 < 2),
      IsCoprime.pow_right_iff (by decide : 0 < 2)] at hcp
  have hr5 : IsCoprime r 5 := by rw [hm,sq] at h5; exact h5.of_mul_right_left.symm
  rw [hm,hnuv] at hs
  have h := odd_branch (odd_root (by rw [← hm]; exact hmo)) huo hvo hr5
    hcp.of_mul_right_left hcp.of_mul_right_right (by linear_combination hs)
  rw [hm,hnuv]
  linear_combination h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private def F (m n : ℤ) : ℤ := m^4+10*m^2*n^2+5*n^4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma select_square {d m n Y : ℤ} (hd : 0 < d) (hm : 0 < m)
    (hc : IsCoprime m n) (hdF : IsCoprime d (F m n)) (he : d*m*F m n=Y^2) :
    ∃ r t : ℤ, d*m=r^2 ∧ t^2=F m n ∧ IsCoprime 5 m := by
  have h5 : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  by_cases h5m : 5 ∣ m
  · obtain ⟨w,rfl⟩ := h5m
    let G := n^4+50*n^2*w^2+125*w^4
    have eG : F (5*w) n=5*G := by unfold F G; ring
    rw [eG] at hdF he
    have hw : 0 < w := by omega
    have hG : 0 < G := by unfold G; positivity
    have hwG : IsCoprime w G := by
      have hh : IsCoprime w (n^4+w*(50*n^2*w+125*w^3)) :=
        hc.of_mul_left_right.pow_right.add_mul_left_right _
      convert hh using 1
      unfold G
      ring
    obtain ⟨z,ez⟩ : 5 ∣ Y := h5.dvd_of_dvd_pow (n:=2) (by
      rw [← he]
      exact ⟨d*w*(5*G),by ring⟩)
    rw [ez] at he
    have hred : G*(d*w)=z^2 := by nlinarith
    have hGD : IsCoprime G (d*w) := (hdF.of_mul_right_right.mul_left hwG).symm
    obtain ⟨t,_,et⟩ := positive_square hG hGD hred
    exact (FctQuarticProof.OddFive.noTwist n w t hc.of_mul_left_right.symm
      hc.of_mul_left_left hw.ne' et.symm).elim
  · have h5c := h5.coprime_iff_not_dvd.mpr h5m
    have hmF : IsCoprime m (F m n) := by
      have hh : IsCoprime m (5*n^4 + (m^3+10*m*n^2)*m) :=
        (h5c.symm.mul_right hc.pow_right).add_mul_right_right _
      convert hh using 1
      unfold F
      ring
    have hp := hdF.mul_left hmF
    have hF : 0 < F m n := by unfold F; positivity
    obtain ⟨r,_,er⟩ := positive_square (mul_pos hd hm) hp he
    obtain ⟨t,_,et⟩ := positive_square hF hp.symm ((mul_comm _ _).trans he)
    exact ⟨r,t,er,et.symm,h5c⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma even_sum {m n X : ℤ} (hm : 0 < m) (hco : IsCoprime m n)
    (hpar : (m+n) % 2=1) (he : 2*m*F m n=X^2) : False := by
  have h2 : IsCoprime 2 (F m n) := by
    apply Int.isCoprime_two_left.mpr
    apply Int.odd_iff.mpr
    have emod (z : ℤ) : z^4 % 2 = z % 2 := by
      by_cases he : 2 ∣ z
      · obtain ⟨k,rfl⟩ := he
        rw [show (2*k)^4=2*(8*k^4) by ring]
        omega
      · have h := odd_four (show z % 2=1 by omega)
        omega
    have hm' := emod m
    have hn' := emod n
    unfold F
    rw [mul_assoc 10]
    omega
  obtain ⟨r,t,er,et,_⟩ := select_square (by decide : (0:ℤ)<2) hm hco h2 he
  obtain ⟨w,ew⟩ : 2 ∣ r := Int.prime_two.dvd_of_dvd_pow (n:=2) (by omega)
  have em : m=2*w^2 := by rw [ew] at er; nlinarith
  have hno : n % 2=1 := by omega
  have hn4 := odd_four hno
  have ht8 := FctQuarticProof.sq8 t
  unfold F at et
  rw [em] at et
  have ht : t^2=8*(2*w^8+5*w^4*n^2)+5*n^4 := by linear_combination et
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem signed_fifth {U V X : ℤ} (hU : U ≠ 0) (hV : V ≠ 0) (hX : X ≠ 0)
    (hc : IsCoprime U V) (he : U^5+V^5=X^2) : False := by
  have hi : (U+V)*F (U+V) (U-V)=(4*X)^2 := by
    unfold F
    linear_combination 16*he
  have hm : 0 < U+V := by
    by_contra! h
    have hF : 0 ≤ F (U+V) (U-V) := by unfold F; positivity
    have hle := mul_nonpos_of_nonpos_of_nonneg h hF
    rw [hi] at hle
    exact (not_lt.mpr hle) (sq_pos_of_ne_zero (by positivity))
  by_cases h : (U+V) % 2=1
  · have hn : (U-V) % 2=1 := by omega
    have hcp := cp_sum_diff hc h
    obtain ⟨r,t,er,et,h5⟩ := select_square (by decide : (0:ℤ)<1) hm hcp
      isCoprime_one_left (Y:=4*X) (by simpa using hi)
    rw [one_mul] at er
    have hz := untwisted_odd er hcp h5 (by omega) h hn et
    have heq : U*V=0 := by nlinarith
    exact (mul_ne_zero hU hV) heq
  · obtain ⟨m,em⟩ : 2 ∣ U+V := by omega
    obtain ⟨n,en⟩ : 2 ∣ U-V := by omega
    have eU : U=m+n := by omega
    have eV : V=m-n := by omega
    have hco : IsCoprime m n := by
      obtain ⟨a,b,hab⟩ := hc
      rw [eU,eV] at hab
      exact ⟨a+b,a-b,by linear_combination hab⟩
    have hpar : (m+n) % 2=1 := by
      by_contra h'
      have hU' : 2 ∣ U := by omega
      have hV' : 2 ∣ V := by omega
      exact Int.prime_two.not_isUnit ((hc.of_isCoprime_of_dvd_left hU').isUnit_of_dvd hV')
    apply even_sum (m:=m) (n:=n) (X:=X) (by omega) hco hpar
    rw [eU,eV] at he
    unfold F
    linear_combination he

end LargePairReview.FiveFive

namespace LargePairReview.FiveFive

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem fifth_nat {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (hc : Nat.Coprime y z)
    (he : x^2+y^5=z^5 ∨ x^2+z^5=y^5 ∨ y^5+z^5=x^2) : False := by
  have hY : (y:ℤ) ≠ 0 := by omega
  have hZ : (z:ℤ) ≠ 0 := by omega
  have hX : (x:ℤ) ≠ 0 := by omega
  have hcp : IsCoprime (y:ℤ) (z:ℤ) := by simpa [Int.isCoprime_iff_nat_coprime] using hc
  rcases he with h | h | h
  · have e : (x:ℤ)^2 + (y:ℤ)^5 = (z:ℤ)^5 := by exact_mod_cast h
    exact signed_fifth hZ (neg_ne_zero.mpr hY) hX hcp.symm.neg_right
      (by linear_combination -e)
  · have e : (x:ℤ)^2 + (z:ℤ)^5 = (y:ℤ)^5 := by exact_mod_cast h
    exact signed_fifth hY (neg_ne_zero.mpr hZ) hX hcp.neg_right
      (by linear_combination -e)
  · exact signed_fifth hY hZ hX hcp (by exact_mod_cast h)

end LargePairReview.FiveFive

-- OrderGlobal
noncomputable section
namespace Quartic.OrderFive
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape DegreeSix
open OrderTriple

variable {A J C : ℕ} {X Y : ℤ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma hex_mark {K : Type*} [Field K] [CharZero K] {ω x y a b u : K}
    (hω : hex.Root ω) (hC : 0 < C) (hd : Y-X=C)
    (hn : ¬ IsSquare (-4*(X:ℚ)/(3*C)))
    (hx : x^2=X) (hy : y^2=Y) (ha : a^2=y+x) (hb : b^2=y-x)
    (hu : u^3=a/b) :
    Nonrational ω u ∧ Quadratic.Found (Quadratic.slope ω u) := by
  have hC' : (C:K) ≠ 0 := by exact_mod_cast hC.ne'
  have hab : (a*b)^2=(C:K) := by
    rw [mul_pow,ha,hb,← sq_sub_sq,hy,hx,← Int.cast_sub,hd]
    simp
  have hne : a*b ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at hab; exact hC' hab.symm
  have hna := left_ne_zero_of_mul hne
  have hnb := right_ne_zero_of_mul hne
  have huv : u^3*b=a := (eq_div_iff hnb).mp hu
  have hzero : u^3 ≠ 0 := by rw [hu]; exact div_ne_zero hna hnb
  have ident (ρ q : K) (hρ : ρ^2 = -3) (he : (u^3)^2-1=ρ*q*u^3) :
      q^2=((-4*(X:ℚ)/(3*C):ℚ):K) := by
    have hh : 2*x=ρ*q*(a*b) := by
      calc
        2*x = a^2-b^2 := by rw [ha,hb]; ring
        _ = ((u^3)^2-1)*b^2 := by rw [← huv]; ring
        _ = _ := by rw [he,← huv]; ring
    have hsq := congrArg (fun z : K => z^2) hh
    change (2*x)^2 = (ρ*q*(a*b))^2 at hsq
    rw [mul_pow 2,hx,mul_pow (ρ*q),hab,mul_pow,hρ] at hsq
    push_cast
    rw [eq_div_iff (mul_ne_zero (by norm_num) hC')]
    linear_combination hsq
  have hav : Avoid (u^3) := by
    intro ρ hρ q he
    apply hn
    refine ⟨q,?_⟩
    apply Rat.cast_injective (α:=K)
    rw [Rat.cast_mul,← sq]
    exact (ident ρ q hρ he).symm
  obtain ⟨hρ,he⟩ := Quadratic.key hω hzero hav
  exact ⟨avoid_mark hω hav,none,-4*(X:ℚ)/(3*C),hn,ident _ _ hρ he⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def LocalPairWith (A J C : ℕ) (G : Nat.Primes → ℝ) : Prop :=
  ∀ {X Y : ℤ}, X.natAbs=A → Y.natAbs=J → Y-X=C →
    ∀ (p : Nat.Primes) {ω x y a b : PadicAlgCl p.val}, hex.Root ω →
      x^2=X → y^2=Y → a^2=y+x → b^2=y-x →
      ∃ f g : ℝ, OrderTriple.Local .X ω a b f ∧ OrderTriple.Local .X ω (-a) b g ∧
        2*G p ≤ f+g

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def gain (A : ℕ) (p : Nat.Primes) : ℝ :=
  0.0925*(A.factorization p.val:ℝ) - 0.315*w p - 0.14*Hex.w3 p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def LocalPair (A J C : ℕ) : Prop := LocalPairWith A J C (gain A)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma spectral : OrderTriple.Comparison .X :=
  OrderTriple.Completion.Suffices.comparison (OrderTriple.Realization.suffices_bound .X)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma cubic_cap {u v M C δ t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : ((u^3+v^3)/2)^2=M) (hp : (u*v)^3=C)
    (hδ : 0 ≤ δ) (ht : 0 < t) (hrel : C ≤ δ^3*M) (htc : 2+3*δ*t ≤ t^3) :
    log (u+v) ≤ log M/6 + log t := by
  have hS : 0 < (u^3+v^3)/2 := by positivity
  have hcap : (u+v)^3 ≤ t^3*((u^3+v^3)/2) := by
    by_contra! hlo
    have h6 : t^6*M ≤ (u+v)^6 := by
      rw [← hs]
      convert (pow_le_pow_left₀ (by positivity) hlo.le 2) using 1 <;> ring
    have hx : t^2*(u*v) ≤ δ*(u+v)^2 := by
      by_contra! hbad
      have hbad3 := pow_lt_pow_left₀ hbad (by positivity) (by decide : (3:ℕ) ≠ 0)
      apply hbad3.not_ge
      calc
        _ = t^6*C := by rw [←hp]; ring
        _ ≤ t^6*(δ^3*M) := mul_le_mul_of_nonneg_left hrel (by positivity)
        _ = δ^3*(t^6*M) := by ring
        _ ≤ δ^3*(u+v)^6 := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by ring
    have h1 := mul_le_mul_of_nonneg_right hx (show 0 ≤ 3*t*(u+v) by positivity)
    have h2 := mul_le_mul_of_nonneg_right htc (show 0 ≤ (u+v)^3 by positivity)
    exact hlo.not_ge (by linear_combination h1/2+h2/2)
  have hlog := log_le_log (by positivity) hcap
  have hlog' := congrArg Real.log hs
  rw [log_pow,log_mul (by positivity) hS.ne',log_pow] at hlog
  rw [log_pow] at hlog'
  push_cast at hlog hlog'
  linarith only [hlog,hlog']

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma exact_arch {δ t : ℝ} (h : PrimitiveSum A J C) (hδ : 0 ≤ δ)
    (ht : 0 < t) (hrel : (C:ℝ) ≤ δ^3*(max A (max J C) : ℕ)) (htc : 2+3*δ*t ≤ t^3)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    {a b x y : ℂ} (hx : x^2 = X) (hy : y^2 = Y) (ha : a^2=y+x) (hb : b^2=y-x) :
    log (‖a‖ ^ ((2:ℝ)/hex.n) + ‖b‖ ^ ((2:ℝ)/hex.n)) ≤ logHt A J C/6 + log t := by
  have hpx : ‖x‖^2 = A := by rw [← norm_pow,hx,← hX]; simp
  have hpy : ‖y‖^2 = J := by rw [← norm_pow,hy,← hY]; simp
  have hp : ‖y+x‖ * ‖y-x‖ = C := by
    rw [← norm_mul,← sq_sub_sq,hy,hx,← Int.cast_sub,hd]; simp
  have hpos : 0 < ‖a‖ := by
    have he : 0 < ‖y+x‖ := pos_of_mul_pos_left (by rw [hp]; exact_mod_cast h.c_pos) (norm_nonneg _)
    rw [←ha,norm_pow] at he
    exact lt_of_le_of_ne (norm_nonneg _) (by intro h0; rw [← h0] at he; norm_num at he)
  have hh : ((‖a‖^2+‖b‖^2)/2)^2 = (max A (max J C) : ℕ) := by
    rw [← norm_pow,← norm_pow,ha,hb]
    have he : (A:ℝ)+J+C = 2*(max A (max J C) : ℕ) := by
      exact_mod_cast (by have := h.eqn; omega : A+J+C = 2*max A (max J C))
    have hl := parallelogram_law_with_norm ℂ y x
    rw [hpx,hpy] at hl
    linear_combination hl/4 + hp/2 + he/2
  have hpab : ‖a‖^2 * ‖b‖^2 = C := by rw [←norm_pow,←norm_pow,ha,hb]; exact hp
  have hpos' : 0 < ‖b‖ := by
    have hterm : 0 < ‖b‖^2 := pos_of_mul_pos_right
      (by rw [hpab]; exact_mod_cast h.c_pos) (sq_nonneg _)
    exact lt_of_le_of_ne (norm_nonneg _) (by intro h0; rw [←h0] at hterm; norm_num at hterm)
  have cube (z : ℂ) : (‖z‖ ^ ((2:ℝ)/hex.n))^3 = ‖z‖^2 := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _)]
    rw [show ((2:ℝ) / hex.n) * ((3:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num [Shape.n]]
    exact Real.rpow_natCast _ _
  exact cubic_cap (Real.rpow_pos_of_pos hpos _) (Real.rpow_pos_of_pos hpos' _)
    (by rw [cube,cube]; exact hh) (by rw [mul_pow,cube,cube]; exact hpab) hδ ht hrel htc

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem global_with_cap {D : ℝ} {G : Nat.Primes → ℝ} {L : ℝ} (hl : LocalPairWith A J C G)
    (hG : HasPrimeSum G L) (h : PrimitiveSum A J C)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    (hn : ¬ IsSquare (-4*(X:ℚ)/(3*C)))
    (arch : ∀ {x y a b : ℂ}, x^2=X → y^2=Y → a^2=y+x → b^2=y-x →
      log (‖a‖ ^ ((2:ℝ)/hex.n) + ‖b‖ ^ ((2:ℝ)/hex.n)) ≤ logHt A J C/6+D) :
    L ≤ logHt A J C / 12 + D / 2 + log 3 / 4 + OrderTriple.phiX := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (by decide : 0 < 2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (by decide : 0 < 2)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (y+x) (by decide : 0 < 2)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (y-x) (by decide : 0 < 2)
  obtain ⟨ω,hω⟩ := hex.exists_root Qbar
  have hab : (a*b)^2=(C:Qbar) := by
    rw [mul_pow,ha,hb,← sq_sub_sq,hy,hx,← Int.cast_sub,hd]
    simp
  have hne : a*b ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide)] at hab
    exact (show (C:Qbar) ≠ 0 by exact_mod_cast h.c_pos.ne') hab.symm
  have hna := left_ne_zero_of_mul hne
  have hnb := right_ne_zero_of_mul hne
  rw [← hG.eq]
  refine spectral ω (Quartic.sign a) (fun _ => b) (logHt A J C/12+D/2) G hω
    (fun i => ⟨by cases i <;> simp [Quartic.sign,hna],hnb⟩) ?_ hG.fin ?_ ?_
  · intro i u hu
    exact hex_mark hω h.c_pos hd hn hx hy
      (a:=Quartic.sign a i) (by cases i <;> simp [Quartic.sign,ha]) hb hu
  · intro σ
    have he := arch (x:=σ x) (y:=σ y) (a:=σ a) (b:=σ b)
      (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
      (by rw [← map_pow,ha,map_add]) (by rw [← map_pow,hb,map_sub])
    rw [show (hex.n:ℝ)=3 by norm_num [Shape.n]] at he
    simp only [Fintype.sum_bool,Fintype.card_bool,Quartic.sign,ite_true,Bool.false_eq_true,
      ite_false,map_neg,OrderTriple.termInfinity,norm_neg,Nat.cast_ofNat]
    linarith only [he]
  · intro p σ
    obtain ⟨f,g,hf,hg,ht⟩ := hl hX hY hd p (x:=σ x) (y:=σ y) (a:=σ a) (b:=σ b)
      (hω.map σ) (by rw [← map_pow,hx,map_intCast]) (by rw [← map_pow,hy,map_intCast])
      (by rw [← map_pow,ha,map_add]) (by rw [← map_pow,hb,map_sub])
    refine ⟨fun i => if i then f else g,?_,?_⟩
    · intro i
      cases i
      · simpa [Quartic.sign] using hg
      · exact hf
    · simp only [Fintype.sum_bool,Fintype.card_bool,ite_true,Bool.false_eq_true,
        ite_false,Nat.cast_ofNat]
      linarith only [ht]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem global_of_local {G : Nat.Primes → ℝ} {L : ℝ} (hl : LocalPairWith A J C G)
    (hG : HasPrimeSum G L) (h : PrimitiveSum A J C)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    (hn : ¬ IsSquare (-4*(X:ℚ)/(3*C))) :
    L ≤ logHt A J C / 12 + log 2 / 2 + log 3 / 4 + OrderTriple.phiX := by
  refine global_with_cap hl hG h hX hY hd hn ?_
  intro x y a b hx hy ha hb
  rw [add_comm (logHt A J C / 6)]
  exact Hex.arch_bound h hX hY hd hx hy ha hb

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma gain_sum (A : ℕ) :
    HasPrimeSum (gain A) (0.0925*log A-0.315*log 2-0.14*log 3) :=
  (((HasPrimeSum.factorization A).const_mul 0.0925).sub
    (HasPrimeSum.two.const_mul 0.315)).sub (HasPrimeSum.three.const_mul 0.14)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem regular_log (hl : LocalPair A J C) (h : PrimitiveSum A J C)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    (hn : ¬ IsSquare (-4*(X:ℚ)/(3*C))) :
    0.0925*log A < logHt A J C/12 + 0.815*log 2 + 0.39*log 3 - 0.31891 := by
  have hf := global_of_local hl (gain_sum A) h hX hY hd hn
  linarith only [hf, OrderTriple.phiX_lt]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem regular_bound (hl : LocalPair A J C) (h : PrimitiveSum A J C)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    (hn : ¬ IsSquare (-4*(X:ℚ)/(3*C))) (hc : C ≤ A) :
    max A (max J C) < 2^117 := by
  have hg : logHt A J C ≤ log A + log 2 := by
    rw [←log_mul (by have := h.a_pos; positivity) (by norm_num)]
    apply log_le_log
    · exact_mod_cast lt_of_lt_of_le h.a_pos (le_max_left A (max J C))
    exact_mod_cast (show max A (max J C) ≤ A*2 by have := h.b_le; omega)
  have hi := regular_log hl h hX hY hd hn
  by_contra! hh
  have hM : (2:ℝ)^117 ≤ (max A (max J C) : ℕ) := by exact_mod_cast hh
  have ho := log_le_log (by positivity) hM
  rw [log_pow] at ho
  rw [show ((117:ℕ):ℝ)=117 by norm_num] at ho
  change (117:ℝ)*log 2 ≤ logHt A J C at ho
  linarith only [hi,hg,ho,log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma square_left {a b : ℕ} (hc : a.Coprime b) (hs : IsSquare (a*b)) : IsSquare a := by
  obtain ⟨r,hr⟩ := hs
  rw [← sq] at hr
  have hi : IsUnit (gcd a b) := by
    change IsUnit (Nat.gcd a b)
    rw [hc.gcd_eq_one]
    exact isUnit_one
  obtain ⟨s,es⟩ := exists_eq_pow_of_mul_eq_pow hi hr
  exact ⟨s,by rw [es,sq]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma bad_product (h : PrimitiveSum A J C) (hX : X.natAbs=A)
    (hb : IsSquare (-4*(X:ℚ)/(3*C))) :
    X=-(A:ℤ) ∧ IsSquare (3*A*C) := by
  have hC := h.c_pos
  obtain ⟨q,hq⟩ := hb
  have hxn : X ≤ 0 := by
    by_contra! hp
    have ht : -4*(X:ℚ)/(3*C) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast hp))
        (by positivity)
    rw [hq] at ht
    exact (not_lt.mpr (mul_self_nonneg q)) ht
  have ex : X=-(A:ℤ) := by omega
  refine ⟨ex,Rat.isSquare_natCast_iff.mp ?_⟩
  refine ⟨3*(C:ℚ)*q/2,?_⟩
  rw [ex] at hq
  push_cast at hq ⊢
  rw [div_eq_iff (by positivity : (3:ℚ)*C ≠ 0)] at hq
  linear_combination (3*(C:ℚ)/4)*hq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma bad_split (h : PrimitiveSum A J C) (hX : X.natAbs=A)
    (hb : IsSquare (-4*(X:ℚ)/(3*C))) :
    X=-(A:ℤ) ∧ (IsSquare A ∨ (3 ∣ A ∧ IsSquare C)) := by
  obtain ⟨ex,hs⟩ := bad_product h hX hb
  refine ⟨ex,?_⟩
  by_cases ha : 3 ∣ A
  · have hc : ¬ 3 ∣ C := by
      intro hd
      have hh := Nat.dvd_gcd ha hd
      rw [h.ac.gcd_eq_one] at hh
      exact (by decide : ¬ 3 ∣ (1:ℕ)) hh
    have hc3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hc).symm
    exact .inr ⟨ha,square_left (hc3.mul_right h.ac.symm) (by rwa [mul_comm C])⟩
  · have ha3 := (Nat.prime_three.coprime_iff_not_dvd.mpr ha).symm
    exact .inl (square_left (ha3.mul_right h.ac)
      (by rw [show A*(3*C)=3*A*C by ring]; exact hs))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma square_mod3 {a : ℕ} (ha : IsSquare a) : a % 3=0 ∨ a % 3=1 := by
  obtain ⟨r,rfl⟩ := ha
  rw [Nat.mul_mod]
  have h := Nat.mod_lt r (by decide : 0 < 3)
  interval_cases r % 3 <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma dominant_bad (h : PrimitiveSum A J C) (hj : IsSquare J) (hc : C ≤ A)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    (hb : IsSquare (-4*(X:ℚ)/(3*C))) : A=J+C ∧ IsSquare A := by
  obtain ⟨ex,hs⟩ := bad_split h hX hb
  have e : A=J+C := by omega
  refine ⟨e,?_⟩
  rcases hs with hs|⟨ha,hs⟩
  · exact hs
  have hj3 := square_mod3 hj
  have hc3 := square_mod3 hs
  have hh := Nat.dvd_gcd ha (show 3 ∣ C by omega)
  rw [h.ac.gcd_eq_one] at hh
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma full_ten_of_odd {y k : ℕ} (hy : 0 < y) (hk : 5 ≤ k) (ho : Odd k)
    (hs : IsSquare (y^k)) : Full 10 (y^k) := by
  have hyq : IsSquare (y:ℚ) := by
    obtain ⟨z,hz⟩ := hs
    obtain ⟨m,em⟩ := ho
    refine ⟨(z:ℚ)/(y:ℚ)^m,?_⟩
    rw [← sq,div_pow,eq_div_iff (by positivity),← pow_mul]
    have hr : (y:ℚ)^k=(z:ℚ)^2 := by exact_mod_cast (show y^k=z^2 by rw [hz,sq])
    rw [← hr,em,show m*2=2*m by ring,pow_succ]
    ring
  obtain ⟨r,er⟩ := Rat.isSquare_natCast_iff.mp hyq
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro h0; rw [h0] at er; simp at er; omega)
  rw [er,← sq,← pow_mul]
  exact (Full.pow hr (2*k)).mono (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma rate_ten : Rate 10 0.28378 := by
  apply rate_aux (d:=4/5) (s:=0.72299) (l:=0.41213) (v:=0.97979) <;> norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma exceptional_bound (h : PrimitiveSum A J C) (fa : Full 10 A)
    (hj : Full 2 J) (fc : Full 4 C) (e : A=J+C) :
    max A (max J C) < 2^117 := by
  have data : Conditions 10 0.28378 0 A J C :=
    ⟨h,rate_ten,fc,fa.mono (by decide),le_rfl,
      fun p hp => .inl (fa _ p.property hp),fun p hp => .inl (hj _ p.property hp)⟩
  have hm : max A (max J C)=A := max_eq_left (by omega)
  have lg : logHt A J C ≤ log A := by rw [logHt,hm]
  have bd : A ≤ 2^116 := by
    apply get_bound data (by norm_num) _ lg <;> push_cast <;> linarith [log_two_gt_d9]
  rw [hm]
  exact bd.trans_lt (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem dominant (hl : LocalPair A J C) (h : PrimitiveSum A J C)
    (fa : IsSquare A → Full 10 A) (hj : IsSquare J) (fc : Full 4 C) (hc : C ≤ A) :
    max A (max J C) < 2^117 := by
  obtain ⟨X,Y,hX,hY,hd⟩ := DegreeSix.signed h
  by_cases hb : IsSquare (-4*(X:ℚ)/(3*C))
  · obtain ⟨e,hs⟩ := dominant_bad h hj hc hX hY hd hb
    have fj : Full 2 J := by
      obtain ⟨x,hx⟩ := hj
      have hx0 : 0 < x := Nat.pos_of_ne_zero (by
        intro h0
        have := h.b_pos
        rw [h0] at hx
        simp at hx
        omega)
      rw [hx,← sq]
      exact Full.pow hx0 2
    exact exceptional_bound h (fa hs) fj fc e
  · exact regular_bound hl h hX hY hd hb hc

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem dominant_fifth {y x z k : ℕ} (hy : 0 < y) (hz : 0 < z) (hk : 6 ≤ k)
    (hl : LocalPair (y^5) (x^2) (z^k)) (h : PrimitiveSum (y^5) (x^2) (z^k))
    (hc : z^k ≤ y^5) : max (y^5) (max (x^2) (z^k)) < 2^117 :=
  dominant hl h (full_ten_of_odd hy (by decide) (by decide)) ⟨x,sq x⟩
    ((Full.pow hz k).mono (by omega)) hc

structure Pricing where
  rate : ℝ
  atTwo : ℝ
  atThree : ℝ
  loss : ℝ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Pricing.gain (P : Pricing) (A C : ℕ) (p : Nat.Primes) : ℝ :=
  P.rate * (A.factorization p.val:ℝ) - P.atTwo*w p - P.atThree*Hex.w3 p -
    P.loss*(C.factorization p.val:ℝ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma Pricing.sum (P : Pricing) (A C : ℕ) :
    HasPrimeSum (P.gain A C)
      (P.rate*log A-P.atTwo*log 2-P.atThree*log 3-P.loss*log C) :=
  ((((HasPrimeSum.factorization A).const_mul P.rate).sub
    (HasPrimeSum.two.const_mul P.atTwo)).sub (HasPrimeSum.three.const_mul P.atThree)).sub
    ((HasPrimeSum.factorization C).const_mul P.loss)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def Pricing.fee (P : Pricing) : ℝ :=
  P.atTwo*log 2 + (1/4+P.atThree)*log 3 - 0.31891

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def fivePrice (x : ℝ) : Pricing := ⟨0.092747,x,5/36,0⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def sevenPrice (y : ℝ) : Pricing := ⟨0.104482,y,5/36,1/60⟩

structure Estimates (P : Pricing) (A J C : ℕ) : Prop where
  standard : P.rate*log A <
    logHt A J C/12 + log 2/2 + P.fee + P.loss*log C
  refined : ∀ {δ t : ℝ}, 0 ≤ δ → 0 < t →
    (C:ℝ) ≤ δ^3*(max A (max J C) : ℕ) → 2+3*δ*t ≤ t^3 →
    P.rate*log A < logHt A J C/12 + log t/2 + P.fee + P.loss*log C

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem regular_estimates {P : Pricing} (hl : LocalPairWith A J C (P.gain A C))
    (h : PrimitiveSum A J C) (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    (hn : ¬ IsSquare (-4*(X:ℚ)/(3*C))) : Estimates P A J C := by
  constructor
  · have ht := global_of_local hl (P.sum A C) h hX hY hd hn
    unfold Pricing.fee
    linarith only [ht,OrderTriple.phiX_lt]
  · intro δ t hδ ht hrel htc
    have hi := global_with_cap hl (P.sum A C) h hX hY hd hn (D:=log t)
      (fun hx hy ha hb => exact_arch h hδ ht hrel htc hX hY hd hx hy ha hb)
    unfold Pricing.fee
    linarith only [hi,OrderTriple.phiX_lt]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma regular_small_of_large {U V : ℤ} (h : PrimitiveSum A J C) (hac : A ≤ C)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    (hU : U.natAbs=C) (hV : V.natAbs=J) (hd' : V-U=A)
    (hu : ¬ IsSquare (-4*(U:ℚ)/(3*A))) : ¬ IsSquare (-4*(X:ℚ)/(3*C)) := by
  intro hbad
  have hA := h.a_pos
  have hC := h.c_pos
  have ex := (bad_product h hX hbad).1
  have eu : U=-(C:ℤ) := by omega
  have hi : -4*(U:ℚ)/(3*A) = (-4*(X:ℚ)/(3*C))*((C:ℚ)/A)^2 := by
    rw [eu,ex]
    push_cast
    field_simp <;> ring
  obtain ⟨q,hq⟩ := hbad
  exact hu ⟨q*((C:ℚ)/A),by rw [hi,hq]; ring⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma square_full {J : ℕ} (hj : IsSquare J) (h0 : 0 < J) : Full 2 J := by
  obtain ⟨x,e⟩ := hj
  have hx : 0 < x := Nat.pos_of_ne_zero (by intro h; rw [h] at e; simp at e; omega)
  rw [e,← sq]
  exact Full.pow hx 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem two_sided {P Q : Pricing}
    (hl : LocalPairWith A J C (P.gain A C))
    (hr : LocalPairWith C J A (Q.gain C A))
    (h : PrimitiveSum A J C) (hj : IsSquare J) (ha : Full 4 A)
    (fc : IsSquare C → Full 10 C) (hac : A ≤ C) :
    max A (max J C) < 2^117 ∨ (Estimates P A J C ∧ Estimates Q C J A) := by
  obtain ⟨X,Y,hX,hY,hd⟩ := DegreeSix.signed h
  obtain ⟨U,V,hU,hV,hd'⟩ := DegreeSix.signed h.cba
  by_cases hb : IsSquare (-4*(U:ℚ)/(3*A))
  · left
    obtain ⟨e,hs⟩ := dominant_bad h.cba hj hac hU hV hd' hb
    have he := exceptional_bound h.cba (fc hs) (square_full hj h.b_pos) ha e
    omega
  right
  exact ⟨regular_estimates hl h hX hY hd
    (regular_small_of_large h hac hX hY hd hU hV hd' hb),
    regular_estimates hr h.cba hU hV hd' hb⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem five_seven_or_nine {x y z k : ℕ} {b₂ c₂ : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hk : k=7 ∨ k=9)
    (hl : LocalPairWith (y^5) (x^2) (z^k) ((fivePrice b₂).gain (y^5) (z^k)))
    (hr : LocalPairWith (z^k) (x^2) (y^5) ((sevenPrice c₂).gain (z^k) (y^5)))
    (h : PrimitiveSum (y^5) (x^2) (z^k)) (hac : y^5 ≤ z^k) :
    max (y^5) (max (x^2) (z^k)) < 2^117 ∨
      (Estimates (fivePrice b₂) (y^5) (x^2) (z^k) ∧
       Estimates (sevenPrice c₂) (z^k) (x^2) (y^5)) := by
  apply two_sided hl hr h ⟨x,sq x⟩ ((Full.pow hy 5).mono (by decide)) _ hac
  exact full_ten_of_odd hz (by omega) (by rcases hk with rfl|rfl <;> decide)

end Quartic.OrderFive
end

-- Measured
noncomputable section
namespace Quartic.OrderFive.Active
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OrderTriple Shape DegreeSix

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower50by37 : 301105091/1000000000 ≤ log ((50:ℝ)/37) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 37 301105091 301105094 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower350by111 : 1148402952/1000000000 ≤ log ((350:ℝ)/111) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 350 111 1148402952 1148402955 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain50S : 0.64022 ≤ gainX (fee true) 1.11 (5/2) (3/2) := by
  rw [gainX_cuts, cut_eval (z := 50/37), cut_eval (z := 350/111)] <;> norm_num <;>
    linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, lower50by37, lower350by111]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower50by27 : 616186138/1000000000 ≤ log ((50:ℝ)/27) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 27 616186138 616186141 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain50L : 0.28727 ≤ gainX (fee false) 0.81 (5/2) (3/2) := by
  rw [gainX_cuts, cut_eval (z := 50/27), cut_eval (z := 4)] <;> norm_num <;>
    linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, lower50by27]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower50by47 : 61875402/1000000000 ≤ log ((50:ℝ)/47) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 47 61875402 61875405 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain52S : 0.22685 ≤ gainX (fee true) 0.47 (5/2) (1/2) := by
  rw [gainX_cuts, cut_eval (z := 50/47), cut_eval (z := 4)] <;> norm_num <;>
    linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, lower50by47]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain52L : 0.09575 ≤ gainX (fee false) 0.27 (5/2) (1/2) := by
  rw [gainX_cuts, cut_eval (z := 50/27), cut_eval (z := 4)] <;> norm_num <;>
    linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, lower50by27]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain53S : 0 ≤ gainX (fee true) 0 (1) (0) := by
  rw [gainX_cuts, cut_eval (z := 4), cut_eval (z := 4)] <;> norm_num <;>
    linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain53L : 0.19151 ≤ gainX (fee false) 0.54 (2) (1) := by
  rw [gainX_cuts, cut_eval (z := 50/27), cut_eval (z := 4)] <;> norm_num <;>
    linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, lower50by27]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower125by81 : 433864581/1000000000 ≤ log ((125:ℝ)/81) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 125 81 433864581 433864584 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower25by9 : 1021651246/1000000000 ≤ log ((25:ℝ)/9) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 9 1021651246 1021651249 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain70S : 0.990417 ≤ gainX (fee true) 1.62 (7/2) (5/2) := by
  rw [gainX_cuts, cut_eval (z := 125/81), cut_eval (z := 25/9)] <;> norm_num <;>
    linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, lower125by81, lower25by9]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower250by123 : 709276561/1000000000 ≤ log ((250:ℝ)/123) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 250 123 709276561 709276564 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower150by41 : 1297063226/1000000000 ≤ log ((150:ℝ)/41) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 150 41 1297063226 1297063229 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain70L : 0.472364 ≤ gainX (fee false) 1.23 (7/2) (5/2) := by
  rw [gainX_cuts, cut_eval (z := 250/123), cut_eval (z := 150/41)] <;> norm_num <;>
    linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, lower250by123, lower150by41]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower150by139 : 76161359/1000000000 ≤ log ((150:ℝ)/139) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 150 139 76161359 76161362 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower550by139 : 1375444344/1000000000 ≤ log ((550:ℝ)/139) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 550 139 1375444344 1375444347 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain72S : 0.68054 ≤ gainX (fee true) 1.39 (7/2) (3/2) := by
  rw [gainX_cuts, cut_eval (z := 150/139), cut_eval (z := 550/139)] <;> norm_num <;>
    linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, lower150by139, lower550by139]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain72L : 0.28727 ≤ gainX (fee false) 0.81 (7/2) (3/2) := by
  rw [gainX_cuts, cut_eval (z := 50/27), cut_eval (z := 4)] <;> norm_num <;>
    linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, lower50by27]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower25by21 : 174353386/1000000000 ≤ log ((25:ℝ)/21) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 21 174353386 174353389 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower25by7 : 1272965674/1000000000 ≤ log ((25:ℝ)/7) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 7 1272965674 1272965677 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain73S : 0.44723 ≤ gainX (fee true) 0.84 (2) (1) := by
  rw [gainX_cuts, cut_eval (z := 25/21), cut_eval (z := 25/7)] <;> norm_num <;>
    linarith only [fee_short, log_two_lt_d9, log_two_gt_d9, log4, lower25by21, lower25by7]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower25by13 : 653926466/1000000000 ≤ log ((25:ℝ)/13) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 25 13 653926466 653926469 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma lower50by13 : 1347073646/1000000000 ≤ log ((50:ℝ)/13) := by
  simpa only [Int.cast_ofNat, Nat.cast_ofNat] using
    (enclose 50 13 1347073646 1347073649 (by decide) (by decide +kernel)).1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma gain73L : 0.382145 ≤ gainX (fee false) 1.04 (3) (2) := by
  rw [gainX_cuts, cut_eval (z := 25/13), cut_eval (z := 50/13)] <;> norm_num <;>
    linarith only [fee_long, log_two_lt_d9, log_two_gt_d9, log4, lower25by13, lower50by13]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def order (s : Bool) : ℕ := if s then 7 else 5
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def rate (s : Bool) : ℝ := if s then 0.104482 else 0.092747
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def cost2 (s : Bool) : ℝ := if s then 0.2476 else 0.3025
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def cost3 (s : Bool) : ℝ := if s then 0.0668 else 0.1181
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def slope (j : Bool) : ℝ := if j then 0.15488 else 0.07765
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def base0 (s j : Bool) : ℝ :=
  if s then (if j then 0.990417 else 0.472364)
  else (if j then 0.64022 else 0.28727)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def base2 (s j : Bool) : ℝ :=
  if s then (if j then 0.68054 else 0.28727)
  else (if j then 0.22685 else 0.09575)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def base3 (s j : Bool) : ℝ :=
  if s then (if j then 0.44723 else 0.382145)
  else (if j then 0 else 0.19151)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private lemma extendOffer {p : ℕ} {j : Bool} {x y c d r : ℝ}
    (hr : r ≤ gainX (fee j) y c d) (hy : 0 ≤ y) (hd : d ≤ c) (hx : 0 ≤ x) :
    Offer (fee j) (c+x) (d+x) .X p (r+2*x*slope j) := by
  let u : ℝ := if j then 0.48 else 0.37
  have hu : 0 ≤ u := by cases j <;> norm_num [u]
  have lo : 2*slope j ≤ gainX (fee j) u 1 1 := by
    cases j <;> norm_num [u,slope] <;> linarith only [rowX1short,rowX1long]
  refine Offer.isoX (show 0 ≤ y+x*u by positivity) ?_
  have hi := gainX_inc (s:=fee j) (u:=u) (w:=y) hd hx
  linarith only [hi,hr,mul_le_mul_of_nonneg_left lo hx]

variable {s j : Bool} {p : Nat.Primes} {m : ℝ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma offer0 (j : Bool) (hm : (order s:ℝ) ≤ m) :
    Offer (fee j) (m/2) (m/2-1) .X p.val (base0 s j+(m-order s)*slope j) := by
  cases s <;> cases j
  · norm_num [order] at hm
    unfold base0 order
    convert extendOffer (p:=p.val) (x:=(m-5)/2) gain50L (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base0 order
    convert extendOffer (p:=p.val) (x:=(m-5)/2) gain50S (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base0 order
    convert extendOffer (p:=p.val) (x:=(m-7)/2) gain70L (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base0 order
    convert extendOffer (p:=p.val) (x:=(m-7)/2) gain70S (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma offer2 (j : Bool) (hm : (order s:ℝ) ≤ m) :
    Offer (fee j) (m/2) (m/2-2) .X p.val (base2 s j+(m-order s)*slope j) := by
  cases s <;> cases j
  · norm_num [order] at hm
    unfold base2 order
    convert extendOffer (p:=p.val) (x:=(m-5)/2) gain52L (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base2 order
    convert extendOffer (p:=p.val) (x:=(m-5)/2) gain52S (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base2 order
    convert extendOffer (p:=p.val) (x:=(m-7)/2) gain72L (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base2 order
    convert extendOffer (p:=p.val) (x:=(m-7)/2) gain72S (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma offer3 (j : Bool) (hm : (order s:ℝ) ≤ m) :
    Offer (fee j) (contact3 j (m/2)) (der3 j (m/2)) .X 3 (base3 s j+(m-order s)*slope j) := by
  have hh : 2 ≤ m/2 := by cases s <;> norm_num [order] at hm <;> linarith
  rw [der3_eq j hh]
  cases s <;> cases j
  · norm_num [order] at hm
    unfold base3 order
    unfold contact3 extra
    convert extendOffer (p:=3) (x:=(m-5)/2) gain53L (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base3 order
    unfold contact3 extra
    convert extendOffer (p:=3) (x:=(m-5)/2) gain53S (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base3 order
    unfold contact3 extra
    convert extendOffer (p:=3) (x:=(m-7)/2) gain73L (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp
  · norm_num [order] at hm
    unfold base3 order
    unfold contact3 extra
    convert extendOffer (p:=3) (x:=(m-7)/2) gain73S (by norm_num)
      (by norm_num) (by linarith) using 1 <;> norm_num <;> ring <;> simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def prize (s j : Bool) (p : Nat.Primes) (m : ℝ) : ℝ :=
  if p.val=2 then base2 s j+(m-order s)*slope j
  else if p.val=3 then base3 s j+(m-order s)*slope j + extra j
  else base0 s j+(m-order s)*slope j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def target (s : Bool) (p : Nat.Primes) (m : ℝ) : ℝ :=
  rate s*m - cost2 s*w p - cost3 s*Hex.w3 p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma prize_bound (p : Nat.Primes) (hm : (order s:ℝ) ≤ m) :
    2*target s p m ≤ prize s true p m + prize s false p m := by
  by_cases h₂ : p.val=2
  · cases s <;>
      norm_num [target,rate,cost2,cost3,w,Hex.w3,prize,h₂,base2,slope,order] at * <;> linarith
  by_cases h₃ : p.val=3
  · cases s <;>
      norm_num [target,rate,cost2,cost3,w,Hex.w3,prize,h₃,base3,slope,order,extra] at * <;> linarith
  cases s <;>
    norm_num [target,rate,cost2,cost3,w,Hex.w3,prize,h₂,h₃,base0,slope,order] at * <;> linarith

variable {ω x y a b t : PadicAlgCl p.val}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma near_local (j : Bool) (hm : (order s:ℝ) ≤ m)
    (hw : hex.Root ω) (va : VExact p.val a 0) (vb : VExact p.val b 0)
    (hz : JBound (a/b-ε j) (m/2) (m/2-w p-1)) :
    Local .X ω a b (prize s j p m) := by
  have h5 : 5 ≤ m := by cases s <;> norm_num [order] at hm <;> linarith
  apply local_zeros va vb
  intro u hu
  rw [← hu] at hz
  by_cases h₂ : p.val=2
  · rw [prize,if_pos h₂]
    have ht : JBound (u^3-ε j) (m/2) (m/2-2) := by
      exact hz.mono le_rfl (by norm_num [w,h₂] <;> linarith)
    exact net_active_two (by omega) hw ht (by linarith) (offer2 j hm)
  rw [show w p=0 by simp [w,h₂],sub_zero] at hz
  rw [prize,if_neg h₂]
  by_cases h₃ : p.val=3
  · rw [if_pos h₃]
    exact active3 h₃ hw (by linarith) (fun _ => by linarith) hz (offer3 j hm)
  rw [if_neg h₃]
  exact active_large h₃ hw (by linarith) hz (offer0 j hm)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma choose_sign (h : VBound p.val (t^2-1) (m/2+w p)) :
    VBound p.val (t-1) (m/2) ∨ VBound p.val (-t-1) (m/2) := by
  have v : VExact p.val (2 : PadicAlgCl p.val) (w p) := VExact.two
  rw [show t^2-1=(t-1)*(t+1) by ring] at h
  by_cases ha : VBound p.val (t-1) (m/2)
  · exact .inl ha
  right
  have hh : t-1 ≠ 0 := by intro he; exact ha (he ▸ VBound.zero)
  have hv := VExact.of_log (p:=p.val) hh
  have hlt := lt_of_not_ge (mt hv.bound_iff.mpr ha)
  have hz : VExact p.val (t-1) (w p) := by
    have hy := h.mul hv.inv.bound
    rw [mul_comm (t-1), mul_assoc, mul_inv_cancel₀ hh, mul_one] at hy
    have hv' := v.neg.add_of_lt hy (by linarith)
    rwa [show -(2:PadicAlgCl p.val)+(t+1)=t-1 by ring] at hv'
  have hu := h.mul hz.inv.bound
  rw [mul_comm (t-1), mul_assoc, mul_inv_cancel₀ hh, mul_one] at hu
  rw [show -t-1 = -(t+1) by ring]
  exact hu.neg.mono (by linarith)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma pair_core (hm : (order s:ℝ) ≤ m) (hw : hex.Root ω)
    (va : VExact p.val a 0) (vb : VExact p.val b 0)
    (hj : JBound ((a/b)^2-1) (m/2) (m/2-1))
    (hv : VBound p.val ((a/b)^2-1) (m/2+w p)) :
    ∃ f g : ℝ, Local .X ω a b f ∧ Local .X ω (-a) b g ∧ 2*target s p m ≤ f+g := by
  have h5 : 5 ≤ m := by cases s <;> norm_num [order] at hm <;> linarith
  have hw' := w_bounds p
  have aux {d : PadicAlgCl p.val} (vd : VExact p.val d 0)
      (hj' : JBound ((d/b)^2-1) (m/2) (m/2-1))
      (h : VBound p.val (d/b-1) (m/2)) :
      Local .X ω d b (prize s true p m) ∧ Local .X ω (-d) b (prize s false p m) := by
    have hh := (hj'.peel_one (two p) hw'.2 (h.mono (by linarith)) (by linarith)).tighten h
    refine ⟨near_local true hm hw vd vb hh, near_local false hm hw vd.neg vb ?_⟩
    simpa [ε,neg_div,sub_eq_add_neg,add_comm] using hh.neg
  rcases choose_sign hv with a₁|a₂
  · obtain ⟨h₁,h₂⟩ := aux va hj a₁
    exact ⟨_,_,h₁,h₂,prize_bound p hm⟩
  · obtain ⟨h₁,h₂⟩ := aux va.neg (by rw [neg_div,neg_sq]; exact hj)
      (by rw [neg_div]; exact a₂)
    rw [neg_neg] at h₂
    exact ⟨_,_,h₂,h₁,by rw [add_comm]; exact prize_bound p hm⟩

variable {A J C : ℕ} {X Y : ℤ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem measured (p : Nat.Primes) (h : PrimitiveSum A J C)
    (hf : Full (order s) A) (pa : p.val ∣ A)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    {ω x y a b : PadicAlgCl p.val} (hw : hex.Root ω)
    (hx : x^2=X) (hy : y^2=Y) (ha : a^2=y+x) (hb : b^2=y-x) :
    ∃ f g : ℝ, Local .X ω a b f ∧ Local .X ω (-a) b g ∧
      2*target s p (A.factorization p.val) ≤ f+g := by
  have pc : ¬p.val ∣ C := by
    intro d
    exact p.property.not_dvd_one (h.ac.gcd_eq_one ▸ Nat.dvd_gcd pa d)
  have pj : ¬p.val ∣ J := by
    intro d
    exact p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd pa d)
  have hor : (order s:ℝ) ≤ A.factorization p.val := by
    exact_mod_cast hf _ p.property pa
  have hin : DegreeSix.Input p x (A.factorization p.val) :=
    DegreeSix.input hX h.a_pos hf (by cases s <;> norm_num [order]) hx
  have hn := Quartic.weak (p:=p) hY h.b_pos hy (u:=0)
    (fun d => (pj d).elim) (le_refl _)
  rw [zero_mul,sub_zero] at hn
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub,← hy,← hx,Nat.factorization_eq_zero_of_not_dvd pc,
      Nat.cast_zero,sq_sub_sq] at hc
  obtain ⟨va,vb⟩ := unit_factors hc.val (hn.val.add hin.bound.val) (hn.val.sub hin.bound.val)
  have near := hin.two_div ((hn.sub hin.bound).exact vb)
  have vv : VExact p.val (2:PadicAlgCl p.val) (w p) := VExact.two
  have hv := ((vv.mul hin.jet.val).div vb).bound
  have eq : 2*x/(y-x)=(a/b)^2-1 := by
    rw [div_pow,ha,hb]
    field_simp [vb.ne]
    ring
  rw [eq] at near hv
  rw [← ha] at va
  rw [← hb] at vb
  apply pair_core hor hw
  · simpa using va.of_pow (by decide)
  · simpa using vb.of_pow (by decide)
  · exact near.mono le_rfl (le_max_right ..)
  · exact hv.mono (by linarith)

end Quartic.OrderFive.Active
end

-- OrderFiveOff
noncomputable section
namespace Quartic.OrderFive.Off

open Real OrderTriple OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def base (p : ℕ) : ℝ :=
  if p = 2 then -1/6 else if p = 3 then -5/36 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def debit (m : ℕ) : ℝ := if m = 5 then 1/12 else 0

section
variable {p : ℕ} [Fact p.Prime]
variable {ω x y a b : PadicAlgCl p} {α β m g : ℝ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma passive_core (hw : hex.Root ω)
    (ha : JExact (a^2) α (α-1)) (hb : JExact (b^2) β (β-1))
    (hmin : min α β = twoDepth p) (hm : 5 ≤ α+β)
    (hg : 0 ≤ g ∨ (p=2 ∧ -1/3 ≤ g)) (hbnd : 1 ≤ (α+β)/6 + 2*g) :
    Local .X ω a b (base p-g) := by
  have hj : JExact ((a/b)^2) (α-β) (α-β-1) := by
    rw [div_pow]
    exact ha.div_loss hb
  have htwo : VExact p ((2:ℕ):PadicAlgCl p) (twoDepth p) := by
    simpa [twoDepth] using (VExact.two (p:=p))
  have ht := hj.of_pow htwo
  rw [Nat.cast_ofNat,sub_sub] at ht
  have va := ha.val.of_pow (by decide)
  have vb := hb.val.of_pow (by decide)
  rw [Nat.cast_ofNat] at va vb
  have he : 1 ≤ |(α-β)/2|/3 + twoDepth p / 3 + 2*g := by
    rcases le_total α β with h|h
    · rw [min_eq_left h] at hmin
      linarith only [hmin,hbnd,neg_le_abs ((α-β)/2)]
    · rw [min_eq_right h] at hmin
      linarith only [hmin,hbnd,le_abs_self ((α-β)/2)]
  refine local_given (r:=base p-g-twoDepth p/6) va vb ?_ ?_
  · intro z hz
    have ht' : JExact (z^3) ((α-β)/2) ((α-β)/2-(1+twoDepth p)) := by
      rw [hz]; exact ht
    have hne : (α-β)/2 ≠ 0 := by
      have hle : twoDepth p ≤ 1 := by unfold twoDepth; split <;> norm_num
      intro h
      rw [show α = β by linarith,min_self] at hmin
      linarith
    by_cases hp : p=2
    · have hg' : -1/3 ≤ g := by
        rcases hg with h|h
        · linarith
        · exact h.2
      refine net_off (d:=-(4/3+2*g)) hw ht' (fun _ h => (hne h).elim) ?_ ?_ ?_
      · norm_num [vd,wild,n,hp] <;> linarith
      · norm_num [vd,wild,n,twoDepth,hp] at he ⊢
        linarith
      intro s
      rw [hp]
      refine Offer.twoX rfl (by linarith) ?_
      rw [zeroX2]
      apply le_min <;> norm_num [base,twoDepth] <;> linarith
    have hg' : 0 ≤ g := hg.resolve_right (fun h => hp h.1)
    by_cases h3 : p=3
    · refine net_off (d:=-(1/2+2*g)) hw ht' (fun _ h => (hne h).elim) ?_ ?_ ?_
      · norm_num [vd,wild,n,h3] <;> linarith
      · norm_num [vd,wild,n,twoDepth,h3] at he ⊢
        linarith
      intro s
      rw [h3]
      refine Offer.threeX rfl (by linarith) ?_
      rw [zeroX3,min_eq_right (by linarith)]
      norm_num [base,twoDepth] <;> linarith
    refine net_off (d:=-(2*g)) hw ht' (fun _ h => (hne h).elim) ?_ ?_ ?_
    · norm_num [vd,wild,n,h3] <;> linarith
    · norm_num [vd,wild,n,twoDepth,hp,h3] at he ⊢
      linarith
    intro s
    refine Offer.isoX (w:=0) le_rfl ?_
    rw [zeroX s (show 0 ≤ 2*g by linarith)]
    norm_num [base,twoDepth,hp,h3] <;> linarith
  · rw [min_div_div_right (by norm_num : (0:ℝ) ≤ 2),hmin]
    linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma passive (hw : hex.Root ω)
    (hx : JExact (x^2) 0 0) (hc : JExact (y^2-x^2) m (m-1))
    (ha : a^2=y+x) (hb : b^2=y-x) (hm : 5 ≤ m)
    (hg : 0 ≤ g ∨ (p=2 ∧ -1/3 ≤ g)) (hbnd : 1 ≤ m/6 + 2*g) :
    Local .X ω a b (base p-g) := by
  have ht : twoDepth p ≤ 1 := by unfold twoDepth; split <;> norm_num
  have hv : VExact p (2:PadicAlgCl p) (twoDepth p) := VExact.two
  rcases hc.peel_sq (root_square hx) hv (by linarith) (by linarith) with
      ⟨v,u⟩ | ⟨u,v⟩
  · rw [← ha] at u
    rw [← hb] at v
    exact passive_core hw u v (min_eq_left (by linarith only [ht,hm])) (by linarith only [hm]) hg (by linarith only [hbnd])
  · rw [← ha] at u
    rw [← hb] at v
    exact passive_core hw u v (min_eq_right (by linarith only [ht,hm])) (by linarith only [hm]) hg (by linarith only [hbnd])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma passive_two_large (hp : p=2) (hw : hex.Root ω)
    (hx : JExact (x^2) 0 0) (hc : JExact (y^2-x^2) m (m-1))
    (ha : a^2=y+x) (hb : b^2=y-x) (hm : 7 ≤ m) :
    Local .X ω a b (-1/12) := by
  have h := passive (g:=-1/12) hw hx hc ha hb (by linarith)
    (.inr ⟨hp,by norm_num⟩) (by linarith)
  rwa [show base p-(-1/12) = -1/12 by norm_num [base,hp]] at h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma passive_two_sharp (hp : p=2) (hw : hex.Root ω)
    (hx : JExact (x^2) 0 0) (hc : JExact (y^2-x^2) m (m-1))
    (ha : a^2=y+x) (hb : b^2=y-x) (hm : 5 ≤ m) :
    Local .X ω a b (min (1/6) ((m-8)/12)) := by
  have h := passive (g:=max (-1/3) ((6-m)/12)) hw hx hc ha hb hm
    (.inr ⟨hp,le_max_left _ _⟩)
    (by linarith only [le_max_right (-1/3:ℝ) ((6-m)/12)])
  have he : base p - max (-1/3) ((6-m)/12) = min (1/6) ((m-8)/12) := by
    rw [show base p = -1/6 by norm_num [base,hp]]
    simp only [max_def,min_def]
    split_ifs <;> linarith
  rwa [he] at h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma middle_two (hp : p=2) (hw : hex.Root ω)
    (hx : JExact (x^2) 0 0) (hy : JExact (y^2) m (m-1)) (hm : 2 ≤ m)
    (ha : a^2=y+x) (hb : b^2=y-x) :
    Local .X ω a b (base p) := by
  have htwo : VExact p (2:PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p:=p))
  have hj := hy.of_pow (show VExact p ((2:ℕ):PadicAlgCl p) 1 by simpa using htwo)
  rw [Nat.cast_ofNat] at hj
  have hy' : JBound y 1 (-1) := hj.bound.mono (by linarith) (by linarith)
  have hx' : JExact x 0 (-1) := by simpa using root_square hx
  have hu : JExact (y+x) 0 (-1) := by
    rw [add_comm]; simpa using hx'.add_of_lt hy' (by norm_num)
  have hv : JExact (y-x) 0 (-1) := by
    rw [← neg_sub]; simpa using (hx'.sub_of_lt hy' (by norm_num)).neg
  have ht : JExact (2:PadicAlgCl p) 1 0 := by simpa using JExact.two_of htwo
  have hq : JBound (2*y/(y-x)) 2 0 :=
    ((ht.bound.mul hy').div hv).mono (by norm_num) (by norm_num)
  have he : JExact ((a/b)^2) 0 0 := by
    rw [div_pow,ha,hb,show (y+x)/(y-x) = -(1-2*y/(y-x)) by field_simp [hv.val.ne]; ring]
    simpa using (JExact.one.sub_of_lt hq (by norm_num)).neg
  have va : VExact p a 0 := by
    rw [← ha] at hu; simpa using hu.val.of_pow (by decide)
  have vb : VExact p b 0 := by
    rw [← hb] at hv; simpa using hv.val.of_pow (by decide)
  apply local_zeros va vb
  intro z hz
  have h₃ : JExact (z^3) 0 (0-1) := by rw [hz]; exact root_square he
  refine net_off (d:=-1) hw h₃ (fun h => by omega) ?_ ?_ ?_
  · norm_num [vd,wild,n,hp]
  · norm_num [vd,wild,n,hp]
  intro s
  rw [hp,show base 2 = 1/6-1/3 by norm_num [base]]
  exact Offer.off_X2 s

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma middle_odd (hp : p ≠ 2) (hw : hex.Root ω)
    (hx : JExact (x^2) 0 0) (hy : JBound y 0 0)
    (hc : VExact p (y^2-x^2) 0) (ha : a^2=y+x) (hb : b^2=y-x) :
    Local .X ω a b (base p) := by
  have hx' := square_unit hx hp
  have hf (r s : PadicAlgCl p) (hh : VExact p (r*s) 0)
      (hr : JBound r 0 0) (hs : JBound s 0 0) : JExact r 0 0 := by
    obtain ⟨q,hq⟩ := VExact.exists (p:=p) (left_ne_zero_of_mul hh.ne)
    have he := hq.bound_iff.mp hr.val
    have he' := hh.bound_iff.mp (hq.bound.mul hs.val)
    rw [show q=0 by linarith] at hq
    exact hr.exact hq
  rw [sq_sub_sq] at hc
  have hu := hf _ _ hc (hy.add hx'.bound) (hy.sub hx'.bound)
  have hv := hf _ _ (mul_comm (y+x) (y-x) ▸ hc) (hy.sub hx'.bound) (hy.add hx'.bound)
  have va : VExact p a 0 := by rw [← ha] at hu; simpa using hu.val.of_pow (by decide)
  have vb : VExact p b 0 := by rw [← hb] at hv; simpa using hv.val.of_pow (by decide)
  have he : JExact ((a/b)^2) 0 0 := by rw [div_pow,ha,hb]; simpa using hu.div hv
  have ht := square_unit he hp
  apply local_zeros va vb
  intro z hz
  have h₃ : JExact (z^3) 0 0 := by rw [hz]; exact ht
  by_cases h3 : p=3
  · have hd : VExact p ((a/b)^2-1^2) 0 := by
      rw [div_pow,ha,hb,one_pow,show (y+x)/(y-x)-1 = 2*x/(y-x) by field_simp [hv.val.ne]; ring]
      simpa using ((two_unit hp).mul hx'.val).div hv.val
    have h₁ : VExact p (z^3-1) 0 := by
      rw [hz]; exact (unit_add_sub ht JExact.one hd).2.val
    simpa [h3,base] using net_at_three .X h3 hw h₃ le_rfl h₁
  simpa [hp,h3,base] using net_unit .X h3 hw h₃

end

section
variable {A J C : ℕ} {X Y : ℤ}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma unmeasured (p : Nat.Primes) (h : PrimitiveSum A J C)
    (hj : Full 2 J) (hc : Full 5 C) (hA : ¬p.val ∣ A)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    {ω x y a b : PadicAlgCl p.val} (hw : hex.Root ω)
    (hx : x^2=X) (hy : y^2=Y) (ha : a^2=y+x) (hb : b^2=y-x) :
    Local .X ω a b (base p.val - debit (C.factorization p.val)) := by
  have hx' : JExact (x^2) 0 0 := by
    rw [hx]; exact int_unit hX h.a_pos hA
  have hc' : (Y-X).natAbs = C := by rw [hd,Int.natAbs_natCast]
  have hym : JExact (y^2) (J.factorization p.val) ((J.factorization p.val:ℝ)-1) := by
    rw [hy]; exact int_jet hY h.b_pos
  have hm (hj' : p.val ∣ J) : (2:ℝ) ≤ J.factorization p.val := by
    exact_mod_cast hj _ p.property hj'
  by_cases hC : p.val ∣ C
  · have he := int_jet (p:=p.val) hc' h.c_pos
    rw [Int.cast_sub,← hy,← hx] at he
    have h5 : 5 ≤ C.factorization p.val := hc _ p.property hC
    refine passive hw hx' he ha hb (by exact_mod_cast h5) (.inl ?_) ?_
    · unfold debit; split <;> norm_num
    · by_cases h₅ : C.factorization p.val = 5
      · norm_num [debit,h₅]
      have h6 : (6:ℝ) ≤ C.factorization p.val := by
        exact_mod_cast (show 6 ≤ C.factorization p.val by omega)
      simp only [debit,if_neg h₅]
      linarith
  rw [vanishes hC,show debit 0 = 0 by norm_num [debit],sub_zero]
  by_cases h₂ : p.val = 2
  · have hdiv : p.val ∣ J := by
      rw [h₂] at hA hC ⊢
      have := h.eqn
      omega
    exact middle_two h₂ hw hx' hym (hm hdiv) ha hb
  have hc₀ := int_unit (p:=p.val) hc' h.c_pos hC
  rw [Int.cast_sub,← hy,← hx] at hc₀
  refine middle_odd h₂ hw hx' ?_ hc₀.val ha hb
  by_cases hJ : p.val ∣ J
  · have hv : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 := by
      simpa using two_unit h₂
    have hh := hym.of_pow hv
    rw [Nat.cast_ofNat] at hh
    exact hh.bound.mono (by linarith [hm hJ]) (by linarith [hm hJ])
  have hy' : JExact (y^2) 0 0 := by rw [hy]; exact int_unit hY h.b_pos hJ
  exact (square_unit hy' h₂).bound

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma unmeasured_two_div (p : Nat.Primes) (hp : p.val=2) (h : PrimitiveSum A J C)
    (hC : 5 ≤ C.factorization p.val) (hA : ¬p.val ∣ A)
    (hX : X.natAbs=A) (hd : Y-X=C)
    {ω x y a b : PadicAlgCl p.val} (hw : hex.Root ω)
    (hx : x^2=X) (hy : y^2=Y) (ha : a^2=y+x) (hb : b^2=y-x) :
    Local .X ω a b (min (1/6) (((C.factorization p.val:ℝ)-8)/12)) := by
  have hx' : JExact (x^2) 0 0 := by
    rw [hx]; exact int_unit hX h.a_pos hA
  have hc' : (Y-X).natAbs = C := by rw [hd,Int.natAbs_natCast]
  have he := int_jet (p:=p.val) hc' h.c_pos
  rw [Int.cast_sub,← hy,← hx] at he
  exact passive_two_sharp hp hw hx' he ha hb (by exact_mod_cast hC)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma unmeasured_two_seven (p : Nat.Primes) (hp : p.val=2) (h : PrimitiveSum A J C)
    (hc : Full 7 C) (hC : p.val ∣ C) (hA : ¬p.val ∣ A)
    (hX : X.natAbs=A) (hd : Y-X=C)
    {ω x y a b : PadicAlgCl p.val} (hw : hex.Root ω)
    (hx : x^2=X) (hy : y^2=Y) (ha : a^2=y+x) (hb : b^2=y-x) :
    Local .X ω a b (-1/12) := by
  have h7 : 7 ≤ C.factorization p.val := hc _ p.property hC
  have hr : (7:ℝ) ≤ C.factorization p.val := by exact_mod_cast h7
  exact (unmeasured_two_div p hp h (by omega) hA hX hd hw hx hy ha hb).mono
    (le_min (by norm_num) (by linarith))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma debit_zero (p : Nat.Primes) (hc : Full 6 C) :
    debit (C.factorization p.val) = 0 := by
  unfold debit
  apply if_neg
  by_cases hC : p.val ∣ C
  · have := hc _ p.property hC
    omega
  rw [vanishes hC]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma unmeasured_six (p : Nat.Primes) (h : PrimitiveSum A J C)
    (hj : Full 2 J) (hc : Full 6 C) (hA : ¬p.val ∣ A)
    (hX : X.natAbs=A) (hY : Y.natAbs=J) (hd : Y-X=C)
    {ω x y a b : PadicAlgCl p.val} (hw : hex.Root ω)
    (hx : x^2=X) (hy : y^2=Y) (ha : a^2=y+x) (hb : b^2=y-x) :
    Local .X ω a b (base p.val) := by
  simpa only [debit_zero p hc,sub_zero] using
    unmeasured p h hj (hc.mono (by decide)) hA hX hY hd hw hx hy ha hb

end
end Quartic.OrderFive.Off
end
