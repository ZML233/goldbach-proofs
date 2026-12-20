import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.Tactic
import Conjectures.MathEncyclopedia.LebesgueNagellOddPrime

-- SPDX-License-Identifier: Apache-2.0
-- For OeisA232616.conjecture_2, The Formal Conjectures Authors.
-- Local estimates on the two conjugate factors of z^2 + w = u (with s^2 = -w).

noncomputable section
namespace PowerMinus.Square

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber

def scale (u : ℕ) : ℕ := if 2 ∣ u then 2 else 1

lemma scale_cases (u : ℕ) : scale u = 1 ∨ scale u = 2 := by
  unfold scale; split <;> simp

lemma scale_pos (u : ℕ) : 0 < scale u := by
  rcases scale_cases u with h|h <;> omega

def v2 (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0

def ord (p : Nat.Primes) (u : ℕ) : ℝ := u.factorization p.val

lemma ord_nn (p : Nat.Primes) (u : ℕ) : 0 ≤ ord p u := Nat.cast_nonneg _

lemma ord_zero {p : Nat.Primes} {u : ℕ} (h : ¬ p.val ∣ u) : ord p u = 0 := by
  simp only [ord, Nat.factorization_eq_zero_of_not_dvd h, Nat.cast_zero]

lemma ord_cast (p : Nat.Primes) {u : ℕ} (hu : 0 < u) :
    JExact (u : PadicAlgCl p.val) (ord p u) (ord p u - 1) := by
  rw [ord, Nat.factorization_def u p.property]
  exact JExact.natCast hu.ne'

lemma v2_cast (p : Nat.Primes) : VExact p.val (2 : PadicAlgCl p.val) (v2 p) :=
  VExact.two

variable {p : Nat.Primes} {u w z : ℕ} {M j : ℝ}

private lemma scale_dvd_jet (hp : p.val ∣ u) :
    JExact (scale u : PadicAlgCl p.val) (v2 p) (v2 p - 1) := by
  by_cases h2 : 2 ∣ u
  · rw [scale, ite_eq_left h2, Nat.cast_ofNat]
    exact JExact.two_of (v2_cast p)
  · have hne : p.val ≠ 2 := by rintro h; exact h2 (h ▸ hp)
    rw [scale, ite_eq_right h2, Nat.cast_one, v2, ite_eq_right hne]
    exact JExact.one.mono (by norm_num)

private lemma scale_unit_jet (hp : ¬ p.val ∣ u) :
    JExact (scale u : PadicAlgCl p.val) 0 0 := by
  by_cases h2 : 2 ∣ u
  · have hne : p.val ≠ 2 := by rintro h; apply hp; rwa [h]
    have hv := v2_cast p
    rw [v2, ite_eq_right hne] at hv
    rw [scale, ite_eq_left h2, Nat.cast_ofNat]
    exact (JBound.natCast 2).exact hv
  · rw [scale, ite_eq_right h2, Nat.cast_one]
    exact JExact.one

private lemma high_pair {T Y : PadicAlgCl p.val} {t : ℝ}
    (ht : JExact T t (t-1)) (hy : JExact Y 0 (0-1))
    (hd : JBound (T-Y) 0 0) (ht4 : 4 ≤ t) :
    four.Pays (T+Y) 0 0 ∧ four.Pays Y 0 0 ∧ four.Pays T t 0 := by
  have hbt := ht.bound.mono (show 0 ≤ t by linarith) (show 0 ≤ t-1 by linarith)
  have hby : JBound Y 0 0 := by simpa using hbt.sub hd
  have hY := hby.exact hy.val
  have hX : JExact (T+Y) 0 0 := by
    rw [add_comm]
    simpa using hY.add_of_lt ht.bound (show 0 < t by linarith) |>.mono
      (show (0 : ℝ) ≤ min 0 (t-1) by apply le_min <;> linarith)
  refine ⟨⟨le_rfl,hX.mono (by norm_num),by simpa using hX⟩,
    ⟨le_rfl,hY.mono (by norm_num),by simpa using hY⟩,
    ⟨by linarith,ht,?_⟩⟩
  rw [d_four]
  exact ht.mono (by linarith)

private lemma active (hu : 0 < u) (hz : 0 < z)
    (he : z^2 + w = u) (cop : Nat.Coprime u w) (hp : p.val ∣ u)
    (hM : 4 ≤ M) (ht : M ≤ ord p u - 2 * v2 p)
    {s : PadicAlgCl p.val} (hs : s^2 = -(w : PadicAlgCl p.val)) :
    let T := (s + z) / (scale u : PadicAlgCl p.val)
    let Y := (s - z) / (scale u : PadicAlgCl p.val)
    four.Input M j (T+Y) Y (j * padVal T) ∧
      padVal T + padVal Y = ord p u - 2 * v2 p := by
  intro T Y
  have hnz : ¬ p.val ∣ z := by
    intro h
    have hd := Nat.dvd_sub hp (dvd_pow h (by decide : 2 ≠ 0))
    rw [← he, Nat.add_sub_cancel_left] at hd
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,p.property,hp,hd⟩ cop
  have hjz := ord_cast p hz
  rw [ord_zero hnz] at hjz
  have hj : JExact (s^2 - (z : PadicAlgCl p.val)^2) (ord p u) (ord p u - 1) := by
    rw [hs, show -(w : PadicAlgCl p.val) - z^2 = -(u : PadicAlgCl p.val) by
      rw [← Nat.cast_pow, ← he, Nat.cast_add]; ring]
    exact (ord_cast p hu).neg
  have hδ := scale_dvd_jet hp
  have hd : JBound (T-Y) 0 0 := by
    have hi : ∃ a : ℕ, T-Y = (a : PadicAlgCl p.val) := by
      rcases scale_cases u with h|h
      · exact ⟨2*z, by dsimp [T,Y]; rw [h]; push_cast; ring⟩
      · exact ⟨z, by dsimp [T,Y]; rw [h]; push_cast; ring⟩
    obtain ⟨a,ha⟩ := hi
    rw [ha]
    exact JBound.natCast a
  have hv : 0 ≤ v2 p := by unfold v2; split <;> norm_num
  have hh := hj.peel_sq hjz (v2_cast p) (by linarith) (by linarith)
  have hv4 : 4 ≤ ord p u - v2 p - v2 p := by linarith
  rcases hh with ⟨hY,hT⟩ | ⟨hT,hY⟩
  · have ht0 : JExact T 0 (0-1) := by simpa only [sub_self] using hT.div_loss hδ
    have hy1 := hY.div_loss hδ
    have hd' : JBound (Y-T) 0 0 := by rw [← neg_sub]; exact hd.neg
    obtain ⟨hx, _, hy⟩ := high_pair hy1 ht0 hd' hv4
    rw [add_comm Y] at hx
    rw [ht0.padVal, show padVal Y = _ from hy1.padVal]
    refine ⟨.mk hx hy (min_eq_left (by linarith)) ?_ (Or.inl rfl) le_rfl (by linarith),
      by linarith⟩
    rw [add_sub_cancel_right]
    exact ht0
  · have hy0 : JExact Y 0 (0-1) := by simpa only [sub_self] using hY.div_loss hδ
    have ht1 := hT.div_loss hδ
    obtain ⟨hx,hy,_⟩ := high_pair ht1 hy0 hd hv4
    rw [hy0.padVal, show padVal T = _ from ht1.padVal]
    refine ⟨Fiber.Input.mk (t := ord p u - v2 p - v2 p) hx hy (min_self _) ?_ (Or.inr (by linarith)) le_rfl (by linarith),
      by linarith⟩
    rw [add_sub_cancel_right]
    exact ht1

private lemma root_bound (hw : 0 < w) (ho : Odd w)
    {s : PadicAlgCl p.val} (hs : s^2 = -(w : PadicAlgCl p.val)) :
    ∃ D : ℝ, v2 p ≤ D ∧ D ≤ 1 ∧ D ≤ ord p w + v2 p ∧
       JExact s (ord p w / 2) (ord p w / 2 - D) := by
  have htwo : VExact p.val ((2 : ℕ) : PadicAlgCl p.val) (v2 p) := v2_cast p
  by_cases hp : p.val ∣ w
  · have hne : p.val ≠ 2 := by
      intro h
      rw [h] at hp
      exact ho.not_two_dvd_nat hp
    have hv : v2 p = 0 := by rw [v2, ite_eq_right hne]
    have h1 : 1 ≤ ord p w := by
      unfold ord
      exact_mod_cast p.property.factorization_pos_of_dvd hw.ne' hp
    have hj : JExact (s^2) (ord p w) (ord p w - 1) := by rw [hs]; exact (ord_cast p hw).neg
    exact ⟨1,(v2_cast p).two_le,le_rfl,by linarith,by simpa [hv] using hj.of_pow htwo⟩
  · have hv := (ord_cast p hw).val
    rw [ord_zero hp] at hv ⊢
    have hj : JExact (s^2) 0 (0 - 0) := by
      rw [hs,sub_zero]
      exact ((JBound.natCast w).exact hv).neg
    exact ⟨v2 p,le_rfl,(v2_cast p).two_le,
      by linarith,by simpa using hj.of_pow htwo⟩

private lemma unit_pair {T Y : PadicAlgCl p.val} {e : ℝ}
    (ht : JBound T 0 e) (hy : JBound Y 0 e) (hprod : VExact p.val (T*Y) 0) :
    JExact T 0 e ∧ JExact Y 0 e := by
  have vt := vExact_padVal (left_ne_zero_of_mul hprod.ne)
  have vy := vExact_padVal (right_ne_zero_of_mul hprod.ne)
  have hsum := (vt.mul vy).unique hprod
  have ht0 := vt.bound_iff.mp ht.val
  have hy0 := vy.bound_iff.mp hy.val
  rw [show padVal T = 0 by linarith] at vt
  rw [show padVal Y = 0 by linarith] at vy
  exact ⟨ht.exact vt, hy.exact vy⟩

set_option maxHeartbeats 600000 in
private lemma inactive (hu : 0 < u) (hw : 0 < w) (ho : Odd w)
    (he : z^2 + w = u) (hp : ¬ p.val ∣ u)
    {s : PadicAlgCl p.val} (hs : s^2 = -(w : PadicAlgCl p.val)) :
    let T := (s + z) / (scale u : PadicAlgCl p.val)
    let Y := (s - z) / (scale u : PadicAlgCl p.val)
    four.Input M j (T+Y) Y (-(7/8 * ord p w + v2 p)) ∧
      padVal T + padVal Y = 0 := by
  intro T Y
  have hδ := scale_unit_jet hp
  obtain ⟨D, hd0, hd1, hdw, hj⟩ := root_bound hw ho hs
  let tax := 7/8 * ord p w + v2 p
  let a := v2 p + ord p w / 2
  have hv : 0 ≤ v2 p := by unfold v2; split <;> norm_num
  have hn := ord_nn p w
  have htax : 0 ≤ tax := by unfold tax; linarith
  have ha : 0 ≤ a := by unfold a; linarith
  have hj2 : JExact (2 : PadicAlgCl p.val) (v2 p) 0 :=
    (JBound.natCast 2).exact (v2_cast p)
  have hX : JExact (T+Y) a (a - D) := by
    rw [show T+Y = 2*s / (scale u : PadicAlgCl p.val) by dsimp [T,Y]; ring]
    have hb := (hj2.mul hj).div hδ
    rw [sub_zero] at hb
    exact hb.mono (le_min (by unfold a; linarith)
      (by rw [neg_zero,zero_add]; apply le_min <;> unfold a <;> linarith))
  have hpay : four.Pays (T+Y) a tax := by
    refine ⟨ha,hX.mono (by linarith),?_⟩
    rw [d_four]
    exact hX.mono (by unfold a tax; linarith)
  let E := min 1 tax
  have he0 : 0 ≤ E := le_min zero_le_one htax
  have he1 : E ≤ 1 := min_le_left _ _
  have het : E ≤ tax := min_le_right _ _
  have hse : JBound s 0 (0-E) := by
    refine hj.bound.mono (by linarith) ?_
    have : D - ord p w / 2 ≤ E :=
      le_min (by linarith) (by unfold tax; linarith)
    linarith
  have hze : JBound (z : PadicAlgCl p.val) 0 (0-E) :=
    (JBound.natCast z).mono le_rfl (by linarith)
  have hδe := hδ.mono (show 0-E ≤ 0 by linarith)
  have hT : JBound T 0 (0-E) := by simpa only [sub_zero] using (hse.add hze).div_loss hδe
  have hY : JBound Y 0 (0-E) := by simpa only [sub_zero] using (hse.sub hze).div_loss hδe
  have hprod : VExact p.val (T*Y) 0 := by
    have hju := (ord_cast p hu).val.neg
    rw [ord_zero hp] at hju
    have hp' : (s + z) * (s - z) = -(u : PadicAlgCl p.val) := by
      rw [← sq_sub_sq, hs, ← Nat.cast_pow, ← he, Nat.cast_add]
      ring
    dsimp only [T,Y]
    rw [div_mul_div_comm,hp']
    simpa using hju.div (hδ.val.mul hδ.val)
  obtain ⟨ht0,hy0⟩ := unit_pair hT hY hprod
  have hpayY : four.Pays Y 0 tax :=
    ⟨le_rfl,hy0.mono (by linarith),hy0.mono (by rw [zero_div]; linarith)⟩
  refine ⟨Fiber.Input.mk (t := 0) hpay hpayY (min_eq_right ha) ?_
    (Or.inl rfl) htax (by unfold tax; linarith), ?_⟩
  · rw [add_sub_cancel_right]
    exact ht0.mono (by linarith)
  · rw [ht0.padVal, hy0.padVal, zero_add]

def fee (u : ℕ) (j : ℝ) : ℝ := if 2 ∣ u then j else 1

def localGain (p : Nat.Primes) (u w : ℕ) (j : ℝ) (T : PadicAlgCl p.val) : ℝ :=
  if p.val ∣ u then j * padVal T else -(7/8 * ord p w + v2 p)

theorem local_pair (hu : 0 < u) (hw : 0 < w) (ho : Odd w) (hz : 0 < z)
    (he : z^2 + w = u) (cop : Nat.Coprime u w)
    (hM : 4 ≤ M) (ht : p.val ∣ u → M ≤ ord p u - 2 * v2 p)
    {s : PadicAlgCl p.val} (hs : s^2 = -(w : PadicAlgCl p.val)) :
    let T := (s + z) / (scale u : PadicAlgCl p.val)
    let Y := (s - z) / (scale u : PadicAlgCl p.val)
    four.Input M j (T+Y) Y (localGain p u w j T) ∧
      2 * (j / 2 * ord p u - (7/8 * ord p w + fee u j * v2 p)) ≤
        localGain p u w j T + localGain p u w j (-Y) := by
  intro T Y
  by_cases hp : p.val ∣ u
  · obtain ⟨hi,hsum⟩ := active (j := j) hu hz he cop hp hM (ht hp) hs
    have hf : fee u j * v2 p = j * v2 p := by
      by_cases h2 : p.val = 2
      · have hd : 2 ∣ u := by rwa [h2] at hp
        rw [fee, ite_eq_left hd]
      · rw [v2,ite_eq_right h2,mul_zero,mul_zero]
    have hneg : padVal (-Y) = padVal Y := by simp [padVal]
    simp only [localGain, ite_eq_left hp, hneg, hf]
    refine ⟨hi, ?_⟩
    change padVal T + padVal Y = _ at hsum
    linarith only [congrArg (fun r => j*r) hsum,ord_nn p w]
  · have hf : fee u j * v2 p = v2 p := by
      by_cases h2 : p.val = 2
      · have hd : ¬ 2 ∣ u := by rwa [h2] at hp
        rw [fee, ite_eq_right hd, one_mul]
      · rw [v2,ite_eq_right h2,mul_zero]
    simp only [localGain, ite_eq_right hp, hf, ord_zero hp]
    exact ⟨(inactive (M := M) (j := j) hu hw ho he hp hs).1, by linarith⟩

end PowerMinus.Square
end
