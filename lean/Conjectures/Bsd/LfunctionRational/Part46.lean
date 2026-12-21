import Conjectures.Bsd.LfunctionRational.Part40
import Conjectures.Bsd.LfunctionRational.Part45

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Tint -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

inductive Tint (m : Span X) : X → X → Prop
  | base {a b} : a ≠ 0 → b ≠ 0 → a / b - 1 ∈ m → Tint m a b
  | symm {a b} : Tint m a b → Tint m b a
  | trans {a b c} : Tint m a b → Tint m b c → Tint m a c
  | mul {a b c d} : Tint m a b → Tint m c d → Tint m (a * c) (b * d)

lemma puff_ne (g : CX) {a : X} (ha : a ≠ 0) : g • a ≠ 0 := by
  intro h
  apply ha
  rw [← inv_smul_smul g a,h,smul_zero]

lemma puff_div (g : CX) (a b : X) : g • (a/b) = g • a / g • b :=
  map_div₀ (companion g) a b

namespace Tint

variable {R m : Span X} {a b c d : X}

private lemma nz (h : Tint m a b) : a ≠ 0 ∧ b ≠ 0 := by
  induction h with
  | base x y => exact ⟨x,y⟩
  | symm _ x => exact x.symm
  | trans _ _ x y => exact ⟨x.1,y.2⟩
  | mul _ _ x y => exact ⟨mul_ne_zero x.1 y.1,mul_ne_zero x.2 y.2⟩

lemma left (h : Tint m a b) : a ≠ 0 := h.nz.1
lemma right (h : Tint m a b) : b ≠ 0 := h.nz.2

lemma make (r : Local R m) (h : a / b - 1 ∈ m) : Tint m a b :=
  base (by exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (Weave.slash a b) (Weave.co X); (fun h ↦ (Local.prime r).3 (Weave.forward (Weave.s_one X) m h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.backward (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.triangleY _d0 (Weave.co X) (Weave.slash a b) (Weave.minus_eq (Weave.slash a b) (Weave.co X))) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a b)) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b)) (Weave.s_zero X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a b)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b))) (Weave.slash_atom a b)) (Classical.byContradiction fun h ↦ h_1 fun h_2 ↦ h (Weave.memBackward a (Weave.s_zero X) ((Weave.van_iff a).mpr h_2))) (Weave.m_swap (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b)) m (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b)) m))) (Weave.memBackward _d0 m h))))) (by exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.minus (Weave.slash a b) (Weave.co X); (fun h ↦ (Local.prime r).3 (Weave.forward (Weave.s_one X) m h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.backward (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.triangleY _d0 (Weave.co X) (Weave.slash a b) (Weave.minus_eq (Weave.slash a b) (Weave.co X))) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a b)) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_zero X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash a b)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv b))) (Weave.slash_atom a b)) (Weave.memBackward (Weave.inv b) (Weave.s_zero X) ((Weave.van_iff (Weave.inv b)).mpr (Weave.invVan b ((Weave.van_iff b).mp (Weave.memForward b (Weave.s_zero X) (Classical.byContradiction fun h ↦ h_1 fun h_2 ↦ h (Weave.memBackward b (Weave.s_zero X) ((Weave.van_iff b).mpr h_2)))))))) (Weave.m_swap (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) m (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) m))) (Weave.memBackward _d0 m h))))) h

private lemma pair (r : Local R m) {a b : X} (x : a-1 ∈ m) (y : b-1 ∈ m) :
    a*b-1 ∈ m := by
  rw [← sub_add_sub_cancel (a*b) a, ← mul_sub_one]
  exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus b (Weave.co X); let _d1 := Weave.times a _d0; let _d2 := Weave.minus a (Weave.co X); let _d3 := Weave.plus _d1 _d2; have _d4 := Weave.memBackward _d2 m x; have _d5 := Local.prime r; (fun h_1 ↦ h (Weave.memForward _d3 m h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.triangleZ _d1 _d2 _d3 (Weave.plus_eq _d1 _d2)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0))) (atom_mul a _d0)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) (Weave.s_one X) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.triangleZ _d2 (Weave.co X) a (Weave.minus_eq a (Weave.co X))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (Weave.s_one X) R m _d4 (Weave.backward m R _d5.2.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) R (Weave.s_one X) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one)) (Weave.backward (Weave.s_one X) R _d5.1.1))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) R m m (Weave.memBackward _d0 m y) (Weave.m_swap R m m _d5.2.1))) _d4))

lemma read (h : Tint m a b) (r : Local R m) : a / b - 1 ∈ m := by
  induction h with
  | base _ _ e => exact e
  | symm h e =>
    rw [← inv_div, ← one_div, div_sub_one (div_ne_zero h.left h.right)]
    focus (rename_i _ri0 _ri1; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.co X) (Weave.slash _ri0 _ri1); let _d1 := Weave.slash _d0 (Weave.slash _ri0 _ri1); let _d2 := Weave.inv (Weave.slash _ri0 _ri1); let _d3 := Weave.minus (Weave.slash _ri0 _ri1) (Weave.co X); have _d4 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)); have _d5 := Weave.memBackward _d3 m e; have _d6 := Local.prime r; have _d7 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)); have _d8 := Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chordSame (Weave.slash _ri0 _ri1) (Weave.co X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chord0 (Weave.slash _ri0 _ri1) (Weave.co X)) (Weave.chordFlip (Weave.co X) (Weave.slash _ri0 _ri1) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.chord0 (Weave.co X) (Weave.slash _ri0 _ri1))))); (fun h_1 ↦ h (Weave.memForward _d1 m h_1)) (Weave.m_prod' (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) R (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) (Weave.slash_atom _d0 (Weave.slash _ri0 _ri1))) (Weave.memBackward _d2 R (Weave.local_inv R m (Weave.slash _ri0 _ri1) r (Weave.memForward (Weave.slash _ri0 _ri1) R (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash _ri0 _ri1)) (Weave.s_one X) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.triangleZ _d3 (Weave.co X) (Weave.slash _ri0 _ri1) (Weave.minus_eq (Weave.slash _ri0 _ri1) (Weave.co X))) (_d4 (Weave.s_one X) R m _d5 (Weave.backward m R _d6.2.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) R (Weave.s_one X) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one)) (Weave.backward (Weave.s_one X) R _d6.1.1)))) fun h ↦ (fun h ↦ (fun h ↦ _d6.3 (Weave.forward (Weave.s_one X) m h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.backward (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash _ri0 _ri1)) (Weave.triangleZ _d0 (Weave.slash _ri0 _ri1) (Weave.co X) (Weave.minus_eq (Weave.co X) (Weave.slash _ri0 _ri1))) (_d7 (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d8 _d5) h))) (Weave.memBackward (Weave.slash _ri0 _ri1) m h))) (_d7 R m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d3)) _d8 (_d4 R m m _d5 (Weave.m_swap R m m _d6.2.1))))))
  | trans h _ x y =>
    rw [← div_mul_div_cancel₀ h.right]
    exact pair r x y
  | mul _ _ x y =>
    rw [mul_div_mul_comm]
    exact pair r x y

lemma refl (ha : a ≠ 0) : Tint m a a := base ha ha (by simp [ha])
lemma one : Tint m 1 1 := refl one_ne_zero

lemma inv (h : Tint m a b) : Tint m a⁻¹ b⁻¹ := by
  convert h.symm.mul (refl (mul_ne_zero (inv_ne_zero h.left) (inv_ne_zero h.right))) using 1
  · rw [mul_comm _ b⁻¹, mul_inv_cancel_left₀ h.right]
  rw [mul_inv_cancel_left₀ h.left]

lemma div (h : Tint m a b) (k : Tint m c d) : Tint m (a/c) (b/d) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]; exact h.mul k.inv

lemma pow (h : Tint m a b) (n : ℕ) : Tint m (a^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma cancel (h : Tint m (a * b) (a * c)) : Tint m b c := by
  have ne : a ≠ 0 := left_ne_zero_of_mul h.left
  simpa only [mul_div_cancel_left₀ _ ne] using h.div (refl ne)

lemma ratio (h : Tint m a b) : Tint m (a/b) 1 := by
  simpa only [div_self h.right] using h.div (refl h.right)

lemma mono {m'} (h : Tint m a b) (le : m ≤ m') : Tint m' a b := by
  induction h with
  | base x y e => exact base x y (le e)
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | mul _ _ h k => exact h.mul k

lemma move {m'} {g : CX} (h : Tint m a b) (s : Sends g m m') :
    Tint m' (g • a) (g • b) := by
  induction h with
  | base x y e =>
    refine base (puff_ne _ x) (puff_ne _ y) ?_
    simpa only [smul_sub,smul_one,puff_div] using s e
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | mul _ _ h k =>
    rw [smul_mul',smul_mul']
    exact h.mul k

end Tint


abbrev Hue := Additive ℂˣ


def dye (u : Hue) := constX (u.toMul : ℂ)

lemma dye_ne (u : Hue) : dye u ≠ 0 :=
  (map_ne_zero _).mpr u.toMul.ne_zero

lemma dye_zero : dye 0 = 1 := map_one _

lemma dye_add (u v : Hue) : dye (u + v) = dye u * dye v :=
  map_mul constX (u.toMul : ℂ) (v.toMul : ℂ)

lemma dye_neg (u : Hue) : dye (-u) = (dye u)⁻¹ := by simp [dye]

lemma dye_pow (u : Hue) (n : ℕ) : dye (n • u) = dye u ^ n := by simp [dye]

lemma dye_injective : Function.Injective dye :=
  fun _ _ h => Additive.toMul.injective (Units.ext (constX.injective h))

variable {n : ℕ} {u : Hue}


def Cool (q : Primes) (n : ℕ) := ¬ q.val ∣ n

lemma chill {p : Primes} (h : p ≠ q) (k : ℕ) : Cool q (p.val ^ k) :=
  fun d => h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp
    (q.2.dvd_of_dvd_pow d)).symm)

lemma Cool.ne (c : Cool q n) : n ≠ 0 :=
  fun e => c (e ▸ dvd_zero _)

lemma Cool.pos (c : Cool q n) : 0 < n := Nat.pos_of_ne_zero c.ne

lemma Cool.nat (c : Cool q n) : v q n = 1 := by
  obtain ⟨a,b,e⟩ := (q.2.coprime_iff_not_dvd.mpr c).isCoprime
  have hnat (k : ℕ) : v q k ≤ 1 := by
    induction k with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ]; exact (v_nonarch q _ _).trans (max_le ih (by simp))
  have hint (z : ℤ) : v q z ≤ 1 := by
    rcases Int.natAbs_eq z with h | h
    · rw [h]; simpa using hnat z.natAbs
    · rw [h, Int.cast_neg, (v q).map_neg]; simpa using hnat z.natAbs
  have he : (a : ℂ) * q.val + b * n = 1 := by exact_mod_cast e
  have h1 : (1 : ℝ) ≤ max (v q ((a : ℂ) * q.val)) (v q ((b : ℂ) * n)) := by
    rw [← (v q).map_one, ← he]; exact v_nonarch q _ _
  have hlt : v q ((a : ℂ) * q.val) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_left ((v q).nonneg _) (hint a)).trans_lt (v_p_lt_one q)
  have hge : 1 ≤ v q n := by
    have h2 : 1 ≤ v q ((b : ℂ) * n) := (le_max_iff.mp h1).resolve_left hlt.not_ge
    rw [map_mul] at h2
    exact h2.trans (mul_le_of_le_one_left ((v q).nonneg _) (hint b))
  exact le_antisymm (hnat n) hge

lemma Cool.snow (c : Cool q n) (h : n • u = 0) :
    (u.toMul : ℂ) ∈ snow q ∧ v q (u.toMul : ℂ) = 1 := by
  have e : (u.toMul : ℂ) ^ n = 1 := by
    simpa using congrArg (fun w : Hue => (w.toMul : ℂ)) h
  have hv := congrArg (v q) e
  rw [map_pow, map_one] at hv
  exact ⟨roots_away c _ e, (pow_eq_one_iff_of_nonneg ((v q).nonneg _) c.ne).mp hv⟩

lemma dye_tors (h : n • u = 0) : dye u ^ n = 1 := by
  rw [← dye_pow,h,dye_zero]

lemma dyed {x : X} (p : 0 < n) (h : x ^ n = 1) :
    ∃ u, n • u = 0 ∧ x = dye u := by
  obtain ⟨c,rfl⟩ := FieldChart.const_of_alg (x := x)
    (IsAlgebraic.of_pow p (by rw [h]; exact isAlgebraic_one))
  have ne : c ≠ 0 := by
    rintro rfl
    simp [p.ne'] at h
  refine ⟨Additive.ofMul (Units.mk0 c ne), dye_injective ?_, rfl⟩
  rw [dye_pow,dye_zero]; exact h


structure Fine (q : Primes) (K R m : Span X) : Prop where
  safe : Safe K
  le : R ≤ K
  ring : Local R m
  root : RootClosed K R
  snowO {c} : c ∈ snow q → v q c ≤ 1 → constX c ∈ R

namespace Fine

variable {K R m : Span X} {x y : X} (t : Fine q K R m)
include t

lemma snow_unit {c} (hc : c ∈ snow q) (e : v q c = 1) : UnitAt R (constX c) :=
  ⟨(map_ne_zero _).mpr ((v q).pos_iff.mp (e ▸ zero_lt_one)), t.snowO hc e.le, by
    rw [← map_inv₀]
    exact t.snowO (inv_mem hc) (by simp [e])⟩

lemma nat_unit (c : Cool q n) : UnitAt R (n : X) := by
  rw [← map_natCast constX]
  exact t.snow_unit (natCast_mem _ _) c.nat

lemma dye_unit (c : Cool q n) (h : n • u = 0) : UnitAt R (dye u) :=
  t.snow_unit (c.snow h).1 (c.snow h).2

lemma rigid (c : Cool q n) (h : Tint m x y) (eq : x^n = y^n) : x = y := by
  have : x/y - 1 ∈ (0 : Span X) :=
    depower t.ring (t.nat_unit c) (by exact (Weave.m_swap (Weave.s_zero X) R (Weave.s_zero X) (Weave.m_zero R (Weave.s_zero X)))) (by exact (Classical.byContradiction fun h ↦ have _d0 := Weave.backward (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one); have _d1 := Weave.backward (Weave.s_one X) R (Local.prime t.ring).1.1; let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))); (fun h ↦ Weave.nonzero X (Weave.forward (Weave.s_one X) (Weave.s_zero X) h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) _d0 (Classical.byContradiction fun h_1 ↦ h (UnitAt.mk (fun h ↦ h_1 (Weave.memBackward (Weave.co X) (Weave.s_zero X) ((Weave.van_iff (Weave.co X)).mpr h))) (Weave.memForward (Weave.co X) R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) R (Weave.s_one X) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one)) _d1)) (Weave.memForward (Weave.inv (Weave.co X)) R (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))) (Weave.s_one X) R _d2 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))) _d2 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) _d0 (Weave.ident _d2))) (Weave.m_pre _d2 (Weave.s_one X) R (Weave.s_one X) (Weave.backward _d2 (Weave.s_one X) (Weave.inv_le (Weave.co X))) _d1)))))))) (h.read t.ring)
      (by rw [div_pow,eq,div_self (pow_ne_zero _ h.right),one_pow,sub_self]
          exact zero_mem _)
  exact (div_eq_one_iff_eq h.right).mp (by exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.slash x y) (Weave.co X); (fun h_1 ↦ h ((Weave.eqEl (Weave.slash x y) (Weave.co X)).mp ((Weave.van_iff _d0).mp (Weave.memForward _d0 (Weave.s_zero X) h_1)))) (Weave.memBackward _d0 (Weave.s_zero X) this)))

lemma unique (c : Cool q n) {w : Hue} (a : n • u = 0) (b : n • w = 0)
    (h : Tint m (dye u) (dye w)) : u = w :=
  dye_injective (t.rigid c h ((dye_tors a).trans (dye_tors b).symm))

lemma prod {ι : Type*} {s : Finset ι} {f : ι → X} (r : ∀ i ∈ s, f i ∈ R)
    (h : ∏ i ∈ s, f i ∈ m) : ∃ i ∈ s, f i ∈ m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at h; exact (Classical.byContradiction fun h_1 ↦ (fun h ↦ (Local.prime t.ring).3 (Weave.forward (Weave.s_one X) m h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.backward (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one)) (Weave.memBackward (Weave.co X) m h)))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at h
    simp only [Finset.forall_mem_insert, Finset.exists_mem_insert] at *
    exact (t.ring.prime.prime r.1 (t.ring.box.prod_mem r.2) h).imp_right (ih r.2)

lemma compare (c : Cool q n) (hx : x ∈ K) (hy : y ∈ K) (h : Tint m (x^n) (y^n)) :
    ∃ u, n • u = 0 ∧ Tint m x (y * dye u) := by
  have d := h.read t.ring
  rw [← div_pow] at d
  have a := t.root (show x / y ∈ K by exact (Classical.byContradiction fun h ↦ have _d0 := t.safe; (fun h_1 ↦ h (Weave.memForward (Weave.slash x y) K h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash x y)) (Weave.s_one X) K (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) K (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash x y)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y))) (Weave.slash_atom x y)) (Weave.memBackward x K hx) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv y)) K K K (Weave.memBackward (Weave.inv y) K (Weave.safe_inv K y _d0 (Weave.memForward y K (Weave.memBackward y K hy)))) _d0.1.2)))) c.pos (by exact (Classical.byContradiction fun h ↦ let _d0 := Weave.pow (Weave.slash x y) n; let _d1 := Weave.minus _d0 (Weave.co X); have _d2 := Local.prime t.ring; (fun h_1 ↦ h (Weave.memForward _d0 R h_1)) (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) R (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.triangleZ _d1 (Weave.co X) _d0 (Weave.minus_eq _d0 (Weave.co X))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) R m (Weave.memBackward _d1 m d) (Weave.backward m R _d2.2.2)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) R (Weave.s_one X) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one)) (Weave.backward (Weave.s_one X) R _d2.1.1)))))
  have : NeZero n := ⟨c.ne⟩
  have e := IsPrimitiveRoot.pow_sub_pow_eq_prod_sub_mul (x/y) 1 c.pos
    ((zeta_primitive n).map_of_injective constX.injective)
  simp only [one_pow,mul_one] at e
  rw [e] at d
  obtain ⟨z,hz,f⟩ := t.prod (fun z hz => by
    obtain ⟨u,hu,rfl⟩ := dyed c.pos ((Polynomial.mem_nthRootsFinset c.pos 1).mp hz)
    exact sub_mem a (t.dye_unit c hu).mem) d
  obtain ⟨u,hu,rfl⟩ := dyed c.pos ((Polynomial.mem_nthRootsFinset c.pos 1).mp hz)
  refine ⟨_,hu,Tint.make t.ring ?_⟩
  rw [← div_div,div_sub_one (dye_ne u)]
  exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.slash x y) (dye u); let _d1 := Weave.slash _d0 (dye u); (fun h_1 ↦ h (Weave.memForward _d1 m h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) m (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (dye u))) m (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (dye u)))) (Weave.slash_atom _d0 (dye u))) (Weave.memBackward _d0 m f) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (dye u))) m m R (Weave.memBackward (Weave.inv (dye u)) R (dye_unit t c hu).3) (Local.prime t.ring).2.1)))

lemma dye_mem (c : Cool q n) (h : n • u = 0) : dye u ∈ K :=
  t.le (t.dye_unit c h).mem

end Fine

lemma Tint.twist {m : Span X} {f x : X} (h : Tint m f (x^n)) (e : n • u = 0) :
    Tint m f ((x * dye u)^n) := by rw [mul_pow,dye_tors e,mul_one]; exact h

namespace Fine

variable {K R m l : Span X} {f x y : X} (t : Fine q K R (m+l))
include t

lemma color (c : Cool q n) (hx : x ∈ K) (hy : y ∈ K)
    (a : Tint m f (x^n)) (b : Tint l f (y^n)) :
    ∃ u, n • u = 0 ∧ Tint (m+l) y (x * dye u) :=
  t.compare c hy hx ((b.symm.mono (by exact (Weave.forward l (Weave.s_add m l) (Weave.backward l (Weave.s_add m l) (Weave.addRight m l))))).trans (a.mono (by exact (Weave.forward m (Weave.s_add m l) (Weave.backward m (Weave.s_add m l) (Weave.addLeft m l))))))

lemma align (c : Cool q n) (hx : x ∈ K) (hy : y ∈ K)
    (a : Tint m f (x^n)) (b : Tint l f (y^n)) :
    ∃ z ∈ K, Tint l f (z^n) ∧ Tint (m+l) z x := by
  obtain ⟨u,e,h⟩ := t.compare c hx hy ((a.symm.mono (by exact (Weave.forward m (Weave.s_add m l) (Weave.backward m (Weave.s_add m l) (Weave.addLeft m l))))).trans (b.mono (by exact (Weave.forward l (Weave.s_add m l) (Weave.backward l (Weave.s_add m l) (Weave.addRight m l))))))
  exact ⟨_,t.safe.box.mul_mem hy (t.dye_mem c e),b.twist e,h.symm⟩

end Fine

variable [FiberAPI] {A : Page q}

namespace Page

lemma Point.fine (x : A.Point) : Fine q A.F x.R x.m :=
  ⟨A.safe,x.le,x.ring,A.fabric.rroot x,fun h s => x.constants (A.snowO h s)⟩

abbrev Panel.dust (i : A.Panel) := i.W * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z))

lemma Panel.fine (i : A.Panel) : Fine q A.F i.W i.dust :=
  ⟨A.safe,i.tick.le,i.tick.ring,i.tick.root,fun h s => i.tick.mem.mpr
    ⟨A.O_le (A.snowO h s), i.sail.bound (A.snowO h s)⟩⟩

lemma Point.edge_fine (x : A.Point) {i : A.Panel} (h : x.R ≤ i.W) :
    Fine q A.F (x.R + i.dust) (x.m + i.dust) :=
  ⟨A.safe, by focus (rename_i _ri0; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_mul i.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); let _d1 := Weave.s_add x.1 _d0; (fun h ↦ h_1 (Weave.forward _d1 A.F h)) (Weave.m_pre _d1 (Weave.s_one X) A.F i.1 (Weave.m_join _d1 (Weave.s_one X) i.1 x.1 _d0 (Weave.ident _d1) (Weave.backward x.1 i.1 h) (Weave.backward _d0 i.1 (Local.prime (Panel.fine i).ring).2.2)) (Weave.backward i.1 A.F (Panel.fine i).le)))), edge_local x.ring i.fine.ring h,
    A.fabric.edge_root A.smooth h, fun a b => by focus (rename_i _ri0 _ri1; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.s_mul i.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (A.z)); let _d1 := Weave.s_add x.1 _d0; (fun h_1 ↦ h (Weave.memForward (DFunLike.coe constX _ri1) _d1 h_1)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe constX _ri1)) (Weave.s_one X) _d1 x.1 (Weave.memBackward (DFunLike.coe constX _ri1) x.1 ((fine x).snowO a b)) (Weave.backward x.1 _d1 (Weave.addLeft x.1 _d0)))))⟩

lemma dust_le (A : Page q) (s : Sail q) : (A.panel s).dust ≤ s.dust :=
  fun _ h => s.mem_dust.mpr ((A.tick s).vanishes.mp h).2

end Page

omit [FiberAPI] in
lemma safe_all : Safe (⊤ : Span X) :=
  ⟨⟨le_top,le_top⟩,fun _ _ => Span.mem_top _⟩

lemma Sail.fine (s : Sail q) : Fine q ⊤ s.heart s.dust :=
  ⟨safe_all,le_top,s.center_ring,s.heart_root,fun _ e => s.mem_heart.mpr (by rwa [s.const])⟩

lemma Seat.fine (r : Seat q) : Fine q ⊤ r.heart r.dust :=
  ⟨safe_all,le_top,r.center_ring,r.heart_root,fun h e =>
    r.mem_heart.mpr (Filter.Eventually.of_forall fun _ => (Page.Point.fine _).snowO h e)⟩

lemma Seat.OverKnot.edge_fine {r : Seat q} (k : r.OverKnot) (s : Sail q) :
    Fine q ⊤ (r.heart + s.dust) (r.dust + s.dust) :=
  ⟨safe_all,le_top,k.edge s,k.root s,fun h e => by focus (rename_i _ri0 _ri1; exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.s_add r.heart (Silk.core s.w); (fun h ↦ h_1 (Weave.memForward (DFunLike.coe constX _ri1) _d0 h)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (DFunLike.coe constX _ri1)) (Weave.s_one X) _d0 r.heart (Weave.memBackward (DFunLike.coe constX _ri1) r.heart ((fine r).snowO h e)) (Weave.backward r.heart _d0 (Weave.addLeft r.heart (Silk.core s.w))))))⟩

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Octave -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}


def Octave (p : Primes) (n : ℕ) := ∃ k : ℕ, n = p.val ^ k

namespace Octave

lemma one : Octave p 1 := ⟨0,(pow_zero _).symm⟩
lemma pow (p : Primes) (k) : Octave p (p.val ^ k) := ⟨k,rfl⟩

lemma pos (e : Octave p n) : 0 < n := by
  obtain ⟨_,rfl⟩ := e; exact pow_pos p.2.pos _

lemma ne (e : Octave p n) : n ≠ 0 := e.pos.ne'

lemma mul (e : Octave p n) (h : Octave p d) : Octave p (n*d) := by
  obtain ⟨_,rfl⟩ := e; obtain ⟨_,rfl⟩ := h; exact ⟨_,(pow_add ..).symm⟩

lemma cool (e : Octave p n) (h : p ≠ q) : Cool q n := by
  obtain ⟨_,rfl⟩ := e; exact chill h _

end Octave

lemma rerep {g} (r : Rep n w f) (s : Rep n w g) (h : n ≠ 0) :
    ∃ a, a ≠ 0 ∧ f = g * a ^ n := by
  obtain ⟨a,e⟩ := (r.eq_iff s h).mp rfl
  exact ⟨a, by rintro rfl; exact (div_ne_zero r.ne s.ne) (e.symm.trans (zero_pow h)), by rw [e,mul_div_cancel₀ _ s.ne]⟩


def hushAt (p : Primes) (m : Span X) : AddSubgroup (V p) where
        carrier := {w | ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ x, Tint m f (x^n)}
        zero_mem' := ⟨_,.one,_,.one,1,by rw [one_pow]; exact .one⟩
        neg_mem' := by
          rintro _ ⟨_,e,_,r,x,h⟩
          exact ⟨_,e,_,r.neg,x⁻¹,by rw [inv_pow]; exact h.inv⟩
  /- -/ add_mem' := by
          rintro _ _ ⟨n,e,_,r,x,h⟩ ⟨d,k,_,s,y,g⟩
          have t := s.raise n
          rw [mul_comm] at t
          refine ⟨_,e.mul k,_,(r.raise d).add t,x*y,?_⟩
          rw [mul_pow,pow_mul x,pow_mul' y]
          exact (h.pow d).mul (g.pow n)

lemma hush_at {m x} (e : Octave p n) (r : Rep n w f) (h : Tint m f (x^n)) :
    w ∈ hushAt p m :=
  ⟨_,e,_,r,_,h⟩

lemma Fine.hushed {R m} (t : Fine q ⊤ R m) (pq : p ≠ q) (h : w ∈ hushAt p m)
    (ne : n ≠ 0) (r : Rep n w f) :
    ∃ x, Tint m f (x^n) := by
  obtain ⟨d,e,g,s,x,h⟩ := h
  have r' := r.raise d
  rw [mul_comm] at r'
  obtain ⟨a,ha,z⟩ := rerep r' (s.raise n) (mul_ne_zero e.ne ne)
  have : Tint m (f ^ d) (((x*a)^n)^d) := by
    rw [z,← pow_mul',mul_pow,pow_mul x]
    exact (h.pow n).mul (Tint.refl (pow_ne_zero _ ha))
  obtain ⟨u,_,k⟩ := t.compare (e.cool pq) (Span.mem_top _) (Span.mem_top _) this
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (u.toMul : ℂ) (Nat.pos_of_ne_zero ne)
  exact ⟨x*a*constX c, by rw [mul_pow,← map_pow,hc]; exact k⟩


abbrev asleep (p q : Primes) := hushAt p (mast q).dust

lemma helm_cv (g : Reel q) : cxCV (helm g) = Glacier.tab q g.1 (Reel.det g) :=
  Duo.ext (show (helm g).ga = hereG q _ by rw [helm_ga,hereG_kin])
    (show resC (helm g).base = 1 by rw [helm_base,map_one])

lemma dawn_cv (q) : cxCV (dawn q) = Glacier.skid q := gust_cv ..

variable [FiberAPI]

lemma Sends.hush {a : CX} {l m} (s : Sends a l m) (h : w ∈ hushAt p l) :
    cxCV a • w ∈ hushAt p m := by
  obtain ⟨_,e,_,r,x,h⟩ := h
  exact hush_at e (r.smul a) (x := a • x) (by rw [← smul_pow']; exact h.move s)

namespace Asleep

lemma residue (a : CV) (τ) (b : a.base = North.loc q τ) (up : (evG q a.ga).c = 0)
    (w : V p) (h : w ∈ asleep p q) :
    a • w ∈ asleep p q := by
  have g := gust_mem a τ b
  have h := ((mast q).dust_move g).hush h
  rwa [Mast.pinned g up, gust_cv] at h

lemma normalized (q) (w : V p) :
    ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ glow q f = 1 := by
  obtain ⟨_,_,k,f,r,_⟩ := at_cover w
  have e := Octave.pow p k
  obtain ⟨c,_,h⟩ := Passive.gauss_value (reduces q).nonarch
    (show f⁻¹ ∈ based ⊤ by rw [based_top]; trivial)
  obtain ⟨a,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c e.pos
  rw [← glow_eq, ← glow_const,map_pow] at h
  have ne : constX a ≠ 0 := fun ha => by
    rw [ha, zero_pow e.pos.ne', map_zero] at h
    exact ((glow q).pos (inv_ne_zero r.ne)).ne' h
  exact ⟨_, e, _, r.shift ne, by
    rw [map_mul, ← h, map_inv₀]
    exact mul_inv_cancel₀ ((glow q).pos r.ne).ne'⟩

lemma power (a : CX) (d : ℕ) (law : ∀ f, glow q f ≤ 1 → glow q (a • f - f^d) < 1)
    (w : V p) : cxCV a • w - d • w ∈ asleep p q := by
  obtain ⟨_,e,_,r,h⟩ := normalized q w
  refine hush_at e ((r.smul a).sub (r.nsmul d)) (x := 1) ?_
  rw [one_pow]
  apply Tint.make (mast q).center_ring
  rw [div_one,div_sub_one (pow_ne_zero _ r.ne),(mast q).mem_dust]
  change glow q _ < 1
  simp [h,law _ h.le]

lemma upper (w : V p) (x) :
    Glacier.slot q _ (GL2.det_upper x) • w - w ∈ asleep p q := by
  simpa only [leeward,stride_cv,one_smul] using
    power (q := q) (leeward x) 1 (fun _ => by rw [pow_one]; exact leeward_small x) w

lemma inert (w : V p) (τ) (i : τ ∈ inertia q) :
    Glacier.bow q τ i • w - w ∈ asleep p q := by
  simpa only [croon_cv i,one_smul] using
    power (q := q) (croon q τ) 1 (fun _ => by rw [pow_one]; exact croon_small i) w

lemma froben (w : V p) :
    Glacier.skid q • w - q.val • w ∈ asleep p q := by
  rw [← dawn_cv]
  exact power _ _ (fun _ => Dawn.power) w

lemma every (h : w ∈ Glacier.invisible q (asleep p q)) (s : Sail q) :
    w ∈ hushAt p s.dust := by
  obtain ⟨g,rfl⟩ := whirl_cover s
  have k := h _ (Reel.det g⁻¹)
  rw [← helm_cv,map_inv,map_inv] at k
  simpa only [smul_inv_smul,whirl] using ((mast q).dust_move (helm_harbor g)).hush k

end Asleep
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Tableau -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

lemma Sends.add {a : CX} {R S R' S' : Span X} (h : Sends a R R') (k : Sends a S S') :
    Sends a (R+S) (R'+S') := by
  intro x z
  obtain ⟨_,r,_,s,rfl⟩ := Span.mem_add.mp z
  rw [smul_add]
  exact Span.mem_add.mpr ⟨_,h r,_,k s,rfl⟩

variable [FiberAPI]


def Tableau (r t : Seat q) (w : V p) (c : Sail q → Hue) : Prop :=
  ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ a b,
    Tint r.dust f (a^n) ∧ Tint t.dust f (b^n) ∧
    ∀ s, n • c s = 0 ∧ ∃ d,
      Tint s.dust f (d^n) ∧
      Tint (r.dust + s.dust) d a ∧
      Tint (t.dust + s.dust) d (b * dye (c s))

namespace Tableau

variable {r t : Seat q} {c e : Sail q → Hue}

lemma add {z} (h : Tableau r t w c) (k : Tableau r t z e) :
    Tableau r t (w+z) (c+e) := by
  obtain ⟨n,o,_,rep,a,b,x,y,h⟩ := h
  obtain ⟨m,u,_,re,a',b',x',y',k⟩ := k
  have rr := re.raise n
  rw [mul_comm] at rr
  refine ⟨_,o.mul u,_,(rep.raise _).add rr,a*a',b*b',?_,?_,fun s => ?_⟩
  · rw [mul_pow,pow_mul a,pow_mul' a']
    exact (x.pow _).mul (x'.pow _)
  · rw [mul_pow,pow_mul b,pow_mul' b']
    exact (y.pow _).mul (y'.pow _)
  obtain ⟨v,d,g,i,j⟩ := h s
  obtain ⟨v',d',g',i',j'⟩ := k s
  rw [Pi.add_apply]
  refine ⟨?_,d*d',?_,i.mul i',?_⟩
  · rw [nsmul_add,mul_smul,mul_smul,v',smul_comm,v,smul_zero,smul_zero,add_zero]
  · rw [mul_pow,pow_mul d,pow_mul' d']
    exact (g.pow _).mul (g'.pow _)
  rw [dye_add,mul_mul_mul_comm b]
  exact j.mul j'

lemma neg (h : Tableau r t w c) : Tableau r t (-w) (-c) := by
  obtain ⟨_,o,_,rep,a,b,x,y,h⟩ := h
  refine ⟨_,o,_,rep.neg,a⁻¹,b⁻¹,by rw [inv_pow]; exact x.inv,
    by rw [inv_pow]; exact y.inv,fun s => ?_⟩
  obtain ⟨v,d,g,i,j⟩ := h s
  rw [Pi.neg_apply]
  exact ⟨by rw [neg_nsmul,v,neg_zero],d⁻¹,by rw [inv_pow]; exact g.inv,i.inv,
    by rw [dye_neg,← mul_inv]; exact j.inv⟩

lemma move (h : Tableau r t w c) {a} (g : a ∈ harbor q)
    (r' : Sends a r.dust r.dust) (t' : Sends a t.dust t.dust) (m : ℕ)
    (law : ∀ n, Octave p n → ∀ u, n • u = 0 → a • dye u = dye u ^ m) :
    Tableau r t (cxCV a • w) (fun s => m • c (s.push (inv_mem g))) := by
  obtain ⟨_,o,_,rep,b,l,x,y,h⟩ := h
  refine ⟨_,o,_,rep.smul a,a • b,a • l,by rw [← smul_pow']; exact x.move r',
    by rw [← smul_pow']; exact y.move t',fun s => ?_⟩
  obtain ⟨v,d,k,i,j⟩ := h (s.push (inv_mem g))
  have z := (s.push (inv_mem g)).dust_move g
  rw [Sail.push_pull] at z
  exact ⟨by rw [smul_comm,v,smul_zero], a • d, by rw [← smul_pow']; exact k.move z,
    i.move (r'.add z), by
      rw [dye_pow, ← law _ o _ v, ← smul_mul']
      exact j.move (t'.add z)⟩

variable (pq : p ≠ q) (kr : r.OverKnot) (kt : t.OverKnot)
include pq kr kt

lemma exists_color (hr : w ∈ hushAt p r.dust) (ht : w ∈ hushAt p t.dust)
    (hs : ∀ s : Sail q, w ∈ hushAt p s.dust) :
    ∃ c, Tableau r t w c := by
  obtain ⟨n,o,f,rep,a,x⟩ := hr
  obtain ⟨b,y⟩ := t.fine.hushed pq ht o.ne rep
  have cool := o.cool pq
  have h (s : Sail q) : ∃ c, n • c = 0 ∧ ∃ d,
      Tint s.dust f (d^n) ∧
      Tint (r.dust + s.dust) d a ∧
      Tint (t.dust + s.dust) d (b * dye c) := by
    obtain ⟨_,z⟩ := s.fine.hushed pq (hs s) o.ne rep
    obtain ⟨_,_,d,i⟩ := (kr.edge_fine s).align cool (Span.mem_top _) (Span.mem_top _) x z
    obtain ⟨_,v,j⟩ := (kt.edge_fine s).color cool (Span.mem_top _) (Span.mem_top _) y d
    exact ⟨_,v,_,d,i,j⟩
  exact ⟨_,_,o,_,rep,_,_,x,y,fun s => (h s).choose_spec⟩

lemma flat (h : Tableau r t (0 : V p) c) (s l) : c s = c l := by
  obtain ⟨_,o,_,rep,a,b,x,y,h⟩ := h
  obtain ⟨g,rfl⟩ := rep.of_zero
  have cool := o.cool pq
  obtain ⟨u,hu,f⟩ := r.fine.compare cool (Span.mem_top _) (Span.mem_top _) x.symm
  obtain ⟨v,hv,m⟩ := t.fine.compare cool (Span.mem_top _) (Span.mem_top _) y.symm
  have k (s) : u = v + c s := by
    obtain ⟨tors,_,z,i,j⟩ := h s
    obtain ⟨b,hb,e⟩ := s.fine.compare cool (Span.mem_top _) (Span.mem_top _) z.symm
    have : u = b := (kr.edge_fine s).unique cool hu hb
      (((i.trans (f.mono (by focus (rename_i _ri0 _ _; exact (let _d0 := Weave.s_add r.dust (core s.w); Weave.forward r.dust _d0 (Weave.backward r.dust _d0 (Weave.addLeft r.dust (core s.w)))))))).symm.trans (e.mono (by focus (rename_i _ri0 _ _; exact (let _d0 := Weave.s_add r.dust (core s.w); Weave.forward (core s.w) _d0 (Weave.backward (core s.w) _d0 (Weave.addRight r.dust (core s.w)))))))).cancel)
    rw [this]
    apply (kt.edge_fine s).unique cool hb (by rw [nsmul_add,hv,tors,add_zero])
    refine Tint.cancel (a := g) ?_
    rw [dye_add,← mul_assoc]
    exact (e.symm.mono (by focus (rename_i _ri0 _ _; exact (let _d0 := Weave.s_add t.dust (core s.w); Weave.forward (core s.w) _d0 (Weave.backward (core s.w) _d0 (Weave.addRight t.dust (core s.w))))))).trans
      (j.trans ((m.mono (by focus (rename_i _ri0 _ _; exact (let _d0 := Weave.s_add t.dust (core s.w); Weave.forward t.dust _d0 (Weave.backward t.dust _d0 (Weave.addLeft t.dust (core s.w))))))).mul (Tint.refl (dye_ne _))))
  exact add_left_cancel ((k s).symm.trans (k l))

lemma difference (h : Tableau r t w c) (k : Tableau r t w e) (s l) :
    c s - c l = e s - e l := by
  have z := h.add k.neg
  rw [add_neg_cancel] at z
  have : c s + -e s = c l + -e l := z.flat pq kr kt s l
  exact sub_eq_sub_iff_sub_eq_sub.mpr (by simpa only [sub_eq_add_neg] using this)

end Tableau

lemma dawn_dye (c : Cool q n) {u : Hue} (h : n • u = 0) :
    dawn q • dye u = dye u ^ q.val := by
  apply (mast q).fine.rigid c
  · have b : glow q (dye u) = 1 := by rw [dye,glow_const]; exact (c.snow h).2
    apply Tint.make (mast q).center_ring
    rw [div_sub_one (pow_ne_zero _ (dye_ne _)),(mast q).mem_dust]
    change glow q _ < 1
    simp [b,Dawn.power b.le]
  rw [← smul_pow',pow_right_comm,dye_tors h,smul_one,one_pow]


def stripe (r t : Seat q) (w : V p) (x y : Gq q) : Hue :=
  let c := Classical.epsilon (Tableau r t w)
  c (pennon x) - c (pennon y)

variable {r t : Seat q} {c : Sail q → Hue}
variable (pq : p ≠ q) (kr : r.OverKnot) (kt : t.OverKnot)
include pq kr kt

lemma Tableau.eval (h : Tableau r t w c) (x y) :
    stripe r t w x y = c (pennon x) - c (pennon y) :=
  Tableau.difference pq kr kt (Classical.epsilon_spec ⟨_,h⟩) h _ _

lemma Tableau.constant (h : Tableau r t w c) (z : ∀ x y, stripe r t w x y = 0) (s l) :
    c s = c l := by
  obtain ⟨x,rfl⟩ := pennon_cover s
  obtain ⟨y,rfl⟩ := pennon_cover l
  exact sub_eq_zero.mp ((h.eval pq kr kt x y).symm.trans (z x y))

lemma channel {J : AddSubgroup (V p)} (colored : ∀ w ∈ J, ∃ c, Tableau r t w c) :
    Glacier.Channel q J (stripe r t) where
  add h k x y := by
    obtain ⟨_,c⟩ := colored _ h
    obtain ⟨_,d⟩ := colored _ k
    rw [(c.add d).eval pq kr kt,c.eval pq kr kt,d.eval pq kr kt,
      Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  chain _ x y z := sub_add_sub_cancel ..
  line _ x y e := by simp only [stripe,pennon_eq (x := x) (y := y) e,sub_self]
  move _ h a g ga τ i b x y := by
    obtain ⟨_,c⟩ := colored _ h
    have f := c.move (gust_mem a τ b) (gust_dust ga b i kr) (gust_dust ga b i kt) 1
      (fun _ o _ u => by
        rw [dye,smul_constX,pow_one]
        exact congrArg constX (rise_fix q i ((o.cool pq).snow u).1))
    have e : (gust a τ b).ga = hereG q g := ga
    rw [gust_cv] at f
    rw [f.eval pq kr kt,c.eval pq kr kt]
    simp only [one_smul,push_pennon,Duo.inv_ga,map_inv,e,evG_hereG]
  slide _ h x y := by
    obtain ⟨_,c⟩ := colored _ h
    have f := c.move (dawn_mem q) kr.dawn_dust kt.dawn_dust q.val
      (fun _ o _ => dawn_dye (o.cool pq))
    rw [dawn_cv] at f
    rw [f.eval pq kr kt,c.eval pq kr kt]
    simp only [push_pennon,Duo.inv_ga,map_inv,dawn_ga,evG_hereG,inv_inv]
    exact (smul_sub q.val (_ : Hue) _).symm

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Cover -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

variable {g : X}

namespace Page


def Round (A : Page q) (n : ℕ) (f : X) : Prop := Horiz (fiber A.M A.K) n f


def Mild (A : Page q) (n : ℕ) (f : X) : Prop := CutRoot (sky q) A.F n f


structure Cover (A : Page q) (n : ℕ) (f : X) : Prop where
  ne : f ≠ 0
  mem : f ∈ A.F
  local_root (x : A.Point) : Cartier A.F x.R n f


structure Bark (A : Page q) (n : ℕ) (f : X) : Prop where
  nice : A.Cover n f
  shine : Shine q f

variable {A B : Page q}

lemma Round.memF (h : A.Round n f) : f ∈ A.F := A.mem_F.mpr h.mem

lemma Round.horiz (h : A.Round n f) : Horiz (full A.M) n f :=
  h.mono inf_le_left

lemma Round.wave (h : A.Round n f) (o : Octave p n) :
    ∃ w : V p, Rep n w f := by
  obtain ⟨_,rfl⟩ := o
  exact Horiz.exists_rep _ h.horiz (NeZero.pos _)

lemma Round.at_level (h : A.Round n f) (o : Octave p n) (r : Rep n w f) :
    At A.M w := by
  obtain ⟨_,rfl⟩ := o
  exact ⟨_,_,r,h.horiz⟩

lemma Round.to_mild (h : A.Round n f) (vert : ∀ s : Sail q, ∃ x ∈ A.F, s.w (f * x^n) = 1) :
    A.Mild n f := by
  refine ⟨h.ne,h.memF,?_⟩
  rintro _ (⟨r,rfl⟩|⟨s,rfl⟩)
  · obtain ⟨_,a,b⟩ := h.unit r.w r.place
    exact ⟨_,A.safe.inv (A.mem_F.mpr a),by rwa [inv_pow,← div_eq_mul_inv]⟩
  exact vert s

namespace Mild

lemma round (h : A.Mild n f) : A.Round n f :=
  ⟨A.mem_F.mp h.mem,h.ne,fun v hv =>
    let ⟨_,a,b⟩ := h.root v (Seat.cut ⟨v,hv⟩)
    ⟨_,A.mem_F.mp (A.safe.inv a),by rwa [inv_pow,div_inv_eq_mul]⟩⟩

lemma one : A.Mild n 1 :=
  ⟨one_ne_zero,A.safe.box.one_mem,fun _ _ => ⟨_,A.safe.box.one_mem,by simp⟩⟩

lemma mul (h : A.Mild n f) (k : A.Mild n g) : A.Mild n (f*g) := by
  refine ⟨mul_ne_zero h.ne k.ne,A.safe.box.mul_mem h.mem k.mem,fun v hv => ?_⟩
  obtain ⟨_,a,x⟩ := h.root v hv
  obtain ⟨_,b,y⟩ := k.root v hv
  exact ⟨_,A.safe.box.mul_mem a b,by rw [mul_pow,mul_mul_mul_comm,map_mul,x,y,one_mul]⟩

lemma inv (h : A.Mild n f) : A.Mild n f⁻¹ := by
  refine ⟨inv_ne_zero h.ne,A.safe.inv h.mem,fun v hv => ?_⟩
  obtain ⟨_,a,x⟩ := h.root v hv
  exact ⟨_,A.safe.inv a,by rw [inv_pow,← mul_inv,map_inv₀,x,inv_one]⟩

lemma div (h : A.Mild n f) (k : A.Mild n g) : A.Mild n (f/g) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

lemma up (h : A.Mild n f) (l : A ≤ B) : B.Mild n f :=
  ⟨h.ne, mono l h.mem,fun v hv =>
    let ⟨_,a,b⟩ := h.root v hv
    ⟨_,mono l a,b⟩⟩

lemma cut (h : A.Mild n f) (x : A.Point) : CutRoot (beams q x.R) A.F n f :=
  ⟨h.ne,h.mem,fun _ hv => h.root _ hv.1⟩

variable [FiberAPI]

lemma smul (h : A.Mild n f) {a} (g : a ∈ harbor q) (s : Sends a A.F B.F) :
    B.Mild n (a • f) := by
  refine ⟨puff_ne _ h.ne,s h.mem,fun v hv => ?_⟩
  obtain ⟨_,a,b⟩ := h.root _ (sky_slide hv (inv_mem g))
  rw [slide_inv,smul_mul',smul_pow'] at b
  exact ⟨_,s a,b⟩

variable [MicAPI X]

lemma minimal (h : A.Mild n f) (m : A.Minimal) (pos : 0 < n) : A.Cover n f :=
  ⟨h.ne,h.mem,fun x =>
    let ⟨_,_,e⟩ := x.regular m
    MicAPI.regular x.sheet e pos (h.cut x)⟩

lemma cover (h : A.Mild n f) (pos : 0 < n)
    (knots : ∀ x : A.Point, x.Knot → Cartier A.F x.R n f) : A.Cover n f := by
  refine ⟨h.ne,h.mem,fun x => ?_⟩
  by_cases k : x.Knot
  · exact knots x k
  obtain ⟨_,e⟩ := (Point.trim k).gen
  exact MicAPI.regular x.sheet e pos (h.cut x)

end Mild

variable [FiberAPI]

lemma round (fF : f ∈ A.F) (h : Horiz (full A.M) n f) : A.Round n f :=
  h.to_fiber A.large A.roots (A.mem_F.mp fF).2

lemma Point.Knot.over {x : A.Point} (k : x.Knot) : x.seat.OverKnot :=
  ⟨_,x.lands.symm ▸ k⟩

lemma hit (A : Page q) {v} (hv : v ∈ sky q) : ∃ x : A.Point, v ∈ beams q x.R := by
  rcases hv with ⟨r,rfl⟩|⟨s,rfl⟩
  · exact ⟨_, (Point.seat_beam _).mpr rfl⟩
  obtain ⟨_,k⟩ := (first q 1).knot_exists one_ne_zero
  exact ⟨_,(k.over.all A).2 s⟩

namespace Cover

lemma mild (h : A.Cover n f) : A.Mild n f := by
  refine ⟨h.ne,h.mem,fun v hv => ?_⟩
  obtain ⟨x,w⟩ := A.hit hv
  obtain ⟨_,a,b⟩ := h.local_root x
  exact ⟨_,a,(x.cuts.unit_iff.mp b).2.2 v w⟩

lemma up (h : A.Cover n f) (l : A ≤ B) : B.Cover n f := by
  refine ⟨h.ne,mono l h.mem,fun x => ?_⟩
  obtain ⟨_,a,b⟩ := h.local_root (A.land x.seat)
  exact ⟨_,mono l a,by focus (rename_i _ri0 _ri1; exact (let _d0 : X := @Weave.times X instFieldX f (@Weave.pow X instFieldX _ri1 n); have _d1 : Iff (@Membership.mem X (@Span X instFieldX) (@SetLike.instMembership (@Span X instFieldX) X (@Span.instSetLike X instFieldX)) (@OfNat.ofNat (@Span X instFieldX) (nat_lit 0) (@Zero.toOfNat0 (@Span X instFieldX) (@MulZeroClass.toZero (@Span X instFieldX) (@instMulZeroClassOfSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX)))))) (@Weave.times X instFieldX f (@Weave.pow X instFieldX _ri1 n))) (@Weave.van X instFieldX (@Weave.times X instFieldX f (@Weave.pow X instFieldX _ri1 n))) := @Weave.van_iff X instFieldX _d0; have _d2 : ∀ (A : @Span X instFieldX), @Weave.M X instFieldX (@atom X instFieldX (@Weave.times X instFieldX f (@Weave.pow X instFieldX _ri1 n))) (@OfNat.ofNat (@Span X instFieldX) (nat_lit 1) (@One.toOfNat1 (@Span X instFieldX) (@AddMonoidWithOne.toOne (@Span X instFieldX) (@AddCommMonoidWithOne.toAddMonoidWithOne (@Span X instFieldX) (@NonAssocSemiring.toAddCommMonoidWithOne (@Span X instFieldX) (@Semiring.toNonAssocSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX)))))))) A → @Membership.mem X (@Span X instFieldX) (@SetLike.instMembership (@Span X instFieldX) X (@Span.instSetLike X instFieldX)) A (@Weave.times X instFieldX f (@Weave.pow X instFieldX _ri1 n)) := @Weave.memForward X instFieldX _d0; have _d3 : ∀ (A : @Span X instFieldX), @Membership.mem X (@Span X instFieldX) (@SetLike.instMembership (@Span X instFieldX) X (@Span.instSetLike X instFieldX)) A (@Weave.times X instFieldX f (@Weave.pow X instFieldX _ri1 n)) → @Weave.M X instFieldX (@atom X instFieldX (@Weave.times X instFieldX f (@Weave.pow X instFieldX _ri1 n))) (@OfNat.ofNat (@Span X instFieldX) (nat_lit 1) (@One.toOfNat1 (@Span X instFieldX) (@AddMonoidWithOne.toOne (@Span X instFieldX) (@AddCommMonoidWithOne.toAddMonoidWithOne (@Span X instFieldX) (@NonAssocSemiring.toAddCommMonoidWithOne (@Span X instFieldX) (@Semiring.toNonAssocSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX)))))))) A := @Weave.memBackward X instFieldX _d0; have _d4 : @Weave.M X instFieldX (@land q _ri0 A (@Point.seat q B x)).1 (@OfNat.ofNat (@Span X instFieldX) (nat_lit 1) (@One.toOfNat1 (@Span X instFieldX) (@AddMonoidWithOne.toOne (@Span X instFieldX) (@AddCommMonoidWithOne.toAddMonoidWithOne (@Span X instFieldX) (@NonAssocSemiring.toAddCommMonoidWithOne (@Span X instFieldX) (@Semiring.toNonAssocSemiring (@Span X instFieldX) (@CommSemiring.toSemiring (@Span X instFieldX) (@Span.instCommSemiring X instFieldX)))))))) x.1 := @Weave.backward X instFieldX (@land q _ri0 A (@Point.seat q B x)).1 x.1 (@Eq.rec (@Point q B) (@land q _ri0 B (@Point.seat q B x)) (fun x_1 h ↦ @LE.le (@Span X instFieldX) (@Preorder.toLE (@Span X instFieldX) (@PartialOrder.toPreorder (@Span X instFieldX) (@ChainCompletePartialOrder.toPartialOrder (@Span X instFieldX) (@ChainCompletePartialOrder.instOfCompleteLattice (@Span X instFieldX) (@Span.instCompleteLattice X instFieldX))))) (@Point.R q A (@land q _ri0 A (@Point.seat q B x))) (@Point.R q B x_1)) (@mono_land q _ri0 A B l (@Point.seat q B x)) x (@Point.lands q _ri0 B x)); let _d5 : X := @Weave.inv X instFieldX _d0; @UnitAt.mk X instFieldX x.1 _d0 (fun h ↦ (fun h ↦ b.1 (@Iff.mp (@Weave.s_mem X instFieldX _d0 (@Weave.s_zero X instFieldX)) (@Weave.van X instFieldX _d0) _d1 (_d2 (@Weave.s_zero X instFieldX) h))) (_d3 (@Weave.s_zero X instFieldX) (@Iff.mpr (@Weave.s_mem X instFieldX _d0 (@Weave.s_zero X instFieldX)) (@Weave.van X instFieldX _d0) _d1 h))) (_d2 x.1 (@Weave.m_pre X instFieldX (@atom X instFieldX _d0) (@Weave.s_one X instFieldX) x.1 (@land q _ri0 A (@Point.seat q B x)).1 (_d3 (@land q _ri0 A (@Point.seat q B x)).1 b.2) _d4)) (@Weave.memForward X instFieldX _d5 x.1 (@Weave.m_pre X instFieldX (@atom X instFieldX _d5) (@Weave.s_one X instFieldX) x.1 (@land q _ri0 A (@Point.seat q B x)).1 (@Weave.memBackward X instFieldX _d5 (@land q _ri0 A (@Point.seat q B x)).1 b.3) _d4))))⟩

lemma smul [MicAPI X] (h : A.Cover n f) {a} (g : a ∈ harbor q) (s : Sends a A.F B.F)
    (pos : 0 < n) : B.Cover n (a • f) := by
  refine (h.mild.smul g s).cover pos fun x k => ?_
  obtain ⟨_,b,u⟩ := h.local_root (A.land (x.seat.push a⁻¹))
  have t := (k.clear.sends g s x.lands).unit u
  rw [smul_mul',smul_pow'] at t
  exact ⟨_,s b,t⟩

omit [FiberAPI]

lemma nth (hf : f ∈ A.F) (nf : f ≠ 0) : A.Cover n (f^n) :=
  ⟨pow_ne_zero _ nf, A.safe.box.pow_mem hf _, fun x =>
    ⟨_,A.safe.inv hf,by rw [← mul_pow,mul_inv_cancel₀ nf,one_pow]; exact (Classical.byContradiction fun h ↦ have _d0 := Weave.backward (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one); have _d1 := Weave.backward (Weave.s_one X) x.1 (Local.prime (Point.ring x)).1.1; let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))); (fun h ↦ Weave.nonzero X (Weave.forward (Weave.s_one X) (Weave.s_zero X) h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) _d0 (Classical.byContradiction fun h_1 ↦ h (UnitAt.mk (fun h ↦ h_1 (Weave.memBackward (Weave.co X) (Weave.s_zero X) ((Weave.van_iff (Weave.co X)).mpr h))) (Weave.memForward (Weave.co X) x.1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) x.1 (Weave.s_one X) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) (Weave.s_one X) atom_one)) _d1)) (Weave.memForward (Weave.inv (Weave.co X)) x.1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))) (Weave.s_one X) x.1 _d2 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))) _d2 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv (Weave.co X))) _d2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.co X)) _d0 (Weave.ident _d2))) (Weave.m_pre _d2 (Weave.s_one X) x.1 (Weave.s_one X) (Weave.backward _d2 (Weave.s_one X) (Weave.inv_le (Weave.co X))) _d1)))))))⟩⟩

lemma one : A.Cover n 1 :=
  one_pow (M := X) n ▸ nth A.safe.box.one_mem one_ne_zero

lemma mul (h : A.Cover n f) (k : A.Cover n g) : A.Cover n (f*g) := by
  refine ⟨mul_ne_zero h.ne k.ne,A.safe.box.mul_mem h.mem k.mem,fun x => ?_⟩
  obtain ⟨_,a,y⟩ := h.local_root x
  obtain ⟨_,b,z⟩ := k.local_root x
  exact ⟨_,A.safe.box.mul_mem a b,by rw [mul_pow,mul_mul_mul_comm]; focus (rename_i _ri0 _ri1; exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime (Point.ring x); let _d1 := Weave.times g (Weave.pow _ri1 n); let _d2 := Weave.inv _d1; let _d3 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)); have _d4 := Weave.van_iff _d1; have _d5 := Weave.memBackward _d1; let _d6 := Weave.times f (Weave.pow _ri0 n); let _d7 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)); let _d8 := Weave.inv _d6; let _d9 := _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)); have _d10 := Weave.van_iff _d6; have _d11 := Weave.memBackward _d6; have _d12 := Weave.m_post (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); let _d13 := Weave.times _d6 _d1; let _d14 := _d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); have _d15 := atom_mul _d6 _d1; have _d16 := Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) _d14 _d15; have _d17 := Weave.memBackward _d13; have _d18 := Weave.memForward _d13 x.1 (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) (Weave.s_one X) x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) _d14 _d15) (_d11 x.1 y.2) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.1 x.1 x.1 (_d5 x.1 z.2) _d0.1.2)); let _d19 := Weave.inv _d13; (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) x.2 h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) x.2 _d3 (Weave.backward (Weave.s_one X) _d3 (Weave.inv_ge _d1 fun h ↦ (fun h ↦ z.1 (_d4.mp (Weave.memForward _d1 (Weave.s_zero X) h))) (_d5 (Weave.s_zero X) (_d4.mpr h)))) (Weave.m_prod _d3 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) x.2 (Weave.ident _d3) (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.2 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.2 _d9 (Weave.backward (Weave.s_one X) _d9 (Weave.inv_ge _d6 fun h ↦ (fun h ↦ y.1 (_d10.mp (Weave.memForward _d6 (Weave.s_zero X) h))) (_d11 (Weave.s_zero X) (_d10.mpr h)))) (Weave.m_prod _d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) x.2 (Weave.ident _d9) (_d12 x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) _d16 (Classical.byContradiction fun h_1 ↦ (fun h_2 ↦ h (UnitAt.mk (fun h ↦ (fun h ↦ (fun h ↦ (fun h ↦ z.1 (_d4.mp (Weave.memForward _d1 (Weave.s_zero X) h))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_zero X) (Weave.noDiv (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) h fun h ↦ (fun h ↦ y.1 (_d10.mp (Weave.memForward _d6 (Weave.s_zero X) h))) (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d6)) (Weave.s_zero X) h)))) (_d12 (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d13)) _d16 h)) (_d17 (Weave.s_zero X) ((Weave.van_iff _d13).mpr h))) _d18 (Weave.memForward _d19 x.1 h_2))) (Weave.memBackward _d19 x.1 (Weave.local_inv x.1 x.2 _d13 (Point.ring x) _d18 fun h ↦ h_1 (_d17 x.2 h))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d8)) x.2 x.2 x.1 (Weave.memBackward _d8 x.1 y.3) _d0.2.1)))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) x.2 x.2 x.1 (Weave.memBackward _d2 x.1 z.3) _d0.2.1)))))⟩

lemma inv (h : A.Cover n f) : A.Cover n f⁻¹ :=
  ⟨inv_ne_zero h.ne,A.safe.inv h.mem,fun x =>
    let ⟨_,a,y⟩ := h.local_root x
    ⟨_,A.safe.inv a,by rw [inv_pow,← mul_inv]; focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ let _d0 := Weave.times f (Weave.pow _ri0 n); let _d1 := Weave.inv _d0; let _d2 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); have _d3 := Weave.van_iff _d0; have _d4 := Weave.memBackward _d0; have _d5 := Weave.backward (Weave.s_one X) _d2 (Weave.inv_ge _d0 fun h ↦ (fun h ↦ y.1 (_d3.mp (Weave.memForward _d0 (Weave.s_zero X) h))) (_d4 (Weave.s_zero X) (_d3.mpr h))); have _d6 := Weave.m_prod' _d2; have _d7 := Weave.ident _d2; have _d8 := Weave.memBackward _d1; let _d9 := Weave.inv _d1; let _d10 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)); (fun h ↦ Weave.nonzero X (Weave.forward (Weave.s_one X) (Weave.s_zero X) h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) (Weave.s_zero X) _d2 _d5 (_d6 (Weave.s_one X) (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_zero X) _d7 (Classical.byContradiction fun h_1 ↦ h (UnitAt.mk (fun h ↦ h_1 (_d8 (Weave.s_zero X) ((Weave.van_iff _d1).mpr h))) (Weave.memForward _d1 x.1 (_d8 x.1 y.3)) (Weave.memForward _d9 x.1 (Weave.m_swap (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) x.1 (Weave.m_pre (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) x.1 _d2 _d5 (_d6 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d9)) x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) _d10 _d7 (Weave.ident _d10) (Weave.m_swap _d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) x.1 (Weave.m_pre _d10 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) x.1 (Weave.s_one X) (Weave.backward _d10 (Weave.s_one X) (Weave.inv_le _d1)) (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) x.1 (_d4 x.1 y.2)))))))))) (Weave.m_swap (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_zero X) (Weave.m_zero (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_zero X)))))))⟩⟩

lemma raise (h : A.Cover n f) (d : ℕ) : A.Cover (n*d) (f^d) :=
  ⟨pow_ne_zero _ h.ne,A.safe.box.pow_mem h.mem _,fun x =>
    let ⟨_,a,y⟩ := h.local_root x
    ⟨_,a,by rw [pow_mul,← mul_pow]; focus (rename_i _ri0; exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime (Point.ring x); let _d1 := Weave.times f (Weave.pow _ri0 n); let _d2 := Weave.inv _d1; let _d3 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)); have _d4 := Weave.van_iff _d1; have _d5 := Weave.memBackward _d1; have _d6 := Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)); have _d7 := _d5 x.1 y.2; let _d8 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) d; have _d9 := Weave.forward _d8; have _d10 := Weave.m_pre _d8 (Weave.s_one X); let _d11 := Weave.pow _d1 d; have _d12 := atom_pow _d1 d; have _d13 := Weave.backward _d8 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) (Weave.eqR (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) _d8 _d12); have _d14 := Weave.memBackward _d11; have _d15 := Weave.memForward _d11 x.1 (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) (Weave.s_one X) x.1 _d8 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) _d8 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) _d8 _d12)) (Weave.m_swap (Weave.s_one X) _d8 x.1 (Weave.m_pre (Weave.s_one X) _d8 x.1 x.1 (Weave.backward (Weave.s_one X) x.1 _d0.1.1) (Weave.m_swap _d8 x.1 x.1 (Weave.m_diag _d8 x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) d) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.1 x.1 x.1 _d7 _d0.1.2)))))); let _d16 := Weave.inv _d11; (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) x.2 h)) (Weave.m_pre (Weave.s_one X) (Weave.s_one X) x.2 _d3 (Weave.backward (Weave.s_one X) _d3 (Weave.inv_ge _d1 fun h ↦ (fun h ↦ y.1 (_d4.mp (Weave.memForward _d1 (Weave.s_zero X) h))) (_d5 (Weave.s_zero X) (_d4.mpr h)))) (Weave.m_prod _d3 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) x.2 (Weave.ident _d3) (_d6 x.2 (Weave.prime_pow x.1 x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) d _d0 (Weave.forward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) x.1 _d7) (_d9 x.2 (_d10 x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) _d13 (Classical.byContradiction fun h_1 ↦ (fun h_2 ↦ h (UnitAt.mk (fun h ↦ (fun h ↦ (fun h ↦ (fun h ↦ y.1 (_d4.mp (Weave.memForward _d1 (Weave.s_zero X) h))) (_d6 (Weave.s_zero X) (Weave.powZeroBack (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) d (_d9 (Weave.s_zero X) h)))) (_d10 (Weave.s_zero X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d11)) _d13 h)) (_d14 (Weave.s_zero X) ((Weave.van_iff _d11).mpr h))) _d15 (Weave.memForward _d16 x.1 h_2))) (Weave.memBackward _d16 x.1 (Weave.local_inv x.1 x.2 _d11 (Point.ring x) _d15 fun h ↦ h_1 (_d14 x.2 h)))))))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) x.2 x.2 x.1 (Weave.memBackward _d2 x.1 y.3) _d0.2.1)))))⟩⟩

end Cover

lemma Mild.normalize (h : A.Mild n f) (pos : 0 < n) :
    ∃ y ∈ A.F, y ≠ 0 ∧ Shine q (f * y^n) := by
  choose g b e using fun i : A.Panel => h.root _ i.sail.cut
  obtain ⟨y,a,k⟩ := A.approximate g b (fun i => i.sail.w (g i)) (fun i => by open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ have _d0 := Mist.Rule.eq_sign (i.sail.w (f * g i ^ n)); have _d1 := Mist.Abs.basic i.sail.w; Tropic.Step.pos_one Mist.kit ((_d0 (Tropic.Step.one Mist.kit) true (e i)).mp ((_d0 (Tropic.Op.mul Mist.kit (i.sail.w f) (i.sail.w (g i ^ n))) true (Mist.Abs.mul i.sail.w f (g i ^ n))).mpr (Tropic.Step.prod_sign Mist.kit (i.sail.w f) (i.sail.w (g i ^ n)) (Tropic.Op.mul Mist.kit (i.sail.w f) (i.sail.w (g i ^ n))) (Eq.refl (Tropic.Op.mul Mist.kit (i.sail.w f) (i.sail.w (g i ^ n)))) false true (_d1 f).left ((Mist.Rule.eq_sign (i.sail.w (g i ^ n)) (i.sail.w (g i) ^ n) true (Mist.Abs.pow i.sail.w (g i) n)).mpr (Tropic.Step.of_zero Mist.kit (i.sail.w (g i) ^ n) true ((Mist.powFacts (i.sail.w (g i)) n).left.mpr (And.intro (Tropic.Step.sign_zero Mist.kit (i.sail.w (g i)) (_d1 (g i)).left ((fun h ↦ Classical.byContradiction fun h_1 ↦ h ((Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (i.sail.w (g i))).mpr h_1)) h)) ((Iff.refl ¬n = 0).mpr ((fun h h_1 ↦ h ((Mist.DiscreteLift.eq Mist.liftN n 0).mp h_1)) ((fun h h_1 ↦ h ((Tropic.Op.eqSub Mist.kit (↑n) (Mist.Rule.nat 0)).mp h_1)) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (↑n) (Mist.Rule.nat 0)) true h_1)) ((fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (↑n) (Mist.Rule.nat 0)).mpr h_1)) ((Tropic.Op.ltNot Mist.kit (Mist.Rule.nat 0) ↑n).mp ((Mist.DiscreteLift.lt Mist.liftN 0 n).mp pos))))))))))))))))
  have fF : f*y^n ∈ A.F := by exact (Classical.byContradiction fun h_1 ↦ let _d0 := Weave.times f (Weave.pow y n); let _d1 := Weave.s_pow (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) n; (fun h ↦ h_1 (Weave.memForward _d0 A.F h)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_one X) A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) A.F (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (f)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n))) (atom_mul f (Weave.pow y n))) (Weave.memBackward f A.F h.mem) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) A.F A.F _d1 (Weave.backward (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d1 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow y n)) _d1 (atom_pow y n))) (Weave.m_diag _d1 A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) (Weave.powerDiag (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) n) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) A.F A.F A.F (Weave.memBackward y A.F a) (safe A).1.2)))))
  have z : Shine q (f*y^n) := by
    intro s
    rw [(A.same ..).mp (A.panel s).back.symm fF]
    have k := k (A.panel s).sail
    rw [Panel.back] at k
    have t : (A.panel s).sail.w y = (A.panel s).sail.w (g (A.panel s)) := by focus (rename_i _ri0; open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ have _d0 := Tropic.Op.eqSub Mist.kit ((A.panel s).sail.w y) ((A.panel s).sail.w (g (A.panel s))); have _d1 := Tropic.Op.leSub Mist.kit ((A.panel s).sail.w (g (A.panel s))) ((A.panel s).sail.w (y - g (A.panel s))); h (_d0.mpr (_d0.mp (Tropic.Op.orElim ((A.panel s).sail.w (g (A.panel s)) ≤ (A.panel s).sail.w (y - g (A.panel s))) ((A.panel s).sail.w y = (A.panel s).sail.w (g (A.panel s))) (Mist.Ultra.sub (A.panel s).sail.w y (g (A.panel s))).right.left ((fun h h_1 ↦ h (_d1.mp h_1)) ((fun h h_1 ↦ h (_d1.mpr h_1)) ((Tropic.Op.ltNot Mist.kit ((A.panel s).sail.w (y - g (A.panel s))) ((A.panel s).sail.w (g (A.panel s)))).mp k))))))))
    simpa only [map_mul,map_pow,t] using e (A.panel s)
  exact ⟨_,a,by open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ have _d0 := Mist.Rule.eq_sign ((mast q).w (f * y ^ n)); have _d1 := Mist.Abs.basic (mast q).w; Tropic.Step.pos_one Mist.kit ((_d0 (Tropic.Step.one Mist.kit) true (z (mast q))).mp ((_d0 (Tropic.Op.mul Mist.kit ((mast q).w f) ((mast q).w (y ^ n))) true (Mist.Abs.mul (mast q).w f (y ^ n))).mpr (Tropic.Step.prod_sign Mist.kit ((mast q).w f) ((mast q).w (y ^ n)) (Tropic.Op.mul Mist.kit ((mast q).w f) ((mast q).w (y ^ n))) (Eq.refl (Tropic.Op.mul Mist.kit ((mast q).w f) ((mast q).w (y ^ n)))) false true (_d1 f).left ((Mist.Rule.eq_sign ((mast q).w (y ^ n)) ((mast q).w y ^ n) true (Mist.Abs.pow (mast q).w y n)).mpr (Tropic.Step.of_zero Mist.kit ((mast q).w y ^ n) true ((Mist.powFacts ((mast q).w y) n).left.mpr (And.intro ((_d1 y).right.mpr ((fun h ↦ Classical.byContradiction fun h_1 ↦ h ((Iff.refl ¬y = 0).mpr h_1)) h)) ((Iff.refl ¬n = 0).mpr ((fun h h_1 ↦ h ((Mist.DiscreteLift.eq Mist.liftN n 0).mp h_1)) ((fun h h_1 ↦ h ((Tropic.Op.eqSub Mist.kit (↑n) (Mist.Rule.nat 0)).mp h_1)) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (↑n) (Mist.Rule.nat 0)) true h_1)) ((fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit (↑n) (Mist.Rule.nat 0)).mpr h_1)) ((Tropic.Op.ltNot Mist.kit (Mist.Rule.nat 0) ↑n).mp ((Mist.DiscreteLift.lt Mist.liftN 0 n).mp pos))))))))))))))),z⟩

lemma Cover.normalize (h : A.Cover n f) (pos : 0 < n) :
    ∃ y ∈ A.F, y ≠ 0 ∧ A.Bark n (f * y^n) :=
  let ⟨_,a,b,z⟩ := h.mild.normalize pos
  ⟨_,a,b,h.mul (Cover.nth a b),z⟩

namespace Bark

lemma up (h : A.Bark n f) (l : A ≤ B) : B.Bark n f :=
  ⟨h.nice.up l,h.shine⟩

lemma vu (h : A.Bark n f) (i : A.Panel) : UnitAt i.W f :=
  i.tick.unit.mpr ⟨h.nice.mem,h.shine i.sail⟩

lemma fabric (h : A.Bark n f) : A.fabric.Bark n f :=
  ⟨h.vu,h.nice.local_root⟩

lemma make (h : A.fabric.Bark n f) : A.Bark n f :=
  let z s := (A.tick s).unit.mp (h.vu (A.panel s))
  ⟨⟨(h.vu (A.panel (mast q))).ne, (z (mast q)).1, h.cartier⟩, fun s => (z s).2⟩

end Bark

lemma Point.split (x : A.Point) (hf : f ∈ x.R) (pos : 0 < n) :
    ∃ b ∈ x.R, f - b^n ∈ x.m := by
  obtain ⟨c,a,s,k⟩ := x.residue hf
  obtain ⟨d,p⟩ := IsAlgClosed.exists_pow_nat_eq (rem q c) pos
  obtain ⟨b,u,t,rfl⟩ := rem_surj q d
  refine ⟨_,x.fine.snowO u t,?_⟩
  rw [← sub_add_sub_cancel f (constX c),← map_pow, ← map_sub]
  refine add_mem k ((x.const_small (A.snow_le (sub_mem a (pow_mem u _)))).mpr ?_)
  exact (rem_eq_iff q s (by open scoped OAI.NumberTheory.RankCircuits.Tropic in exact (Classical.byContradiction fun h ↦ let _d0 := Tropic.Basis.mk 11 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) b)) (Real.log (Tropic.Step.one Mist.kit))) fun h ↦ Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h ↦ Real.log ((v q) b)) (Tropic.fork Mist.kit 3 (fun h ↦ Tropic.Op.sub Mist.kit ((v q) (b ^ n)) (Tropic.Step.one Mist.kit)) fun h ↦ Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h ↦ (v q) (b ^ n)) (Tropic.fork Mist.kit 6 (fun h ↦ (v q) b ^ n) fun h ↦ Tropic.Op.sub Mist.kit ((v q) b ^ n) (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 8 (fun h ↦ Tropic.Op.sub Mist.kit (Real.log ((v q) (b ^ n))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 9 (fun h ↦ Real.log ((v q) (b ^ n))) fun h ↦ Real.log ((v q) b ^ n))))); have _d1 := Tropic.Lin.finish Mist.kit _d0 true; have _d2 := Tropic.spot_intro Mist.kit _d0; have _d3 := _d2 2 (Real.log ((v q) b)) 11 (Eq.refl (Real.log ((v q) b))) (Eq.refl 11); have _d4 := Tropic.Lin.plus Mist.kit _d0 true; have _d5 := _d4 (Real.log ((v q) b)); have _d6 := Tropic.Lin.ofZero Mist.kit _d0 true; have _d7 := Tropic.Lin.radd Mist.kit _d0; have _d8 := _d2 0 (Tropic.Op.sub Mist.kit (Real.log ((v q) b)) (Real.log (Tropic.Step.one Mist.kit))) 11 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) b)) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 11); have _d9 := _d2 1 (Real.log (Tropic.Step.one Mist.kit)) 11 (Eq.refl (Real.log (Tropic.Step.one Mist.kit))) (Eq.refl 11); have _d10 := Tropic.Lin.ofGood Mist.kit _d0 true; have _d11 := _d10 (Real.log ((v q) b)) true; have _d12 := Tropic.checked Mist.kit _d0; have _d13 := (Tropic.Op.leSub Mist.kit ((v q) b) (Tropic.Step.one Mist.kit)).mp t; have _d14 := (Mist.Abs.basic (v q) b).left; have _d15 := Mist.powFacts ((v q) b) n; have _d16 := _d15.right.right; have _d17 := _d2 3 (Tropic.Op.sub Mist.kit ((v q) (b ^ n)) (Tropic.Step.one Mist.kit)) 11 (Eq.refl (Tropic.Op.sub Mist.kit ((v q) (b ^ n)) (Tropic.Step.one Mist.kit))) (Eq.refl 11); have _d18 := Tropic.Lin.rzPlus Mist.kit _d0; have _d19 := Tropic.Lin.rzNeg Mist.kit _d0; have _d20 := _d2 4 (Tropic.Step.one Mist.kit) 11 (Eq.refl (Tropic.Step.one Mist.kit)) (Eq.refl 11); have _d21 := _d2 5 ((v q) (b ^ n)) 11 (Eq.refl ((v q) (b ^ n))) (Eq.refl 11); have _d22 := Tropic.Lin.req Mist.kit _d0; have _d23 := _d2 6 ((v q) b ^ n) 11 (Eq.refl ((v q) b ^ n)) (Eq.refl 11); have _d24 := Mist.Abs.pow (v q) b n; have _d25 := _d2 7 (Tropic.Op.sub Mist.kit ((v q) b ^ n) (Tropic.Step.one Mist.kit)) 11 (Eq.refl (Tropic.Op.sub Mist.kit ((v q) b ^ n) (Tropic.Step.one Mist.kit))) (Eq.refl 11); have _d26 := (fun h h_1 ↦ h ((Tropic.Op.leSub Mist.kit ((v q) (b ^ n)) (Tropic.Step.one Mist.kit)).mpr h_1)) h; have _d27 := _d2 8 (Tropic.Op.sub Mist.kit (Real.log ((v q) (b ^ n))) (Real.log (Tropic.Step.one Mist.kit))) 11 (Eq.refl (Tropic.Op.sub Mist.kit (Real.log ((v q) (b ^ n))) (Real.log (Tropic.Step.one Mist.kit)))) (Eq.refl 11); have _d28 := _d4 (Tropic.Op.sub Mist.kit (Real.log ((v q) (b ^ n))) (Real.log (Tropic.Step.one Mist.kit))); have _d29 := _d2 9 (Real.log ((v q) (b ^ n))) 11 (Eq.refl (Real.log ((v q) (b ^ n)))) (Eq.refl 11); have _d30 := _d2 10 (Real.log ((v q) b ^ n)) 11 (Eq.refl (Real.log ((v q) b ^ n))) (Eq.refl 11); have _d31 := _d10 (Tropic.Op.sub Mist.kit (Real.log ((v q) (b ^ n))) (Real.log (Tropic.Step.one Mist.kit))); (fun h h_1 h_2 ↦ _d1 (Real.log ((v q) b)) true (Tropic.Pack.spot (Nat.pow 11 2)) _d3 ((((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 1)).swap.plus (Tropic.Pack.spot (Nat.pow 11 0)).swap)) (_d5 (((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap) (_d6 (Real.log ((v q) b)) (((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap) (_d7 (Tropic.Op.sub Mist.kit (Real.log ((v q) b)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 11 0)) _d8 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 1)) _d9 (Real.log ((v q) b)) (Tropic.Pack.spot (Nat.pow 11 2)) _d3 (Tropic.Op.subRow Mist.kit (Real.log ((v q) b)) (Real.log (Tropic.Step.one Mist.kit))))) ((Tropic.Pack.spot (Nat.pow 11 1)).swap.plus (Tropic.Pack.spot (Nat.pow 11 0)).swap) (_d5 (Tropic.Pack.spot (Nat.pow 11 1)).swap (_d11 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 1)) _d9 h) (Tropic.Pack.spot (Nat.pow 11 0)).swap (_d11 (Tropic.Op.sub Mist.kit (Real.log ((v q) b)) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 11 0)) _d8 h_1))) 0 (_d12 (((((Tropic.Pack.spot (Nat.pow 11 0)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 2)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 1)).swap.plus (Tropic.Pack.spot (Nat.pow 11 0)).swap)).plus ((Tropic.Pack.spot (Nat.pow 11 2)).swap.times 1).swap) 11 (Eq.refl 11) (Eq.refl true)) h_2) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one) (Mist.Rule.bridge_lr ((v q) b) (Tropic.Step.one Mist.kit) false _d13 ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.sign_zero Mist.kit ((v q) b) h h_2)) _d14 ((fun h h_1 h_2 ↦ h_1 (And.intro h_2 h)) ((Iff.refl ¬n = 0).mpr ((fun h h_1 h_2 ↦ h_1 (Tropic.Op.impApp (n = 0) ((v q) b ^ n = 1) h h_2)) _d16.left ((fun h h_1 ↦ h ((Tropic.Op.eqSub Mist.kit ((v q) b ^ n) (Tropic.Step.one Mist.kit)).mp h_1)) ((fun h h_1 ↦ h (Mist.Rule.bridge_eq ((v q) b ^ n) (Tropic.Step.one Mist.kit) h_1)) ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log ((v q) b ^ n)) (Real.log (Tropic.Step.one Mist.kit))) true h_1)) (Mist.Rule.bridge_s ((v q) b ^ n) (Tropic.Step.one Mist.kit) false (fun h ↦ (fun h ↦ (fun h h_1 ↦ _d1 (Tropic.Op.sub Mist.kit ((v q) (b ^ n)) (Tropic.Step.one Mist.kit)) true (Tropic.Pack.spot (Nat.pow 11 3)) _d17 (((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap))).plus (Tropic.Pack.spot (Nat.pow 11 7)).swap) (_d4 (Tropic.Op.sub Mist.kit ((v q) (b ^ n)) (Tropic.Step.one Mist.kit)) ((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap))) (_d6 (Tropic.Op.sub Mist.kit ((v q) (b ^ n)) (Tropic.Step.one Mist.kit)) ((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap))) (_d18 (((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 5)).swap).swap (_d19 (((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 5)).swap) (_d7 (Tropic.Op.sub Mist.kit ((v q) (b ^ n)) (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 3)) _d17 (Tropic.Step.one Mist.kit) (Tropic.Pack.spot (Nat.pow 11 4)) _d20 ((v q) (b ^ n)) (Tropic.Pack.spot (Nat.pow 11 5)) _d21 (Tropic.Op.subRow Mist.kit ((v q) (b ^ n)) (Tropic.Step.one Mist.kit)))) (((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap)) (_d18 ((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap (_d19 ((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap) (_d22 ((v q) (b ^ n)) (Tropic.Pack.spot (Nat.pow 11 5)) _d21 ((v q) b ^ n) (Tropic.Pack.spot (Nat.pow 11 6)) _d23 _d24)) (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap) (_d7 (Tropic.Op.sub Mist.kit ((v q) b ^ n) (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 7)) _d25 (Tropic.Step.one Mist.kit) (Tropic.Pack.spot (Nat.pow 11 4)) _d20 ((v q) b ^ n) (Tropic.Pack.spot (Nat.pow 11 6)) _d23 (Tropic.Op.subRow Mist.kit ((v q) b ^ n) (Tropic.Step.one Mist.kit)))))) (Tropic.Pack.spot (Nat.pow 11 7)).swap (_d10 (Tropic.Op.sub Mist.kit ((v q) (b ^ n)) (Tropic.Step.one Mist.kit)) true (Tropic.Op.sub Mist.kit ((v q) b ^ n) (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 7)) _d25 h)) 0 (_d12 ((((((Tropic.Pack.spot (Nat.pow 11 3)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 5)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 5)).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap).swap.plus (((Tropic.Pack.spot (Nat.pow 11 7)).plus (Tropic.Pack.spot (Nat.pow 11 4))).plus (Tropic.Pack.spot (Nat.pow 11 6)).swap))).plus (Tropic.Pack.spot (Nat.pow 11 7)).swap).plus ((Tropic.Pack.spot (Nat.pow 11 3)).swap.times 1).swap) 11 (Eq.refl 11) (Eq.refl true)) h_1) h _d26) h) (Tropic.Step.pos_one Mist.kit))))))) ((fun h h_1 h_2 ↦ h_1 (h.mpr h_2)) _d15.left ((fun h h_1 ↦ h (Tropic.Step.of_zero Mist.kit ((v q) b ^ n) true h_1)) ((fun h h_1 ↦ h ((Mist.Rule.eq_sign ((v q) (b ^ n)) ((v q) b ^ n) true _d24).mpr h_1)) (Mist.Rule.bridge_pn ((v q) (b ^ n)) (Tropic.Step.one Mist.kit) false _d26 ((fun h h_1 ↦ Classical.byContradiction fun h_2 ↦ Mist.Rule.bridge_np ((v q) b) (Tropic.Step.one Mist.kit) true h h_2 h_1) _d13 _d14)))))))) ((fun h h_1 h_2 ↦ h_1 (Tropic.Step.prod_sign Mist.kit (↑n) (Real.log ((v q) b)) (Tropic.Op.mul Mist.kit (↑n) (Real.log ((v q) b))) (Eq.refl (Tropic.Op.mul Mist.kit (↑n) (Real.log ((v q) b)))) false true h h_2)) (Mist.nnonneg n) ((fun h h_1 h_2 ↦ h_1 (Mist.Rule.bridge_nn (Real.log ((v q) b ^ n)) (Tropic.Op.mul Mist.kit (↑n) (Real.log ((v q) b))) true h h_2)) (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log ((v q) b ^ n)) (Tropic.Op.mul Mist.kit (↑n) (Real.log ((v q) b)))) true ((Tropic.Op.eqSub Mist.kit (Real.log ((v q) b ^ n)) (Tropic.Op.mul Mist.kit (↑n) (Real.log ((v q) b)))).mp _d16.right)) fun h ↦ (fun h ↦ (fun h h_1 h_2 ↦ _d1 (Tropic.Op.sub Mist.kit (Real.log ((v q) (b ^ n))) (Real.log (Tropic.Step.one Mist.kit))) true (Tropic.Pack.spot (Nat.pow 11 8)) _d27 (((((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 9)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap).swap).plus ((Tropic.Pack.spot (Nat.pow 11 1)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap)) (_d28 ((((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 9)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap).swap) (_d6 (Tropic.Op.sub Mist.kit (Real.log ((v q) (b ^ n))) (Real.log (Tropic.Step.one Mist.kit))) ((((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 9)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap).swap) (_d18 (((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 9)).swap).swap (_d19 (((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 9)).swap) (_d7 (Tropic.Op.sub Mist.kit (Real.log ((v q) (b ^ n))) (Real.log (Tropic.Step.one Mist.kit))) (Tropic.Pack.spot (Nat.pow 11 8)) _d27 (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 1)) _d9 (Real.log ((v q) (b ^ n))) (Tropic.Pack.spot (Nat.pow 11 9)) _d29 (Tropic.Op.subRow Mist.kit (Real.log ((v q) (b ^ n))) (Real.log (Tropic.Step.one Mist.kit))))) ((Tropic.Pack.spot (Nat.pow 11 9)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap).swap (_d19 ((Tropic.Pack.spot (Nat.pow 11 9)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap) (_d22 (Real.log ((v q) (b ^ n))) (Tropic.Pack.spot (Nat.pow 11 9)) _d29 (Real.log ((v q) b ^ n)) (Tropic.Pack.spot (Nat.pow 11 10)) _d30 (Mist.Rule.eq_log ((v q) (b ^ n)) ((v q) b ^ n) _d24))))) ((Tropic.Pack.spot (Nat.pow 11 1)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap) (_d28 (Tropic.Pack.spot (Nat.pow 11 1)) (_d31 false (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 11 1)) _d9 h) (Tropic.Pack.spot (Nat.pow 11 10)).swap (_d31 true (Real.log ((v q) b ^ n)) (Tropic.Pack.spot (Nat.pow 11 10)) _d30 h_1))) 0 (_d12 ((((((Tropic.Pack.spot (Nat.pow 11 8)).plus (Tropic.Pack.spot (Nat.pow 11 1))).plus (Tropic.Pack.spot (Nat.pow 11 9)).swap).swap.plus ((Tropic.Pack.spot (Nat.pow 11 9)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap).swap).plus ((Tropic.Pack.spot (Nat.pow 11 1)).plus (Tropic.Pack.spot (Nat.pow 11 10)).swap)).plus ((Tropic.Pack.spot (Nat.pow 11 8)).swap.times 1).swap) 11 (Eq.refl 11) (Eq.refl true)) h_2) (Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one) h (Mist.Rule.bridge_s ((v q) (b ^ n)) (Tropic.Step.one Mist.kit) false _d26 (Tropic.Step.pos_one Mist.kit))) h))))).mp (by rw [rem_pow,p])

lemma tamed (A : Page q) (c : Cool q n) : A.fabric.Tame n :=
  ⟨c.pos, fun x => x.fine.nat_unit c, fun i => i.fine.nat_unit c,
    fun x _ h => x.split h.mem c.pos⟩

lemma Cover.tint (h : A.Cover n f) (pos : 0 < n) (x : A.Point) :
    ∃ y ∈ A.F, Tint x.m f (y^n) := by
  obtain ⟨a,fA,u⟩ := h.local_root x
  obtain ⟨b,s,t⟩ := x.split u.mem pos
  refine ⟨b/a,by exact (Classical.byContradiction fun h ↦ (fun h_1 ↦ h (Weave.memForward (Weave.slash b a) A.F h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash b a)) (Weave.s_one X) A.F (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv a)) A.F (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.slash b a)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv a))) (Weave.slash_atom b a)) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) (Weave.s_one X) A.F x.1 (Weave.memBackward b x.1 s) (Weave.backward x.1 A.F (Point.le x))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.inv a)) A.F A.F A.F (Weave.memBackward (Weave.inv a) A.F (Weave.safe_inv A.F a (safe A) (Weave.memForward a A.F (Weave.memBackward a A.F fA)))) (safe A).1.2))),Tint.make x.ring ?_⟩
  have v : UnitAt x.R (b^n) := by exact (Classical.byContradiction fun h ↦ have _d0 := Local.prime (Point.ring x); let _d1 := Weave.times f (Weave.pow a n); let _d2 := Weave.inv _d1; let _d3 := Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)); have _d4 := Weave.van_iff _d1; have _d5 := Weave.memBackward _d1; have _d6 := Weave.m_pre (Weave.s_one X) (Weave.s_one X) x.2 _d3 (Weave.backward (Weave.s_one X) _d3 (Weave.inv_ge _d1 fun h ↦ (fun h ↦ u.1 (_d4.mp (Weave.memForward _d1 (Weave.s_zero X) h))) (_d5 (Weave.s_zero X) (_d4.mpr h)))); have _d7 := Weave.m_prod _d3 (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)); have _d8 := Weave.ident _d3; have _d9 := Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X); let _d10 := Weave.minus _d1 (Weave.pow b n); have _d11 := Weave.minus_eq _d1 (Weave.pow b n); have _d12 := Weave.triangleZ _d10 (Weave.pow b n) _d1 _d11; have _d13 := Weave.memBackward _d10 x.2 t; have _d14 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)); have _d15 := Weave.memBackward _d2 x.1 u.3; have _d16 := Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)); have _d17 := Weave.memBackward (Weave.pow b n); have _d18 := Weave.memForward (Weave.pow b n) x.1 (Weave.m_join (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow b n)) (Weave.s_one X) x.1 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (Weave.triangleY _d10 (Weave.pow b n) _d1 _d11) (_d5 x.1 u.2) (_d16 (Weave.s_one X) x.1 x.2 _d13 (Weave.backward x.2 x.1 _d0.2.2))); let _d19 := Weave.inv (Weave.pow b n); (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) x.2 h)) (_d6 (_d7 x.2 _d8 (_d9 x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow b n)) _d12 _d13 (Classical.byContradiction fun h_1 ↦ (fun h_2 ↦ h (UnitAt.mk (fun h ↦ (fun h ↦ (fun h ↦ _d0.3 (Weave.forward (Weave.s_one X) x.2 h)) (_d6 (_d7 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) _d8 (_d9 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow b n)) _d12 (Weave.m_refl (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10))) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (Weave.pow b n)) (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) (Weave.s_zero X) h (Weave.m_zero (Weave.s_one X) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10))))) (_d14 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) x.2 x.1 _d15 (Weave.m_swap (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d10)) x.1 x.2 (_d16 x.1 x.2 x.2 _d13 (Weave.m_swap x.1 x.2 x.2 _d0.2.1))))))) (_d17 (Weave.s_zero X) ((Weave.van_iff (Weave.pow b n)).mpr h))) _d18 (Weave.memForward _d19 x.1 h_2))) (Weave.memBackward _d19 x.1 (Weave.local_inv x.1 x.2 (Weave.pow b n) (Point.ring x) _d18 fun h ↦ h_1 (_d17 x.2 h))))) (_d14 x.2 x.2 x.1 _d15 _d0.2.1))))
  rw [div_pow,div_div_eq_mul_div,div_sub_one v.ne]
  exact (Classical.byContradiction fun h ↦ let _d0 := Weave.minus (Weave.times f (Weave.pow a n)) (Weave.pow b n); let _d1 := Weave.slash _d0 (Weave.pow b n); let _d2 := Weave.inv (Weave.pow b n); (fun h_1 ↦ h (Weave.memForward _d1 x.2 h_1)) (Weave.m_prod (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_one X) x.2 (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) x.2 (Weave.eqL (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d1)) (Weave.s_mul (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d0)) (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2))) (Weave.slash_atom _d0 (Weave.pow b n))) (Weave.memBackward _d0 x.2 t) (Weave.m_pre (OAI.NumberTheory.RankCircuits.XL.Silk.atom (_d2)) x.2 x.2 x.1 (Weave.memBackward _d2 x.1 v.3) (Local.prime (Point.ring x)).2.1)))

end Page

variable [FiberAPI]


def cart (p q : Primes) : AddSubgroup (V p) where
        carrier := {w | ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ A : Page q, A.Cover n f}
        zero_mem' := ⟨_,.one,_,.one,Page.first q 0,.one⟩
        neg_mem' := by
          rintro _ ⟨_,o,_,r,_,h⟩
          exact ⟨_,o,_,r.neg,_,h.inv⟩
  /- -/ add_mem' := by
          rintro _ _ ⟨n,o,_,r,A,h⟩ ⟨d,e,_,s,B,k⟩
          obtain ⟨_,a,b⟩ := exists_ge_ge A B
          have t := s.raise n
          have k := (k.up b).raise n
          rw [mul_comm] at t k
          exact ⟨_,o.mul e,_,(r.raise d).add t,_,((h.up a).raise d).mul k⟩

lemma Page.Cover.cartier {A : Page q} (h : A.Cover n f) (o : Octave p n) (r : Rep n w f) :
    w ∈ cart p q :=
  ⟨_,o,_,r,_,h⟩

namespace Cart

lemma bark (h : w ∈ cart p q) :
    ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ A : Page q, A.Bark n f :=
  let ⟨_,o,_,r,_,k⟩ := h
  let ⟨_,_,a,b⟩ := k.normalize o.pos
  ⟨_,o,_,r.shift a,_,b⟩

lemma hush (h : w ∈ cart p q) (r : Seat q) :
    w ∈ hushAt p r.dust :=
  let ⟨_,o,_,rep,A,k⟩ := h
  let ⟨_,_,t⟩ := k.tint o.pos (A.land r)
  hush_at o rep (t.mono (r.dust_le A))

lemma move [MicAPI X] (h : w ∈ cart p q) {a} (g : a ∈ harbor q) :
    cxCV a • w ∈ cart p q :=
  let ⟨_,o,_,rep,A,k⟩ := h
  let ⟨_,s⟩ := (A.raise g).exists
  (k.smul g s o.pos).cartier o (rep.smul _)

lemma anchored [MicAPI X] (p q) : Glacier.Anchored q (cart p q) := by
  rintro a ⟨τ,b⟩ _ h
  rw [← gust_cv a τ b]
  exact move h (gust_mem ..)

end Cart
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end


/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Detection -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

open Filter

variable [FiberAPI]


abbrev glacier (p q : Primes) := Glacier.ice q (asleep p q) (cart p q)

lemma graph_channel (pq : p ≠ q) {r t : Seat q} (kr : r.OverKnot) (kt : t.OverKnot) :
    Glacier.Channel q (glacier p q) (stripe r t) :=
  channel pq kr kt fun _ h =>
    Tableau.exists_color pq kr kt (Cart.hush h.1 r) (Cart.hush h.1 t) (Asleep.every h.2)

namespace Page

lemma Point.seat_le {A : Page q} (x : A.Point) : x.m ≤ x.seat.dust := by
  have h := x.seat.dust_le A
  rwa [x.lands] at h

omit [FiberAPI] in
lemma deep (q) (d) : ∀ᶠ A : Page q in atTop, d ≤ A.n :=
  (eventually_ge_atTop (first q d)).mono fun _ => mono_n

lemma spins (q) (f : X) : (Set.range fun g : Reel q => helm g • f).Finite :=
  let ⟨A,h⟩ := cover q f
  ((A.rollsF (plinth q)).orbit h).subset (by rintro _ ⟨g,rfl⟩; exact ⟨_,helm_mem g,rfl⟩)

lemma vertical_tint (pq : p ≠ q) (ne : n ≠ 0) (r : Rep n w f)
    (h : w ∈ Glacier.invisible q (asleep p q)) :
    ∀ᶠ A : Page q in atTop, ∀ i : A.Panel, ∃ b ∈ A.F, Tint i.dust f (b^n) := by
  have u : ∀ᶠ A : Page q in atTop, ∀ x ∈ Set.range (fun g : Reel q => helm g • f),
      ∃ b ∈ A.F, Tint (mast q).dust x (b^n) := by
    apply (eventually_all_finite (spins q f)).mpr
    rintro _ ⟨g,rfl⟩
    have k := h _ (Reel.det g)
    rw [← helm_cv] at k
    obtain ⟨b,t⟩ := (mast q).fine.hushed pq k ne (r.smul _)
    exact (eventual q b).mono fun _ m => ⟨_,m,t⟩
  filter_upwards [u,eventual q f] with A k hf
  intro i
  obtain ⟨g,e⟩ := whirl_cover i.sail
  obtain ⟨_,m,t⟩ := k (helm g⁻¹ • f) ⟨g⁻¹,rfl⟩
  have t := t.move ((mast q).dust_move (helm_harbor g))
  unfold whirl at e
  rw [e,map_inv,smul_inv_smul,smul_pow'] at t
  have l := A.staysF _ (helm_mem g) m
  exact ⟨_, l, Tint.make i.fine.ring (i.tick.vanishes.mpr
    ⟨sub_mem (by rw [div_eq_mul_inv]; exact A.safe.box.mul_mem hf (A.safe.inv (A.safe.box.pow_mem l n))) A.safe.box.one_mem,
     i.sail.mem_dust.mp (t.read i.sail.center_ring)⟩)⟩

end Page


def Flat (q : Primes) (w : V p) : Prop :=
  ∀ r t : Seat q, r.OverKnot → t.OverKnot → ∀ x y, stripe r t w x y = 0

namespace Flat

variable {A : Page q} (pq : p ≠ q)
variable (h : Flat q w) (o : Octave p n) (r : Rep n w f)
include pq h o r

lemma align {x y : A.Point} (k : x.Knot) {a} (ta : Tint x.m f (a^n))
    (b : A.Panel → X) (m : ∀ i : A.Panel, b i ∈ A.F) (t : ∀ i : A.Panel, Tint i.dust f (b i ^ n))
    (e : ∀ i : A.Panel, Tint (x.m + i.dust) (b i) a)
    {d} (md : d ∈ A.F) (td : Tint y.m f (d^n)) :
    ∃ g ∈ A.F, Tint y.m f (g^n) ∧ ∀ i : A.Panel, y.R ≤ i.W → Tint (y.m + i.dust) (b i) g := by
  have cool := o.cool pq
  obtain ⟨s,u⟩ := y.exists_on
  have l := (y.on_panel s).mp u
  choose c v z using fun (i : A.Panel) (j : y.R ≤ i.W) =>
    (y.edge_fine j).color cool md (m i) td (t i)
  refine ⟨_, A.safe.box.mul_mem md (y.fine.dye_mem cool (v _ l)), td.twist (v _ l), fun i j => ?_⟩
  by_cases ky : y.Knot
  · have inc s := (y.on_panel s).mp (ky.on s)
    have T : Tableau x.seat y.seat w (fun s => c _ (inc s)) := by
      refine ⟨_,o,_,r,_,_,ta.mono x.seat_le,td.mono y.seat_le,fun s => ?_⟩
      exact ⟨v _ (inc s),_,(t _).mono (A.dust_le s),
        (e _).mono (add_le_add x.seat_le (A.dust_le s)),
        (z _ (inc s)).mono (add_le_add y.seat_le (A.dust_le s))⟩
    have eq := T.constant pq k.over ky.over (h _ _ k.over ky.over) s i.sail
    rw [eq]
    simpa only [i.back] using z _ (inc i.sail)
  have eq := (Page.Point.trim ky).unique u ((y.on_sail i).mpr j)
  rw [i.back] at eq
  subst i
  exact z _ j

lemma vanishes (depth : A.n ≠ 0) (c : A.Bark n f)
    (t : ∀ i : A.Panel, ∃ b ∈ A.F, Tint i.dust f (b^n)) : w = 0 := by
  have cool := o.cool pq
  obtain ⟨x,k⟩ := A.knot_exists depth
  obtain ⟨_,ma,ta⟩ := c.nice.tint o.pos x
  choose b m z e using fun i =>
    let ⟨_,m,z⟩ := t i
    (x.edge_fine ((x.on_sail i).mp (k.on _))).align cool ma m ta z
  obtain ⟨_,_,eq⟩ := Fabric.recover (A.tamed cool) c.vu b m
    (fun i => (z i).read i.fine.ring)
    (fun y =>
      let ⟨_,md,td⟩ := c.nice.tint o.pos y
      let ⟨_,md,td,u⟩ := h.align pq o r k ta b m z e md td
      ⟨_,md,td.read y.ring, fun i j => (u i j).read (y.edge_fine j).ring⟩)
  exact (r.zero_iff o.ne).mpr ⟨_,eq.symm⟩

end Flat

lemma Flat.zero (pq : p ≠ q) (h : Flat q w) (g : w ∈ glacier p q) : w = 0 := by
  obtain ⟨_,o,_,r,A,c⟩ := Cart.bark g.1
  obtain ⟨_,a,t,z⟩ := ((eventually_ge_atTop A).and
    ((Page.deep q 1).and (Page.vertical_tint pq o.ne r g.2))).exists
  exact h.vanishes pq o r (Nat.ne_of_gt t) (c.up a) z

theorem detection (pq : p ≠ q) (w : V p) (g : w ∈ glacier p q) (nw : w ≠ 0) :
    ∃ D, Glacier.Channel q (glacier p q) D ∧ ∃ x y, D w x y ≠ 0 := by
  by_contra! h
  exact nw (Flat.zero pq (fun _ _ a b => h _ (graph_channel pq a b)) g)

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Away -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}

namespace Page

lemma mirror_frost (A : Page q) (e : d ≤ A.n) {τ : GLoc q}
    (fix : ∀ c ∈ A.K, rise q τ c = c) :
    mirror q τ ∈ ball q d := by
  have z := primitive_zeta (NeZero.ne (q.val ^ d))
  have h : resC (rise q τ) (zeta (q.val ^ d)) = zeta (q.val ^ d) := by
    apply arch.injective
    rw [arch_resC]
    exact fix _ (A.roots.of_dvd ((A.depth d).mpr e) _ (zeta_primitive _).pow_eq_one)
  rw [resC_rise,cycl_pow q _ z.pow_eq_one] at h
  simp only [mirror,mem_ball_entries,GL2.diagA_a,GL2.diagA_b,GL2.diagA_c,GL2.diagA_d,
    map_zero,map_one,and_true]
  exact root_injective z (h.trans (root_one z.pow_eq_one).symm)

variable [FiberAPI]

lemma bounded (g : Glacier.Bound q w) :
    ∃ n, Octave p n ∧ ∃ f, Rep n w f ∧ ∃ A : Page q, A.Minimal ∧ A.Round n f := by
  obtain ⟨d,t⟩ := g
  obtain ⟨N,nN,h⟩ := at_cover w
  obtain ⟨B,l,_⟩ := cofinal q (N*q.val ^ d)
    (mul_ne_zero nN.ne' (NeZero.ne _)) (frost q d)
  let A := B.bottom
  have e : d ≤ A.n := (A.depth d).mp ((dvd_mul_left ..).trans l)
  have z : OverField A.K w := by
    intro σ r
    obtain ⟨τ,i,rfl⟩ := rise_onto q σ (fun _ m => r _ (A.snow_le m))
    rw [← cxCV_diag]
    change cxCV (croon q τ) • w = w
    rw [croon_cv i]
    exact t τ i (A.mirror_frost e r)
  have hA : At A.M w := h.mono ((dvd_mul_right ..).trans l)
  obtain ⟨_,_,s,_⟩ := h
  obtain ⟨_,r,a⟩ := z.rep_fiber A.large A.roots hA s.kill
  exact ⟨_,.pow ..,_,r,A,B.bottom_min,a⟩

lemma Round.move {A B : Page q} (h : A.Round n f) {a : CX} (s : Sends a A.F B.F) :
    B.Round n (a • f) := by
  refine ⟨B.mem_F.mp (s h.memF),puff_ne _ h.ne,fun v hv => ?_⟩
  let r : Seat q := ⟨v,hv⟩
  obtain ⟨_,m,u⟩ := h.unit _ (r.push a⁻¹).place
  rw [Seat.push_inv_w,puff_div,smul_pow'] at u
  exact ⟨_,B.mem_F.mp (s (A.mem_F.mpr m)),u⟩

variable {a : CX}

lemma based_away (b : a.base = 1) (away : evG q a.ga = 1) (T : Terrace q)
    (m : f ∈ based T.K) : a • f ∈ based T.K := by
  rw [← T.quiet] at *
  intro g h
  obtain ⟨τ,i,e⟩ := T.guard_rise h
  have r : g = croon q τ := by unfold croon; rw [MonoidHom.comp_apply,e,h.1]
  have c : a*g = g*a := by
    refine Duo.ext ?_ (by simp [b])
    rw [Duo.mul_ga,Duo.mul_ga,r,croon_ga i, ← hereG_kin]
    exact semiconj_hereG q (by rw [away]; exact SemiconjBy.one_left _)
  rw [← mul_smul, ← c, mul_smul, m h]

lemma away_diff [MicAPI X] (g : Glacier.Bound q w)
    (b : a.base = 1) (away : evG q a.ga = 1) :
    cxCV a • w - w ∈ cart p q := by
  obtain ⟨n,o,f,r,A,m,t⟩ := bounded g
  obtain ⟨B,l,s⟩ := ((Filter.eventually_ge_atTop A).and (A.raise (harbor_base b))).exists
  have d : A ≤ B.bottom := ⟨l.1, (show A.toTerrace ≤ frost q A.n from m).trans
    (frost_mono (mono_n l))⟩
  have s' : Sends a A.F B.bottom.F := fun _ u => B.bottom.mem_F.mpr
    ⟨B.level (s u), based_away b away _ (B.bottom.coeff (mono d u))⟩
  have t' : B.bottom.Round n ((a • f)/f) :=
    (t.move s').div (t.mono (fiber_mono d.1 (Terrace.mono d.2)))
  have u : B.bottom.Mild n ((a • f)/f) := by
    refine t'.to_mild fun z => ⟨_,B.bottom.safe.box.one_mem,?_⟩
    rw [one_pow,mul_one,map_div₀]
    rw [← z.push_inv (harbor_base b),push_same _ (by simp [away])]
    exact div_self ((map_ne_zero _).mpr t.ne)
  exact (u.minimal B.bottom_min o.pos).cartier o ((r.smul a).sub r)

end Page

theorem differences [FiberAPI] [MicAPI X] (g : Glacier.Bound q w)
    (a : CV) (b : a.base = 1) (away : evG q a.ga = 1) :
    a • w - w ∈ cart p q := by
  have e : a.base = North.loc q 1 := by simp [b]
  rw [← gust_cv _ _ e]
  exact Page.away_diff g (map_one (rise q)) away

end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Fiber.Fees -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {p q : Primes}

variable {n d : ℕ} {w : V p} {f : X}


def toll (q : Primes) := Nat.card (GL2 (ZMod (q.val ^ 1)))

lemma toll_pos (q) : 0 < toll q := Nat.card_pos


def Fees (q : Primes) (b c : ℕ) : Prop :=
  ∃ a : ℕ, c ∣ b * q.val ^ a

namespace Fees

variable {b c : ℕ}

lemma of_dvd (h : Fees q b c) (l : d ∣ c) : Fees q b d :=
  let ⟨_,m⟩ := h
  ⟨_,l.trans m⟩

lemma pay (h : Fees q b c) (cold : Cool q n) (kill : n • w = 0) :
    ∃ d : ℕ, d • (c • w) = b • w := by
  obtain one|lt := eq_or_lt_of_le (show 1 ≤ n from cold.pos)
  · subst n
    rw [one_smul] at kill
    exact ⟨0,by simp [kill]⟩
  obtain ⟨a,e,k⟩ := h
  obtain ⟨m,_,im⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((q.2.coprime_iff_not_dvd.mpr cold).pow_left a) lt
  have t := Nat.mod_add_div (q.val ^ a * m) n
  rw [im] at t
  refine ⟨e*m,?_⟩
  rw [← mul_smul,mul_comm _ c,← mul_assoc,← k,mul_assoc,← t,mul_smul,add_smul,
    one_smul,mul_smul,smul_comm n,kill,smul_zero,add_zero]

private lemma kernel {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (h : ∀ x, f x = 1 → IsUnit x) :
    Nat.card (GL2.map f).ker ∣ Nat.card R ^ 4 := by
  let K := f.toAddMonoidHom.ker
  let g (x : K × K × K × K) : (GL2.map f).ker := by
    have zero (a : K) : f a = 0 := a.property
    refine ⟨⟨1+x.1.1, x.2.1.1, x.2.2.1.1, 1+x.2.2.2.1, h _ (by simp [zero])⟩, ?_⟩
    rw [MonoidHom.mem_ker]
    apply GL2.ext <;> simp [zero]
  have bij : Function.Bijective g := by
    constructor
    · rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
      simp [g]
    rintro ⟨⟨a,b,c,d,_⟩,e⟩
    simp [MonoidHom.mem_ker,GL2.ext_iff] at e
    exact ⟨(⟨a-1, show f _ = 0 by simp [e]⟩,⟨b,e.2.1⟩,⟨c,e.2.2.1⟩,
      ⟨d-1, show f _ = 0 by simp [e]⟩),Subtype.ext (by simp [g])⟩
  rw [← Nat.card_congr (Equiv.ofBijective g bij), Nat.card_prod,Nat.card_prod,Nat.card_prod]
  rw [show ∀ k : ℕ, k*(k*(k*k)) = k^4 from fun _ => by ring]
  exact pow_dvd_pow_of_dvd K.card_addSubgroup_dvd_card 4

abbrev crop (q : Primes) (dn : 1 ≤ d) :=
  GL2.map (ZMod.castHom (pow_dvd_pow q.val dn) (ZMod (q.val ^ 1)))

lemma crop_res (dn : 1 ≤ d) (k : Kq q) :
    crop q dn (Kq.res q d k) = Kq.res q 1 k := by
  apply GL2.ext <;> exact castHom_residue q dn _

lemma crop_kernel (q) (dn : 1 ≤ d) : Fees q 1 (Nat.card (crop q dn).ker) := by
  refine ⟨d*4,?_⟩
  conv_rhs => rw [one_mul,pow_mul,← Nat.card_zmod (q.val ^ d)]
  apply kernel
  intro x
  obtain ⟨a,rfl⟩ : ∃ a, residue q d a = x := ⟨x.val,by simp⟩
  rw [castHom_residue q dn]
  exact fun h => ((isUnit_residue q 1 one_ne_zero a).mp (by simp [h])).map _

lemma total (q) (dn : 1 ≤ d) :
    Fees q (toll q) (Nat.card (GL2 (ZMod (q.val ^ d)))) := by
  obtain ⟨_,e⟩ := crop_kernel q dn
  rw [one_mul] at e
  rw [(crop q dn).ker.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv]
  exact ⟨_, mul_dvd_mul (Subgroup.card_subgroup_dvd_card _) e⟩

end Fees

namespace Page

variable (A : Page q)


def fleet (j : ℕ) : Subgroup (GL2 (ZMod (q.val ^ A.n))) :=
  stopDelta (((ball q j) ⊓ GL2.det.ker).map (Kq.res q A.n))

abbrev Fleet (j : ℕ) := ↥(A.fleet j)

instance (j : ℕ) : Fintype (A.Fleet j) := Fintype.ofFinite _

lemma fleet_size (pos : 1 ≤ A.n) (j) : Fees q (toll q) (Nat.card (A.Fleet j)) :=
  (Fees.total q pos).of_dvd (A.fleet j).card_subgroup_dvd_card

variable {j : ℕ}

def join (g : Reel q) (m : g.1 ∈ ball q j) : A.Fleet j :=
  ⟨Kq.res q A.n g.1, by rw [fleet,stopDelta_eq]; exact ⟨g.1,⟨m,g.2⟩,rfl⟩⟩

namespace Fleet

variable {A} (i : A.Fleet j)

lemma exists_reel : ∃ g : Reel q, g.1 ∈ ball q j ∧ Kq.res q A.n g.1 = i.1 := by
  rcases i with ⟨i,h⟩
  change i ∈ A.fleet j at h
  rw [fleet,stopDelta_eq] at h
  obtain ⟨_,⟨m,k⟩,e⟩ := h
  exact ⟨⟨_,k⟩,m,e⟩

def reel : Reel q := i.exists_reel.choose

lemma deep : i.reel.1 ∈ ball q j := i.exists_reel.choose_spec.1
lemma res : Kq.res q A.n i.reel.1 = i.1 := i.exists_reel.choose_spec.2

end Fleet

lemma fleet_one (pos : 1 ≤ A.n) : Fees q 1 (Nat.card (A.Fleet 1)) := by
  have le : A.fleet 1 ≤ (Fees.crop q pos).ker := by
    rw [fleet,stopDelta_eq]
    rintro _ ⟨_,⟨m,_⟩,rfl⟩
    rw [MonoidHom.mem_ker,Fees.crop_res]
    exact m
  exact (Fees.crop_kernel q pos).of_dvd (Subgroup.card_dvd_of_le le)

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
end
end
end

