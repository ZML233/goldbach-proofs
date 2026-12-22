import Mathlib

-- SPDX-License-Identifier: Apache-2.0
/- Copyright 2026 Alexander J. D. Russell and The Formal Conjectures Authors.
Adapted for v4.36.0 from Alexander J. D. Russell, Erdős Problem 436, part (ii).
https://github.com/AlexxRussell/erdos-436-parts-ii-palomar/tree/390af4092413f2f48b383e03a6c1e70369fdd96b
DOI 10.5281/zenodo.25476716. Apache-2.0. Statement from Goldbach.
Modified for the shared v4.36 dependencies and Goldbach proof checker. -/

open Finset Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace Erdos436
section

def IsPowerResidue (k p a : ℕ) : Prop :=
  (a : ZMod p) ≠ 0 ∧ ∃ x : ZMod p, x ^ k = a

noncomputable def r (k m p : ℕ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ∀ i < m, IsPowerResidue k p (n + i)), (n : ℕ∞)

noncomputable def runLimsup (k m : ℕ) : ℕ∞ :=
  limsup (r k m) (atTop ⊓ 𝓟 {p | p.Prime})

namespace Core

def lin (a : ℕ) (b : ℤ) (n : ℕ) : ℕ := ((a:ℤ)*n+b).toNat

def beta {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) (j : Fin k) : ℝ := b j / (a j:ℝ)

def Forms {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ) :=
  0 < k ∧ (∀ j, 0 < a j) ∧ Function.Injective (beta a b)

def MultiplicativeDisk (f : ℕ → ℂ) :=
  f 1 = 1 ∧ (∀ n, 0 < n → ‖f n‖ ≤ 1) ∧
    ∀ m n, 0 < m → 0 < n → m.Coprime n → f (m*n) = f m*f n

def Weight (M : ℕ) (w : ℕ → ℂ) := Function.Periodic w M ∧ ∀ n, ‖w n‖ ≤ 1

def positivePart (f : ℕ → ℂ) (m : ℕ) := if m = 0 then 0 else f m

def entry {k : ℕ} (a : Fin k → ℕ) (b : Fin k → ℤ)
    (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ) (n : ℕ) :=
  w n * ∏ j, positivePart (f j) (lin (a j) (b j) n)

def partialSum (g : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Icc 1 N, g n

def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :=
  χ n * (n:ℂ)^((t:ℂ)*Complex.I)

def primes (Y : ℝ) := (range (⌊Y⌋₊+1)).filter Nat.Prime

def distSq (f g : ℕ → ℂ) (Y : ℝ) :=
  ∑ p ∈ primes Y, (1 - (f p * conj (g p)).re)/(p:ℝ)

def Strong (f : ℕ → ℂ) :=
  ∀ (q : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (C : ℝ),
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ T → C < distSq f (twist χ t) T

def arch (t : ℝ) (n : ℕ) := Complex.exp (↑(t * Real.log (n:ℝ)) * Complex.I)

def Ordinary : Prop :=
  ∀ {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}, Forms a b → 0 < M →
    ∀ {j : Fin k} {g : ℕ → ℂ}, Strong g →
    ∀ (f : ℝ → Fin k → ℕ → ℂ) (w : ℝ → ℕ → ℂ),
      (∀ X i, MultiplicativeDisk (f X i)) → (∀ X, Weight M (w X)) →
      (∀ X, f X j = g) →
      Tendsto (fun X : ℝ => partialSum (entry a b (f X) (w X)) ⌊X⌋₊ / (X:ℂ)) atTop (𝓝 0)

structure Input : Prop where
  ordinary : Ordinary
  gap : ∀ {ρ : ℝ}, 0 < ρ → ∀ D : ℕ,
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X^D →
      ∀ (χ : DirichletCharacter ℂ q) (s : ℝ), |s| ≤ X^D →
        ρ ≤ |s| → c * Real.log (Real.log X) < distSq (arch 0) (twist χ s) X
  amplify : ∀ {q m : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u s X : ℝ), 0 < m →
    distSq (arch (m*u)) (twist (χ^m) (m*s)) X ≤ (m:ℝ)^2 * distSq (arch u) (twist χ s) X
  cost : ∀ {z : ℂ}, ‖z‖ = 1 ∨ z = 0 → ∀ {m : ℕ}, 0 < m →
    1 - (z^m).re ≤ (m:ℝ)^2 * (1-z.re)
  twistPow : ∀ {q m : ℕ} (χ : DirichletCharacter ℂ q) (s : ℝ) {p : ℕ},
    0 < p → 0 < m → twist (χ^m) (m*s) p = twist χ s p ^ m
  phase : ∀ {n : ℕ}, 0 < n → ∀ t : ℝ, ‖(n:ℂ)^((t:ℂ)*Complex.I)‖ = 1
  mono : ∀ {f : ℕ → ℂ}, MultiplicativeDisk f →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {Y Z : ℝ}, Y ≤ Z →
      distSq f (twist χ t) Y ≤ distSq f (twist χ t) Z
  cont : ∀ {q : ℕ} (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (Y : ℝ),
    Continuous (fun t : ℝ => distSq f (twist χ t) Y)

structure Label (k : ℕ) (f : ℕ → ℂ) : Prop where
  pos : 0 < k
  one : f 1 = 1
  mul : ∀ m n, 0 < m → 0 < n → f (m*n) = f m * f n
  root : ∀ n, 0 < n → f n ^ k = 1

variable {k : ℕ} {f : ℕ → ℂ}

theorem Label.norm (h : Label k f) {n : ℕ} (hn : 0 < n) : ‖f n‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (h.root n hn) h.pos.ne'

theorem Label.disk (h : Label k f) : MultiplicativeDisk f :=
  ⟨h.one, fun _ hn => (h.norm hn).le, fun m n hm hn _ => h.mul m n hm hn⟩

theorem Label.pow (h : Label k f) (a : ℕ) : Label k (fun n => f n ^ a) :=
  ⟨h.pos, by simp [h.one], fun m n hm hn => by rw [h.mul m n hm hn, mul_pow],
   fun n hn => by rw [← pow_mul, mul_comm, pow_mul, h.root n hn, one_pow]⟩

theorem Label.map_pow (h : Label k f) {m : ℕ} (hm : 0 < m) (a : ℕ) :
    f (m^a) = f m ^ a := by
  induction a with
  | zero => simp [h.one]
  | succ a ih => rw [pow_succ, h.mul _ _ (pow_pos hm a) hm, ih, pow_succ]

def Sparse (E : ℕ → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ s : Finset ℕ,
    (∀ p ∈ s, E p ∧ B < p) → ∑ p ∈ s, 1 / (p : ℝ) < ε

def Clean (E : ℕ → Prop) (n : ℕ) := ∀ p, E p → ¬ p ∣ n

structure Model (f : ℕ → ℂ) where
  q : ℕ
  pos : 0 < q
  ψ : ℕ → ℂ
  periodic : ∀ {n m}, n ≡ m [MOD q] → ψ n = ψ m
  plus : ψ 1 = 1
  minus : ∀ n, q ∣ n + 1 → ψ n = 1
  E : ℕ → Prop
  prime : ∀ p, E p → p.Prime
  sparse : Sparse E
  agree : ∀ n, 0 < n → Clean E n → f n = ψ n

def Fits (f : ℕ → ℂ) := Nonempty (Model f)

def Triple (f : ℕ → ℂ) (n : ℕ) := f n = 1 ∧ f (n+1) = 1 ∧ f (n+2) = 1

def freq (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (((Icc 1 N).filter P).card : ℝ) / N

def Density (f : ℕ → ℂ) := ∃ δ : ℝ, 0 < δ ∧ Tendsto (freq (Triple f)) atTop (𝓝 δ)

theorem sparse_of_bounded {E : ℕ → Prop} {C : ℝ}
    (h : ∀ s : Finset ℕ, (∀ p ∈ s, E p) → ∑ p ∈ s, 1 / (p : ℝ) ≤ C) : Sparse E := by
  let V := {x : ℝ | ∃ s : Finset ℕ, (∀ p ∈ s, E p) ∧ x = ∑ p ∈ s, 1 / (p : ℝ)}
  have hb : BddAbove V := ⟨C, by rintro _ ⟨s,hs,rfl⟩; exact h s hs⟩
  intro ε hε
  obtain ⟨_, ⟨s,hs,rfl⟩, hx⟩ := exists_lt_of_lt_csSup
    (show V.Nonempty from ⟨_, ∅, by simp, rfl⟩) (sub_lt_self (sSup V) hε)
  refine ⟨s.sup id, fun t ht => ?_⟩
  have hd : Disjoint s t := disjoint_left.mpr fun p hp hp' =>
    (ht p hp').2.not_ge (le_sup (f := id) hp)
  have hy : ∑ p ∈ s ∪ t, 1 / (p:ℝ) ≤ sSup V := le_csSup hb
    ⟨s ∪ t, fun p hp => (mem_union.mp hp).elim (hs p) (fun h' => (ht p h').1), rfl⟩
  rw [sum_union hd] at hy
  linarith

theorem character_gap {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hk : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ (z : ℂ) (a : ZMod q), z^k = 1 → z ≠ χ a →
      c ≤ 1 - (z * conj (χ a)).re := by
  let S := ((Polynomial.nthRoots k (1:ℂ)).toFinset ×ˢ (univ : Finset (ZMod q))).filter
    (fun x => x.1 ≠ χ x.2)
  let F := fun x : ℂ × ZMod q => 1 - (x.1 * conj (χ x.2)).re
  have mem (z : ℂ) (a : ZMod q) (hz : z ^ k = 1) (ha : z ≠ χ a) : (z,a) ∈ S :=
    mem_filter.mpr ⟨mem_product.mpr ⟨Multiset.mem_toFinset.mpr
      ((Polynomial.mem_nthRoots hk).mpr hz), mem_univ _⟩, ha⟩
  by_cases hs : S.Nonempty
  · obtain ⟨⟨z,a⟩,hx,hm⟩ := S.exists_min_image F hs
    refine ⟨F (z,a), ?_, fun w b hw hwb => hm (w,b) (mem w b hw hwb)⟩
    have hz : z^k = 1 := (Polynomial.mem_nthRoots hk).mp
      (Multiset.mem_toFinset.mp (mem_product.mp (mem_filter.mp hx).1).1)
    have hpos := Complex.normSq_pos.mpr (sub_ne_zero.mpr (show z ≠ χ a from (mem_filter.mp hx).2))
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one hz hk.ne'] at hpos
    dsimp [F]
    nlinarith [χ.norm_le_one a, norm_nonneg (χ a)]
  exact ⟨1, one_pos, fun z a hz ha => (hs ⟨_,mem z a hz ha⟩).elim⟩

theorem sparse_errors (h : Label k f) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {C : ℝ} (hb : ∀ Y, distSq f (twist χ 0) Y ≤ C) :
    Sparse (fun p : ℕ => p.Prime ∧ f p ≠ χ p) := by
  obtain ⟨c,hc,hgap⟩ := character_gap χ h.pos
  apply sparse_of_bounded (C := C / c)
  intro s hs
  rw [le_div_iff₀ hc, sum_mul]
  let Y := ((s.sup id : ℕ) : ℝ)
  refine le_trans ?_ (hb Y)
  simp only [distSq,twist,Complex.ofReal_zero,zero_mul,Complex.cpow_zero,mul_one]
  have sub : s ⊆ primes Y := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      (by unfold Y; exact_mod_cast (show p ≤ s.sup id from le_sup (f := id) hp)))), (hs p hp).1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · apply sum_le_sum
    intro p hp
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (hgap _ _ (h.root _ (hs p hp).1.pos) (hs p hp).2)
      (Nat.cast_nonneg p)
  · intro p hp _
    refine div_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)) (Nat.cast_nonneg _)
    rw [norm_mul, h.norm (mem_filter.mp hp).2.pos, one_mul, RCLike.norm_conj]
    exact χ.norm_le_one _

theorem agree_on_clean (h : Label k f) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : 0 < n) (he : Clean (fun p : ℕ => p.Prime ∧ f p ≠ χ p) n) :
    f n = χ n := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => simp [h.one]
  | prime p hp => exact by_contra fun hne => he p ⟨hp,hne⟩ dvd_rfl
  | mul a b ia ib =>
    have ha := Nat.pos_of_mul_pos_right hn
    have hb := Nat.pos_of_mul_pos_left hn
    rw [h.mul _ _ ha hb, ia ha (fun p hp hd => he p hp (dvd_mul_of_dvd_left hd b)),
      ib hb (fun p hp hd => he p hp (dvd_mul_of_dvd_right hd a)), Nat.cast_mul, map_mul]

theorem fits_of_bounded (h : Label k f) (ho : Odd k) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {C : ℝ} (hb : ∀ Y, distSq f (twist χ 0) Y ≤ C) : Fits f := by
  refine ⟨⟨q, NeZero.pos q, fun n => χ n ^ (k+1), ?_, by simp, ?_, _,
    fun _ hp => hp.1, sparse_errors h χ hb, ?_⟩⟩
  · intro n m hnm
    rw [(ZMod.natCast_eq_natCast_iff n m q).mpr hnm]
  · intro n hn
    have he := (ZMod.natCast_eq_zero_iff (n+1) q).mpr hn
    rw [Nat.cast_add,Nat.cast_one] at he
    rw [eq_neg_of_add_eq_zero_left he, ← map_pow, ho.add_one.neg_one_pow, map_one]
  · intro n hn he
    rw [← agree_on_clean h χ n hn he, pow_succ, h.root n hn, one_mul]

theorem power_distance (I : Input) (h : Label k f) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s X : ℝ) :
    distSq (arch 0) (twist (χ^k) (k*s)) X ≤ (k:ℝ)^2 * distSq f (twist χ s) X := by
  rw [distSq, distSq, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp' := (mem_filter.mp hp).2.pos
  have hz : ‖f p * conj (twist χ s p)‖ = 1 ∨ f p * conj (twist χ s p) = 0 := by
    by_cases hu : IsUnit (p : ZMod q)
    · left
      rw [norm_mul, h.norm hp', one_mul, RCLike.norm_conj, twist, norm_mul,
        I.phase hp', mul_one]
      exact χ.unit_norm_eq_one hu.unit
    · right
      simp [twist, χ.map_nonunit hu]
  have ht := I.cost hz h.pos
  rw [mul_pow, h.root p hp', one_mul, ← map_pow] at ht
  rw [I.twistPow χ s hp' h.pos, show arch 0 p = 1 by simp [arch], one_mul, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)

theorem away (I : Input) (h : Label k f) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (C : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X → ρ ≤ |t| → C < distSq f (twist χ t) X := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr h.pos
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / (k * ρ))
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  obtain ⟨c,hc,hgap⟩ := I.gap (ρ := 1) one_pos 2
  have hg := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc
  filter_upwards [hgap, eventually_ge_atTop (q:ℝ), eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop ((m:ℝ)*k), hg.eventually_ge_atTop ((m:ℝ)^2 * (k^2*C))]
    with X hx hq hX hmX hlarge t ht ht'
  have hq' : (q:ℝ) ≤ X^2 := hq.trans (le_self_pow₀ hX (by decide))
  have hu : |(m:ℝ)*(k*t)| ≤ X^2 := by
    rw [abs_mul,abs_mul,abs_of_pos hm',abs_of_pos hk,← mul_assoc,sq]
    exact mul_le_mul hmX ht (abs_nonneg _) (by linarith)
  have hl : 1 ≤ |(m:ℝ)*(k*t)| := by
    rw [abs_mul,abs_mul,abs_of_pos hm',abs_of_pos hk]
    exact ((div_lt_iff₀ (by positivity : 0 < (k:ℝ)*ρ)).mp hm).le.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht' hk.le) hm'.le)
  have hb := hlarge.trans_lt (hx q hq' ((χ^k)^m) _ hu hl)
  have ha := I.amplify (χ^k) 0 (k*t) X (Nat.cast_pos.mp hm')
  rw [mul_zero] at ha
  by_contra! hs
  exact hb.not_ge (ha.trans (mul_le_mul_of_nonneg_left
    ((power_distance I h χ t X).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))) (sq_nonneg _)))

theorem strong (I : Input) (h : Label k f) (ho : Odd k) (hf : ¬ Fits f) : Strong f := by
  intro q hq χ C
  let : NeZero q := ⟨hq.ne'⟩
  have hu : ∃ Y, C < distSq f (twist χ 0) Y := by
    by_contra! hb
    exact hf (fits_of_bounded h ho χ hb)
  obtain ⟨Y,hY⟩ := hu
  obtain ⟨ρ,hρ,hsmall⟩ := Metric.eventually_nhds_iff.mp
    ((I.cont f χ Y).continuousAt (x := 0) |>.eventually (lt_mem_nhds hY))
  filter_upwards [away I h χ C hρ, eventually_ge_atTop Y] with X hx hX t ht
  rcases lt_or_ge |t| ρ with he | he
  · exact (hsmall (y := t) (by simpa [Real.dist_eq] using he)).trans_le (I.mono h.disk χ t hX)
  exact hx t ht he

theorem Sparse.union {E F : ℕ → Prop} (he : Sparse E) (hf : Sparse F) :
    Sparse (fun p => E p ∨ F p) := by
  intro ε hε
  obtain ⟨B,hB⟩ := he (ε/2) (by positivity)
  obtain ⟨C,hC⟩ := hf (ε/2) (by positivity)
  refine ⟨max B C, fun s hs => ?_⟩
  have h₁ := hB (s.filter E) (by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact ⟨h, (max_lt_iff.mp (hs p hp).2).1⟩)
  have h₂ := hC (s.filter (fun p => ¬ E p)) (by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact ⟨(hs p hp).1.resolve_left h,(max_lt_iff.mp (hs p hp).2).2⟩)
  rw [← sum_filter_add_sum_filter_not s E]
  linarith

theorem fits_k (h : Label k f) : Fits (fun n => f n ^ k) := by
  refine ⟨⟨1,one_pos,fun _ => 1,fun _ => rfl,rfl,fun _ _ => rfl,fun _ => False,
    fun _ hp => hp.elim,?_,fun n hn _ => h.root n hn⟩⟩
  intro ε hε
  refine ⟨0,fun s hs => ?_⟩
  have hem : s = ∅ := eq_empty_of_forall_notMem fun p hp => (hs p hp).1
  simpa [hem] using hε

theorem fits_mod (h : Label k f) {a d : ℕ} (ha : Fits (fun n => f n ^ a))
    (hd : Fits (fun n => f n ^ d)) : Fits (fun n => f n ^ (a % d)) := by
  obtain ⟨A⟩ := ha
  obtain ⟨D⟩ := hd
  let j := a/d
  let b := j * (k-1)
  refine ⟨⟨A.q*D.q, Nat.mul_pos A.pos D.pos, fun n => A.ψ n * D.ψ n ^ b,
    ?_, by simp [A.plus,D.plus], ?_, fun p => A.E p ∨ D.E p,
    fun p hp => hp.elim (A.prime p) (D.prime p), A.sparse.union D.sparse, ?_⟩⟩
  · intro n m he
    rw [A.periodic (he.of_mul_right _),D.periodic (he.of_mul_left _)]
  · intro n hn
    rw [A.minus n ((dvd_mul_right _ _).trans hn),D.minus n ((dvd_mul_left _ _).trans hn),
      one_pow,one_mul]
  · intro n hn hc
    rw [← A.agree n hn (fun p hp => hc p (.inl hp)),
      ← D.agree n hn (fun p hp => hc p (.inr hp)),← pow_mul,← pow_add]
    have he : a + d*b = a % d + d*j*k := by
      have hk : k-1+1 = k := Nat.sub_add_cancel h.pos
      calc
        _ = a % d + d*j*(k-1+1) := by
          have ht : a % d + d*j = a := Nat.mod_add_div _ _
          dsimp [b]
          rw [mul_add (d*j),mul_one,add_comm (d*j*(k-1)),← add_assoc,ht,mul_assoc]
        _ = _ := by rw [hk]
    rw [he,pow_add,mul_comm (d*j),pow_mul,h.root n hn,one_pow,mul_one]

theorem generator (h : Label k f) :
    ∃ d l : ℕ, 0 < d ∧ 0 < l ∧ k = d*l ∧ Fits (fun n => f n ^ d) ∧
      ∀ a, Fits (fun n => f n ^ a) → d ∣ a := by
  have hex : ∃ a, 0 < a ∧ Fits (fun n => f n ^ a) := ⟨k,h.pos,fits_k h⟩
  let d := Nat.find hex
  obtain ⟨hd,hf⟩ := Nat.find_spec hex
  have all (a) (ha : Fits (fun n => f n ^ a)) : d ∣ a := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    exact Nat.find_min hex (Nat.mod_lt a hd) ⟨Nat.pos_of_ne_zero hn,fits_mod h ha hf⟩
  obtain ⟨l,hl⟩ := all k (fits_k h)
  exact ⟨d,l,hd,Nat.pos_of_mul_pos_left (hl ▸ h.pos),hl,hf,all⟩

def count (P : ℕ → Prop) (N : ℕ) : ℝ := ((Icc 1 N).filter P).card

theorem count_le {P Q : ℕ → Prop} {N : ℕ} (h : ∀ n, 0 < n → n ≤ N → P n → Q n) :
    count P N ≤ count Q N := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn,hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn,h n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hp⟩

theorem count_or (P Q : ℕ → Prop) (N : ℕ) :
    count (fun n => P n ∨ Q n) N ≤ count P N + count Q N := by
  unfold count
  have h : (@Finset.filter ℕ (fun n => P n ∨ Q n) (Classical.decPred _) (Icc 1 N)) ⊆
      (Icc 1 N).filter P ∪ (Icc 1 N).filter Q := by
    intro n hn
    simp only [mem_filter, mem_union] at hn ⊢
    exact hn.2.imp (fun hp => ⟨hn.1,hp⟩) (fun hq => ⟨hn.1,hq⟩)
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

theorem count_neg (P : ℕ → Prop) (N : ℕ) :
    count P N + count (fun n => ¬ P n) N = N := by
  unfold count
  rw [← Nat.cast_add,card_filter_add_card_filter_not]
  simp

theorem eventually_linear (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, C ≤ (N:ℝ)*ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C / ε)] with N hN
  exact (div_le_iff₀ hε).mp hN

def Few (P : ℕ → Prop) (ε : ℝ) :=
  ∀ᶠ N : ℕ in atTop, count P N ≤ (N:ℝ) * ε

theorem Few.union {P Q : ℕ → Prop} {a b : ℝ} (hp : Few P a) (hq : Few Q b) :
    Few (fun n => P n ∨ Q n) (a+b) := by
  filter_upwards [hp,hq] with N hN hN'
  rw [mul_add]
  exact (count_or P Q N).trans (add_le_add hN hN')

theorem class_bound {P : ℕ → Prop} {d : ℕ} (N : ℕ)
    (h : ∀ a b, P a → P b → a ≡ b [MOD d]) :
    count P N ≤ (N:ℝ) * (1 / d) + 1 := by
  have hc : ((Icc 1 N).filter P).card ≤ (range (N/d+1)).card := by
    refine card_le_card_of_injOn (fun n => n/d) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Icc.mp (mem_filter.mp hn).1).2))
    · intro a ha b hb hab
      exact Nat.ext_div_modEq hab (h a b (mem_filter.mp ha).2 (mem_filter.mp hb).2)
  rw [card_range] at hc
  rw [mul_one_div]
  exact (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_add,Nat.cast_one]; gcongr; exact Nat.cast_div_le)

theorem classes_bound (P : ℕ → ℕ → Prop) (d : ℕ → ℕ) (s : Finset ℕ) (N : ℕ)
    (h : ∀ i ∈ s, ∀ a b, P i a → P i b → a ≡ b [MOD d i]) :
    count (fun t => ∃ i ∈ s, P i t) N ≤ (N:ℝ) * (∑ i ∈ s, 1 / (d i : ℝ)) + s.card := by
  let A := fun i => (Icc 1 N).filter (P i)
  let R : ℕ → Prop := fun t => ∃ i ∈ s, P i t
  have sub : (@Finset.filter ℕ R (Classical.decPred _) (Icc 1 N)) ⊆ s.biUnion A := by
    intro t ht
    obtain ⟨ht,i,hi,hp⟩ := (@mem_filter ℕ R (Classical.decPred _) _ _).mp ht
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ht,hp⟩⟩
  refine ((Nat.cast_le (α := ℝ)).mpr ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,mul_sum]
  simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, count, A] using
    sum_le_sum (s := s) (fun i hi => class_bound N (h i hi))

def Tail (E : ℕ → Prop) (B : ℕ) (n : ℕ) := ∃ p, E p ∧ B < p ∧ p ∣ n

theorem Sparse.few (E : ℕ → Prop) (hs : Sparse E) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ (F : ℕ → ℕ) (C : ℕ), 0 < C →
      (∀ t, 0 < t → 0 < F t ∧ F t ≤ C*t) →
      (∀ p, E p → B < p → ∀ a b, p ∣ F a → p ∣ F b → a ≡ b [MOD p]) →
      Few (fun t => Tail E B (F t)) ε := by
  obtain ⟨B,hB⟩ := hs (ε/2) (by positivity)
  refine ⟨B, fun F C hC hF hmod => ?_⟩
  obtain ⟨L,hL⟩ := hs (ε/4/C) (by positivity)
  filter_upwards [eventually_linear (L+1) (show 0 < ε/4 by positivity)] with N hN
  let S := (Icc 1 (C*N)).filter fun p => E p ∧ B < p
  have hS (p) (hp : p ∈ S) := (mem_filter.mp hp).2
  have h₁ := count_le (P := fun t => Tail E B (F t))
    (Q := fun t => ∃ p ∈ S, p ∣ F t) (N := N) (by
      rintro t ht ht' ⟨p,hp,hb,hd⟩
      have hle := (Nat.le_of_dvd (hF t ht).1 hd).trans
        ((hF t ht).2.trans (Nat.mul_le_mul_left C ht'))
      exact ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hle⟩,hp,hb⟩,hd⟩)
  refine h₁.trans ((classes_bound (fun p t => p ∣ F t) id S N
    (fun p hp => hmod p (hS p hp).1 (hS p hp).2)).trans ?_)
  let T := S.filter (L < ·)
  have hT := hL T fun p hp => ⟨(hS p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have hcard : (T.card:ℝ) ≤ (C:ℝ)*N*(∑ p ∈ T, 1/(p:ℝ)) := by
    rw [mul_sum]
    calc
      _ = ∑ _p ∈ T, (1:ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp₁,hp₂⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
        rw [mul_one_div,le_div_iff₀ (by positivity : 0 < (p:ℝ)),one_mul]
        exact_mod_cast hp₂
  have hsub : S ⊆ range (L+1) ∪ T := by
    intro p hp
    exact mem_union.mpr ((le_or_gt p L).imp (fun h => mem_range.mpr (by omega))
      (fun h => mem_filter.mpr ⟨hp,h⟩))
  have hst := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at hst
  have hst' : (S.card:ℝ) ≤ (L:ℝ)+1+T.card := by exact_mod_cast hst
  have hsmall : (T.card:ℝ) ≤ (N:ℝ)*(ε/4) := by
    refine hcard.trans ((mul_le_mul_of_nonneg_left hT.le (by positivity : 0 ≤ (C:ℝ)*N)).trans ?_)
    have : (C:ℝ) ≠ 0 := by positivity
    field_simp
    exact le_rfl
  have ht := mul_le_mul_of_nonneg_left (hB S hS).le (Nat.cast_nonneg (α := ℝ) N)
  simp only [id_eq]
  linarith

def Period (W : ℕ) (P : ℕ → Prop) := ∀ a b, a ≡ b [MOD W] → (P a ↔ P b)

theorem period_upper {W : ℕ} (hw : 0 < W) {P : ℕ → Prop} (hp : Period W P) (N : ℕ) :
    count P N ≤ (N:ℝ) * (((range W).filter P).card / (W:ℝ)) + W := by
  let S := (range W).filter P
  refine (count_le (Q := fun n => ∃ i ∈ S, n ≡ i [MOD W]) (by
    intro n _ _ h
    have hn := Nat.mod_modEq n W
    exact ⟨n % W, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hw), (hp _ _ hn).mpr h⟩,hn.symm⟩)).trans ?_
  refine (classes_bound (fun i n => n ≡ i [MOD W]) (fun _ => W) S N
    (fun i _ _ _ ha hb => ha.trans hb.symm)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one_div]
  exact add_le_add le_rfl (Nat.cast_le.mpr ((card_filter_le _ _).trans (card_range W).le))

theorem period_limit {W : ℕ} (hw : 0 < W) {P : ℕ → Prop} (hp : Period W P) :
    ∃ c : ℝ, Tendsto (freq P) atTop (𝓝 c) := by
  let c := (((range W).filter P).card : ℝ) / W
  have hw' : 0 < (W:ℝ) := by positivity
  have he : ((@Finset.filter ℕ (fun i => ¬ P i) (Classical.decPred _) (range W)).card : ℝ) / W = 1 - c := by
    apply eq_sub_of_add_eq
    dsimp [c]
    rw [add_comm,← add_div,← Nat.cast_add,card_filter_add_card_filter_not,card_range,div_self hw'.ne']
  refine ⟨c, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [eventually_linear W (show 0 < ε/2 by positivity), eventually_gt_atTop 0]
    with N hb hn
  have hn' : 0 < (N:ℝ) := by positivity
  have hu : count P N ≤ (N:ℝ)*c + W := period_upper hw hp N
  have hl := period_upper hw (P := fun i => ¬ P i) (fun a b h => not_congr (hp a b h)) N
  rw [he] at hl
  change dist (count P N / N) c < ε
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hn',div_lt_iff₀ hn']
  constructor <;> nlinarith [count_neg P N, mul_pos hn' hε]

theorem close_freq {P Q R : ℕ → Prop} {ε : ℝ} (hr : Few R ε)
    (h : ∀ n, 0 < n → ¬ R n → (P n ↔ Q n)) :
    ∀ᶠ N : ℕ in atTop, dist (freq P N) (freq Q N) ≤ ε := by
  filter_upwards [hr,eventually_gt_atTop 0] with N hb hn
  have h₁ : count P N ≤ count Q N + count R N := by
    refine le_trans (count_le ?_) (count_or Q R N)
    exact fun n hpos _ hp => or_iff_not_imp_right.mpr fun hnr => (h n hpos hnr).mp hp
  have h₂ : count Q N ≤ count P N + count R N := by
    refine le_trans (count_le ?_) (count_or P R N)
    exact fun n hpos _ hq => or_iff_not_imp_right.mpr fun hnr => (h n hpos hnr).mpr hq
  change dist (count P N / N) (count Q N / N) ≤ ε
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)),
    div_le_iff₀ (by positivity : 0 < (N:ℝ)),abs_le]
  constructor <;> linarith

theorem high_powers (S : Finset ℕ) (hs : ∀ p ∈ S, 2 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ i : ℕ, Few (fun n => ∃ p ∈ S, p^R ∣ n+i) ε := by
  obtain ⟨R,hR⟩ := pow_unbounded_of_one_lt ((S.card:ℝ)/(ε/2)) (by norm_num : (1:ℝ) < 2)
  have hsum : ∑ p ∈ S, 1 / ((p^R:ℕ):ℝ) ≤ ε/2 := by
    refine le_trans (sum_le_card_nsmul _ _ ((1:ℝ)/2^R) ?_) ?_
    · intro p hp
      rw [Nat.cast_pow]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num)
        (by exact_mod_cast hs p hp) R)
    rw [nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ (by positivity : 0 < ε/2)).mp hR).le
  refine ⟨R, fun i => ?_⟩
  filter_upwards [eventually_linear S.card (show 0 < ε/2 by positivity)] with N hN
  refine (classes_bound (fun p n => p^R ∣ n+i) (· ^ R) S N
    (fun p _ a b ha hb => Nat.ModEq.add_right_cancel' i
      (ha.modEq_zero_nat.trans hb.zero_modEq_nat))).trans ?_
  linarith [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) N)]

def Bad (E : ℕ → Prop) (B R : ℕ) (n : ℕ) :=
  Tail E B n ∨ ∃ p ∈ (Icc 1 B).filter E, p^R ∣ n

theorem Model.rare (A : Model f) {ε : ℝ} (hε : 0 < ε) :
    ∃ B R : ℕ, ∀ i, Few (fun n => Bad A.E B R (n+i)) (ε+ε) := by
  obtain ⟨B,hB⟩ := A.sparse.few A.E hε
  obtain ⟨R,hR⟩ := high_powers ((Icc 1 B).filter A.E)
    (fun p hp => (A.prime p (mem_filter.mp hp).2).two_le) hε
  refine ⟨B,R,fun i => Few.union (hB (fun n => n+i) (1+i) (by omega) ?_ ?_) (hR i)⟩
  · intro t ht
    exact ⟨by omega, by rw [add_mul,one_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right i ht) _⟩
  · exact fun _ _ _ _ _ ha hb => Nat.ModEq.add_right_cancel' i
      (ha.modEq_zero_nat.trans hb.zero_modEq_nat)

def block (B R : ℕ) := (B.factorial)^R

theorem block_pos (B R : ℕ) : 0 < block B R := pow_pos (Nat.factorial_pos _) _

theorem Model.clean_div (A : Model f) {n B R : ℕ} (hn : ¬ Bad A.E B R n) :
    Clean A.E (n / n.gcd (block B R)) := by
  intro p hp hd
  let L := block B R
  have hpn := hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n L))
  have hle : p ≤ B := le_of_not_gt fun h => hn (.inl ⟨p,hp,h,hpn⟩)
  have hp' := (A.prime p hp).pos
  have hpow : p^R ∣ L := pow_dvd_pow_of_dvd (Nat.dvd_factorial hp' hle) _
  have hcop := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n (block_pos B R))
  have hdiv : p^R ∣ n.gcd L := by
    apply ((hcop.of_dvd_left hd).pow_left R).dvd_of_dvd_mul_right
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right n L)]
  exact hn (.inr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp',hle⟩,hp⟩,hdiv.trans (Nat.gcd_dvd_left _ _)⟩)

theorem Model.eq_mod (A : Model f) (hf : Label k f) {B R n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (h₁ : ¬ Bad A.E B R n) (h₂ : ¬ Bad A.E B R m)
    (he : n ≡ m [MOD block B R * A.q]) : f n = f m := by
  let L := block B R
  let d := n.gcd L
  have hd : 0 < d := Nat.gcd_pos_of_pos_right n (block_pos B R)
  have heq : d = m.gcd L := (he.of_mul_right A.q).gcd_eq
  have dn : d ∣ n := Nat.gcd_dvd_left _ _
  have dm : d ∣ m := heq.symm ▸ Nat.gcd_dvd_left m L
  have hq : n / d ≡ m / d [MOD A.q] := by
    apply Nat.ModEq.mul_left_cancel' hd.ne'
    rw [Nat.mul_div_cancel' dn,Nat.mul_div_cancel' dm]
    exact he.of_dvd (mul_dvd_mul_right (Nat.gcd_dvd_right n L) _)
  have eq (a) (ha : 0 < a) (hd' : d ∣ a) (hc : Clean A.E (a/d)) :
      f a = f d * A.ψ (a/d) := by
    have hp := Nat.div_pos (Nat.le_of_dvd ha hd') hd
    rw [← A.agree _ hp hc, ← hf.mul _ _ hd hp, Nat.mul_div_cancel' hd']
  rw [eq n hn dn (A.clean_div h₁), eq m hm dm (by rw [heq]; exact A.clean_div h₂), A.periodic hq]

theorem Model.limit (A : Model f) (hf : Label k f) :
    ∃ δ : ℝ, Tendsto (freq (Triple f)) atTop (𝓝 δ) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  let e := ε / 20
  have he : 0 < e := by unfold e; positivity
  obtain ⟨B,R,hbad⟩ := A.rare he
  let D := Bad A.E B R
  let U := fun n => D n ∨ D (n+1) ∨ D (n+2)
  let W := block B R * A.q
  let P := fun n => ∃ m, 0 < m ∧ ¬ U m ∧ m ≡ n [MOD W] ∧ Triple f m
  have hp : Period W P := by
    intro a b h
    constructor
    · rintro ⟨m,hm,hu,hm',ht⟩
      exact ⟨m,hm,hu,hm'.trans h,ht⟩
    · rintro ⟨m,hm,hu,hm',ht⟩
      exact ⟨m,hm,hu,hm'.trans h.symm,ht⟩
  have hc := close_freq (P := Triple f) (Q := P) ((hbad 0).union ((hbad 1).union (hbad 2)))
    (by
      intro n hn hnu
      constructor
      · exact fun ht => ⟨n,hn,hnu,Nat.ModEq.refl _,ht⟩
      rintro ⟨m,hm,hmu,hmn,ht⟩
      change ¬ (D n ∨ D (n+1) ∨ D (n+2)) at hnu
      change ¬ (D m ∨ D (m+1) ∨ D (m+2)) at hmu
      simp only [not_or] at hnu hmu
      unfold Triple at *
      rw [A.eq_mod hf hm hn hmu.1 hnu.1 hmn,
        A.eq_mod hf (by omega) (by omega) hmu.2.1 hnu.2.1 (hmn.add_right 1),
        A.eq_mod hf (by omega) (by omega) hmu.2.2 hnu.2.2 (hmn.add_right 2)] at ht
      exact ht)
  obtain ⟨c,ht⟩ := period_limit (Nat.mul_pos (block_pos B R) A.pos) hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.and (Metric.tendsto_nhds.mp ht e he))
  have bound (n) (hn : N ≤ n) : dist (freq (Triple f) n) c < ε/2 := by
    have hb := dist_triangle (freq (Triple f) n) (freq P n) c
    obtain ⟨h₁,h₂⟩ := hN n hn
    dsimp [e] at h₁ h₂
    linarith
  refine ⟨N, fun n hn => ?_⟩
  exact lt_of_le_of_lt (dist_triangle_right _ _ c) (by linarith [bound n hn,bound N le_rfl])

theorem affine_bound {a : ℕ} (ha : 0 < a) (b t : ℕ) (ht : 0 < t) :
    0 < a*t+b ∧ a*t+b ≤ (a+b)*t := by
  rw [add_mul]
  exact ⟨by positivity, Nat.add_le_add_left (Nat.le_mul_of_pos_right b ht) _⟩

theorem Model.sieve (A : Model f) :
    ∃ M : ℕ, 0 < M ∧ A.q ∣ M ∧
    ∀ (a b : ℕ), 0 < a → (∀ p, p.Prime → ¬ p ∣ M → p.Coprime a) →
      (∀ p, p.Prime → p ∣ M → ∀ t, ¬ p ∣ a*t+b) →
      Few (fun t => ¬ Clean A.E (a*t+b)) (1/6) := by
  obtain ⟨B,hB⟩ := A.sparse.few A.E (show (0:ℝ) < 1/6 by norm_num)
  let M := A.q * B.factorial
  refine ⟨M,Nat.mul_pos A.pos (Nat.factorial_pos _),dvd_mul_right _ _,
    fun a b ha hc havoid => ?_⟩
  have h := hB (fun t => a*t+b) (a+b) (by omega) (affine_bound ha b) (by
    intro p hp _ t u ht hu
    have hp' := A.prime p hp
    have hnd : ¬ p ∣ M := fun hd => havoid p hp' hd t ht
    exact Nat.ModEq.cancel_left_of_coprime (hc p hp' hnd)
      (Nat.ModEq.add_right_cancel' b (ht.modEq_zero_nat.trans hu.zero_modEq_nat)))
  filter_upwards [h] with N hN
  refine le_trans (count_le ?_) hN
  intro t _ _ hn
  unfold Clean at hn
  push Not at hn
  obtain ⟨p,hp,hd⟩ := hn
  refine ⟨p,hp,lt_of_not_ge (fun hle => ?_),hd⟩
  have hp' := A.prime p hp
  exact havoid p hp' (dvd_mul_of_dvd_right (Nat.dvd_factorial hp'.pos hle) _) t hd

theorem positive_of_affine {P R : ℕ → Prop} {δ : ℝ}
    (ht : Tendsto (freq P) atTop (𝓝 δ)) (hr : Few R (1/6+(1/6+1/6)))
    {a : ℕ} (ha : 0 < a) (b : ℕ) (hp : ∀ t, 0 < t → ¬ R t → P (a*t+b)) : 0 < δ := by
  let C := a+b
  have hc : 0 < C := by unfold C; omega
  have hlim : Tendsto (fun t => C*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t hc) tendsto_id
  have hc' : 0 < (C:ℝ) := by positivity
  refine lt_of_lt_of_le (show (0:ℝ) < 1/(2*C) by positivity) (ge_of_tendsto (ht.comp hlim) ?_)
  filter_upwards [hr,eventually_gt_atTop 0] with T hT ht'
  have hin : count (fun t => ¬ R t) T ≤ count P (C*T) := by
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun t => a*t+b) ?_ ?_
    · intro t h
      obtain ⟨h,hn⟩ := (@mem_filter ℕ (fun t => ¬ R t) (Classical.decPred _) _ _).mp h
      obtain ⟨hl,hu⟩ := mem_Icc.mp h
      obtain ⟨h₁,h₂⟩ := affine_bound ha b t hl
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂.trans (Nat.mul_le_mul_left C hu)⟩, hp t hl hn⟩
    · exact fun t _ u _ e => Nat.mul_left_cancel ha (Nat.add_right_cancel e)
  change 1/(2*(C:ℝ)) ≤ count P (C*T) / ((C*T:ℕ):ℝ)
  rw [Nat.cast_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  have hlow : (T:ℝ) ≤ 2 * count P (C*T) := by linarith [count_neg R T]
  linarith [mul_le_mul_of_nonneg_left hlow hc'.le]

theorem model_density (A : Model f) (h : Label k f) : Density f := by
  obtain ⟨δ,ht⟩ := A.limit h
  refine ⟨δ,?_,ht⟩
  obtain ⟨M,hM,hq,hs⟩ := A.sieve
  let L := M^k
  have hl : 0 < L := pow_pos hM k
  have hd : M ∣ L := dvd_pow_self _ h.pos.ne'
  have cop (p : ℕ) (hp : p.Prime) (hn : ¬ p ∣ M) : p.Coprime (L*M) := by
    have hcp := hp.coprime_iff_not_dvd.mpr hn
    exact (hcp.pow_right k).mul_right hcp
  have mid (t) : L*M*t+(L-1)+1 = L*(M*t+1) := by
    rw [add_assoc, Nat.sub_add_cancel hl, mul_add, mul_one, mul_assoc]
  have right (t) : L*M*t+(L+1) = L*(M*t+1)+1 := by
    rw [← add_assoc,mul_add,mul_one,mul_assoc]
  have h₀ := hs M 1 hM (fun _ hp hn => hp.coprime_iff_not_dvd.mpr hn)
    (fun _ hp hpm t hdiv => hp.not_dvd_one ((Nat.dvd_add_right
      (dvd_mul_of_dvd_left hpm t)).mp hdiv))
  have h₁ := hs (L*M) (L-1) (Nat.mul_pos hl hM) cop (by
    intro p hp hpm t hdiv
    apply hp.not_dvd_one
    apply (Nat.dvd_add_right hdiv).mp
    rw [mid]
    exact dvd_mul_of_dvd_left (hpm.trans hd) _)
  have h₂ := hs (L*M) (L+1) (Nat.mul_pos hl hM) cop (by
    intro p hp hpm t hdiv
    rw [right] at hdiv
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left (hpm.trans hd) _)).mp hdiv))
  refine positive_of_affine ht (h₀.union (h₁.union h₂)) (Nat.mul_pos hl hM) (L-1) ?_
  intro t ht' hgood
  simp only [not_or,not_not] at hgood
  have hplus (a) (ha : A.q ∣ a) (hg : Clean A.E (a+1)) : f (a+1) = 1 := by
    rw [A.agree _ (by omega) hg, A.periodic (show a+1 ≡ 1 [MOD A.q] by
      simpa using ha.modEq_zero_nat.add_right 1), A.plus]
  have hx := dvd_mul_of_dvd_left (hq.trans hd) (M*t+1)
  have hm := hplus _ (dvd_mul_of_dvd_left hq t) hgood.1
  refine ⟨?_,?_,?_⟩
  · rw [A.agree _ (by have := Nat.mul_pos (Nat.mul_pos hl hM) ht'; omega) hgood.2.1,
      A.minus _ (by rw [mid]; exact hx)]
  · rw [mid,h.mul _ _ hl (by omega),hm,mul_one]
    exact (h.map_pow hM k).trans (h.root _ hM)
  · rw [show L*M*t+(L-1)+2 = L*M*t+(L+1) by omega, right]
    exact hplus _ hx (by rw [← right]; exact hgood.2.2)

abbrev Index := Fin 3 → ℕ

def grid (s : Finset ℕ) : Finset Index := Fintype.piFinset (fun _ => s)

def term (f : ℕ → ℂ) (a : Index) (n : ℕ) := ∏ i, f (n+i.val) ^ a i

def mean (f : ℕ → ℂ) (a : Index) (N : ℕ) := partialSum (term f a) N / (N:ℂ)

theorem ordinary_three (I : Input) (h : Label k f) (a : Index) (j : Fin 3)
    (hj : Strong (fun n => f n ^ a j)) : Tendsto (mean f a) atTop (𝓝 0) := by
  let u := fun _ : Fin 3 => (1:ℕ)
  let v := fun i : Fin 3 => (i.val:ℤ)
  let g := fun (i : Fin 3) (n : ℕ) => f n ^ a i
  have he : Forms u v := by
    refine ⟨by decide, fun _ => one_pos, fun i l e => Fin.ext ?_⟩
    simp [beta,u,v] at e
    exact e
  have ht := I.ordinary (j := j) he (M := 1) one_pos hj (fun _ => g) (fun _ _ => 1)
    (fun _ i => (h.pow (a i)).disk) (fun _ => ⟨fun _ => rfl,fun _ => by simp⟩)
    (fun _ => rfl)
  apply (ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards with N
  simp only [Function.comp_apply, Nat.floor_natCast, Complex.ofReal_natCast, mean, partialSum]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hpos := (mem_Icc.mp hn).1
  rw [entry, one_mul, term]
  refine prod_congr rfl fun i _ => ?_
  have he' : lin (u i) (v i) n = n+i.val := by simp [lin,u,v]; omega
  rw [he',positivePart,ite_eq_right (by omega)]

theorem orthogonal {z : ℂ} {l : ℕ} (hz : z^l = 1) :
    ∑ a ∈ range l, z^a = if z = 1 then (l:ℂ) else 0 := by
  split
  · next h => simp [h]
  · next h =>
      have he := geom_sum_mul z l
      rw [hz,sub_self] at he
      exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h)

theorem expand_grid (f g : ℕ → ℂ) (s : Finset ℕ) (l : ℕ)
    (hs : ∀ n, 0 < n → ∑ a ∈ s, f n ^ a = if g n = 1 then (l:ℂ) else 0)
    (N : ℕ) : ∑ a ∈ grid s, mean f a N = (l:ℂ)^3 * (freq (Triple g) N : ℂ) := by
  simp only [mean,partialSum,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  have he : ∑ n ∈ Icc 1 N, ∑ a ∈ grid s, term f a n =
      (l:ℂ)^3 * (((Icc 1 N).filter (Triple g)).card:ℂ) := by
    rw [← sum_boole, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn' := (mem_Icc.mp hn).1
    unfold grid term
    rw [← prod_univ_sum (fun _ : Fin 3 => s) (fun i a => f (n+i.val) ^ a),
      Fin.prod_univ_three]
    change (∑ a ∈ s, f n ^ a) * (∑ a ∈ s, f (n+1) ^ a) * (∑ a ∈ s, f (n+2) ^ a) = _
    rw [hs n hn',hs (n+1) (by omega),hs (n+2) (by omega)]
    by_cases h₀ : g n = 1 <;> by_cases h₁ : g (n+1) = 1 <;> by_cases h₂ : g (n+2) = 1 <;>
      simp [Triple,h₀,h₁,h₂,pow_succ]
  rw [he,freq,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,
    div_eq_mul_inv,mul_assoc]

def multiples (d l : ℕ) := (range l).image (d * ·)

theorem cancel_grid (I : Input) (h : Label k f) (ho : Odd k) {d l : ℕ}
    (hd : 0 < d) (hkl : k = d*l) (hdiv : ∀ a, Fits (fun n => f n ^ a) → d ∣ a) :
    Tendsto (fun N => (k:ℂ)^3 * (freq (Triple f) N : ℂ) -
      (l:ℂ)^3 * (freq (Triple (fun n => f n ^ d)) N : ℂ)) atTop (𝓝 0) := by
  let S := grid (range k)
  let T := grid (multiples d l)
  have hsub : T ⊆ S := by
    intro a ha
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨b,hb,he⟩ := mem_image.mp (Fintype.mem_piFinset.mp ha i)
    exact mem_range.mpr (by rw [← he,hkl]; exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hd)
  have ht : Tendsto (fun N => ∑ a ∈ S \ T, mean f a N) atTop (𝓝 0) := by
    have hz (a) (ha : a ∈ S \ T) : Tendsto (mean f a) atTop (𝓝 0) := by
      obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
      have hex : ∃ j, ¬ Fits (fun n => f n ^ a j) := by
        by_contra! hall
        apply hn
        apply Fintype.mem_piFinset.mpr
        intro i
        obtain ⟨b,hb⟩ := hdiv (a i) (hall i)
        have hlt := mem_range.mp (Fintype.mem_piFinset.mp ha i)
        rw [hb,hkl] at hlt
        exact mem_image.mpr ⟨b,mem_range.mpr ((Nat.mul_lt_mul_left hd).mp hlt),hb.symm⟩
      obtain ⟨j,hj⟩ := hex
      exact ordinary_three I h a j (strong I (h.pow (a j)) ho hj)
    simpa using tendsto_finsetSum (f := mean f) (a := fun _ => 0) (S \ T) hz
  apply ht.congr'
  filter_upwards with N
  rw [sum_sdiff_eq_sub hsub, expand_grid f f _ k (fun n hn => orthogonal (h.root n hn)),
    expand_grid f (fun n => f n ^ d) _ l]
  intro n hn
  unfold multiples
  rw [sum_image (fun a _ b _ hab => Nat.mul_left_cancel hd hab)]
  simp only [pow_mul]
  exact orthogonal (by rw [← pow_mul,← hkl,h.root n hn])

theorem density (I : Input) (h : Label k f) (ho : Odd k) : Density f := by
  obtain ⟨d,l,hd,hl,hkl,⟨A⟩,hdiv⟩ := generator h
  obtain ⟨δ,hδ,ht⟩ := model_density A (h.pow d)
  have he := (cancel_grid I h ho hd hkl hdiv).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).const_mul ((l:ℂ)^3))
  have hk := h.pos
  have hk' : (k:ℂ)^3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hk.ne')
  have hus : Tendsto (fun N => (freq (Triple f) N : ℂ)) atTop
      (𝓝 (((l:ℂ)^3 * δ) / k^3)) := by
    simp only [Function.comp_def, sub_add_cancel, zero_add] at he
    apply (he.div_const ((k:ℂ)^3)).congr'
    filter_upwards with N
    exact mul_div_cancel_left₀ _ hk'
  refine ⟨(l:ℝ)^3 * δ / k^3, by positivity, ?_⟩
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hus
  rw [show (l:ℂ)^3 * δ / k^3 = ((l^3 * δ / k^3 : ℝ):ℂ) by push_cast; rfl] at hr
  simpa only [Function.comp_def,Complex.ofReal_re] using hr

theorem cyclic_character (G : Type) [CommGroup G] [Finite G] [IsCyclic G] (k : ℕ) :
    ∃ χ : G →* ℂ, (∀ x, χ x ^ k = 1) ∧ ∀ x, χ x = 1 → ∃ y, y^k = x := by
  let H := (powMonoidHom (α := G) k).range
  let Q := G ⧸ H
  let π : G →* Q := QuotientGroup.mk' H
  have : IsCyclic Q := isCyclic_of_surjective π (QuotientGroup.mk'_surjective H)
  let n := Nat.card Q
  have : NeZero n := ⟨Nat.card_pos.ne'⟩
  let e : Q ≃* rootsOfUnity n ℂ := mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity n).symm
  let ι : Q →* ℂ := (Units.coeHom ℂ).comp ((rootsOfUnity n ℂ).subtype.comp e.toMonoidHom)
  have hinj : Function.Injective ι := by
    intro a b hab
    exact e.injective (Subtype.ext (Units.ext hab))
  refine ⟨ι.comp π, fun x => ?_, fun x hx => ?_⟩
  · have he : π (x^k) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
    rw [MonoidHom.comp_apply,← map_pow,← map_pow,he,map_one]
  · have he : π x = 1 := hinj (hx.trans (map_one ι).symm)
    exact (QuotientGroup.eq_one_iff x).mp he

theorem local_character (k p : ℕ) (hp : p.Prime) :
    ∃ f : ℕ → ℂ, (∀ n, f n ^ k = 1) ∧ f 1 = 1 ∧
      (∀ m n, 0 < m → 0 < n → m*n < p → f (m*n) = f m * f n) ∧
      ∀ n, 0 < n → n < p → f n = 1 → IsPowerResidue k p n := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨χ,hχ,hker⟩ := cyclic_character (ZMod p)ˣ k
  let F := fun a : ZMod p => if h : a ≠ 0 then χ (Units.mk0 a h) else 1
  have ev (a : ZMod p) (ha : a ≠ 0) : F a = χ (Units.mk0 a ha) := dite_eq_left ha
  have nz (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n:ZMod p) ≠ 0 :=
    fun hz => hlt.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  refine ⟨fun n => F n, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro n
    unfold F
    split
    · exact hχ _
    · exact one_pow _
  · rw [Nat.cast_one,ev _ one_ne_zero,show Units.mk0 (1:ZMod p) one_ne_zero = 1 from
      Units.ext rfl, map_one]
  · intro m n hm hn hmn
    have h₁ := nz m hm ((Nat.le_mul_of_pos_right m hn).trans_lt hmn)
    have h₂ := nz n hn ((Nat.le_mul_of_pos_left n hm).trans_lt hmn)
    rw [ev _ (nz _ (Nat.mul_pos hm hn) hmn),ev _ h₁,ev _ h₂,← map_mul]
    exact congrArg χ (Units.ext (Nat.cast_mul m n))
  · intro n hn hlt h
    have ha := nz n hn hlt
    rw [ev _ ha] at h
    obtain ⟨y,hy⟩ := hker _ h
    exact ⟨ha,y,by rw [← Units.val_pow_eq_pow_val,hy]; rfl⟩

theorem subseq {F : ℕ → ℕ → ℂ} (hk : 0 < k) (hF : ∀ i n, F i n ^ k = 1) :
    ∃ (g : ℕ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, ∀ᶠ i in atTop, F (φ i) n = g n := by
  let S := (Polynomial.nthRoots k (1:ℂ)).toFinset
  let u : ℕ → ℕ → ↥S := fun i n =>
    ⟨F i n, Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hk).mpr (hF i n))⟩
  obtain ⟨g,φ,hφ,ht⟩ := CompactSpace.tendsto_subseq u
  refine ⟨fun n => g n, φ,hφ,fun n => ?_⟩
  have he := tendsto_pi_nhds.mp ht n
  rw [nhds_discrete] at he
  exact (tendsto_pure.mp he).mono fun _ hi => congrArg Subtype.val hi

theorem Density.exists (h : Density f) : ∃ n, 0 < n ∧ Triple f n := by
  obtain ⟨δ,hδ,ht⟩ := h
  obtain ⟨N,hN⟩ := (ht.eventually (lt_mem_nhds hδ)).exists
  have hp : 0 < ((Icc 1 N).filter (Triple f)).card := by
    by_contra! hn
    simp [freq,Nat.eq_zero_of_le_zero hn] at hN
  obtain ⟨n,hn⟩ := card_pos.mp hp
  exact ⟨n,(mem_Icc.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩

theorem partsII (I : Input) (hk : 3 ≤ k) (ho : Odd k) : runLimsup k 3 < ⊤ := by
  suffices ∃ B : ℕ, ∀ p : ℕ, B+2 < p → p.Prime → r k 3 p ≤ (B:ℕ∞) by
    obtain ⟨B,hB⟩ := this
    refine lt_of_le_of_lt (limsup_le_of_le ?_ ?_) (ENat.natCast_lt_top B)
    · isBoundedDefault
    rw [eventually_inf_principal]
    exact (eventually_gt_atTop (B+2)).mono hB
  by_contra! h
  choose p hbig hp hbad using h
  choose F hF h1 hm hr using fun i => local_character k (p i) (hp i)
  obtain ⟨g,φ,hφ,hg⟩ := subseq (show 0 < k by omega) hF
  have large (i : ℕ) : i+2 < p (φ i) :=
    (Nat.add_le_add_right (hφ.id_le i) 2).trans_lt (hbig _)
  have hg' : Label k g := by
    refine ⟨by omega,?_,?_,?_⟩
    · obtain ⟨i,hi⟩ := (hg 1).exists
      exact hi.symm.trans (h1 _)
    · intro a b ha hb
      obtain ⟨i,hi,h₁,h₂,h₃⟩ :=
        ((eventually_ge_atTop (a*b)).and ((hg a).and ((hg b).and (hg (a*b))))).exists
      rw [← h₃,← h₁,← h₂]
      exact hm _ a b ha hb (by have := large i; omega)
    · intro n _
      obtain ⟨i,hi⟩ := (hg n).exists
      rw [← hi,hF]
  obtain ⟨n,hn,h₀,h₁,h₂⟩ := (density I hg' ho).exists
  obtain ⟨i,hi,he₀,he₁,he₂⟩ :=
    ((eventually_ge_atTop n).and ((hg n).and ((hg (n+1)).and (hg (n+2))))).exists
  apply (hbad (φ i)).not_ge
  refine le_trans (iInf₂_le n ⟨hn,?_⟩) (Nat.cast_le.mpr (hi.trans (hφ.id_le _)))
  intro j hj
  apply hr _ _ (by omega) (by have := large i; omega)
  interval_cases j
  · exact he₀.trans h₀
  · exact he₁.trans h₁
  · exact he₂.trans h₂

theorem erdos_436_positive_natural_density (I : Input) (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k)
    (f : ℕ → ℂ) (hf1 : f 1 = 1) (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (hpow : ∀ n, 0 < n → f n ^ k = 1) :
    ∃ δ : ℝ, 0 < δ ∧
      Tendsto (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => f n = 1 ∧ f (n + 1) = 1 ∧ f (n + 2) = 1)).card : ℝ) /
          (N : ℝ)) atTop (𝓝 δ) := by
  obtain ⟨δ,hδ,ht⟩ := density I (show Label k f from ⟨by omega,hf1,hmul,hpow⟩) hodd
  refine ⟨δ,hδ,ht.congr' ?_⟩
  filter_upwards with N
  unfold freq
  rw [show (@Finset.filter ℕ (Triple f) (Classical.decPred _) (Icc 1 N)) =
      (Icc 1 N).filter (fun n => f n = 1 ∧ f (n + 1) = 1 ∧ f (n + 2) = 1) from
    filter_congr (fun _ _ => Iff.rfl)]

theorem erdos_436.parts.ii (I : Input) : ∀ k ≥ 3, Odd k → runLimsup k 3 < ⊤ :=
  fun _ hk ho => partsII I hk ho

end Core
end
end Erdos436
end
