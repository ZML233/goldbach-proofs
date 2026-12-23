import Conjectures.Erdos.P931.Base02
import Conjectures.Erdos.P931.Slopes04

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- DTwoPoleExpo -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

lemma slack_two_mul (k ℓ m n w x y : ℕ) (p : ℕ × ℕ × ℕ) :
    slack k ℓ (2 * m) (2 * n) w x y p = 2 * slack k ℓ m n w x y p := by
  simp only [slack]
  push_cast
  ring

theorem expoH_eq_iff_slack_eq {k ℓ m n A B w x y : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hxw : x ≤ w) (hyw : y ≤ w) {p q : ℕ × ℕ × ℕ}
    (hap : p.1 < A) (hbp : p.2.1 < B) (hrp : p.2.2 ≤ w)
    (haq : q.1 < A) (hbq : q.2.1 < B) (hrq : q.2.2 ≤ w) :
    expoH k ℓ m n A B w p = expoH k ℓ m n A B w q ↔
      slack k ℓ m n w x y p = slack k ℓ m n w x y q := by
  have hip := slack_identityH (k := k) (ℓ := ℓ) (m := m) (n := n) (A := A) (B := B)
    (x := x) (y := y) hk hl hxw hyw rfl hap hbp hrp
  have hiq := slack_identityH (k := k) (ℓ := ℓ) (m := m) (n := n) (A := A) (B := B)
    (x := x) (y := y) hk hl hxw hyw rfl haq hbq hrq
  constructor
  · intro h
    have hc : ((expoH k ℓ m n A B w p : ℕ) : ℤ) = ((expoH k ℓ m n A B w q : ℕ) : ℤ) := by
      exact_mod_cast congrArg (fun t => t) h
    linarith
  · intro h
    have hc : ((expoH k ℓ m n A B w p : ℕ) : ℤ) = ((expoH k ℓ m n A B w q : ℕ) : ℤ) := by
      linarith
    exact Nat.cast_injective (R := ℤ) hc

theorem expoH_le_iff_slack_le {k ℓ m n A B w x y : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hxw : x ≤ w) (hyw : y ≤ w) {p q : ℕ × ℕ × ℕ}
    (hap : p.1 < A) (hbp : p.2.1 < B) (hrp : p.2.2 ≤ w)
    (haq : q.1 < A) (hbq : q.2.1 < B) (hrq : q.2.2 ≤ w) :
    expoH k ℓ m n A B w p ≤ expoH k ℓ m n A B w q ↔
      slack k ℓ m n w x y q ≤ slack k ℓ m n w x y p := by
  have hip := slack_identityH (k := k) (ℓ := ℓ) (m := m) (n := n) (A := A) (B := B)
    (x := x) (y := y) hk hl hxw hyw rfl hap hbp hrp
  have hiq := slack_identityH (k := k) (ℓ := ℓ) (m := m) (n := n) (A := A) (B := B)
    (x := x) (y := y) hk hl hxw hyw rfl haq hbq hrq
  constructor
  · intro h
    have hc : ((expoH k ℓ m n A B w p : ℕ) : ℤ) ≤ ((expoH k ℓ m n A B w q : ℕ) : ℤ) := by
      exact_mod_cast h
    linarith
  · intro h
    have hc : ((expoH k ℓ m n A B w p : ℕ) : ℤ) ≤ ((expoH k ℓ m n A B w q : ℕ) : ℤ) := by
      linarith
    exact_mod_cast hc

theorem filter_expoH_eq_filter_expo {k ℓ m n A B w x y : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (hxw : x ≤ w) (hyw : y ≤ w) {p₀ : ℕ × ℕ × ℕ}
    (hap₀ : p₀.1 < A) (hbp₀ : p₀.2.1 < B) (hrp₀ : p₀.2.2 ≤ w) :
    (range A ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expoH k ℓ m n A B w p = expoH k ℓ m n A B w p₀)
      = (range A ×ˢ (range B ×ˢ range (w + 1))).filter
        (fun p => expo k ℓ m n w p = expo k ℓ m n w p₀) := by
  refine filter_congr fun p hp => ?_
  simp only [mem_product, mem_range] at hp
  have ha : p.1 < A := hp.1
  have hb : p.2.1 < B := hp.2.1
  have hr : p.2.2 ≤ w := Nat.lt_succ_iff.mp hp.2.2
  rw [expoH_eq_iff_slack_eq (x := x) (y := y) hk hl hxw hyw ha hb hr hap₀ hbp₀ hrp₀,
    expo_eq_iff_slack_eq (x := x) (y := y) hm hn hxw hyw hr hrp₀]

end JSP773.DSec1
end
end

/- SymLaw -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

variable [IsAlgClosed 𝕜] [DecidableEq 𝕜]
open JSP773.Strict

lemma cost_undo (K L m n : ℕ) (p : Col) :
    cost ⟨K,L,m,n⟩ (undo p) = slack (K+1) (L+1) m n 3 1 1 p :=
  (slack_eq_slackT K L m n 3 1 1 p.1 p.2.1 p.2.2).symm

lemma filter_top {A B : ℕ} {R : ℕ → ℕ → 𝕜[X]} {T : Setting} {w : Weight 𝕜}
    {p₀ : Col} {e : Col → ℕ} {b : Col → 𝕜}
    (he : ∀ p∈inds A B, e p = e p₀ ↔ cost T (undo p) = cost T (undo p₀))
    (hb : ∀ p, b p = co R p * lc w (undo p))
    (hz : ∑ p ∈ (inds A B).filter (fun p => e p = e p₀), b p = 0) :
    ∑ p ∈ (inds A B).filter (fun p => cost T (undo p) = cost T (undo p₀)),
      co R p * lc w (undo p) = 0 := by
  rw [←filter_congr he]
  simpa only [hb] using hz

theorem work_one {K L : ℕ} {f g : 𝕜[X]} {star : 𝕜}
    (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    (hlone : ∀ τ, (τ ∈ marksP (pg K) f (K+1) ∧ τ ∉ marksP (pg L) g (L+1)) ∨
      (τ ∈ marksP (pg L) g (L+1) ∧ τ ∉ marksP (pg K) f (K+1)) → τ = star) :
    ∃ w : Weight 𝕜, Works ⟨K,L,f.natDegree,g.natDegree⟩ w := by
  have hk : cW (𝕜:=𝕜) K ≠ 0 := cW_ne_zero _
  have hl : cW (𝕜:=𝕜) L ≠ 0 := cW_ne_zero _
  let w : Weight 𝕜 := ⟨f.leadingCoeff,g.leadingCoeff,
    (alphaP (cW K) (pg L) f g (L+1)).leadingCoeff,
    (betaP (cW L) (pg K) f g (K+1)).leadingCoeff,
    leadingCoeff_ne_zero.mpr (by intro h;simp [h] at hf),
    leadingCoeff_ne_zero.mpr (by intro h;simp [h] at hg),
    leadingCoeff_ne_zero.mpr (alphaP_ne_zero hf hg hk _),
    leadingCoeff_ne_zero.mpr (betaP_ne_zero hf hg hl _)⟩
  refine ⟨w,works_of_law (law_of_top ?_)⟩
  intro R A B hr ht p₀ hp₀ hc hpos hh
  let E := expo (K+1) (L+1) f.natDegree g.natDegree 3
  rw [cost_undo] at hpos
  have hid (p) (hp : p∈inds A B) := slack_identity (k:=K+1) (ℓ:=L+1) hf hg
    (x:=1) (y:=1) (by decide : 1≤3) (by decide) (inds_mem.mp hp).2.2
  have h₀ := hid _ hp₀
  have hle : ∀ p ∈ inds A B, co R p ≠ 0 → E p ≤ E p₀ := by
    intro p hp h
    specialize hh p hp h
    rw [cost_undo,cost_undo] at hh
    have := hid p hp
    unfold E;omega
  have hz := least_slack_relation hf hg (pg_injOn K (K+1)) (pg_injOn L (L+1)) hk hl
    hr (by decide : 1≤1) (by decide : 1≤1) (by decide) (by decide)
    hlone ht hp₀ hc rfl hpos hle
  rw [phi_coeff_top (xs:=pg K) (ys:=pg L) hf hg hk hl (k:=K+1) (ℓ:=L+1) R A B 3 hle] at hz
  refine filter_top (e:=E) ?_ ?_ hz
  · intro p hp
    have := hid p hp
    rw [cost_undo,cost_undo]
    unfold E;omega
  · intro p
    simp only [leadingCoeff_term,w,co,lc,undo];ring

theorem work_two {K L m n : ℕ} {F G : 𝕜[X]} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hF : F.natDegree = 2*m) (hG : G.natDegree = 2*n)
    (hF0 : F.eval 0 ≠ 0) (hG0 : G.eval 0 ≠ 0)
    (hmatch : ∀ τ : 𝕜, τ ≠ 0 → ((gridL (pg K) F m (K+1)).eval τ = 0 ↔
        (gridL (pg L) G n (L+1)).eval τ = 0)) :
    ∃ w : Weight 𝕜, Works ⟨K,L,m,n⟩ w := by
  have hk : cW (𝕜:=𝕜) K ≠ 0 := cW_ne_zero _
  have hl : cW (𝕜:=𝕜) L ≠ 0 := cW_ne_zero _
  let w : Weight 𝕜 := ⟨F.leadingCoeff,G.leadingCoeff,
    (alphaL (cW K) (pg L) F G m n (K+1) (L+1)).leadingCoeff,
    (betaL (cW L) (pg K) F G m n (K+1) (L+1)).leadingCoeff,
    leadingCoeff_ne_zero.mpr (by intro h;simp [h] at hF0),
    leadingCoeff_ne_zero.mpr (by intro h;simp [h] at hG0),
    leadingCoeff_ne_zero.mpr (alphaL_ne_zero hm hn hF hF0 hG0 hk),
    leadingCoeff_ne_zero.mpr (betaL_ne_zero hm hn hG hF0 hG0 hl)⟩
  refine ⟨w,works_of_law (law_of_top ?_)⟩
  intro R A B hr ht p₀ hp₀ hc hpos hh
  let E := expoH (K+1) (L+1) m n A B 3
  rw [cost_undo] at hpos
  have h₀ := inds_mem.mp hp₀
  have hle : ∀ p ∈ inds A B, co R p ≠ 0 → E p ≤ E p₀ := by
    intro p hp h
    specialize hh p hp h
    rw [cost_undo,cost_undo] at hh
    have hi := inds_mem.mp hp
    exact (expoH_le_iff_slack_le (by omega : 1 ≤ K+1) (by omega : 1 ≤ L+1)
      (x:=1) (y:=1) (by decide : 1≤3) (by decide)
      hi.1 hi.2.1 hi.2.2 h₀.1 h₀.2.1 h₀.2.2).mpr hh
  have hsl (p) (hp : p ∈ inds A B) (h : co R p ≠ 0) :
      0 ≤ slack (K+1) (L+1) m n 3 1 1 p := by
    specialize hh p hp h
    rw [cost_undo,cost_undo] at hh
    exact hpos.le.trans hh
  have hz := least_slack_relation_two hm hn (by omega : 1≤K+1) (by omega : 1≤L+1)
    hF hG hF0 hG0 (pg_injOn K _) (pg_injOn L _) hk hl hr
    (x:=1) (y:=1) (by decide) (by decide) hmatch ht hsl hp₀ hc rfl hpos hle
  rw [phiH_coeff_top (xs:=pg K) (ys:=pg L) (k:=K+1) (ℓ:=L+1) hm hn hF hG hF0 hG0 hk hl R A B 3 hle] at hz
  refine filter_top (e:=E) ?_ ?_ hz
  · intro p hp
    have hi := inds_mem.mp hp
    rw [cost_undo,cost_undo]
    exact expoH_eq_iff_slack_eq (by omega) (by omega) (by decide) (by decide)
      hi.1 hi.2.1 hi.2.2 h₀.1 h₀.2.1 h₀.2.2
  · intro p
    simp only [leadingCoeff_termH,leadingCoeff_X_pow,one_pow,w,co,lc,undo];ring

end JSP773.Sym
end
end

/- DUnequal -/
section
noncomputable section

namespace JSP773.DUn

open Polynomial Finset JSP773.Strict JSP773.DSec1

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

theorem exists_tstar {S T : Finset 𝕜} (h : ((S \ T) ∪ (T \ S)).card ≤ 1) :
    ∃ tstar : 𝕜, ∀ τ : 𝕜, (τ ∈ S ∧ τ ∉ T) ∨ (τ ∈ T ∧ τ ∉ S) → τ = tstar := by
  rcases Finset.card_le_one.mp h with h1
  refine ⟨if hne : ((S \ T) ∪ (T \ S)).Nonempty then hne.choose else 0, ?_⟩
  intro τ hτ
  have hmem : τ ∈ (S \ T) ∪ (T \ S) := by
    simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hne : ((S \ T) ∪ (T \ S)).Nonempty := ⟨τ, hmem⟩
  rw [dif_pos hne]
  exact h1 τ hmem _ hne.choose_spec

theorem marks_eq_marksP (f : 𝕜[X]) (k : ℕ) :
    JSP773.Strict.marks f k = marksP (fun i : ℕ => (i : 𝕜)) f k := rfl

theorem exists_tstar_marks {f g : 𝕜[X]} {k ℓ : ℕ}
    (h : ((JSP773.Strict.marks f k \ JSP773.Strict.marks g ℓ) ∪ (JSP773.Strict.marks g ℓ \ JSP773.Strict.marks f k)).card ≤ 1) :
    ∃ tstar : 𝕜, ∀ τ : 𝕜,
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) f k ∧ τ ∉ marksP (fun i : ℕ => (i : 𝕜)) g ℓ) ∨
      (τ ∈ marksP (fun i : ℕ => (i : 𝕜)) g ℓ ∧ τ ∉ marksP (fun i : ℕ => (i : 𝕜)) f k) →
      τ = tstar :=
  exists_tstar h

theorem marksP_affine {a b : 𝕜} (ha : a ≠ 0) {f : 𝕜[X]} (hf : 1 ≤ f.natDegree)
    {xs ys : ℕ → 𝕜} {k : ℕ} (hxy : ∀ i < k, xs i = a * ys i + b) :
    marksP xs (C a * f + C b) k = marksP ys f k := by
  have hdeg : (C a * f + C b).natDegree = f.natDegree := by
    rw [natDegree_add_C, natDegree_C_mul ha]
  have hf' : 1 ≤ (C a * f + C b).natDegree := by rw [hdeg]; exact hf
  ext τ
  rw [mem_marksP hf', mem_marksP hf]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [eval_add, eval_mul, eval_C, eval_C, hxy i hi] at h
    have := mul_left_cancel₀ ha (by linear_combination h : a * f.eval τ = a * ys i)
    exact this
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [eval_add, eval_mul, eval_C, eval_C, h, hxy i hi]

def pgL (K : ℕ) (t : ℕ) : 𝕜 := 2 * (t : 𝕜) - K

theorem marksP_pgL {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (K k : ℕ) :
    marksP (pgL (𝕜 := 𝕜) K) (C 2 * f - C (K : 𝕜)) k = marksP (fun i : ℕ => (i : 𝕜)) f k := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have : C (2 : 𝕜) * f - C (K : 𝕜) = C (2 : 𝕜) * f + C (-(K : 𝕜)) := by
    rw [map_neg]; ring
  rw [this]
  exact marksP_affine h2 hf (fun i _ => by simp [pgL]; ring)

theorem natDegree_two_mul_sub {f : 𝕜[X]} (c : 𝕜) :
    (C (2 : 𝕜) * f - C c).natDegree = f.natDegree := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have : C (2 : 𝕜) * f - C c = C (2 : 𝕜) * f + C (-c) := by rw [map_neg]; ring
  rw [this, natDegree_add_C, natDegree_C_mul h2]

theorem exists_pq {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ 1 ≤ q ∧ q < p ∧ 2 ≤ p ∧ m * p = n * q ∧
      (∀ A B : ℕ, (A * m ≤ B * n ↔ (A : ℤ) * q ≤ (p : ℤ) * B)) ∧
      (∀ A B : ℕ, (A * n < B * m ↔ (A : ℤ) * p < (q : ℤ) * B)) := by
  have hd : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ (by omega)
  set d := Nat.gcd m n with hddef
  set q := m / d with hqdef
  set p := n / d with hpdef
  have hq : q * d = m := Nat.div_mul_cancel (hddef ▸ Nat.gcd_dvd_left m n)
  have hp : p * d = n := Nat.div_mul_cancel (hddef ▸ Nat.gcd_dvd_right m n)
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, zero_mul] at hq; omega
    · exact h
  have hqp : q < p := by
    by_contra hcon
    push_neg at hcon
    have : p * d ≤ q * d := Nat.mul_le_mul_right _ hcon
    omega
  refine ⟨p, q, (Nat.coprime_div_gcd_div_gcd hd).symm, hq1, hqp, by omega, ?_, ?_, ?_⟩
  · calc m * p = (q * d) * p := by rw [hq]
      _ = n * q := by rw [← hp]; ring
  · intro A B
    constructor
    · intro h
      have h' : (A * q) * d ≤ (B * p) * d := by
        calc (A * q) * d = A * m := by rw [← hq]; ring
          _ ≤ B * n := h
          _ = (B * p) * d := by rw [← hp]; ring
      have : A * q ≤ B * p := Nat.le_of_mul_le_mul_right h' hd
      push_cast
      nlinarith [this]
    · intro h
      have hn : A * q ≤ B * p := by
        have : (A : ℤ) * q ≤ (B : ℤ) * p := by linarith [h]
        exact_mod_cast (by push_cast; linarith [this] : ((A * q : ℕ) : ℤ) ≤ ((B * p : ℕ) : ℤ))
      calc A * m = (A * q) * d := by rw [← hq]; ring
        _ ≤ (B * p) * d := Nat.mul_le_mul_right _ hn
        _ = B * n := by rw [← hp]; ring
  · intro A B
    constructor
    · intro h
      have h' : (A * p) * d < (B * q) * d := by
        calc (A * p) * d = A * n := by rw [← hp]; ring
          _ < B * m := h
          _ = (B * q) * d := by rw [← hq]; ring
      have : A * p < B * q := Nat.lt_of_mul_lt_mul_right h'
      push_cast
      nlinarith [this]
    · intro h
      have hn : A * p < B * q := by
        have : (A : ℤ) * p < (B : ℤ) * q := by linarith [h]
        exact_mod_cast (by push_cast; linarith [this] : ((A * p : ℕ) : ℤ) < ((B * q : ℕ) : ℤ))
      calc A * n = (A * p) * d := by rw [← hp]; ring
        _ < (B * q) * d := by exact (Nat.mul_lt_mul_right hd).mpr hn
        _ = B * m := by rw [← hq]; ring

theorem cond1_pq {m n k ℓ : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hk1 : 1 ≤ k) (hl1 : 1 ≤ ℓ)
    (hlow : (k - 1) * m ≤ ℓ * n) (hhigh : (ℓ - 1) * n < k * m) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ 1 ≤ q ∧ q < p ∧ 2 ≤ p ∧
      (m : ℤ) * p = (n : ℤ) * q ∧
      ((k : ℤ) - 1) * q ≤ (p : ℤ) * ℓ ∧
      (p : ℤ) * ((ℓ : ℤ) - 1) < (k : ℤ) * q := by
  obtain ⟨p, q, hcop, hq1, hqp, hp2, hpq, htr1, htr2⟩ := exists_pq hm hmn
  refine ⟨p, q, hcop, hq1, hqp, hp2, by exact_mod_cast hpq, ?_, ?_⟩
  · have h := (htr1 (k - 1) ℓ).mp hlow
    have hcast : (((k - 1 : ℕ)) : ℤ) = (k : ℤ) - 1 := by
      push_cast [Nat.cast_sub hk1]; ring
    rw [hcast] at h
    linarith [h]
  · have h := (htr2 (ℓ - 1) k).mp hhigh
    have hcast : (((ℓ - 1 : ℕ)) : ℤ) = (ℓ : ℤ) - 1 := by
      push_cast [Nat.cast_sub hl1]; ring
    rw [hcast] at h
    linarith [h]

end JSP773.DUn
end
end

/- AffineExclusion -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

lemma eval_numPoly_zero_zero (k : ℕ) (p : K[X]) (τ : K) :
    (numPoly k 0 0 p).eval τ = ∏ i ∈ Finset.Icc 1 k, (p.eval τ + (i : K)) := by
  rw [eval_numPoly]; simp

lemma prod_shift_eq_zero_iff (k : ℕ) (z : K) :
    (∏ i ∈ Finset.Icc 1 k, (z + (i : K))) = 0 ↔ ∃ i ∈ Finset.Icc 1 k, z = -(i : K) := by
  rw [Finset.prod_eq_zero_iff]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  constructor
  · intro h; linear_combination h
  · intro h; rw [h]; ring

lemma exists_root_shift {F : K[X]} (hF : 1 ≤ F.natDegree) (z : K) : ∃ τ, F.eval τ = z := by
  have hdeg : (F - C z).degree ≠ 0 := by
    rw [degree_sub_C (by
      rw [degree_eq_natDegree (by rintro rfl; simp at hF)]; exact_mod_cast hF)]
    rw [degree_eq_natDegree (by rintro rfl; simp at hF)]
    exact_mod_cast (by omega : F.natDegree ≠ 0)
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨τ, by simpa [sub_eq_zero] using hτ⟩

lemma fiber_finite {F : K[X]} (hF : 1 ≤ F.natDegree) (z : K) : {τ | F.eval τ = z}.Finite := by
  have h0 : F - C z ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_sub_C] at this
    simp at this; omega
  refine (Polynomial.finite_setOfPred_isRoot h0).subset ?_
  intro τ hτ
  simp only [Set.mem_ofPred_eq] at hτ ⊢
  simp [IsRoot, hτ]

theorem OnePoleData.not_affine {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (D : OnePoleData k ℓ)
    (α β : K) (hG : D.G = C α * D.F + C β) : False := by
  have hF1 := D.degF_pos

  have hα : α ≠ 0 := by
    rintro rfl
    have := D.deg_le
    rw [hG] at this
    simp at this; omega
  set P : K → K := fun z => ∏ i ∈ Finset.Icc 1 k, (z + (i : K)) with hPdef
  set Q : K → K := fun z => ∏ j ∈ Finset.Icc 1 ℓ, (α * z + β + (j : K)) with hQdef
  have hPev : ∀ τ, (numPoly k 0 0 D.F).eval τ = P (D.F.eval τ) := fun τ => eval_numPoly_zero_zero k _ τ
  have hQev : ∀ τ, (numPoly ℓ 0 0 D.G).eval τ = Q (D.F.eval τ) := by
    intro τ
    rw [eval_numPoly_zero_zero, hG]
    simp [Q]

  set S : Set K := {z | (P z = 0 ∧ Q z ≠ 0) ∨ (P z ≠ 0 ∧ Q z = 0)}
  choose τ hτ using exists_root_shift hF1
  have hmaps : Set.MapsTo τ S (xorZeros (numPoly k 0 0 D.F) (numPoly ℓ 0 0 D.G)) := by
    intro z hz
    simp only [xorZeros, Set.mem_ofPred_eq, hPev, hQev, hτ]
    exact hz
  have hinj : Set.InjOn τ S := by
    intro z _ z' _ e
    rw [← hτ z, ← hτ z', e]
  obtain ⟨hXf, hX1⟩ := D.matching
  have hS1 : S.ncard ≤ 1 := (Set.ncard_le_ncard_of_injOn τ hmaps hinj hXf).trans hX1
  have hSf : S.Finite := Set.Finite.of_finite_image (hXf.subset hmaps.image_subset) hinj

  set R : Set K := (fun j : ℕ => (-(j : K) - β) / α) '' (Finset.Icc 1 ℓ : Set ℕ)
  have hRcard : R.ncard ≤ ℓ := by
    refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hRf : R.Finite := (Finset.finite_toSet _).image _
  have hQR : ∀ z, Q z = 0 → z ∈ R := by
    intro z hz
    obtain ⟨j, hj, h0⟩ := Finset.prod_eq_zero_iff.mp hz
    refine ⟨j, by simpa using hj, ?_⟩
    field_simp
    linear_combination -h0
  have hQz : ∀ j ∈ Finset.Icc 1 ℓ, Q ((-(j : K) - β) / α) = 0 := by
    intro j hj
    refine Finset.prod_eq_zero hj ?_
    field_simp
    ring

  have hgrid : ∀ j ∈ Finset.Icc 1 ℓ, P ((-(j : K) - β) / α) = 0 := by
    intro j hj
    set z := (-(j : K) - β) / α
    by_contra hPz
    have hzS : z ∈ S := Or.inr ⟨hPz, hQz j hj⟩

    have hall : ∀ i ∈ Finset.Icc 1 k, -(i : K) ∈ R := by
      intro i hi
      have hP0 : P (-(i : K)) = 0 := Finset.prod_eq_zero hi (by ring)
      by_contra hR
      have hQ0 : Q (-(i : K)) ≠ 0 := fun h => hR (hQR _ h)
      have hiS : -(i : K) ∈ S := Or.inl ⟨hP0, hQ0⟩
      have hne : -(i : K) ≠ z := by
        intro e; rw [e] at hP0; exact hPz hP0
      have := Set.two_lt_ncard_iff hSf
      have h2 : 2 ≤ S.ncard := by
        rw [← Set.ncard_pair hne]
        exact Set.ncard_le_ncard (by
          intro w hw
          rcases hw with rfl | rfl
          · exact hiS
          · exact hzS) hSf
      omega
    have hsub : insert z ((fun i : ℕ => -(i : K)) '' (Finset.Icc 1 k : Set ℕ)) ⊆ R := by
      rintro w (rfl | ⟨i, hi, rfl⟩)
      · exact hQR _ (hQz j hj)
      · exact hall i (by simpa using hi)
    have hznot : z ∉ (fun i : ℕ => -(i : K)) '' (Finset.Icc 1 k : Set ℕ) := by
      rintro ⟨i, hi, e⟩
      apply hPz
      rw [← e]
      exact Finset.prod_eq_zero (by simpa using hi) (by ring)
    have hinjneg : Set.InjOn (fun i : ℕ => -(i : K)) (Finset.Icc 1 k : Set ℕ) := by
      intro a _ b _ e
      simpa using e
    have hcard := Set.ncard_le_ncard hsub hRf
    rw [Set.ncard_insert_of_notMem hznot ((Finset.finite_toSet _).image _),
      hinjneg.ncard_image, Set.ncard_coe_finset, Nat.card_Icc] at hcard
    omega

  obtain ⟨i₁, hi₁, e₁⟩ := (prod_shift_eq_zero_iff k _).mp (hgrid 1 (by simp; omega))
  obtain ⟨i₂, hi₂, e₂⟩ := (prod_shift_eq_zero_iff k _).mp (hgrid 2 (by simp; omega))
  have hd : 1 / α = ((i₂ : ℤ) - i₁ : ℤ) := by
    push_cast
    have : (-(1 : ℕ) - β) / α - (-((2 : ℕ) : K) - β) / α = 1 / α := by
      field_simp; push_cast; ring
    rw [← this, e₁, e₂]; ring
  set d : ℤ := (i₂ : ℤ) - i₁
  have hαd : α * (d : K) = 1 := by rw [← hd]; field_simp
  have h1 : α * (i₁ : K) = 1 + β := by
    have := e₁
    rw [div_eq_iff hα] at this
    push_cast at this
    linear_combination this

  obtain ⟨τ₀, x, y, hx, hy, hxy, -⟩ := D.infinite.nonempty
  have hyx : (y : K) = α * x + β := by
    rw [← hy, ← hx, hG]; simp
  have key : (d * ((y : ℤ) + 1) : ℤ) = (x : ℤ) + i₁ := by
    apply Int.cast_injective (α := K)
    push_cast
    linear_combination (d : K) * hyx - (d : K) * h1 + ((x : K) + i₁) * hαd
  have hi₁ := Finset.mem_Icc.mp hi₁
  rcases lt_trichotomy d 1 with hd1 | hd1 | hd1
  · have : d * ((y : ℤ) + 1) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega
  · rw [hd1] at key; omega
  · have : 2 * ((y : ℤ) + 1) ≤ d * ((y : ℤ) + 1) := by
      apply Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

end JSP773
end
end

/- Weights -/
section
namespace JSP773.Fibre

open Polynomial Finset

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [DecidableEq k]

open Classical in

noncomputable def rat (z : k) : ℚ := if h : ∃ q : ℚ, (q : k) = z then h.choose else 0

lemma rat_cast {z : k} (h : ∃ q : ℚ, (q : k) = z) : ((rat z : ℚ) : k) = z := by
  unfold rat; rw [dif_pos h]; exact h.choose_spec

lemma rat_of (q : ℚ) : rat ((q : ℚ) : k) = q :=
  Rat.cast_injective (α := k) (rat_cast ⟨q, rfl⟩)

lemma rat_nat (n : ℕ) : rat ((n : ℕ) : k) = n := by
  have := rat_of (k := k) (n : ℚ); push_cast at this; exact this

lemma msum_cast (s : Multiset k) (φ : k → k) (w : k → ℚ) (h : ∀ t ∈ s, φ t = (w t : k)) :
    (s.map φ).sum = (((s.map w).sum : ℚ) : k) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Rat.cast_add]
    rw [h a (Multiset.mem_cons_self _ _), ih fun t ht => h t (Multiset.mem_cons_of_mem ht)]

lemma finset_le_msum (s : Multiset k) (w : k → ℚ) (hw : ∀ t ∈ s, 0 ≤ w t) :
    ∑ t ∈ s.toFinset, w t ≤ (s.map w).sum := by
  rw [Finset.sum_multiset_map_count]
  apply Finset.sum_le_sum
  intro t ht
  have hm := Multiset.mem_toFinset.mp ht
  have hc : (1 : ℚ) ≤ s.count t := by exact_mod_cast Multiset.one_le_count_iff_mem.mpr hm
  rw [nsmul_eq_mul]
  nlinarith [hw t hm]

def pA (x : ℚ) : ℚ := if x = 0 then 2 else if x = 1 then -4 else 2
def pB (x : ℚ) : ℚ := if x = 0 then 8 else if x = 1 then 17 else -25
def pC (x : ℚ) : ℚ := if x = 0 then 8 else if x = 1 then 0 else 50
def qA (y : ℚ) : ℚ := if y = 0 then -9 else if y = 1 then 18 else -9
def qB (y : ℚ) : ℚ := if y = 0 then 36 else if y = 1 then -54 else 18
def qC (y : ℚ) : ℚ := if y = 0 then 0 else if y = 1 then 36 else 0
def pw (x y : ℚ) : ℚ := pA x * y ^ 2 + pB x * y + pC x
def qw (y x : ℚ) : ℚ := qA y * x ^ 2 + qB y * x + qC y

lemma table (i j : ℕ) (hi : i < 3) (hj : j < 3) :
    27 ≤ pw i j + qw j i + (if (i : ℚ) = j then 19 else 0) := by
  interval_cases i <;> interval_cases j <;> norm_num [pw, qw, pA, pB, pC, qA, qB, qC]

lemma pw_nonneg (i j : ℕ) (hi : i < 3) (hj : j < 3) : 0 ≤ pw i j := by
  interval_cases i <;> interval_cases j <;> norm_num [pw, pA, pB, pC]

lemma qw_nonneg (j i : ℕ) (hj : j < 3) (hi : i < 3) : 0 ≤ qw j i := by
  interval_cases i <;> interval_cases j <;> norm_num [qw, qA, qB, qC]

lemma pw_zero (y : ℚ) : 0 ≤ pw 0 y := by
  simp only [pw, pA, pB, pC, if_true]; nlinarith [sq_nonneg (y + 2)]

noncomputable def PP (g : k[X]) (i : ℕ) : k[X] :=
  C ((pA i : ℚ) : k) * g ^ 2 + C ((pB i : ℚ) : k) * g + C ((pC i : ℚ) : k)

noncomputable def QQ (f : k[X]) (j : ℕ) : k[X] :=
  C ((qA j : ℚ) : k) * f ^ 2 + C ((qB j : ℚ) : k) * f + C ((qC j : ℚ) : k)

lemma fsum_sq {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) :
    ∃ e₀ e₁ : k, ∀ x, fsum f (g ^ 2) x =
      e₀ + e₁ * x + f.natDegree * (g.leadingCoeff / f.leadingCoeff) ^ 2 * x ^ 2 := by
  obtain ⟨T, hTd, hTe, hTc⟩ := fsum_poly hf (g ^ 2)
  have hg0 : g ≠ 0 := by rintro rfl; simp at hdeg; omega
  have h2 : (g ^ 2).natDegree / f.natDegree = 2 := by
    rw [natDegree_pow, hdeg, Nat.mul_div_cancel _ (by omega)]
  rw [h2] at hTd hTc
  have hc := hTc (by rw [natDegree_pow, hdeg]; exact dvd_mul_left _ _)
  refine ⟨T.coeff 0, T.coeff 1, fun x => ?_⟩
  rw [hTe, eval_eq_sum_range' (n := 3) (by omega)]
  simp only [sum_range_succ, sum_range_zero, hc, leadingCoeff_pow]
  ring

lemma sum_PP {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) :
    ∑ i ∈ range 3, fsum f (PP g i) (i : k) =
      f.natDegree * (4 * (g.leadingCoeff / f.leadingCoeff) ^ 2
        - 33 * (g.leadingCoeff / f.leadingCoeff) + 58) := by
  obtain ⟨c₀, hc₀⟩ := fsum_affine hf hdeg
  obtain ⟨e₀, e₁, he⟩ := fsum_sq hf hdeg
  simp only [sum_range_succ, sum_range_zero, PP, fsum_add, fsum_C_mul, fsum_C hf, hc₀, he]
  norm_num [pA, pB, pC]
  ring

lemma sum_QQ {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) :
    ∑ j ∈ range 3, fsum g (QQ f j) (j : k) =
      g.natDegree * (36 - 18 * (f.leadingCoeff / g.leadingCoeff)
        - 18 * (f.leadingCoeff / g.leadingCoeff) ^ 2) := by
  have hg : 1 ≤ g.natDegree := hdeg ▸ hf
  obtain ⟨c₀, hc₀⟩ := fsum_affine hg hdeg.symm
  obtain ⟨e₀, e₁, he⟩ := fsum_sq hg hdeg.symm
  simp only [sum_range_succ, sum_range_zero, QQ, fsum_add, fsum_C_mul, fsum_C hg, hc₀, he]
  norm_num [qA, qB, qC]
  ring

lemma rat_at_t0 {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) {q : ℚ}
    (hq : (q : k) * f.leadingCoeff = g.leadingCoeff) {t₀ : k} (ht₀ : f.eval t₀ = 0)
    (hfm : ∀ t, inG 3 (f.eval t) → t ≠ t₀ → inG 3 (g.eval t)) :
    ∃ r : ℚ, (r : k) = g.eval t₀ := by
  have hℓ : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  have hA : g.leadingCoeff / f.leadingCoeff = (q : k) := by rw [← hq]; field_simp
  obtain ⟨c₀, hc₀⟩ := fsum_affine hf hdeg
  have hm1 : Matched f g 3 (1 : k) := fun t ht => hfm t ⟨1, by norm_num, by simp [ht]⟩
    (by rintro rfl; rw [ht₀] at ht; exact zero_ne_one ht)
  obtain ⟨N₁, hN₁, -, -, -⟩ := matched_sum hf hm1
  set s := (f - C 0).roots with hs
  have hsplit := Multiset.filter_add_not (fun t => t = t₀) s
  have hrep : s.filter (fun t => t = t₀) = Multiset.replicate (s.count t₀) t₀ :=
    Multiset.filter_eq' s t₀
  obtain ⟨M, hM, -, -, -⟩ := grid_sum 3 (s.filter fun t => ¬ t = t₀) g.eval (fun t ht => by
    rw [Multiset.mem_filter] at ht
    exact hfm t ⟨0, by norm_num, by simpa using eval_of_mem_roots hf ht.1⟩ ht.2)
  have hmem : t₀ ∈ s := by
    have hf0 : f - C 0 ≠ 0 := by
      intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
    rw [hs, mem_roots hf0]; simp [IsRoot, ht₀]
  have hμ : 1 ≤ s.count t₀ := Multiset.one_le_count_iff_mem.mpr hmem
  have h0 : fsum f g 0 = (s.count t₀ : k) * g.eval t₀ + M := by
    unfold fsum
    rw [← hs, ← hsplit, Multiset.map_add, Multiset.sum_add, hrep, hM]
    simp
  have h1 := hc₀ 1
  have h0' := hc₀ 0
  rw [hN₁, hA] at h1
  rw [hA, h0] at h0'
  refine ⟨((N₁ : ℚ) - f.natDegree * q - M) / s.count t₀, ?_⟩
  have hμk : (s.count t₀ : k) ≠ 0 := by exact_mod_cast (show s.count t₀ ≠ 0 by omega)
  push_cast
  rw [div_eq_iff hμk]
  linear_combination h1 - h0'

lemma final_ineq {q u d : ℚ} (hq0 : 0 < q) (hq2 : q < 2) (hu : u * q = 1)
    (hgold : 1 + u + u ^ 2 < 2) (hd : 0 ≤ d)
    (h : 27 ≤ d * (4 * q ^ 2 - 33 * q + 59 - 18 * u - 18 * u ^ 2)) : False := by
  set E := 4 * q ^ 2 - 33 * q + 59 - 18 * u - 18 * u ^ 2 with hE
  have hEpos : 0 < E := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hd
    linarith
  have hq2pos : 0 < q ^ 2 := by positivity
  have e1 : q ^ 2 * (1 + u + u ^ 2) = q ^ 2 + q + 1 := by linear_combination (q + u * q + 1) * hu
  have hg : 0 < q ^ 2 - q - 1 := by
    have := mul_lt_mul_of_pos_left hgold hq2pos
    linarith
  have hq85 : 8 / 5 < q := by nlinarith
  have h4 : 4 * q ^ 2 - 29 * q + 34 < 0 := by nlinarith [mul_pos (sub_pos.mpr hq85) (sub_pos.mpr hq2)]
  have e2 : q ^ 2 * E = (q ^ 2 - q - 1) * (4 * q ^ 2 - 29 * q + 34) + (16 - 13 * q) := by
    rw [hE]; linear_combination (-18 * q - 18 * (u * q + 1)) * hu
  have hneg : q ^ 2 * E < 0 := by
    rw [e2]; nlinarith [mul_pos hg (neg_pos.mpr h4)]
  have := mul_pos hq2pos hEpos
  linarith

theorem weights_L2 {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree)
    (hne : f ≠ g) {q : ℚ} (hq : (q : k) * f.leadingCoeff = g.leadingCoeff) (hq0 : 0 < q)
    (hq2 : q < 2) (hgold : 1 + 1 / q + (1 / q) ^ 2 < 2)
    (hgm : ∀ t, inG 3 (g.eval t) → inG 3 (f.eval t)) {t₀ : k} (ht₀ : f.eval t₀ = 0)
    (hfm : ∀ t, inG 3 (f.eval t) → t ≠ t₀ → inG 3 (g.eval t)) : False := by
  have hℓf : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  set d := f.natDegree with hd
  have hg : 1 ≤ g.natDegree := hdeg ▸ hf
  have hA : g.leadingCoeff / f.leadingCoeff = (q : k) := by rw [← hq]; field_simp
  have hA' : f.leadingCoeff / g.leadingCoeff = ((1 / q : ℚ) : k) := inv_ratio hf hq hq0.ne'
  obtain ⟨y₀, hy₀⟩ := rat_at_t0 hf hdeg hq ht₀ hfm
  have hgrat : ∀ t, inG 3 (f.eval t) → ∃ r : ℚ, (r : k) = g.eval t := by
    intro t ht
    by_cases h : t = t₀
    · exact h ▸ ⟨y₀, hy₀⟩
    · obtain ⟨j, -, hj⟩ := hfm t ht h; exact ⟨j, by rw [hj]; simp⟩
  let wP : k → ℚ := fun t => pw (rat (f.eval t)) (rat (g.eval t))
  let wQ : k → ℚ := fun t => qw (rat (g.eval t)) (rat (f.eval t))
  set S : Finset k := (range 3).image (fun i : ℕ => (i : k)) with hS
  set Ω := S.biUnion (pts f) with hΩ
  set Cm := S.biUnion (pts g) with hCm
  have hScard : S.card = 3 := by
    rw [hS, card_image_of_injective _ Nat.cast_injective]; simp
  have hmemS : ∀ z, z ∈ S ↔ inG 3 z := by
    intro z; simp [hS, inG, eq_comm]
  have hmemΩ : ∀ t, t ∈ Ω ↔ inG 3 (f.eval t) := by
    intro t; simp only [hΩ, mem_biUnion, mem_pts hf]; constructor
    · rintro ⟨v, hv, rfl⟩; exact (hmemS _).mp hv
    · intro h; exact ⟨_, (hmemS _).mpr h, rfl⟩
  have hmemC : ∀ t, t ∈ Cm ↔ inG 3 (g.eval t) := by
    intro t; simp only [hCm, mem_biUnion, mem_pts hg]; constructor
    · rintro ⟨v, hv, rfl⟩; exact (hmemS _).mp hv
    · intro h; exact ⟨_, (hmemS _).mpr h, rfl⟩

  have hPcast : ∀ i < 3, fsum f (PP g i) (i : k) =
      ((((f - C (i : k)).roots.map wP).sum : ℚ) : k) := by
    intro i hi
    unfold fsum
    apply msum_cast
    intro t ht
    have hft : f.eval t = (i : k) := eval_of_mem_roots hf ht
    obtain ⟨r, hr⟩ := hgrat t ⟨i, hi, hft⟩
    simp only [wP, PP, hft, ← hr, rat_nat, rat_of, eval_add, eval_mul, eval_C, eval_pow, pw]
    push_cast; ring
  have hPsum : ∑ i ∈ range 3, ((f - C (i : k)).roots.map wP).sum =
      d * (4 * q ^ 2 - 33 * q + 58) := by
    apply Rat.cast_injective (α := k)
    have := sum_PP hf hdeg
    rw [sum_congr rfl (fun i hi => hPcast i (mem_range.mp hi)), hA] at this
    rw [Rat.cast_sum, this]
    push_cast; ring
  have hPlb : ∑ t ∈ Cm, wP t ≤ ∑ i ∈ range 3, ((f - C (i : k)).roots.map wP).sum := by
    have hnn : ∀ t ∈ Ω, 0 ≤ wP t := by
      intro t ht
      obtain ⟨i, hi, hfi⟩ := (hmemΩ t).mp ht
      simp only [wP, hfi, rat_nat]
      by_cases h : t = t₀
      · subst h
        rw [ht₀] at hfi
        have : i = 0 := by exact_mod_cast hfi.symm
        subst this
        simpa using pw_zero (rat (g.eval t))
      · obtain ⟨j, hj, hgj⟩ := hfm t ⟨i, hi, hfi⟩ h
        rw [hgj, rat_nat]; exact pw_nonneg i j hi hj
    calc ∑ t ∈ Cm, wP t ≤ ∑ t ∈ Ω, wP t :=
          sum_le_sum_of_subset_of_nonneg
            (fun t ht => (hmemΩ t).mpr (hgm t ((hmemC t).mp ht))) (fun t ht _ => hnn t ht)
      _ = ∑ v ∈ S, ∑ t ∈ pts f v, wP t := sum_biUnion (pts_disjoint f hf S)
      _ = ∑ i ∈ range 3, ∑ t ∈ pts f (i : k), wP t :=
          sum_image (fun a _ b _ h => Nat.cast_injective h)
      _ ≤ _ := sum_le_sum fun i hi => finset_le_msum _ _ (fun t ht => hnn t
          ((hmemΩ t).mpr ⟨i, mem_range.mp hi, eval_of_mem_roots hf ht⟩))

  have hQcast : ∀ j < 3, fsum g (QQ f j) (j : k) =
      ((((g - C (j : k)).roots.map wQ).sum : ℚ) : k) := by
    intro j hj
    unfold fsum
    apply msum_cast
    intro t ht
    have hgt : g.eval t = (j : k) := eval_of_mem_roots hg ht
    obtain ⟨i, -, hfi⟩ := hgm t ⟨j, hj, hgt⟩
    simp only [wQ, QQ, hgt, hfi, rat_nat, eval_add, eval_mul, eval_C, eval_pow, qw]
    push_cast; ring
  have hQsum : ∑ j ∈ range 3, ((g - C (j : k)).roots.map wQ).sum =
      d * (36 - 18 * (1 / q) - 18 * (1 / q) ^ 2) := by
    apply Rat.cast_injective (α := k)
    have := sum_QQ hf hdeg
    rw [sum_congr rfl (fun j hj => hQcast j (mem_range.mp hj)), hA', hdeg] at this
    rw [Rat.cast_sum, this]
    push_cast; ring
  have hQlb : ∑ t ∈ Cm, wQ t ≤ ∑ j ∈ range 3, ((g - C (j : k)).roots.map wQ).sum := by
    have hnn : ∀ t ∈ Cm, 0 ≤ wQ t := by
      intro t ht
      obtain ⟨j, hj, hgj⟩ := (hmemC t).mp ht
      obtain ⟨i, hi, hfi⟩ := hgm t ⟨j, hj, hgj⟩
      simp only [wQ, hfi, hgj, rat_nat]; exact qw_nonneg j i hj hi
    calc ∑ t ∈ Cm, wQ t = ∑ v ∈ S, ∑ t ∈ pts g v, wQ t := sum_biUnion (pts_disjoint g hg S)
      _ = ∑ j ∈ range 3, ∑ t ∈ pts g (j : k), wQ t :=
          sum_image (fun a _ b _ h => Nat.cast_injective h)
      _ ≤ _ := sum_le_sum fun j hj => finset_le_msum _ _ (fun t ht => hnn t
          ((hmemC t).mpr ⟨j, mem_range.mp hj, eval_of_mem_roots hg ht⟩))

  have hdiag : (Cm.filter fun t => rat (f.eval t) = rat (g.eval t)).card ≤ d := by
    have hsub : (Cm.filter fun t => rat (f.eval t) = rat (g.eval t)) ⊆ (f - g).roots.toFinset := by
      intro t ht
      rw [mem_filter] at ht
      obtain ⟨j, hj, hgj⟩ := (hmemC t).mp ht.1
      obtain ⟨i, hi, hfi⟩ := hgm t ⟨j, hj, hgj⟩
      have h2 := ht.2
      rw [hfi, hgj, rat_nat, rat_nat] at h2
      have : f.eval t = g.eval t := by rw [hfi, hgj]; exact_mod_cast h2
      rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hne)]
      simp [IsRoot, this]
    calc _ ≤ (f - g).roots.toFinset.card := card_le_card hsub
      _ ≤ Multiset.card (f - g).roots := Multiset.toFinset_card_le _
      _ ≤ (f - g).natDegree := card_roots' _
      _ ≤ d := (natDegree_sub_le _ _).trans (by rw [hdeg]; exact max_le (le_of_eq hd.symm) le_rfl)

  have hpt : ∀ t ∈ Cm, (27 : ℚ) ≤
      wP t + wQ t + (if rat (f.eval t) = rat (g.eval t) then 19 else 0) := by
    intro t ht
    obtain ⟨j, hj, hgj⟩ := (hmemC t).mp ht
    obtain ⟨i, hi, hfi⟩ := hgm t ⟨j, hj, hgj⟩
    simp only [wP, wQ, hfi, hgj, rat_nat]
    exact table i j hi hj
  have h27 := sum_le_sum hpt
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ← sum_filter, sum_const,
    nsmul_eq_mul] at h27
  have hdiagq : ((Cm.filter fun t => rat (f.eval t) = rat (g.eval t)).card : ℚ) ≤ d := by
    exact_mod_cast hdiag
  have hN : 3 * d ≤ Cm.card + (d - 1) := by
    have := distinct_bound hg S; rw [hScard, hdeg] at this; exact this
  have hNq : (3 : ℚ) * d ≤ Cm.card + d - 1 := by
    have h1 : 1 ≤ d := hf
    have : (((d - 1 : ℕ)) : ℚ) = d - 1 := by push_cast [Nat.cast_sub h1]; ring
    have h' : ((3 * d : ℕ) : ℚ) ≤ ((Cm.card + (d - 1) : ℕ) : ℚ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub h1] at h'
    linarith
  have hdq : (1 : ℚ) ≤ d := by exact_mod_cast hf
  apply final_ineq hq0 hq2 (show 1 / q * q = 1 by field_simp) hgold (by linarith) (d := d)
  nlinarith

lemma inG_refl {z : k} (h : inG 3 z) : inG 3 (2 - z) := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨2 - i, by omega, ?_⟩
  interval_cases i <;> norm_num

theorem weights_L2' {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree)
    (hne : f ≠ g) {q : ℚ} (hq : (q : k) * f.leadingCoeff = g.leadingCoeff) (hq0 : 0 < q)
    (hq2 : q < 2) (hgold : 1 + 1 / q + (1 / q) ^ 2 < 2)
    (hgm : ∀ t, inG 3 (g.eval t) → inG 3 (f.eval t)) {t₀ : k}
    (ht₀ : f.eval t₀ = 0 ∨ f.eval t₀ = 2)
    (hfm : ∀ t, inG 3 (f.eval t) → t ≠ t₀ → inG 3 (g.eval t)) : False := by
  rcases ht₀ with h0 | h2
  · exact weights_L2 hf hdeg hne hq hq0 hq2 hgold hgm h0 hfm
  · have hrefl : ∀ p : k[X], C 2 - p = -(p - C 2) := fun p => by ring
    have hnd : ∀ p : k[X], (C 2 - p).natDegree = p.natDegree := fun p => by
      rw [hrefl, natDegree_neg, natDegree_sub_C]
    have hlc : ∀ p : k[X], 1 ≤ p.natDegree → (C 2 - p).leadingCoeff = -p.leadingCoeff := by
      intro p hp
      rw [hrefl, leadingCoeff_neg, leadingCoeff_sub_of_degree_lt
        (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))]
    have hg : 1 ≤ g.natDegree := hdeg ▸ hf
    have hrz : ∀ z : k, 2 - (2 - z) = z := fun z => by ring
    refine weights_L2 (f := C 2 - f) (g := C 2 - g) (t₀ := t₀) (by rw [hnd]; exact hf)
      (by rw [hnd, hnd, hdeg]) (fun h => hne (by linear_combination -h)) (q := q)
      (by rw [hlc f hf, hlc g hg, ← hq]; ring) hq0 hq2 hgold ?_ (by simp [h2]) ?_
    · intro t ht
      simp only [eval_sub, eval_C] at ht ⊢
      have := hgm t (by simpa [hrz] using inG_refl ht)
      exact inG_refl this
    · intro t ht hne'
      simp only [eval_sub, eval_C] at ht ⊢
      have := hfm t (by simpa [hrz] using inG_refl ht) hne'
      exact inG_refl this

theorem equal_degree_affine {kk ll : ℕ} (hℓ : 3 ≤ ll) (hk : ll ≤ kk) {f g : k[X]}
    (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree)
    (ha : ∀ q : ℚ, (q : k) * f.leadingCoeff = g.leadingCoeff → 1 ≤ q)
    (hM : ∀ t₁ t₂, Bad kk ll f g t₁ → Bad kk ll f g t₂ → t₁ = t₂) :
    ∃ α β : k, g = C α * f + C β := by
  by_contra hna

  have hunm : ∀ i < kk, ¬ Matched f g ll (i : k) → ∃ t, f.eval t = i ∧ Bad kk ll f g t := by
    intro i hi h
    simp only [Matched, not_forall] at h
    obtain ⟨t, ht, hb⟩ := h
    exact ⟨t, ht, Or.inl ⟨ht ▸ nat_inG hi, hb⟩⟩
  have huniq : ∀ i₁ < kk, ∀ i₂ < kk, ¬ Matched f g ll (i₁ : k) → ¬ Matched f g ll (i₂ : k) →
      i₁ = i₂ := by
    intro i₁ h₁ i₂ h₂ hu₁ hu₂
    obtain ⟨t₁, ht₁, hb₁⟩ := hunm i₁ h₁ hu₁
    obtain ⟨t₂, ht₂, hb₂⟩ := hunm i₂ h₂ hu₂
    have := hM t₁ t₂ hb₁ hb₂
    subst this
    exact_mod_cast ht₁.symm.trans ht₂
  have hwidth := fun {i₁ i₂ : ℕ} (hi : i₁ < i₂) (h₁ : Matched f g ll (i₁ : k))
      (h₂ : Matched f g ll (i₂ : k)) => width hf hdeg hi h₁ h₂ hna

  have hkl : kk = ll := by
    have key : ∀ i₁ i₂ : ℕ, i₁ < i₂ → kk - 2 ≤ i₂ - i₁ → Matched f g ll (i₁ : k) →
        Matched f g ll (i₂ : k) → kk = ll := by
      intro i₁ i₂ hi hd h₁ h₂
      obtain ⟨q, hq, hlt⟩ := hwidth hi h₁ h₂
      have h1 := ha q hq
      have : ((kk : ℚ) - 2) ≤ (i₂ : ℚ) - i₁ := by
        have : ((kk - 2 : ℕ) : ℚ) ≤ ((i₂ - i₁ : ℕ) : ℚ) := by exact_mod_cast hd
        push_cast [Nat.cast_sub (show 2 ≤ kk by omega), Nat.cast_sub hi.le] at this; linarith
      have hpos : (0 : ℚ) ≤ (i₂ : ℚ) - i₁ := by
        have : (i₁ : ℚ) < i₂ := by exact_mod_cast hi
        linarith
      have h3 : ((kk : ℚ) - 2) < ll - 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hpos]
      have : kk < ll + 1 := by
        have : (kk : ℚ) < ll + 1 := by linarith
        exact_mod_cast this
      omega
    by_cases h0 : Matched f g ll ((0 : ℕ) : k)
    · by_cases hK : Matched f g ll ((kk - 1 : ℕ) : k)
      · exact key 0 (kk - 1) (by omega) (by omega) h0 hK
      · have := fun i (hi : i < kk) (hu : ¬ Matched f g ll (i : k)) =>
          huniq i hi (kk - 1) (by omega) hu hK
        exact key 0 (kk - 2) (by omega) (by omega) h0
          (by by_contra hu; have := this (kk - 2) (by omega) hu; omega)
    · have := fun i (hi : i < kk) (hu : ¬ Matched f g ll (i : k)) => huniq i hi 0 (by omega) hu h0
      exact key 1 (kk - 1) (by omega) (by omega)
        (by by_contra hu; have := this 1 (by omega) hu; omega)
        (by by_contra hu; have := this (kk - 1) (by omega) hu; omega)
  subst hkl
  obtain ⟨L, rfl⟩ : ∃ L, kk = L + 1 := ⟨kk - 1, by omega⟩

  have hout : ¬ Matched f g (L + 1) ((0 : ℕ) : k) ∨ ¬ Matched f g (L + 1) ((L : ℕ) : k) := by
    by_contra h
    push Not at h
    obtain ⟨q, hq, hlt⟩ := hwidth (by omega : 0 < L) h.1 h.2
    have := ha q hq
    push_cast at hlt
    nlinarith
  obtain ⟨t₀, ht₀, hb₀⟩ : ∃ t₀, (f.eval t₀ = ((0 : ℕ) : k) ∨ f.eval t₀ = ((L : ℕ) : k)) ∧
      Bad (L + 1) (L + 1) f g t₀ := by
    rcases hout with h | h
    · obtain ⟨t, ht, hb⟩ := hunm 0 (by omega) h; exact ⟨t, Or.inl ht, hb⟩
    · obtain ⟨t, ht, hb⟩ := hunm L (by omega) h; exact ⟨t, Or.inr ht, hb⟩

  have hgm : ∀ j ≤ L, Matched g f (L + 1) (j : k) := by
    intro j hj t ht
    by_contra hnot
    have hb : Bad (L + 1) (L + 1) f g t := Or.inr ⟨hnot, ht ▸ nat_inG (by omega)⟩
    have := hM t t₀ hb hb₀
    subst this
    rcases ht₀ with h | h
    · exact hnot (h ▸ nat_inG (by omega))
    · exact hnot (h ▸ nat_inG (by omega))

  have hnaf : ¬ ∃ α β : k, f = C α * g + C β := by
    rintro ⟨α, β, h⟩
    have hα : α ≠ 0 := by
      rintro rfl; rw [h] at hf; simp at hf
    have hCC : C α⁻¹ * C α = 1 := by rw [← C_mul, inv_mul_cancel₀ hα, C_1]
    exact hna ⟨α⁻¹, -α⁻¹ * β, by
      rw [h, show C (-α⁻¹ * β) = -(C α⁻¹ * C β) by rw [C_mul, C_neg, neg_mul]]
      linear_combination (-g) * hCC⟩

  have hunm₀ : ∀ e : ℕ, e ≤ L → f.eval t₀ = ((e : ℕ) : k) → ¬ Matched f g (L + 1) ((e : ℕ) : k) := by
    intro e he h hm
    rcases hb₀ with ⟨-, hb⟩ | ⟨hb, -⟩
    · exact hb (hm t₀ h)
    · exact hb (h ▸ nat_inG (by omega))
  obtain ⟨q, hq, hqL⟩ : ∃ q : ℚ, (q : k) * f.leadingCoeff = g.leadingCoeff ∧
      q * ((L : ℚ) - 1) < L := by
    have hmat : ∀ e, e ≤ L → f.eval t₀ = ((e : ℕ) : k) → ∀ i ≤ L, i ≠ e →
        Matched f g (L + 1) ((i : ℕ) : k) := by
      intro e he h i hi hie
      by_contra hu
      exact hie (huniq i (by omega) e (by omega) hu (hunm₀ e he h))
    rcases ht₀ with h | h
    · obtain ⟨q, hq, hlt⟩ := hwidth (by omega : 1 < L) (hmat 0 (by omega) h 1 (by omega) (by omega))
        (hmat 0 (by omega) h L le_rfl (by omega))
      refine ⟨q, hq, ?_⟩; push_cast at hlt; linarith
    · obtain ⟨q, hq, hlt⟩ := hwidth (by omega : 0 < L - 1)
        (hmat L le_rfl h 0 (by omega) (by omega)) (hmat L le_rfl h (L - 1) (by omega) (by omega))
      refine ⟨q, hq, ?_⟩
      push_cast [Nat.cast_sub (show 1 ≤ L by omega)] at hlt; linarith
  have hq1' : 1 ≤ q := ha q hq
  have hℓf : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)

  have hq1 : 1 < q := by
    obtain ⟨q', hq', hlt'⟩ := width (hdeg ▸ hf) hdeg.symm (by omega : 0 < L)
      (hgm 0 (by omega)) (hgm L le_rfl) hnaf
    have hqq : q' * q = 1 := by
      apply Rat.cast_injective (α := k)
      push_cast
      apply mul_right_cancel₀ hℓf
      rw [mul_assoc, hq, hq', one_mul]
    push_cast at hlt'
    by_contra h
    have : q = 1 := le_antisymm (not_lt.mp h) hq1'
    subst this
    have : q' = 1 := by linarith
    subst this
    linarith

  have hne : f ≠ g := fun h => hna ⟨1, 0, by rw [h]; simp⟩
  have hgeo := geom_lt_two hf hdeg hne L hgm hq (by positivity)

  rcases (show L = 2 ∨ 3 ≤ L by omega) with hL | hL
  · subst hL
    have hgold : 1 + 1 / q + (1 / q) ^ 2 < 2 := by
      simpa [sum_range_succ] using hgeo
    refine weights_L2' hf hdeg hne hq (by linarith) (by push_cast at hqL; linarith) hgold
      (fun t ⟨j, hj, hgj⟩ => hgm j (by omega) t hgj) (t₀ := t₀) ?_ ?_
    · rcases ht₀ with h | h
      · left; simpa using h
      · right; simpa using h
    · intro t ht hne'
      by_contra hc
      exact hne' (hM t t₀ (Or.inl ⟨ht, hc⟩) hb₀)
  · have hb : (2 : ℚ) / 3 < 1 / q := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      have : (3 : ℚ) ≤ L := by exact_mod_cast hL
      nlinarith
    have h3 : ∑ r ∈ range 3, (1 / q) ^ r ≤ ∑ r ∈ range (L + 1), (1 / q) ^ r :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
        (fun r _ _ => by positivity)
    have h3' : ∑ r ∈ range 3, (1 / q) ^ r = 1 + 1 / q + (1 / q) ^ 2 := by
      simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add]
    rw [h3'] at h3
    have hb2 : (2 / 3 : ℚ) ^ 2 < (1 / q) ^ 2 := pow_lt_pow_left₀ hb (by norm_num) (by norm_num)
    linarith

end JSP773.Fibre
end

/- Growth -/
section
namespace JSP773.Growth

open Polynomial Finset

lemma norm_eval_le (p : ℂ[X]) (e : ℕ) (he : p.natDegree ≤ e) (z : ℂ) :
    ‖p.eval z‖ ≤ (∑ i ∈ range (e + 1), ‖p.coeff i‖) * (max 1 ‖z‖) ^ e := by
  rw [eval_eq_sum_range' (n := e + 1) (by omega), sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ‖z‖ ^ i ≤ (max 1 ‖z‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
    _ ≤ (max 1 ‖z‖) ^ e := pow_le_pow_right₀ (le_max_left _ _) (by simp at hi; omega)

lemma norm_eval_ge (p : ℂ[X]) (hp : 1 ≤ p.natDegree) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖p.leadingCoeff‖ * ‖z‖ ^ p.natDegree - B * ‖z‖ ^ (p.natDegree - 1) ≤ ‖p.eval z‖ := by
  refine ⟨∑ i ∈ range (p.natDegree - 1 + 1), ‖p.eraseLead.coeff i‖,
    sum_nonneg fun _ _ => norm_nonneg _, fun z hz => ?_⟩
  have hsplit := eraseLead_add_monomial_natDegree_leadingCoeff p
  have hev : p.eval z = p.eraseLead.eval z + p.leadingCoeff * z ^ p.natDegree := by
    have := congrArg (eval z) hsplit
    rw [eval_add, eval_monomial] at this
    exact this.symm
  have hb := norm_eval_le p.eraseLead (p.natDegree - 1) (eraseLead_natDegree_le p) z
  rw [max_eq_right hz] at hb
  have ht : ‖p.leadingCoeff * z ^ p.natDegree‖ ≤ ‖p.eval z‖ + ‖p.eraseLead.eval z‖ := by
    calc _ = ‖p.eval z - p.eraseLead.eval z‖ := by rw [hev]; ring_nf
      _ ≤ _ := norm_sub_le _ _
  rw [norm_mul, norm_pow] at ht
  linarith

variable {K : Type*} [Field K]

theorem ratio_ge_one (φ : K →+* ℂ) {F G : K[X]} (hF : 1 ≤ F.natDegree)
    (hdeg : G.natDegree = F.natDegree) {q : ℚ} (hq : (q : K) * F.leadingCoeff = G.leadingCoeff)
    (hinf : {τ : K | ∃ x y : ℕ, F.eval τ = x ∧ G.eval τ = y ∧ x ≤ y}.Infinite) : 1 ≤ q := by
  classical
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF
  by_contra hlt
  push Not at hlt
  set d := F.natDegree with hd
  set R := G - C (q : K) * F with hR
  have hRdeg : R.natDegree ≤ d - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hN' : d ≤ N := by omega
    rcases hN'.lt_or_eq with h | h
    · simp only [hR, coeff_sub, coeff_C_mul]
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    · subst h
      simp only [hR, coeff_sub, coeff_C_mul]
      rw [show F.coeff F.natDegree = F.leadingCoeff from rfl, ← hdeg,
        show G.coeff G.natDegree = G.leadingCoeff from rfl, ← hq]
      ring
  set Fc := F.map φ
  set Rc := R.map φ
  have hFcdeg : Fc.natDegree = d := natDegree_map φ
  have hFclc : Fc.leadingCoeff = φ F.leadingCoeff := leadingCoeff_map φ
  have hFc1 : 1 ≤ Fc.natDegree := hFcdeg ▸ hF
  have hlc0 : 0 < ‖Fc.leadingCoeff‖ := by
    rw [norm_pos_iff, hFclc, Ne, map_eq_zero]
    exact leadingCoeff_ne_zero.mpr hF0
  obtain ⟨BF, hBF0, hBF⟩ := norm_eval_ge Fc hFc1
  set BR := ∑ i ∈ range (d - 1 + 1), ‖Rc.coeff i‖
  have hBR0 : 0 ≤ BR := sum_nonneg fun _ _ => norm_nonneg _
  have hBR := norm_eval_le Rc (d - 1) ((natDegree_map_le).trans hRdeg)
  set BU := ∑ i ∈ range (d + 1), ‖Fc.coeff i‖
  have hBU := norm_eval_le Fc d hFcdeg.le
  set c := 1 - (q : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; have : (q : ℝ) < 1 := by exact_mod_cast hlt
                         linarith
  set M : ℝ := max 1 ((c * BF + BR) / (c * ‖Fc.leadingCoeff‖))
  set X₀ : ℕ := ⌈BU * M ^ d⌉₊
  apply hinf
  refine (Set.Finite.biUnion (Set.finite_Iic X₀)
    (t := fun x : ℕ => {τ : K | F.eval τ = x}) fun x _ => ?_).subset ?_
  · have h0 : F - C (x : K) ≠ 0 := by
      intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
    refine ((F - C (x : K)).roots.toFinset.finite_toSet).subset fun τ hτ => ?_
    simp only [Set.mem_ofPred_eq] at hτ
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h0]
    simp [hτ]
  · rintro τ ⟨x, y, hx, hy, hxy⟩
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_ofPred_eq]
    refine ⟨x, ?_, hx⟩
    set z := φ τ
    have hFz : Fc.eval z = (x : ℂ) := by
      simp only [Fc, z, eval_map, eval₂_at_apply, hx, map_natCast]
    have hRz : Rc.eval z = (y : ℂ) - (q : ℂ) * x := by
      simp only [Rc, z, eval_map, eval₂_at_apply, hR, eval_sub, eval_mul, eval_C, hx, hy,
        map_sub, map_mul, map_natCast, map_ratCast]
    have hxF : (x : ℝ) = ‖Fc.eval z‖ := by rw [hFz]; simp
    have hlow : c * x ≤ ‖Rc.eval z‖ := by
      rw [hRz]
      have hre : ((y : ℂ) - (q : ℂ) * x) = (((y : ℝ) - q * x : ℝ) : ℂ) := by push_cast; ring
      rw [hre, Complex.norm_real, Real.norm_eq_abs]
      have : (x : ℝ) ≤ y := by exact_mod_cast hxy
      rw [hc]; refine le_trans ?_ (le_abs_self _); nlinarith
    have hzM : ‖z‖ ≤ M := by
      by_cases hz : 1 ≤ ‖z‖
      · have h1 := hBF z hz
        have h2 := hBR z
        rw [max_eq_right hz] at h2
        rw [hFcdeg] at h1
        have hpos : 0 < ‖z‖ ^ (d - 1) := by positivity
        have hpow : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hpow] at h1
        have key : (c * ‖Fc.leadingCoeff‖ * ‖z‖) * ‖z‖ ^ (d - 1) ≤
            (c * BF + BR) * ‖z‖ ^ (d - 1) := by nlinarith
        have := le_of_mul_le_mul_right key hpos
        refine le_trans ?_ (le_max_right _ _)
        rw [le_div_iff₀ (by positivity)]; linarith
      · push Not at hz; exact le_trans hz.le (le_max_left _ _)
    have hxb : (x : ℝ) ≤ BU * M ^ d := by
      rw [hxF]
      refine (hBU z).trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => norm_nonneg _))
      exact pow_le_pow_left₀ (by positivity) (max_le (le_max_left _ _) hzM) _
    have := Nat.le_ceil (BU * M ^ d)
    exact_mod_cast hxb.trans this

end JSP773.Growth
end

/- OnePoleEqual -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

def cxHom : K →+* ℂ := ((OAI.NumberTheory.Transcendence.qbar).val.comp toQbar.toAlgHom).toRingHom

lemma numPoly_zero_iff (n : ℕ) (P : K[X]) (τ : K) :
    (numPoly n 0 0 P).eval τ = 0 ↔ Fibre.inG n (-(P.eval τ) - 1) := by
  rw [eval_numPoly, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, hi, h0⟩
    rw [Finset.mem_Icc] at hi
    refine ⟨i - 1, by omega, ?_⟩
    simp only [pow_zero, mul_one] at h0
    rw [Nat.cast_sub hi.1]; push_cast; linear_combination -h0
  · rintro ⟨j, hj, hz⟩
    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp only [pow_zero, mul_one]; push_cast; linear_combination -hz

theorem OnePoleData.not_equal_degree {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (D : OnePoleData k ℓ)
    (h : D.F.natDegree = D.G.natDegree) : False := by
  classical
  have hF := D.degF_pos
  have hG : 1 ≤ D.G.natDegree := h ▸ hF
  set f : K[X] := -(D.F + C 1) with hf
  set g : K[X] := -(D.G + C 1) with hg
  have hnd : ∀ P : K[X], (-(P + C 1)).natDegree = P.natDegree := fun P => by
    rw [natDegree_neg, natDegree_add_C]
  have hlc : ∀ P : K[X], 1 ≤ P.natDegree → (-(P + C 1)).leadingCoeff = -P.leadingCoeff :=
    fun P hP => by
      rw [leadingCoeff_neg, leadingCoeff_add_of_degree_lt'
        (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (by omega)))]
  have hev : ∀ (P : K[X]) (τ : K), (-(P + C 1)).eval τ = -(P.eval τ) - 1 := fun P τ => by
    simp; ring
  have hf1 : 1 ≤ f.natDegree := by rw [hf, hnd]; exact hF
  have hdeg : g.natDegree = f.natDegree := by rw [hf, hg, hnd, hnd, h]
  have ha : ∀ q : ℚ, (q : K) * f.leadingCoeff = g.leadingCoeff → 1 ≤ q := by
    intro q hq
    rw [hf, hg, hlc _ hF, hlc _ hG] at hq
    refine Growth.ratio_ge_one cxHom hF h.symm (by linear_combination -hq) ?_
    refine D.infinite.mono ?_
    rintro τ ⟨x, y, hx, hy, hxy, -⟩
    exact ⟨x, y, hx, hy, by omega⟩
  have hM : ∀ t₁ t₂, Fibre.Bad k ℓ f g t₁ → Fibre.Bad k ℓ f g t₂ → t₁ = t₂ := by
    have hmem : ∀ t, Fibre.Bad k ℓ f g t →
        t ∈ xorZeros (numPoly k 0 0 D.F) (numPoly ℓ 0 0 D.G) := by
      intro t ht
      simp only [xorZeros, Set.mem_ofPred_eq, ne_eq, numPoly_zero_iff]
      simp only [Fibre.Bad, hf, hg, hev] at ht
      tauto
    intro t₁ t₂ h₁ h₂
    exact (Set.ncard_le_one D.matching.1).mp D.matching.2 _ (hmem _ h₁) _ (hmem _ h₂)
  obtain ⟨α, β, hab⟩ := Fibre.equal_degree_affine hℓ hk hf1 hdeg ha hM
  refine D.not_affine hℓ hk α (α - β - 1) ?_
  have : D.G = -g - C 1 := by rw [hg]; ring
  rw [this, hab, hf, C_sub, C_sub, C_1]
  ring

end JSP773
end
end

/- OnePoleStrict -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

open scoped Classical

lemma natDegree_neg_add_one (P : K[X]) : (-(P + C 1)).natDegree = P.natDegree := by
  rw [natDegree_neg, natDegree_add_C]

lemma OnePoleData.symm_card {k ℓ : ℕ} (D : OnePoleData k ℓ) :
    ((Strict.marks (-(D.F + C 1)) k \ Strict.marks (-(D.G + C 1)) ℓ) ∪
      (Strict.marks (-(D.G + C 1)) ℓ \ Strict.marks (-(D.F + C 1)) k)).card ≤ 1 := by
  have hF := D.degF_pos
  have hG : 1 ≤ D.G.natDegree := hF.trans D.deg_le
  have hev : ∀ (P : K[X]) (τ : K), (-(P + C 1)).eval τ = -(P.eval τ) - 1 := fun P τ => by
    simp; ring
  have hf1 : 1 ≤ (-(D.F + C 1)).natDegree := by rw [natDegree_neg_add_one]; exact hF
  have hg1 : 1 ≤ (-(D.G + C 1)).natDegree := by rw [natDegree_neg_add_one]; exact hG
  have hmf : ∀ t, t ∈ Strict.marks (-(D.F + C 1)) k ↔ (numPoly k 0 0 D.F).eval t = 0 := by
    intro t
    rw [Strict.mem_marks hf1, numPoly_zero_iff, hev]
    rfl
  have hmg : ∀ t, t ∈ Strict.marks (-(D.G + C 1)) ℓ ↔ (numPoly ℓ 0 0 D.G).eval t = 0 := by
    intro t
    rw [Strict.mem_marks hg1, numPoly_zero_iff, hev]
    rfl
  have hsub : (((Strict.marks (-(D.F + C 1)) k \ Strict.marks (-(D.G + C 1)) ℓ) ∪
      (Strict.marks (-(D.G + C 1)) ℓ \ Strict.marks (-(D.F + C 1)) k) : Finset K) : Set K) ⊆
      xorZeros (numPoly k 0 0 D.F) (numPoly ℓ 0 0 D.G) := by
    intro t ht
    simp only [Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_diff,
      Finset.mem_coe] at ht
    simp only [xorZeros, Set.mem_ofPred_eq]
    rw [hmf, hmg] at ht
    tauto
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub D.matching.1).trans D.matching.2

theorem OnePoleData.strict_degree_bound {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ < k) (D : OnePoleData k ℓ) :
    (ℓ - 1) * D.G.natDegree < k * D.F.natDegree := by
  have hF := D.degF_pos
  have hG : 1 ≤ D.G.natDegree := hF.trans D.deg_le
  have := Strict.strict_bound (by rwa [natDegree_neg_add_one]) (by rwa [natDegree_neg_add_one])
    hℓ hk D.symm_card
  rwa [natDegree_neg_add_one, natDegree_neg_add_one] at this

theorem OnePoleData.lower_degree_bound {k ℓ : ℕ} (D : OnePoleData k ℓ) :
    (k - 1) * D.F.natDegree ≤ ℓ * D.G.natDegree := by
  have hF := D.degF_pos
  have hG : 1 ≤ D.G.natDegree := hF.trans D.deg_le
  have := Strict.lower_bound (by rwa [natDegree_neg_add_one]) (by rwa [natDegree_neg_add_one])
    D.symm_card
  rwa [natDegree_neg_add_one, natDegree_neg_add_one] at this

end JSP773
end
end

/- SymData -/
section
noncomputable section
namespace JSP773.Sym
open JSP773.DSec1 Finset Polynomial

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

open OAI.NumberTheory.Vojta.Unbounded.Four
open scoped Classical

structure Feasible (k l m n : ℕ) : Prop where
  noSimple : PeilinExcl K (k-1) (l-1) m n
  weight : ∃ w : Weight K, Works ⟨k-1,l-1,m,n⟩ w

variable {k l : ℕ}

theorem lone_grid (hk : 1 ≤ k) (hl : 1 ≤ l) (D : OnePoleData k l) :
    ∃ (f g : K[X]) (z : K), f.natDegree = D.F.natDegree ∧ g.natDegree = D.G.natDegree ∧
      (∀ τ, (τ ∈ marksP (pg (k-1)) f (k-1+1) ∧ τ ∉ marksP (pg (l-1)) g (l-1+1)) ∨
        (τ ∈ marksP (pg (l-1)) g (l-1+1) ∧ τ ∉ marksP (pg (k-1)) f (k-1+1)) → τ = z) := by
  have hf : 1 ≤ (-(D.F + C 1)).natDegree := by rw [natDegree_neg_add_one]; exact D.degF_pos
  have hg : 1 ≤ (-(D.G + C 1)).natDegree := by rw [natDegree_neg_add_one]; exact D.degF_pos.trans D.deg_le
  obtain ⟨δ,hδ⟩ := DUn.exists_tstar_marks D.symm_card
  refine ⟨C 2 * (-(D.F + C 1)) - C ((k-1:ℕ):K),C 2 * (-(D.G + C 1)) - C ((l-1:ℕ):K),δ,?_,?_,?_⟩
  · rw [DUn.natDegree_two_mul_sub,natDegree_neg_add_one]
  · rw [DUn.natDegree_two_mul_sub,natDegree_neg_add_one]
  · rw [show pg (𝕜:=K) = DUn.pgL from rfl,Nat.sub_add_cancel hk,Nat.sub_add_cancel hl,
        DUn.marksP_pgL hf,DUn.marksP_pgL hg]
    exact hδ

theorem one_data (hk : 1 ≤ k) (hl : 1 ≤ l) (D : OnePoleData k l) :
    Feasible k l D.F.natDegree D.G.natDegree := by
  obtain ⟨f,g,z,hf,hg,hz⟩ := lone_grid hk hl D
  have hf' : 1 ≤ f.natDegree := hf.symm ▸ D.degF_pos
  have hg' : 1 ≤ g.natDegree := hg.symm ▸ (D.degF_pos.trans D.deg_le)
  rw [←hf,←hg]
  exact ⟨peilinExcl_of_lone hf' hg' hz,work_one hf' hg' hz⟩

theorem two_data (hk : 1 ≤ k) (hl : 1 ≤ l) (D : TwoPoleData k l) :
    Feasible k l D.m D.n := by
  have hm := D.m_pos
  have hn := hm.trans D.m_le
  refine ⟨peilinExcl_two_of_prod hk hl hm hn D.degF D.degG D.F0 D.G0 D.matching,?_⟩
  refine work_two (F:=toPg D.F D.m k) (G:=toPg D.G D.n l) hm hn
    (toPg_natDegree hm D.degF) (toPg_natDegree hn D.degG)
    (toPg_eval_zero hm D.F0) (toPg_eval_zero hn D.G0) ?_
  rw [Nat.sub_add_cancel hk,Nat.sub_add_cancel hl]
  exact hmatch_pg_of_prod D.matching

end JSP773.Sym
end
end
