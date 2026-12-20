import Mathlib
import Conjectures.TriangleLogSaving.Wmb2


-- SPDX-License-Identifier: Apache-2.0

noncomputable section

namespace X05Tents

open Finset TH
open scoped Classical

/-- Energy predicate matching the frozen `X05` statement. -/
def E05 (B : ℝ) (N : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ h ∈ Icc 1 N,
    (∑ x ∈ Icc 1 (N + h),
      (∑ j ∈ range h, if x - j ∈ Icc 1 N then a (x - j) else 0) ^ 2) ≤
    B * h * N * (Real.log (2 * (N : ℝ) / h)) ^ 2

/-- Triangular sum matching the frozen `X05` statement. -/
def S05 (N : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N - i), a i * a j

/-- Bilinear triangular pairing corresponding to `S05`. -/
def B05 (N : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N - i), a i * b j

lemma window_eq_D (a : ℕ → ℝ) (N h x : ℕ) :
    (∑ j ∈ range h, if x - j ∈ Icc 1 N then a (x - j) else 0) = TH.D a N h x := by
  unfold TH.D
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => x - j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_range, mem_Icc] at hj
    simp only [mem_Ioc]
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [mem_filter, mem_range, mem_Icc] at hj₁ hj₂
    omega
  · intro k hk
    simp only [mem_Ioc] at hk
    refine ⟨x - k, ?_, by omega⟩
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  · intro j _; rfl

lemma E05_of_energy {a : ℕ → ℝ} {N : ℕ} {B : ℝ} (hE : TH.Energy a N B) : E05 B N a := by
  intro h hh
  obtain ⟨hh1, hhN⟩ := mem_Icc.mp hh
  have hsub : Icc 1 (N + h) ⊆ Icc 1 (2 * N) := Icc_subset_Icc le_rfl (by omega)
  calc
    (∑ x ∈ Icc 1 (N + h),
        (∑ j ∈ range h, if x - j ∈ Icc 1 N then a (x - j) else 0) ^ 2)
      = ∑ x ∈ Icc 1 (N + h), (TH.D a N h x) ^ 2 :=
          sum_congr rfl fun x _ => by rw [window_eq_D]
    _ ≤ ∑ x ∈ Icc 1 (2 * N), (TH.D a N h x) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ B * h * N * (Real.log (2 * (N : ℝ) / h)) ^ 2 := hE h hh1 hhN

lemma E05_add {a b : ℕ → ℝ} {N : ℕ} {Ba Bb : ℝ} (ha : E05 Ba N a) (hb : E05 Bb N b) :
    E05 (2 * Ba + 2 * Bb) N (fun i => a i + b i) := by
  intro h hh
  have h1 := ha h hh
  have h2 := hb h hh
  have hsum :
      (∑ x ∈ Icc 1 (N + h),
        (∑ j ∈ range h, if x - j ∈ Icc 1 N then a (x - j) + b (x - j) else 0) ^ 2) ≤
      2 * (∑ x ∈ Icc 1 (N + h),
        (∑ j ∈ range h, if x - j ∈ Icc 1 N then a (x - j) else 0) ^ 2) +
      2 * (∑ x ∈ Icc 1 (N + h),
        (∑ j ∈ range h, if x - j ∈ Icc 1 N then b (x - j) else 0) ^ 2) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have hsplit :
        (∑ j ∈ range h, if x - j ∈ Icc 1 N then a (x - j) + b (x - j) else 0) =
        (∑ j ∈ range h, if x - j ∈ Icc 1 N then a (x - j) else 0) +
        (∑ j ∈ range h, if x - j ∈ Icc 1 N then b (x - j) else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    nlinarith [sq_nonneg ((∑ j ∈ range h, if x - j ∈ Icc 1 N then a (x - j) else 0) -
      (∑ j ∈ range h, if x - j ∈ Icc 1 N then b (x - j) else 0))]
  calc
    _ ≤ 2 * (Ba * h * N * (Real.log (2 * (N : ℝ) / h)) ^ 2) +
        2 * (Bb * h * N * (Real.log (2 * (N : ℝ) / h)) ^ 2) := by linarith
    _ = (2 * Ba + 2 * Bb) * h * N * (Real.log (2 * (N : ℝ) / h)) ^ 2 := by ring

lemma E05_neg {a : ℕ → ℝ} {N : ℕ} {B : ℝ} (ha : E05 B N a) : E05 B N (fun i => -a i) := by
  intro h hh
  have h1 := ha h hh
  have heq :
      (∑ x ∈ Icc 1 (N + h),
        (∑ j ∈ range h, if x - j ∈ Icc 1 N then -a (x - j) else 0) ^ 2) =
      (∑ x ∈ Icc 1 (N + h),
        (∑ j ∈ range h, if x - j ∈ Icc 1 N then a (x - j) else 0) ^ 2) := by
    refine sum_congr rfl fun x _ => ?_
    have hneg :
        (∑ j ∈ range h, if x - j ∈ Icc 1 N then -a (x - j) else 0) =
        -(∑ j ∈ range h, if x - j ∈ Icc 1 N then a (x - j) else 0) := by
      rw [← Finset.sum_neg_distrib (s := range h) (f := fun j => if x - j ∈ Icc 1 N then a (x - j) else 0)]
      refine sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hneg, neg_sq]
  rw [heq]
  exact h1

lemma S05_eq_TH_S (N : ℕ) (a : ℕ → ℝ) : S05 N a = TH.S a N N := by
  unfold S05 TH.S
  rw [min_self]
  refine sum_congr rfl fun i _ => ?_
  rw [min_eq_right (Nat.sub_le N i), mul_sum]

lemma B05_self (N : ℕ) (a : ℕ → ℝ) : B05 N a a = S05 N a := rfl

lemma B05_symm (N : ℕ) (a b : ℕ → ℝ) : B05 N a b = B05 N b a := by
  unfold B05
  have h1 :
      (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N - i), a i * b j) =
      ∑ p ∈ (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1 + p.2 ≤ N), a p.1 * b p.2 := by
    rw [sum_sigma']
    refine sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_Icc] at hp
      simp only [mem_filter, mem_product, mem_Icc]
      omega
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; rfl
    · intro q hq
      simp only [mem_filter, mem_product, mem_Icc] at hq
      refine ⟨⟨q.1, q.2⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_Icc]
      omega
    · intro p _; rfl
  have h2 :
      (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N - i), b i * a j) =
      ∑ p ∈ (Icc 1 N ×ˢ Icc 1 N).filter (fun p => p.1 + p.2 ≤ N), b p.1 * a p.2 := by
    rw [sum_sigma']
    refine sum_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_Icc] at hp
      simp only [mem_filter, mem_product, mem_Icc]
      omega
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; rfl
    · intro q hq
      simp only [mem_filter, mem_product, mem_Icc] at hq
      refine ⟨⟨q.1, q.2⟩, ?_, rfl⟩
      simp only [mem_sigma, mem_Icc]
      omega
    · intro p _; rfl
  rw [h1, h2]
  refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
    omega
  · intro p₁ _ p₂ _ heq
    cases p₁; cases p₂
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩; rfl
  · intro q hq
    simp only [mem_filter, mem_product, mem_Icc] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_Icc]
    omega
  · intro p _; ring

lemma B05_add_left (N : ℕ) (a₁ a₂ b : ℕ → ℝ) :
    B05 N (fun i => a₁ i + a₂ i) b = B05 N a₁ b + B05 N a₂ b := by
  unfold B05
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => by ring

lemma B05_add_right (N : ℕ) (a b₁ b₂ : ℕ → ℝ) :
    B05 N a (fun i => b₁ i + b₂ i) = B05 N a b₁ + B05 N a b₂ := by
  rw [B05_symm, B05_add_left, B05_symm N b₁ a, B05_symm N b₂ a]

lemma B05_neg_left (N : ℕ) (a b : ℕ → ℝ) : B05 N (fun i => -a i) b = -B05 N a b := by
  unfold B05
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => by ring

lemma B05_neg_right (N : ℕ) (a b : ℕ → ℝ) : B05 N a (fun i => -b i) = -B05 N a b := by
  rw [B05_symm, B05_neg_left, B05_symm]

lemma S05_add (N : ℕ) (a b : ℕ → ℝ) :
    S05 N (fun i => a i + b i) = S05 N a + 2 * B05 N a b + S05 N b := by
  rw [← B05_self, B05_add_left, B05_add_right, B05_add_right, B05_self, B05_self, B05_symm N b a]
  ring

lemma S05_second_diff (N : ℕ) (a₀ b rp rm : ℕ → ℝ) :
    S05 N (fun i => a₀ i + b i + rp i) + S05 N (fun i => a₀ i - b i + rm i) - 2 * S05 N a₀ =
    2 * S05 N b + 2 * B05 N a₀ (fun i => rp i + rm i) +
      2 * B05 N b (fun i => rp i - rm i) + S05 N rp + S05 N rm := by
  have h1 : S05 N (fun i => a₀ i + b i + rp i) =
      S05 N (fun i => a₀ i + b i) + 2 * B05 N (fun i => a₀ i + b i) rp + S05 N rp :=
    S05_add N (fun i => a₀ i + b i) rp
  have h2 : S05 N (fun i => a₀ i + b i) = S05 N a₀ + 2 * B05 N a₀ b + S05 N b := S05_add N a₀ b
  have h3 : S05 N (fun i => a₀ i - b i + rm i) =
      S05 N (fun i => a₀ i + (-b i)) + 2 * B05 N (fun i => a₀ i + (-b i)) rm + S05 N rm := by
    have heq : (fun i => a₀ i - b i + rm i) = (fun i => (a₀ i + (-b i)) + rm i) := by
      funext i; ring
    rw [heq]
    exact S05_add N (fun i => a₀ i + (-b i)) rm
  have h4 : S05 N (fun i => a₀ i + (-b i)) = S05 N a₀ - 2 * B05 N a₀ b + S05 N b := by
    rw [S05_add, B05_neg_right]
    have hnb : S05 N (fun i => -b i) = S05 N b := by
      rw [← B05_self, B05_neg_left, B05_neg_right, neg_neg, B05_self]
    rw [hnb]; ring
  have h5 : B05 N (fun i => a₀ i + b i) rp = B05 N a₀ rp + B05 N b rp := B05_add_left N a₀ b rp
  have h6 : B05 N (fun i => a₀ i + (-b i)) rm = B05 N a₀ rm - B05 N b rm := by
    rw [B05_add_left, B05_neg_left]; ring
  have h7 : B05 N a₀ (fun i => rp i + rm i) = B05 N a₀ rp + B05 N a₀ rm := B05_add_right N a₀ rp rm
  have h8 : B05 N b (fun i => rp i - rm i) = B05 N b rp - B05 N b rm := by
    have heq : (fun i => rp i - rm i) = (fun i => rp i + (-rm i)) := by funext i; ring
    rw [heq, B05_add_right, B05_neg_right]; ring
  linarith

lemma abs_B05_le_prefix {N : ℕ} {a g : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ i ∈ Icc 1 N, |a i| ≤ M) :
    |B05 N a g| ≤ M * ∑ t ∈ Icc 1 N, |∑ j ∈ Icc 1 t, g j| := by
  have hstep : |B05 N a g| ≤ ∑ i ∈ Icc 1 N, |a i| * |∑ j ∈ Icc 1 (N - i), g j| := by
    unfold B05
    calc
      |∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 (N - i), a i * g j|
        = |∑ i ∈ Icc 1 N, a i * ∑ j ∈ Icc 1 (N - i), g j| := by
            congr 1; exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
      _ ≤ ∑ i ∈ Icc 1 N, |a i * ∑ j ∈ Icc 1 (N - i), g j| := abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Icc 1 N, |a i| * |∑ j ∈ Icc 1 (N - i), g j| := by
            exact sum_congr rfl fun i _ => abs_mul _ _
  calc
    |B05 N a g| ≤ ∑ i ∈ Icc 1 N, |a i| * |∑ j ∈ Icc 1 (N - i), g j| := hstep
    _ ≤ ∑ i ∈ Icc 1 N, M * |∑ j ∈ Icc 1 (N - i), g j| :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ha i hi) (abs_nonneg _)
    _ = M * ∑ i ∈ Icc 1 N, |∑ j ∈ Icc 1 (N - i), g j| := (mul_sum _ _ _).symm
    _ ≤ M * ∑ t ∈ Icc 1 N, |∑ j ∈ Icc 1 t, g j| := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        by_cases hN : N = 0
        · subst hN; simp
        · have hzero : (∑ j ∈ Icc 1 0, g j) = 0 := by simp
          have hsplit : (∑ i ∈ Icc 1 N, |∑ j ∈ Icc 1 (N - i), g j|) =
              ∑ t ∈ Icc 0 (N - 1), |∑ j ∈ Icc 1 t, g j| := by
            refine sum_bij (fun i _ => N - i) ?_ ?_ ?_ ?_
            · intro i hi; simp only [mem_Icc] at hi ⊢; omega
            · intro i₁ hi₁ i₂ hi₂ heq; simp only [mem_Icc] at hi₁ hi₂; omega
            · intro t ht; simp only [mem_Icc] at ht
              exact ⟨N - t, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro i _; rfl
          rw [hsplit]
          have h0 : (0 : ℕ) ∈ Icc 0 (N - 1) := mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
          have herase : (Icc 0 (N - 1)).erase 0 = Icc 1 (N - 1) := by
            ext t; simp only [mem_erase, mem_Icc]; omega
          rw [← add_sum_erase _ _ h0, herase, hzero, abs_zero, zero_add]
          exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le N 1))
            fun _ _ _ => abs_nonneg _

lemma pick_one_of_three {s₀ sp sm sD D : ℝ} (h : D ≤ |sp + sm - 2 * s₀|) :
    D / 4 ≤ |s₀ - sD| ∨ D / 4 ≤ |sp - sD| ∨ D / 4 ≤ |sm - sD| := by
  have htri : |sp + sm - 2 * s₀| ≤ |sp - sD| + |sm - sD| + 2 * |s₀ - sD| := by
    have heq : sp + sm - 2 * s₀ = (sp - sD) + (sm - sD) - 2 * (s₀ - sD) := by ring
    rw [heq]
    have h1 := abs_sub ((sp - sD) + (sm - sD)) (2 * (s₀ - sD))
    have h2 := abs_add_le (sp - sD) (sm - sD)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  by_contra hnone
  push Not at hnone
  linarith

/-! ### Shifted `Wmb2`-style tent profile supported strictly inside `I₀ ∪ I_{2^n - 1}` -/

def N05 (n : ℕ) : ℕ := 2 ^ (20 * n)
def w05 (n : ℕ) : ℕ := 2 ^ (19 * n)
def wid (n i : ℕ) : ℕ := 2 ^ (15 * n + i)
def rep (n i : ℕ) : ℕ := 2 ^ (2 * n - i)
def per (n : ℕ) : ℕ := 2 ^ (17 * n)

def amp05 (n i : ℕ) : ℝ := (n : ℝ) * Real.sqrt ((2 : ℝ) ^ (3 * n) / (wid n i : ℝ))

def slots05 (n : ℕ) : Finset TH.Slot := (range n).sigma fun i => range (rep n i)
def allAddr05 (n : ℕ) : Finset TH.Addr := slots05 n ×ˢ univ

def pos0 (n : ℕ) (s : TH.Slot) : ℕ :=
  8 * (s.1 * per n + s.2 * wid n s.1) + 4 * wid n s.1

def posShift (n s₀ : ℕ) (s : TH.Slot) : ℕ := s₀ + pos0 n s

def tents05 (n s₀ : ℕ) (b : TH.Addr) : TH.Pulse :=
  ⟨if b.2 then N05 n - posShift n s₀ b.1 + wid n b.1.1 else posShift n s₀ b.1,
   wid n b.1.1, amp05 n b.1.1⟩

def profile (n s₀ : ℕ) : ℕ → ℝ := TH.sheet (allAddr05 n) (tents05 n s₀)

lemma wid_pos (n i : ℕ) : 0 < wid n i := by unfold wid; positivity
lemma wid_succ (n i : ℕ) : wid n (i + 1) = 2 * wid n i := by
  unfold wid; rw [← Nat.add_assoc, pow_succ']
lemma per_eq {n i : ℕ} (hi : i < n) : rep n i * wid n i = per n := by
  unfold rep wid per
  rw [← pow_add]
  congr 1; omega

lemma amp05_nonneg (n i : ℕ) : 0 ≤ amp05 n i := by unfold amp05; positivity

lemma amp05_sq_mul_wid (n i : ℕ) :
    (amp05 n i) ^ 2 * (wid n i : ℝ) = (n : ℝ) ^ 2 * (2 : ℝ) ^ (3 * n) := by
  have hw : 0 < (wid n i : ℝ) := by exact_mod_cast wid_pos n i
  unfold amp05
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_assoc, div_mul_cancel₀ _ hw.ne']

lemma amp05_le (n i : ℕ) : amp05 n i ≤ (n : ℝ) / (2 : ℝ) ^ (6 * n) := by
  have hw_le : (2 : ℝ) ^ (15 * n) ≤ (wid n i : ℝ) := by
    unfold wid
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right (15 * n) i)
  have hdiv : (2 : ℝ) ^ (3 * n) / (wid n i : ℝ) ≤ (1 / (2 : ℝ) ^ (6 * n)) ^ 2 := by
    have hpow : (2 : ℝ) ^ (3 * n) / (2 : ℝ) ^ (15 * n) = (1 / (2 : ℝ) ^ (6 * n)) ^ 2 := by
      have h15 : (2 : ℝ) ^ (15 * n) = (2 : ℝ) ^ (3 * n) * ((2 : ℝ) ^ (6 * n)) ^ 2 := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [h15]; field_simp
    calc
      (2 : ℝ) ^ (3 * n) / (wid n i : ℝ) ≤ (2 : ℝ) ^ (3 * n) / (2 : ℝ) ^ (15 * n) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hw_le
      _ = (1 / (2 : ℝ) ^ (6 * n)) ^ 2 := hpow
  unfold amp05
  calc
    (n : ℝ) * Real.sqrt ((2 : ℝ) ^ (3 * n) / (wid n i : ℝ))
      ≤ (n : ℝ) * Real.sqrt ((1 / (2 : ℝ) ^ (6 * n)) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv) (Nat.cast_nonneg n)
    _ = (n : ℝ) * (1 / (2 : ℝ) ^ (6 * n)) := by rw [Real.sqrt_sq (by positivity)]
    _ = (n : ℝ) / (2 : ℝ) ^ (6 * n) := by ring

lemma amp05_le_one {n : ℕ} (hn : 10 ≤ n) (i : ℕ) : amp05 n i ≤ 1 := by
  refine (amp05_le n i).trans ?_
  rw [div_le_one (by positivity)]
  have h : n ≤ 2 ^ (6 * n) := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast h

lemma eight_mul_le_pow {n : ℕ} (hn : 10 ≤ n) : 8 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h8 : 8 ≤ 2 ^ k := by
      have h10 : 1024 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      omega
    rw [pow_succ']
    omega

lemma sq_le_two_pow {n : ℕ} (hn : 10 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h2k : 2 * k + 1 ≤ 2 ^ k := by
      have := eight_mul_le_pow hk; omega
    calc
      (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih h2k
      _ = 2 ^ (k + 1) := by rw [pow_succ']; ring

lemma span_le_half_w {n : ℕ} (hn : 10 ≤ n) : 8 * n * per n ≤ 2 ^ (18 * n) := by
  unfold per
  calc
    8 * n * 2 ^ (17 * n) ≤ 2 ^ n * 2 ^ (17 * n) :=
      Nat.mul_le_mul_right _ (eight_mul_le_pow hn)
    _ = 2 ^ (18 * n) := by rw [← pow_add]; congr 1; omega

private lemma slot05_limits {n : ℕ} {s : TH.Slot} (hs : s ∈ slots05 n) :
    4 * wid n s.1 ≤ pos0 n s ∧ pos0 n s + 4 * wid n s.1 ≤ 8 * n * per n := by
  have h1 : s.1 < n := (mem_range.mp (mem_sigma.mp hs).1)
  have h2 : s.2 < rep n s.1 := (mem_range.mp (mem_sigma.mp hs).2)
  have hp : (s.2 + 1) * wid n s.1 ≤ per n := by
    rw [← per_eq h1]
    exact Nat.mul_le_mul_right _ h2
  have hmul : (s.1 + 1) * per n ≤ n * per n := Nat.mul_le_mul_right _ h1
  unfold pos0
  constructor
  · omega
  · calc
      8 * (s.1 * per n + s.2 * wid n s.1) + 4 * wid n s.1 + 4 * wid n s.1
        = 8 * (s.1 * per n + (s.2 + 1) * wid n s.1) := by ring
      _ ≤ 8 * (s.1 * per n + per n) := Nat.mul_le_mul_left 8 (Nat.add_le_add_left hp _)
      _ = 8 * ((s.1 + 1) * per n) := by ring
      _ ≤ 8 * (n * per n) := Nat.mul_le_mul_left 8 hmul
      _ = 8 * n * per n := by ring

private lemma slot05_early {n i j k : ℕ} (hi : i < n) (hj : j < rep n i) (hk : i < k) :
    pos0 n ⟨i, j⟩ + 4 * wid n i ≤ 8 * (k * per n) := by
  have hp : (j + 1) * wid n i ≤ per n := by
    rw [← per_eq hi]
    exact Nat.mul_le_mul_right _ hj
  have hmul : (i + 1) * per n ≤ k * per n := Nat.mul_le_mul_right _ hk
  unfold pos0
  calc
    8 * (i * per n + j * wid n i) + 4 * wid n i + 4 * wid n i
      = 8 * (i * per n + (j + 1) * wid n i) := by ring
    _ ≤ 8 * (i * per n + per n) := Nat.mul_le_mul_left 8 (Nat.add_le_add_left hp _)
    _ = 8 * ((i + 1) * per n) := by ring
    _ ≤ 8 * (k * per n) := Nat.mul_le_mul_left 8 hmul

private lemma slot05_sep {n : ℕ} (s₀ : ℕ) {s t : TH.Slot} (hs : s ∈ slots05 n) (ht : t ∈ slots05 n)
    (h : posShift n s₀ s < posShift n s₀ t + 2 * wid n s.1 + 2 * wid n t.1 ∧
         posShift n s₀ t < posShift n s₀ s + 2 * wid n s.1 + 2 * wid n t.1) : s = t := by
  cases s with
  | mk i j =>
    cases t with
    | mk i' j' =>
      have hs1 : i < n := mem_range.mp (mem_sigma.mp hs).1
      have hs2 : j < rep n i := mem_range.mp (mem_sigma.mp hs).2
      have ht1 : i' < n := mem_range.mp (mem_sigma.mp ht).1
      have ht2 : j' < rep n i' := mem_range.mp (mem_sigma.mp ht).2
      have h0 : pos0 n ⟨i, j⟩ < pos0 n ⟨i', j'⟩ + 2 * wid n i + 2 * wid n i' ∧
          pos0 n ⟨i', j'⟩ < pos0 n ⟨i, j⟩ + 2 * wid n i + 2 * wid n i' := by
        unfold posShift at h; dsimp at h ⊢; omega
      have hsame : i = i' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have ha := slot05_early hs1 hs2 hlt
          have hb : 8 * (i' * per n) + 4 * wid n i' ≤ pos0 n ⟨i', j'⟩ := by unfold pos0; dsimp; omega
          omega
        · have ha := slot05_early ht1 ht2 hgt
          have hb : 8 * (i * per n) + 4 * wid n i ≤ pos0 n ⟨i, j⟩ := by unfold pos0; dsimp; omega
          omega
      subst hsame
      have hw : 0 < wid n i := wid_pos n i
      have hdiff : j = j' := by
        unfold pos0 at h0; dsimp at h0
        have h1 : 8 * (j * wid n i) < 8 * (j' * wid n i) + 4 * wid n i := by omega
        have h2 : 8 * (j' * wid n i) < 8 * (j * wid n i) + 4 * wid n i := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j + 1) * wid n i ≤ j' * wid n i := Nat.mul_le_mul_right _ hlt
          nlinarith
        · have : (j' + 1) * wid n i ≤ j * wid n i := Nat.mul_le_mul_right _ hgt
          nlinarith
      subst hdiff; rfl

lemma tents05_block {n s₀ : ℕ} (hn : 10 ≤ n) (hs₀ : s₀ ≤ 2 ^ (18 * n))
    {b : TH.Addr} (hb : b ∈ allAddr05 n) :
    (b.2 = false →
      (tents05 n s₀ b).w ≤ (tents05 n s₀ b).c ∧
      (tents05 n s₀ b).c + (tents05 n s₀ b).w ≤ w05 n) ∧
    (b.2 = true →
      (2 ^ n - 1) * w05 n + (tents05 n s₀ b).w ≤ (tents05 n s₀ b).c ∧
      (tents05 n s₀ b).c + (tents05 n s₀ b).w ≤ N05 n) := by
  have hs : b.1 ∈ slots05 n := (mem_product.mp hb).1
  obtain ⟨hlo, hhi⟩ := slot05_limits hs
  have hspan := span_le_half_w hn
  have h2le : 2 ^ (18 * n) + 2 ^ (18 * n) ≤ w05 n := by
    unfold w05
    have h1 : 2 ^ (18 * n) + 2 ^ (18 * n) = 2 ^ (18 * n + 1) := by rw [pow_succ]; ring
    rw [h1]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hN : 2 ^ n * w05 n = N05 n := by
    unfold w05 N05; rw [← pow_add]; congr 1; omega
  have hpow : 2 ≤ 2 ^ n := Nat.le_trans (by decide : 2 ≤ 2 ^ 10)
    (Nat.pow_le_pow_right (by decide) hn)
  have hsubN : (2 ^ n - 1) * w05 n + w05 n = N05 n := by
    rw [← hN, Nat.sub_mul, one_mul, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  constructor
  · intro hf
    simp only [tents05, hf, Bool.false_eq_true, ↓reduceIte, posShift]
    omega
  · intro ht
    simp only [tents05, ht, ↓reduceIte, posShift]
    have hpos_le : s₀ + pos0 n b.1 + 4 * wid n b.1.1 ≤ w05 n := by omega
    have hpos_leN : s₀ + pos0 n b.1 ≤ N05 n := by omega
    omega

lemma tents05_layout {n s₀ : ℕ} (hn : 10 ≤ n) (hs₀ : s₀ ≤ 2 ^ (18 * n)) :
    TH.Layout (N05 n) (allAddr05 n) (tents05 n s₀) := by
  have hN : 2 ^ n * w05 n = N05 n := by
    unfold w05 N05; rw [← pow_add]; congr 1; omega
  have hpow : 4 ≤ 2 ^ n := Nat.le_trans (by decide : 4 ≤ 2 ^ 10)
    (Nat.pow_le_pow_right (by decide) hn)
  have hsep_w : w05 n ≤ (2 ^ n - 1) * w05 n := by
    have : 1 ≤ 2 ^ n - 1 := by omega
    simpa using Nat.mul_le_mul_right (w05 n) this
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    have hbl := tents05_block hn hs₀ hb
    cases h : b.2
    · obtain ⟨h1, h2⟩ := hbl.1 h
      exact ⟨h1, h2.trans (by nlinarith)⟩
    · obtain ⟨h1, h2⟩ := hbl.2 h
      exact ⟨le_trans (Nat.le_add_left _ _) h1, h2⟩
  · intro b _
    exact ⟨amp05_nonneg n b.1.1, amp05_le_one hn b.1.1⟩
  · intro b hb c hc x hxb hxc
    have hb_blk := tents05_block hn hs₀ hb
    have hc_blk := tents05_block hn hs₀ hc
    unfold TH.live at hxb hxc
    cases hbf : b.2 <;> cases hcf : c.2
    · -- both false
      have hs : b.1 = c.1 := slot05_sep s₀ (mem_product.mp hb).1 (mem_product.mp hc).1 (by
        simp only [tents05, hbf, hcf, Bool.false_eq_true, ↓reduceIte] at hxb hxc
        omega)
      cases b; cases c; dsimp at hs hbf hcf; subst hs; subst hbf; subst hcf; rfl
    · -- b false, c true -> disjoint blocks!
      obtain ⟨_, hbr⟩ := hb_blk.1 hbf
      obtain ⟨hcl, _⟩ := hc_blk.2 hcf
      omega
    · -- b true, c false -> disjoint blocks!
      obtain ⟨hbl, _⟩ := hb_blk.2 hbf
      obtain ⟨_, hcr⟩ := hc_blk.1 hcf
      omega
    · -- both true
      have h1 : posShift n s₀ b.1 ≤ N05 n := by
        have hbm : (b.1, false) ∈ allAddr05 n := mem_product.mpr ⟨(mem_product.mp hb).1, mem_univ false⟩
        have := (tents05_block hn hs₀ hbm).1 rfl
        simp only [tents05, Bool.false_eq_true, ↓reduceIte] at this
        nlinarith
      have h2 : posShift n s₀ c.1 ≤ N05 n := by
        have hcm : (c.1, false) ∈ allAddr05 n := mem_product.mpr ⟨(mem_product.mp hc).1, mem_univ false⟩
        have := (tents05_block hn hs₀ hcm).1 rfl
        simp only [tents05, Bool.false_eq_true, ↓reduceIte] at this
        nlinarith
      have hs : b.1 = c.1 := slot05_sep s₀ (mem_product.mp hb).1 (mem_product.mp hc).1 (by
        simp only [tents05, hbf, hcf, ↓reduceIte] at hxb hxc
        omega)
      cases b; cases c; dsimp at hs hbf hcf; subst hs; subst hbf; subst hcf; rfl

lemma addr05_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ allAddr05 n, f b.1.1) = ∑ i ∈ range n, 2 * (rep n i : ℝ) * f i := by
  rw [allAddr05, sum_product, slots05, sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  simp [sum_const, nsmul_eq_mul]; ring

lemma profile_energy {n s₀ : ℕ} (hn : 10 ≤ n) (hs₀ : s₀ ≤ 2 ^ (18 * n)) :
    E05 384 (N05 n) (profile n s₀) := by
  apply E05_of_energy
  have L := tents05_layout hn hs₀
  intro h hh1 hhN
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  let f : ℕ → ℝ := fun i => 8 * (wid n i : ℝ) * (amp05 n i * min (h : ℝ) (wid n i)) ^ 2
  have h1 : (∑ x ∈ Icc 1 (2 * N05 n), (TH.D (profile n s₀) (N05 n) h x) ^ 2) ≤
      ∑ b ∈ allAddr05 n, f b.1.1 := TH.D_energy L h
  have h2 : (∑ b ∈ allAddr05 n, f b.1.1) =
      (16 * (per n : ℝ) * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (3 * n))) *
      ∑ i ∈ range n, (min (h : ℝ) (wid n i)) ^ 2 / (wid n i : ℝ) := by
    rw [addr05_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hw : (0 : ℝ) < wid n i := by exact_mod_cast wid_pos n i
    have hp : (per n : ℝ) = (rep n i : ℝ) * (wid n i : ℝ) := by
      exact_mod_cast (per_eq (mem_range.mp hi)).symm
    have ha := amp05_sq_mul_wid n i
    dsimp [f]
    rw [mul_pow, hp]
    field_simp
    nlinarith [ha]
  have hdyad := TH.dyadic_sum n (wid_pos n) (wid_succ n) hh0
  have hprod : 16 * (per n : ℝ) * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (3 * n)) *
      (6 * min (h : ℝ) (wid n n)) =
      96 * (N05 n : ℝ) * (n : ℝ) ^ 2 * min (h : ℝ) (2 ^ (16 * n) : ℝ) := by
    have hPN : (per n : ℝ) * (2 : ℝ) ^ (3 * n) = (N05 n : ℝ) := by
      unfold per N05; push_cast; rw [← pow_add]; congr 1; omega
    have hwN : (wid n n : ℝ) = (2 : ℝ) ^ (16 * n) := by
      unfold wid; push_cast; congr 1; omega
    rw [hwN]
    linear_combination 96 * (n : ℝ) ^ 2 * min (h : ℝ) ((2 : ℝ) ^ (16 * n)) * hPN
  have habs : (n : ℝ) ^ 2 * min (h : ℝ) ((2 : ℝ) ^ (16 * n)) ≤
      4 * (h : ℝ) * (Real.log (2 * (N05 n : ℝ) / h)) ^ 2 := by
    by_cases hle : h ≤ 2 ^ (17 * n)
    · have hmul : 2 ^ (3 * n) * h ≤ 2 * N05 n := by
        calc
          2 ^ (3 * n) * h ≤ 2 ^ (3 * n) * 2 ^ (17 * n) := Nat.mul_le_mul_left _ hle
          _ = N05 n := by unfold N05; rw [← pow_add]; congr 1; omega
          _ ≤ 2 * N05 n := Nat.le_mul_of_pos_left _ (by decide)
      have hdiv : (2 : ℝ) ^ (3 * n) ≤ 2 * (N05 n : ℝ) / h := by
        rw [le_div_iff₀ hh0]
        have hcast : ((2 ^ (3 * n) * h : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) := Nat.cast_le.mpr hmul
        push_cast at hcast
        exact hcast
      have hlog : (n : ℝ) ≤ Real.log (2 * (N05 n : ℝ) / h) := by
        have h3 := Real.log_le_log (by positivity) hdiv
        rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h3
        nlinarith [TH.lo_log2, Nat.cast_nonneg (α := ℝ) n]
      calc
        (n : ℝ) ^ 2 * min (h : ℝ) ((2 : ℝ) ^ (16 * n))
          ≤ (n : ℝ) ^ 2 * h := mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
        _ ≤ (Real.log (2 * (N05 n : ℝ) / h)) ^ 2 * h :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog 2) hh0.le
        _ ≤ 4 * (h : ℝ) * (Real.log (2 * (N05 n : ℝ) / h)) ^ 2 := by
            nlinarith [sq_nonneg (Real.log (2 * (N05 n : ℝ) / h))]
    · have hgt : 2 ^ (17 * n) ≤ h := Nat.le_of_not_le hle
      have hsq : n ^ 2 ≤ 2 ^ n := sq_le_two_pow hn
      have hn2 : (n : ℝ) ^ 2 * (2 : ℝ) ^ (16 * n) ≤ (h : ℝ) := by
        have hnat : n ^ 2 * 2 ^ (16 * n) ≤ h := by
          calc
            n ^ 2 * 2 ^ (16 * n) ≤ 2 ^ n * 2 ^ (16 * n) := Nat.mul_le_mul_right _ hsq
            _ = 2 ^ (17 * n) := by rw [← pow_add]; congr 1; omega
            _ ≤ h := hgt
        have hcast : ((n ^ 2 * 2 ^ (16 * n) : ℕ) : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hnat
        push_cast at hcast
        exact hcast
      have h2le : (2 : ℝ) ≤ 2 * (N05 n : ℝ) / h := by
        rw [le_div_iff₀ hh0]
        have hcast : ((2 * h : ℕ) : ℝ) ≤ ((2 * N05 n : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hhN)
        push_cast at hcast
        linarith
      have hlog : (1 : ℝ) / 2 ≤ Real.log (2 * (N05 n : ℝ) / h) :=
        TH.lo_log2.trans (Real.log_le_log (by norm_num) h2le)
      calc
        (n : ℝ) ^ 2 * min (h : ℝ) ((2 : ℝ) ^ (16 * n))
          ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ (16 * n) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
        _ ≤ h := hn2
        _ = 4 * (h : ℝ) * (1 / 2) ^ 2 := by ring
        _ ≤ 4 * (h : ℝ) * (Real.log (2 * (N05 n : ℝ) / h)) ^ 2 := by gcongr
  calc
    (∑ x ∈ Icc 1 (2 * N05 n), (TH.D (profile n s₀) (N05 n) h x) ^ 2)
      ≤ ∑ b ∈ allAddr05 n, f b.1.1 := h1
    _ ≤ 16 * (per n : ℝ) * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (3 * n)) *
        (6 * min (h : ℝ) (wid n n)) := by
          rw [h2]; exact mul_le_mul_of_nonneg_left hdyad (by positivity)
    _ = 96 * (N05 n : ℝ) * ((n : ℝ) ^ 2 * min (h : ℝ) ((2 : ℝ) ^ (16 * n))) := by
          rw [hprod]; ring
    _ ≤ 96 * (N05 n : ℝ) * (4 * (h : ℝ) * (Real.log (2 * (N05 n : ℝ) / h)) ^ 2) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
    _ = 384 * (h : ℝ) * (N05 n : ℝ) * (Real.log (2 * (N05 n : ℝ) / h)) ^ 2 := by ring

lemma profile_bound {n s₀ : ℕ} (hn : 10 ≤ n) (hs₀ : s₀ ≤ 2 ^ (18 * n)) {x : ℕ} (hx : 1 ≤ x) :
    |profile n s₀ x| ≤ (n : ℝ) / (2 : ℝ) ^ (6 * n) := by
  have L := tents05_layout hn hs₀
  unfold profile TH.sheet
  by_cases hex : ∃ b ∈ allAddr05 n, TH.live (tents05 n s₀ b) x
  · obtain ⟨b, hb, hlive⟩ := hex
    have hsingle : (∑ c ∈ allAddr05 n, TH.slope (tents05 n s₀ c) x) =
        TH.slope (tents05 n s₀ b) x := by
      refine Finset.sum_eq_single b ?_ (fun h => (h hb).elim)
      intro c hc hne
      by_contra hnz
      exact hne (L.sep c hc b hb x (TH.live_slope hnz) hlive)
    rw [hsingle]
    have hca : |TH.slope (tents05 n s₀ b) x| ≤ (tents05 n s₀ b).a := by
      unfold TH.live at hlive
      by_cases hle : x ≤ (tents05 n s₀ b).c
      · rw [TH.slope_up hx hlive.1 hle, abs_of_nonneg (L.amp b hb).1]
      · rw [TH.slope_down (by omega) hlive.2, abs_neg, abs_of_nonneg (L.amp b hb).1]
    exact hca.trans (amp05_le n b.1.1)
  · push Not at hex
    have hzero : (∑ c ∈ allAddr05 n, TH.slope (tents05 n s₀ c) x) = 0 := by
      refine sum_eq_zero fun c hc => ?_
      by_contra hnz
      exact hex c hc (TH.live_slope hnz)
    rw [hzero, abs_zero]
    positivity

lemma profile_macro_sum_zero {n s₀ j : ℕ} (hn : 10 ≤ n) (hs₀ : s₀ ≤ 2 ^ (18 * n))
    (hj : j < 2 ^ n) :
    (∑ x ∈ Ioc (j * w05 n) ((j + 1) * w05 n), profile n s₀ x) = 0 := by
  have L := tents05_layout hn hs₀
  unfold profile TH.sheet
  rw [sum_comm]
  refine sum_eq_zero fun b hb => ?_
  have hbl := tents05_block hn hs₀ hb
  have hsum_full : (∑ x ∈ Icc 1 (N05 n), TH.slope (tents05 n s₀ b) x) = 0 := by
    have h1 : ∀ t : ℕ, (∑ x ∈ Icc 1 t, TH.slope (tents05 n s₀ b) x) =
        TH.ht (tents05 n s₀ b) t := by
      intro t
      induction t with
      | zero =>
        simp only [Icc_eq_empty (by decide : ¬ 1 ≤ 0), sum_empty]
        simp [TH.ht, Nat.dist_zero_right, Nat.sub_eq_zero_of_le (L.box b hb).1]
      | succ t ih =>
        have hIcc : Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp), ih, TH.slope, Nat.add_sub_cancel]; ring
    rw [h1]
    have h2 := (L.box b hb).2
    have hz : (tents05 n s₀ b).w - Nat.dist (tents05 n s₀ b).c (N05 n) = 0 := by
      unfold Nat.dist; omega
    simp [TH.ht, hz]
  have hN : 2 ^ n * w05 n = N05 n := by
    unfold w05 N05; rw [← pow_add]; congr 1; omega
  have hpow : 4 ≤ 2 ^ n := Nat.le_trans (by decide : 4 ≤ 2 ^ 10)
    (Nat.pow_le_pow_right (by decide) hn)
  cases hbf : b.2
  · obtain ⟨hlo, hhi⟩ := hbl.1 hbf
    by_cases hj0 : j = 0
    · subst hj0
      have hsub : Ioc (0 * w05 n) ((0 + 1) * w05 n) ⊆ Icc 1 (N05 n) := by
        intro x hx; simp only [zero_mul, zero_add, one_mul, mem_Ioc, mem_Icc] at hx ⊢
        exact ⟨hx.1, hx.2.trans (by nlinarith)⟩
      rw [← hsum_full]
      refine sum_subset hsub ?_
      intro x hx hnx
      simp only [zero_mul, zero_add, one_mul, mem_Ioc, mem_Icc] at hx hnx
      by_contra hnz
      have hlv := TH.live_slope hnz
      unfold TH.live at hlv
      omega
    · refine sum_eq_zero fun x hx => ?_
      simp only [mem_Ioc] at hx
      by_contra hnz
      have hlv := TH.live_slope hnz
      unfold TH.live at hlv
      have : w05 n ≤ j * w05 n := by simpa using Nat.mul_le_mul_right (w05 n) (Nat.pos_of_ne_zero hj0)
      omega
  · obtain ⟨hlo, hhi⟩ := hbl.2 hbf
    by_cases hjend : j = 2 ^ n - 1
    · subst hjend
      have hend : (2 ^ n - 1 + 1) * w05 n = N05 n := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ n), hN]
      have hsub : Ioc ((2 ^ n - 1) * w05 n) ((2 ^ n - 1 + 1) * w05 n) ⊆ Icc 1 (N05 n) := by
        intro x hx; rw [hend] at hx; simp only [mem_Ioc, mem_Icc] at hx ⊢; omega
      rw [← hsum_full]
      refine sum_subset hsub ?_
      intro x hx hnx
      rw [hend] at hnx
      simp only [mem_Ioc, mem_Icc] at hx hnx
      by_contra hnz
      have hlv := TH.live_slope hnz
      unfold TH.live at hlv
      omega
    · refine sum_eq_zero fun x hx => ?_
      simp only [mem_Ioc] at hx
      by_contra hnz
      have hlv := TH.live_slope hnz
      unfold TH.live at hlv
      have hjle : j + 1 ≤ 2 ^ n - 1 := by omega
      have : (j + 1) * w05 n ≤ (2 ^ n - 1) * w05 n := Nat.mul_le_mul_right _ hjle
      omega

lemma tents05_meet {n s₀ : ℕ} (hn : 10 ≤ n) (hs₀ : s₀ ≤ 2 ^ (18 * n))
    {b c : TH.Addr} (hb : b ∈ allAddr05 n) (hc : c ∈ allAddr05 n)
    {x : ℕ} (hxb : TH.live (tents05 n s₀ b) x) (hxc : TH.live (tents05 n s₀ c) (N05 n - x)) :
    b.1 = c.1 ∧ b.2 ≠ c.2 := by
  have hb_blk := tents05_block hn hs₀ hb
  have hc_blk := tents05_block hn hs₀ hc
  have hN : 2 ^ n * w05 n = N05 n := by
    unfold w05 N05; rw [← pow_add]; congr 1; omega
  have hpow : 4 ≤ 2 ^ n := Nat.le_trans (by decide : 4 ≤ 2 ^ 10)
    (Nat.pow_le_pow_right (by decide) hn)
  have hsubN : (2 ^ n - 1) * w05 n + w05 n = N05 n := by
    rw [← hN, Nat.sub_mul, one_mul, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  unfold TH.live at hxb hxc
  have h1 : posShift n s₀ b.1 + 4 * wid n b.1.1 ≤ w05 n := by
    have := slot05_limits (mem_product.mp hb).1
    have := span_le_half_w hn
    have h2le : 2 ^ (18 * n) + 2 ^ (18 * n) ≤ w05 n := by
      unfold w05
      rw [show 2 ^ (18 * n) + 2 ^ (18 * n) = 2 ^ (18 * n + 1) by rw [pow_succ]; ring]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    unfold posShift; omega
  have h2 : posShift n s₀ c.1 + 4 * wid n c.1.1 ≤ w05 n := by
    have := slot05_limits (mem_product.mp hc).1
    have := span_le_half_w hn
    have h2le : 2 ^ (18 * n) + 2 ^ (18 * n) ≤ w05 n := by
      unfold w05
      rw [show 2 ^ (18 * n) + 2 ^ (18 * n) = 2 ^ (18 * n + 1) by rw [pow_succ]; ring]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    unfold posShift; omega
  cases hbf : b.2 <;> cases hcf : c.2
  · obtain ⟨_, hbr⟩ := hb_blk.1 hbf
    obtain ⟨_, hcr⟩ := hc_blk.1 hcf
    have : 2 * w05 n < N05 n := by nlinarith
    omega
  · refine ⟨slot05_sep s₀ (mem_product.mp hb).1 (mem_product.mp hc).1 ?_, by simp⟩
    simp only [tents05, hbf, hcf, Bool.false_eq_true, ↓reduceIte] at hxb hxc
    omega
  · refine ⟨slot05_sep s₀ (mem_product.mp hb).1 (mem_product.mp hc).1 ?_, by simp⟩
    simp only [tents05, hbf, hcf, Bool.false_eq_true, ↓reduceIte] at hxb hxc
    omega
  · obtain ⟨hbl, _⟩ := hb_blk.2 hbf
    obtain ⟨hcl, _⟩ := hc_blk.2 hcf
    have : 2 * w05 n < N05 n := by nlinarith
    omega

lemma profile_peak {n s₀ : ℕ} (hn : 10 ≤ n) (hs₀ : s₀ ≤ 2 ^ (18 * n)) :
    (1 / 4 : ℝ) * (N05 n : ℝ) * (n : ℝ) ^ 3 ≤ S05 (N05 n) (profile n s₀) := by
  have L := tents05_layout hn hs₀
  rw [S05_eq_TH_S]
  unfold TH.S
  rw [min_self]
  have hrew : (∑ i ∈ Icc 1 (N05 n),
      profile n s₀ i * ∑ j ∈ Icc 1 (min (N05 n) (N05 n - i)), profile n s₀ j) =
      ∑ i ∈ Icc 1 (N05 n), profile n s₀ i * TH.roof (allAddr05 n) (tents05 n s₀) (N05 n - i) := by
    refine sum_congr rfl fun i _ => ?_
    change profile n s₀ i * ∑ j ∈ Icc 1 (min (N05 n) (N05 n - i)), TH.sheet (allAddr05 n) (tents05 n s₀) j = _
    rw [TH.prefix_sheet L]
  rw [hrew]
  have hterm : ∀ x ∈ Icc 1 (N05 n),
      profile n s₀ x * TH.roof (allAddr05 n) (tents05 n s₀) (N05 n - x) =
      ∑ b ∈ allAddr05 n, TH.slope (tents05 n s₀ b) x *
        TH.ht (tents05 n s₀ (b.1, !b.2)) (N05 n - x) := by
    intro x _
    unfold profile TH.sheet TH.roof
    rw [sum_mul]
    refine sum_congr rfl fun b hb => ?_
    rw [mul_sum]
    by_cases hsb : TH.slope (tents05 n s₀ b) x = 0
    · simp [hsb]
    · have hxb := TH.live_slope hsb
      have hm : (b.1, !b.2) ∈ allAddr05 n := mem_product.mpr ⟨(mem_product.mp hb).1, mem_univ _⟩
      refine Finset.sum_eq_single (b.1, !b.2) ?_ (fun h => (h hm).elim)
      intro c hc hne
      by_cases hht : TH.ht (tents05 n s₀ c) (N05 n - x) = 0
      · simp [hht]
      · exfalso
        have hxc := TH.live_ht hht
        obtain ⟨h1, h2⟩ := tents05_meet hn hs₀ hb hc hxb hxc
        apply hne
        cases c with
        | mk c1 c2 =>
          dsimp at h1 h2
          subst h1
          cases hbf : b.2 <;> cases hcf : c2 <;> simp_all
  rw [sum_congr rfl hterm, sum_comm]
  have hpairs : ∀ b ∈ allAddr05 n,
      (amp05 n b.1.1) ^ 2 * ((wid n b.1.1 : ℝ) ^ 2 / 4) ≤
      ∑ x ∈ Icc 1 (N05 n), TH.slope (tents05 n s₀ b) x *
        TH.ht (tents05 n s₀ (b.1, !b.2)) (N05 n - x) := by
    intro b hb
    set p := tents05 n s₀ b
    set q := tents05 n s₀ (b.1, !b.2)
    have hp_box := L.box b hb
    have hq_box := L.box (b.1, !b.2) (mem_product.mpr ⟨(mem_product.mp hb).1, mem_univ _⟩)
    have hN : 2 ^ n * w05 n = N05 n := by
      unfold w05 N05; rw [← pow_add]; congr 1; omega
    have hpos_le : posShift n s₀ b.1 + 4 * wid n b.1.1 ≤ N05 n := by
      have := slot05_limits (mem_product.mp hb).1
      have := span_le_half_w hn
      have h2le : 2 ^ (18 * n) + 2 ^ (18 * n) ≤ w05 n := by
        unfold w05
        rw [show 2 ^ (18 * n) + 2 ^ (18 * n) = 2 ^ (18 * n + 1) by rw [pow_succ]; ring]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 4 ≤ 2 ^ n := Nat.le_trans (by decide : 4 ≤ 2 ^ 10)
        (Nat.pow_le_pow_right (by decide) hn)
      unfold posShift; nlinarith
    have hpair_eq : p.c + q.c = N05 n + p.w ∧ q.w = p.w ∧ q.a = p.a := by
      dsimp [p, q, tents05]
      cases b.2 <;> simp <;> omega
    have hw2 : 2 ≤ p.w := by
      dsimp [p, tents05, wid]
      exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hpw_le : p.w ≤ p.c := hp_box.1
    have hpc_le : p.c + p.w ≤ N05 n := hp_box.2
    -- Every term x in Icc 1 (N05 n) is nonnegative, and on rising slope x ∈ Ioc (p.c - p.w) p.c it gives exact value!
    have hnn : ∀ x ∈ Icc 1 (N05 n), 0 ≤ TH.slope p x * TH.ht q (N05 n - x) := by
      intro x hx
      by_cases hzero : TH.slope p x = 0 ∨ TH.ht q (N05 n - x) = 0
      · rcases hzero with h1 | h2
        · simp [h1]
        · simp [h2]
      · push Not at hzero
        have hlv1 := TH.live_slope hzero.1
        have hlv2 := TH.live_ht hzero.2
        unfold TH.live at hlv1 hlv2
        have hxle : x ≤ p.c := by omega
        have hup := TH.slope_up (mem_Icc.mp hx).1 hlv1.1 hxle
        rw [hup]
        exact mul_nonneg (amp05_nonneg _ _)
          (mul_nonneg (amp05_nonneg _ _) (Nat.cast_nonneg _))
    -- Restrict to rising half x ∈ Icc (p.c - p.w + 1) p.c
    have hsub : Icc (p.c - p.w + 1) p.c ⊆ Icc 1 (N05 n) := by
      intro x hx; simp only [mem_Icc] at hx ⊢; omega
    calc
      (amp05 n b.1.1) ^ 2 * ((wid n b.1.1 : ℝ) ^ 2 / 4)
        = p.a ^ 2 * ((p.w : ℝ) ^ 2 / 4) := rfl
      _ ≤ ∑ x ∈ Icc (p.c - p.w + 1) p.c, TH.slope p x * TH.ht q (N05 n - x) := by
          have hval : ∀ x ∈ Icc (p.c - p.w + 1) p.c,
              TH.slope p x * TH.ht q (N05 n - x) = p.a ^ 2 * ((p.c - x : ℕ) : ℝ) := by
            intro x hx
            simp only [mem_Icc] at hx
            have hup : TH.slope p x = p.a := TH.slope_up (by omega) (by omega) hx.2
            have hle_q : N05 n - x ≤ q.c := by omega
            have hdist : q.w - Nat.dist q.c (N05 n - x) = p.c - x := by
              rw [Nat.dist_eq_sub_of_le_right hle_q]; omega
            rw [hup, TH.ht, hdist, hpair_eq.2.2]; ring
          rw [sum_congr rfl hval, ← mul_sum]
          have hbij : (∑ x ∈ Icc (p.c - p.w + 1) p.c, ((p.c - x : ℕ) : ℝ)) =
              ∑ k ∈ range p.w, (k : ℝ) := by
            refine sum_bij (fun x _ => p.c - x) ?_ ?_ ?_ ?_
            · intro x hx; simp only [mem_Icc, mem_range] at hx ⊢; omega
            · intro x₁ hx₁ x₂ hx₂ heq; simp only [mem_Icc] at hx₁ hx₂; omega
            · intro k hk; simp only [mem_range] at hk
              exact ⟨p.c - k, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro x _; rfl
          rw [hbij]
          have hsum_k : (p.w : ℝ) ^ 2 / 4 ≤ ∑ k ∈ range p.w, (k : ℝ) := by
            have hnat : (∑ k ∈ range p.w, k) * 2 = p.w * (p.w - 1) :=
              Finset.sum_range_id_mul_two p.w
            have hid : (∑ k ∈ range p.w, (k : ℝ)) * 2 = (p.w : ℝ) * ((p.w : ℝ) - 1) := by
              have hcast := congrArg (Nat.cast (R := ℝ)) hnat
              rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p.w)] at hcast
              simpa using hcast
            have hw2R : (2 : ℝ) ≤ (p.w : ℝ) := by exact_mod_cast hw2
            nlinarith
          exact mul_le_mul_of_nonneg_left hsum_k (sq_nonneg _)
      _ ≤ ∑ x ∈ Icc 1 (N05 n), TH.slope p x * TH.ht q (N05 n - x) :=
          sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hnn x hx
  calc
    (1 / 4 : ℝ) * (N05 n : ℝ) * (n : ℝ) ^ 3
      ≤ ∑ b ∈ allAddr05 n, (amp05 n b.1.1) ^ 2 * ((wid n b.1.1 : ℝ) ^ 2 / 4) := by
        rw [addr05_sum n (fun i => (amp05 n i) ^ 2 * ((wid n i : ℝ) ^ 2 / 4))]
        have heq : (∑ i ∈ range n, 2 * (rep n i : ℝ) *
            ((amp05 n i) ^ 2 * ((wid n i : ℝ) ^ 2 / 4))) =
            ∑ i ∈ range n, (1 / 2 : ℝ) * (N05 n : ℝ) * (n : ℝ) ^ 2 := by
          refine sum_congr rfl fun i hi => ?_
          have hp : (rep n i : ℝ) * (wid n i : ℝ) = (per n : ℝ) := by
            exact_mod_cast per_eq (mem_range.mp hi)
          have hPN : (per n : ℝ) * (2 : ℝ) ^ (3 * n) = (N05 n : ℝ) := by
            unfold per N05; push_cast; rw [← pow_add]; congr 1; omega
          have ha := amp05_sq_mul_wid n i
          calc
            2 * (rep n i : ℝ) * ((amp05 n i) ^ 2 * ((wid n i : ℝ) ^ 2 / 4))
              = (1 / 2 : ℝ) * ((rep n i : ℝ) * (wid n i : ℝ)) *
                ((amp05 n i) ^ 2 * (wid n i : ℝ)) := by ring
            _ = (1 / 2 : ℝ) * (per n : ℝ) * ((n : ℝ) ^ 2 * (2 : ℝ) ^ (3 * n)) := by rw [hp, ha]
            _ = (1 / 2 : ℝ) * ((per n : ℝ) * (2 : ℝ) ^ (3 * n)) * (n : ℝ) ^ 2 := by ring
            _ = (1 / 2 : ℝ) * (N05 n : ℝ) * (n : ℝ) ^ 2 := by rw [hPN]
        rw [heq, sum_const, card_range, nsmul_eq_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) (N05 n), pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]
    _ ≤ ∑ b ∈ allAddr05 n, ∑ x ∈ Icc 1 (N05 n), TH.slope (tents05 n s₀ b) x *
        TH.ht (tents05 n s₀ (b.1, !b.2)) (N05 n - x) := sum_le_sum hpairs

/-- Total number of tents in `allAddr05 n` is at most `4 * 2^(2*n)`. -/
lemma card_allAddr05_le (n : ℕ) : (allAddr05 n).card ≤ 4 * 2 ^ (2 * n) := by
  have h1 : (allAddr05 n).card = 2 * ∑ i ∈ range n, rep n i := by
    rw [allAddr05, card_product, card_univ, Fintype.card_bool, mul_comm, slots05, card_sigma]
    simp [card_range]
  rw [h1]
  have hsum2 : ∀ m : ℕ, ∑ k ∈ range m, 2 ^ k = 2 ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [pow_succ']
      omega
  have h2 : (∑ i ∈ range n, rep n i) ≤ ∑ k ∈ range (2 * n + 1), 2 ^ k := by
    have hmap : ∑ i ∈ range n, rep n i =
        ∑ k ∈ (range n).image (fun i => 2 * n - i), 2 ^ k := by
      rw [sum_image]
      · rfl
      · intro a ha b hb hab
        simp only [mem_coe, mem_range] at ha hb
        dsimp only at hab
        omega
    rw [hmap]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro k hk
    rcases mem_image.mp hk with ⟨i, hi, rfl⟩
    simp only [mem_range] at hi ⊢
    omega
  have h3 := hsum2 (2 * n + 1)
  rw [pow_succ'] at h3
  omega

end X05Tents
