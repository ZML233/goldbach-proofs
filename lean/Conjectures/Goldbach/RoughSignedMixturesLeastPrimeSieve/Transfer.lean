import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Mix

noncomputable section
open Finset
open scoped Classical
namespace QMix
namespace TransferAux

variable {N p k m n : ℕ} {s c : Fin k → ℝ} {C : ℝ}

private lemma epos (g : Good N) : 0 < E N := by
  have ha : 0 < A N := zero_lt_one.trans_le g.A1
  have hl := g.logpos
  unfold E
  positivity

private lemma weights (g : Good N) (hE : E N ≤ 1) (m : ℕ) :
    1 ≤ W N m ∧ (m.divisors.card:ℝ)^2 * E N ≤ 32 * W N m ∧
    (m.divisors.card:ℝ)^2 * E N ≤ 32 * ((1 + E N) * W N m - 1) := by
  let b := max ((m.divisors.card:ℝ) - 4) 0
  have hb : (m.divisors.card:ℝ) - 4 ≤ b := le_max_left _ _
  have ht : (m.divisors.card:ℝ)^2 ≤ 32 * (1 + b^2) := by
    have hsq : (m.divisors.card:ℝ)^2 ≤ (b + 4)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [sq_nonneg (b - 4)]
  have he := epos g
  have hw : W N m = 1 + b^2 * E N := by unfold W E; rw [mul_div_assoc]
  have hx := mul_le_mul_of_nonneg_right ht he.le
  have hn := mul_nonneg (sq_nonneg b) he.le
  rw [hw]
  refine ⟨by linarith, by linarith, ?_⟩
  linarith [mul_nonneg he.le hn]

private lemma complete {x y a w z : ℝ} (hw : 0 < w) (ha : 0 < a*w-1)
    (h : a*(x-y)^2 ≤ (a*w-1)*z) : x^2/w ≤ a*y^2 + z := by
  apply (div_le_iff₀ hw).mpr
  apply le_of_mul_le_mul_left _ ha
  linarith only [sq_nonneg (a*w*y-x), mul_le_mul_of_nonneg_left h hw.le]

private lemma energy (g : Good N) (C : ℝ) :
    (C * A N^3 / L N)^2 = E N * (C^2 * cost N / L N) := by
  unfold E cost
  have hl := g.logpos
  have hs := Real.sq_sqrt hl.le
  have hp := Real.sqrt_pos.mpr hl
  field_simp
  rw [hs]

private lemma comparison (g : Good N) (hE : E N ≤ 1) {x y : ℝ}
    (h : |x-y| ≤ (m.divisors.card:ℝ) * (C * A N^3 / L N)) :
    x^2 / W N m ≤ (1 + E N) * y^2 + 128*C^2 * cost N / L N := by
  obtain ⟨hw,_,hd⟩ := weights g hE m
  have he := epos g
  have hl := g.logpos
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, energy g] at hs
  have hc : 0 ≤ C^2 * cost N / L N := by unfold cost; positivity
  refine complete (zero_lt_one.trans_le hw) (by nlinarith) ?_
  calc
    _ ≤ 4 * (x-y)^2 := by gcongr; linarith
    _ ≤ 4 * ((m.divisors.card:ℝ)^2 * E N) * (C^2 * cost N / L N) := by
      linarith only [hs]
    _ ≤ 4 * (32 * ((1 + E N) * W N m - 1)) * (C^2 * cost N / L N) := by
      gcongr
    _ = _ := by ring

private lemma mix_bound (hf : Fit N p s c) {f : Fin k → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i, |f i| ≤ B) : |∑ i, c i * f i| ≤ B := by
  calc
    _ ≤ ∑ i, |c i * f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |c i| * B := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _ ≤ B := by rw [← sum_mul]; exact mul_le_of_le_one_left hB hf.1

private lemma crude (g : Good N) (hf : Fit N p s c) (n : ℕ) :
    |F N p s c n| ≤ ((n/p).divisors.card:ℝ) := by
  apply mix_bound hf (by positivity)
  intro i
  unfold U
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ (n/p).divisors, (1:ℝ) := by
      refine sum_le_sum fun d _ => ?_
      rw [abs_mul, abs_of_nonneg (le_max_right (s i - Real.log d / L N) 0)]
      have hμ : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      refine (mul_le_of_le_one_left (le_max_right _ _) hμ).trans (max_le ?_ zero_le_one)
      exact (sub_le_self _ (div_nonneg (Real.log_natCast_nonneg d) g.logpos.le)).trans
        ((hf.2 i).le g)
    _ = _ := by simp

private lemma small (g : Good N) (hE : E N ≤ 1) (hf : Fit N p s c) (n : ℕ) :
    F N p s c n ^ 2 / W N (n/p) ≤ 128 * L N := by
  have he := epos g
  have hl := g.logpos
  have hle : 1 ≤ E N * L N := by
    rw [E, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hl), one_mul]
    exact (Real.sqrt_le_self_iff.mpr (Or.inr g.one)).trans
      (le_mul_of_one_le_left hl.le (one_le_pow₀ g.A1))
  obtain ⟨hw,ht,_⟩ := weights g hE (n/p)
  have hs := pow_le_pow_left₀ (abs_nonneg _) (crude g hf n) 2
  rw [sq_abs] at hs
  apply (div_le_iff₀ (zero_lt_one.trans_le hw)).mpr
  calc
    _ ≤ ((n/p).divisors.card:ℝ)^2 := hs
    _ ≤ ((n/p).divisors.card:ℝ)^2 * (E N * L N) :=
      le_mul_of_one_le_right (sq_nonneg _) hle
    _ ≤ 128 * L N * W N (n/p) := by
      linarith only [mul_le_mul_of_nonneg_right ht hl.le,
        mul_nonneg hl.le (zero_le_one.trans hw)]

private lemma approx_sq (g : Good N) (hE : E N ≤ 1) (hC : 1 ≤ C) (hu : Uok N C)
    (hp : p ∈ P N) (hf : Fit N p s c) (hn : n ∈ I N p) :
    F N p s c n ^ 2 / W N (n/p) ≤ (1+E N) * V N p s c n ^ 2 +
      128*C^2 * cost N / L N := by
  apply comparison (C := C) g hE
  rw [F, V, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  have ha := g.A1
  have hl := g.logpos
  exact mix_bound hf (by positivity) (fun i => hu p n (s i) hp hn (hf.2 i))

private def term (N p : ℕ) (s c : Fin k → ℝ) (r : ℕ) :=
  ArithmeticFunction.vonMangoldt r * (V N p s c (N-r))^2

private lemma tnon (N p : ℕ) (s c : Fin k → ℝ) (r : ℕ) : 0 ≤ term N p s c r :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)

private lemma reflect_sum (N p : ℕ) (s c : Fin k → ℝ) :
    ∑ n ∈ I N p, term N p s c (N-n) ≤ Model N p s c := by
  have hb (n : ℕ) (hn : n ∈ I N p) : n < N := (mem_Ico.mp (mem_filter.mp hn).1).2
  have hi : Set.InjOn (fun n : ℕ => N-n) (I N p : Set ℕ) := by
    intro a ha b hb' hab
    have := hb a ha
    have := hb b hb'
    dsimp at hab
    omega
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg
  · intro r hr
    obtain ⟨n,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
  · exact fun r _ _ => tnon N p s c r

private lemma long_term (g : Good N) (hH : 0 < H N) (s c : Fin k → ℝ)
    (hn : n ∈ I N p) (h : ¬ ((N-n:ℕ):ℝ) ≤ (N:ℝ) / L N^8) :
    (1 + E N) * V N p s c n ^ 2 ≤ (1 + E N) / H N * term N p s c (N-n) := by
  have hr := (mem_filter.mp hn).2.2.2.2.2
  have hnN := (mem_Ico.mp (mem_filter.mp hn).1).2
  have hl := g.logpos
  have hN : (0:ℝ) < N := by exact_mod_cast g.pos
  have hlog : H N ≤ Real.log ↑(N-n) := by
    have hlt := Real.log_le_log (by positivity : 0 < (N:ℝ) / L N^8) (le_of_not_ge h)
    rw [Real.log_div hN.ne' (by positivity), Real.log_pow] at hlt
    norm_num at hlt
    exact sub_le_iff_le_add.mpr hlt
  have he := epos g
  rw [term, ArithmeticFunction.vonMangoldt_apply_prime hr, Nat.sub_sub_self hnN.le]
  calc
    _ = (1 + E N) / H N * (H N * V N p s c n ^ 2) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hH.ne']
    _ ≤ _ := by gcongr

end TransferAux
open TransferAux

theorem transfer {N p k : ℕ} {s c : Fin k → ℝ} {C : ℝ} (g : Good N)
    (hC : 1 ≤ C) (hu : Uok N C) (hE : E N ≤ 1) (hH : 0 < H N)
    (hp : p ∈ P N) (hf : Fit N p s c) :
    Actual N p s c ≤ (1 + E N) / H N * Model N p s c +
      ((I N p).card:ℝ) * (128*C^2 * cost N / L N) + ((short N p).card:ℝ) * (128 * L N) := by
  have he := epos g
  have hl := g.logpos
  have hc : 0 ≤ 128*C^2 * cost N / L N := by unfold cost; positivity
  calc
    _ ≤ ∑ n ∈ I N p, ((1 + E N) / H N * term N p s c (N-n) +
          128*C^2 * cost N / L N +
          (if ((N-n:ℕ):ℝ) ≤ (N:ℝ) / L N^8 then 128 * L N else 0)) := by
        refine sum_le_sum fun n hn => ?_
        split_ifs with h
        · have ht := tnon N p s c (N-n)
          exact (small g hE hf n).trans (le_add_of_nonneg_left (by positivity))
        · rw [add_zero]
          exact (approx_sq g hE hC hu hp hf hn).trans
            (add_le_add_left (long_term g hH s c hn h) _)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter,
        sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      unfold short
      gcongr
      exact reflect_sum N p s c

end QMix
