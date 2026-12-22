import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Coeff
import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Gram

noncomputable section
open Finset Filter
open scoped Classical
namespace QMix


open SelTr (S Z)
variable {N p : ℕ} {C B s t : ℝ}

theorem slow (N : ℕ) : S 1 ≤ S N := by
  have hc : 0 ≤ 2 * SelTr.C := by simpa [SelTr.S] using (SelTr.sPos 1).le
  unfold SelTr.S
  simp only [Nat.primeFactors_one,filter_empty,prod_empty,mul_one]
  apply le_mul_of_one_le_right hc
  refine one_le_prod₀ ?_
  intro q hq
  have h : (2:ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2
  exact (one_le_div (by linarith)).mpr (by linarith)

def Jpair (N p : ℕ) (s t : ℝ) :=
    ((N:ℝ) / (p.totient:ℝ)) *
      (∑ d ∈ SelTr.D (N*p) (rad N s), ∑ e ∈ SelTr.D (N*p) (rad N t),
        coeff N p s d * coeff N p t e / ((Nat.lcm d e).totient:ℝ))

def MainPair (N p : ℕ) (s t : ℝ) :=
  ∑ r ∈ range (N+1), ArithmeticFunction.vonMangoldt r * G N p s (N-r) * G N p t (N-r)

def Err (N : ℕ) := A N^3 / Real.sqrt (L N)
def Match (N p : ℕ) (s t B : ℝ) :=
  |MainPair N p s t - Y N * L N / ((p:ℝ)-2) * min s t| ≤
      Y N * L N / ((p:ℝ)-2) * (B * Err N)

theorem ypositive (g : Good N) : 0 < Y N := by
  have := SelTr.sPos N
  have := g.logpos
  have := g.pos
  unfold Y
  positivity

theorem ppm (hp : p ∈ P N) : 0 < (p:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (PP hp).1)

theorem jpair_eq (g : Good N) (hp : p ∈ P N) :
    Jpair N p s t = Y N * L N / ((p:ℝ)-2) *
      (S (N*p) * Z (N*p) (rad N (min s t)) / L N) := by
  have hp' := (PP hp).2.2.1
  have hgram := gram (N*p) (rad N s) (rad N t) (Nat.mul_pos g.pos hp'.pos) (g.even.mul_right p)
  rw [rad_min g] at hgram
  let x := S (N*p) / L N
  have hsc : Jpair N p s t = ((N:ℝ) / (p.totient:ℝ)) * (x^2 *
      (∑ d ∈ SelTr.D (N*p) (rad N s), ∑ e ∈ SelTr.D (N*p) (rad N t),
        raw (N*p) (rad N s) d * raw (N*p) (rad N t) e / ((Nat.lcm d e).totient:ℝ))) := by
    unfold Jpair
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    unfold coeff x
    ring
  rw [hsc,hgram, Nat.totient_prime hp',Nat.cast_sub hp'.one_le,Nat.cast_one]
  have h2 := ppm hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have hl := g.logpos
  unfold x Y
  rw [S_prime N p g.pos hp]
  field_simp

theorem jpair_err (g : Good N) (hz : Zok N C) (hp : p ∈ P N) (hs : adm N p s) (ht : adm N p t) :
    |Jpair N p s t - Y N * L N / ((p:ℝ)-2) * min s t| ≤
      Y N * L N / ((p:ℝ)-2) * (C * A N^3 / L N) := by
  have h := zsize hp (d:=1) (by decide) g.pos
  rw [mul_one] at h
  have hz' := hz _ 1 (min s t) h.1 h.2 (g.even.mul_right p) Nat.one_pos
    ((min_le_left _ _).trans (adm.le g hs))
  rw [Nat.div_one,Nat.cast_one,Real.log_one,zero_div,sub_zero,max_eq_left (le_min hs.1 ht.1)] at hz'
  have hl := g.logpos
  have hy := ypositive g
  have hp' := ppm hp
  rw [jpair_eq g hp,← mul_sub,abs_mul,abs_of_pos (show 0 < Y N * L N / ((p:ℝ)-2) by positivity)]
  exact mul_le_mul_of_nonneg_left hz' (by positivity)
