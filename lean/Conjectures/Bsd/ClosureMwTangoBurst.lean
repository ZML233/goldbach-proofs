import Mathlib
namespace Tango
open Finset
variable {ι : Type}
abbrev Axis (K : Finset ι) := Option (Option (Option K))
abbrev Chip (K : Finset ι) := Option (Axis K × Bool)
variable {K : Finset ι}
def a : Axis K := none
def b : Axis K := some none
def g : Axis K := some (some none)
def c (i : K) : Axis K := some (some (some i))
variable [Fintype ι] [DecidableEq ι]
noncomputable def sign : Bool → ℝ := fun s => if s then 1 else -1
noncomputable def dir : (Chip K) → (Axis K) := fun p => match p with | none => b | some (v, _) => v
noncomputable def side : (Chip K) → Bool := fun p => match p with | none => true | some (_, s) => s
noncomputable def β : ℝ → (Chip K) → ℝ := fun d p => match p with
  | none => 4 * d
  | some (v, _) => match v with
    | none => 1
    | some none => 1
    | some (some none) => d
    | some (some (some _)) => 1
noncomputable def mass : (ι → ℝ) → ℝ := fun z => ∑ i, z i ^ 2
noncomputable def unit (n : ι) : ι → ℝ := Pi.single n 1
noncomputable def locus (n : ι) (δ : ℝ) : (Chip K) → ι → ℝ := fun p => match p with
  | none => unit n
  | some (v, s) => match v with
    | none => Pi.single n (1 + sign s * δ)
    | some none => Pi.single n (1 - sign s * δ)
    | some (some none) => Pi.single n (-sign s)
    | some (some (some i)) => Pi.single i.val (-sign s * δ) + unit n
noncomputable def gram : (Axis K) → (Axis K) → ℝ := fun v w => match v, w with
  | none, none => (K.card : ℝ) * ((K.card : ℝ) + 2)
  | some none, some none => 3
  | none, some none => (K.card : ℝ)
  | some none, none => (K.card : ℝ)
  | none, some (some none) => (K.card : ℝ) * ((K.card : ℝ) + 3)
  | some (some none), none => (K.card : ℝ) * ((K.card : ℝ) + 3)
  | some none, some (some none) => (K.card : ℝ) + 3
  | some (some none), some none => (K.card : ℝ) + 3
  | some (some none), some (some none) => ((K.card : ℝ) + 1) * ((K.card : ℝ) + 3)
  | some (some (some i)), some (some (some j)) => if i = j then 4 else 0
  | _, _ => 0
noncomputable def force : (ι → ℝ) → (Axis K) → ℝ := fun z v => match v with
  | none => (K.card : ℝ) * ((K.card : ℝ) + 2 + mass z)
  | some none => (K.card : ℝ) + 3 * mass z
  | some (some none) => ((K.card : ℝ) + 3) * ((K.card : ℝ) + mass z)
  | some (some (some i)) => 4 * z i.val
noncomputable def br {X : Type} [PseudoMetricSpace X] : X → X → X → ℝ := fun y x z => (dist y x ^ 2 + dist y z ^ 2 - dist x z ^ 2) / 2

end Tango

namespace Tango
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι} {n : ι} {δ C τ : ℝ}
lemma ms (n : ι) (x : ℝ) : mass (Pi.single n x : ι → ℝ) = x ^ 2 := by
  simp [mass, Pi.single_apply, ite_pow]
lemma mu (n : ι) : mass (unit n) = 1 := by simp [unit, ms]
lemma negm (z : ι → ℝ) : mass (-z) = mass z := by simp [mass]
lemma ds (n : ι) (x : ℝ) (z : ι → ℝ) :
    mass (Pi.single n x - z) = x^2 + mass z - 2*x*z n := by
  simp only [mass, Pi.sub_apply, sub_sq, sum_add_distrib, sum_sub_distrib]
  rw [show (∑ i, (Pi.single n x : ι → ℝ) i ^ 2) = x^2 from ms n x,
    sum_eq_single_of_mem n (mem_univ _)
      (f := fun i => 2 * (Pi.single n x : ι → ℝ) i * z i)
      (by intro i _ hi; simp [Pi.single_eq_of_ne hi])]
  simp; ring
lemma dx (i : ι) (x : ℝ) (n : ι) (z : ι → ℝ) :
    mass (Pi.single i x + unit n - z) =
      x^2 + mass (unit n - z) - 2*x*(z i - unit n i) := by
  rw [show Pi.single i x + unit n - z = Pi.single i x - (z - unit n) by abel,
      ds, ← neg_sub (unit n) z, negm]
  simp
lemma mx (hn : n ∉ K) (i : K) (x : ℝ) :
    mass (Pi.single i.val x + unit n) = x ^ 2 + 1 := by
  have e : i.val ≠ n := fun he => hn (he ▸ i.property)
  simpa [unit, mu, Pi.single_eq_of_ne e, ms] using dx i.val x n 0
lemma massdiff (x y : ι → ℝ) : mass (x-y) ≤ 2 * (mass x + mass y) := by
  simp only [mass, Pi.sub_apply, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + y i)]
lemma bounds (hn : n ∉ K) (hd : 0 < δ) (hd' : δ ≤ 1/4) (p : Chip K) :
    1/2 ≤ mass (locus n δ p) ∧ mass (locus n δ p) ≤ 2 := by
  rcases p with _|⟨(_|(_|(_|i))),(_|_)⟩ <;>
    simp [locus,sign,mu,ms,mx hn] <;> constructor <;>
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd')]
lemma beta_pos (hd : 0 < δ) (p : Chip K) : 0 < β δ p := by
  rcases p with _|⟨(_|(_|(_|i))),s⟩ <;> simp [β,hd]
lemma beta_sum (δ : ℝ) : (∑ p : Chip K, β δ p) = 4 + 2*K.card + 6*δ := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [Axis,Fintype.sum_option,Fintype.sum_bool,β]
  ring
end Tango

namespace Tango
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι} {n : ι} {δ C τ : ℝ}
lemma force_exp (z : ι → ℝ) (v : Axis K) :
    force z v = gram v a + mass z * gram v b + ∑ i : K, z i * gram v (c i) := by
  rcases v with _|(_|(_|i)) <;> simp [force, gram, a, b, c, mul_ite] <;> ring
lemma gg (v : Axis K) : gram v g = gram v a + gram v b := by
  rcases v with _|(_|(_|i)) <;> simp [gram, a, b, g] <;> ring
lemma signed (δ : ℝ) (f : Axis K → ℝ) :
    (∑ p : Chip K, β δ p * sign (side p) * f (dir p)) = 4 * δ * f b := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [Fintype.sum_bool, β, sign, side, dir]
lemma moment (hn : n ∉ K) (δ : ℝ) (f : Axis K → ℝ) (z : ι → ℝ) :
    (∑ p : Chip K, β δ p * mass (locus n δ p - z) * sign (side p) * f (dir p)) =
      4 * δ * (f a + mass z * f b + z n * (f g - f a - f b) + ∑ i : K, z i * f (c i)) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Axis, Fintype.sum_option, Fintype.sum_bool, β, sign, side, dir, locus, dx,
    Bool.false_eq_true, ↓reduceIte]
  have hz (i : K) : unit n i.val = 0 := Pi.single_eq_of_ne
    (show i.val ≠ n from fun h => hn (h ▸ i.property)) _
  simp only [hz]
  simp only [unit, ds, a, b, c, g, ← add_assoc]
  rw [mul_add (4*δ), mul_sum]
  congr 1
  · ring
  apply sum_congr rfl
  intro i _
  ring
lemma zero (hn : n ∉ K) (δ : ℝ) :
    (∑ p : Chip K, β δ p * sign (side p) * force (locus n δ p) (dir p)) = 0 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have hz (i : K) : unit n i.val = 0 := Pi.single_eq_of_ne
    (show i.val ≠ n from fun h => hn (h ▸ i.property)) _
  simp [Axis,Fintype.sum_option,Fintype.sum_bool,β,dir,side,sign,force,locus,b,ms,mu,hz]
  ring
end Tango

namespace Tango
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι} {n : ι} {δ C τ : ℝ}
lemma gram_cancel (hn : n ∉ K) (δ : ℝ) :
    (∑ p : Chip K, ∑ q : Chip K, β δ p * β δ q * mass (locus n δ p - locus n δ q) *
       sign (side p) * sign (side q) * gram (dir p) (dir q)) = 0 := by
  calc
    _ = ∑ p : Chip K, 4*δ * (β δ p * sign (side p) * force (locus n δ p) (dir p)) := by
      apply sum_congr rfl
      intro p _
      have eq := moment hn δ (gram (dir p)) (locus n δ p)
      rw [gg, add_sub_cancel_left, sub_self, mul_zero, add_zero, ← force_exp] at eq
      rw [mul_left_comm, ← eq, mul_sum]
      apply sum_congr rfl
      intro q _
      rw [show mass (locus n δ p - locus n δ q) = mass (locus n δ q - locus n δ p) by
        rw [← neg_sub (locus n δ q) _, negm]]
      ring
    _ = 0 := by rw [← mul_sum, zero hn, mul_zero]

lemma push (hn : n ∉ K) (hd : 0 < δ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (L : Axis K → Bool → ℝ) (h : ∀ v, L v true + L v false ≤ 0) :
    (∑ p : Chip K, β δ p * (A * mass (locus n δ p) + B) * L (dir p) (side p)) ≤
        4 * δ * (A * L a true + B * L b true) := by
  let f (v : Axis K) := L v true
  have m := moment hn δ f 0
  simp only [sub_zero, show mass (0 : ι → ℝ) = 0 by simp [mass], Pi.zero_apply, zero_mul,
    sum_const_zero, add_zero] at m
  calc
    _ ≤ ∑ p : Chip K, (A * (β δ p * mass (locus n δ p) * sign (side p) * f (dir p)) +
           B * (β δ p * sign (side p) * f (dir p))) := by
      apply sum_le_sum
      intro p _
      have hL : L (dir p) (side p) ≤ sign (side p) * f (dir p) := by
        cases side p <;> simp [sign,f] <;> linarith [h (dir p)]
      have hb := (beta_pos hd p).le
      have hm : 0 ≤ mass (locus n δ p) := by unfold mass; positivity
      convert mul_le_mul_of_nonneg_left hL
        (show 0 ≤ β δ p * (A * mass (locus n δ p) + B) by positivity) using 1
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, m, signed]
      dsimp [f]
      ring

lemma tail (hn : n ∉ K) (δ : ℝ) (p : Chip K) :
    mass (locus n δ p - unit n) - (if p = some (g,true) then 4 else 0) ∈
        Set.Icc 0 (δ ^ 2) := by
  rcases p with _|⟨(_|(_|(_|i))),(_|_)⟩ <;>
    simp [Set.mem_Icc, g, locus, sign, unit, ds, ms, show mass (0 : ι → ℝ) = 0 by simp [mass],
      sq_nonneg]
  all_goals constructor <;> nlinarith [sq_nonneg δ]

lemma pull (hn : n ∉ K) (hd : 0 < δ) (D : ℝ) (hD : 0 ≤ D)
    (L : Axis K → Bool → ℝ) (h : ∀ v s, -D ≤ L v s) :
    4 * δ * L g true - (∑ p : Chip K, β δ p) * δ ^ 2 * D ≤
      ∑ p : Chip K, β δ p * mass (locus n δ p - unit n) * L (dir p) (side p) := by
  have key : (4 * δ * L g true) = ∑ p : Chip K, β δ p *
      (if p = some (g,true) then 4 else 0) * L (dir p) (side p) := by
    simp [mul_ite, ite_mul, β, g, dir, side, mul_comm]
  rw [key, sum_mul, sum_mul, ← sum_sub_distrib]
  apply sum_le_sum
  intro p _
  obtain ⟨lo,hi⟩ := tail hn δ p
  have h1 := mul_le_mul_of_nonneg_left (h (dir p) (side p)) lo
  have h2 := mul_le_mul_of_nonneg_right hi hD
  linarith only [mul_le_mul_of_nonneg_left h1 (beta_pos hd p).le,
    mul_le_mul_of_nonneg_left h2 (beta_pos hd p).le]
end Tango

namespace Tango
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι} {n : ι} {δ C τ : ℝ}
-- With the extra weight r = δ²τ we have τ³ ≤ r². This simultaneously pays
-- the pairwise errors and the square left after absorbing the linear distance.
lemma error_pay (hd : 0 < δ) (hd' : δ ≤ 1/4) (ht : 0 < τ) (ht' : τ ≤ δ^4)
    (hC : 64 ≤ C)
    {M A B E d r : ℝ} (hm : 4 ≤ M) (hm' : M ≤ C/4) (hr : r = δ^2*τ)
    (ha : 4 ≤ A) (hb : 4 ≤ B) (hab : A+B ≤ 2*C) (he : 0 ≤ E) (hdx : 0 ≤ d) :
    4*δ*τ*(2*C*τ^2*M + r*C*τ^2) + 4*C*τ^3*M^2 + r*M*δ^2*C*τ*E
      + r*(A+B)*E*d - (A*B - 2*δ*(A+B))*d^2 ≤
        4*δ*r * (C^4*δ*τ*(1+E^2)) := by
  have cz : 0 < C := by linarith
  have mz : 0 < M := by linarith
  have rz : 0 < r := by rw [hr]; positivity
  have dz : δ ≤ 1 := by linarith
  have rz' : r ≤ 1 := by
    rw [hr]
    exact mul_le_one₀ (pow_le_one₀ hd.le dz) ht.le (ht'.trans (pow_le_one₀ hd.le dz))
  have ts : τ^3 ≤ r^2 := by
    rw [hr]
    nlinarith only [mul_le_mul_of_nonneg_right ht' (sq_nonneg τ)]
  have h1 : 4*δ*τ*(2*C*τ^2*M + r*C*τ^2) ≤ 12*C^2*r^2 := by
    calc
      _ = 4*C*τ^3 * (δ*(2*M+r)) := by ring
      _ ≤ 4*C*r^2 * (3*C) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left ts (by positivity)) _ (by positivity)
          (by positivity)
        exact (mul_le_of_le_one_left (by positivity) dz).trans (by linarith)
      _ = _ := by ring
  have h2 : 4*C*τ^3*M^2 ≤ 4*C^3*r^2 := by
    have eq := mul_le_mul (mul_le_mul_of_nonneg_left ts (show 0 ≤ 4*C by positivity))
      (pow_le_pow_left₀ mz.le (show M ≤ C by linarith) 2) (sq_nonneg _) (by positivity)
    linarith only [eq]
  have h3 : r*M*δ^2*C*τ*E ≤ C^2*r^2*(1+E^2) := by
    have hi := mul_le_mul (show M ≤ C by linarith)
      (show E ≤ 1+E^2 by nlinarith [sq_nonneg (E-1)]) he cz.le
    calc
      _ = C*r^2*(M*E) := by rw [hr]; ring
      _ ≤ C*r^2*(C*(1+E^2)) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = _ := by ring
  have h4 : r*(A+B)*E*d - (A*B - 2*δ*(A+B))*d^2 ≤ C^2*r^2*E^2 := by
    have hcoef : 1 ≤ A*B - 2*δ*(A+B) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
        mul_le_mul_of_nonneg_right hd' (show 0 ≤ A+B by linarith)]
    linarith only [sq_nonneg (C*r*E-d), mul_le_mul_of_nonneg_right hcoef (sq_nonneg d),
      mul_le_mul_of_nonneg_right hab (show 0 ≤ r*E*d by positivity)]
  have cap : 14*C^2 + 4*C^3 ≤ 4*C^4 := by
    have hlow : 14 + 4*C ≤ 4*C^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hlow (sq_nonneg C)]
  rw [show 4*δ*r * (C^4*δ*τ*(1+E^2)) = 4*C^4*r^2*(1+E^2) by rw [hr]; ring]
  linarith only [h1, h2, h3, h4, sq_nonneg (C*r),
    show 0 ≤ (12*C^2 + 4*C^3) * r^2 * E^2 by positivity,
    mul_le_mul_of_nonneg_right cap (show 0 ≤ r^2*(1+E^2) by positivity)]
end Tango

namespace Tango
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι} {n : ι} {δ C τ : ℝ}
variable {X : Type} [PseudoMetricSpace X] {y : X} (U : Axis K → Bool → X)
noncomputable def fx (p : Chip K) := U (dir p) (side p)

lemma bl (F x : X) : br y F x ≤ dist y F * dist y x := by
  have t := abs_dist_sub_le F x y
  rw [dist_comm F y, dist_comm x y] at t
  unfold br
  nlinarith [sq_abs (dist y F - dist y x), pow_le_pow_left₀ (abs_nonneg _) t 2]
lemma bn (F x : X) : -(dist y F * dist y x) ≤ br y F x := by
  have t := dist_triangle F y x
  rw [dist_comm F y] at t
  unfold br
  nlinarith [pow_le_pow_left₀ dist_nonneg t 2]
lemma bs (F x : X) : br y F x = br y x F := by
  unfold br
  rw [dist_comm F x, add_comm]
lemma pair (hn : n ∉ K) (hd : 0 < δ) (hd' : δ ≤ 1/4) (ht : 0 < τ)
    (hc : 0 ≤ C)
    (hg : ∀ (v : Axis K) (s : Bool) (v' : Axis K) (s' : Bool),
      τ^2 * sign s * sign s' * gram v v' - C * τ^3 ≤ br y (U v s) (U v' s')) :
    -(8*C*τ^3 * (∑ p : Chip K, β δ p)^2) ≤
      ∑ p : Chip K, ∑ q : Chip K, β δ p * β δ q * mass (locus n δ p - locus n δ q) *
        br y (fx U p) (fx U q) := by
  have eq : τ^2 * (∑ p : Chip K, ∑ q : Chip K, β δ p * β δ q *
      mass (locus n δ p - locus n δ q) * sign (side p) * sign (side q) * gram (dir p) (dir q)) -
      8*C*τ^3 * ((∑ p : Chip K, β δ p) * ∑ q : Chip K, β δ q) =
      -(8*C*τ^3 * (∑ p : Chip K, β δ p)^2) := by rw [gram_cancel hn, sq]; ring
  rw [← eq, sum_mul]
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro p _
  apply sum_le_sum
  intro q _
  have hβ := mul_pos (beta_pos hd p) (beta_pos hd q)
  have hM : 0 ≤ mass (locus n δ p - locus n δ q) := by unfold mass; positivity
  have h8 : mass (locus n δ p - locus n δ q) ≤ 8 := by
    linarith only [massdiff (locus n δ p) (locus n δ q), (bounds hn hd hd' p).2,
      (bounds hn hd hd' q).2]
  have h₁ := mul_le_mul_of_nonneg_left (hg (dir p) (side p) (dir q) (side q))
    (mul_nonneg hβ.le hM)
  have h₂ := mul_le_mul_of_nonneg_left h8 (mul_nonneg hβ.le
    (show 0 ≤ C*τ^3 by positivity))
  unfold fx
  linarith only [h₁,h₂]
end Tango

namespace Tango
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι} {n : ι} {δ C τ : ℝ}
lemma omix {D : Type} [Fintype D] (f : Option D → Option D → ℝ)
    (sym : ∀ i, f none (some i) = f (some i) none) (h0 : f none none = 0) :
    (∑ i, ∑ j, f i j) = (∑ i, ∑ j, f (some i) (some j)) + 2 * ∑ i, f (some i) none := by
  simp only [Fintype.sum_option, sym, h0, sum_add_distrib]
  ring

lemma memR (n : ι) (R : Subring ℝ) (hr : δ ∈ R) (p : Chip K) (j : ι) :
    locus n δ p j ∈ R := by
  rcases p with _|⟨(_|(_|(_|i))),(_|_)⟩ <;>
    simp [locus, unit, sign, Pi.single_apply] <;>
    split_ifs <;> (try simp [hr]) <;> first | exact R.add_mem hr R.one_mem |
      exact R.add_mem (R.neg_mem hr) R.one_mem | exact R.add_mem R.one_mem hr |
      exact R.add_mem R.one_mem (R.neg_mem hr) | exact R.sub_mem R.one_mem hr

lemma weights (hn : n ∉ K) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (ht : 0 < τ) (ht' : τ ≤ δ^4) (hc : 64 + 16 * (K.card:ℝ) ≤ C) :
    let M := ∑ p : Chip K, β δ p
    let W := ∑ p : Chip K, β δ p * mass (locus n δ p)
    let A := 2 * (δ^2*τ + M)
    let B := 2 * (δ^2*τ + W)
    4 ≤ M ∧ M ≤ C/4 ∧ 4 ≤ A ∧ 4 ≤ B ∧ A+B ≤ 2*C := by
  intro M W A B
  have r : δ^2*τ ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ hd.le (by linarith)) ht.le
      (ht'.trans (pow_le_one₀ hd.le (by linarith)))
  have pr : 0 ≤ δ^2*τ := by positivity
  have lo : M * (1/2) ≤ W := by
    unfold M W
    rw [sum_mul]
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (bounds hn hd hd' p).1
        (beta_pos hd p).le
  have hi : W ≤ M * 2 := by
    unfold M W
    rw [sum_mul]
    exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (bounds hn hd hd' p).2
        (beta_pos hd p).le
  have ms : M = 4 + 2*K.card + 6*δ := beta_sum _
  dsimp only [A,B]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [Nat.cast_nonneg (α := ℝ) K.card]

lemma payment (hn : n ∉ K) (δ τ C : ℝ) :
    (∑ p : Chip K, β δ p *
      ((K.card + mass (locus n δ p) + τ * sign (side p) * force (locus n δ p) (dir p) + C*τ^2)
        + (K.card + mass (locus n δ p) + C*τ^2))) =
    2 * K.card * (∑ p : Chip K, β δ p) +
      2 * (∑ p : Chip K, β δ p * mass (locus n δ p)) + 2*C*τ^2 * (∑ p : Chip K, β δ p) := by
  conv_rhs => rw [← add_zero (_ + _ + _), ← mul_zero τ, ← zero hn δ]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  ring
end Tango

namespace Tango
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι} {n : ι} {δ C τ : ℝ}
lemma combine (hd : 0 < δ) (hd' : δ ≤ 1/4) (ht : 0 < τ) (ht' : τ ≤ δ^4)
    (hC : 64 ≤ C) (M W A B E d r k H J h X Y Z P L Q R : ℝ)
    (hm : 4 ≤ M) (hm' : M ≤ C/4) (hr : r = δ^2*τ)
    (ha : 4 ≤ A) (hb : 4 ≤ B) (hab : A+B ≤ 2*C) (he : 0 ≤ E) (hdx : 0 ≤ d)
    (hA : A = 2 * (r + M)) (hB : B = 2 * (r + W))
    (old : X - d^2 / 2 ≤ τ * (H-k)) (energy : Y - d^2 / 2 ≤ τ * (J-1))
    (hP : P ≤ E*d) (hL : L ≤ 4*δ*(A*X+B*Y))
    (hQ : -(8*C*τ^3*M^2) ≤ Q) (hR : 4*δ*Z - M*δ^2*(C*τ*E) ≤ R)
    (total : 4*δ*τ*(A*H+B*J) + A*B*d^2 - (r*(A+B)*P + L) + (Q + 2*(r*R))/2 ≤
      4*δ*τ*(r*(h+(k+1+C*τ^2)) + (2*k*M + 2*W + 2*C*τ^2*M))) :
    Z - C^4 * δ * τ * (1+E^2) ≤ τ*(h-(k+1)) := by
  have pay := error_pay hd hd' ht ht' hC hm hm' hr ha hb hab he hdx
  have rz : 0 < r := hr.symm ▸ (show 0 < δ^2*τ by positivity)
  have az : 0 ≤ A := by linarith
  have bz : 0 ≤ B := by linarith
  have aux : 4*δ*τ*(k*A + B) = 4*δ*τ*(k*(2*(r + M)) + 2*(r + W)) := by rw [hA,hB]
  apply le_of_mul_le_mul_left _ (show 0 < 4*δ*r by positivity)
  linarith only [total, pay, aux, hQ, hL,
    mul_le_mul_of_nonneg_left old (show 0 ≤ 4*δ*A by positivity),
    mul_le_mul_of_nonneg_left energy (show 0 ≤ 4*δ*B by positivity),
    mul_le_mul_of_nonneg_left hP (show 0 ≤ r*(A+B) by positivity),
    mul_le_mul_of_nonneg_left hR rz.le]
end Tango

namespace Tango
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι} {n : ι} {δ C τ : ℝ}
-- Put the given test at none, and keep all signed perturbations at some.
-- Choosing m = 4δτ cancels the two linear terms from the price inequalities.
theorem final_step {X : Type} [PseudoMetricSpace X] (y : X) (δ C τ : ℝ) :
  ∀ (Price Energy : X → ℝ → Prop) (Ready : (ι → ℝ) → X → ℝ → Prop)
            (U : (Axis K) → Bool → X)
            (hn : n ∉ K) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (ht : 0 < τ) (ht' : τ ≤ δ ^ 4)
            (hC : 64 + 16 * (K.card : ℝ) ≤ C)
            (length : ∀ (v : (Axis K)) (s : Bool), dist y (U v s) ≤ C * τ)
            (opp : ∀ (x : X) (v : (Axis K)), br y (U v true) x + br y (U v false) x ≤ 0)
            (gramBound : ∀ (v : (Axis K)) (s : Bool) (v' : (Axis K)) (s' : Bool),
              τ ^ 2 * sign s * sign s' * gram v v' - C * τ ^ 3 ≤ br y (U v s) (U v' s'))
            (old : ∀ (x : X) (H : ℝ), Price x H →
              br y (U a true) x - dist y x ^ 2 / 2 ≤ τ * (H - (K.card : ℝ)))
            (energy : ∀ (x : X) (J : ℝ), Energy x J →
              br y (U b true) x - dist y x ^ 2 / 2 ≤ τ * (J - 1))
            (R : Subring ℝ) (hδR : δ ∈ R)
            (chip : ∀ (z : ι → ℝ), (∀ j, z j ∈ R) → mass z ≤ 2 →
              ∀ (v : (Axis K)) (s : Bool), Ready z (U v s)
                ((K.card : ℝ) + mass z + τ * sign s * force z v + C * τ ^ 2))
            (mirror : ∀ (z : ι → ℝ), (∀ j, z j ∈ R) → mass z ≤ 2 →
              Ready z y ((K.card : ℝ) + mass z + C * τ ^ 2))
            (F : X) (h : ℝ) (test : Ready (unit n) F h),
            ((∀ {I : Type} [Fintype I] (w : I → ℝ) (z : I → ι → ℝ) (F' : I → X)
                (hh pp : I → ℝ) (m A B : ℝ),
              (∀ i, Ready (z i) (F' i) (hh i)) → (∀ i, Ready (-(z i)) y (pp i)) →
              (∀ i, 0 ≤ w i) → 0 < m → A = 2 * ∑ i, w i → B = 2 * ∑ i, w i * mass (z i) →
              0 < A → 0 < B →
              ∃ x H J, Price x H ∧ Energy x J ∧
                m * (A * H + B * J) + A * B * dist y x ^ 2
                  - (∑ i, w i * (A * mass (z i) + B) * br y (F' i) x)
                  + ((∑ i, ∑ j, w i * w j * mass (z i - z j) * br y (F' i) (F' j)) / 2)
                  ≤ m * ∑ i, w i * (hh i + pp i)) →
              br y (U g true) F - C ^ 4 * δ * τ * (1 + dist y F ^ 2) ≤ τ * (h - ((K.card : ℝ) + 1))) := by
  classical
  intro Price Energy Ready U hn hd hd' ht ht' hc length opp gramB old energy R hr chip mirror F h test useAll
  have hc' : 64 ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) K.card]
  have cz : 0 ≤ C := by linarith
  let r := δ^2 * τ
  let M := ∑ p : Chip K, β δ p
  let W := ∑ p : Chip K, β δ p * mass (locus n δ p)
  let A := 2 * (r + M)
  let B := 2 * (r + W)
  obtain ⟨hm, hm', ha, hb, hab⟩ := weights hn hd hd' ht ht' hc
  change 4 ≤ A at ha
  change 4 ≤ B at hb
  have az : 0 < A := by linarith
  have bz : 0 < B := by linarith
  have rz : 0 < r := by unfold r; positivity
  let w : Option (Chip K) → ℝ := fun i => i.elim r (β δ)
  let z : Option (Chip K) → ι → ℝ := fun i => i.elim (unit n) (locus n δ)
  let Y : Option (Chip K) → X := fun i => i.elim F (fx U)
  let hh : Option (Chip K) → ℝ := fun i => i.elim h (fun p =>
    K.card + mass (locus n δ p) + τ * sign (side p) * force (locus n δ p) (dir p) + C*τ^2)
  let pp (i : Option (Chip K)) : ℝ := K.card + mass (z i) + C * τ^2
  have read (i) : Ready (z i) (Y i) (hh i) := by
    cases i with
    | none => exact test
    | some p => exact chip _ (memR n R hr p) (bounds hn hd hd' p).2 _ _
  have mir (i) : Ready (-(z i)) y (pp i) := by
    have hi : mass (-z i) ≤ 2 := by
      rw [negm]
      cases i with
      | none => change mass (unit n) ≤ 2; rw [mu]; norm_num
      | some p => exact (bounds hn hd hd' p).2
    have hR (j : ι) : (-z i) j ∈ R := by
      apply R.neg_mem
      cases i with
      | none =>
        change unit n j ∈ R
        simp [unit, Pi.single_apply]
        split <;> simp
      | some p => exact memR n R hr p j
    simpa only [negm, pp] using mirror _ hR hi
  have pos (i) : 0 ≤ w i := by
    cases i with
    | none => exact rz.le
    | some p => exact (beta_pos hd p).le
  have eqA : A = 2 * ∑ i, w i := by rw [Fintype.sum_option]; rfl
  have eqB : B = 2 * ∑ i, w i * mass (z i) := by
    rw [Fintype.sum_option]
    change B = 2 * (r * mass (unit n) + W)
    rw [mu, mul_one]
  obtain ⟨x,H,J,hH,hJ,t⟩ := useAll w z Y hh pp (4*δ*τ) A B read mir pos
    (by positivity) eqA eqB az bz
  have hL := push hn hd A B az.le bz.le (fun v s => br y (U v s) x) (opp x)
  have hQ := pair U hn hd hd' ht cz gramB
  have hR := pull hn hd (C*τ*dist y F) (by positivity)
    (fun v s => br y (U v s) F) (by
      intro v s
      exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (length v s) dist_nonneg))
        (bn _ _))
  let Z (i j : Option (Chip K)) :=
    w i * w j * mass (z i - z j) * br y (Y i) (Y j)
  have sy (p : Chip K) : Z none (some p) = Z (some p) none := by
    unfold Z
    rw [bs, mul_comm (w none), ← neg_sub (z (some p)), negm]
  have hh0 : Z none none = 0 := by simp [Z, mass]
  have mid :
      (∑ i, w i * (A * mass (z i) + B) * br y (Y i) x) =
        r*(A+B)*br y F x + ∑ p : Chip K, β δ p * (A * mass (locus n δ p) + B) *
          br y (fx U p) x := by
    rw [Fintype.sum_option]
    change r * (A * mass (unit n) + B) * br y F x + _ = _
    rw [mu,mul_one]
    rfl
  have total :
      (∑ i, w i * (hh i + pp i)) = r * (h + (K.card+1+C*τ^2)) +
        (2*K.card*M + 2*W + 2*C*τ^2*M) := by
    rw [Fintype.sum_option]
    change r * (h + (K.card + mass (unit n) + C*τ^2)) + _ = _
    rw [mu]
    exact congrArg (_ + ·) (payment hn δ τ C)
  have cross :
      (∑ p : Chip K, Z (some p) none) = r * ∑ p : Chip K, β δ p *
        mass (locus n δ p - unit n) * br y (fx U p) F := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    change β δ p * r * mass (locus n δ p - unit n) * br y (fx U p) F = _
    ring
  rw [total, mid, omix Z sy hh0, cross] at t
  exact combine hd hd' ht ht' hc' M W A B (dist y F) (dist y x) r K.card H J h _ _ _ _ _ _ _
    hm hm' rfl ha hb hab dist_nonneg dist_nonneg rfl rfl (old x H hH) (energy x J hJ)
    (bl F x) hL hQ hR t
end Tango

theorem Conjectures.Bsd.ClosureMwTangoBurst : (by
  classical
  exact
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (K : Finset ι) (n : ι)
        {X : Type} [PseudoMetricSpace X] (y : X) (δ C τ : ℝ),
      let Axis : Type := Option (Option (Option K))
          let a : Axis := none
          let b : Axis := some none
          let g : Axis := some (some none)
          let c : K → Axis := fun i => some (some (some i))
          let Chip : Type := Option (Axis × Bool)
          let sign : Bool → ℝ := fun s => if s then 1 else -1
          let dir : Chip → Axis := fun p => match p with | none => b | some (v, _) => v
          let side : Chip → Bool := fun p => match p with | none => true | some (_, s) => s
          let β : ℝ → Chip → ℝ := fun d p => match p with
            | none => 4 * d
            | some (v, _) => match v with
              | none => 1
              | some none => 1
              | some (some none) => d
              | some (some (some _)) => 1
          let mass : (ι → ℝ) → ℝ := fun z => ∑ i, z i ^ 2
          let unit : ι → ℝ := Pi.single n 1
          let locus : Chip → ι → ℝ := fun p => match p with
            | none => unit
            | some (v, s) => match v with
              | none => Pi.single n (1 + sign s * δ)
              | some none => Pi.single n (1 - sign s * δ)
              | some (some none) => Pi.single n (-sign s)
              | some (some (some i)) => Pi.single i.val (-sign s * δ) + unit
          let gram : Axis → Axis → ℝ := fun v w => match v, w with
            | none, none => (K.card : ℝ) * ((K.card : ℝ) + 2)
            | some none, some none => 3
            | none, some none => (K.card : ℝ)
            | some none, none => (K.card : ℝ)
            | none, some (some none) => (K.card : ℝ) * ((K.card : ℝ) + 3)
            | some (some none), none => (K.card : ℝ) * ((K.card : ℝ) + 3)
            | some none, some (some none) => (K.card : ℝ) + 3
            | some (some none), some none => (K.card : ℝ) + 3
            | some (some none), some (some none) => ((K.card : ℝ) + 1) * ((K.card : ℝ) + 3)
            | some (some (some i)), some (some (some j)) => if i = j then 4 else 0
            | _, _ => 0
          let force : (ι → ℝ) → Axis → ℝ := fun z v => match v with
            | none => (K.card : ℝ) * ((K.card : ℝ) + 2 + mass z)
            | some none => (K.card : ℝ) + 3 * mass z
            | some (some none) => ((K.card : ℝ) + 3) * ((K.card : ℝ) + mass z)
            | some (some (some i)) => 4 * z i.val
          let br : X → X → X → ℝ := fun y x z => (dist y x ^ 2 + dist y z ^ 2 - dist x z ^ 2) / 2
          ∀ (Price Energy : X → ℝ → Prop) (Ready : (ι → ℝ) → X → ℝ → Prop)
            (U : Axis → Bool → X)
            (hn : n ∉ K) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (ht : 0 < τ) (ht' : τ ≤ δ ^ 4)
            (hC : 64 + 16 * (K.card : ℝ) ≤ C)
            (length : ∀ (v : Axis) (s : Bool), dist y (U v s) ≤ C * τ)
            (opp : ∀ (x : X) (v : Axis), br y (U v true) x + br y (U v false) x ≤ 0)
            (gramBound : ∀ (v : Axis) (s : Bool) (v' : Axis) (s' : Bool),
              τ ^ 2 * sign s * sign s' * gram v v' - C * τ ^ 3 ≤ br y (U v s) (U v' s'))
            (old : ∀ (x : X) (H : ℝ), Price x H →
              br y (U a true) x - dist y x ^ 2 / 2 ≤ τ * (H - (K.card : ℝ)))
            (energy : ∀ (x : X) (J : ℝ), Energy x J →
              br y (U b true) x - dist y x ^ 2 / 2 ≤ τ * (J - 1))
            (R : Subring ℝ) (hδR : δ ∈ R)
            (chip : ∀ (z : ι → ℝ), (∀ j, z j ∈ R) → mass z ≤ 2 →
              ∀ (v : Axis) (s : Bool), Ready z (U v s)
                ((K.card : ℝ) + mass z + τ * sign s * force z v + C * τ ^ 2))
            (mirror : ∀ (z : ι → ℝ), (∀ j, z j ∈ R) → mass z ≤ 2 →
              Ready z y ((K.card : ℝ) + mass z + C * τ ^ 2))
            (F : X) (h : ℝ) (test : Ready unit F h),
            ((∑ p : Chip, β δ p) = 4 + 2 * (K.card : ℝ) + 6 * δ) ∧
            (∀ x y : ι → ℝ, mass (x - y) ≤ 2 * (mass x + mass y)) ∧
            (∀ p : Chip, 1 / 2 ≤ mass (locus p) ∧ mass (locus p) ≤ 2) ∧
            (∀ f : Axis → ℝ,
              (∑ p : Chip, β δ p * sign (side p) * f (dir p)) = 4 * δ * f b) ∧
            (∀ (f : Axis → ℝ) (z : ι → ℝ),
              (∑ p : Chip, β δ p * mass (locus p - z) * sign (side p) * f (dir p)) =
                4 * δ * (f a + mass z * f b + z n * (f g - f a - f b) + ∑ i : K, z i * f (c i))) ∧
            (∀ (z : ι → ℝ) (v : Axis),
              force z v = gram v a + mass z * gram v b + ∑ i : K, z i * gram v (c i)) ∧
            (∀ v : Axis, gram v g = gram v a + gram v b) ∧
            ((∑ p : Chip, β δ p * sign (side p) * force (locus p) (dir p)) = 0) ∧
            ((∑ p : Chip, ∑ q : Chip,
              β δ p * β δ q * mass (locus p - locus q) * sign (side p) * sign (side q) *
                gram (dir p) (dir q)) = 0) ∧
            (∀ (A B : ℝ), 0 ≤ A → 0 ≤ B → ∀ (LL : Axis → Bool → ℝ),
              (∀ v : Axis, LL v true + LL v false ≤ 0) →
              (∑ p : Chip, β δ p * (A * mass (locus p) + B) * LL (dir p) (side p)) ≤
                4 * δ * (A * LL a true + B * LL b true)) ∧
            (∀ (D : ℝ), 0 ≤ D → ∀ (LL : Axis → Bool → ℝ),
              (∀ (v : Axis) (s : Bool), -D ≤ LL v s) →
              4 * δ * LL g true - (∑ p : Chip, β δ p) * δ ^ 2 * D ≤
                ∑ p : Chip, β δ p * mass (locus p - unit) * LL (dir p) (side p)) ∧
            (∀ p : Chip,
              mass (locus p - unit) - (if p = some (g, true) then 4 else 0) ∈ Set.Icc 0 (δ ^ 2)) ∧
            ((∀ {I : Type} [Fintype I] (w : I → ℝ) (z : I → ι → ℝ) (F' : I → X)
                (hh pp : I → ℝ) (m A B : ℝ),
              (∀ i, Ready (z i) (F' i) (hh i)) → (∀ i, Ready (-(z i)) y (pp i)) →
              (∀ i, 0 ≤ w i) → 0 < m → A = 2 * ∑ i, w i → B = 2 * ∑ i, w i * mass (z i) →
              0 < A → 0 < B →
              ∃ x H J, Price x H ∧ Energy x J ∧
                m * (A * H + B * J) + A * B * dist y x ^ 2
                  - (∑ i, w i * (A * mass (z i) + B) * br y (F' i) x)
                  + ((∑ i, ∑ j, w i * w j * mass (z i - z j) * br y (F' i) (F' j)) / 2)
                  ≤ m * ∑ i, w i * (hh i + pp i)) →
              br y (U g true) F - C ^ 4 * δ * τ * (1 + dist y F ^ 2) ≤ τ * (h - ((K.card : ℝ) + 1)))) := by
  classical
  intro ι _ _ K n X _ y δ C τ
  intro Axis a b g c Chip sign dir side β mass unit locus gram force br
  have hdir : dir = Tango.dir (K:=K) := by
    funext p; rcases p with _|⟨_,_⟩ <;> rfl
  have hside : side = Tango.side (K:=K) := by
    funext p; rcases p with _|⟨_,_⟩ <;> rfl
  have hβ : β = Tango.β (K:=K) := by
    funext d p; rcases p with _|⟨(_|(_|(_|i))),s⟩ <;> rfl
  have hloc : locus = Tango.locus (K:=K) n δ := by
    funext p; rcases p with _|⟨(_|(_|(_|i))),s⟩ <;> rfl
  have hgram : gram = Tango.gram (K:=K) := by
    funext v w
    rcases v with _|(_|(_|i)) <;> rcases w with _|(_|(_|j)) <;> rfl
  have hforce : force = Tango.force (K:=K) := by
    funext v w; rcases w with _|(_|(_|i)) <;> rfl
  rw [hdir,hside,hβ,hloc,hgram,hforce]
  intro Price Energy Ready U hn hd hd' ht ht' hc length opp gramB old energy R hr chip mirror F h test
  exact ⟨Tango.beta_sum (K := K) δ, Tango.massdiff, Tango.bounds hn hd hd',
    Tango.signed δ, Tango.moment hn δ, Tango.force_exp, Tango.gg, Tango.zero hn δ,
    Tango.gram_cancel hn δ, Tango.push hn hd, Tango.pull hn hd, Tango.tail hn δ,
    Tango.final_step y δ C τ Price Energy Ready U hn hd hd' ht ht' hc length opp gramB
      old energy R hr chip mirror F h test⟩
