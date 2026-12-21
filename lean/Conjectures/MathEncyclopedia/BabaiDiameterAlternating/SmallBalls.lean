import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.SmallBallsPartOne

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/SmallBalls.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

section

namespace Walk
open Finset Equiv WordBall Real
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    {T : ℕ} (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : 0 < S.card)
    (v : Space V)

def displacement (g : Perm V) : Space V :=
  (√((simple hs hp).energy v))⁻¹ • (regular g v - v)

theorem displacement_add (g h : Perm V) :
    displacement hs hp v (g*h) =
      displacement hs hp v g + regular g (displacement hs hp v h) := by
  unfold displacement
  rw [regular_mul,map_smul,map_sub,← smul_add,add_comm (_ - v),sub_add_sub_cancel]

theorem displacement_sq (g : Perm V) :
    ‖displacement hs hp v g‖^2 =
      ((simple hs hp).energy v)⁻¹ * ‖regular g v - v‖^2 := by
  rw [displacement,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
    sq_sqrt ((simple hs hp).nonneg _)]

variable {v}

def normalized (hc : S.card ≤ (Fintype.card V)^3) (hn : 2 ≤ Fintype.card V)
    (hv : 0 < (simple hs hp).energy v)
    (hd : ‖(simple hs hp).drift v‖^2 * (T:ℝ)^39 ≤ (simple hs hp).energy v) :
    Model S (Space V) T where
  w := (simple hs hp).w
  nn := (simple hs hp).nn
  total := (simple hs hp).total
  ρ := regular
  mul := regular_mul
  b := displacement hs hp v
  zero := by
    have he : regular 1 v = v := by ext; simp [regular_apply]
    rw [displacement,he,sub_self,smul_zero]
  add := displacement_add hs hp v
  bound a := by
    have hn' : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    have hc' : (S.card:ℝ) ≤ (Fintype.card V:ℝ)^3 := by exact_mod_cast hc
    apply le_of_sq_le_sq _ (by positivity)
    rw [displacement_sq,inv_mul_le_iff₀ hv]
    refine (letter_square hs hp v a).trans ?_
    rw [mul_comm _ ((simple hs hp).energy v)]
    apply mul_le_mul_of_nonneg_left _ hv.le
    have hh := mul_le_mul_of_nonneg_left hn' (show 0 ≤ (Fintype.card V:ℝ)^3 by positivity)
    linarith only [hc',hh,show 0 ≤ (Fintype.card V:ℝ)^3 by positivity]
  second := by
    simp_rw [displacement_sq]
    let K := simple hs hp
    calc
      _ = (K.energy v)⁻¹ * ∑ a, K.w a * ‖K.rot a v - v‖^2 := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        exact mul_left_comm _ _ _
      _ = _ := by rw [K.squared]; unfold K; field_simp
  drift := by
    have he : ∑ a : S, (simple hs hp).w a • displacement hs hp v a.val =
        (√((simple hs hp).energy v))⁻¹ • (simple hs hp).drift v := by
      rw [Kernel.drift,smul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [displacement,smul_comm]
      rfl
    rw [he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,
      sq_sqrt hv.le,mul_assoc,inv_mul_le_iff₀ hv,mul_one]
    exact hd

include hs in
theorem exists_model (hn : 2 ≤ Fintype.card V) (ht : (Fintype.card V)^10 ≤ T)
    (hc : S.card ≤ (Fintype.card V)^3)
    (hg : Subgroup.closure (S : Set (Perm V)) = alternatingGroup V)
    (y : Perm V) (hy : y ∈ alternatingGroup V) (hy' : y ∉ ball S (T^40)) :
    Nonempty (Model S (Space V) T) := by
  have hp : 0 < S.card := by
    obtain ⟨l,hl,_,rfl⟩ := mem_ball.mp (short hs hg hy)
    cases l with
    | nil => exact False.elim (hy' (one_mem _ _))
    | cons a l => exact card_pos.mpr ⟨a,hl _ List.mem_cons_self⟩
  have hl := lower hs hp hn ht hc hg y hy hy'
  have ht' : 0 < T := lt_of_lt_of_le (pow_pos (by omega) _) ht
  have hv : ‖(PiLp.single 2 1 1 : Space V)‖ = 1 := by simp
  obtain ⟨x,hx,hd⟩ := (simple hs hp).slow ht' _ hv hl
  exact ⟨normalized hs hp hc hn hx hd⟩

end
end Walk

end

section

namespace Twenty.Tail
open Finset
open scoped RealInnerProductSpace
noncomputable section

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : A → ℝ} {f : A → E} {B s : ℝ} {k : ℕ}

def Z (s B : ℝ) (x : E) := ‖x‖^2 + s*B^2
def Δ (x y : E) := 2*⟪x,y⟫ + ‖y‖^2

end
end Twenty.Tail

end

section

namespace Twenty.Tail
open Finset Real
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    {D q c : ℝ}

theorem combine (w C : I → ℝ) (Y : I → E) (hw : ∀ i, 0 ≤ w i) (hc : 0 < c) :
    (∑ i, if C i ≤ c ∧ ‖Y i‖ ≤ q then 0 else w i * (1+‖Y i‖^2)) ≤
      (∑ i, if q < ‖Y i‖ then w i * (1 + ‖Y i‖^2) else 0) +
        (1+q^2)/c^2 * (∑ i, w i * C i ^ 2) := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hw' := hw i
  have hb : 0 ≤ (1+q^2)/c^2 * (w i * C i ^ 2) := by positivity
  by_cases hy : q < ‖Y i‖
  · rw [ite_eq_right (fun h => hy.not_ge h.2),ite_eq_left hy]
    exact le_add_of_nonneg_right hb
  rw [ite_eq_right hy,zero_add]
  replace hy := le_of_not_gt hy
  by_cases hi : C i ≤ c
  · rwa [ite_eq_left ⟨hi,hy⟩]
  rw [ite_eq_right (fun h => hi h.1)]
  have hu := pow_le_pow_left₀ hc.le ((lt_of_not_ge hi).le) 2
  calc
    _ ≤ w i * (1+q^2) := mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hy 2) _) hw'
    _ = (1+q^2)/c^2 * (w i * c^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hw') (by positivity)

theorem cutoff (hd : 2 ≤ D) (hq : 0 ≤ q) (hqd : q ≤ D) :
    D^(-10:ℝ) + (1+q^2)/(D^(-400:ℝ))^2 * D^(-1999:ℝ) ≤ D^(-9:ℝ) := by
  have hd' : 1 ≤ D := by linarith only [hd]
  have hd₀ : 0 < D := zero_lt_one.trans_le hd'
  have hu : 1 + q^2 ≤ D^(3:ℝ) := by
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]
    linarith only [pow_le_pow_left₀ hq hqd 2,one_le_pow₀ hd' (n := 2),
      mul_le_mul_of_nonneg_right hd (sq_nonneg D)]
  have h : (1+q^2)/(D^(-400:ℝ))^2 * D^(-1999:ℝ) ≤ D^(-10:ℝ) := by
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hu (sq_nonneg _)) (by positivity)).trans ?_
    rw [← rpow_mul_natCast hd₀.le,← rpow_sub hd₀,← rpow_add hd₀]
    exact rpow_le_rpow_of_exponent_le hd' (by norm_num)
  have h' : D * D^(-10:ℝ) = D^(-9:ℝ) := by
    rw [show (-9:ℝ) = 1 + (-10:ℝ) by norm_num,rpow_add hd₀,rpow_one]
  linarith only [h,h',mul_le_mul_of_nonneg_right hd (show 0 ≤ D^(-10:ℝ) by positivity)]

theorem joint (w C : I → ℝ) (Y : I → E)
    (hd : 2 ≤ D) (hq : 0 ≤ q) (hqd : q ≤ D) (hw : ∀ i, 0 ≤ w i)
    (hc : (∑ i, w i * C i ^ 2) ≤ D^(-1999:ℝ))
    (hy : (∑ i, if q < ‖Y i‖ then w i * (1 + ‖Y i‖^2) else 0) ≤ D^(-10:ℝ)) :
    (∑ i, if C i ≤ D^(-400:ℝ) ∧ ‖Y i‖ ≤ q then 0 else w i * (1+‖Y i‖^2)) ≤
      D^(-9:ℝ) := by
  refine (combine w C Y hw (by positivity)).trans ?_
  exact (add_le_add hy (mul_le_mul_of_nonneg_left hc (by positivity))).trans (cutoff hd hq hqd)

end Twenty.Tail

end

section

namespace RotationWord
noncomputable section
abbrev Rot (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E ≃ₗᵢ[ℝ] E

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def op (X : Rot E) : E →L[ℝ] E := X.toLinearIsometry.toContinuousLinearMap

def gap (X Y : Rot E) : ℝ := ‖op X - op Y‖

lemma gap_nonneg (X Y : Rot E) : 0 ≤ gap X Y := norm_nonneg _

@[simp] lemma gap_self (X : Rot E) : gap X X = 0 := by simp [gap]

lemma gap_symm (X Y : Rot E) : gap X Y = gap Y X := norm_sub_rev _ _

lemma gap_triangle (X Y Z : Rot E) : gap X Z ≤ gap X Y + gap Y Z :=
  calc
    _ = ‖(op X - op Y) + (op Y - op Z)‖ := by rw [sub_add_sub_cancel]; rfl
    _ ≤ _ := norm_add_le _ _

lemma apply_gap (X Y : Rot E) (x : E) : ‖X x - Y x‖ ≤ gap X Y * ‖x‖ :=
  (op X - op Y).le_opNorm x

lemma gap_le {X Y : Rot E} {r : ℝ} (hr : 0 ≤ r)
    (hn : ∀ x, ‖X x - Y x‖ ≤ r * ‖x‖) : gap X Y ≤ r :=
  (op X - op Y).opNorm_le_bound hr hn

lemma rot_mul (X Y : Rot E) (x : E) : (X*Y) x = X (Y x) := rfl
lemma rot_one (x : E) : (1 : Rot E) x = x := rfl

lemma norm_difference (X : Rot E) (u v : E) : ‖X u - X v‖ = ‖u - v‖ := by
  rw [← map_sub,X.norm_map]

lemma left_le (X Y Z : Rot E) : gap (X*Y) (X*Z) ≤ gap Y Z := by
  refine gap_le (gap_nonneg _ _) fun x => ?_
  rw [rot_mul,rot_mul,norm_difference]
  exact apply_gap _ _ _

lemma right_le (X Y Z : Rot E) : gap (X*Z) (Y*Z) ≤ gap X Y := by
  refine gap_le (gap_nonneg _ _) fun x => ?_
  simpa only [rot_mul,Z.norm_map] using apply_gap X Y (Z x)

lemma gap_left (X Y Z : Rot E) : gap (X*Y) (X*Z) = gap Y Z := by
  refine le_antisymm (left_le _ _ _) ?_
  simpa only [inv_mul_cancel_left] using left_le X⁻¹ (X*Y) (X*Z)

lemma gap_right (X Y Z : Rot E) : gap (X*Z) (Y*Z) = gap X Y := by
  refine le_antisymm (right_le _ _ _) ?_
  simpa only [mul_inv_cancel_right] using right_le (X*Z) (Y*Z) Z⁻¹

lemma power_gap (X : Rot E) (j : ℕ) : gap (X^j) 1 ≤ (j:ℝ)*gap X 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := gap_triangle (X^(j+1)) (X^j) 1
    have he : gap (X^(j+1)) (X^j) = gap X 1 := by
      simpa only [← pow_succ,mul_one] using gap_left (X^j) X 1
    rw [he] at h
    rw [Nat.cast_succ]
    linarith only [h,ih]

def comm (X Y : Rot E) : Rot E := X * Y * X⁻¹ * Y⁻¹

lemma comm_gap (X Y : Rot E) : gap (comm X Y) 1 = gap (X*Y) (Y*X) := by
  rw [← gap_right (comm X Y) 1 (Y*X),one_mul,comm]
  simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

lemma comm_bound (X Y : Rot E) : gap (comm X Y) 1 ≤ 2*gap X 1 * gap Y 1 := by
  rw [comm_gap]
  refine gap_le (mul_nonneg (mul_nonneg (by norm_num) (gap_nonneg _ _))
    (gap_nonneg _ _)) fun x => ?_
  have he : (X*Y) x - (Y*X) x =
      (X (Y x-x)-(Y x-x)) - (Y (X x-x)-(X x-x)) := by
    rw [rot_mul,rot_mul,map_sub,map_sub]
    abel
  have h (P Q : Rot E) :
      ‖P (Q x-x)-(Q x-x)‖ ≤ gap P 1 * (gap Q 1 * ‖x‖) :=
    (apply_gap P 1 (Q x-x)).trans
      (mul_le_mul_of_nonneg_left (apply_gap Q 1 x) (gap_nonneg P 1))
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add (h X Y) (h Y X)).trans_eq (by ring))

end
end RotationWord

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace RotationWord
noncomputable section
variable {n D : ℕ}

lemma depth (hn : 2 ≤ n) (hD : n ≤ D) :
    ∃ j : ℕ, n^2 ≤ 2^(j+1) ∧ 6*D^3*2^(j+1) ≤ D^10 := by
  have h : ∃ j : ℕ, n^2 ≤ 2^(j+1) := by
    refine ⟨n^2,?_⟩
    rw [pow_succ 2 (n^2)]
    have := Nat.lt_two_pow_self (n := n^2)
    omega
  let j := Nat.find h
  refine ⟨j,Nat.find_spec h,?_⟩
  have hu : 2^(j+1) ≤ 2*n^2 := by
    cases he : j with
    | zero =>
      have := Nat.pow_le_pow_left hn 2
      norm_num
      omega
    | succ i =>
      have hi : i < Nat.find h := by change i < j; omega
      have := Nat.find_min h hi
      rw [pow_succ _ (i+1)]
      omega
  have ha : 2 ≤ D := hn.trans hD
  have hb : 12 ≤ D^5 := (by decide : 12 ≤ 2^5).trans (Nat.pow_le_pow_left ha 5)
  calc
    6*D^3*2^(j+1) ≤ 6*D^3*(2*D^2) := Nat.mul_le_mul_left _ (hu.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD _)))
    _ = 12*D^5 := by ring
    _ ≤ D^5*D^5 := Nat.mul_le_mul_right _ hb
    _ = D^10 := by ring

lemma size_bound (hD : 2 ≤ D) : 2*D^3 ≤ D^10 := by
  have h : 2 ≤ D^7 := (by decide : 2 ≤ 2^7).trans (Nat.pow_le_pow_left hD 7)
  exact (Nat.mul_le_mul_right (D^3) h).trans_eq (by ring)

set_option maxRecDepth 8192 in
def error (D : ℕ) : ℝ := 1/(D:ℝ)^200

set_option maxRecDepth 8192 in
lemma error_nonneg (D : ℕ) : 0 ≤ error D := by unfold error; positivity

set_option maxRecDepth 8192 in
lemma error_bound (hn : 2 ≤ n) (hD : n ≤ D) : (n:ℝ)^4 * error D ≤ 1/4 := by
  have hn' : (2:ℝ) ≤ D := by exact_mod_cast hn.trans hD
  have hd : (n:ℝ) ≤ D := by exact_mod_cast hD
  have hu : (4:ℝ) ≤ (D:ℝ)^2 :=
    (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hn' 2)
  have hp : 0 < (D:ℝ) := by linarith only [hn']
  rw [error,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ ≤ (D:ℝ)^4 * D^2 := mul_le_mul (pow_le_pow_left₀ (by positivity) hd 4)
      hu (by norm_num) (by positivity)
    _ = (D:ℝ)^6 := by ring
    _ ≤ (D:ℝ)^200 := pow_le_pow_right₀ (by linarith only [hn']) (by decide)

set_option maxRecDepth 8192 in
lemma error_separation (hn : 2 ≤ n) (hD : n ≤ D) : 4*error D < 1/(n:ℝ)^2 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h' : (4:ℝ) ≤ (n:ℝ)^2 :=
    (by norm_num : (4:ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) h 2)
  apply (lt_div_iff₀ (by linarith only [h'] : 0 < (n:ℝ)^2)).mpr
  have ha := mul_le_mul_of_nonneg_right h' (mul_nonneg (error_nonneg D) (sq_nonneg (n:ℝ)))
  linarith only [error_bound hn hD,ha]

end
end RotationWord

end

section

namespace RotationWord
open Real Twenty
noncomputable section

structure Budget (n D : ℕ) (u : ℝ) : Prop where
  degree : 100 ≤ n
  lower : (n:ℝ) ≤ u
  time : u^16 ≤ (D:ℝ)
  log : 1000000000 * Real.log n ≤ Real.log u

namespace Budget
variable {n D d p : ℕ} {u : ℝ}

variable (h : Budget n D u)
include h

lemma large : 100 ≤ u := (show (100:ℝ) ≤ n by exact_mod_cast h.degree).trans h.lower

lemma one : 1 ≤ u := by linarith only [h.large]

lemma pos : 0 < u := by linarith only [h.large]

lemma to_time : u ≤ (D:ℝ) := (le_self_pow₀ h.one (by decide : 16 ≠ 0)).trans h.time

lemma hD : n ≤ D := by exact_mod_cast h.lower.trans h.to_time

lemma time_large : (100:ℝ) ≤ D := h.large.trans h.to_time

lemma time_one : (1:ℝ) ≤ D := h.one.trans h.to_time

lemma time_pos : (0:ℝ) < D := h.pos.trans_le h.to_time

set_option maxRecDepth 8192 in
lemma error_small : u * (4*error D) ≤ 1 := by
  have hd := h.time_pos
  rw [error,← mul_div_assoc,mul_one,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ (D:ℝ)*(D:ℝ) := mul_le_mul h.to_time (by linarith only [h.time_large])
      (by norm_num) hd.le
    _ ≤ (D:ℝ)^200 := by rw [← sq]; exact pow_le_pow_right₀ h.time_one (by decide)

set_option maxRecDepth 8192 in
lemma label_radius {M : ℕ} (hc : (M:ℝ) ≤ u) : (M:ℝ)*u + 4*error D ≤ u^3 := by
  have he : 4*error D ≤ 1 :=
    (le_mul_of_one_le_left (mul_nonneg (by norm_num) (error_nonneg D)) h.one).trans h.error_small
  linarith only [he,mul_le_mul_of_nonneg_right hc h.pos.le,one_le_pow₀ h.one (n := 2),
    mul_le_mul_of_nonneg_right h.large (sq_nonneg u)]

lemma drift : (D:ℝ)*u^2*(u*(1/(D:ℝ)^8)) ≤ 1/10 := by
  have hd := h.time_pos
  rw [← mul_div_assoc,mul_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ = u^3*(D:ℝ)*10 := by ring
    _ ≤ (D:ℝ)^3*D*D := mul_le_mul
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.pos.le h.to_time _) hd.le)
      (by linarith only [h.time_large]) (by norm_num) (by positivity)
    _ = (D:ℝ)^5 := by ring
    _ ≤ (D:ℝ)^8 := pow_le_pow_right₀ h.time_one (by decide)

theorem escape {x : ℝ} (hx : 1 ≤ x*u) :
    (u^3)^2 < (D:ℝ)*(2/5*x - 2*u^3*(1/(D:ℝ)^8)) := by
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_left (by linarith only [hx] : 0 ≤ x*u) h.pos
  have hu : u^8 ≤ (D:ℝ) := (pow_le_pow_right₀ h.one (by decide : 8 ≤ 16)).trans h.time
  linarith only [mul_le_mul_of_nonneg_right hu hx',
    mul_le_mul_of_nonneg_right hx (pow_nonneg h.pos.le 7),
    mul_le_mul_of_nonneg_right h.large (pow_nonneg h.pos.le 6),
    one_le_pow₀ h.one (n := 6),h.drift]

end Budget
end
end RotationWord

end

section

namespace Polar
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ε : ℝ}

theorem singular (A : E →ₗ[ℝ] E) (he : ε < 1)
    (hl : ∀ x, (1-ε)*‖x‖ ≤ ‖A x‖) (hu : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ∃ (e f : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (s : Fin (finrank ℝ E) → ℝ),
      (∀ j, 1-ε ≤ s j ∧ s j ≤ 1) ∧ ∀ j x, ⟪f j,A x⟫ = s j * ⟪e j,x⟫ := by
  let H := A.isSymmetric_adjoint_comp_self
  let e := H.eigenvectorBasis rfl
  let θ := H.eigenvalues rfl
  let s (j) := ‖A (e j)‖
  have bounds (j) : 1-ε ≤ s j ∧ s j ≤ 1 := by
    have ha := hl (e j)
    have hb := hu (e j)
    rw [e.norm_eq_one,mul_one] at ha
    rw [e.norm_eq_one] at hb
    exact ⟨ha,hb⟩
  have pos (j) : 0 < s j := lt_of_lt_of_le (sub_pos.mpr he) (bounds j).1
  have eig (j) : A.adjoint (A (e j)) = θ j • e j := by
    simpa only [LinearMap.comp_apply,RCLike.ofReal_real_eq_id,id_eq] using
      H.apply_eigenvectorBasis rfl j
  have gram (j) (x : E) : ⟪A (e j),A x⟫ = θ j * ⟪e j,x⟫ := by
    rw [← A.adjoint_inner_left,eig,real_inner_smul_left]
  have sqval (j) : θ j = s j ^ 2 := by
    have hh := gram j (e j)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one] at hh
    exact hh.symm
  let v (j) := (s j)⁻¹ • A (e j)
  have hv : Orthonormal ℝ v := by
    constructor
    · intro j
      rw [show v j = (s j)⁻¹ • A (e j) from rfl,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pos j))]
      exact inv_mul_cancel₀ (pos j).ne'
    · intro i j hij
      unfold v
      rw [real_inner_smul_left,real_inner_smul_right,gram,e.inner_eq_zero hij]
      ring
  have span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hv.linearIndependent,Fintype.card_fin]
  let f := OrthonormalBasis.mk hv span
  refine ⟨e,f,s,bounds,?_⟩
  intro j x
  unfold f
  rw [OrthonormalBasis.coe_mk]
  unfold v
  rw [real_inner_smul_left,gram,sqval,← mul_assoc,sq,← mul_assoc,
    inv_mul_cancel₀ (pos j).ne',one_mul]

end
end Polar

end

section

namespace Rotation
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def frob (X Y : Mat d) : ℝ := ∑ a, ∑ b, X a b * Y a b

def frame (A : Fin k → Mat d) : Prop :=
  ∀ i j, frob (A i) (A j) = if i=j then 1 else 0

def bracket (X Y : Mat d) : Mat d := X * Yᵀ - Yᵀ * X

end
end Rotation

end

section

namespace Rotation
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d : ℕ}

def op (X : Mat d) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) X‖

def orthogonal (X : Mat d) : Prop := Xᵀ * X = 1 ∧ X * Xᵀ = 1

end
end Rotation

end

section

namespace Rotation
open RotationWord Matrix Module
noncomputable section
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def inBasis (e : E ≃ₗᵢ[ℝ] Space d) (X : Rot E) : Rot (Space d) :=
  (e.symm.trans X).trans e

def matrixOf (e : E ≃ₗᵢ[ℝ] Space d) (X : Rot E) : Mat d :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (RotationWord.op (inBasis e X))

end
end Rotation

end

section

namespace Polar
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ε : ℝ}

def coordinates (U : Submodule ℝ E) : U ≃ₗᵢ[ℝ] Rotation.Space (finrank ℝ U) :=
  (stdOrthonormalBasis ℝ U).repr

end
end Polar

end

section

namespace RotationWord
open Finset
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Rot E} {m : ℕ} {δ : ℝ}

def orbitSum (X : Rot E) (m : ℕ) (v : E) : E := ∑ j ∈ range m, (X^j) v

theorem telescope (X : Rot E) (m : ℕ) (x : E) :
    orbitSum X m (X x - x) = (X^m) x - x := by
  induction m with
  | zero => simp [orbitSum,rot_one]
  | succ m ih =>
    unfold orbitSum at ih ⊢
    rw [sum_range_succ,ih,map_sub,pow_succ,rot_mul]
    abel

theorem orbit_inverse (hm : 1 ≤ m)
    (hs : (∑ j ∈ range m, gap (X^j) 1) ≤ (m:ℝ)/2) (v : E) :
    ‖v‖ ≤ 2 * ‖orbitSum X m v‖ := by
  have he : ‖(∑ _j ∈ range m, v) - orbitSum X m v‖ ≤ (m:ℝ)/2 * ‖v‖ := by
    unfold orbitSum
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hs (norm_nonneg v)))
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [norm_sub_rev]
    exact apply_gap _ 1 v
  have h₀ : ‖∑ _j ∈ range m, v‖ = (m:ℝ)*‖v‖ := by
    rw [sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast]
  have h := norm_add_le ((∑ _j ∈ range m, v) - orbitSum X m v) (orbitSum X m v)
  rw [sub_add_cancel,h₀] at h
  have hu : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith only [h,he,mul_le_mul_of_nonneg_right hu (norm_nonneg v)]

theorem orbit_rotation (hm : 1 ≤ m)
    (hs : (∑ j ∈ range m, gap (X^j) 1) ≤ (m:ℝ)/2)
    (hp : gap (X^m) 1 ≤ δ) : gap X 1 ≤ 2*δ := by
  have hδ := (gap_nonneg _ _).trans hp
  refine gap_le (by positivity) fun x => ?_
  have h := orbit_inverse hm hs (X x - x)
  rw [telescope] at h
  rw [rot_one,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left
    ((apply_gap (X^m) 1 x).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg x))) (by norm_num))

lemma power_sum_gap (X : Rot E) (m : ℕ) :
    (∑ j ∈ range m, gap (X^j) 1) ≤ (m:ℝ)*((m:ℝ)-1)/2 * gap X 1 := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih,power_gap X j]

lemma small_sum_gap (h : (m:ℝ)*gap X 1 ≤ 1) :
    (∑ j ∈ range m, gap (X^j) 1) ≤ (m:ℝ)/2 := by
  refine (power_sum_gap X m).trans ?_
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left h hm,mul_nonneg hm (gap_nonneg X 1)]

end
end RotationWord

end

section

namespace RotationWord
noncomputable section
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Action (J E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  letter : J → Rot E
  step : J → E
  rev : J → J
  undo : ∀ a, letter (rev a) = (letter a)⁻¹

def repeatWord (w : List J) : ℕ → List J
  | 0 => []
  | m+1 => repeatWord w m ++ w

lemma repeat_length (w : List J) (m : ℕ) :
    (repeatWord w m).length = w.length * m := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => rw [repeatWord,List.length_append,ih,Nat.mul_succ]

lemma repeat_eval {G : Type*} [Group G] (p : J → G) (w : List J) (m : ℕ) :
    ((repeatWord w m).map p).prod = (w.map p).prod^m := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => rw [repeatWord,List.map_append,List.prod_append,ih,pow_succ]

def cutoff (n : ℕ) : ℝ := 1/(n:ℝ)^2

lemma cutoff_pos {n : ℕ} (hn : 0 < n) : 0 < cutoff n := by unfold cutoff; positivity

namespace Action
variable (A : Action J E) {u v w : List J} {m H n : ℕ} {δ : ℝ}

def rot (w : List J) : Rot E := (w.map A.letter).prod

def shift : List J → E
  | [] => 0
  | a :: w => A.step a + A.letter a (shift w)

def invert (w : List J) : List J := w.reverse.map A.rev

lemma rot_append (u v : List J) : A.rot (u ++ v) = A.rot u * A.rot v := by
  simp only [rot,List.map_append,List.prod_append]

lemma shift_append (u v : List J) :
    A.shift (u ++ v) = A.shift u + A.rot u (A.shift v) := by
  induction u with
  | nil => simp [shift,rot,rot_one]
  | cons a u ih =>
    rw [List.cons_append,shift,shift,ih,map_add]
    change A.step a + (_ + _) = _ + A.letter a (A.rot u (A.shift v))
    rw [add_assoc]

@[simp] lemma invert_length (u : List J) : (A.invert u).length = u.length := by
  simp [invert]

lemma rot_invert (u : List J) : A.rot (A.invert u) = (A.rot u)⁻¹ := by
  induction u with
  | nil => simp [rot,invert]
  | cons a u ih =>
    rw [show A.invert (a :: u) = A.invert u ++ [A.rev a] by simp [invert],rot_append,ih]
    simp only [rot,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      mul_inv_rev,A.undo]

theorem shift_repeat (w : List J) (m : ℕ) :
    A.shift (repeatWord w m) = orbitSum (A.rot w) m (A.shift w) := by
  induction m with
  | zero => simp [repeatWord,shift,orbitSum]
  | succ m ih =>
    rw [repeatWord,shift_append,ih,show A.rot (repeatWord w m) = A.rot w ^ m from
      repeat_eval A.letter w m]
    unfold orbitSum
    rw [Finset.sum_range_succ]

def PowerBound (H n : ℕ) (δ : ℝ) : Prop :=
  ∀ w : List J, w.length ≤ H → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n^2 ∧
    gap (A.rot w ^ m) 1 ≤ δ ∧ ‖A.shift (repeatWord w m)‖ ≤ δ

theorem powerBound_of_relations {G : Type*} [Group G] [Finite G] (p : J → G)
    (ho : ∀ w : List J, w.length ≤ H → orderOf (w.map p).prod ≤ n^2)
    (he : ∀ w : List J, w.length ≤ H * n^2 → (w.map p).prod = 1 →
      gap (A.rot w) 1 + ‖A.shift w‖ ≤ δ) : A.PowerBound H n δ := by
  intro w hw
  let m := orderOf (w.map p).prod
  have hm : m ≤ n^2 := ho w hw
  have h := he (repeatWord w m) (by rw [repeat_length]; exact Nat.mul_le_mul hw hm)
    (by rw [repeat_eval]; exact pow_orderOf_eq_one _)
  rw [show A.rot (repeatWord w m) = A.rot w ^ m from repeat_eval A.letter w m] at h
  exact ⟨m,orderOf_pos _,hm,(le_add_of_nonneg_right (norm_nonneg _)).trans h,
    (le_add_of_nonneg_left (gap_nonneg _ _)).trans h⟩

def close (n : ℕ) (u v : List J) : Prop := gap (A.rot u) (A.rot v) < cutoff n

theorem equation_twenty_eight (h : A.PowerBound H n δ) (hw : w.length ≤ H)
    (hc : gap (A.rot w) 1 < cutoff n) :
    gap (A.rot w) 1 ≤ 2*δ ∧ ‖A.shift w‖ ≤ 2*δ := by
  obtain ⟨m,hm,hu,hp,hb⟩ := h w hw
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro he; simp [he] at hu; omega)
  have hcap : (m:ℝ)*gap (A.rot w) 1 ≤ 1 := by
    have hm' : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hu
    have hh := (lt_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp hc
    linarith only [hh,mul_le_mul_of_nonneg_right hm' (gap_nonneg (A.rot w) 1)]
  have hs := small_sum_gap hcap
  rw [shift_repeat] at hb
  exact ⟨orbit_rotation hm hs hp,
    (orbit_inverse hm hs (A.shift w)).trans (mul_le_mul_of_nonneg_left hb (by norm_num))⟩

theorem close_estimates (h : A.PowerBound H n δ)
    (hu : u.length + u.length ≤ H) (hv : u.length + v.length ≤ H)
    (hc : A.close n u v) :
    gap (A.rot u) (A.rot v) ≤ 2*δ ∧ ‖A.shift u - A.shift v‖ ≤ 4*δ := by
  have hq (x : List J) :
      gap (A.rot (A.invert u ++ x)) 1 = gap (A.rot u) (A.rot x) := by
    rw [rot_append,rot_invert,← gap_left (A.rot u),mul_inv_cancel_left,mul_one,gap_symm]
  have ha := A.equation_twenty_eight h
    (show (A.invert u ++ v).length ≤ H by simpa using hv) (by rwa [hq])
  rw [hq] at ha
  have hp : 0 < cutoff n := (gap_nonneg _ _).trans_lt hc
  have hb := A.equation_twenty_eight h
    (show (A.invert u ++ u).length ≤ H by simpa using hu) (by rwa [hq,gap_self])
  have hd := norm_sub_le (A.shift (A.invert u ++ u)) (A.shift (A.invert u ++ v))
  have he : A.shift (A.invert u ++ u) - A.shift (A.invert u ++ v) =
      A.rot (A.invert u) (A.shift u) - A.rot (A.invert u) (A.shift v) := by
    rw [shift_append,shift_append,add_sub_add_left_eq_sub]
  rw [he,norm_difference] at hd
  exact ⟨ha.1,by linarith only [ha.2,hb.2,hd]⟩

theorem close_equivalence (h : A.PowerBound H n δ) {r : ℕ} (hr : 2*r ≤ H)
    (hn : 0 < n) (hδ : 4*δ < cutoff n) :
    Equivalence (fun u v : {w : List J // w.length ≤ r} => A.close n u v) := by
  constructor
  · intro u
    unfold close
    rw [gap_self]
    exact cutoff_pos hn
  · intro u v hu
    unfold close at *
    rwa [gap_symm]
  · intro u v w huv hvw
    have hi := u.property
    have hj := v.property
    have hk := w.property
    have ha := A.close_estimates h (by omega) (by omega) huv
    have hb := A.close_estimates h (by omega) (by omega) hvw
    unfold close
    exact (gap_triangle _ (A.rot v.val) _).trans_lt (by linarith only [ha.1,hb.1,hδ])

end Action
end
end RotationWord

end

section

namespace RotationWord
noncomputable section
variable {J E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Group G]
    (p : J → G) (ρ : G →* Rot F) (B : G → F) (P : F →L[ℝ] E) (R : J → Rot E)

def signed (p : J → G) : J ⊕ J → G := Sum.elim p (fun a => (p a)⁻¹)

def paired : Action (J ⊕ J) E where
  letter := signed R
  step a := P (B (signed p a))
  rev := Sum.swap
  undo a := by cases a <;> simp [signed]

open WordBall
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {s : ℕ}

end
end RotationWord

end

section

namespace RotationWord
open Finset
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Rot E} {m : ℕ} {δ : ℝ}

lemma conjugate_bound (X Y : Rot E) : gap (X*Y) (Y*X) ≤ 2*gap Y 1 := by
  have h₁ : gap (X*Y) X = gap Y 1 := by simpa only [mul_one] using gap_left X Y 1
  have h₂ : gap X (Y*X) = gap Y 1 := by
    rw [gap_symm]
    simpa only [one_mul] using gap_right Y 1 X
  have h := gap_triangle (X*Y) X (Y*X)
  rwa [h₁,h₂,← two_mul] at h

lemma commute_power (X C : Rot E) (j : ℕ) :
    gap (X^j*C) (C*X^j) ≤ (j:ℝ)*gap (comm X C) 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := gap_triangle (X^(j+1)*C) (X*(C*X^j)) (C*X^(j+1))
    have h₁ : gap (X^(j+1)*C) (X*(C*X^j)) = gap (X^j*C) (C*X^j) := by
      rw [pow_succ',mul_assoc,gap_left]
    have h₂ : gap (X*(C*X^j)) (C*X^(j+1)) = gap (comm X C) 1 := by
      rw [pow_succ',← mul_assoc,← mul_assoc C X,gap_right,comm_gap]
    rw [h₁,h₂] at h
    rw [Nat.cast_succ]
    linarith only [h,ih]

theorem conjugate_power (hδ : 0 ≤ δ) (hc : gap (comm X (comm X Y)) 1 ≤ 2*δ) (j : ℕ) :
    gap (X^j*Y) ((comm X Y)^j*Y*X^j) ≤ (j:ℝ)^2*δ := by
  let C := comm X Y
  have hxy : X*Y = C*(Y*X) := by
    simp only [C,comm,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
  change gap (X^j*Y) (C^j*Y*X^j) ≤ (j:ℝ)^2*δ
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := gap_triangle (X^(j+1)*Y) ((C*X^j)*(Y*X)) (C^(j+1)*Y*X^(j+1))
    have h₁ : gap (X^(j+1)*Y) ((C*X^j)*(Y*X)) = gap (X^j*C) (C*X^j) := by
      rw [pow_succ,mul_assoc,hxy,← mul_assoc,gap_right]
    have h₂ : gap ((C*X^j)*(Y*X)) (C^(j+1)*Y*X^(j+1)) =
        gap (X^j*Y) (C^j*Y*X^j) := by
      rw [← gap_left C (X^j*Y) (C^j*Y*X^j),← gap_right (C*(X^j*Y)) (C*(C^j*Y*X^j)) X]
      simp only [pow_succ' C,pow_succ X,mul_assoc]
    rw [h₁,h₂] at hh
    have hu := (commute_power X C j).trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
    rw [Nat.cast_succ]
    linarith only [hh,hu,ih,hδ]

theorem comm_power_gap (hδ : 0 ≤ δ) (hc : gap (comm X (comm X Y)) 1 ≤ 2*δ) (j : ℕ) :
    gap ((comm X Y)^j) 1 ≤ (j:ℝ)^2*δ + 2*gap Y 1 := by
  rw [← gap_right ((comm X Y)^j) 1 (Y*X^j),one_mul,← mul_assoc]
  refine (gap_triangle _ (X^j*Y) _).trans (add_le_add ?_ (conjugate_bound _ _))
  rw [gap_symm]
  exact conjugate_power hδ hc j

theorem recover_comm (hm : 1 ≤ m) (hδ : 0 ≤ δ) (hs : (m:ℝ)^2*δ ≤ 1/4)
    (hy : gap Y 1 ≤ 1/10) (hp : gap ((comm X Y)^m) 1 ≤ δ)
    (hc : gap (comm X (comm X Y)) 1 ≤ 2*δ) :
    gap (comm X Y) 1 ≤ 2*δ := by
  refine orbit_rotation hm ?_ hp
  calc
    _ ≤ ∑ _j ∈ range m, (1:ℝ)/2 := by
      refine sum_le_sum fun j hj => ?_
      have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (mem_range.mp hj).le : (j:ℝ) ≤ m) 2) hδ
      linarith only [comm_power_gap hδ hc j,hy,hs,hu]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

end
end RotationWord

end

section

namespace RotationWord.Action
noncomputable section

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Action J E) {u v : List J} {r H n : ℕ} {δ : ℝ}

def bracket (u v : List J) : List J := u ++ v ++ A.invert u ++ A.invert v

def nest (u v : List J) : ℕ → List J
  | 0 => v
  | j+1 => A.bracket u (nest u v j)

lemma rot_nest_succ (u v : List J) (j : ℕ) :
    A.rot (A.nest u v (j+1)) = comm (A.rot u) (A.rot (A.nest u v j)) := by
  simp only [nest,bracket,rot_append,rot_invert,comm]

lemma nest_length (hu : u.length ≤ 2*r) (hv : v.length ≤ 2*r) (j : ℕ) :
    (A.nest u v j).length + 4*r ≤ 6*r*2^j := by
  induction j with
  | zero => simp only [nest,pow_zero,mul_one]; omega
  | succ j ih =>
    simp only [nest,bracket,List.length_append,invert_length,pow_succ,← mul_assoc]
    omega

lemma decay (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    (j : ℕ) : (2:ℝ)^j * gap (A.rot (A.nest u v j)) 1 ≤ 1/10 := by
  induction j with
  | zero => simpa only [nest,pow_zero,one_mul] using hy
  | succ j ih =>
    rw [rot_nest_succ,pow_succ]
    refine le_trans ?_ ih
    let Y := A.rot (A.nest u v j)
    have hc : gap (comm (A.rot u) Y) 1 ≤ 1/2 * gap Y 1 :=
      (comm_bound _ _).trans (mul_le_mul_of_nonneg_right (by linarith only [hx]) (gap_nonneg _ _))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hc]) (by positivity)

lemma nest_gap (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    (j : ℕ) : gap (A.rot (A.nest u v j)) 1 ≤ 1/10 := by
  refine le_trans ?_ (A.decay hx hy j)
  exact le_mul_of_one_le_left (gap_nonneg _ _) (one_le_pow₀ (by norm_num))

lemma back_one (hP : A.PowerBound H n δ) (hδ : 0 ≤ δ) (hs : (n:ℝ)^4 * δ ≤ 1/4)
    (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    (j : ℕ) (hlen : (A.nest u v (j+1)).length ≤ H)
    (hc : gap (A.rot (A.nest u v (j+2))) 1 ≤ 2*δ) :
    gap (A.rot (A.nest u v (j+1))) 1 ≤ 2*δ := by
  obtain ⟨m,hm,hu,hp,_⟩ := hP _ hlen
  have hcap : (m:ℝ)^2 * δ ≤ 1/4 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hδ) hs
    have hm' : (m:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hu
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' 2).trans_eq (by ring)
  rw [rot_nest_succ] at hp ⊢
  rw [rot_nest_succ,rot_nest_succ] at hc
  exact recover_comm hm hδ hcap (A.nest_gap hx hy j) hp hc

theorem back_to_first (hP : A.PowerBound H n δ) (hδ : 0 ≤ δ)
    (hs : (n:ℝ)^4 * δ ≤ 1/4) (hu : u.length ≤ 2*r) (hv : v.length ≤ 2*r)
    (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    (j : ℕ) (hb : 6*r*2^(j+1) ≤ H)
    (hc : gap (A.rot (A.nest u v (j+1))) 1 ≤ 2*δ) :
    gap (A.rot u * A.rot v) (A.rot v * A.rot u) ≤ 2*δ := by
  induction j with
  | zero =>
    rw [rot_nest_succ,comm_gap] at hc
    exact hc
  | succ j ih =>
    have hb' : 6*r*2^(j+1) ≤ H := by
      rw [pow_succ _ (j+1),← mul_assoc] at hb
      omega
    have hl := A.nest_length hu hv (j+1)
    exact ih hb' (A.back_one hP hδ hs hx hy j (by omega) hc)

theorem commute_of_depth (hP : A.PowerBound H n δ) (hδ : 0 ≤ δ)
    (hs : (n:ℝ)^4 * δ ≤ 1/4) (hu : u.length ≤ 2*r) (hv : v.length ≤ 2*r)
    (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    (j : ℕ) (hn : 0 < n) (hd : n^2 ≤ 2^(j+1)) (hb : 6*r*2^(j+1) ≤ H) :
    gap (A.rot u * A.rot v) (A.rot v * A.rot u) ≤ 2*δ := by
  have hl := A.nest_length hu hv (j+1)
  apply A.back_to_first hP hδ hs hu hv hx hy j hb
  apply (A.equation_twenty_eight hP (w := A.nest u v (j+1)) (by omega) ?_).1
  apply (lt_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr
  rw [mul_comm]
  have ht : (n:ℝ)^2 ≤ 2^(j+1) := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_right ht (gap_nonneg _ _)).trans_lt ?_
  exact (A.decay hx hy (j+1)).trans_lt (by norm_num)

end
end RotationWord.Action

end

section

namespace RotationWord.Action
noncomputable section

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Action J E) {n D : ℕ}

set_option maxRecDepth 8192 in
theorem approximate_commute (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D^10) n (error D))
    (u v : List J) (hu : u.length ≤ 2*D^3) (hv : v.length ≤ 2*D^3)
    (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10) :
    gap (comm (A.rot u) (A.rot v)) 1 ≤ 2/(D:ℝ)^200 := by
  obtain ⟨j,hd,hb⟩ := depth hn hD
  rw [comm_gap]
  refine (A.commute_of_depth hP (error_nonneg D) (error_bound hn hD) hu hv hx hy j
    (by omega) hd hb).trans_eq ?_
  rw [error,← mul_div_assoc,mul_one]

set_option maxRecDepth 8192 in
theorem short_equivalence (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D^10) n (error D)) :
    Equivalence (fun u v : {w : List J // w.length ≤ D^3} => A.close n u v) :=
  A.close_equivalence hP (size_bound (hn.trans hD)) (by omega) (error_separation hn hD)

end
end RotationWord.Action

end

section

namespace Rotation
open Finset MeasureTheory Metric Module
open scoped ENNReal
noncomputable section

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem pack_centers (S : Finset I) (f : I → E) (hs : ∀ i ∈ S, ‖f i‖ ≤ 1)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1/20 ≤ ‖f i - f j‖) :
    S.card ≤ 41 ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let r : ℝ := 1/40
  have hr : 0 < r := by norm_num
  have hd : Set.PairwiseDisjoint (↑S : Set I) (fun i => ball (f i) r) := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    rw [dist_eq_norm,show r+r = 1/20 by unfold r; norm_num]
    exact h i hi j hj hij
  have hsub : (⋃ i ∈ S, ball (f i) r) ⊆ ball (0:E) (41*r) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_zero_right]
    unfold r
    linarith only [hs i hi]
  have hvol : (S.card:ℝ≥0∞) * μ (ball 0 r) ≤
      ENNReal.ofReal ((41:ℝ)^finrank ℝ E) * μ (ball 0 r) := by
    rw [← μ.addHaar_ball_mul_of_pos (0:E) (by norm_num : (0:ℝ)<41) r]
    refine le_trans ?_ (measure_mono hsub)
    rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball)]
    have he (i : I) : μ (ball (f i) r) = μ (ball 0 r) := μ.addHaar_ball_center _ _
    simp only [he,sum_const,nsmul_eq_mul,le_refl]
  have hcancel := (ENNReal.mul_le_mul_iff_left
    (measure_ball_pos μ (0:E) hr).ne' measure_ball_lt_top.ne).mp hvol
  have hn := ENNReal.toReal_le_of_le_ofReal (by positivity) hcancel
  have hreal : (S.card:ℝ) ≤ (41:ℝ)^finrank ℝ E := by simpa using hn
  exact_mod_cast hreal

end
end Rotation

end

section

namespace Rotation
open Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k : ℕ} {A : Fin k → Mat d} {X : Mat d}

def project (A : Fin k → Mat d) (X : Mat d) := ∑ i, frob X (A i) • A i
def remnant (A : Fin k → Mat d) (X : Mat d) := X - project A X
def unit (A : Fin k → Mat d) (X : Mat d) := (‖remnant A X‖:ℝ)⁻¹ • remnant A X

end
end Rotation

end

section

namespace Rotation
open Finset
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k : ℕ} {S : Finset (Mat d)} {A : Fin k → Mat d} {e : ℝ}

structure Controlled (S : Finset (Mat d)) (e : ℝ) (A : Fin k → Mat d) : Prop where
  ortho : frame A
  rest : ∀ (F : Mat d →ₗ[ℝ] Mat d) (b : ℝ), 0 ≤ b → (∀ X ∈ S, ‖F X‖ ≤ b) →
    ∀ X ∈ S, ‖F (remnant A X)‖ ≤ (2:ℝ)^k*b
  vectors : ∀ (F : Mat d →ₗ[ℝ] Mat d) (b : ℝ), 0 ≤ b → (∀ X ∈ S, ‖F X‖ ≤ b) →
    ∀ i, e*‖F (A i)‖ ≤ (2:ℝ)^k*b

end
end Rotation

end

section

namespace Rotation
open Finset Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {d k : ℕ} {S : Finset (Mat d)} {A : Fin k → Mat d} {e b : ℝ}

def firstSlot (Y : Mat d) : Mat d →ₗ[ℝ] Mat d where
  toFun X := bracket X Y
  map_add' X Z := by simp only [bracket,add_mul,mul_add]; abel
  map_smul' c X := by
    simp only [bracket,Matrix.smul_mul,Matrix.mul_smul,smul_sub,RingHom.id_apply]

def secondSlot (X : Mat d) : Mat d →ₗ[ℝ] Mat d where
  toFun Y := bracket X Y
  map_add' Y Z := by simp only [bracket,transpose_add,add_mul,mul_add]; abel
  map_smul' c Y := by
    simp only [bracket,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_sub,RingHom.id_apply]

end
end Rotation

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace RotationWord
noncomputable section

variable {J E : Type*} [Finite J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Action J E) {n D d : ℕ}

abbrev Short (J : Type*) (D : ℕ) := {w : List J // w.length ≤ D^3}

omit [Finite J] in
set_option maxRecDepth 8192 in
def classes (hn : 2 ≤ n) (hD : n ≤ D) (hP : A.PowerBound (D^10) n (error D)) :
    Setoid (Short J D) where
  r := fun u v => A.close n u v
  iseqv := A.short_equivalence hn hD hP

end
end RotationWord

end

section

namespace RotationWord
open Finset Real Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Action J E} {w : J → ℝ} {n D d p : ℕ} {h u : ℝ}

structure Moments (A : Action J E) (w : J → ℝ) (D d : ℕ) (u h : ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jump : ∀ a, ‖A.step a‖ ≤ u
  mean : ‖∑ a, w a • A.step a‖ ≤ 1/(D:ℝ)^8
  variance : 2/5*((d:ℝ)*h) ≤ ∑ a, w a * ‖A.step a‖^2
  direction : ∀ x : E, (∑ a, w a * ⟪x,A.step a⟫^2) ≤ 7*h*‖x‖^2

end
end RotationWord

end

section

namespace RotationWord.Action
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Action J E) (w : J → ℝ) {K μ σ : ℝ}

omit [Fintype J] in
lemma append_one (u : List J) (a : J) :
    A.shift (u ++ [a]) = A.shift u + A.rot u (A.step a) := by
  rw [shift_append,shift,shift,map_zero,add_zero]

lemma increasing_letter (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ μ)
    (hv : σ ≤ ∑ a, w a * ‖A.step a‖^2)
    (u : List J) (hu : ‖A.shift u‖ ≤ K) :
    ∃ a, ‖A.shift u‖^2 + σ - 2*K*μ ≤ ‖A.shift (u ++ [a])‖^2 := by
  let x := (A.rot u).symm (A.shift u)
  have hx : ‖x‖ ≤ K := by simpa only [x,LinearIsometryEquiv.norm_map] using hu
  have hi : -(K*μ) ≤ ⟪x,∑ a, w a • A.step a⟫ := by
    exact (neg_le_neg (mul_le_mul hx hm (norm_nonneg _) ((norm_nonneg _).trans hx))).trans
      (abs_le.mp (abs_real_inner_le_norm _ _)).1
  have he (a : J) : w a * ‖A.shift (u ++ [a])‖^2 =
      w a * ‖A.shift u‖^2 + 2*⟪x,w a • A.step a⟫ + w a * ‖A.step a‖^2 := by
    have he' : ⟪x,A.step a⟫ = ⟪A.shift u,A.rot u (A.step a)⟫ := by
      rw [← (A.rot u).inner_map_map]
      simp only [x,LinearIsometryEquiv.apply_symm_apply]
    rw [append_one,norm_add_sq_real,LinearIsometryEquiv.norm_map,real_inner_smul_right,he']
    ring
  have ha : ‖A.shift u‖^2 + σ - 2*K*μ ≤ ∑ a, w a * ‖A.shift (u ++ [a])‖^2 := by
    simp only [he,sum_add_distrib,← sum_mul,← mul_sum,← inner_sum,ht]
    linarith only [hi,hv]
  have hn : (univ : Finset J).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty.mp hem,sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨a,_,ham⟩ := exists_max_image univ (fun a => ‖A.shift (u ++ [a])‖^2) hn
  refine ⟨a,ha.trans ?_⟩
  have h := sum_le_sum (s := univ) fun b hb =>
    mul_le_mul_of_nonneg_left (ham b hb) (hw b)
  rwa [← sum_mul,ht,one_mul] at h

theorem bounded_moment (hw : ∀ a, 0 ≤ w a) (ht : ∑ a, w a = 1)
    (hm : ‖∑ a, w a • A.step a‖ ≤ μ)
    (hv : σ ≤ ∑ a, w a * ‖A.step a‖^2)
    (m : ℕ) (hK : ∀ u : List J, u.length ≤ m → ‖A.shift u‖ ≤ K) :
    (m:ℝ)*(σ - 2*K*μ) ≤ K^2 := by
  have h (j : ℕ) (hj : j ≤ m) :
      ∃ u : List J, u.length = j ∧ (j:ℝ)*(σ - 2*K*μ) ≤ ‖A.shift u‖^2 := by
    induction j with
    | zero => exact ⟨[],rfl,by simp [shift]⟩
    | succ j ih =>
      obtain ⟨u,hu,hu'⟩ := ih (by omega)
      obtain ⟨a,ha⟩ := A.increasing_letter w hw ht hm hv u (hK u (by omega))
      refine ⟨u ++ [a],by simp [hu],?_⟩
      rw [Nat.cast_succ]
      linarith only [hu',ha]
  obtain ⟨u,hu,he⟩ := h m le_rfl
  exact he.trans (pow_le_pow_left₀ (norm_nonneg _) (hK u hu.le) 2)

end
end RotationWord.Action

end

section

namespace RotationWord.Action
noncomputable section

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Action J E) {w : List J} {r M n H : ℕ} {q δ : ℝ}

theorem shorten_once (c : {w : List J // w.length ≤ r} → Fin M)
    (hc : ∀ u v, c u = c v → A.close n u v)
    (hw : w.length ≤ r) (hl : M ≤ w.length) :
    ∃ v : List J, v.length < w.length ∧ A.close n v w := by
  let pre (i : Fin (w.length+1)) : {v : List J // v.length ≤ r} :=
    ⟨w.take i.val,by rw [List.length_take]; omega⟩
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => c (pre i))
    (by rw [Fintype.card_fin,Fintype.card_fin]; omega)
  have ordered : ∃ i j : Fin (w.length+1), i.val < j.val ∧ c (pre i) = c (pre j) := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨i,j,hij,he⟩ := ordered
  refine ⟨w.take i.val ++ w.drop j.val,?_,?_⟩
  · rw [List.length_append,List.length_take,List.length_drop]
    omega
  · have h := hc _ _ he
    have hx : A.rot w = A.rot (w.take j.val) * A.rot (w.drop j.val) := by
      rw [← rot_append,List.take_append_drop]
    rw [close,rot_append,hx,gap_right]
    exact h

theorem short_representative (c : {w : List J // w.length ≤ r} → Fin M)
    (hc : ∀ u v, c u = c v → A.close n u v)
    (he : Equivalence (fun u v : {w : List J // w.length ≤ r} => A.close n u v))
    (hw : w.length ≤ r) : ∃ v : List J, v.length < M ∧ v.length ≤ r ∧ A.close n v w := by
  let good (i : ℕ) := ∃ u : List J, u.length = i ∧ u.length ≤ r ∧ A.close n u w
  have h : ∃ i, good i := ⟨_,w,rfl,hw,he.refl ⟨w,hw⟩⟩
  classical
  obtain ⟨u,hk,hu,huw⟩ := Nat.find_spec h
  refine ⟨u,?_,hu,huw⟩
  by_contra! hl
  obtain ⟨v,hv,hvu⟩ := A.shorten_once c hc hu hl
  have hvr := hv.le.trans hu
  have hvw : A.close n v w :=
    he.trans (x := ⟨v,hvr⟩) (y := ⟨u,hu⟩) (z := ⟨w,hw⟩) hvu huw
  exact Nat.find_min h (hv.trans_eq hk) ⟨v,rfl,hvr,hvw⟩

theorem shift_bound (hq : ∀ a, ‖A.step a‖ ≤ q) (u : List J) :
    ‖A.shift u‖ ≤ (u.length:ℝ)*q := by
  induction u with
  | nil => simp [shift]
  | cons a u ih =>
    rw [shift,List.length_cons,Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    linarith only [hq a,ih]

end
end RotationWord.Action

end

section

namespace RotationWord
open Finset Twenty
noncomputable section
variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def readWord : ∀ j : ℕ, (Fin j → J) → List J
  | 0, _ => []
  | j+1, q => readWord j (fun i => q i.castSucc) ++ [q (Fin.last j)]

@[simp] lemma read_length (j : ℕ) (q : Fin j → J) : (readWord j q).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [readWord,ih]

lemma read_extend {j : ℕ} (q : Fin j → J) (a : J) :
    readWord (j+1) (extend q a) = readWord j q ++ [a] := by
  rw [readWord]
  simp only [extend,Fin.snoc_castSucc,Fin.snoc_last]

namespace Action
variable (A : Action J E)

variable [Fintype J] {t B δ : ℝ} {n m p r M H : ℕ} {w : J → ℝ}

end Action
end
end RotationWord

end

section

namespace RotationWord
open WordBall Finset
open scoped RealInnerProductSpace
noncomputable section

variable {J E F V : Type*} [Fintype J] [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Finset (Equiv.Perm V)} {n D s T d : ℕ} {h u : ℝ}

def signedWeight (w : J → ℝ) : J ⊕ J → ℝ := Sum.elim w (fun _ => 0)

end
end RotationWord

end

section

namespace RotationWord
open WordBall Walk Finset Real Module
open scoped RealInnerProductSpace
noncomputable section

variable {J F V : Type*} [Fintype J] [Fintype V] [DecidableEq V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Finset (Equiv.Perm V)} {n D s T d : ℕ} {h u : ℝ}

def walkHom (M : Walk.Model S F T) : Equiv.Perm V →* Rot F :=
  MonoidHom.mk' M.ρ (by
    intro g k
    ext x
    exact M.mul g k x)

end
end RotationWord

end

section

namespace RotationWord
open Walk WordBall Finset Real Module Five
open scoped RealInnerProductSpace
noncomputable section
variable {F V : Type*} [Fintype V] [DecidableEq V] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Finset (Equiv.Perm V)} {n D s T : ℕ} {u h : ℝ}

def defectNorm (U : Submodule ℝ F) (V : Rot F) : ℝ :=
  ‖U.starProjection.comp V.toLinearIsometry.toContinuousLinearMap -
    V.toLinearIsometry.toContinuousLinearMap.comp U.starProjection‖

end
end RotationWord

end

section

namespace Twenty.Tail
open Finset
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    {w : I → ℝ} {ε δ : ℝ}

theorem split_sum {F : Type*} [AddCommMonoid F] (g : I → Prop) [DecidablePred g] (f : I → F) :
    (∑ i ∈ univ.filter g, f i) + (∑ i, if g i then 0 else f i) = ∑ i, f i := by
  rw [sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : g i <;> simp [h]

theorem retained_mass (g : I → Prop) [DecidablePred g]
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (b : I → ℝ) (htail : (∑ i, if g i then 0 else w i * (1+b i^2)) ≤ δ) :
    1 ≤ (∑ i ∈ univ.filter g, w i) + δ ∧ (∑ i ∈ univ.filter g, w i) ≤ 1 := by
  have he := (split_sum g w).trans ht
  refine ⟨he.symm.trans_le (add_le_add_right (le_trans (sum_le_sum ?_) htail) _),?_⟩
  · intro i _
    split
    · exact le_rfl
    · exact le_mul_of_one_le_right (hw i) (le_add_of_nonneg_right (sq_nonneg _))
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hw i)).trans_eq ht

theorem retained_mean [NormedSpace ℝ E] (g : I → Prop) [DecidablePred g] (b : I → ℝ) (Y : I → E)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, ‖Y i‖ ≤ b i)
    (htail : (∑ i, if g i then 0 else w i * (1+b i^2)) ≤ δ)
    (hm : ‖∑ i, w i • Y i‖ ≤ ε) :
    ‖∑ i ∈ univ.filter g, w i • Y i‖ ≤ ε + δ := by
  have he := split_sum g (fun i => w i • Y i)
  have hv : ‖∑ i, if g i then (0:E) else w i • Y i‖ ≤ δ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans htail)
    intro i _
    split
    · rw [norm_zero]
    · rw [norm_smul,Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (by
        linarith only [hp i,sq_nonneg (b i-1),sq_nonneg (b i)]) (hw i)
  rw [eq_sub_of_add_eq he]
  exact (norm_sub_le _ _).trans (add_le_add hm hv)

theorem retained_second (g : I → Prop) [DecidablePred g] (b : I → ℝ) (Y : I → E)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, ‖Y i‖ ≤ b i)
    (htail : (∑ i, if g i then 0 else w i * (1+b i^2)) ≤ δ) :
    (∑ i, w i * ‖Y i‖^2) ≤ (∑ i ∈ univ.filter g, w i * ‖Y i‖^2) + δ := by
  refine (split_sum g (fun i => w i * ‖Y i‖^2)).symm.trans_le
    (add_le_add_right (le_trans (sum_le_sum ?_) htail) _)
  intro i _
  split
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (hp i) 2).trans
      (le_add_of_nonneg_left zero_le_one)) (hw i)

end Twenty.Tail

end

section

namespace Twenty.Tail
open Real
variable {D h m : ℝ} {d : ℕ}

theorem loss (hd : 1 ≤ d) (hD : 100 ≤ D) (hh : 1 ≤ h*D)
    (hm : 1 ≤ m + D^(-9:ℝ)) :
    0 < m ∧
    D^(-10:ℝ) + D^(-9:ℝ) ≤ m * D^(-8:ℝ) ∧
    2/5*((d:ℝ)*h) + D^(-9:ℝ) ≤ (d:ℝ)*h/2 - 3*D^(-10:ℝ) ∧
    6*h + 3*D^(-10:ℝ) ≤ m*(7*h) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hD' : 1 ≤ D := by linarith only [hD]
  have hD₀ : 0 < D := zero_lt_one.trans_le hD'
  have hp : 0 ≤ D^(-9:ℝ) := by positivity
  have he : D^(-10:ℝ) ≤ D^(-9:ℝ) := rpow_le_rpow_of_exponent_le hD' (by norm_num)
  have ha : D*(D^(-9:ℝ)) = D^(-8:ℝ) := by
    rw [show (-8:ℝ) = 1 + (-9:ℝ) by norm_num,rpow_add hD₀,rpow_one]
  have hb : D^2*D^(-9:ℝ) ≤ 1 := by
    rw [← rpow_natCast,← rpow_add hD₀]
    exact rpow_le_one_of_one_le_of_nonpos hD' (by norm_num)
  have hc : 100*D^(-9:ℝ) ≤ D^(-8:ℝ) :=
    (mul_le_mul_of_nonneg_right hD hp).trans_eq ha
  have he₁ : D^(-8:ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hD' (by norm_num)
  have he₂ : D^(-8:ℝ) ≤ h := by
    rw [← ha]
    apply le_of_mul_le_mul_right _ hD₀
    linarith only [hb,hh]
  have hm' : 99/100 ≤ m := by linarith only [hc,he₁,hm]
  have hh' : 0 ≤ h := (show 0 ≤ D^(-8:ℝ) by positivity).trans he₂
  refine ⟨by linarith only [hm'],?_,?_,?_⟩
  · linarith only [he,hc,hp,mul_le_mul_of_nonneg_right hm'
      (show 0 ≤ D^(-8:ℝ) by positivity)]
  · linarith only [he,hc,hp,he₂,mul_le_mul_of_nonneg_right hd' hh']
  · linarith only [he,hc,hp,he₂,mul_le_mul_of_nonneg_right hm' hh']

end Twenty.Tail

end

section

namespace Four
open Finset Law Five
noncomputable section
variable {J V : Type*} [Fintype J] [Fintype V] [DecidableEq V] {s : ℕ}

theorem trial_marginal (w H : J → ℝ) (ht : ∑ j, w j = 1) (b : Fin s) :
    (∑ a : Fin s → J, trials w a * H (a b)) = ∑ j, w j * H j := by
  let f := fun (i : Fin s) (j : J) => w j * (if i = b then H j else 1)
  have h : (∏ i, ∑ j, f i j) = ∑ j, w j * H j := by
    rw [prod_eq_single b]
    · simp [f]
    · intro i _ hi
      simp [f,hi,ht]
    · simp
  rw [← h,Fintype.prod_sum (κ := fun _ : Fin s => J) f]
  refine sum_congr rfl fun a _ => ?_
  unfold f trials
  rw [prod_mul_distrib]
  simp

theorem trials_cost (w H : J → ℝ) (ht : ∑ j, w j = 1) :
    (∑ a : Fin s → J, trials w a * ∑ i, H (a i)) = (s:ℝ) * ∑ j, w j * H j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have he := trial_marginal (s := s) w H ht
  simp_rw [he]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]

def testError (ν : Prob V) (f : V → ℕ) (a : Equiv.Perm V → V → ℕ) : ℝ :=
  ν.E fun g => ∑ x, |(f x:ℝ) - a g (g x)|

end
end Four

end

section

namespace Four
open Finset Five Law
noncomputable section

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V] {s C : ℕ}

abbrev LabelSet (I : Type*) (s : ℕ) := I ⊕ (Fin s × Fin 5)

def labels (P : I → V) (Z : J → Fin 5 → V) (q : Fin s → J) :
    Fin (Fintype.card (LabelSet I s)) → V :=
  (Sum.elim P (fun a : Fin s × Fin 5 => Z (q a.1) a.2)) ∘
    (Fintype.equivFin (LabelSet I s)).symm

def predict (A : (I → V) → (Fin 5 → V) → V → ℕ)
    (Q : Fin (Fintype.card (LabelSet I s)) → V) (x : V) (i : Fin s) : ℕ :=
  let L := Q ∘ Fintype.equivFin (LabelSet I s)
  A (fun j => L (.inl j)) (fun k => L (.inr (i,k))) x

end
end Four

end

section

namespace Four
open Finset Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def incoming (A : Finset (V × V)) (U : Finset V) (h : Perm V) (x : V) : ℕ :=
  ∑ z ∈ U, if (h z,h x) ∈ A then 1 else 0

def rowChange (A B : Finset (V × V)) (h : Perm V) (z : V) : ℝ :=
  ∑ x, |bit A (z,x) - bit B (h z,h x)|

def setChange (U W : Finset V) (g : Perm V) : ℝ :=
  ∑ z, |bit U z - bit W (g z)|

def rowBound (A : Finset (V × V)) (D : ℝ) : Prop :=
  ∀ z, ((univ.filter (fun x => (z,x) ∈ A)).card:ℝ) ≤ D

theorem incoming_eq (A : Finset (V × V)) (U : Finset V) (h : Perm V) (x : V) :
    (incoming A U h x:ℝ) = ∑ z, bit U z * bit A (h z,h x) := by
  unfold incoming bit
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]
  conv_rhs => rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem row_total {C : Finset (V × V)} {D : ℝ} (hc : rowBound C D)
    (g : Perm V) (z : V) : ∑ x, bit C (g z,g x) ≤ D := by
  rw [Equiv.sum_comp g (fun y => bit C (g z,y))]
  unfold bit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact hc _

lemma entry_change (a b c u v : ℝ) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    |u*b-v*c| ≤ u*(|a-b|+|a-c|) + |u-v| * c := by
  calc
    _ = |u*(b-c)+(u-v)*c| := by ring_nf
    _ ≤ |u*(b-c)| + |(u-v)*c| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hc]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hu) le_rfl
      rw [abs_sub_comm a b]
      exact abs_sub_le _ _ _

theorem change_counts (A B C : Finset (V × V)) (U W : Finset V) (h g : Perm V)
    {D : ℝ} (hc : rowBound C D) :
    (∑ x, |(incoming B U h x:ℝ) - incoming C W 1 (g x)|) ≤
      (∑ z ∈ U, rowChange A B h z) + (∑ z ∈ U, rowChange A C g z) + D*setChange U W g := by
  let cost (z x : V) :=
    bit U z * (|bit A (z,x) - bit B (h z,h x)| + |bit A (z,x) - bit C (g z,g x)|) +
      |bit U z - bit W (g z)| * bit C (g z,g x)
  have hx (x : V) : |(incoming B U h x:ℝ) - incoming C W 1 (g x)| ≤ ∑ z, cost z x := by
    rw [incoming_eq,incoming_eq]
    simp only [Perm.one_apply]
    rw [← Equiv.sum_comp g (fun y => bit W y * bit C (y,g x)),← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    unfold cost
    apply entry_change <;> unfold bit <;> split <;> norm_num
  have hz (z : V) : (∑ x, cost z x) ≤
      (if z ∈ U then rowChange A B h z + rowChange A C g z else 0) +
        D * |bit U z - bit W (g z)| := by
    unfold cost rowChange
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
    have ht := mul_le_mul_of_nonneg_left (row_total hc g z) (abs_nonneg (bit U z - bit W (g z)))
    rw [mul_comm _ D] at ht
    refine add_le_add ?_ ht
    by_cases hu : z ∈ U <;> simp [bit,hu]
  refine (sum_le_sum (s := univ) fun x _ => hx x).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := univ) fun z _ => hz z).trans_eq ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,← mul_sum]
  rfl

end
end Four

end

section

namespace Four
open Finset Equiv LowDegree Law Five
noncomputable section

abbrev Family (V : Type*) := Tuple V 5 → Finset (V × V)
abbrev Draw (V : Type*) := Tuple V 5 × Perm V
variable {V : Type*} [Fintype V] [DecidableEq V]

def graphWeight (p : Prob V) (a : Draw V) : ℝ :=
  (Fintype.card (Tuple V 5):ℝ)⁻¹ * p.w a.2

def edgeCost (A : Family V) (a : Draw V) (z : V) : ℝ :=
  rowChange (A a.1) (A (onTuple 5 a.2 a.1)) a.2 z

def rowMean (A : Family V) (p : Prob V) (z : V) : ℝ :=
  ∑ a, graphWeight p a * edgeCost A a z

end
end Four

end

section

namespace Four
open Finset Equiv LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def graphTest (A : Family V) (U : Finset V) (a : Draw V) (x : V) : ℕ :=
  incoming (A (onTuple 5 a.2 a.1)) U a.2 x

def prediction (A : Family V) (W : Perm V → Finset V) (a : Draw V) (g : Perm V) (y : V) : ℕ :=
  incoming (A (onTuple 5 g a.1)) (W g) 1 y

def predictionCost (A : Family V) (σ ν : Prob V) (U : Finset V)
    (W : Perm V → Finset V) : ℝ :=
  ∑ a, graphWeight σ a * testError ν (graphTest A U a) (prediction A W a)

end
end Four

end

section

namespace Four
open Finset Law Equiv Five LowDegree
open scoped Classical
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {C s : ℕ}

def testLabels (a : Draw V) : Fin 5 → V := a.1

def lookupGraph (A : Family V) (Z : Fin 5 → V) : Finset (V × V) :=
  if h : Function.Injective Z then A ⟨Z,h⟩ else ∅

omit [Fintype V] in
lemma lookup_image (A : Family V) (Z : Tuple V 5) (g : Perm V) :
    lookupGraph A (g ∘ Z) = A (onTuple 5 g Z) := by
  unfold lookupGraph
  rw [dite_eq_left (g.injective.comp Z.injective)]
  rfl

def graphDecoder (A : Family V) (R : (I → V) → Finset V)
    (Y : I → V) (Z : Fin 5 → V) : V → ℕ :=
  incoming (lookupGraph A Z) (R Y) 1

def pairFailure (A : Family V) (σ : Prob V) (U : Finset V) (x y : V) : ℝ :=
  (Fintype.card (Tuple V 5):ℝ)⁻¹ * ∑ Z, σ.E (fun h =>
    if incoming (A Z) U h x = incoming (A Z) U h y then (1:ℝ) else 0)

end
end Four

end

section

namespace Four
open Finset LowDegree Law Five Equiv
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

theorem choose_trial (w c : I → ℝ) (H : Finset I) {b : ℝ} (hb : 0 < b)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (hh : 1/2 ≤ ∑ i ∈ H, w i)
    (he : ∑ i, w i * c i ≤ b/3) :
    ∃ i ∈ H, c i ≤ b := by
  by_contra! h
  have h' : 1/2 * b ≤ ∑ i, w i * c i := by
    refine (mul_le_mul_of_nonneg_right hh hb.le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (hw i)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (hw i) (hc i))
  linarith only [h',hb,he]

end
end Four

end

end BabaiDiameter
