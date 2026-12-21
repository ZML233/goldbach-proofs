import Conjectures.Cuts.Refute7e056058e0767656293a7779.P013

noncomputable section
open scoped Classical
open Finset Filter
namespace R3
/- The attachment estimate of Section 2 in Hexagon 2612.02598v2.
   We integrate against a leaf mask directly, so that the cost of each
   forbidden event need only be bounded in the masked average. -/
namespace AttachOps
open Real (exp)
open PairStar

private lemma prices {t : ℕ} {b p₀ : ℝ} (ht : 10 ≤ t)
    (hb : b = ((1000*(t:ℝ))^8)⁻¹) (hp : p₀ = (10000*(t:ℝ)^3)⁻¹) :
    0 < b ∧ b ≤ 1/100 ∧ 8*b ≤ 1/10 ∧ (10*(t:ℝ))^5*(8*b) ≤ 1/10 ∧
    0 ≤ (1+b)*(5*p₀)+b ∧ (t:ℝ)^3*((1+b)*(5*p₀)+b) ≤ 1/4 := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  have hb' : 0 < b := by rw [hb]; positivity
  have hp' : 0 < p₀ := by rw [hp]; positivity
  have ht8 : (1000*(t:ℝ))^8*b = 1 := by
    rw [hb, mul_inv_cancel₀ (by positivity)]
  have hs : (t:ℝ)^8*b ≤ 1/(10^12) := by
    rw [mul_pow] at ht8
    linarith only [ht8]
  have h₃ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht'
    (by decide : 3 ≤ 8)) hb'.le).trans hs
  have h₅ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht'
    (by decide : 5 ≤ 8)) hb'.le).trans hs
  have h₀ := (le_mul_of_one_le_left hb'.le (one_le_pow₀ ht')).trans hs
  have he : 10000*(t:ℝ)^3*p₀ = 1 := by rw [hp, mul_inv_cancel₀ (by positivity)]
  refine ⟨hb', by linarith only [h₀], by linarith only [h₀], ?_, by positivity, ?_⟩
  · rw [mul_pow]
    linarith only [h₅]
  · have h₁ : 1+b ≤ 2 := by linarith only [h₀]
    have h₂ := mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ (t:ℝ)^3 * (5*p₀) by positivity)
    linarith only [h₃, he, h₂]

private lemma budget {t : ℕ} {b L R H : ℝ} (ht : 10 ≤ t)
    (hb : 0 < b) (hl : 1 ≤ L) (hr : 1 ≤ R)
    (hh : (10000*((t:ℝ)+L+R+1/b))^8 ≤ H) :
    (100*((t:ℝ)+L+(R+2)+1/(8*b)))^5 ≤ H/2 ∧
    exp (-H) ≤ 1/2*exp (-(H/2)) ∧ (t:ℝ)^3*exp (-H) ≤ exp (-(R+2)) := by
  let X := (t:ℝ)+L+R+1/b
  have ht' : 10 ≤ (t:ℝ) := by exact_mod_cast ht
  have h₀ : 0 < 1/b := by positivity
  have hx : 10 ≤ X := by unfold X; linarith
  have htX : (t:ℝ) ≤ X := by unfold X; linarith
  have hrX : R ≤ X := by unfold X; linarith
  have hl₀ : 10000*X ≤ H := (le_self_pow₀ (by linarith : 1 ≤ 10000*X)
    (by decide : 8 ≠ 0)).trans hh
  refine ⟨?_,?_,?_⟩
  · have hi : 1/(8*b) ≤ 1/b := one_div_le_one_div_of_le hb (by linarith)
    have hy : 100*((t:ℝ)+L+(R+2)+1/(8*b)) ≤ 10000*X := by unfold X; linarith
    have hy' : 2*(10000*X)^5 ≤ H := by
      have h : 2*(10000*X)^5 ≤ (10000*X)^6 := by
        rw [pow_succ _ 5, mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact h.trans ((pow_le_pow_right₀ (by linarith : 1 ≤ 10000*X)
        (by decide : 6 ≤ 8)).trans hh)
    exact (pow_le_pow_left₀ (by positivity) hy 5).trans (by linarith)
  · have h : 2 ≤ exp (H/2) := by linarith [Real.add_one_le_exp (H/2)]
    have hp := mul_le_mul_of_nonneg_right h (Real.exp_pos (-H)).le
    rw [← Real.exp_add, show H/2 + -H = -(H/2) by ring] at hp
    linarith
  · have h : (t:ℝ) ≤ exp t := by linarith [Real.add_one_le_exp t]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 3)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    norm_num
    linarith

variable {W J V A : Type} [Fintype W]

private def bias (π : Prob W) (G : W → ℝ) (hg : ∀ w, 0 ≤ G w)
    (h : 0 < π.avg G) : Prob W where
  w w := π.w w * G w / π.avg G
  nn w := div_nonneg (mul_nonneg (π.nn w) (hg w)) h.le
  total := by
    rw [← Finset.sum_div]
    exact div_self h.ne'

private lemma bias_avg (π : Prob W) (G : W → ℝ) (hg : ∀ w, 0 ≤ G w)
    (h : 0 < π.avg G) (f : W → ℝ) :
    (bias π G hg h).avg f = π.avg (fun w => G w * f w) / π.avg G := by
  simp only [Prob.avg, bias, div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc]

private lemma avg_congr (π : Prob W) {f g : W → ℝ} (h : ∀ w, f w = g w) :
    π.avg f = π.avg g := congrArg _ (funext h)

private lemma norm_hi {b x : ℝ} (hb : 0 < b) (hb' : b ≤ 1/100) (hx : |x-1| ≤ b) :
    1/2 ≤ x ∧ (1-8*b)*x ≤ 1-b ∧ (1+b)*x+b ≤ (1+8*b/2)*x ∧
    3/4 ≤ (1-1/10)*x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h : 1/2 ≤ x := by linarith
  refine ⟨h, ?_, ?_, ?_⟩ <;> nlinarith

private lemma coordinate_pos [Fintype J] [DecidableEq J] [Fintype V]
    {ν : J → Prob V} {x : J → V}
    (hx : 0 < (Prob.pi ν).w x) (j : J) : 0 < (ν j).w (x j) := by
  rcases ((ν j).nn (x j)).eq_or_lt with h|h
  · exact False.elim (hx.ne' (prod_eq_zero (mem_univ j) h.symm))
  exact h

variable [Fintype J] [DecidableEq J] [Fintype V]

private lemma bias_upper {π : Prob W} {ν : J → Prob V} {G : W → ℝ}
    {T : J → W → V → ℝ} {b H : ℝ}
    (hg : ∀ w, 0 ≤ G w) (hp : 0 < π.avg G) (hhalf : 1/2 ≤ π.avg G)
    (hmul : (1+b)*π.avg G+b ≤ (1+8*b/2)*π.avg G)
    (hsharp : exp (-H) ≤ 1/2*exp (-(H/2)))
    (hpack : ∀ (S U : Finset J) (D : (J → V) × (J → V) → ℝ), Mask D →
      ((Prob.pi ν).prod (Prob.pi ν)).avg
        (fun x => D x * π.avg (fun w =>
          G w * (val T S x.1 w * val T U x.2 w))) ≤
      ((1+b)*π.avg G+b) * ((Prob.pi ν).prod (Prob.pi ν)).avg D + exp (-H)) :
    DoubleUpper (bias π G hg hp) ν T (8*b) (H/2) := by
  intro S U D hd
  let P := (Prob.pi ν).prod (Prob.pi ν)
  let f := fun x : (J → V) × (J → V) => π.avg (fun w =>
    G w * (val T S x.1 w * val T U x.2 w))
  have heq : (P.avg fun x => D x * Z2 (bias π G hg hp) T S U x.1 x.2) =
      (P.avg fun x => D x * f x) / π.avg G := by
    unfold Z2
    simp only [f,bias_avg,div_eq_mul_inv,←mul_assoc,Prob.avg_mul]
  rw [heq]
  apply (div_le_iff₀ hp).mpr
  refine (hpack S U D hd).trans ?_
  have hmain := mul_le_mul_of_nonneg_right hmul (P.avg_nonneg (f := D) fun x => (hd x).1)
  have htail := hsharp.trans (mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le)
  change ((1+b)*π.avg G+b) * P.avg D + exp (-H) ≤ ((1+8*b/2)*P.avg D+exp (-(H/2)))*π.avg G
  linarith only [hmain,htail]

private lemma weighted_large {π : Prob W} {ν : J → Prob V} {G : W → ℝ}
    {T : J → W → V → ℝ} {M : (J → V) → ℝ}
    {t : ℕ} {L R b H : ℝ} (ht : 10 ≤ t) (hj : Fintype.card J ≤ t)
    (hl : 1 ≤ L) (hr : 1 ≤ R)
    (hb : 0 < b) (hb' : 8*b ≤ 1/10)
    (hsmall : (10*(t:ℝ))^5*(8*b) ≤ 1/10)
    (hh : (100*((t:ℝ)+L+(R+2)+1/(8*b)))^5 ≤ H/2)
    (hc : Cap T L) (hm : Mask M)
    (hg : ∀ w, 0 ≤ G w) (hp : 0 < π.avg G)
    (hsingle : (1-8*b)*π.avg G ≤ 1-b)
    (hmain : 3/4 ≤ (1-1/10)*π.avg G)
    (hone : ∀ j x, 0 < (ν j).w x → 1-b ≤ π.avg (fun w => G w * T j w x))
    (hup : DoubleUpper (bias π G hg hp) ν T (8*b) (H/2)) :
    3/4 * (Prob.pi ν).avg M - exp (-(R+2)) ≤
      (Prob.pi ν).avg (fun x => M x * π.avg (fun w => G w * val T univ x w)) := by
  let P := bias π G hg hp
  let D := fun x : J → V =>
    (∀ j ∈ (univ : Finset J), 1-8*b ≤ P.avg (fun w => T j w (x j))) ∧
      (10*(t:ℝ))^5*(8*b) < |Z P T univ x - 1|
  have hD : (Prob.pi ν).mass D ≤ exp (-(R+2)) :=
    pair_star_masked P ν T univ t L (R+2) (8*b) (H/2)
      (by simpa using hj) (by omega) hl (by linarith) (by positivity) hb' hh hc hup
  apply sub_le_iff_le_add.mpr
  refine le_trans ?_ (add_le_add le_rfl hD)
  rw [Prob.mass, ← Prob.avg_add, ← Prob.avg_const_mul]
  refine Prob.avg_mono_w _ fun x hx => ?_
  by_cases h : D x
  · rw [ite_eq_left h]
    have hi : 0 ≤ π.avg (fun w => G w * val T univ x w) :=
      π.avg_nonneg fun w => mul_nonneg (hg w) (val_nonneg hc _ _ _)
    linarith only [(hm x).2,mul_nonneg (hm x).1 hi]
  rw [ite_eq_right h,add_zero,mul_comm (3/4)]
  apply mul_le_mul_of_nonneg_left _ (hm x).1
  have hpx : ∀ j ∈ univ, 1-8*b ≤ P.avg (fun w => T j w (x j)) := by
    intro j _
    unfold P
    rw [bias_avg, le_div_iff₀ hp]
    exact hsingle.trans (hone j _ (coordinate_pos hx j))
  have he : |Z P T univ x - 1| ≤ 1/10 :=
    (le_of_not_gt (fun h' => h ⟨hpx,h'⟩)).trans hsmall
  have hz : 1-1/10 ≤ Z P T univ x := by linarith only [(abs_le.mp he).1]
  unfold Z P at hz
  rw [bias_avg, le_div_iff₀ hp] at hz
  exact hmain.trans hz

private lemma avoid_prod {U : Type} (S : Finset U) (b : U → ℝ)
    (hb : ∀ a, 0 ≤ b a ∧ b a ≤ 1) :
    1 - ∑ a ∈ S, b a ≤ ∏ a ∈ S, (1-b a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha,prod_insert ha]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hb a).2))
    nlinarith only [mul_nonneg (hb a).1 (sum_nonneg (s := S) (fun j _ => (hb j).1))]

private lemma avoid_avg [Fintype A] (π : Prob W) (U : W → ℝ) (bad : A → W → ℝ)
    (hU : ∀ w, 0 ≤ U w) (hb : ∀ a w, 0 ≤ bad a w ∧ bad a w ≤ 1) :
    π.avg U - ∑ a, π.avg (fun w => U w * bad a w) ≤
      π.avg (fun w => U w * ∏ a, (1 - bad a w)) := by
  rw [← π.avg_sum univ (fun a w => U w * bad a w), ← π.avg_sub]
  apply π.avg_mono
  intro w
  rw [← Finset.mul_sum]
  simpa only [mul_sub,mul_one] using
    mul_le_mul_of_nonneg_left (avoid_prod univ (fun a => bad a w) (fun a => hb a w)) (hU w)

section
variable {X : Type} [Fintype X] [Fintype A]

private lemma sum_cost (μ : Prob X) (M : X → ℝ)
    (price : A → X → ℝ) (fee : A → X → ℝ)
    {t : ℕ} {b p H R : ℝ} (ha : Fintype.card A ≤ t^3)
    (hb : 0 < b) (hm : Mask M)
    (hc₀ : 0 ≤ (1+b)*(5*p)+b)
    (hc : (t:ℝ)^3*((1+b)*(5*p)+b) ≤ 1/4)
    (he : (t:ℝ)^3 * exp (-H) ≤ exp (-(R+2)))
    (hp : ∀ a, μ.avg (fun x => M x * price a x) ≤ 5*p * μ.avg M)
    (hfee : ∀ a, μ.avg (fun x => M x * fee a x) ≤
      (1+b) * μ.avg (fun x => M x * price a x) + b * μ.avg M + exp (-H)) :
    (∑ a, μ.avg (fun x => M x * fee a x)) ≤
      1/4 * μ.avg M + exp (-(R+2)) := by
  have hM := μ.avg_nonneg (f := M) fun x => (hm x).1
  have hN : (Fintype.card A:ℝ) ≤ (t:ℝ)^3 := by exact_mod_cast ha
  calc
    _ ≤ ∑ _a : A, (((1+b)*(5*p)+b)*μ.avg M + exp (-H)) := by
      refine sum_le_sum fun a _ => ?_
      linarith only [hfee a, mul_le_mul_of_nonneg_left (hp a) (by positivity : 0 ≤ 1+b)]
    _ = (Fintype.card A:ℝ) * (((1+b)*(5*p)+b)*μ.avg M + exp (-H)) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (t:ℝ)^3 * (((1+b)*(5*p)+b)*μ.avg M + exp (-H)) :=
      mul_le_mul_of_nonneg_right hN (add_nonneg (mul_nonneg hc₀ hM) (Real.exp_pos _).le)
    _ ≤ _ := by
      rw [mul_add, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hc hM) he

private lemma avoided (π : Prob W) (μ : Prob X) (M : X → ℝ)
    (U : X → W → ℝ) (bad : A → W → X → ℝ)
    (hm : Mask M) (hu : ∀ x w, 0 ≤ U x w) (hb : ∀ a w x, 0 ≤ bad a w x ∧ bad a w x ≤ 1) :
    μ.avg (fun x => M x * π.avg (U x)) -
      ∑ a, μ.avg (fun x => M x * π.avg (fun w => U x w * bad a w x)) ≤
      μ.avg (fun x => M x * π.avg (fun w => U x w * ∏ a, (1 - bad a w x))) := by
  rw [← μ.avg_sum univ (fun a x => M x * π.avg (fun w => U x w * bad a w x)), ← μ.avg_sub]
  apply μ.avg_mono
  intro x
  rw [← Finset.mul_sum, ← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (avoid_avg π (U x) (fun a w => bad a w x) (hu x) (fun a w => hb a w x)) (hm x).1

private lemma spare (R : ℝ) : 2 * exp (-(R+2)) ≤ exp (-R) := by
  have h := mul_le_mul_of_nonneg_right
    (show 2 ≤ exp 2 by linarith [Real.add_one_le_exp 2]) (Real.exp_pos (-(R+2))).le
  rwa [← Real.exp_add, show 2+ -(R+2) = -R by ring] at h

end
end AttachOps
section
variable {W J V A : Type} [Fintype W] [Fintype J] [DecidableEq J] [Fintype V] [Fintype A]

theorem attachment (π : Prob W) (ν : J → Prob V) (G : W → ℝ)
    (T : J → W → V → ℝ) (M : (J → V) → ℝ)
    (bad : A → W → (J → V) → ℝ) (price : A → (J → V) → ℝ)
    (t : ℕ) (L R b p₀ H : ℝ) (ht : 10 ≤ t) (hj : Fintype.card J ≤ t)
    (ha : Fintype.card A ≤ t^3) (hl : 1 ≤ L) (hr : 1 ≤ R)
    (hb : b = ((1000*(t:ℝ))^8)⁻¹) (hp : p₀ = (10000*(t:ℝ)^3)⁻¹)
    (hh : (10000*((t:ℝ)+L+R+1/b))^8 ≤ H)
    (hc : PairStar.Cap T L) (hm : Mask M)
    (hg : ∀ w, 0 ≤ G w) (hg1 : |π.avg G - 1| ≤ b)
    (hone : ∀ j x, 0 < (ν j).w x → 1-b ≤ π.avg (fun w => G w * T j w x))
    (hbad : ∀ a w x, 0 ≤ bad a w x ∧ bad a w x ≤ 1)
    (hprice : ∀ a, (Prob.pi ν).avg (fun x => M x * price a x) ≤
      5*p₀ * (Prob.pi ν).avg M)
    (hpack : ∀ (S U : Finset J) (D : (J → V) × (J → V) → ℝ), Mask D →
      ((Prob.pi ν).prod (Prob.pi ν)).avg
        (fun x => D x * π.avg (fun w =>
          G w * (PairStar.val T S x.1 w * PairStar.val T U x.2 w))) ≤
      ((1+b)*π.avg G+b) * ((Prob.pi ν).prod (Prob.pi ν)).avg D + Real.exp (-H))
    (hmark : ∀ a, (Prob.pi ν).avg
        (fun x => M x * π.avg (fun w => G w * PairStar.val T univ x w * bad a w x)) ≤
      (1+b) * (Prob.pi ν).avg (fun x => M x * price a x) +
      b * (Prob.pi ν).avg M + Real.exp (-H)) :
    (Prob.pi ν).avg (fun x => M x * π.avg (fun w =>
      G w * PairStar.val T univ x w * ∏ a, (1 - bad a w x))) ≥
      (1/2) * (Prob.pi ν).avg M - Real.exp (-R) := by
  obtain ⟨hb₀,hb₁,hb₂,hsmall,hc₀,hc₁⟩ := AttachOps.prices ht hb hp
  obtain ⟨hh',hs₁,hs₂⟩ := AttachOps.budget ht hb₀ hl hr hh
  obtain ⟨hhf,h₁,h₂,hmn⟩ := AttachOps.norm_hi hb₀ hb₁ hg1
  have hpos : 0 < π.avg G := by linarith only [hhf]
  have hu := AttachOps.bias_upper hg hpos hhf h₂ hs₁ hpack
  have hmain := AttachOps.weighted_large ht hj hl hr hb₀ hb₂ hsmall hh' hc hm hg
    hpos h₁ hmn hone hu
  let U := fun x w => G w * PairStar.val T univ x w
  have hfee := AttachOps.sum_cost (Prob.pi ν) M price
    (fun a x => π.avg (fun w => U x w * bad a w x))
    ha hb₀ hm hc₀ hc₁ hs₂ hprice hmark
  have hkeep := AttachOps.avoided π (Prob.pi ν) M U bad hm
    (fun x w => mul_nonneg (hg w) (PairStar.val_nonneg hc _ _ _)) hbad
  refine ge_trans hkeep ?_
  refine le_trans ?_ (sub_le_sub hmain hfee)
  linarith only [AttachOps.spare R]
end
end R3

end

/-! One-leaf products for the attachment argument in Sections 2, 8 and 11
of Hexagon 2612.02598v2. The coordinate i is reserved for the leaf.
The centre is still sampled on all coordinates and ignores i. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.PacketAttach
open Params

variable {I J V : Type} [DecidableEq I]

def rest (i : I) (E : Finset (Finset I)) := E.filter (fun e => i ∉ e)
def arms (i : I) (E : Finset (Finset I)) := E.filter (fun e => i ∈ e)

def base (K F : Fac I V) (E T : Finset (Finset I)) (i : I) (z : I → V) : ℝ :=
  mulF K (rest i E) z * mulF F (rest i T) z

def arm (K F : Fac I V) (E T : Finset (Finset I)) (i : I) (z : I → V) (v : V) : ℝ :=
  mulF K (arms i E) (Function.update z i v) * mulF F (arms i T) (Function.update z i v)

def factor (K F : Fac I V) (E T : Finset (Finset I)) (i : I)
    (c : J → (I → V) → V → ℝ) (j : J) (z : I → V) (v : V) : ℝ :=
  arm K F E T i z v * c j z v

def small (p : ℕ) : ℝ := ((1000*(t p:ℝ))^8)⁻¹
def cost (p : ℕ) : ℝ := (10000*(t p:ℝ)^3)⁻¹

variable [Fintype I] [Fintype V]

structure Tests (p : ℕ) (ν : I → Prob V) (K F : Fac I V) (E T : Finset (Finset I)) : Prop where
  ku : ∀ e ∈ E, KU ν K e (1+delta p) (sharp p)
  fu : ∀ f ∈ T, FU ν K F f (1+delta p) (middle p) (sharp p)

def Estimate (p : ℕ) : Prop :=
  ∀ {I J A V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype A] [Fintype V] [Nonempty V]
    (ν : I → Prob V) (ξ : J → Prob V) (K F : Fac I V) (E T : Finset (Finset I))
    (i : I) (c : J → (I → V) → V → ℝ) (M : (J → V) → ℝ)
    (u : A → I) (j l : A → J) (B : A → V → V → V → ℝ) (R : ℝ),
    Fintype.card I ≤ t p → Fintype.card J ≤ t p → Fintype.card A ≤ (t p)^3 →
    1 ≤ R → R ≤ errorExp p + 10 →
    SimpleScopes E T → BoundedFac K E (cap p) → BoundedFac F T (sc p 9) →
    Tests p ν K F E T → (∀ j, Tests p (Function.update ν i (ξ j)) K F E T) →
    (∀ j z v, 0 ≤ c j z v ∧ c j z v ≤ 1) → Mask M →
    (∀ a, u a ≠ i ∧ {i,u a} ∈ E ∧ j a ≠ l a) →
    (∀ a y v w, 0 ≤ B a y v w ∧ B a y v w ≤ 1) →
    |(Prob.pi ν).avg (base K F E T i) - 1| ≤ small p →
    (∀ j v, 0 < (ξ j).w v →
      1-small p ≤ (Prob.pi ν).avg (fun z => base K F E T i z * factor K F E T i c j z v)) →
    (∀ a, (Prob.pi ξ).avg (fun x => M x *
      response (ν (u a)) (pairAt K i (u a)) (B a) (x (j a)) (x (l a))) ≤
      5 * cost p * (Prob.pi ξ).avg M) →
    (Prob.pi ξ).avg (fun x => M x * (Prob.pi ν).avg (fun z =>
      base K F E T i z * PairStar.val (factor K F E T i c) univ x z *
      ∏ a, (1 - B a (z (u a)) (x (j a)) (x (l a))))) ≥
      1/2 * (Prob.pi ξ).avg M - Real.exp (-R)

end R3.PacketAttach

end

/-! Restriction to a trial event and the upper estimate for its cost. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {A : OptProblem I V} {K M : Fac I V} {L : ℝ}

private def predField (A : OptProblem I V) (K : Fac I V) (L : ℝ) : Fac I V :=
  fun S x => if S ∈ A.edges then K S x * Real.exp (-L) else 1

private theorem edge_sub (A : OptProblem I V) : A.edges ⊆ A.scopes :=
  subset_union_left

private theorem pred_prod (A : OptProblem I V) (K : Fac I V) (L : ℝ) (x : I → V) :
    mulF (predField A K L) A.scopes x =
      mulF K A.edges x * Real.exp (-(A.edges.card:ℝ)*L) := by
  unfold predField mulF
  rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr (edge_sub A), prod_mul_distrib,
    prod_const, ← Real.exp_nat_mul, mul_neg, neg_mul]

private theorem pred_log (A : OptProblem I V) (K : Fac I V) (L : ℝ)
    (x : I → V) (hx : ∀ e ∈ A.edges, 0 < K e x) :
    A.logH (predField A K L) x =
      (∑ e ∈ A.edges, Real.log (K e x)) - A.edges.card*L := by
  have h (S : Finset I) : Real.log (predField A K L S x) =
      if S ∈ A.edges then Real.log (K S x) - L else 0 := by
    unfold predField
    split
    next hs => rw [Real.log_mul (hx S hs).ne' (Real.exp_pos _).ne',Real.log_exp,sub_eq_add_neg]
    exact Real.log_one
  unfold OptProblem.logH
  simp only [h,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (edge_sub A),
    sum_sub_distrib,sum_const,nsmul_eq_mul]

private theorem pred_field (hk : BoundedFac K A.edges L) :
    A.field (predField A K L) := by
  intro S _
  by_cases hs : S ∈ A.edges
  · refine ⟨fun x y he => ?_,fun x => ?_⟩
    · simp only [predField,hs,ite_true,(hk S hs).1 x y he]
    · rw [predField, ite_eq_left hs]
      refine ⟨mul_nonneg ((hk S hs).2 x).1 (Real.exp_pos _).le,?_⟩
      exact (mul_le_mul_of_nonneg_right ((hk S hs).2 x).2 (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  · simp [Depends,Mask,predField,hs]

private theorem pred_lower (ha : A.Good) (hk : BoundedFac K A.edges L)
    (hbound : A.prior.avg (mulF K A.edges) ≤ 2)
    (htiny : A.η * (A.edges.card:ℝ) * L ≤ 1)
    (Q : Prob (I → V)) (hq : Q.ac A.prior)
    (hpos : ∀ x, 0 < Q.w x → ∀ e ∈ A.edges, 0 < K e x) :
    Q.avg (fun x => ∑ e ∈ A.edges, Real.log (K e x)) - 2 ≤ A.G₀ Q := by
  obtain ⟨x,hx⟩ := Q.pos_some
  have hm : 0 < A.prior.avg (mulF K A.edges) :=
    sum_pos' (fun y _ => mul_nonneg (A.prior.nn y)
      (prod_nonneg fun e he => ((hk e he).2 y).1))
      ⟨x,mem_univ x,mul_pos (Prob.ac_pos hq hx) (prod_pos fun e he => hpos x hx e he)⟩
  have hn : A.norm (predField A K L) =
      A.prior.avg (mulF K A.edges) * Real.exp (-(A.edges.card:ℝ)*L) := by
    unfold OptProblem.norm
    rw [← Prob.avg_mul]
    exact congrArg A.prior.avg (funext (pred_prod A K L))
  have had : A.admissible Q (predField A K L) := by
    refine ⟨pred_field hk,hn.symm ▸ mul_pos hm (Real.exp_pos _),?_⟩
    intro y hy S _
    unfold predField
    split
    next h => exact mul_pos (hpos y hy S h) (Real.exp_pos _)
    exact zero_lt_one
  apply le_trans _ (OptProblem.score_le_G₀ ha hq had)
  have hh := Real.log_le_sub_one_of_pos hm
  have ht : (1-A.η)*Real.log (A.prior.avg (mulF K A.edges)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith : Real.log (A.prior.avg (mulF K A.edges)) ≤ 1)
      (show 0 ≤ 1-A.η by linarith [ha.eta.2])).trans (by linarith [ha.eta.1])
  have hg : Q.avg (A.logH (predField A K L)) =
      Q.avg (fun x => ∑ e ∈ A.edges, Real.log (K e x)) - A.edges.card*L := by
    rw [← Q.avg_const (A.edges.card*L),← Q.avg_sub]
    exact Opt.avg_eq fun y hy => pred_log A K L y (hpos y hy)
  rw [OptProblem.score,hg,hn,Real.log_mul hm.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith only [ht,htiny]

theorem normalized_cost (A : OptProblem I V) (K M : Fac I V) (X : (I → V) → ℝ)
    (a h L : ℝ)
    (good : (∃ x, 0 < A.prior.w x ∧ A.hard x) → A.Good)
    (hn : ∀ x, 0 ≤ X x) (havg : Real.exp (-a) ≤ A.prior.avg X)
    (hk : BoundedFac K A.edges L) (hbound : A.prior.avg (mulF K A.edges) ≤ 2)
    (htiny : A.η * (A.edges.card:ℝ) * L ≤ 1)
    (hM : A.Good → A.template M)
    (hok : ∀ x, 0 < A.prior.w x → 0 < X x →
      A.hard x ∧ (∀ e ∈ A.edges, 0 < M e x) ∧ (∀ e ∈ A.edges, 0 < K e x) ∧
      Real.log (X x) - (1-A.β)*(∑ e ∈ A.edges, Real.log (K e x)) - A.charge M x ≤ h) :
    ∃ Z : OptTrial A, A.energy Z.Q Z.M ≤ h+a+2 := by
  have hz := (Real.exp_pos _).trans_le havg
  let P : Prob (I → V) := {
    w := fun x => A.prior.w x * X x / A.prior.avg X
    nn := fun x => div_nonneg (mul_nonneg (A.prior.nn _) (hn x)) hz.le
    total := by rw [← sum_div]; exact div_self hz.ne' }
  have hac : P.ac A.prior := by
    intro x hx
    simp [P,hx]
  have hx (x : I → V) (hp : 0 < P.w x) : 0 < X x := by
    have ht : 0 < A.prior.w x * X x := pos_of_mul_pos_left
      (show 0 < A.prior.w x * X x * (A.prior.avg X)⁻¹ by
        rwa [← div_eq_mul_inv]) (inv_nonneg.mpr hz.le)
    exact pos_of_mul_pos_right ht (A.prior.nn x)
  obtain ⟨x,hxp⟩ := P.pos_some
  have ht := Prob.ac_pos hac hxp
  have hg := good ⟨x,ht,(hok x ht (hx x hxp)).1⟩
  have hi (x : I → V) (hp : 0 < P.w x) := hok x (Prob.ac_pos hac hp) (hx x hp)
  let T : OptTrial A := ⟨P,M,hac,fun x hp => (hi x hp).1,hM hg,
    fun x hp => (hi x hp).2.1⟩
  refine ⟨T,?_⟩
  change A.energy P M ≤ _
  have hD : A.D₀ P ≤ P.avg (fun x => Real.log (X x)) + a := by
    have hl : -a ≤ Real.log (A.prior.avg X) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) havg
    rw [OptProblem.D₀,KL,← P.avg_const a,← P.avg_add]
    apply P.avg_mono_w
    intro y hy
    have hpos := Prob.ac_pos hac hy
    have hr : P.w y / A.prior.w y = X y / A.prior.avg X := by
      change A.prior.w y * X y / A.prior.avg X / A.prior.w y = _
      field_simp
    rw [hr,Real.log_div (hx y hy).ne' hz.ne']
    linarith
  have hG := pred_lower hg hk hbound htiny P hac (fun y hy => (hi y hy).2.2.1)
  have hG' := mul_le_mul_of_nonneg_left hG (show 0 ≤ 1-A.β by linarith [hg.beta.2])
  have hpos : 0 ≤ ∑ i, (A.β-A.α i)*KL (P.marg i) (A.π i) := by
    apply sum_nonneg
    intro i _
    exact mul_nonneg (by linarith [hg.beta.1,(hg.small i).2])
      (Opt.kl_nn (Opt.ac_marg hac i))
  have hb := P.avg_mono_w (g:=fun _ => h) (f:=fun y =>
      Real.log (X y) - (1-A.β)*(∑ e ∈ A.edges, Real.log (K e y)) - A.charge M y)
      (fun y hy => (hi y hy).2.2.2)
  rw [P.avg_sub,P.avg_sub,P.avg_const_mul,P.avg_const] at hb
  unfold OptProblem.energy OptProblem.valueAt
  linarith only [hb,hD,hG',hpos,hg.beta.1]

end R3.Pressure

end

/-! Transport of a permitted pair price under substitution and change of law. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure

variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype V] [Nonempty V] {A : OptProblem I V} {B : OptProblem J V}

omit [Nonempty V] in
private theorem move_within (P : Prob (J → V)) (m : J → I) (e : Finset J)
    (φ : (J → V) → I → V) (h : ∀ x, ∀ j ∈ e, φ x (m j) = x j)
    (x : J → V) : (P.map φ).within (e.image m) (φ x) = P.within e x := by
  have hx (z : J → V) :
      (∀ i ∈ e.image m, φ z i = φ x i) ↔ (∀ j ∈ e, z j = x j) := by
    constructor
    · intro hl j hj
      simpa only [h z j hj,h x j hj] using hl (m j) (mem_image_of_mem _ hj)
    · intro hr i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [h _ j hj,h _ j hj,hr j hj]
  simp only [Prob.within, Prob.mass, Prob.avg_map, hx]
  congr 1
  funext y
  split <;> rfl

omit [Nonempty V] in
private theorem move_marg (P : Prob (J → V)) (m : J → I) (e : Finset J)
    (φ : (J → V) → I → V) (h : ∀ x, ∀ j ∈ e, φ x (m j) = x j)
    (j : J) (hj : j ∈ e) : (P.map φ).marg (m j) = P.marg j := by
  apply Opt.prob_ext
  funext a
  simp only [Prob.marg,Prob.map_w,Prob.mass,Prob.avg_map,h _ j hj]

omit [Nonempty V] in
private theorem move_mut (P : Prob (J → V)) (m : J → I) (e : Finset J)
    (hi : Set.InjOn m (e:Set J)) (φ : (J → V) → I → V)
    (h : ∀ x, ∀ j ∈ e, φ x (m j) = x j) :
    mutInfo (P.map φ) (e.image m) = mutInfo P e := by
  rw [mutInfo,mutInfo,Prob.avg_map]
  apply congrArg P.avg
  funext x
  rw [kernel,kernel,move_within P m e φ h,prod_image hi]
  congr 2
  exact prod_congr rfl fun j hj => by rw [h x j hj,move_marg P m e φ h j hj]

theorem price_relabel (π : I → Prob V) (M : Fac I V) (m : J → I) (e : Finset J)
    {c : ℝ} {b : I → ℝ} (hi : Set.InjOn m (e:Set J))
    (hm : Depends (e.image m) (M (e.image m)))
    (hp : Price π (e.image m) c b (M (e.image m))) :
    Price (π ∘ m) e c (b ∘ m) (relabelFac m M e) := by
  intro P hP hpos
  obtain ⟨z,hz⟩ := (Prob.pi π).pos_some
  let φ (x : J → V) (i : I) :=
    if h : ∃ j ∈ e, m j = i then x (Classical.choose h) else z i
  have h (x : J → V) (j : J) (hj : j ∈ e) : φ x (m j) = x j := by
    have hw : ∃ y ∈ e, m y = m j := ⟨j,hj,rfl⟩
    unfold φ
    rw [dite_eq_left hw]
    exact congrArg x (hi (Classical.choose_spec hw).1 hj (Classical.choose_spec hw).2)
  have hac : (P.map φ).ac (Prob.pi π) := by
    intro y hy
    rw [Prob.map_w,Prob.mass,Prob.avg]
    apply sum_eq_zero
    intro x _
    by_cases ha : φ x = y
    · have hp₀ : P.w x = 0 := by
        by_contra hn
        have hx := Prob.ac_pos hP ((P.nn x).lt_of_ne (Ne.symm hn))
        apply (show 0 < (Prob.pi π).w y from ?_).ne' hy
        rw [← ha]
        apply prod_pos
        intro i _
        by_cases ht : ∃ j ∈ e, m j = i
        · obtain ⟨j,hj,rfl⟩ := ht
          change 0 < (π (m j)).w (φ x (m j))
          rw [h x j hj]
          exact Opt.pi_pos hx j
        · change 0 < (π i).w (φ x i)
          rw [show φ x i = z i by simp only [φ,dite_eq_right ht]]
          exact Opt.pi_pos hz i
      rw [hp₀,zero_mul]
    · rw [ite_eq_right ha,mul_zero]
  have hφ (x : J → V) : M (e.image m) (φ x) = relabelFac m M e x :=
    (relabel_eq hm hi x _ (h x)).symm
  have h0 : ∀ y, 0 < (P.map φ).w y → 0 < M (e.image m) y := by
    intro y hy
    by_contra hn
    apply hy.ne'
    rw [Prob.map_w,Prob.mass,Prob.avg]
    apply sum_eq_zero
    intro x _
    split
    next he =>
      rcases (P.nn x).eq_or_lt with hzero|hx
      · rw [← hzero,zero_mul]
      exact False.elim (hn (by rw [← he,hφ];exact hpos _ hx))
    rw [mul_zero]
  have hprice := hp _ hac h0
  rw [Prob.avg_map,move_mut P m e hi φ h,sum_image hi] at hprice
  simp only [hφ] at hprice
  apply hprice.trans_eq
  congr 1
  exact sum_congr rfl fun j hj => by rw [move_marg P m e φ h j hj];rfl

omit [Nonempty V] in
private theorem cheaper {π : I → Prob V} {e : Finset I} {M : (I → V) → ℝ}
    {c d : ℝ} {b : I → ℝ} (h : Price π e c b M)
    (hb : ∀ i ∈ e, 0 ≤ b i) (hd : 0 ≤ d) (hle : d ≤ c) : Price π e d b M := by
  intro P hp hM
  have ht := h P hp hM
  have hn : 0 ≤ ∑ i ∈ e, b i * KL (P.marg i) (π i) :=
    sum_nonneg fun i hi => mul_nonneg (hb i hi) (Opt.kl_nn (Opt.ac_marg hp i))
  rcases le_total (P.avg fun x => Real.log (M x)) (mutInfo P e) with ha|ha
  · exact le_trans (mul_le_mul_of_nonneg_left ha hd) (le_add_of_nonneg_right hn)
  · have hz := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr ha)
    linarith

omit [Nonempty V] in
private theorem nu_ac (Z : OptResult A) (i : I) : (Z.ν i).ac (A.π i) := by
  intro x hx
  have hq := Opt.ac_marg Z.ac i x hx
  simp only [OptResult.ν,hq,hx,mul_zero,add_zero]

omit [Nonempty V] in
private theorem nu_log (Z : OptResult A) (i : I) (x : V) :
    -Real.log (1/A.γ) ≤ Real.log ((Z.ν i).w x / (A.π i).w x) := by
  have hγ := Z.good.refresh_rate
  have hlog : Real.log A.γ ≤ 0 := Real.log_nonpos hγ.1.le (by linarith)
  rw [one_div,Real.log_inv,neg_neg]
  rcases ((A.π i).nn x).eq_or_lt with he|hp
  · simpa only [← he,div_zero,Real.log_zero]
  have hv : A.γ * (A.π i).w x ≤ (Z.ν i).w x := le_add_of_nonneg_left
    (mul_nonneg (by linarith : 0 ≤ 1-A.γ) ((Z.Q.marg i).nn x))
  exact Real.log_le_log hγ.1 ((le_div_iff₀ hp).mpr hv)

omit [Nonempty V] in
private theorem daggerBound (Z : OptResult A) (h : ∀ i, A.α i * Real.log (1/A.γ) ≤ A.β)
    {e : Finset I} (he : e ∈ A.edges) (x : I → V) :
    0 ≤ Z.Mdagger e x ∧ Z.Mdagger e x ≤ Real.exp (A.L e + 2) := by
  have hc := Z.good.c_pos e
  have he2 : e.card = 2 := (mem_powersetCard.mp (mem_filter.mp he).1).2
  have ht : (2 : ℝ) ≤ A.t := by
    exact_mod_cast (show 2 ≤ A.t by
      have hl := card_le_univ e
      have hs := Z.good.size
      omega)
  have hprod : A.β ≤ A.c e * A.t :=
    le_trans (by unfold OptProblem.c;split <;> linarith [Z.good.gap.2,Z.good.beta.1] :
      A.β ≤ A.c e * 2) (mul_le_mul_of_nonneg_left ht hc.le)
  have hl (i : I) (_ : i ∈ e) :
      -(1:ℝ) ≤ A.b i/A.c e * Real.log ((Z.ν i).w (x i)/(A.π i).w (x i)) := by
    have hx := (Z.good.b_pos i).le
    apply le_trans _ (mul_le_mul_of_nonneg_left (nu_log Z i (x i)) (div_nonneg hx hc.le))
    rw [mul_neg,neg_le_neg_iff,div_mul_eq_mul_div,div_le_iff₀ hc,OptProblem.b,div_mul_eq_mul_div,
      div_le_iff₀ (by linarith : (0:ℝ)<A.t),one_mul]
    exact (h i).trans hprod
  have ht' := sum_le_sum hl
  rw [sum_const,he2,nsmul_eq_mul] at ht'
  norm_num at ht'
  rw [OptResult.Mdagger,rebase,Real.exp_add]
  exact ⟨mul_nonneg ((Z.price e he).2.1 x).1 (Real.exp_pos _).le,
    mul_le_mul ((Z.price e he).2.1 x).2 (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (Real.exp_pos _).le⟩

omit [Nonempty V] in
private theorem daggerDepends (Z : OptResult A) {e : Finset I} (he : e ∈ A.edges) :
    Depends e (Z.Mdagger e) := by
  intro x y h
  unfold OptResult.Mdagger rebase
  rw [(Z.price e he).1 x y h]
  congr 2
  exact congrArg Neg.neg (sum_congr rfl fun i hi => by rw [h i hi])

omit [Nonempty V] in
private theorem shift_log {σ τ : Prob V} {r : ℝ}
    (hr : 0 ≤ r) (h : σ.dom r τ) (x : V) :
    Real.log (σ.w x/τ.w x) ≤ r := by
  rcases (τ.nn x).eq_or_lt with hz|hz
  · simpa only [← hz,div_zero,Real.log_zero]
  rcases (σ.nn x).eq_or_lt with hm|hm
  · simpa only [← hm,zero_div,Real.log_zero]
  exact (Real.log_le_iff_le_exp (div_pos hm hz)).mpr ((div_le_iff₀ hz).mpr (h x))

def moved (Z : OptResult A) (m : J → I) : Fac J V :=
  fun e x => relabelFac m Z.Mdagger e x * Real.exp (-4 / A.c (e.image m))

private theorem moved_bound (Z : OptResult A) {m : J → I} (mv : Move Z B m)
    {e : Finset J} (he : e ∈ Copies.retained m A.edges) (x : J → V) :
    0 ≤ moved Z m e x ∧ moved Z m e x ≤ Real.exp (B.L e) := by
  have hom := (Copies.retained_iff.mp he).1
  have hv := daggerBound Z mv.small hom (fillFrom m e x)
  have hc := Z.good.c_pos (e.image m)
  have hq : -4 / A.c (e.image m) ≤ -2 := (div_le_iff₀ hc).mpr
    (by linarith [Z.good.c_le (e.image m), Z.good.beta.2])
  refine ⟨mul_nonneg hv.1 (Real.exp_pos _).le,
    (mul_le_mul_of_nonneg_right hv.2 (Real.exp_pos _).le).trans ?_⟩
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [mv.caps e he])

omit [Nonempty V] in
private theorem move_shift (Z : OptResult A) {m : J → I} (mv : Move Z B m)
    (j : J) (x : V) :
    A.b (m j) * Real.log ((B.π j).w x / (Z.ν (m j)).w x) ≤ 1 := by
  obtain ⟨r,hr,hd,hb⟩ := mv.dom j
  refine (mul_le_mul_of_nonneg_left (shift_log hr hd x) (Z.good.b_pos _).le).trans ?_
  rw [OptProblem.b, div_mul_eq_mul_div]
  exact (div_le_self (mul_nonneg (Z.good.small _).1.le hr)
    (by exact_mod_cast Z.good.t_pos : (1:ℝ) ≤ A.t)).trans hb

omit [Nonempty V] in
private theorem move_ac (Z : OptResult A) {m : J → I} (mv : Move Z B m) (j : J) :
    (B.π j).ac (Z.ν (m j)) := by
  obtain ⟨r,_,h,_⟩ := mv.dom j
  intro x hx
  exact le_antisymm ((h x).trans (by rw [hx,mul_zero])) ((B.π j).nn x)


omit [Nonempty V] [DecidableEq J] in
private theorem relabel_size {m : J → I} {e : Finset J}
    (he : e ∈ Copies.retained m A.edges) : e.card = 2 := by
  obtain ⟨hm,hi⟩ := Copies.retained_iff.mp he
  exact (card_image_of_injOn hi).symm.trans (mem_powersetCard.mp (mem_filter.mp hm).1).2

private theorem movePrice (Z : OptResult A) {m : J → I} (mv : Move Z B m)
    (good : B.Good) {e : Finset J} (he : e ∈ Copies.retained m A.edges) :
    Price B.π e (B.c e) B.b (moved Z m e) := by
  have ef := (Copies.retained_iff.mp he).1
  have hc := Z.good.c_pos (e.image m)
  have hp : Price Z.ν (e.image m) (A.c (e.image m)) A.b (Z.Mdagger (e.image m)) :=
    (Z.price _ ef).2.2.rebased hc (nu_ac Z)
  have hr := price_relabel Z.ν Z.Mdagger m e
    (Copies.retained_iff.mp he).2 (daggerDepends Z ef) hp
  have hs := hr.rebased hc (σ:=B.π) (move_ac Z mv)
  apply Price.raise (b:=A.b ∘ m) _ (fun j _ => mv.grow j)
  apply cheaper (c:=A.c (e.image m)) _ (fun i _ => (Z.good.b_pos _).le)
    (good.c_pos e).le (mv.cheaper e he)
  refine hs.lower hc.le ?_
  intro x
  have hn : 0 ≤ relabelFac m Z.Mdagger e x :=
    (daggerBound Z mv.small ef (fillFrom m e x)).1
  unfold moved rebase
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hn
  have hs' := sum_le_sum (s:=e) (fun j _ => move_shift Z mv j (x j))
  rw [sum_const, relabel_size he, nsmul_eq_mul] at hs'
  have hs'' : (∑ j ∈ e, (A.b ∘ m) j / A.c (e.image m) *
        Real.log ((B.π j).w (x j) / ((Z.ν ∘ m) j).w (x j))) ≤
      4 / A.c (e.image m) := by
    simp only [Function.comp_apply, div_mul_eq_mul_div, ← sum_div]
    exact div_le_div_of_nonneg_right (by push_cast at hs';linarith) hc.le
  rw [neg_div]
  exact neg_le_neg hs''

theorem moved_data (Z : OptResult A) {m : J → I} (mv : Move Z B m) (good : B.Good)
    {e : Finset J} (he : e ∈ Copies.retained m A.edges) :
    Depends e (moved Z m e) ∧ (∀ x, 0 ≤ moved Z m e x ∧ moved Z m e x ≤ Real.exp (B.L e)) ∧
    Price B.π e (B.c e) B.b (moved Z m e) := by
  refine ⟨?_,moved_bound Z mv he,movePrice Z mv good he⟩
  intro x y h
  unfold moved
  rw [relabel_depends m Z.Mdagger e x y h]

theorem moved_score (Z : OptResult A) {m : J → I} (mv : Move Z B m)
    (_good : B.Good) {e : Finset J} (he : e ∈ Copies.retained m A.edges)
    (x : J → V) (hp : 0 < relabelFac m Z.Mdagger e x) :
    0 < moved Z m e x ∧
    B.β * Real.log (relabelFac m Z.K e x) - B.c e * Real.log (moved Z m e x) ≤
      relabelFac m Z.d e x + 5 := by
  refine ⟨mul_pos hp (Real.exp_pos _),?_⟩
  have he' := (Copies.retained_iff.mp he).1
  have hle : Real.log (relabelFac m Z.Mdagger e x) ≤ A.L (e.image m) + 2 :=
    (Real.log_le_iff_le_exp hp).mpr
      (daggerBound Z mv.small he' (fillFrom m e x)).2
  have hlim := (mul_le_mul_of_nonneg_left hle
    (sub_nonneg.mpr (mv.cheaper e he))).trans (mv.change e he)
  have hc := Z.good.c_pos (e.image m)
  have hfee : (-4:ℝ) ≤ B.c e * (-4/A.c (e.image m)) := by
    rw [← mul_div_assoc,le_div_iff₀ hc]
    linarith only [mv.cheaper e he]
  have eq : relabelFac m Z.d e x =
      A.β * Real.log (relabelFac m Z.K e x) -
      A.c (e.image m) * Real.log (relabelFac m Z.Mdagger e x) := rfl
  rw [eq,mv.beta,moved,Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith only [hlim,hfee]

end R3.Pressure

end

/-! Separation of the mask error from the sharp error for repeated leaves. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.PacketAttach
open Params Real

def ρ (p : ℕ) : ℝ := (sc p 20)⁻¹

structure Scale (p : ℕ) : Prop where
  pos : 1 ≤ p
  big : 10 ≤ t p
  size : (3*(t p:ℝ))^3 ≤ sc p 4
  logcap : sc p 4*cap p + sc p 4*sc p 9 ≤ sc p 410
  small : (1000*(t p:ℝ))^8 ≤ sc p 20
  split : 4*(sc p 20)^2 ≤ sc p 40
  middle : sc p 20 + sc p 4*sc p 9 + 100*(sc p 4 + sc p 4+1) ≤ Params.middle p
  sharp : sc p 460 + sc p 4*sc p 9 + sc p 4*cap p + 100*(sc p 4 + sc p 4+1) ≤ Params.sharp p
  high : (10000*((t p:ℝ)+sc p 410+(errorExp p + 10)+1/PacketAttach.small p))^8 ≤ sc p 460

theorem scale_ok : ∀ᶠ p : ℕ in atTop, Scale p := by
  filter_upwards [eventually_ge_atTop 1, sc_large (i := 3) (by decide) 10,
    sc_absorb (i := 3) (j := 4) (by decide) 27 3,
    sc_absorb (i := 400) (j := 410) (by decide) 2 2,
    sc_absorb (i := 3) (j := 20) (by decide) (1000^8) 8,
    sc_absorb (i := 20) (j := 40) (by decide) 4 2,
    sc_absorb (i := 20) (j := 60) (by decide) 302 2,
    sc_absorb (i := 460) (j := 710) (by decide) 303 2,
    sc_absorb (i := 450) (j := 460) (by decide) (50000^8) 8]
    with p hp ht hs hl hc hd hm hh hu
  rw [← t_cast] at ht hs hc
  have hK : 0 < cap p := sc_pos _ _
  have hF := sc_pos p 9
  have hw := sc_pos p 4
  have hM := sc_pos p 20
  have hx := sc_pos p 450
  have hy := sc_pos p 460
  have h1 := sc_one p 20
  have h2 := sc_one p 460
  have h₁ : sc p 4 ≤ cap p := sc_mono hp (by decide)
  have h₂ : sc p 9 ≤ cap p := sc_mono hp (by decide)
  have h₃ : sc p 4 ≤ sc p 20 := sc_mono hp (by decide)
  have h₄ : sc p 9 ≤ sc p 20 := sc_mono hp (by decide)
  have h₅ : sc p 20 ≤ sc p 460 := sc_mono hp (by decide)
  have h₆ : cap p ≤ sc p 460 := sc_mono hp (by decide)
  have h₇ : sc p 9 ≤ sc p 460 := h₄.trans h₅
  have h₈ : sc p 4 ≤ sc p 460 := h₃.trans h₅
  have h₉ : (1000*(t p:ℝ))^8 ≤ sc p 20 := by rwa [mul_pow]
  refine ⟨hp, by exact_mod_cast ht, ?_, ?_, h₉, hd, ?_, ?_, ?_⟩
  · rw [mul_pow]
    norm_num
    exact hs
  · change 2*cap p^2 ≤ sc p 410 at hl
    nlinarith only [hl,mul_le_mul h₁ h₂ hF.le hK.le,
      mul_le_mul_of_nonneg_right h₁ hK.le]
  · unfold Params.middle
    nlinarith only [hm,h₃,h1,mul_le_mul h₃ h₄ hF.le hM.le]
  · unfold Params.sharp
    nlinarith only [hh,h₈,h2,mul_le_mul h₈ h₇ hF.le hy.le,
      mul_le_mul h₈ h₆ hK.le hy.le]
  · have h₁₀ : (t p:ℝ) ≤ sc p 450 := sc_mono hp (i := 3) (by decide)
    have h₁₁ := sc_mono hp (by decide : 410 ≤ 450)
    have h₁₂ := sc_mono hp (by decide : 20 ≤ 450)
    have hb : 1/small p ≤ sc p 450 := by
      rw [small, one_div, inv_inv]
      exact h₉.trans h₁₂
    refine le_trans ?_ hu
    rw [← mul_pow]
    apply pow_le_pow_left₀
    · have : 0 < small p := by unfold small; positivity
      have : 0 < errorExp p := hx
      have := sc_pos p 410
      positivity
    · unfold errorExp
      linarith only [h₁₀,h₁₁,hb,ht]

variable {p : ℕ}

lemma ρ_pos (p : ℕ) : 0 < ρ p := inv_pos.mpr (sc_pos _ _)
lemma ρ_le_one (p : ℕ) : ρ p ≤ 1 := inv_le_one_of_one_le₀ (sc_one _ _)
lemma Scale.ρ_small (h : Scale p) : ρ p ≤ PacketAttach.small p :=
  (inv_le_inv₀ (sc_pos _ _) (by have := sc_pos p 3; change 0 < (1000 * sc p 3)^8; positivity)).mpr h.small

lemma exp_small (p : ℕ) : exp (-sc p 20) ≤ ρ p := by
  rw [exp_neg,ρ]
  exact (inv_le_inv₀ (exp_pos _) (sc_pos _ _)).mpr (by linarith [add_one_le_exp (sc p 20)])

lemma Scale.power (h : Scale p) (n : ℕ) (hn : (n:ℝ) ≤ sc p 4 + sc p 4) :
    (1 + delta p)^n ≤ 1 + ρ p := by
  have hw := sc_mono h.pos (by decide : 4 ≤ 20)
  have hl := sc_pos p 40
  have hd : 0 < delta p := inv_pos.mpr hl
  have hr := ρ_pos p
  have hr' := ρ_le_one p
  have hnd : (n:ℝ) * delta p ≤ ρ p/2 := by
    have hc : 2*(n:ℝ)*sc p 20 ≤ sc p 40 := by
      nlinarith only [h.split,mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2*sc p 20 by
        linarith only [hn, hw]) (sc_pos p 20).le]
    unfold delta ρ
    have := sc_pos p 20
    field_simp
    linarith only [hc]
  have h₁ : 1 + delta p ≤ exp (delta p) := by linarith [add_one_le_exp (delta p)]
  refine (pow_le_pow_left₀ (by positivity) h₁ n).trans ?_
  rw [← exp_nat_mul]
  refine (exp_le_exp.mpr hnd).trans ?_
  apply le_of_mul_le_mul_right _ (exp_pos (-(ρ p/2)))
  rw [← exp_add,add_neg_cancel,exp_zero]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-(ρ p/2))) (show 0 ≤ 1+ρ p by positivity)]

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

omit [DecidableEq I] in
lemma scope_counts {E T : Finset (Finset I)} (hp : Scale p)
    (hi : Fintype.card I ≤ 3*t p) (hs : SimpleScopes E T) :
    (E.card : ℝ) ≤ sc p 4 ∧ (T.card : ℝ) ≤ sc p 4 := by
  have hle (Z : Finset (Finset I)) (n : ℕ) (hn : n ≤ 3)
      (hz : ∀ e ∈ Z, e.card=n) : (Z.card:ℝ) ≤ sc p 4 := by
    have hsub : Z ⊆ powersetCard n (univ : Finset I) :=
      fun e he => mem_powersetCard.mpr ⟨subset_univ _,hz e he⟩
    have h := card_le_card hsub
    rw [card_powersetCard,card_univ] at h
    have hx := (h.trans (Nat.choose_le_pow _ _)).trans (Nat.pow_le_pow_left hi n)
    have h' := hx.trans (Nat.pow_le_pow_right (by have := hp.big; omega : 0 < 3*t p) hn)
    exact le_trans (by exact_mod_cast h') hp.size
  exact ⟨hle E 2 (by decide) hs.1,hle T 3 le_rfl (fun f hf => (hs.2 f hf).1)⟩

omit [DecidableEq I] [Fintype I] [Fintype V] in
lemma mul_nonnegative {E : Finset (Finset I)} {K : Fac I V} {L : ℝ}
    (hk : BoundedFac K E L) {U : Finset (Finset I)} (hu : U ⊆ E) (x : I → V) :
    0 ≤ mulF K U x :=
  prod_nonneg fun _ h => (hk _ (hu h)).2 x |>.1

omit [DecidableEq I] [Fintype I] [Fintype V] in
lemma mul_bound {E : Finset (Finset I)} {K : Fac I V} {L : ℝ}
    (hk : BoundedFac K E L) {U : Finset (Finset I)} (hu : U ⊆ E) (hl : 0 ≤ L)
    (hE : (E.card : ℝ) ≤ sc p 4) (x : I → V) :
    mulF K U x ≤ exp (sc p 4 * L) := by
  have h := prod_le_prod₀ (f := fun e => K e x) (g := fun _ => exp L) (s := U)
    (fun e he => ((hk e (hu he)).2 x).1) (fun e he => ((hk e (hu he)).2 x).2)
  rw [prod_const, ← exp_nat_mul] at h
  exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (((Nat.cast_le.mpr (card_le_card hu))).trans hE) hl))

lemma packet_delete [Nonempty V] {ν : I → Prob V} {K F : Fac I V}
    {E T E₀ T₀ : Finset (Finset I)} (hp : Scale p)
    (hi : Fintype.card I ≤ 3*t p)
    (hs : SimpleScopes E T) (hK : BoundedFac K E (cap p))
    (hF : BoundedFac F T (sc p 9)) (htest : Tests p ν K F E T)
    (he : E₀ ⊆ E) (ht : T₀ ⊆ T) (hs₀ : SimpleScopes E₀ T₀)
    (R U : Finset I) (M N : (I → V) → ℝ)
    (hRM : Depends R M) (hM : Mask M) (hUN : Depends U N) (hN : Mask N)
    (hR : ∀ e ∈ E, ¬e ⊆ R) (hUE : ∀ e ∈ E \ E₀, ¬e ⊆ U)
    (hUT : ∀ f ∈ T \ T₀, ¬f ⊆ U) :
    (Prob.pi ν).avg (fun x => mulF K E x * mulF F T x * M x * N x) ≤
      (1+ρ p) * (Prob.pi ν).avg (fun x => mulF K E₀ x * mulF F T₀ x * M x * N x) +
        ρ p * (Prob.pi ν).avg M + exp (-(sc p 460)) := by
  obtain ⟨hE,hT⟩ := scope_counts hp hi hs
  have hL : 0 ≤ cap p := (sc_pos p 400).le
  have hD := (sc_pos p 9).le
  have hδ : 0 < delta p := inv_pos.mpr (sc_pos _ _)
  have hδ' : delta p ≤ 1 := inv_le_one_of_one_le₀ (sc_one _ _)
  have hB : sc p 20 + (T.card:ℝ)*sc p 9 + 100*((E.card:ℝ)+T.card+1) ≤ middle p :=
    le_trans (by gcongr) hp.middle
  have hH : sc p 460 + (T.card:ℝ)*sc p 9 + (E.card:ℝ)*cap p + 100*((E.card:ℝ)+T.card+1)
      ≤ sharp p := le_trans (by gcongr) hp.sharp
  have h := product_delete_exp ν K F E T E₀ T₀ (1+delta p) (cap p) (sc p 9)
    (middle p) (sharp p) (sc p 20) (sc p 460) R U M N he ht hs hs₀ hK hF
    (by linarith) (by linarith) hL hD htest.ku (fun f hf => htest.fu f (mem_sdiff.mp hf).1)
    hRM hM hUN hN hR hUE hUT (sc_pos _ _).le hB hH
  have hc : (((E \ E₀).card+(T \ T₀).card:ℕ):ℝ) ≤ sc p 4 + sc p 4 := by
    rw [Nat.cast_add]
    exact add_le_add ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hE)
      ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hT)
  refine h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right (hp.power _ hc) ?_)
    (mul_le_mul_of_nonneg_right (exp_small p) ((Prob.pi ν).avg_nonneg fun x => (hM x).1))) le_rfl)
  exact (Prob.pi ν).avg_nonneg fun x => mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonnegative hK he x) (mul_nonnegative hF ht x)) (hM x).1) (hN x).1

end R3.PacketAttach

end

/-!
The two copies of the leaves can have distinct laws. Only incident scopes
are repeated. The map back to the one-leaf pattern is injective on each
included scope.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.PacketAttach

variable {I J V : Type} [DecidableEq I] [DecidableEq J]

def collapse (i : I) : I ⊕ J → I := Sum.elim id (fun _ => i)

def label (i : I) (j : J) : I → I ⊕ J :=
  fun u => if u=i then Sum.inr j else Sum.inl u

def core (i : I) (E : Finset (Finset I)) : Finset (Finset (I ⊕ J)) :=
  (rest i E).image (Finset.image Sum.inl)

def twig (i : I) (E : Finset (Finset I)) (j : J) : Finset (Finset (I ⊕ J)) :=
  (arms i E).image (Finset.image (label i j))

def grow (i : I) (E : Finset (Finset I)) (S : Finset J) : Finset (Finset (I ⊕ J)) :=
  core i E ∪ S.biUnion (twig i E)

variable {i : I} {j k : J} {S : Finset J} {E T : Finset (Finset I)} {d : Finset I}
  {e : Finset (I ⊕ J)}

omit [DecidableEq J] in
lemma label_left (i : I) (j : J) : Function.LeftInverse (collapse i) (label i j) := by
  intro u
  by_cases h : u=i <;> simp [collapse,label,h]

omit [DecidableEq I] [DecidableEq J] in
lemma root_left (i : I) :
    Function.LeftInverse (collapse i) (Sum.inl : I → I ⊕ J) := fun _ => rfl

lemma label_injOn {r : I → I ⊕ J} (h : Function.LeftInverse (collapse i) r) :
    Set.InjOn (collapse i) ((d.image r : Finset (I ⊕ J)) : Set (I ⊕ J)) := by
  intro a ha b hb e
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  rw [h x, h y] at e
  exact congrArg r e

lemma collapse_image {r : I → I ⊕ J} (h : Function.LeftInverse (collapse i) r)
    (d : Finset I) : (d.image r).image (collapse i) = d := by
  rw [image_image, show collapse i ∘ r = id from funext h, image_id]

lemma mem_grow (h : e ∈ grow i E S) :
    e.image (collapse i) ∈ E ∧ Set.InjOn (collapse i) (e : Set (I ⊕ J)) := by
  rcases mem_union.mp h with h|h
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact ⟨by rw [collapse_image (root_left i)]; exact (mem_filter.mp hd).1,
      label_injOn (root_left i)⟩
  · obtain ⟨j,_,h⟩ := mem_biUnion.mp h
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact ⟨by rw [collapse_image (label_left i j)]; exact (mem_filter.mp hd).1,
      label_injOn (label_left i j)⟩

lemma card_grow {n : ℕ} (h : ∀ d ∈ E, d.card = n) (he : e ∈ grow i E S) :
    e.card = n := by
  obtain ⟨hd,hj⟩ := mem_grow he
  exact (card_image_of_injOn hj).symm.trans (h _ hd)

private lemma no_leaf (h : i ∉ d) :
    d.image (label i j) = d.image (Sum.inl : I → I ⊕ J) := by
  refine image_congr fun u hu => ?_
  exact ite_eq_right (show u ≠ i from fun e => h (e ▸ hu))

lemma in_grow (hd : d ∈ E) (hj : j ∈ S) : d.image (label i j) ∈ grow i E S := by
  by_cases h : i ∈ d
  · exact mem_union_right _ (mem_biUnion.mpr
      ⟨j,hj,mem_image_of_mem _ (show d ∈ arms i E from mem_filter.mpr ⟨hd,h⟩)⟩)
  rw [no_leaf h]
  exact mem_union_left _ (mem_image_of_mem _ (show d ∈ rest i E from mem_filter.mpr ⟨hd,h⟩))

lemma simple_grow (h : SimpleScopes E T) (i : I) (S : Finset J) :
    SimpleScopes (grow i E S) (grow i T S) := by
  refine ⟨fun e he => card_grow h.1 he, ?_⟩
  intro f hf
  refine ⟨card_grow (fun d hd => (h.2 d hd).1) hf, ?_⟩
  intro u hu
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hu
  rcases mem_union.mp hf with hcore|hTwig
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp hcore
    obtain ⟨r,hr,rfl⟩ := subset_image_iff.mp hsub
    rw [card_image_of_injective _ Sum.inl_injective] at hcard
    obtain ⟨hd,hni⟩ := mem_filter.mp hd
    have hre : r ∈ E := (h.2 _ hd).2 (mem_powersetCard.mpr ⟨hr,hcard⟩)
    exact mem_union_left _ (mem_image_of_mem _ (show r ∈ rest i E from mem_filter.mpr
      ⟨hre,fun hm => hni (hr hm)⟩))
  · obtain ⟨j,hj,hf'⟩ := mem_biUnion.mp hTwig
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hf'
    obtain ⟨r,hr,rfl⟩ := subset_image_iff.mp hsub
    rw [card_image_of_injective _ (label_left i j).injective] at hcard
    exact in_grow ((h.2 _ (mem_filter.mp hd).1).2 (mem_powersetCard.mpr ⟨hr,hcard⟩)) hj

lemma core_sub (i : I) (E : Finset (Finset I)) (S : Finset J) :
    core i E ⊆ grow i E S := subset_union_left

lemma simple_core (h : SimpleScopes E T) (i : I) :
    SimpleScopes (core (J:=J) i E) (core i T) := by
  simpa [grow] using simple_grow h i (∅ : Finset J)

private lemma mem_twig_inr (h : e ∈ twig i E j) (k : J) :
    Sum.inr k ∈ e ↔ k = j := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp h
  constructor
  · intro hm
    obtain ⟨z,_,hz⟩ := mem_image.mp hm
    by_cases h : z = i
    · simpa [label,h] using hz.symm
    · simp [label,h] at hz
  · rintro rfl
    exact mem_image.mpr ⟨i, (mem_filter.mp hr).2, by simp [label]⟩

lemma core_disjoint (i : I) (E : Finset (Finset I)) (j : J) :
    Disjoint (core i E) (twig i E j) := by
  refine disjoint_left.mpr ?_
  intro e he he'
  obtain ⟨d,_,rfl⟩ := mem_image.mp he
  have h := (mem_twig_inr he' j).mpr rfl
  simp at h

lemma twig_disjoint (i : I) (E : Finset (Finset I)) (S : Finset J) :
    (S : Set J).PairwiseDisjoint (twig i E) := by
  intro j _ k _ hjk
  exact disjoint_left.mpr fun _ he hu =>
    hjk ((mem_twig_inr hu j).mp ((mem_twig_inr he j).mpr rfl))


variable [Nonempty V] {K F : Fac I V} {L D : ℝ}

private lemma lifted_mul (h : BoundedFac K E L)
    (r : I → I ⊕ J) (hr : Function.LeftInverse (collapse i) r)
    {U : Finset (Finset I)} (hU : U ⊆ E) (x : I ⊕ J → V) :
    mulF (relabelFac (collapse i) K) (U.image (Finset.image r)) x =
    mulF K U (x ∘ r) := by
  rw [mulF,mulF,prod_image (Finset.image_injective hr.injective).injOn]
  apply prod_congr rfl
  intro d hd
  have h1 : Depends ((d.image r).image (collapse i)) (K ((d.image r).image (collapse i))) := by
    rw [collapse_image hr]
    exact (h d (hU hd)).1
  rw [relabel_eq h1 (label_injOn hr) x (x ∘ r),collapse_image hr]
  intro j hj
  obtain ⟨u,_,rfl⟩ := mem_image.mp hj
  simp [hr u]

lemma core_mul (h : BoundedFac K E L) (i : I) (x : I ⊕ J → V) :
    mulF (relabelFac (collapse i) K) (core i E) x =
    mulF K (rest i E) (x ∘ Sum.inl) :=
  lifted_mul h Sum.inl (root_left i) (filter_subset _ _) x

lemma twig_mul (h : BoundedFac K E L) (i : I) (j : J) (x : I ⊕ J → V) :
    mulF (relabelFac (collapse i) K) (twig i E j) x =
    mulF K (arms i E) (Function.update (x ∘ Sum.inl) i (x (Sum.inr j))) := by
  have he : x ∘ label i j = Function.update (x ∘ Sum.inl) i (x (Sum.inr j)) := by
    funext z
    by_cases hz : z=i <;> simp [label,hz]
  exact (lifted_mul h (label i j) (label_left i j) (filter_subset _ _) x).trans
    (congrArg _ he)

lemma grow_mul (h : BoundedFac K E L) (i : I) (S : Finset J) (x : I ⊕ J → V) :
    mulF (relabelFac (collapse i) K) (grow i E S) x =
    mulF K (rest i E) (x ∘ Sum.inl) *
      ∏ j ∈ S, mulF K (arms i E) (Function.update (x ∘ Sum.inl) i (x (Sum.inr j))) := by
  have hd : Disjoint (core i E) (S.biUnion (twig i E)) :=
    (disjoint_biUnion_right _ _ _).mpr fun j _ => core_disjoint i E j
  rw [grow,mulF,prod_union hd,prod_biUnion (twig_disjoint i E S)]
  exact congrArg₂ (· * ·) (core_mul h i x)
    (prod_congr rfl fun j _ => twig_mul h i j x)

lemma grow_product (hK : BoundedFac K E L) (hF : BoundedFac F T D)
    (i : I) (S : Finset J) (x : I ⊕ J → V) :
    mulF (relabelFac (collapse i) K) (grow i E S) x *
    mulF (relabelFac (collapse i) F) (grow i T S) x =
    base K F E T i (x ∘ Sum.inl) * ∏ j ∈ S, arm K F E T i (x ∘ Sum.inl) (x (Sum.inr j)) := by
  rw [grow_mul hK,grow_mul hF]
  simp only [base,arm,prod_mul_distrib]
  ring

def hold (u : I) (j l : J) : Finset (Finset (I ⊕ J)) :=
  {{Sum.inr j, Sum.inl u}, {Sum.inr l, Sum.inl u}}

lemma hold_sub {u : I} {l : J} (hu : u ≠ i) (he : {i,u} ∈ E)
    (hj : j ∈ S) (hl : l ∈ S) :
    hold u j l ⊆ grow i E S := by
  have h (a : J) (ha : a ∈ S) :
      ({Sum.inr a, Sum.inl u} : Finset (I ⊕ J)) ∈ grow i E S := by
    simpa [label,hu] using in_grow (i := i) he ha
  intro e hme
  rcases mem_insert.mp hme with rfl|h'
  · exact h _ hj
  rw [mem_singleton.mp h']
  exact h _ hl

lemma hold_simple (u : I) (j l : J) : SimpleScopes (hold u j l) ∅ := by
  refine ⟨?_, by simp⟩
  intro e he
  simp only [hold,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl <;> simp

lemma hold_mul {u : I} {l : J} (hK : BoundedFac K E L) (hu : u ≠ i)
    (he : {i,u} ∈ E) (hjl : j ≠ l) (x : I ⊕ J → V) :
    mulF (relabelFac (collapse i) K) (hold u j l) x =
    pairAt K i u (x (.inr j)) (x (.inl u)) *
    pairAt K i u (x (.inr l)) (x (.inl u)) := by
  have h (a : J) : relabelFac (collapse i) K {Sum.inr a,Sum.inl u} x =
      pairAt K i u (x (.inr a)) (x (.inl u)) := by
    let y := Function.update (x ∘ Sum.inl) i (x (.inr a))
    have hi : (Finset.image (label i a) {i,u}) = {Sum.inr a,Sum.inl u} := by
      simp [label,hu]
    have heq : x ∘ label i a = y := by
      funext j
      by_cases hj : j=i <;> simp [label,hj,y]
    have h₁ := lifted_mul hK (label i a) (label_left i a)
      (show ({({i,u}:Finset I)} : Finset (Finset I)) ⊆ E from singleton_subset_iff.mpr he) x
    simp only [image_singleton,hi,mulF,prod_singleton,heq] at h₁
    rw [h₁, ← pairAt_eq hu.symm (hK _ he).1 y]
    simp [y,hu]
  have hne : ({Sum.inr j,Sum.inl u} : Finset (I ⊕ J)) ≠ {Sum.inr l,Sum.inl u} := by
    intro eq
    have hj : Sum.inr j ∈ ({Sum.inr l,Sum.inl u} : Finset (I ⊕ J)) :=
      eq ▸ (mem_insert_self ..)
    simp [hjl] at hj
  rw [hold,mulF,Finset.prod_pair hne,h,h]

def leaves [Fintype J] : Finset (I ⊕ J) := univ.image Sum.inr

lemma no_leaf_pair [Fintype J] (hs : SimpleScopes E T) (he : e ∈ grow i E S) :
    ¬e ⊆ leaves := by
  intro h
  have hcard := hs.1 _ (mem_grow he).1
  have hsub : e.image (collapse i) ⊆ {i} := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp (h hj)
    simp [collapse]
  have := card_le_card hsub
  rw [hcard,card_singleton] at this
  omega

def marker (u : I) (j l : J) : Finset (I ⊕ J) := {Sum.inl u, Sum.inr j, Sum.inr l}

lemma mark_face {u : I} {l : J} (hs : SimpleScopes E T) (he : e ∈ grow i T S) :
    ¬e ⊆ marker u j l := by
  intro h
  have hcard := (hs.2 _ (mem_grow he).1).1
  have hsub := card_le_card (image_mono (collapse i) h)
  have hsub' : ((marker u j l).image (collapse i)).card ≤ 2 := by
    simp [marker,collapse]
    exact Finset.card_le_two
  omega

lemma mark_pair [Fintype J] {u : I} {l : J} (hs : SimpleScopes E T)
    (he : e ∈ grow i E S \ hold u j l) :
    ¬e ⊆ marker u j l := by
  obtain ⟨hg,hn⟩ := mem_sdiff.mp he
  have hc : e.card = 2 := card_grow hs.1 hg
  intro ht
  have hu : Sum.inl u ∈ e := by
    by_contra h
    apply no_leaf_pair hs hg
    intro v hv
    rcases mem_insert.mp (ht hv) with eq | hm
    · exact False.elim (h (eq ▸ hv))
    rcases mem_insert.mp hm with rfl|hl
    · exact mem_image_of_mem _ (mem_univ _)
    rw [mem_singleton.mp hl]
    exact mem_image_of_mem _ (mem_univ _)
  have h' (a : J) (ha : Sum.inr a ∈ e) : e = {Sum.inr a,Sum.inl u} := by
    exact (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hu))
      (by simp [hc])).symm
  by_cases hj : Sum.inr j ∈ e
  · exact hn (mem_insert.mpr (Or.inl (h' j hj)))
  by_cases hl : Sum.inr l ∈ e
  · exact hn (mem_insert.mpr (Or.inr (mem_singleton.mpr (h' l hl))))
  have hsub : e ⊆ {Sum.inl u} := by
    intro v hv
    rcases mem_insert.mp (ht hv) with eq|hm
    · exact mem_singleton.mpr eq
    rcases mem_insert.mp hm with eq|he'
    · exact False.elim (hj (eq ▸ hv))
    · exact False.elim (hl (mem_singleton.mp he' ▸ hv))
  have hcard := card_le_card hsub
  rw [hc,card_singleton] at hcard
  omega

end R3.PacketAttach

end

/-!
The parent rarity bound rules out a weighted attachment paid at the next
scale. The mask includes the entire product of the original leaf weights.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

variable {V : Type} [Fintype V] {p k a : ℕ}

/-- One weighted transfer. The comparison is needed only on the two positive supports. -/
theorem rare_transfer {c : Finset V → Bool} {E : V → V → Prop}
    {π : Prob V} (hparent : Rare p c (k+1) π E) (ha : 2^k = a)
    {ξ ρ : Fin a → Prob V}
    (hξ : ∀ i, (ξ i).dom (rCost p (k+1)) π)
    (hρ : ∀ i, (ρ i).dom (rCost p (k+1)) π)
    {X Z Y : Fin a → Fin a → V → V → ℝ}
    (hx : ∀ i j, i < j → Weight p (dCost p k) (ξ i) (ξ j) (X i j))
    (hz : ∀ i j, i < j → Weight p (dCost p (k+1)) (ρ i) (ρ j) (Z i j))
    (hy : ∀ i j, Weight p (dCost p (k+1)) (ξ i) (ρ j) (Y i j))
    (F : (Fin a → V) → Prop) (T : (Fin a → V) → (Fin a → V) → ℝ) (D : ℝ)
    (hT : ∀ x z, 0 < (Prob.pi ξ).w x → 0 < (Prob.pi ρ).w z →
      F x → 0 < T x z →
      Clique c true E (Fin.append x z) ∧
      T x z ≤ Real.exp D * (pairProd Z z * crossProd Y x z)) :
    (Prob.pi ξ).avg (fun x => (if F x then pairProd X x else 0) * (Prob.pi ρ).avg (T x)) ≤
      Real.exp (D - dCost p (k+1)) := by
  have hnext := Params.d_mono p (Nat.le_succ k)
  have hjoin := rare_join hparent ha hξ hρ (fun i j hij => (hx i j hij).mono hnext) hz hy
  rw [sub_eq_add_neg, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hjoin (Real.exp_pos D).le)
  rw [← Prob.avg_const_mul]
  apply Prob.avg_mono_w
  intro x hpos
  rw [← Prob.avg_const_mul,← Prob.avg_const_mul]
  apply Prob.avg_mono_w
  intro z hpos'
  have hx0 := pairProd_nonneg (fun i j h => (hx i j h).nn) x
  have hz0 := pairProd_nonneg (fun i j h => (hz i j h).nn) z
  have hy0 := crossProd_nonneg (fun i j => (hy i j).nn) x z
  have nn : 0 ≤ Real.exp D *
      (if Clique c true E (Fin.append x z) then pairProd X x * pairProd Z z * crossProd Y x z
       else 0) := mul_nonneg (Real.exp_pos _).le (by split <;> positivity)
  by_cases h : F x
  · rw [ite_eq_left h]
    by_cases ht : 0 < T x z
    · obtain ⟨hadm,hbound⟩ := hT x z hpos hpos' h ht
      rw [ite_eq_left hadm]
      exact (mul_le_mul_of_nonneg_left hbound hx0).trans_eq (by ring)
    exact (mul_nonpos_of_nonneg_of_nonpos hx0 (not_lt.mp ht)).trans nn
  rw [ite_eq_right h,zero_mul]
  exact nn

/-- An integrated attachment is enough. Neither a conditional exceptional probability
nor a second sampling estimate on the weight is needed. -/
theorem paid_extension_false {c : Finset V → Bool} {E : V → V → Prop}
    {π : Prob V} (hparent : Rare p c (k+1) π E) (ha : 2^k = a)
    {ξ ρ : Fin a → Prob V}
    (hξ : ∀ i, (ξ i).dom (rCost p (k+1)) π)
    (hρ : ∀ i, (ρ i).dom (rCost p (k+1)) π)
    {X Z Y : Fin a → Fin a → V → V → ℝ}
    (hx : ∀ i j, i < j → Weight p (dCost p k) (ξ i) (ξ j) (X i j))
    (hz : ∀ i j, i < j → Weight p (dCost p (k+1)) (ρ i) (ρ j) (Z i j))
    (hy : ∀ i j, Weight p (dCost p (k+1)) (ξ i) (ρ j) (Y i j))
    (F : (Fin a → V) → Prop) (T : (Fin a → V) → (Fin a → V) → ℝ) (D Λ : ℝ)
    (hD : D + dCost p k + 8 ≤ dCost p (k+1))
    (hG : Real.exp (-(dCost p k)) <
      (Prob.pi ξ).avg (fun x => if F x then pairProd X x else 0))
    (hT : ∀ x z, 0 < (Prob.pi ξ).w x → 0 < (Prob.pi ρ).w z →
      F x → 0 < T x z →
      Clique c true E (Fin.append x z) ∧
      T x z ≤ Real.exp D * (pairProd Z z * crossProd Y x z))
    (hatt : 1/2 * (Prob.pi ξ).avg (packetMask F X Λ) -
        Real.exp (-(dCost p k+(a:ℝ)^2*Λ+10)) ≤
      (Prob.pi ξ).avg (fun x => packetMask F X Λ x * (Prob.pi ρ).avg (T x))) :
    False := by
  have hl := packetMask_gain (Prob.pi ξ) F X Λ (dCost p k)
    (fun x => (Prob.pi ρ).avg (T x))
    ((half_le_self (Real.exp_pos _).le).trans hG.le) hatt
  have h := hl.trans (rare_transfer hparent ha hξ hρ hx hz hy F T D hT)
  have hu : Real.exp (D - dCost p (k+1)) ≤ Real.exp (-(dCost p k) - 8) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_sub (-(dCost p k)) 8] at hu
  exact (div_lt_div_of_pos_left (Real.exp_pos (-(dCost p k))) (by norm_num : (0:ℝ)<8)
    (by linarith [Real.add_one_le_exp 8] : 8 < Real.exp 8)).not_ge (h.trans hu)

end R3

end

/-! The weighted comparison in Section 8, also allowing new arms and new old pairs. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure

section
variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype V] [Nonempty V] {A : OptProblem I V}

omit [Nonempty V] in
theorem K_nn (Z : OptResult A) (e : Finset I) (x : I → V) : 0 ≤ Z.K e x := by
  unfold OptResult.K
  split
  · exact Opt.kernel_nn _ _ _
  · exact zero_le_one

omit [Nonempty V] in
theorem F_nn (Z : OptResult A) (D : ℝ) (f : Finset I) (x : I → V) :
    0 ≤ Z.F D f x := by
  have hq : 0 ≤ Z.Q.within f x := Z.Q.mass_nonneg _
  have hg : 0 ≤ Z.Γ f x := mul_nonneg (prod_nonneg fun _ _ => Prob.nn _ _)
    (prod_nonneg fun _ _ => K_nn _ _ _)
  unfold OptResult.F
  split
  · exact le_min (div_nonneg hq hg) (Real.exp_pos _).le
  · exact zero_le_one

private def mixedTemplate (Z : OptResult A) (m : J → I) (M : Fac J V) : Fac J V :=
  fun e => if e ∈ Copies.retained m A.edges then moved Z m e else M e

private theorem template_ok (Z : OptResult A) (B : OptProblem J V) (m : J → I)
    (K M : Fac J V) (u : Finset J → ℝ) (mv : Move Z B m) (ex : Extra A B m K M u)
    (hg : B.Good) : B.template (mixedTemplate Z m M) := by
  intro e he
  unfold mixedTemplate
  by_cases hr : e ∈ Copies.retained m A.edges
  · simpa only [hr,ite_true] using moved_data Z mv hg hr
  · simpa only [hr,ite_false] using ex.ok e (mem_sdiff.mpr ⟨he,hr⟩)

private theorem template_cost (Z : OptResult A) (B : OptProblem J V) (m : J → I)
    (K M : Fac J V) (u : Finset J → ℝ) (mv : Move Z B m) (ex : Extra A B m K M u)
    (hg : B.Good) (x : J → V)
    (hpos : ∀ e ∈ B.edges, 0 < graph Z m K e x)
    (hM : ∀ e ∈ Copies.retained m A.edges, 0 < relabelFac m Z.Mdagger e x) :
    (∀ e ∈ B.edges, 0 < mixedTemplate Z m M e x) ∧
    B.β*(∑ e ∈ B.edges, Real.log (graph Z m K e x)) - B.charge (mixedTemplate Z m M) x ≤
      (∑ e ∈ Copies.retained m A.edges, relabelFac m Z.d e x) +
      (Copies.retained m A.edges).card * (5:ℝ) + ∑ e ∈ uncharged A B m, u e := by
  let R := Copies.retained m A.edges
  let v := fun e => B.β * Real.log (graph Z m K e x) - B.c e * Real.log (mixedTemplate Z m M e x)
  have h1 (e : Finset J) (he : e ∈ R) :
      0 < mixedTemplate Z m M e x ∧ v e ≤ relabelFac m Z.d e x + 5 := by
    unfold R at he
    simpa only [mixedTemplate,graph,he,ite_true,v] using moved_score Z mv hg he x (hM e he)
  have h2 (e : Finset J) (he : e ∈ uncharged A B m) :
      0 < mixedTemplate Z m M e x ∧ v e ≤ u e := by
    obtain ⟨hp,hn⟩ := mem_sdiff.mp he
    have hk : 0 < K e x := by simpa only [graph,hn,ite_false] using hpos e hp
    simpa only [mixedTemplate,graph,hn,ite_false,v] using ex.cost e he x hk
  constructor
  · intro e he
    by_cases hr : e ∈ R
    · exact (h1 e hr).1
    · exact (h2 e (mem_sdiff.mpr ⟨he,hr⟩)).1
  · have hr := sum_le_sum (fun e he => (h1 e he).2)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hr
    rw [OptProblem.charge,mul_sum,← sum_sub_distrib]
    change ∑ e ∈ B.edges, v e ≤ _
    rw [← sum_sdiff mv.pairs (f:=v), add_comm]
    exact add_le_add hr (sum_le_sum fun e he => (h2 e he).2)

private theorem weight_nn {Z : OptResult A} {D : ℝ} {B : OptProblem J V} {m : J → I}
    {K : Fac J V} {event : (J → V) → Prop} {H a L : ℝ}
    (h : Ready Z D B m K event H a L) (x : J → V) :
    0 ≤ weight Z D B m K event x := by
  unfold weight
  split
  · exact mul_nonneg (prod_nonneg fun e he => ((h.cap e he).2 x).1)
      (prod_nonneg fun e _ => F_nn _ _ _ _)
  · exact le_rfl

private theorem weight_data {Z : OptResult A} {D : ℝ} {B : OptProblem J V} {m : J → I}
    {K : Fac J V} {event : (J → V) → Prop} {H a L : ℝ}
    (h : Ready Z D B m K event H a L) (x : J → V)
    (hx : 0 < weight Z D B m K event x) :
    (∀ e ∈ B.edges, 0 < graph Z m K e x) ∧
    Real.log (weight Z D B m K event x) =
      (∑ e ∈ B.edges, Real.log (graph Z m K e x)) +
      ∑ f ∈ Copies.retained m A.faces, Real.log (relabelFac m (Z.F D) f x) := by
  have hev : event x := by
    by_contra hn
    simp [weight,hn] at hx
  rw [weight,ite_eq_left hev] at hx ⊢
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx.ne'
  have hK := (Finset.prod_ne_zero_iff.mp h₁)
  refine ⟨fun e he => lt_of_le_of_ne ((h.cap e he).2 x).1 (hK e he).symm,?_⟩
  unfold mulF at h₁ h₂ ⊢
  rw [Real.log_mul h₁ h₂,Real.log_prod hK, Real.log_prod (Finset.prod_ne_zero_iff.mp h₂)]

omit [Nonempty V] in
theorem edges_size {B : OptProblem J V} (h : B.Good) :
    (B.edges.card:ℝ) ≤ (B.t:ℝ)^2 := by
  have hsub : B.edges ⊆ pairs univ := filter_subset .. 
  have hcount : B.edges.card ≤ (Fintype.card J)^2 := (card_le_card hsub).trans (by
    rw [pairs,card_powersetCard,card_univ]
    exact Nat.choose_le_pow _ _)
  exact_mod_cast hcount.trans (Nat.pow_le_pow_left (Nat.le_of_succ_le h.size) 2)

end

theorem weightedtrial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Fintype V] [Nonempty V] {A : OptProblem I V} (Z : OptResult A)
    (D : ℝ) (B : OptProblem J V) (m : J → I) (K M : Fac J V) (u : Finset J → ℝ)
    (event : (J → V) → Prop) (H a L : ℝ)
    (move : Move Z B m) (extra : Extra A B m K M u)
    (ready : Ready Z D B m K event H a L) :
    ∃ Q : OptTrial B, B.energy Q.Q Q.M ≤
      H + a + 10*((B.t:ℝ)+1)^3 + ∑ e ∈ uncharged A B m, u e := by
  let X := weight Z D B m K event
  let hm := H + (Copies.retained m A.edges).card * (5:ℝ) + ∑ e ∈ uncharged A B m,u e
  have hw (x : J → V) (hx : 0 < B.prior.w x) (hy : 0 < X x) :
      B.hard x ∧ (∀ e ∈ B.edges, 0 < mixedTemplate Z m M e x) ∧
      (∀ e ∈ B.edges, 0 < graph Z m K e x) ∧
      Real.log (X x) - (1-B.β)*(∑ e ∈ B.edges, Real.log (graph Z m K e x)) -
        B.charge (mixedTemplate Z m M) x ≤ hm := by
    obtain ⟨hh,hM,hcost⟩ := ready.data x hx hy
    obtain ⟨hpos,heq⟩ := weight_data ready x hy
    have hg := move.good ⟨x,hx,hh⟩
    obtain ⟨hM',hprice⟩ := template_cost Z B m K M u move extra hg x hpos hM
    refine ⟨hh,hM',hpos,?_⟩
    unfold X hm
    rw [heq]
    unfold score at hcost
    linarith only [hprice,hcost]
  obtain ⟨Q,hQ⟩ := normalized_cost B (graph Z m K) (mixedTemplate Z m M) X a hm L move.good
    (weight_nn ready) ready.mass ready.cap ready.norm ready.tiny (template_ok Z B m K M u move extra) hw
  obtain ⟨x,hx⟩ := Q.Q.pos_some
  have hg := move.good ⟨x,Prob.ac_pos Q.ac hx,Q.hard x hx⟩
  have hb : ((Copies.retained m A.edges).card : ℝ) ≤ (B.t:ℝ)^2 :=
    (Nat.cast_le.mpr (card_le_card move.pairs)).trans (edges_size hg)
  refine ⟨Q,hQ.trans ?_⟩
  unfold hm
  nlinarith only [hb,Nat.cast_nonneg (α:=ℝ) B.t,sq_nonneg (B.t:ℝ),show 0 ≤ (B.t:ℝ)^3 by positivity]

end R3.Pressure

end

/-! Copying arbitrary leaf laws and testing only the relevant marginal. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.PacketAttach
open Params

variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype V]

theorem sum_avg (ν : I → Prob V) (ξ : J → Prob V) (f : (I ⊕ J → V) → ℝ) :
    (Prob.pi (Sum.elim ν ξ)).avg f =
      (Prob.pi ν).avg (fun z => (Prob.pi ξ).avg (fun x => f (Sum.elim z x))) := by
  let e := (Equiv.sumArrowEquivProdArrow I J V).symm
  rw [Prob.avg, ← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  simp only [Prob.avg,mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
  change (∏ i, (Sum.elim ν ξ i).w (Sum.elim z x i)) * f (Sum.elim z x) =
      (∏ i, (ν i).w (z i)) * ((∏ j, (ξ j).w (x j)) * f (Sum.elim z x))
  rw [Fintype.prod_sum_type, mul_assoc]
  rfl

variable [Nonempty V]

theorem avg_same {ν ρ : I → Prob V} {S : Finset I} {h : (I → V) → ℝ}
    (heq : ∀ i ∈ S, ν i = ρ i) (hdep : Depends S h) :
    (Prob.pi ν).avg h = (Prob.pi ρ).avg h := by
  let inc : S → I := Subtype.val
  let f (u : S → V) := h (fun i => if hi : i ∈ S then u ⟨i,hi⟩ else Classical.arbitrary V)
  have hdf : Depends univ f := by
    intro x y hx
    exact congrArg f (funext fun i => hx i (mem_univ i))
  have hi : Set.InjOn inc (↑(univ : Finset S)) := Subtype.val_injective.injOn
  have he (tau : I → Prob V) :
      (Prob.pi (tau ∘ inc)).avg f = (Prob.pi tau).avg h := by
    rw [avg_comp_injOn tau hi hdf]
    congr 1
    exact funext fun x => hdep _ _ (fun i h => by simp [inc,h])
  have h : ν ∘ inc = ρ ∘ inc := funext fun i => heq i i.property
  rw [← he ν, ← he ρ, h]

omit [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] in
private lemma mask_dep (S : Finset I) (u : I → V → ℝ) : Depends S (maskOne S u) :=
  fun _ _ h => prod_congr rfl (fun i hi => congrArg (u i) (h i hi))

omit [Fintype I] [DecidableEq I] [Nonempty V] in
private lemma means_eq {ν ρ : I → Prob V} {e : Finset I}
    (heq : ∀ i ∈ e, ν i = ρ i) (u : I → V → ℝ) :
    (∏ i ∈ e, (ν i).avg (u i)) = ∏ i ∈ e, (ρ i).avg (u i) :=
  prod_congr rfl fun i hi => by rw [heq i hi]

theorem ku_same {ν ρ : I → Prob V} {e : Finset I} {K : Fac I V} {lam H : ℝ}
    (heq : ∀ i ∈ e, ν i = ρ i) (hK : Depends e (K e))
    (h : KU ν K e lam H) : KU ρ K e lam H := by
  intro u hu
  have hd : Depends e (fun x => K e x * maskOne e u x) :=
    fun x y hxy => congrArg₂ (· * ·) (hK x y hxy) (mask_dep e u x y hxy)
  rw [← avg_same heq hd, ← means_eq heq]
  exact h u hu

omit [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] in
private lemma kg_dep {f : Finset I} {K : Fac I V}
    (hK : ∀ e ∈ pairs f, Depends e (K e)) : Depends f (kg K f) := by
  intro x y hxy
  exact prod_congr rfl fun e he => hK e he x y fun i hi =>
    hxy i ((mem_powersetCard.mp he).1 hi)

theorem fu_same {ν ρ : I → Prob V} {f : Finset I} {K F : Fac I V} {lam B H : ℝ}
    (heq : ∀ i ∈ f, ν i = ρ i)
    (hK : ∀ e ∈ pairs f, Depends e (K e)) (hF : Depends f (F f))
    (h : FU ν K F f lam B H) : FU ρ K F f lam B H := by
  intro u v hu hv
  have hv' : Depends f (kg v f) := kg_dep fun e he => (hv e he).1
  have hl : Depends f (fun x => kg K f x * F f x * maskOne f u x * kg v f x) := by
    intro x y hxy
    dsimp only
    rw [kg_dep hK x y hxy, hF x y hxy, mask_dep f u x y hxy, hv' x y hxy]
  have hr : Depends f (fun x => kg K f x * maskOne f u x * kg v f x) := by
    intro x y hxy
    dsimp only
    rw [kg_dep hK x y hxy, mask_dep f u x y hxy, hv' x y hxy]
  rw [← avg_same heq hl, ← avg_same heq hr, ← means_eq heq]
  exact h u v hu hv

variable {p : ℕ} {i : I} {E T : Finset (Finset I)} {S : Finset J}
  {ν : I → Prob V} {ξ : J → Prob V} {K F : Fac I V}

omit [Fintype J] [Nonempty V] in
private lemma law_scope {U : Finset (Finset I)} {e : Finset (I ⊕ J)}
    (h : Tests p ν K F E T) (h' : ∀ j, Tests p (Function.update ν i (ξ j)) K F E T)
    (he : e ∈ grow i U S) :
    ∃ ρ : I → Prob V, Tests p ρ K F E T ∧
      ∀ l ∈ e, (ρ ∘ collapse i) l = Sum.elim ν ξ l := by
  rcases mem_union.mp he with h1|h2
  · refine ⟨ν,h,?_⟩
    obtain ⟨d,_,rfl⟩ := mem_image.mp h1
    intro l hl
    obtain ⟨u,_,rfl⟩ := mem_image.mp hl
    rfl
  · obtain ⟨j,_,h1⟩ := mem_biUnion.mp h2
    refine ⟨_,h' j,?_⟩
    obtain ⟨d,_,rfl⟩ := mem_image.mp h1
    intro l hl
    obtain ⟨u,_,rfl⟩ := mem_image.mp hl
    by_cases hu : u=i <;> simp [collapse,label,hu]

theorem lift_tests (h : Tests p ν K F E T) (h' : ∀ j, Tests p (Function.update ν i (ξ j)) K F E T)
    (hs : SimpleScopes E T) (hK : BoundedFac K E (cap p))
    (hF : BoundedFac F T (sc p 9)) (S : Finset J) :
    Tests p (Sum.elim ν ξ) (relabelFac (collapse i) K) (relabelFac (collapse i) F)
      (grow i E S) (grow i T S) := by
  constructor
  · intro e he
    obtain ⟨ρ,hρ,hg⟩ := law_scope h h' he
    obtain ⟨hr,hi⟩ := mem_grow he
    exact ku_same hg (relabel_depends _ _ _) ((hρ.ku _ hr).relabel hi (hK _ hr).1)
  · intro f hf
    obtain ⟨ρ,hρ,hg⟩ := law_scope h h' hf
    obtain ⟨hr,hi⟩ := mem_grow hf
    have hk : ∀ e ∈ pairs (f.image (collapse i)), Depends e (K e) :=
      fun e he => (hK _ ((hs.2 _ hr).2 he)).1
    exact fu_same hg (fun _ _ => relabel_depends _ _ _) (relabel_depends _ _ _)
      ((hρ.fu _ hr).relabel hi hk (hF _ hr).1)

end R3.PacketAttach

end

/-! The copied certificate tests for Section 8 of Hexagon 2612.02598v2.
For a single leaf and a single future copy, only the two representative
coordinates are overwritten. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure

variable {q n a : ℕ} {V : Type} [Fintype V] {A : OptProblem (Pos q n a) V}

def oldAt (r : Role q n) (i₀ j : Fin a) (y : Pos q n a) (x : Pos q n a → V) :
    Pos q n a → V :=
  Function.update (Function.update x (fstY q n a) (x y)) (.inl (r,i₀)) (x (.inl (r,j)))

def insertEvent (p k : ℕ) (Z : OptResult A) (c : Finset V → Bool)
    (L : Finset (Role q n)) (r : Role q n) (i₀ : Fin a) (F : (Fin a → V) → Prop)
    (x : Pos q n a → V) : Prop :=
  F (fun j => x (.inl (r,j))) ∧
  (∀ (j : Fin a) y, y ∈ A.future →
    profile Z (Params.energy p k) (floorCost p) 1 (spread p 1)
      (insertMap L r i₀) (oldAt r i₀ j y x)) ∧
  (∀ (j l : Fin a), j ≠ l → ∀ y ∈ A.future,
    blueMark c (x y) (x (.inl (r,j))) (x (.inl (r,l))) = 0)

end R3.Pressure

end

/-! The extra graph on the copied positions for insertion. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure

variable {V : Type} {q n a p : ℕ}
  {r : Role q n} {L C : Finset (Role q n)} {i₀ : Fin a}

def slot (r : Role q n) (i : Fin a) : Pos q n a := .inl (r,i)

def cell (r : Role q n) (s : Fin a × Fin a) : Finset (Pos q n a) :=
  {slot r s.1,slot r s.2}

def ordered (a : ℕ) : Finset (Fin a × Fin a) := univ.filter fun z => z.1 < z.2

theorem cell_inj (r : Role q n) : Set.InjOn (cell (a:=a) r) (ordered a) := by
  intro u hu v hv he
  have h1 : u.1 < u.2 := (mem_filter.mp hu).2
  have h2 : v.1 < v.2 := (mem_filter.mp hv).2
  have ha : slot r u.1 ∈ cell r v := he ▸ (show slot r u.1 ∈ cell r u by simp [cell])
  have hb : slot r u.2 ∈ cell r v := he ▸ (show slot r u.2 ∈ cell r u by simp [cell])
  simp only [cell,slot,mem_insert,mem_singleton,Sum.inl.injEq,Prod.mk.injEq,
    true_and] at ha hb
  apply Prod.ext <;> omega

def cellVal (r : Role q n) (W : Fin a → Fin a → V → V → ℝ)
    (s : Fin a × Fin a) (x : Pos q n a → V) : ℝ :=
  W s.1 s.2 (x (slot r s.1)) (x (slot r s.2))

def insertPairs (r : Role q n) (W : Fin a → Fin a → V → V → ℝ) : Fac (Pos q n a) V :=
  fun e x => if h : ∃ s ∈ ordered a, cell r s = e then cellVal r W (Classical.choose h) x else 1

theorem ordered_pair {s : Fin a × Fin a} (hs : s ∈ ordered a)
    (W : Fin a → Fin a → V → V → ℝ) (r : Role q n) (x : Pos q n a → V) :
    insertPairs r W (cell r s) x = cellVal r W s x := by
  have hh : ∃ z ∈ ordered a, cell r z = cell r s := ⟨s,hs,rfl⟩
  rw [insertPairs,dite_eq_left hh]
  exact congrArg (fun u => cellVal r W u x)
    (cell_inj r (Classical.choose_spec hh).1 hs (Classical.choose_spec hh).2)

theorem sums_cell (W : Fin a → Fin a → V → V → ℝ) (r : Role q n) (x : Pos q n a → V) :
    (∏ e ∈ (ordered a).image (cell r), insertPairs r W e x) =
      pairProd W (fun j => x (.inl (r,j))) := by
  rw [prod_image (cell_inj r)]
  calc
    _ = ∏ s ∈ ordered a, cellVal r W s x :=
      prod_congr rfl fun _ hs => ordered_pair hs W r x
    _ = _ := by
      rw [ordered, prod_filter, Fintype.prod_prod_type]
      simp only [pairProd,prod_filter,cellVal,slot]

theorem on_slot (h : r ∈ L) (i : Fin a) :
    insertMap L r i₀ (slot r i) = slot r i₀ := by
  simp [insertMap,relabel,copy,slot,h]

theorem cell_free (h : r ∈ L) {s : Fin a × Fin a} (hs : s ∈ ordered a) :
    ¬ Set.InjOn (insertMap L r i₀) (cell r s) := by
  intro hi
  have he := hi (x₁:=slot r s.1) (x₂:=slot r s.2)
    (by simp [cell]) (by simp [cell]) ((on_slot h s.1).trans (on_slot h s.2).symm)
  have hne := (mem_filter.mp hs).2.ne
  simp [slot,hne] at he

variable [Fintype V] [Nonempty V] {A B : OptProblem (Pos q n a) V}

omit [Nonempty V] in
theorem cell_edge (h : r ∈ L) (hb : B.future = future a L)
    {s : Fin a × Fin a} (hs : s ∈ ordered a) : cell r s ∈ B.edges := by
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
  · have hne := (mem_filter.mp hs).2.ne
    simp [cell,slot,hne]
  · have he : cell r s ∩ B.future = ∅ := by
      ext i
      rw [hb]
      simp only [cell,slot,mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
      rintro ⟨(rfl|rfl),hi⟩ <;> simp [h] at hi
    rw [OptProblem.allowed,he,card_empty]
    exact Nat.zero_le _

theorem insert_pairs_prod (Z : OptResult A) (h : r ∈ L) (hb : B.future = future a L)
    (i₀ : Fin a) (W : Fin a → Fin a → V → V → ℝ) (x : Pos q n a → V)
    (hsub : Copies.retained (insertMap L r i₀) A.edges ⊆ B.edges) :
    mulF (graph Z (insertMap L r i₀) (insertPairs r W)) B.edges x =
      mulF (relabelFac (insertMap L r i₀) Z.K)
        (Copies.retained (insertMap L r i₀) A.edges) x *
      pairProd W (fun j => x (.inl (r,j))) := by
  let m := insertMap L r i₀
  let G := graph Z m (insertPairs r W)
  have hfr (e) (he : e ∈ (ordered a).image (cell r)) : e ∈ uncharged A B m := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    exact mem_sdiff.mpr ⟨cell_edge h hb hs,fun hm => cell_free h hs (Copies.retained_iff.mp hm).2⟩
  have hfull (e) (he : e ∈ uncharged A B m) : G e x = insertPairs r W e x :=
    by simp only [G,graph,ite_eq_right (mem_sdiff.mp he).2]
  have heq : (∏ e ∈ uncharged A B m, G e x) = pairProd W (fun j => x (.inl (r,j))) := by
    rw [prod_congr rfl hfull,← sums_cell W r x]
    symm
    refine prod_subset hfr ?_
    intro e he hn
    rw [insertPairs,dite_eq_right (show ¬ ∃ s ∈ ordered a, cell r s = e from
      fun hz => hn (mem_image.mpr hz))]
  unfold mulF
  rw [← prod_sdiff hsub,mul_comm]
  exact congrArg₂ (· * ·) (prod_congr rfl fun _ he => by simp only [graph,ite_eq_left he]) heq


omit [Nonempty V] in
theorem retained_edges {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : OptProblem I V} {B : OptProblem J V} (m : J → I)
    (hf : ∀ j ∈ B.future, m j ∈ A.future) :
    Copies.retained m A.edges ⊆ B.edges := by
  intro T hT
  obtain ⟨he,hi⟩ := Copies.retained_iff.mp hT
  obtain ⟨hp,ha⟩ := mem_filter.mp he
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
  · exact (card_image_of_injOn hi).symm.trans (mem_powersetCard.mp hp).2
  have hs : (T ∩ B.future).image m ⊆ T.image m ∩ A.future := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨ht,hf'⟩ := mem_inter.mp hj
    exact mem_inter.mpr ⟨mem_image_of_mem m ht,hf j hf'⟩
  have hj : Set.InjOn m ((T ∩ B.future : Finset J) : Set J) :=
    hi.mono (by intro j h;exact (mem_inter.mp h).1)
  exact (card_image_of_injOn hj).symm.le.trans ((card_le_card hs).trans ha)

omit [Nonempty V] in
theorem insert_subset (hA : A.future = future a L) (hB : B.future = A.future)
    (r : Role q n) (i₀ : Fin a) :
    Copies.retained (insertMap L r i₀) A.edges ⊆ B.edges := by
  apply retained_edges
  intro i hi
  rw [hB,hA] at hi
  simp only [insertMap,relabel,hi,ite_true,Option.getD_some,hA]
  exact fstY_mem _ _

end R3.Pressure

end

/-! The two deletion estimates for attaching leaves, in Section 2 of
Hexagon 2612.02598v2. In the first estimate the leaves consist of two
independent copies of one family. In the second a pair of incident edges
is kept, with its two leaf positions and one centre position marked. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.PacketAttach
open Params

variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype V] {ν : I → Prob V} {ξ : J → Prob V}
  {K F : Fac I V} {E T : Finset (Finset I)} {i : I} {p : ℕ}
  {c : J → (I → V) → V → ℝ} {M : (J → V) → ℝ}

omit [Fintype I] [DecidableEq J] [Fintype J] [Fintype V] in
lemma arm_nn {L D : ℝ} (hk : BoundedFac K E L) (hf : BoundedFac F T D)
    (i : I) (z : I → V) (v : V) :
    0 ≤ arm K F E T i z v :=
  mul_nonneg (mul_nonnegative hk (filter_subset _ _) _)
    (mul_nonnegative hf (filter_subset _ _) _)

omit [Fintype I] [DecidableEq J] [Fintype J] [Fintype V] in
lemma base_nn {L D : ℝ} (hk : BoundedFac K E L) (hf : BoundedFac F T D)
    (i : I) (z : I → V) :
    0 ≤ base K F E T i z :=
  mul_nonneg (mul_nonnegative hk (filter_subset _ _) _)
    (mul_nonnegative hf (filter_subset _ _) _)

omit [DecidableEq J] [Fintype J] [Fintype V] in
lemma cap_factor (hp : Scale p) (hi : Fintype.card I ≤ t p)
    (hs : SimpleScopes E T) (hk : BoundedFac K E (cap p)) (hf : BoundedFac F T (sc p 9))
    (i : I) (hc : ∀ j z v, 0 ≤ c j z v ∧ c j z v ≤ 1) :
    PairStar.Cap (factor K F E T i c) (sc p 410) := by
  intro j z v
  have ha := arm_nn hk hf i z v
  obtain ⟨he,ht⟩ := scope_counts hp (by omega : Fintype.card I ≤ 3*t p) hs
  refine ⟨mul_nonneg ha (hc j z v).1, (mul_le_of_le_one_right ha (hc j z v).2).trans ?_⟩
  have h₁ := mul_bound hk (filter_subset (fun e => i ∈ e) E) (sc_pos p 400).le he
    (Function.update z i v)
  have h₂ := mul_bound hf (filter_subset (fun f => i ∈ f) T) (sc_pos p 9).le ht
    (Function.update z i v)
  unfold arm arms
  exact (mul_le_mul h₁ h₂ (mul_nonnegative hf (filter_subset _ _) _) (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hp.logcap)

private lemma by_leaf (ν : I → Prob V) (ξ : J → Prob V) (M : (J → V) → ℝ)
    (U N : (I ⊕ J → V) → ℝ) :
    (Prob.pi (Sum.elim ν ξ)).avg (fun w => U w * M (w ∘ Sum.inr) * N w) =
    (Prob.pi ξ).avg (fun x => M x * (Prob.pi ν).avg
      (fun z => U (Sum.elim z x) * N (Sum.elim z x))) := by
  rw [sum_avg, Prob.avg_comm (Prob.pi ν) (Prob.pi ξ)]
  congr 1
  funext x
  rw [← Prob.avg_const_mul]
  congr 1
  funext z
  have h : (Sum.elim z x) ∘ Sum.inr = x := rfl
  simp only [h]
  ring

private lemma leaf_mask_mean (ν : I → Prob V) (ξ : J → Prob V) (M : (J → V) → ℝ) :
    (Prob.pi (Sum.elim ν ξ)).avg (fun w => M (w ∘ Sum.inr)) = (Prob.pi ξ).avg M := by
  rw [sum_avg]
  exact (Prob.pi ν).avg_const ((Prob.pi ξ).avg M)

variable [Nonempty V]

private lemma delete_copies (hp : Scale p) (hi : Fintype.card I ≤ t p)
    (hj : Fintype.card J ≤ 2*t p) (hs : SimpleScopes E T)
    (hk : BoundedFac K E (cap p)) (hf : BoundedFac F T (sc p 9))
    (hTests : Tests p ν K F E T) (hTests' : ∀ j, Tests p (Function.update ν i (ξ j)) K F E T)
    (hc : ∀ j z v, 0 ≤ c j z v ∧ c j z v ≤ 1) (hM : Mask M)
    (S : Finset J) (E₀ T₀ : Finset (Finset (I ⊕ J)))
    (U : Finset (I ⊕ J)) (N : (I ⊕ J → V) → ℝ)
    (he : E₀ ⊆ grow i E S) (ht : T₀ ⊆ grow i T S) (hs₀ : SimpleScopes E₀ T₀)
    (hUN : Depends U N) (hN : Mask N) (hUE : ∀ e ∈ grow i E S \ E₀, ¬e ⊆ U)
    (hUT : ∀ f ∈ grow i T S \ T₀, ¬f ⊆ U) :
    (Prob.pi ξ).avg (fun x => M x * (Prob.pi ν).avg (fun z =>
      base K F E T i z * PairStar.val (factor K F E T i c) S x z * N (Sum.elim z x))) ≤
    (1+small p) * (Prob.pi ξ).avg (fun x => M x * (Prob.pi ν).avg (fun z =>
      mulF (relabelFac (collapse i) K) E₀ (Sum.elim z x) *
      mulF (relabelFac (collapse i) F) T₀ (Sum.elim z x) * N (Sum.elim z x))) +
    small p * (Prob.pi ξ).avg M + Real.exp (-(sc p 460)) := by
  let M' := fun w : I ⊕ J → V => M (w ∘ Sum.inr)
  have hM' : Mask M' := fun w => hM _
  have hdM : Depends leaves M' := by
    intro x y h
    exact congrArg M (funext fun j => h _ (mem_image_of_mem _ (mem_univ j)))
  have hsize : Fintype.card (I ⊕ J) ≤ 3*t p := by rw [Fintype.card_sum]; omega
  have hK := hk.relabel (collapse i) (grow i E S) (fun _ he => (mem_grow he).1)
  have hF := hf.relabel (collapse i) (grow i T S) (fun _ he => (mem_grow he).1)
  have h := packet_delete hp hsize (simple_grow hs i S) hK hF (lift_tests hTests hTests' hs hk hf S)
    he ht hs₀ leaves U M' N hdM hM' hUN hN (fun _ he => no_leaf_pair hs he) hUE hUT
  unfold M' at h
  rw [by_leaf ν ξ M (fun w => mulF (relabelFac (collapse i) K) (grow i E S) w *
    mulF (relabelFac (collapse i) F) (grow i T S) w) N, by_leaf ν ξ M
    (fun w => mulF (relabelFac (collapse i) K) E₀ w *
    mulF (relabelFac (collapse i) F) T₀ w) N, leaf_mask_mean] at h
  refine le_trans ?_ (h.trans ?_)
  · apply Prob.avg_mono
    intro x
    apply mul_le_mul_of_nonneg_left _ (hM x).1
    apply Prob.avg_mono
    intro z
    rw [grow_product hk hf]
    apply mul_le_mul_of_nonneg_right _ (hN _).1
    change base K F E T i z * _ ≤ base K F E T i z * _
    apply mul_le_mul_of_nonneg_left _ (base_nn hk hf _ _)
    apply prod_le_prod₀
    · intro j _
      exact mul_nonneg (arm_nn hk hf _ _ _) (hc j z _).1
    · intro j _
      exact mul_le_of_le_one_right (arm_nn hk hf _ _ _) (hc j z _).2
  · refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hp.ρ_small) ?_)
      (mul_le_mul_of_nonneg_right hp.ρ_small (Prob.avg_nonneg _ fun x => (hM x).1))) le_rfl
    exact Prob.avg_nonneg _ fun x => mul_nonneg (hM x).1 (Prob.avg_nonneg _ fun z =>
      mul_nonneg (mul_nonneg (mul_nonnegative hK he _) (mul_nonnegative hF ht _)) (hN _).1)


private lemma unmarked_one (hp : Scale p) (hi : Fintype.card I ≤ t p)
    (hj : Fintype.card J ≤ 2*t p) (hs : SimpleScopes E T)
    (hk : BoundedFac K E (cap p)) (hf : BoundedFac F T (sc p 9))
    (hTests : Tests p ν K F E T) (hTests' : ∀ j, Tests p (Function.update ν i (ξ j)) K F E T)
    (hc : ∀ j z v, 0 ≤ c j z v ∧ c j z v ≤ 1) (hM : Mask M) (S : Finset J) :
    (Prob.pi ξ).avg (fun x => M x * (Prob.pi ν).avg (fun z =>
      base K F E T i z * PairStar.val (factor K F E T i c) S x z)) ≤
    ((1+small p) * (Prob.pi ν).avg (base K F E T i) + small p) *
      (Prob.pi ξ).avg M + Real.exp (-(sc p 460)) := by
  have hs' := simple_grow hs i S
  have hn : Mask (fun _ : I ⊕ J → V => (1:ℝ)) := by intro x; norm_num
  have he : ∀ e ∈ grow i E S \ core i E, ¬ e ⊆ ∅ := by
    intro e he h
    have hc := hs'.1 e (mem_sdiff.mp he).1
    rw [subset_empty.mp h,card_empty] at hc
    omega
  have ht : ∀ f ∈ grow i T S \ core i T, ¬ f ⊆ ∅ := by
    intro f hf h
    have hc := (hs'.2 f (mem_sdiff.mp hf).1).1
    rw [subset_empty.mp h,card_empty] at hc
    omega
  have h := delete_copies hp hi hj hs hk hf hTests hTests' hc hM S (core i E) (core i T)
    ∅ _ (core_sub ..) (core_sub ..) (simple_core hs i) (fun _ _ _ => rfl) hn he ht
  have hcore (x : J → V) (z : I → V) :
      mulF (relabelFac (collapse i) K) (core i E) (Sum.elim z x) *
      mulF (relabelFac (collapse i) F) (core i T) (Sum.elim z x) = base K F E T i z := by
    rw [core_mul hk,core_mul hf]
    rfl
  simp only [mul_one,hcore,Prob.avg_mul] at h
  refine h.trans_eq ?_
  ring

private lemma unmarked (hp : Scale p) (hi : Fintype.card I ≤ t p)
    (hj : Fintype.card J ≤ t p) (hs : SimpleScopes E T)
    (hk : BoundedFac K E (cap p)) (hf : BoundedFac F T (sc p 9))
    (hTests : Tests p ν K F E T) (hTests' : ∀ j, Tests p (Function.update ν i (ξ j)) K F E T)
    (hc : ∀ j z v, 0 ≤ c j z v ∧ c j z v ≤ 1)
    (S U : Finset J) (D : (J → V) × (J → V) → ℝ) (hD : Mask D) :
    ((Prob.pi ξ).prod (Prob.pi ξ)).avg
      (fun x => D x * (Prob.pi ν).avg (fun z => base K F E T i z *
        (PairStar.val (factor K F E T i c) S x.1 z * PairStar.val (factor K F E T i c) U x.2 z))) ≤
    ((1+small p) * (Prob.pi ν).avg (base K F E T i) + small p) *
      ((Prob.pi ξ).prod (Prob.pi ξ)).avg D + Real.exp (-(sc p 460)) := by
  let S' : Finset (J ⊕ J) := S.image Sum.inl
  let U' : Finset (J ⊕ J) := U.image Sum.inr
  let M' := fun x : J ⊕ J → V => D (x ∘ Sum.inl, x ∘ Sum.inr)
  let c' := Sum.elim c c
  have hJ : Fintype.card (J ⊕ J) ≤ 2*t p := by rw [Fintype.card_sum]; omega
  have hξ : ∀ l, Tests p (Function.update ν i (Sum.elim ξ ξ l)) K F E T := by
    rintro (j|j) <;> exact hTests' j
  have hc' : ∀ l z v, 0 ≤ c' l z v ∧ c' l z v ≤ 1 := by
    rintro (j|j) <;> exact hc j
  have hd : Disjoint S' U' := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    simp [U'] at hy
  have hw (x y : J → V) (z : I → V) :
      PairStar.val (factor K F E T i c') (S' ∪ U') (Sum.elim x y) z =
      PairStar.val (factor K F E T i c) S x z * PairStar.val (factor K F E T i c) U y z := by
    rw [PairStar.val,prod_union hd]
    unfold S' U'
    rw [prod_image Sum.inl_injective.injOn,prod_image Sum.inr_injective.injOn]
    rfl
  have h := unmarked_one hp hi hJ hs hk hf hTests hξ hc'
    (show Mask M' from fun _ => hD _) (S' ∪ U')
  rw [sum_avg, sum_avg] at h
  simp only [hw] at h
  rw [Prob.avg_prod, Prob.avg_prod]
  exact h

private lemma marked (hp : Scale p) (hi : Fintype.card I ≤ t p)
    (hj : Fintype.card J ≤ t p) (hs : SimpleScopes E T)
    (hk : BoundedFac K E (cap p)) (hf : BoundedFac F T (sc p 9))
    (hTests : Tests p ν K F E T) (hTests' : ∀ j, Tests p (Function.update ν i (ξ j)) K F E T)
    (hc : ∀ j z v, 0 ≤ c j z v ∧ c j z v ≤ 1) (hM : Mask M)
    (u : I) (j l : J) (B : V → V → V → ℝ)
    (hu : u ≠ i ∧ {i,u} ∈ E ∧ j ≠ l) (hb : ∀ y v w, 0 ≤ B y v w ∧ B y v w ≤ 1) :
    (Prob.pi ξ).avg (fun x => M x * (Prob.pi ν).avg (fun z =>
      base K F E T i z * PairStar.val (factor K F E T i c) univ x z * B (z u) (x j) (x l))) ≤
    (1+small p) * (Prob.pi ξ).avg (fun x => M x *
      response (ν u) (pairAt K i u) B (x j) (x l)) +
      small p * (Prob.pi ξ).avg M + Real.exp (-(sc p 460)) := by
  let N := fun w : I ⊕ J → V => B (w (.inl u)) (w (.inr j)) (w (.inr l))
  have hN : Mask N := fun _ => hb _ _ _
  have hd : Depends (marker u j l) N := by
    intro x y he
    unfold N
    rw [he (.inl u) (by simp [marker]), he (.inr j) (by simp [marker]),
      he (.inr l) (by simp [marker])]
  have h := delete_copies hp hi (by omega : Fintype.card J ≤ 2*t p) hs hk hf
    hTests hTests' hc hM univ (hold u j l) ∅ (marker u j l) N
    (hold_sub hu.1 hu.2.1 (mem_univ _) (mem_univ _)) (empty_subset _) (hold_simple ..) hd hN
    (fun _ he => mark_pair hs he) (fun _ he => mark_face hs (mem_sdiff.mp he).1)
  have hcore (x : J → V) :
      (Prob.pi ν).avg (fun z =>
        mulF (relabelFac (collapse i) K) (hold u j l) (Sum.elim z x) *
        mulF (relabelFac (collapse i) F) ∅ (Sum.elim z x) * N (Sum.elim z x)) =
      response (ν u) (pairAt K i u) B (x j) (x l) := by
    simp only [hold_mul hk hu.1 hu.2.1 hu.2.2]
    simp only [mulF,prod_empty,mul_one]
    exact Prob.avg_pi_apply ν u (fun y => pairAt K i u (x j) y * pairAt K i u (x l) y *
      B y (x j) (x l))
  simp only [hcore] at h
  exact h

theorem packet_attach : ∀ᶠ p : ℕ in atTop, Estimate p := by
  filter_upwards [scale_ok] with p hp
  intro I J A V _ _ _ _ _ _ _ ν ξ K F E T i c M u j l B R hi hj ha hr hr' hs hk hf
    hTests hTests' hc hM hu hB hg hone hprice
  have hb : 0 < small p := by
    have : 0 < (t p : ℝ) := sc_pos p 3
    unfold small
    positivity
  have hL : 1 ≤ sc p 410 := sc_one _ _
  have hh : (10000*((t p:ℝ) + sc p 410 + R + 1/small p))^8 ≤ sc p 460 := by
    have := sc_pos p 410
    exact le_trans (by gcongr) hp.high
  exact R3.attachment (Prob.pi ν) ξ (base K F E T i) (factor K F E T i c) M
    (fun a z x => B a (z (u a)) (x (j a)) (x (l a)))
    (fun a x => response (ν (u a)) (pairAt K i (u a)) (B a) (x (j a)) (x (l a)))
    (t p) (sc p 410) R (small p) (cost p) (sc p 460) hp.big hj ha hL hr rfl rfl hh
    (cap_factor hp hi hs hk hf i hc) hM (base_nn hk hf i) hg hone
    (fun a _ _ => hB a _ _ _) hprice
    (unmarked hp hi hj hs hk hf hTests hTests' hc)
    (fun a => marked hp hi hj hs hk hf hTests hTests' hc hM (u a) (j a) (l a) (B a)
      (hu a) (hB a))

end R3.PacketAttach

end

/-! Locality of scores and tests, and averaging without replacement errors. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure

section
variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype V] {A : OptProblem I V}

theorem K_dep (Z : OptResult A) (e : Finset I) : Depends e (Z.K e) := by
  intro x y he
  simp only [OptResult.K,Opt.kernel_dep Z.Qtilde e x y he]

theorem Mdagger_dep (Z : OptResult A) {e : Finset I} (he : e ∈ A.edges) :
    Depends e (Z.Mdagger e) := by
  intro x y h
  unfold OptResult.Mdagger rebase
  rw [(Z.price e he).1 x y h]
  congr 2
  exact congrArg Neg.neg (sum_congr rfl fun i hi => by rw [h i hi])

theorem d_dep (Z : OptResult A) {e : Finset I} (he : e ∈ A.edges) : Depends e (Z.d e) := by
  intro x y h
  unfold OptResult.d
  rw [K_dep Z e x y h,Mdagger_dep Z he x y h]

theorem Γ_dep (Z : OptResult A) (S : Finset I) : Depends S (Z.Γ S) := by
  intro x y h
  unfold OptResult.Γ kg mulF
  apply congrArg₂ (· * ·)
  · exact prod_congr rfl fun i hi => by rw [h i hi]
  · exact prod_congr rfl fun e he => K_dep Z e x y
      (fun i hi => h i ((mem_powersetCard.mp he).1 hi))

theorem F_dep (Z : OptResult A) (D : ℝ) (f : Finset I) : Depends f (Z.F D f) := by
  intro x y h
  simp only [OptResult.F,Opt.within_dep Z.Q f x y h,Γ_dep Z f x y h]

theorem localOK_depends (Z : OptResult A) (D J₀ : ℝ) (S : Finset I) :
    Depends S (localOK Z D J₀ S) := by
  intro x y h
  unfold localOK
  rw [Opt.within_dep Z.Q S x y h,K_dep Z S x y h,F_dep Z D S x y h]
  by_cases he : S ∈ A.edges
  · rw [Mdagger_dep Z he x y h,d_dep Z he x y h]
  · simp only [he,false_implies]

omit [Fintype I] [Fintype V] [DecidableEq J] in
theorem mult_zero (m : J → I) (S : Finset I) (h : ¬ S ⊆ univ.image m) :
    Copies.mult m S = 0 := by
  obtain ⟨i,hi,hno⟩ := not_subset.mp h
  have he : Copies.fiber m i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hno (mem_image.mpr ⟨j,mem_univ _,Copies.fiber_iff.mp hj⟩)
  exact prod_eq_zero hi (by simp [he])

omit [DecidableEq J] in
theorem reps_depends (Z : OptResult A) (D : ℝ) (m : J → I) :
    Depends (univ.image m) (reps Z D m) := by
  intro x y h
  unfold reps
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro e he
    by_cases hs : e ⊆ univ.image m
    · rw [d_dep Z he x y (fun i hi => h i (hs hi))]
    · simp only [mult_zero m e hs,zero_mul]
  · apply sum_congr rfl
    intro f _
    by_cases hs : f ⊆ univ.image m
    · rw [F_dep Z D f x y (fun i hi => h i (hs hi))]
    · simp only [mult_zero m f hs,zero_mul]

omit [DecidableEq J] in
theorem profile_depends (Z : OptResult A) (D J₀ A₀ H : ℝ) (m : J → I) :
    Depends (univ.image m) (profile Z D J₀ A₀ H m) := by
  intro x y h
  have hh : certified Z D J₀ m x = certified Z D J₀ m y := by
    apply propext
    constructor
    · intro hx S h1 h2 h3
      rw [← localOK_depends Z D J₀ S x y (fun i hi => h i (h3 hi))]
      exact hx S h1 h2 h3
    · intro hy S h1 h2 h3
      rw [localOK_depends Z D J₀ S x y (fun i hi => h i (h3 hi))]
      exact hy S h1 h2 h3
  unfold profile
  rw [hh,reps_depends Z D m x y h]

theorem score_expect [Nonempty J] [Nonempty V]
    (Z : OptResult A) (D : ℝ) (m : J → I) (x : J → V) :
    (Prob.pi (Copies.selector m)).avg (fun r => reps Z D m (x ∘ r)) = score Z D m x := by
  let F : Fac I V := fun f y => Real.log (Z.F D f y)
  have hF : ∀ f ∈ A.faces, Depends f (F f) :=
    fun f _ u v he => congrArg Real.log (F_dep Z D f u v he)
  unfold reps score
  rw [Prob.avg_add,Copies.sum_average m A.edges Z.d (fun _ => d_dep Z)]
  exact congrArg (_ + ·) (Copies.sum_average m A.faces F hF x)

theorem witness (Q : Prob (I → V)) (S : Finset I) (x : I → V)
    (h : 0 < Q.within S x) : ∃ y, 0 < Q.w y ∧ ∀ i ∈ S, y i = x i := by
  by_contra! hn
  unfold Prob.within Prob.mass at h
  apply (not_le_of_gt h)
  refine (Q.avg_mono_w (g := fun _ => 0) ?_).trans ?_
  · intro y hy
    obtain ⟨i,hi,hne⟩ := hn y hy
    rw [ite_eq_right (show ¬ (∀ j ∈ S, y j = x j) from fun hh => hne (hh i hi))]
  · rw [Prob.avg_zero]

theorem score_bound [Nonempty J] [Nonempty V] (Z : OptResult A) (D J₀ A₀ H : ℝ)
    (m : J → I) (x : J → V)
    (h : ∀ r : I → J, (∀ i ∈ univ.image m, m (r i) = i) →
      profile Z D J₀ A₀ H m (x ∘ r)) :
    score Z D m x ≤ Z.E - A₀ + H := by
  rw [← score_expect Z D m x,← (Prob.pi (Copies.selector m)).avg_const (Z.E-A₀+H)]
  apply Prob.avg_mono_w
  intro r hr
  have hs : ∀ i ∈ univ.image m, m (r i) = i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact Copies.selector_lifts _ _ hr _ ⟨j,Copies.fiber_iff.mpr rfl⟩
  linarith only [(abs_le.mp (h r hs).2).2]

end

theorem one_nn {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}
    (Z : OptResult A) (D : ℝ) (y : I) (x : I → V) : 0 ≤ oneProduct Z D y x :=
  mul_nonneg (prod_nonneg fun _ _ => K_nn _ _ _) (prod_nonneg fun _ _ => F_nn _ _ _ _)

theorem rep_mass {q n a p k : ℕ} {V : Type} [Fintype V] {A : OptProblem (Pos q n a) V}
    (Z : OptResult A) (L R : Finset (Role q n)) (A₀ : ℝ) (h : GoodMass p k Z L R A₀)
    (rep : Role q n → Fin a) :
    (Prob.pi Z.ν).avg (fun x =>
      if profile Z (Params.energy p k) (floorCost p) A₀ (spread p A₀)
        (relabel L R rep (some (fstY q n a))) x then 0 else
        oneProduct Z (Params.energy p k) (fstY q n a) x) ≤ 2*tol p := by
  refine le_trans ((Prob.pi Z.ν).avg_mono ?_) h
  intro x
  split
  · split
    · exact le_rfl
    · exact one_nn _ _ _ _
  next hnot =>
    split
    next hall => exact False.elim (hnot (hall rep))
    exact le_rfl

end R3.Pressure

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}

def validScores (p k : ℕ) (Z : OptResult A) (x : I → V) : Prop :=
  ∀ S : Finset I, S.card ≤ 3 → A.allowed S → localOK Z (energy p k) (floorCost p) S x

def clip (p : ℕ) (x : ℝ) := min (sc p 9) (max (-(floorCost p)) x)

def clippedSum (p k : ℕ) (Z : OptResult A) (x : I → V) :=
  (∑ e ∈ A.edges, clip p (Z.d e x)) +
  ∑ f ∈ A.faces, clip p (Real.log (Z.F (energy p k) f x))

def ClipAt (p : ℕ) : Prop :=
  ∀ {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    {A : OptProblem I V} (Z : OptResult A) {k : ℕ},
    1 ≤ k → k ≤ p → Post p k Z → OptEstimates p k Z →
    (Prob.pi Z.ν).avg (fun x => product Z (energy p k) x * clippedSum p k Z x) ≤ Z.E+5 ∧
    (Prob.pi Z.ν).avg (fun x => if validScores p k Z x then 0 else product Z (energy p k) x)
      ≤ (sc p 10)⁻¹

end R3.Pressure

end

/-! Projections of the one-leaf product to sets of old positions, as used
in Section 8 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure.Ins
open Params PacketAttach

variable {I J V : Type} [DecidableEq I] [DecidableEq J]
  {E T : Finset (Finset I)} {K F : Fac I V} {p : ℕ}

def trim (U : Finset I) (E : Finset (Finset I)) := E.filter (· ⊆ U)

def density (K F : Fac I V) (E T : Finset (Finset I)) (x : I → V) : ℝ :=
  mulF K E x * mulF F T x

lemma trim_sub (U : Finset I) (E : Finset (Finset I)) : trim U E ⊆ E := filter_subset _ _

lemma trim_simple (h : SimpleScopes E T) (U : Finset I) :
    SimpleScopes (trim U E) (trim U T) := by
  refine ⟨fun e he => h.1 e (mem_filter.mp he).1, ?_⟩
  intro f hf
  obtain ⟨ht,hu⟩ := mem_filter.mp hf
  exact ⟨(h.2 _ ht).1,fun e he => mem_filter.mpr
    ⟨(h.2 _ ht).2 he, (mem_powersetCard.mp he).1.trans hu⟩⟩

omit [DecidableEq I] in
lemma simple_all {U : Finset I} : SimpleScopes (pairs U) (triples U) := by
  refine ⟨fun _ h => (mem_powersetCard.mp h).2,fun _ h => ⟨(mem_powersetCard.mp h).2,?_⟩⟩
  exact fun e he => mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp he).1.trans (mem_powersetCard.mp h).1, (mem_powersetCard.mp he).2⟩

variable [Fintype I] [Fintype V] {ν : I → Prob V}

structure Family (p : ℕ) (ν : I → Prob V) (K F : Fac I V)
    (E T : Finset (Finset I)) : Prop where
  size : Fintype.card I ≤ t p
  simple : SimpleScopes E T
  capK : BoundedFac K E (cap p)
  capF : BoundedFac F T (sc p 9)
  tests : Tests p ν K F E T
  edge : ∀ e ∈ E, 1-delta p ≤ (Prob.pi ν).avg (K e)
  face : ∀ f ∈ T, 1-delta p ≤ (Prob.pi ν).avg (fun x => kg K f x * F f x)

lemma Family.restrict (h : Family p ν K F E T) {U R : Finset (Finset I)}
    (hU : U ⊆ E) (hR : R ⊆ T) (hs : SimpleScopes U R) :
    Family p ν K F U R := by
  exact ⟨h.size,hs,(fun _ he => h.capK _ (hU he)), (fun _ hf => h.capF _ (hR hf)),
    ⟨(fun _ he => h.tests.ku _ (hU he)), (fun _ hf => h.tests.fu _ (hR hf))⟩,
    (fun _ he => h.edge _ (hU he)), (fun _ hf => h.face _ (hR hf))⟩

lemma Family.trimmed (h : Family p ν K F E T) (U : Finset I) :
    Family p ν K F (trim U E) (trim U T) :=
  h.restrict (trim_sub ..) (trim_sub ..) (trim_simple h.simple U)

lemma Family.nn (h : Family p ν K F E T) (x : I → V) :
    0 ≤ density K F E T x :=
  mul_nonneg (mul_nonnegative h.capK (Subset.refl _) x)
    (mul_nonnegative h.capF (Subset.refl _) x)

lemma small_sharp (hp : Scale p) : Real.exp (-sc p 460) ≤ ρ p :=
  (Real.exp_le_exp.mpr (neg_le_neg (sc_mono hp.pos (by decide : 20 ≤ 460)))).trans (exp_small p)

variable [Nonempty V]

lemma Family.close (h : Family p ν K F E T) (hp : Scale p) (hP : ProductEstimate p) :
    |(Prob.pi ν).avg (density K F E T) - 1| ≤ ρ p := by
  have hs : ((univ : Finset I).card:ℝ) ≤ sc p 4 := by
    rw [card_univ]
    exact (show (Fintype.card I:ℝ) ≤ (t p:ℝ) by exact_mod_cast h.size).trans
      (sc_mono hp.pos (by decide : 3 ≤ 4))
  have he : E ⊆ pairs univ :=
    fun e he => mem_powersetCard.mpr ⟨subset_univ _, h.simple.1 _ he⟩
  have hf : T ⊆ triples univ :=
    fun f hf => mem_powersetCard.mpr ⟨subset_univ _, (h.simple.2 _ hf).1⟩
  have hcmp : Real.exp (-sharp p) ≤ Real.exp (-sc p 500) :=
    Real.exp_le_exp.mpr (neg_le_neg (sc_mono hp.pos (by decide : 500 ≤ 710)))
  apply hP ν K F univ E T hs he hf h.simple h.capK h.capF _ _ h.edge h.face
  · intro e hE m hm
    exact (h.tests.ku e hE m hm).trans (add_le_add le_rfl hcmp)
  · intro f hF u v hu hv
    exact (h.tests.fu f hF u v hu hv).trans (add_le_add le_rfl hcmp)

def masked (ν : I → Prob V) (K F : Fac I V) (E T : Finset (Finset I)) (M : (I → V) → ℝ) :=
  (Prob.pi ν).avg (fun x => density K F E T x * M x)

lemma Family.project {U : Finset I} {M : (I → V) → ℝ}
    (h : Family p ν K F E T) (hp : Scale p) (hP : ProductEstimate p)
    (hU : Depends U M) (hM : Mask M) :
    masked ν K F E T M ≤ masked ν K F (trim U E) (trim U T) M + 4*ρ p := by
  have hi : Fintype.card I ≤ 3*t p := h.size.trans (by omega)
  have hR : ∀ e ∈ E, ¬e ⊆ ∅ := by
    intro e he hh
    have h' := h.simple.1 e he
    rw [subset_empty.mp hh, card_empty] at h'
    omega
  have hn (D : Finset (Finset I)) : ∀ e ∈ D \ trim U D, ¬e ⊆ U :=
    fun _ he hs => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨(mem_sdiff.mp he).1,hs⟩)
  have hd := packet_delete hp hi h.simple h.capK h.capF h.tests (trim_sub U E) (trim_sub U T)
    (trim_simple h.simple U) ∅ U (fun _ => 1) M (fun _ _ _ => rfl)
    (by intro; norm_num) hU hM hR (hn E) (hn T)
  simp only [mul_one,Prob.avg_one] at hd
  have h' := h.trimmed U
  have hc : masked ν K F (trim U E) (trim U T) M ≤ 2 := by
    refine le_trans ?_ (show (Prob.pi ν).avg (density K F (trim U E) (trim U T)) ≤ 2 by
      linarith only [ρ_le_one p, (abs_le.mp (h'.close hp hP)).2])
    exact Prob.avg_mono _ fun x => mul_le_of_le_one_right (h'.nn x) (hM x).2
  change masked ν K F E T M ≤ (1+ρ p)*masked ν K F (trim U E) (trim U T) M +
    ρ p + Real.exp (-sc p 460) at hd
  linarith only [hd, small_sharp hp, mul_le_mul_of_nonneg_left hc (ρ_pos p).le]

lemma Family.recover {U : Finset I} {M : (I → V) → ℝ}
    (h : Family p ν K F E T) (hp : Scale p) (hP : ProductEstimate p)
    (hU : Depends U M) (hM : Mask M) :
    masked ν K F (trim U E) (trim U T) M ≤ masked ν K F E T M + 6*ρ p := by
  let M' := fun x => 1-M x
  have hm' : Mask M' := by
    intro x
    unfold M'
    constructor <;> linarith only [(hM x).1,(hM x).2]
  have hdep : Depends U M' := fun x y hxy => congrArg (fun r => 1-r) (hU x y hxy)
  have hd := h.project hp hP hdep hm'
  have hc (E T : Finset (Finset I)) :
      masked ν K F E T M' = (Prob.pi ν).avg (density K F E T) - masked ν K F E T M := by
    simp only [masked,M',mul_sub,mul_one,Prob.avg_sub]
  rw [hc,hc] at hd
  linarith only [hd,(abs_le.mp (h.close hp hP)).1,
    (abs_le.mp ((h.trimmed U).close hp hP)).2]


variable [Fintype J]

omit [Fintype I] [DecidableEq J] in
private lemma copies_simple (h : SimpleScopes E T) (m : J → I) :
    SimpleScopes (Copies.retained m E) (Copies.retained m T) := by
  constructor
  · intro e he
    obtain ⟨hE,hm⟩ := Copies.retained_iff.mp he
    exact (card_image_of_injOn hm).symm.trans (h.1 _ hE)
  · intro f hf
    obtain ⟨hF,hm⟩ := Copies.retained_iff.mp hf
    refine ⟨(card_image_of_injOn hm).symm.trans (h.2 _ hF).1,?_⟩
    intro e he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    have hi := hm.mono (show (↑e : Set J) ⊆ ↑f from hs)
    exact Copies.retained_iff.mpr ⟨(h.2 _ hF).2 (mem_powersetCard.mpr
      ⟨image_mono m hs, (card_image_of_injOn hi).trans hc⟩), hi⟩

omit [Fintype I] in
private lemma projected {m : J → I} {S : Finset J} (hm : Set.InjOn m S)
    (E : Finset (Finset I)) :
    (trim S (Copies.retained m E)).image (Finset.image m) = trim (S.image m) E := by
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(Copies.retained_iff.mp h₁).1, image_mono _ h₂⟩
  intro he
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  obtain ⟨f,hf,rfl⟩ := subset_image_iff.mp h₂
  exact mem_image.mpr ⟨f,mem_filter.mpr ⟨Copies.retained_iff.mpr
    ⟨h₁, hm.mono hf⟩,hf⟩,rfl⟩

lemma retain_tests (h : Family p ν K F E T) {σ : I → Prob V}
    (ht : Tests p σ K F E T) (m : J → I) :
    Tests p (σ ∘ m) (relabelFac m K) (relabelFac m F)
      (Copies.retained m E) (Copies.retained m T) := by
  constructor
  · intro e he
    obtain ⟨hd,hi⟩ := Copies.retained_iff.mp he
    exact (ht.ku _ hd).relabel hi (h.capK _ hd).1
  intro f hf
  obtain ⟨hd,hi⟩ := Copies.retained_iff.mp hf
  have hk : ∀ e ∈ pairs (f.image m), Depends e (K e) :=
    fun e he => (h.capK _ ((h.simple.2 _ hd).2 he)).1
  exact (ht.fu _ hd).relabel hi hk (h.capF _ hd).1

lemma Family.retain (h : Family p ν K F E T) (m : J → I) (hs : Fintype.card J ≤ t p) :
    Family p (ν ∘ m) (relabelFac m K) (relabelFac m F)
      (Copies.retained m E) (Copies.retained m T) := by
  refine ⟨hs,copies_simple h.simple m,
    h.capK.relabel _ _ (fun _ he => (Copies.retained_iff.mp he).1),
    h.capF.relabel _ _ (fun _ he => (Copies.retained_iff.mp he).1),
    retain_tests h h.tests m,?_,?_⟩
  · intro e he
    obtain ⟨hd,hi⟩ := Copies.retained_iff.mp he
    rw [avg_relabel ν hi (h.capK _ hd).1]
    exact h.edge _ hd
  · intro f hf
    obtain ⟨hd,hi⟩ := Copies.retained_iff.mp hf
    have hk : ∀ e ∈ pairs (f.image m), Depends e (K e) :=
      fun e he => (h.capK _ ((h.simple.2 _ hd).2 he)).1
    rw [avg_relabel_face ν hi hk (h.capF _ hd).1]
    exact h.face _ hd

lemma replay (h : Family p ν K F E T) {m : J → I} {S : Finset J}
    (hm : Set.InjOn m S) {M : (J → V) → ℝ} {M₀ : (I → V) → ℝ}
    (hd : Depends S M) (he : ∀ x, M (x ∘ m) = M₀ x) :
    masked (ν ∘ m) (relabelFac m K) (relabelFac m F)
      (trim S (Copies.retained m E)) (trim S (Copies.retained m T)) M =
    masked ν K F (trim (S.image m) E) (trim (S.image m) T) M₀ := by
  let P := trim S (Copies.retained m E)
  let Q := trim S (Copies.retained m T)
  have hP : ∀ e ∈ P, e ⊆ S := fun _ he => (mem_filter.mp he).2
  have hQ : ∀ f ∈ Q, f ⊆ S := fun _ hf => (mem_filter.mp hf).2
  have hK : ∀ e ∈ P, Depends (e.image m) (K (e.image m)) :=
    fun e he => (h.capK _ (Copies.retained_iff.mp (mem_filter.mp he).1).1).1
  have hF : ∀ f ∈ Q, Depends (f.image m) (F (f.image m)) :=
    fun f hf => (h.capF _ (Copies.retained_iff.mp (mem_filter.mp hf).1).1).1
  have hd' : Depends S (fun x => density (relabelFac m K) (relabelFac m F) P Q x * M x) := by
    intro x y hxy
    exact congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (copy_mul_dep K m hP x y hxy) (copy_mul_dep F m hQ x y hxy))
      (hd x y hxy)
  unfold masked
  rw [avg_comp_injOn ν hm hd']
  congr 1
  funext x
  unfold density
  rw [copy_mul hm hP hK, copy_mul hm hQ hF, he]
  unfold P Q
  rw [projected hm,projected hm]


variable {A : OptProblem I V}

omit [Nonempty V] in
lemma problem_simple (A : OptProblem I V) : SimpleScopes A.edges A.faces := by
  refine ⟨fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2, ?_⟩
  intro f hf
  obtain ⟨ht,ha⟩ := mem_filter.mp hf
  refine ⟨(mem_powersetCard.mp ht).2,?_⟩
  intro e he
  obtain ⟨hes,hec⟩ := mem_powersetCard.mp he
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hec⟩,
    (card_le_card (inter_subset_inter hes (Subset.refl A.future))).trans ha⟩

omit [Nonempty V] in
lemma old_trim (A : OptProblem I V) (y : I) :
    trim (insert y A.old) A.edges = pairs (insert y A.old) ∧
    trim (insert y A.old) A.faces = triples (insert y A.old) := by
  have h (n : ℕ) :
      trim (insert y A.old) ((powersetCard n univ).filter A.allowed) =
      powersetCard n (insert y A.old) := by
    ext e
    simp only [trim,mem_filter,mem_powersetCard,subset_univ,true_and]
    constructor
    · rintro ⟨⟨he,_⟩,hs⟩
      exact ⟨hs,he⟩
    · rintro ⟨hs,he⟩
      refine ⟨⟨he,?_⟩,hs⟩
      have hsub : e ∩ A.future ⊆ {y} := by
        intro i hi
        obtain ⟨h1,h2⟩ := mem_inter.mp hi
        rcases mem_insert.mp (hs h1) with h3 | h3
        · exact mem_singleton.mpr h3
        · exact False.elim ((mem_sdiff.mp h3).2 h2)
      exact (card_le_card hsub).trans (card_singleton y).le
  exact ⟨h 2,h 3⟩

omit [Nonempty V] in
lemma opt_family {k : ℕ} {Z : OptResult A} (h : Post p k Z) (hz : OptEstimates p k Z)
    (hcap : faceCap p k ≤ sc p 9) :
    Family p Z.ν Z.K (Z.F (energy p k)) A.edges A.faces := by
  refine ⟨?_,problem_simple A,hz.bounded,?_,⟨hz.tests.ku,hz.tests.fu⟩,?_,hz.tests.faceMean⟩
  · rw [← h.sz]
    exact le_trans (Nat.le_succ _) Z.good.size
  · intro f hf
    exact ⟨(hz.boundedF f hf).1, fun x => ⟨((hz.boundedF f hf).2 x).1,
      ((hz.boundedF f hf).2 x).2.trans (Real.exp_le_exp.mpr hcap)⟩⟩
  · intro e he
    rw [hz.tests.pairMean e he]
    exact sub_le_self _ (inv_nonneg.mpr (sc_pos p 40).le)

end R3.Pressure.Ins

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Pressure
open Params

def ProjectionAt (p : ℕ) : Prop :=
  ∀ {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    {A : OptProblem I V} (Z : OptResult A) {k : ℕ},
    1 ≤ k → k ≤ p → Post p k Z → OptEstimates p k Z →
    |(Prob.pi Z.ν).avg (product Z (energy p k))-1| ≤ (sc p 20)⁻¹ ∧
    ∀ (S : Finset I) (f : (I → V) → ℝ), S.card ≤ 3 → A.allowed S → Depends S f → Mask f →
      (Prob.pi Z.ν).avg (fun x => product Z (energy p k) x * f x) ≤ Z.Q.avg f + 10/(sc p 20)

end R3.Pressure

end
