import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A075CentralLift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A076Lift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A078Terminal
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A089CentralLift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A090Subdirect

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Bipartition.Normal
/-! # Removing the integral horizontal transfer

The normalized polynomial is the homogeneous dilation by b followed by
right multiplication by the inverse of the horizontal polynomial R.
-/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*}

def normalVector (d b : ℕ) (v : ℕ → ι → ℝ) (R : ℕ → ι → ℤ) :
    ℕ → ι → ℝ :=
  fun n i => pad d (fun j => (b:ℝ) * v j i - R j i) n

def normalCenter [Fintype ι] (B : Bracket ι) (d b : ℕ)
    (v : ℕ → ι → ℝ) (z : ℕ → ℝ) (R : ℕ → ι → ℤ) : ℕ → ℝ :=
  fun n => pad d (fun j => (b:ℝ)^2 * z j) n -
    collect d (fun j l => B.apply ((b:ℝ) • v j) (fun i => (R l i : ℝ))) n

theorem normalVector_eval (d b : ℕ) (v : ℕ → ι → ℝ) (R : ℕ → ι → ℤ) (t : ℝ) :
    vectorEval (2*d) (normalVector d b v R) t =
      (b:ℝ) • vectorEval d v t - rightVector d 1 R t := by
  funext i
  simp only [normalVector,vectorEval,rightVector,rightEval,Nat.cast_one,div_one,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [eval_pad,eval_sub,eval_scale]

theorem right_unit_eval (d : ℕ) (R : ℕ → ι → ℤ) (t : ℝ) :
    vectorEval d (fun l i => (R l i : ℝ)) t = rightVector d 1 R t := by
  funext i
  simp only [vectorEval,rightVector,rightEval,Nat.cast_one,div_one]

theorem normalCenter_eval [Fintype ι] (B : Bracket ι) (d b : ℕ)
    (v : ℕ → ι → ℝ) (z : ℕ → ℝ) (R : ℕ → ι → ℤ) (t : ℝ) :
    coeffEval (2*d) (normalCenter B d b v z R) t =
      (b:ℝ)^2 * coeffEval d z t - B.apply ((b:ℝ) • vectorEval d v t)
        (rightVector d 1 R t) := by
  unfold normalCenter
  rw [eval_sub,eval_pad,eval_scale,
    eval_form B d (fun j => (b:ℝ) • v j) (fun l i => (R l i : ℝ))]
  have hx : vectorEval d (fun j => (b:ℝ) • v j) t = (b:ℝ) • vectorEval d v t := by
    funext i
    simp only [vectorEval,Pi.smul_apply,smul_eq_mul]
    rw [eval_scale]
  rw [hx,right_unit_eval]

end ArrayChowla.Lift.Poly
end
end

-- Chowla.Bipartition.Integer
/-! # The integral right factor after normalization -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*} {b₀ b : ℕ}

def stretch (p : ℕ) (R : ℕ → ι → ℤ) : ℕ → ι → ℤ :=
  fun j i => (p:ℤ)^j * R j i

theorem stretch_eval (d p : ℕ) (R : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d 1 (stretch p R) t = rightVector d 1 R (p*t) := by
  funext i
  simp only [rightVector,rightEval,coeffEval,stretch,Nat.cast_one,div_one,Int.cast_mul,
    Int.cast_pow,Int.cast_natCast,mul_pow]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem denominator_clear (hb₀ : 0 < b₀) (hd : b₀ ∣ b) :
    ((b / b₀:ℕ):ℝ) = b / (b₀:ℝ) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast Nat.div_mul_cancel hd

theorem coefficient_clear (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (d : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    rightEval d (fun n => ((b / b₀:ℕ):ℤ)*D n) t =
      (b:ℝ)*(rightEval d D t / b₀) := by
  simp only [rightEval,Int.cast_mul,Int.cast_natCast,denominator_clear hb₀ hd]
  rw [eval_scale]
  ring

def clearHorizontal (b b₀ : ℕ) (c : ℕ → ι → ℤ) : ℕ → ι → ℤ :=
  fun n i => ((b / b₀:ℕ):ℤ) * c n i

theorem horizontal_clear (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (d : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d 1 (clearHorizontal b b₀ c) t = (b:ℝ) • rightVector d b₀ c t := by
  funext i
  simp only [rightVector,clearHorizontal,Nat.cast_one,div_one,Pi.smul_apply,smul_eq_mul]
  exact coefficient_clear hb₀ hd d (fun j => c j i) t

theorem right_pad (d : ℕ) (a : ℕ → ℤ) (t : ℝ) :
    rightEval (2*d) (pad d a) t = rightEval d a t := by
  have he : (fun n => ((pad d a n:ℤ):ℝ)) = pad d (fun n => (a n:ℝ)) := by
    ext n
    simp [pad]
  rw [rightEval,he,eval_pad]
  rfl

theorem right_sub (d : ℕ) (f g : ℕ → ℤ) (t : ℝ) :
    rightEval d (fun n => f n - g n) t = rightEval d f t - rightEval d g t := by
  simp only [rightEval,Int.cast_sub,eval_sub]

theorem right_add (d : ℕ) (f g : ℕ → ℤ) (t : ℝ) :
    rightEval d (fun n => f n + g n) t = rightEval d f t + rightEval d g t := by
  simp only [rightEval,coeffEval,Int.cast_add,add_mul,sum_add_distrib]

variable [Fintype ι]

def intForm (B : Bracket ι) (d : ℕ) (x y : ℕ → ι → ℤ) : ℕ → ℤ :=
  collect d fun a b => ∑ j, (∑ i, B.M i j * x a i) * y b j

theorem intForm_eval (B : Bracket ι) (d : ℕ) (x y : ℕ → ι → ℤ) (t : ℝ) :
    rightEval (2*d) (intForm B d x y) t =
      B.apply (rightVector d 1 x t) (rightVector d 1 y t) := by
  let u (a : ℕ) (i : ι) := (x a i:ℝ)
  let v (a : ℕ) (i : ι) := (y a i:ℝ)
  have he : (fun n => (intForm B d x y n:ℝ)) =
      collect d (fun a b => B.apply (u a) (v b)) := by
    ext n
    simp [intForm,collect,Bracket.apply,u,v]
  rw [rightEval,he,eval_form]
  unfold u v
  rw [right_unit_eval,right_unit_eval]

def clearedCenter (B : Bracket ι) (d b b₀ p q : ℕ)
    (c : ℕ → ι → ℤ) (D : ℕ → ℤ) (Rx Ry : ℕ → ι → ℤ) : ℕ → ℤ :=
  let a := clearHorizontal b b₀ c
  let x := stretch q Rx
  let y := stretch p Ry
  fun n => pad d (fun j => ((b^2 / b₀:ℕ):ℤ)*D j) n +
    intForm B d y a n - intForm B d y x n - intForm B d a x n

theorem clearedCenter_eval (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (B : Bracket ι) (d p q : ℕ) (c : ℕ → ι → ℤ) (D : ℕ → ℤ)
    (Rx Ry : ℕ → ι → ℤ) (t : ℝ) :
    rightEval (2*d) (clearedCenter B d b b₀ p q c D Rx Ry) t =
      (b:ℝ)^2 * (rightEval d D t / b₀) +
      B.apply (rightVector d 1 Ry (p*t)) ((b:ℝ) • rightVector d b₀ c t) -
      B.apply (rightVector d 1 Ry (p*t)) (rightVector d 1 Rx (q*t)) -
      B.apply ((b:ℝ) • rightVector d b₀ c t) (rightVector d 1 Rx (q*t)) := by
  have h₂ : b₀ ∣ b^2 := dvd_pow hd (by decide)
  unfold clearedCenter
  simp only [right_sub,right_add,right_pad,intForm_eval,stretch_eval,horizontal_clear hb₀ hd,
    coefficient_clear hb₀ h₂,Nat.cast_pow]

end ArrayChowla.Lift.Poly
end
end

-- Chowla.Bipartition.Identity
/-! # Group calculation for the horizontal normalization -/

noncomputable section
noncomputable section

namespace ArrayChowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*} [Fintype ι]

theorem sub_left (B : Bracket ι) (a b c : ι → ℝ) :
    B.apply (a-b) c = B.apply a c - B.apply b c := by
  simp only [Bracket.apply,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,sub_mul]

theorem sub_right (B : Bracket ι) (a b c : ι → ℝ) :
    B.apply a (b-c) = B.apply a b - B.apply a c := by
  simp only [Bracket.apply,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

/-- The right factor changes by Rx and Ry. The left factor only
undergoes the homogeneous dilation (u,g) ↦ (au,a²g). -/
theorem normalized_central (B : Bracket ι) (a : ℝ)
    {x y u c Rx Ry : ι → ℝ} {z w D g : ℝ}
    (h : x = u+y+c)
    (hz : z-w = D + g + B.apply u y + B.apply (u+y) c) :
    (a^2*z - B.apply (a • x) Rx) - (a^2*w - B.apply (a • y) Ry) =
      (a^2*D + B.apply Ry (a • c) - B.apply Ry Rx - B.apply (a • c) Rx) +
      a^2*g + B.apply (a • u) (a • y - Ry) +
      B.apply (a • u + (a • y - Ry)) (a • c + Ry - Rx) := by
  rw [h]
  simp only [sub_right,sub_left,Bracket.add_right,Bracket.add_left,Bracket.smul_left,
    Bracket.smul_right,Bracket.self] at hz ⊢
  linear_combination a^2 * hz

open Polynomial

variable {B : Bracket ι} {d b₀ b p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K m r : ℝ}

theorem RawEdge.normalize (e : RawEdge B d b₀ vx vy zx zy p q c D K m r)
    (hb₀ : 0 < b₀) (hb : 0 < b) (hd : b₀ ∣ b) (_hK : 0 ≤ K)
    (Rx Ry : ℕ → ι → ℤ) (C : ι → ℤ)
    (hc : ∀ t : ℝ, (b:ℝ) • rightVector d b₀ c t + rightVector d 1 Ry (p*t) -
      rightVector d 1 Rx (q*t) = fun i => (C i:ℝ)) :
    ∃ D', Nonempty (PolynomialEdge B (2*d)
      (normalVector d b vx Rx) (normalVector d b vy Ry)
      (normalCenter B d b vx zx Rx) (normalCenter B d b vy zy Ry)
      p q C D' ((b:ℝ)^2*K) m r) := by
  refine ⟨clearedCenter B d b b₀ p q c D Rx Ry,
    ⟨fun i => Polynomial.C (b:ℝ) * e.e i, Polynomial.C ((b:ℝ)^2) * e.g,
      ?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    exact (natDegree_C_mul_le _ _).trans ((e.edeg i).trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans (e.gdeg.trans (by omega))
  · intro t ht i
    rw [eval_mul,eval_C,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (le_self_pow₀ (by exact_mod_cast hb : (1:ℝ) ≤ b)
      (by decide : 2 ≠ 0)) (e.esmall t ht i) (abs_nonneg _) (sq_nonneg _)
  · intro t ht
    rw [eval_mul,eval_C,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (e.gsmall t ht) (sq_nonneg _)
  · intro t
    rw [normalVector_eval,normalVector_eval,e.horizontal,← hc]
    simp only [eval_mul,eval_C,smul_add]
    have hs : (fun i => (b:ℝ) * (e.e i).eval t) =
        (b:ℝ) • (fun i => (e.e i).eval t) := rfl
    rw [hs]
    abel
  · intro t
    rw [normalCenter_eval,normalCenter_eval,normalVector_eval,← hc,
      clearedCenter_eval hb₀ hd]
    simp only [eval_mul,eval_C]
    exact normalized_central B (b:ℝ) (e.horizontal t) (e.central t)

end ArrayChowla.Lift.Poly
end
end

-- Chowla.Bipartition.Inverse
/-! # Reversing comparisons in the two-step quotient -/

noncomputable section
noncomputable section
open Finset Polynomial

namespace ArrayChowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*}

theorem eval_neg_integer (d : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    rightEval d (-D) t = -rightEval d D t := by
  simp only [rightEval,coeffEval,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib]

theorem eval_neg_vector (d b : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d b (-c) t = -rightVector d b c t := by
  funext i
  exact (congrArg (· / (b:ℝ)) (eval_neg_integer d (fun j => c j i) t)).trans
    (neg_div ..)

variable [Fintype ι]

theorem reverse_central (B : Bracket ι)
    {x y u c : ι → ℝ} {z w D g : ℝ} (h : x = u+y+c)
    (hz : z-w = D + g + B.apply u y + B.apply (u+y) c) :
    w-z = -D + -g + B.apply (-u) x + B.apply (-u+x) (-c) := by
  have hn (a b : ι → ℝ) : B.apply (-a) b = -B.apply a b := by
    simp only [Bracket.apply,Pi.neg_apply,mul_neg,neg_mul,sum_neg_distrib]
  have hn' (a b : ι → ℝ) : B.apply a (-b) = -B.apply a b := by
    simp only [Bracket.apply,Pi.neg_apply,mul_neg,sum_neg_distrib]
  rw [h]
  simp only [Bracket.add_right,Bracket.add_left,hn,hn',Bracket.self] at hz ⊢
  linarith

variable {B : Bracket ι} {d b p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K K' m m' r : ℝ}

def reverseCost (d : ℕ) (K : ℝ) := windowCost d * K * (((d : ℝ) + 1) * 2) ^ d

def RawEdge.weaken (e : RawEdge B d b vx vy zx zy p q c D K m r) (hu : K ≤ K') :
    RawEdge B d b vx vy zx zy p q c D K' m r :=
  ⟨e.e,e.g,e.edeg,e.gdeg,fun t ht i => (e.esmall t ht i).trans hu,
    fun t ht => (e.gsmall t ht).trans hu,e.horizontal,e.central⟩

def RawEdge.inverse (e : RawEdge B d b vx vy zx zy p q c D K m r)
    (hK : 0 ≤ K) (hr : 0 < r) (hmm : |m'-m| ≤ r) (hu : reverseCost d K ≤ K') :
    RawEdge B d b vy vx zy zx q p (-c) (-D) K' m' r := by
  have hs (t : ℝ) (ht : |t-m'| ≤ r) : |t-m| ≤ 2*r :=
    (abs_sub_le t m' m).trans (by linarith)
  refine ⟨fun i => -e.e i,-e.g,fun i => ?_,?_,?_,?_,?_,?_⟩
  · simpa using e.edeg i
  · simpa using e.gdeg
  · intro t ht i
    rw [eval_neg,abs_neg]
    exact (window_extension (e.edeg i) hK hr (fun s hh => e.esmall s hh i)
      (hs t ht) (by norm_num)).trans hu
  · intro t ht
    rw [eval_neg,abs_neg]
    exact (window_extension e.gdeg hK hr e.gsmall (hs t ht) (by norm_num)).trans hu
  · intro t
    have he : (fun i => (-e.e i).eval t) = -(fun i => (e.e i).eval t) := by
      funext i
      simp only [eval_neg,Pi.neg_apply]
    rw [eval_neg_vector,he,e.horizontal]
    abel
  · intro t
    have he : (fun i => (-e.e i).eval t) = -(fun i => (e.e i).eval t) := by
      funext i
      simp only [eval_neg,Pi.neg_apply]
    rw [eval_neg_integer,neg_div,eval_neg,eval_neg_vector,he]
    exact reverse_central B (e.horizontal t) (e.central t)

end ArrayChowla.Lift.Poly
end
end

-- Chowla.Bipartition.Raw
/-! # From directed identifications to one symmetric graph -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum

variable {α γ ι : Type*} {E : Edges α} {x : α → ℝ} {P : Finset ℕ}
  {Y Q h K K' : ℝ} {i l : α} {p q d : ℕ}

/-- Either orientation is allowed to center its smooth estimate at the
first endpoint. An enlargement by a factor two contains both windows. -/
theorem nearby (hs : Positions E x P Y Q) (hh : 0 < h)
    (he : (p,q) ∈ E i l) :
    |h*x i/q - h*x l/p| ≤ h/Q := by
  obtain ⟨hp,hq⟩ := hs.labels he
  have h₁ := hs.qpos
  have h₂ := (hs.band _ hp).1
  have h₃ := (hs.band _ hq).1
  have hp' := h₁.trans_le h₂
  have hq' := h₁.trans_le h₃
  have hloc := hs.loc he
  rw [show h*x i/q - h*x l/p = h * (p*x i - q*x l) / (p*q) by field_simp,
    abs_div,abs_mul,abs_of_pos hh,abs_of_pos (mul_pos hp' hq')]
  rw [div_le_div_iff₀ (by positivity) h₁,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h₃ h₁.le hp'.le) hh.le

variable [Fintype ι]

/-- Information supplied by one directed edge. The two vertex maps are
evaluated at opposite sides of the cut. -/
def DirectedEdge (B : Bracket ι) (d b : ℕ)
    (v : Bool → α → ℕ → ι → ℝ) (z : Bool → α → ℕ → ℝ) (x : α → ℝ)
    (Q h K : ℝ) (i l : α) (p q : ℕ) : Prop :=
  ∃ c D, Nonempty (RawEdge B d b (v false i) (v true l) (z false i) (z true l)
    p q c D K (h*x i/q) (h/Q))

variable [Fintype α] {C : Finset γ} {B : Bracket ι} {b : γ → ℕ}
  {v : γ → Bool → α → ℕ → ι → ℝ} {z : γ → Bool → α → ℕ → ℝ}

/-- An entire vertex family after the change of coordinates on the
right side of the directed cut. No consistency of the initial color
choices in opposite directions is required. -/
theorem selectRaw (hs : Positions E x P Y Q) (hb : Balanced E)
    (ho : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → i ≠ l)
    (hc : 0 < countEdges E univ univ) (hh : 0 < h) (hK : 0 ≤ K)
    (h₁ : K ≤ K') (h₂ : reverseCost d K ≤ K')
    (he : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∃ a ∈ C,
      DirectedEdge B d (b a) (v a) (z a) x Q h K i l p q) :
    ∃ a ∈ C, ∃ σ : α → Bool, ∃ F : Edges α, F ≤ E ∧ Balanced F ∧
      countEdges E univ univ ≤ 2*C.card * countEdges F univ univ ∧
      Raw B d (b a) F x (fun i => v a (σ i) i) (fun i => z a (σ i) i) Q h K' := by
  let R (a : γ) := DirectedEdge B d (b a) (v a) (z a) x Q h K
  obtain ⟨a,ha,σ,F,hF,hb',hn,hr⟩ := directed hc hb ho R he
  refine ⟨a,ha,σ,F,hF,hb',hn,?_⟩
  intro i l p q hw
  rcases hr hw with ⟨hi,hl,c,D,⟨e⟩⟩|⟨hl,hi,c,D,⟨e⟩⟩
  · simp only [hi,hl]
    exact ⟨c,D,⟨e.weaken h₁⟩⟩
  · simp only [hi,hl]
    have hm := nearby hs hh (hF i l hw)
    exact ⟨-c,-D,⟨e.inverse hK (div_pos hh hs.qpos) hm h₂⟩⟩

end ArrayChowla.Bipartition
end
end

-- Chowla.Bipartition.Graph
/-! # Retaining the graph bounds under a common rational identification -/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph

variable {α γ ι : Type*} [Fintype α] {E F : Edges α} {z : α → ℕ}
    {f : α → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ T : ℝ}

theorem retain (g : Graph E z f U X h Q δ) (he : 0 ≤ δ) (ht : 1 ≤ T)
    (hs : F ≤ E) (hbal : Balanced F)
    (hm : countEdges E univ univ ≤ T * countEdges F univ univ) :
    Graph F z f U X h Q (δ/T) := by
  have hp := zero_lt_one.trans_le ht
  refine ⟨g.positions.sub hs,hbal,?_,fun i l _ _ e => g.off (hs i l e),?_⟩
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm _ T]
    exact g.dense.trans hm
  intro i l p q e
  have hq := g.positions.qpos
  exact (mul_le_mul_of_nonneg_right (div_le_self he ht)
    (show 0 ≤ MarkedGraph.width h Q by unfold MarkedGraph.width; positivity)).trans (g.large (hs i l e))

variable [Fintype ι] {B : Bracket ι} {C : Finset γ} {b : γ → ℕ}
    {H K K' : ℝ} {d : ℕ} {v : γ → Bool → α → ℕ → ι → ℝ}
    {w : γ → Bool → α → ℕ → ℝ}

/-- The graph keeps the original physical overlaps and a symmetric
family of two-step comparisons in the transformed coordinates. -/
theorem selectGraph (g : Graph E z f U X h Q δ) (he : 0 < δ) (hU : 0 < U.card)
    (ht : 1 ≤ T) (ht' : 2*(C.card:ℝ) ≤ T)
    (hh : 0 < H) (hK : 0 ≤ K) (h₁ : K ≤ K') (h₂ : reverseCost d K ≤ K')
    (hedge : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∃ a ∈ C,
      DirectedEdge B d (b a) (v a) (w a) (fun i => position h (z i)) Q H K i l p q) :
    ∃ a ∈ C, ∃ σ : α → Bool, ∃ D : Edges α, D ≤ E ∧
      Graph D z f U X h Q (δ/T) ∧
      Raw B d (b a) D (fun i => position h (z i))
        (fun i => v a (σ i) i) (fun i => w a (σ i) i) Q H K' := by
  have hy := g.positions.ypos
  have hc : 0 < countEdges E univ univ := lt_of_lt_of_le (by positivity) g.dense
  obtain ⟨a,ha,σ,D,hs,hb,hc,hr⟩ := selectRaw g.positions g.balanced
    (fun _ _ _ _ e => (g.off e).1) hc hh hK h₁ h₂ hedge
  have hd : 0 ≤ countEdges D univ univ := by unfold countEdges; positivity
  exact ⟨a,ha,σ,D,hs,retain g he.le ht hs hb
    (hc.trans (mul_le_mul_of_nonneg_right ht' hd)),hr⟩

end ArrayChowla.Bipartition
end
end

-- Chowla.Bipartition.Budget
/- Modified for complex arrays, flexible growth and the prover 4.37.0-rc2 in affine-elliott-lean. See NOTICE. -/
/-! # Uniform costs of the directed cut and the common automorphism -/

noncomputable section
noncomputable section
open Finset Module Filter

namespace ArrayChowla.Bipartition

open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph Terminal Ladder

/-- One increase of the exponent pays both for the palette and for
the interpolation on the reversed edges. -/
structure Room (x : ℝ) (m d k : ℕ) : Prop where
  lower : 6 ≤ boost x k
  large : 1 ≤ tempo x
  width : ((3*(m*m)+3:ℕ):ℝ) ≤ tempo x
  inverse : reverseCost d 1 ≤ boost x k

variable {x p : ℝ} {m d k : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem eventually_room (m d : ℕ) (hk : 0 < k) :
    ∀ᶠ x : ℝ in atTop, Room x m d k := by
  filter_upwards [(boost_atTop k hk).eventually_ge_atTop 6,
    tempo_large.eventually_ge_atTop 1,
    tempo_large.eventually_ge_atTop ((3*(m*m)+3:ℕ):ℝ),
    (boost_atTop k hk).eventually_ge_atTop (reverseCost d 1)] with x h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem Room.period (h : Room x m d k) (e : Basis (Fin m) ℚ L)
    (hp : p ≤ Real.log (boost x k)) :
    2*((palette e p).card:ℝ)*boost x k ≤ boost x (k+1) := by
  have hc := palette_cost e h.lower
    ((Real.exp_le_exp.mpr hp).trans_eq (Real.exp_log (boost_pos ..)))
  refine (mul_le_mul_of_nonneg_right hc (boost_pos ..).le).trans ?_
  rw [← pow_succ]
  exact boost_nat_pow h.width (by linarith [h.large]) k

theorem Room.reverse (h : Room x m d k) :
    reverseCost d (boost x k) ≤ boost x (k+1) := by
  have hu := mul_le_mul_of_nonneg_right h.inverse (boost_pos x k).le
  have hq : (2:ℝ) ≤ tempo x := by
    have hw := h.width
    push_cast at hw
    linarith [sq_nonneg (m:ℝ)]
  exact le_trans (b := boost x k ^ 2) (by unfold reverseCost at *; linarith)
    (boost_nat_pow (by simpa using hq) (by linarith) k)

variable {α ι : Type*} [Fintype α] [Fintype ι] {E : Edges α} {z : α → ℕ}
    {f : α → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q H : ℝ} {B : Bracket ι}
    {v : (L ≃ₗ⁅ℚ⁆ L) → Bool → α → ℕ → ι → ℝ}
    {w : (L ≃ₗ⁅ℚ⁆ L) → Bool → α → ℕ → ℝ}

theorem Room.select (u : Room x m d k) (e : Basis (Fin m) ℚ L)
    (hp : p ≤ Real.log (boost x k))
    (hg : Graph E z f U X h Q (1/boost x k)) (hU : 0 < U.card) (hh : 0 < H)
    (hedge : ∀ ⦃i l r s⦄, (r,s) ∈ E i l → ∃ φ b, (φ,b) ∈ palette e p ∧
      DirectedEdge B d b (v φ) (w φ) (fun i => position h (z i)) Q H (boost x k) i l r s) :
    ∃ φ b, (φ,b) ∈ palette e p ∧ ∃ σ : α → Bool, ∃ D : Edges α, D ≤ E ∧
      Graph D z f U X h Q (1/boost x (k+1)) ∧
      Raw B d b D (fun i => position h (z i))
        (fun i => v φ (σ i) i) (fun i => w φ (σ i) i) Q H (boost x (k+1)) := by
  let T := boost x (k+1) / boost x k
  have ht := boost_mono u.large (Nat.le_succ k)
  have hc : 2*((palette e p).card:ℝ) ≤ T :=
    (le_div_iff₀ (boost_pos ..)).mpr (u.period e hp)
  have ht' : 1 ≤ T := (one_le_div (boost_pos ..)).mpr ht
  have he : ∀ ⦃i l r s⦄, (r,s) ∈ E i l → ∃ a ∈ palette e p,
      DirectedEdge B d a.2 (v a.1) (w a.1) (fun i => position h (z i)) Q H (boost x k)
      i l r s := by
    intro i l r s he
    obtain ⟨φ,b,hb,hw⟩ := hedge he
    exact ⟨(φ,b),hb,hw⟩
  obtain ⟨⟨φ,b⟩,ha,σ,D,hs,hd,hr⟩ := selectGraph (b := Prod.snd)
    (v := fun a => v a.1) (w := fun a => w a.1) hg
    (one_div_pos.mpr (boost_pos ..)) hU ht' hc hh (boost_pos ..).le ht u.reverse he
  have heq : 1 / boost x k / T = 1 / boost x (k+1) := by
    have hk := boost_pos x k
    have hk' := boost_pos x (k+1)
    unfold T
    field_simp
  rw [heq] at hd
  exact ⟨φ,b,ha,σ,D,hs,hd,hr⟩

end ArrayChowla.Bipartition
end
end

-- Chowla.Bipartition.Enlarge
/-! # Converting the physical edge center to the graph normalization -/

noncomputable section
noncomputable section

namespace ArrayChowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph

def dilationCost (d : ℕ) := windowCost d * (((d:ℝ)+1)*100)^d

theorem graph_window (h u q : ℕ) (hh : 0 < h) :
    (100*(h:ℝ))*position h u/q = (u:ℝ)/q := by
  have hp : 0 < 100*(h:ℝ) := by positivity
  rw [position,mul_div_cancel₀ _ hp.ne']

variable {ι : Type*} [Fintype ι] {B : Bracket ι}
    {d b h u p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K K' Q : ℝ}

def widen (e : RawEdge B d b vx vy zx zy p q c D K ((u:ℝ)/q) (MarkedGraph.width h Q))
    (hh : 0 < h) (hq : 0 < Q) (hK : 0 ≤ K) (hu : dilationCost d * K ≤ K') :
    RawEdge B d b vx vy zx zy p q c D K'
      ((100*(h:ℝ))*position h u/q) ((100*(h:ℝ))/Q) := by
  have hr : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  have he (t : ℝ) (ht : |t - (100*(h:ℝ))*position h u/q| ≤ (100*(h:ℝ))/Q) :
      |t - (u:ℝ)/q| ≤ 100 * MarkedGraph.width h Q := by
    rw [graph_window h u q hh] at ht
    rwa [MarkedGraph.width,← mul_div_assoc]
  have hcost : windowCost d * K * (((d:ℝ)+1)*100)^d ≤ K' := by
    rw [mul_right_comm]
    exact hu
  refine ⟨e.e,e.g,e.edeg,e.gdeg,?_,?_,e.horizontal,e.central⟩
  · intro t ht i
    exact (window_extension (e.edeg i) hK hr (fun s hs => e.esmall s hs i)
      (he t ht) (by norm_num)).trans hcost
  · intro t ht
    exact (window_extension e.gdeg hK hr e.gsmall
      (he t ht) (by norm_num)).trans hcost

end ArrayChowla.Bipartition
end
end

-- Chowla.PrimeTwist.DegreeTrim
/-!
# Eliminating excess rational coefficients

If the coefficients above a target degree are integral, a bound on
a sufficiently long interval prevents any such coefficient from
being the leading term.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift Polynomial

variable {d N : ℕ} {h c K : ℝ}

theorem trim_degree {p : ℝ[X]} (hd : p.natDegree ≤ N)
    (hc : ∀ i, d < i → i ≤ N → ∃ z : ℤ, p.coeff i = z)
    (hv : ∀ t : ℝ, |t-c| ≤ h → |p.eval t| ≤ K)
    (hr : max 1 (Poly.interpolation N * K) < h) :
    p.natDegree ≤ d := by
  by_contra! hne
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hne
  have hh := (le_max_left _ _).trans_lt hr
  have hh₀ := zero_lt_one.trans hh
  obtain ⟨z, hz⟩ := hc p.natDegree hne hd
  have hz₀ : z ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hz
    exact (leadingCoeff_ne_zero.mpr hp) hz
  have hz₁ : (1:ℝ) ≤ |(z:ℝ)| := by
    have hz' : (1:ℤ) ≤ |z| := by simpa using Int.add_one_le_of_lt (abs_pos.mpr hz₀)
    exact_mod_cast hz'
  have hu := Poly.translated_bound hd hh₀ hv hd
  rw [coeff_taylor_natDegree, ← coeff_natDegree, hz] at hu
  apply ((le_max_right _ _).trans_lt hr).not_ge
  have hn : 1 ≤ p.natDegree := by omega
  exact (show h ≤ h ^ p.natDegree by
      simpa only [pow_one] using pow_le_pow_right₀ hh.le hn).trans
    ((le_mul_of_one_le_left (by positivity) hz₁).trans hu)

/-- The same integral approximant truncated at degree d still works,
without change in the accuracy. -/
theorem trim_approximant {v : ℕ → ℝ} {D : ℕ → ℤ} (hd : d ≤ N)
    (hv : ∀ t : ℝ, |t-c| ≤ h → |coeffEval d v t - rightEval N D t| ≤ K)
    (hr : max 1 (Poly.interpolation N * K) < h) :
    ∀ t : ℝ, |t-c| ≤ h → |coeffEval d v t - rightEval d D t| ≤ K := by
  let p := Poly.series d v - Poly.series N (fun j => (D j : ℝ))
  have hp : p.natDegree ≤ N := (natDegree_sub_le _ _).trans
    (max_le ((Poly.series_degree _ _).trans hd) (Poly.series_degree _ _))
  have hc : ∀ i, d < i → i ≤ N → ∃ z : ℤ, p.coeff i = z := by
    intro i hi hi'
    refine ⟨-D i, ?_⟩
    rw [show p = _ from rfl, coeff_sub, Poly.series_coeff_all, ite_eq_right (not_le.mpr hi),
      Poly.series_coeff hi', zero_sub, Int.cast_neg]
  have he : ∀ t : ℝ, |t-c| ≤ h → |p.eval t| ≤ K := by
    simpa only [p, eval_sub, Poly.series_eval, rightEval] using hv
  have hh := trim_degree hp hc he hr
  have ht (t : ℝ) : p.eval t = coeffEval d v t - rightEval d D t := by
    rw [← Poly.eval_of_coeff hh]
    unfold rightEval coeffEval
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i hi => by
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [show p = _ from rfl, coeff_sub, Poly.series_coeff hi', Poly.series_coeff (hi'.trans hd),
        sub_mul]
  intro t htc
  rw [← ht]
  exact he t htc

variable {α : Type*} [Fintype α] {m : α → ℤ} {v : ℕ → α → ℝ}
  {R : ℕ → α → ℤ} {b : ℕ} {A : ℕ → ℤ}

theorem weighted_eval (d : ℕ) (m : α → ℤ) (v : ℕ → α → ℝ) (t : ℝ) :
    coeffEval d (fun j => ∑ i, (m i : ℝ) * v j i) t =
      ∑ i, (m i : ℝ) * vectorEval d v t i := by
  simp only [coeffEval, vectorEval, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem weighted_normal (d b : ℕ) (m : α → ℤ) (v : ℕ → α → ℝ)
    (R : ℕ → α → ℤ) (t : ℝ) :
    (∑ i, (m i : ℝ) * vectorEval (2*d) (Poly.normalVector d b v R) t i) =
      coeffEval d (fun j => ∑ i, (m i : ℝ) * ((b:ℝ)*v j i - R j i)) t := by
  rw [weighted_eval d m (fun j i => (b:ℝ)*v j i - R j i)]
  exact sum_congr rfl fun i _ => by
    simp only [vectorEval, Poly.normalVector, Poly.eval_pad]

theorem weighted_transfer (d b : ℕ) (m : α → ℤ) (v : ℕ → α → ℝ)
    (R : ℕ → α → ℤ) (A : ℕ → ℤ) (t : ℝ) :
    (b:ℝ) * (∑ i, (m i : ℝ) * vectorEval d v t i) -
      rightEval d (fun j => ∑ i, m i * R j i) t - rightEval d A t =
      coeffEval d (fun j => ∑ i, (m i : ℝ) * ((b:ℝ)*v j i - R j i)) t - rightEval d A t := by
  rw [← weighted_eval, ← Poly.eval_scale]
  unfold rightEval
  rw [← Poly.eval_sub]
  congr 2
  funext j
  rw [Int.cast_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [Int.cast_mul]; ring

/-- Undo the dilation and the right horizontal translation, without
enlarging either the accuracy or the degree of the original orbit. -/
theorem undo_normal
    (hv : ∀ t : ℝ, |t-c| ≤ h →
      |(∑ i, (m i : ℝ) * vectorEval (2*d) (Poly.normalVector d b v R) t i) -
        rightEval (2*d) A t| ≤ K)
    (hr : max 1 (Poly.interpolation (2*d) * K) < h) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ, |t-c| ≤ h →
      |(b:ℝ) * (∑ i, (m i : ℝ) * vectorEval d v t i) - rightEval d D t| ≤ K := by
  simp only [weighted_normal] at hv
  have he := trim_approximant (d := d) (by omega) hv hr
  refine ⟨fun j => (∑ i, m i * R j i) + A j, fun t ht => ?_⟩
  have hsum : rightEval d (fun j => (∑ i, m i * R j i) + A j) t =
      rightEval d (fun j => ∑ i, m i * R j i) t + rightEval d A t := by
    simp only [rightEval, coeffEval, Int.cast_add, add_mul, sum_add_distrib]
  rw [hsum, ← sub_sub, weighted_transfer d b m v R A t]
  exact he t ht

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.Lift.Normalization
/-! # Uniform dilation on the surviving prescribed edges -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter ArrayChowla.PrimeTwist ArrayChowla.PrimeTwist.Spectrum

variable {ι α : Type*} [Fintype ι]

/-- Output after applying the scalar theorem successively to every coordinate.
The entire graph and all coordinate changes are fixed before subsequent deletions. -/
def Normalized (B : Bracket ι) (d A b₀ : ℕ) (E : Edges α) (x : α → ℝ)
    (v : α → ℕ → ι → ℝ) (z : α → ℕ → ℝ) (Y Q h K : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (R : α → ℕ → ι → ℤ) (W : ι → ℝ),
    0 < b ∧ (b:ℝ) ≤ K ∧ b₀ ∣ b ∧
    Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ K * countEdges E S S ∧
    (∀ i, |W i| ≤ Y^(d+3)) ∧
    (∀ i ∈ S, HorizontalControl W (2*d) A K h Y (x i) (normalVector d b (v i) (R i))) ∧
    ∀ ⦃i j p q⦄, i ∈ S → j ∈ S → (p,q) ∈ E i j →
      ∃ (c : ι → ℤ) (D : ℕ → ℤ), Nonempty (PolynomialEdge B (2*d)
        (normalVector d b (v i) (R i)) (normalVector d b (v j) (R j))
        (normalCenter B d b (v i) (z i) (R i)) (normalCenter B d b (v j) (z j) (R j))
        p q c D K (h*x i/q) (h/Q))

/-- The power loss depends only on the degree, dimension and requested chart radius. -/
def Normalization.{u,v} (r d A : ℕ) : Prop :=
  ∃ (C : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y →
      ∀ {α : Type u} {ι : Type v} [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
        {B : Bracket ι} {b₀ : ℕ} {E : Edges α} {x : α → ℝ}
        {v : α → ℕ → ι → ℝ} {z : α → ℕ → ℝ} {h T : ℝ},
        Fintype.card ι = r → Positions E x (dyadicPrimes Q) Y Q → Balanced E →
        2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c → Q^20 ≤ h →
        Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ T → Raw B d b₀ E x v z Q h T →
        Normalized B d A b₀ E x v z Y Q h (T^C)

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.CentralLift.Budget
/-! # One quantitative budget for the concrete lifting geometry -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.CentralLift.Charts
variable {α ι : Type*} [Fintype ι] (G : Charts α ι)

/-- The maximal radius used in eleven moves, followed by covering and
regularity. The recursion has fixed length, independent of the number of lifts. -/
def moves (K : ℝ) : ℕ → ℝ
  | 0 => G.grow (startCost G.d K)
  | i+1 => G.grow (G.grow (G.grow (G.grow (moves K i))))

def last (K : ℝ) := G.grow (G.grow (G.moves K 11))

/-- The ceiling after the last covering move. Keep its specification separate
so later polynomial bounds can use it without expanding the eleven rounds. -/
private theorem limit_exists (K : ℝ) : ∃ L : ℝ, L = G.grow (G.last K) :=
  ⟨_, rfl⟩

def limit (K : ℝ) : ℝ := Classical.choose (G.limit_exists K)

lemma limit_eq (K : ℝ) : G.limit K = G.grow (G.last K) :=
  Classical.choose_spec (G.limit_exists K)

def colors (K : ℝ) := paletteSize ι (G.radius (startCost G.d K))
def colorCap (K : ℝ) := paletteSize ι (G.radius (G.limit K))

def load (K : ℝ) : ℕ :=
  let L := G.limit K
  let R := G.last K
  let J := G.colorCap K
  let pack := 4 * (J * ArrayChowla.Clusters.width L) * ArrayChowla.Clusters.width (2 * R)
  let move := J * ArrayChowla.Clusters.width (6*R) * ((ArrayChowla.Clusters.width R)^2 + (ArrayChowla.Clusters.width R)^4)
  max (ArrayChowla.Clusters.width L) (max J (max pack (max (2*move) (4*paletteSize ι (G.height L)))))

/-- Original-coordinate exclusion, before any exceptional labels are chosen. -/
def Excludes (K : ℝ) :=
  ∀ (x : α) (u : Hor ι), u ≠ 0 → (∀ i, |(u i:ℝ)| ≤ G.height (G.limit K)) →
    ∀ D : Coeff, ¬∀ t : ℝ, |t-G.h*G.X x| ≤ G.h →
      |G.test x u t - rightEval G.d D t| ≤ G.accuracy (G.limit K)

lemma long_wide {L : ℝ} (h : G.Long L) : G.Wide L := by
  have hq : 1 ≤ 2*G.Q := by linarith [show 1 ≤ G.Q from G.pos.hQ]
  have hq' := zero_lt_one.trans_le hq
  have hc : 0 ≤ G.ceiling L := zero_le_one.trans ((le_max_left _ _).trans (G.jump_ge _))
  have he : 2*G.radius L * (2^G.n)^2 ≤ 2*G.accuracy L := by
    have hle : 2*G.radius L ≤ blend G.K (G.ceiling L) :=
      (mul_le_mul_of_nonneg_left (G.jump_large (G.radius L)) (by norm_num)).trans
        (blend_ge G.kpos hc)
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (by change G.accuracy L ≤ 2*G.accuracy L; linarith [G.acc_nonneg L])
  unfold Wide
  rw [lt_div_iff₀ hq',mul_right_comm,← pow_succ]
  apply lt_of_le_of_lt _ h
  exact mul_le_mul (pow_le_pow_right₀ hq (by decide : 2+1 ≤ 4))
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left he (zero_le_one.trans (Poly.interpolation_ge _))))
    (zero_le_one.trans (le_max_left _ _)) (by positivity)

variable {G} {K : ℝ}

theorem Excludes.clean (h : G.Excludes K) (hl : G.Long (G.limit K)) :
    ∃ bad : α → Finset ℕ, G.Clean (G.limit K) bad ∧
      ∀ x, (bad x).card ≤ 2*paletteSize ι (G.height (G.limit K)) := by
  classical
  let L := G.limit K
  let A := (box (G.height L) (0 : ι → ℝ)).filter
    (fun u => u ≠ 0 ∧ ∀ i, |(u i:ℝ)| ≤ G.height L)
  have hU : 1 ≤ 2*G.Q := by linarith [show 1 ≤ G.Q from G.pos.hQ]
  have hx (x : α) := Forbidden.finite (c := G.h*G.X x) (f := G.test x) G.pos.prime
    (fun p hp => (G.pos.band p hp).2) hU hl A
    (fun u hu => h x u (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2)
  choose bad hbad hsep using hx
  refine ⟨bad,?_,fun x => (hbad x).trans (Nat.mul_le_mul_left _ ?_)⟩
  · intro x u hne hu
    exact hsep x u (mem_filter.mpr ⟨mem_box (fun i => by simpa using hu i),hne,hu⟩)
  exact (card_filter_le _ _).trans (box_card _ _).le

def setup (G : Charts α ι) (K : ℝ) (hl : G.Long (G.limit K)) : Geometry α ι :=
  G.geometry (startCost G.d K) (G.limit K)
    ((by norm_num : (1:ℝ)/10 ≤ 1).trans (startCost_ge _ _)) (G.long_wide (L := G.limit K) hl)

def marking (G : Charts α ι) (K : ℝ) (hl : G.Long (G.limit K)) (bad : α → Finset ℕ)
    (hc : G.Clean (G.limit K) bad) : Separation (G.setup K hl) :=
  separation ((by norm_num : (1:ℝ)/10 ≤ 1).trans (startCost_ge _ _)) (G.long_wide (L := G.limit K) hl) hc hl

lemma moves_eq (hl : G.Long (G.limit K)) (i : ℕ) :
    (G.setup K hl).start.radii (G.setup K hl).start.initial i = G.moves K i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Scheme.radii_succ,ih]
    rfl

theorem fits (hl : G.Long (G.limit K)) (hN : 1 ≤ G.pos.N)
    (hbig : 2 ≤ G.pos.N^((3:ℝ)/10000)) (hc : (G.load K:ℝ) ≤ G.pos.N^((4:ℝ)/100))
    (he : G.Excludes K) : ∃ S : Separation (G.setup K hl), Fits S := by
  obtain ⟨bad,hclean,hbad⟩ := he.clean hl
  have hsmall := hc.trans (Real.rpow_le_rpow_of_exponent_le hN (show (4:ℝ)/100 ≤ 9/10 by norm_num))
  unfold load at hsmall hc
  simp only [Nat.cast_max,max_le_iff] at hsmall hc
  refine ⟨G.marking K hl bad hclean,hN,hbig,?_,hc.1,?_,?_,?_,?_⟩
  · rw [moves_eq]
    exact (G.limit_eq K).symm.le
  · exact hsmall.2.1
  · rw [moves_eq]
    exact hsmall.2.2.1
  · rw [moves_eq]
    have hm := hsmall.2.2.2.1
    rw [Nat.cast_mul,Nat.cast_ofNat] at hm
    exact hm
  intro x
  change ((bad x).card:ℝ) ≤ G.pos.N^((9:ℝ)/10)/2
  have hm := hsmall.2.2.2.2
  have hb : ((bad x).card:ℝ) ≤ ((2*paletteSize ι (G.height (G.limit K)):ℕ):ℝ) := Nat.cast_le.mpr (hbad x)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm hb
  linarith

variable {E : Edges α} {Y : ℝ}

lemma frame_respects (hp : Positions E G.X G.P Y G.Q) (hz : G.pos.φ = 0) :
    G.pos.Respects E := by
  intro x y p q h
  refine ⟨(hp.labels h).1,(hp.labels h).2,(hp.loc h).trans (le_of_eq (by ring)),?_⟩
  have hH := G.pos.hH
  apply Near.of_abs
  rw [hz]
  simp only [Pi.zero_apply,mul_zero,sub_zero,abs_zero]
  positivity

lemma Input.respects (hi : G.Input K E) (hl : G.Long (G.limit K)) (hK : 0 ≤ K)
    (hp : Positions E G.X G.P Y G.Q) (hz : G.pos.φ = 0) : (G.setup K hl).Respects E := by
  refine ⟨frame_respects hp hz,?_⟩
  intro x y p q h
  obtain ⟨c,A,⟨he⟩⟩ := hi h
  exact ⟨c,_,compare_input hK (hp.labels h).1 (hp.labels h).2 (hp.loc h) he⟩

end ArrayChowla.CentralLift.Charts
end
end

-- Chowla.CentralLift.Polynomial
/-! # Polynomial dependence of central lifting on the original data

A bound uniform in the position set, the graph and the polynomial
coefficients. The exponent depends only on dimension and degree.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.Lift ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.CentralLift

universe u v
structure Sample (r k : ℕ) where
  A : Type u
  I : Type v
  [inst : Fintype I]
  G : Charts A I
  rank : Fintype.card I = r
  degree : G.d = k
  K : ℝ
  T : ℝ
  hK : 0 ≤ K
  bound : K ≤ T
  coeff : G.D ≤ T

instance instSampleIndex {r k : ℕ} (S : Sample r k) : Fintype S.I := S.inst

namespace Sample
variable {r k : ℕ}

abbrev Paid (f : Sample.{u,v} r k → ℝ) := PowerControl Sample.T f
variable {f g : Sample.{u,v} r k → ℝ}

lemma constant {a : ℝ} (ha : 0 ≤ a) : Paid (r := r) (k := k) (fun _ => a) :=
  PowerControl.const _ ha

lemma scale : Paid (r := r) (k := k) (fun s => s.K) :=
  (PowerControl.input Sample.T).down (fun s _ => ⟨s.hK,s.bound⟩)

lemma coefficient : Paid (r := r) (k := k) (fun s => s.G.D) :=
  (PowerControl.input Sample.T).down (fun s _ => ⟨s.G.hB.nonneg,s.coeff⟩)

lemma dimension : Paid (r := r) (k := k) (fun s => (Fintype.card s.I:ℝ)) := by
  simp only [rank]
  exact constant (Nat.cast_nonneg _)

lemma matrix : Paid (r := r) (k := k) (fun s => s.G.K) :=
  (dimension.pow 2).mul coefficient

lemma combined (hf : Paid f) : Paid (fun s => blend s.G.K (f s)) :=
  ((constant (by norm_num : (0:ℝ) ≤ 2)).mul hf).add (matrix.mul (hf.pow 2))

lemma jump (hf : Paid f) : Paid (fun s => s.G.jump (f s)) :=
  combined (((constant zero_le_one).sup hf).pow 3)

lemma grow (hf : Paid f) : Paid (fun s => s.G.grow (f s)) :=
  (constant (by norm_num : (0:ℝ) ≤ 2)).mul (jump (jump hf))

lemma start : Paid (r := r) (k := k) (fun s => startCost s.G.d s.K) := by
  simp only [degree,startCost]
  exact (constant (by positivity)).sup
    (((constant (windowCost_pos _).le).mul scale).mul (constant (by positivity)))

lemma moves (i : ℕ) : Paid (r := r) (k := k) (fun s => s.G.moves s.K i) := by
  induction i with
  | zero => exact grow start
  | succ i ih => exact grow (grow (grow (grow ih)))

lemma last : Paid (r := r) (k := k) (fun s => s.G.last s.K) :=
  grow (grow (moves 11))

lemma limit : Paid (r := r) (k := k) (fun s => s.G.limit s.K) := by
  simp only [Charts.limit_eq]
  exact grow last

lemma ceil : Paid (r := r) (k := k) (fun s => s.G.ceiling (s.G.limit s.K)) :=
  jump (jump (jump limit))

lemma two : Paid (r := r) (k := k) (fun _ => 2) := constant (by norm_num)

lemma scale_degree : Paid (r := r) (k := k) (fun s => (2:ℝ)^s.G.n) := by
  simp only [Charts.n,degree]
  exact constant (by positivity)

lemma height : Paid (r := r) (k := k) (fun s => s.G.height (s.G.limit s.K)) :=
  (two.mul dimension).mul (coefficient.mul ((two.mul ceil).mul scale_degree))

lemma accuracy : Paid (r := r) (k := k) (fun s => s.G.accuracy (s.G.limit s.K)) :=
  (combined ceil).mul (scale_degree.pow 2)

lemma palette (hf : Paid f) : Paid (fun s => (paletteSize s.I (f s):ℝ)) := by
  simp only [paletteSize,rank,digits,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat]
  exact ((two.mul (hf.add (constant zero_le_one)).ceil).add (constant zero_le_one)).pow r

lemma width (hf : Paid f) : Paid (fun s => (Clusters.width (f s):ℝ)) := by
  apply ((two.mul hf).add (constant zero_le_one)).down
  intro s hs
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [Clusters.width,Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le (mul_nonneg (by norm_num) (hf.nonneg hs))) le_rfl

lemma colors : Paid (r := r) (k := k) (fun s => (s.G.colors s.K:ℝ)) :=
  palette (jump (jump start))

lemma colorCap : Paid (r := r) (k := k) (fun s => (s.G.colorCap s.K:ℝ)) :=
  palette (jump (jump limit))

lemma load : Paid (r := r) (k := k) (fun s => (s.G.load s.K:ℝ)) := by
  have hL := width (limit (r := r) (k := k))
  have hR := width (last (r := r) (k := k))
  have hJ := colorCap (r := r) (k := k)
  have hp := ((constant (by norm_num : (0:ℝ) ≤ 4)).mul (hJ.mul hL)).mul (width (two.mul last))
  have hm := (hJ.mul (width ((constant (by norm_num : (0:ℝ) ≤ 6)).mul last))).mul
    ((hR.pow 2).add (hR.pow 4))
  have hh := (constant (by norm_num : (0:ℝ) ≤ 4)).mul
    (palette (height (r := r) (k := k)))
  simp only [Charts.load,Nat.cast_max,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  exact hL.sup (hJ.sup (hp.sup ((two.mul hm).sup hh)))

lemma margin : Paid (r := r) (k := k)
    (fun s => max 1 (Poly.interpolation s.G.d * (2*s.G.accuracy (s.G.limit s.K)))) := by
  simp only [degree]
  exact (constant zero_le_one).sup
    ((constant (zero_le_one.trans (Poly.interpolation_ge _))).mul (two.mul accuracy))

end Sample

namespace Charts

theorem polynomial (r k : ℕ) :
    ∃ C : ℕ, 5 ≤ C ∧ ∀ {α : Type u} {ι : Type v} [Fintype ι] (G : Charts α ι) (K T : ℝ),
    Fintype.card ι = r → G.d = k → 2 ≤ T → 0 ≤ K → K ≤ T → G.D ≤ T →
      1 + (G.colors K:ℝ) ≤ T^C ∧ (G.load K:ℝ) ≤ T^C ∧
      G.height (G.limit K) ≤ T^C ∧ G.accuracy (G.limit K) ≤ T^C ∧
      ((2*G.Q)^4*T^C < G.h → G.Long (G.limit K)) := by
  have h : Sample.Paid (r := r) (k := k) (fun s : Sample.{u,v} r k =>
      max (1 + (s.G.colors s.K:ℝ)) (max (s.G.load s.K:ℝ)
      (max (s.G.height (s.G.limit s.K)) (max (s.G.accuracy (s.G.limit s.K))
        (max 1 (Poly.interpolation s.G.d * (2*s.G.accuracy (s.G.limit s.K)))))))) :=
    ((Sample.constant zero_le_one).add Sample.colors).sup
      (Sample.load.sup (Sample.height.sup (Sample.accuracy.sup Sample.margin)))
  obtain ⟨n,hn⟩ := h
  refine ⟨max 5 n,le_max_left _ _,?_⟩
  intro α ι fin G K T hr hd hT hK hk hD
  let s : Sample r k := ⟨α,ι,G,hr,hd,K,T,hK,hk,hD⟩
  have ha := (hn s hT).2.trans (pow_le_pow_right₀
    (show 1 ≤ T by linarith) (le_max_right 5 n))
  simp only [max_le_iff] at ha
  refine ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,?_⟩
  intro hl
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (max_le ha.2.2.2.2.1 ha.2.2.2.2.2)
      (pow_nonneg (mul_nonneg (by norm_num) G.pos.Qpos.le) 4)) hl

lemma window_long {Y Q t : ℝ} {N : ℕ} (hs : Scale Y Q N)
    (ht : t ≤ (N:ℝ)^densityGap) : (2*Q)^4*t < Q^20 := by
  have hQ := hs.q16
  have hn : 1 ≤ (N:ℝ) := by linarith [hs.n16]
  have h₁ : t ≤ 3*Q := ht.trans
    ((Real.rpow_le_rpow_of_exponent_le hn
      (show densityGap ≤ 1 by unfold densityGap; norm_num)).trans
        (by rw [Real.rpow_one]; exact hs.count))
  have h₂ : 48 < Q^15 := by
    apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by linarith : 1 ≤ Q) (show 2 ≤ 15 by decide))
    nlinarith
  have hq := hs.qpos
  calc
    _ ≤ (2*Q)^4*(3*Q) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = Q^5 * 48 := by ring
    _ < Q^5 * Q^15 := mul_lt_mul_of_pos_left h₂ (by positivity)
    _ = _ := by rw [← pow_add]

lemma density_bound {α ι : Type*} [Fintype α] [Fintype ι] {G : Charts α ι}
    {E : Edges α} {T Y : ℝ} {C : ℕ} (hT : 2 ≤ T) (hC : 5 ≤ C)
    (hp : Positions E G.X G.P Y G.Q)
    (hd : Y * G.pos.N^2 ≤ T * countEdges E univ univ) :
    8*(T^C)⁻¹*(Fintype.card α : ℝ)*G.pos.N^2 ≤ countEdges E univ univ := by
  have ht : 0 < T := by linarith
  have hM : 16*T ≤ T^C := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ T) hC)
    rw [show (5:ℕ) = 4+1 by rfl,pow_succ]
    have hv := pow_le_pow_left₀ (by norm_num) hT 4
    norm_num at hv
    exact mul_le_mul_of_nonneg_right hv ht.le
  have hY : (Fintype.card α : ℝ) ≤ 2*Y := by simpa using hp.card_bound univ
  have he : 0 ≤ countEdges E univ univ := by unfold countEdges; positivity
  rw [show 8*(T^C)⁻¹*(Fintype.card α : ℝ)*G.pos.N^2 =
      8*(Fintype.card α : ℝ)*G.pos.N^2 / T^C by rw [div_eq_mul_inv]; ring,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 8*(2*Y)*G.pos.N^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY (by norm_num)) (sq_nonneg _)
    _ = 16*(Y * G.pos.N^2) := by ring
    _ ≤ 16*(T * countEdges E univ univ) := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = countEdges E univ univ * (16*T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hM he

/-- Supply every graph and scale inequality for the geometric theorem
from one power of T. The density is measured against Y, and need only
be at least the reciprocal of T. -/
theorem polynomial_inputs (r k : ℕ) :
    ∃ C : ℕ, 5 ≤ C ∧
    ∀ {α : Type u} {ι : Type v} [Fintype α] [Fintype ι] [DecidableEq α]
      (G : Charts α ι) (E : Edges α) (K T Y : ℝ),
    Fintype.card ι = r → G.d = k → 2 ≤ T → 0 ≤ K → K ≤ T → G.D ≤ T →
    Scale Y G.Q G.P.card → T^C ≤ G.pos.N^densityGap → G.Q^20 ≤ G.h →
    Positions E G.X G.P Y G.Q → Y * G.pos.N^2 ≤ T * countEdges E univ univ →
    let d := (T^C)⁻¹
    0 < d ∧ d ≤ 1 ∧ (1+G.colors K : ℝ)*d ≤ 1 ∧ G.pos.N ^ (-densityGap) ≤ 8*d ∧
    8*d*(Fintype.card α : ℝ)*G.pos.N^2 ≤ countEdges E univ univ ∧ G.Long (G.limit K) ∧
    (G.load K:ℝ) ≤ G.pos.N^((4:ℝ)/100) ∧ G.height (G.limit K) ≤ T^C ∧
    G.accuracy (G.limit K) ≤ T^C := by
  obtain ⟨C,hC,h⟩ := polynomial.{u,v} r k
  refine ⟨C,hC,?_⟩
  intro α ι inst fin dec G E K T Y hr hk hT hK hb hD hs ht hh hp hd
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h G K T hr hk hT hK hb hD
  have hT' : 1 ≤ T := by linarith
  have hN : 1 ≤ G.pos.N := by
    change 1 ≤ (G.P.card:ℝ)
    linarith [hs.n16]
  have hT₀ := zero_lt_one.trans_le hT'
  have hn := zero_le_one.trans hN
  refine ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hT'),?_,?_,
    density_bound hT hC hp hd,h₅ ((window_long hs ht).trans_le hh),?_,h₃,h₄⟩
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact h₁
  · rw [Real.rpow_neg hn]
    have hle := one_div_le_one_div_of_le (pow_pos hT₀ C) ht
    rw [one_div,one_div] at hle
    exact hle.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact h₂.trans (ht.trans (Real.rpow_le_rpow_of_exponent_le hN (by unfold densityGap; norm_num)))

lemma excludes_of_height {α ι : Type*} [Fintype ι] {G : Charts α ι} {K R : ℝ}
    (hh : G.height (G.limit K) ≤ R) (ha : G.accuracy (G.limit K) ≤ R)
    (he : ∀ (x : α) (a : Hor ι), a ≠ 0 → (∀ i, |(a i:ℝ)| ≤ R) →
      ∀ D : Coeff, ¬∀ t : ℝ, |t-G.h*G.X x| ≤ G.h →
        |G.test x a t - rightEval G.d D t| ≤ R) : G.Excludes K := by
  intro x a hne h D hx
  exact he x a hne (fun i => (h i).trans hh) D (fun t ht => (hx t ht).trans ha)

end Charts
end ArrayChowla.CentralLift
end
end

-- Chowla.Forbidden.Dichotomy
/-! # The horizontal dichotomy on a labelled graph -/

noncomputable section
noncomputable section
open Finset Module ArrayChowla.Lift ArrayChowla.MarkedGraph
open scoped Classical
namespace ArrayChowla.Forbidden

variable {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ K : ℝ}
  {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m d : ℕ}

/-- Either some test holds on many vertices or a small exceptional set
contains every occurrence. The number of tests is bounded by N. -/
private lemma split_tests {α : Type*} (A : Finset α) {N : ℕ} (hN : 0 < N) (hA : A.card ≤ N)
    (g : α → ι → Prop) {Y : ℝ} (hY : 0 ≤ Y) :
    (∃ a ∈ A, ∃ V : Finset ι, Y < 16 * (N:ℝ) * V.card ∧ ∀ i ∈ V, g a i) ∨
    (∃ V : Finset ι, 16 * (V.card:ℝ) ≤ Y ∧ ∀ i ∉ V, ∀ a ∈ A, ¬g a i) := by
  let S (a : α) := univ.filter fun i => g a i
  by_cases hs : ∃ a ∈ A, Y < 16 * (N:ℝ) * (S a).card
  · obtain ⟨a,ha,hy⟩ := hs
    exact .inl ⟨a,ha,S a,hy,fun i hi => (mem_filter.mp hi).2⟩
  push Not at hs
  right
  refine ⟨A.biUnion S,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : 0 < (N:ℝ))
    calc
      _ ≤ (N:ℝ) * (16 * (∑ a ∈ A, ((S a).card:ℝ))) := by
        rw [← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) (by norm_num)) (by positivity)
      _ = ∑ a ∈ A, 16 * (N:ℝ) * (S a).card := by rw [← mul_sum]; ring
      _ ≤ ∑ _a ∈ A, Y := sum_le_sum hs
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) hY
  exact fun i hi a ha hg => hi (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ i,hg⟩⟩)

/-- Both orientations are available on the retained graph and both
labels avoid the exceptional set at each endpoint. -/
def Clear (E : Edges ι) (z : ι → ℕ) (e : Basis (Fin m) ℚ L)
    (F : (L →ₗ[ℚ] ℚ) → ι → ℝ → ℝ) (d h : ℕ) (K Q : ℝ) : Prop :=
  ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∀ χ ∈ forms e ⌊K⌋₊,
    ¬Approx d (F χ i) (z i) h K ∧
    ¬Cofactor d (F χ i) (z i) h K Q p ∧
    ¬Cofactor d (F χ i) (z i) h K Q q

/-- Either a common original obstruction occurs on many vertices, or
all cofactor obstructions disappear after a bounded loss of density. -/
theorem dichotomy (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ)
    (e : Basis (Fin m) ℚ L) (F : (L →ₗ[ℚ] ℚ) → ι → ℝ → ℝ)
    (hK : 0 ≤ K)
    (hr : (2*Q)^4 * max 1 (Poly.interpolation d * (2*K)) < h)
    (hc : 32 * (labelBound m ⌊K⌋₊ : ℝ) ≤ δ * U.card) :
    (∃ χ ∈ forms e ⌊K⌋₊, ∃ V : Finset ι,
      δ * height X h < 16 * (formBound m ⌊K⌋₊ : ℝ) * V.card ∧
      ∀ i ∈ V, Approx d (F χ i) (z i) h K) ∨
    (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      Clear E' z e F d h K Q) := by
  let H := ⌊K⌋₊
  have hN : 0 < formBound m H := by unfold formBound; positivity
  rcases split_tests (forms e H) hN (card_forms e H)
      (fun χ i => Approx d (F χ i) (z i) h K)
      (mul_nonneg hδ a.positions.ypos.le) with h | ⟨V,hv,hx⟩
  · exact .inl h
  right
  choose! B hsize hav using fun i hi =>
    cofactor_exclusion a.positions.primes a.positions.band a.positions.hQ hK hr
      (forms e H) (f := fun χ => F χ i) (hx i hi)
  have hsize' : ∀ i ∉ V, ((B i).card:ℝ) ≤ labelBound m H := by
    intro i hi
    exact Nat.cast_le.mpr ((hsize i hi).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right H (card_forms e H))))
  obtain ⟨E',hs,hg,he⟩ := prune_outside a hδ V B (by positivity) hv hc hsize'
  refine ⟨E',hs,hg,?_⟩
  intro i l p q hm χ hχ
  obtain ⟨hi,_,hp,hq,_⟩ := he hm
  obtain ⟨hp',hq'⟩ := hg.positions.labels hm
  exact ⟨hx i hi χ hχ,hav i hi χ hχ p hp' hp,hav i hi χ hχ q hq' hq⟩

end ArrayChowla.Forbidden
end
end

-- Chowla.PrimeTwist.FrequentStatement
/-! # A common horizontal obstruction on a positive proportion of vertices -/

noncomputable section
open Filter Finset ArrayChowla.Lift ArrayChowla.Lift.Poly
namespace ArrayChowla.PrimeTwist.Spectrum

/-- The same multiplier and the same nonzero integral horizontal form work
at every selected vertex. The approximating integral polynomial may depend
on the vertex. Both the height and the reciprocal proportion have polynomial
bounds in the original parameter. -/
def Frequent.{u,v} (r d : ℕ) : Prop :=
  ∃ (C : ℕ) (c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y →
      ∀ {α : Type u} {ι : Type v} [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]
        {B : Bracket ι} {b₀ : ℕ} {E : Edges α} {x : α → ℝ}
        {v : α → ℕ → ι → ℝ} {z : α → ℕ → ℝ} {h T : ℝ},
        Fintype.card ι = r → Positions E x (dyadicPrimes Q) Y Q → Balanced E →
        2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c → Q^20 ≤ h → h ≤ Y →
        Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ T → B.Bounded T → Raw B d b₀ E x v z Q h T →
        ∃ (S : Finset α) (a : ℕ) (m : ι → ℤ), Y ≤ T^C * S.card ∧
          0 < a ∧ (a:ℝ) ≤ T^C ∧ b₀ ∣ a ∧ m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ T^C) ∧
          ∀ i ∈ S, ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h * x i| ≤ h →
            |(a:ℝ) * (∑ t, (m t : ℝ) * vectorEval d (v i) s t) - rightEval d D s| ≤ T^C

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.Subdirect.Polynomial
/-! # Polynomial algebra on the two-step quotient -/

noncomputable section

noncomputable section

open Polynomial Finset
open ArrayChowla.PrimeTwist.Spectrum ArrayChowla.Lift.Poly
namespace ArrayChowla.Subdirect

variable {R ι : Type*} [CommRing R] [Fintype ι] {d : ℕ}

/-- A polynomial in the shifted cofactor variable. -/
def shifted (d : ℕ) (b : ℕ) (v : ℕ → R) : R[X] :=
  ∑ j ∈ range (d+1), C (v j) * (X - C (b:R))^j

theorem shifted_degree (d b : ℕ) (v : ℕ → R) :
    (shifted d b v).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le i
      (natDegree_X_sub_C_le (b:R))).trans ?_)
  simpa using Nat.le_of_lt_succ (mem_range.mp hi)

theorem shifted_eval (d b : ℕ) (v : ℕ → R) (ρ : R →+* ℝ) (t : ℝ) :
    (shifted d b v).eval₂ ρ t = coeffEval d (fun n => ρ (v n)) (t-b) := by
  simp only [shifted, coeffEval, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow,
    eval₂_sub, eval₂_X]
  simp only [map_natCast]

def cross (B : Bracket ι) (x y : ι → R[X]) : R[X] :=
  ∑ j, (∑ i, C (B.M i j : R) * x i) * y j

theorem cross_degree (B : Bracket ι) (x y : ι → R[X])
    (hx : ∀ i, (x i).natDegree ≤ d) (hy : ∀ i, (y i).natDegree ≤ d) :
    (cross B x y).natDegree ≤ 2*d := by
  rw [two_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hx i))
      (hy j))

theorem cross_eval (B : Bracket ι) (x y : ι → R[X]) (ρ : R →+* ℝ) (t : ℝ) :
    (cross B x y).eval₂ ρ t =
      B.apply (fun i => (x i).eval₂ ρ t) (fun i => (y i).eval₂ ρ t) := by
  simp only [cross, Bracket.apply, eval₂_finsetSum, eval₂_mul, eval₂_C]
  simp only [map_intCast]

theorem right_eval_eq {P : ℤ[X]} (hP : P.natDegree ≤ d) (t : ℝ) :
    rightEval d P.coeff t = P.eval₂ (Int.castRingHom ℝ) t :=
  (eval₂_eq_sum_range' (Int.castRingHom ℝ) (Nat.lt_succ_of_le hP) t).symm

/-- Two real errors on the left and two rational errors on the right
    are combined in opposite orders. -/
theorem central_identity (B : Bracket ι) (l l' u r r' : ι → ℝ)
    (a b c f g : ℝ) :
    (a+c+B.apply l u+f+B.apply (l+u) r) -
      (b+c+B.apply l' u+g+B.apply (l'+u) r') =
      (f-g-B.apply r' r) + (a-b-B.apply l l') +
      B.apply (l-l') (l'+u+r') + B.apply ((l-l')+(l'+u+r')) (r-r') := by
  have hl (x y z : ι → ℝ) : B.apply (x-y) z = B.apply x z - B.apply y z := by
    simp only [Bracket.apply,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_mul]
  have hr (x y z : ι → ℝ) : B.apply x (y-z) = B.apply x y - B.apply x z := by
    simp only [Bracket.apply,Pi.sub_apply,mul_sub,sum_sub_distrib]
  simp only [hl,hr,B.add_right,B.add_left,B.self]
  ring

theorem continuous_coeffEval (d : ℕ) (x : ℕ → ℝ) :
    Continuous (coeffEval d x) := by
  unfold coeffEval
  fun_prop

theorem continuous_bracket (B : Bracket ι) {x y : ℝ → ι → ℝ}
    (hx : ∀ i, Continuous (fun t => x t i)) (hy : ∀ i, Continuous (fun t => y t i)) :
    Continuous (fun t => B.apply (x t) (y t)) := by
  unfold Bracket.apply
  exact continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hx i)).mul (hy j)

/-- Polynomial horizontal and scalar coordinates in a two-step model. -/
structure Factors (ι R : Type*) [CommRing R] (d : ℕ) where
  u : ι → R[X]
  z : R[X]
  hu : ∀ i, (u i).natDegree ≤ d
  hz : z.natDegree ≤ d

namespace Factors

variable (B : Bracket ι) (X Y : Factors ι ℝ d)

/-- The real factor on the left of a comparison is first times inverse second. -/
def smooth : Factors ι ℝ (2*d) where
  u i := X.u i - Y.u i
  z := X.z - Y.z - cross B X.u Y.u
  hu i := (natDegree_sub_le _ _).trans ((max_le (X.hu i) (Y.hu i)).trans (by omega))
  hz := (natDegree_sub_le _ _).trans (max_le
    (((natDegree_sub_le _ _).trans (max_le X.hz Y.hz)).trans (by omega))
    (cross_degree B _ _ X.hu Y.hu))

def v (t : ℝ) : ι → ℝ := fun i => (X.u i).eval t
def w (t : ℝ) : ℝ := X.z.eval t

theorem smooth_v (t : ℝ) : (smooth B X Y).v t = X.v t - Y.v t := by
  funext i
  exact eval_sub _ _ _

theorem smooth_w (t : ℝ) :
    (smooth B X Y).w t = X.w t - Y.w t - B.apply (X.v t) (Y.v t) := by
  simp only [w,smooth,Polynomial.eval_sub]
  rw [show (cross B X.u Y.u).eval t = _ from
    cross_eval B X.u Y.u (RingHom.id ℝ) t]
  rfl

def SmallAt (t K : ℝ) : Prop := (∀ i, |X.v t i| ≤ K) ∧ |X.w t| ≤ K

theorem smooth_small {t K D : ℝ} (hB : B.Bounded D) (hK : 0 ≤ K)
    (hx : X.SmallAt t K) (hy : Y.SmallAt t K) :
    (smooth B X Y).SmallAt t (2*K + (Fintype.card ι:ℝ)^2 * D * K^2) := by
  have hd := hB.nonneg
  constructor
  · intro i
    rw [smooth_v,Pi.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add (hx.1 i) (hy.1 i)).trans
      (by rw [two_mul]; exact le_add_of_nonneg_right (by positivity)))
  · rw [smooth_w]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans ((add_le_add hx.2 hy.2).trans_eq (two_mul _).symm))
      (hB.eval hK hx.1 hy.1))

variable (P Q : Factors ι ℤ d) (m : ℕ)

/-- The rational factor on the right is inverse second times first. -/
def rational : Factors ι ℤ (2*d) where
  u i := C (m:ℤ) * (P.u i - Q.u i)
  z := C (m:ℤ) * (P.z - Q.z) - cross B Q.u P.u
  hu i := (natDegree_C_mul_le _ _).trans
    (((natDegree_sub_le _ _).trans (max_le (P.hu i) (Q.hu i))).trans (by omega))
  hz := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (((natDegree_sub_le _ _).trans
      (max_le P.hz Q.hz)).trans (by omega))) (cross_degree B _ _ Q.hu P.hu))

def rv (t : ℝ) : ι → ℝ := fun i => (P.u i).eval₂ (Int.castRingHom ℝ) t / m
def rwz (t : ℝ) : ℝ := P.z.eval₂ (Int.castRingHom ℝ) t / m

omit [Fintype ι] in
theorem rv_eq (t : ℝ) :
    P.rv m t = rightVector d m (fun n i => (P.u i).coeff n) t := by
  funext i
  simp only [rv, rightVector, right_eval_eq (P.hu i)]

omit [Fintype ι] in
theorem rwz_eq (t : ℝ) :
    P.rwz m t = rightEval d P.z.coeff t / m := by
  rw [rwz,right_eval_eq P.hz]

theorem rational_v (hm : 0 < m) (t : ℝ) :
    (rational B P Q m).rv (m^2) t = P.rv m t - Q.rv m t := by
  funext i
  simp only [rv, rational, eval₂_mul, eval₂_sub, eval₂_C, Int.coe_castRingHom,
    Int.cast_natCast, Pi.sub_apply, Nat.cast_pow]
  field_simp

theorem rational_w (hm : 0 < m) (t : ℝ) :
    (rational B P Q m).rwz (m^2) t =
      P.rwz m t - Q.rwz m t - B.apply (Q.rv m t) (P.rv m t) := by
  let u (A : Factors ι ℤ d) : ι → ℝ := fun i => (A.u i).eval₂ (Int.castRingHom ℝ) t
  have h (A : Factors ι ℤ d) : A.rv m t = (m:ℝ)⁻¹ • u A := by
    funext i
    simp [rv, u, div_eq_mul_inv, mul_comm]
  rw [h P,h Q,B.smul_left,B.smul_right]
  simp only [rwz,rational,eval₂_sub,eval₂_mul,eval₂_C,Int.coe_castRingHom,
    Int.cast_natCast,Nat.cast_pow,cross_eval]
  unfold u
  field_simp

end Factors

variable {m p q : ℕ} {B : Bracket ι}
  {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ} {K M R₀ : ℝ}

/-- The two projected orbits share the middle coordinates at all rational
    parameters. Continuity then suffices for a comparison at every real time. -/
def Matches (B : Bracket ι) (d m : ℕ) (vx vy : ℕ → ι → ℝ)
    (zx zy : ℕ → ℝ) (p q : ℕ) (X Y : Factors ι ℝ d) (P Q : Factors ι ℤ d) : Prop :=
  ∀ t : ℚ, ∃ (u : ι → ℝ) (a : ℝ),
    vectorEval (2*d) vx (q * (t:ℝ)) = X.v t + u + P.rv m t ∧
    vectorEval (2*d) vy (p * (t:ℝ)) = Y.v t + u + Q.rv m t ∧
    coeffEval (2*d) zx (q * (t:ℝ)) = X.w t + a + B.apply (X.v t) u + P.rwz m t +
      B.apply (X.v t + u) (P.rv m t) ∧
    coeffEval (2*d) zy (p * (t:ℝ)) = Y.w t + a + B.apply (Y.v t) u + Q.rwz m t +
      B.apply (Y.v t + u) (Q.rv m t)

theorem coeff_cont (n d : ℕ) (x : ℕ → ℝ) :
    Continuous (fun t : ℝ => coeffEval d x (n*t)) :=
  (continuous_coeffEval d x).comp (continuous_const.mul continuous_id)

omit [Fintype ι] in
theorem vector_cont (n d : ℕ) (x : ℕ → ι → ℝ) :
    Continuous (fun t : ℝ => vectorEval d x (n*t)) :=
  continuous_pi (fun i => coeff_cont n d (fun j => x j i))

omit [Fintype ι] in
theorem v_cont (X : Factors ι ℝ d) : Continuous X.v :=
  continuous_pi (fun i => (X.u i).continuous)

omit [Fintype ι] in
theorem rv_cont (P : Factors ι ℤ d) (m : ℕ) : Continuous (P.rv m) :=
  continuous_pi (fun i => ((P.u i).continuous_eval₂ (Int.castRingHom ℝ)).div_const _)

omit [Fintype ι] in
theorem rwz_cont (P : Factors ι ℤ d) (m : ℕ) : Continuous (P.rwz m) :=
  (P.z.continuous_eval₂ (Int.castRingHom ℝ)).div_const _

theorem bracket_cont {x y : ℝ → ι → ℝ} (B : Bracket ι) (hx : Continuous x)
    (hy : Continuous y) : Continuous (fun t => B.apply (x t) (y t)) :=
  continuous_bracket B (fun i => (continuous_apply i).comp hx)
    (fun i => (continuous_apply i).comp hy)

theorem Matches.raw {X Y : Factors ι ℝ d} {P Q : Factors ι ℤ d}
    (h : Matches B d m vx vy zx zy p q X Y P Q) (hm : 0 < m)
    (hS : ∀ t : ℝ, |t-M| ≤ R₀ → (Factors.smooth B X Y).SmallAt t K) :
    ∃ c D, Nonempty (RawEdge B (2*d) (m^2) vx vy zx zy p q c D K M R₀) := by
  let U := Factors.smooth B X Y
  let V := Factors.rational B P Q m
  have hr : ∀ t : ℚ, vectorEval (2*d) vx (q*(t:ℝ)) =
      U.v t + vectorEval (2*d) vy (p*(t:ℝ)) + V.rv (m^2) t := by
    intro t
    obtain ⟨u,a,hx,hy,_,_⟩ := h t
    rw [hx,hy,show U.v t = _ from Factors.smooth_v B X Y _,
      show V.rv _ t = _ from Factors.rational_v B P Q m hm _]
    abel
  have hz : ∀ t : ℚ, coeffEval (2*d) zx (q*(t:ℝ)) - coeffEval (2*d) zy (p*(t:ℝ)) =
      V.rwz (m^2) t + U.w t + B.apply (U.v t) (vectorEval (2*d) vy (p*(t:ℝ))) +
      B.apply (U.v t + vectorEval (2*d) vy (p*(t:ℝ))) (V.rv (m^2) t) := by
    intro t
    obtain ⟨u,a,_,hy,hz,hw⟩ := h t
    rw [hz,hw,hy,show U.v t = _ from Factors.smooth_v B X Y _,
      show U.w t = _ from Factors.smooth_w B X Y _,
      show V.rv _ t = _ from Factors.rational_v B P Q m hm _,
      show V.rwz _ t = _ from Factors.rational_w B P Q m hm _]
    exact central_identity B _ _ _ _ _ _ _ _ _ _
  have hv := vector_cont p (2*d) vy
  have hu := v_cont U
  have h₁ := Rat.denseRange_cast.equalizer (vector_cont q (2*d) vx)
    ((hu.add hv).add (rv_cont V (m^2))) (funext hr)
  have h₂ := Rat.denseRange_cast.equalizer
    ((coeff_cont q (2*d) zx).sub (coeff_cont p (2*d) zy))
    ((((rwz_cont V (m^2)).add U.z.continuous).add (bracket_cont B hu hv)).add
      (bracket_cont B (hu.add hv) (rv_cont V (m^2)))) (funext hz)
  refine ⟨fun n i => (V.u i).coeff n,V.z.coeff,⟨U.u,U.z,U.hu,U.hz,
    fun t ht => (hS t ht).1,fun t ht => (hS t ht).2,?_,?_⟩⟩
  · intro t
    rw [← V.rv_eq]
    exact congrFun h₁ t
  · intro t
    rw [← V.rv_eq,← V.rwz_eq]
    exact congrFun h₂ t

end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.Window
/-! # Bounds on a shifted cofactor window -/

noncomputable section

noncomputable section

open Real Finset
open ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.Subdirect

variable {r Q H K : ℝ} {s d b m q u h : ℕ}

/-- The comparison center is less than one cofactor length from the
    origin used in the factorization. -/
theorem shifted_near (hQ : 0 < Q) (hq : Q ≤ q) (hb : u ≤ q*b) (hb' : q*b < u+h)
    {t : ℝ} (ht : |t-(u:ℝ)/q| ≤ (h:ℝ)/Q) :
    |t-b| ≤ 2*((h:ℝ)/Q) := by
  have hq' := hQ.trans_le hq
  have h₁ : (u:ℝ)/q ≤ b := (div_le_iff₀ hq').mpr (by rw [mul_comm]; exact_mod_cast hb)
  have h₂ : (b:ℝ) ≤ (u:ℝ)/q + h/q := by
    rw [← add_div, le_div_iff₀ hq',mul_comm]
    exact_mod_cast hb'.le
  have h₃ := div_le_div_of_nonneg_left (Nat.cast_nonneg h) hQ hq
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩

theorem shifted_value_bound {v : ℕ → ℝ} (_hH : 0 < H) (hK : 0 ≤ K)
    (hv : ∀ n, |v n| * H^n ≤ K) {z : ℝ} (hz : |z| ≤ 2*H) :
    |coeffEval s v z| ≤ ((s:ℝ)+1) * (K * 2^s) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (s+1), K * 2^s := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul, abs_pow]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz n)
        (abs_nonneg _)).trans ?_
      rw [mul_pow,mul_comm ((2:ℝ)^n),← mul_assoc]
      exact mul_le_mul (hv n) (pow_le_pow_right₀ (by norm_num)
        (Nat.le_of_lt_succ (mem_range.mp hn))) (by positivity) hK
    _ = _ := by simp

def slowCost (d : ℕ) (r : ℝ) := (d:ℝ) * (exp r * exp ((r+2)^106))
def windowCost (s d : ℕ) (r : ℝ) :=
  ((s:ℝ)+1) * (slowCost d r * 2^s)

theorem slowCost_nonneg (d : ℕ) (r : ℝ) : 0 ≤ slowCost d r := by
  unfold slowCost
  positivity

theorem windowCost_nonneg (s d : ℕ) (r : ℝ) : 0 ≤ windowCost s d r := by
  unfold windowCost slowCost
  positivity

def cap (r : ℝ) (a : ℕ) := exp ((r+2)^a)

theorem cap_mono (hr : 0 ≤ r) {a c : ℕ} (hac : a ≤ c) : cap r a ≤ cap r c :=
  exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) hac)

theorem cap_small (hr : 0 ≤ r) {a : ℕ} (ha : 1 ≤ a) : exp r ≤ cap r a :=
  exp_le_exp.mpr ((show r ≤ r+2 by linarith).trans (poly_ge hr ha))

theorem cap_two (hr : 0 ≤ r) (a : ℕ) : 2 ≤ cap r a :=
  (show (2:ℝ) ≤ (r+2)^a + 1 by
    linarith [one_le_pow₀ (show 1 ≤ r+2 by linarith) (n := a)]).trans (add_one_le_exp _)

theorem cap_mul (hr : 0 ≤ r) {a : ℕ} {x y : ℝ} (hy₀ : 0 ≤ y)
    (hx : x ≤ cap r a) (hy : y ≤ cap r a) : x*y ≤ cap r (a+1) := by
  apply (mul_le_mul hx hy hy₀ (exp_pos _).le).trans
  unfold cap
  rw [← exp_add,exp_le_exp,pow_succ]
  have ht : 0 ≤ (r+2)^a := by positivity
  nlinarith [mul_nonneg ht hr]

theorem cap_add (hr : 0 ≤ r) {a : ℕ} {x y : ℝ}
    (hx : x ≤ cap r a) (hy : y ≤ cap r a) : x+y ≤ cap r (a+1) :=
  (add_le_add hx hy).trans ((two_mul _).symm.le.trans
    (cap_mul hr (exp_pos _).le (cap_two hr a) le_rfl))

theorem window_bound (hr : 0 ≤ r) (hs : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r) :
    windowCost s d r ≤ cap r 110 := by
  have h := add_one_le_exp r
  have h₂ : (2:ℝ)^s ≤ exp r := by
    apply (pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ))
      (by linarith [add_one_le_exp (1:ℝ)] : (2:ℝ) ≤ exp 1) s).trans
    rw [← exp_nat_mul,mul_one]
    exact exp_le_exp.mpr hs
  have hw : slowCost d r ≤ cap r 108 :=
    cap_mul hr (by positivity : 0 ≤ exp r * exp ((r+2)^106))
      ((show (d:ℝ) ≤ exp r by linarith).trans (cap_small hr (by decide : 1 ≤ 107)))
      (cap_mul hr (exp_pos _).le (cap_small hr (by decide : 1 ≤ 106)) le_rfl)
  exact cap_mul hr (mul_nonneg (slowCost_nonneg _ _) (by positivity))
    ((show (s:ℝ)+1 ≤ exp r by linarith).trans (cap_small hr (by decide : 1 ≤ 109)))
    (cap_mul hr (by positivity) hw (h₂.trans (cap_small hr (by decide : 1 ≤ 108))))

theorem final_bound (hr : 0 ≤ r) (hs : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r)
    {k : ℕ} (hk : k ≤ d) :
    2*windowCost s d r + (Fintype.card (Fin k):ℝ)^2 * exp ((r+2)^101) *
      (windowCost s d r)^2 ≤ exp ((r+2)^120) := by
  have hK := window_bound hr hs hd
  have hk' : (Fintype.card (Fin k):ℝ) ≤ cap r 110 := by
    rw [Fintype.card_fin]
    have h₁ := (Nat.cast_le.mpr hk).trans hd
    exact (show (k:ℝ) ≤ exp r by linarith [add_one_le_exp r]).trans
      (cap_small hr (by decide))
  rw [pow_two,pow_two]
  have hx := cap_mul hr (windowCost_nonneg _ _ _) (cap_two hr _) hK
  have h₁ := cap_mul hr (by positivity) hk' hk'
  have h₂ := cap_mul hr (windowCost_nonneg _ _ _) hK hK
  have h₃ := cap_mul hr (exp_pos _).le h₁ (cap_mono hr (by decide : 101 ≤ 111))
  have h₄ := cap_mul hr (mul_nonneg (windowCost_nonneg _ _ _) (windowCost_nonneg _ _ _)) h₃
    (h₂.trans (cap_mono hr (by decide : 111 ≤ 112)))
  exact (cap_add hr (hx.trans (cap_mono hr (by decide : 111 ≤ 113))) h₄).trans
    (cap_mono hr (by decide : 114 ≤ 120))

theorem denom_bound (hr : 0 ≤ r) {D : ℕ}
    (hm : (m:ℝ) ≤ exp r) (hD : (D:ℝ) ≤ exp ((r+2)^109)) :
    (((m*D)^2 : ℕ):ℝ) ≤ exp ((r+2)^120) := by
  push_cast
  rw [pow_two]
  have ht := cap_mul hr (Nat.cast_nonneg D) (hm.trans
    (cap_small hr (by decide : 1 ≤ 109))) hD
  exact (cap_mul hr (by positivity) ht ht).trans (cap_mono hr (by decide : 111 ≤ 120))

end ArrayChowla.Subdirect
end
end
