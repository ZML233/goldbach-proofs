import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A012StepDrop
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A066CentralLift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A071PrimeTwist
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A072PrimeTwist

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.CentralLift.Group
/-! # Two-step multiplication in the comparison coordinates -/

noncomputable section
noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.CentralLift
variable {ι : Type*}

def vec (c : Hor ι) : ι → ℝ := fun i => c i

@[simp] lemma vec_add (a b : Hor ι) : vec (a+b) = vec a + vec b := by
  funext i
  simp [vec]

@[simp] lemma vec_sub (a b : Hor ι) : vec (a-b) = vec a - vec b := by
  funext i
  simp [vec]

@[simp] lemma vec_neg (a : Hor ι) : vec (-a) = -vec a := by
  funext i
  simp [vec]

variable [Fintype ι]
variable {B : Bracket ι} {a b c : Hor ι} {x y z e f : ι → ℝ} {u v w A D g j : ℝ}

def lattice (B : Bracket ι) (a b : Hor ι) : ℤ := ∑ j, (∑ i, B.M i j * a i) * b j

lemma lattice_real (B : Bracket ι) (a b : Hor ι) :
    (lattice B a b:ℝ) = B.apply (vec a) (vec b) := by
  simp [lattice,vec,Bracket.apply]

lemma negL (B : Bracket ι) (x y : ι → ℝ) : B.apply (-x) y = - B.apply x y := by
  simpa using B.smul_left (-1) x y

lemma negR (B : Bracket ι) (x y : ι → ℝ) : B.apply x (-y) = - B.apply x y := by
  simpa using B.smul_right (-1) x y

lemma subL (B : Bracket ι) (x y z : ι → ℝ) :
    B.apply (x-y) z = B.apply x z - B.apply y z := by
  simp only [sub_eq_add_neg,B.add_left,negL]

lemma subR (B : Bracket ι) (x y z : ι → ℝ) :
    B.apply x (y-z) = B.apply x y - B.apply x z := by
  simp only [sub_eq_add_neg,B.add_right,negR]

/-- The equality (x,u) = (e,g)(y,v)(a,A) pointwise. -/
structure Match (B : Bracket ι) (x y : ι → ℝ) (u v : ℝ) (a : Hor ι) (A : ℝ)
    (e : ι → ℝ) (g : ℝ) : Prop where
  horiz : x = e + y + vec a
  central : u-v = A + g + B.apply e y + B.apply (e+y) (vec a)

namespace Match

lemma reverse (h : Match B x y u v a A e g) : Match B y x v u (-a) (-A) (-e) (-g) := by
  constructor
  · rw [h.horiz,vec_neg]
    abel
  rw [h.horiz, vec_neg]
  simp only [B.add_left,B.add_right,negL,negR,B.self]
  have hh := h.central
  rw [B.add_left] at hh
  linarith

lemma chain (h : Match B x y u v a A e g) (k : Match B y z v w b D f j) :
    Match B x z u w (a+b) (A+D+lattice B b a) (e+f) (g+j+B.apply e f) := by
  constructor
  · rw [h.horiz,k.horiz,vec_add]
    abel
  have hh := h.central
  have hk := k.central
  rw [k.horiz] at hh
  simp only [lattice_real,vec_add,B.add_left,B.add_right] at hh hk ⊢
  linarith

lemma same (h : Match B x y u v a A e g) (k : Match B x y u v a D f j) :
    e = f ∧ A-D = j-g := by
  have he := add_right_cancel (add_right_cancel (h.horiz.symm.trans k.horiz))
  subst f
  exact ⟨rfl,by linarith [h.central,k.central]⟩

/-- The horizontal discrepancy enters through the commutator evaluated
at the source. Its remaining terms have bounded size or are integral. -/
lemma difference (h : Match B x y u v a A e g) (k : Match B x y u v b D f j) :
    2 * B.apply x (vec (a-b)) + (A-D+lattice B a b) = j-g+B.apply e f := by
  have hf : f = e + vec a - vec b := by
    have hxy := h.horiz.symm.trans k.horiz
    calc
      f = (f + y + vec b) - y - vec b := by abel
      _ = _ := by rw [← hxy]; abel
  have hh := h.central
  have hk := k.central
  rw [hf] at hk
  rw [h.horiz,hf]
  simp only [lattice_real,vec_sub,B.add_left,B.add_right,subL,subR,B.self] at hh hk ⊢
  rw [B.flip (vec a) y,B.flip (vec b) y] at hk
  linarith

end Match
end ArrayChowla.CentralLift
end
end

-- Chowla.CentralLift.Bound
/-! # Quantitative two-step composition on polynomially growing windows

Horizontal errors have weight one and central errors weight two. Thus
composition increases only the bound and keeps the growth exponent fixed.
-/

noncomputable section
noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.CentralLift

def blend (K C : ℝ) := 2*C + K*C^2

def bump (K C : ℝ) := blend K (C^3)

variable {K C M R S T : ℝ}

lemma blend_ge (hk : 0 ≤ K) (_hc : 0 ≤ C) : 2*C ≤ blend K C :=
  le_add_of_nonneg_right (by positivity)

lemma blend_mono (hk : 0 ≤ K) (hc : 0 ≤ C) (hle : C ≤ M) : blend K C ≤ blend K M := by
  unfold blend
  gcongr

lemma bump_ge (hk : 0 ≤ K) (hc : 1 ≤ C) : C ≤ bump K C := by
  have hc' := zero_le_one.trans hc
  have hh : C ≤ C^3 := by simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 3)
  exact hh.trans ((by linarith : C^3 ≤ 2*C^3).trans (blend_ge hk (by positivity)))

lemma bump_mono (hk : 0 ≤ K) (hc : 0 ≤ C) (hle : C ≤ M) : bump K C ≤ bump K M :=
  blend_mono hk (by positivity) (pow_le_pow_left₀ hc hle 3)

variable {ι : Type*}

structure Local (C R : ℝ) (e : ι → ℝ) (g : ℝ) : Prop where
  horiz : ∀ i, |e i| ≤ C*R
  central : |g| ≤ C*R^2

variable {e f : ι → ℝ} {g j : ℝ}

lemma Local.reverse (h : Local C R e g) : Local C R (-e) (-g) :=
  ⟨fun i => by simpa using h.horiz i,by simpa using h.central⟩

lemma Local.mono (h : Local C R e g) (hr : 0 ≤ R) (hle : C ≤ M) : Local M R e g :=
  ⟨fun i => (h.horiz i).trans (by gcongr),h.central.trans (by gcongr)⟩

lemma Local.resize (h : Local C S e g) (hc : 1 ≤ C)
    (hs : 0 ≤ S) (hr : 0 ≤ R) (hle : S ≤ C*R) : Local (C^3) R e g := by
  have hc' := zero_le_one.trans hc
  constructor
  · intro i
    exact (h.horiz i).trans ((mul_le_mul_of_nonneg_left hle hc').trans
      (by rw [← mul_assoc,← sq]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by decide : 2 ≤ 3)) hr))
  exact h.central.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hle 2) hc').trans
    (le_of_eq (by ring)))

variable [Fintype ι] {B : Bracket ι} {D : ℝ}

def cost (ι : Type*) [Fintype ι] (D : ℝ) := (Fintype.card ι:ℝ)^2 * D

lemma cost_nonneg (hD : 0 ≤ D) : 0 ≤ cost ι D := by unfold cost; positivity

lemma Local.chain (hB : B.Bounded D) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (h : Local C R e g) (k : Local C R f j) :
    Local (blend (cost ι D) C) R (e+f) (g+j+B.apply e f) := by
  have hh := hB.eval (mul_nonneg hc hr) h.horiz k.horiz
  constructor
  · intro i
    rw [Pi.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add (h.horiz i) (k.horiz i)).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (blend_ge (cost_nonneg hB.nonneg) hc) hr
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add h.central k.central)) hh).trans
  unfold blend cost
  exact le_of_eq (by ring)

structure Controlled (B : Bracket ι) (C R S : ℝ) (x y : ι → ℝ) (u v : ℝ)
    (a : Hor ι) (A : ℝ) : Prop where
  base : 1 ≤ C
  left : 1 ≤ R
  right : 1 ≤ S
  lr : S ≤ C*R
  rl : R ≤ C*S
  rep : ∃ e g, Match B x y u v a A e g ∧ Local C R e g ∧ Local C S e g

namespace Controlled
variable {x y z : ι → ℝ} {u v w A L : ℝ} {a b : Hor ι}

lemma mono (h : Controlled B C R S x y u v a A) (hle : C ≤ M) :
    Controlled B M R S x y u v a A := by
  have hr := zero_le_one.trans h.left
  have hs := zero_le_one.trans h.right
  obtain ⟨e,g,ha,hb,hc⟩ := h.rep
  exact ⟨h.base.trans hle,h.left,h.right,h.lr.trans (by gcongr),h.rl.trans (by gcongr),
    e,g,ha,hb.mono hr hle,hc.mono hs hle⟩

lemma reverse (h : Controlled B C R S x y u v a A) :
    Controlled B C S R y x v u (-a) (-A) := by
  obtain ⟨e,g,ha,hb,hc⟩ := h.rep
  exact ⟨h.base,h.right,h.left,h.rl,h.lr,-e,-g,ha.reverse,hc.reverse,hb.reverse⟩

lemma chain (hB : B.Bounded D) (h : Controlled B C R S x y u v a A)
    (k : Controlled B C S T y z v w b L) :
    Controlled B (bump (cost ι D) C) R T x z u w (a+b) (A+L+lattice B b a) := by
  have hc := zero_le_one.trans h.base
  have hr := zero_le_one.trans h.left
  have hs := zero_le_one.trans h.right
  have ht := zero_le_one.trans k.right
  have hk : 0 ≤ cost ι D := cost_nonneg hB.nonneg
  have hpow : C^2 ≤ C^3 := pow_le_pow_right₀ h.base (by decide)
  have hle : C^2 ≤ bump (cost ι D) C := hpow.trans
    ((by linarith [pow_nonneg hc 3] : C^3 ≤ 2*C^3).trans (blend_ge hk (by positivity)))
  have h₁ : C ≤ C^3 := by simpa using pow_le_pow_right₀ h.base (by decide : 1 ≤ 3)
  obtain ⟨e,g,he,her,hes⟩ := h.rep
  obtain ⟨f,j,hf,hfs,hft⟩ := k.rep
  refine ⟨h.base.trans (bump_ge hk h.base),h.left,k.right,?_,?_,
    _,_,he.chain hf,Local.chain hB (by positivity) hr (her.mono hr h₁)
      (hfs.resize h.base hs hr h.lr),
    Local.chain hB (by positivity) ht (hes.resize h.base hs ht k.rl) (hft.mono ht h₁)⟩
  · apply k.lr.trans
    apply (mul_le_mul_of_nonneg_left h.lr hc).trans
    rw [← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right hle hr
  apply h.rl.trans
  apply (mul_le_mul_of_nonneg_left k.rl hc).trans
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right hle ht

lemma same (h : Controlled B C R S x y u v a A)
    (k : Controlled B C R S x y u v a L) :
    |A-L| ≤ 2*C*R^2 := by
  obtain ⟨e,g,he,her,_⟩ := h.rep
  obtain ⟨f,j,hf,hfr,_⟩ := k.rep
  rw [(he.same hf).2,mul_assoc,two_mul]
  exact (abs_sub _ _).trans (add_le_add hfr.central her.central)

lemma difference (hB : B.Bounded D) (h : Controlled B C R S x y u v a A)
    (k : Controlled B C R S x y u v b L) {Z : ℝ} (hle : R ≤ Z) :
    (∀ i, |vec (a-b) i| ≤ 2*C*Z) ∧
    |2 * B.apply x (vec (a-b)) + (A-L+lattice B a b)| ≤ blend (cost ι D) C*Z^2 := by
  have hc := zero_le_one.trans h.base
  have hr := zero_le_one.trans h.left
  obtain ⟨e,g,he,her,_⟩ := h.rep
  obtain ⟨f,j,hf,hfr,_⟩ := k.rep
  constructor
  · have hv : vec (a-b) = f-e := by
      rw [vec_sub]
      have heq := he.horiz.symm.trans hf.horiz
      calc
        _ = ((e + y + vec a) - y - e) - vec b := by abel
        _ = _ := by rw [heq]; abel
    intro i
    rw [hv,Pi.sub_apply]
    refine (abs_sub _ _).trans ((add_le_add (hfr.horiz i) (her.horiz i)).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [he.difference hf]
  apply (abs_add_le _ _).trans
  exact (add_le_add ((abs_sub _ _).trans (add_le_add hfr.central her.central))
    (hB.eval (mul_nonneg hc hr) her.horiz hfr.horiz)).trans
    ((le_of_eq (by unfold blend cost; ring :
      C*R^2 + C*R^2 + (Fintype.card ι:ℝ)^2 * D * (C*R)^2 =
        blend (cost ι D) C * R^2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hle 2)
        ((by positivity : 0 ≤ 2*C).trans (blend_ge (cost_nonneg hB.nonneg) hc))))

end Controlled
end ArrayChowla.CentralLift
end
end

-- Chowla.CentralLift.Charts
/-! # Fixed horizontal and central coordinates -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.CentralLift

variable {α ι : Type*} [Fintype ι]

lemma eval_add (d : ℕ) (A B : Coeff) (t : ℝ) :
    rightEval d (A+B) t = rightEval d A t + rightEval d B t := by
  simp [rightEval,coeffEval,add_mul,sum_add_distrib]

lemma eval_neg (d : ℕ) (A : Coeff) (t : ℝ) :
    rightEval d (-A) t = -rightEval d A t := by
  simp [rightEval,coeffEval]

lemma eval_shift (d a : ℕ) (A : Coeff) (t : ℝ) :
    rightEval d (shift a A) t = rightEval d A (a*t) := by
  simp only [rightEval,coeffEval,shift,Int.cast_mul,Int.cast_pow,Int.cast_natCast,mul_pow]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Coordinates before the central corrections. The parameter H in the
auxiliary frame is unused. The physical window has radius h. -/
structure Charts (α ι : Type*) [Fintype ι] where
  pos : Frame α
  h : ℝ
  hpos : 0 < h
  B : Bracket ι
  D : ℝ
  hB : B.Bounded D
  v : α → ℕ → ι → ℝ
  z : α → ℕ → ℝ

namespace Charts
variable (G : Charts α ι)

abbrev d := G.pos.d
abbrev n := G.d + 1
abbrev X := G.pos.X
abbrev Q := G.pos.Q
abbrev P := G.pos.P
abbrev K := cost ι G.D

lemma kpos : 0 ≤ G.K := cost_nonneg G.hB.nonneg

def weight (x : α) (t : ℝ) := (1 + |t/G.h - G.X x|)^G.n

lemma weight_ge (x : α) (t : ℝ) : 1 ≤ G.weight x t :=
  one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))

lemma weight_center (x : α) : G.weight x (G.h * G.X x) = 1 := by
  simp [weight,mul_div_cancel_left₀ _ G.hpos.ne']

def jump (C : ℝ) := bump G.K (max 1 C)
def radius (C : ℝ) := G.jump (G.jump C)
def grow (C : ℝ) := 2*G.radius C

lemma jump_ge (C : ℝ) : max 1 C ≤ G.jump C := bump_ge G.kpos (le_max_left _ _)
lemma jump_large (C : ℝ) : C ≤ G.jump C := (le_max_right _ _).trans (G.jump_ge C)
lemma jump_mono : Monotone G.jump := fun _ _ h =>
  bump_mono G.kpos (zero_le_one.trans (le_max_left _ _)) (max_le_max_left _ h)
lemma radius_ge (C : ℝ) : 1 ≤ G.radius C := (le_max_left _ _).trans (G.jump_ge _)
lemma radius_large (C : ℝ) : C ≤ G.radius C := (G.jump_large C).trans (G.jump_large _)
lemma radius_mono : Monotone G.radius := G.jump_mono.comp G.jump_mono
lemma grow_ge (C : ℝ) : G.radius C ≤ G.grow C := by unfold grow; linarith [G.radius_ge C]
lemma grow_mono : Monotone G.grow := fun _ _ h =>
  mul_le_mul_of_nonneg_left (G.radius_mono h) (by norm_num)

/-- A composed right polynomial may have acquired an integral constant
through the alternating product of two horizontal right translations. -/
def Compare (C : ℝ) (x y : α) (a b : ℕ) (c : Hor ι) (A : Coeff) : Prop :=
  ∃ k : ℤ, ∀ t : ℝ, Controlled G.B C (G.weight x (a*t)) (G.weight y (b*t))
    (vectorEval G.d (G.v x) (a*t)) (vectorEval G.d (G.v y) (b*t))
    (coeffEval G.d (G.z x) (a*t)) (coeffEval G.d (G.z y) (b*t))
    c (rightEval G.d A t + k)

namespace Compare
variable {G} {C M : ℝ} {x y z : α} {a b r : ℕ} {c e : Hor ι} {A L : Coeff}

lemma mono (h : G.Compare C x y a b c A) (hle : C ≤ M) : G.Compare M x y a b c A := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun t => (hk t).mono hle⟩

lemma reverse (h : G.Compare C x y a b c A) : G.Compare C y x b a (-c) (-A) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨-k,fun t => ?_⟩
  simpa only [eval_neg,Int.cast_neg,neg_add] using (hk t).reverse

lemma dilate (h : G.Compare C x y a b c A) (r : ℕ) :
    G.Compare C x y (a*r) (b*r) c (shift r A) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun t => ?_⟩
  simpa only [eval_shift,Nat.cast_mul,mul_assoc] using hk (r*t)

lemma chain (h : G.Compare C x y a b c A) (k : G.Compare C y z b r e L) :
    G.Compare (G.jump C) x z a r (c+e) (A+L) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨i+j+lattice G.B e c,fun t => ?_⟩
  have h' := Controlled.chain G.hB ((hi t).mono (le_max_right 1 C))
    ((hj t).mono (le_max_right 1 C))
  rw [eval_add,Int.cast_add,Int.cast_add,
    show rightEval G.d A t + rightEval G.d L t +
        (i + (j:ℝ) + lattice G.B e c) =
      rightEval G.d A t + i + (rightEval G.d L t + j) + lattice G.B e c by ring]
  exact h'

end Compare
end Charts

def digits (C : ℝ) := ⌈C+1⌉₊
def paletteSize (ι : Type*) [Fintype ι] (C : ℝ) := (2 * digits C + 1)^Fintype.card ι

def box (C : ℝ) (v : ι → ℝ) : Finset (Hor ι) := by
  classical
  exact Fintype.piFinset fun i => Icc (⌊v i⌋ - digits C) (⌊v i⌋ + digits C)

lemma box_card (C : ℝ) (v : ι → ℝ) : (box C v).card = paletteSize ι C := by
  classical
  have hi (i : ι) :
      (Icc (⌊v i⌋ - digits C) (⌊v i⌋ + digits C)).card = 2*digits C + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [box,Fintype.card_piFinset,hi,prod_const,card_univ,paletteSize]

lemma palette_mono {C R : ℝ} (h : C ≤ R) : paletteSize ι C ≤ paletteSize ι R := by
  unfold paletteSize
  have hd : digits C ≤ digits R := Nat.ceil_mono (by linarith)
  gcongr

lemma mem_box {C : ℝ} {v : ι → ℝ} {c : Hor ι} (h : ∀ i, |v i - c i| ≤ C) : c ∈ box C v := by
  classical
  apply Fintype.mem_piFinset.mpr
  intro i
  have hh := abs_le.mp (h i)
  have hs : C+1 ≤ (digits C:ℝ) := Nat.le_ceil _
  have hi := Int.floor_le (v i)
  have hj := Int.lt_floor_add_one (v i)
  apply mem_Icc.mpr
  constructor
  · exact_mod_cast (show (⌊v i⌋:ℝ) - digits C ≤ c i by linarith)
  exact_mod_cast (show (c i:ℝ) ≤ (⌊v i⌋:ℝ) + digits C by linarith)

namespace Charts
variable (G : Charts α ι)

def Comp (C : ℝ) (u v : Pt α) (c : Hor ι) (A : Coeff) : Prop :=
  |G.pos.loc u - G.pos.loc v| ≤ C*G.Q ∧ Degree G.d A ∧
    G.Compare C u.1 v.1 v.2 u.2 c A

def Branch (C : ℝ) (u v : Pt α) (a : ℕ) (c : Hor ι) (A : Coeff) : Prop :=
  u.2 ∈ G.P ∧ v.2 ∈ G.P ∧ a ∈ G.P ∧ Degree G.d A ∧
    G.Compare (G.radius C) u.1 v.1 (v.2*a) (u.2*a) c A

def offset (u v : Pt α) :=
  vectorEval G.d (G.v u.1) (G.h * G.X u.1) -
    vectorEval G.d (G.v v.1) (u.2 * (G.h * G.X u.1 / v.2))

variable {G} {u v : Pt α} {C : ℝ} {a : ℕ} {c : Hor ι} {A : Coeff}

lemma Branch.test (h : G.Branch C u v a c A) :
    ∃ k : ℤ, ∀ t : ℝ, Controlled G.B (G.radius C)
      (G.weight u.1 (v.2*t)) (G.weight v.1 (u.2*t))
      (vectorEval G.d (G.v u.1) (v.2*t)) (vectorEval G.d (G.v v.1) (u.2*t))
      (coeffEval G.d (G.z u.1) (v.2*t)) (coeffEval G.d (G.z v.1) (u.2*t))
      c (rightEval G.d A (t/a) + k) := by
  obtain ⟨_,_,ha,_,k,hk⟩ := h
  have ha' : (a:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos.prime _ ha).ne_zero
  refine ⟨k,fun t => ?_⟩
  simpa only [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ ha'] using hk (t/a)

lemma Branch.color (h : G.Branch C u v a c A) : c ∈ box (G.radius C) (G.offset u v) := by
  have hp : (v.2:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.pos.prime _ h.2.1).ne_zero
  obtain ⟨k,hk⟩ := h.test
  have hw := hk (G.h * G.X u.1 / v.2)
  rw [mul_div_cancel₀ _ hp,G.weight_center] at hw
  obtain ⟨e,g,he,hb,_⟩ := hw.rep
  apply mem_box
  intro i
  have hh := congrFun he.horiz i
  unfold offset
  simp only [Pi.add_apply,Pi.sub_apply,vec] at hh ⊢
  rw [hh,add_sub_right_comm,add_sub_cancel_right,add_sub_cancel_right]
  simpa using hb.horiz i

end Charts

section
variable {A B : Coeff} {d : ℕ}

lemma Degree.shifted (h : Degree d A) (a : ℕ) : Degree d (shift a A) := by
  intro i hi
  simp [shift,h i hi]

lemma Degree.neg (h : Degree d A) : Degree d (-A) := by
  intro i hi
  simp [h i hi]

lemma Degree.add (h : Degree d A) (k : Degree d B) : Degree d (A+B) := by
  intro i hi
  simp [h i hi,k i hi]

lemma Degree.sub (h : Degree d A) (k : Degree d B) : Degree d (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

namespace Charts.Comp
variable {G : Charts α ι}
    {u v w : Pt α} {C M : ℝ} {c e f : Hor ι}

lemma mono (h : G.Comp C u v c A) (hle : C ≤ M) : G.Comp M u v c A :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hle G.pos.Qpos.le),h.2.1,h.2.2.mono hle⟩

lemma reverse (h : G.Comp C u v c A) : G.Comp C v u (-c) (-A) :=
  ⟨(abs_sub_comm _ _).le.trans h.1,h.2.1.neg,h.2.2.reverse⟩

lemma two (hu : u.2 ∈ G.P) (hv : v.2 ∈ G.P) (hw : w.2 ∈ G.P)
    (h : G.Comp C u w c A) (k : G.Comp C v w e B) :
    G.Branch C u v w.2 (c-e) (shift v.2 A - shift u.2 B) := by
  refine ⟨hu,hv,hw,(h.2.1.shifted _).sub (k.2.1.shifted _),?_⟩
  have h₁ := h.2.2.dilate v.2
  have h₂ := (k.2.2.dilate u.2).reverse
  rw [Nat.mul_comm w.2 v.2] at h₁
  rw [Nat.mul_comm v.2 u.2,Nat.mul_comm w.2 u.2] at h₂
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact (h₁.chain h₂).mono (G.jump_large _)

lemma three {x x' y y' : α} {p q r s : ℕ} {D : Coeff}
    (hp : p ∈ G.P) (_hq : q ∈ G.P) (hr : r ∈ G.P) (hs : s ∈ G.P)
    (h : G.Comp C (x,p) (y,q) c D) (k : G.Comp C (x',p) (y',q) e B)
    (l : G.Comp C (x,r) (x',s) f A) :
    G.Branch C (y,r) (y',s) p (f-c+e) (shift q A - shift s D + shift r B) := by
  refine ⟨hr,hs,hp,((l.2.1.shifted _).sub (h.2.1.shifted _)).add (k.2.1.shifted _),?_⟩
  have h₁ := (h.2.2.dilate s).reverse
  have h₂ := l.2.2.dilate q
  have h₃ := k.2.2.dilate r
  dsimp only at h₁ h₂ h₃
  rw [Nat.mul_comm p s,Nat.mul_comm q s] at h₁
  rw [Nat.mul_comm q r,Nat.mul_comm p r] at h₃
  rw [sub_eq_neg_add,sub_eq_neg_add]
  exact (h₁.chain h₂).chain (h₃.mono (G.jump_large _))

end Charts.Comp
end
end ArrayChowla.CentralLift
end
end

-- Chowla.Lift.Series
/-! # Converting finite coefficient arrays to polynomials -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open ArrayChowla.PrimeTwist.Spectrum

def series (d : ℕ) (v : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (d+1), C (v j) * X^j

variable {d i : ℕ} {v w : ℕ → ℝ}

theorem series_degree (d : ℕ) (v : ℕ → ℝ) : (series d v).natDegree ≤ d := by
  exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))

theorem series_eval (d : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    (series d v).eval t = coeffEval d v t := by simp [series,coeffEval,eval_finsetSum]

theorem series_coeff (hi : i ≤ d) (v : ℕ → ℝ) : (series d v).coeff i = v i := by
  rw [series,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
  · simp [coeff_C_mul]
  intro j _ hj
  simp [coeff_C_mul, coeff_X_pow, hj.symm]

theorem series_coeff_all (d : ℕ) (v : ℕ → ℝ) (i : ℕ) :
    (series d v).coeff i = if i ≤ d then v i else 0 := by
  split
  · exact series_coeff ‹_› _
  exact coeff_eq_zero_of_natDegree_lt ((series_degree _ _).trans_lt (by omega))

theorem series_of_coeff {p : ℝ[X]} (hp : p.natDegree ≤ d) : series d p.coeff = p := by
  ext i
  rw [series_coeff_all]
  split
  · rfl
  exact (coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))).symm

theorem eval_of_coeff {p : ℝ[X]} (hp : p.natDegree ≤ d) (t : ℝ) :
    coeffEval d p.coeff t = p.eval t := by rw [← series_eval,series_of_coeff hp]

theorem compare_integer {a b : ℕ} {c R K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (v w : ℕ → ℤ) (d : ℕ)
    (h : ∀ t : ℝ, |t-c| ≤ R →
      |coeffEval d (fun i => v i) (t/a) - coeffEval d (fun i => w i) (t/b)| ≤ K)
    (hr : ((a:ℝ)*b) * max 1 (interpolation d * K) < R) (hi : 0 < i) (hid : i ≤ d) :
    (v i : ℝ) * b^i = (w i : ℝ) * a^i := by
  let p := (series d (fun i => v i)).comp (C (a:ℝ)⁻¹ * X) -
    (series d (fun i => w i)).comp (C (b:ℝ)⁻¹ * X)
  have hp : p.natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le
    ((dilation_degree _ _).trans (series_degree _ _))
    ((dilation_degree _ _).trans (series_degree _ _)))
  have he (j) (hj : j ≤ d) :
      p.coeff j * ((a:ℝ)*b)^j = (v j:ℝ)*b^j - (w j:ℝ)*a^j := by
    rw [show p = _ from rfl,coeff_sub,comp_C_mul_X_coeff,comp_C_mul_X_coeff,
      series_coeff hj,series_coeff hj,inv_pow,inv_pow,mul_pow]
    field_simp
  have hv (t : ℝ) (ht : |t-c| ≤ R) : |p.eval t| ≤ K := by
    simp only [p,eval_sub,eval_comp,eval_mul,eval_X,eval_C,series_eval]
    simpa only [div_eq_inv_mul] using h t ht
  have hc : ∀ j, 0 < j → j ≤ d → ∃ z : ℤ, p.coeff j * ((a:ℝ)*b)^j = z := by
    intro j _ hj
    rw [he j hj]
    exact ⟨v j*b^j - w j*a^j,by push_cast; rfl⟩
  have h0 := pos_coeff_zero hp (by positivity : 0 < (a:ℝ)*b) hc hv hr hi
  rw [← sub_eq_zero,← he i hid,h0,zero_mul]

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.CentralLift.Rigidity
/-! # Interpolation on physical windows and division of branch coefficients -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.CentralLift

variable {A B : Coeff} {a b d : ℕ}

def plusConst (A : Coeff) (k : ℤ) : Coeff := A + (fun i => if i = 0 then k else 0)

lemma plusConst_eval (d : ℕ) (A : Coeff) (k : ℤ) (t : ℝ) :
    rightEval d (plusConst A k) t = rightEval d A t + k := by
  rw [plusConst,eval_add]
  simp [rightEval,coeffEval]

lemma compare_scaled {k l : ℤ} {C R H : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t : ℝ, |t-C| ≤ R →
      |(rightEval d A (t/a)+k) - (rightEval d B (t/b)+l)| ≤ H)
    (hw : ((a:ℝ)*b) * max 1 (Poly.interpolation d * H) < R) :
    ∀ i : ℕ, 0 < i → i ≤ d → A i * (b:ℤ)^i = B i * (a:ℤ)^i := by
  intro i hi hd
  have hh := Poly.compare_integer (i := i) (c := C) ha hb
    (plusConst A k) (plusConst B l) d
    (by simpa only [rightEval] using
      (show ∀ t : ℝ, |t-C| ≤ R →
        |rightEval d (plusConst A k) (t/a) - rightEval d (plusConst B l) (t/b)| ≤ H by
        simpa only [plusConst_eval] using h)) hw hi hd
  simp only [plusConst,Pi.add_apply,ite_eq_right hi.ne',add_zero] at hh
  exact_mod_cast hh

lemma descend_pair (hcop : Nat.Coprime a b) (hA : Degree d A) (hB : Degree d B)
    (h : ∀ i : ℕ, 0 < i → i ≤ d → A i * (b:ℤ)^i = B i * (a:ℤ)^i) :
    ∃ D : Coeff, Degree d D ∧ A = shift a D ∧
      ∀ i : ℕ, 0 < i → i ≤ d → A i = (a:ℤ)^i * D i ∧ B i = (b:ℤ)^i * D i := by
  let U (i : ℕ) := (a^i).gcdA (b^i)
  let V (i : ℕ) := (a^i).gcdB (b^i)
  let D : Coeff := fun i => if i = 0 then A i else U i * A i + V i * B i
  have hD : Degree d D := by
    intro i hi
    simp [D,hA i hi,hB i hi]
  have he (i : ℕ) (hi : 0 < i) (hd : i ≤ d) :
      A i = (a:ℤ)^i * D i ∧ B i = (b:ℤ)^i * D i := by
    have hbez : (a:ℤ)^i * U i + (b:ℤ)^i * V i = 1 := by
      rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
        (hcop.pow i i).gcd_eq_one, Int.natCast_one]
    simp only [D,ite_eq_right hi.ne']
    constructor
    · linear_combination V i * h i hi hd - A i * hbez
    linear_combination -U i * h i hi hd - B i * hbez
  refine ⟨D,hD,?_,he⟩
  funext i
  by_cases hi : i = 0
  · simp [shift,D,hi]
  by_cases hd : i ≤ d
  · exact (he i (Nat.pos_of_ne_zero hi) hd).1
  rw [hA i (lt_of_not_ge hd),hD.shifted a i (lt_of_not_ge hd)]

lemma eval_unshift (ha : 0 < a) (A : Coeff) (t : ℝ) :
    rightEval d (shift a A) (t/a) = rightEval d A t := by
  rw [eval_shift,mul_div_cancel₀ _ (show (a:ℝ) ≠ 0 by positivity)]

/-- Truncation above d does not change the evaluation used on an edge. -/
def truncate (d : ℕ) (A : Coeff) : Coeff := fun i => if i ≤ d then A i else 0

lemma degree_truncate (d : ℕ) (A : Coeff) : Degree d (truncate d A) :=
  fun _ hi => ite_eq_right (not_le.mpr hi)

lemma eval_truncate (d : ℕ) (A : Coeff) (t : ℝ) :
    rightEval d (truncate d A) t = rightEval d A t := by
  unfold rightEval coeffEval
  refine sum_congr rfl fun i hi => ?_
  simp only [truncate,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma descend_pair_all (ha : 0 < a) (hcop : Nat.Coprime a b)
    (h : ∀ i : ℕ, 0 < i → i ≤ d → A i * (b:ℤ)^i = B i * (a:ℤ)^i) :
    ∃ D : Coeff, ∀ t : ℝ, rightEval d A (t/a) = rightEval d D t := by
  have he (i : ℕ) (hi : 0 < i) (hd : i ≤ d) :
      truncate d A i * (b:ℤ)^i = truncate d B i * (a:ℤ)^i := by
    simpa only [truncate,ite_eq_left hd] using h i hi hd
  obtain ⟨D,_,hD,_⟩ := descend_pair hcop (degree_truncate d A) (degree_truncate d B) he
  exact ⟨D,fun t => by rw [← eval_truncate,hD,eval_unshift ha]⟩

namespace Charts
variable {α ι : Type*} [Fintype ι] {G : Charts α ι}
variable {x y : α} {c : Hor ι} {C : ℝ}

lemma weight_small (G : Charts α ι) {q : ℕ} {t : ℝ} (hq : 0 < q)
    (h : |t - G.h * G.X x / q| ≤ G.h / q) : G.weight x (q*t) ≤ 2^G.n := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hh := G.hpos
  have he : q*t/G.h - G.X x = (q/G.h) * (t - G.h*G.X x/q) := by field_simp
  unfold weight
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < (q:ℝ)/G.h)]
  apply pow_le_pow_left₀ (by positivity)
  have hl := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (q:ℝ)/G.h)
  rw [show (q:ℝ)/G.h * (G.h/q) = 1 by field_simp] at hl
  linarith

lemma Compare.location (h : G.Compare C x y a b c A) (ha : a ∈ G.P) :
    |G.pos.loc (x,b) - G.pos.loc (y,a)| ≤ (2*C)*G.Q := by
  obtain ⟨k,hk⟩ := h
  have hp : 0 < (a:ℝ) := by exact_mod_cast (G.pos.prime _ ha).pos
  have hh := G.hpos
  have hw := hk (G.h*G.X x/a)
  rw [mul_div_cancel₀ _ hp.ne',G.weight_center] at hw
  have hc := zero_le_one.trans hw.base
  have hr := hw.lr
  rw [mul_one] at hr
  let z := b*(G.h*G.X x/a)/G.h - G.X y
  have hz : |z| ≤ C := by
    apply le_trans _ hr
    change _ ≤ (1+|z|)^G.n
    exact (le_add_of_nonneg_left zero_le_one).trans
      (by simpa using pow_le_pow_right₀ (show 1 ≤ 1+|z| by simp) (show 1 ≤ G.n by unfold n; omega))
  change |(b:ℝ)*G.X x - a*G.X y| ≤ _
  rw [show (b:ℝ)*G.X x - a*G.X y = z*a by unfold z; field_simp,
    abs_mul,abs_of_pos hp]
  exact (mul_le_mul hz (G.pos.band _ ha).2 hp.le hc).trans (le_of_eq (by ring))

end Charts
end ArrayChowla.CentralLift
end
end

-- Chowla.CentralLift.Descent
/-! # Descent from two equally coloured branches -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.CentralLift.Charts

variable {α ι : Type*} [Fintype ι] {G : Charts α ι}
variable {u v : Pt α} {C L : ℝ} {a b : ℕ} {c : Hor ι} {A B : Coeff}

/-- The natural local interpolation test needs h large compared with Q³. -/
def Wide (G : Charts α ι) (L : ℝ) :=
  (2*G.Q)^2 * max 1 (Poly.interpolation G.d * (2*G.radius L*(2^G.n)^2)) < G.h / (2*G.Q)

lemma Wide.for_labels (h : G.Wide L) {q : ℕ} (ha : a ∈ G.P) (hb : b ∈ G.P) (hq : q ∈ G.P) :
    ((a:ℝ)*b) * max 1 (Poly.interpolation G.d * (2*G.radius L*(2^G.n)^2)) < G.h / q := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (G.pos.prime _ hq).pos
  have hle : (a:ℝ)*b ≤ (2*G.Q)^2 := by
    rw [sq]
    exact mul_le_mul (G.pos.band _ ha).2 (G.pos.band _ hb).2
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) G.pos.Qpos.le)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (zero_le_one.trans (le_max_left _ _)))
    (h.trans_le (div_le_div_of_nonneg_left G.hpos.le hq' (G.pos.band _ hq).2))

lemma Branch.descend (hw : G.Wide L) (hle : C ≤ L) (hne : a ≠ b)
    (h : G.Branch C u v a c A) (k : G.Branch C u v b c B) :
    ∃ D, G.Comp (G.grow C) u v c D ∧
      ∀ i : ℕ, 0 < i → i ≤ G.d → A i = (a:ℤ)^i * D i ∧ B i = (b:ℤ)^i * D i := by
  have ha := G.pos.prime _ h.2.2.1
  have hb := G.pos.prime _ k.2.2.1
  have hq := G.pos.prime _ h.2.1
  obtain ⟨i,hi⟩ := h.test
  obtain ⟨j,hj⟩ := k.test
  have he : ∀ t, |t-G.h*G.X u.1/v.2| ≤ G.h/v.2 →
      |(rightEval G.d A (t/a) + i) - (rightEval G.d B (t/b) + j)| ≤
        2*G.radius L*(2^G.n)^2 := by
    intro t ht
    have hl := G.weight_small hq.pos ht
    have hh := G.radius_mono hle
    have hn := zero_le_one.trans (G.radius_ge L)
    exact ((hi t).same (hj t)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hh (by norm_num))
      (pow_le_pow_left₀ (zero_le_one.trans (G.weight_ge _ _)) hl 2)
      (sq_nonneg _) (by positivity))
  have hm := compare_scaled ha.pos hb.pos he (hw.for_labels h.2.2.1 k.2.2.1 h.2.1)
  obtain ⟨D,hD,hA,heq⟩ := descend_pair ((Nat.coprime_primes ha hb).mpr hne)
    h.2.2.2.1 k.2.2.2.1 hm
  have hd : G.Compare (G.radius C) u.1 v.1 v.2 u.2 c D := by
    refine ⟨i,fun t => ?_⟩
    simpa only [hA,eval_unshift ha.pos] using hi t
  exact ⟨D,⟨hd.location h.2.1,hD,hd.mono (G.grow_ge C)⟩,heq⟩

/-- A concrete comparison geometry, with a finite palette chosen by
looking at the first endpoint of each ordered pair. -/
def geometry (G : Charts α ι) (C L : ℝ) (hC : 1/10 ≤ C) (hw : G.Wide L) :
    Geometry α ι where
  pos := G.pos
  base := C
  limit := L
  grow := G.grow
  base_ge := hC
  grows := fun {_} _ => (G.radius_large _).trans (G.grow_ge _)
  monotone := G.grow_mono
  Comp := G.Comp
  degree := fun {_ _ _ _ _} h => h.2.1
  location := fun {_ _ _ _ _} h => h.1
  extend := fun {_ _ _ _ _ _} h le => h.mono le
  reverse := fun {_ _ _ _ _} h => h.reverse
  Branch := G.Branch
  palette := fun R u v => box (G.radius R) (G.offset u v)
  J := paletteSize ι (G.radius L)
  J₀ := paletteSize ι (G.radius C)
  colors := fun {_ _ _ _ _ _} _ h => h.color
  color_cap := fun {_} h u v => (box_card _ _).le.trans (palette_mono (G.radius_mono h))
  initial_cap := fun _ _ => (box_card _ _).le
  two := fun {_ _ _ _ _ _ _ _} _ hu hv ha h k => Comp.two hu hv ha h k
  three := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ hp hq hr hs h k l =>
    Comp.three hp hq hr hs h k l
  descend := by
    intro R u v a b c A B hr ha hb hne h k
    obtain ⟨D,hD,he⟩ := Branch.descend hw hr hne h k
    exact ⟨c,D,hD,he⟩

end ArrayChowla.CentralLift.Charts

namespace ArrayChowla.CentralLift

variable {α ι : Type*} [Fintype ι]

def form (B : Bracket ι) (c : Hor ι) : Hor ι := fun i => 2 * ∑ j, B.M i j * c j

def linear (a : Hor ι) (x : ι → ℝ) := ∑ i, (a i:ℝ)*x i

lemma linear_form (B : Bracket ι) (c : Hor ι) (x : ι → ℝ) :
    linear (form B c) x = 2 * B.apply x (vec c) := by
  simp only [linear,form,Bracket.apply,vec,Int.cast_mul,Int.cast_sum,Int.cast_ofNat,
    mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

@[simp] lemma linear_zero (x : ι → ℝ) : linear 0 x = 0 := by simp [linear]

lemma form_bound {B : Bracket ι} {D R : ℝ} {c : Hor ι} (hB : B.Bounded D)
    (hc : ∀ i, |vec c i| ≤ R) : ∀ i, |(form B c i:ℝ)| ≤ 2*(Fintype.card ι:ℝ)*(D*R) := by
  intro i
  have hh : |∑ j, (B.M i j:ℝ) * (c j:ℝ)| ≤ (Fintype.card ι:ℝ)*(D*R) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have h := sum_le_sum (s := univ) fun j _ => show |(B.M i j:ℝ) * (c j:ℝ)| ≤ D*R by
      rw [abs_mul]
      exact mul_le_mul (hB i j) (hc j) (abs_nonneg _) hB.nonneg
    simpa using h
  simp only [form,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

namespace Charts
variable (G : Charts α ι)

def ceiling (L : ℝ) := G.jump (G.radius L)
def height (L : ℝ) := 2*(Fintype.card ι:ℝ)*(G.D*(2*G.ceiling L*2^G.n))
def accuracy (L : ℝ) := blend G.K (G.ceiling L)*(2^G.n)^2

def test (x : α) (a : Hor ι) (t : ℝ) := linear a (vectorEval G.d (G.v x) t)

/-- The numerical requirement for pairs of products of at most two labels. -/
def Long (L : ℝ) := (2*G.Q)^4 * max 1 (Poly.interpolation G.d * (2*G.accuracy L)) < G.h

lemma acc_nonneg (L : ℝ) : 0 ≤ G.accuracy L := by
  have hc : 0 ≤ G.ceiling L := zero_le_one.trans ((le_max_left _ _).trans (G.jump_ge _))
  have hk := G.kpos
  unfold accuracy blend
  positivity

lemma long_pair {L : ℝ} (h : G.Long L) {p q : ℕ} (hp : p ∈ G.P) (hq : q ∈ G.P) :
    ((p*q:ℕ):ℝ)*(p*q:ℕ) * max 1 (Poly.interpolation G.d * G.accuracy L) < G.h := by
  have h₁ : ((p*q:ℕ):ℝ) ≤ (2*G.Q)^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul (G.pos.band _ hp).2 (G.pos.band _ hq).2
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) G.pos.Qpos.le)
  apply lt_of_le_of_lt _ h
  rw [← sq,show (2*G.Q)^4 = ((2*G.Q)^2)^2 by ring]
  have ha := G.acc_nonneg L
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2)
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left (by linarith)
      (zero_le_one.trans (Poly.interpolation_ge _))))
    (zero_le_one.trans (le_max_left _ _)) (sq_nonneg _)

end Charts
end ArrayChowla.CentralLift
end
end

-- Chowla.CentralLift.Concrete
/-! # From a comparison on one physical window to the initial relation -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.CentralLift

variable {α ι : Type*} [Fintype ι]

/-- A uniform radius for the input comparisons. -/
def startCost (d : ℕ) (K : ℝ) :=
  max ((3:ℝ)^(d+1)) (windowCost d * K * (((d:ℝ)+1)*3)^d)

lemma startCost_ge (d : ℕ) (K : ℝ) : 1 ≤ startCost d K :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)).trans (le_max_left _ _)

lemma relative_location {p q X Y t Q : ℝ} (hQ : 0 < Q) (hp : Q ≤ p) (hq : q ≤ 2*Q)
    (hq' : 0 ≤ q) (h : |p*X-q*Y| ≤ Q/10) :
    1 + |q*t-X| ≤ 3 * (1+|p*t-Y|) := by
  have hp' := hQ.trans_le hp
  have hq'' : q/p ≤ 2 := (div_le_iff₀ hp').mpr (by linarith)
  have he : q*t-X = (q/p)*(p*t-Y) - (p*X-q*Y)/p := by field_simp; ring
  rw [he]
  have h₁ : |q/p * (p*t-Y)| ≤ 2 * |p*t-Y| := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hq' hp'.le)]
    exact mul_le_mul_of_nonneg_right hq'' (abs_nonneg _)
  have h₂ : |(p*X-q*Y)/p| ≤ 1 := by
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
    linarith
  linarith [abs_sub (q/p * (p*t-Y)) ((p*X-q*Y)/p),abs_nonneg (p*t-Y)]

lemma window_radius {h t x Q : ℝ} {q : ℕ} (hh : 0 < h) (hQ : 0 < Q) (hq : Q ≤ q) :
    |t - h*x/q| ≤ (1+|q*t/h-x|)*(h/Q) := by
  have hp := hQ.trans_le hq
  rw [show t-h*x/q = (q*t/h-x)*(h/q) by field_simp,abs_mul,abs_of_pos (by positivity : 0 < h/q)]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (div_le_div_of_nonneg_left hh.le hQ hq) (by positivity) (by positivity)

lemma start_bound {d : ℕ} {A K : ℝ} (_hk : 0 ≤ K) (ha : 1 ≤ A) :
    windowCost d * K * (((d:ℝ)+1)*(3*A))^d ≤ startCost d K * A^(d+1) := by
  rw [← mul_assoc ((d:ℝ)+1),mul_pow,← mul_assoc]
  exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha (Nat.le_succ _))
    (pow_nonneg (zero_le_one.trans ha) _) (zero_le_one.trans (startCost_ge d K))

omit [Fintype ι] in
lemma as_local {K T R : ℝ} {e : ι → ℝ} {g : ℝ} (hk : 0 ≤ K)
    (hr : 1 ≤ R) (hle : T ≤ R)
    (he : ∀ i, |e i| ≤ K*T) (hg : |g| ≤ K*T) : Local K R e g := by
  have hR : R ≤ R^2 := by simpa using pow_le_pow_right₀ hr (show 1 ≤ 2 by decide)
  exact ⟨fun i => (he i).trans (mul_le_mul_of_nonneg_left hle hk),
    hg.trans (mul_le_mul_of_nonneg_left (hle.trans hR) hk)⟩

namespace Charts
variable {G : Charts α ι} {x y : α} {p q : ℕ} {K : ℝ} {A : Coeff} {c : Hor ι}

abbrev Original (G : Charts α ι) (x y : α) (p q : ℕ) (K : ℝ) (c : Hor ι) (A : Coeff) :=
  PolynomialEdge G.B G.d (G.v x) (G.v y) (G.z x) (G.z y) p q c A K
    (G.h * G.X x / q) (G.h / G.Q)

def Input (G : Charts α ι) (K : ℝ) (E : Edges α) : Prop :=
  ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c A, Nonempty (G.Original x y p q K c A)

lemma compare_input (hK : 0 ≤ K) (hp : p ∈ G.P) (hq : q ∈ G.P)
    (hloc : |p*G.X x - q*G.X y| ≤ G.Q/10) (h : G.Original x y p q K c A) :
    G.Comp (startCost G.d K) (x,p) (y,q) c (truncate G.d A) := by
  have h0 := G.hpos
  have hQ := G.pos.Qpos
  have hC := startCost_ge G.d K
  have hC' := zero_le_one.trans hC
  have hp' := G.pos.band _ hp
  have hq' := G.pos.band _ hq
  refine ⟨hloc.trans ?_,degree_truncate _ _,0,?_⟩
  · apply le_trans _ (le_mul_of_one_le_left hQ.le hC)
    linarith
  intro t
  let a := 1+|q*t/G.h-G.X x|
  let b := 1+|p*t/G.h-G.X y|
  have ha : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have hb : 1 ≤ b := le_add_of_nonneg_right (abs_nonneg _)
  have hab : a ≤ 3*b := by
    simpa only [a,b,mul_div_assoc] using
      relative_location (t := t/G.h) hQ hp'.1 hq'.2 (Nat.cast_nonneg _) hloc
  have hba : b ≤ 3*a := by
    simpa only [a,b,mul_div_assoc] using
      relative_location (t := t/G.h) hQ hq'.1 hp'.2 (Nat.cast_nonneg _)
        ((abs_sub_comm _ _).le.trans hloc)
  let r := min a b
  have hr : 1 ≤ r := le_min ha hb
  have har : a ≤ 3*r := by
    rcases le_total a b with hl | hl
    · rw [show r = a from min_eq_left hl]
      linarith
    rwa [show r = b from min_eq_right hl]
  have ht := (window_radius (x := G.X x) (t := t) h0 hQ hq'.1).trans
    (mul_le_mul_of_nonneg_right har (by positivity : 0 ≤ G.h/G.Q))
  obtain ⟨e,g,he,hg,hx,hy⟩ := PolynomialEdge.enlarge h hK (by positivity) ht (by linarith) (start_bound hK hr)
  rw [eval_truncate,Int.cast_zero,add_zero]
  refine ⟨hC,G.weight_ge _ _,G.weight_ge _ _,?_,?_,e,g,⟨hx,hy⟩,?_,?_⟩
  · have hi := pow_le_pow_left₀ (zero_le_one.trans hb) hba G.n
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans ha) _))
  · have hi := pow_le_pow_left₀ (zero_le_one.trans ha) hab G.n
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans hb) _))
  · exact as_local hC' (G.weight_ge _ _) (pow_le_pow_left₀ (zero_le_one.trans hr)
      (min_le_left _ _) G.n) he hg
  exact as_local hC' (G.weight_ge _ _) (pow_le_pow_left₀ (zero_le_one.trans hr)
    (min_le_right _ _) G.n) he hg

end Charts
end ArrayChowla.CentralLift

/-! # Marked path uniqueness from horizontal exclusion -/

namespace ArrayChowla.CentralLift.Charts

variable {α ι : Type*} [Fintype ι] {G : Charts α ι} {C L : ℝ}
  {x y : α} {a b p q : ℕ} {c f : Hor ι} {A B : Coeff}

lemma Compare.anchor (h : G.Compare C x y a b c A) (ha : 0 < a) :
    ∃ k : ℤ, ∀ t : ℝ, Controlled G.B C (G.weight x t) (G.weight y (b*(t/a)))
      (vectorEval G.d (G.v x) t) (vectorEval G.d (G.v y) (b*(t/a)))
      (coeffEval G.d (G.z x) t) (coeffEval G.d (G.z y) (b*(t/a)))
      c (rightEval G.d A (t/a) + k) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun t => ?_⟩
  simpa only [mul_div_cancel₀ _ (show (a:ℝ) ≠ 0 by positivity)] using hk (t/a)

lemma Compare.discrepancy (ha : 0 < a)
    (h : G.Compare (G.ceiling L) x y a b c A)
    (k : G.Compare (G.ceiling L) x y a b f B) :
    (∀ i, |(form G.B (c-f) i:ℝ)| ≤ G.height L) ∧
    ∃ j : ℤ, ∀ t : ℝ, |t - G.h * G.X x| ≤ G.h →
      |G.test x (form G.B (c-f)) t +
        ((rightEval G.d A (t/a) + j) - rightEval G.d B (t/a))| ≤ G.accuracy L := by
  obtain ⟨m,hm⟩ := h.anchor ha
  obtain ⟨n,hn⟩ := k.anchor ha
  constructor
  · have hw : G.weight x (G.h*G.X x) ≤ 2^G.n := by
      rw [G.weight_center]
      exact one_le_pow₀ (by norm_num)
    exact form_bound G.hB ((hm _).difference G.hB (hn _) hw).1
  refine ⟨m-n+lattice G.B c f,?_⟩
  intro t ht
  have hw : G.weight x t ≤ 2^G.n := by
    simpa using G.weight_small (x := x) (q := 1) (t := t) one_pos (by simpa)
  have hh := ((hm t).difference G.hB (hn t) hw).2
  rw [test,linear_form,Int.cast_add,Int.cast_sub,accuracy,K]
  convert hh using 2
  ring

def Clean (G : Charts α ι) (L : ℝ) (bad : α → Finset ℕ) :=
  ∀ (x : α) (u : Hor ι), u ≠ 0 → (∀ i, |(u i:ℝ)| ≤ G.height L) →
    ∀ p ∈ G.P, ∀ q ∈ G.P, p ∉ bad x → q ∉ bad x →
      ∀ D : Coeff, ¬∀ t : ℝ, |t-G.h*G.X x| ≤ G.h →
        |G.test x u t - rightEval G.d D (t/(p*q:ℕ))| ≤ G.accuracy L

lemma Clean.unique {bad : α → Finset ℕ} (hc : G.Clean L bad) (hl : G.Long L)
    (hp : p ∈ G.P) (hq : q ∈ G.P) (hxp : p ∉ bad x) (hxq : q ∉ bad x)
    (h : G.Compare (G.ceiling L) x y (p*q) b c A)
    (k : G.Compare (G.ceiling L) x y (p*q) b f B) :
    ∀ i : ℕ, 0 < i → i ≤ G.d → A i = B i := by
  have ha : 0 < p*q := Nat.mul_pos (G.pos.prime _ hp).pos (G.pos.prime _ hq).pos
  obtain ⟨hform,j,hj⟩ := Compare.discrepancy ha h k
  have hf : form G.B (c-f) = 0 := by
    by_contra hne
    apply hc x _ hne hform p hp q hq hxp hxq (plusConst (B-A) (-j))
    intro t ht
    rw [plusConst_eval,sub_eq_add_neg B A,eval_add,eval_neg,Int.cast_neg]
    convert hj t ht using 2
    ring
  intro i hi hid
  have he (t : ℝ) (ht : |t-G.h*G.X x| ≤ G.h) :
      |(rightEval G.d A (t/(p*q:ℕ))+j) - (rightEval G.d B (t/(p*q:ℕ))+(0:ℤ))| ≤
        G.accuracy L := by
    simpa only [hf,test,linear_zero,zero_add,Int.cast_zero,add_zero] using hj t ht
  have heq := compare_scaled ha ha he (G.long_pair hl hp hq) i hi hid
  exact mul_right_cancel₀ (show ((p*q:ℕ):ℤ)^i ≠ 0 by positivity) heq

def levels (G : Charts α ι) (L : ℝ) : ℕ → ℝ
  | 0 => L
  | n+1 => G.jump (levels G L n)

lemma levels_mono (G : Charts α ι) (L : ℝ) : Monotone (G.levels L) :=
  monotone_nat_of_le_succ fun _ => G.jump_large _

def Path (G : Charts α ι) (L : ℝ) (n : ℕ) (x y : α) (a b : ℕ) (A : Coeff) : Prop :=
  1 ≤ n ∧ ∃ c, G.Compare (G.levels L n) x y a b c A

def separation {bad : α → Finset ℕ} (hC : 1/10 ≤ C) (hw : G.Wide L)
    (hc : G.Clean L bad) (hl : G.Long L) :
    Separation (G.geometry C L hC hw) where
  bad := bad
  Path := G.Path L
  one := by
    intro x y p q r c A hp hq hr h
    change G.Comp L (x,p) (y,q) c A at h
    exact ⟨le_rfl,c,(h.2.2.dilate r).mono (G.jump_large L)⟩
  append := by
    rintro n x y z a b d A B hn ⟨h₁,c,hc⟩ ⟨_,f,hf⟩
    exact ⟨Nat.succ_pos _,c+f,hc.chain (hf.mono (G.levels_mono L h₁))⟩
  unique := by
    rintro n x y p q b A B hn hp hq hxp hxq ⟨_,c,hc'⟩ ⟨_,f,hf⟩
    exact hc.unique hl hp hq hxp hxq
      (hc'.mono (G.levels_mono L (by decide : 1 ≤ 3))) (hf.mono (G.levels_mono L hn))

end ArrayChowla.CentralLift.Charts
end
end

-- Chowla.Forbidden.Single
/-! # Forbidden prime labels on one physical window -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Lift ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.Forbidden

variable {P : Finset ℕ} {U R K c : ℝ} {d : ℕ} {F : ℝ → ℝ}

private lemma positive_bound (hp : ∀ p ∈ P, Nat.Prime p)
    (hu : ∀ p ∈ P, (p:ℝ) ≤ U) (hU : 1 ≤ U)
    {p : ℕ} (h : p ∈ insert 1 P) : 0 < p ∧ (p:ℝ) ≤ U := by
  rcases mem_insert.mp h with rfl | h'
  · exact ⟨Nat.zero_lt_one,by simpa using hU⟩
  exact ⟨(hp _ h').pos, hu _ h'⟩

/-- Two approximations at coprime dilations yield an integral approximation
on the original interval, with no further loss in the approximation error. -/
lemma descend {A B : ℕ → ℤ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b)
    (hr : ((a:ℝ)*b) * max 1 (Poly.interpolation d * (2*K)) < R)
    (hA : ∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d A (t/a)| ≤ K)
    (hB : ∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d B (t/b)| ≤ K) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D t| ≤ K := by
  have he := CentralLift.compare_scaled (A := A) (B := B) (C := c) (k := 0) (l := 0)
    ha hb (by
      intro t ht
      simp only [Int.cast_zero,add_zero]
      rw [two_mul]
      exact (abs_sub_le _ (F t) _).trans (add_le_add
        (by rw [abs_sub_comm]; exact hA t ht) (hB t ht))) hr
  obtain ⟨D,hD⟩ := CentralLift.descend_pair_all ha hcop he
  exact ⟨D,fun t ht => by rw [← hD]; exact hA t ht⟩

/-- A common set of at most two forbidden labels suffices for all single
or double dilations, including repeated labels. -/
theorem single_unit (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (hx : ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2 ∧ 1 ∉ bad ∧
      ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ bad → q ∉ bad →
        ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D (t/(p*q:ℕ))| ≤ K := by
  let bad (a : ℕ) : Prop := ∃ A : ℕ → ℤ,
    ∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d A (t/a)| ≤ K
  have hd : ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, ∀ r ∈ insert 1 P, ∀ s ∈ insert 1 P,
      bad (p*q) → bad (r*s) → Nat.Coprime (p*q) (r*s) → False := by
    rintro p h₁ q h₂ r h₃ s h₄ ⟨A,hA⟩ ⟨B,hB⟩ hcop
    obtain ⟨h₁',hp'⟩ := positive_bound hp hu hU h₁
    obtain ⟨h₂',hq'⟩ := positive_bound hp hu hU h₂
    obtain ⟨h₃',hr'⟩ := positive_bound hp hu hU h₃
    obtain ⟨h₄',hs'⟩ := positive_bound hp hu hU h₄
    have hUU : ((p*q:ℕ):ℝ) * (r*s:ℕ) ≤ U^4 := by
      rw [Nat.cast_mul,Nat.cast_mul,show U^4 = U*U*(U*U) by ring]
      exact mul_le_mul (mul_le_mul hp' hq' (by positivity) (zero_le_one.trans hU))
        (mul_le_mul hr' hs' (by positivity) (zero_le_one.trans hU)) (by positivity) (by positivity)
    obtain ⟨D,hD⟩ := descend (Nat.mul_pos h₁' h₂') (Nat.mul_pos h₃' h₄') hcop
      ((mul_le_mul_of_nonneg_right hUU (zero_le_one.trans (le_max_left _ _))).trans_lt hr) hA hB
    exact hx D hD
  obtain ⟨B,hB,ho,he⟩ := hit hp bad hd
  exact ⟨B,hB,ho,fun p hp' q hq ha hb D hD => he p hp' q hq ha hb ⟨D,hD⟩⟩

theorem single (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (hx : ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2 ∧ ∀ p ∈ P, ∀ q ∈ P, p ∉ bad → q ∉ bad →
      ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |F t - rightEval d D (t/(p*q:ℕ))| ≤ K := by
  obtain ⟨B,hB,_,he⟩ := single_unit hp hu hU hr hx
  exact ⟨B,hB,fun p hp' q hq => he p (mem_insert_of_mem hp') q (mem_insert_of_mem hq)⟩

variable {ι : Type*} {f : ι → ℝ → ℝ}

theorem finite_unit (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι)
    (hx : ∀ i ∈ A, ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*A.card ∧ 1 ∉ bad ∧
      ∀ i ∈ A, ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ bad → q ∉ bad →
        ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D (t/(p*q:ℕ))| ≤ K :=
  combine A (fun i p q => ∀ D : ℕ → ℤ,
    ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D (t/(p*q:ℕ))| ≤ K)
    (fun i hi => single_unit hp hu hU hr (hx i hi))

theorem finite (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι)
    (hx : ∀ i ∈ A, ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*A.card ∧ ∀ i ∈ A, ∀ p ∈ P, ∀ q ∈ P,
      p ∉ bad → q ∉ bad →
        ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D (t/(p*q:ℕ))| ≤ K := by
  obtain ⟨B,hB,_,he⟩ := finite_unit hp hu hU hr A hx
  exact ⟨B,hB,fun i hi p hp' q hq =>
    he i hi p (mem_insert_of_mem hp') q (mem_insert_of_mem hq)⟩

theorem finite_one (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, (p:ℝ) ≤ U)
    (hU : 1 ≤ U) (hr : U^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι)
    (hx : ∀ i ∈ A, ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D t| ≤ K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*A.card ∧ ∀ i ∈ A, ∀ p ∈ P, p ∉ bad →
      ∀ D : ℕ → ℤ, ¬∀ t : ℝ, |t-c| ≤ R → |f i t - rightEval d D (t/p)| ≤ K := by
  obtain ⟨B,hB,ho,he⟩ := finite_unit hp hu hU hr A hx
  refine ⟨B,hB,fun i hi p hp' ha => ?_⟩
  simpa only [Nat.mul_one] using he i hi p (mem_insert_of_mem hp') 1 (mem_insert_self _ _) ha ho

end ArrayChowla.Forbidden
end
end

-- Chowla.Forbidden.Window
/-! # Cofactor windows and denominator clearing -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Lift ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.Forbidden

variable {P : Finset ℕ} {Q R K c : ℝ} {d : ℕ} {F : ℝ → ℝ}

/-- The denominator is common to all coefficients on this window. Error
is measured after clearing it. -/
def Approx (d : ℕ) (F : ℝ → ℝ) (c R K : ℝ) : Prop :=
  ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ K ∧
    ∀ t : ℝ, |t-c| ≤ R → |(m:ℝ)*F t - rightEval d D t| ≤ K

/-- The cofactor radius R/Q contains the full pullback of the original
interval under t ↦ p t, since each label p is at least Q. -/
def Cofactor (d : ℕ) (F : ℝ → ℝ) (c R K Q : ℝ) (p : ℕ) : Prop :=
  Approx d (fun t => F (p*t)) (c/p) (R/Q) K

lemma Approx.mono {K' : ℝ} (h : Approx d F c R K) (hle : K ≤ K') :
    Approx d F c R K' := by
  obtain ⟨D,m,hm,hk,h⟩ := h
  exact ⟨D,m,hm,hk.trans hle,fun t ht => (h t ht).trans hle⟩

lemma Approx.on_block {z h : ℕ} (a : Approx d F z h K) :
    ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ K ∧
      ∀ n ∈ Ico z (z+h), |(m:ℝ)*F n - rightEval d D n| ≤ K := by
  obtain ⟨D,m,hm,hk,hD⟩ := a
  refine ⟨D,m,hm,hk,fun n hn => hD _ ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h₁)),sub_le_iff_le_add',← Nat.cast_add]
  exact Nat.cast_le.mpr h₂.le

lemma Cofactor.pullback {p : ℕ} (hQ : 0 < Q) (hp : Q ≤ (p:ℝ))
    (a : Cofactor d F c R K Q p) :
    ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ K ∧
      ∀ t : ℝ, |t-c| ≤ R → |(m:ℝ)*F t - rightEval d D (t/p)| ≤ K := by
  obtain ⟨D,m,hm,hk,hD⟩ := a
  refine ⟨D,m,hm,hk,?_⟩
  intro t ht
  have hp' := hQ.trans_le hp
  have hb : |t / p - c / p| ≤ R / Q := by
    rw [← sub_div,abs_div,abs_of_pos hp']
    exact (div_le_div_of_nonneg_right ht hp'.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans ht) hQ hp)
  simpa only [mul_div_cancel₀ _ hp'.ne'] using hD (t/p) hb

/-- Run the forbidden-label test for every form and every admissible
denominator. The denominator can depend on the prime being tested. -/
theorem cofactor_exclusion {ι : Type*} {f : ι → ℝ → ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hu : ∀ p ∈ P, Q ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Q)
    (hQ : 1 ≤ Q) (hK : 0 ≤ K)
    (hr : (2*Q)^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι) (hx : ∀ i ∈ A, ¬Approx d (f i) c R K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*(A.card * ⌊K⌋₊) ∧
      ∀ i ∈ A, ∀ p ∈ P, p ∉ bad → ¬Cofactor d (f i) c R K Q p := by
  let S := A ×ˢ Icc 1 ⌊K⌋₊
  let g (a : ι × ℕ) (t : ℝ) := (a.2:ℝ)*f a.1 t
  have he : ∀ a ∈ S, ∀ D : ℕ → ℤ,
      ¬∀ t : ℝ, |t-c| ≤ R → |g a t - rightEval d D t| ≤ K := by
    intro a ha D hD
    obtain ⟨hi,hm⟩ := mem_product.mp ha
    obtain ⟨hm',hk⟩ := mem_Icc.mp hm
    exact hx a.1 hi ⟨D,a.2,hm',(Nat.le_floor_iff hK).mp hk,hD⟩
  obtain ⟨B,hB,hb⟩ := finite_one hp (fun p hp' => (hu p hp').2) (by linarith) hr S he
  refine ⟨B,by simpa only [S,card_product,Nat.card_Icc, Nat.add_sub_cancel] using hB,?_⟩
  intro i hi p hp' hpb hc
  obtain ⟨D,m,hm,hk,hD⟩ := hc.pullback (zero_lt_one.trans_le hQ) (hu p hp').1
  have hs : (i,m) ∈ S :=
    mem_product.mpr ⟨hi,mem_Icc.mpr ⟨hm,(Nat.le_floor_iff hK).mpr hk⟩⟩
  exact hb (i,m) hs p hp' hpb D hD

end ArrayChowla.Forbidden
end
end

-- Chowla.PrimeTwist.Terminal
/-!
# A common small form after the last central lift

The degree, chart height and the polynomial bound for the resulting
integer form are explicit. Only a fixed number of coefficient layers
and finitely many sampled comparisons are used.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift ErdosGRH

variable {α ι : Type*} [Fintype α] [DecidableEq ι]
  {N A M l a : ℕ} {B : Bracket α} {W : α → ℝ}
  {V : Finset ι} {E : Edges ι} {X : ι → ℝ} {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ}
  {τ : ι → ℕ → ℤ} {D K R h U H Y Q ρ : ℝ}

/-- Conditions at one scale, after iteration of the central lift.
The only assumptions depending on the eventual scale are explicit
inequalities on the supplied numbers. -/
structure Terminal (B : Bracket α) (W : α → ℝ) (N a M l : ℕ) (D K U H h Y Q ρ : ℝ)
    (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ)
    (E : Edges ι) (V : Finset ι) : Prop where
  positions : Positions E X (dyadicPrimes Q) Y Q
  loops : LoopBudget E (dyadicPrimes Q) V N M l U H
  graph : LiftedGraph B W N (geometryHeight N a) M K H h Y X v z τ E V
  coeff : ∀ i ∈ V, ∀ j ∈ range (N+1), j ≠ 0 → ∀ t, |v i j t| ≤ Y ^ a
  direction : ∀ t, |W t| ≤ Y ^ a
  bracket : B.Bounded D
  matrix : D ≤ Y ^ a
  length : 0 < h ∧ h ≤ Y
  walks : (l : ℝ) ≤ Y ^ a
  denominators : loopBound l U ≤ Y ^ a
  error : H ≤ Y ^ a
  unit : 1 ≤ K
  density : 0 < ρ
  edges : ρ * Y ≤ edgeMass Q E V
  primes : primeThreshold (geometryHeight N a) Q ≤ ρ
  size : testHeight (Fintype.card α) (geometryHeight N a) K ρ ≤ Y
  dimension : (Fintype.card α : ℝ) ≤ Y
  degree : (N : ℝ) * ((geometryHeight N a + 3 : ℕ) : ℝ) ≤ Y

def formHeight (r N a : ℕ) (D K ρ : ℝ) :=
  max (2*D) (2 * testHeight r (geometryHeight N a) K ρ + 2)

def formMargin (r N a : ℕ) (D K ρ : ℝ) :=
  centralMargin r N (geometryHeight N a) D K (testHeight r (geometryHeight N a) K ρ)

/-- One small integral form working on every retained vertex, on
the entire physical time interval. -/
def SmallForm (N : ℕ) (h : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ) (V : Finset ι)
    (M C : ℝ) : Prop :=
  ∃ m : α → ℤ, m ≠ 0 ∧ (∀ t, |(m t : ℝ)| ≤ M) ∧
    ∀ i ∈ V, ∀ s : ℝ, |s - h * X i| ≤ h →
      |∑ t, (m t : ℝ) * vectorEval N (v i) s t| ≤ C

theorem Terminal.obstruction (g : Terminal B W N a M l D K U H h Y Q ρ X v z τ E V)
    (hY : 2 ≤ Y)
    (hs : ∀ K R : ℝ, 1 ≤ K → R ≤ Y →
      ∀ J : ℕ, 0 < J → (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
        HorizontalGap W R → StripBudget W Y Q K R J) :
    HorizontalObstruction W (formHeight (Fintype.card α) N a D K ρ)
      (formMargin (Fintype.card α) N a D K ρ) := by
  let A := geometryHeight N a
  let R := testHeight (Fintype.card α) A K ρ
  let J := testCount A ρ
  have hb := LoopBudget.height g.loops g.positions hY g.dimension g.length.1.le g.length.2
    g.walks g.denominators g.error g.bracket g.matrix g.direction g.coeff
  have hs' := hs K R g.unit g.size J (testCount_pos _ _) le_rfl
  have hd := (mul_lt_mul_of_pos_right
    (strip_cost_lt g.density g.primes) g.positions.ypos).trans_le g.edges
  exact g.graph.obstruction g.loops hb g.positions g.bracket g.degree g.unit hs' hd

theorem Terminal.smallForm (g : Terminal B W N a M l D K U H h Y Q ρ X v z τ E V)
    (hY : 2 ≤ Y)
    (hs : ∀ K R : ℝ, 1 ≤ K → R ≤ Y →
      ∀ J : ℕ, 0 < J → (cellCount (Fintype.card α) K : ℝ) ^ Fintype.card α * J ≤ R →
        HorizontalGap W R → StripBudget W Y Q K R J) :
    let r := Fintype.card α
    SmallForm N h X v V (formHeight r N a D K ρ)
      (formSize r (formHeight r N a D K ρ) (formMargin r N a D K ρ) K) := by
  obtain ⟨m, hm, hc, hL⟩ := g.obstruction hY hs
  refine ⟨m, hm, hc, ?_⟩
  have hD := g.bracket.nonneg
  intro i hi s hs
  refine form_bound hY (g.positions.scale i).1 g.length.1 hc
    (le_trans (by positivity) (le_max_left _ _)) hL.le ?_ hs
  intro u hu
  exact g.graph.horizontal i hi u
    (hu.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (geometryHeight N a)]))

/-- The full final step, with thresholds uniform over arbitrary finite
vertex sets, matrices, integral lifts and chart families. -/
theorem eventually_terminal_geometry (hGRH : DirichletLNonvanishingRightOfHalf) (a : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
    ∀ {α ι : Type*} [Fintype α] [DecidableEq ι] (B : Bracket α) (W : α → ℝ)
      (N M l : ℕ) (D K U H h ρ : ℝ) (X : ι → ℝ) (v : ι → ℕ → α → ℝ)
      (z : ι → ℕ → ℝ) (τ : ι → ℕ → ℤ) (E : Edges ι) (V : Finset ι),
      Terminal B W N a M l D K U H h Y Q ρ X v z τ E V →
      let r := Fintype.card α
      SmallForm N h X v V (formHeight r N a D K ρ)
        (formSize r (formHeight r N a D K ρ) (formMargin r N a D K ρ) K) := by
  filter_upwards [eventually_ge_atTop 2, eventually_stripBudget hGRH (a : ℝ) (Nat.cast_nonneg _)]
    with Y hY hs
  intro Q hQ₁ hQ₂ α ι _ _ B W N M l D K U H h ρ X v z τ E V g
  refine g.smallForm hY ?_
  intro K' R hK hR J hJ hcount hgap
  exact hs Q K' R hQ₁ hQ₂ hK hR W J g.dimension hJ hcount hgap
    (by simpa only [Real.rpow_natCast] using g.direction)

theorem Terminal.vertex_count (g : Terminal B W N a M l D K U H h Y Q ρ X v z τ E V) :
    ρ * Y ≤ V.card := by
  refine g.edges.trans ?_
  have hh : ∑ i ∈ V, ∑ j ∈ V, (E i j).card ≤ V.card * (dyadicPrimes Q).card ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ V, (dyadicPrimes Q).card ^ 2 := by
        exact sum_le_sum fun i _ => (row_card _ _ _).symm.le.trans (g.loops.labels.row_le V i)
      _ = _ := by simp
  unfold edgeMass
  by_cases h : (dyadicPrimes Q).card = 0
  · simp [h]
  · rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hh

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.GeometricScale
/-!
# Assembling the final comparison scale

This step discharges all the analytic and coefficient assumptions of
the terminal geometry from the original polynomial identities, the
logarithmic horizontal approximation and the final divisibility level.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ArrayChowla.Lift

variable {α ι : Type*} [Fintype α] [DecidableEq ι] {N M b : ℕ}
  {B : Bracket α} {W : α → ℝ} {V : Finset ι} {E : Edges ι} {X : ι → ℝ}
  {v : ι → ℕ → α → ℝ} {z : ι → ℕ → ℝ} {τ : ι → ℕ → ℤ}
  {D K h Y Q ρ : ℝ}

def sampleDegree (N b : ℕ) := geometryHeight N (physicalPower N b)

/-- Size hypotheses depending only on fixed degree, dimension and
growth exponent. -/
structure GeometricScale (r N b : ℕ) (Y : ℝ) : Prop where
  horizontal : horizontalCost N ≤ Y
  physical : physicalConst r N ≤ Y
  log : 16 * (exponent (physicalPower N b) : ℝ) ≤ Real.log Y
  dimension : (r : ℝ) ≤ Y
  samples : ((sampleDegree N b + 2 : ℕ) : ℝ) ≤ Y
  degree : (N : ℝ) * ((sampleDegree N b + 3 : ℕ) : ℝ) ≤ Y

theorem eventually_geometricScale (r N b : ℕ) :
    ∀ᶠ Y : ℝ in atTop, GeometricScale r N b Y := by
  filter_upwards [eventually_ge_atTop (horizontalCost N),
    eventually_ge_atTop (physicalConst r N),
    Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (16 * (exponent (physicalPower N b) : ℝ))),
    eventually_ge_atTop (r : ℝ), eventually_ge_atTop ((sampleDegree N b + 2 : ℕ) : ℝ),
    eventually_ge_atTop ((N : ℝ) * ((sampleDegree N b + 3 : ℕ) : ℝ))]
    with Y hh hp hl hr hs hd
  exact ⟨hh, hp, hl, hr, hs, hd⟩

theorem RawGraph.toTerminal
    (g : RawGraph B W N (sampleDegree N b) M K h Y Q X v z τ E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q)
    (hs : Scale Y Q (dyadicPrimes Q).card)
    (hg : GeometricScale (Fintype.card α) N b Y)
    (hl : ∀ i ∈ V, capacity (length Y (dyadicPrimes Q).card) (dyadicPrimes Q).card ≤
      (row E V i).card)
    (hm : Q ^ rounds Y ≤ (M : ℝ)) (hh : Q ≤ h) (hh' : h ≤ Y)
    (hK : 1 ≤ K) (hk : K ≤ Y ^ b) (hB : B.Bounded D) (hD : D ≤ Y ^ b)
    (hW : ∀ t, |W t| ≤ Y ^ b)
    (hρ : 0 < ρ) (he : ρ * Y ≤ edgeMass Q E V)
    (h₁ : primeThreshold (sampleDegree N b) Q ≤ ρ)
    (h₂ : testHeight (Fintype.card α) (sampleDegree N b)
      (enlargedError N (sampleDegree N b) K) ρ ≤ Y) :
    Terminal B W N (physicalPower N b) M (length Y (dyadicPrimes Q).card)
      D (enlargedError N (sampleDegree N b) K) ((2*Q)^N)
      (physicalError (Fintype.card α) N D K (Y^b) Y) h Y Q ρ X v z τ E V := by
  have hY : 12 ≤ Y := by linarith [hs.y16]
  have hY₀ := hs.ypos
  have hQ := hs.qpos
  have hK₀ := zero_le_one.trans hK
  have hA : 1 ≤ sampleDegree N b := by unfold sampleDegree geometryHeight; omega
  have hH := physicalError_height hp.hY hg.physical hB.nonneg hD hK₀ hk
  have hH₀ := physicalError_nonneg (Fintype.card α) N hB.nonneg hK₀ (Y^b) Y
  have hYb := pow_le_pow_right₀ hp.hY (physicalPower_base N b)
  refine ⟨hp, ?_, g.lifted hp hh hh' hY hK₀ (by positivity) hA hg.samples hB hW,
    ?_, fun t => (hW t).trans hYb, hB, hD.trans hYb, ⟨hQ.trans_le hh, hh'⟩,
    scale_length_le hs (physicalPower_two _ _),
    (hs.power_bound N).trans (pow_le_pow_right₀ hp.hY (physicalPower_exp _ _)),
    hH, hK.trans (enlargedError_ge _ _ hK₀), hρ, he, h₁, h₂, hg.dimension, hg.degree⟩
  · refine ⟨hp.labelling, hl, hs.walk_size _ (hp.card_bound V),
      one_le_pow₀ (by linarith [hp.hQ]), ?_, hH₀, ?_⟩
    · exact fun p hp' => pow_le_pow_left₀ (Nat.cast_nonneg _) (hp.band p hp').2 _
    · exact scale_precision hs (physicalPower_exp _ _) (physicalPower_two _ _) hg.log hm hH₀ hH
  · intro i hi j hj _ t
    exact HorizontalControl.coeff (g.horizontal i hi) hY hg.horizontal (hp.scale i).1 (hp.scale i).2
      (hp.hQ.trans hh) hh' hk hA hW (Nat.le_of_lt_succ (mem_range.mp hj)) t

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.Bipartition.Coefficients
/-! # Coefficients of a central bracket

All sums are truncated at their indicated degrees. Doubling the degree
retains every coefficient of a bracket of two horizontal coordinates.
-/

noncomputable section
noncomputable section
open Finset

namespace ArrayChowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*} [Fintype ι]

def pad {R : Type*} [Zero R] (d : ℕ) (a : ℕ → R) (n : ℕ) : R :=
  if n ≤ d then a n else 0

def collect {R : Type*} [AddCommMonoid R] (d : ℕ) (w : ℕ → ℕ → R) (n : ℕ) :=
  ∑ i ∈ range (d+1), ∑ j ∈ range (d+1), if i+j = n then w i j else 0

theorem eval_pad (d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    coeffEval (2*d) (pad d a) t = coeffEval d a t := by
  have hs : range (d+1) ⊆ range (2*d+1) := range_mono (by omega)
  unfold coeffEval
  rw [← sum_subset hs (f := fun n => pad d a n * t^n) (by
    intro n _ hn
    simp only [mem_range] at hn
    simp [pad,show ¬ n ≤ d by omega])]
  apply sum_congr rfl
  intro n hn
  simp [pad,Nat.le_of_lt_succ (mem_range.mp hn)]

theorem eval_collect (d : ℕ) (w : ℕ → ℕ → ℝ) (t : ℝ) :
    coeffEval (2*d) (collect d w) t =
      ∑ i ∈ range (d+1), ∑ j ∈ range (d+1), w i j * t^(i+j) := by
  simp only [coeffEval,collect,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have h : i+j ∈ range (2*d+1) := by
    rw [mem_range] at hi hj ⊢
    omega
  simp [ite_mul,h]

theorem eval_form (B : Bracket ι) (d : ℕ) (x y : ℕ → ι → ℝ) (t : ℝ) :
    coeffEval (2*d) (collect d (fun i j => B.apply (x i) (y j))) t =
    B.apply (vectorEval d x t) (vectorEval d y t) := by
  rw [eval_collect,B.flip (vectorEval d x t),B.eval_vector,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [B.flip (vectorEval d y t),B.eval_vector,neg_mul,neg_neg,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [pow_add]
  ring

theorem eval_sub (d : ℕ) (f g : ℕ → ℝ) (t : ℝ) :
    coeffEval d (fun n => f n - g n) t = coeffEval d f t - coeffEval d g t := by
  simp only [coeffEval,sub_mul,sum_sub_distrib]

theorem eval_scale (d : ℕ) (b : ℝ) (f : ℕ → ℝ) (t : ℝ) :
    coeffEval d (fun n => b * f n) t = b * coeffEval d f t := by
  simp only [coeffEval,mul_sum,mul_assoc]

end ArrayChowla.Lift.Poly
end
end

-- Chowla.Lift.Raw
/-! # Rational edge comparisons before horizontal normalization -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open ArrayChowla.PrimeTwist.Spectrum

variable {α ι : Type*} [Fintype ι]

/-- Rational horizontal coordinate with a prescribed common denominator. -/
def rightVector (d b : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) : ι → ℝ :=
  fun i => rightEval d (fun j => c j i) t / b

/-- Polynomial edge data before removal of the rational horizontal part.
The right factor may vary from edge to edge, but b is common. -/
structure RawEdge (B : Bracket ι) (d b : ℕ) (vx vy : ℕ → ι → ℝ)
    (zx zy : ℕ → ℝ) (p q : ℕ) (c : ℕ → ι → ℤ) (D : ℕ → ℤ) (K m r : ℝ) where
  e : ι → Polynomial ℝ
  g : Polynomial ℝ
  edeg : ∀ i, (e i).natDegree ≤ d
  gdeg : g.natDegree ≤ d
  esmall : ∀ t : ℝ, |t - m| ≤ r → ∀ i, |(e i).eval t| ≤ K
  gsmall : ∀ t : ℝ, |t - m| ≤ r → |g.eval t| ≤ K
  horizontal : ∀ t : ℝ, vectorEval d vx (q * t) =
    (fun i => (e i).eval t) + vectorEval d vy (p * t) + rightVector d b c t
  central : ∀ t : ℝ,
    coeffEval d zx (q * t) - coeffEval d zy (p * t) = rightEval d D t / b + g.eval t +
      B.apply (fun i => (e i).eval t) (vectorEval d vy (p * t)) +
      B.apply ((fun i => (e i).eval t) + vectorEval d vy (p * t)) (rightVector d b c t)

/-- All prescribed edges have rational polynomial comparisons. -/
def Raw (B : Bracket ι) (d b : ℕ) (E : α → α → Finset (ℕ × ℕ))
    (x : α → ℝ) (v : α → ℕ → ι → ℝ) (z : α → ℕ → ℝ) (Q h K : ℝ) : Prop :=
  ∀ ⦃a l p q⦄, (p,q) ∈ E a l → ∃ c D,
    Nonempty (RawEdge B d b (v a) (v l) (z a) (z l) p q c D K (h*x a/q) (h/Q))

end Poly
end
end ArrayChowla.Lift
end
