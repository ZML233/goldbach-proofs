import Conjectures.Erdos.Oai14OrderTriple.Sweep

/-
SPDX-License-Identifier: Apache-2.0
Interpolation of a fixed jet constraint at intermediate depths.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
def line (T : Jets.Frame Z.series U b) (A : Env X) (I : Sector)
    (s : Jets.Slot v.resPrime K) (a : ℕ) (D : Band) (f : X → 𝓞 K) (t : ℝ) :
    Bill Z.series A :=
  (T.jet I s a (Strip.rect b D t)).raw.read (fun i x => T.global i (f x))

lemma sees_line (hf : A.Typed I f) (ht : 0 ≤ t) {x : W.Val (fun _ => X)} :
    W.Sees (line T A I s a D f t) x ↔ W.Assigns (fun _ => A) x ∧
      Given W T I s a D t (fun i w => f (x i w)) := by
  rw [line,World.sees_read (f:=fun i x => T.global i (f x)) (.of_forall fun i => hf.post (T.global i))]
  refine and_congr_right fun _ => ⟨fun he g hg hc => ?_,fun he => ?_⟩
  · exact he.mono (T.jet_mono I s a ((Strip.le_rect ht).mpr ⟨hg,hc⟩))
  · have h₁ := (Strip.le_rect (g:=Strip.rect b D t) ht).mp le_rfl
    exact he _ h₁.1 h₁.2

lemma rect_interp {x y z : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z = (1-t)*x+t*y)
    (he : D.hi*x ≤ b.energy) (hf : D.hi*y ≤ b.energy) :
    Strip.Chord t (Strip.rect b D x) (Strip.rect b D y) (Strip.rect b D z) := by
  have h₀ := sub_nonneg.mpr ht.2
  have h₁ := ht.1
  have h₂ : 0 ≤ z := by rw [hz]; positivity
  have h₃ : D.hi*z ≤ b.energy := by
    rw [hz]; linarith only [mul_le_mul_of_nonneg_left he h₀,mul_le_mul_of_nonneg_left hf h₁]
  have ha := Strip.rect_flat hx he
  have hb := Strip.rect_flat hy hf
  have hc := Strip.rect_flat h₂ h₃
  refine ⟨ht,fun r _ => ?_⟩
  by_cases hr : r ∈ D
  · rw [ha.of_mem hr,hb.of_mem hr,hc.of_mem hr,hz]
  · simp [ha.onBand hr,hb.onBand hr,hc.onBand hr]

lemma line_interp {x y z : ℝ} (hu : A.Typed I f) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z = (1-t)*x+t*y)
    (he : D.hi*x ≤ b.energy) (hf : D.hi*y ≤ b.energy) :
    Read.Interp t (line T A I s a D f x) (line T A I s a D f y) (line T A I s a D f z) := by
  have h := T.curved_jet I s a (rect_interp ht hx hy hz he hf)
    (fun i => @id (T.X i))
  have hl : ∀ᶠ i in Z.U, A.Local (Env.atom I (T.X i)) (fun x => T.global i (f x)) :=
    .of_forall fun i => Env.local_atom.mpr (hu.post (T.global i))
  have hm := h.comap (B:=fun _ => A) hl
  simp only [Read.comap_read hl (.of_forall fun _ => Env.typed_atom),id] at hm
  exact hm

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Literal, jet and reduction readings fit a single family of interpolation arguments.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
inductive Medium (v : FinPlace K)
  | full
  | jet (s : Jets.Slot v.resPrime K) (a : ℕ) (D : Band)
  | res (m : ℕ)

namespace Medium
variable {c : Medium v}

def read (c : Medium v) (T : Jets.Frame Z.series U b) (A : Env X) (I : Sector)
    (f : X → 𝓞 K) (t : ℝ) : Bill Z.series A :=
  match c with
  | .full => Read.tap (up t) (fun _ => f)
  | .jet s a D => line T A I s a D f t
  | .res m => Read.tap (up t) (fun _ x => modO m (f x))

def sees (c : Medium v) (T : Jets.Frame Z.series U b) (W : World Z.series) (I : Sector)
    (t : ℝ) (x : W.Val (fun _ => 𝓞 K)) : Prop :=
  match c with
  | .full => W.At (up t) x
  | .jet s a D => Given W T I s a D t x
  | .res m => W.At (up t) (fun i w => modO m (x i w))

def room (c : Medium v) (b : Budget v.resPrime) (h : ℝ) :=
  match c with
  | .jet _ _ D => D.hi*h ≤ b.energy
  | _ => True

lemma report (hf : A.Typed I f) (ht : 0 ≤ t) {x : W.Val (fun _ => X)} :
    W.Sees (c.read T A I f t) x ↔ W.Assigns (fun _ => A) x ∧
      c.sees T W I t (fun i w => f (x i w)) := by
  cases c with
  | full => exact World.sees_tap
  | jet _ _ _ => exact sees_line hf ht
  | res _ => exact World.sees_tap

lemma interp {x y z : ℝ} (hu : A.Typed I f) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z = (1-t)*x+t*y)
    (he : c.room b x) (hf : c.room b y) :
    Read.Interp t (c.read T A I f x) (c.read T A I f y) (c.read T A I f z) := by
  have h : up z = (1-t) • up x + t • up y := by rw [← up_mul,← up_mul,← up_add,hz]
  cases c with
  | full => exact Read.interp_tap _ h
  | jet _ _ _ => exact line_interp hu ht hx hy hz he hf
  | res _ => exact Read.interp_tap _ h

lemma room_mono (ht : t ≤ h) (hc : c.room b h) : c.room b t := by
  cases c with
  | jet s a D => exact (mul_le_mul_of_nonneg_left ht D.hi_pos.le).trans hc
  | _ => trivial

end Medium

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Linear operations on information available at a given depth.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
namespace Medium
variable {c : Medium v} {x y : W.Val (fun _ => 𝓞 K)}

lemma sees.atDepth (hx : c.sees T W I h x) (ht : t ≤ h) : c.sees T W I t x := by
  cases c with
  | full => exact World.At.cool hx (by simp [ht])
  | jet _ _ _ => exact Given.mono hx ht
  | res _ => exact World.At.cool hx (by simp [ht])

lemma from_at (hx : W.Typed I x) (hy : W.At (up h) x) : c.sees T W I h x := by
  cases c with
  | full => exact hy
  | jet _ _ _ => exact Given.of_at hx hy
  | res m => exact hy.map (fun _ z => modO m z)

lemma sees.add (hx : c.sees T W I h x) (hy : c.sees T W I h y) : c.sees T W I h (x+y) := by
  cases c with
  | full => exact World.At.add hx hy
  | jet _ _ _ => exact Given.add hx hy
  | res m =>
    simp only [sees,Pi.add_apply,map_add] at *
    exact hx.add hy

lemma sees.sub (hx : c.sees T W I h x) (hy : c.sees T W I h y) : c.sees T W I h (x-y) := by
  cases c with
  | full => exact World.At.sub hx hy
  | jet _ _ _ => exact Given.sub hx hy
  | res m =>
    simp only [sees,Pi.sub_apply,map_sub] at *
    exact hx.sub hy

lemma sees.smul (hx : c.sees T W I h x) (r : 𝓞 K) : c.sees T W I h (r • x) := by
  cases c with
  | full => exact World.At.map hx (fun _ z => r*z)
  | jet _ _ _ => exact Given.smul hx r
  | res m =>
    simp only [sees,Pi.smul_apply,smul_eq_mul,map_mul] at *
    exact hx.map (fun _ z => modO m r * z)

lemma sees_zero : c.sees T W I h (0 : W.Val (fun _ => 𝓞 K)) :=
  from_at (by simp) (by simp)

lemma sees_sum {J : Type} (S : Finset J) (f : J → W.Val (fun _ => 𝓞 K))
    (hf : ∀ i ∈ S, c.sees T W I h (f i)) : c.sees T W I h (∑ i ∈ S, f i) := by
  induction S using Finset.induction with
  | empty => rw [sum_empty]; exact sees_zero
  | @insert j d hj ih =>
    rw [sum_insert hj]
    exact (hf j (mem_insert_self ..)).add (ih (fun i hi => hf i (mem_insert_of_mem hi)))

end Medium

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Cancellation in a literal, residue or jet reading, with the exact denominator conditions.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
namespace Medium
variable {c : Medium v} {x y : W.Val (fun _ => 𝓞 K)}

def good (c : Medium v) (b : Budget v.resPrime) (r : 𝓞 K) : Prop :=
  match c with
  | .full => r ≠ 0
  | .jet s a _ => s.1 ≤ b.shifts ∧ a ≤ b.n ∧ ‖s.2 r‖ = 1
  | .res m => IsUnit (modO m r)

lemma sees.cancel {r : 𝓞 K} (hx : c.sees T W I h (r • x)) (hg : c.good b r)
    (ht : W.Typed I x) (hz : W.At 0 x) : c.sees T W I h x := by
  cases c with
  | full =>
    exact World.At.of_factors hx (.of_forall fun _ _ _ he => mul_left_cancel₀ hg he)
  | jet s a D =>
    obtain ⟨hb,ha,hr⟩ := hg
    exact Given.cancel (by rw [U.ev_of]; exact hr) hb ha ht hz hx
  | res m =>
    change IsUnit (modO m r) at hg
    refine World.At.of_factors hx (.of_forall fun i u w he => ?_)
    apply hg.mul_left_cancel
    simpa only [Pi.smul_apply,smul_eq_mul,map_mul] using he

lemma scalar_of_factors {r : 𝓞 K} (hr : r ≠ 0)
    (hx : W.At (up h) (r • x)) : W.At (up h) x :=
  hx.of_factors (.of_forall fun _ _ _ he => mul_left_cancel₀ hr he)

lemma linear {J : Type} [Fintype J] (f : J → W.Val (fun _ => 𝓞 K)) (u : J → 𝓞 K)
    (hf : ∀ i, u i ≠ 0 → c.sees T W I h (f i)) :
    c.sees T W I h (∑ i, u i • f i) := by
  apply sees_sum
  intro i _
  by_cases hi : u i = 0
  · rw [hi,zero_smul]; exact sees_zero
  exact (hf i hi).smul _

end Medium

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Finite lists of arithmetic readings over a common context.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}

structure Listens (v : FinPlace K) (A : Env X) (I : Sector) (J : Type) where
  medium : J → Medium v
  out : J → X → 𝓞 K
  typed (j : J) : A.Typed I (out j)

namespace Listens
variable (P : Listens v A I J)

def check (P : Listens v A I J) (T : Jets.Frame Z.series U b) (u : J → ℝ) : Bill Z.series A :=
  univ.sup fun j => (P.medium j).read T A I (P.out j) (u j)

def scope (P : Listens v A I J) (b : Budget v.resPrime) (u : J → ℝ) :=
  ∀ j, 0 ≤ u j ∧ (P.medium j).room b (u j)

def gets (P : Listens v A I J) (T : Jets.Frame Z.series U b) (W : World Z.series)
    (x : W.Val (fun _ => X)) (u : J → ℝ) :=
  ∀ j, (P.medium j).sees T W I (u j) (fun i r => P.out j (x i r))

lemma report (hu : ∀ j, 0 ≤ u j) {x : W.Val (fun _ => X)} :
    W.Sees (P.check T u) x ↔ W.Assigns (fun _ => A) x ∧ P.gets T W x u := by
  simp only [check,World.sees_finset_sup,mem_univ,forall_true_left]
  refine and_congr_right fun ha => forall_congr' fun j => ?_
  rw [Medium.report (P.typed j) (hu j),and_iff_right ha]

lemma enough {E : Bill Z.series A} (hu : ∀ j, 0 ≤ u j)
    (h : ∀ (W : World Z.series) (x : W.Val (fun _ => X)), W.Sees E x → P.gets T W x u) :
    P.check T u ≤ E :=
  Read.le_iff.mpr fun W x hx => (P.report hu).mpr ⟨hx.assigns,h W x hx⟩

lemma interp (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : P.scope b u) (hw : P.scope b w)
    (he : ∀ j, z j = (1-t)*u j + t*w j) :
    Read.Interp t (P.check T u) (P.check T w) (P.check T z) :=
  Read.interp_finset_sup fun j _ => Medium.interp (P.typed j) ht
    (hu j).1 (hw j).1 (he j) (hu j).2 (hw j).2

omit [Fintype J] [Finite X] [Nonempty X] in
lemma scope.shrink {P : Listens v A I J} (hu : P.scope b u)
    (hw : ∀ j, w j ∈ Set.Icc 0 (u j)) : P.scope b w :=
  fun j => ⟨(hw j).1,Medium.room_mono (hw j).2 (hu j).2⟩

end Listens

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Jensen's inequality for arbitrary simultaneous readings at fixed positive scale.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}

namespace Listens
variable (P : Listens v A I J) (T : Jets.Frame Z.series U b)
  (E : Bill Z.series A)

lemma convex (hu : P.scope b u) :
    ConvexOn ℝ (Set.Icc (0 : J → ℝ) u) (fun y => (E ⊔ P.check T y).cost) := by
  refine ⟨convex_Icc ..,?_⟩
  intro x hx y hy r s hr hs hsum
  have h := P.interp (T:=T) (z:=r • x + s • y) (show s ∈ Set.Icc (0:ℝ) 1 from
    ⟨hs,by linarith⟩) (hu.shrink fun i => ⟨hx.1 i,hx.2 i⟩)
      (hu.shrink fun i => ⟨hy.1 i,hy.2 i⟩) (fun i => by rw [show 1-s=r by linarith]; rfl)
  have he := ((Read.interp_refl _ E).sup h).cost ⟨hs,by linarith⟩
  rw [show 1-s=r by linarith] at he
  exact he

lemma average [Nonempty R] (hu : P.scope b u)
    (d : R → J → ℝ) (hd : ∀ r j, d r j ∈ Set.Icc 0 (u j)) :
    Fintype.card R • (E ⊔ P.check T (fun j => 𝔼 r, d r j)).cost ≤
      ∑ r, (E ⊔ P.check T (d r)).cost := by
  have hp : (Fintype.card R:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : ∑ _ : R, (Fintype.card R:ℝ)⁻¹ = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp]
  have he : ∑ r, (Fintype.card R:ℝ)⁻¹ • d r = fun j => 𝔼 r, d r j := by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← mul_sum,Fintype.expect_eq_sum_div_card,
      div_eq_inv_mul]
  have h := (P.convex T E hu).map_sum_le (p:=d) (fun _ _ => by positivity) hs
    (fun i _ => ⟨fun j => (hd i j).1,fun j => (hd i j).2⟩)
  rw [he,← smul_sum] at h
  have hh := smul_le_smul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (Fintype.card R))
  rw [smul_smul,mul_inv_cancel₀ hp,one_smul,Nat.cast_smul_eq_nsmul] at hh
  exact hh
end Listens

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Decoupling with the first coordinate revealed at a fixed literal depth.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}

variable [Finite Y] [Nonempty Y] {B : Env Y}
  {P : Listens v (A.prod B) I J} {Q : Listens v B I J}
  {S : Bill Z.series A} {D₀ : Bill Z.series B} {R₀ R₁ : Bill Z.series (A.prod B)}

structure Restrict (P : Listens v (A.prod B) I J) (Q : Listens v B I J) : Prop where
  medium (j : J) : Q.medium j = P.medium j
  extra (j : J) : ∃ g : X → 𝓞 K, A.Typed I g ∧ ∀ x y, P.out j (x,y) = g x + Q.out j y

lemma Restrict.extract (h : Restrict P Q) (hu : ∀ j, u j ∈ Set.Icc 0 H) :
    (D₀ ⊔ Q.check T u).right (fun _ => A) ≤
      (S.prod D₀ ⊔ P.check T u) ⊔
      (Read.tap (L:=Z.series) (up H) (fun _ => id) : Bill Z.series A).left (fun _ => B) := by
  rw [Read.le_iff]
  intro W z hz
  obtain ⟨hp,hd⟩ := World.sees_sup.mp hz
  obtain ⟨he,hj⟩ := World.sees_sup.mp hp
  have ht := (P.report (fun j => (hu j).1)).mp hj
  have ha := World.sees_tap.mp (World.sees_left.mp hd).2
  have hy := (World.sees_prod.mp he).2
  refine World.sees_right.mpr ⟨hz.assigns,World.sees_sup.mpr ⟨hy,
    (Q.report (fun j => (hu j).1)).mpr ⟨hy.assigns,fun j => ?_⟩⟩⟩
  obtain ⟨g,hg,hf⟩ := h.extra j
  have he' := ht.2 j
  have hx : (P.medium j).sees T W I (u j) (fun i w => g (z i w).1) :=
    Medium.from_at (ha.1.typed (.of_forall fun _ => hg))
      ((ha.2.map (fun _ => g)).cool (by simp [(hu j).2]))
  rw [h.medium]
  have hval : (fun i w => P.out j (z i w)) - (fun i w => g (z i w).1) =
      (fun i w => Q.out j (z i w).2) := by
    funext i w
    simp [hf (z i w).1 (z i w).2]
  rw [← hval]
  exact he'.sub hx

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Cost inequality at two endpoints with retained arithmetic constraints.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [Finite Y] [Nonempty Y] {B : Env Y}
  {P : Listens v (A.prod B) I J} {Q : Listens v B I J}
  {S : Bill Z.series A} {D₀ : Bill Z.series B} {R₀ R₁ : Bill Z.series (A.prod B)}

lemma Restrict.bound (hp : Restrict P Q) (hu : P.scope b u) (hw : P.scope b w)
    (hz : ∀ j, z j ∈ Set.Icc 0 H) (he : ∀ j, u j + w j = 2*z j)
    (hi : Read.Interp (1/2) R₀ R₁ (S.prod D₀))
    (ha : P.check T u ≤ R₀) (hb : P.check T w ≤ R₁) :
    (S.cost + (D₀ ⊔ Q.check T z).cost) + (S.cost + (D₀ ⊔ Q.check T z).cost) ≤
      R₀.cost + R₁.cost := by
  have hj := P.interp (T:=T) (z:=z)
    (show (1:ℝ)/2 ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num) hu hw (fun j => by
      linarith only [he j])
  have hc := midpoint_cost ((hi.sup hj).mono (sup_le le_rfl ha) (sup_le le_rfl hb) le_rfl)
  have ht : S.cost + (D₀ ⊔ Q.check T z).cost ≤ (S.prod D₀ ⊔ P.check T z).cost :=
    Read.cost_decouple' (le_sup_left.trans le_sup_left) _ (hp.extract hz)
  exact (add_le_add ht ht).trans hc

lemma by_interpolation {C : Env X} {P : Listens v C I J}
    {E₀ E₁ F₀ F₁ : Bill Z.series C}
    (hu : P.scope b u) (hw : P.scope b w) (he : ∀ j, u j+w j=2*z j)
    (ha : F₀ ⊔ P.check T u ≤ E₀) (hb : F₀ ⊔ P.check T w ≤ E₁)
    (hm : F₁ ≤ F₀ ⊔ P.check T z) : Read.Interp (1/2) E₀ E₁ F₁ := by
  have hj := P.interp (T:=T) (z:=z)
    (show (1:ℝ)/2 ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num) hu hw (fun j => by
      linarith only [he j])
  exact ((Read.interp_refl _ _).sup hj).mono ha hb hm

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Place the other candidates' arithmetic readings at the common base depth.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
namespace Listens
variable (P : R → Listens v A I J)
variable {d : R → J → ℝ} {E : Bill Z.series A}

def joined : Listens v A I (R × J) where
  medium j := (P j.1).medium j.2
  out j := (P j.1).out j.2
  typed j := (P j.1).typed j.2

def boost (u : J → ℝ) (d : R → J → ℝ) (r : R) (j : R × J) :=
  u j.2 + if r = j.1 then d r j.2 else 0

def pooled (u : J → ℝ) (d : R → J → ℝ) (j : R × J) :=
  u j.2 + d j.1 j.2 / Fintype.card R

omit [Fintype J] in
lemma boost_mean [Nonempty R] :
    (fun j => 𝔼 r, boost u d r j) = pooled u d := by
  funext j
  simp only [boost,pooled,expect_add_distrib,Fintype.expect_const]
  simp only [
    Fintype.expect_eq_sum_div_card,sum_ite_eq',mem_univ,ite_true]

lemma boost_le (hu : ∀ r, (P r).check T u ≤ E) (r : R) :
    E ⊔ (joined P).check T (boost u d r) ≤ E ⊔ (P r).check T (u+d r) := by
  refine sup_le le_sup_left (Finset.sup_le ?_)
  rintro ⟨s,j⟩ _
  by_cases he : r=s
  · subst s
    simp only [joined,boost,ite_true]
    exact le_sup_of_le_right (Finset.le_sup
      (f:=fun j => ((P r).medium j).read T A I ((P r).out j) ((u+d r) j)) (mem_univ j))
  · simp only [joined,boost,ite_eq_right he,add_zero]
    exact le_sup_of_le_left ((Finset.le_sup
      (f:=fun j => ((P s).medium j).read T A I ((P s).out j) (u j)) (mem_univ j)).trans (hu s))

lemma average_gain [Nonempty R] (hu : ∀ j, 0 ≤ u j) (hd : ∀ r j, 0 ≤ d r j)
    (hm : ∀ r, (P r).scope b (u+d r))
    (he : ∀ r, (P r).check T u ≤ E) :
    Fintype.card R • (E ⊔ (joined P).check T (pooled u d)).cost ≤
      ∑ r, (E ⊔ (P r).check T (u+d r)).cost := by
  let g := fun j : R × J => u j.2 + d j.1 j.2
  have hg : (joined P).scope b g := fun j => hm j.1 j.2
  have hb (r : R) (j : R × J) : boost u d r j ∈ Set.Icc 0 (g j) := by
    rw [boost]
    by_cases hr : r=j.1
    · subst r; simp only [ite_true]; exact ⟨add_nonneg (hu _) (hd _ _),le_rfl⟩
    rw [ite_eq_right hr,add_zero]
    exact ⟨hu _,le_add_of_nonneg_right (hd _ _)⟩
  rw [← boost_mean]
  exact ((joined P).average T E hg _ hb).trans
    (sum_le_sum fun r _ => Read.cost_mono (boost_le P he r))

end Listens

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
One simultaneous positive-scale lower bound for every candidate pair.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}

variable [Nonempty R]
lemma gain_bound (P : R → Listens v A I J)
    {d : R → J → ℝ} {E : Bill Z.series A}
    (hu : ∀ j, 0 ≤ u j) (hd : ∀ r j, 0 ≤ d r j)
    (hm : ∀ r, (P r).scope b (u+d r))
    (he : ∀ r, (P r).check T u ≤ E)
    {p c : R → Asymptotic Z.U} {g : Asymptotic Z.U}
    (hs : ∀ r, p r + (E ⊔ (P r).check T (u+d r)).cost +
      (p r + (E ⊔ (P r).check T (u+d r)).cost) ≤ c r)
    (hg : g ≤ (E ⊔ (Listens.joined P).check T (Listens.pooled u d)).cost) :
    (∑ r, (p r + g)) + (∑ r, (p r + g)) ≤ ∑ r, c r := by
  have hl := (nsmul_le_nsmul_right hg (Fintype.card R)).trans
    (Listens.average_gain P hu hd hm he)
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun r _ => hs r))
  simp only [sum_add_distrib,sum_const,card_univ]
  exact add_le_add (add_le_add le_rfl hl) (add_le_add le_rfl hl)

variable {D : J → Panel K q I} {M : Matrix J J (𝓞 K)} {d : ℝ}
    {len : (K →+* ℂ) → J → ℝ} {s₀ : J → ℝ}
    {G : Residual M u w len} {E : Bill Z.series (floorEnv D)}

lemma extra_bill (hc : Surveyed Z D G m H d z s₀ E) :
    ((survey D m H M u).read Z).cost -
      Asymptotic.const Z.U (due K I q m len d z u s₀) ≤ E.cost := by
  rw [sub_le_iff_le_add]
  apply le_trans _ (cost_sweep hc)
  have hp := hc.prior
  simp only [survey,Test.read_add] at hp ⊢
  exact Read.cost_mono (sup_le_sup_right (sup_le_iff.mp hp).1 _)

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous passage to zero for all affine expressions in pure test costs.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}

open scoped Topology

structure ContinuousPrice (f : TestPrice K → ℝ) : Prop where
  aff : TestPrice.Aff f
  lim (C : PriceSystem K) (v : FinPlace K) :
    Tendsto (fun κ => f (C.W v κ)) (𝓝[>] (0:ℝ)) (𝓝 (f C.C))

namespace ContinuousPrice
variable {f g : TestPrice K → ℝ}

lemma const (c : ℝ) : ContinuousPrice (fun _ : TestPrice K => c) :=
  ⟨.const _,fun _ _ => tendsto_const_nhds⟩

lemma cost {x : Test K A} (h : x.Pure) : ContinuousPrice (fun c => c.cost x) := by
  refine ⟨.cost _,fun C v => ?_⟩
  have ht := (tendsto_const_nhds (x:=C.C.cost x) (f:=𝓝[>] (0:ℝ))).sub
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (x.fee / v.place.weight))
  simp only [zero_mul,sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun κ hk => sub_le_comm.mp (C.pf_single v hk h))
    (eventually_mem_nhdsWithin.mono fun κ hk => C.dom v hk h)

lemma add (hf : ContinuousPrice f) (hg : ContinuousPrice g) :
    ContinuousPrice (fun b => f b + g b) :=
  ⟨hf.aff.add hg.aff,fun C v => (hf.lim C v).add (hg.lim C v)⟩

lemma sub (hf : ContinuousPrice f) (hg : ContinuousPrice g) :
    ContinuousPrice (fun b => f b - g b) :=
  ⟨hf.aff.sub hg.aff,fun C v => (hf.lim C v).sub (hg.lim C v)⟩

lemma sum {f : TestPrice K → J → ℝ}
    (hf : ∀ j, ContinuousPrice (fun b => f b j)) :
    ContinuousPrice (fun b => ∑ j, f b j) :=
  ⟨.sum _ fun j _ => (hf j).aff,fun C v => tendsto_finsetSum _ fun j _ => (hf j).lim C v⟩

lemma settle (hf : ContinuousPrice f) (hg : ContinuousPrice g)
    (C : PriceSystem K) (v : FinPlace K)
    (h : ∀ κ : ℝ, 0 < κ → ∀ Z : ScaledModel v κ, f Z.testPrice ≤ g Z.testPrice) :
    f C.C ≤ g C.C :=
  le_of_tendsto_of_tendsto (hf.lim C v) (hg.lim C v)
    (eventually_mem_nhdsWithin.mono fun κ hk =>
      TestPrice.transferLE (C.W_transfer v hk) f g hf.aff hg.aff (h κ hk))
end ContinuousPrice

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Fraction-free row exchanges strictly reduce the total lengths of the remaining tails.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix
omit [NumberField K]

def Starts (v : J → 𝓞 K) (i : J) := v i ≠ 0 ∧ ∀ k, k < i → v k = 0

lemma leading (ha : A₀.det ≠ 0) (i : J) : ∃ k, Starts (A₀ i) k := by
  let S := univ.filter (fun k => A₀ i k ≠ 0)
  have hn : S.Nonempty := by
    by_contra h
    apply ha
    apply det_eq_zero_of_row_eq_zero i
    exact fun j => by by_contra h'; exact h ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
  refine ⟨S.min' hn,(mem_filter.mp (min'_mem _ hn)).2,fun j hj => ?_⟩
  by_contra hh
  exact hj.not_ge (S.min'_le j (mem_filter.mpr ⟨mem_univ _,hh⟩))

def crossOut (A₀ : Matrix J J (𝓞 K)) (i j k : J) :=
  A₀.updateRow i (A₀ j k • A₀ i + (-A₀ i k) • A₀ j)

lemma cross_det (hij : j ≠ i) (ha : A₀.det ≠ 0) (hb : A₀ j k ≠ 0) :
    (crossOut A₀ i j k).det ≠ 0 := by
  rw [crossOut,det_updateRow_add,det_updateRow_smul,det_updateRow_smul,
    det_updateRow_eq_zero hij,updateRow_eq_self,mul_zero,add_zero]
  exact mul_ne_zero hb ha

omit [Fintype J] in
lemma cross_start (hi : Starts (A₀ i) k) (hj : Starts (A₀ j) k)
    {l : J} (hl : Starts ((crossOut A₀ i j k) i) l) : k < l := by
  by_contra! h
  apply hl.1
  rw [crossOut,updateRow_self,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  rcases h.eq_or_lt with rfl|h'
  · ring
  · rw [hi.2 _ h',hj.2 _ h',mul_zero,mul_zero,add_zero]

def tails (w : J → J) := ∑ i, (univ.filter fun k => w i ≤ k).card

lemma tails_lt {w w' : J → J} (he : ∀ k, k ≠ i → w' k = w k)
    (hi : w i < w' i) : tails w' < tails w := by
  refine sum_lt_sum (fun j _ => card_le_card (fun k h => mem_filter.mpr ⟨mem_univ _,?_⟩)) ?_
  · have h := (mem_filter.mp h).2
    by_cases hj : j=i
    · subst j; exact hi.le.trans h
    · rw [← he j hj]; exact h
  · refine ⟨i,mem_univ _,card_lt_card ⟨(fun _ h => mem_filter.mpr ⟨mem_univ _,hi.le.trans (mem_filter.mp h).2⟩),?_⟩⟩
    intro h
    exact hi.not_ge (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ (w i),le_rfl⟩))).2

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Control archimedean heights and depth labels through one cancellation.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix
omit [NumberField K]

def Capped (d : ℝ) (A₀ : Matrix J J (𝓞 K)) :=
  ∀ i j, ∀ σ : K →+* ℂ, ‖σ (A₀ i j : K)‖ ≤ exp d

omit [Fintype J] [LinearOrder J] in
lemma Capped.mono {c : ℝ} (ha : Capped d A₀) (hd : d ≤ c) : Capped c A₀ :=
  fun i j σ => (ha i j σ).trans (exp_le_exp.mpr hd)

omit [Fintype J] in
lemma Capped.cross (ha : Capped d A₀) (hd : 1 ≤ d) (i j k : J) :
    Capped (3*d) (crossOut A₀ i j k) := by
  intro u v σ
  by_cases hu : u=i
  · subst u
    simp only [crossOut,updateRow_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      map_add,
      map_mul,map_neg,neg_mul]
    apply (norm_add_le _ _).trans
    rw [norm_neg,norm_mul,norm_mul]
    have hb (a b c e : J) :
        ‖σ (A₀ a b)‖ * ‖σ (A₀ c e)‖ ≤ exp d * exp d :=
      mul_le_mul (ha a b σ) (ha c e σ) (norm_nonneg _) (exp_pos _).le
    refine (add_le_add (hb ..) (hb ..)).trans ?_
    rw [← two_mul,show 3*d=d+(d+d) by ring,exp_add,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp d,hd]) (by positivity)
  rw [crossOut,updateRow_ne hu]
  exact ha.mono (by linarith) u v σ

structure Closed (Q : ℝ → (J → 𝓞 K) → Prop) : Prop where
  mix {s t : ℝ} {x y : J → 𝓞 K} :
    s ≤ t → Q s x → Q t y → ∀ r z : 𝓞 K, Q s (r • x + z • y)

omit [Fintype J] in
lemma Closed.exchange {Q : ℝ → (J → 𝓞 K) → Prop} (h : Closed Q)
    (ha : ∀ a, Q (v₀ a) (A₀ a)) (hw : v₀ i ≤ v₀ j) (k : J) :
    ∀ a, Q (v₀ a) ((crossOut A₀ i j k) a) := by
  intro a
  by_cases he : a=i
  · subst a; rw [crossOut,updateRow_self]
    exact h.mix hw (ha _) (ha _) _ _
  rw [crossOut,updateRow_ne he]
  exact ha _

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Elimination in order of depth gives an integral row for each first pivot.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix
omit [NumberField K]

omit [Fintype J] in
lemma Starts.unique {y : J → 𝓞 K} (hi : Starts y i) (hj : Starts y j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.1 (hj.2 _ h)).elim
  · exact h
  · exact (hj.1 (hi.2 _ h)).elim

omit [Fintype J] [LinearOrder J] in
lemma collision {f : J → J} (hn : ¬Function.Injective f) (s : J → ℝ) :
    ∃ i j, j ≠ i ∧ s i ≤ s j ∧ f j = f i := by
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,h,hh⟩ := hn
  rcases le_total (s i) (s j) with he|he
  · exact ⟨i,j,hh.symm,he,h.symm⟩
  · exact ⟨j,i,hh,he,h⟩

lemma eliminate {Q : ℝ → (J → 𝓞 K) → Prop} (hQ : Closed Q) (n : ℕ)
    (hd : 1 ≤ d) (hA : Capped d A₀) (hdet : A₀.det ≠ 0)
    (hw : ∀ i, Q (v₀ i) (A₀ i)) {p : J → J} (hp : ∀ i, Starts (A₀ i) (p i))
    (hn : tails p ≤ n) :
    ∃ (B : Matrix J J (𝓞 K)) (e : Equiv.Perm J), Capped (d*3^n) B ∧
      ∀ i, Starts (B i) i ∧ Q (v₀ (e i)) (B i) := by
  induction n using Nat.strong_induction_on generalizing d A₀ p with
  | ind n ih =>
    by_cases hh : Function.Injective p
    · let e := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hh,rfl⟩)
      refine ⟨Matrix.of (fun i => A₀ (e.symm i)),e.symm,?_,fun i => ⟨?_,hw _⟩⟩
      · exact fun i j σ => hA.mono (le_mul_of_one_le_right (by linarith)
          (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))) _ _ _
      · have hi := hp (e.symm i)
        change Starts _ (e (e.symm i)) at hi
        rw [e.apply_symm_apply] at hi
        exact hi
    obtain ⟨i,j,hi,hj,hk⟩ := collision hh v₀
    have h₁ := hp i
    have h₂ : Starts (A₀ j) (p i) := hk ▸ hp j
    have h₃ := cross_det hi hdet h₂.1
    choose p' hp' using leading h₃
    have hh : tails p' < tails p := by
      refine tails_lt (i:=i) (fun k he => ?_) (cross_start h₁ h₂ (hp' i))
      have ht := hp' k
      rw [crossOut,updateRow_ne he] at ht
      exact ht.unique (hp k)
    have h₀ : n = n-1+1 := by omega
    have he := ih (n-1) (by omega) (show 1 ≤ 3*d by linarith) (hA.cross hd i j _)
      h₃ (hQ.exchange hw hj _) hp' (by omega)
    rw [show 3*d*3^(n-1) = d*3^n by
      conv_rhs => rw [h₀,pow_succ]
      ring] at he
    exact he

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Large residue characteristic makes all nonzero matched coefficients units.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix

open Width

lemma short_unit {x : 𝓞 K} (hx : x ≠ 0)
    (hs : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp d)
    (hp : d < 2 * start v) (τ : Gal(K/ℚ)) : ‖emb v τ x‖ = 1 := by
  let y := RingOfIntegers.mapRingHom τ.symm.toRingHom x
  rw [emb_norm]
  change v.abv (y:K) = 1
  apply (v.abv_eq_one_iff y).mpr
  intro h
  have he : y = 0 := Shaping.vanish_short ((Res.red_eq_zero v).mpr h)
    (fun σ => hs (σ.comp τ.symm.toRingHom)) (by
      rw [← exp_nat_mul,Nat.cast_ofNat]; exact exp_lt_exp.mpr hp)
  have hc : τ.symm (x : K) = 0 := congrArg (fun z : 𝓞 K => (z:K)) he
  exact hx (Subtype.ext (τ.symm.injective (hc.trans (map_zero _).symm)))

omit [NumberField K] in
lemma bounded_elimination {Q : ℝ → (J → 𝓞 K) → Prop} (hQ : Closed Q)
    (hd : 1 ≤ d) (hA : Capped d A₀) (hdet : A₀.det ≠ 0)
    (hw : ∀ i, Q (v₀ i) (A₀ i)) :
    ∃ (B : Matrix J J (𝓞 K)) (e : Equiv.Perm J),
      Capped (d*3^(Fintype.card J*Fintype.card J)) B ∧
      ∀ i, Starts (B i) i ∧ Q (v₀ (e i)) (B i) := by
  choose p hp using leading hdet
  apply eliminate hQ _ hd hA hdet hw hp
  exact (sum_le_card_nsmul _ _ (Fintype.card J)
    (fun _ _ => card_le_univ _)).trans_eq (by simp)

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
When a matched depth would fall below its original value, retain the coordinate row.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix
omit [NumberField K]

structure Docket (u : J → ℝ) (H : ℝ) (ok : 𝓞 K → Prop)
    (Q : ℝ → (J → 𝓞 K) → Prop) (saving : ℝ) where
  row : Matrix J J (𝓞 K)
  gain : J → ℝ
  bounds (j : J) : 0 ≤ gain j ∧ u j+2*gain j ≤ H
  first (i : J) : Starts (row i) i
  valid (i : J) : ok (row i i)
  depth (i : J) : Q (u i+2*gain i) (row i)
  total : saving ≤ 2*∑ i, gain i

lemma adjust {Q : ℝ → (J → 𝓞 K) → Prop} {ok : 𝓞 K → Prop}
    (h₀ : ok 1) (hQ : ∀ i, Q (u i) (Pi.single i 1))
    (ha : ∀ i, u i ≤ H) (hv : ∀ i, v₀ i ≤ H)
    (e : Equiv.Perm J) (hs : ∀ i, Starts (A₀ i) i ∧ Q (v₀ (e i)) (A₀ i))
    (ho : ∀ i, ok (A₀ i i)) :
    Nonempty (Docket u H ok Q (∑ i, (v₀ i-u i))) := by
  let row : Matrix J J (𝓞 K) := Matrix.of fun i =>
    if u i ≤ v₀ (e i) then A₀ i else Pi.single i (1:𝓞 K)
  let g := fun i => max 0 ((v₀ (e i)-u i)/2)
  have hi (i) : u i ≤ v₀ (e i) → u i + 2 * g i = v₀ (e i) := by
    intro h; dsimp [g]; rw [max_eq_right (by linarith)]; ring
  have hj (i) : ¬u i ≤ v₀ (e i) → u i+2*g i = u i := by
    intro h; dsimp [g]; rw [max_eq_left (by linarith)]; ring
  refine ⟨⟨row,g,fun i => ⟨le_max_left ..,?_⟩,?_,?_,?_,?_⟩⟩
  · by_cases h : u i ≤ v₀ (e i)
    · rw [hi i h]; exact hv _
    · rw [hj i h]; exact ha i
  · intro i
    change Starts (if u i ≤ v₀ (e i) then A₀ i else Pi.single i (1:𝓞 K)) i
    split
    · exact (hs i).1
    ·
      exact ⟨by simp,fun k hk => Pi.single_eq_of_ne hk.ne _⟩
  · intro i
    change ok ((if u i ≤ v₀ (e i) then A₀ i else Pi.single i (1:𝓞 K)) i)
    split
    · exact ho i
    · simpa using h₀
  · intro i
    change Q _ (if u i ≤ v₀ (e i) then A₀ i else Pi.single i (1:𝓞 K))
    split
    · next h => rw [hi i h]; exact (hs i).2
    · next h => rw [hj i h]; exact hQ i
  · rw [sum_sub_distrib,← Equiv.sum_comp e v₀,← sum_sub_distrib,mul_sum]
    exact sum_le_sum fun i _ => by
      dsimp [g]; linarith only [le_max_right 0 ((v₀ (e i)-u i)/2)]

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform bounds for determinants and adjugates of integral matrices.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix
omit [NumberField K]

def detScale (J : Type) [Fintype J] (d : ℝ) :=
  Nat.factorial (Fintype.card J) + (Fintype.card J:ℝ)*d

lemma Capped.det (h : Capped d A₀) (σ : K →+* ℂ) :
    ‖σ (A₀.det : K)‖ ≤ exp (detScale J d) := by
  let ρ := σ.comp (algebraMap (𝓞 K) K)
  change ‖ρ A₀.det‖ ≤ _
  rw [RingHom.map_det,det_apply,detScale,exp_add]
  apply (norm_sum_le _ _).trans
  simp only [norm_units_zsmul,norm_prod]
  have hf (p : Equiv.Perm J) :
      (∏ i, ‖(A₀.map ρ) (p i) i‖) ≤ exp (Fintype.card J*d) := by
    rw [exp_nat_mul]
    exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h (p i) i σ)).trans_eq
      (by rw [prod_const,card_univ])
  exact (sum_le_sum (s:=univ) (fun p _ => hf p)).trans (by
    rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (exp_pos _).le)

lemma Capped.adj (h : Capped d A₀) (hd : 0 ≤ d) :
    Capped (detScale J d) A₀.adjugate := by
  intro i j σ
  rw [adjugate_apply]
  apply Capped.det
  intro k l τ
  by_cases he : k=j
  · subst k
    rw [updateRow_self]
    by_cases hi : l=i
    · subst l; simpa using one_le_exp hd
    · simp [Pi.single_eq_of_ne hi,(exp_pos d).le]
  rw [updateRow_ne he]
  exact h _ _ _

omit [LinearOrder J] in
lemma Capped.mul {B : Matrix J J (𝓞 K)} {y : ℝ}
    (h : Capped d A₀) (hb : Capped y B) :
    Capped (Fintype.card J + (d+y)) (A₀*B) := by
  intro i j σ
  let ρ := σ.comp (algebraMap (𝓞 K) K)
  change ‖ρ ((A₀*B) i j)‖ ≤ _
  rw [Matrix.mul_apply,map_sum,exp_add]
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => exp (d+y)) fun k _ => ?_).trans ?_)
  · exact show ‖ρ (A₀ i k * B k j)‖ ≤ exp (d+y) by
      rw [map_mul,norm_mul,exp_add]
      exact mul_le_mul (h i k σ) (hb k j σ) (norm_nonneg _) (exp_pos _).le
  · rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
      (exp_pos _).le

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Express a high part supported by marked columns modulo rows readable at the normal depth.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix
omit [NumberField K]
variable {R₀ B : Matrix J J (𝓞 K)} {S : J → Prop} {τ : Gal(K/ℚ)}
  {x y : J → 𝓞 K}

def Marked (B : Matrix J J (𝓞 K)) (S : J → Prop) (x : J → 𝓞 K) :=
  ∀ j, (x ᵥ* B) j ≠ 0 → S j

def Ahead (B R₀ : Matrix J J (𝓞 K)) (S : J → Prop) (u : J → ℝ) (t : ℝ) (x : J → 𝓞 K) :=
  ∃ e : J → 𝓞 K, Marked B S e ∧ ∀ j, u j < t → (x ᵥ* R₀) j = e j

omit [LinearOrder J] in
lemma Marked.smul (h : Marked B S x) (r : 𝓞 K) : Marked B S (r • x) := by
  intro j hj
  rw [smul_vecMul,Pi.smul_apply,smul_eq_mul] at hj
  exact h j (right_ne_zero_of_mul hj)

omit [LinearOrder J] in
lemma Marked.add (h : Marked B S x) (hy : Marked B S y) : Marked B S (x+y) := by
  intro j hj
  by_cases hg : (x ᵥ* B) j = 0
  · rw [add_vecMul,Pi.add_apply,hg,zero_add] at hj
    exact hy j hj
  exact h j hg

omit [LinearOrder J] in
lemma ahead_closed : Closed (Ahead B R₀ S u) := by
  constructor
  rintro s t x y hst ⟨e,he,ha⟩ ⟨f,hf,hb⟩ r z
  refine ⟨r • e + z • f,(he.smul r).add (hf.smul z),fun j hj => ?_⟩
  simp only [add_vecMul,smul_vecMul,Pi.add_apply,Pi.smul_apply,ha j hj,hb j (hj.trans_le hst)]

lemma ahead_single (hR : R₀.IsLowerTriangular) (hu : Antitone u) (i : J) :
    Ahead B R₀ S u (u i) (Pi.single i 1) := by
  refine ⟨0,fun j h => (h (by simp)).elim,fun j hj => ?_⟩
  rw [single_vecMul,one_smul,Pi.zero_apply]
  exact hR (show i < j from lt_of_not_ge fun h => hj.not_ge (hu h))

lemma transport_row (i : J) :
    ((A₀ * R₀.adjugate) i ᵥ* R₀) = R₀.det • A₀ i := by
  funext j
  change ((A₀ * R₀.adjugate)*R₀) i j = _
  rw [Matrix.mul_assoc,adjugate_mul,Matrix.mul_smul,Matrix.mul_one]
  rfl

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
All jet depth lists are realized by integral rows with unit first coefficients.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix
variable {R₀ B : Matrix J J (𝓞 K)} {S : J → Prop} {τ : Gal(K/ℚ)}
  {x y : J → 𝓞 K}

open Width
variable {paid : J → Prop} {c : ℝ}

structure PivotBasis (B : Matrix J J (𝓞 K)) (S paid : J → Prop)
    (d : ℝ) (A₀ : Matrix J J (𝓞 K)) : Prop where
  lower : A₀.IsLowerTriangular
  diag (j : J) : A₀ j j ≠ 0
  bound : Capped d A₀
  hit (i : J) : paid i → Marked B S (A₀ i)
  idle (i : J) : ¬ paid i → A₀ i = Pi.single i 1

def promoted (u : J → ℝ) (H : ℝ) (paid : J → Prop) (i : J) := if paid i then H else u i
def profit (u : J → ℝ) (H : ℝ) (paid : J → Prop) := ∑ i, if paid i then H-u i else 0

omit [NumberField K] in
lemma PivotBasis.ahead (h : PivotBasis B S paid d A₀) (i : J) :
    Ahead B R₀ S u (promoted u H paid i) ((A₀*R₀.adjugate) i) := by
  unfold promoted
  by_cases hi : paid i
  · exact ⟨R₀.det • A₀ i,(h.hit i hi).smul _,fun j _ => by rw [transport_row]⟩
  rw [ite_eq_right hi]
  refine ⟨0,fun j h => (h (by simp)).elim,fun j hj => ?_⟩
  have hn : j ≠ i := fun he => by subst j; exact hj.false
  rw [transport_row,h.idle i hi,Pi.smul_apply,Pi.single_eq_of_ne hn,smul_zero,Pi.zero_apply]

def maxCost (J : Type) [Fintype J] (d c : ℝ) :=
  (Fintype.card J + (d+detScale J c))*3^(Fintype.card J*Fintype.card J)

lemma matched (h : PivotBasis B S paid d A₀) (hd : 1 ≤ d)
    (hR : R₀.IsLowerTriangular) (hr : R₀.det ≠ 0) (h₀ : 0 ≤ c) (hb : Capped c R₀)
    (hp : maxCost J d c < 2 * start v) (τ : Gal(K/ℚ))
    (hu : Antitone u) (ht : ∀ i, u i ≤ H) :
    Nonempty (Docket u H (fun r => ‖emb v τ r‖ = 1) (Ahead B R₀ S u) (profit u H paid)) := by
  have h₁ : (A₀*R₀.adjugate).det ≠ 0 := by
    rw [det_mul,det_adjugate]
    exact mul_ne_zero (h.lower.det_ne_zero_iff.mpr h.diag) (pow_ne_zero _ hr)
  have h₂ : 1 ≤ Fintype.card J + (d + detScale J c) := by
    have hh : 0 ≤ detScale J c := by unfold detScale; positivity
    exact le_trans hd ((le_add_of_nonneg_right hh).trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  obtain ⟨A,e,he,ha⟩ := bounded_elimination ahead_closed h₂
    (h.bound.mul (hb.adj h₀)) h₁ (h.ahead (u:=u) (H:=H))
  have hl (j) : ‖emb v τ (A j j)‖ = 1 := short_unit (ha j).1.1 (he j j) hp τ
  have hw (j) : promoted u H paid j ≤ H := by unfold promoted; split; exact le_rfl; exact ht j
  have heq : profit u H paid = ∑ i, (promoted u H paid i-u i) := by
    apply sum_congr rfl
    intro i _
    unfold promoted; split <;> simp
  rw [heq]
  exact adjust (by simp) (ahead_single hR hu) ht hw e ha hl

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Avoid every residue obstruction at once by evaluating a monic polynomial.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
open Polynomial
variable {p e : ℕ}

lemma dodge (hp : p.Prime) (he : e < p) {f : Polynomial ℤ} (hf : f.Monic)
    (hd : f.natDegree ≤ e) : ∃ i : ℕ, i ≤ e ∧ ¬ (p:ℤ) ∣ f.eval i := by
  let _ : Fact p.Prime := ⟨hp⟩
  let g := f.map (Int.castRingHom (ZMod p))
  have hg : g.Monic := hf.map _
  let s := (range (e+1)).image (fun i : ℕ => (i : ZMod p))
  have hs : s.card = e+1 := by
    rw [show s = _ from rfl,card_image_of_injOn,card_range]
    intro i hi j hj h
    have hi' : i < p := by have := mem_range.mp hi; omega
    have hj' : j < p := by have := mem_range.mp hj; omega
    exact (ZMod.val_natCast_of_lt hi').symm.trans
      ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt hj'))
  by_contra! h
  have hk : s.val ⊆ g.roots := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show x ∈ s from hx)
    rw [Polynomial.mem_roots hg.ne_zero,Polynomial.IsRoot]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      (h i (Nat.le_of_lt_succ (mem_range.mp hi)))
    have hv := Polynomial.eval_map_apply (p:=f) (Int.castRingHom (ZMod p)) (i:ℤ)
    rw [map_natCast] at hv
    exact hv.trans hz
  have := (card_le_degree_of_subset_roots hk).trans (Polynomial.natDegree_map_le.trans hd)
  omega

lemma nearby (hp : p.Prime) (he : finrank ℚ K < p) (x : 𝓞 K) :
    ∃ i : ℕ, i ≤ finrank ℚ K ∧ IsUnit (modO p (x+(i:𝓞 K))) := by
  let f := minpoly ℤ (-x)
  have hd : f.natDegree ≤ finrank ℚ K := by
    rw [← RingOfIntegers.rank]
    exact minpoly.natDegree_le _
  obtain ⟨i,hi,h⟩ := dodge hp he (minpoly.monic (Algebra.IsIntegral.isIntegral (-x))) hd
  have hu := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h).map
    (Int.castRingHom (ModO K p))
  rw [map_natCast,ModO.cast_self,isCoprime_zero_left] at hu
  have ha : (x+(i:𝓞 K)) ∣ (algebraMap ℤ (𝓞 K)) (f.eval i) := by
    let ρ := algebraMap ℤ (𝓞 K)
    have h₁ : (f.map ρ).eval (-x) = 0 := by
      rw [eval_map]
      exact minpoly.aeval _ _
    have h₂ := sub_dvd_eval_sub (ρ (i:ℤ)) (-x) (f.map ρ)
    rw [eval_map_apply,h₁,sub_zero,sub_neg_eq_add,add_comm,map_natCast] at h₂
    exact h₂
  refine ⟨i,hi,isUnit_of_dvd_unit (map_dvd (modO p) ha) ?_⟩
  simpa using hu

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Bounded integral perturbations let every backward substitution use a unit.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix
variable {R₀ B : Matrix J J (𝓞 K)} {S : J → Prop} {τ : Gal(K/ℚ)}
  {x y : J → 𝓞 K}

variable {p : ℕ}

lemma choose_unit (hp : p.Prime) (he : finrank ℚ K < p)
    {a : 𝓞 K} (ha : IsUnit (modO p a)) (b : 𝓞 K) :
    ∃ (r : 𝓞 K) (e : ℕ), IsUnit (modO p r) ∧ e ≤ finrank ℚ K ∧
      modO p (r*a + b + (e:𝓞 K)) = 0 := by
  obtain ⟨e,h₁,h₂⟩ := nearby hp he b
  obtain ⟨y,hy⟩ := ha
  obtain ⟨r,hr⟩ := modO_surjective (-modO p (b+(e:𝓞 K)) * ((y⁻¹ : (ModO K p)ˣ) : ModO K p))
  refine ⟨r,e,hr.symm ▸ (h₂.neg.mul (Units.isUnit _)),h₁,?_⟩
  rw [add_assoc,map_add,map_mul,hr,← hy,mul_assoc,Units.inv_mul,mul_one,neg_add_cancel]

def Corrects (R₀ : Matrix J J (𝓞 K)) (p : ℕ) (y : J → 𝓞 K)
    (S : Finset J) (x : J → 𝓞 K) (e : J → ℕ) : Prop :=
  (∀ k, k ∉ S → x k = 0 ∧ e k = 0) ∧ (∀ k, e k ≤ finrank ℚ K) ∧
    ∀ k ∈ S, IsUnit (modO p (x k)) ∧ modO p ((x ᵥ* R₀) k + y k + (e k:𝓞 K)) = 0

lemma backwards (hp : p.Prime) (he : finrank ℚ K < p) (ht : R₀.IsLowerTriangular)
    (y : J → 𝓞 K) (V : Finset J) (hu : ∀ k ∈ V, IsUnit (modO p (R₀ k k))) :
    ∃ x e, Corrects R₀ p y V x e := by
  induction V using Finset.induction_on_min with
  | empty => exact ⟨0,0,fun _ _ => ⟨rfl,rfl⟩,fun _ => Nat.zero_le _,by simp⟩
  | insert i V hi ih =>
    have hn : i ∉ V := fun h => (hi _ h).false
    obtain ⟨x,e,h₀,h₁,h₂⟩ := ih (fun k hk => hu k (mem_insert_of_mem hk))
    obtain ⟨r,a,hr,ha,hh⟩ := choose_unit hp he (hu i (mem_insert_self ..)) ((x ᵥ* R₀) i+y i)
    refine ⟨x + Pi.single i r,Function.update e i a,?_,?_,?_⟩
    · intro k hk
      have hn := not_or.mp (mt mem_insert.mpr hk)
      simp [Pi.single_eq_of_ne hn.1,Function.update_of_ne hn.1,(h₀ k hn.2).1,(h₀ k hn.2).2]
    · intro k
      by_cases hk : k=i
      · subst k; simpa using ha
      rw [Function.update_of_ne hk]; exact h₁ _
    · intro k hk
      rw [add_vecMul,single_vecMul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      rcases mem_insert.mp hk with rfl|hk
      · rw [Pi.single_eq_same,(h₀ _ hn).1,zero_add,Function.update_self,add_comm _ (r*_), add_assoc _ _ (y _)]
        exact ⟨hr,hh⟩
      · have hl := hi _ hk
        rw [Pi.single_eq_of_ne hl.ne',add_zero,Matrix.row_apply,ht hl,mul_zero,add_zero,Function.update_of_ne hl.ne']
        exact h₂ _ hk

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Construct one residue relation with every earlier coefficient invertible.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix
variable {R₀ B : Matrix J J (𝓞 K)} {S : J → Prop} {τ : Gal(K/ℚ)}
  {x y : J → 𝓞 K}
variable {p : ℕ} {π₀ : J → ℕ}

structure Relation (p : ℕ) (R₀ : Matrix J J (𝓞 K)) (j : J) (x : J → 𝓞 K) : Prop where
  diag : x j = 1
  past (k : J) : j < k → x k = 0
  valid (k : J) : k ≤ j → IsUnit (modO p (x k))
  zero (k : J) : modO p ((x ᵥ* R₀) k) = 0

omit [NumberField K] in
lemma before_zero (hr : R₀.IsLowerTriangular) (hx : ∀ k, j ≤ k → x k = 0)
    (h : j ≤ i) : (x ᵥ* R₀) i = 0 := by
  apply sum_eq_zero
  intro k _
  change x k * R₀ k i = 0
  rcases lt_or_ge k j with hk|hk
  · rw [hr (hk.trans_le h),mul_zero]
  · rw [hx k hk,zero_mul]

omit [NumberField K] in
lemma preserve (hx : x i = 0) : x ᵥ* R₀.updateRow i y = x ᵥ* R₀ := by
  funext k
  apply sum_congr rfl
  intro j _
  change x j * (R₀.updateRow i y) j k = x j * R₀ j k
  by_cases hj : j=i
  · subst j; rw [hx,zero_mul,zero_mul]
  rw [Matrix.updateRow_ne hj]

def adjustRow (y : J → 𝓞 K) (e : J → ℕ) (k : J) := y k+(e k:𝓞 K)

lemma relation_step (hr : R₀.IsLowerTriangular) (hm : R₀ j j = (p:𝓞 K))
    {e : J → ℕ} (hc : Corrects R₀ p (R₀ j) (univ.filter (· < j)) x e) :
    Relation p (R₀.updateRow j (adjustRow (R₀ j) e)) j (x+Pi.single j 1) := by
  have h₀ (k : J) (hk : j ≤ k) : x k = 0 ∧ e k = 0 :=
    hc.1 k (by simp [hk.not_gt])
  have hj := h₀ j le_rfl
  refine ⟨by simp [hj.1],?_,?_,?_⟩
  · exact fun k hk => by simp [(h₀ k hk.le).1,Pi.single_eq_of_ne hk.ne']
  · intro k hk
    rcases hk.eq_or_lt with rfl|hh
    · simp [hj.1]
    · rw [Pi.add_apply,Pi.single_eq_of_ne hh.ne,add_zero]
      exact (hc.2.2 k (mem_filter.mpr ⟨mem_univ _,hh⟩)).1
  · intro k
    rw [add_vecMul,preserve hj.1,single_vecMul,one_smul,Pi.add_apply,Matrix.row_apply,
      updateRow_self,adjustRow,← add_assoc]
    rcases lt_trichotomy k j with hk|rfl|hk
    · exact (hc.2.2 k (mem_filter.mpr ⟨mem_univ _,hk⟩)).2
    · simp [before_zero hr (fun k h => (h₀ k h).1) le_rfl,hm,hj.2,ModO.cast_self]
    · simp [before_zero hr (fun k h => (h₀ k h).1) hk.le,hr hk,(h₀ k hk.le).2]

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Split a residue gain among successive depths through a chosen coordinate.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix
omit [NumberField K]

variable [LocallyFiniteOrderBot J]
omit [Fintype J]
def past (u : J → ℝ) (H : ℝ) (i : J) :=
  if h : (Iio i).Nonempty then u ((Iio i).max' h) else H

lemma past_lower (hu : Antitone u) (hh : ∀ i, u i ≤ H) (i : J) :
    u i ≤ past u H i := by
  unfold past
  split
  · next h => exact hu (mem_Iio.mp (max'_mem (Iio i) h)).le
  · exact hh _

lemma past_upper (hh : ∀ i, u i ≤ H) (i : J) : past u H i ≤ H := by
  unfold past
  split
  · exact hh _
  · exact le_rfl

lemma past_le (hu : Antitone u) (hi : i < j) : past u H j ≤ u i := by
  have hn : (Iio j).Nonempty := ⟨i,mem_Iio.mpr hi⟩
  rw [past,dite_eq_left hn]
  exact hu (Finset.le_max' _ i (mem_Iio.mpr hi))

lemma sum_past (u : J → ℝ) (H : ℝ) (j : J) :
    ∑ i ∈ Iic j, (past u H i - u i) = H-u j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have he : Iic j = insert j (Iio j) := by
      ext k; simp only [mem_Iic,mem_insert,mem_Iio,le_iff_eq_or_lt]
    rw [he,sum_insert (by simp)]
    by_cases h : (Iio j).Nonempty
    · let a := (Iio j).max' h
      have ha : a < j := mem_Iio.mp (max'_mem _ h)
      have hi : Iio j = Iic a := by
        ext k
        exact ⟨fun hk => mem_Iic.mpr (Finset.le_max' _ _ hk),
          fun hk => mem_Iio.mpr ((mem_Iic.mp hk).trans_lt ha)⟩
      rw [hi,ih _ ha,past,dite_eq_left h]
      dsimp [a]
      ring
    rw [past,dite_eq_right h,not_nonempty_iff_eq_empty.mp h,sum_empty,add_zero]

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
One prime contributes exactly its full depth saving without choosing a splitting field.
-/
noncomputable section
namespace OrderTriple.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus SectorTap Module Jets Profile BProbe
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {b : Budget v.resPrime} {U : Prism v.resPrime K} {T : Jets.Frame Z.series U b}
  {s : Jets.Slot v.resPrime K} {a : ℕ} {D : Band}
  {X Y : Type} [Finite X] [Nonempty X] {A : Env X} {f : X → 𝓞 K}
variable {J R : Type} [Fintype J] [Fintype R] {u w z : J → ℝ}
variable [LinearOrder J] {A₀ : Matrix J J (𝓞 K)}
  {i j k : J} {v₀ : J → ℝ} {d : ℝ}
open Matrix
variable {R₀ B : Matrix J J (𝓞 K)} {S : J → Prop} {τ : Gal(K/ℚ)}
  {x y : J → 𝓞 K}
variable {p : ℕ} {π₀ : J → ℕ}

def ResAhead (R₀ : Matrix J J (𝓞 K)) (p : ℕ) (u : J → ℝ) (t : ℝ) (x : J → 𝓞 K) :=
  ∃ e : J → 𝓞 K, (∀ j, modO p ((e ᵥ* R₀) j) = 0) ∧ ∀ j, u j < t → x j = e j

omit [NumberField K] in
lemma res_single (i : J) : ResAhead R₀ p u (u i) (Pi.single i 1) := by
  refine ⟨0,fun j => by simp,fun j hj => ?_⟩
  exact Pi.single_eq_of_ne (fun h => by subst j; exact hj.false) _

lemma res_unit (hp : p.Prime) {a : 𝓞 K} (h : IsUnit (modO p a)) : a ≠ 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have : Nontrivial (ModO K p) := by
    rw [← Finite.one_lt_card_iff_nontrivial,ModO.card]
    exact one_lt_pow₀ hp.one_lt Module.finrank_pos.ne'
  intro he
  exact h.ne_zero (by rw [he,map_zero])

lemma residue_match [LocallyFiniteOrderBot J] (hp : p.Prime) (hx : Relation p R₀ j x)
    (hu : Antitone u) (hh : ∀ i, u i ≤ H) :
    Nonempty (Docket u H (fun r => IsUnit (modO p r)) (ResAhead R₀ p u) (H-u j)) := by
  let w := fun i => if i ≤ j then past u H i else u i
  let M : Matrix J J (𝓞 K) :=
    Matrix.of fun i => if i ≤ j then (fun k => if i ≤ k then x k else 0) else Pi.single i 1
  have hw (i) : w i ≤ H := by
    unfold w
    split
    · exact past_upper hh i
    · exact hh i
  have hl (i) : IsUnit (modO p (M i i)) := by
    by_cases hi : i ≤ j
    · simpa [M,hi] using hx.valid i hi
    · simp [M,hi]
  have hf (i : J) : Starts (M i) i ∧ ResAhead R₀ p u (w i) (M i) := by
    refine ⟨⟨res_unit hp (hl i),fun k hk => ?_⟩,?_⟩
    · by_cases hi : i ≤ j
      · simp [M,hi,hk.not_ge]
      · simp [M,hi,Pi.single_eq_of_ne hk.ne]
    · change ResAhead _ _ _ _ (if i ≤ j then (fun k => if i ≤ k then x k else 0)
        else Pi.single i 1)
      unfold w
      split
      · refine ⟨x,hx.zero,fun k hk => ?_⟩
        exact ite_eq_left (le_of_not_gt fun he => hk.not_ge (past_le hu he))
      · exact res_single _
  have he : H-u j = ∑ i, (w i-u i) := by
    rw [← sum_past u H j]
    have eq : Iic j = univ.filter (· ≤ j) := by ext; simp
    rw [eq,sum_filter]
    exact sum_congr rfl fun i _ => by dsimp [w]; split <;> simp
  rw [he]
  exact adjust (by simp) res_single hh hw (Equiv.refl _) hf hl

end OrderTriple.Polar
end
