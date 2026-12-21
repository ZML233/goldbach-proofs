import Conjectures.Erdos.Oai14OrderTriple.Matching3

/-
SPDX-License-Identifier: Apache-2.0
Integral row forms and recovery of literal values by the adjugate.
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

open Matrix
section
variable {D₀ E : Type*} [CommRing D₀] [AddCommGroup E] [Module D₀ E]
def mix (x : J → D₀) (f : J → E) := ∑ i, x i • f i

def enact (B : Matrix J J D₀) (f : J → E) (i : J) := mix (B i) f

lemma mix_add (x : J → D₀) (f g : J → E) : mix x (f + g) = mix x f + mix x g := by
  simp [mix,smul_add,sum_add_distrib]

lemma sub_mix (x y : J → D₀) (f : J → E) : mix (x-y) f = mix x f - mix y f := by
  simp [mix,sub_smul,sum_sub_distrib]

lemma mix_enact (x : J → D₀) (B : Matrix J J D₀) (f : J → E) :
    mix x (enact B f) = mix (x ᵥ* B) f := by
  simp only [mix,enact,Finset.smul_sum,vecMul_apply,dotProduct,col_apply,sum_smul,mul_smul]
  rw [sum_comm]

lemma enact_mul (B C : Matrix J J D₀) (f : J → E) :
    enact B (enact C f) = enact (B*C) f := by
  ext i
  exact mix_enact (B i) C f

lemma enact_adj [DecidableEq J] (B : Matrix J J D₀) (f : J → E) (i : J) :
    enact B.adjugate (enact B f) i = B.det • f i := by
  rw [enact_mul,adjugate_mul]
  simp [enact,mix,Matrix.one_apply,ite_smul]

lemma project [DecidableEq J] (x : J → D₀) (f : J → E) (i : J) :
    mix x f - ∑ j ∈ univ.erase i, x j • f j = x i • f i := by
  rw [sub_eq_iff_eq_add',sum_erase_add _ _ (mem_univ i)]; rfl
end

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Literal recovery and triangular cancellation at a fixed base depth.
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
open Matrix
variable {R₀ B : Matrix J J (𝓞 K)} {S : J → Prop} {c : Medium v} {p : ℕ}
  {x y : J → 𝓞 K} {F G Y₀ : J → W.Val (fun _ => 𝓞 K)} {d : ℝ}

lemma literal_mix (x : J → 𝓞 K) (hf : ∀ i, x i ≠ 0 → W.At (up h) (F i)) :
    W.At (up h) (mix x F) :=
  by
    unfold mix
    apply World.at_sum
    intro i _
    by_cases hi : x i = 0
    · simp [hi]
    exact (hf i hi).map fun _ z => x i*z

lemma invert_rows [DecidableEq J] (hb : B.det ≠ 0) (hF : ∀ i, W.At (up h) (enact B F i)) (i : J) :
    W.At (up h) (F i) := by
  apply Medium.scalar_of_factors hb
  rw [← enact_adj]
  exact literal_mix (B.adjugate i) (fun j _ => hF j)

lemma trim_mix (hf : ∀ i, c.sees T W I (d+u i) (F i)) (he : ∀ i, u i < t → x i = y i)
    (hy : c.sees T W I (d+t) (mix y F)) : c.sees T W I (d+t) (mix x F) := by
  have ha : c.sees T W I (d+t) (mix (x-y) F) := by
    apply Medium.linear
    intro i hi
    exact (hf i).atDepth (add_le_add_right (le_of_not_gt fun h => hi (sub_eq_zero.mpr (he i h))) _)
  rw [sub_mix] at ha
  simpa only [sub_add_cancel] using ha.add hy

lemma uncover [LinearOrder J] {i : J} (hx : Starts x i) (ho : c.good b (x i))
    (hy : c.sees T W I h (mix x F)) (ht : W.Typed I (F i)) (hz : W.At 0 (F i))
    (hf : ∀ j, i < j → c.sees T W I h (F j)) : c.sees T W I h (F i) := by
  apply Medium.sees.cancel _ ho ht hz
  rw [← project]
  apply hy.sub
  apply Medium.sees_sum
  intro j hj
  rcases (mem_erase.mp hj).1.lt_or_gt with h|h
  · rw [hx.2 _ h,zero_smul]; exact Medium.sees_zero
  exact (hf j h).smul _

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
The two kinds of matched rows at the forward endpoint.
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
open Matrix
variable {R₀ B : Matrix J J (𝓞 K)} {S : J → Prop} {c : Medium v} {p : ℕ}
  {x y : J → 𝓞 K} {F G Y₀ : J → W.Val (fun _ => 𝓞 K)} {d : ℝ}

lemma Ahead.hear (ha : Ahead B R₀ S u t x) (ht : t ≤ H)
    (hs : ∀ i, S i → c.sees T W I (d+H) (F i))
    (hf : ∀ i, c.sees T W I (d+u i) (enact B F i))
    (hg : ∀ i, c.sees T W I (d+H) (G i)) :
    c.sees T W I (d+t) (mix x (enact R₀ (enact B F) + G)) := by
  obtain ⟨e,he,he'⟩ := ha
  rw [mix_add,mix_enact]
  refine Medium.sees.add (trim_mix hf he' ?_) ?_
  · rw [mix_enact]
    exact (Medium.linear F _ (fun i hi => hs i (he i hi))).atDepth (by gcongr)
  exact (Medium.linear G _ (fun i _ => hg i)).atDepth (by gcongr)

lemma residue_vanish (hx : ∀ i, modO p (x i) = 0) :
    (Medium.res (v := v) p).sees T W I h (mix x F) := by
  have he : (fun a r => modO p (mix x F a r)) = (0 : W.Val (fun _ => ModO K p)) := by
    funext a r
    simp [mix,Finset.sum_apply,smul_eq_mul,hx]
  simp only [Medium.sees]
  rw [he]
  simp

lemma ResAhead.hear [LinearOrder J] (ha : ResAhead R₀ p u t x) (ht : t ≤ H)
    (hr : R₀.IsLowerTriangular) (hu : Antitone u)
    (hf : ∀ i, (Medium.res p).sees T W I (d+u i) (F i))
    (hg : ∀ i, (Medium.res p).sees T W I (d+H) (G i)) :
    (Medium.res p).sees T W I (d+t) (mix x (enact R₀ F + G)) := by
  obtain ⟨e,he,he'⟩ := ha
  rw [mix_add,mix_enact]
  refine Medium.sees.add (trim_mix hf ?_ (residue_vanish he))
    ((Medium.linear G _ (fun i _ => hg i)).atDepth (by gcongr))
  intro j hj
  rw [vecMul_apply,vecMul_apply]
  apply sum_congr rfl
  intro i _
  by_cases h : i < j
  · simp [hr h]
  rw [he' i (lt_of_le_of_lt (hu (le_of_not_gt h)) hj)]

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Arrays of typed integral forms on one sector, together with evaluation on a world.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}

structure ArrayOf (A : Env X) (I : Sector) (C J : Type) (K : Type) [Field K] [NumberField K] where
  out : X → C → J → 𝓞 K
  typed : A.Typed I out

namespace ArrayOf
omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable (F : ArrayOf A I C J K) (G : ArrayOf A' I C J K)
def act (B : Matrix J J (𝓞 K)) : ArrayOf A I C J K :=
  ⟨fun x a => enact B (F.out x a),F.typed.post (fun e a => enact B (e a))⟩

def left (A' : Env Y) : ArrayOf (A.prod A') I C J K :=
  ⟨fun x => F.out x.1,fun _ _ h => F.typed h.1⟩

def right (A : Env X) (G : ArrayOf A' I C J K) : ArrayOf (A.prod A') I C J K :=
  ⟨fun x => G.out x.2,fun _ _ h => G.typed h.2⟩

def both : ArrayOf (A.prod A') I C J K :=
  ⟨fun x => F.out x.1 + G.out x.2,fun _ _ h => congrArg₂ (· + ·) (F.typed h.1) (G.typed h.2)⟩

def val (x : W.Val (fun _ => X)) (a : C) (j : J) : W.Val (fun _ => 𝓞 K) :=
  fun i w => F.out (x i w) a j

omit [Fintype J] [Fintype C] in
lemma val_typed {x : W.Val (fun _ => X)} (hx : W.Assigns (fun _ => A) x) (a : C) (j : J) :
    W.Typed I (F.val x a j) := hx.typed (.of_forall fun _ => F.typed.post (fun e => e a j))

omit [Fintype C] in
lemma val_act (B : Matrix J J (𝓞 K)) (x : W.Val (fun _ => X)) (a : C) :
    (F.act B).val x a = enact B (F.val x a) := by
  funext j i w
  simp [act,val,enact,mix,Finset.sum_apply]

omit [Fintype C] [Fintype J] in
lemma val_both (x : W.Val (fun _ => X × Y)) (a : C) :
    (F.both G).val x a =
      F.val (W:=W) (fun i w => (x i w).1) a + G.val (W:=W) (fun i w => (x i w).2) a := rfl

end ArrayOf

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Tapping every row and interpolating three depth profiles on the same array.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
namespace ArrayOf
variable {F : ArrayOf A I C J K} {G : ArrayOf A' I C J K}

def monitor (F : ArrayOf A I C J K) {ι : Type} {l : Ultrafilter ι} (L : Series l) (d : C → ℝ) (u : J → ℝ) :
    Bill L A := univ.sup fun a => univ.sup fun j =>
  Read.tap (up (d a + u j)) (fun _ x => F.out x a j)

def heard (F : ArrayOf A I C J K) (d : C → ℝ) (u : J → ℝ) (x : W.Val (fun _ => X)) :=
  ∀ a j, W.At (up (d a + u j)) (F.val x a j)

lemma report {x : W.Val (fun _ => X)} :
    W.Sees (F.monitor Z.series d u) x ↔ W.Assigns (fun _ => A) x ∧ F.heard d u x := by
  simp only [monitor,World.sees_finset_sup,World.sees_tap,mem_univ,forall_true_left]
  exact and_congr_right fun ha => forall_congr' fun _ => by
    rw [and_iff_right ha]
    exact forall_congr' fun _ => and_iff_right ha

lemma below {E : Bill Z.series A} (hE : ∀ (W : World Z.series) (x : W.Val (fun _ => X)),
    W.Sees E x → F.heard d u x) : F.monitor Z.series d u ≤ E :=
  Read.le_iff.mpr fun W x h => report.mpr ⟨h.assigns,hE W x h⟩

lemma interpolated (hz : ∀ j, u j + w j = 2*z j) :
    Read.Interp (1/2) (F.monitor Z.series d u) (F.monitor Z.series d w)
      (F.monitor Z.series d z) := by
  unfold monitor
  refine Read.interp_finset_sup fun i _ => Read.interp_finset_sup fun j _ => ?_
  apply Read.interp_tap
  rw [← up_mul,← up_mul,← up_add]
  congr 1
  linarith only [hz j]

end ArrayOf

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Literal facts supplied by the two pairs of transformed coordinates.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
namespace ArrayOf
variable {F : ArrayOf A I C J K} {G : ArrayOf A' I C J K}

variable {x : W.Val (fun _ => X × Y)}

def cross (F : ArrayOf A I C J K) (G : ArrayOf A' I C J K)
    (B R₀ : Matrix J J (𝓞 K)) := ((F.act B).act R₀).both G

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Fintype C] in
lemma val_cross (a : C) :
    (F.cross G B R₀).val x a = enact R₀ ((F.act B).val (W:=W) (fun i w => (x i w).1) a) +
      G.val (W:=W) (fun i w => (x i w).2) a := by
  rw [cross,val_both,val_act]

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Fintype C] in
lemma forward [LinearOrder J] (hr : R₀.IsLowerTriangular) (hu : Antitone u)
    (ht : ∀ j, u j ≤ H)
    (hf : (F.act B).heard (W:=W) d u (fun i w => (x i w).1))
    (hg : G.heard (W:=W) d (fun _ => H) (fun i w => (x i w).2)) :
    (F.cross G B R₀).heard d u x := by
  intro a j
  rw [val_cross,Pi.add_apply]
  refine World.At.add (literal_mix (R₀ j) ?_) ((hg a j).cool (by simp [ht j]))
  intro i hi
  exact (hf a i).cool (by simp; exact hu (le_of_not_gt fun h => hi (hr h)))

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Fintype C] in
lemma backward (ht : ∀ j, u j ≤ H)
    (hf : F.heard (W:=W) d 0 (fun i w => (x i w).1))
    (hh : (F.cross G B R₀).heard d (fun j => H-u j) x) :
    G.heard (W:=W) d 0 (fun i w => (x i w).2) := by
  intro a j
  have he := hh a j
  rw [val_cross,val_act,enact_mul,Pi.add_apply] at he
  have hf' := literal_mix ((R₀*B) j) (fun i _ => hf a i)
  have h₁ := (he.cool (b:=up (d a + (0 : J → ℝ) j)) (by simp [ht j])).sub hf'
  simpa only [enact,add_sub_cancel_left] using h₁

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Fintype C] in
lemma recover [DecidableEq J] (hb : B.det ≠ 0) (hr : R₀.det ≠ 0)
    (hg : G.heard (W:=W) d (fun _ => h) (fun i w => (x i w).2))
    (hh : (F.cross G B R₀).heard d (fun _ => h) x) :
    F.heard (W:=W) d (fun _ => h) (fun i w => (x i w).1) := by
  intro a
  apply invert_rows hb
  intro i
  apply invert_rows hr _ i
  intro j
  have he := hh a j
  rw [val_cross,val_act,Pi.add_apply] at he
  simpa only [add_sub_cancel_right] using he.sub (hg a j)

end ArrayOf

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Comparing the common literal pair with both endpoint bases and their midpoint.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
namespace ArrayOf
variable {F : ArrayOf A I C J K} {G : ArrayOf A' I C J K}
variable {S : Bill Z.series A} {D₀ : Bill Z.series A'}
def charge (F : ArrayOf A I C J K) (S : Bill Z.series A) (d : C → ℝ) (u : J → ℝ) :=
  S ⊔ F.monitor Z.series d u

def face (F : ArrayOf A I C J K) (G : ArrayOf A' I C J K)
    (S : Bill Z.series A) (D₀ : Bill Z.series A') (B : Matrix J J (𝓞 K))
    (d : C → ℝ) (u : J → ℝ) (H : ℝ) :=
  ((F.act B).charge S d u).prod (G.charge D₀ d (fun _ => H))

def back (F : ArrayOf A I C J K) (G : ArrayOf A' I C J K)
    (S : Bill Z.series A) (D₀ : Bill Z.series A') (B R₀ : Matrix J J (𝓞 K))
    (d : C → ℝ) (u : J → ℝ) (H : ℝ) :=
  ((F.charge S d 0).prod D₀) ⊔ (F.cross G B R₀).monitor Z.series d (fun j => H-u j)

def common (F : ArrayOf A I C J K) (G : ArrayOf A' I C J K)
    (S : Bill Z.series A) (D₀ : Bill Z.series A') (B R₀ : Matrix J J (𝓞 K))
    (d : C → ℝ) (u : J → ℝ) (h : ℝ) :=
  S.prod (G.charge D₀ d (fun _ => h)) ⊔ (F.cross G B R₀).monitor Z.series d u

lemma face_common [LinearOrder J] (hr : R₀.IsLowerTriangular) (hu : Antitone u)
    (ht : ∀ j, u j ≤ H) :
    F.common G S D₀ B R₀ d u H ≤ F.face G S D₀ B d u H := by
  apply Read.le_iff.mpr
  intro W x hx
  obtain ⟨hl,hr'⟩ := World.sees_prod.mp hx
  obtain ⟨hs,hf⟩ := World.sees_sup.mp hl
  exact World.sees_sup.mpr ⟨World.sees_prod.mpr ⟨hs,hr'⟩,report.mpr
    ⟨hx.assigns,forward hr hu ht (report.mp hf).2 (report.mp (World.sees_sup.mp hr').2).2⟩⟩

lemma back_common (ht : ∀ j, u j ≤ H) :
    F.common G S D₀ B R₀ d (fun j => H-u j) 0 ≤ F.back G S D₀ B R₀ d u H := by
  apply Read.le_iff.mpr
  intro W x hx
  obtain ⟨hp,hh⟩ := World.sees_sup.mp hx
  obtain ⟨hl,hr⟩ := World.sees_prod.mp hp
  obtain ⟨hs,hf⟩ := World.sees_sup.mp hl
  refine World.sees_sup.mpr ⟨World.sees_prod.mpr ⟨hs,World.sees_sup.mpr ⟨hr,report.mpr
    ⟨hr.assigns,?_⟩⟩⟩,hh⟩
  exact backward (W:=W) (x:=x) ht (report.mp hf).2 (report.mp hh).2

lemma common_mid [DecidableEq J] (hb : B.det ≠ 0) (hr : R₀.det ≠ 0) :
    (F.charge S d (fun _ => h)).prod (G.charge D₀ d (fun _ => h)) ≤
      F.common G S D₀ B R₀ d (fun _ => h) h := by
  apply Read.le_iff.mpr
  intro W x hx
  obtain ⟨hp,hh⟩ := World.sees_sup.mp hx
  obtain ⟨hl,hg⟩ := World.sees_prod.mp hp
  refine World.sees_prod.mpr ⟨World.sees_sup.mpr ⟨hl,report.mpr ⟨hl.assigns,?_⟩⟩,hg⟩
  exact recover (W:=W) (x:=x) hb hr (report.mp (World.sees_sup.mp hg).2).2 (report.mp hh).2

end ArrayOf

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
The actual pair of endpoints interpolates the two coordinate arrays at half depth.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
namespace ArrayOf
variable {F : ArrayOf A I C J K} {G : ArrayOf A' I C J K}
variable {S : Bill Z.series A} {D₀ : Bill Z.series A'}

lemma cross_mid [LinearOrder J] (hb : B.det ≠ 0) (hr : R₀.det ≠ 0)
    (hl : R₀.IsLowerTriangular) (hu : Antitone u) (ht : ∀ j, u j ≤ H) :
    Read.Interp (1/2) (F.face G S D₀ B d u H) (F.back G S D₀ B R₀ d u H)
      ((F.charge S d (fun _ => H/2)).prod (G.charge D₀ d (fun _ => H/2))) := by
  refine Read.Interp.mono ?_ (face_common (F:=F) (G:=G) (S:=S) (D₀:=D₀) (B:=B) (d:=d) hl hu ht)
    (back_common (F:=F) (G:=G) (S:=S) (D₀:=D₀) (B:=B) (R₀:=R₀) (d:=d) ht)
    (common_mid (F:=F) (G:=G) (S:=S) (D₀:=D₀) (d:=d) (h:=H/2) hb hr)
  unfold common
  rw [Read.prod,Read.prod,Read.prod]
  apply Read.Interp.sup
  · refine (Read.interp_refl _ _).sup (Read.Interp.comap ?_ (.of_forall fun _ => Env.local_snd))
    exact (Read.interp_refl _ _).sup (interpolated (fun _ => by ring))
  exact interpolated fun _ => by ring

end ArrayOf

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
A forward claim and a triangular pivot for every row of a channel.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}

variable [LinearOrder J]
structure Voucher (B R₀ : Matrix J J (𝓞 K)) (u : J → ℝ) (H : ℝ)
    (b : Budget v.resPrime) (c : Medium v) (tag : J → Prop) (saving : ℝ) where
  row : Matrix J J (𝓞 K)
  gain : J → ℝ
  bounds (j : J) : 0 ≤ gain j ∧ u j+2*gain j ≤ H
  first (i : J) : Starts (row i) i
  valid (i : J) : c.good b (row i i)
  can (i : J) : Ahead B R₀ tag u (u i+2*gain i) (row i) ∨
    ∃ p, c = .res p ∧ ResAhead R₀ p u (u i+2*gain i) (row i)
  total : saving ≤ 2 * ∑ i, gain i

namespace Voucher
variable {c : Medium v} {tag : J → Prop} {saving : ℝ} {ok : 𝓞 K → Prop}
def of_marked (D : Docket u H ok (Ahead B R₀ tag u) saving) (hg : ∀ x, ok x → c.good b x) :
    Voucher B R₀ u H b c tag saving :=
  ⟨D.row,D.gain,D.bounds,D.first,fun i => hg _ (D.valid i),fun i => .inl (D.depth i),D.total⟩

def of_residue {p : ℕ} (D : Docket u H (fun x => IsUnit (modO p x)) (ResAhead R₀ p u) saving) :
    Voucher B R₀ u H b (.res p) tag saving :=
  ⟨D.row,D.gain,D.bounds,D.first,D.valid,fun i => .inr ⟨p,rfl,D.depth i⟩,D.total⟩

lemma forward (V : Voucher B R₀ u H b c tag saving)
    {F G : J → W.Val (fun _ => 𝓞 K)} {l : ℝ}
    (hl : R₀.IsLowerTriangular) (hu : Antitone u)
    (hs : ∀ i, tag i → c.sees T W I (l+H) (F i))
    (hf : ∀ i, c.sees T W I (l+u i) (enact B F i))
    (hg : ∀ i, c.sees T W I (l+H) (G i)) (i : J) :
    c.sees T W I (l+(u i+2*V.gain i)) (mix (V.row i) (enact R₀ (enact B F)+G)) := by
  rcases V.can i with h|⟨p,rfl,h⟩
  · exact h.hear (V.bounds i).2 hs hf hg
  · exact h.hear (V.bounds i).2 hl hu hf hg

end Voucher

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
The common auxiliary readings are row forms on the transformed array.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable [LinearOrder J] {c : R → Medium v} {tag : R → J → Prop} {saving : R → ℝ}
  {F : ArrayOf A I C J K} {G : ArrayOf A' I C J K}
  {S : Bill Z.series A} {D₀ : Bill Z.series A'}
abbrev Slips (B R₀ : Matrix J J (𝓞 K)) (u : J → ℝ) (H : ℝ)
    (b : Budget v.resPrime) (c : R → Medium v) (tag : R → J → Prop) (saving : R → ℝ) :=
  ∀ r, Voucher B R₀ u H b (c r) (tag r) (saving r)
namespace Slips
variable (V : Slips B R₀ u H b c tag saving)

def read (F : ArrayOf A I C J K) : Listens v A I (R × C × J) where
  medium p := c p.1
  out p x := (F.act (V p.1).row).out x p.2.1 p.2.2
  typed p := (F.act (V p.1).row).typed.post fun e => e p.2.1 p.2.2

omit [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Fintype R] [Fintype C] in
lemma restrict : Restrict (V.read (F.cross G B R₀)) (V.read G) := by
  refine ⟨fun _ => rfl,fun p => ?_⟩
  let F₁ := ((F.act B).act R₀).act (V p.1).row
  refine ⟨fun x => F₁.out x p.2.1 p.2.2,F₁.typed.post (fun e => e p.2.1 p.2.2),fun x y => ?_⟩
  exact mix_add ((V p.1).row p.2.2) (((F.act B).act R₀).out x p.2.1) (G.out y p.2.1)

def lift (d : C → ℝ) (u : J → ℝ) (p : R × C × J) := d p.2.1 + u p.2.2

def extra (C : Type) (p : R × C × J) := (V p.1).gain p.2.2

def mid (d : C → ℝ) (H : ℝ) : R × C × J → ℝ := lift d (fun _ => H/2)

def hot (d : C → ℝ) := (lift (R:=R) d u) + 2 • V.extra C

def cold (d : C → ℝ) (u : J → ℝ) (H : ℝ) : R × C × J → ℝ := lift d (fun j => H-u j)

omit [Fintype C] [Fintype R] in
lemma mean (d : C → ℝ) (p : R × C × J) :
    V.hot d p + cold d u H p = 2*(mid d H p + V.extra C p) := by
  simp only [hot,cold,mid,lift,Pi.add_apply,two_smul]; ring

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
The half-depth gain stays within the available jet frame.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable [LinearOrder J] {c : R → Medium v} {tag : R → J → Prop} {saving : R → ℝ}
  {F : ArrayOf A I C J K} {G : ArrayOf A' I C J K}
  {S : Bill Z.series A} {D₀ : Bill Z.series A'}
namespace Slips
variable (V : Slips B R₀ u H b c tag saving)


structure Range (b : Budget v.resPrime) (c : R → Medium v) (d : C → ℝ) (u : J → ℝ) (H h : ℝ) :
    Prop where
  lo (a : C) : 0 ≤ d a
  hi (a : C) : d a + H ≤ h
  inc (i : J) : 0 ≤ u i
  cap (i : J) : u i ≤ H
  room (r : R) : (c r).room b h

variable (hr : Range b c d u H h)
omit [Fintype R] [Fintype C] [Fintype J] [LinearOrder J] in
lemma Range.mid_bounds (hr : Range b c d u H h) (p : R × C × J) :
    mid d H p ∈ Set.Icc 0 h := by
  unfold mid lift
  constructor <;> linarith only [hr.lo p.2.1,hr.hi p.2.1,hr.inc p.2.2,hr.cap p.2.2]

include hr
omit [Fintype R] [Fintype C] [Nonempty X] [Finite X]
lemma scope_of {z : R × C × J → ℝ} (hz : ∀ p, z p ∈ Set.Icc 0 h) :
    (V.read F).scope b z :=
  fun p => ⟨(hz p).1,Medium.room_mono (hz p).2 (hr.room p.1)⟩

lemma hot_bounds (p : R × C × J) : V.hot d p ∈ Set.Icc 0 h := by
  simp only [hot,lift,extra,two_smul,Pi.add_apply]
  have he := (V p.1).bounds p.2.2
  constructor <;> linarith only [hr.lo p.2.1,hr.hi p.2.1,hr.inc p.2.2,he.1,he.2]

omit [Fintype J] [LinearOrder J] in
lemma cold_bounds (p : R × C × J) : cold d u H p ∈ Set.Icc 0 h := by
  unfold cold lift
  constructor <;> linarith only [hr.lo p.2.1,hr.hi p.2.1,hr.inc p.2.2,hr.cap p.2.2]

lemma extra_bounds (p : R × C × J) : ((mid d H : R × C × J → ℝ) + V.extra C) p ∈ Set.Icc 0 h := by
  have ha := V.mean d p
  rw [Pi.add_apply]
  constructor <;> linarith only [ha,(V.hot_bounds hr p).1,(V.hot_bounds hr p).2,
    (cold_bounds hr p).1,(cold_bounds hr p).2]

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
At baseline or at the reverse endpoint a literal tap supplies every channel.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable [LinearOrder J] {c : R → Medium v} {tag : R → J → Prop} {saving : R → ℝ}
  {F : ArrayOf A I C J K} {G : ArrayOf A' I C J K}
  {S : Bill Z.series A} {D₀ : Bill Z.series A'}
namespace Slips
variable (V : Slips B R₀ u H b c tag saving)


lemma uncovered {l : J → ℝ} {p : R × C × J → ℝ}
    (hp : ∀ i, p i = lift d l i) (h₀ : ∀ i, 0 ≤ p i) {E : Bill Z.series A}
    (he : F.monitor Z.series d l ≤ E)
    (hh : Monotone l) :
    (V.read F).check T p ≤ E := by
  apply Listens.enough _ h₀
  intro W x hx i
  have hf := (ArrayOf.report.mp (hx.mono he)).2
  rw [hp]
  change (c i.1).sees T W I (d i.2.1+l i.2.2)
    ((F.act (V i.1).row).val x i.2.1 i.2.2)
  rw [F.val_act]
  apply Medium.linear
  intro j hj
  have h : i.2.2 ≤ j := le_of_not_gt fun h => hj (((V i.1).first i.2.2).2 j h)
  exact Medium.from_at (F.val_typed hx.assigns _ _) ((hf _ _).cool (by simp [hh h]))

lemma baseline (hr : Range b c d u H h) :
    (V.read F).check T (mid d H) ≤ F.charge S d (fun _ => H/2) := by
  exact V.uncovered (l:=fun _ => H/2) (fun _ => rfl) (fun i => (hr.mid_bounds i).1)
    le_sup_right monotone_const

lemma reverse (hr : Range b c d u H h) (hu : Antitone u) :
    (V.read (F.cross G B R₀)).check T (cold d u H) ≤ F.back G S D₀ B R₀ d u H := by
  exact V.uncovered (l:=fun j => H-u j) (fun _ => rfl) (fun i => (cold_bounds hr i).1)
    le_sup_right (fun _ _ hij => sub_le_sub_left (hu hij) _)

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
The marked subspace and auxiliary residue kernels supply the forward readings.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable [LinearOrder J] {c : R → Medium v} {tag : R → J → Prop} {saving : R → ℝ}
  {F : ArrayOf A I C J K} {G : ArrayOf A' I C J K}
  {S : Bill Z.series A} {D₀ : Bill Z.series A'}
namespace Slips
variable (V : Slips B R₀ u H b c tag saving)


def Tagged (T : Jets.Frame Z.series U b) (c : R → Medium v) (tag : R → J → Prop)
    (F : ArrayOf A I C J K) (S : Bill Z.series A) (d : C → ℝ) (H : ℝ) :=
  ∀ (W : World Z.series) (x : W.Val (fun _ => X)), W.Sees S x →
    ∀ r a j, tag r j → (c r).sees T W I (d a + H) (F.val x a j)

lemma front (hr : Range b c d u H h) (hl : R₀.IsLowerTriangular) (hu : Antitone u)
    (hm : Tagged T c tag F S d H) :
    (V.read (F.cross G B R₀)).check T (V.hot d) ≤ F.face G S D₀ B d u H := by
  apply Listens.enough _ (fun i => (V.hot_bounds hr i).1)
  rintro W x hx ⟨r,a,i⟩
  obtain ⟨h₁,h₂⟩ := World.sees_prod.mp hx
  obtain ⟨hs,hf⟩ := World.sees_sup.mp h₁
  have ha := (ArrayOf.report.mp hf).2
  have hg := (ArrayOf.report.mp (World.sees_sup.mp h₂).2).2
  change (c r).sees T W I (V.hot d (r,a,i))
    (((F.cross G B R₀).act (V r).row).val x a i)
  have ht : V.hot d (r,a,i) = d a+(u i+2*(V r).gain i) := by
    simp only [hot,extra,lift,two_smul,Pi.add_apply]; ring
  rw [ht,ArrayOf.val_act,ArrayOf.val_cross,ArrayOf.val_act]
  refine (V r).forward hl hu (hm W _ hs r a) ?_ ?_ i
  · intro j
    rw [← ArrayOf.val_act]
    exact Medium.from_at ((F.act B).val_typed hs.assigns _ _) (ha a j)
  exact fun j => Medium.from_at (G.val_typed h₂.assigns _ _) (hg a j)

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
A lower bound for the two endpoints, retaining an independent blank factor with extra readings.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable [LinearOrder J] {c : R → Medium v} {tag : R → J → Prop} {saving : R → ℝ}
  {F : ArrayOf A I C J K} {G : ArrayOf A' I C J K}
  {S : Bill Z.series A} {D₀ : Bill Z.series A'}
namespace Slips
variable (V : Slips B R₀ u H b c tag saving)


def midPrice (F : ArrayOf A I C J K) (S : Bill Z.series A) (d : C → ℝ) (H : ℝ) :=
  F.charge S d (fun _ => H/2)

def price (F : ArrayOf A I C J K) (G : ArrayOf A' I C J K)
    (S : Bill Z.series A) (D₀ : Bill Z.series A') (B R₀ : Matrix J J (𝓞 K))
    (d : C → ℝ) (u : J → ℝ) (H : ℝ) :=
  (F.face G S D₀ B d u H).cost + (F.back G S D₀ B R₀ d u H).cost

lemma dual (hr : Range b c d u H h) (hb : B.det ≠ 0) (hd : R₀.det ≠ 0)
    (hl : R₀.IsLowerTriangular) (hu : Antitone u) (hm : Tagged T c tag F S d H) :
    let m := (midPrice F S d H).cost +
      (midPrice G D₀ d H ⊔ (V.read G).check T (mid d H + V.extra C)).cost
    m + m ≤ price F G S D₀ B R₀ d u H := by
  refine (V.restrict (F:=F) (G:=G)).bound
    (V.scope_of hr (V.hot_bounds hr)) (V.scope_of hr (cold_bounds hr))
    (V.extra_bounds hr) (V.mean d) ?_ (V.front hr hl hu hm) (V.reverse hr hu)
  exact ArrayOf.cross_mid hb hd hl hu hr.cap

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Pooling the auxiliary bills while allowing the original environment to vary with the candidate.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N : Type} [Fintype N] [Nonempty N] [LinearOrder J] 
  {c₁ : N → R → Medium v} {tag₁ : N → R → J → Prop} {save₁ : N → R → ℝ}
  {G : ArrayOf A' I C J K} {D₀ : Bill Z.series A'}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable (V : ∀ i, Slips (B₁ i) (R₁ i) u H b (c₁ i) (tag₁ i) (save₁ i))

def unionBill (T : Jets.Frame Z.series U b) (G : ArrayOf A' I C J K)
    (D₀ : Bill Z.series A') (d : C → ℝ) :=
  midPrice G D₀ d H ⊔ (Listens.joined fun i => (V i).read G).check T
    (Listens.pooled (mid d H) (fun i => (V i).extra C))

lemma lower {X₁ : N → Type} [∀ i, Finite (X₁ i)] [∀ i, Nonempty (X₁ i)]
    {A₁ : ∀ i, Env (X₁ i)} {F₁ : ∀ i, ArrayOf (A₁ i) I C J K}
    {S₁ : ∀ i, Bill Z.series (A₁ i)}
    (hr : ∀ i, Range b (c₁ i) d u H h) (hb : ∀ i, (B₁ i).det ≠ 0)
    (hd : ∀ i, (R₁ i).det ≠ 0) (hl : ∀ i, (R₁ i).IsLowerTriangular)
    (hu : Antitone u) (hm : ∀ i, Tagged T (c₁ i) (tag₁ i) (F₁ i) (S₁ i) d H)
    {g : Asymptotic Z.U} (he : g ≤ (unionBill V T G D₀ d).cost) :
    let s := ∑ i, ((midPrice (F₁ i) (S₁ i) d H).cost + g)
    s + s ≤ ∑ i, price (F₁ i) G (S₁ i) D₀ (B₁ i) (R₁ i) d u H :=
  gain_bound (fun i => (V i).read G)
    (fun j => ((hr (Classical.arbitrary N)).mid_bounds j).1)
    (fun i j => ((V i j.1).bounds j.2.2).1)
    (fun i => (V i).scope_of (hr i) ((V i).extra_bounds (hr i)))
    (fun i => (V i).baseline (hr i))
    (fun i => (V i).dual (hr i) (hb i) (hd i) (hl i) hu (hm i)) he

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Reading a pooled pivot after larger letter indices have been swept.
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
variable {C : Type} [Fintype C] [Finite Y] [Nonempty Y] {A' : Env Y} 
  {R₀ B : Matrix J J (𝓞 K)} {d : C → ℝ}
variable {N : Type} [Fintype N] [Nonempty N] [LinearOrder J] 
  {c₁ : N → R → Medium v} {tag₁ : N → R → J → Prop} {save₁ : N → R → ℝ}
  {G : ArrayOf A' I C J K} {D₀ : Bill Z.series A'}
  {B₁ R₁ : N → Matrix J J (𝓞 K)}
namespace Slips
variable (V : ∀ i, Slips (B₁ i) (R₁ i) u H b (c₁ i) (tag₁ i) (save₁ i))

def liftBy (H : ℝ) (N : Type) [Fintype N] : ℝ := H/2/Fintype.card N

omit [Nonempty N] [Fintype R] [Fintype C] in
lemma lift_range (hr : ∀ i, Range b (c₁ i) d u H h) (i : N) (r : R) (j : J) :
    (V i r).gain j / Fintype.card N ∈ Set.Icc 0 (liftBy H N) := by
  have he := (V i r).bounds j
  exact ⟨div_nonneg he.1 (Nat.cast_nonneg _),div_le_div_of_nonneg_right
    (by linarith only [he.2,(hr i).inc j]) (Nat.cast_nonneg _)⟩

omit [Nonempty N] in
lemma reclaim (hr : ∀ i, Range b (c₁ i) d u H h)
    {x : W.Val (fun _ => Y)} (hx : W.Sees (unionBill V T G D₀ d) x)
    (i : N) (r : R) (a : C) (j : J)
    (hp : ∀ k, j < k → W.At (up (d a+H/2+liftBy H N)) (G.val x a k)) :
    (c₁ i r).sees T W I (d a+H/2+(V i r).gain j / Fintype.card N) (G.val x a j) := by
  have h₀ : ∀ p : N × R × C × J,
      0 ≤ Listens.pooled (mid d H) (fun i => (V i).extra C) p :=
    fun p => add_nonneg ((hr p.1).mid_bounds p.2).1
      (lift_range V hr p.1 p.2.1 p.2.2.2).1
  obtain ⟨hm,he⟩ := World.sees_sup.mp hx
  have h₁ := ((Listens.report _ h₀).mp he).2 (i,r,a,j)
  change (c₁ i r).sees T W I (d a+H/2+(V i r).gain j / Fintype.card N)
    ((G.act (V i r).row).val x a j) at h₁
  rw [G.val_act] at h₁
  refine uncover ((V i r).first j) ((V i r).valid j) h₁ (G.val_typed hx.assigns a j) ?_ ?_
  · have hz := ((ArrayOf.report.mp (World.sees_sup.mp hm).2).2 a j)
    have hnn : 0 ≤ d a + H/2 := ((hr i).mid_bounds (r,a,j)).1
    exact hz.cool (by simp [hnn])
  intro k hk
  exact Medium.from_at (G.val_typed hx.assigns a k)
    ((hp k hk).cool (by simp [(lift_range V hr i r j).2]))

end Slips

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
Separating the environments and the common priors for two copies of the alphabet.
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
variable {D₁ : Type} [Fintype D₁] [DecidableEq J]
  {P Q : D₁ × J → Panel K q I} {M : Matrix D₁ D₁ (𝓞 K)}
  {B R₀ : Matrix J J (𝓞 K)} {d : D₁ → ℝ}
namespace Bridge
open Slips Matrix

def join (P Q : D₁ × J → Panel K q I) (x : D₁ × (J ⊕ J)) : Panel K q I :=
  Sum.elim (fun j => P (x.1,j)) (fun j => Q (x.1,j)) x.2

def sep (P Q : D₁ × J → Panel K q I) :
    Points (join P Q) ≃ Points P × Points Q where
  toFun x := (fun a => x (a.1,.inl a.2),fun a => x (a.1,.inr a.2))
  invFun x a := match a with
    | (i,.inl j) => x.1 (i,j)
    | (i,.inr j) => x.2 (i,j)
  left_inv := by intro x; funext a; rcases a with ⟨_,_|_⟩ <;> rfl

omit [DecidableEq J] [NumberField K] in
lemma sep_iso (P Q : D₁ × J → Panel K q I) :
    (floorEnv (join P Q)).IsIso ((floorEnv P).prod (floorEnv Q)) (sep P Q) := by
  intro _ _ _
  refine ⟨fun h => ⟨fun a => h (a.1,.inl a.2),fun a => h (a.1,.inr a.2)⟩,?_⟩
  rintro ⟨ha,hb⟩ ⟨i,j|j⟩
  · exact ha (i,j)
  exact hb (i,j)

omit [DecidableEq J] in
lemma joined_orders (x : W.Val (fun _ => Points (join P Q))) :
    W.Sees ((orders (join P Q) m h).read Z) x ↔
      W.Sees ((orders P m h).read Z) (fun i w => (sep P Q (x i w)).1) ∧
      W.Sees ((orders Q m h).read Z) (fun i w => (sep P Q (x i w)).2) := by
  simp only [orders,pool_read]
  refine Iff.trans sees_gather (Iff.trans ?_ (and_congr sees_gather sees_gather).symm)
  refine ⟨fun g => ⟨fun a => g (a.1,.inl a.2),fun a => g (a.1,.inr a.2)⟩,?_⟩
  rintro ⟨ha,hb⟩ ⟨i,j|j⟩
  · exact ha (i,j)
  exact hb (i,j)

end Bridge

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
The forward and reverse integral matrices on the doubled alphabet.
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
variable {D₁ : Type} [Fintype D₁] [DecidableEq J]
  {P Q : D₁ × J → Panel K q I} {M : Matrix D₁ D₁ (𝓞 K)}
  {B R₀ : Matrix J J (𝓞 K)} {d : D₁ → ℝ}
namespace Bridge
open Slips Matrix

def forwards (B : Matrix J J (𝓞 K)) : Matrix (J ⊕ J) (J ⊕ J) (𝓞 K) :=
  fromBlocks B 0 0 1

def backwardsMat (B R₀ : Matrix J J (𝓞 K)) : Matrix (J ⊕ J) (J ⊕ J) (𝓞 K) :=
  fromBlocks 1 0 (R₀*B) 1

def upPair (H : ℝ) (u : J → ℝ) : J ⊕ J → ℝ := Sum.elim u (fun _ => H)
def downPair (H : ℝ) (u : J → ℝ) : J ⊕ J → ℝ := Sum.elim (fun _ => 0) (fun j => H-u j)

omit [NumberField K] in
lemma first_unit (hb : IsUnit B) : IsUnit (forwards B) := by
  rw [Matrix.isUnit_iff_isUnit_det,forwards,det_fromBlocks_zero₂₁,det_one,mul_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hb

omit [NumberField K] in
lemma second_unit : IsUnit (backwardsMat B R₀) := by
  rw [Matrix.isUnit_iff_isUnit_det,backwardsMat,det_fromBlocks_zero₁₂]
  simp

variable {A₀ A₁ A₂ A₃ : Matrix J J (𝓞 K)} {x : J ⊕ J → 𝓞 K}

omit [DecidableEq J] [NumberField K] in
lemma left_block (j : J) :
    enact (fromBlocks A₀ A₁ A₂ A₃) x (.inl j) =
      enact A₀ (x ∘ Sum.inl) j + enact A₁ (x ∘ Sum.inr) j := by
  simp [enact,mix,Fintype.sum_sum_type]

omit [DecidableEq J] [NumberField K] in
lemma right_block (j : J) :
    enact (fromBlocks A₀ A₁ A₂ A₃) x (.inr j) =
      enact A₂ (x ∘ Sum.inl) j + enact A₃ (x ∘ Sum.inr) j := by
  simp [enact,mix,Fintype.sum_sum_type]

omit [NumberField K] in
lemma ident (x : J → 𝓞 K) (j : J) : enact (1 : Matrix J J (𝓞 K)) x j = x j := by
  simp [enact,mix,Matrix.one_apply]

omit [DecidableEq J] [NumberField K] in
lemma nil (x : J → 𝓞 K) (j : J) : enact (0 : Matrix J J (𝓞 K)) x j = 0 := by
  simp [enact,mix]

end Bridge

end OrderTriple.Polar
end

/-
SPDX-License-Identifier: Apache-2.0
After translating the two midpoints the blank price cancels, leaving the desired rebate.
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

lemma cancel_prices [Nonempty R] (f b r m₀ Δ : R → ℝ)
    {H a y D l ε scale base high midpaid bill : ℝ}
    (hs : 0 < scale)
    (ht : ∀ i, H/2*a - ε ≤ (m₀ i-b i)/scale)
    (hy : (H/2+l)*y - ε ≤ (midpaid-base)/scale)
    (hh : (high-base)/scale ≤ H*y + ε)
    (hc : bill/scale = l*(y+D) - (𝔼 i, Δ i)/2)
    (he : let s := ∑ i, (m₀ i + (midpaid-bill))
      s+s ≤ ∑ i, ((f i+high)+r i)) :
    ∑ i, (H*a+Δ i - ((f i-b i)/scale+(r i-(b i+base))/scale)) ≤
      Fintype.card R * (5*ε+2*l*D) := by
  have hm := div_le_div_of_nonneg_right he hs.le
  have hu := sum_le_sum (s:=univ) fun i _ => ht i
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_sub_distrib,
    ← Finset.sum_div,add_div,sub_div,mul_div_assoc] at hm hu ⊢
  have hv := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) (Fintype.card R))
  have hw := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (Fintype.card R))
  have hc' := congrArg ((Fintype.card R : ℝ)*·) hc
  have hn : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Fintype.expect_eq_sum_div_card,mul_sub,← mul_div_assoc _ _ (2:ℝ),mul_div_cancel₀ _ hn] at hc'
  simp only [sub_div] at hv hw
  linarith only [hm,hu,hv,hw,hc']

end OrderTriple.Polar
end
