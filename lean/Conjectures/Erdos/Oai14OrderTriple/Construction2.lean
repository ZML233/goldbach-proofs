import Conjectures.Erdos.Oai14OrderTriple.Shadows
import Conjectures.Erdos.Oai14OrderTriple.TreePrice

/-
SPDX-License-Identifier: Apache-2.0
Remembering the independent auxiliary assignment in a finite model extension.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {X Y Z : Type} {A : Env X} {B : Env Y} {C : Env Z}
variable {p : Y → X} {q : Z → Y}

def Separate (A : Env X) (B : Env Y) (p : Y → X) : Prop :=
  ∃ (U : Type) (D : Env U) (e : Y ≃ X × U), B.IsIso (A.prod D) e ∧ ∀ y, (e y).1 = p y

lemma separate_id (A : Env X) : Separate A A id := by
  refine ⟨PUnit,Env.atom default PUnit,(Equiv.prodPUnit X).symm,?_,fun _ => rfl⟩
  exact fun _ _ _ => ⟨fun h => ⟨h,fun _ => rfl⟩,And.left⟩

lemma separate_prod (A : Env X) (B : Env Y) : Separate A (A.prod B) Prod.fst :=
  ⟨Y,B,Equiv.refl _,fun _ _ _ => Iff.rfl,fun _ => rfl⟩

lemma Separate.comp (hp : Separate A B p) (hq : Separate B C q) :
    Separate A C (p ∘ q) := by
  obtain ⟨U,D,e,h,i⟩ := hp
  obtain ⟨V,E,f,k,j⟩ := hq
  refine ⟨U × V,D.prod E, f.trans ((Equiv.prodCongr e (Equiv.refl V)).trans
    (Equiv.prodAssoc X U V)),fun I z z' => ?_,fun z => (i (f z).1).trans (congrArg p (j z))⟩
  rw [k,Env.prod_rel,h,Env.prod_rel]
  exact and_assoc

lemma Separate.finite [Finite Y] [Nonempty Y] (hp : Separate A B p) :
    ∃ (U : Type) (_ : Finite U) (_ : Nonempty U) (D : Env U) (e : Y ≃ X × U),
      B.IsIso (A.prod D) e ∧ ∀ y, (e y).1 = p y := by
  obtain ⟨U,D,e,h,i⟩ := hp
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine ⟨U,Finite.of_surjective (fun z => (e z).2) ?_,⟨(e y).2⟩,D,e,h,i⟩
  intro u
  exact ⟨e.symm (p y,u),by simp⟩

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Realization with a translated temperature and the empty attachment used at a leaf.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap Width
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {η H κ s a d t ε ℓ J : ℝ} {I : Sector} {T l r : Layout} {g : Angle}
variable {U : Fan η T I} {v : FinPlace K}
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {A : Env X} {B : Env Y} {C : Env Z}

def Runs (R : Low K D) (U : Fan η T I) (H : ℝ) (f : T.Loc → X → Fin q → 𝓞 K)
    (o : X → Fin q → 𝓞 K) (P : Test K A) : Prop :=
  ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) {s : ℝ}, 0 ≤ s →
    ∀ (W : World L.series) (z : W.Val (fun _ => X)) (t : ℝ),
    W.Assigns (fun _ => A) z → (W.shift (up t)).Sees ((P.scale s).read L) z →
    Actual R W (s*H-t) U (fun i j w => f i (z j w)) (fun j w => o (z j w))

lemma Runs.works {P : Test K A} {f : T.Loc → X → Fin q → 𝓞 K} {o : X → Fin q → 𝓞 K}
    (hr : Runs R U H f o P) (hf : ∀ i, A.Typed (U.tag i) (f i))
    (L : ScaledModel v κ) (hs : 0 ≤ s) :
    (Readout.mk f o hf).Works R ((P.scale s).read L) (s*H) := by
  intro W z hz
  simpa only [sub_zero] using hr L hs W z 0 hz.assigns (by rw [up_zero,World.shift_zero]; exact hz)

lemma Runs.lower {P : Test K A} {f : T.Loc → X → Fin q → 𝓞 K} {o : X → Fin q → 𝓞 K}
    (hr : Runs R U (H+d) f o P) (hp : P.Taps) (hd : 0 ≤ d) :
    Runs R U H f o (lowerBy d P) := by
  intro v κ L s hs W z t ha hz
  have h := lower_transfer hp L (mul_nonneg hs hd) _ _ hz
  rw [World.shift_shift,← up_add] at h
  rw [show s*H-t=s*(H+d)-(t+s*d) by ring]
  exact hr L hs W z (t+s*d) ha h

lemma attach_empty (A : Env X) : Attach A id (0 : Test K A) 0 0 := by
  refine ⟨fun _ _ _ e => e,by simp [Test.Taps],?_⟩
  intro v κ L s hs
  simp only [map_zero,Test.read_zero,mul_zero]
  constructor
  · refine ⟨fun _ _ _ e => e,fun R => ?_⟩
    simp [Read.comap_id]
  · intro Z _ _ C
    refine ⟨fun _ _ _ e => e,fun R => ?_⟩
    simp [Read.comap_id,Read.left,Read.comap_bot (.of_forall fun _ => Env.local_fst)]

lemma warm_empty (A : Env X) (H : ℝ) : Warmth id (0 : Test K A) H :=
  by intro v κ L s hs d hd he W z hz h; exact h

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Pull a simulated subtree across fresh variables and splice two simulations at a double cut.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap Width
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {η H κ s a d t ε ℓ J : ℝ} {I : Sector} {T l r : Layout} {g : Angle}
variable {U : Fan η T I} {v : FinPlace K}
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {A : Env X} {B : Env Y} {C : Env Z}

variable {P : Test K A} {Q : Test K B} {p : Y → X}
variable {f : T.Loc → X → Fin q → 𝓞 K} {o : X → Fin q → 𝓞 K}

lemma Runs.pull (h : Runs R U H f o P) (hp : B.Local A p) (Q : Test K B) :
    Runs R U H (fun i => f i ∘ p) (o ∘ p) (P.pull hp + Q) := by
  intro v κ L s hs W z t ha hz
  rw [map_add,← Test.pull_scale,Test.read_add,Test.read_pull,World.sees_sup,
    World.sees_comap (.of_forall fun _ => hp)] at hz
  exact h L hs _ _ _ (ha.map (.of_forall fun _ => hp)) hz.1.2

lemma Runs.add (h : Runs R U H f o P) (Q : Test K A) : Runs R U H f o (Q+P) := by
  intro v κ L s hs W z t ha hz
  rw [map_add,Test.read_add,World.sees_sup] at hz
  exact h L hs _ _ _ ha hz.2

lemma Runs.join {V : Fan η l g.left} {V' : Fan η r g.right} {he : g.η = η}
    {f : (l.join r).Loc → X → Fin q → 𝓞 K} {a b : X → Fin q → 𝓞 K}
    {y : Y → Fin q → 𝓞 K}
    (ha : Runs R V H (fun i => f (Sum.inl i)) a P)
    (hb : Runs R V' H (fun i => f (Sum.inr i)) b P)
    (hp : B.Local A p) (hy : B.Typed g.mid y)
    (hh : Shadow g.cut H (fun x => (block R q).mul (a x) (b x)) p y Q) :
    Runs R (Fan.join g he V V') H (fun i => f i ∘ p) y (P.pull hp + Q) := by
  intro v κ L s hs W z t h hz
  rw [map_add,← Test.pull_scale,Test.read_add,Test.read_pull,World.sees_sup,
    World.sees_comap (.of_forall fun _ => hp)] at hz
  have h₁ := h.map (.of_forall fun _ => hp)
  rw [Actual]
  refine ⟨h.typed (.of_forall fun _ => hy),h.zero.map (fun _ => y),_,_,
    ha L hs W _ t h₁ hz.1.2,hb L hs W _ t h₁ hz.1.2,fun j => ?_⟩
  have ht := (hh.sees L hs (W.shift (up t)) z hz.2 j).shift (t:=-t) (by
    rw [up_neg,neg_neg,World.shift_at,sub_self]
    exact h.zero.map (fun _ x => (block R q).mul (a (p x)) (b (p x)) j - y x j))
  rw [up_neg,World.shift_shift,add_neg_cancel,World.shift_zero] at ht
  exact ht

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit overhead per vertex for multiplication and a choice of coordinates.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap Width
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {η H κ s a d t ε ℓ J : ℝ} {I : Sector} {T l r : Layout} {g : Angle}
variable {U : Fan η T I} {v : FinPlace K}
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {A : Env X} {B : Env Y} {C : Env Z}

structure BoxScale (R : Low K D) (q : ℕ) (d : ℝ) : Prop where
  pos : 0 ≤ d
  size : (q:ℝ) ≤ exp d
  delta (σ : K →+* ℂ) : ‖embO σ R.δ‖ ≤ exp d
  basis : ∃ b : Module.Basis (K →+* ℂ) ℤ (𝓞 K),
    (∀ (x : 𝓞 K) r, (∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp r) →
      ∀ i, |(b.equivFun x i : ℝ)| ≤ exp (r + d)) ∧
    ∀ (x : 𝓞 K) r, (∀ i, |(b.equivFun x i : ℝ)| ≤ exp r) →
      ∀ σ : K →+* ℂ, ‖σ x‖ ≤ exp (r + d)

lemma basis_at (R : Low K D) :
    ∀ᶠ d in atTop, ∀ q : ℕ, (q:ℝ) ≤ exp d → BoxScale R q d := by
  filter_upwards [sweep_basis K,eventually_ge_atTop (0:ℝ),
    eventually_all.mpr fun σ : K →+* ℂ => tendsto_exp_atTop.eventually
      (eventually_ge_atTop ‖embO σ R.δ‖)] with d hb hd hδ q hq
  exact ⟨hd,hq,hδ,hb⟩

lemma BoxScale.mul (h : BoxScale R q d)
    {x y : Fin q → 𝓞 K} {a b : ℝ} (hx : Small (exp a) x) (hy : Small (exp b) y) :
    Small (exp (a+b+3*d)) ((block R q).mul x y) := by
  intro k σ
  have ht (i j : Fin q) :
      ‖embO σ (twist (block R q) k i j)‖ ≤ exp d := by
    unfold twist
    split
    · rw [map_one,norm_one]
      exact one_le_exp_iff.mpr h.pos
    split
    · exact h.delta σ
    · rw [map_zero,norm_zero]
      exact (exp_pos _).le
  rw [Width.mul_sum,map_sum]
  refine (norm_sum_le_of_le _ (n:=fun _ => exp d * (exp d * (exp a * exp b))) ?_).trans ?_
  · intro i _
    rw [map_sum]
    refine (norm_sum_le_of_le _ (n:=fun _ => exp d * (exp a * exp b)) ?_).trans ?_
    · intro j _
      simp only [map_mul,norm_mul]
      exact mul_le_mul (ht i j)
        (mul_le_mul (hx i σ) (hy j σ) (norm_nonneg _) (exp_pos _).le)
        (by positivity) (exp_pos _).le
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h.size (by positivity)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h.size (by positivity)).trans_eq ?_
  simp only [← exp_add]
  congr 1
  ring

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Store an extension and its integral values. A single vertex enlarges the log bound by seven times d.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap Width
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {η H κ s a d t ε ℓ J : ℝ} {I : Sector} {T l r : Layout} {g : Angle}
variable {U : Fan η T I} {v : FinPlace K}
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {A : Env X} {B : Env Y} {C : Env Z}

structure Figure (K : Type) [Field K] (X : Type) (q : ℕ) where
  Y : Type
  [fin : Finite Y]
  [ne : Nonempty Y]
  env : Env Y
  p : Y → X
  out : Y → Fin q → 𝓞 K
  background : Test K env
  lo : ℝ
  hi : ℝ

instance (f : Figure K X q) : Finite f.Y := f.fin
instance (f : Figure K X q) : Nonempty f.Y := f.ne

structure Figure.Safe (F : Figure K X q) (A : Env X) (I : Sector) (H a ε : ℝ) : Prop where
  attach : Attach A F.p F.background F.lo F.hi
  warm : Warmth F.p F.background H
  spread : F.hi-F.lo ≤ ε
  typed : F.env.Typed I F.out
  small (x : F.Y) : Small (exp a) (F.out x)
  separate : Separate A F.env F.p

def vertexFee (K : Type) [Field K] [NumberField K] (q : ℕ) (H J d : ℝ) :=
  2 * levy (Nat.card (Fin q × (K →+* ℂ))) H 2 J d

lemma vertex (g : Angle) (h : BoxScale R q d) (hH : 0 ≤ H) (hJ : a+7*d ≤ J)
    (ha : 0 ≤ a) {f : X → Fin q → 𝓞 K}
    (hf : A.Typed g.all f) (hb : ∀ x, Small (exp (a+3*d)) (f x)) :
    ∃ F : Figure K X q, F.Safe A g.mid H (a+7*d) (vertexFee K q H J d) ∧
      Shadow g.cut H f F.p F.out F.background := by
  obtain ⟨b,hin,hout⟩ := h.basis
  have hd := h.pos
  have hg : g.cut.I.hi-g.cut.I.lo ≤ 2 := by
    change g.all.hi - g.all.lo ≤ 2
    linarith [g.all_hi,g.all_lo]
  obtain ⟨t,l,u,ht,hs,hw,hc⟩ := double_cut b hg hH (show 0 ≤ J by linarith) hd hf
    (r:=fun _ => a+3*d+d) (fun _ => by positivity) (fun _ => by linarith)
    (fun x j => hin _ _ (fun σ => hb x j σ))
  refine ⟨⟨_,_,Prod.fst ∘ Prod.fst,fun z => z.2.val b,t,l,u⟩,⟨ht,hw,hs,?_,?_,(separate_prod _ _).comp (separate_prod _ _)⟩,hc⟩
  · intro x y e
    exact congrArg (Box.val b) (e.2 le_rfl)
  · intro z j σ
    exact (hout _ _ (Box.val_bound b z.2 j) σ).trans (exp_le_exp.mpr (by ring_nf; exact le_rfl))

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Sequentially attach independent sets of auxiliary variables over an arbitrary ambient environment.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap Width
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {η H κ s a d t ε ℓ J : ℝ} {I : Sector} {T l r : Layout} {g : Angle}
variable {U : Fan η T I} {v : FinPlace K}
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {A : Env X} {B : Env Y} {C : Env Z}

structure Figure.Realizes (F : Figure K X q) (R : Low K D) (U : Fan η T I)
    (A : Env X) (f : T.Loc → X → Fin q → 𝓞 K) (H a ε : ℝ) : Prop extends
    F.Safe A I H a ε where
  run : Runs R U H (fun i => f i ∘ F.p) F.out F.background

variable {F : Figure K X q} {G : Figure K F.Y q} {a' ε' : ℝ}

lemma combine {V : Fan η l g.left} {V' : Fan η r g.right}
    {f : (l.join r).Loc → X → Fin q → 𝓞 K}
    (h : BoxScale R q d) (hH : 0 ≤ H) (hJ : a+a'+7*d ≤ J)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (he : g.η = η)
    (hF : F.Realizes R V A (fun i => f (.inl i)) H a ε)
    (hG : G.Realizes R V' F.env (fun i => f (.inr i) ∘ F.p) H a' ε') :
    ∃ M : Figure K X q, M.Realizes R (Fan.join g he V V') A f H
      (a+a'+7*d) (ε+ε'+vertexFee K q H J d) := by
  let y (z : G.Y) := (block R q).mul (F.out (G.p z)) (G.out z)
  have ht : G.env.Typed g.all y := by
    intro z z' e
    unfold y
    exact congrArg₂ (block R q).mul ((hF.typed.mono g.left_le).comp hG.attach.loc e) ((hG.typed.mono g.right_le) e)
  obtain ⟨M,hM,hc⟩ := vertex g h hH hJ (add_nonneg ha ha') ht
    (fun z => h.mul (hF.small (G.p z)) (hG.small z))
  have hf := hF.attach.comp hG.attach
  have hw : Warmth (F.p ∘ G.p) (F.background.pull hG.attach.loc + G.background) H := Warmth.comp hF.warm hG.warm hG.attach.loc
  have hp := hf.comp hM.attach
  refine ⟨⟨_,M.env,(F.p ∘ G.p) ∘ M.p,M.out,_,_,_⟩,
    ⟨⟨hp,Warmth.comp hw hM.warm hM.attach.loc,?_,hM.typed,hM.small,(hF.separate.comp hG.separate).comp hM.separate⟩,?_⟩⟩
  · change F.hi+G.hi+M.hi-(F.lo+G.lo+M.lo) ≤ _
    linarith [hF.spread,hG.spread,hM.spread]
  · exact Runs.join (f:=fun i => f i ∘ (F.p ∘ G.p))
      (Runs.pull hF.run hG.attach.loc G.background) (Runs.add hG.run (F.background.pull hG.attach.loc))
      hM.attach.loc hM.typed hc

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
A finite integral shadow of every gate, with total overhead summed over the tree.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus ProbeCalculus.SectorTap Width
variable {K : Type} [Field K] [NumberField K] {D q : ℕ} {R : Low K D}
variable {η H κ s a d t ε ℓ J : ℝ} {I : Sector} {T l r : Layout} {g : Angle}
variable {U : Fan η T I} {v : FinPlace K}
variable {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {A : Env X} {B : Env Y} {C : Env Z}

def Layout.joins : Layout → ℝ
  | .tip => 0
  | .join l r => l.joins + r.joins + 1

lemma Layout.joins_pos (T : Layout) : 0 ≤ T.joins := by
  induction T with
  | tip => exact le_rfl
  | join l r hl hr => rw [joins]; positivity

def chargeBox (T : Layout) (d : ℝ) (w : T.Loc → ℝ) :=
  ∑ i, w i + T.joins*(7*d)

lemma charge_pos (hd : 0 ≤ d) {w : T.Loc → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ chargeBox T d w := add_nonneg (sum_nonneg fun i _ => hw i) (mul_nonneg T.joins_pos (by positivity))

lemma charge_split (w : (l.join r).Loc → ℝ) :
    chargeBox (l.join r) d w =
      chargeBox l d (w ∘ Sum.inl) + chargeBox r d (w ∘ Sum.inr) + 7*d := by
  rw [chargeBox,Layout.sum_join,Layout.joins,chargeBox,chargeBox]
  change (∑ i : l.Loc, (w ∘ Sum.inl) i) + (∑ i : r.Loc, (w ∘ Sum.inr) i) + _ = _
  rw [add_mul,one_mul,add_mul]
  abel

lemma build_tree (U : Fan η T I) (h : BoxScale R q d) (hH : 0 ≤ H)
    {f : T.Loc → X → Fin q → 𝓞 K} (hf : ∀ i, A.Typed (U.tag i) (f i))
    {w : T.Loc → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i x, Small (exp (w i)) (f i x))
    (hJ : chargeBox T d w ≤ J) :
    ∃ F : Figure K X q, F.Realizes R U A f H (chargeBox T d w)
      (T.joins * vertexFee K q H J d) := by
  induction U generalizing X with
  | tip I hm =>
    have hw₀ : chargeBox .tip d w = w () := by
      unfold chargeBox
      rw [Layout.joins,zero_mul,add_zero]
      exact Fintype.sum_unique (f:=show Unit → ℝ from w)
    rw [hw₀,Layout.joins,zero_mul]
    refine ⟨⟨X,A,id,f (),0,0,0⟩,
      ⟨⟨attach_empty A,warm_empty A H,sub_self (0:ℝ) |>.le,hf (),hx (),separate_id A⟩,?_⟩⟩
    intro v κ L s hs W z t ha _
    rw [Actual]
    exact ⟨rfl,ha.typed (.of_forall fun _ => hf ()),ha.zero.map (fun _ => f ())⟩
  | @join l r g he V V' hl hr =>
    rw [charge_split] at hJ ⊢
    have h₁ := charge_pos h.pos (T:=l) (w:=w ∘ Sum.inl) (fun i => hw (.inl i))
    have h₂ := charge_pos h.pos (T:=r) (w:=w ∘ Sum.inr) (fun i => hw (.inr i))
    have hd := h.pos
    obtain ⟨F,hF⟩ := hl (A:=A) (f:=fun i => f (.inl i)) (w:=w ∘ Sum.inl)
      (fun i => hf (.inl i)) (fun i => hw (.inl i)) (fun i => hx (.inl i)) (by linarith)
    obtain ⟨G,hG⟩ := hr (A:=F.env) (f:=fun i => f (.inr i) ∘ F.p) (w:=w ∘ Sum.inr)
      (fun i => (hf (.inr i)).comp hF.attach.loc) (fun i => hw (.inr i))
      (fun i x => hx (.inr i) (F.p x)) (by linarith)
    rw [Layout.joins,add_mul,add_mul,one_mul]
    exact combine (f:=f) h hH hJ h₁ h₂ he hF hG

end OrderTriple.Tree
end

/-
SPDX-License-Identifier: Apache-2.0
Literal and finite output observations across a full sector, with simultaneous batch coordinates.
-/
noncomputable section
namespace OrderTriple.Tree
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Real hiding Angle
open Finset Filter Topology NumberField
open scoped Classical BigOperators Matrix
open ProbeCalculus
variable {K : Type} [Field K] [NumberField K] {q m : ℕ}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {I : Sector}
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
variable {f : X → Fin q → 𝓞 K} (hf : A.Typed I f) {h H : ℝ}

def literal (h : ℝ) : Test K A :=
  ∑ j : Fin q, Test.tap ⟨.full I,fun x => f x j,hf.post (fun z => z j),0⟩ h

lemma literal_read (h : ℝ) :
    (literal hf h).read L = Read.tap (up h) (fun _ => f) := by
  refine Read.ext fun W z ha => ?_
  simp only [literal,Test.read_sum,Test.read_tap,World.sees_finset_sup,World.sees_tap,
    Tap.sees_read,ha,true_and,mem_univ,forall_true_left,World.at_pi]
  refine forall_congr' fun j => ?_
  exact World.hasTapMod_iff_at (c:=.full I) (ha.typed (.of_forall fun _ =>
    hf.post (fun y => y j))) (ha.zero.map (fun _ x => f x j))

def reduce (m : ℕ) (y : Fin q → 𝓞 K) (j : Fin q) :=
  ModO.rep (RingOfIntegers.basis K) (modO m (y j))

def inspectAt (m : ℕ) (h H : ℝ) : Test K A :=
  literal hf h + literal (hf.post (reduce m)) H

lemma inspect_read (m : ℕ) (h H : ℝ) :
    (inspectAt hf m h H).read L =
      Read.tap (up h) (fun _ => f) ⊔
        Read.tap (up H) (fun _ x j => modO m (f x j)) := by
  rw [inspectAt,Test.read_add,literal_read,literal_read]
  congr 1
  refine Read.ext fun W z ha => ?_
  simp only [World.sees_tap,ha,true_and]
  refine ⟨fun hx => hx.of_factors (.of_forall fun i w y h => ?_),
    fun hx => hx.map (fun _ x j => ModO.rep (RingOfIntegers.basis K) (x j))⟩
  funext j
  simpa [reduce] using congrArg (modO m) (congrFun h j)

end OrderTriple.Tree
end
