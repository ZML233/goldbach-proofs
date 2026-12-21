import Conjectures.MathEncyclopedia.SerrePositiveModules.Reduction

-- SPDX-License-Identifier: Apache-2.0
namespace SerrePositiveModulesAux

section
/-!
Finite projective complexes. Using the total module with projections onto the homogeneous
parts lets us write permutations on tensor powers directly on homogeneous tensors.
-/
open Function TensorProduct
universe u
noncomputable section
namespace Serre

structure Ch (R : Type u) [CommRing R] where
  V : Type u
  [add : AddCommGroup V]
  [mod : Module R V]
  [finite : Module.Finite R V]
  [proj : Module.Projective R V]
  top : ℕ
  p : ℕ → V →ₗ[R] V
  pp : ∀ i j x, p i (p j x) = if i = j then p j x else 0
  total : ∀ x, ∑ i ∈ Finset.range (top+1), p i x = x
  d : V →ₗ[R] V
  dd : ∀ x, d (d x) = 0
  dz : ∀ x, d (p 0 x) = 0
  ds : ∀ i x, d (p (i+1) x) = p i (d x)

instance Ch.instAdd {R : Type u} [CommRing R] (obj : Ch R) : AddCommGroup obj.V := obj.add
instance Ch.instMod {R : Type u} [CommRing R] (obj : Ch R) : Module R obj.V := obj.mod
instance Ch.instFinite {R : Type u} [CommRing R] (obj : Ch R) : Module.Finite R obj.V := obj.finite
instance Ch.instProj {R : Type u} [CommRing R] (obj : Ch R) : Module.Projective R obj.V := obj.proj

namespace Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R}

def At (X : Ch R) (i : ℕ) (x : X.V) : Prop := X.p i x = x

lemma at_p (X : Ch R) (i : ℕ) (x : X.V) : X.At i (X.p i x) := by
  simp [At,pp]

lemma At.apply {j : ℕ} {x : X.V} (h : X.At j x) (i : ℕ) :
    X.p i x = if i = j then x else 0 := by
  conv => lhs; rhs; rw [← show X.p j x = x from h]
  rw [pp, show X.p j x = x from h]

lemma At.zero_of_ne {i j : ℕ} {x : X.V} (h : X.At j x) (hne : i ≠ j) :
    X.p i x = 0 := by rw [h.apply,if_neg hne]

lemma high (X : Ch R) {i : ℕ} (hi : X.top < i) (x : X.V) : X.p i x = 0 := by
  conv => lhs; rhs; rw [← X.total x]
  rw [map_sum]
  exact Finset.sum_eq_zero fun j hj => (X.at_p j x).zero_of_ne (by
    rw [Finset.mem_range] at hj
    omega)

lemma At.high {j : ℕ} {x : X.V} (h : X.At j x) (hj : X.top < j) : x = 0 :=
  (show X.p j x = x from h).symm.trans (X.high hj x)

lemma at_zero (X : Ch R) (i : ℕ) : X.At i 0 := map_zero _
lemma At.add {i : ℕ} {x y : X.V} (hx : X.At i x) (hy : X.At i y) : X.At i (x+y) := by
  unfold At at *
  rw [map_add,hx,hy]
lemma At.neg {i : ℕ} {x : X.V} (hx : X.At i x) : X.At i (-x) := by
  unfold At at *
  rw [map_neg,hx]
lemma At.sub {i : ℕ} {x y : X.V} (hx : X.At i x) (hy : X.At i y) : X.At i (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg
lemma At.smul {i : ℕ} {x : X.V} (hx : X.At i x) (a : R) : X.At i (a • x) := by
  unfold At at *
  rw [map_smul,hx]
lemma At.d {i : ℕ} {x : X.V} (hx : X.At (i+1) x) : X.At i (X.d x) := by
  unfold At at *
  rw [← ds,hx]
lemma At.d_zero {x : X.V} (hx : X.At 0 x) : X.d x = 0 := by
  exact (congrArg X.d (show X.p 0 x = x from hx)).symm.trans (X.dz x)
lemma At.d_pred {i : ℕ} {x : X.V} (hx : X.At i x) : X.At (i-1) (X.d x) := by
  cases i with
  | zero => rw [hx.d_zero]; exact X.at_zero _
  | succ _ => exact hx.d

lemma induction (X : Ch R) (P : X.V → Prop) (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x+y)) (h : ∀ i x, X.At i x → P x)
    (x : X.V) : P x := by
  rw [← X.total x]
  exact Finset.sum_induction _ _ (fun x y hx hy => hadd x y hx hy) h0
    (fun i _ => h i _ (X.at_p i x))

lemma lin_ext {A : Type u} [AddCommGroup A] [Module R A] (X : Ch R)
    {f g : X.V →ₗ[R] A} (h : ∀ i x, X.At i x → f x = g x) : f = g := by
  ext x
  exact X.induction (fun y => f y = g y) (by simp)
    (fun x y hx hy => by rw [map_add,map_add,hx,hy]) h x

def G (X : Ch R) (i : ℕ) : Submodule R X.V := LinearMap.range (X.p i)
lemma mem_G {i : ℕ} {x : X.V} : x ∈ X.G i ↔ X.At i x := by
  constructor
  · rintro ⟨x,rfl⟩
    exact X.at_p _ _
  · intro h
    exact ⟨x,h⟩

def projG (X : Ch R) (i : ℕ) : X.V →ₗ[R] X.G i := LinearMap.rangeRestrict (X.p i)
lemma retract (X : Ch R) (i : ℕ) : (X.projG i).comp (X.G i).subtype = LinearMap.id := by
  ext x
  exact mem_G.mp x.property
instance (X : Ch R) (i : ℕ) : Module.Projective R (X.G i) :=
  Module.Projective.of_split _ _ (X.retract i)
instance (X : Ch R) (i : ℕ) : Module.Finite R (X.G i) :=
  Module.Finite.of_surjective (X.projG i) fun x => ⟨x,Subtype.ext (mem_G.mp x.property)⟩

/-- The sign automorphism is defined over every commutative ground ring. -/
def J (X : Ch R) : X.V →ₗ[R] X.V := ∑ i ∈ Finset.range (X.top+1), (-1:R)^i • X.p i

lemma At.J {i : ℕ} {x : X.V} (hx : X.At i x) : X.J x = (-1:R)^i • x := by
  rw [Ch.J,LinearMap.sum_apply]
  by_cases hi : X.top < i
  · rw [hx.high hi]
    simp
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [LinearMap.smul_apply,hx.apply,if_pos rfl]
  · intro j _ h
    rw [LinearMap.smul_apply,hx.zero_of_ne h,smul_zero]

lemma JJ (X : Ch R) (x : X.V) : X.J (X.J x) = x := by
  refine X.induction (fun y => X.J (X.J y) = y) (by simp)
    (fun a b ha hb => by rw [map_add,map_add,ha,hb]) ?_ x
  intro i y hy
  rw [hy.J,map_smul,hy.J,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]

lemma dJ (X : Ch R) (x : X.V) : X.d (X.J x) = -X.J (X.d x) := by
  refine X.induction (fun y => X.d (X.J y) = -X.J (X.d y)) (by simp)
    (fun a b ha hb => by simp only [map_add,ha,hb,neg_add]) ?_ x
  rintro (_|i) y hy
  · rw [hy.J,map_smul,hy.d_zero,smul_zero,map_zero,neg_zero]
  · rw [hy.J,map_smul,hy.d.J,pow_succ,mul_neg_one,neg_smul]

structure Map (X Y : Ch R) (f : X.V →ₗ[R] Y.V) : Prop where
  deg : ∀ i x, X.At i x → Y.At i (f x)
  comm : ∀ x, Y.d (f x) = f (X.d x)

lemma Map.p {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (i : ℕ) (x : X.V) :
    Y.p i (f x) = f (X.p i x) := by
  refine X.induction (fun y => Y.p i (f y) = f (X.p i y)) (by simp)
    (fun a b ha hb => by simp only [map_add,ha,hb]) ?_ x
  intro j y hy
  rw [(hf.deg j y hy).apply,hy.apply]
  split <;> simp

lemma Map.J {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (x : X.V) :
    Y.J (f x) = f (X.J x) := by
  refine X.induction (fun y => Y.J (f y) = f (X.J y)) (by simp)
    (fun a b ha hb => by simp only [map_add,ha,hb]) ?_ x
  intro j y hy
  rw [(hf.deg j y hy).J,hy.J,map_smul]

lemma Map.comp {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V}
    (hg : Y.Map Z g) (hf : X.Map Y f) : X.Map Z (g.comp f) := by
  exact ⟨fun i x h => hg.deg _ _ (hf.deg _ _ h),fun x => by simp [hg.comm,hf.comm]⟩

lemma Map.id (X : Ch R) : X.Map X LinearMap.id := ⟨fun _ _ h => h,fun _ => rfl⟩
lemma Map.zero (X Y : Ch R) : X.Map Y 0 := ⟨fun i _ _ => Y.at_zero i,fun _ => (map_zero _).trans
    (LinearMap.zero_apply _).symm⟩

lemma Map.add {f g : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (hg : X.Map Y g) : X.Map Y (f+g) :=
  ⟨fun i x h => (hf.deg i x h).add (hg.deg i x h),fun _ => by simp [hf.comm,hg.comm]⟩
lemma Map.sub {f g : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (hg : X.Map Y g) : X.Map Y (f-g) :=
  ⟨fun i x h => (hf.deg i x h).sub (hg.deg i x h),fun _ => by simp [hf.comm,hg.comm]⟩
lemma Map.smul {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (a : R) : X.Map Y (a • f) :=
  ⟨fun i x h => (hf.deg i x h).smul _,fun _ => by simp [hf.comm]⟩

lemma Map.inv {e : X.V ≃ₗ[R] Y.V} (hf : X.Map Y e.toLinearMap) : Y.Map X e.symm.toLinearMap := by
  constructor
  · intro i x hx
    apply e.injective
    change e (X.p i (e.symm x)) = e (e.symm x)
    rw [show e (X.p i _) = Y.p i (e (e.symm x)) from (hf.p i (e.symm x)).symm,
      LinearEquiv.apply_symm_apply]
    exact hx
  · intro x
    apply e.injective
    change e (X.d (e.symm x)) = e (e.symm _)
    rw [show e (X.d _) = _ from (hf.comm (e.symm x)).symm]
    simp

end Ch
end Serre
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch

variable {R : Type u} [CommRing R] {X Y Z W : Ch R}

lemma tens_ind (X Y : Ch R) (P : X.V ⊗[R] Y.V → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a+b))
    (h : ∀ i j x y, X.At i x → Y.At j y → P (x ⊗ₜ[R] y))
    (u : X.V ⊗[R] Y.V) : P u := by
  induction u using TensorProduct.induction_on with
  | zero => exact h0
  | add _ _ ha hb => exact hadd _ _ ha hb
  | tmul x y =>
    refine X.induction (fun x => P (x ⊗ₜ[R] y)) (by rwa [zero_tmul])
      (fun a b ha hb => by rw [add_tmul]; exact hadd _ _ ha hb) ?_ x
    intro i x hx
    exact Y.induction (fun y => P (x ⊗ₜ[R] y)) (by rwa [tmul_zero])
      (fun a b ha hb => by rw [tmul_add]; exact hadd _ _ ha hb)
      (fun j y hy => h i j x y hx hy) y

lemma tens_ext {A : Type u} [AddCommGroup A] [Module R A] (X Y : Ch R)
    {f g : X.V ⊗[R] Y.V →ₗ[R] A}
    (h : ∀ i j x y, X.At i x → Y.At j y → f (x ⊗ₜ[R] y) = g (x ⊗ₜ[R] y)) :
    f = g := by
  apply LinearMap.ext
  exact tens_ind X Y (fun z => f z = g z) (by simp)
    (fun x y hx hy => by rw [map_add,map_add,hx,hy]) h

def tP (X Y : Ch R) (k : ℕ) : Module.End R (X.V ⊗[R] Y.V) :=
  ∑ i ∈ Finset.range (k+1), TensorProduct.map (X.p i) (Y.p (k-i))

lemma tP_apply {i j : ℕ} {x : X.V} {y : Y.V} (hx : X.At i x) (hy : Y.At j y) (k : ℕ) :
    X.tP Y k (x ⊗ₜ[R] y) = if k=i+j then x ⊗ₜ[R] y else 0 := by
  rw [tP,LinearMap.sum_apply]
  by_cases h : i ≤ k
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
    · rw [map_tmul,hx.apply,if_pos rfl,hy.apply]
      by_cases he : k=i+j
      · simp [he]
      · simp [he,show k-i ≠ j by omega]
    · intro r _ hne
      rw [map_tmul,hx.zero_of_ne hne,zero_tmul]
  · rw [if_neg (by omega : k ≠ i+j)]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [map_tmul, hx.zero_of_ne (show r ≠ i by omega),zero_tmul]

def tD (X Y : Ch R) : Module.End R (X.V ⊗[R] Y.V) :=
  TensorProduct.map X.d LinearMap.id + TensorProduct.map X.J Y.d

lemma tD_apply (X Y : Ch R) (x : X.V) (y : Y.V) :
    X.tD Y (x ⊗ₜ[R] y) = X.d x ⊗ₜ[R] y + X.J x ⊗ₜ[R] Y.d y := by
  simp [tD]

lemma tP_tD {i j : ℕ} {x : X.V} {y : Y.V} (hx : X.At i x) (hy : Y.At j y) (k : ℕ) :
    X.tP Y k (X.tD Y (x ⊗ₜ[R] y)) =
      if k+1=i+j then X.tD Y (x ⊗ₜ[R] y) else 0 := by
  have hl : X.tP Y k (X.d x ⊗ₜ[R] y) =
      if k+1=i+j then X.d x ⊗ₜ[R] y else 0 := by
    cases i with
    | zero => simp [hx.d_zero]
    | succ i =>
      rw [tP_apply hx.d hy]
      simp only [Nat.succ_add,Nat.succ_eq_add_one,add_left_inj]
  have hr : X.tP Y k (X.J x ⊗ₜ[R] Y.d y) =
      if k+1=i+j then X.J x ⊗ₜ[R] Y.d y else 0 := by
    cases j with
    | zero => simp [hy.d_zero]
    | succ j =>
      rw [hx.J,tP_apply (hx.smul _) hy.d]
      split <;> split <;> first | rfl | omega
  rw [tD_apply,map_add,hl,hr]
  split <;> simp

abbrev tens (X Y : Ch R) : Ch R where
  V := X.V ⊗[R] Y.V
  top := X.top + Y.top
  p := X.tP Y
  d := X.tD Y
  pp k l := tens_ind X Y (fun a => X.tP Y k (X.tP Y l a) =
      if k = l then X.tP Y l a else 0) (by simp)
    (fun a b ha hb => by rw [map_add,map_add,ha,hb]; split <;> simp) (by
      intro i j x y hx hy
      rw [tP_apply hx hy]
      by_cases h : l=i+j
      · rw [if_pos h,tP_apply hx hy,h]
      · simp [h])
  total := tens_ind X Y (fun a => ∑ k ∈ Finset.range (X.top+Y.top+1), X.tP Y k a = a)
    (by simp) (fun a b ha hb => by simp only [map_add,Finset.sum_add_distrib,ha,hb]) (by
      intro i j x y hx hy
      by_cases hi : X.top < i
      · simp [hx.high hi]
      by_cases hj : Y.top < j
      · simp [hy.high hj]
      simp [tP_apply hx hy,show i+j < X.top+Y.top+1 by omega])
  dd := tens_ind X Y (fun a => X.tD Y (X.tD Y a) = 0)
    (by simp) (fun a b ha hb => by rw [map_add,map_add,ha,hb,add_zero]) (by
      intro i j x y hx hy
      simp [tD_apply,dd,dJ,neg_tmul])
  dz := tens_ind X Y (fun a => X.tD Y (X.tP Y 0 a) = 0)
    (by simp) (fun a b ha hb => by rw [map_add,map_add,ha,hb,add_zero]) (by
      intro i j x y hx hy
      rw [tP_apply hx hy]
      split
      · have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        subst i j
        simp [tD_apply,hx.d_zero,hy.d_zero]
      · exact map_zero _)
  ds k := tens_ind X Y (fun a => X.tD Y (X.tP Y (k+1) a) = X.tP Y k (X.tD Y a))
    (by simp) (fun a b ha hb => by rw [map_add,map_add,ha,hb,map_add,map_add]) (by
      intro i j x y hx hy
      rw [tP_apply hx hy,tP_tD hx hy]
      split <;> simp)

lemma At.tmul {i j : ℕ} {x : X.V} {y : Y.V} (hx : X.At i x) (hy : Y.At j y) :
    (X.tens Y).At (i+j) (x ⊗ₜ[R] y) := (tP_apply hx hy _).trans (if_pos rfl)
lemma d_tmul (X Y : Ch R) (x : X.V) (y : Y.V) :
    (X.tens Y).d (x ⊗ₜ[R] y) = X.d x ⊗ₜ[R] y + X.J x ⊗ₜ[R] Y.d y :=
  tD_apply _ _ _ _

lemma At.J_tmul {i j : ℕ} {x : X.V} {y : Y.V} (hx : X.At i x) (hy : Y.At j y) :
    (X.tens Y).J (x ⊗ₜ[R] y) = X.J x ⊗ₜ[R] Y.J y := by
  rw [(hx.tmul hy).J,hx.J,hy.J,pow_add,← smul_tmul',tmul_smul,smul_smul]

lemma map_of_tensor (X Y Z : Ch R) {f : (X.tens Y).V →ₗ[R] Z.V}
    (hf : ∀ i j x y, X.At i x → Y.At j y → Z.At (i+j) (f (x ⊗ₜ[R] y)))
    (hd : ∀ i j x y, X.At i x → Y.At j y →
      Z.d (f (x ⊗ₜ[R] y)) = f ((X.tens Y).d (x ⊗ₜ[R] y))) :
    (X.tens Y).Map Z f := by
  refine ⟨?_,tens_ind X Y (fun a => Z.d (f a) = f ((X.tens Y).d a)) (by simp)
    (fun a b ha hb => by simp only [map_add,ha,hb]) hd⟩
  intro k a ha
  suffices Z.p k (f a) = f ((X.tens Y).p k a) from this.trans (congrArg f ha)
  refine tens_ind X Y (fun u => Z.p k (f u) = f ((X.tens Y).p k u)) (by simp)
    (fun a b ha hb => by simp only [map_add,ha,hb]) ?_ a
  intro i j x y hx hy
  rw [(hf i j x y hx hy).apply,(hx.tmul hy).apply]
  split <;> simp

lemma Map.tens {f : X.V →ₗ[R] Z.V} {g : Y.V →ₗ[R] W.V} (hf : X.Map Z f) (hg : Y.Map W g) :
    (X.tens Y).Map (Z.tens W) (TensorProduct.map f g) := by
  apply map_of_tensor
  · intro i j x y hx hy
    rw [map_tmul]
    exact (hf.deg i x hx).tmul (hg.deg j y hy)
  · intro i j x y hx hy
    simp only [map_tmul,tD_apply,map_add,hf.comm,hg.comm,hf.J]

end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch

variable {R : Type u} [CommRing R] {X Y Z W : Ch R}

structure Iso (X Y : Ch R) where
  e : X.V ≃ₗ[R] Y.V
  hom : X.Map Y e.toLinearMap

def Iso.refl (X : Ch R) : X.Iso X := ⟨LinearEquiv.refl _ _, Map.id X⟩
def Iso.symm (e : X.Iso Y) : Y.Iso X := ⟨e.e.symm,e.hom.inv⟩
def Iso.trans (e : X.Iso Y) (f : Y.Iso Z) : X.Iso Z :=
  ⟨e.e.trans f.e,f.hom.comp e.hom⟩
def Iso.tens (e : X.Iso Z) (f : Y.Iso W) : (X.tens Y).Iso (Z.tens W) :=
  ⟨TensorProduct.congr e.e f.e,e.hom.tens f.hom⟩

lemma Jpow {j : ℕ} {y : Y.V} (hy : Y.At j y) (i : ℕ) :
    (Y.J ^ i) y = (-1:R)^(i*j) • y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,ih,map_smul,hy.J,smul_smul,Nat.succ_mul,pow_add]

def swap (X Y : Ch R) : (X.tens Y).V →ₗ[R] (Y.tens X).V :=
  (TensorProduct.comm R X.V Y.V).toLinearMap.comp
    (∑ i ∈ Finset.range (X.top+1), TensorProduct.map (X.p i) (Y.J^i))

lemma At.swap {i j : ℕ} {x : X.V} {y : Y.V} (hx : X.At i x) (hy : Y.At j y) :
    X.swap Y (x ⊗ₜ[R] y) = (-1:R)^(i*j) • (y ⊗ₜ[R] x) := by
  by_cases hi : X.top < i
  · simp [hx.high hi]
  rw [Ch.swap,LinearMap.comp_apply,LinearMap.sum_apply,
    Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
  · rw [map_tmul,Jpow hy, hx.apply,if_pos rfl,LinearEquiv.coe_coe,
      comm_tmul,← smul_tmul']
  · intro k _ hk
    rw [map_tmul,hx.zero_of_ne hk,zero_tmul]

lemma swap_swap (X Y : Ch R) (x : (X.tens Y).V) : Y.swap X (X.swap Y x) = x := by
  refine tens_ind X Y (fun a => Y.swap X (X.swap Y a) = a) (by simp)
    (fun a b ha hb => by rw [map_add,map_add,ha,hb]) ?_ x
  intro i j x y hx hy
  rw [hx.swap hy,map_smul,hy.swap hx,smul_smul,Nat.mul_comm i j,← mul_pow,neg_mul_neg,
    one_mul,one_pow,one_smul]

lemma At.swap_d_left {i j : ℕ} {x : X.V} {y : Y.V} (hx : X.At i x) (hy : Y.At j y) :
    X.swap Y (X.d x ⊗ₜ[R] y) = (-1:R)^(i*j) • (Y.J y ⊗ₜ[R] X.d x) := by
  cases i with
  | zero => simp [hx.d_zero]
  | succ i =>
    rw [hx.d.swap hy,hy.J,← smul_tmul',smul_smul,Nat.succ_mul,pow_add,mul_assoc,
      ← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]

lemma At.swap_d_right {i j : ℕ} {x : X.V} {y : Y.V} (hx : X.At i x) (hy : Y.At j y) :
    X.swap Y (X.J x ⊗ₜ[R] Y.d y) = (-1:R)^(i*j) • (Y.d y ⊗ₜ[R] x) := by
  cases j with
  | zero => simp [hy.d_zero]
  | succ j =>
    rw [hx.J,← smul_tmul',map_smul,hx.swap hy.d,smul_smul,Nat.mul_succ,pow_add,mul_comm]

lemma swap_map (X Y : Ch R) : (X.tens Y).Map (Y.tens X) (X.swap Y) := by
  apply map_of_tensor
  · intro i j x y hx hy
    rw [hx.swap hy,add_comm]
    exact (hy.tmul hx).smul _
  · intro i j x y hx hy
    rw [hx.swap hy,map_smul,d_tmul,d_tmul,map_add,hx.swap_d_left hy,hx.swap_d_right hy,
      smul_add,add_comm]

def flip (X Y : Ch R) : (X.tens Y).Iso (Y.tens X) :=
  ⟨LinearEquiv.ofLinear (X.swap Y) (Y.swap X)
    (LinearMap.ext (swap_swap Y X)) (LinearMap.ext (swap_swap X Y)),swap_map X Y⟩

lemma tens_ind_at (X Y : Ch R) (k : ℕ) (P : (X.tens Y).V → Prop) (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a+b))
    (h : ∀ i j x y, X.At i x → Y.At j y → i+j=k → P (x ⊗ₜ[R] y))
    (u : (X.tens Y).V) (hu : (X.tens Y).At k u) : P u := by
  rw [← show _ = u from hu]
  refine tens_ind X Y (fun a => P (X.tP Y k a)) (by rwa [map_zero])
    (fun a b ha hb => by rw [map_add]; exact hadd _ _ ha hb) ?_ u
  intro i j x y hx hy
  rw [tP_apply hx hy]
  split
  · next he => exact h i j x y hx hy he.symm
  · exact h0

def assoc (X Y Z : Ch R) : ((X.tens Y).tens Z).Iso (X.tens (Y.tens Z)) where
  e := TensorProduct.assoc R X.V Y.V Z.V
  hom := by
    apply map_of_tensor
    · intro k l u z hu hz
      refine tens_ind_at X Y k (fun u => (X.tens (Y.tens Z)).At (k+l)
        ((TensorProduct.assoc R X.V Y.V Z.V) (u ⊗ₜ[R] z))) (by simp [At])
        (fun a b ha hb => by rw [add_tmul,map_add]; exact ha.add hb) ?_ u hu
      intro i j x y hx hy he
      rw [assoc_tmul,← he,add_assoc]
      exact hx.tmul (hy.tmul hz)
    · intro k l u z hu hz
      let e := TensorProduct.assoc R X.V Y.V Z.V
      change (X.tens (Y.tens Z)).d (e (u ⊗ₜ[R] z)) = e (((X.tens Y).tens Z).d (u ⊗ₜ[R] z))
      refine tens_ind X Y (fun a => (X.tens (Y.tens Z)).d (e (a ⊗ₜ[R] z)) =
          e (((X.tens Y).tens Z).d (a ⊗ₜ[R] z))) (by simp)
        (fun a b ha hb => by simp only [add_tmul,map_add,ha,hb]) ?_ u
      intro i j x y hx hy
      dsimp only [e]
      rw [assoc_tmul,d_tmul,d_tmul,d_tmul,d_tmul,hx.J_tmul hy,tmul_add,add_tmul,
        map_add,map_add,assoc_tmul,assoc_tmul,assoc_tmul,add_assoc]

end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R}

def cycles (X : Ch R) (n : ℕ) : Submodule R X.V := X.G n ⊓ LinearMap.ker X.d

lemma mem_cycles {i : ℕ} {x : X.V} : x ∈ X.cycles i ↔ X.At i x ∧ X.d x = 0 := by
  rw [cycles,Submodule.mem_inf,mem_G,LinearMap.mem_ker]

lemma cyc_at {i : ℕ} (x : X.cycles i) : X.At i x.val := (mem_cycles.mp x.property).1
lemma cyc_d {i : ℕ} (x : X.cycles i) : X.d x.val = 0 := (mem_cycles.mp x.property).2

def bdy (X : Ch R) (n : ℕ) : Submodule R (X.cycles n) :=
  (LinearMap.range X.d).comap (X.cycles n).subtype

abbrev H (X : Ch R) (n : ℕ) := X.cycles n ⧸ X.bdy n

def cl (X : Ch R) (n : ℕ) : X.cycles n →ₗ[R] X.H n := (X.bdy n).mkQ

lemma cl_surj (X : Ch R) (n : ℕ) : Surjective (X.cl n) := (X.bdy n).mkQ_surjective

lemma cl_zero {n : ℕ} (x : X.cycles n) : X.cl n x = 0 ↔ ∃ y, X.d y = x.val :=
  Submodule.Quotient.mk_eq_zero _

lemma cl_eq {n : ℕ} (x y : X.cycles n) : X.cl n x = X.cl n y ↔ ∃ z, X.d z = x.val - y.val := by
  rw [← sub_eq_zero,← map_sub,cl_zero]
  rfl

lemma cl_zero_at {n : ℕ} (x : X.cycles n) :
    X.cl n x = 0 ↔ ∃ y, X.At (n+1) y ∧ X.d y = x.val := by
  rw [cl_zero]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_, X.at_p (n+1) y, by rw [ds,hy]; exact cyc_at x⟩
  · rintro ⟨y,_,hy⟩
    exact ⟨y,hy⟩

lemma H_subsingleton_iff (X : Ch R) (n : ℕ) :
    Subsingleton (X.H n) ↔ ∀ x, X.At n x → X.d x = 0 → ∃ y, X.d y = x := by
  constructor
  · intro h x hx hd
    exact (cl_zero (X := X) (n := n) ⟨x,mem_cycles.mpr ⟨hx,hd⟩⟩).mp (Subsingleton.elim _ _)
  · intro h
    refine (subsingleton_iff_forall_eq 0).mpr ?_
    intro x
    obtain ⟨z,rfl⟩ := X.cl_surj n x
    exact (cl_zero z).mpr (h z.val (cyc_at z) (cyc_d z))

lemma H_high (X : Ch R) {n : ℕ} (hn : X.top < n) : Subsingleton (X.H n) :=
  (X.H_subsingleton_iff n).mpr fun x hx _ => ⟨0, by rw [map_zero,hx.high hn]⟩

def Acyclic (X : Ch R) : Prop := ∀ n, Subsingleton (X.H n)
def Closed (X : Ch R) : Prop := ∀ n, IsFiniteLength R (X.H n)
def Supported (X : Ch R) (I : Ideal R) : Prop := ∀ n, Over I (X.H n)

lemma Acyclic.closed (h : X.Acyclic) : X.Closed := by
  intro n
  have := h n
  rw [← Module.length_ne_top_iff,Module.length_eq_zero]
  exact ENat.zero_ne_top

lemma Acyclic.supported (h : X.Acyclic) (I : Ideal R) : X.Supported I := by
  intro n
  unfold Over
  rw [Module.annihilator_eq_top_iff.mpr (h n)]
  exact le_top.trans Ideal.le_radical

def Map.onCycles {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (n : ℕ) :
    X.cycles n →ₗ[R] Y.cycles n :=
  (f.comp (X.cycles n).subtype).codRestrict (Y.cycles n) fun x =>
    mem_cycles.mpr ⟨hf.deg _ _ (cyc_at x), by
      change Y.d (f x.val) = 0
      rw [hf.comm,cyc_d,map_zero]⟩

@[simp] lemma Map.onCycles_val {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (n : ℕ)
    (x : X.cycles n) : (hf.onCycles n x).val = f x.val := rfl

def Map.onH {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (n : ℕ) : X.H n →ₗ[R] Y.H n :=
  (X.bdy n).liftQ ((Y.cl n).comp (hf.onCycles n)) (by
    intro x hx
    obtain ⟨y,hy⟩ := (show ∃ y, X.d y = x.val from hx)
    rw [LinearMap.mem_ker,LinearMap.comp_apply,cl_zero,hf.onCycles_val]
    exact ⟨f y, by rw [hf.comm,hy]⟩)

@[simp] lemma Map.onH_cl {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (n : ℕ) (x : X.cycles n) :
    hf.onH n (X.cl n x) = Y.cl n (hf.onCycles n x) := rfl

lemma Map.onH_comp {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V}
    (hf : X.Map Y f) (hg : Y.Map Z g) (n : ℕ) (x : X.H n) :
    (hg.comp hf).onH n x = hg.onH n (hf.onH n x) := by
  obtain ⟨y,rfl⟩ := X.cl_surj n x
  rfl

lemma Map.onH_congr {f g : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (hg : X.Map Y g)
    (h : ∀ x, f x = g x) (n : ℕ) (x : X.H n) : hf.onH n x = hg.onH n x := by
  obtain ⟨y,rfl⟩ := X.cl_surj n x
  rw [hf.onH_cl,hg.onH_cl]
  exact congrArg (Y.cl n) (Subtype.ext (h _))

lemma Map.onH_id (X : Ch R) (n : ℕ) (x : X.H n) : (Map.id X).onH n x = x := by
  obtain ⟨y,rfl⟩ := X.cl_surj n x
  rfl

lemma Map.onH_zero (X Y : Ch R) (n : ℕ) (x : X.H n) : (Map.zero X Y).onH n x = 0 := by
  obtain ⟨y,rfl⟩ := X.cl_surj n x
  exact map_zero (Y.cl n)

def Iso.onH (e : X.Iso Y) (n : ℕ) : X.H n ≃ₗ[R] Y.H n :=
  LinearEquiv.ofLinear (e.hom.onH n) (e.symm.hom.onH n)
    (by
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply,← Map.onH_comp]
      exact (Map.onH_congr _ (Map.id Y) (fun y => e.e.apply_symm_apply y) n x).trans
        (Map.onH_id _ _ _))
    (by
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply,← Map.onH_comp]
      exact (Map.onH_congr _ (Map.id X) (fun y => e.e.symm_apply_apply y) n x).trans
        (Map.onH_id _ _ _))

lemma Iso.closed (e : X.Iso Y) (h : X.Closed) : Y.Closed :=
  fun n => (e.onH n).isFiniteLength (h n)

lemma Iso.supported {I : Ideal R} (e : X.Iso Y) (h : X.Supported I) : Y.Supported I :=
  fun n => (h n).of_surjective (e.onH n).toLinearMap (e.onH n).surjective

lemma Iso.acyclic (e : X.Iso Y) (h : X.Acyclic) : Y.Acyclic := by
  intro n
  have := h n
  exact (e.onH n).symm.toEquiv.subsingleton

end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R}

structure SE (X Y Z : Ch R) (f : X.V →ₗ[R] Y.V) (g : Y.V →ₗ[R] Z.V) : Prop where
  F : X.Map Y f
  G : Y.Map Z g
  inj : Injective f
  sur : Surjective g
  ex : Exact f g

namespace SE
variable {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V} (e : SE X Y Z f g)

include e

lemma gf (x : X.V) : g (f x) = 0 := (e.ex _).mpr ⟨x,rfl⟩

lemma lift_at {i : ℕ} {z : Z.V} (hz : Z.At i z) : ∃ y, Y.At i y ∧ g y = z := by
  obtain ⟨y,rfl⟩ := e.sur z
  exact ⟨_,Y.at_p i y,(e.G.p _ _).symm.trans hz⟩

lemma lift_ker {i : ℕ} {y : Y.V} (hy : Y.At i y) (h : g y = 0) :
    ∃ x, X.At i x ∧ f x = y := by
  obtain ⟨x,rfl⟩ := (e.ex y).mp h
  exact ⟨x,e.inj ((e.F.p _ _).symm.trans hy),rfl⟩

lemma lift_cycles {i : ℕ} {y : Y.cycles i} (h : g y.val = 0) :
    ∃ x : X.cycles i, f x.val = y.val := by
  obtain ⟨x,hx,he⟩ := e.lift_ker (cyc_at y) h
  have hd : X.d x = 0 := e.inj (by rw [← e.F.comm,he,cyc_d,map_zero])
  exact ⟨⟨x,mem_cycles.mpr ⟨hx,hd⟩⟩,he⟩

lemma ex_mid (n : ℕ) : Exact (e.F.onH n) (e.G.onH n) := by
  intro u
  constructor
  · obtain ⟨y,rfl⟩ := Y.cl_surj n u
    rw [Map.onH_cl,cl_zero_at]
    rintro ⟨z,hz,h⟩
    obtain ⟨w,hw,rfl⟩ := e.lift_at hz
    let y' : Y.cycles n := ⟨y.val - Y.d w,mem_cycles.mpr ⟨(cyc_at y).sub hw.d, by
      rw [map_sub,dd,cyc_d,sub_zero]⟩⟩
    have h' : g y'.val = 0 := by
      change g (y.val-Y.d w) = 0
      rw [map_sub,← e.G.comm,h,Map.onCycles_val,sub_self]
    obtain ⟨x,hx⟩ := e.lift_cycles h'
    refine ⟨X.cl n x, ?_⟩
    rw [Map.onH_cl,cl_eq,Map.onCycles_val,hx]
    exact ⟨-w,by change Y.d (-w) = y.val - Y.d w - y.val; rw [map_neg]; abel⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨x,rfl⟩ := X.cl_surj n a
    rw [Map.onH_cl,Map.onH_cl,cl_zero,Map.onCycles_val,Map.onCycles_val,e.gf]
    exact ⟨0,map_zero _⟩

lemma sur_zero : Surjective (e.G.onH 0) := by
  intro u
  obtain ⟨z,rfl⟩ := Z.cl_surj _ u
  obtain ⟨y,hy,h⟩ := e.lift_at (cyc_at z)
  let y' : Y.cycles 0 := ⟨y,mem_cycles.mpr ⟨hy,hy.d_zero⟩⟩
  exact ⟨Y.cl 0 y',congrArg (Z.cl 0) (show e.G.onCycles 0 y' = z from Subtype.ext h)⟩

def relates (e : SE X Y Z f g) {n : ℕ} (u : Z.H (n+1)) (v : X.H n) : Prop :=
  ∃ (z : Z.cycles (n+1)) (x : X.cycles n) (y : Y.V),
    Z.cl (n+1) z = u ∧ X.cl n x = v ∧ g y = z.val ∧ f x.val = Y.d y

lemma total {n : ℕ} (u : Z.H (n+1)) : ∃ v, e.relates u v := by
  obtain ⟨z,rfl⟩ := Z.cl_surj _ u
  obtain ⟨y,hy,he⟩ := e.lift_at (cyc_at z)
  let b : Y.cycles n := ⟨Y.d y,mem_cycles.mpr ⟨hy.d,Y.dd _⟩⟩
  have hb : g b.val = 0 := by
    change g (Y.d y) = 0
    rw [← e.G.comm,he,cyc_d]
  obtain ⟨x,hx⟩ := e.lift_cycles hb
  exact ⟨_,z,x,y,rfl,rfl,he,hx⟩

lemma unique {n : ℕ} {u : Z.H (n+1)} {v w : X.H n}
    (hv : e.relates u v) (hw : e.relates u w) : v = w := by
  obtain ⟨z,x,y,rfl,rfl,hgy,hfx⟩ := hv
  obtain ⟨z',x',y',he,rfl,hgy',hfx'⟩ := hw
  obtain ⟨a,ha⟩ := (cl_eq z' z).mp he
  obtain ⟨b,rfl⟩ := e.sur a
  have hb : g (y'-y-Y.d b) = 0 := by
    rw [map_sub,map_sub,hgy',hgy,← e.G.comm,ha,sub_self]
  obtain ⟨c,hc⟩ := (e.ex _).mp hb
  symm
  apply (cl_eq _ _).mpr
  refine ⟨c,e.inj ?_⟩
  rw [← e.F.comm,hc,map_sub,map_sub,dd,sub_zero,map_sub,hfx',hfx]

def delta (e : SE X Y Z f g) (n : ℕ) : Z.H (n+1) →ₗ[R] X.H n where
  toFun u := (e.total u).choose
  map_add' u v := by
    apply e.unique (e.total (u+v)).choose_spec
    obtain ⟨z,x,y,hz,hx,hg,hf⟩ := (e.total u).choose_spec
    obtain ⟨z',x',y',hz',hx',hg',hf'⟩ := (e.total v).choose_spec
    exact ⟨z+z',x+x',y+y', by rw [map_add,hz,hz'], by rw [map_add,hx,hx'],
      by rw [map_add,hg,hg'];rfl, by simp [map_add,hf,hf']⟩
  map_smul' r u := by
    apply e.unique (e.total (r • u)).choose_spec
    obtain ⟨z,x,y,hz,hx,hg,hf⟩ := (e.total u).choose_spec
    exact ⟨r • z,r • x,r • y,by rw [map_smul,hz],by rw [map_smul,hx];rfl,
      by rw [map_smul,hg];rfl,by simp [hf]⟩

lemma delta_spec {n : ℕ} (u : Z.H (n+1)) : e.relates u (e.delta n u) :=
  (e.total u).choose_spec

lemma delta_eq {n : ℕ} (z : Z.cycles (n+1)) (x : X.cycles n) (y : Y.V)
    (hg : g y = z.val) (hf : f x.val = Y.d y) : e.delta n (Z.cl (n+1) z) = X.cl n x :=
  e.unique (e.delta_spec _) ⟨z,x,y,rfl,rfl,hg,hf⟩

lemma ex_left (n : ℕ) : Exact (e.delta n) (e.F.onH n) := by
  intro u
  constructor
  · obtain ⟨x,rfl⟩ := X.cl_surj _ u
    rw [Map.onH_cl,cl_zero_at]
    rintro ⟨y,hy,he⟩
    let z : Z.cycles (n+1) := ⟨g y,mem_cycles.mpr ⟨e.G.deg _ _ hy,by
      rw [e.G.comm,he,Map.onCycles_val,e.gf]⟩⟩
    exact ⟨_,e.delta_eq z x y rfl he.symm⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨z,x,y,_,he,_,hf⟩ := e.delta_spec v
    rw [← he,Map.onH_cl,cl_zero,Map.onCycles_val]
    exact ⟨y,hf.symm⟩

lemma ex_right (n : ℕ) : Exact (e.G.onH (n+1)) (e.delta n) := by
  intro u
  constructor
  · intro hu
    obtain ⟨z,x,y,hz,hx,hg,hf⟩ := e.delta_spec u
    obtain ⟨a,ha,he⟩ := (cl_zero_at x).mp (hx.trans hu)
    let y' : Y.cycles (n+1) := ⟨Y.p (n+1) (y-f a),mem_cycles.mpr
      ⟨Y.at_p _ _,by rw [ds,map_sub,e.F.comm,he,hf,sub_self,map_zero]⟩⟩
    have h : e.G.onCycles (n+1) y' = z := by
      apply Subtype.ext
      change g (Y.p (n+1) (y-f a)) = z.val
      rw [← e.G.p,map_sub,e.gf,sub_zero,hg]
      exact cyc_at z
    exact ⟨Y.cl (n+1) y',by rw [Map.onH_cl,h,hz]⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨y,rfl⟩ := Y.cl_surj _ v
    rw [Map.onH_cl, e.delta_eq _ (0 : X.cycles n) y.val rfl (by simp [cyc_d]),map_zero]

end SE
end Serre.Ch
end
end

section
/-
The alternating length calculation follows the one for Tor in Serre.Additivity,
adapted from lefttosolve2/open-math-agents (Apache-2.0), proof of the unramified
case credited to treybeathard-jpg and mattdorman.
-/

open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R}

def euler (X : Ch R) : ℤ :=
  ∑ᶠ n : ℕ, (-1:ℤ)^n * (Module.length R (X.H n)).toNat

lemma euler_range (X : Ch R) (d : ℕ) (hd : X.top ≤ d) :
    X.euler = ∑ n ∈ Finset.range (d+1), (-1:ℤ)^n * (Module.length R (X.H n)).toNat := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  rw [Finset.mem_coe,Finset.mem_range]
  by_contra hne
  have := X.H_high (show X.top < n by omega)
  exact hn (by simp)

lemma Iso.euler (e : X.Iso Y) : X.euler = Y.euler := by
  unfold Ch.euler
  congr 1
  ext n
  rw [(e.onH n).length_eq]

lemma euler_of_iso (e : ∀ n, Nonempty (X.H n ≃ₗ[R] Y.H n)) : X.euler = Y.euler := by
  unfold Ch.euler
  congr 1
  ext n
  obtain ⟨f⟩ := e n
  rw [f.length_eq]

lemma Acyclic.euler (h : X.Acyclic) : X.euler = 0 := by
  rw [X.euler_range _ le_rfl]
  exact Finset.sum_eq_zero fun n _ => by have := h n; simp

lemma Closed.ne_top (h : X.Closed) (n : ℕ) : Module.length R (X.H n) ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (h n)

namespace SE
variable {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V} (e : SE X Y Z f g)
include e

lemma closed (hX : X.Closed) (hZ : Z.Closed) : Y.Closed :=
  fun n => Module.length_ne_top_iff.mp (length_nat_of_exact_middle _ _ (e.ex_mid n)
    (hX.ne_top n) (hZ.ne_top n)).1

lemma acyclic (hX : X.Acyclic) (hZ : Z.Acyclic) : Y.Acyclic := by
  intro n
  have := hZ n
  have := hX n
  refine (subsingleton_iff_forall_eq 0).mpr ?_
  intro x
  obtain ⟨y,rfl⟩ := (e.ex_mid n x).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0,map_zero]

lemma bij_left (h : Z.Acyclic) (n : ℕ) : Bijective (e.F.onH n) := by
  have := h n
  have := h (n+1)
  refine ⟨?_,fun y => (e.ex_mid n y).mp (Subsingleton.elim _ _)⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z,rfl⟩ := (e.ex_left n x).mp hx
  rw [Subsingleton.elim z 0,map_zero]

lemma bij_right (h : X.Acyclic) (n : ℕ) : Bijective (e.G.onH n) := by
  have := h n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨z,rfl⟩ := (e.ex_mid n x).mp hx
    rw [Subsingleton.elim z 0,map_zero]
  cases n with
  | zero => exact e.sur_zero
  | succ n =>
    have := h n
    exact fun y => (e.ex_right n y).mp (Subsingleton.elim _ _)

lemma euler (hX : X.Closed) (hZ : Z.Closed) : Y.euler = X.euler + Z.euler := by
  have hY := e.closed hX hZ
  let d := X.top + Y.top + Z.top
  let a (i : ℕ) : ℤ := (Module.length R (X.H i)).toNat
  let b (i : ℕ) : ℤ := (Module.length R (Y.H i)).toNat
  let c (i : ℕ) : ℤ := (Module.length R (Z.H i)).toNat
  let r (i : ℕ) : ℤ := (Module.length R (LinearMap.range (e.delta i))).toNat
  have eqA (n : ℕ) := (length_nat_of_exact_middle _ _ (e.ex_left n)
    (hZ.ne_top _) (hY.ne_top _)).2.2.2
  have eqB (n : ℕ) := (length_nat_of_exact_middle _ _ (e.ex_mid n)
    (hX.ne_top _) (hZ.ne_top _)).2.2.2
  have eqC (n : ℕ) := (length_nat_of_exact_middle _ _ (e.ex_right n)
    (hY.ne_top _) (hX.ne_top _)).2.2.2
  have h0 : b 0 - (a 0 + c 0) = - r 0 := by
    have hA := eqA 0
    have hB := eqB 0
    rw [LinearMap.range_eq_top.mpr e.sur_zero,Module.length_top] at hB
    dsimp only [a,b,c,r]
    omega
  have hstep (m : ℕ) : b (m+1) - (a (m+1) + c (m+1)) = -r (m+1) - r m := by
    have hA := eqA (m+1)
    have hB := eqB (m+1)
    have hC := eqC m
    dsimp only [a,b,c,r]
    omega
  have htele (k : ℕ) :
      ∑ n ∈ Finset.range (k+1), (-1 : ℤ)^n * (b n - (a n+c n)) = (-1 : ℤ)^(k+1) * r k := by
    induction k with
    | zero => simpa using h0
    | succ m ih =>
      rw [Finset.sum_range_succ,ih,hstep m,pow_succ (-1:ℤ) (m+1)]
      ring
  have hr : r d = 0 := by
    have := Z.H_high (show Z.top < d+1 by omega)
    have he : e.delta d = 0 := LinearMap.ext (fun x => by
      rw [Subsingleton.elim x 0,map_zero,LinearMap.zero_apply])
    dsimp only [r]
    rw [he,LinearMap.range_zero]
    simp
  have hh := htele d
  rw [hr,mul_zero] at hh
  rw [Y.euler_range d (by omega), X.euler_range d (by omega), Z.euler_range d (by omega)]
  apply sub_eq_zero.mp
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  simpa only [mul_sub,mul_add] using hh

lemma tens_right (W : Ch R) :
    SE (X.tens W) (Y.tens W) (Z.tens W) (f.rTensor W.V) (g.rTensor W.V) := by
  exact ⟨e.F.tens (Map.id W),e.G.tens (Map.id W),
    Module.Flat.rTensor_preserves_injective_linearMap (M := W.V) f e.inj,
    LinearMap.rTensor_surjective W.V e.sur,Module.Flat.rTensor_exact W.V e.ex⟩

lemma tens_left (W : Ch R) :
    SE (W.tens X) (W.tens Y) (W.tens Z) (f.lTensor W.V) (g.lTensor W.V) := by
  exact ⟨(Map.id W).tens e.F,(Map.id W).tens e.G,
    Module.Flat.lTensor_preserves_injective_linearMap (M := W.V) f e.inj,
    LinearMap.lTensor_surjective W.V e.sur,Module.Flat.lTensor_exact W.V e.ex⟩

end SE
end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch

variable {R : Type u} [CommRing R] {X Y Z : Ch R}

abbrev up (X : Ch R) : Ch R where
  V := X.V
  top := X.top+1
  p
    | 0 => 0
    | n+1 => X.p n
  d := -X.d
  pp i j x := by
    cases i <;> cases j <;> simp [pp]
  total x := by rw [Finset.sum_range_succ']; simp [total]
  dd x := by simp [dd]
  dz x := by simp
  ds i x := by
    cases i <;> simp [dz,ds]

lemma up_d (X : Ch R) (x : X.V) : X.up.d x = -X.d x := rfl
lemma up_at (X : Ch R) (i : ℕ) (x : X.V) : X.up.At (i+1) x ↔ X.At i x := Iff.rfl

lemma up_sub (X : Ch R) : Subsingleton (X.up.H 0) :=
  (X.up.H_subsingleton_iff 0).mpr fun x hx _ => ⟨0,(map_zero _).trans (show 0 = x from hx)⟩

def upCyc (X : Ch R) (n : ℕ) : X.cycles n ≃ₗ[R] X.up.cycles (n+1) :=
  LinearEquiv.ofEq _ _ (by
    ext x
    rw [mem_cycles,mem_cycles,up_at,up_d,neg_eq_zero])

lemma upCyc_val (X : Ch R) (n : ℕ) (x : X.cycles n) : (X.upCyc n x).val = x.val := rfl

def upH (X : Ch R) (n : ℕ) : X.H n ≃ₗ[R] X.up.H (n+1) :=
  Submodule.Quotient.equiv (X.bdy n) (X.up.bdy (n+1)) (X.upCyc n) (by
    rw [Submodule.map_equiv_eq_comap_symm]
    ext x
    obtain ⟨x,rfl⟩ := (X.upCyc n).surjective x
    rw [Submodule.mem_comap,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    change (∃ y, X.d y = x.val) ↔ ∃ y, -X.d y = x.val
    constructor <;> rintro ⟨y,hy⟩ <;> exact ⟨-y,by simp [hy]⟩)

lemma upH_cl (X : Ch R) (n : ℕ) (x : X.cycles n) :
    X.upH n (X.cl n x) = X.up.cl (n+1) (X.upCyc n x) := rfl

lemma Closed.up (h : X.Closed) : X.up.Closed := by
  rintro (_|n)
  · have := X.up_sub
    rw [← Module.length_ne_top_iff,Module.length_eq_zero]
    exact ENat.zero_ne_top
  · exact (X.upH n).isFiniteLength (h n)

lemma Supported.up {I : Ideal R} (h : X.Supported I) : X.up.Supported I := by
  rintro (_|n)
  · unfold Over
    rw [Module.annihilator_eq_top_iff.mpr X.up_sub]
    exact le_top.trans Ideal.le_radical
  · exact (h n).of_surjective (X.upH n).toLinearMap (X.upH n).surjective

lemma euler_up (X : Ch R) : X.up.euler = -X.euler := by
  rw [X.up.euler_range _ le_rfl, X.euler_range _ le_rfl]
  change (∑ n ∈ Finset.range (X.top+1+1), (-1:ℤ)^n * (Module.length R (X.up.H n)).toNat) = _
  have := X.up_sub
  rw [Finset.sum_range_succ',Module.length_eq_zero]
  simp only [ENat.toNat_zero,Nat.cast_zero,mul_zero,add_zero,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← (X.upH n).length_eq,pow_succ]
  ring

lemma up_J (X : Ch R) (x : X.V) : X.up.J x = -X.J x := by
  refine X.induction (fun a => X.up.J a = -X.J a) (by simp)
    (fun a b ha hb => by simp only [map_add,ha,hb,neg_add]) ?_ x
  intro i y hy
  rw [((X.up_at i y).mpr hy).J,hy.J,pow_succ,mul_neg_one,neg_smul]

def upTens (X Y : Ch R) : (X.up.tens Y).Iso (X.tens Y).up where
  e := LinearEquiv.refl _ _
  hom := by
    apply map_of_tensor
    · intro i j a b ha hb
      cases i with
      | zero =>
        have he : a = 0 := (show 0 = a from ha).symm
        simp [he,At]
      | succ i =>
        rw [Nat.succ_add]
        exact ((X.up_at _ _).mp ha).tmul hb
    · intro i j a b ha hb
      change (X.tens Y).up.d (a ⊗ₜ[R] b) = (X.up.tens Y).d (a ⊗ₜ[R] b)
      rw [up_d,d_tmul,d_tmul,up_d,up_J,neg_tmul,neg_tmul,neg_add]

lemma Map.up {f : X.V →ₗ[R] Y.V} (h : X.Map Y f) : X.up.Map Y.up f := by
  constructor
  · rintro (_|i) x hx
    · rw [← show 0 = x from hx,map_zero]
      exact Y.up.at_zero _
    exact h.deg i x hx
  · intro x
    rw [up_d,up_d,h.comm,map_neg]

def Iso.up (e : X.Iso Y) : X.up.Iso Y.up := ⟨e.e,e.hom.up⟩

end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R}

lemma large_sum (X : Ch R) {n : ℕ} (h : X.top ≤ n) (x : X.V) :
    ∑ i ∈ Finset.range (n+1), X.p i x = x := by
  refine Eq.trans (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) ?_).symm (X.total x)
  intro i _ hi
  exact X.high (by rw [Finset.mem_range] at hi; omega) _

namespace Map
variable {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f)

abbrev cone (hf : X.Map Y f) : Ch R where
  V := Y.V × X.V
  top := max Y.top X.up.top
  p i := (Y.p i).prodMap (X.up.p i)
  d := ((Y.d.comp (LinearMap.fst _ _ _)) + (f.comp (LinearMap.snd _ _ _))).prod
    (X.up.d.comp (LinearMap.snd _ _ _))
  pp i j a := by
    simp only [LinearMap.prodMap_apply,Y.pp,X.up.pp]
    split <;> rfl
  total a := by
    apply Prod.ext
    · simp only [Prod.fst_sum, LinearMap.prodMap_apply]
      exact Y.large_sum (le_max_left _ _) _
    · simp only [Prod.snd_sum, LinearMap.prodMap_apply]
      exact X.up.large_sum (le_max_right _ _) _
  dd a := by
    apply Prod.ext
    · change Y.d (Y.d a.1 + f a.2) + f (-X.d a.2) = 0
      rw [map_add,Y.dd,hf.comm,map_neg,zero_add,add_neg_cancel]
    · exact X.up.dd _
  dz a := by
    apply Prod.ext
    · change Y.d (Y.p 0 a.1) + f 0 = 0
      rw [Y.dz,map_zero,add_zero]
    · exact X.up.dz a.2
  ds i a := by
    apply Prod.ext
    · change Y.d (Y.p (i+1) a.1) + f (X.p i a.2) = Y.p i (Y.d a.1 + f a.2)
      rw [Y.ds,map_add,hf.p]
    · exact X.up.ds _ _

def incl (hf : X.Map Y f) : Y.V →ₗ[R] hf.cone.V := LinearMap.inl _ _ _
def onto (hf : X.Map Y f) : hf.cone.V →ₗ[R] X.up.V := LinearMap.snd _ _ _

lemma cone_d (a : Y.V × X.V) : hf.cone.d a = (Y.d a.1 + f a.2,-X.d a.2) := rfl

lemma cone_seq : SE Y hf.cone X.up hf.incl hf.onto where
  F := by
    constructor
    · intro i x h
      change (Y.p i x,X.up.p i 0) = (x,0)
      rw [map_zero,show Y.p i x = x from h]
    · intro x
      change (Y.d x + f 0, -X.d 0) = (Y.d x,0)
      simp
  G := by
    refine ⟨?_,fun _ => rfl⟩
    intro i y hy
    exact congrArg Prod.snd (show hf.cone.p i y = y from hy)
  inj := fun _ _ h => congrArg Prod.fst h
  sur := fun x => ⟨(0,x),rfl⟩
  ex := by
    rintro ⟨y,x⟩
    change x = 0 ↔ ∃ v, (v,(0:X.V)) = (y,x)
    simp [eq_comm]

lemma cone_boundary (n : ℕ) (u : X.H n) :
    hf.cone_seq.delta n (X.upH n u) = hf.onH n u := by
  obtain ⟨x,rfl⟩ := X.cl_surj _ u
  rw [upH_cl,onH_cl]
  apply hf.cone_seq.delta_eq _ _ (0,x.val) rfl
  change (f x.val,(0:X.V)) = (Y.d 0 + f x.val,-X.d x.val)
  rw [map_zero,zero_add,cyc_d,neg_zero]

lemma cone_exact (n : ℕ) : Exact (hf.onH n) (hf.cone_seq.F.onH n) := by
  intro y
  rw [hf.cone_seq.ex_left n y]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨x',rfl⟩ := (X.upH n).surjective x
    exact ⟨x',(hf.cone_boundary n x').symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,hf.cone_boundary n x⟩

lemma cone_surjective (hi : ∀ n, Injective (hf.onH n)) (n : ℕ) :
    Surjective (hf.cone_seq.F.onH n) := by
  intro u
  apply (hf.cone_seq.ex_mid n u).mp
  cases n with
  | zero => have := X.up_sub; exact Subsingleton.elim _ _
  | succ n =>
    have hv := (hf.cone_seq.ex_right n _).mpr (show ∃ z, hf.cone_seq.G.onH (n+1) z =
        hf.cone_seq.G.onH (n+1) u from ⟨u,rfl⟩)
    generalize he : hf.cone_seq.G.onH (n+1) u = v at hv ⊢
    obtain ⟨x,rfl⟩ := (X.upH n).surjective v
    rw [hf.cone_boundary] at hv
    rw [hi n (hv.trans (map_zero _).symm),map_zero]

def cone_iso (hi : ∀ n, Injective (hf.onH n)) (n : ℕ) :
    (Y.H n ⧸ LinearMap.range (hf.onH n)) ≃ₗ[R] hf.cone.H n :=
  (Submodule.quotEquivOfEq _ _ (hf.cone_exact n).linearMap_ker_eq.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (hf.cone_surjective hi n))

lemma cone_vanish (hi : ∀ n, Injective (hf.onH n)) {n : ℕ} (hs : Surjective (hf.onH n)) :
    Subsingleton (hf.cone.H n) := by
  refine (subsingleton_iff_forall_eq 0).mpr ?_
  intro u
  obtain ⟨y,rfl⟩ := hf.cone_surjective hi n u
  exact (hf.cone_exact n y).mpr (hs y)

lemma cone_clean (hi : ∀ n, Injective (hf.onH n)) {n : ℕ} [Subsingleton (X.H n)] :
    Nonempty (Y.H n ≃ₗ[R] hf.cone.H n) := by
  refine ⟨LinearEquiv.ofBijective (hf.cone_seq.F.onH n) ⟨?_,hf.cone_surjective hi _⟩⟩
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := (hf.cone_exact n y).mp hy
  rw [Subsingleton.elim x 0,map_zero]

end Map
end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z W : Ch R}

def zeroCyc (X : Ch R) : X.V →ₗ[R] X.cycles 0 :=
  (X.p 0).codRestrict (X.cycles 0) (fun x => mem_cycles.mpr ⟨X.at_p _ _,X.dz _⟩)

def eta (X : Ch R) : X.V →ₗ[R] X.H 0 := (X.cl 0).comp X.zeroCyc

lemma eta_cl (X : Ch R) (x : X.cycles 0) : X.eta x.val = X.cl 0 x :=
  congrArg (X.cl 0) (show X.zeroCyc x.val = x from Subtype.ext (cyc_at x))

lemma eta_proj (X : Ch R) (x : X.V) : X.eta (X.p 0 x) = X.eta x :=
  X.eta_cl (X.zeroCyc x)

lemma eta_surj (X : Ch R) : Surjective X.eta := by
  intro u
  obtain ⟨x,rfl⟩ := X.cl_surj 0 u
  exact ⟨_,X.eta_cl x⟩

lemma eta_d (X : Ch R) (x : X.V) : X.eta (X.d x) = 0 :=
  (cl_zero (X.zeroCyc (X.d x))).mpr ⟨X.p 1 x,X.ds 0 _⟩

lemma eta_zero (X : Ch R) {x : X.V} (hx : X.At 0 x) : X.eta x = 0 ↔ ∃ y, X.d y = x := by
  change X.cl 0 (X.zeroCyc x) = 0 ↔ _
  rw [cl_zero]
  change (∃ y, X.d y = X.p 0 x) ↔ _
  rw [show X.p 0 x = x from hx]

lemma Map.onH_eta {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (x : X.V) :
    hf.onH 0 (X.eta x) = Y.eta (f x) :=
  congrArg (Y.cl 0) (show hf.onCycles 0 (X.zeroCyc x) = Y.zeroCyc (f x) from
    Subtype.ext (hf.p 0 x).symm)

lemma eta_lift (X : Ch R) {M : Type u} [AddCommGroup M] [Module R M] (f : X.V →ₗ[R] M)
    (hf : ∀ x, f (X.d x) = 0) (hp : ∀ x, f (X.p 0 x) = f x) :
    ∃ g : X.H 0 →ₗ[R] M, ∀ x, g (X.eta x) = f x := by
  have hk : X.bdy 0 ≤ LinearMap.ker (f.comp (X.cycles 0).subtype) := by
    intro x hx
    obtain ⟨y,hy⟩ := (show ∃ y, X.d y = x.val from hx)
    change f x.val = 0
    rw [← hy,hf]
  exact ⟨(X.bdy 0).liftQ _ hk,fun x => hp x⟩

lemma eta_tmul (X Y : Ch R) (x : X.V) (y : Y.V) :
    (X.tens Y).eta (x ⊗ₜ[R] y) = (X.tens Y).eta (X.p 0 x ⊗ₜ[R] Y.p 0 y) := by
  rw [← (X.tens Y).eta_proj (x ⊗ₜ[R] y)]
  have he : (X.tens Y).p 0 (x ⊗ₜ[R] y) = X.p 0 x ⊗ₜ[R] Y.p 0 y := by
    change X.tP Y 0 _ = _
    simp [tP]
  rw [he]

lemma eta_tmul_d (X Y : Ch R) (x : X.V) (y : Y.V) :
    (X.tens Y).eta (X.d x ⊗ₜ[R] y) = 0 := by
  rw [eta_tmul,← ds]
  have h := (X.tens Y).eta_d (X.p 1 x ⊗ₜ[R] Y.p 0 y)
  rw [d_tmul,Y.dz,tmul_zero,add_zero] at h
  exact h

lemma eta_d_tmul (X Y : Ch R) (x : X.V) (y : Y.V) :
    (X.tens Y).eta (x ⊗ₜ[R] Y.d y) = 0 := by
  rw [eta_tmul,← ds]
  have h := (X.tens Y).eta_d (X.p 0 x ⊗ₜ[R] Y.p 1 y)
  rw [d_tmul,X.dz,zero_tmul,zero_add,(X.at_p 0 x).J,pow_zero,one_smul] at h
  exact h

lemma eta_back (X Y : Ch R) :
    ∃ b : (X.H 0 ⊗[R] Y.H 0) →ₗ[R] (X.tens Y).H 0,
      ∀ x y, b (X.eta x ⊗ₜ[R] Y.eta y) = (X.tens Y).eta (x ⊗ₜ[R] y) := by
  obtain ⟨f,hf⟩ := X.eta_lift (TensorProduct.curry (X.tens Y).eta)
    (fun x => LinearMap.ext (X.eta_tmul_d Y x))
    (fun x => LinearMap.ext fun y => by
      change (X.tens Y).eta (X.p 0 x ⊗ₜ[R] y) = (X.tens Y).eta (x ⊗ₜ[R] y)
      rw [eta_tmul _ _ x y,eta_tmul _ _ (X.p 0 x) y,pp,if_pos rfl])
  obtain ⟨g,hg⟩ := Y.eta_lift f.flip
    (fun y => LinearMap.ext fun u => by
      obtain ⟨x,rfl⟩ := X.eta_surj u
      rw [LinearMap.flip_apply,hf]
      exact X.eta_d_tmul Y x y)
    (fun y => LinearMap.ext fun u => by
      obtain ⟨x,rfl⟩ := X.eta_surj u
      rw [LinearMap.flip_apply,LinearMap.flip_apply,hf]
      change (X.tens Y).eta (x ⊗ₜ[R] Y.p 0 y) = (X.tens Y).eta (x ⊗ₜ[R] y)
      rw [eta_tmul _ _ x y,eta_tmul _ _ x (Y.p 0 y),pp,if_pos rfl])
  exact ⟨TensorProduct.lift g.flip,fun x y => by
    rw [lift.tmul,LinearMap.flip_apply,hg,LinearMap.flip_apply,hf];rfl⟩

lemma tensor_zero_iso (X Y : Ch R) :
    ∃ e : (X.tens Y).H 0 ≃ₗ[R] (X.H 0 ⊗[R] Y.H 0),
      ∀ x y, e ((X.tens Y).eta (x ⊗ₜ[R] y)) = X.eta x ⊗ₜ[R] Y.eta y := by
  let f := TensorProduct.map X.eta Y.eta
  have hf : ∀ z, f ((X.tens Y).d z) = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb,add_zero]
    | tmul x y => rw [d_tmul,map_add,map_tmul,map_tmul,eta_d,eta_d,zero_tmul,tmul_zero,add_zero]
  have hp : ∀ z, f ((X.tens Y).p 0 z) = f z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | tmul x y => change f (X.tP Y 0 _) = _; simp [f,tP,eta_proj]
  obtain ⟨g,hg⟩ := (X.tens Y).eta_lift f hf hp
  obtain ⟨b,hb⟩ := eta_back X Y
  have hbg : LeftInverse b g := by
    intro u
    obtain ⟨z,rfl⟩ := (X.tens Y).eta_surj u
    rw [hg]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => rw [map_add,map_add,map_add,ha,hc]
    | tmul x y => exact hb x y
  have hg' : Surjective g := by
    intro u
    obtain ⟨z,rfl⟩ := TensorProduct.map_surjective X.eta_surj Y.eta_surj u
    exact ⟨_,hg z⟩
  exact ⟨LinearEquiv.ofBijective g ⟨hbg.injective,hg'⟩,fun x y => (hg _).trans
    (TensorProduct.map_tmul X.eta Y.eta x y)⟩

def tensorZero (X Y : Ch R) : (X.tens Y).H 0 ≃ₗ[R] (X.H 0 ⊗[R] Y.H 0) :=
  (tensor_zero_iso X Y).choose

lemma tensorZero_eta (X Y : Ch R) (x : X.V) (y : Y.V) :
    X.tensorZero Y ((X.tens Y).eta (x ⊗ₜ[R] y)) = X.eta x ⊗ₜ[R] Y.eta y :=
  (tensor_zero_iso X Y).choose_spec x y

lemma tensorZero_natural {f : X.V →ₗ[R] Z.V} {g : Y.V →ₗ[R] W.V}
    (hf : X.Map Z f) (hg : Y.Map W g) (u : (X.tens Y).H 0) :
    Z.tensorZero W ((hf.tens hg).onH 0 u) =
      TensorProduct.map (hf.onH 0) (hg.onH 0) (X.tensorZero Y u) := by
  obtain ⟨z,rfl⟩ := (X.tens Y).eta_surj u
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul x y =>
    rw [Map.onH_eta,map_tmul,tensorZero_eta,tensorZero_eta,map_tmul,Map.onH_eta,Map.onH_eta]

end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R}

def kernelIso {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hi : Injective f) (he : Exact f g) :
    A ≃ₗ[R] LinearMap.ker g :=
  (LinearEquiv.ofInjective f hi).trans (LinearEquiv.ofEq _ _ he.linearMap_ker_eq.symm)

def cokerIso {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hs : Surjective g) (he : Exact f g) :
    (B ⧸ LinearMap.range f) ≃ₗ[R] C :=
  (Submodule.quotEquivOfEq _ _ he.linearMap_ker_eq.symm).trans
    (g.quotKerEquivOfSurjective hs)

namespace Map
variable {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f)

lemma at_cone {i : ℕ} {a : Y.V} {b : X.V} :
    hf.cone.At i (a,b) ↔ Y.At i a ∧ X.up.At i b := Prod.mk.injEq _ _ _ _ |>.to_iff

lemma cone_J (a : Y.V) (b : X.V) : hf.cone.J (a,b) = (Y.J a,-X.J b) := by
  refine Prod.ext ?_ ?_
  · change (hf.cone.J (a,b)).1 = Y.J a
    let φ : hf.cone.V →ₗ[R] Y.V := LinearMap.fst _ _ _
    have hφ (w : hf.cone.V) : φ (hf.cone.J w) = Y.J (φ w) := by
      refine hf.cone.induction (fun z => φ (hf.cone.J z) = Y.J (φ z)) (by simp)
        (fun a b ha hb => by simp only [map_add,ha,hb]) ?_ w
      rintro i ⟨y,x⟩ hy
      rw [hy.J,map_smul]
      exact ((hf.at_cone.mp hy).1.J).symm
    exact hφ (a,b)
  · exact (hf.cone_seq.G.J (a,b)).symm.trans (X.up_J _)

def coneTens (Z : Ch R) : (hf.cone.tens Z).Iso (hf.tens (Map.id Z)).cone where
  e := TensorProduct.prodLeft R R Y.V X.V Z.V
  hom := by
    apply map_of_tensor
    · rintro i j ⟨a,b⟩ z h hz
      obtain ⟨ha,hb⟩ := hf.at_cone.mp h
      refine ((hf.tens (Map.id Z)).at_cone).mpr ⟨ha.tmul hz,?_⟩
      exact (upTens X Z).hom.deg _ _ (hb.tmul hz)
    · rintro i j ⟨a,b⟩ z h hz
      let e := TensorProduct.prodLeft R R Y.V X.V Z.V
      change (hf.tens (Map.id Z)).cone.d (e ((a,b) ⊗ₜ[R] z)) =
        e ((hf.cone.tens Z).d ((a,b) ⊗ₜ[R] z))
      unfold e
      rw [prodLeft_tmul,cone_d,d_tmul hf.cone Z,hf.cone_d,hf.cone_J,map_add,prodLeft_tmul,prodLeft_tmul]
      apply Prod.ext
      · change (Y.tens Z).d (a ⊗ₜ[R] z) + (TensorProduct.map f LinearMap.id) (b ⊗ₜ[R] z)
          = (Y.d a+f b) ⊗ₜ[R] z + Y.J a ⊗ₜ[R] Z.d z
        rw [d_tmul,map_tmul,LinearMap.id_apply,add_tmul]
        abel
      · change -(X.tens Z).d (b ⊗ₜ[R] z) =
          (-X.d b) ⊗ₜ[R] z + (-X.J b) ⊗ₜ[R] Z.d z
        rw [d_tmul,neg_add,neg_tmul,neg_tmul]

def coneStep (n : ℕ) : hf.cone.H (n+1) →ₗ[R] X.H n :=
  (X.upH n).symm.toLinearMap.comp (hf.cone_seq.G.onH (n+1))

lemma cone_ex_right (n : ℕ) : Exact (hf.coneStep n) (hf.onH n) := by
  intro a
  rw [← hf.cone_boundary n a,hf.cone_seq.ex_right n]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,by simp [coneStep,hu]⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u,by simp [coneStep]⟩

lemma coneStep_inj (n : ℕ) [Subsingleton (Y.H (n+1))] : Injective (hf.coneStep n) := by
  refine (X.upH n).symm.injective.comp ?_
  change Injective (hf.cone_seq.G.onH (n+1))
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨v,rfl⟩ := (hf.cone_seq.ex_mid (n+1) _).mp hu
  rw [Subsingleton.elim v 0,map_zero]

def cone_succ (n : ℕ) [Subsingleton (Y.H (n+1))] :
    hf.cone.H (n+1) ≃ₗ[R] LinearMap.ker (hf.onH n) :=
  kernelIso _ _ (hf.coneStep_inj n) (hf.cone_ex_right n)

def cone_zero : hf.cone.H 0 ≃ₗ[R] (Y.H 0 ⧸ LinearMap.range (hf.onH 0)) :=
  (cokerIso _ _ (fun y => (hf.cone_seq.ex_mid 0 y).mp
    (by have := X.up_sub; exact Subsingleton.elim _ _)) (hf.cone_exact 0)).symm

end Map
end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y : Ch R}

def Concentrated (X : Ch R) : Prop := ∀ n, Subsingleton (X.H (n+1))

structure Resolves (X : Ch R) (M : Type u) [AddCommGroup M] [Module R M] where
  clean : X.Concentrated
  e : X.H 0 ≃ₗ[R] M

section
variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M]

abbrev one : Ch R where
  V := M
  top := 0
  p
    | 0 => LinearMap.id
    | _+1 => 0
  d := 0
  pp i j x := by cases i <;> cases j <;> simp
  total x := by simp
  dd x := rfl
  dz x := rfl
  ds i x := (map_zero _).symm

lemma one_at (x : M) : (one R M).At 0 x := rfl
lemma one_J (x : M) : (one R M).J x = x := by
  rw [(one_at R M x).J,pow_zero,one_smul]
lemma one_d (x : M) : (one R M).d x = 0 := rfl

def oneEquiv : M ≃ₗ[R] (one R M).H 0 :=
  LinearEquiv.ofBijective (one R M).eta ⟨by
    rw [injective_iff_map_eq_zero]
    intro x h
    obtain ⟨y,hy⟩ := ((one R M).eta_zero (one_at R M x)).mp h
    exact hy.symm, (one R M).eta_surj⟩

def oneRes : (one R M).Resolves M :=
  ⟨fun n => (one R M).H_high (by change 0 < n+1;omega), (oneEquiv R M).symm⟩

lemma one_tens_p (Y : Ch R) (i : ℕ) (z : M ⊗[R] Y.V) :
    ((one R M).tens Y).p i z = (Y.p i).lTensor M z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul m y =>
    refine Y.induction (fun a => ((one R M).tens Y).p i (m ⊗ₜ[R] a) =
      (Y.p i).lTensor M (m ⊗ₜ[R] a)) (by simp)
      (fun a b ha hb => by simp only [tmul_add,map_add,ha,hb]) ?_ y
    intro j a ha
    rw [((one_at R M m).tmul ha).apply,LinearMap.lTensor_tmul,ha.apply,zero_add]
    split <;> simp

lemma one_tens_d (Y : Ch R) (z : M ⊗[R] Y.V) :
    ((one R M).tens Y).d z = Y.d.lTensor M z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | tmul m y =>
    rw [d_tmul,one_d,one_J,zero_tmul,zero_add,LinearMap.lTensor_tmul]

lemma one_tens_sub (Y : Ch R) (n : ℕ) (h : Subsingleton (Y.H n)) :
    Subsingleton (((one R M).tens Y).H n) := by
  let f := Y.d.coprod (LinearMap.id - Y.p n)
  let g := Y.d.comp (Y.p n)
  have hex : Exact f g := by
    intro y
    constructor
    · intro hy
      obtain ⟨a,ha⟩ := (Y.H_subsingleton_iff n).mp h (Y.p n y) (Y.at_p _ _) hy
      exact ⟨(a,y),by change Y.d a + (y-Y.p n y) = y; rw [ha]; abel⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      change Y.d (Y.p n (Y.d a + (b-Y.p n b))) = 0
      rw [map_add,map_sub,Y.pp n n,if_pos rfl,sub_self,add_zero,← ds,dd]
  rw [H_subsingleton_iff]
  intro x hx hd
  have hx' : (Y.p n).lTensor M x = x := (one_tens_p R M Y n x).symm.trans hx
  have hg : g.lTensor M x = 0 := by
    rw [show g.lTensor M = (Y.d.lTensor M).comp ((Y.p n).lTensor M) from
      TensorProduct.ext' fun _ _ => rfl,LinearMap.comp_apply,hx',← one_tens_d]
    exact hd
  obtain ⟨w,hw⟩ := (Module.Flat.lTensor_exact M hex x).mp hg
  let k := (Y.p (n+1)).comp (LinearMap.fst R Y.V Y.V)
  have he : (Y.d.lTensor M).comp (k.lTensor M) =
      ((Y.p n).lTensor M).comp (f.lTensor M) := by
    apply TensorProduct.ext'
    rintro m ⟨a,b⟩
    change m ⊗ₜ[R] Y.d (Y.p (n+1) a) = m ⊗ₜ[R] Y.p n (Y.d a + (b-Y.p n b))
    rw [ds,map_add,map_sub,Y.pp n n,if_pos rfl,sub_self,add_zero]
  refine ⟨k.lTensor M w,?_⟩
  rw [one_tens_d,← LinearMap.comp_apply,he,LinearMap.comp_apply,hw,hx']

end

variable {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]

lemma into_one (f : X.H 0 →ₗ[R] M) : X.Map (one R M) (f.comp X.eta) := by
  constructor
  · rintro (_|i) x hx
    · exact one_at _ _ _
    · rw [LinearMap.comp_apply,← X.eta_proj x,hx.zero_of_ne (show 0 ≠ i+1 by omega),
        map_zero,map_zero]
      exact (one R M).at_zero _
  · intro x
    rw [one_d,LinearMap.comp_apply,eta_d,map_zero]

lemma onH_into_one (f : X.H 0 →ₗ[R] M) (u : X.H 0) :
    (into_one f).onH 0 u = oneEquiv R M (f u) := by
  obtain ⟨x,rfl⟩ := X.eta_surj u
  rw [Map.onH_eta]
  rfl

end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R}

def matchKernel {A B C D : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (f : A →ₗ[R] B) (g : C →ₗ[R] D) (e : A ≃ₗ[R] C) (e' : B ≃ₗ[R] D)
    (h : ∀ a, e' (f a) = g (e a)) : LinearMap.ker f ≃ₗ[R] LinearMap.ker g :=
  e.ofSubmodules _ _ (by
    ext x
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [Submodule.map_equiv_eq_comap_symm,Submodule.mem_comap,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply,LinearMap.mem_ker,LinearMap.mem_ker,← h,LinearEquiv.map_eq_zero_iff])

def Computes (X : Ch R) (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (Y : Ch R) (N : Type u) [AddCommGroup N] [Module R N], Y.Resolves N →
    ∀ n, Nonempty ((X.tens Y).H n ≃ₗ[R] torMod R N M n)

variable {M N L F : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup L] [Module R L] [AddCommGroup F] [Module R F]

def Resolves.atZero (a : X.Resolves M) (b : Y.Resolves N) :
    (X.tens Y).H 0 ≃ₗ[R] torMod R N M 0 :=
  (((X.tensorZero Y).trans (TensorProduct.congr a.e b.e)).trans
    (TensorProduct.comm _ _ _)).trans (torZeroEquiv R N M).symm

lemma atZero_map (a : X.Resolves M) (a' : Z.Resolves L) (b : Y.Resolves N)
    {f : X.V →ₗ[R] Z.V} (hf : X.Map Z f) {g : M →ₗ[R] L}
    (hg : ∀ u, a'.e (hf.onH 0 u) = g (a.e u)) (x : (X.tens Y).H 0) :
    a'.atZero b ((hf.tens (Map.id Y)).onH 0 x) = torMap N g 0 (a.atZero b x) := by
  apply (torZeroEquiv R N L).injective
  rw [torZeroEquiv_naturality]
  simp only [Resolves.atZero,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    tensorZero_natural hf (Map.id Y)]
  generalize X.tensorZero Y x = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul u v =>
    rw [map_tmul,congr_tmul,comm_tmul,congr_tmul,comm_tmul,LinearMap.lTensor_tmul,
      Map.onH_id,hg]

lemma one_computes (R : Type u) [CommRing R]
    (F : Type u) [AddCommGroup F] [Module R F] [Module.Finite R F] [Module.Projective R F] :
    (one R F).Computes F := by
  intro Y N _ _ b n
  cases n with
  | zero => exact ⟨(oneRes R F).atZero b⟩
  | succ n =>
    have := tor_succ_subsingleton_of_projective (R := R) N F n
    have := one_tens_sub R F Y (n+1) (b.clean n)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

section Step
variable [Module.Finite R F] [Module.Projective R F]
variable (a : X.Resolves M) (f : M →ₗ[R] F) (g : F →ₗ[R] L)
    (hi : Injective f) (hs : Surjective g) (he : Exact f g)

abbrev Resolves.arrow (a : X.Resolves M) (f : M →ₗ[R] F) := into_one (f.comp a.e.toLinearMap)

lemma arrow_compat (x : X.H 0) : (oneRes R F).e ((a.arrow f).onH 0 x) = f (a.e x) := by
  unfold Resolves.arrow
  rw [onH_into_one]
  exact (oneEquiv R F).symm_apply_apply _

include hi in
lemma arrow_inj (n : ℕ) : Injective ((a.arrow f).onH n) := by
  cases n with
  | zero =>
    intro x y h
    exact a.e.injective (hi (by rw [← arrow_compat,← arrow_compat,h]))
  | succ n =>
    have := a.clean n
    exact fun _ _ _ => Subsingleton.elim _ _

include hi hs he in
def nextRes : (a.arrow f).cone.Resolves L where
  clean n := (a.arrow f).cone_vanish (arrow_inj a f hi) (n := n+1) (by
    have := (oneRes R F).clean n
    exact fun _ => ⟨0,Subsingleton.elim _ _⟩)
  e := (a.arrow f).cone_zero.trans
    (cokerIso _ (g.comp (oneRes R F).e.toLinearMap) (hs.comp (oneRes R F).e.surjective)
      (by
        intro x
        change g ((oneRes R F).e x) = 0 ↔ _
        rw [he]
        constructor
        · rintro ⟨y,hy⟩
          obtain ⟨z,rfl⟩ := a.e.surjective y
          exact ⟨z,(oneRes R F).e.injective ((arrow_compat a f z).trans hy)⟩
        · rintro ⟨z,rfl⟩
          exact ⟨_,(arrow_compat a f z).symm⟩))

include hi hs he in
theorem next_computes (ac : X.Computes M) : (a.arrow f).cone.Computes L := by
  intro Y N _ _ b n
  cases n with
  | zero => exact ⟨(nextRes a f g hi hs he).atZero b⟩
  | succ n =>
    let k := (a.arrow f).tens (Map.id Y)
    have := one_tens_sub R F Y (n+1) (b.clean n)
    let α := (((a.arrow f).coneTens Y).onH (n+1)).trans (k.cone_succ n)
    obtain ⟨δ,hδ,_,hd⟩ := horseshoe_tor_les N f g hi hs he.linearMap_ker_eq.symm
    have hδi : Injective (δ n) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have := tor_succ_subsingleton_of_projective (R := R) N F n
      obtain ⟨v,rfl⟩ := (hd n x).mp hx
      rw [Subsingleton.elim v 0,map_zero]
    let β := kernelIso _ _ hδi (hδ n)
    suffices hker : Nonempty (LinearMap.ker (k.onH n) ≃ₗ[R] LinearMap.ker (torMap N f n)) by
      obtain ⟨E⟩ := hker
      exact ⟨(α.trans E).trans β.symm⟩
    cases n with
    | zero =>
      exact ⟨matchKernel _ _ (a.atZero b) ((oneRes R F).atZero b)
        (atZero_map a (oneRes R F) b (a.arrow f) (arrow_compat a f))⟩
    | succ n =>
      obtain ⟨e⟩ := ac Y N b (n+1)
      obtain ⟨e'⟩ := one_computes R F Y N b (n+1)
      have := tor_succ_subsingleton_of_projective (R := R) N F n
      exact ⟨matchKernel _ _ e e' (fun _ => Subsingleton.elim _ _)⟩
end Step

theorem exists_computing_aux (d : ℕ) (h : HasFiniteProjRes R d M) :
    ∃ X : Ch R, Nonempty (X.Resolves M) ∧ X.Computes M := by
  induction d generalizing M with
  | zero =>
    obtain ⟨_,_⟩ := h
    exact ⟨one R M,⟨oneRes _ _⟩,one_computes _ _⟩
  | succ d ih =>
    obtain ⟨F,_,_,_,_,g,hs,hf⟩ := h
    obtain ⟨X,⟨a⟩,ac⟩ := ih hf
    have hi := (LinearMap.ker g).subtype_injective
    have he : Exact (LinearMap.ker g).subtype g := LinearMap.exact_iff.mpr
      (Submodule.range_subtype _).symm
    exact ⟨_,⟨nextRes a _ _ hi hs he⟩,next_computes a _ _ hi hs he ac⟩

theorem exists_computing (R M : Type u) [CommRing R] [IsRegularLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ X : Ch R, Nonempty (X.Resolves M) ∧ X.Computes M :=
  exists_computing_aux _ (hasFiniteProjRes_of_isRegularLocalRing R M)

end Serre.Ch
end

namespace Serre.Ch
open TensorProduct
variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {X Y : Ch R}
    {M N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]

theorem Computes.euler (h : X.Computes M) (b : Y.Resolves N) :
    (X.tens Y).euler = intersectionMultiplicity R M N := by
  rw [interMult_comm]
  unfold Ch.euler intersectionMultiplicity
  congr 1
  ext n
  exact congrArg (fun l : ℕ∞ => (-1:ℤ)^n * l.toNat) (h Y N b n).some.length_eq

theorem Computes.closed (h : X.Computes M) (b : Y.Resolves N)
    (ht : IsFiniteLength R (M ⊗[R] N)) : (X.tens Y).Closed := by
  intro n
  rw [← Module.length_ne_top_iff,(h Y N b n).some.length_eq]
  exact tor_length_ne_top_of_isFiniteLength_tensor _ _
    ((TensorProduct.comm _ _ _).isFiniteLength ht) n

end Serre.Ch
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R}

lemma lift_boundaries (X Y : Ch R) (n : ℕ) (g : X.V →ₗ[R] Y.V)
    (hg : ∀ x, Y.At n (g x)) (he : ∀ x, ∃ y, Y.d y = g x) :
    ∃ h : X.V →ₗ[R] Y.V, ∀ x, Y.At (n+1) (h x) ∧ Y.d (h x) = g x := by
  let g' := g.codRestrict (LinearMap.range Y.d) (fun x => he x)
  obtain ⟨k,hk⟩ := Module.projective_lifting_property Y.d.rangeRestrict g'
    Y.d.surjective_rangeRestrict
  refine ⟨(Y.p (n+1)).comp k,fun x => ⟨Y.at_p _ _,?_⟩⟩
  have he' : Y.d (k x) = g x := congrArg Subtype.val (LinearMap.congr_fun hk x)
  rw [LinearMap.comp_apply,ds,he']
  exact hg x

def Null (X Y : Ch R) (f : X.V →ₗ[R] Y.V) : Prop :=
  ∃ h : X.V →ₗ[R] Y.V, (∀ i x, X.At i x → Y.At (i+1) (h x)) ∧
    ∀ x, Y.d (h x) + h (X.d x) = f x

lemma Map.null_of_zero {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f)
    (hy : Y.Concentrated) (h0 : ∀ x, hf.onH 0 x = 0) : X.Null Y f := by
  have aux (n : ℕ) : ∃ h : X.V →ₗ[R] Y.V,
      (∀ i x, X.At i x → Y.At (i+1) (h x)) ∧
      (∀ i, n ≤ i → ∀ x, X.At i x → h x = 0) ∧
      ∀ i, i < n → ∀ x, X.At i x → Y.d (h x) + h (X.d x) = f x := by
    induction n with
    | zero => exact ⟨0,fun _ _ _ => Y.at_zero _,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨h,hg,hh,he⟩ := ih
      let g := (f - h.comp X.d).comp (X.p n)
      have hm (x : X.V) : Y.At n (g x) := by
        change Y.At n (f (X.p n x) - h (X.d (X.p n x)))
        refine (hf.deg n _ (X.at_p _ _)).sub ?_
        cases n with
        | zero => rw [dz,map_zero];exact Y.at_zero _
        | succ n => exact hg _ _ (X.at_p _ _).d
      have hb (x : X.V) : ∃ y, Y.d y = g x := by
        change ∃ y, Y.d y = f (X.p n x) - h (X.d (X.p n x))
        cases n with
        | zero =>
          rw [dz,map_zero,sub_zero]
          let z := X.zeroCyc x
          have hw := h0 (X.cl 0 z)
          rw [Map.onH_cl,cl_zero,Map.onCycles_val] at hw
          exact hw
        | succ n =>
          apply (Y.H_subsingleton_iff _).mp (hy n) _ (hm x)
          have e := he n (by omega) _ (X.at_p (n+1) x).d
          rw [dd,map_zero,add_zero] at e
          change Y.d (f (X.p (n+1) x) - h (X.d (X.p (n+1) x))) = 0
          rw [map_sub,hf.comm,e,sub_self]
      obtain ⟨l,hl⟩ := lift_boundaries X Y n g hm hb
      let k := h + l.comp (X.p n)
      have hk {i : ℕ} {x : X.V} (hx : X.At i x) (hi : n ≠ i) : k x = h x := by
        change h x + l (X.p n x) = h x
        rw [hx.zero_of_ne hi,map_zero,add_zero]
      refine ⟨k,?_,?_,?_⟩
      · intro i x hx
        by_cases hi : n=i
        · subst i
          exact (hg _ _ hx).add (hl _).1
        rw [hk hx hi]
        exact hg _ _ hx
      · intro i hi x hx
        rw [hk hx (by omega), hh _ (by omega) _ hx]
      intro i hi x hx
      have he' : k (X.d x) = h (X.d x) := by
        cases i with
        | zero => rw [hx.d_zero,map_zero,map_zero]
        | succ i => exact hk hx.d (by omega)
      rw [he']
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|hlt
      · change Y.d (h x + l (X.p _ x)) + h (X.d x) = _
        rw [show X.p _ x = x from hx,hh _ le_rfl _ hx,zero_add,(hl x).2]
        change (f (X.p _ x) - h (X.d (X.p _ x))) + h (X.d x) = _
        rw [show X.p _ x = x from hx,sub_add_cancel]
      rw [hk hx hlt.ne']
      exact he i hlt x hx
  obtain ⟨h,hg,_,he⟩ := aux (X.top+1)
  refine ⟨h,hg,?_⟩
  intro x
  refine X.induction (fun y => Y.d (h y) + h (X.d y) = f y) (by simp)
    (fun a b ha hb => by rw [map_add,map_add,map_add,map_add,map_add,← ha,← hb];abel) ?_ x
  intro i y hy
  by_cases hi : i < X.top+1
  · exact he _ hi _ hy
  rw [hy.high (by omega)]
  simp

lemma Null.trivial_onH {f : X.V →ₗ[R] Y.V} (h : X.Null Y f) (hf : X.Map Y f) (n : ℕ)
    (x : X.H n) : hf.onH n x = 0 := by
  obtain ⟨k,_,hk⟩ := h
  obtain ⟨z,rfl⟩ := X.cl_surj _ x
  rw [Map.onH_cl,cl_zero,Map.onCycles_val]
  exact ⟨k z.val,by rw [← hk,cyc_d,map_zero,add_zero]⟩

lemma Null.tens {f : X.V →ₗ[R] Y.V} (h : X.Null Y f) (Z : Ch R) :
    (X.tens Z).Null (Y.tens Z) (f.rTensor Z.V) := by
  obtain ⟨k,hk,he⟩ := h
  refine ⟨k.rTensor Z.V,?_,?_⟩
  · intro i a ha
    refine tens_ind_at X Z i (fun a => (Y.tens Z).At (i+1) (k.rTensor Z.V a))
      (by rw [map_zero];exact at_zero _ _) (fun a b ha hb => by rw [map_add];exact ha.add hb) ?_ a ha
    intro j m x z hx hz h
    rw [LinearMap.rTensor_tmul,← h,show j+m+1=j+1+m by omega]
    exact (hk _ _ hx).tmul hz
  intro a
  refine tens_ind X Z (fun u => (Y.tens Z).d (k.rTensor Z.V u) +
      k.rTensor Z.V ((X.tens Z).d u) = f.rTensor Z.V u) (by simp)
    (fun a b ha hb => by rw [map_add,map_add,map_add,map_add,map_add,← ha,← hb];abel) ?_ a
  intro i j x z hx hz
  have hs : Y.J (k x) = -k (X.J x) := by
    rw [(hk i x hx).J,hx.J,map_smul,pow_succ,mul_neg_one,neg_smul]
  rw [LinearMap.rTensor_tmul,d_tmul,d_tmul,hs,neg_tmul,map_add,LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,← he,add_tmul]
  abel

lemma Acyclic.tens (h : X.Acyclic) (Y : Ch R) : (X.tens Y).Acyclic := by
  have h0 := (Map.id X).null_of_zero (fun n => h _) (by
    have := h 0
    exact fun _ => Subsingleton.elim _ _)
  have h1 : (X.tens Y).Null (X.tens Y) LinearMap.id := by
    have he : LinearMap.rTensor Y.V (LinearMap.id (R := R) (M := X.V)) = LinearMap.id :=
      TensorProduct.ext' fun _ _ => rfl
    exact he ▸ h0.tens Y
  intro n
  exact (subsingleton_iff_forall_eq 0).mpr fun x =>
    (Map.onH_id _ _ x).symm.trans (h1.trivial_onH (Map.id _) n x)

theorem Resolves.tensor_supported {M : Type u} [AddCommGroup M] [Module R M]
    (a : X.Resolves M) {I : Ideal R} (hm : Over I M) (Y : Ch R) :
    (X.tens Y).Supported I := by
  intro n r hr
  obtain ⟨l,hl⟩ := hm hr
  let b := r ^ l
  refine ⟨l,Module.mem_annihilator.mpr ?_⟩
  have h := (Map.id X).smul b
  have h0 : X.Null X (b • LinearMap.id) := by
    apply h.null_of_zero a.clean
    intro x
    obtain ⟨y,rfl⟩ := X.eta_surj x
    rw [Map.onH_eta,LinearMap.smul_apply,LinearMap.id_apply,map_smul]
    apply a.e.injective
    rw [map_smul,map_zero]
    exact Module.mem_annihilator.mp hl _
  have h1 : (X.tens Y).Null (X.tens Y) (b • LinearMap.id) := by
    have he : (b • LinearMap.id (R := R) (M := X.V)).rTensor Y.V = b • LinearMap.id :=
      TensorProduct.ext' fun x y => (TensorProduct.smul_tmul' b x y).symm
    exact he ▸ h0.tens Y
  intro x
  obtain ⟨z,rfl⟩ := (X.tens Y).cl_surj _ x
  have he := h1.trivial_onH ((Map.id _).smul b) n ((X.tens Y).cl n z)
  rw [Map.onH_cl] at he
  rw [← map_smul]
  exact he

end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R}

def Above (X : Ch R) (n : ℕ) : Prop := ∀ i, n < i → Subsingleton (X.H i)
def Starts (X : Ch R) (n : ℕ) : Prop := ∀ i, i < n → ∀ x, X.At i x → x = 0

lemma Starts.d_zero {n : ℕ} (h : X.Starts n) {x : X.V} (hx : X.At n x) : X.d x = 0 := by
  cases n with
  | zero => exact hx.d_zero
  | succ n => exact h n (by omega) _ hx.d

lemma Starts.vanish {n i : ℕ} (h : X.Starts n) (hi : i < n) : Subsingleton (X.H i) :=
  (X.H_subsingleton_iff i).mpr fun x hx _ => ⟨0,by rw [h i hi _ hx,map_zero]⟩

lemma Above.top (X : Ch R) : X.Above X.top := fun _ hi => X.H_high hi

abbrev shift (X : Ch R) : ℕ → Ch R
  | 0 => X
  | n+1 => (X.shift n).up

lemma shift_starts (X : Ch R) (n : ℕ) : (X.shift n).Starts n := by
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rintro (_|i) hi x hx
    · exact (show 0 = x from hx).symm
    exact ih i (by omega) x hx

def shiftH (X : Ch R) : ∀ n, X.H 0 ≃ₗ[R] (X.shift n).H n
  | 0 => LinearEquiv.refl _ _
  | n+1 => (X.shiftH n).trans ((X.shift n).upH n)

lemma Concentrated.shift_above (h : X.Concentrated) (n : ℕ) : (X.shift n).Above n := by
  induction n with
  | zero =>
    rintro (_|i) hi
    · omega
    exact h i
  | succ n ih =>
    rintro (_|i) hi
    · omega
    have := ih i (by omega)
    exact ((X.shift n).upH i).symm.toEquiv.subsingleton

lemma shift_vanish (h : X.Concentrated) {i n : ℕ} (hn : i ≠ n) :
    Subsingleton ((X.shift n).H i) :=
  (lt_or_gt_of_ne hn).elim (X.shift_starts n).vanish (h.shift_above n i)

lemma euler_shift (X : Ch R) (n : ℕ) : (X.shift n).euler = (-1:ℤ)^n * X.euler := by
  induction n with
  | zero => simp [shift]
  | succ n ih =>
    change (X.shift n).up.euler = _
    rw [euler_up,ih,pow_succ]
    ring

lemma Closed.shift (h : X.Closed) (n : ℕ) : (X.shift n).Closed := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.up

lemma shift_tensor (X Y : Ch R) (n : ℕ) :
    Nonempty (((X.shift n).tens Y).Iso ((X.tens Y).shift n)) := by
  induction n with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(upTens (X.shift n) Y).trans e.up⟩

lemma lift_class {n : ℕ} (hx : X.Starts n) (hy : Y.Above n)
    (a : X.H n →ₗ[R] Y.H n) :
    ∃ (f : X.V →ₗ[R] Y.V) (hf : X.Map Y f), hf.onH n = a := by
  let c : X.V →ₗ[R] X.cycles n := (X.p n).codRestrict (X.cycles n) fun x =>
    mem_cycles.mpr ⟨X.at_p _ _,hx.d_zero (X.at_p _ _)⟩
  have hc (x : X.cycles n) : c x.val = x := Subtype.ext (cyc_at x)
  let E (f : X.V →ₗ[R] Y.V) := ∀ x : X.cycles n,
    ∃ y : Y.cycles n, f x.val = y.val ∧ Y.cl n y = a (X.cl n x)
  have aux (m : ℕ) : ∃ f : X.V →ₗ[R] Y.V,
      (∀ i x, X.At i x → Y.At i (f x)) ∧ E f ∧
      (∀ i, n+m < i → ∀ x, X.At i x → f x = 0) ∧
      ∀ i, i ≤ n+m → ∀ x, X.At i x → Y.d (f x) = f (X.d x) := by
    induction m with
    | zero =>
      obtain ⟨u,hu⟩ := Module.projective_lifting_property (Y.cl n)
        (a.comp ((X.cl n).comp c)) (Y.cl_surj n)
      let f := (Y.cycles n).subtype.comp (u.comp (X.p n))
      have hf {i : ℕ} {x : X.V} (h : X.At i x) (hne : n ≠ i) : f x = 0 := by
        simp only [f,LinearMap.comp_apply,h.zero_of_ne hne,map_zero]
      refine ⟨f,?_,?_,fun i hi x h => hf h (by omega),?_⟩
      · intro i x h
        by_cases he : n = i
        · subst i
          exact cyc_at (u _)
        rw [hf h he]
        exact Y.at_zero _
      · intro x
        refine ⟨u x.val,?_,?_⟩
        · change (u (X.p n x.val)).val = _
          rw [show X.p n x.val = _ from cyc_at x]
        · have he := LinearMap.congr_fun hu x.val
          simp only [LinearMap.comp_apply,hc] at he
          exact he
      · intro i hi x h
        have hx' : X.d x = 0 := by
          rcases (show i ≤ n by omega).eq_or_lt with rfl|hl
          · exact hx.d_zero h
          rw [hx _ hl _ h,map_zero]
        rw [hx',map_zero]
        exact cyc_d (u _)
    | succ m ih =>
      obtain ⟨f,hf,he,hh,hd⟩ := ih
      let N := n+m
      let g := f.comp (X.d.comp (X.p (N+1)))
      have hg (x : X.V) : Y.At N (g x) := hf N _ (X.at_p (N+1) x).d
      have hb (x : X.V) : ∃ y, Y.d y = g x := by
        let z := X.p (N+1) x
        have hz : X.At N (X.d z) := (X.at_p (N+1) x).d
        rcases (show n ≤ N by omega).eq_or_lt with h|h
        · let t : X.cycles n := ⟨X.d z,mem_cycles.mpr ⟨h.symm ▸ hz,X.dd _⟩⟩
          obtain ⟨w,hw,hw'⟩ := he t
          have hw0 := (cl_zero t).mpr ⟨z,rfl⟩
          rw [hw0,map_zero] at hw'
          change ∃ y, Y.d y = f t.val
          rw [hw]
          exact (cl_zero w).mp hw'
        apply (Y.H_subsingleton_iff N).mp (hy N h) _ (hg x)
        change Y.d (f (X.d z)) = 0
        rw [hd _ le_rfl _ hz,dd,map_zero]
      obtain ⟨k,hk⟩ := lift_boundaries X Y N g hg hb
      let l := f + k.comp (X.p (N+1))
      have hl {i : ℕ} {x : X.V} (h : X.At i x) (hne : N+1 ≠ i) : l x = f x := by
        change f x + k (X.p (N+1) x) = _
        rw [h.zero_of_ne hne,map_zero,add_zero]
      refine ⟨l,?_,?_,?_,?_⟩
      · intro i x h
        by_cases hi : N+1 = i
        · subst i
          exact (hf _ _ h).add (hk _).1
        rw [hl h hi]
        exact hf _ _ h
      · intro x
        obtain ⟨w,hw,hw'⟩ := he x
        exact ⟨w,(hl (cyc_at x) (by omega)).trans hw,hw'⟩
      · intro i hi x h
        rw [hl h (by omega),hh _ (by omega) _ h]
      · intro i hi x h
        have he' : l (X.d x) = f (X.d x) := hl h.d_pred (by omega)
        rw [he']
        rcases (show i ≤ N+1 by omega).eq_or_lt with rfl|hlt
        · change Y.d (f x + k (X.p _ x)) = _
          rw [show X.p _ x = x from h,hh _ (by omega) _ h,zero_add,(hk x).2]
          change f (X.d (X.p _ x)) = _
          rw [show X.p _ x = x from h]
        rw [hl h hlt.ne']
        exact hd _ (by omega) _ h
  obtain ⟨f,hf,he,_,hd⟩ := aux X.top
  have hm : X.Map Y f := by
    refine ⟨hf,fun x => X.induction (fun y => Y.d (f y) = f (X.d y)) (by simp)
      (fun a b ha hb => by simp only [map_add,ha,hb]) ?_ x⟩
    intro i y h
    by_cases hi : i ≤ n+X.top
    · exact hd _ hi _ h
    rw [h.high (by omega)]
    simp
  refine ⟨f,hm,LinearMap.ext ?_⟩
  intro u
  obtain ⟨x,rfl⟩ := X.cl_surj _ u
  obtain ⟨y,hy,hy'⟩ := he x
  rw [Map.onH_cl,← hy']
  exact congrArg (Y.cl n) (Subtype.ext hy)

end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R}

lemma Map.cone_euler {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f)
    (hx : X.Closed) (hy : Y.Closed) : hf.cone.euler = Y.euler - X.euler := by
  rw [hf.cone_seq.euler hy hx.up,euler_up,sub_eq_add_neg]

lemma Map.cone_of_id (X : Ch R) : (Map.id X).cone.Acyclic := by
  intro n
  exact (Map.id X).cone_vanish (fun i => by
    have h : (Map.id X).onH i = LinearMap.id := LinearMap.ext (Map.onH_id X i)
    rw [h];exact injective_id) (fun u => ⟨u,Map.onH_id X n u⟩)

lemma SE.closed_left {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V} (s : X.SE Y Z f g)
    (hy : Y.Closed) (hz : Z.Closed) : X.Closed := by
  intro n
  exact Module.length_ne_top_iff.mp (length_nat_of_exact_middle _ _ (s.ex_left n)
    (hz.ne_top _) (hy.ne_top _)).1

lemma Map.cone_remove {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f)
    (hx : (X.tens Z).Closed) (hc : (hf.cone.tens Z).Closed) :
    (Y.tens Z).Closed ∧ (Y.tens Z).euler = (hf.cone.tens Z).euler + (X.tens Z).euler := by
  let s := hf.cone_seq.tens_right Z
  have hz := (upTens X Z).symm.closed hx.up
  have hy := s.closed_left hc hz
  refine ⟨hy,?_⟩
  rw [s.euler hy hz,(upTens X Z).euler,euler_up]
  abel

lemma Map.cone_remove_closed {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f) (hx : X.Closed)
    (hc : hf.cone.Closed) : Y.Closed :=
  hf.cone_seq.closed_left hc hx.up

lemma Above.peel {n : ℕ} (hy : Y.Above n) (a : X.Resolves (Y.H n)) :
    ∃ (f : (X.shift n).V →ₗ[R] Y.V) (hf : (X.shift n).Map Y f),
      (∀ i, n ≤ i → Subsingleton (hf.cone.H i)) ∧
      ∀ i, i < n → Nonempty (Y.H i ≃ₗ[R] hf.cone.H i) := by
  let e := (X.shiftH n).symm.trans a.e
  obtain ⟨f,hf,he⟩ := lift_class (X.shift_starts n) hy e.toLinearMap
  have hi (i : ℕ) : Injective (hf.onH i) := by
    by_cases h : i=n
    · subst i
      rw [he];exact e.injective
    have := shift_vanish a.clean h
    exact fun _ _ _ => Subsingleton.elim _ _
  refine ⟨f,hf,?_,?_⟩
  · intro i h
    apply hf.cone_vanish hi
    rcases h.eq_or_lt with rfl|hl
    · rw [he]
      exact e.surjective
    have := hy i hl
    exact fun _ => ⟨0,Subsingleton.elim _ _⟩
  · intro i h
    have := shift_vanish a.clean h.ne
    exact hf.cone_clean hi

/-- Induction on a bounded complex by realizing its highest homology module.
The side condition on homology is inherited under equivalence and by zero modules. -/
theorem homology_induction [IsRegularLocalRing R] (T : Ch R → Prop)
    (ok : ∀ (M : Type u) [AddCommGroup M] [Module R M], Prop)
    (ok₀ : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Subsingleton M], ok M)
    (ok_e : ∀ {M N : Type u} [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N], (M ≃ₗ[R] N) → ok M → ok N)
    (vac : ∀ X : Ch R, X.Acyclic → T X)
    (res : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      ok M → ∃ X : Ch R, Nonempty (X.Resolves M) ∧ T X)
    (up : ∀ X : Ch R, T X → T X.up)
    (cone : ∀ {X Y : Ch R} {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f), T X → T hf.cone → T Y)
    (Y : Ch R) (hY : ∀ i, ok (Y.H i)) : T Y := by
  suffices aux : ∀ (n : ℕ) (Y : Ch R), (∀ i, ok (Y.H i)) → Y.Above n → T Y from
    aux Y.top Y hY (Above.top Y)
  have hs (X : Ch R) (h : T X) (n : ℕ) : T (X.shift n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact up _ ih
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Y hY h
    obtain ⟨X,⟨a⟩,ht⟩ := res (Y.H n) (hY n)
    obtain ⟨f,hf,h₁,h₂⟩ := h.peel a
    apply cone hf (hs _ ht _)
    have hC (i : ℕ) : ok (hf.cone.H i) := by
      rcases lt_or_ge i n with hi|hi
      · exact ok_e (h₂ i hi).some (hY i)
      have := h₁ i hi
      exact ok₀ _
    cases n with
    | zero => exact vac _ (fun i => h₁ i (Nat.zero_le _))
    | succ n => exact ih n (by omega) _ hC (fun i hi => h₁ i hi)

theorem support_induction [IsRegularLocalRing R] (I : Ideal R) (T : Ch R → Prop)
    (vac : ∀ X : Ch R, X.Acyclic → T X)
    (res : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      Over I M → ∀ X : Ch R, X.Resolves M → X.Computes M → T X)
    (up : ∀ X : Ch R, T X → T X.up)
    (cone : ∀ {X Y : Ch R} {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f), T X → T hf.cone → T Y)
    (Y : Ch R) (hY : Y.Supported I) : T Y := by
  refine homology_induction T (fun M _ _ => Over I M) ?_ ?_ vac ?_ up @cone Y hY
  · intro M _ _ h
    unfold Over
    rw [Module.annihilator_eq_top_iff.mpr h]
    exact le_top.trans Ideal.le_radical
  · intro M N _ _ _ _ e h
    exact h.of_surjective e.toLinearMap e.surjective
  · intro M _ _ _ h
    obtain ⟨X,⟨a⟩,hc⟩ := exists_computing R M
    exact ⟨X,⟨a⟩,res M h X a hc⟩

end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre

variable {R : Type u} [CommRing R] {I J : Ideal R}

lemma Over.prod {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (h : Over I M) (k : Over I N) : Over I (M × N) := by
  intro x hx
  obtain ⟨a,ha⟩ := h hx
  obtain ⟨b,hb⟩ := k hx
  refine ⟨a+b,Module.mem_annihilator.mpr ?_⟩
  rintro ⟨y,z⟩
  rw [pow_add]
  refine Prod.ext ?_ ?_
  · change (x^a*x^b) • y = 0
    rw [mul_smul]
    exact Module.mem_annihilator.mp ha _
  · change (x^a*x^b) • z = 0
    rw [mul_smul,Module.mem_annihilator.mp hb,smul_zero]

lemma over_zero (I : Ideal R) : Over I PUnit.{u+1} := by
  unfold Over
  rw [Module.annihilator_eq_top_iff.mpr inferInstance]
  exact le_top.trans Ideal.le_radical

namespace Cycle

def pure {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M] (h : Over I M) :
    Cycle I := ⟨ModuleCat.of R M,ModuleCat.of R PUnit,inferInstance,inferInstance,h,over_zero I⟩

def minus (x : Cycle I) : Cycle I := ⟨x.neg,x.pos,x.fn',x.fp,x.hn,x.hp⟩

def plus (x y : Cycle I) : Cycle I :=
  ⟨ModuleCat.of R (x.pos × y.pos),ModuleCat.of R (x.neg × y.neg),
    inferInstance,inferInstance,x.hp.prod y.hp,x.hn.prod y.hn⟩

def eval (x : Cycle I) (N : Type u) [AddCommGroup N] [Module R N] : ℤ :=
  intersectionMultiplicity R x.pos N - intersectionMultiplicity R x.neg N

lemma pure_eval {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : Over I M) (N : Type u) [AddCommGroup N] [Module R N] :
    (pure h).eval N = intersectionMultiplicity R M N := by
  change intersectionMultiplicity R M N - intersectionMultiplicity R PUnit N = _
  rw [interMult_eq_zero_of_subsingleton_left (M := PUnit),sub_zero]

lemma minus_eval (x : Cycle I) (N : Type u) [AddCommGroup N] [Module R N] :
    x.minus.eval N = -x.eval N := (neg_sub _ _).symm

lemma zero_eval (I : Ideal R) (N : Type u) [AddCommGroup N] [Module R N] :
    (pure (over_zero I)).eval N = 0 := sub_self _

lemma pair_eval (x : Cycle I) (y : Cycle J) : x.pair y = x.eval y.pos - x.eval y.neg := rfl

variable [IsRegularLocalRing R]

lemma pair_comm (x : Cycle I) (y : Cycle J) : x.pair y = y.pair x := by
  unfold pair
  rw [interMult_comm (R := R) x.pos y.pos,interMult_comm (R := R) x.neg y.pos,
    interMult_comm (R := R) x.pos y.neg, interMult_comm (R := R) x.neg y.neg]
  abel

lemma pure_pair {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : Over I M) (x : Cycle J) : (pure h).pair x = x.eval M := by
  rw [pair_comm,pair_eval]
  change x.eval M - (intersectionMultiplicity R x.pos PUnit -
    intersectionMultiplicity R x.neg PUnit) = _
  rw [interMult_eq_zero_of_subsingleton_right,interMult_eq_zero_of_subsingleton_right,
    sub_zero,sub_zero]

lemma minus_pair (x : Cycle I) (y : Cycle J) : x.minus.pair y = -x.pair y := by
  rw [pair_eval,minus_eval,minus_eval,pair_eval]
  abel

lemma inter_prod {M N L : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [AddCommGroup L] [Module R L]
    [Module.Finite R L] (h : IsFiniteLength R ((M × N) ⊗[R] L)) :
    intersectionMultiplicity R (M × N) L =
      intersectionMultiplicity R M L + intersectionMultiplicity R N L :=
  (biadditive R M (M × N) N L (LinearMap.inl R M N) (LinearMap.snd R M N)
    (fun _ _ h => congrArg Prod.fst h) (by
      rintro ⟨a,b⟩
      change b = 0 ↔ ∃ x, (x,(0:N)) = (a,b)
      simp [eq_comm]) (fun b => ⟨(0,b),rfl⟩) h).1

lemma plus_eval (x y : Cycle I) {N : Type u} [AddCommGroup N] [Module R N] [Module.Finite R N]
    (ht : IsFiniteLength R ((R ⧸ I) ⊗[R] N)) :
    (x.plus y).eval N = x.eval N + y.eval N := by
  change intersectionMultiplicity R (x.pos × y.pos) N -
    intersectionMultiplicity R (x.neg × y.neg) N = _
  rw [inter_prod ((x.hp.prod y.hp).finite ht),inter_prod ((x.hn.prod y.hn).finite ht)]
  unfold eval
  abel

lemma plus_pair (x y : Cycle I) (z : Cycle J)
    (ht : IsFiniteLength R ((R ⧸ I) ⊗[R] (R ⧸ J))) :
    (x.plus y).pair z = x.pair z + y.pair z := by
  rw [pair_eval,plus_eval _ _ ((TensorProduct.comm _ _ _).isFiniteLength (z.hp.finite
    ((TensorProduct.comm _ _ _).isFiniteLength ht))),
    plus_eval _ _ ((TensorProduct.comm _ _ _).isFiniteLength (z.hn.finite
    ((TensorProduct.comm _ _ _).isFiniteLength ht))), pair_eval,pair_eval]
  abel

end Cycle

namespace Ch
variable [IsRegularLocalRing R] {X Y Z : Ch R} {x : Cycle I} {y : Cycle J}

inductive Represents (I : Ideal R) : Ch R → Cycle I → Prop
  | vacuum (X : Ch R) (h : X.Acyclic) : Represents I X (Cycle.pure (over_zero I))
  | resolve (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
      (h : Over I M) (X : Ch R) (a : X.Resolves M) (b : X.Computes M) :
      Represents I X (Cycle.pure h)
  | up {X : Ch R} {c : Cycle I} : Represents I X c → Represents I X.up c.minus
  | remove {X Y : Ch R} {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f)
      {c d : Cycle I} : Represents I X c → Represents I hf.cone d → Represents I Y (d.plus c)

theorem represent (h : X.Supported I) : ∃ x : Cycle I, Represents I X x := by
  refine support_induction I (fun W => ∃ c, Represents I W c) ?_ ?_ ?_ ?_ _ h
  · exact fun W hw => ⟨_,.vacuum W hw⟩
  · intro M _ _ _ hm W a b
    exact ⟨_,.resolve M hm W a b⟩
  · rintro W ⟨c,hc⟩
    exact ⟨_,hc.up⟩
  · rintro W U f hf ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨_,.remove hf hc hd⟩

theorem Represents.eval (a : Represents I X x)
    {N : Type u} [AddCommGroup N] [Module R N] [Module.Finite R N] (b : Y.Resolves N)
    (ht : IsFiniteLength R ((R ⧸ I) ⊗[R] N)) :
    (X.tens Y).Closed ∧ (X.tens Y).euler = x.eval N := by
  induction a with
  | vacuum X h => exact ⟨(h.tens _).closed,(h.tens _).euler.trans (Cycle.zero_eval _ _).symm⟩
  | resolve M hm X _ c =>
    exact ⟨c.closed b (hm.finite ht),(c.euler b).trans (Cycle.pure_eval _ _).symm⟩
  | @up X x _ ih => exact ⟨(upTens X Y).symm.closed ih.1.up,
      by rw [(upTens X Y).euler,euler_up,ih.2,Cycle.minus_eval]⟩
  | remove hf _ _ ha hb =>
    obtain ⟨h,h'⟩ := hf.cone_remove ha.1 hb.1
    exact ⟨h,by rw [h',ha.2,hb.2,Cycle.plus_eval _ _ ht]⟩

theorem Represents.pair (a : Represents I X x) (b : Represents J Y y)
    (ht : IsFiniteLength R ((R ⧸ I) ⊗[R] (R ⧸ J))) :
    (X.tens Y).Closed ∧ (X.tens Y).euler = x.pair y := by
  induction a with
  | vacuum X h =>
    exact ⟨(h.tens _).closed,by rw [(h.tens _).euler,Cycle.pair_eval,Cycle.zero_eval,
      Cycle.zero_eval,sub_zero]⟩
  | resolve M hm X c _ =>
    obtain ⟨h,h'⟩ := b.eval c ((TensorProduct.comm _ _ _).isFiniteLength (hm.finite ht))
    exact ⟨(flip _ _).closed h,by rw [(flip X Y).euler,h',Cycle.pure_pair]⟩
  | @up X x _ ih => exact ⟨(upTens X Y).symm.closed ih.1.up,
      by rw [(upTens X Y).euler,euler_up,ih.2,Cycle.minus_pair]⟩
  | remove hf _ _ ha hb =>
    obtain ⟨h,h'⟩ := hf.cone_remove ha.1 hb.1
    exact ⟨h,by rw [h',ha.2,hb.2,Cycle.plus_pair _ _ _ ht]⟩

end Ch
end Serre
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch

variable {R : Type u} [CommRing R] {X Y : Ch R}

def unitL (X : Ch R) : ((one R R).tens X).Iso X where
  e := TensorProduct.lid R _
  hom := by
    apply map_of_tensor
    · intro i j a b ha hb
      cases i with
      | zero =>
        rw [zero_add]
        exact hb.smul a
      | succ i =>
        have h : a = 0 := (show 0 = a from ha).symm
        simp [h,At]
    · intro i j a b ha hb
      change X.d (a • b) = TensorProduct.lid R X.V (((one R R).tens X).d (a ⊗ₜ[R] b))
      rw [one_tens_d,LinearMap.lTensor_tmul,lid_tmul,map_smul]

def mult (X : Ch R) (a : R) : X.Map X (a • LinearMap.id) := (Map.id X).smul a

abbrev line (a : R) : Ch R := ((one R R).mult a).cone

lemma mult_class (X : Ch R) (a : R) (i : ℕ) (x : X.H i) :
    (X.mult a).onH i x = a • x := by
  obtain ⟨z,rfl⟩ := X.cl_surj i x
  rw [Map.onH_cl,← map_smul]
  rfl

lemma mult_tens (X : Ch R) (a : R) (i : ℕ) (x : ((one R R).tens X).H i) :
    (((one R R).mult a).tens (Map.id X)).onH i x = a • x := by
  have h : ∀ u, TensorProduct.map (a • LinearMap.id (R := R) (M := R))
      (LinearMap.id (R := R) (M := X.V)) u =
      (a • LinearMap.id (R := R) (M := R ⊗[R] X.V)) u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add _ _ ha hb => rw [map_add,map_add,ha,hb]
    | tmul c z => exact (smul_tmul' a c z).symm
  exact (Map.onH_congr _ (((one R R).tens X).mult a) h i x).trans (mult_class _ _ _ _)

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

def Resolves.change (h : X.Resolves M) (e : M ≃ₗ[R] N) : X.Resolves N :=
  ⟨h.clean,h.e.trans e⟩

def Iso.resolves (e : X.Iso Y) (h : Y.Resolves M) : X.Resolves M :=
  ⟨fun n => by have := h.clean n;exact (e.onH (n+1)).toEquiv.subsingleton,
    (e.onH 0).trans h.e⟩

lemma line_resolves (b : X.Resolves M) (a : R) (ha : IsSMulRegular M a) :
    Nonempty (((line a).tens X).Resolves
      (M ⧸ LinearMap.range (a • LinearMap.id (R := R) (M := M)))) := by
  let h := ((one R R).mult a).tens (Map.id X)
  let B := (one R R).tens X
  let e := (unitL X).resolves b
  have hi (i : ℕ) : Injective (h.onH i) := by
    cases i with
    | zero =>
      intro x y hxy
      rw [mult_tens,mult_tens] at hxy
      apply e.e.injective
      apply ha
      change a • e.e x = a • e.e y
      rw [← map_smul,← map_smul,hxy]
    | succ i => have := e.clean i; exact fun _ _ _ => Subsingleton.elim _ _
  have hc : h.cone.Concentrated := fun n =>
    h.cone_vanish hi (by have := e.clean n; exact fun _ => ⟨0,Subsingleton.elim _ _⟩)
  have he : Submodule.map e.e.toLinearMap (LinearMap.range (h.onH 0)) =
      LinearMap.range (a • LinearMap.id (R := R) (M := M)) := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨e.e x,by rw [mult_tens,LinearMap.smul_apply,LinearMap.id_apply,map_smul];rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := e.e.surjective y
      exact ⟨_,⟨x,rfl⟩,by rw [mult_tens,LinearMap.smul_apply,LinearMap.id_apply,map_smul];rfl⟩
  exact ⟨(((one R R).mult a).coneTens X).resolves
    ⟨hc,h.cone_zero.trans (Submodule.Quotient.equiv _ _ e.e he)⟩⟩

def kos (X : Ch R) : List R → Ch R
  | [] => X
  | a :: xs => kos ((line a).tens X) xs

lemma kos_resolves (b : X.Resolves M) (xs : List R) (h : KRegular M xs) :
    Nonempty ((X.kos xs).Resolves (KH R M xs 0)) := by
  induction xs generalizing X M with
  | nil =>
    obtain ⟨e⟩ := kh_zero_equiv (R := R) (M := M) []
    have he : Ideal.ofList ([]:List R) • (⊤:Submodule R M) = ⊥ := by
      rw [Ideal.ofList_nil,Submodule.bot_smul]
    let e' := e.trans ((Submodule.quotEquivOfEq _ _ he).trans (Submodule.quotEquivOfEqBot ⊥ rfl))
    exact ⟨b.change e'.symm⟩
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := h
    obtain ⟨b'⟩ := line_resolves b a ha
    obtain ⟨c⟩ := ih b' hx
    obtain ⟨e⟩ := kh_cons_regular a xs ha 0
    exact ⟨c.change e.symm⟩

abbrev koszul (xs : List R) : Ch R := (one R R).kos xs

lemma koszul_resolves (xs : List R) (h : KRegular R xs) :
    Nonempty ((koszul xs).Resolves (R ⧸ Ideal.ofList xs)) := by
  obtain ⟨a⟩ := kos_resolves (oneRes R R) xs h
  obtain ⟨e⟩ := kh_zero_equiv (R := R) (M := R) xs
  have he : Ideal.ofList xs • (⊤:Submodule R R) = Ideal.ofList xs := by
    change Ideal.ofList xs * (⊤:Ideal R) = _
    rw [Ideal.mul_top]
  exact ⟨a.change (e.trans (Submodule.quotEquivOfEq _ _ he))⟩

variable [IsRegularLocalRing R] {P : Ideal R} {x : Cycle P}

lemma test_finite (t : TestSequence P) (h : KRegular R t.xs) :
    IsFiniteLength R ((R ⧸ P) ⊗[R] (R ⧸ Ideal.ofList t.xs)) := by
  obtain ⟨e⟩ := tor_koszul t.xs h (R ⧸ P) 0
  exact (e.symm.trans (torZeroEquiv _ _ _)).isFiniteLength ((t.sign (Over.self P)).1 0)

lemma Represents.test (a : Represents P X x) (t : TestSequence P) (h : KRegular R t.xs) :
    (X.tens (koszul t.xs)).Closed ∧ (X.tens (koszul t.xs)).euler = x.value t := by
  obtain ⟨b⟩ := koszul_resolves _ h
  obtain ⟨hf,he⟩ := a.eval b (test_finite t h)
  unfold Cycle.eval at he
  rw [interMult_koszul _ h,interMult_koszul _ h] at he
  exact ⟨hf,he⟩

end Serre.Ch
end
end

end SerrePositiveModulesAux
