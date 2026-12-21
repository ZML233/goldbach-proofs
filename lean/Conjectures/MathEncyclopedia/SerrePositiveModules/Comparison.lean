import Conjectures.MathEncyclopedia.SerrePositiveModules.Rays
import Conjectures.MathEncyclopedia.SerrePositiveModules.Reduction

-- SPDX-License-Identifier: Apache-2.0
namespace SerrePositiveModulesAux

section
open Function Module
universe u
noncomputable section
namespace Serre

lemma factors {T S A : Type u} [Ring T] [Ring S] [Ring A]
    {f : T →+* S} (hf : Surjective f) (ρ : T →+* A) (h : RingHom.ker f ≤ RingHom.ker ρ) :
    ∃ σ : S →+* A, ∀ t, σ (f t) = ρ t := by
  obtain ⟨g,hg⟩ := hf.hasRightInverse
  exact ⟨f.liftOfRightInverse g hg ⟨ρ,h⟩,fun t =>
    DFunLike.congr_fun (f.liftOfRightInverse_comp g hg ⟨ρ,h⟩) t⟩

variable {T S A D W U : Type u} [CommRing T] [CommRing S] [CommRing A] [Ring D]
    [AddCommGroup W] [Module D W] [AddCommGroup U] [Module D U]
    {f : T →+* S}

lemma factor_module [Module A W] [SMulCommClass A D W] (hf : Surjective f)
    (ρ : T →+* A) (h : ∀ t ∈ RingHom.ker f, ∀ x : W, ρ t • x = 0) :
    ∃ _ : Module S W, SMulCommClass S D W ∧ SMulCommClass S A W ∧
      ∀ t (x : W), f t • x = ρ t • x := by
  let φ := (Module.toModuleEnd D W (S:=A)).comp ρ
  have hk : RingHom.ker f ≤ RingHom.ker φ :=
    fun t ht => RingHom.mem_ker.mpr (LinearMap.ext (h t ht))
  obtain ⟨σ,hσ⟩ := factors hf φ hk
  letI := Module.compHom W σ
  have e (t : T) (x : W) : f t • x = ρ t • x := DFunLike.congr_fun (hσ t) x
  refine ⟨inferInstance,⟨fun s d x => ?_⟩,⟨fun s a x => ?_⟩,e⟩
  · exact (σ s).map_smul d x
  obtain ⟨t,rfl⟩ := hf s
  rw [e,e,smul_comm]

lemma image_flat [Module T W] [Module S U] [Module.Flat T W]
    (hf : Surjective f) {r : T} (hr : f r = 0)
    (q : W →ₗ[D] U) (hs : Surjective q) (h : ∀ a : T, ∀ w, q (a • w) = f a • q w)
    (hk : ∀ z, q z = 0 → ∃ y, z = r • y) : Module.Flat S U := by
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro n g x hx
  choose a ha using fun i => hf (g i)
  choose w hw using fun i => hs (x i)
  have eh : q (∑ i, a i • w i) = 0 := by
    rw [map_sum];simp only [h,ha,hw,hx]
  obtain ⟨z,hz⟩ := hk _ eh
  let b : Fin (n+1) → T := Fin.cons (-r) a
  let v : Fin (n+1) → W := Fin.cons z w
  have e : ∑ i, b i • v i = 0 := by
    rw [Fin.sum_univ_succ];simp only [b,v,Fin.cons_zero,Fin.cons_succ,hz,neg_smul,neg_add_cancel]
  obtain ⟨m,c,y,hy,hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero e
  refine ⟨m,fun i j => f (c i.succ j),fun j => q (y j),fun i => ?_,fun j => ?_⟩
  · have e := congrArg q (hy i.succ)
    simpa only [v,Fin.cons_succ,hw,map_sum,h] using e
  have e := congrArg f (hc j)
  rw [Fin.sum_univ_succ] at e
  simpa only [b,Fin.cons_zero,Fin.cons_succ,map_add,map_mul,map_sum,map_neg,hr,neg_zero,zero_mul,
    zero_add,ha,map_zero] using e

lemma descend {V : Type u} [AddCommGroup V] [Module D V] {q : W →ₗ[D] U}
    (hq : Surjective q) (g : W →ₗ[D] V) (h : ∀ w, q w = 0 → g w = 0) :
    ∃ t : U →ₗ[D] V, ∀ w, t (q w) = g w :=
  ⟨LinearMap.liftOfSurjective hq ⟨g,h⟩,fun _ => LinearMap.equivOfSurjective_apply hq _⟩

end Serre
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
variable {T S A B D W Y U V : Type u} [CommRing T] [CommRing S] [CommRing A] [CommRing B]
    [Ring D] [AddCommGroup W] [Module A W] [Module D W]
    [AddCommGroup Y] [Module B Y] [Module D Y]
    [AddCommGroup U] [Module A U] [Module D U]
    [AddCommGroup V] [Module B V] [Module D V]

structure Portal (σ : A →+* B) (a : A) (l : W →ₗ[D] Y) : Prop where
  lin : ∀ b : A, ∀ w, l (b • w) = σ b • l w
  sur : Surjective l
  ker : ∀ w, l w = 0 ↔ ∃ z, w = a • z
  reg : IsSMulRegular W a

structure Pane (f : T →+* S) (r : T) (ρ : T →+* A) [Module S U] (q : W →ₗ[D] U) : Prop where
  lin : ∀ a : A, ∀ w, q (a • w) = a • q w
  sur : Surjective q
  ker : ∀ w, q w = 0 ↔ ∃ z, w = ρ r • z
  act : ∀ t (x : U), f t • x = ρ t • x

variable {σ : A →+* B} {a : A} {l : W →ₗ[D] Y} {f : T →+* S} {r : T} {ρ : T →+* A}

lemma pane_module [SMulCommClass A D U] (hf : Surjective f)
    (hr : RingHom.ker f = Ideal.span {r}) (ρ : T →+* A) (q : W →ₗ[D] U)
    (lin : ∀ a : A, ∀ w, q (a • w) = a • q w) (hs : Surjective q)
    (he : ∀ w, q w = 0 ↔ ∃ z, w = ρ r • z) :
    ∃ _ : Module S U, SMulCommClass S D U ∧ SMulCommClass S A U ∧ Pane f r ρ q := by
  have h : ∀ t ∈ RingHom.ker f, ∀ x : U, ρ t • x = 0 := by
    intro t ht x
    obtain ⟨w,rfl⟩ := hs x
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (hr ▸ ht : t ∈ Ideal.span {r})
    rw [←lin,map_mul,mul_smul]
    exact (he _).mpr ⟨_,rfl⟩
  obtain ⟨m,d,e,k⟩ := factor_module (D:=D) hf ρ h
  exact ⟨m,d,e,lin,hs,he,k⟩

abbrev slice (W : Type u) [AddCommGroup W] [Module A W] (a : A) :=
  Fibre W (Ideal.span {a})

lemma pane_slice [SMulCommClass A D W] (hf : Surjective f)
    (hr : RingHom.ker f = Ideal.span {r}) (ρ : T →+* A) :
    ∃ _ : Module S (slice W (ρ r)), SMulCommClass S D (slice W (ρ r)) ∧
      SMulCommClass S A (slice W (ρ r)) ∧
      Pane f r ρ (toFibre D W (Ideal.span {ρ r})) :=
  pane_module hf hr ρ _ (fun _ _ => rfl) (fibre_sur _ _ _)
    (fun w => (fibre_ker D W _ w).trans times_one)

lemma Portal.lift_reg (e : Portal σ a l) {b : A} (hb : IsSMulRegular Y (σ b))
    (sep : ∀ w : W, (∀ n : ℕ, ∃ y, w = a^n • y) → w = 0) :
    IsSMulRegular W b := by
  refine mod_regular ?_ e.reg sep
  intro x y he
  apply (e.ker _).mp
  apply isSMulRegular_iff_right_eq_zero_of_smul.mp hb
  rw [←e.lin,he];exact (e.ker _).mpr ⟨_,rfl⟩

namespace Pane
variable [Module S U] [Module S V] {q : W →ₗ[D] U} {s : Y →ₗ[D] V}
    (u : Pane f r ρ q) (v : Pane f r (σ.comp ρ) s) (e : Portal σ a l)

lemma flat [Module T W] [Module.Flat T W] (u : Pane f r ρ q)
    (hf : Surjective f) (hr : f r = 0)
    (hm : ∀ t : T, ∀ w : W, t • w = ρ t • w) : Module.Flat S U :=
  image_flat hf hr q u.sur (fun t w => by rw [hm,u.lin,u.act]) fun w => by
    rw [u.ker];simpa only [hm] using (id : (∃ z, w = ρ r • z) → ∃ z, w = ρ r • z)

include u v e in
lemma cross (hf : Surjective f) (h : IsSMulRegular Y (σ (ρ r))) :
    ∃ m : U →ₗ[D] V, Portal σ a m ∧ ∀ t : S, ∀ x, m (t • x) = t • m x := by
  have hk (w) (hw : q w = 0) : (s.comp l) w = 0 := by
    obtain ⟨z,rfl⟩ := (u.ker _).mp hw
    rw [LinearMap.comp_apply,e.lin];exact (v.ker _).mpr ⟨_,rfl⟩
  obtain ⟨m,hm⟩ := descend u.sur (s.comp l) hk
  have he (b : A) (x : U) : m (b • x) = σ b • m x := by
    obtain ⟨w,rfl⟩ := u.sur x
    rw [←u.lin,hm,hm,LinearMap.comp_apply,e.lin,v.lin];rfl
  refine ⟨m,⟨he,?_,?_,?_⟩,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := (v.sur.comp e.sur) z
    exact ⟨_,hm x⟩
  · intro x
    obtain ⟨w,rfl⟩ := u.sur x
    rw [hm,LinearMap.comp_apply,v.ker]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := e.sur y
      have hl : l (w - ρ r • z) = 0 := by rw [map_sub,e.lin,hy];exact sub_self _
      obtain ⟨t,ht⟩ := (e.ker _).mp hl
      have hv : q (ρ r • z) = 0 := (u.ker _).mpr ⟨_,rfl⟩
      exact ⟨q t,by rw [←u.lin,←ht,map_sub,hv,sub_zero]⟩
    rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := u.sur x
    apply (v.ker _).mp
    rw [←show m (q w) = s (l w) from hm w]
    rw [hx,←u.lin,hm,LinearMap.comp_apply,(e.ker _).mpr ⟨z,rfl⟩,map_zero]
  · rw [isSMulRegular_iff_right_eq_zero_of_smul]
    intro x hx
    obtain ⟨w,rfl⟩ := u.sur x
    rw [←u.lin,u.ker] at hx
    obtain ⟨z,hz⟩ := hx
    have hy : l z = 0 := by
      apply isSMulRegular_iff_right_eq_zero_of_smul.mp h
      rw [←e.lin,←hz];exact (e.ker _).mpr ⟨w,rfl⟩
    obtain ⟨t,rfl⟩ := (e.ker _).mp hy
    apply (u.ker _).mpr
    rw [smul_comm (ρ r)] at hz
    exact ⟨t,e.reg hz⟩
  intro t x
  obtain ⟨t,rfl⟩ := hf t
  rw [u.act,v.act,he];rfl

end Pane
end Serre
end
end

section
open Function Module TensorProduct
universe u
noncomputable section
namespace Serre
variable {S A B D U V Z : Type u} [CommRing S] [CommRing A] [CommRing B] [Ring D]
  [AddCommGroup U] [Module S U] [Module D U] [SMulCommClass S D U]
  [AddCommGroup V] [Module S V] [Module D V] [SMulCommClass S D V]
  [AddCommGroup Z] [Module S Z] [Module D Z] [SMulCommClass S D Z]
  (F : Ch S) {f : U →ₗ[D] V} {g : V →ₗ[D] Z}

def overLin (f : U →ₗ[D] V) (hl : ∀ t : S, ∀ x, f (t • x) = t • f x) :
    U →ₗ[S] V := ⟨f.toAddMonoidHom,hl⟩

lemma Ch.coeffMap (h : ∀ t : S, ∀ x, f (t • x) = t • f x) :
    (F.withModule D U).Map (F.withModule D V) (Serre.slide F.V f h) := by
  have e (l : F.V →ₗ[S] F.V) (z : U ⊗[S] F.V) :
      Plain.extend D V l (Serre.slide F.V f h z) = Serre.slide F.V f h (Plain.extend D U l z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | tmul => rfl
  refine ⟨fun i z hz => ?_,e F.d⟩
  exact (e (F.p i) z).trans (congrArg _ (show Plain.extend D U (F.p i) z = z from hz))

lemma Ch.coeffSeq (h : ∀ t : S, ∀ x, f (t • x) = t • f x)
    (k : ∀ t : S, ∀ x, g (t • x) = t • g x)
    (hi : Injective f) (hs : Surjective g) (he : Exact f g) :
    Plain.SE (F.withModule D U) (F.withModule D V) (F.withModule D Z)
      (Serre.slide F.V f h) (Serre.slide F.V g k) :=
  ⟨F.coeffMap h,F.coeffMap k,
    Module.Flat.rTensor_preserves_injective_linearMap (overLin f h) hi,
    LinearMap.rTensor_surjective F.V (show Surjective (overLin g k) from hs),
    Module.Flat.rTensor_exact F.V (show Exact (overLin f h) (overLin g k) from he)⟩

namespace Act
variable [Module A U] [SMulCommClass S A U] [SMulCommClass A D U]

lemma extend_smul {M N : Type u} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (h : M →ₗ[S] N) (a : A) (x : U ⊗[S] M) :
    Plain.extend D U h (a • x) = a • Plain.extend D U h x := by
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => rw [smul_add,map_add,map_add,smul_add,hx,hy]

abbrev coupled (A D U : Type u) [CommRing A] [Ring D] [AddCommGroup U] [Module S U]
    [Module D U] [SMulCommClass S D U] [Module A U] [SMulCommClass S A U] [SMulCommClass A D U] :
    Act A D where
  c := F.withModule D U
  grade a i x hx := (extend_smul (D:=D) (F.p i) a (show U ⊗[S] F.V from x)).trans
    (congrArg (a • ·) (show Plain.extend D U (F.p i) x = x from hx))
  diff a x := extend_smul (D:=D) F.d a (show U ⊗[S] F.V from x)

lemma scalar_slide (a : A) :
    let k := (single A D U).m a
    let l : ∀ s : S, ∀ x, k (s • x) = s • k x := fun s x => (smul_comm s a x).symm
    Serre.slide F.V k l = (coupled F A D U).m a := by
  intro k l
  apply LinearMap.ext
  intro z
  change Serre.slide F.V k l z = a • z
  induction z using TensorProduct.inductionOn with
  | tmul => rfl
  | add _ _ hx hy => rw [map_add,smul_add,hx,hy]

variable [Module B V] [SMulCommClass S B V] [SMulCommClass B D V]
    {σ : A →+* B} {a : A}

lemma couple_reduction (e : Portal σ a f) (hl : ∀ s : S, ∀ x, f (s • x) = s • f x) :
    (coupled F A D U).Reduction (coupled F B D V) σ (Serre.slide F.V f hl) a := by
  let k := (single A D U).m a
  have h : ∀ s : S, ∀ x, k (s • x) = s • k x := fun s x => (smul_comm s a x).symm
  have b := F.coeffSeq h hl e.reg e.sur (show Exact k f from
    fun z => (e.ker z).trans (exists_congr fun _ => eq_comm))
  rw [scalar_slide F a] at b
  refine ⟨⟨F.coeffMap hl,fun t z => ?_⟩,b.inj,b.sur,fun z =>
    (b.ex z).trans (exists_congr fun _ => eq_comm)⟩
  change Serre.slide F.V f hl (t • (z : U ⊗[S] F.V)) = σ t • Serre.slide F.V f hl z
  induction z using TensorProduct.inductionOn with
  | tmul u x => change f (t • u) ⊗ₜ[S] x = (σ t • f u) ⊗ₜ[S] x;rw [e.lin]
  | add _ _ hx hy => rw [smul_add,map_add,map_add,hx,hy,smul_add]

end Act
end Serre
end
end

section
open Function Module TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R D : Type u} [CommRing R] [Ring D] (F : Ch R)
    (D : Type u) [Ring D] (W : Type u) [AddCommGroup W] [Module R W] [Module D W]
    [SMulCommClass R D W]

def liftCyc (i) : LinearMap.ker F.d →ₗ[R] F.cycles i :=
  ((F.p i).comp (LinearMap.ker F.d).subtype).codRestrict (F.cycles i) fun z => by
    apply mem_cycles.mpr
    exact ⟨F.at_p _ _,by
      cases i with
      | zero => exact F.dz _
      | succ i => rw [LinearMap.comp_apply,F.ds,Submodule.subtype_apply,
          show F.d z.val = 0 from z.property,map_zero]⟩

def boundaryAt (i) : F.V →ₗ[R] F.cycles i :=
  (F.d.comp (F.p (i+1))).codRestrict _ fun z =>
    mem_cycles.mpr ⟨(F.at_p _ _).d,F.dd _⟩

lemma boundaryAt_exact (i) : Exact (F.boundaryAt i) (F.cl i) := by
  intro z
  rw [cl_zero_at]
  constructor
  · rintro ⟨w,h,hw⟩
    exact ⟨w,Subtype.ext (show F.d (F.p (i+1) w) = z.val by rw [show F.p (i+1) w = w from h,hw])⟩
  rintro ⟨w,rfl⟩
  exact ⟨_,F.at_p _ _,rfl⟩

abbrev put (i) := Plain.extend D W (F.cycles i).subtype

lemma on_put (i) (z : W ⊗[R] F.cycles i) :
    F.put D W i z ∈ (F.withModule D W).cycles i := by
  apply Plain.mem_cycles.mpr
  change Plain.extend D W (F.p i) _ = _ ∧ Plain.extend D W F.d _ = 0
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy,add_zero,true_and]
  | tmul w x =>
    simp only [put,Plain.extend_pure,Submodule.subtype_apply,show F.p i x.val = x.val from cyc_at x,
      cyc_d,tmul_zero,and_self]

def toClass (i) : W ⊗[R] F.cycles i →ₗ[D] (F.withModule D W).H i :=
  ((F.withModule D W).cl i).comp ((F.put D W i).codRestrict _ (F.on_put D W i))

variable [Module.Flat R W]
lemma put_sur (i) (z : (F.withModule D W).cycles i) :
    ∃ t : W ⊗[R] F.cycles i, F.put D W i t = z.val := by
  have h : Exact (LinearMap.ker F.d).subtype F.d := by rw [LinearMap.exact_iff,Submodule.range_subtype]
  obtain ⟨y,hy⟩ := (Module.Flat.lTensor_exact W h z.val).mp (Plain.cyc_d z)
  refine ⟨Plain.extend D W (F.liftCyc i) y,?_⟩
  have e : ∀ y : W ⊗[R] LinearMap.ker F.d,
      F.put D W i (Plain.extend D W (F.liftCyc i) y) =
        Plain.extend D W (F.p i) (Plain.extend D W (LinearMap.ker F.d).subtype y) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul => rfl
    | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  rw [e,show Plain.extend D W (LinearMap.ker F.d).subtype y = z.val from hy]
  exact Plain.cyc_at z

lemma toClass_sur (i) : Surjective (F.toClass D W i) := by
  intro x
  obtain ⟨z,rfl⟩ := (F.withModule D W).cl_surj _ x
  obtain ⟨t,ht⟩ := F.put_sur D W i z
  exact ⟨t,congrArg ((F.withModule D W).cl i) (Subtype.ext ht)⟩

lemma toClass_ker (i) (z : W ⊗[R] F.cycles i) :
    F.toClass D W i z = 0 ↔ Plain.extend D W (F.cl i) z = 0 := by
  have e (y : W ⊗[R] F.V) : F.put D W i (Plain.extend D W (F.boundaryAt i) y) =
      (F.withModule D W).d ((F.withModule D W).p (i+1) y) := by
    induction y using TensorProduct.inductionOn with
    | tmul => rfl
    | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
  have h : Exact (Plain.extend D W (F.boundaryAt i)) (Plain.extend D W (F.cl i)) :=
    Module.Flat.lTensor_exact W (F.boundaryAt_exact i)
  rw [h,toClass,LinearMap.comp_apply,Plain.cl_zero_at]
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨w,Module.Flat.lTensor_preserves_injective_linearMap (M:=W)
      (F.cycles i).subtype (Submodule.subtype_injective _) ?_⟩
    change F.put D W i _ = F.put D W i z
    rw [e,show (F.withModule D W).p _ w = w from hw];exact he
  rintro ⟨w,rfl⟩
  exact ⟨_,Plain.at_p _ _ w,(e w).symm⟩

def classIso (i) : W ⊗[R] F.H i ≃ₗ[D] (F.withModule D W).H i := by
  let f := Plain.extend D W (F.cl i)
  have hs : Surjective f := LinearMap.lTensor_surjective _ (F.cl_surj i)
  exact (f.quotKerEquivOfSurjective hs).symm.trans
    ((Submodule.quotEquivOfEq _ _ (Submodule.ext fun z => (F.toClass_ker D W i z).symm)).trans
      ((F.toClass D W i).quotKerEquivOfSurjective (F.toClass_sur D W i)))

end Serre.Ch
end
end

section
open Function Module TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R A D M : Type u} [CommRing R] [CommRing A] [Ring D]
    {F : Ch R} [AddCommGroup M] [Module R M]
    (D : Type u) [Ring D] (W : Type u) [AddCommGroup W] [Module R W] [Module D W]
    [SMulCommClass R D W] (e : F.Resolves M)

namespace Resolves
abbrev aug := e.e.toLinearMap.comp F.eta
lemma aug_zero (x : F.V) : e.aug (F.d x) = 0 := by
  rw [aug,LinearMap.comp_apply,F.eta_d,map_zero]
lemma aug_proj (x : F.V) : e.aug (F.p 0 x) = e.aug x := by
  rw [aug,LinearMap.comp_apply,F.eta_proj];rfl
lemma aug_sur : Surjective e.aug := e.e.surjective.comp F.eta_surj
lemma aug_at (i) (x : F.V) : e.aug (F.p (i+1) x) = 0 := by
  rw [←e.aug_proj,F.pp,if_neg (by omega),map_zero]

lemma aug_tensor_map [Module A W] [SMulCommClass R A W] [SMulCommClass A D W] :
    (Act.coupled F A D W).Map (Act.single A D (W ⊗[R] M)) (RingHom.id A)
      (Plain.extend D W e.aug) := by
  refine ⟨⟨?_,?_⟩,Act.extend_smul _⟩
  · rintro (_|i) z hz
    · rfl
    change 0 = Plain.extend D W e.aug z
    rw [←show Plain.extend D W (F.p (i+1)) z = z from hz,Plain.extend_comp]
    have h : e.aug.comp (F.p (i+1)) = 0 := LinearMap.ext (e.aug_at i)
    rw [h];change 0 = LinearMap.lTensor W (0 : F.V →ₗ[R] M) z
    simp
  intro z
  change 0 = Plain.extend D W e.aug (Plain.extend D W F.d z)
  rw [Plain.extend_comp,show e.aug.comp F.d = 0 from LinearMap.ext e.aug_zero]
  change 0 = LinearMap.lTensor W (0 : F.V →ₗ[R] M) z
  simp

variable [Module.Flat R W]
lemma aug_tensor_ker (z : (F.withModule D W).cycles 0)
    (hz : Plain.extend D W e.aug z.val = 0) :
    (F.withModule D W).cl 0 z = 0 := by
  obtain ⟨t,ht⟩ := F.put_sur D W 0 z
  have h : F.toClass D W 0 t = (F.withModule D W).cl 0 z :=
    congrArg ((F.withModule D W).cl 0) (Subtype.ext ht)
  rw [←h,F.toClass_ker]
  apply (Plain.extendEquiv (D:=D) W e.e).injective
  rw [map_zero]
  change Plain.extend D W e.e.toLinearMap (Plain.extend D W (F.cl 0) t) = 0
  rw [Plain.extend_comp,show e.e.toLinearMap.comp (F.cl 0) = e.aug.comp (F.cycles 0).subtype
    from LinearMap.ext fun x => congrArg e.e (F.eta_cl x).symm,
    ←Plain.extend_comp,show Plain.extend D W (F.cycles 0).subtype t = z.val from ht]
  exact hz

lemma aug_quasi [Module A W] [SMulCommClass R A W] [SMulCommClass A D W] :
    (e.aug_tensor_map D W (A:=A)).hom.cone.Acyclic := by
  let h := (e.aug_tensor_map D W (A:=A)).hom
  apply h.cone_acyclic
  rintro (_|i)
  · constructor
    · rw [injective_iff_map_eq_zero]
      intro z
      obtain ⟨x,rfl⟩ := (F.withModule D W).cl_surj _ z
      rw [Plain.Map.onH_cl,Plain.cl_zero]
      rintro ⟨y,hy⟩
      exact e.aug_tensor_ker D W x hy.symm
    intro z
    obtain ⟨x,rfl⟩ := (Act.single A D (W ⊗[R] M)).c.cl_surj _ z
    have hs : Surjective (Plain.extend D W e.aug) := LinearMap.lTensor_surjective _ e.aug_sur
    obtain ⟨y,hy⟩ := hs x.val
    let u : (F.withModule D W).cycles 0 :=
      ⟨_,Plain.mem_cycles.mpr ⟨Plain.at_p _ 0 y,(F.withModule D W).dz y⟩⟩
    refine ⟨_,(h.onH_cl 0 u).trans (congrArg _ (Subtype.ext ?_))⟩
    rw [Plain.Map.onCycles_val]
    change Plain.extend D W e.aug (Plain.extend D W (F.p 0) _) = _
    rw [Plain.extend_comp,show e.aug.comp (F.p 0) = e.aug from LinearMap.ext e.aug_proj]
    exact hy
  have := e.clean i
  have := (F.classIso D W (i+1)).symm.toEquiv.subsingleton
  have := (Act.single A D (W ⊗[R] M)).c.H_high (show 0 < i+1 by omega)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

end Resolves
end Serre.Ch
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
variable {A B H : Type u} [CommRing A] [CommRing B] [CommRing H]
  (D : Type u) [Ring D] (W Y : Type u) [AddCommGroup W] [Module A W] [Module D W]
  [AddCommGroup Y] [Module H Y] [Module D Y]

def Pass (σ : A →+* H) (xs : List A) :=
  ∀ {T S : Type u} [CommRing T] [CommRing S] (f : T →+* S) (r : T) (ρ : T →+* A),
    Surjective f → RingHom.ker f = Ideal.span {r} →
    IsSMulRegular Y (σ (ρ r)) →
    ∀ {V : Type u} [AddCommGroup V] [Module H V] [Module D V] [Module S V]
      [SMulCommClass S D V] [SMulCommClass S H V] [SMulCommClass H D V]
      (s : Y →ₗ[D] V), Pane f r (σ.comp ρ) s →
    IsSMulRegular W (ρ r) ∧
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Module A U) (_ : Module D U) (_ : Module S U)
      (_ : SMulCommClass S D U) (_ : SMulCommClass S A U) (_ : SMulCommClass A D U)
      (q : W →ₗ[D] U), Pane f r ρ q ∧
      ∀ F : Ch S, ((Act.coupled F A D U).K xs).c.Match (F.withModule D V)

lemma Pass.nil : Pass D W W (RingHom.id A) [] := by
  intro T S _ _ f r ρ _ _ h V _ _ _ _ _ _ _ s hs
  exact ⟨h,V,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,s,hs,fun _ => Plain.Match.refl _⟩

variable {D W Y} [SMulCommClass A D W]
    {Z : Type u} [AddCommGroup Z] [Module B Z] [Module D Z]
    {σ : A →+* B} {τ : B →+* H} {a : A} {l : W →ₗ[D] Z} {xs : List A}

lemma Pass.cons (e : Portal σ a l)
    (sep : ∀ w : W, (∀ n : ℕ, ∃ y, w = a^n • y) → w = 0)
    (h : Pass D Z Y τ (xs.map σ)) :
    Pass D W Y (τ.comp σ) (a::xs) := by
  intro T S _ _ f r ρ hf hr hreg V _ _ _ _ _ _ _ s hs
  obtain ⟨hg,L,g0,g1,g2,g3,g4,g5,g6,q,hq,hQ⟩ :=
    h f r (σ.comp ρ) hf hr hreg s hs
  obtain ⟨m,d,k,hp⟩ := pane_slice (D:=D) (W:=W) hf hr ρ
  obtain ⟨b,hb,hl⟩ := hp.cross hq e hf hg
  exact ⟨e.lift_reg hg sep,slice W (ρ r),inferInstance,inferInstance,inferInstance,m,d,k,
    inferInstance,_,hp,fun F => ((Act.couple_reduction F hb hl).list xs).trans (hQ F)⟩

lemma Pass.compose (e : Portal σ a l)
    (sep : ∀ w : W, (∀ n : ℕ, ∃ y, w = a^n • y) → w = 0)
    {b : B →+* A} (hb : ∀ z, σ (b z) = z)
    {ys : List B} (h : Pass D Z Y τ ys) :
    Pass D W Y (τ.comp σ) (a::ys.map b) := by
  apply Pass.cons e sep
  rw [List.map_map,show (σ ∘ b) = id from funext hb,List.map_id]
  exact h

end Serre
end
end

section
open Function Module IsLocalRing PowerSeries
universe u
noncomputable section
namespace Serre

structure House (R H : Type u) [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H]
    {D : Type u} [Ring D] (v : Density D) where
  model : Model (maximalIdeal R) H
  W : Type u
  group : AddCommGroup W
  base : Module R W
  space : Module H W
  height : IsScalarTower R H W
  action : Module D W
  commute : SMulCommClass R D W
  commuteH : SMulCommClass H D W
  wModel : Model (maximalIdeal R) W
  unit : mass v (maximalIdeal R) W = 1

variable {R H D : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H]
    [Ring D] {v : Density D}

def Room.house (w : Room R H) : House R H w.v :=
  ⟨w.model,w.W,w.group,w.base,w.space,w.height,w.action,w.commute,w.commuteH,w.wModel,w.unit⟩

abbrev House.room (b : House R H v) : Room R H :=
  ⟨b.model,D,inferInstance,v,b.W,b.group,b.base,b.space,b.height,b.action,b.commute,b.commuteH,
    b.wModel,b.unit⟩

abbrev manyAlg (R H : Type u) [CommRing R] [CommRing H] [h : Algebra R H] :
    ∀ n : ℕ, Algebra (IterPS R n) (IterPS H n)
  | 0 => h
  | n+1 => letI := manyAlg R H n
           seriesAlg (IterPS R n) (IterPS H n)

lemma many_map (n : ℕ) :
    letI := manyAlg R H n
    algebraMap (IterPS R n) (IterPS H n) = iterMap (algebraMap R H) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    letI := manyAlg R H n
    change PowerSeries.map (algebraMap (IterPS R n) (IterPS H n)) = PowerSeries.map _
    rw [ih]

lemma origin_C (x : H) (hx : x ∈ origin R H) :
    letI := seriesAlg R H
    C x ∈ origin (PowerSeries R) (PowerSeries H) := by
  letI := seriesAlg R H
  have e : (C : H →+* PowerSeries H).comp (algebraMap R H) =
      (algebraMap (PowerSeries R) (PowerSeries H)).comp C :=
    RingHom.ext fun c => (PowerSeries.map_C _ c).symm
  have h := Ideal.mem_map_of_mem C hx
  unfold origin at h
  rw [Ideal.map_map,e,←Ideal.map_map] at h
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr fun c hc =>
    (mem_ps_max _).mpr (by rw [constantCoeff_C];exact hc)) h

lemma origin_series {x : H} (hx : x ∈ (origin R H).radical) :
    letI := seriesAlg R H
    C x ∈ (origin (PowerSeries R) (PowerSeries H)).radical := by
  obtain ⟨n,hn⟩ := hx
  exact ⟨n,by rw [←map_pow];exact origin_C _ hn⟩

lemma origin_iter {x : H} (hx : x ∈ (origin R H).radical) (n : ℕ) :
    letI := manyAlg R H n
    iterC H n x ∈ (origin (IterPS R n) (IterPS H n)).radical := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    letI := manyAlg R H n
    exact origin_series (R:=IterPS R n) ih

lemma origin_X :
    letI := seriesAlg R H
    (X : PowerSeries H) ∈ origin (PowerSeries R) (PowerSeries H) := by
  letI := seriesAlg R H
  have h := Ideal.mem_map_of_mem (PowerSeries.map (algebraMap R H)) ps_X_mem_max
  rw [PowerSeries.map_X] at h
  exact h

lemma sep_ray {A W : Type u} [CommRing A] [AddCommGroup W] [Module A W] {p : ℕ}
    [hp : Fact p.Prime] (x : Sprout A p) {I : Ideal A} [IsHausdorff I W]
    {a : A} (h : a ∈ I.radical)
    (z : x.Ray W) (hz : ∀ n : ℕ, ∃ y, z = a^n • y) : z = 0 := by
  obtain ⟨k,hk⟩ := h
  apply Subtype.ext
  apply IsHausdorff.haus' (I:=I)
  intro n
  obtain ⟨y,hy⟩ := hz (k*n)
  rw [SModEq.zero,hy,pow_mul]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hk n) (show y.val ∈ (⊤ : Submodule A W)
    from Submodule.mem_top)

end Serre
end
end

section
open Function Module IsLocalRing PowerSeries
universe u
noncomputable section
namespace Serre
open scoped Conv
variable {R H : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H]
    {w : Room R H} {p : ℕ} [hp : Fact p.Prime] (e : Piece w p) {z : H}

lemma small_delta (hz : z ∈ (origin R H).radical) :
    letI := seriesAlg R H
    Conv.delta z ∈ (origin (PowerSeries R) (PowerSeries H)).radical := by
  letI := seriesAlg R H
  exact Ideal.sub_mem _ (Ideal.le_radical (origin_X (R:=R) (H:=H))) (origin_series hz)

variable [IsNoetherianRing R]
lemma Room.ring_complete (w : Room R H) : IsAdicComplete (origin R H) H := by
  rw [origin,IsAdicComplete.map_algebraMap_iff];exact w.model.complete
lemma Room.space_complete (w : Room R H) : IsAdicComplete (origin R H) w.W := by
  rw [origin,IsAdicComplete.map_algebraMap_iff];exact w.wModel.complete

lemma Piece.point_path (hz : z ∈ (origin R H).radical)
    {D : Type u} [CommRing D] {L : Type u} [AddCommGroup L] [Module D L] [Module w.D L]
    {τ : H →+* D} {xs : List H} (h : Pass w.D e.V L τ xs) :
    letI := seriesAlg R H
    letI := w.ring_complete
    Pass w.D (e.x.stream w.W) L (τ.comp (Conv.point hz)) (Conv.delta z :: xs.map C) := by
  letI := seriesAlg R H
  have := w.ring_complete
  have := w.space_complete
  have : IsAdicComplete (origin (PowerSeries R) (PowerSeries H)) (ℕ → w.W) :=
    w.series.space_complete
  let q := e.x.point (W:=w.W) hz w.D
  have l : Portal (Conv.point hz) (Conv.delta z) q :=
    ⟨fun b f => e.x.point_action hz f b,e.x.point_sur hz,
      e.x.point_ker hz e.solid,e.x.point_regular hz⟩
  have sep := sep_ray (W:=ℕ → w.W) e.x.series (small_delta hz)
  exact @Pass.compose (PowerSeries H) H D _ _ _ w.D _ (e.x.stream w.W) L
    _ _ _ _ _ _ (Sprout.rayComm (D:=w.D) (M:=ℕ → w.W) e.x.series)
    e.V _ _ _ (Conv.point hz) τ (Conv.delta z) q l sep C (Conv.point_C hz) xs h

lemma point_remainder {A : Type u} [CommRing A] {I : Ideal A} [IsAdicComplete I A]
    {a : A} (ha : a ∈ I.radical) {x : PowerSeries A} {b : A} {xs : List A}
    (h : Conv.point ha x - b ∈ Ideal.ofList xs) :
    x - C b ∈ Ideal.ofList (Conv.delta a :: xs.map C) := by
  rw [Ideal.ofList_cons,←Ideal.map_ofList]
  have hk := Ideal.mem_map_of_mem C h
  rw [map_sub] at hk
  exact Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_singleton.mpr (Conv.point_dvd ha x),
    _,hk,sub_add_sub_cancel _ _ _⟩

end Serre
end
end

section
open Function Module IsLocalRing PowerSeries
universe u
noncomputable section
namespace Serre
variable {R H D : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H]
    [Ring D] {v : Density D} {p : ℕ} [hp : Fact p.Prime]

instance House.instGroup (obj : House R H v) : AddCommGroup obj.W := obj.group
instance House.instBase (obj : House R H v) : Module R obj.W := obj.base
instance House.instSpace (obj : House R H v) : Module H obj.W := obj.space
instance House.instHeight (obj : House R H v) : IsScalarTower R H obj.W := obj.height
instance House.instAction (obj : House R H v) : Module D obj.W := obj.action
instance House.instCommute (obj : House R H v) : SMulCommClass R D obj.W := obj.commute
instance House.instCommuteh (obj : House R H v) : SMulCommClass H D obj.W := obj.commuteH

open scoped Conv in
lemma Sprout.reg_series {W : Type u} [AddCommGroup W] [Module H W]
    (x : Sprout H p) {a : H} (h : IsSMulRegular (x.Ray W) a) :
    IsSMulRegular (x.stream W) (C a) := by
  intro f g he
  apply Subtype.ext;funext i
  have he' : Conv.act (C a) f.val i = Conv.act (C a) g.val i := congrFun (congrArg Subtype.val he) i
  rw [Conv.const,Conv.const] at he'
  have ht : (⟨_,x.at_coeff f i⟩ : x.Ray W) = ⟨_,x.at_coeff g i⟩ := h (Subtype.ext he')
  exact congrArg Subtype.val ht

local instance algExpansion (R H : Type u) [CommRing R] [CommRing H] [Algebra R H] (n : ℕ) :
    Algebra (IterPS R n) (IterPS H n) := manyAlg R H n
variable {w : Room R H} (e : Piece w p) {n : ℕ}

structure Expansion (z : Fin n → H) where
  b : House (IterPS R n) (IterPS H n) w.v
  e' : Piece b.room p
  roots : ∀ i, e'.x.u i = iterC H n (e.x.u i)
  reg : ∀ a, IsSMulRegular e.V a → IsSMulRegular e'.V (iterC H n a)
  ev : IterPS H n →+* H
  coeff : ∀ y, ev (iterC H n y) = y
  vars : ∀ i, ev (iterX H i) = z i
  xs : List (IterPS H n)
  len : xs.length = n
  rad : ∀ x ∈ xs, x ∈ (origin (IterPS R n) (IterPS H n)).radical
  rem : ∀ x, x - iterC H n (ev x) ∈ Ideal.ofList xs
  path : Pass w.D e'.V e.V ev xs

lemma expansion [IsNoetherianRing R] (z : Fin n → H) (hz : ∀ i, z i ∈ (origin R H).radical) :
    Nonempty (Expansion e z) := by
  induction n with
  | zero =>
    exact ⟨⟨w.house,e,fun _ => rfl,fun _ h => h,RingHom.id _,fun _ => rfl,fun i => Fin.elim0 i,[],rfl,
      fun _ h => False.elim (by cases h),fun x => by
        change x-x ∈ Ideal.ofList ([]:List H);rw [sub_self];exact Ideal.zero_mem _,
      Pass.nil (A:=H) w.D e.V⟩⟩
  | succ n ih =>
    obtain ⟨d⟩ := ih (fun i => z i.castSucc) (fun i => hz i.castSucc)
    let y := iterC H n (z (Fin.last n))
    have hy : y ∈ (origin (IterPS R n) (IterPS H n)).radical := origin_iter (hz _) _
    have := d.b.room.ring_complete
    letI := seriesAlg (IterPS R n) (IterPS H n)
    letI : Module d.b.room.D e.V := inferInstanceAs (Module w.D e.V)
    refine ⟨⟨d.b.room.series.house,d.e'.series,?_,?_,d.ev.comp (Conv.point hy),?_,?_,
      Conv.delta y :: d.xs.map C,?_,?_,?_,d.e'.point_path (L:=e.V) (D:=H) (τ:=d.ev) (xs:=d.xs) hy d.path⟩⟩
    · intro i
      change C (d.e'.x.u i) = C (iterC H n (e.x.u i))
      rw [d.roots]
    · intro a ha;exact d.e'.x.reg_series (d.reg a ha)
    · intro c
      change d.ev (Conv.point hy (C (iterC H n c))) = c
      rw [Conv.point_C,d.coeff]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [iterX,Fin.lastCases_last]
        change d.ev (Conv.point hy X) = _
        rw [Conv.point_X,d.coeff]
      intro j
      simp only [iterX,Fin.lastCases_castSucc]
      change d.ev (Conv.point hy (C (iterX H j))) = _
      rw [Conv.point_C,d.vars]
    · rw [List.length_cons,List.length_map,d.len]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact small_delta hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact origin_series (d.rad a ha)
    intro x
    exact point_remainder hy (d.rem (Conv.point hy x))

end Serre
end
end

section
open Function Module TensorProduct
universe u
noncomputable section
namespace Serre
variable {T S R A D W U : Type u} [CommRing T] [CommRing S] [CommRing R] [CommRing A]
    [Algebra R A] [Ring D] [AddCommGroup W] [Module A W] [Module D W]
    [Module R W] [IsScalarTower R A W] [SMulCommClass R D W] [SMulCommClass A D W]
    [AddCommGroup U] [Module A U] [Module D U] [Module S U] [SMulCommClass S D U]
    [SMulCommClass S A U] [SMulCommClass A D U]
    {f : T →+* S} {r : T} {σ : T →+* R} {q : W →ₗ[D] U}

lemma fibre_smul {B : Type u} [CommRing B] [Module B W] [SMulCommClass R B W]
    (D : Type u) [Ring D] [Module D W] [SMulCommClass R D W]
    (I : Ideal R) (a : B) (w : W) :
    toFibre D W I (a • w) = a • toFibre D W I w := rfl

abbrev widen (f : T →+* S) (σ : T →+* R) (Q : Ideal S) := (Q.comap f).map σ

namespace Pane
variable (u : Pane f r ((algebraMap R A).comp σ) q) (Q : Ideal S)

include u in
lemma via (t : T) (w) : q (σ t • w) = f t • q w := by
  rw [←IsScalarTower.algebraMap_smul A (σ t) w,u.lin,u.act];rfl

include u in
lemma times_fibre (hf : Surjective f) (hr : f r = 0) (w : W) :
    w ∈ times (widen f σ Q) W ↔ q w ∈ times Q U := by
  constructor
  · intro h
    refine Submodule.smul_induction_on h ?_
      (fun _ _ ha hb => by rw [map_add];exact Submodule.add_mem _ ha hb)
    intro a ha z _
    have he (b) (hb : b ∈ widen f σ Q) : ∀ z : W, q (b • z) ∈ times Q U := by
      refine Submodule.span_induction (p:=fun b _ => ∀ z : W, q (b • z) ∈ times Q U)
        ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨x,hx,rfl⟩ v
        rw [u.via];exact Submodule.smul_mem_smul (show f x ∈ Q from hx) Submodule.mem_top
      · intro v;rw [zero_smul,map_zero];exact Submodule.zero_mem _
      · intro _ _ _ _ h k v
        rw [add_smul,map_add];exact Submodule.add_mem _ (h v) (k v)
      intro a b _ h v;rw [smul_eq_mul,mul_comm,mul_smul];exact h _
    exact he a ha z
  intro h
  have lift (y : U) (hy : y ∈ times Q U) : ∃ z ∈ times (widen f σ Q) W, q z = y := by
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro b hb x _
      obtain ⟨a,rfl⟩ := hf b
      obtain ⟨w,rfl⟩ := u.sur x
      exact ⟨_,Submodule.smul_mem_smul (Ideal.mem_map_of_mem σ
        (show a ∈ Q.comap f from hb)) Submodule.mem_top,u.via a w⟩
    rintro _ _ ⟨z,hz,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨z+y,Submodule.add_mem _ hz hy,map_add q _ _⟩
  obtain ⟨z,hz,he⟩ := lift _ h
  apply (Submodule.sub_mem_iff_left _ hz).mp
  obtain ⟨y,hy⟩ := (u.ker (w-z)).mp (by rw [map_sub,he,sub_self])
  rw [hy,RingHom.comp_apply,IsScalarTower.algebraMap_smul]
  exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem σ (show r ∈ Q.comap f from
    show f r ∈ Q by rw [hr];exact Q.zero_mem)) Submodule.mem_top

include u in
lemma fibre (hf : Surjective f) (hr : f r = 0) :
    ∃ t : Fibre W (widen f σ Q) →ₗ[D] Fibre U Q, Bijective t ∧ ∀ a : A, ∀ z, t (a • z) = a • t z := by
  let p := toFibre D W (widen f σ Q)
  let g := (toFibre D U Q).comp q
  have he (x) : p x = 0 ↔ g x = 0 := by
    rw [show p x = 0 ↔ _ from fibre_ker _ _ _ x,u.times_fibre Q hf hr,←fibre_ker D];rfl
  obtain ⟨t,ht⟩ := descend (show Surjective p from fibre_sur _ _ _) g fun x => (he x).mp
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z
    obtain ⟨x,rfl⟩ := fibre_sur D W (widen f σ Q) z
    exact fun h => (he x).mpr ((ht x).symm.trans h)
  · intro z
    obtain ⟨x,rfl⟩ := (fibre_sur D U Q).comp u.sur z
    exact ⟨_,ht x⟩
  intro a z
  obtain ⟨x,rfl⟩ := fibre_sur D W (widen f σ Q) z
  change t (p (a • x)) = a • t (p x)
  rw [ht,ht,show g (a • x) = toFibre D U Q (q (a • x)) from rfl,u.lin]
  rfl

end Pane
end Serre
end
end

section
open Function Module TensorProduct
universe u
noncomputable section
namespace Serre
variable {T S R A B D W U Y V : Type u} [CommRing T] [CommRing S] [CommRing R]
    [CommRing A] [CommRing B] [Ring D] [Algebra R A]
    [AddCommGroup W] [Module A W] [Module D W] [SMulCommClass A D W]
    [Module R W] [IsScalarTower R A W] [SMulCommClass R D W]
    [AddCommGroup U] [Module A U] [Module D U] [Module S U] [SMulCommClass S D U]
    [SMulCommClass S A U] [SMulCommClass A D U]
    {f : T →+* S} {r : T} {σ : T →+* R} {q : W →ₗ[D] U}

lemma Act.single_map {E L : Type u} [AddCommGroup E] [Module D E] [Module A E]
    [SMulCommClass A D E] [AddCommGroup L] [Module D L] [Module A L] [SMulCommClass A D L]
    {k : E →ₗ[D] L} (h : ∀ a : A, ∀ z, k (a • z) = a • k z) :
    (Act.single A D E).Map (Act.single A D L) (RingHom.id A) k := by
  refine ⟨⟨?_,fun _ => (map_zero k).symm⟩,h⟩
  rintro (_|i) z hz
  · rfl
  rw [←show 0=z from hz,map_zero];rfl

lemma Pane.resolve [Module.Flat R W] (u : Pane f r ((algebraMap R A).comp σ) q)
    (hf : Surjective f) (hr : f r = 0)
    (hs : letI := σ.toAlgebra; Module.Flat T R) {Q : Ideal S}
    {F : Ch S} (e : F.Resolves (S ⧸ Q)) (xs : List A) :
    ((Act.start (R:=R) A D W (R ⧸ widen f σ Q)).K xs).c.Match ((Act.coupled F A D U).K xs).c := by
  obtain ⟨k,hk,hl⟩ := u.fibre Q hf hr
  have ht : Module.Flat S U := by
    letI := σ.toAlgebra
    letI := Module.compHom W σ
    have : IsScalarTower T R W := ⟨fun t x w => mul_smul (σ t) x w⟩
    have := Flat.trans T R W
    exact u.flat hf hr fun t w => (IsScalarTower.algebraMap_smul A (σ t) w).symm
  have g := Act.single_map hl
  exact (g.compare_id (g.hom.cone_bij hk) xs).trans
    ((e.aug_tensor_map D U (A:=A)).compare_id (e.aug_quasi D U) xs).symm

variable [AddCommGroup Y] [Module B Y] [Module D Y]
    [AddCommGroup V] [Module B V] [Module D V] [Module S V]
    [SMulCommClass S D V] [SMulCommClass S B V] [SMulCommClass B D V]
    [IsLocalRing R] [IsNoetherianRing R] [Module.Flat R W]
    {τ : A →+* B} {xs : List A} {s : Y →ₗ[D] V}

theorem Pass.positive (h : Pass D W Y τ xs)
    (v : Density D) (hw : mass v (IsLocalRing.maximalIdeal R) W ≤ 1)
    (hp : mass v (IsLocalRing.maximalIdeal R) W ≠ 0)
    (hf : Surjective f) (hk : RingHom.ker f = Ideal.span {r})
    (hs : letI := σ.toAlgebra; Module.Flat T R)
    (hg : IsSMulRegular Y (τ (algebraMap R A (σ r))))
    (u : Pane f r (τ.comp ((algebraMap R A).comp σ)) s)
    {Q : Ideal S} {F : Ch S} (e : F.Resolves (S ⧸ Q))
    [hJ : (widen f σ Q).IsPrime]
    (hd : (xs.length:WithBot ℕ∞) ≤ ringKrullDim (R ⧸ widen f σ Q))
    (hr : ∀ x ∈ xs, x ∈ (origin R A).radical) (hm : Act.Meet W xs (widen f σ Q)) :
    (F.withModule D V).Closed v ∧ 0 < (F.withModule D V).euler v := by
  obtain ⟨_,L,g0,g1,g2,g3,g4,g5,g6,q,hq,hQ⟩ := h f r ((algebraMap R A).comp σ) hf hk hg s u
  have ht : f r = 0 := RingHom.mem_ker.mp (by rw [hk];exact Ideal.subset_span rfl)
  have a := (hq.resolve hf ht hs e xs).trans (hQ F)
  obtain ⟨hc,he⟩ := Act.positive v xs W (widen f σ Q) hw hp hd hr hm
  exact ⟨a.closed hc,(a.euler v) ▸ he⟩

end Serre
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre.Sprout
variable {A B W : Type u} [CommRing A] [CommRing B] [AddCommGroup W] [Module B W]
    {p : ℕ} [hp : Fact p.Prime] (x : Sprout A p)

def blot (t : A) : Ideal A :=
  { carrier := {b | ∀ n, t ∣ b * x.u n}
    zero_mem' n := by rw [zero_mul];exact dvd_zero _, add_mem' := fun {a b} ha hb i => by rw [add_mul];exact dvd_add (ha i) (hb i)
    smul_mem' a b hb i := by rw [smul_eq_mul,mul_assoc];exact dvd_mul_of_dvd_right (hb i) _ }

lemma blot_self (t : A) : t ∈ x.blot t := fun i => dvd_mul_right t _

variable {x} {t h b : A} {y : Sprout B p}

lemma blot_trans (e : ∀ n, h ∣ t * x.u n) (hb : b ∈ x.blot t) : b ∈ x.blot h := by
  intro n
  obtain ⟨r,hr⟩ := hb (n+1)
  obtain ⟨c,hc⟩ := dvd_pow_self (x.u (n+1)) (show p-1 ≠ 0 by have := hp.out.two_le;omega)
  rw [x.peel n,←mul_assoc,hr,hc,show t*r*(x.u (n+1)*c) = t*x.u (n+1)*(r*c) by ring]
  exact dvd_mul_of_dvd_left (e _) _

lemma blot_divided (f : A →+* B) (eq : ∀ i, y.u i = f (x.u i)) :
    x.blot h ≤ (divided (y.Ray W) (f h)).comap f := by
  intro b hb
  exact fun z => div_ray (a:=f h) (b:=f b) (fun n => by
    rw [eq,←map_mul];exact map_dvd f (hb n)) z

lemma blot_drop {α : Type u} [CommRing α] {f : A →+* α}
    (hf : ∀ a, f a = 0 ↔ t ∣ a) (h : ∀ i, f b * f (x.u i) = 0) :
    b ∈ x.blot t := fun n => (hf _).mp (by rw [map_mul,h])

end Serre.Sprout
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre.Expansion

local instance algExpansionEnd (R H : Type u) [CommRing R] [CommRing H] [Algebra R H] (n : ℕ) :
    Algebra (IterPS R n) (IterPS H n) := manyAlg R H n

variable {R H T S : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H]
    [CommRing T] [CommRing S] {p : ℕ} [hp : Fact p.Prime] {w : Room R H}
    {e : Piece w p} {n : ℕ} {z : Fin n → H} (d : Expansion e z)
    {f : T →+* S} {σ : T →+* IterPS R n} {α : T →+* H} {r : T} {t : H} {Q : Ideal S}

lemma meet (hr : f r = 0)
    (he : d.ev.comp ((algebraMap (IterPS R n) (IterPS H n)).comp σ) = α)
    (hs : Switch t (α r) e.x.u) (hg : IsSMulRegular e.V (α r))
    (hm : ∀ y ∈ maximalIdeal (IterPS R n), d.ev (algebraMap (IterPS R n) (IterPS H n) y) ∈
      ((Q.comap f).map α ⊔ e.x.blot t).radical) :
    Act.Meet d.e'.V d.xs (widen f σ Q) := by
  let a := algebraMap (IterPS R n) (IterPS H n)
  let C := iterC H n
  let I := Ideal.ofList d.xs ⊔ Module.annihilator (IterPS H n) (Fibre d.e'.V (widen f σ Q))
  have hq : (Q.comap f).map α ≤ I.comap C := by
    rw [Ideal.map_le_iff_le_comap]
    intro v hv
    have hx : a (σ v) ∈ I := le_sup_right (a:=Ideal.ofList d.xs)
      (fibre_kill d.e'.V (widen f σ Q) (Ideal.mem_map_of_mem a (Ideal.mem_map_of_mem σ hv)))
    have hy : a (σ v) - C (d.ev (a (σ v))) ∈ I := (show Ideal.ofList d.xs ≤ I from le_sup_left) (d.rem _)
    change C (α v) ∈ I
    rw [←he]
    have g := I.sub_mem hx hy;rw [sub_sub_cancel] at g;exact g
  refine ⟨C (α r),d.reg _ hg,hq (Ideal.mem_map_of_mem α
    (show r ∈ Q.comap f by rw [Ideal.mem_comap,hr];exact Q.zero_mem)),?_⟩
  let J := I ⊔ divided d.e'.V (C (α r))
  have hj : (Q.comap f).map α ⊔ e.x.blot t ≤ J.radical.comap C := by
    apply sup_le
    · exact fun y hy => Ideal.le_radical ((show I ≤ J from le_sup_left) (hq hy))
    · intro b hb
      have h := Sprout.blot_trans (fun i => (hs i).2) hb
      exact Ideal.le_radical ((show divided d.e'.V (C (α r)) ≤ J from le_sup_right) (Sprout.blot_divided (W:=d.b.room.W) C d.roots h))
  intro y hy
  have hb : C (d.ev (a y)) ∈ J.radical := radical_transfer C hj (hm _ hy)
  have hc : a y - C (d.ev (a y)) ∈ J.radical :=
    Ideal.le_radical ((show I ≤ J from le_sup_left) ((show Ideal.ofList d.xs ≤ I from le_sup_left) (d.rem _)))
  have g := J.radical.add_mem hc hb;rw [sub_add_cancel] at g;exact g

variable [IsNoetherianRing R]
    {U : Type u} [AddCommGroup U] [Module H U] [Module w.D U] [Module S U]
    [SMulCommClass S w.D U] [SMulCommClass S H U] [SMulCommClass H w.D U] {q : e.V →ₗ[w.D] U}

theorem positive (hf : Surjective f) (hk : RingHom.ker f = Ideal.span {r})
    (hσ : letI := σ.toAlgebra; Module.Flat T (IterPS R n))
    (he : d.ev.comp ((algebraMap (IterPS R n) (IterPS H n)).comp σ) = α)
    (hs : Switch t (α r) e.x.u) (hg : IsSMulRegular e.V (α r))
    (u : Pane f r α q) {F : Ch S} (a : F.Resolves (S ⧸ Q))
    [hJ : (widen f σ Q).IsPrime]
    (hd : (n:WithBot ℕ∞) ≤ ringKrullDim (IterPS R n ⧸ widen f σ Q))
    (hm : ∀ y ∈ maximalIdeal (IterPS R n), d.ev (algebraMap (IterPS R n) (IterPS H n) y) ∈
      ((Q.comap f).map α ⊔ e.x.blot t).radical) :
    (F.withModule w.D U).Closed w.v ∧ 0 < (F.withModule w.D U).euler w.v := by
  have hr : f r = 0 := RingHom.mem_ker.mp (by rw [hk];exact Ideal.subset_span rfl)
  letI : Module.Flat (IterPS R n) d.e'.V := d.e'.flat
  have hb := d.e'.x.mass_le (W:=d.b.room.W) d.b.room.v (maximalIdeal (IterPS R n))
  rw [d.b.room.unit] at hb
  refine Pass.positive (σ:=σ) (s:=q) (R:=IterPS R n) d.path w.v hb d.e'.pos hf hk hσ ?_ ?_ a (by rw [d.len];exact hd) d.rad
    (d.meet hr he hs hg hm)
  · rw [←he] at hg;exact hg
  · rw [he];exact u

end Serre.Expansion
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre

lemma iter_increase (A : Type u) [CommRing A] (m : ℕ) :
    ringKrullDim A + m ≤ ringKrullDim (IterPS A m) := by
  induction m with
  | zero => rw [Nat.cast_zero,add_zero]
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc]
    exact (add_le_add_left ih 1).trans (ringKrullDim_succ_le_ringKrullDim_powerseries (R:=IterPS A n))

variable (V : Type u) [CommRing V] [IsLocalRing V] [IsAdicComplete (maximalIdeal V) V] (m n : ℕ)

abbrev wing := iterMap (iterC V m) n

lemma braid_map : ∃ f : IterPS (IterPS V m) n →+* IterPS (IterPS V n) m,
    (∀ u, f (iterC (IterPS V m) n u) = wing V n m u) ∧
    ∀ t, f (wing V m n t) = iterC (IterPS V n) m t := by
  let I := maximalIdeal (IterPS (IterPS V n) m)
  obtain ⟨f,hc,hx⟩ := rad_eval (I:=I) (wing V n m) (fun i => iterC (IterPS V n) m (iterX V i))
    (fun i => Ideal.le_radical (iterC_mem_max m (iterX_mem_max i)))
  refine ⟨f,hc,fun t => ?_⟩
  suffices f.comp (wing V m n) = iterC (IterPS V n) m from DFunLike.congr_fun this _
  apply iter_unique (I:=I)
  · intro a
    rw [RingHom.comp_apply,wing,iterMap_C,hc,wing,iterMap_C]
  · intro i
    rw [RingHom.comp_apply,wing,iterMap_X,hx]
  intro i
  rw [RingHom.comp_apply,wing,iterMap_X,hx]
  exact Ideal.le_radical (iterC_mem_max m (iterX_mem_max i))

lemma braid_inv {f : IterPS (IterPS V m) n →+* IterPS (IterPS V n) m}
    {g : IterPS (IterPS V n) m →+* IterPS (IterPS V m) n}
    (hc : ∀ u, f (iterC (IterPS V m) n u) = wing V n m u)
    (hx : ∀ t, f (wing V m n t) = iterC (IterPS V n) m t)
    (hd : ∀ t, g (iterC (IterPS V n) m t) = wing V m n t)
    (hy : ∀ u, g (wing V n m u) = iterC (IterPS V m) n u) :
    LeftInverse g f := by
  suffices g.comp f = RingHom.id _ from fun x => DFunLike.congr_fun this x
  symm
  apply iter_unique (I:=maximalIdeal _)
  · intro u;rw [RingHom.comp_apply,hc,hy];rfl
  · intro i
    have h : wing V m n (iterX V i) = iterX (IterPS V m) i := iterMap_X _ _
    rw [←h,RingHom.comp_apply,hx,hd];rfl
  exact fun i => Ideal.le_radical (iterX_mem_max i)

lemma braid : ∃ f : IterPS (IterPS V m) n ≃+* IterPS (IterPS V n) m,
    f.toRingHom.comp (wing V m n) = iterC (IterPS V n) m := by
  obtain ⟨f,hc,hx⟩ := braid_map V m n
  obtain ⟨g,hd,hy⟩ := braid_map V n m
  exact ⟨RingEquiv.ofBijective f ⟨(braid_inv V m n hc hx hd hy).injective,
    (braid_inv V n m hd hy hc hx).surjective⟩, RingHom.ext hx⟩

variable [IsNoetherianRing V]

lemma wing_quot (J : Ideal (IterPS V n)) :
    Nonempty ((IterPS (IterPS V m) n ⧸ J.map (wing V m n)) ≃+* IterPS (IterPS V n ⧸ J) m) := by
  obtain ⟨f,hf⟩ := braid V m n
  refine ⟨(Ideal.quotientEquiv _ _ f ?_).trans (iterQuotEquiv J m)⟩
  rw [Ideal.map_map];exact congrArg (fun g => J.map g) hf.symm

lemma wing_prime (J : Ideal (IterPS V n)) [J.IsPrime] :
    (J.map (wing V m n)).IsPrime ∧
    ringKrullDim (IterPS V n ⧸ J) + m ≤ ringKrullDim (IterPS (IterPS V m) n ⧸ J.map (wing V m n)) := by
  obtain ⟨f⟩ := wing_quot V m n J
  refine ⟨(Ideal.Quotient.isDomain_iff_prime _).mp (f.injective.isDomain f),?_⟩
  rw [RingEquiv.ringKrullDim f]
  exact iter_increase _ _

end Serre
end
end

section
open Function Module IsLocalRing
universe u
noncomputable section
namespace Serre

local instance algExpanded (R H : Type u) [CommRing R] [CommRing H] [Algebra R H] (n : ℕ) :
    Algebra (IterPS R n) (IterPS H n) := manyAlg R H n
variable {V R H S : Type u} [CommRing R] [IsLocalRing R] [CommRing H] [Algebra R H]
    [CommRing V] [IsLocalRing V] [CommRing S] {p : ℕ} [hp : Fact p.Prime]
    {w : Room R H} {e : Piece w p} {n : ℕ}

variable {f : IterPS V n →+* S} {β : V →+* R} {α : IterPS V n →+* H}
    {r : IterPS V n} {t : H} {Q : Ideal S}

lemma Expansion.compose [IsNoetherianRing R] (d : Expansion e (fun i => α (iterX V (n:=n) i)))
    (hc : ∀ c, α (iterC V n c) = algebraMap R H (β c))
    (hx : ∀ i, α (iterX V (n:=n) i) ∈ (origin R H).radical) :
    d.ev.comp ((algebraMap (IterPS R n) (IterPS H n)).comp (iterMap β n)) = α := by
  have := w.ring_complete
  symm
  rw [many_map]
  apply iter_unique (I:=origin R H) _ _ _ _ hx
  · intro c;rw [RingHom.comp_apply,RingHom.comp_apply,iterMap_C,iterMap_C,d.coeff,hc]
  intro i;rw [RingHom.comp_apply,RingHom.comp_apply,iterMap_X,iterMap_X,d.vars]

lemma Expansion.push (d : Expansion e (fun i => α (iterX V (n:=n) i))) {I : Ideal H}
    (hc : ∀ a ∈ maximalIdeal R, algebraMap R H a ∈ I.radical)
    (hx : ∀ x ∈ maximalIdeal (IterPS V n), α x ∈ I.radical) :
    ∀ y ∈ maximalIdeal (IterPS R n), d.ev (algebraMap (IterPS R n) (IterPS H n) y) ∈ I.radical := by
  rw [many_map]
  intro y hy
  apply iter_radical (f:=d.ev.comp (iterMap (algebraMap R H) n)) _ _ hy
  · intro x h;rw [RingHom.comp_apply,iterMap_C,d.coeff];exact hc x h
  intro i;rw [RingHom.comp_apply,iterMap_X,d.vars];exact hx _ (iterX_mem_max i)

variable [IsNoetherianRing R]
    {U : Type u} [AddCommGroup U] [Module H U] [Module w.D U] [Module S U]
    [SMulCommClass S w.D U] [SMulCommClass S H U] [SMulCommClass H w.D U] {q : e.V →ₗ[w.D] U}

theorem expanded_positive (hf : Surjective f) (hk : RingHom.ker f = Ideal.span {r})
    (hβ : letI := (iterMap β n).toAlgebra; Module.Flat (IterPS V n) (IterPS R n))
    (hc : ∀ c, α (iterC V n c) = algebraMap R H (β c))
    (hx : ∀ i, α (iterX V (n:=n) i) ∈ (origin R H).radical)
    (hs : Switch t (α r) e.x.u) (hg : IsSMulRegular e.V (α r))
    (u : Pane f r α q) {F : Ch S} (a : F.Resolves (S ⧸ Q))
    [hJ : (widen f (iterMap β n) Q).IsPrime]
    (hd : (n:WithBot ℕ∞) ≤ ringKrullDim ((IterPS R n) ⧸ widen f (iterMap β n) Q))
    (ha : ∀ y ∈ maximalIdeal R, algebraMap R H y ∈
      ((Q.comap f).map α ⊔ e.x.blot t).radical)
    (hb : ∀ x ∈ maximalIdeal (IterPS V n), α x ∈ ((Q.comap f).map α ⊔ e.x.blot t).radical) :
    (F.withModule w.D U).Closed w.v ∧ 0 < (F.withModule w.D U).euler w.v := by
  obtain ⟨d⟩ := expansion e (fun i => α (iterX V (n:=n) i)) hx
  exact d.positive hf hk hβ (d.compose hc hx) hs hg u a hd (d.push ha hb)

end Serre
end
end

section
open Function Module IsLocalRing PowerSeries
universe u
noncomputable section
namespace Serre
variable {T S R H : Type u} [CommRing T] [CommRing S] [CommRing R] [CommRing H]
    [Algebra (PowerSeries R) H] {p : ℕ} [hp : Fact p.Prime]

def Binds (P : Ideal S) (f : T →+* S) (η : R →+* S ⧸ P) (α : T →+* H) (x : Sprout H p) :=
  ∀ y a, Ideal.Quotient.mk P (f y) = η a → α y - fromBase R H a ∈ x.blot (tau R H)

variable {P Q : Ideal S} {f : T →+* S} {η : R →+* S ⧸ P} {α : T →+* H} {x : Sprout H p}

lemma Binds.zero (h : Binds P f η α x) (y : T) (hy : f y ∈ P) :
    α y ∈ x.blot (tau R H) := by
  simpa only [map_zero,sub_zero] using h y 0 (by rw [map_zero];exact Ideal.Quotient.eq_zero_iff_mem.mpr hy)

lemma Binds.image (h : Binds P f η α x) (a : PowerSeries R) (y : T)
    (hy : Ideal.Quotient.mk P (f y) = η (constantCoeff a)) :
    algebraMap (PowerSeries R) H a - α y ∈ x.blot (tau R H) := by
  have h1 : algebraMap (PowerSeries R) H a - fromBase R H (constantCoeff a) ∈ x.blot (tau R H) := by
    obtain ⟨v,hv⟩ := (X_dvd_iff (φ:=a-C (constantCoeff a))).mpr (by
      rw [map_sub,constantCoeff_C,sub_self])
    intro i
    change tau R H ∣ (algebraMap (PowerSeries R) H a -
      algebraMap (PowerSeries R) H (C (constantCoeff a))) * _
    rw [←map_sub,hv,map_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hh := (x.blot _).sub_mem h1 (h _ _ hy)
  rw [sub_sub_sub_cancel_right] at hh
  exact hh

variable [IsLocalRing S] [IsLocalRing T] [IsLocalRing R]

lemma Binds.at_t (h : Binds P f η α x) (hf : Surjective f)
    (hr : (P ⊔ Q).radical = maximalIdeal S) :
    ∀ y ∈ maximalIdeal T, α y ∈ ((Q.comap f).map α ⊔ x.blot (tau R H)).radical := by
  intro y hy
  rw [←rad_comap_sup f hf P Q hr] at hy
  apply radical_transfer α _ hy
  apply sup_le
  · intro z hz
    exact Ideal.le_radical (Submodule.mem_sup_right (h.zero _ hz))
  intro z hz
  exact Ideal.le_radical (Submodule.mem_sup_left (Ideal.mem_map_of_mem α hz))

lemma Binds.at_r [P.IsPrime] [IsLocalHom η] (h : Binds P f η α x) (hf : Surjective f)
    (hr : (P ⊔ Q).radical = maximalIdeal S) :
    ∀ a ∈ maximalIdeal (PowerSeries R), algebraMap (PowerSeries R) H a ∈
      ((Q.comap f).map α ⊔ x.blot (tau R H)).radical := by
  intro a ha
  have := local_quot P
  let g := (Ideal.Quotient.mk P).comp f
  have hs : Surjective g := Ideal.Quotient.mk_surjective.comp hf
  obtain ⟨y,hy⟩ := hs (η (constantCoeff a))
  have hm : y ∈ maximalIdeal T := by
    rw [←eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective g hs (K:=maximalIdeal (S ⧸ P))),
      Ideal.mem_comap,hy]
    exact (show constantCoeff a ∈ (maximalIdeal (S ⧸ P)).comap η by
      rw [maximalIdeal_comap];exact (mem_ps_max a).mp ha)
  have hb := h.at_t hf hr y hm
  exact (Submodule.sub_mem_iff_left _ hb).mp
    (Ideal.le_radical (Submodule.mem_sup_right (h.image a y hy)))

end Serre
end
end

section
open Function Module IsLocalRing PowerSeries
universe u
noncomputable section
namespace Serre
variable {V S H : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V] [CommRing S] [IsLocalRing S] [CommRing H]
    {n m p : ℕ} [hp : Fact p.Prime] [Algebra (PowerSeries (IterPS V m)) H]

variable {P Q : Ideal S} [P.IsPrime] [Q.IsPrime]
    {η : IterPS V m →+* S ⧸ P} [IsLocalHom η]
    {f : IterPS V n →+* S} {r : IterPS V n} {α : IterPS V n →+* H}
    {w : Room (PowerSeries (IterPS V m)) H} {e : Piece w p}
    {U : Type u} [AddCommGroup U] [Module H U] [Module w.D U] [Module S U]
    [SMulCommClass S w.D U] [SMulCommClass S H U] [SMulCommClass H w.D U] {q : e.V →ₗ[w.D] U}

theorem plane_positive (hv : maximalIdeal V = Ideal.span {(p:V)}) (hn : (p:V) ≠ 0)
    (hf : Surjective f) (hk : RingHom.ker f = Ideal.span {r})
    (hm : (P ⊔ Q).radical = maximalIdeal S)
    (hd : (n:WithBot ℕ∞) ≤ ringKrullDim (S ⧸ Q) + ((m+1:ℕ) : WithBot ℕ∞))
    (hc : ∀ c, α (iterC V n c) = fromBase (IterPS V m) H (iterC V m c))
    (hx : ∀ i, α (iterX V (n:=n) i) ∈ (origin (PowerSeries (IterPS V m)) H).radical)
    (hs : Switch (tau (IterPS V m) H) (α r) e.x.u) (h : Binds P f η α e.x)
    (u : Pane f r α q) {F : Ch S} (a : F.Resolves (S ⧸ Q)) :
    (F.withModule w.D U).Closed w.v ∧ 0 < (F.withModule w.D U).euler w.v := by
  have hm' : (p:V) ∈ maximalIdeal V := hv.symm ▸ Ideal.subset_span rfl
  have hβ := flat_iter_dvr (iterC V (m+1)) p hv (iterC_mem_max _ hm')
    (fun he => hn (iterC_injective V _ (he.trans (map_zero _).symm))) n
  obtain ⟨hJ,he⟩ := wing_prime V (m+1) n (Q.comap f)
  rw [dim_comap f hf Q] at he
  have hg := Sprout.regular e.solid (tau_regular w) (b:=α r) (fun i => (hs i).2)
  exact expanded_positive (R:=(PowerSeries (IterPS V m))) (β:=iterC V (m+1)) (e:=e) hf hk hβ hc hx hs hg u a (hd.trans he)
    (h.at_r hf hm) (h.at_t hf hm)

end Serre
end
end

section
open Function Module TensorProduct
universe u
noncomputable section
namespace Serre.Ch.Resolves
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {F : Ch R} (e : F.Resolves M) (U : Type u) [AddCommGroup U] [Module R U]

lemma coeff_zero_ker (z : (F.withModule R U).cycles 0)
    (hz : Plain.extend R U e.aug z.val = 0) :
    (F.withModule R U).cl 0 z = 0 := by
  have ht : Plain.extend R U (F.cl 0) (Plain.extend R U F.zeroCyc z.val) = 0 := by
    apply (Plain.extendEquiv (D:=R) U e.e).injective
    rw [map_zero]
    change Plain.extend R U e.e.toLinearMap _ = 0
    rw [Plain.extend_comp,Plain.extend_comp]
    exact hz
  obtain ⟨y,hy⟩ := (lTensor_exact U (F.boundaryAt_exact 0) (F.cl_surj 0) _).mp ht
  change Plain.extend R U (F.boundaryAt 0) y = Plain.extend R U F.zeroCyc z.val at hy
  apply (Plain.cl_zero z).mpr
  refine ⟨Plain.extend R U (F.p 1) y,?_⟩
  have hg := congrArg (Plain.extend R U (F.cycles 0).subtype) hy
  rw [Plain.extend_comp,Plain.extend_comp] at hg
  change Plain.extend R U (F.d.comp (F.p 1)) y = Plain.extend R U (F.p 0) z.val at hg
  rw [←Plain.extend_comp,show Plain.extend R U (F.p 0) z.val = z.val from Plain.cyc_at z] at hg
  exact hg

lemma coeff_zero_aux :
    ∃ k : (F.withModule R U).H 0 ≃ₗ[R] U ⊗[R] M,
      ∀ z, k ((F.withModule R U).cl 0 z) = Plain.extend R U e.aug z.val := by
  let Y := F.withModule R U
  obtain ⟨k,hk⟩ := descend (Y.cl_surj 0) ((Plain.extend R U e.aug).comp (Y.cycles 0).subtype)
    (by
      intro x hx
      obtain ⟨y,hy⟩ := (Plain.cl_zero x).mp hx
      change Plain.extend R U e.aug x.val = 0
      rw [←hy]
      exact ((e.aug_tensor_map R U (A:=R)).hom.comm y).symm)
  have hi : Injective k := by
    rw [injective_iff_map_eq_zero]
    intro z
    obtain ⟨x,rfl⟩ := Y.cl_surj 0 z
    rw [hk];exact e.coeff_zero_ker U x
  have hs : Surjective k := by
    intro z
    obtain ⟨y,rfl⟩ := (show Surjective (Plain.extend R U e.aug) from
      LinearMap.lTensor_surjective _ e.aug_sur) z
    refine ⟨Y.cl 0 ⟨Y.p 0 y,Plain.mem_cycles.mpr ⟨Y.at_p _ _,Y.dz _⟩⟩,?_⟩
    rw [hk]
    change Plain.extend R U e.aug (Plain.extend R U (F.p 0) y) = _
    rw [Plain.extend_comp,show e.aug.comp (F.p 0) = e.aug from LinearMap.ext e.aug_proj]
  exact ⟨LinearEquiv.ofBijective k ⟨hi,hs⟩,hk⟩

def coeff_zero : (F.withModule R U).H 0 ≃ₗ[R] torMod R M U 0 :=
  ((e.coeff_zero_aux U).choose.trans (TensorProduct.comm _ _ _)).trans
    (torZeroEquiv R M U).symm

variable {U} {V : Type u} [AddCommGroup V] [Module R V]
lemma coeff_zero_map (f : U →ₗ[R] V) (x) :
    e.coeff_zero V ((F.coeffMap (f:=f) (map_smul f)).onH 0 x) =
      torMap M f 0 (e.coeff_zero U x) := by
  apply (torZeroEquiv R M V).injective
  obtain ⟨z,rfl⟩ := (F.withModule R U).cl_surj 0 x
  rw [torZeroEquiv_naturality,Plain.Map.onH_cl]
  simp only [coeff_zero,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    (e.coeff_zero_aux _).choose_spec]
  change TensorProduct.comm R V M (Plain.extend R V e.aug (Serre.slide F.V f (map_smul f) z.val)) = _
  generalize z.val = y
  induction y using TensorProduct.inductionOn with
  | add u v h k => rw [map_add,map_add,map_add,map_add,map_add,map_add,h,k]
  | tmul => rfl

end Serre.Ch.Resolves
end
end

section
open Function Module TensorProduct
universe u
noncomputable section
namespace Serre.Ch.Resolves
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {F : Ch R} (e : F.Resolves M) {U : Type u} [AddCommGroup U] [Module R U]

include e

lemma coeff_clean (X : Type u) [AddCommGroup X] [Module R X] [Module.Projective R X] (i : ℕ) :
    Subsingleton ((F.withModule R X).H (i+1)) := by
  have := e.clean i
  exact (F.classIso R X (i+1)).symm.toEquiv.subsingleton

lemma coeff_tor_aux (d : ℕ) (h : HasFiniteProjRes R d U) (i : ℕ) :
    Nonempty ((F.withModule R U).H i ≃ₗ[R] torMod R M U i) := by
  induction d generalizing U i with
  | zero =>
    obtain ⟨_,_⟩ := h
    cases i with
    | zero => exact ⟨e.coeff_zero U⟩
    | succ i =>
      have := e.coeff_clean U i
      have := tor_succ_subsingleton_of_projective (R:=R) M U i
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  | succ d ih =>
    obtain ⟨X,_,_,_,_,g,hs,hf⟩ := h
    cases i with
    | zero => exact ⟨e.coeff_zero U⟩
    | succ i =>
      let f := (LinearMap.ker g).subtype
      have hi := (LinearMap.ker g).subtype_injective
      have he : Exact f g := LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm
      let s := F.coeffSeq (f:=f) (g:=g) (map_smul f) (map_smul g) hi hs he
      have := e.coeff_clean X i
      have := tor_succ_subsingleton_of_projective (R:=R) M X i
      have hδ : Injective (s.delta i) := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        obtain ⟨u,rfl⟩ := (s.ex_right i z).mp hz
        rw [Subsingleton.elim u 0,map_zero]
      obtain ⟨δ,hδ',_,hd⟩ := horseshoe_tor_les M f g hi hs he.linearMap_ker_eq.symm
      have hδi : Injective (δ i) := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨v,rfl⟩ := (hd i x).mp hx
        rw [Subsingleton.elim v 0,map_zero]
      let a := kernelIso _ _ hδ (s.ex_left i)
      let b := kernelIso _ _ hδi (hδ' i)
      suffices Nonempty (LinearMap.ker (s.F.onH i) ≃ₗ[R] LinearMap.ker (torMap M f i)) from
        ⟨(a.trans this.some).trans b.symm⟩
      cases i with
      | zero =>
        exact ⟨matchKernel _ _ (e.coeff_zero _) (e.coeff_zero X) (e.coeff_zero_map f)⟩
      | succ i =>
        have := e.coeff_clean X i
        have := tor_succ_subsingleton_of_projective (R:=R) M X i
        exact ⟨matchKernel _ _ (ih hf (i+1)).some (LinearEquiv.ofSubsingleton _ _)
          (fun _ => Subsingleton.elim _ _)⟩

lemma coeff_tor [IsRegularLocalRing R] (U : Type u) [AddCommGroup U] [Module R U]
    [Module.Finite R U] (i : ℕ) :
    Nonempty ((F.withModule R U).H i ≃ₗ[R] torMod R M U i) :=
  e.coeff_tor_aux _ (hasFiniteProjRes_of_isRegularLocalRing R U) i

end Serre.Ch.Resolves
end
end

section
open Function Module TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R S D : Type u} [CommRing R] [CommRing S] [Ring D]
    {F : Ch R} {G : Ch S} {σ : R →+* S} (a : Base σ F G)
    (D : Type u) [Ring D] (U : Type u) [AddCommGroup U] [Module R U] [Module S U]
    [Module D U] [SMulCommClass R D U] [SMulCommClass S D U]

def Base.rebaseEquiv (h : ∀ (r:R) (x:U), σ r • x = r • x) :
    U ⊗[R] F.V ≃ₗ[D] U ⊗[S] G.V := by
  letI := σ.toAlgebra
  letI : IsScalarTower R S U := IsScalarTower.of_algebraMap_smul h
  let b : S ⊗[R] F.V ≃ₗ[S] G.V := (Spread.tensor_ok R S F.V).uniqueEquiv a.free
  let c := (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S U F.V).symm
  let l : U ⊗[R] F.V ≃ₗ[D] U ⊗[S] (S ⊗[R] F.V) :=
    { c.toAddEquiv with
      map_smul' := by
        intro d z
        change c (d • z) = d • c z
        induction z using TensorProduct.inductionOn with
        | tmul => rfl
        | add _ _ h k => rw [smul_add,map_add,map_add,h,k,smul_add] }
  exact l.trans (Plain.extendEquiv U b)

lemma Base.rebase_pure (h : ∀ (r:R) (x:U), σ r • x = r • x) (u : U) (x : F.V) :
    a.rebaseEquiv D U h (u ⊗ₜ[R] x) = u ⊗ₜ[S] a.f x := by
  letI := σ.toAlgebra
  change u ⊗ₜ[S] ((Spread.tensor_ok R S F.V).uniqueEquiv a.free (Spread.tensor R S F.V x)) = _
  rw [Spread.unique_apply]

def Base.rebase (h : ∀ (r:R) (x:U), σ r • x = r • x) :
    (F.withModule D U).Iso (G.withModule D U) where
  e := a.rebaseEquiv D U h
  hom := by
    have he (f : Module.End R F.V) (g : Module.End S G.V) (e : ∀ y, g (a.f y) = a.f (f y))
        (z : U ⊗[R] F.V) : Plain.extend D U g (a.rebaseEquiv D U h z) =
          a.rebaseEquiv D U h (Plain.extend D U f z) := by
      induction z using TensorProduct.inductionOn with
      | tmul => rw [a.rebase_pure,Plain.extend_pure,Plain.extend_pure,a.rebase_pure,e]
      | add _ _ i j => rw [map_add,map_add,map_add,map_add,i,j]
    refine ⟨fun i z hz => ?_,he _ _ a.d⟩
    exact (he _ _ (a.p i) z).trans (congrArg _ (show Plain.extend D U (F.p i) z = z from hz))

def restrictH (σ : R →+* S) (G : Ch S) (i) :
    letI := Module.compHom (G.H i) σ
    (G.restrict σ).H i ≃ₗ[R] G.H i :=
  letI := Module.compHom (G.H i) σ
  { toFun := fun x => x, invFun := fun x => x,
    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
    left_inv := fun _ => rfl, right_inv := fun _ => rfl }

lemma restrict_length (σ : R →+* S) (hs : Surjective σ) (G : Ch S) (i) :
    Module.length R ((G.restrict σ).H i) = Module.length S (G.H i) := by
  letI := σ.toAlgebra
  letI := Module.compHom (G.H i) σ
  letI : IsScalarTower R S (G.H i) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  rw [(restrictH σ G i).length_eq]
  exact Module.length_eq_of_surjective (R:=S) (S:=R) hs

end Serre.Ch
end
end

section
open Function Module TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R S : Type u} [CommRing R] [CommRing S]
    {F : Ch R} {G : Ch S}

def removeBase [Algebra R S] (G : Ch S) :
    (G.withModule R S).Iso (G.restrict (algebraMap R S)) := by
  letI := Module.compHom G.V (algebraMap R S)
  let c := TensorProduct.lid S G.V
  let b : S ⊗[S] G.V ≃ₗ[R] G.V := { c.toAddEquiv with
    map_smul' := by
      intro r z
      change c (r • z) = algebraMap R S r • c z
      induction z using TensorProduct.inductionOn with
      | add _ _ h k => rw [smul_add,map_add,map_add,h,k,smul_add]
      | tmul t x =>
        change (r • t) • x = algebraMap R S r • t • x
        rw [Algebra.smul_def,mul_smul] }
  have he (f : Module.End S G.V) (z : S ⊗[S] G.V) :
      f (c z) = c (Plain.extend R S f z) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]
    | tmul t x => exact map_smul f t x
  exact ⟨b,fun i z hz => (he (G.p i) z).trans (congrArg c hz),he G.d⟩

lemma Base.coeff_length [Algebra R S] (a : Base (algebraMap R S) F G)
    (hs : Surjective (algebraMap R S)) (i) :
    Module.length S (G.H i) = Module.length R ((F.withModule R S).H i) := by
  rw [← restrict_length _ hs G,← ((removeBase (R:=R) G).onH i).length_eq,
    ← ((a.rebase R S (fun r x => (Algebra.smul_def r x).symm)).onH i).length_eq]

variable [IsRegularLocalRing R] {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (e : F.Resolves M) {P : Ideal R} {Y : Ch (R ⧸ P)}

include e

theorem Resolves.base_euler (a : Base (Ideal.Quotient.mk P) F Y) :
    Y.euler = intersectionMultiplicity R M (R ⧸ P) := by
  unfold Ch.euler intersectionMultiplicity
  congr 1
  ext n
  have h : Module.length (R ⧸ P) (Y.H n) = Module.length R (torMod R M (R ⧸ P) n) :=
    (Base.coeff_length (R:=R) (S:=R ⧸ P) a Ideal.Quotient.mk_surjective n).trans
      (e.coeff_tor (R ⧸ P) n).some.length_eq
  rw [h]

end Serre.Ch
end
end

section
open Function Module TensorProduct IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre
variable {R A D : Type u} [CommRing R] [CommRing A] [Algebra R A] [Ring D]
    (v : Density D) (U : Type u) [AddCommGroup U] [Module R U] [Module D U]
    [SMulCommClass R D U]

def Induced (R A U : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup U] [Module R U] [Module A (U ⊗[R] A)] :=
  ∀ (a:A) (u:U) (b:A), a • (u ⊗ₜ[R] b) = u ⊗ₜ[R] (a*b)

lemma induce_action (R A D : Type u) [CommRing R] [CommRing A] [Algebra R A] [Ring D]
    (U : Type u) [AddCommGroup U] [Module R U] [Module D U] [SMulCommClass R D U] [Module.Flat R U] :
    ∃ _ : Module A (U ⊗[R] A), IsScalarTower R A (U ⊗[R] A) ∧ SMulCommClass A D (U ⊗[R] A) ∧
      Module.Flat A (U ⊗[R] A) ∧ Induced R A U := by
  let c := TensorProduct.comm R U A
  letI := c.toAddEquiv.module A
  let l : U ⊗[R] A ≃ₗ[A] A ⊗[R] U :=
    { c.toAddEquiv with
      map_smul' := fun a z => c.apply_symm_apply (a • c z) }
  have h : Induced R A U := fun _ _ _ => rfl
  refine ⟨inferInstance,IsScalarTower.of_algebraMap_smul ?_,⟨?_⟩,Module.Flat.of_linearEquiv l,h⟩
  · intro r z
    induction z using TensorProduct.inductionOn with
    | add _ _ h k => rw [smul_add,smul_add,h,k]
    | tmul u a => rw [h,←Algebra.smul_def,←smul_tmul];rfl
  intro a d z
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => rw [smul_add,smul_add,smul_add,smul_add,h,k]
  | tmul => rfl

variable [IsLocalRing R] [IsLocalRing A]

lemma finite_image [IsNoetherianRing R] [Module.Finite R A] [IsLocalHom (algebraMap R A)] :
    IsFiniteLength R (A ⧸ maximalIdeal A) := by
  have : Module.Finite R (A ⧸ maximalIdeal A) := Module.Finite.trans A _
  have h : Over (maximalIdeal R) (A ⧸ maximalIdeal A) := by
    apply le_trans _ Ideal.le_radical
    intro r hr
    have hi : algebraMap R A r ∈ maximalIdeal A := by
      rw [←maximalIdeal_comap (algebraMap R A)] at hr;exact hr
    have hi' : algebraMap R A r ∈ Module.annihilator A (A ⧸ maximalIdeal A) := by
      rw [Ideal.annihilator_quotient];exact hi
    exact Module.mem_annihilator.mpr fun z => (IsScalarTower.algebraMap_smul A r z).symm.trans
      (Module.mem_annihilator.mp hi' z)
  apply isFiniteLength_iff_supportDim_le_zero.mpr
  refine h.dim.trans ?_
  change ringKrullDim (ResidueField R) ≤ 0
  exact (ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance).le

variable [Module.Flat R U] [Module A (U ⊗[R] A)] [SMulCommClass A D (U ⊗[R] A)]

lemma induce_mass [IsNoetherianRing R] [Module.Finite R A] [IsLocalHom (algebraMap R A)]
    (h : Induced R A U) (hm : mass v (maximalIdeal R) U ≠ ∞) :
    mass v (maximalIdeal A) (U ⊗[R] A) ≠ ∞ := by
  let I := maximalIdeal A
  let i := I.subtype.restrictScalars R
  let j := I.mkQ.restrictScalars R
  have hs : Surjective j := I.mkQ_surjective
  have he : Exact i j := show Exact I.subtype I.mkQ by
    rw [LinearMap.exact_iff,Submodule.range_subtype,Submodule.ker_mkQ]
  let q := toFibre D (U ⊗[R] A) I
  have hp : Surjective (Plain.extend D U j) := LinearMap.lTensor_surjective U hs
  obtain ⟨g,hg⟩ := descend hp q (by
    intro z hz
    obtain ⟨w,rfl⟩ := (lTensor_exact U he hs z).mp hz
    clear hz
    change q (Plain.extend D U i w) = 0
    induction w using TensorProduct.inductionOn with
    | add _ _ a b => rw [map_add,map_add,a,b,add_zero]
    | tmul u x =>
      change q (u ⊗ₜ[R] (x:A)) = 0
      rw [show (x:A) = x.val*1 from (mul_one _).symm,←h]
      exact (fibre_ker _ _ _ _).mpr (Submodule.smul_mem_smul x.property Submodule.mem_top))
  have hg' : Surjective g := by
    intro y;obtain ⟨z,rfl⟩ := fibre_sur D (U ⊗[R] A) I y
    exact ⟨_,hg z⟩
  apply ne_top_of_le_ne_top _ (v.factor g hg')
  have hl := finite_image (R:=R) (A:=A)
  rw [tensor_mass v U hl]
  exact ENNReal.mul_ne_top hm (ENat.toENNReal_ne_top.mpr (Module.length_ne_top_iff.mpr hl))

end Serre
end
end

section
open Function Module TensorProduct IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Ch
variable {A D : Type u} [CommRing A] [IsLocalRing A] [Ring D] {Y : Ch A}
    (v : Density D) (W : Type u) [AddCommGroup W] [Module A W] [Module D W]
    [SMulCommClass A D W] [Module.Flat A W]

lemma mass_at (h : Y.Closed) (n : ℕ) :
    v.val ((Y.withModule D W).H n) =
      mass v (maximalIdeal A) W * (Module.length A (Y.H n) : ℝ≥0∞) :=
  (v.at_iso (Y.classIso D W n)).symm.trans (tensor_mass v W (h n))

lemma mass_closed (h : Y.Closed) (hm : mass v (maximalIdeal A) W ≠ ∞) :
    (Y.withModule D W).Closed v := by
  intro n
  rw [mass_at v W h]
  exact ENNReal.mul_ne_top hm (ENat.toENNReal_ne_top.mpr (Module.length_ne_top_iff.mpr (h n)))

lemma mass_formula (h : Y.Closed) :
    (Y.withModule D W).euler v = (mass v (maximalIdeal A) W).toReal * (Y.euler : ℝ) := by
  rw [Plain.euler_range _ _ Y.top le_rfl,euler_range _ _ le_rfl,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Density.amt,mass_at v W h,ENNReal.toReal_mul,real_cast_length]
  push_cast;ring

lemma mass_sign (h : Y.Closed) (he : 0 < (Y.withModule D W).euler v) : 0 < Y.euler := by
  rw [mass_formula v W h] at he
  have : 0 < (Y.euler:ℝ) := pos_of_mul_pos_right he ENNReal.toReal_nonneg
  exact_mod_cast this

end Serre.Ch
end
end

section
open Function Module TensorProduct IsLocalRing
universe u
noncomputable section
namespace Serre
variable {S A B D : Type u} [CommRing S] [CommRing A] [CommRing B] [Ring D]

lemma max_sur [IsLocalRing A] [IsLocalRing B] {f : A →+* B} (hf : Surjective f) :
    (maximalIdeal B).comap f = maximalIdeal A :=
  eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f hf)

lemma max_rad_sur [IsLocalRing A] [IsLocalRing B] {f : A →+* B} (hf : Surjective f)
    {I : Ideal A} (hi : maximalIdeal A ≤ I.radical) :
    maximalIdeal B ≤ (I.map f).radical := by
  intro y hy
  obtain ⟨x,rfl⟩ := hf y
  obtain ⟨n,hn⟩ := hi (show x ∈ maximalIdeal A by rw [←max_sur hf];exact hy)
  exact ⟨n,by rw [←map_pow];exact Ideal.mem_map_of_mem f hn⟩

namespace Ch
variable [IsRegularLocalRing S] [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    {F : Ch S} {Q : Ideal S} [Q.IsPrime] {σ : S →+* A} {G : Ch A}
    {M : Type u} [AddCommGroup M] [Module D M] [Module A M] [SMulCommClass A D M]
    {v : Density D}

lemma thin_dim (h : ringKrullDim (S ⧸ Q) + ringKrullDim A ≤ ringKrullDim S)
    {I : Ideal A} (hI : I ≠ ⊥) (hn : I ≠ ⊤) :
    ringKrullDim (S ⧸ Q) + ringKrullDim (A ⧸ I) < ringKrullDim S := by
  apply lt_of_lt_of_le _ h
  obtain ⟨a,ha⟩ := ringKrullDim_quotient_eq_natCast Q ‹Q.IsPrime›.ne_top
  obtain ⟨b,hb⟩ := ringKrullDim_quotient_eq_natCast I hn
  obtain ⟨c,hc⟩ := ringKrullDim_quotient_eq_natCast (⊥ : Ideal A) bot_ne_top
  rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)] at hc
  have hlt := dim_drop_quot hI hn
  rw [hb,hc] at hlt
  rw [ha,hb,hc,←Nat.cast_add,←Nat.cast_add]
  exact Nat.cast_lt.mpr (Nat.add_lt_add_left (Nat.cast_lt.mp hlt) _)

theorem thin (h : F.On Q) (a : Base σ F G)
    (hσ : maximalIdeal A ≤ (Q.map σ).radical)
    (hd : ringKrullDim (S ⧸ Q) + ringKrullDim A ≤ ringKrullDim S)
    (hI : Module.annihilator A M ≠ ⊥)
    {xs : List A} (hi : ∀ x ∈ xs, x ∈ maximalIdeal A)
    (hx : ((koszul xs).withModule D M).Closed v) :
    (G.withModule D M).euler v = 0 := by
  cases subsingleton_or_nontrivial M with
  | inl hM =>
    apply Plain.Acyclic.euler
    intro i
    have : Subsingleton (G.withModule D M).V := inferInstanceAs (Subsingleton (M ⊗[A] G.V))
    exact inferInstanceAs (Subsingleton (_ ⧸ _))
  | inr hM =>
    let I := Module.annihilator A M
    have hn : I ≠ ⊤ := by
      intro he
      obtain ⟨x,hx⟩ := exists_ne (0:M)
      have ht : (1:A) ∈ I := he ▸ Submodule.mem_top
      exact hx ((one_smul _ _).symm.trans (Module.mem_annihilator.mp ht x))
    have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hn
    have := local_quot I
    let q := Ideal.Quotient.mk I
    have hq : Surjective q := Ideal.Quotient.mk_surjective
    obtain ⟨m,hdm,_,he⟩ := factor_module (W:=M) (D:=D) hq (RingHom.id A)
      (fun x hx => Module.mem_annihilator.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx))
    let b := Base.canonical q G
    have hk : ∀ x ∈ xs.map q, x ∈ maximalIdeal (A ⧸ I) := by
      intro x hx;obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact (show y ∈ (maximalIdeal (A ⧸ I)).comap q by rw [max_sur hq];exact hi y hy)
    have hc := (((Base.unit q).kos xs).rebase D M he).closed hx
    have hq' := max_rad_sur hq hσ
    rw [Ideal.map_map] at hq'
    rw [(b.rebase D M he).euler]
    exact vanishing_index (ordinaryIndex S) (ordinary_standard S) (measured hk hc) h
      (a.thenBase b) hq' (thin_dim hd hI hn)

end Ch
end Serre
end
end

section
open Function Module TensorProduct IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Ch
variable {S A D : Type u} [CommRing S] [CommRing A] [Ring D]
    {W V : Type u} [AddCommGroup W] [Module A W] [Module D W] [SMulCommClass A D W]
    [AddCommGroup V] [Module A V] [Module D V] [SMulCommClass A D V]
    {f : W →ₗ[D] V} {v : Density D}

lemma coeff_coker (hl : ∀ a : A, ∀ x, f (a • x) = a • f x)
    {g : A} (hg : g ≠ 0) (ht : ∀ y, ∃ x, f x = g • y) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module D M) (_ : Module A M)
      (_ : SMulCommClass A D M) (q : V →ₗ[D] M),
      (∀ a : A, ∀ x, q (a • x) = a • q x) ∧ Surjective q ∧ Exact f q ∧
      Module.annihilator A M ≠ ⊥ := by
  let L := LinearMap.range (overLin f hl)
  let t := quotientAction L (moduleAction (S:=D)) (by
    rintro d _ ⟨w,rfl⟩
    exact ⟨d • w,map_smul f d w⟩)
  letI := Module.compHom (V ⧸ L) t
  let q : V →ₗ[D] V ⧸ L := { toFun := L.mkQ, map_add' := map_add _, map_smul' := fun _ _ => rfl }
  refine ⟨V ⧸ L,inferInstance,inferInstance,inferInstance,
    ⟨fun a d z => (map_smul (t d) a z).symm⟩,q,map_smul L.mkQ,L.mkQ_surjective,?_,?_⟩
  · exact fun y => Submodule.Quotient.mk_eq_zero L
  intro e
  apply hg
  have hh : g ∈ Module.annihilator A (V ⧸ L) := by
    apply Module.mem_annihilator.mpr
    intro z
    obtain ⟨y,rfl⟩ := L.mkQ_surjective z
    rw [←map_smul]
    exact (Submodule.Quotient.mk_eq_zero L).mpr (ht _)
  rw [e] at hh;exact hh

variable [IsRegularLocalRing S] [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    {F : Ch S} {Q : Ideal S} [Q.IsPrime] {σ : S →+* A} {G : Ch A} [Module.Flat A W]

theorem isogeny (h : F.On Q) (a : Base σ F G)
    (hσ : maximalIdeal A ≤ (Q.map σ).radical)
    (hd : ringKrullDim (S ⧸ Q) + ringKrullDim A ≤ ringKrullDim S)
    (hm : mass v (maximalIdeal A) W ≠ ∞)
    {xs : List A} (hi : ∀ x ∈ xs, x ∈ maximalIdeal A) (hk : (koszul xs).On (maximalIdeal A))
    (hx : ((koszul xs).withModule D V).Closed v)
    (hl : ∀ a : A, ∀ x, f (a • x) = a • f x) (hf : Injective f)
    {g : A} (hg : g ≠ 0) (ht : ∀ y, ∃ x, f x = g • y)
    (hc : (G.withModule D V).Closed v) (he : 0 < (G.withModule D V).euler v) : 0 < G.euler := by
  obtain ⟨M,_,_,_,_,q,hq,hs,hex,hI⟩ := coeff_coker hl hg ht
  have hb := ((koszul xs).coeffSeq hl hq hf hs hex).closed_right (mass_closed v W hk.closed hm) hx
  have hz := thin h a hσ hd hI hi hb
  have hu := On.closed (a.on h hσ)
  have hw := mass_closed v W hu hm
  have e := G.coeffSeq hl hq hf hs hex
  rw [e.euler hw (e.closed_right hw hc),hz,add_zero] at he
  exact mass_sign v W hu he

end Serre.Ch
end
end

section
open Function Module TensorProduct IsLocalRing
universe u
noncomputable section
namespace Serre.Ch
variable {A D : Type u} [CommRing A] [Ring D] {v : Density D} {F : Ch A}

lemma coeff_pi {n : ℕ} (M : Fin n → Type u) [∀ i, AddCommGroup (M i)]
    [∀ i, Module A (M i)] [∀ i, Module D (M i)] [∀ i, SMulCommClass A D (M i)]
    (h : ∀ i, (F.withModule D (M i)).Closed v) :
    (F.withModule D (∀ i, M i)).Closed v ∧ (F.withModule D (∀ i, M i)).euler v =
      ∑ i, (F.withModule D (M i)).euler v := by
  induction n with
  | zero =>
    have hh : (F.withModule D (∀ i, M i)).Acyclic := by
      have : Subsingleton (F.withModule D (∀ i, M i)).V :=
        inferInstanceAs (Subsingleton ((∀ i, M i) ⊗[A] F.V))
      intro i;exact inferInstanceAs (Subsingleton (_ ⧸ _))
    exact ⟨hh.closed _,by rw [hh.euler];simp⟩
  | succ n ih =>
    let i : M 0 →ₗ[D] (∀ i, M i) := LinearMap.single _ _ 0
    let p : (∀ i, M i) →ₗ[D] (∀ i : Fin n, M i.succ) := LinearMap.pi fun j => LinearMap.proj j.succ
    have i0 (x) : i x 0 = x := by simp [i]
    have is (x) (j : Fin n) : i x j.succ = 0 := by simp [i,j.succ_ne_zero]
    have li (a : A) (x) : i (a • x) = a • i x := by
      funext j
      refine Fin.cases ?_ ?_ j
      · rw [i0,Pi.smul_apply,i0]
      intro k;rw [is,Pi.smul_apply,is,smul_zero]
    have lp (a : A) (x) : p (a • x) = a • p x := rfl
    have hi : Injective i := by
      intro a b e;simpa only [i0] using congrFun e 0
    have hs : Surjective p := fun z => ⟨Fin.cons (0:M 0) z,Fin.tail_cons (α:=M) (0:M 0) z⟩
    have he : Exact i p := by
      intro z
      constructor
      · intro hz
        refine ⟨z 0,?_⟩;funext j
        refine Fin.cases (i0 _) (fun k => (is _ k).trans (congrFun hz k).symm) j
      rintro ⟨x,rfl⟩;exact funext (is x)
    have b := F.coeffSeq li lp hi hs he
    obtain ⟨hk,ek⟩ := ih (fun i => M i.succ) (fun i => h i.succ)
    exact ⟨b.closed (h 0) hk,by rw [b.euler (h 0) hk,ek,Fin.sum_univ_succ]⟩

end Serre.Ch
end
end

section
open Function Module TensorProduct IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Ch
variable {S R A D : Type u} [CommRing S] [CommRing A] [CommRing R] [Ring D]
    [IsRegularLocalRing S] [IsLocalRing R] [IsNoetherianRing R]
    [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [Algebra R A] [IsLocalHom (algebraMap R A)]
    {F : Ch S} {Q : Ideal S} [Q.IsPrime] {σ : S →+* A} {G : Ch A} {v : Density D}
    {W : Type u} [AddCommGroup W] [Module A W] [Module D W] [SMulCommClass A D W]
    [Module.Flat A W] {n : ℕ}

theorem compare_family (M : Fin n → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [act : ∀ i, Module A (M i)]
    [∀ i, Module D (M i)] [∀ i, SMulCommClass R D (M i)] [com : ∀ i, SMulCommClass A D (M i)]
    [∀ i, Module.Flat R (M i)]
    {f : W →ₗ[D] ∀ i, M i}
    (h : F.On Q) (a : Base σ F G)
    (hσ : maximalIdeal A ≤ (Q.map σ).radical)
    (hd : ringKrullDim (S ⧸ Q) + ringKrullDim A ≤ ringKrullDim S)
    (hr : maximalIdeal A ≤ (origin R A).radical)
    (htower : ∀ i (r:R) (x:M i), algebraMap R A r • x = r • x)
    (hm : mass v (maximalIdeal A) W ≠ ∞)
    (hb : ∀ i, mass v (maximalIdeal R) (M i) ≠ ∞)
    (hl : ∀ a : A, ∀ x i, f (a • x) i = a • f x i) (hf : Injective f)
    {g : A} (hg : g ≠ 0) (ht : ∀ y : ∀ i, M i, ∃ x, ∀ i, f x i = g • y i)
    (hn : 0 < n)
    (hpos : ∀ i, (G.withModule D (M i)).Closed v ∧ 0 < (G.withModule D (M i)).euler v) :
    0 < G.euler := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨xs,hxs⟩ := ofList_exists (maximalIdeal R)
  have hx : (koszul xs).On (maximalIdeal R) :=
    On.kos (On.bottom (one R R)) xs (by rw [bot_sup_eq,hxs];exact Ideal.le_radical)
  let b := (Base.unit (algebraMap R A)).kos xs
  have hi : ∀ x ∈ xs.map (algebraMap R A), x ∈ maximalIdeal A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (show y ∈ (maximalIdeal A).comap (algebraMap R A) by
      rw [maximalIdeal_comap,←hxs];exact Ideal.subset_span hy)
  have hk := (coeff_pi M (F:=koszul (xs.map (algebraMap R A))) (v:=v)
    (fun i => (b.rebase D (M i) (htower i)).closed (mass_closed v (M i) hx.closed (hb i)))).1
  obtain ⟨hc,he⟩ := coeff_pi M (fun i => (hpos i).1)
  apply isogeny h a hσ hd hm hi (b.on hx hr) hk (fun a x => funext (hl a x)) hf hg
    (fun y => (ht y).imp fun _ h => funext h) hc
  rw [he]
  exact Finset.sum_pos (fun i _ => (hpos i).2) Finset.univ_nonempty

end Serre.Ch
end
end

section
open Function Module TensorProduct IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre
variable {R A B D : Type u} [CommRing R] [CommRing A] [CommRing B] [Ring D]
    [Algebra R A] [Algebra R B]
    {U : Type u} [AddCommGroup U] [Module D U] [Module B U] [SMulCommClass B D U]

abbrev twist (σ : A →+* B) (U : Type u) [AddCommGroup U] [Module B U] :=
  Module.compHom U σ

lemma twist_comm (σ : A →+* B) : letI := twist σ U; SMulCommClass A D U :=
  letI := twist σ U
  ⟨fun a d x => smul_comm (σ a) d x⟩

def Ch.Charge (G : Ch A) (v : Density D) (U : Type u) [AddCommGroup U] [Module D U]
    [Module B U] [SMulCommClass B D U] (σ : A →+* B) :=
  letI := twist σ U
  letI : SMulCommClass A D U := twist_comm σ
  (G.withModule D U).Closed v ∧ 0 < (G.withModule D U).euler v

variable [Module R U] [SMulCommClass R D U] [IsScalarTower R B U] {n : ℕ}
    (s : Fin n → A →ₐ[R] B)

lemma conjugate_lin [Module A (U ⊗[R] A)] (h : Induced R A U)
    {f : U ⊗[R] A →ₗ[D] (Fin n → U)}
    (hf : ∀ u a i, f (u ⊗ₜ[R] a) i = s i a • u)
    (a : A) (x) (i) : f (a • x) i = s i a • f x i := by
  induction x using TensorProduct.inductionOn with
  | tmul u b => rw [h,hf,hf,map_mul,mul_smul]
  | add _ _ j k => rw [smul_add,map_add,map_add,Pi.add_apply,Pi.add_apply,j,k,smul_add]

variable {S : Type u} [CommRing S] [IsRegularLocalRing S] [IsLocalRing R] [IsNoetherianRing R]
    [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsLocalHom (algebraMap R A)] [Module.Finite R A] [Module.Flat R U]
    {F : Ch S} {Q : Ideal S} [Q.IsPrime] {φ : S →+* A} {G : Ch A} {v : Density D}

theorem Ch.conjugates (h : F.On Q) (a : Base φ F G)
    (hφ : maximalIdeal A ≤ (Q.map φ).radical)
    (hd : ringKrullDim (S ⧸ Q) + ringKrullDim A ≤ ringKrullDim S)
    (hr : maximalIdeal A ≤ (origin R A).radical)
    (hm : mass v (maximalIdeal R) U ≠ ∞)
    {f : U ⊗[R] A →ₗ[D] (Fin n → U)}
    (hp : ∀ u a i, f (u ⊗ₜ[R] a) i = s i a • u) (hf : Injective f)
    {g : R} (hg : algebraMap R A g ≠ 0) (ht : ∀ y : Fin n → U, ∃ x, f x = g • y)
    (hn : 0 < n) (hpos : ∀ i, G.Charge v U (s i).toRingHom) : 0 < G.euler := by
  obtain ⟨m,_,_,_,hi⟩ := induce_action R A D U
  let M := fun _ : Fin n => U
  let actions : ∀ i, Module A (M i) := fun i => twist (s i).toRingHom U
  have he (i : Fin n) (r:R) (x:U) : s i (algebraMap R A r) • x = r • x := by
    rw [AlgHom.commutes,IsScalarTower.algebraMap_smul]
  refine compare_family (f:=f) (act:=actions) (com:=fun i => twist_comm (s i).toRingHom) M h a hφ hd hr he (induce_mass v U hi hm)
    (fun _ => hm) (conjugate_lin s hi hp) hf hg ?_ hn hpos
  intro y
  obtain ⟨x,hx⟩ := ht y
  exact ⟨x,fun i => (congrFun hx i).trans (he i g (y i)).symm⟩

end Serre
end
end

section
open Function Module
universe u
noncomputable section
namespace Serre
variable {B U : Type u} [CommRing B] [AddCommGroup U] [Module B U] {n : ℕ}

def onVec (M : Matrix (Fin n) (Fin n) B) (x : Fin n → U) (i : Fin n) :=
  ∑ j, M i j • x j

lemma onVec_mul (M N : Matrix (Fin n) (Fin n) B) (x : Fin n → U) :
    onVec (M*N) x = onVec M (onVec N x) := by
  funext i
  simp only [onVec,Matrix.mul_apply,Finset.sum_smul,mul_smul,Finset.smul_sum]
  rw [Finset.sum_comm]

lemma onVec_diag (c : B) (x : Fin n → U) :
    onVec (c • (1:Matrix (Fin n) (Fin n) B)) x = c • x := by
  funext i
  simp [onVec,Matrix.one_apply]

lemma onVec_smul (c : B) (M : Matrix (Fin n) (Fin n) B) (x : Fin n → U) :
    onVec M (c • x) = c • onVec M x := by
  funext i
  simp only [onVec,Pi.smul_apply,Finset.smul_sum,smul_comm c]

variable {R : Type u} [CommRing R] [IsDomain R] [IsDomain B] [Algebra R B]
    [Module.Finite R B] [Module R U] [IsScalarTower R B U]

lemma denominator {b : B} (R : Type u) [CommRing R] [IsDomain R] [Algebra R B]
    [Module.Finite R B] (hb : b ≠ 0) : ∃ g : R, g ≠ 0 ∧ b ∣ algebraMap R B g := by
  let I := Ideal.span {b}
  have hi : I.under R ≠ ⊥ := Ideal.under_ne_bot_of_integral_mem hb (Ideal.subset_span rfl)
    (Algebra.IsIntegral.isIntegral _)
  obtain ⟨r,hr,hn⟩ := (Submodule.ne_bot_iff _).mp hi
  exact ⟨r,hn,Ideal.mem_span_singleton.mp hr⟩

lemma onVec_kernel {M : Matrix (Fin n) (Fin n) B}
    (R : Type u) [CommRing R] [IsDomain R] [Algebra R B] [Module.Finite R B]
    [Module R U] [IsScalarTower R B U] [Module.Flat R U] (h : M.det ≠ 0) {x : Fin n → U}
    (hx : onVec M x = 0) : x = 0 := by
  have he := onVec_mul M.adjugate M x
  rw [Matrix.adjugate_mul,onVec_diag,hx] at he
  obtain ⟨r,hr,c,hc⟩ := denominator R h
  funext i
  apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M:=U) (mem_nonZeroDivisors_of_ne_zero hr)
  change r • x i = r • (0:U)
  rw [←IsScalarTower.algebraMap_smul B,hc,mul_comm,mul_smul,smul_zero]
  have hi : M.det • x i = 0 := (congrFun he i).trans (by simp [onVec])
  rw [hi,smul_zero]

lemma onVec_image {M : Matrix (Fin n) (Fin n) B} {g : R} (h : M.det ∣ algebraMap R B g)
    (y : Fin n → U) : ∃ x : Fin n → U, onVec M x = g • y := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c • onVec M.adjugate y,?_⟩
  rw [onVec_smul,←onVec_mul,Matrix.mul_adjugate,onVec_diag]
  funext i
  simp only [Pi.smul_apply,←mul_smul,mul_comm c,←hc,IsScalarTower.algebraMap_smul]

end Serre
end
end

section
open Function Module TensorProduct
universe u
noncomputable section
namespace Serre
variable {R A B D : Type u} [CommRing R] [CommRing A] [CommRing B] [Ring D]
    [Algebra R A] [Algebra R B] {n : ℕ}

structure Separating (s : Fin n → A →ₐ[R] B) where
  pos : 0 < n
  z : Fin n → A
  gen : ∀ a, ∃ r : R, r ≠ 0 ∧ ∃ c : Fin n → R, r • a = ∑ i, c i • z i
  sep : (Matrix.of fun i j => s i (z j)).det ≠ 0

variable (U : Type u) [AddCommGroup U] [Module R U] [Module B U] [IsScalarTower R B U]

def evaluate_one (b : A →ₐ[R] B) : U ⊗[R] A →ₗ[R] U :=
  TensorProduct.lift {
    toFun := fun u => {
      toFun := fun a => b a • u
      map_add' := by intros;rw [map_add,add_smul]
      map_smul' := by
        intro r a;rw [Algebra.smul_def,map_mul,b.commutes,mul_smul,IsScalarTower.algebraMap_smul];rfl }
    map_add' := fun _ _ => LinearMap.ext fun a => smul_add (b a) _ _
    map_smul' := fun r u => LinearMap.ext fun a => (smul_comm r (b a) u).symm }

def evaluate (D : Type u) [Ring D] [Module D U] [SMulCommClass R D U] [SMulCommClass B D U]
    (s : Fin n → A →ₐ[R] B) : U ⊗[R] A →ₗ[D] (Fin n → U) where
  toFun := fun z i => evaluate_one U (s i) z
  map_add' := fun z w => funext fun i => map_add _ z w
  map_smul' := by
    intro d z;funext i
    change evaluate_one U (s i) (d • z) = d • evaluate_one U (s i) z
    induction z using TensorProduct.inductionOn with
    | add _ _ h k => rw [smul_add,map_add,map_add,h,k,smul_add]
    | tmul u a => exact smul_comm (s i a) d u

namespace Separating
variable {s : Fin n → A →ₐ[R] B} (h : Separating s)
abbrev mat := Matrix.of fun i j => s i (h.z j)
def build (x : Fin n → U) := ∑ i, x i ⊗ₜ[R] h.z i

lemma build_add (x y : Fin n → U) : h.build U (x+y) = h.build U x + h.build U y := by
  simp only [build,Pi.add_apply,add_tmul,Finset.sum_add_distrib]

lemma build_smul (r : R) (x : Fin n → U) : h.build U (r • x) = r • h.build U x := by
  simp only [build,Pi.smul_apply,smul_tmul',Finset.smul_sum]

lemma span [IsDomain R] (w : U ⊗[R] A) :
    ∃ r : R, r ≠ 0 ∧ ∃ x : Fin n → U, r • w = h.build U x := by
  induction w using TensorProduct.inductionOn with
  | tmul u a =>
    obtain ⟨r,hr,c,hc⟩ := h.gen a
    refine ⟨r,hr,fun i => c i • u,?_⟩
    rw [←tmul_smul,hc,tmul_sum,build]
    exact Finset.sum_congr rfl fun _ _ => (smul_tmul _ _ _).symm
  | add w z hw hz =>
    obtain ⟨r,hr,x,hx⟩ := hw
    obtain ⟨t,ht,y,hy⟩ := hz
    refine ⟨t*r,mul_ne_zero ht hr,t • x + r • y,?_⟩
    rw [smul_add,mul_smul,hx,mul_comm t r,mul_smul,hy,build_add,build_smul,build_smul]

variable (D : Type u) [Ring D] [Module D U] [SMulCommClass R D U] [SMulCommClass B D U]

lemma on_build (x : Fin n → U) : evaluate U D s (h.build U x) = onVec h.mat x := by
  funext i
  rw [build,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

variable [IsDomain R] [IsDomain B] [Module.Finite R B] [Module.Flat R U]
include h in
lemma onto : ∃ r : R, r ≠ 0 ∧ ∀ y : Fin n → U, ∃ w, evaluate U D s w = r • y := by
  obtain ⟨r,hr,hd⟩ := denominator R h.sep
  refine ⟨r,hr,fun y => ?_⟩
  obtain ⟨x,hx⟩ := onVec_image hd y
  exact ⟨_,(h.on_build U D x).trans hx⟩

include h in
lemma inject [IsDomain A] (ha : Injective (algebraMap R A)) : Injective (evaluate U D s) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨r,hr,x,hx⟩ := h.span U w
  have he : onVec h.mat x = 0 := by
    rw [←h.on_build U D,hx.symm]
    funext i
    change evaluate_one U (s i) (r • w) = 0
    rw [map_smul,show evaluate_one U (s i) w = 0 from congrFun hw i,smul_zero]
  have h0 := onVec_kernel R h.sep he
  rw [h0,build] at hx
  simp only [Pi.zero_apply,zero_tmul,Finset.sum_const_zero] at hx
  obtain ⟨_,_,_,_,_⟩ := induce_action R A D U
  apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M:=U ⊗[R] A)
    (mem_nonZeroDivisors_of_ne_zero (show algebraMap R A r ≠ 0 from (map_ne_zero_iff _ ha).mpr hr))
  change algebraMap R A r • w = algebraMap R A r • (0:U ⊗[R] A)
  rw [IsScalarTower.algebraMap_smul,hx,smul_zero]

end Separating
end Serre
end
end

section
open Function Module TensorProduct IsLocalRing
open scoped ENNReal
universe u
noncomputable section
namespace Serre.Ch
variable {R A B S D U : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing S] [Ring D]
    [AddCommGroup U] [Module D U] [Module B U] [SMulCommClass B D U]
    {F : Ch S} {G : Ch A} {v : Density D}

lemma charge_of [Module S U] [SMulCommClass S D U] {ψ : S →+* A} (a : Base ψ F G) (σ : A →+* B)
    (he : ∀ (x:S) (u:U), σ (ψ x) • u = x • u)
    (h : (F.withModule D U).Closed v ∧ 0 < (F.withModule D U).euler v) :
    G.Charge v U σ := by
  letI := twist σ U
  letI : SMulCommClass A D U := twist_comm σ
  let e := a.rebase D U he
  exact ⟨e.closed h.1,(e.euler v) ▸ h.2⟩

variable [IsRegularLocalRing S] {P Q : Ideal S} [P.IsPrime] [Q.IsPrime]

lemma on_quot [IsLocalRing (S ⧸ P)] (h : (P ⊔ Q).radical = maximalIdeal S) :
    maximalIdeal (S ⧸ P) ≤ (Q.map (Ideal.Quotient.mk P)).radical := by
  have he := max_rad_sur (Ideal.Quotient.mk_surjective (I:=P)) h.ge
  have hz : P.map (Ideal.Quotient.mk P) = ⊥ :=
    (Ideal.map_eq_bot_iff_le_ker _).mpr (by rw [Ideal.mk_ker])
  rw [Ideal.map_sup,hz,bot_sup_eq] at he;exact he

variable [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [Algebra R B] [IsDomain B]
    [Module.Finite R B] [Module R U] [SMulCommClass R D U] [IsScalarTower R B U] [Module.Flat R U]
    [Algebra R (S ⧸ P)] [IsLocalHom (algebraMap R (S ⧸ P))] [Module.Finite R (S ⧸ P)]
    [IsLocalRing (S ⧸ P)] {n : ℕ} {s : Fin n → (S ⧸ P) →ₐ[R] B}

theorem descent (e : F.Resolves (S ⧸ Q))
    (hs : Separating s) (ha : Injective (algebraMap R (S ⧸ P)))
    (hr : maximalIdeal (S ⧸ P) ≤ (origin R (S ⧸ P)).radical)
    (hφ : (P ⊔ Q).radical = maximalIdeal S)
    (hd : ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) ≤ ringKrullDim S)
    (hm : mass v (maximalIdeal R) U ≠ ∞)
    {G : Ch (S ⧸ P)} (a : Base (Ideal.Quotient.mk P) F G)
    (hpos : ∀ i, G.Charge v U (s i).toRingHom) :
    0 < intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) := by
  rw [interMult_comm,←e.base_euler a]
  obtain ⟨r,hr',ht⟩ := hs.onto U D
  rw [add_comm] at hd
  exact conjugates s (e.on (Over.self Q)) a (on_quot hφ) hd hr hm (f:=evaluate U D s)
    (fun _ _ _ => rfl) (hs.inject U D ha) ((map_ne_zero_iff _ ha).mpr hr') ht hs.pos hpos

end Serre.Ch
end
end

end SerrePositiveModulesAux
