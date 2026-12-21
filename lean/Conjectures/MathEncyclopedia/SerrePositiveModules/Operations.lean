import Conjectures.MathEncyclopedia.SerrePositiveModules.Complex
import Conjectures.MathEncyclopedia.SerrePositiveModules.Exterior

-- SPDX-License-Identifier: Apache-2.0
namespace SerrePositiveModulesAux

section
open Function
noncomputable section
universe u
namespace Serre.Ch
open DK
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {X Y Z W : Ch R} {A B : Ch S} {I : Ideal R}

lemma DK.emap_scalar (X : Ch R) (s : R) (r) (z) :
    emap r (s • LinearMap.id (R:=R) (M:=X.V)) z = s^r • z := by
  rw [emap,LinearMap.comp_apply,LinearMap.comp_apply]
  have e (x) : extW r (s • LinearMap.id (R:=R) (M:=X.V)) x = s^r • x := by
    refine wind X r (fun t => extW r (s • LinearMap.id (R:=R) (M:=X.V)) t = s^r • t)
      (by simp) (by intros; simp_all only [map_add,smul_add])
      (by intro a t h;rw [map_smul,h,smul_comm]) ?_ x
    intro p y
    rw [extW_w,w,w]
    simpa only [Function.comp_def,LinearMap.smul_apply,LinearMap.id_apply,
      ← Finsupp.smul_single,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      using (exteriorPower.ιMulti R r).map_smul_univ (fun _ => s)
        (fun i => Finsupp.single (p i) (y i))
  rw [e,map_smul,tot_inc]

def Base.lamCone (a : Base σ X A) (b : Base σ Y B) {f : X.V →ₗ[R] Y.V} {g : A.V →ₗ[S] B.V}
    (h : X.Map Y f) (k : A.Map B g) (e : ∀ x, g (a.f x) = b.f (f x)) (r) :
    Base σ (map_lam r h).cone (map_lam r k).cone :=
  (a.exterior r).cone (b.exterior r) _ _ (a.exterior_natural r b (DK.grade h) (DK.grade k) e)

lemma Map.exterior_congr {f : X.V →ₗ[R] Y.V} {g : Z.V →ₗ[R] W.V}
    (h : X.Map Y f) (k : Z.Map W g) (a : X.Iso Z) (b : Y.Iso W)
    (e : ∀ x, b.e (f x) = g (a.e x)) (r) :
    Nonempty ((map_lam r h).cone.Iso (map_lam r k).cone) := by
  refine ⟨(map_lam r h).cone_congr (map_lam r k) (a.exterior r) (b.exterior r) ?_⟩
  intro x
  change emap r b.e.toLinearMap (emap r f x) = emap r g (emap r a.e.toLinearMap x)
  rw [emap_comp r (DK.grade h) (DK.grade b.hom),emap_comp r (DK.grade a.hom) (DK.grade k),
    show b.e.toLinearMap.comp f = g.comp a.e.toLinearMap from LinearMap.ext e]

abbrev rel (X Y : Ch R) (r : ℕ) := (map_lam r (snd X Y)).cone
def Base.rel (a : Base σ X A) (b : Base σ Y B) (r : ℕ) :
    Base σ (Ch.rel X Y r) (Ch.rel A B r) :=
  (a.duoBase b).lamCone b (snd X Y) (snd A B) (fun _ => rfl) _

lemma Acyclic.rel (h : X.Acyclic) (Y : Ch R) (r) : (Ch.rel X Y r).Acyclic := by
  obtain ⟨l,hl,he⟩ := (Map.id X).null_of_zero (fun n => h _) fun _ => @Subsingleton.elim _ (h 0) _ _
  refine (snd X Y).e_retract (inr X Y) (fun _ => rfl) ?_ r
  refine ⟨(LinearMap.inl _ _ _).comp (l.comp (LinearMap.fst R X.V Y.V)),?_,?_⟩
  · intro n z hz
    exact (inl X Y).deg _ _ (hl _ _ ((fst X Y).deg _ _ hz))
  rintro ⟨x,y⟩
  change (X.d (l x),Y.d 0) + (l (X.d x),0) = (x,y) - (0,y)
  rw [map_zero,Prod.mk_add_mk,he,LinearMap.id_apply,Prod.mk_sub_mk,sub_self,sub_zero,add_zero]

lemma Acyclic.first (h : Y.Acyclic) (X : Ch R) (r) :
    (map_lam r (fst X Y)).cone.Acyclic := by
  obtain ⟨l,hl,he⟩ := (Map.id Y).null_of_zero (fun n => h _) fun _ => @Subsingleton.elim _ (h 0) _ _
  refine (fst X Y).e_retract (inl X Y) (fun _ => rfl) ?_ r
  refine ⟨(LinearMap.inr _ _ _).comp (l.comp (LinearMap.snd R X.V Y.V)),?_,?_⟩
  · intro n z hz
    exact (inr X Y).deg _ _ (hl _ _ ((snd X Y).deg _ _ hz))
  rintro ⟨x,y⟩
  change (X.d 0,Y.d (l y)) + (0,l (Y.d y)) = (x,y) - (x,0)
  rw [map_zero,Prod.mk_add_mk,he,LinearMap.id_apply,Prod.mk_sub_mk,sub_self,sub_zero,add_zero]

lemma On.rel (h : X.On I) (Y : Ch R) (r) : (Ch.rel X Y r).On I := by
  intro K _ σ A a hi
  let b := Base.canonical σ X
  let c := Base.canonical σ Y
  exact ((b.rel c r).iso a).acyclic ((h _ _ b hi).rel _ _)

lemma Index.rel_val (v : Index I) (h : X.On I) (k : Y.On I) (r) (hr : 0 < r) :
    v.val (rel X Y r) = v.val (lam Y r) - v.val (lam (duo X Y) r) :=
  v.cone_val _ (On.exterior (h.prod k) r hr) (k.exterior r hr)

lemma Index.rel_zero (v : Index I) (h : X.On I) (k : Y.Acyclic) (r) (hr : 0 < r) :
    v.val (rel X Y r) = -v.val (lam X r) := by
  rw [v.rel_val h (k.on _) r hr,v.zero (acyclic_lam _ hr k),zero_sub]
  exact congrArg Neg.neg (v.invariant _ (On.exterior (h.prod (k.on _)) r hr)
    (h.exterior r hr) (k.first X r))

abbrev diagCut (X Y : Ch R) (s : R) (r : ℕ) :=
  (map_lam r ((X.mult s).prod (Map.id Y))).cone

def Base.diagCut (a : Base σ X A) (b : Base σ Y B) (s : R) (r : ℕ) :
    Base σ (Ch.diagCut X Y s r) (Ch.diagCut A B (σ s) r) :=
  (a.duoBase b).lamCone (a.duoBase b) ((X.mult s).prod (Map.id Y)) ((A.mult _).prod (Map.id B)) (fun x => Prod.ext (map_smulₛₗ a.f _ _).symm rfl) _

lemma Acyclic.diagCut (h : X.Acyclic) (Y : Ch R) (s : R) (r) :
    (Ch.diagCut X Y s r).Acyclic := by
  let l := (X.mult s).prod (Map.id Y)
  refine (map_lam _ l).cone_acyclic fun n => ?_
  have hi := ((map_lam r (snd X Y)).bij_of_cone (h.rel Y r) n).1
  have e v : (map_lam r l).onH n v = v := by
    apply hi
    rw [←Map.e_comp l (snd X Y)]
    exact Map.onH_congr _ _ (fun _ => rfl) _ _
  exact ⟨fun x y he => (e x).symm.trans (he.trans (e y)),fun x => ⟨x,e x⟩⟩

lemma diagCut_unit (X Y : Ch R) {s : R} (hs : IsUnit s) (r) :
    (diagCut X Y s r).Acyclic :=
  ((X.mult _).prod (Map.id Y)).e_bij
    (Bijective.prodMap (show Bijective (fun x : X.V => s • x) from hs.smul_bijective)
      (bijective_id (α:=Y.V))) _

lemma acyclic_of_cut_zero (X : Ch R) (h : (X.cut 0).Acyclic) : X.Acyclic := by
  intro i
  refine (subsingleton_iff_forall_eq 0).mpr fun x => ?_
  obtain ⟨y,rfl⟩ := ((X.mult 0).bij_of_cone h i).2 x
  rw [mult_class,zero_smul]

lemma diagCut_on {s : R} (h : (X.cut s).On I) (Y : Ch R) (r) : (diagCut X Y s r).On I := by
  intro K _ σ A a hi
  let b := Base.canonical σ X
  let c := Base.canonical σ Y
  apply ((b.diagCut c s r).iso a).acyclic
  by_cases hs : σ s = 0
  · have hb := h _ _ (b.cut s) hi
    rw [hs] at hb
    exact (acyclic_of_cut_zero _ hb).diagCut _ _ _
  exact diagCut_unit _ _ (isUnit_iff_ne_zero.mpr hs) _

lemma cut_lam_on {s : R} (h : (X.cut s).On I) (r) (hr : 0 < r) : ((lam X r).cut s).On I := by
  intro K _ σ A a hi
  let b := Base.canonical σ X
  apply (((b.exterior r).cut s).iso a).acyclic
  by_cases hs : σ s = 0
  · have hb := h _ _ (b.cut s) hi
    rw [hs] at hb
    have e := acyclic_lam r hr (acyclic_of_cut_zero _ hb)
    exact (mult _ _).cone_seq.acyclic e e.up
  exact cut_acyclic _ (isUnit_iff_ne_zero.mpr hs)

lemma Index.diag_zero (v : Index I) {s : R} (h : (X.cut s).On I) (k : Y.Acyclic)
    (r) (hr : 0 < r) : v.val (diagCut X Y s r) = r * v.val ((lam X r).cut s) := by
  have hc := cut_iter s (cut_lam_on h r hr) v r
  refine Eq.trans ?_ hc.2
  let l := (X.mult s).prod (Map.id Y)
  refine (map_lam r l).square_val ((lam X r).mult _) v (diagCut_on h _ _) hc.1
    (map_lam _ (fst _ _)) (map_lam _ (fst _ _)) (k.first _ _) (k.first _ _) ?_
  intro z
  rw [emap_comp _ (DK.grade l) (DK.grade (fst X Y)),LinearMap.smul_apply,LinearMap.id_apply,
    ←emap_scalar,emap_comp _ (DK.grade (fst X Y)) (DK.grade (X.mult s))]
  rfl

end Serre.Ch
end
end

section
open Function Polynomial
noncomputable section
universe u
namespace Serre.Ch
open DK
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {X Y Z W : Ch R} {A B : Ch S} {I : Ideal R}

abbrev vary (X : Ch R) (s : R) : Ch R where
  V := X.V
  top := X.top
  p := X.p
  pp := X.pp
  total := X.total
  d := s • X.d
  dd x := by simp only [LinearMap.smul_apply,map_smul,dd,smul_zero]
  dz x := by simp only [LinearMap.smul_apply,dz,smul_zero]
  ds n x := by simp only [LinearMap.smul_apply,ds,map_smul]

abbrev bare (X : Ch R) := X.vary 0
lemma bare_d (X : Ch R) (x) : X.bare.d x = 0 := zero_smul _ _
def Base.varyD (a : Base σ X A) {s t} (e : σ s = t) :
    Base σ (X.vary s) (A.vary t) where
  f := a.f
  free := a.free
  p := a.p
  d x := by
    change t • A.d (a.f x) = a.f (s • X.d x)
    rw [map_smulₛₗ,e,a.d]

lemma varies (X : Ch R) : ∃ D : Ch (polys R),
    Nonempty (Base (atVal 0) D X.bare) ∧ Nonempty (Base (atVal 1) D X) := by
  let a := Base.canonical (C : R →+* polys R) X
  obtain ⟨b,_⟩ := a.eval 0
  obtain ⟨c,_⟩ := a.eval 1
  refine ⟨(Base.expand (C : R →+* polys R) X).vary Polynomial.X,⟨b.varyD (by simp [atVal])⟩,?_⟩
  exact ⟨⟨c.f,c.free,c.p,fun x => by
    change X.d (c.f x) = c.f ((Polynomial.X : polys R) • (Base.expand (C : R →+* polys R) X).d x)
    rw [map_smulₛₗ,show atVal (1:R) Polynomial.X = (1:R) by simp [atVal],one_smul,c.d]⟩⟩

def Same (X Y : Ch R) : Prop := Nonempty (X.bare.Iso Y.bare)
def Balanced (X : Ch R) : Prop := ∃ Y : Ch R, X.Same Y ∧ Y.Acyclic

lemma Same.refl (X : Ch R) : X.Same X := ⟨.refl _⟩
lemma Same.symm (h : X.Same Y) : Y.Same X := h.map Iso.symm
lemma Same.trans (h : X.Same Y) (l : Y.Same Z) : X.Same Z := by
  obtain ⟨e⟩ := h;obtain ⟨f⟩ := l; exact ⟨e.trans f⟩
lemma Same.of_grade (e : X.V ≃ₗ[R] Y.V) (h : ∀ i x, X.At i x → Y.At i (e x)) :
    X.Same Y :=
  ⟨⟨e,⟨h,fun x => by rw [bare_d,bare_d,map_zero]⟩⟩⟩
lemma Iso.same (e : X.Iso Y) : X.Same Y := Same.of_grade e.e e.hom.deg
lemma Same.up (h : X.Same Y) : X.up.Same Y.up := by
  obtain ⟨e⟩ := h
  exact Same.of_grade e.e e.hom.up.deg
lemma Same.prod (h : X.Same Y) (l : Z.Same W) : (duo X Z).Same (duo Y W) := by
  obtain ⟨a⟩ := h; obtain ⟨b⟩ := l
  exact Same.of_grade (a.prod b).e (a.prod b).hom.deg
lemma Balanced.up (h : X.Balanced) : X.up.Balanced := by
  obtain ⟨Y,e,h⟩ := h;exact ⟨Y.up,e.up,h.up⟩
lemma balanced_cut (X : Ch R) (s : R) : (X.cut s).Balanced :=
  ⟨(Map.id X).cone,Same.of_grade (LinearEquiv.refl _ _) (fun _ _ h => h),Map.cone_of_id X⟩

namespace Index
variable (v : Index I)
lemma rel_bare (h : X.On I) (Y : Ch R) (r) :
    v.val (rel X Y.bare r) = v.val (rel X Y r) := by
  obtain ⟨D,⟨b⟩,⟨c⟩⟩ := varies Y
  let a := Base.canonical (C : R →+* polys R) X
  obtain ⟨a₀,_⟩ := a.eval 0
  obtain ⟨a₁,_⟩ := a.eval 1
  exact v.move ⟨_,On.rel (On.base h a) D r,a₀.rel b r,a₁.rel c r⟩

lemma rel_same (h : X.On I) (l : Y.Same Z) (r) :
    v.val (rel X Y r) = v.val (rel X Z r) := by
  obtain ⟨e⟩ := l
  rw [←v.rel_bare h Y,←v.rel_bare h Z]
  obtain ⟨f⟩ := (snd X Y.bare).exterior_congr (snd X Z.bare) ((Iso.refl X).prod e) e
    (fun _ => rfl) r
  exact v.iso f

lemma rel_balanced (h : X.On I) (k : Y.Balanced) (r) (hr : 0 < r) :
    v.val (rel X Y r) = -v.val (lam X r) := by
  obtain ⟨Z,p,q⟩ := k
  exact (v.rel_same h p r).trans (v.rel_zero h q r hr)

lemma direct_power (h : X.On I) (k : Y.On I) (b : Y.Balanced) (r) (hr : 0 < r) :
    v.val (lam (duo X Y) r) = v.val (lam X r) + v.val (lam Y r) := by
  have e := v.rel_balanced h b r hr
  rw [v.rel_val h k _ hr] at e
  linarith

lemma diag_bare {s : R} (h : (X.cut s).On I) (Y : Ch R) (r) :
    v.val (diagCut X Y.bare s r) = v.val (diagCut X Y s r) := by
  obtain ⟨D,⟨b⟩,⟨c⟩⟩ := varies Y
  let a := Base.canonical (C : R →+* polys R) X
  obtain ⟨a₀,_⟩ := a.eval 0
  obtain ⟨a₁,_⟩ := a.eval 1
  have e₀ := a₀.diagCut b (C s) r
  have e₁ := a₁.diagCut c (C s) r
  rw [show atVal 0 (C s) = s by simp [atVal]] at e₀
  rw [show atVal 1 (C s) = s by simp [atVal]] at e₁
  exact v.move ⟨_,diagCut_on (On.base h (a.cut s)) D r,e₀,e₁⟩

lemma diag_same {s : R} (h : (X.cut s).On I) (l : Y.Same Z) (r) :
    v.val (diagCut X Y s r) = v.val (diagCut X Z s r) := by
  obtain ⟨e⟩ := l
  rw [←v.diag_bare h Y,←v.diag_bare h Z]
  let f := (Iso.refl X).prod e
  obtain ⟨l⟩ := ((X.mult s).prod (Map.id Y.bare)).exterior_congr
    ((X.mult s).prod (Map.id Z.bare)) f f (fun _ => rfl) r
  exact v.iso l

lemma diag_val {s : R} (h : (X.cut s).On I) (k : Y.Balanced) (r) (hr : 0 < r) :
    v.val (diagCut X Y s r) = r * v.val ((lam X r).cut s) := by
  obtain ⟨Z,p,q⟩ := k
  exact (v.diag_same h p r).trans (v.diag_zero h q r hr)

end Index
end Serre.Ch
end
end

section
open Function Module Finset
noncomputable section
universe u
namespace Serre.Ch
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {X Y Z : Ch R} {A B : Ch S}

def size (X : Ch R) (i : ℕ) := finrank R (X.G i)
instance [IsLocalRing R] (X : Ch R) (i : ℕ) : Free R (X.G i) := by
  obtain ⟨n,⟨e⟩⟩ := exists_fin_equiv_of_projective_local (R:=R) (Z:=X.G i)
  exact Free.of_equiv e

lemma size_high [Nontrivial R] (X : Ch R) {i} (hi : X.top < i) : X.size i = 0 := by
  have : Subsingleton (X.G i) := (subsingleton_iff_forall_eq 0).mpr fun x =>
    Subtype.ext ((mem_G.mp x.property).high hi)
  exact finrank_zero_of_subsingleton

def Base.gmap (a : Base σ X A) (i) : X.G i →ₛₗ[σ] A.G i :=
  (a.f.comp (X.G i).subtype).codRestrict _ fun x => mem_G.mpr (a.deg (mem_G.mp x.property))
lemma Base.gmap_val (a : Base σ X A) (i) (x) : (a.gmap i x).val = a.f x.val := rfl
lemma Base.gfree (a : Base σ X A) (i) : Spread (a.gmap i) := by
  refine a.free.retract (X.G i).subtype (X.projG i) (A.G i).subtype (A.projG i)
    (a.gmap i) (LinearMap.congr_fun (X.retract i)) (LinearMap.congr_fun (A.retract i))
    (fun _ => rfl) (fun x => Subtype.ext (a.p i x))

lemma Spread.finrank [Nontrivial R] [Nontrivial S] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N] [Free R M] {f : M →ₛₗ[σ] N} (h : Spread f) :
    Module.finrank S N = Module.finrank R M := by
  letI := σ.toAlgebra
  rw [←((Spread.tensor_ok R S M).uniqueEquiv h).finrank_eq,finrank_baseChange]
lemma Base.size [IsLocalRing R] [Nontrivial S] (a : Base σ X A) (i) : A.size i = X.size i :=
  (a.gfree _).finrank

def onG (f : ∀ i, X.G i →ₗ[R] Y.G i) : X.V →ₗ[R] Y.V :=
  ∑ i ∈ range (X.top+1), (Y.G i).subtype.comp ((f i).comp (X.projG i))

lemma onG_val (f : ∀ i, X.G i →ₗ[R] Y.G i) (i) (x : X.G i) :
    onG f x.val = (f i x).val := by
  have hx := mem_G.mp x.property
  by_cases hi : X.top < i
  · rw [show x = 0 from Subtype.ext (hx.high hi),map_zero,Submodule.coe_zero,map_zero];rfl
  rw [onG,LinearMap.sum_apply,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · simp only [LinearMap.comp_apply,Submodule.subtype_apply]
    rw [show X.projG i x.val = x from Subtype.ext hx]
  intro j _ h
  simp only [LinearMap.comp_apply,show X.projG j x.val = 0 from Subtype.ext (hx.zero_of_ne h),
    map_zero]

lemma Same.of_sizes [IsLocalRing R] (h : ∀ i, X.size i = Y.size i) : X.Same Y := by
  let e (i) : X.G i ≃ₗ[R] Y.G i := LinearEquiv.ofFinrankEq _ _ (h i)
  let f := onG (X:=X) (Y:=Y) (fun i => (e i).toLinearMap)
  let g := onG (X:=Y) (Y:=X) (fun i => (e i).symm.toLinearMap)
  have fe i (x : X.G i) : f x.val = (e i x).val := onG_val _ i x
  have ge i (y : Y.G i) : g y.val = ((e i).symm y).val := onG_val _ i y
  have fg : f.comp g = LinearMap.id := Y.lin_ext (by
    intro i y hy
    let z : Y.G i := ⟨_,mem_G.mpr hy⟩
    change f (g z.val) = z.val
    rw [ge,fe,LinearEquiv.apply_symm_apply])
  have gf : g.comp f = LinearMap.id := X.lin_ext (by
    intro i x hx
    let z : X.G i := ⟨_,mem_G.mpr hx⟩
    change g (f z.val) = z.val
    rw [fe,ge,LinearEquiv.symm_apply_apply])
  apply Same.of_grade (LinearEquiv.ofLinearMap f g fg gf)
  intro i x hx
  let z : X.G i := ⟨_,mem_G.mpr hx⟩
  change Y.At i (f z.val)
  rw [fe]; exact mem_G.mp (e i z).property

def duoG (X Y : Ch R) (i) : (duo X Y).G i ≃ₗ[R] (X.G i × Y.G i) where
  toFun z := (⟨z.val.1,mem_G.mpr (duo_at.mp (mem_G.mp z.property)).1⟩,
    ⟨z.val.2,mem_G.mpr (duo_at.mp (mem_G.mp z.property)).2⟩)
  invFun z := ⟨(z.1.val,z.2.val),mem_G.mpr (duo_at.mpr
    ⟨mem_G.mp z.1.property,mem_G.mp z.2.property⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma duo_size [IsLocalRing R] (X Y : Ch R) (i) :
    (duo X Y).size i = X.size i + Y.size i := (duoG X Y i).finrank_eq.trans finrank_prod
lemma up_size (X : Ch R) (i) : X.up.size (i+1) = X.size i := rfl
lemma up_size_zero [Nontrivial R] (X : Ch R) : X.up.size 0 = 0 := by
  have : Subsingleton (X.up.G 0) := (subsingleton_iff_forall_eq 0).mpr fun x =>
    Subtype.ext (show 0 = x.val from mem_G.mp x.property).symm
  exact finrank_zero_of_subsingleton

lemma Map.cone_size [IsLocalRing R] {f : X.V →ₗ[R] Y.V} (h : X.Map Y f) (i) :
    h.cone.size i = Y.size i + X.up.size i := duo_size Y X.up i

def oneG (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Projective R M] : (one R M).G 0 ≃ₗ[R] M :=
  LinearEquiv.ofBijective ((one R M).G 0).subtype
    ⟨Subtype.val_injective,fun x => ⟨⟨_,mem_G.mpr (one_at _ _ x)⟩,rfl⟩⟩

abbrev trivial (R : Type u) [CommRing R] (n) := one R (Fin n → R)
lemma trivial_size (R : Type u) [CommRing R] [Nontrivial R] (n i) :
    (trivial R n).size i = if i=0 then n else 0 := by
  split
  · next h =>
    subst i
    exact (oneG R _).finrank_eq.trans ((finrank_pi R).trans (Fintype.card_fin _))
  · next h => exact size_high _ (show 0 < i by omega)

end Serre.Ch
end
end

section
open Function Module
noncomputable section
universe u
namespace Serre.Ch
variable {R K : Type u} [CommRing R] [Field K] {σ : R →+* K} {X Y : Ch R} {A : Ch K}

lemma realize_size (R : Type u) [CommRing R] [IsLocalRing R]
    (N : ℕ) (b : ℕ → ℕ) (hb : ∀ i, N < i → b i = 0) :
    ∃ F : Ch R, ∀ i, F.size i = b i := by
  induction N generalizing b with
  | zero =>
    refine ⟨trivial R (b 0),?_⟩
    rintro (_|i)
    · rw [trivial_size,ite_eq_left rfl]
    rw [trivial_size,ite_eq_right (by omega),hb _ (by omega)]
  | succ n ih =>
    obtain ⟨G,hg⟩ := ih (fun i => b (i+1)) (by intro i hi;exact hb _ (by omega))
    refine ⟨duo (trivial R (b 0)) G.up,?_⟩
    rintro (_|i)
    · rw [duo_size,trivial_size,up_size_zero,ite_eq_left rfl,add_zero]
    rw [duo_size,trivial_size,ite_eq_right (by omega),up_size,zero_add,hg]

def diffTo (A : Ch K) (i) : A.G (i+1) →ₗ[K] A.bdy i :=
  (((A.d.comp (A.G (i+1)).subtype).codRestrict (A.cycles i)
    (fun x => mem_cycles.mpr ⟨(mem_G.mp x.property).d,A.dd _⟩))).codRestrict _
      fun x => ⟨x.val,rfl⟩

lemma diffTo_surj (A : Ch K) (i) : Surjective (A.diffTo i) := by
  rintro ⟨x,h⟩
  obtain ⟨y,hy⟩ := (show ∃ y, A.d y = x.val from h)
  exact ⟨A.projG (i+1) y,Subtype.ext (Subtype.ext (by
    change A.d (A.p (i+1) y) = x.val
    rw [ds,hy]; exact cyc_at _) )⟩

def cycKer (A : Ch K) (i) : A.cycles (i+1) ≃ₗ[K] LinearMap.ker (A.diffTo i) where
  toFun x := ⟨⟨x.val,mem_G.mpr (cyc_at x)⟩,LinearMap.mem_ker.mpr
    (Subtype.ext (Subtype.ext (cyc_d x)))⟩
  invFun x := ⟨x.val.val,mem_cycles.mpr ⟨mem_G.mp x.val.property,
    congrArg (fun v : A.bdy i => v.val.val) (LinearMap.mem_ker.mp x.property)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma size_step (A : Ch K) (i) :
    A.size (i+1) = finrank K (A.bdy i) + finrank K (A.cycles (i+1)) := by
  rw [(cycKer A i).finrank_eq,←(LinearMap.quotKerEquivOfSurjective _
    (A.diffTo_surj i)).finrank_eq,Submodule.finrank_quotient_add_finrank]
  rfl

lemma size_first (A : Ch K) :
    A.size 0 = finrank K (A.H 0) + finrank K (A.bdy 0) := by
  rw [Submodule.finrank_quotient_add_finrank]
  have e : A.G 0 = A.cycles 0 := by
    ext x
    rw [mem_G,mem_cycles]
    exact ⟨fun h => ⟨h,h.d_zero⟩,And.left⟩
  rw [size,e]

def boundaries (A : Ch K) := fun i => finrank K (A.bdy i)

lemma boundaries_high (A : Ch K) (i : ℕ) (hi : A.top < i) : A.boundaries i = 0 := by
  have e := A.size_step i
  rw [size_high _ (by omega)] at e
  unfold boundaries
  omega

lemma Concentrated.step (h : A.Concentrated) (i) :
    A.size (i+1) = A.boundaries i + A.boundaries (i+1) := by
  have e := (A.bdy (i+1)).finrank_quotient_add_finrank
  have := h i
  rw [show finrank K (A.H (i+1)) = 0 from finrank_zero_of_subsingleton,zero_add] at e
  rw [size_step,←e];rfl

variable [IsLocalRing R]
lemma Base.shape (a : Base σ X A) (h : A.Concentrated) :
    ∃ Y : Ch R, Y.Acyclic ∧ X.Same (duo (trivial R (finrank K (A.H 0))) Y) := by
  obtain ⟨F,hF⟩ := realize_size R A.top A.boundaries A.boundaries_high
  refine ⟨(Map.id F).cone,Map.cone_of_id F,Same.of_sizes ?_⟩
  rintro (_|i)
  · rw [←a.size,duo_size,trivial_size,ite_eq_left rfl,Map.cone_size,hF,up_size_zero,add_zero,
      size_first];rfl
  rw [←a.size,duo_size,trivial_size,ite_eq_right (by omega),zero_add,Map.cone_size,up_size,
    hF,hF,h.step,add_comm]

lemma Base.balanced (a : Base σ X A) (h : A.Acyclic) : X.Balanced := by
  obtain ⟨F,hF⟩ := realize_size R A.top A.boundaries A.boundaries_high
  refine ⟨(Map.id F).cone,Same.of_sizes ?_,Map.cone_of_id F⟩
  rintro (_|i)
  · have := h 0
    rw [←a.size,Map.cone_size,hF,up_size_zero,add_zero,size_first,
      finrank_zero_of_subsingleton,zero_add];rfl
  rw [←a.size,Map.cone_size,up_size,hF,hF,Concentrated.step (A:=A) (fun i => h _),add_comm]

lemma On.balanced [IsDomain R] {I : Ideal R} (h : X.On I) (hi : I ≠ ⊥) :
    X.Balanced := by
  let a := Base.canonical (algebraMap R (FractionRing R)) X
  apply a.balanced
  refine h _ _ a fun e => hi (le_bot_iff.mp ?_)
  intro x hx
  exact (IsFractionRing.injective R (FractionRing R)) ((RingHom.mem_ker.mp (e hx)).trans
    (map_zero _).symm)

end Serre.Ch
end
end

section
open Function Polynomial
noncomputable section
universe u
namespace Serre.Ch
open DK
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {X Y Z : Ch R} {A B : Ch S} {I : Ideal R}

lemma cone_family {f : X.V →ₗ[R] Y.V} (h : X.Map Y f) (hx : X.On I) (hy : Y.On I) :
    Nonempty (Family I (Map.zero X Y).cone h.cone) := by
  let a := Base.canonical (C : R →+* polys R) X
  let b := Base.canonical (C : R →+* polys R) Y
  obtain ⟨a₀,ha₀⟩ := a.eval 0
  obtain ⟨b₀,hb₀⟩ := b.eval 0
  obtain ⟨a₁,ha₁⟩ := a.eval 1
  obtain ⟨b₁,hb₁⟩ := b.eval 1
  let g := (a.map b h).smul Polynomial.X
  refine ⟨⟨_,On.cone (On.base hx a) (On.base hy b) g,
    a₀.cone b₀ g (Map.zero _ _) ?_,a₁.cone b₁ g h ?_⟩⟩
  · intro x
    rw [LinearMap.smul_apply,map_smulₛₗ,show atVal (0:R) Polynomial.X = 0 by simp [atVal],
      zero_smul,LinearMap.zero_apply]
  intro x
  rw [LinearMap.smul_apply,map_smulₛₗ,show atVal (1:R) Polynomial.X = 1 by simp [atVal],one_smul]
  have he : f.comp a₁.f = b₁.f.comp (a.lin b f) := a.free.ext_sem (by
    intro y;rw [LinearMap.comp_apply,LinearMap.comp_apply,ha₁,a.apply,hb₁])
  exact LinearMap.congr_fun he _

lemma Index.power_cone_sum (v : Index I) {f : X.V →ₗ[R] Y.V} (h : X.Map Y f)
    (hx : X.On I) (hy : Y.On I) (b : X.Balanced) (r) (hr : 0 < r) :
    v.val (lam h.cone r) = v.val (lam Y r) + v.val (lam X.up r) := by
  obtain ⟨D⟩ := cone_family h hx hy
  rw [←v.move (D.exterior r hr),v.iso ((cone_zero _ _).exterior _)]
  exact v.direct_power hy hx.up b.up r hr

lemma Index.power_up (v : Index I) (h : X.On I) (b : X.Balanced) (r) (hr : 0 < r) :
    v.val (lam X.up r) = -v.val (lam X r) := by
  have e := v.power_cone_sum (Map.id X) h h b r hr
  rw [v.zero (acyclic_lam _ hr (Map.cone_of_id _))] at e
  linarith

lemma Index.power_cone (v : Index I) {f : X.V →ₗ[R] Y.V} (h : X.Map Y f)
    (hx : X.On I) (hy : Y.On I) (b : X.Balanced) (r) (hr : 0 < r) :
    v.val (lam h.cone r) = v.val (lam Y r) - v.val (lam X r) := by
  rw [v.power_cone_sum h hx hy b r hr,v.power_up hx b r hr,sub_eq_add_neg]

lemma slide (X : Ch R) (s t : R) :
    (X.cut t).Map (X.cut (s*t))
      ((s • LinearMap.id (R:=R) (M:=X.V)).prodMap (LinearMap.id (R:=R) (M:=X.V))) where
  deg := ((X.mult s).prod (Map.id X.up)).deg
  comm := by
    rintro ⟨x,y⟩
    change (X.d (s • x) + (s*t) • y,-X.d y) = (s • (X.d x + t • y),-X.d y)
    rw [map_smul,smul_add,smul_smul]

abbrev slidePower (X : Ch R) (s t : R) (r) := (map_lam r (slide X s t)).cone

def Base.slidePower (a : Base σ X A) (s t : R) (r) :
    Base σ (Ch.slidePower X s t r) (Ch.slidePower A (σ s) (σ t) r) := by
  let b : Base σ (X.cut (s*t)) (A.cut (σ s * σ t)) :=
    a.cone a (X.mult (s*t)) (A.mult _) (by
      intro; simp only [LinearMap.smul_apply,LinearMap.id_apply,map_smulₛₗ,map_mul])
  exact (a.cut t).lamCone b (slide X s t) (slide A _ _)
    (fun x => Prod.ext (map_smulₛₗ a.f _ _).symm rfl) _

set_option maxHeartbeats 1200000 in
lemma slide_on {s : R} (h : (X.cut s).On I) (t : R) (r) (hr : 0 < r) :
    (slidePower X s t r).On I := by
  intro K _ σ A a hi
  let b := Base.canonical σ X
  let D := Base.expand σ X
  apply ((b.slidePower s t r).iso a).acyclic
  by_cases hs : σ s = 0
  · have hb := h _ _ (b.cut s) hi
    rw [hs] at hb
    have hd := acyclic_of_cut_zero _ hb
    have he (x : K) := acyclic_lam r hr ((D.mult x).cone_seq.acyclic hd hd.up)
    exact (map_lam r (slide D _ _)).cone_seq.acyclic (he _) (he _).up
  exact (slide D (σ s) (σ t)).e_bij (Bijective.prodMap
    (show Bijective (fun x : D.V => σ s • x) from (isUnit_iff_ne_zero.mpr hs).smul_bijective)
    (bijective_id (α:=D.V))) r

lemma slide_family {s : R} (h : (X.cut s).On I) (r) (hr : 0 < r) :
    Nonempty (Family I (slidePower X s 0 r) (slidePower X s 1 r)) := by
  let a := Base.canonical (C : R →+* polys R) X
  obtain ⟨a₀,_⟩ := a.eval 0
  obtain ⟨a₁,_⟩ := a.eval 1
  have e₀ := a₀.slidePower (C s) Polynomial.X r
  have e₁ := a₁.slidePower (C s) Polynomial.X r
  simp only [atVal,coe_evalRingHom,eval_C,eval_X] at e₀ e₁
  exact ⟨⟨_,slide_on (On.base h (a.cut s)) Polynomial.X r hr,e₀,e₁⟩⟩

def cut_zero_iso (X : Ch R) : (X.cut 0).Iso (duo X X.up) :=
  ⟨LinearEquiv.refl _ _,⟨fun _ _ h => h,fun x => Prod.ext
    (show X.d x.1 = X.d x.1 + (0:R) • x.2 by simp) rfl⟩⟩

lemma Index.power_cut (v : Index I) {s : R} (h : (X.cut s).On I) (b : X.Balanced)
    (r) (hr : 0 < r) :
    v.val (lam (X.cut s) r) = r * v.val ((lam X r).cut s) := by
  obtain ⟨F⟩ := slide_family h r hr
  have hw := v.move F
  have h1 : (X.cut 1).Acyclic := cut_acyclic _ isUnit_one
  have hs : (X.cut (s*1)).On I := by rw [mul_one];exact h
  have e := v.cone_val (map_lam r (slide X s 1)) ((acyclic_lam _ hr h1).on I) (hs.exterior r hr)
  rw [v.zero (acyclic_lam _ hr h1),sub_zero] at e
  have e' := hw.trans e
  rw [mul_one] at e'
  let l : (X.cut (s*0)).Iso (duo X X.up) :=
    ⟨LinearEquiv.refl _ _,⟨fun _ _ h => h,fun x => Prod.ext
      (show X.d x.1 = X.d x.1 + (s*0) • x.2 by simp) rfl⟩⟩
  obtain ⟨p⟩ := (slide X s 0).exterior_congr ((X.mult s).prod (Map.id X.up))
    (cut_zero_iso X) l (fun _ => rfl) r
  exact e'.symm.trans ((v.iso p).trans (v.diag_val h b.up r hr))

end Serre.Ch
end
end

section
open Function Module Finsupp
noncomputable section
universe u
namespace Serre.Ch
open DK
variable {R : Type u} [CommRing R] {X : Ch R} {M : Type u} [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Projective R M]

lemma DK.one_lam_zero (r : ℕ) [Subsingleton (⋀[R]^r M)] (z : (lam (one R M) r).V) :
    z = 0 := by
  apply inc_inj
  rw [map_zero]
  refine gen_ind (one R M) r (fun t => t = 0) rfl (by intros; simp_all) (by intros; simp_all) ?_ z
  intro n s x h he
  by_cases hn : n = 0
  · subst n
    have e (i) : s i = ∅ := by
      have hb := cover_bound r he i
      simpa [seg] using hb
    have hs := funext e
    let a : M →ₗ[R] D (one R M) := Finsupp.lsingle ∅
    have eq : w (one R M) r s x = exteriorPower.map r a (exteriorPower.ιMulti R r x) := by
      rw [exteriorPower.map_apply_ιMulti,hs];rfl
    rw [eq,Subsingleton.elim (exteriorPower.ιMulti R r x) 0,map_zero]
  have hm : n ∈ cover r s := by rw [he,seg_mem];omega
  obtain ⟨i,hi⟩ := (cover_mem r s n).mp hm
  exact w_zero _ _ _ _ i ((h i).2.high (Finset.card_pos.mpr ⟨_,hi⟩))

lemma DK.lam_one_acyclic (r : ℕ) [Subsingleton (⋀[R]^r M)] :
    (lam (one R M) r).Acyclic := by
  intro n
  refine (H_subsingleton_iff _ _).mpr fun x _ _ => ⟨0,?_⟩
  rw [map_zero,one_lam_zero r x]

lemma Resolves.high_lam (a : X.Resolves M) (r : ℕ) [Subsingleton (⋀[R]^r M)] :
    (lam X r).Acyclic := by
  let f := a.e.toLinearMap.comp X.eta
  have hf := into_one a.e.toLinearMap
  have fs : Surjective f := a.e.surjective.comp X.eta_surj
  obtain ⟨g,hg⟩ := Module.projective_lifting_property f (LinearMap.id (R:=R) (M:=M)) fs
  let l := (X.p 0).comp g
  have hl : (one R M).Map X l := by
    constructor
    · rintro (_|n) x h
      · exact X.at_p _ _
      have : x = 0 := (show 0 = x from h).symm
      rw [this,map_zero];exact X.at_zero _
    intro x
    rw [LinearMap.comp_apply,dz,one_d,map_zero]
  have e (x) : f (l x) = x := by
    change a.e (X.eta (X.p 0 (g x))) = x
    rw [eta_proj]
    exact LinearMap.congr_fun hg x
  have ht : X.Null X (LinearMap.id - l.comp f) := by
    apply ((Map.id X).sub (hl.comp hf)).null_of_zero a.clean
    intro x
    obtain ⟨y,rfl⟩ := X.eta_surj x
    rw [Map.onH_eta]
    apply a.e.injective
    change f (y - l (f y)) = _
    rw [map_sub,e,sub_self,map_zero]
  have hq := hf.e_retract hl e ht r
  intro n
  have := DK.lam_one_acyclic (M:=M) (R:=R) r n
  exact ((map_lam _ hf).bij_of_cone hq n).1.subsingleton

lemma Resolves.large [Nontrivial R] [Free R M] (a : X.Resolves M) {r : ℕ}
    (h : finrank R M < r) : (lam X r).Acyclic := by
  let b := Module.finBasis R M
  have : Subsingleton (⋀[R]^r M) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R:=R) b b.span_eq _ (by simpa)
  exact a.high_lam r

lemma Concentrated.high {K : Type u} [Field K] {A : Ch K} (h : A.Concentrated) {r}
    (e : finrank K (A.H 0) < r) : (lam A r).Acyclic :=
  Resolves.large (X:=A) ⟨h,LinearEquiv.refl _ _⟩ e

end Serre.Ch
end
end

section
open Function Finset exteriorPower
noncomputable section
universe u
namespace Serre.Ch.DK
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (r : ℕ) (i : M →ₗ[R] N) (e : N)

def wedgeIn : (⋀[R]^r M) →ₗ[R] (⋀[R]^(r+1) N) :=
  alternatingMapLinearEquiv (((ιMulti R (r+1)).curryLeft e).compLinearMap i)

lemma wedgeIn_apply (x) :
    wedgeIn r i e (ιMulti R r x) = ιMulti R (r+1) (Matrix.vecCons e (i ∘ x)) := by
  rw [wedgeIn,alternatingMapLinearEquiv_apply_ιMulti];rfl

def wedgeOut (p : N →ₗ[R] M) (q : N →ₗ[R] R) :
    (⋀[R]^(r+1) N) →ₗ[R] (⋀[R]^r M) :=
  alternatingMapLinearEquiv (AlternatingMap.alternatizeUncurryFin
    (q.smulRight ((ιMulti R r).compLinearMap p)))

lemma wedgeOut_in (p : N →ₗ[R] M) (q : N →ₗ[R] R) (pi : ∀ x, p (i x) = x)
    (qi : ∀ x, q (i x) = 0) (qe : q e = 1) (x) :
    wedgeOut r p q (wedgeIn r i e x) = x := by
  refine Spread.span_ext (ιMulti_span R r M) ((wedgeOut r p q).comp (wedgeIn r i e)) LinearMap.id ?_ x
  rintro _ ⟨v,rfl⟩
  rw [LinearMap.comp_apply,wedgeIn_apply,wedgeOut,alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Function.comp_apply,LinearMap.smulRight_apply,qe,qi,zero_smul,AlternatingMap.zero_apply,
    smul_zero,sum_const_zero,add_zero,Fin.removeNth_zero,LinearMap.id_apply]
  change ιMulti R r (p ∘ Fin.tail (Matrix.vecCons e (i ∘ v))) = _
  congr 1
  funext j
  exact pi (v j)

lemma wedgeOut_kill (p : N →ₗ[R] M) (q : N →ₗ[R] R) (qi : ∀ x, q (i x) = 0) (x) :
    wedgeOut r p q (exteriorPower.map (r+1) i x) = 0 := by
  refine Spread.span_ext (ιMulti_span R (r+1) M) ((wedgeOut r p q).comp (exteriorPower.map (r+1) i))
    0 ?_ x
  rintro _ ⟨v,rfl⟩
  rw [LinearMap.comp_apply,map_apply_ιMulti,wedgeOut,alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply]
  simp only [Function.comp_apply,LinearMap.smulRight_apply,qi,zero_smul,AlternatingMap.zero_apply,
    smul_zero,sum_const_zero,LinearMap.zero_apply]

lemma wedge_mem (B : Submodule R (⋀[R]^(r+1) N))
    (hi : ∀ x, exteriorPower.map (r+1) i x ∈ B) (he : ∀ x, wedgeIn r i e x ∈ B)
    (x : Fin (r+1) → M) (c : Fin (r+1) → R) :
    ιMulti R (r+1) (fun j => i (x j) + c j • e) ∈ B := by
  rw [show (fun j => i (x j) + c j • e) = (i ∘ x) + (fun j => c j • e) from rfl,
    AlternatingMap.map_add_univ]
  apply B.sum_mem
  intro s _
  let v := s.piecewise (i ∘ x) (fun _ => e)
  let a := s.piecewise (fun _ => (1:R)) c
  have eq : s.piecewise (i ∘ x) (fun j => c j • e) = fun j => a j • v j := by
    funext j
    by_cases h : j ∈ s <;> simp [a,v,h]
  rw [eq,AlternatingMap.map_smul_univ]
  apply B.smul_mem
  by_cases h : ∀ j, j ∈ s
  · have eq : v = i ∘ x := funext fun j => piecewise_eq_of_mem _ _ _ (h j)
    rw [eq,←map_apply_ιMulti]
    exact hi _
  push Not at h
  obtain ⟨j,hj⟩ := h
  have vj : v j = e := piecewise_eq_of_notMem _ _ _ hj
  by_cases ht : ∀ k, k ≠ j → k ∈ s
  · have hv : j.removeNth v = i ∘ j.removeNth x := by
      funext k
      change v (j.succAbove k) = i (x (j.succAbove k))
      exact piecewise_eq_of_mem _ _ _ (ht _ (Fin.succAbove_ne _ _))
    have hw := (ιMulti R (r+1)).map_insertNth j (v j) (j.removeNth v)
    rw [Fin.insertNth_self_removeNth,vj,hv,←wedgeIn_apply] at hw
    rw [hw]
    exact B.smul_mem _ (he _)
  push Not at ht
  obtain ⟨k,hk,hm⟩ := ht
  have vk : v k = e := piecewise_eq_of_notMem _ _ _ hm
  rw [(ιMulti R (r+1)).map_eq_zero_of_eq v (vk.trans vj.symm) hk]
  exact B.zero_mem

end Serre.Ch.DK
end
end

section
open Function Finset Finsupp exteriorPower
noncomputable section
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] (r : ℕ) (X : Ch R)

lemma wedge_commute {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (i : M →ₗ[R] N) (e : N) (p : Module.End R M) (q : Module.End R N)
    (h : ∀ x, q (i x) = i (p x)) (he : q e = e) (x) :
    exteriorPower.map (r+1) q (wedgeIn r i e x) = wedgeIn r i e (exteriorPower.map r p x) := by
  refine Spread.span_ext (ιMulti_span R r M)
    ((exteriorPower.map (r+1) q).comp (wedgeIn r i e))
    ((wedgeIn r i e).comp (exteriorPower.map r p)) ?_ x
  rintro _ ⟨y,rfl⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,wedgeIn_apply,map_apply_ιMulti,
    map_apply_ιMulti,wedgeIn_apply]
  congr 1;funext j
  cases j using Fin.cases
  · exact he
  · exact h _

abbrev plusOne := duo X (one R R)
abbrev leftD : D X →ₗ[R] D (plusOne X) := extD (LinearMap.inl _ _ _)
def origin : D (plusOne X) := single ∅ (0,1)
def addLine := wedgeIn r (leftD X) (origin X)
def coord : D (plusOne X) →ₗ[R] R := (LinearMap.snd R X.V R).comp (Finsupp.lapply ∅)
def dropLine := wedgeOut r (extD (LinearMap.fst R X.V (one R R).V)) (coord X)

lemma coord_left (x) : coord X (leftD X x) = 0 := by
  change (mapRange (LinearMap.inl R X.V R) (map_zero (LinearMap.inl R X.V R)) x ∅).2 = 0
  rw [mapRange_apply];rfl
lemma coord_origin : coord X (origin X) = 1 := by
  change (single (∅ : Word) ((0:X.V),(1:R)) ∅).2 = 1
  rw [single_eq_same]
lemma drop_add (x) : dropLine r X (addLine r X x) = x := by
  refine wedgeOut_in _ _ _ _ _ ?_ (coord_left X) (coord_origin X) x
  intro y
  ext s
  simp [leftD,extD]
lemma drop_left (x) :
    dropLine r X (extW (r+1) (X:=X) (Y:=plusOne X) (LinearMap.inl _ _ _) x) = 0 :=
  wedgeOut_kill _ (leftD X) _ _ (coord_left X) x

lemma addLine_w (s x) : addLine r X (w X r s x) =
    w (plusOne X) (r+1) (Matrix.vecCons ∅ s) (Matrix.vecCons (0,1)
      (fun j => (x j,0))) := by
  rw [addLine,w,w,wedgeIn_apply]
  congr 1;funext j
  cases j using Fin.cases
  · rfl
  · exact extD_w _ _ _

lemma cover_cons (s : Fin r → Word) :
    cover (r+1) (Matrix.vecCons ∅ s) = cover r s := by
  ext a
  simp [cover_mem,Fin.exists_fin_succ]

lemma add_clean (z) : clean (plusOne X) (r+1) (addLine r X z) = addLine r X (clean X r z) := by
  refine wedge_commute r (leftD X) (origin X) (raw X) (raw (plusOne X)) ?_ ?_ z
  · intro x
    refine Finsupp.induction_linear (motive:=fun t => raw (plusOne X) (leftD X t) =
      leftD X (raw X t)) x (by simp) (by intros; simp_all only [map_add]) ?_
    intro s y
    rw [leftD,extD_w,raw,raw,lsum_single,lsum_single,LinearMap.comp_apply,LinearMap.comp_apply,
      lsingle_apply,lsingle_apply,extD_w,reg,reg]
    split
    · simp only [LinearMap.zero_apply,map_zero,single_zero]
    · exact congrArg _ ((inl X (one R R)).p _ _)
  · apply raw_single (notMem_empty _)
    exact duo_at.mpr ⟨X.at_zero _,one_at _ _ _⟩

lemma add_pr (n z) :
    pr (plusOne X) (r+1) n (addLine r X z) = addLine r X (pr X r n z) := by
  refine wind X r (fun t => pr (plusOne X) (r+1) n (addLine r X t) =
    addLine r X (pr X r n t)) (by simp)
    (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smul]) ?_ z
  intro s x
  rw [addLine_w,pr_w,cover_cons,pr_w]
  split <;> simp only [addLine_w,map_zero]

lemma add_P (n z) :
    P (plusOne X) (r+1) n (addLine r X z) = addLine r X (P X r n z) := by
  rw [P,P,LinearMap.comp_apply,LinearMap.comp_apply,add_clean,add_pr]

lemma add_bd (n z) :
    bd (plusOne X) (r+1) n (addLine r X z) = addLine r X (bd X r n z) := by
  simp only [bd,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  refine wedge_commute r (leftD X) (origin X) (face X j) (face (plusOne X) j) ?_ ?_ z
  · exact fun _ => LinearMap.congr_fun (extD_act (inl X (one R R)) _).symm _
  rw [origin,act_single];simp [im]

lemma add_big (z) :
    big (plusOne X) (r+1) (addLine r X z) = addLine r X (big X r z) := by
  let n := max (r*X.top) ((r+1)*(plusOne X).top)
  rw [Base.big_eq _ _ n (le_max_right _ _),Base.big_eq _ _ n (le_max_left _ _),map_sum]
  exact sum_congr rfl fun _ _ => add_P _ _ _ _

def raise : (lam X r).V →ₗ[R] (lam (plusOne X) (r+1)).V :=
  (tot _ _).comp ((addLine r X).comp (inc X r))

lemma inc_raise (z) : inc _ _ (raise r X z) = addLine r X (inc X r z) := by
  rw [raise,LinearMap.comp_apply,LinearMap.comp_apply,inc_tot,add_big]
  exact congrArg _ ((pieces X r).fixed z)

lemma map_raise : (lam X r).Map (lam (plusOne X) (r+1)) (raise r X) := by
  have hg (i z) (h : (lam X r).At i z) : (lam (plusOne X) (r+1)).At i (raise r X z) := by
    rw [at_eq,inc_raise,add_P,(at_eq _ _).mp h]
  refine ⟨hg,fun x => ?_⟩
  refine (lam X r).induction (fun t => (lam (plusOne X) (r+1)).d (raise r X t) =
    raise r X ((lam X r).d t)) (by simp) (by intros; simp_all only [map_add]) ?_ x
  intro i y hy
  apply inc_inj
  rw [inc_d _ _ (hg _ _ hy),inc_raise,inc_raise,inc_d _ _ hy,add_bd]

end Serre.Ch.DK
end
end

section
open Function Finset Finsupp
noncomputable section
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] {X Y : Ch R} (r : ℕ)

lemma ext_full {f : X.V →ₗ[R] Y.V} (h : X.Map Y f) (n z) :
    P Y r n (extW r f z) = extW r f (P X r n z) := by
  refine wind X r (fun t => P Y r n (extW r f t) = extW r f (P X r n t)) (by simp)
    (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smul]) ?_ z
  intro s x
  simp only [P,LinearMap.comp_apply,extW_w,clean_w,pr_w]
  split
  · rw [extW_w]
    congr 1;funext i
    simp only [reg,Function.comp_apply]
    split <;> simp only [LinearMap.zero_apply,map_zero,h.p]
  · rw [map_zero]

lemma tot_ext {f : X.V →ₗ[R] Y.V} (h : X.Map Y f) (z) :
    tot Y r (extW r f z) = emap r f (tot X r z) := by
  apply inc_inj
  rw [inc_emap _ (grade h),inc_tot,inc_tot]
  let n := max (r*X.top) (r*Y.top)
  rw [Base.big_eq _ _ n (le_max_right _ _),Base.big_eq _ _ n (le_max_left _ _),map_sum]
  exact sum_congr rfl fun _ _ => ext_full _ h _ _

variable (X : Ch R)
abbrev inclLam := emap (r+1) (X:=X) (Y:=plusOne X) (LinearMap.inl _ _ _)
lemma inclLam_inj : Injective (inclLam r X) := by
  let p := emap (r+1) (X:=plusOne X) (Y:=X) (LinearMap.fst _ _ _)
  suffices LeftInverse p (inclLam r X) from this.injective
  intro x
  unfold p inclLam
  rw [emap_comp _ (grade (inl _ _)) (grade (fst _ _))]
  exact emap_id _ x

def joinLam := (inclLam r X).coprod (raise r X)
lemma join_map : (duo (lam X (r+1)) (lam X r)).Map (lam (plusOne X) (r+1)) (joinLam r X) :=
  ((map_lam _ (inl X (one R R))).comp (fst _ _)).add
    ((map_raise r X).comp (snd _ _))

lemma join_injective : Injective (joinLam r X) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x,y⟩ h
  change inclLam r X x + raise r X y = 0 at h
  have he := congrArg (fun z => dropLine r X (inc _ _ z)) h
  change dropLine r X (inc (plusOne X) (r+1) (inclLam r X x + raise r X y)) =
    dropLine r X (inc (plusOne X) (r+1) 0) at he
  rw [map_zero,map_zero,map_add,inc_raise,inclLam,inc_emap _ (grade (inl X (one R R))),
    map_add,drop_left,drop_add,zero_add] at he
  have hy := inc_inj X r (he.trans (map_zero _).symm)
  rw [hy,map_zero,add_zero] at h
  exact Prod.ext (inclLam_inj r X (h.trans (map_zero _).symm)) hy

lemma split_vertex (s : Word) (x : X.V × R) (hx : (plusOne X).At s.card x) :
    single s x = leftD X (single s x.1) + x.2 • origin X := by
  rw [leftD,extD_w,origin,Finsupp.smul_single]
  by_cases h : s = ∅
  · subst s
    rw [←Finsupp.single_add]
    congr 1
    change x = (x.1,0) + (x.2 • (0:X.V), x.2 * 1)
    simp
  have he := (duo_at.mp hx).2
  rw [he.high (show 0 < s.card from Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)),
    zero_smul,single_zero,add_zero,LinearMap.inl_apply]
  exact congrArg _ (Prod.ext rfl (he.high (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))))

lemma join_surj : Surjective (joinLam r X) := by
  intro z
  let B := (LinearMap.range (joinLam r X)).comap (tot (plusOne X) (r+1))
  suffices inc _ _ z ∈ B by
    change tot _ _ (inc _ _ z) ∈ LinearMap.range (joinLam r X) at this
    rwa [tot_inc] at this
  refine gen_ind (plusOne X) (r+1) (fun t => t ∈ B) B.zero_mem
    (fun _ _ => B.add_mem) (fun a _ => B.smul_mem a) ?_ z
  intro n s x h _
  unfold w
  rw [show (fun j => single (s j) (x j)) =
    (fun j => leftD X (single (s j) (x j).1) + (x j).2 • origin X) from
    funext fun j => split_vertex X _ _ (h j).2]
  refine wedge_mem r (leftD X) (origin X) B ?_ ?_ (fun j => single (s j) (x j).1)
    (fun j => (x j).2)
  · intro t
    refine ⟨(tot _ _ t,0),?_⟩
    change inclLam r X _ + raise r X 0 = tot _ _ _
    rw [map_zero,add_zero]
    exact (tot_ext _ (inl X (one R R)) _).symm
  intro t
  refine ⟨(0,tot _ _ t),?_⟩
  change inclLam r X 0 + raise r X _ = tot _ _ _
  rw [map_zero,zero_add]
  apply inc_inj
  rw [inc_raise,LinearMap.snd_apply,inc_tot,inc_tot]
  exact (add_big _ _ _).symm

def splitScalar : (duo (lam X (r+1)) (lam X r)).Iso (lam (plusOne X) (r+1)) :=
  ⟨LinearEquiv.ofBijective _ ⟨join_injective r X,join_surj r X⟩,join_map _ _⟩

end Serre.Ch.DK
end
end

section
open Function Finset Finsupp
noncomputable section
universe u
namespace Serre.Ch.DK
variable {R : Type u} [CommRing R] (X : Ch R)

def unitW (n : ℕ) : X.V →ₗ[R] W X 1 :=
  (exteriorPower.oneEquiv R (D X)).symm.toLinearMap.comp (lsingle (seg n))

def evaluate : W X 1 →ₗ[R] X.V :=
  (lsum R (fun _ => LinearMap.id)).comp (exteriorPower.oneEquiv R (D X)).toLinearMap

lemma eval_unit (n x) : evaluate X (unitW X n x) = x := by
  rw [evaluate,unitW,LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,lsingle_apply,lsum_single];rfl

lemma unit_w (n x) : unitW X n x = w X 1 (fun _ => seg n) (fun _ => x) := by
  apply (exteriorPower.oneEquiv R (D X)).injective
  rw [w,exteriorPower.oneEquiv_ιMulti,unitW,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply];rfl

lemma unit_P {n x} (h : X.At n x) : P X 1 n (unitW X n x) = unitW X n x := by
  have ha : allowed X 1 (fun _ => seg n) (fun _ => x) :=
    fun _ => ⟨by simp [seg_mem],by rw [seg_card];exact h⟩
  rw [unit_w,P_w X _ _ ha,ite_eq_left (by ext a;simp [cover_mem])]

lemma unit_mem {n x} (h : (lam X 1).At n x) :
    X.At n (evaluate X (inc _ _ x)) ∧ unitW X n (evaluate X (inc _ _ x)) = inc _ _ x := by
  refine lamind X 1 (fun t => X.At n (evaluate X t) ∧ unitW X n (evaluate X t) = t)
    (by rw [map_zero,map_zero];exact ⟨X.at_zero _,rfl⟩)
    (fun x y hx hy => by rw [map_add,map_add,hx.2,hy.2];exact ⟨hx.1.add hy.1,rfl⟩)
    (fun a x hx => by rw [map_smul,map_smul,hx.2]; exact ⟨hx.1.smul _,rfl⟩) h ?_
  intro s y hs he
  have e : s 0 = seg n := by
    rw [←he]; ext a;rw [cover_mem];exact ⟨fun h => ⟨0,h⟩,by
      rintro ⟨i,hi⟩;rwa [Subsingleton.elim i 0] at hi⟩
  have hw : w X 1 s y = unitW X n (y 0) := by
    rw [unit_w,show s = (fun _ => seg n) from funext fun i => (congrArg s
      (Subsingleton.elim i 0)).trans e]
    exact congrArg _ (funext fun i => congrArg y (Subsingleton.elim i 0))
  have hv := (hs 0).2
  rw [e,seg_card] at hv
  rw [hw,eval_unit]
  exact ⟨hv,rfl⟩

lemma fw_unit (n i) (hi : i ≤ n) (x) :
    fw X 1 i (unitW X (n+1) x) = if i=0 then unitW X n (X.d x) else 0 := by
  have e := down_seg (show i < n+1 by omega)
  rw [Nat.add_sub_cancel] at e
  apply (exteriorPower.oneEquiv R (D X)).injective
  rw [unit_w,fw,aw,w,exteriorPower.map_apply_ιMulti,exteriorPower.oneEquiv_ιMulti,
    Function.comp_apply,act_single,e,seg_card]
  split
  · next h =>
    have h0 : 0 ∈ (seg (n+1)).image (down i) := by
      by_contra he
      rw [im,erase_eq_of_notMem he] at e
      rw [e,seg_card] at h
      omega
    obtain ⟨a,ha,hd⟩ := mem_image.mp h0
    rw [seg_mem] at ha
    have : i=0 := by unfold down at hd;split at hd <;> omega
    rw [ite_eq_left this,ite_eq_left h0,unit_w,w,exteriorPower.oneEquiv_ιMulti]
  · next h =>
    rw [ite_eq_right ?_,map_zero]
    intro h0
    subst i
    have he : 0 ∈ (seg (n+1)).image (down 0) := mem_image.mpr
      ⟨1,(seg_mem _ _).mpr ⟨le_rfl,by omega⟩,rfl⟩
    have hc := card_erase_add_one he
    unfold im at e
    rw [e,seg_card] at hc
    exact h hc.symm

lemma bd_unit {n x} (hx : X.At n x) :
    evaluate X (bd X 1 n (unitW X n x)) = X.d x := by
  cases n with
  | zero => simp [bd,hx.d_zero]
  | succ n =>
    rw [bd,LinearMap.sum_apply,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · rw [LinearMap.smul_apply,pow_zero,one_smul,fw_unit _ _ _ (by omega),
        ite_eq_left rfl,eval_unit]
    intro i hi h
    rw [LinearMap.smul_apply,fw_unit _ _ _ (Nat.le_of_lt_succ (mem_range.mp hi)),
      ite_eq_right h,smul_zero]

def firstLam : (lam X 1).V →ₗ[R] X.V := (evaluate X).comp (inc _ _)

lemma first_map : (lam X 1).Map X (firstLam X) := by
  refine ⟨fun i z hz => (unit_mem X hz).1,?_⟩
  intro z
  refine (lam X 1).induction (fun t => X.d (firstLam X t) = firstLam X ((lam X 1).d t))
    (by simp) (by intros;simp_all only [map_add]) ?_ z
  intro n x hx
  obtain ⟨h,e⟩ := unit_mem X hx
  have hw := bd_unit X h
  rw [e] at hw
  rw [firstLam,LinearMap.comp_apply,LinearMap.comp_apply,inc_d _ _ hx,hw]

lemma first_bij : Bijective (firstLam X) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    rw [←(lam X 1).total z]
    refine sum_eq_zero fun n _ => ?_
    apply inc_inj
    have e := (unit_mem X ((lam X 1).at_p n z)).2
    have h : firstLam X ((lam X 1).p n z) = 0 := by rw [←(first_map X).p,hz,map_zero]
    change evaluate X (inc _ _ _) = 0 at h
    rw [←e,h,map_zero,map_zero]
  intro x
  refine X.induction (fun y => ∃ z, firstLam X z = y) ⟨0,map_zero _⟩
    (by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩;exact ⟨a+b,map_add _ _ _⟩) ?_ x
  intro i y hy
  refine ⟨tot X 1 (P X 1 i (unitW X i y)),?_⟩
  rw [firstLam,LinearMap.comp_apply,inc_tot,(pieces _ _).fix,unit_P _ hy,eval_unit]

def firstIso : (lam X 1).Iso X :=
  ⟨LinearEquiv.ofBijective _ (first_bij X),first_map X⟩

end Serre.Ch.DK
end
end

section
open Function Polynomial
noncomputable section
universe u
namespace Serre.Ch
open DK
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {X Y : Ch R} {A B : Ch S} {I : Ideal R}

abbrev column (s t : R) : R →ₗ[R] R × R :=
  (s • LinearMap.id).prod (t • LinearMap.id)

lemma column_map (s t : R) : (one R R).Map (one R (R × R)) (column s t) where
  deg := by
    rintro (_|n) x hx
    · exact one_at _ _ _
    · rw [show x = 0 from (show 0 = x from hx).symm,map_zero]
      exact at_zero _ _
  comm _ := (map_zero _).symm

abbrev pairLine (s t : R) := (column_map s t).cone
def pairBase (σ : R →+* S) (s t : R) :
    Base σ (pairLine s t) (pairLine (σ s) (σ t)) :=
  (Base.unit σ).cone (Base.single ((Spread.ring_ok σ).pairs (Spread.ring_ok σ)))
    (column_map _ _) (column_map _ _)
    (fun x => Prod.ext (map_mul σ s x).symm (map_mul σ t x).symm)

def constantIso {M N : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (e : M ≃ₗ[R] N) : (one R M).Iso (one R N) :=
  ⟨e,by
    constructor
    · rintro (_|n) x h
      · exact one_at _ _ _
      rw [show x = 0 from (show 0 = x from h).symm,map_zero]
      exact at_zero _ _
    · intro; exact (map_zero _).symm⟩

def exchange (R : Type u) [CommRing R] : ((R × R) × R) ≃ₗ[R] ((R × R) × R) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pair_zero (s : R) : (pairLine s 0).Iso (plusOne (line s)) where
  e := exchange R
  hom := by
    constructor
    · intro n x hx
      have e : (exchange R) ((pairLine s 0).p n x) = (plusOne (line s)).p n (exchange R x) := by
        cases n <;> rfl
      exact e.symm.trans (congrArg _ hx)
    rintro ⟨⟨x,y⟩,z⟩
    change ((0+s*z,-(0:R)),(0:R)) = ((0+s*z,-(0:R)),0+0*z)
    simp

def pair_swap (s t : R) : (pairLine s t).Iso (pairLine t s) :=
  (column_map s t).cone_congr (column_map t s) (Iso.refl _)
    (constantIso (LinearEquiv.prodComm _ _ _)) (fun _ => rfl)

def shear (c : R) : (R × R) ≃ₗ[R] (R × R) where
  toFun x := (x.1,x.2 - c*x.1)
  invFun x := (x.1,x.2 + c*x.1)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp [mul_add];abel
  map_smul' _ _ := by simp;ring

def pair_unit (s t : R) (u : R) (hu : u*s = 1) :
    (pairLine s t).Iso (plusOne (line s)) :=
  ((column_map s t).cone_congr (column_map s 0) (Iso.refl _)
    (constantIso (shear (t*u))) (by
      intro x
      change (s*x,t*x - t*u*(s*x)) = (s*x,0*x)
      rw [←mul_assoc,mul_assoc t u s,hu,mul_one,sub_self,zero_mul])).trans (pair_zero s)

lemma pair_acyclic {s : R} (hs : IsUnit s) (t : R) (r : ℕ) (hr : 0 < r) :
    (lam (pairLine s t) (r+1)).Acyclic := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv'.mp hs
  have ha := cut_acyclic (one R R) hs
  have e := (pair_unit s t u hu).exterior (r+1)
  exact e.symm.acyclic ((splitScalar _ _).acyclic ((duo_seq _ _).acyclic
    (acyclic_lam _ (by omega) ha) (acyclic_lam _ hr ha)))

lemma line_nonzero {S : Type u} [Field S] {s : R}
    (h : (line s).On I) (σ : R →+* S) (e : ¬I ≤ RingHom.ker σ) : σ s ≠ 0 := by
  intro hs
  have he := h σ _ ((Base.unit σ).cut s) e
  rw [hs] at he
  have ha := acyclic_of_cut_zero _ he
  have := ha 0
  have : Subsingleton S := (oneEquiv S S).toEquiv.subsingleton
  exact one_ne_zero (Subsingleton.elim (1:S) 0)

lemma pair_family {s : R} (h : (line s).On I) (r) (hr : 0 < r) :
    Nonempty (Family I (lam (pairLine s 0) (r+1)) (lam (pairLine s 1) (r+1))) := by
  have a := (pairBase (atVal 0) (C s) Polynomial.X).exterior (r+1)
  have b := (pairBase (atVal 1) (C s) Polynomial.X).exterior (r+1)
  simp only [atVal,coe_evalRingHom,eval_C,eval_X] at a b
  refine ⟨⟨_,?_,a,b⟩⟩
  intro K _ σ A c he
  have hn := line_nonzero h (σ.comp C) (mt (along_ker _ _).mpr he)
  exact (((pairBase σ _ _).exterior _).iso c).acyclic (pair_acyclic
    (isUnit_iff_ne_zero.mpr hn) _ _ hr)

lemma Index.power_line (v : Index I) {s : R} (h : (line s).On I) (n : ℕ) :
    v.val (lam (line s) (n+1)) = (-1:ℝ)^n * v.val (line s) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    exact v.iso (firstIso _)
  | succ n ih =>
    obtain ⟨F⟩ := pair_family h (n+1) (by omega)
    have e := v.move F
    have h1 : (lam (pairLine s 1) (n+1+1)).Acyclic :=
      ((pair_swap s 1).exterior _).symm.acyclic (pair_acyclic isUnit_one s _ (by omega))
    rw [v.zero h1,v.iso ((pair_zero s).exterior _),←v.iso (splitScalar _ _),
      v.duo_val (h.exterior _ (by omega)) (h.exterior _ (by omega)),ih] at e
    rw [pow_succ];linarith

end Serre.Ch
end
end

section
open Function TensorProduct
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R}

def unitR (X : Ch R) : (X.tens (one R R)).Iso X :=
  (X.flip (one R R)).trans (unitL X)

def Iso.kos {X Y : Ch R} (e : X.Iso Y) (xs : List R) : (X.kos xs).Iso (Y.kos xs) :=
  match xs with
  | [] => e
  | a :: xs => Iso.kos ((Iso.refl (line a)).tens e) xs

def kosTensor (X Y : Ch R) (xs : List R) : ((X.kos xs).tens Y).Iso ((X.tens Y).kos xs) :=
  match xs with
  | [] => Iso.refl _
  | a :: xs => (kosTensor ((line a).tens X) Y xs).trans (((line a).assoc X Y).kos xs)

def kosIso (X : Ch R) (xs : List R) : ((koszul xs).tens X).Iso (X.kos xs) :=
  (kosTensor (one R R) X xs).trans ((unitL X).kos xs)

def kosCons (a : R) (xs : List R) : ((koszul xs).tens (line a)).Iso (koszul (a::xs)) :=
  (kosIso (line a) xs).trans ((unitR (line a)).symm.kos xs)

end Serre.Ch
end
end

section
open Function Polynomial TensorProduct
noncomputable section
universe u
namespace Serre.Ch
open DK
variable {R : Type u} [CommRing R] {X Y : Ch R} {I J : Ideal R}

def lineCut (s : R) (X : Ch R) : ((line s).tens X).Iso (X.cut s) := by
  let h := ((one R R).mult s).tens (Map.id X)
  refine (((one R R).mult s).coneTens X).trans (h.cone_congr (X.mult s) (unitL X) (unitL X) ?_)
  intro x
  change TensorProduct.lid R X.V (TensorProduct.map (s • LinearMap.id) LinearMap.id x) =
    s • TensorProduct.lid R X.V x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,smul_add,hx,hy]
  | tmul a x =>
    rw [map_tmul,lid_tmul,lid_tmul,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.id_apply,smul_eq_mul,smul_smul]

lemma On.lineTens (h : X.On J) (s : R) (e : I ≤ J ⊔ Ideal.span {s}) :
    ((line s).tens X).On I := (lineCut s X).symm.on (h.cut e)

lemma On.bottom (X : Ch R) : X.On ⊥ := by
  intro _ _ _ _ _ h; exact False.elim (h bot_le)

lemma On.of_rad (h : X.On J) (e : I ≤ J.radical) : X.On I := by
  intro K _ σ D a he
  apply h _ _ a
  intro h'
  apply he
  intro x hx
  obtain ⟨n,hn⟩ := e hx
  have hw : σ (x^n) = 0 := h' hn
  rw [map_pow] at hw
  exact (isNilpotent_iff_eq_zero.mp ⟨_,hw⟩ : σ x = 0)

lemma along_rad (e : I ≤ J.radical) : along I ≤ (along J).radical := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  obtain ⟨n,hn⟩ := e hx
  exact ⟨n,by rw [←map_pow];exact Ideal.mem_map_of_mem _ hn⟩

namespace Index
variable (v : Index I)

def restrict (e : I ≤ J.radical) : Index J where
  val := v.val
  zero := v.zero
  iso := v.iso
  plus := fun h a b => v.plus h (a.of_rad e) (b.of_rad e)
  move := fun F => v.move ⟨F.obj,On.of_rad F.bound (along_rad e),F.start,F.stop⟩

def byLine (s : R) (e : I ≤ J ⊔ Ideal.span {s}) : Index J where
  val X := v.val ((line s).tens X)
  zero h := v.zero ((lineCut s _).symm.acyclic ((mult _ _).cone_seq.acyclic h h.up))
  iso l := v.iso ((Iso.refl _).tens l)
  plus h a b := v.plus (h.tens_left _) (a.lineTens s e) (b.lineTens s e)
  move := by
    intro X Y F
    have hb : along I ≤ along J ⊔ Ideal.span {C s} := by
      have hw := Ideal.map_mono (f:= (C : R →+* polys R)) e
      rwa [Ideal.map_sup,Ideal.map_span,Set.image_singleton] at hw
    have hw : (F.obj.cut (C s)).On (along I) := On.cut F.bound hb
    have a := F.start.cut (C s)
    have b := F.stop.cut (C s)
    rw [show atVal 0 (C s) = s by simp [atVal]] at a
    rw [show atVal 1 (C s) = s by simp [atVal]] at b
    rw [v.iso (lineCut s X),v.iso (lineCut s Y)]
    exact v.move ⟨_,hw,a,b⟩

lemma byList (J : Ideal R) (xs : List R) (e : I ≤ J ⊔ Ideal.ofList xs) :
    ∃ w : Index J, ∀ X, w.val X = v.val (X.kos xs) := by
  induction xs generalizing J with
  | nil =>
    rw [Ideal.ofList_nil,sup_bot_eq] at e
    exact ⟨v.restrict (e.trans Ideal.le_radical),fun _ => rfl⟩
  | cons s xs ih =>
    rw [Ideal.ofList_cons,←sup_assoc] at e
    obtain ⟨w,hw⟩ := ih _ e
    exact ⟨w.byLine s le_rfl,fun X => hw ((line s).tens X)⟩

lemma power_tens (s : R) (h : (X.cut s).On I) (b : X.Balanced) (r) (hr : 0 < r) :
    v.val (lam ((line s).tens X) r) = r * v.val ((line s).tens (lam X r)) := by
  rw [v.iso ((lineCut _ _).exterior _),v.iso (lineCut _ _),v.power_cut h b r hr]

lemma exterior_list (xs : List R) (h : X.On J) (b : X.Balanced) (e : I ≤ J ⊔ Ideal.ofList xs)
    (r) (hr : 0 < r) :
    v.val (lam (X.kos xs) r) = r^xs.length * v.val ((lam X r).kos xs) := by
  induction xs generalizing X J with
  | nil => simp [kos]
  | cons s xs ih =>
    rw [Ideal.ofList_cons,←sup_assoc] at e
    have hc : ((line s).tens X).On (J ⊔ Ideal.span {s}) := h.lineTens s le_rfl
    have hb : ((line s).tens X).Balanced := by
      obtain ⟨A,ha,ht⟩ := balanced_cut X s
      exact ⟨A,(lineCut s X).same.trans ha,ht⟩
    obtain ⟨w,hw⟩ := v.byList _ _ e
    have ht := w.power_tens s (h.cut le_rfl) b r hr
    rw [hw,hw] at ht
    rw [kos,kos,ih hc hb e,ht,List.length_cons,pow_succ,mul_assoc]

lemma exterior_koszul (s : R) (xs : List R) (e : I ≤ Ideal.ofList (s::xs)) (n : ℕ) :
    v.val (lam (koszul (s::xs)) (n+1)) =
      (-1:ℝ)^n * (n+1:ℝ)^xs.length * v.val (koszul (s::xs)) := by
  rw [Ideal.ofList_cons] at e
  obtain ⟨w,hw⟩ := v.byList _ _ e
  have h : (line s).On (Ideal.span {s}) :=
    On.cut (On.bottom (one R R)) (by simp)
  have hl := w.power_line h n
  rw [hw,hw] at hl
  have hi := (unitR (line s)).kos xs
  change v.val (lam (((line s).tens (one R R)).kos xs) (n+1)) =
    _ * _ * v.val (((line s).tens (one R R)).kos xs)
  rw [v.iso (hi.exterior _),v.iso hi,v.exterior_list xs h (balanced_cut _ _) e _ (by omega),hl]
  push_cast
  ring

end Index
end Serre.Ch
end
end

section
open Function TensorProduct IsLocalRing
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X Y Z : Ch R}
  {M N T : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup T] [Module R T]

lemma Resolves.closed (a : X.Resolves M) (h : IsFiniteLength R M) : X.Closed := by
  rintro (_|n)
  · exact a.e.symm.isFiniteLength h
  · have := a.clean n
    rw [← Module.length_ne_top_iff,Module.length_eq_zero]
    exact ENat.zero_ne_top

lemma Resolves.above (a : X.Resolves M) : X.Above 0 := by
  rintro (_|n) h
  · omega
  · exact a.clean _

lemma Resolves.lift_injection (a : X.Resolves M) (b : Y.Resolves N)
    (f : M →ₗ[R] N) (hi : Injective f) :
    ∃ (l : X.V →ₗ[R] Y.V) (h : X.Map Y l),
      (∀ x, b.e (h.onH 0 x) = f (a.e x)) ∧ ∀ n, Injective (h.onH n) := by
  obtain ⟨l,h,he⟩ := lift_class (X := X) (n := 0) (fun i hi => by omega) b.above
    (b.e.symm.toLinearMap.comp (f.comp a.e.toLinearMap))
  have eq (x : X.H 0) : b.e (h.onH 0 x) = f (a.e x) := by
    rw [he];exact b.e.apply_symm_apply _
  refine ⟨l,h,eq,?_⟩
  rintro (_|n)
  · intro x y hx
    apply a.e.injective
    apply hi
    rw [← eq,← eq,hx]
  · have := a.clean n
    exact fun _ _ _ => Subsingleton.elim _ _

lemma Resolves.quotient (a : X.Resolves M) (b : Y.Resolves N)
    (f : M →ₗ[R] N) (g : N →ₗ[R] T) (hi : Injective f) (he : Exact f g) (hs : Surjective g) :
    ∃ (l : X.V →ₗ[R] Y.V) (h : X.Map Y l), Nonempty (h.cone.Resolves T) := by
  obtain ⟨l,h,eq,hi'⟩ := a.lift_injection b f hi
  have hc : h.cone.Concentrated := fun n => h.cone_vanish hi' (by
    have := b.clean n
    exact fun _ => ⟨0,Subsingleton.elim _ _⟩)
  have hex : Exact (h.onH 0) (g.comp b.e.toLinearMap) := by
    intro x
    change g (b.e x) = 0 ↔ _
    rw [he]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := a.e.surjective y
      exact ⟨z,b.e.injective ((eq z).trans hy)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨a.e y,(eq _).symm⟩
  exact ⟨l,h,⟨hc,h.cone_zero.trans (cokerIso _ _ (hs.comp b.e.surjective) hex)⟩⟩

lemma Resolves.equivalent (a : X.Resolves M) (b : Y.Resolves M) :
    ∃ (l : X.V →ₗ[R] Y.V) (h : X.Map Y l), h.cone.Acyclic := by
  obtain ⟨l,h,eq,hi⟩ := a.lift_injection b LinearMap.id injective_id
  refine ⟨l,h,fun n => h.cone_vanish hi ?_⟩
  cases n with
  | zero =>
    intro y
    obtain ⟨x,hx⟩ := a.e.surjective (b.e y)
    exact ⟨x,b.e.injective ((eq _).trans hx)⟩
  | succ n =>
    have := b.clean n
    exact fun _ => ⟨0,Subsingleton.elim _ _⟩

end Serre.Ch
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre.Ch
open DK
variable {R : Type u} [CommRing R] {X Y Z : Ch R} {I : Ideal R}
  {M : Type u} [AddCommGroup M] [Module R M]

lemma Resolves.on (a : X.Resolves M) (h : Over I M) : X.On I := by
  apply Supported.on
  rintro (_|i)
  · exact h.of_injective a.e.toLinearMap a.e.injective
  · have := a.clean i
    unfold Over
    rw [Module.annihilator_eq_top_iff.mpr this]
    exact le_top.trans Ideal.le_radical

lemma SE.acyclic_left {f : X.V →ₗ[R] Y.V} {g : Y.V →ₗ[R] Z.V} (s : X.SE Y Z f g)
    (hy : Y.Acyclic) (hz : Z.Acyclic) : X.Acyclic := by
  intro n
  have := hy n
  have := hz (n+1)
  apply (subsingleton_iff_forall_eq 0).mpr
  intro x
  obtain ⟨z,rfl⟩ := (s.ex_left n x).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim z 0,map_zero]

lemma On.cone_left (h : X.On I) {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f)
    (k : hf.cone.On I) : Y.On I := by
  intro K _ σ A a he
  let b := Base.canonical σ X
  let c := b.map a hf
  exact c.cone_seq.acyclic_left (k _ _ (b.cone a hf c (b.apply a _)) he) (h _ _ b he).up

structure Numerical (I : Ideal R) (w : Ch R → ℝ) : Prop where
  zero : ∀ {X}, X.Acyclic → w X = 0
  up : ∀ {X}, X.On I → w X.up = -w X
  cone : ∀ {X Y : Ch R} {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f), X.On I → Y.On I →
    w hf.cone = w Y - w X

lemma Index.numerical (v : Index I) : Numerical I v.val :=
  ⟨v.zero,v.up_val,fun f => v.cone_val f⟩

namespace Numerical
variable {w z : Ch R → ℝ} (h : Numerical I w)
include h

lemma mul_sub (k : Numerical I z) (a b : ℝ) :
    Numerical I (fun X => a * w X - b * z X) := by
  constructor
  · intro X hx; rw [h.zero hx,k.zero hx,mul_zero,mul_zero,sub_zero]
  · intro X hx; rw [h.up hx,k.up hx];ring
  · intro X Y f hf hx hy;rw [h.cone hf hx hy,k.cone hf hx hy];ring

lemma invariant (a : X.Resolves M) (b : Y.Resolves M) (hm : Over I M) : w X = w Y := by
  obtain ⟨_,hf,hh⟩ := a.equivalent b
  exact (sub_eq_zero.mp ((h.cone hf (a.on hm) (b.on hm)).symm.trans (h.zero hh))).symm

lemma remove {f : X.V →ₗ[R] Y.V} (hf : X.Map Y f)
    (hx : X.On I ∧ w X = 0) (hc : hf.cone.On I ∧ w hf.cone = 0) :
    Y.On I ∧ w Y = 0 := by
  have hy : Y.On I := On.cone_left hx.1 hf hc.1
  exact ⟨hy,by rw [←sub_zero (w Y),←hx.2,←h.cone hf hx.1 hy,hc.2,hx.2]⟩

theorem vanishes [IsRegularLocalRing R]
    (p : ∀ (P : Ideal R) [P.IsPrime], I ≤ P → ∀ X : Ch R, X.Resolves (R ⧸ P) → w X = 0)
    (hx : X.On I) : w X = 0 := by
  suffices X.On I ∧ w X = 0 from this.2
  refine support_induction I (fun Y => Y.On I ∧ w Y = 0)
    (fun _ hv => ⟨hv.on _,h.zero hv⟩) ?_
    (fun _ hy => ⟨On.up hy.1,by rw [h.up hy.1,hy.2,neg_zero]⟩)
    (fun hf => h.remove hf) X hx.supported
  intro M _ _ _ hm Y a _
  refine prime_filtration_ind R M
    (fun N _ _ _ => Over I N → ∀ Y : Ch R, Y.Resolves N → Y.On I ∧ w Y = 0)
    ?_ ?_ ?_ ?_ hm Y a
  · intro N _ _ _ hs _ B b
    have hc : B.Acyclic := by
      rintro (_|n)
      · exact b.e.toEquiv.subsingleton
      · exact b.clean n
    exact ⟨hc.on _,h.zero hc⟩
  · intro A B _ _ _ _ _ _ e ha hb Z b
    exact ha (hb.of_injective _ e.injective) Z (b.change e.symm)
  · intro A B C _ _ _ _ _ _ _ _ _ f g hi he hs ht hu hb Z b
    obtain ⟨T,⟨c⟩,_⟩ := exists_computing R A
    obtain ⟨l,hl,⟨d⟩⟩ := c.quotient b f g hi he hs
    exact h.remove hl (ht (hb.of_injective f hi) T c) (hu (hb.of_surjective g hs) _ d)
  · intro P hp hn Z b
    exact ⟨b.on hn,p P (Over.quotient.mp hn) Z b⟩

end Numerical
end Serre.Ch
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre.Ch
open DK
variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {X Y : Ch R} {I : Ideal R}
  {w z : Ch R → ℝ}

def Lower (I : Ideal R) (w : Ch R → ℝ) : Prop :=
  ∀ (P : Ideal R) [P.IsPrime], I < P → ∀ X : Ch R, X.Resolves (R ⧸ P) → w X = 0

lemma Numerical.proportional (h : Numerical I w) (k : Numerical I z)
    (hw : Lower I w) (hz : Lower I z) (a : X.Resolves (R ⧸ I)) (hy : Y.On I) :
    z X * w Y = w X * z Y := by
  refine sub_eq_zero.mp ((h.mul_sub k (z X) (w X)).vanishes ?_ hy)
  intro P hp hi B b
  rcases eq_or_lt_of_le hi with rfl|hl
  · rw [h.invariant b a (Over.self _),k.invariant b a (Over.self _),mul_comm,sub_self]
  · rw [hw _ hl _ b,hz _ hl _ b,mul_zero,mul_zero,sub_zero]

lemma Index.power_numerical (v : Index I) (h : I ≠ ⊥) (n : ℕ) :
    Numerical I (fun X => v.val (lam X (n+1))) := by
  letI := isDomain_of_isRegularLocalRing R
  constructor
  · intro X hx; exact v.zero (acyclic_lam _ (by omega) hx)
  · intro X hx; exact v.power_up hx (hx.balanced h) _ (by omega)
  · intro X Y f hf hx hy; exact v.power_cone hf hx hy (hx.balanced h) _ (by omega)

lemma Index.closed_power (v : Index (maximalIdeal R)) (h : X.On (maximalIdeal R))
    (hd : 0 < (maximalIdeal R).spanFinrank) (n : ℕ) :
    v.val (lam X (n+1)) =
      (-1:ℝ)^n * (n+1:ℝ)^((maximalIdeal R).spanFinrank-1) * v.val X := by
  have hn : maximalIdeal R ≠ ⊥ := mt (Submodule.spanFinrank_eq_zero_iff_eq_bot
    (IsNoetherian.noetherian (maximalIdeal R))).mpr hd.ne'
  let c := (-1:ℝ)^n * (n+1:ℝ)^((maximalIdeal R).spanFinrank-1)
  have ha := (v.power_numerical hn n).mul_sub v.numerical 1 c
  rw [←one_mul (v.val (lam X (n+1)))]
  refine sub_eq_zero.mp (ha.vanishes ?_ h)
  intro P hp hi B b
  have he : maximalIdeal R = P := le_antisymm hi (le_maximalIdeal hp.ne_top)
  subst P
  obtain ⟨xs,hk,hg,hl⟩ := regular_generators R
  cases xs with
  | nil => simp [List.length_nil] at hl;omega
  | cons s xs =>
    have ht := koszul_resolves _ hk
    rw [hg] at ht
    obtain ⟨a⟩ := ht
    rw [ha.invariant b a (Over.self _)]
    change 1 * v.val (lam _ _) - c * v.val _ = 0
    rw [one_mul,v.exterior_koszul s xs hg.ge n,sub_eq_zero]
    unfold c
    rw [←hl,List.length_cons,Nat.add_sub_cancel]

end Serre.Ch
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre.Ch
open DK
variable {R : Type u} [CommRing R] {X Y : Ch R} {I J : Ideal R}

lemma On.kos (h : X.On I) (xs : List R) (e : J ≤ (I ⊔ Ideal.ofList xs).radical) :
    (X.kos xs).On J := by
  induction xs generalizing X I with
  | nil =>
    rw [Ideal.ofList_nil,sup_bot_eq] at e
    exact h.of_rad e
  | cons s xs ih =>
    rw [Ideal.ofList_cons,←sup_assoc] at e
    exact ih (On.lineTens h s le_rfl) e

lemma On.closed [IsLocalRing R] [IsNoetherianRing R] (h : X.On (maximalIdeal R)) :
    X.Closed := by
  intro n
  have hm : ringKrullDim (R ⧸ maximalIdeal R) = 0 := by
    change ringKrullDim (ResidueField R) = 0
    exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
  exact isFiniteLength_iff_supportDim_le_zero.mpr ((h.supported n).dim.trans hm.le)

variable [IsRegularLocalRing R]
def Standard (v : Index (maximalIdeal R)) : Prop :=
  ∀ X : Ch R, v.val X = (X.euler : ℝ)

lemma Standard.test {v : Index (maximalIdeal R)} (hv : Standard v)
    (t : TestSequence I) (ht : KRegular R t.xs) :
    ∃ w : Index I, (∀ X, w.val X = v.val (X.kos t.xs)) ∧
    ∀ (P : Ideal R) (Y : Ch R), I ≤ P → Y.Resolves (R ⧸ P) →
      w.val Y = koszulEuler R (R ⧸ P) t.xs := by
  obtain ⟨w,hw⟩ := (v.restrict t.rad.ge).byList I t.xs le_rfl
  refine ⟨w,hw,?_⟩
  intro P Y he b
  obtain ⟨A,⟨a⟩,ha⟩ := exists_computing R (R ⧸ P)
  obtain ⟨c⟩ := koszul_resolves _ ht
  have hp : Over I (R ⧸ P) := he.trans (Over.self P)
  rw [w.numerical.invariant b a hp,hw]
  change v.val (A.kos t.xs) = _
  rw [hv,←(kosIso _ _).euler,((koszul _).flip A).euler,
    ha.euler c,interMult_koszul _ ht]

lemma Standard.calibrate {v : Index (maximalIdeal R)} (hv : Standard v)
    [I.IsPrime] (t : TestSequence I) (ht : KRegular R t.xs) :
    ∃ w : Index I, (∀ X, w.val X = v.val (X.kos t.xs)) ∧ Lower I w.val ∧
    ∀ X : Ch R, X.Resolves (R ⧸ I) → w.val X ≠ 0 := by
  obtain ⟨w,hw,he⟩ := hv.test t ht
  refine ⟨w,hw,?_,?_⟩
  · intro P hp hh A a
    have h : Over I (R ⧸ P) := Over.quotient.mpr hh.le
    rw [he P A hh.le a,(t.sign h).2.1 (by
      rw [Module.supportDim_quotient_eq_ringKrullDim]
      exact dim_lt_of_lt_prime hh),Int.cast_zero]
  · intro A a
    rw [he I A le_rfl a]
    exact_mod_cast t.positive.ne'

lemma Standard.weight {v : Index (maximalIdeal R)} (hv : Standard v)
    [I.IsPrime] {w : Ch R → ℝ} (hw : Numerical I w) (hl : Lower I w)
    (h : X.On I) (n b a : ℕ) (hb : ringKrullDim (R ⧸ I) = (b : WithBot ℕ∞))
    (hd : (maximalIdeal R).spanFinrank = b + a + 1) :
    w (lam X (n+1)) = (-1:ℝ)^n * (n+1:ℝ)^a * w X := by
  have hi : I ≠ ⊥ := by
    intro hi
    subst I
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R),
      ←IsRegularLocalRing.spanFinrank_maximalIdeal] at hb
    have : (maximalIdeal R).spanFinrank = b := by exact_mod_cast hb
    omega
  have := isDomain_of_isRegularLocalRing R
  obtain ⟨t,ht⟩ := exists_regular_test I
  obtain ⟨z,hz,lg,ne⟩ := hv.calibrate t ht
  obtain ⟨A,⟨u⟩,_⟩ := exists_computing R (R ⧸ I)
  have hx : t.xs.length = b := by exact_mod_cast t.dim.symm.trans hb
  have hc := v.closed_power (On.kos h t.xs t.rad.ge) (by omega) n
  have he := (v.restrict t.rad.ge).exterior_list t.xs h (h.balanced hi) le_rfl (n+1) (by omega)
  change v.val _ = _ * v.val _ at he
  rw [he,←hz,←hz,hx,hd,Nat.add_sub_cancel,pow_add] at hc
  push_cast at hc
  have hc' : z.val (lam X (n+1)) = (-1:ℝ)^n * (n+1:ℝ)^a * z.val X := by
    apply mul_left_cancel₀ (show (n+1:ℝ)^b ≠ 0 by positivity)
    rw [hc];ring
  apply mul_left_cancel₀ (ne _ u)
  have h₁ := hw.proportional z.numerical hl lg u h
  have h₂ := hw.proportional z.numerical hl lg u (On.exterior h (n+1) (by omega))
  rw [h₂,hc',←mul_assoc (z.val A),mul_comm (z.val A),mul_assoc _ (z.val A),h₁]
  ring

end Serre.Ch
end
end

section
open Function IsLocalRing Module
universe u
noncomputable section
namespace Serre.Ch
open DK
variable {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Ch R} {I : Ideal R}

def diff (a : ℕ) : ℕ → ℕ → ℝ
  | 0,n => (n+1:ℝ)^a
  | h+1,n => diff a h (n+1) - diff a h n

lemma diff_step (a h n : ℕ) :
    diff (a+1) (h+1) n = (n+1:ℝ) * diff a (h+1) n + (h+1:ℝ) * diff a h (n+1) := by
  induction h generalizing n with
  | zero => simp only [diff,pow_succ];push_cast;ring
  | succ h ih =>
    rw [diff,ih,ih]
    simp only [diff]
    push_cast
    ring

lemma diff_nonneg (a h n : ℕ) : 0 ≤ diff a h n := by
  induction a generalizing h n with
  | zero =>
    have e (h n : ℕ) : diff 0 (h+1) n = 0 := by
      induction h generalizing n with
      | zero => simp [diff]
      | succ h ih => rw [diff,ih,ih,sub_zero]
    cases h with
    | zero => simp [diff]
    | succ h => rw [e]
  | succ a ih =>
    cases h with
    | zero => rw [diff];positivity
    | succ h =>
      rw [diff_step]
      exact add_nonneg (mul_nonneg (by positivity) (ih _ _)) (mul_nonneg (by positivity) (ih _ _))

lemma diff_pos {a h : ℕ} (ha : h ≤ a) (n : ℕ) : 0 < diff a h n := by
  induction h generalizing a n with
  | zero => rw [diff];positivity
  | succ h ih =>
    obtain _|a := a
    · omega
    rw [diff_step]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (diff_nonneg _ _ _))
      (mul_pos (by positivity) (ih (by omega) _))

abbrev pad (X : Ch R) (h : ℕ) := duo X (trivial R h)

def pad_zero (X : Ch R) : (pad X 0).Iso X :=
  ⟨LinearEquiv.ofBijective (LinearMap.fst _ _ (Fin 0 → R))
    ⟨fun _ _ e => Prod.ext e (Subsingleton.elim _ _),fun x => ⟨(x,0),rfl⟩⟩,
    fst X (trivial R 0)⟩

def tr_succ (R : Type u) [CommRing R] [IsLocalRing R] (h : ℕ) :
    (duo (trivial R h) (one R R)).Iso (trivial R (h+1)) := by
  let e : ((Fin h → R) × R) ≃ₗ[R] (Fin (h+1) → R) := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,Fintype.card_fin,finrank_self])
  refine ⟨e,⟨?_,?_⟩⟩
  · rintro (_|i) x hx
    · exact one_at _ _ _
    · have he : (0 : (Fin h → R) × R) = x := hx
      subst x
      rw [map_zero]
      exact map_zero _
  · intro x
    exact (map_zero _).symm

def pad_succ (X : Ch R) (h) : (plusOne (pad X h)).Iso (pad X (h+1)) :=
  (duo_assoc _ _ _).trans ((Iso.refl X).prod (tr_succ _ _))

def splitPad (X : Ch R) (h r : ℕ) :
    (duo (lam (pad X h) (r+1)) (lam (pad X h) r)).Iso (lam (pad X (h+1)) (r+1)) :=
  (splitScalar _ _).trans ((pad_succ X h).exterior _)

lemma On.pad_lam (h : X.On I) (m n : ℕ) : (lam (pad X m) (n+m+1)).On I := by
  induction m generalizing n with
  | zero =>
    exact ((pad_zero X).symm.exterior _).on (h.exterior _ (by omega))
  | succ m ih =>
    have hl : (lam (pad X m) (n+m+1+1)).On I := by
      rw [show n+m+1+1 = (n+1)+m+1 by omega];exact ih _
    rw [←Nat.add_assoc n m 1]
    apply (splitPad X m (n+m+1)).on
    apply On.prod hl
    exact ih n

lemma Index.pad_formula (v : Index I) (h : X.On I) (a : ℕ)
    (he : ∀ n : ℕ, v.val (lam X (n+1)) = (-1:ℝ)^n * (n+1:ℝ)^a * v.val X) (m n : ℕ) :
    v.val (lam (pad X m) (n+m+1)) = (-1:ℝ)^(n+m) * diff a m n * v.val X := by
  induction m generalizing n with
  | zero => rw [v.iso ((pad_zero _).exterior _),Nat.add_zero,he,diff,Nat.add_zero]
  | succ m ih =>
    have hl : (lam (pad X m) (n+m+1+1)).On I := by
      rw [show n+m+1+1 = (n+1)+m+1 by omega];exact h.pad_lam _ _
    rw [←Nat.add_assoc n m 1,←v.iso (splitPad X m (n+m+1)),v.duo_val hl (h.pad_lam _ _),
      show n+m+1+1 = (n+1)+m+1 by omega,ih,ih,diff,
      show n+1+m = n+m+1 by omega,pow_succ]
    ring

end Serre.Ch
end
end

section
open Function IsLocalRing
universe u
noncomputable section
namespace Serre.Ch
open DK
variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {X Y : Ch R} {A B : Ch S} {I : Ideal R} {J : Ideal S}

lemma Base.on (a : Base σ X A) (h : X.On I) (e : J ≤ (I.map σ).radical) : A.On J := by
  have ha : A.On (I.map σ) := by
    intro K _ τ D b hk
    apply h _ _ (a.thenBase b)
    intro hi
    exact hk (Ideal.map_le_iff_le_comap.mpr hi)
  intro K _ τ D b hk
  exact ha.of_rad e τ D b hk

lemma Base.same (a : Base σ X A) (b : Base σ Y B) (h : X.Same Y) : A.Same B := by
  obtain ⟨e⟩ := h
  exact ⟨((a.varyD (map_zero _)).transport e).iso (b.varyD (map_zero _))⟩

lemma Balanced.base (h : X.Balanced) (a : Base σ X A) : A.Balanced := by
  obtain ⟨Y,l,k⟩ := h
  let b := Base.canonical σ Y
  exact ⟨_,a.same b l,b.acyclic k⟩

namespace Index
variable (v : Index J)

def pull (σ : R →+* S) (X : Ch R) : ℝ := v.val (Base.expand σ X)

lemma pull_val (a : Base σ X A) : v.pull σ X = v.val A :=
  v.iso ((Base.canonical σ X).iso a)

lemma pull_num (e : J ≤ (I.map σ).radical) : Numerical I (v.pull σ) := by
  constructor
  · intro X h; exact v.zero ((Base.canonical σ X).acyclic h)
  · intro X h
    let a := Base.canonical σ X
    rw [v.pull_val a.up,v.up_val (a.on h e),v.pull_val a]
  · intro X Y f hf h k
    let a := Base.canonical σ X
    let b := Base.canonical σ Y
    rw [v.pull_val (a.cone b hf (a.map b hf) (a.apply b _)),v.cone_val _ (a.on h e) (b.on k e),
      v.pull_val a,v.pull_val b]

def Upper (m : ℕ) : Prop :=
  ∀ X : Ch S, X.On J → X.Balanced → v.val (lam (pad X m) (m+1)) = 0

variable [IsLocalRing S] [IsRegularLocalRing R] {v : Index J}

theorem Upper.vanish (u : Index (maximalIdeal R)) (hu : Standard u) {m : ℕ} (hv : v.Upper m)
    [I.IsPrime] (h : X.On I) (a : Base σ X A) (e : J ≤ (I.map σ).radical)
    (hd : ringKrullDim (R ⧸ I) + (m : WithBot ℕ∞) < ringKrullDim R) : v.val A = 0 := by
  rw [←v.pull_val a]
  obtain ⟨b,hb⟩ := ringKrullDim_quotient_eq_natCast I ‹I.IsPrime›.ne_top
  clear a
  induction b using Nat.strong_induction_on generalizing I X with
  | ind b ih =>
    have hl : Lower I (v.pull σ) := by
      intro P hp hlt Y y
      obtain ⟨c,hc⟩ := ringKrullDim_quotient_eq_natCast P hp.ne_top
      have he := dim_lt_of_lt_prime hlt
      have hw := (add_le_add_left he.le (m : WithBot ℕ∞)).trans_lt hd
      rw [hc,hb] at he
      exact ih c (by exact_mod_cast he) (y.on (Over.self P))
        (e.trans (Ideal.radical_mono (Ideal.map_mono hlt.le))) hw hc
    rw [hb,←Nat.cast_add,← IsRegularLocalRing.spanFinrank_maximalIdeal] at hd
    have hd' : b + m < (maximalIdeal R).spanFinrank := by exact_mod_cast hd
    let c := (maximalIdeal R).spanFinrank - b - 1
    have hd₀ : (maximalIdeal R).spanFinrank = b + c + 1 := by unfold c;omega
    have hi : I ≠ ⊥ := by
      intro hi
      subst I
      rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R),
        ←IsRegularLocalRing.spanFinrank_maximalIdeal] at hb
      have : (maximalIdeal R).spanFinrank = b := by exact_mod_cast hb
      omega
    have := isDomain_of_isRegularLocalRing R
    let a := Base.canonical σ X
    have hA : (Base.expand σ X).On J := a.on h e
    have H (n : ℕ) : v.val (lam (Base.expand σ X) (n+1)) =
        (-1:ℝ)^n * (n+1:ℝ)^c * v.val (Base.expand σ X) := by
      rw [←v.pull_val (a.exterior _),←v.pull_val a,hu.weight (v.pull_num e) hl h n b c hb hd₀]
    have hc := v.pad_formula hA c H m 0
    rw [Nat.zero_add,hv _ hA ((h.balanced hi).base a)] at hc
    have hp := diff_pos (a:=c) (h:=m) (by omega) 0
    exact (mul_eq_zero.mp hc.symm).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) hp.ne')

end Index
end Serre.Ch
end
end

section
open Function Module Submodule
universe u
noncomputable section
namespace Serre.Ch
variable {R K : Type u} [CommRing R] [Field K] {σ : R →+* K} {M N : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module K N] {n k : ℕ}

lemma Spread.zero_iff [h : Projective R M] {f : M →ₛₗ[σ] N} (a : Spread f) (x : M) :
    f x = 0 ↔ ∀ l : M →ₗ[R] R, σ (l x) = 0 := by
  constructor
  · intro hx l
    let p := (Spread.ring σ).comp l
    have he := a.apply p x
    rw [hx,map_zero] at he
    exact he.symm
  intro hx
  obtain ⟨V,_,_,_,i,s,e⟩ := Projective.iff_split.mp h
  let b := Free.chooseBasis R V
  have h₁ : s ((Finsupp.linearCombination R b) (b.repr (i x))) = x := by
    rw [Basis.linearCombination_repr,←LinearMap.comp_apply,e];rfl
  rw [←h₁,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul,map_smulₛₗ,show σ ((b.repr (i x)) j) = 0 from hx ((b.coord j).comp i),zero_smul]

namespace Frame
open exteriorPower

abbrev dim (K : Type u) [Field K] {N : Type u} [AddCommGroup N] [Module K N] {n : ℕ}
    (v : Fin n → N) := finrank K (span K (Set.range v))

def minors (v : Fin n → M) (k : ℕ) : Ideal R :=
  Ideal.span {x | ∃ (s : Set.powersetCard (Fin n) (k+1)) (l : (⋀[R]^(k+1) M) →ₗ[R] R),
    l (ιMulti_family R (k+1) v s) = x}

lemma minors_le [Projective R M] [Module.Finite K N] {f : M →ₛₗ[σ] N} (a : Spread f) (v : Fin n → M) (k : ℕ) :
    minors (R:=R) v k ≤ RingHom.ker σ ↔ dim K (f ∘ v) ≤ k := by
  obtain ⟨g,hg,he⟩ := a.exterior (k+1)
  have : Projective R (⋀[R]^(k+1) M) := DK.projective_wedge _
  have h (s) : g (ιMulti_family R (k+1) v s) = ιMulti_family K (k+1) (f ∘ v) s :=
    he _
  have hx : minors (R:=R) v k ≤ RingHom.ker σ ↔
      span K (Set.range (ιMulti_family K (k+1) (f ∘ v))) = ⊥ := by
    rw [minors,Ideal.span_le,span_eq_bot]
    constructor
    · rintro hl _ ⟨s,rfl⟩
      rw [←h,hg.zero_iff]
      exact fun l => hl ⟨s,l,rfl⟩
    · rintro hl _ ⟨s,l,rfl⟩
      exact (hg.zero_iff _).mp ((h s).trans (hl _ ⟨s,rfl⟩)) l
  have := Module.Finite.span_of_finite K (Set.finite_range (f ∘ v))
  rw [hx,←ιMulti_family_span,←Submodule.finrank_eq_zero,
    LinearMap.finrank_range_of_inj (map_injective_field (Submodule.subtype_injective _)),
    exteriorPower.finrank_eq,Nat.choose_eq_zero_iff,Nat.lt_succ_iff]

end Frame
end Serre.Ch
end
end

section
open Function Polynomial IsLocalRing
universe u
noncomputable section
namespace Serre.Ch.Frame
variable {R : Type u} [CommRing R] [IsNoetherianRing R] {P Q : Ideal R}

abbrev ht (P : Ideal R) := P.height.toNat
lemma ht_cast (P : Ideal R) [P.IsPrime] : (ht P : ℕ∞) = P.height :=
  ENat.natCast_toNat Ideal.height_ne_top_of_isPrime

lemma ht_lt [P.IsPrime] [Q.IsPrime] (h : P < Q) : ht P < ht Q := by
  have hh := Ideal.height_strict_mono_of_isPrime_of_isPrime h
  rw [← ht_cast P,← ht_cast Q] at hh
  exact_mod_cast hh

variable [IsLocalRing R]

lemma ht_poly {h : ℕ} (hd : ringKrullDim R ≤ (h : WithBot ℕ∞))
    {P : Ideal (polys R)} [hp : P.IsPrime] (he : ¬along (maximalIdeal R) ≤ P) :
    ht P ≤ h := by
  obtain ⟨Q,hQ,hl⟩ := Ideal.exists_le_maximal P hp.ne_top
  let p := Q.comap C
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have : Q.LiesOver p := ⟨rfl⟩
  have h₁ : ht Q = ht p + 1 := by
    have hq := Polynomial.height_eq_height_add_one p Q
    rw [←ht_cast Q,←ht_cast p] at hq
    exact_mod_cast hq
  have hm := (maximalIdeal_height_eq_ringKrullDim (R:=R)).trans_le hd
  rw [←ht_cast] at hm
  have hm' : ht (maximalIdeal R) ≤ h := by exact_mod_cast hm
  have hb := le_maximalIdeal (Ideal.IsPrime.ne_top (I:=p) inferInstance)
  rcases eq_or_lt_of_le hl with h₀|h₀
  · subst P
    have hh := ht_lt (lt_of_le_not_ge hb (mt Ideal.map_le_iff_le_comap.mpr he))
    omega
  · have hh := ht_lt h₀
    rcases eq_or_lt_of_le hb with e|e
    · rw [e] at h₁;omega
    · have := ht_lt e;omega

lemma avoid {ι : Type*} [Finite ι] (p : ι → Ideal R) (hp : ∀ i, (p i).IsPrime)
    (hn : ∀ i, ¬maximalIdeal R ≤ p i) :
    ∃ x ∈ maximalIdeal R, ∀ i, x ∉ p i := by
  have h : ¬ (maximalIdeal R : Set R) ⊆ ⋃ J ∈ Set.range p, (J : Set R) := by
    intro hc
    obtain ⟨J,⟨i,rfl⟩,hj⟩ := (Ideal.subset_union_prime_finite (Set.finite_range p)
      ⊥ ⊥ (by rintro _ ⟨i,rfl⟩ _ _; exact hp i)).mp hc
    exact hn i hj
  obtain ⟨x,hx,he⟩ := Set.not_subset.mp h
  exact ⟨x,hx,fun i e => he (Set.mem_biUnion (Set.mem_range_self _) e)⟩

lemma distinct {K : Type u} [Field K] {x : R} (hx : x ∈ maximalIdeal R)
    {σ : R →+* K} (he : σ x ≠ 0) : Injective (fun n : ℕ => (σ x)^n) := by
  have h (i j : ℕ) (h : i < j) : (σ x)^i ≠ (σ x)^j := by
    intro e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [add_assoc,pow_add] at e
    have h₁ := mul_left_cancel₀ (pow_ne_zero i he) ((mul_one _).trans e)
    have h₂ : IsUnit (1 - x^(k+1)) := by
      apply notMem_maximalIdeal.mp
      intro hr
      have hm := (maximalIdeal R).add_mem hr ((maximalIdeal R).pow_mem_of_mem hx (k+1) (by omega))
      rw [sub_add_cancel] at hm
      exact (maximalIdeal.isMaximal R).ne_top ((maximalIdeal R).eq_top_iff_one.mpr hm)
    apply (h₂.map σ).ne_zero
    rw [map_sub,map_pow,map_one,←h₁,sub_self]
  intro i j e
  exact le_antisymm (not_lt.mp fun h' => h _ _ h' e.symm) (not_lt.mp fun h' => h _ _ h' e)

end Serre.Ch.Frame
end
end

section
open Function Module Submodule IsLocalRing Filter
universe u
noncomputable section
namespace Serre.Ch.Frame
variable {R K M : Type u} [CommRing R] [Field K] [AddCommGroup M] [Module K M]

lemma avoid_forms [IsLocalRing R] [IsNoetherianRing R] {ι : Type*} [Finite ι]
    {F : ι → Type u} [∀ i, Field (F i)] (σ : ∀ i, R →+* F i)
    (he : ∀ i, ¬maximalIdeal R ≤ RingHom.ker (σ i))
    (b : ∀ i, F i) (n : ℕ) (c : ∀ i, Fin n → F i) :
    ∃ t : Fin n → R, (∀ j, t j ∈ maximalIdeal R) ∧ ∀ i, b i ≠ 0 ∨ (∃ j, c i j ≠ 0) →
      ∑ j, c i j * σ i (t j) ≠ b i := by
  obtain ⟨x,hx,hh⟩ := avoid (fun i => RingHom.ker (σ i)) (fun i => RingHom.ker_isPrime (σ i)) he
  induction n with
  | zero =>
    refine ⟨0,fun i => Fin.elim0 i,fun i hi => ?_⟩
    simp at hi
    simpa using (Ne.symm hi)
  | succ n ih =>
    obtain ⟨s,hms,hs⟩ := ih (fun i j => c i j.succ)
    let val (i : ι) (a : ℕ) :=
      c i 0 * σ i (x^a) + ∑ j, c i j.succ * σ i (s j)
    have h : ∀ᶠ a in atTop, ∀ i, b i ≠ 0 ∨ (∃ j, c i j ≠ 0) → val i a ≠ b i := by
      apply eventually_all.mpr
      intro i
      by_cases hz : c i 0 = 0
      · apply Eventually.of_forall
        intro a h
        simp only [val,hz,zero_mul,zero_add]
        apply hs i
        rcases h with h|⟨j,h⟩
        · exact .inl h
        · cases j using Fin.cases with
          | zero => exact (h hz).elim
          | succ j => exact .inr ⟨_,h⟩
      have hin : Injective (val i) := by
        intro a d h
        unfold val at h
        have he' := mul_left_cancel₀ hz (add_right_cancel h)
        rw [map_pow,map_pow] at he'
        exact distinct hx (show σ i x ≠ 0 from hh i) he'
      by_cases hb : ∃ a, val i a = b i
      · obtain ⟨a,ha⟩ := hb
        exact (eventually_gt_atTop a).mono fun d hd _ hd' => hd.ne (hin (ha.trans hd'.symm))
      · exact Eventually.of_forall fun a _ e => hb ⟨a,e⟩
    obtain ⟨a,ha,ha₀⟩ := (h.and (eventually_gt_atTop 0)).exists
    refine ⟨Fin.cons (x^a) s, ?_,fun i hi => ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => rw [Fin.cons_zero];exact (maximalIdeal R).pow_mem_of_mem hx a ha₀
      | succ j => rw [Fin.cons_succ];exact hms _
    rw [Fin.sum_univ_succ]
    simpa only [Fin.cons_zero,Fin.cons_succ] using ha i hi

variable {n : ℕ}
def shorten (v : Fin (n+1) → M) (t : Fin n → K) (i : Fin n) := v i.succ + t i • v 0

lemma head_span {v : Fin (n+1) → M} {t : Fin n → K}
    (h : v 0 ∈ span K (Set.range (shorten v t))) :
    span K (Set.range v) ≤ span K (Set.range (shorten v t)) := by
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  cases j using Fin.cases with
  | zero => exact h
  | succ j =>
    have hj : shorten v t j ∈ span K (Set.range (shorten v t)) := subset_span (Set.mem_range_self _)
    simpa [shorten] using Submodule.sub_mem _ hj (Submodule.smul_mem _ (t j) h)

lemma one_drop [Module.Finite K M] (v : Fin (n+1) → M) (t : Fin n → K) :
    dim K v ≤ dim K (shorten v t) + 1 := by
  let V := span K (Set.range (shorten v t))
  by_cases h : v 0 ∈ V
  · exact le_trans (finrank_mono (head_span h)) (Nat.le_succ _)
  have he : span K (Set.range v) ≤ V ⊔ K ∙ v 0 := by
    have hx : v 0 ∈ V ⊔ K ∙ v 0 := mem_sup_right (mem_span_singleton_self _)
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j using Fin.cases with
    | zero => exact hx
    | succ j =>
      have hj : shorten v t j ∈ V ⊔ K ∙ v 0 := mem_sup_left (subset_span (Set.mem_range_self _))
      simpa [shorten] using Submodule.sub_mem _ hj (Submodule.smul_mem _ (t j) hx)
  have hl := finrank_mono he
  rwa [finrank_sup_span_singleton h] at hl

lemma keep_rank [Module.Finite K M] (v : Fin (n+1) → M) (t : Fin n → K)
    (c : Fin (n+1) → K) (h : ∑ i, c i • v i = 0)
    (he : ∑ i, c i.succ * t i ≠ c 0) :
    dim K v ≤ dim K (shorten v t) := by
  apply finrank_mono
  apply head_span
  have e : ∑ i, c i.succ • shorten v t i = (∑ i, c i.succ * t i - c 0) • v 0 := by
    simp only [shorten,smul_add,smul_smul,Finset.sum_add_distrib,sub_smul,Finset.sum_smul]
    rw [Fin.sum_univ_succ] at h
    rw [eq_neg_of_add_eq_zero_right h]
    abel
  have hh : (∑ i, c i.succ * t i - c 0) • v 0 ∈ span K (Set.range (shorten v t)) := by
    rw [←e]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self _))
  simpa only [inv_smul_smul₀ (sub_ne_zero.mpr he)] using
    Submodule.smul_mem _ (∑ i, c i.succ * t i - c 0)⁻¹ hh

end Serre.Ch.Frame
end
end

section
open Function Module Polynomial IsLocalRing
universe u
noncomputable section
namespace Serre.Ch.Frame
variable {R B : Type u} [CommRing R] [CommRing B] {n : ℕ}

abbrev fiber (D : Ch B) (P : Ideal B) [P.IsPrime] :=
  Base.canonical (algebraMap B P.ResidueField) D

abbrev rk (D : Ch B) (v : Fin n → D.V) (P : Ideal B) [P.IsPrime] :=
  dim P.ResidueField ((fiber D P).f ∘ v)

lemma rank_le (D : Ch B) (v : Fin n → D.V) (k) (P : Ideal B) [P.IsPrime] :
    minors (R:=B) v k ≤ P ↔ rk D v P ≤ k := by
  have e := minors_le (fiber D P).free v k
  rwa [Ideal.ker_algebraMap_residueField] at e

lemma rank_eq {D : Ch B} {K : Type u} [Field K] {σ : B →+* K} {A : Ch K} (a : Base σ D A)
    (v : Fin n → D.V) (P : Ideal B) [P.IsPrime] (e : RingHom.ker σ = P) :
    rk D v P = dim K (a.f ∘ v) := by
  have h (k : ℕ) : dim K (a.f ∘ v) ≤ k ↔ rk D v P ≤ k := by
    rw [←minors_le a.free,e,rank_le D]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

variable [IsNoetherianRing R] [IsLocalRing R]
  {V : Type u} [AddCommGroup V] [Module R V] {ι : Type} [Finite ι]
  (D : Ch (polys R)) (L : ι → V →ₛₗ[(C : R →+* polys R)] D.V)

def Exceptional (x : Fin (n+1) → V) : Set (ι × Ideal (polys R)) :=
  {p | p.2.IsPrime ∧ ¬along (maximalIdeal R) ≤ p.2 ∧
    ∃ k ≤ n, p.2 ∈ (minors (R:=polys R) (L p.1 ∘ x) k).minimalPrimes}

lemma exceptional_finite (x : Fin (n+1) → V) : (Exceptional D L x).Finite := by
  let S (i : ι) (k : ℕ) := (minors (R:=polys R) (L i ∘ x) k).minimalPrimes
  have h (i k) : (S i k).Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  have h' : (⋃ i : ι, ⋃ k ∈ Set.Iic n, Prod.mk i '' S i k).Finite :=
    Set.finite_iUnion fun i => (Set.finite_Iic n).biUnion fun k _ => (h i k).image _
  apply h'.subset
  rintro ⟨i,P⟩ ⟨_,_,k,hk,hh⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_biUnion hk (Set.mem_image_of_mem _ hh)⟩

lemma choose (x : Fin (n+1) → V) :
    ∃ t : Fin n → R, (∀ j, t j ∈ maximalIdeal R) ∧ ∀ (i : ι) (P : Ideal (polys R)) [P.IsPrime],
      (i,P) ∈ Exceptional D L x →
      rk D (L i ∘ x) P ≤ rk D (L i ∘ fun j => x j.succ + t j • x 0) P := by
  let E := ↥(Exceptional D L x)
  have : Finite E := (exceptional_finite D L x).to_subtype
  let p (e : E) := e.val.2
  let i (e : E) := e.val.1
  letI : ∀ e, (p e).IsPrime := fun e => e.property.1
  let F (e : E) := (p e).ResidueField
  let σ (e : E) := (algebraMap (polys R) (F e)).comp C
  let v (e : E) := (fiber D (p e)).f ∘ L (i e) ∘ x
  have he (e) : ¬maximalIdeal R ≤ RingHom.ker (σ e) := by
    rw [←along_ker,Ideal.ker_algebraMap_residueField]
    exact e.property.2.1
  have hc (e) : ¬LinearIndependent (F e) (v e) := by
    obtain ⟨k,hk,h⟩ := e.property.2.2
    rw [linearIndependent_iff_card_le_finrank_span,Fintype.card_fin]
    exact not_le.mpr (Nat.lt_succ_of_le (((rank_le D _ k (p e)).mp h.1.2).trans hk))
  choose c ha hb using fun e => Fintype.not_linearIndependent_iff.mp (hc e)
  obtain ⟨t,hm,ht⟩ := avoid_forms σ he (fun e => c e 0) n (fun e j => c e j.succ)
  refine ⟨t,hm,?_⟩
  intro j P hP h
  let e : E := ⟨(j,P),h⟩
  have ht' := ht e (by
    obtain ⟨k,hk⟩ := hb e
    cases k using Fin.cases with
    | zero => exact .inl hk
    | succ k => exact .inr ⟨_,hk⟩)
  have eq : (fiber D P).f ∘ (L j ∘ fun l : Fin n => x l.succ + t l • x 0) =
      shorten (v e) (σ e ∘ t) := by
    funext l
    simp only [Function.comp_apply,map_add,map_smulₛₗ]
    rfl
  unfold rk
  rw [eq]
  exact keep_rank (v e) _ _ (ha e) ht'

end Serre.Ch.Frame
end
end

section
open Function Module Polynomial IsLocalRing
universe u
noncomputable section
namespace Serre.Ch.Frame
variable {R V : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  [AddCommGroup V] [Module R V] {ι : Type} [Finite ι] {n N : ℕ}
  (D : Ch (polys R)) (L : ι → V →ₛₗ[(C : R →+* polys R)] D.V)

def Bound (N : ℕ) (x : Fin n → V) : Prop :=
  ∀ (i : ι) (P : Ideal (polys R)) [P.IsPrime], ¬along (maximalIdeal R) ≤ P →
    min n (N - ht P) ≤ rk D (L i ∘ x) P

variable {W : Type u} (g : V → W)
    (hg : ∀ (r : R), r ∈ maximalIdeal R → ∀ x y : V, g (x+r • y) = g x)
include hg

lemma bound_step (x : Fin (n+1) → V) (hb : Bound D L N x) :
    ∃ y : Fin n → V, Bound D L N y ∧ ∀ i, g (y i) = g (x i.succ) := by
  obtain ⟨t,hm,hkeep⟩ := choose D L x
  let y (l : Fin n) := x l.succ + t l • x 0
  refine ⟨y,?_,fun i => hg _ (hm i) _ _⟩
  intro i P hp he
  have h := hb i P he
  let σ := (algebraMap (polys R) P.ResidueField).comp C
  have eq : (fiber D P).f ∘ (L i ∘ y) =
      shorten ((fiber D P).f ∘ (L i ∘ x)) (σ ∘ t) := by
    funext l
    simp only [Function.comp_apply,y,map_add,map_smulₛₗ]
    rfl
  have hl : rk D (L i ∘ x) P ≤ rk D (L i ∘ y) P + 1 := by
    unfold rk;rw [eq];exact one_drop _ _
  by_contra! h'
  have hex : (i,P) ∈ Exceptional D L x := by
    refine ⟨hp,he,rk D (L i ∘ x) P,by omega,⟨hp,(rank_le D _ _ P).mpr le_rfl⟩,?_⟩
    intro Q hQ hqp
    have := hQ.1
    by_contra hne
    have hh := ht_lt (lt_of_le_not_ge hqp hne)
    change ht Q < ht P at hh
    have hw := hb i Q (fun hw => he (hw.trans hqp))
    have hr := (rank_le D (L i ∘ x) _ Q).mp hQ.2
    omega
  have hh : rk D (L i ∘ x) P ≤ rk D (L i ∘ y) P := hkeep i P hex
  omega

lemma shrink {r : ℕ} (x : Fin n → V) (hb : Bound D L N x) (h : r ≤ n) :
    ∃ y : Fin r → V, Bound D L N y ∧
      ∀ (j : Fin r) (l : Fin n), l.val + r = j.val + n → g (y j) = g (x l) := by
  induction h with
  | refl => exact ⟨x,hb,fun j l e => by rw [show l = j by omega]⟩
  | step hle ih =>
    obtain ⟨y,hy,eq⟩ := bound_step D L g hg x hb
    obtain ⟨z,hz,eh⟩ := ih y hy
    refine ⟨z,hz,?_⟩
    intro j l e
    cases l using Fin.cases with
    | zero => change r ≤ _ at hle;simp at e;omega
    | succ l => rw [eh j l (by simp at e; omega),eq]

theorem select {r h : ℕ} (hd : ringKrullDim R ≤ (h : WithBot ℕ∞))
    (he : r + h ≤ N) (x : Fin n → V) (hn : r ≤ n)
    (hb : ∀ (i : ι) (P : Ideal (polys R)) [P.IsPrime], ¬along (maximalIdeal R) ≤ P →
      N ≤ rk D (L i ∘ x) P) :
    ∃ y : Fin r → V, (∀ (j : Fin r) (l : Fin n), l.val + r = j.val + n → g (y j) = g (x l)) ∧
      ∀ (i : ι) {K : Type u} [Field K] (σ : polys R →+* K)
      (A : Ch K) (a : Base σ D A), ¬along (maximalIdeal R) ≤ RingHom.ker σ →
      LinearIndependent K (a.f ∘ L i ∘ y) := by
  have hc : Bound D L N x := by
    intro i P hp he
    have := hb i P he
    omega
  obtain ⟨y,hy,eq⟩ := shrink D L g hg x hc hn
  refine ⟨y,eq,?_⟩
  intro i K _ σ A a e
  have := RingHom.ker_isPrime σ
  have hh := ht_poly hd e
  have hl := hy i _ e
  rw [rank_eq a _ _ rfl] at hl
  rw [linearIndependent_iff_card_le_finrank_span,Fintype.card_fin]
  change r ≤ dim K (a.f ∘ (L i ∘ y))
  omega

end Serre.Ch.Frame
end
end

section
open Module Function
universe u
noncomputable section
namespace Serre.Ch
variable {R : Type u} [CommRing R] {X : Ch R}

def side (X : Ch R) (n : ℕ) : Submodule R X.V := {
  carrier := {x | ∀ i, i % 2 ≠ n → X.p i x = 0},
  zero_mem' := fun _ _ => map_zero _, add_mem' := fun {x y} hx hy i h => by rw [map_add,hx i h,hy i h,add_zero],
  smul_mem' := fun a {x} hx i h => by rw [map_smul,hx i h,smul_zero] }

lemma side_sum {n : ℕ} (x : X.side n) :
    (∑ i ∈ Finset.range (X.top+1), if i % 2 = n then X.p i x else 0) = x.val := by
  refine Eq.trans ?_ (X.total _)
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rfl
  · exact (x.property i ‹_›).symm

lemma At.mem_side {i n : ℕ} {x : X.V} (h : X.At i x) (e : i % 2 = n) : x ∈ X.side n :=
  fun j hj => h.zero_of_ne (by omega)

def toSide (X : Ch R) (n : ℕ) : X.V →ₗ[R] X.side n :=
  (∑ i ∈ Finset.range (X.top+1), if i % 2 = n then X.p i else 0 :
    X.V →ₗ[R] X.V).codRestrict _ (by
    intro x
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    split
    · exact (X.at_p _ _).mem_side ‹_›
    · exact Submodule.zero_mem _)

lemma toSide_retract (X : Ch R) (n : ℕ) :
    (X.toSide n).comp (X.side n).subtype = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  simp only [LinearMap.comp_apply,toSide,LinearMap.codRestrict_apply,Submodule.subtype_apply,
    LinearMap.sum_apply,LinearMap.id_apply]
  refine Eq.trans ?_ (side_sum x)
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> rfl

instance (X : Ch R) (n : ℕ) : Projective R (X.side n) :=
  Projective.of_split _ _ (X.toSide_retract n)
instance (X : Ch R) (n : ℕ) : Module.Finite R (X.side n) :=
  Module.Finite.of_surjective (X.toSide n) fun x => ⟨x,LinearMap.congr_fun (X.toSide_retract n) x⟩
instance [IsLocalRing R] (X : Ch R) (n : ℕ) : Free R (X.side n) := by
  obtain ⟨k,⟨e⟩⟩ := exists_fin_equiv_of_projective_local (R := R) (Z := X.side n)
  exact Free.of_equiv e

def Raises (X : Ch R) (h : X.V →ₗ[R] X.V) :=
  ∀ i x, X.At i x → X.At (i+1) (h x)

lemma Raises.zero {h : X.V →ₗ[R] X.V} (hh : X.Raises h) (x : X.V) : X.p 0 (h x) = 0 :=
  X.induction (fun x => X.p 0 (h x) = 0) (by simp)
    (fun _ _ hx hy => by rw [map_add,map_add,hx,hy,add_zero])
    (fun i _ hx => (hh i _ hx).zero_of_ne (by omega)) x

lemma Raises.proj {h : X.V →ₗ[R] X.V} (hh : X.Raises h) (i : ℕ) (x : X.V) :
    X.p (i+1) (h x) = h (X.p i x) := by
  refine X.induction (fun x => X.p (i+1) (h x) = h (X.p i x)) (by simp)
    (fun _ _ hx hy => by rw [map_add,map_add,map_add,map_add,hx,hy]) ?_ x
  intro j y hy
  rw [(hh j _ hy).apply,hy.apply]
  split
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega),map_zero]

lemma Raises.switch {h : X.V →ₗ[R] X.V} (hh : X.Raises h) {n m : ℕ} (he : n+m=1)
    (x : X.side n) (a : R) : a • X.d x + h x ∈ X.side m := by
  intro i hi
  rw [map_add,map_smul,← ds,x.property (i+1) (by omega),map_zero,smul_zero,zero_add]
  cases i with
  | zero => exact hh.zero _
  | succ i => rw [hh.proj,x.property i (by omega),map_zero]

def arrow {h : X.V →ₗ[R] X.V} (hh : X.Raises h) {n m : ℕ} (he : n+m=1)
    (a : R) : X.side n →ₗ[R] X.side m :=
  ((a • X.d+h).comp (X.side n).subtype).codRestrict _ (fun x => hh.switch he x a)

def StartsAfter (X : Ch R) (n : ℕ) (x : X.V) := ∀ i, i<n → X.p i x = 0

lemma StartsAfter.last {n : ℕ} {x : X.V} (hx : X.StartsAfter n x) (e : X.top < n) : x=0 := by
  rw [← X.total x]
  exact Finset.sum_eq_zero fun i hi => hx i (by rw [Finset.mem_range] at hi;omega)

lemma Raises.incr {h : X.V →ₗ[R] X.V} (hh : X.Raises h) {n : ℕ} {x : X.V}
    (hx : X.StartsAfter n x) : X.StartsAfter (n+1) (h x) := by
  rintro (_|i) hi
  · exact hh.zero _
  · rw [hh.proj,hx _ (by omega),map_zero]

lemma Raises.eta {h : X.V →ₗ[R] X.V} (hh : X.Raises h) (x : X.V) : X.eta (h x)=0 := by
  rw [← eta_proj,hh.zero,map_zero]

lemma eta_odd (x : X.side 1) : X.eta x = 0 := by
  rw [← eta_proj,x.property 0 (by decide),map_zero]

end Serre.Ch
end
end

section
open Function Module Finset
universe u
noncomputable section
namespace Serre.Ch
variable {R S : Type u} [CommRing R] [CommRing S] {X : Ch R} {A : Ch S}
  {σ : R →+* S} {n m : ℕ} {x : X.V}

lemma eq_grades {x y : X.V} (h : ∀ i, X.p i x = X.p i y) : x=y := by
  nth_rw 1 [←X.total x,←X.total y]
  exact sum_congr rfl fun i _ => h i

def upper (X : Ch R) (s : ℕ) := ∑ i ∈ range (X.top+1), if s ≤ i then X.p i else 0

lemma p_upper (X : Ch R) (s i x) :
    X.p i (X.upper s x) = if s ≤ i then X.p i x else 0 := by
  simp only [upper,LinearMap.sum_apply,map_sum]
  by_cases hi : X.top < i
  · simp [X.high hi]
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · split <;> simp [pp]
  intro j _ h
  split <;> simp [pp,Ne.symm h]

lemma upper_starts (X : Ch R) (s x) : X.StartsAfter s (X.upper s x) :=
  fun i h => by rw [p_upper,ite_eq_right (by omega)]

lemma StartsAfter.fix (h : X.StartsAfter n x) : X.upper n x = x := by
  apply eq_grades;intro i;rw [p_upper];split
  · rfl
  · exact (h i (by omega)).symm

lemma StartsAfter.weaken (h : X.StartsAfter n x) (le : m ≤ n) : X.StartsAfter m x :=
  fun i e => h i (lt_of_lt_of_le e le)
lemma StartsAfter.d (h : X.StartsAfter (n+1) x) : X.StartsAfter n (X.d x) :=
  fun i e => by rw [←ds,h _ (by omega),map_zero]
lemma StartsAfter.plus (h : X.StartsAfter n x) {y} (l : X.StartsAfter n y) :
    X.StartsAfter n (x+y) := fun i e => by rw [map_add,h i e,l i e,add_zero]
lemma StartsAfter.scale (h : X.StartsAfter n x) (r : R) : X.StartsAfter n (r • x) :=
  fun i e => by rw [map_smul,h i e,smul_zero]

lemma upper_zero (X : Ch R) (x) : X.upper 0 x = x :=
  StartsAfter.fix (fun i h => False.elim (Nat.not_lt_zero i h))
lemma upper_step (X : Ch R) (s x) : X.upper s x = X.p s x + X.upper (s+1) x := by
  apply eq_grades
  intro i
  rw [p_upper,map_add,pp,p_upper]
  by_cases h : i=s
  · subst i;simp
  · rw [ite_eq_right h,zero_add];split_ifs <;> first | rfl | omega
lemma d_upper (X : Ch R) (s x) : X.d (X.upper (s+1) x) = X.upper s (X.d x) := by
  apply eq_grades
  intro i
  rw [←ds,p_upper,p_upper]
  split_ifs <;> first | exact X.ds _ _ | exact map_zero _ | omega

def shade (X : Ch R) (s : ℕ) := (X.side (s % 2)).subtype.comp (X.toSide (s % 2))

lemma p_shade (X : Ch R) (s i x) :
    X.p i (X.shade s x) = if i % 2=s % 2 then X.p i x else 0 := by
  simp only [shade,LinearMap.comp_apply,Submodule.subtype_apply,toSide,
    LinearMap.codRestrict_apply,LinearMap.sum_apply,map_sum]
  by_cases hi : X.top < i
  · simp [X.high hi]
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · split <;> simp [pp]
  intro j _ h
  split <;> simp [pp,Ne.symm h]

lemma shade_pair (X : Ch R) (s x) : X.shade s x + X.shade (s+1) x = x := by
  apply eq_grades;intro i
  rw [map_add,p_shade,p_shade]
  split_ifs <;> first | omega | simp

lemma shade_same (X : Ch R) (s x) : X.shade s (X.shade s x) = X.shade s x :=
  congrArg (X.side _).subtype (LinearMap.congr_fun (X.toSide_retract _) _)
lemma shade_other (X : Ch R) (s x) : X.shade s (X.shade (s+1) x) = 0 := by
  have h := congrArg (X.shade s) (X.shade_pair s x)
  rw [map_add,shade_same] at h
  exact add_left_cancel (h.trans (add_zero _).symm)
lemma shade_period (X : Ch R) (s x) : X.shade (s+1+1) x = X.shade s x := by
  unfold shade;rw [show (s+1+1) % 2=s % 2 by omega]
lemma d_shade (X : Ch R) (s x) : X.d (X.shade (s+1) x) = X.shade s (X.d x) := by
  apply eq_grades;intro i
  rw [←ds,p_shade,p_shade]
  split_ifs <;> first | exact X.ds _ _ | exact map_zero _ | omega
lemma shade_d (X : Ch R) (s x) : X.shade (s+1) (X.d x) = X.d (X.shade s x) := by
  rw [←d_shade,shade_period]
lemma StartsAfter.shade (h : X.StartsAfter n x) (s) : X.StartsAfter n (X.shade s x) :=
  fun i e => by simp [p_shade,h i e]
lemma StartsAfter.next (h : X.StartsAfter n x) : X.StartsAfter (n+1) (X.shade (n+1) x) := by
  intro i e
  rw [p_shade];split
  · exact h _ (by omega)
  · rfl

lemma Base.upper (a : Base σ X A) (s x) : A.upper s (a.f x) = a.f (X.upper s x) := by
  apply eq_grades;intro i
  rw [p_upper,a.p,a.p,p_upper]
  split <;> simp
lemma Base.shade (a : Base σ X A) (s x) : A.shade s (a.f x) = a.f (X.shade s x) := by
  apply eq_grades;intro i
  rw [p_shade,a.p,a.p,p_shade]
  split <;> simp

end Serre.Ch
end
end

section
open Function Module Finset Finsupp
universe u
noncomputable section
namespace Serre.Ch.Stack
variable {R : Type u} [CommRing R] (X : Ch R) (s : ℕ) (t : R)

def step (i : ℕ) := X.d + ((-1:R)^(i+1)*t) • X.shade (s+i+1)
lemma step_apply (i x) : step X s t i x =
    X.d x + ((-1:R)^(i+1)*t) • X.shade (s+i+1) x := rfl
lemma step_step (i x) : step X s t i (step X s t (i+1) x) = 0 := by
  rw [step_apply,step_apply,←Nat.add_assoc s i 1,map_add,X.dd,zero_add,map_smul,
    d_shade,map_add,map_smul,shade_other,smul_zero,add_zero,←add_smul,←add_mul,
    pow_succ _ (i+1),mul_neg_one,neg_add_cancel,zero_mul,zero_smul]

lemma step_ok (i) {x} (h : X.StartsAfter (s+i+1) x) :
    X.StartsAfter (s+i) (step X s t i x) :=
  h.d.plus (((h.shade _).weaken (Nat.le_succ _)).scale _)

abbrev Rows (X : Ch R) := ℕ →₀ X.V
def pr (i : ℕ) : Module.End R (Rows X) :=
  (lsingle i).comp ((X.upper (s+i)).comp (lapply i))
def bd : ℕ → Module.End R (Rows X)
  | 0 => 0
  | i+1 => (lsingle i).comp ((step X s t i).comp (lapply (i+1)))

lemma pr_apply (i) (z) : pr X s i z = single i (X.upper (s+i) (z i)) := rfl
lemma bd_apply (i) (z) : bd X s t (i+1) z = single i (step X s t i (z (i+1))) := rfl
lemma pr_high (i) (h : X.top < i) (z) : pr X s i z = 0 := by
  rw [pr_apply,(X.upper_starts _ _).last (by omega),single_zero]

lemma pieces : Pieces X.top (pr X s) (bd X s t) := by
  constructor
  · intro i j z
    rw [pr_apply,pr_apply,single_apply]
    split
    · next h => subst i;rw [ite_eq_left rfl,(X.upper_starts _ _).fix]
    · next h => rw [ite_eq_right (Ne.symm h),map_zero,single_zero]
  · exact pr_high X s
  · rintro (_|i) z
    · rfl
    · rw [bd_apply,bd_apply,single_eq_same,step_step,single_zero]
  · rintro (_|i) z
    · change pr X s 0 0 = 0
      exact map_zero _
    simp only [Nat.add_sub_cancel,pr_apply,bd_apply,single_eq_same,←Nat.add_assoc s i 1]
    rw [(step_ok X s t _ (X.upper_starts _ _)).fix]
  · intro z;rfl

abbrev big := Pieces.allp X.top (pr X s)
abbrev Tot := LinearMap.range (big X s)
instance : Module.Finite R (Tot X s) := by
  let I := (range (X.top+1) : Set ℕ)
  let B := Finsupp.supported X.V R I
  let e : B ≃ₗ[R] (I →₀ X.V) := Finsupp.supportedEquivFinsupp I
  have : Finite I := by unfold I;infer_instance
  have : Module.Finite R B := Module.Finite.equiv e.symm
  let f := (big X s).rangeRestrict.comp B.subtype
  apply Module.Finite.of_surjective f
  rintro ⟨z,y,rfl⟩
  have h : big X s y ∈ B := by
    rw [big,Pieces.allp,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i hi
    rw [pr_apply];exact Finsupp.single_mem_supported _ _ hi
  exact ⟨⟨_,h⟩,Subtype.ext ((pieces X s 0).fixed ⟨_,y,rfl⟩)⟩

abbrev obj := (pieces X s t).obj
abbrev inc : (obj X s t).V →ₗ[R] Rows X := (Tot X s).subtype
abbrev tot : Rows X →ₗ[R] (obj X s t).V := (big X s).rangeRestrict

lemma inc_inj : Injective (inc X s t) := Subtype.val_injective
lemma inc_p (i) (x) : inc X s t ((obj X s t).p i x) = pr X s i (inc X s t x) := rfl
lemma inc_tot (x) : inc X s t (tot X s t x) = big X s x := rfl
lemma tot_inc (x) : tot X s t (inc X s t x) = x := Subtype.ext ((pieces X s t).fixed x)

def put (i : ℕ) : X.V →ₗ[R] (obj X s t).V :=
  (tot X s t).comp ((lsingle i).comp (X.upper (s+i)))

lemma inc_put (i x) : inc X s t (put X s t i x) = single i (X.upper (s+i) x) := by
  have he := (pieces X s t).fix i (single i x)
  rw [pr_apply,single_eq_same] at he
  exact he

lemma put_at (i x) : (obj X s t).At i (put X s t i x) := by
  apply inc_inj
  rw [inc_p,inc_put,pr_apply,single_eq_same,(X.upper_starts _ _).fix]

lemma put_d (i) {x} (h : X.StartsAfter (s+i+1) x) :
    (obj X s t).d (put X s t (i+1) x) = put X s t i (step X s t i x) := by
  apply inc_inj
  have he := (pieces X s t).diff (i+1) (single (i+1) x)
  rw [pr_apply,single_eq_same,bd_apply,single_eq_same,←Nat.add_assoc s i 1,h.fix] at he
  change Pieces.alld _ _ _ (inc X s t (put X s t (i+1) x)) = _
  rw [inc_put,inc_put,←Nat.add_assoc s i 1,h.fix,(step_ok X s t _ h).fix,he]

lemma at_put {i z} (h : (obj X s t).At i z) :
    ∃ x, X.StartsAfter (s+i) x ∧ put X s t i x = z := by
  let x := X.upper (s+i) (inc X s t z i)
  have h' : X.StartsAfter (s+i) x := X.upper_starts _ _
  refine ⟨x,h',inc_inj _ _ _ ?_⟩
  rw [inc_put,h'.fix]
  exact congrArg (inc X s t) h

end Serre.Ch.Stack
end
end

section
open Function Module Finset Finsupp
universe u
noncomputable section
namespace Serre.Ch.Stack
variable {R S : Type u} [CommRing R] [CommRing S] {X : Ch R} {A : Ch S}
  {σ : R →+* S} (a : Base σ X A) (s : ℕ) (t : R)

lemma at_upper {i x} (h : X.StartsAfter i x) : A.StartsAfter i (a.f x) :=
  fun j hj => by rw [a.p,h j hj,map_zero]

lemma big_apply (X : Ch R) (s i) (z : Rows X) : big X s z i = X.upper (s+i) (z i) := by
  rw [big,Pieces.allp,LinearMap.sum_apply]
  change (lapply i : Rows X →ₗ[R] X.V) _ = _
  rw [map_sum]
  simp only [lapply_apply]
  by_cases hi : X.top < i
  · rw [(X.upper_starts _ _).last (by omega)]
    apply Finset.sum_eq_zero
    intro j hj
    rw [pr_apply,single_eq_of_ne (by rw [mem_range] at hj;omega)]
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)),pr_apply,single_eq_same]
  intro j _ hj
  rw [pr_apply,single_eq_of_ne (Ne.symm hj)]

abbrev rows := mapRange.linearMap (α:=ℕ) a.f
lemma rows_apply (z i) : rows a z i = a.f (z i) := rfl
lemma rows_big (z) : big A s (rows a z) = rows a (big X s z) := by
  ext i
  change big A s (rows a z) i = a.f (big X s z i)
  rw [big_apply,big_apply,rows_apply,a.upper]

def lift := (tot A s (σ t)).comp ((rows a).comp (inc X s t))

lemma inc_lift (z) : inc A s (σ t) (lift a s t z) = rows a (inc X s t z) := by
  rw [lift,LinearMap.comp_apply,LinearMap.comp_apply,inc_tot,rows_big,
    show big X s (inc X s t z) = inc X s t z from (pieces X s t).fixed z]
lemma lift_tot (z) : tot A s (σ t) (rows a z) = lift a s t (tot X s t z) := by
  apply inc_inj
  rw [inc_lift,inc_tot,inc_tot,rows_big]
lemma lift_put (i x) : lift a s t (put X s t i x) = put A s (σ t) i (a.f x) := by
  apply inc_inj
  rw [inc_lift,inc_put,inc_put,a.upper,rows,mapRange.linearMap_apply,mapRange_single]

def base : Base σ (obj X s t) (obj A s (σ t)) where
  f := lift a s t
  free := (a.free.finsupp ℕ).retract (inc X s t) (tot X s t) (inc A s (σ t)) (tot A s (σ t)) _
    (tot_inc _ _ _) (tot_inc _ _ _) (inc_lift a s t) (lift_tot a s t)
  p i z := by
    apply inc_inj
    rw [inc_lift,inc_p,inc_lift,inc_p,pr_apply,pr_apply,rows_apply,a.upper,rows,mapRange.linearMap_apply,
      mapRange_single]
  d z := by
    refine (obj X s t).induction (fun y => (obj A s (σ t)).d (lift a s t y) =
      lift a s t ((obj X s t).d y)) (by simp) (by intros; simp_all only [map_add]) ?_ z
    intro i y hy
    obtain ⟨x,hx,rfl⟩ := at_put X s t hy
    rw [lift_put]
    cases i with
    | zero => rw [(put_at _ _ _ _ _).d_zero,(put_at _ _ _ _ _).d_zero,map_zero]
    | succ i =>
      rw [←Nat.add_assoc s i 1] at hx
      rw [put_d _ _ _ i (at_upper a hx),put_d _ _ _ i hx,lift_put,step_apply,step_apply,
        a.d,a.shade,map_add a.f,map_smulₛₗ a.f,map_mul,map_pow,map_neg,map_one]

end Serre.Ch.Stack
end
end

section
open Function Module Finset Finsupp
universe u
noncomputable section
namespace Serre.Ch.Stack
variable {R : Type u} [CommRing R] (X : Ch R)

lemma put_upper (s t i x) : put X s t i (X.upper (s+i) x) = put X s t i x := by
  apply inc_inj
  rw [inc_put,inc_put,(X.upper_starts _ _).fix]

lemma put_d_zero (s i x) :
    (obj X s 0).d (put X s 0 (i+1) x) = put X s 0 i (X.d x) := by
  rw [←put_upper X s 0 (i+1) x,←Nat.add_assoc s i 1,put_d _ _ _ i (X.upper_starts _ _),
    step_apply,mul_zero,zero_smul,add_zero,d_upper,put_upper]

def headRow := ∑ i ∈ range (X.top+1),
  (X.p i).comp ((lapply i).comp (inc X 0 0))
def splitRows := (headRow X).prod ((tot X 1 0).comp (inc X 0 0))

lemma p_head (z i) : X.p i (headRow X z) = X.p i (inc X 0 0 z i) := by
  by_cases hi : X.top < i
  · rw [X.high hi,X.high hi]
  simp only [headRow,LinearMap.sum_apply,LinearMap.comp_apply,lapply_apply,map_sum,X.pp]
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)),ite_eq_left rfl]
  intro j _ h;rw [ite_eq_right h.symm]

lemma rows_split (z i) :
    inc X 1 0 (splitRows X z).2 i = X.upper (i+1) (inc X 0 0 z i) := by
  change big X 1 (inc X 0 0 z) i = _
  rw [big_apply,add_comm 1 i]

lemma split_put (i x) :
    splitRows X (put X 0 0 i x) = (X.p i x,put X 1 0 i x) := by
  apply Prod.ext
  · change headRow X (put X 0 0 i x) = _
    apply eq_grades;intro j
    rw [p_head,inc_put,single_apply]
    change _ = X.p j (X.p i x)
    by_cases h : i=j
    · subst j;rw [ite_eq_left rfl,p_upper,zero_add,ite_eq_left le_rfl,pp,ite_eq_left rfl]
    · rw [ite_eq_right h,map_zero,pp,ite_eq_right (Ne.symm h)]
  apply inc_inj
  ext j
  rw [rows_split,inc_put]
  change _ = inc X 1 0 (put X 1 0 i x) j
  rw [inc_put,single_apply,single_apply]
  split
  · next h =>
    subst j
    rw [zero_add,add_comm 1 i]
    apply eq_grades;intro k
    rw [p_upper,p_upper,p_upper]
    split_ifs <;> first | rfl | omega
  · exact map_zero _

lemma map_split : (obj X 0 0).Map (duo X (obj X 1 0)) (splitRows X) := by
  constructor
  · intro i z hz
    obtain ⟨x,_,rfl⟩ := at_put _ _ _ hz
    rw [split_put]
    exact duo_at.mpr ⟨X.at_p _ _,put_at ..⟩
  intro z
  refine (obj X 0 0).induction (fun z => (duo X (obj X 1 0)).d (splitRows X z) =
    splitRows X ((obj X 0 0).d z)) (by simp) (by intros; simp_all only [map_add]) ?_ z
  intro i z hz
  obtain ⟨x,_,rfl⟩ := at_put _ _ _ hz
  rw [split_put,duo_d]
  cases i with
  | zero => rw [X.dz,(put_at ..).d_zero,(put_at ..).d_zero,map_zero];rfl
  | succ i => rw [X.ds,put_d_zero,put_d_zero,split_put]

lemma split_inj : Injective (splitRows X) := by
  rw [injective_iff_map_eq_zero]
  intro z h
  apply inc_inj
  rw [map_zero];ext i
  have hh : headRow X z = 0 := congrArg Prod.fst h
  have hc := rows_split X z i
  rw [h,Prod.snd_zero,map_zero,Finsupp.zero_apply] at hc
  have hp := p_head X z i
  rw [hh,map_zero] at hp
  have hw := (pieces X 0 0).fixed z
  have ht : big X 0 (inc X 0 0 z) i = inc X 0 0 z i := congrArg (fun f : Rows X => f i) hw
  rw [big_apply,zero_add,upper_step,←hp,←hc,zero_add] at ht
  exact ht.symm

lemma split_sur : Surjective (splitRows X) := by
  let W := LinearMap.range (splitRows X)
  have h (i x) : (X.p i x,put X 1 0 i x) ∈ W := ⟨_,split_put X _ _⟩
  have ha (x : X.V) : (x,0) ∈ W := by
    refine X.induction (fun x => (x,0) ∈ W) (W.zero_mem) ?_ ?_ x
    · intro x y hx hy
      simpa only [Prod.mk_add_mk,zero_add] using W.add_mem hx hy
    intro i x hx
    have he : put X 1 0 i x = 0 := by
      apply inc_inj
      rw [inc_put,map_zero]
      suffices X.upper (1+i) x = 0 by rw [this,single_zero]
      apply eq_grades;intro j
      rw [p_upper,hx.apply,map_zero]
      split_ifs <;> first | rfl | omega
    simpa only [he,show X.p i x = x from hx] using h i x
  have hb (z : (obj X 1 0).V) : (0,z) ∈ W := by
    refine (obj X 1 0).induction (fun z => (0,z) ∈ W) W.zero_mem ?_ ?_ z
    · intro z w hz hw
      simpa only [Prod.mk_add_mk,zero_add] using W.add_mem hz hw
    intro i z hz
    obtain ⟨x,hx,rfl⟩ := at_put _ _ _ hz
    simpa only [hx i (by omega)] using h i x
  rintro ⟨x,y⟩
  have hxy : (x,y) ∈ W := by
    simpa only [Prod.mk_add_mk,zero_add,add_zero] using W.add_mem (ha x) (hb y)
  exact hxy

def split : (obj X 0 0).Iso (duo X (obj X 1 0)) :=
  ⟨LinearEquiv.ofBijective _ ⟨split_inj X,split_sur X⟩,map_split X⟩

end Serre.Ch.Stack
end
end

section
open Function Module Finset
universe u
noncomputable section
namespace Serre.Ch.Stack
variable {K : Type u} [Field K] {X : Ch K} {s : ℕ} {t : K}

lemma solve {n x} (h : X.StartsAfter n x) {u : K} (hu : u = 0 → X.Acyclic)
    (e : X.d x = u • X.shade n x) :
    ∃ y, X.StartsAfter (n+1) y ∧ X.d y + u • X.shade (n+1) y = x := by
  by_cases he : u = 0
  · subst u
    have hv := hu rfl
    obtain ⟨k,hk,hh⟩ := (Map.id X).null_of_zero (fun _ => hv _)
      (fun _ => @Subsingleton.elim _ (hv 0) _ _)
    rw [zero_smul] at e
    refine ⟨k x,Raises.incr (h:=k) hk h,?_⟩
    rw [zero_smul,add_zero]
    simpa only [e,map_zero,add_zero,LinearMap.id_apply] using hh x
  refine ⟨u⁻¹ • X.shade (n+1) x,h.next.scale _,?_⟩
  rw [map_smul,d_shade,e,map_smul,shade_same,inv_smul_smul₀ he,map_smul,shade_same,
    smul_inv_smul₀ he,shade_pair]

lemma put_inj {i x y} (hx : X.StartsAfter (s+i) x) (hy : X.StartsAfter (s+i) y)
    (he : put X s t i x = put X s t i y) : x = y := by
  have h := congrArg (inc X s t) he
  rw [inc_put,inc_put,hx.fix,hy.fix] at h
  simpa only [Finsupp.single_eq_same] using congrArg (fun z : Rows X => z i) h

lemma clean (h : t=0 → X.Acyclic) (s : ℕ) : (obj X s t).Concentrated := by
  intro i
  apply ((obj X s t).H_subsingleton_iff (i+1)).mpr
  intro z hz he
  obtain ⟨x,hx,rfl⟩ := at_put _ _ _ hz
  rw [←Nat.add_assoc s i 1] at hx
  rw [put_d X s t i hx] at he
  have he' := put_inj (step_ok X s t i hx) (y:=0) (fun _ _ => map_zero _)
    (he.trans (map_zero _).symm)
  let u := (-1:K)^(i+1+1)*t
  have hv : u=0 → X.Acyclic := fun hu => h ((mul_eq_zero.mp hu).resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  have hw : X.d x = u • X.shade (s+i+1) x := by
    rw [step_apply] at he'
    rw [eq_neg_of_add_eq_zero_left he']
    simp only [u,pow_succ _ (i+1),mul_neg_one,neg_mul,neg_smul]
  obtain ⟨y,hy,eq⟩ := solve hx hv hw
  refine ⟨put X s t (i+1+1) y,?_⟩
  rw [Nat.add_assoc s i 1] at hy eq
  rw [put_d _ _ _ _ hy,step_apply,eq]

def quotient (X : Ch K) (s : ℕ) (t : K) :=
  (obj X s t).eta.comp (put X s t 0)

lemma q_surj (X : Ch K) (s : ℕ) (t : K) : Surjective (quotient X s t) := by
  intro z
  obtain ⟨y,rfl⟩ := (obj X s t).eta_surj z
  obtain ⟨x,_,h⟩ := at_put _ _ _ ((obj X s t).at_p 0 y)
  exact ⟨x,by rw [quotient,LinearMap.comp_apply,h,eta_proj]⟩

lemma forget (h : s ≤ 1) (x : X.V) :
    X.d (X.upper s x) = X.d x ∧ X.shade s (X.upper s x) = X.shade s x := by
  obtain _|s := s
  · rw [upper_zero];exact ⟨rfl,rfl⟩
  have : s = 0 := by omega
  subst s
  constructor
  · rw [d_upper,upper_zero]
  apply eq_grades;intro i
  rw [p_shade,p_upper,p_shade];split_ifs <;> first | rfl | omega

lemma q_zero (hs : s ≤ 1) (h : t=0 → X.Acyclic) (x : X.V) :
    quotient X s t x = 0 ↔ X.d x = -t • X.shade s x := by
  rw [quotient,LinearMap.comp_apply,(obj X s t).eta_zero (put_at _ _ _ _ _)]
  have hh : X.StartsAfter (s+0) (X.upper s x) := X.upper_starts _ _
  obtain ⟨hd,hv⟩ := forget hs x
  constructor
  · rintro ⟨y,hy⟩
    have he : (obj X s t).d ((obj X s t).p 1 y) = put X s t 0 x := by
      rw [(obj X s t).ds 0,hy]
      exact put_at _ _ _ _ _
    obtain ⟨w,hw,ew⟩ := at_put _ _ _ ((obj X s t).at_p 1 y)
    rw [←ew,put_d _ _ _ 0 hw,←put_upper X s t 0 x] at he
    have he' := put_inj (step_ok X s t 0 hw) hh he
    rw [←hd,←hv,←he',step_apply,Nat.add_zero,pow_one,neg_one_mul,map_add,X.dd,zero_add,
      map_smul,d_shade,map_add,map_smul,shade_other,smul_zero,add_zero]
  intro he
  rw [←hd,←hv] at he
  obtain ⟨y,hy,eq⟩ := solve hh (u:= -t) (fun e => h (neg_eq_zero.mp e)) he
  refine ⟨put X s t 1 y,?_⟩
  rw [put_d _ _ _ 0 hy,step_apply,pow_one,neg_one_mul,eq]
  exact put_upper X s t 0 x

def probe {K : Type u} [CommRing K] (X : Ch K) (s : ℕ) (v : K) := (X.shade s).comp (LinearMap.id + v • X.d)

lemma probe_apply {K : Type u} [CommRing K] (X : Ch K) (s : ℕ) (v : K) (x) :
    probe X s v x = X.shade s (x + v • X.d x) := rfl

lemma q_probe (hs : s ≤ 1) (ht : t ≠ 0) (x : X.V) :
    quotient X s t x = 0 ↔ probe X s t⁻¹ x = 0 := by
  rw [q_zero hs (fun e => (ht e).elim),probe_apply,map_add,map_smul]
  constructor
  · intro h
    rw [h,map_smul,shade_same,neg_smul,smul_neg,inv_smul_smul₀ ht,add_neg_cancel]
  intro h
  have e := congrArg X.d h
  rw [map_add,←shade_d,map_smul,←shade_d,X.dd,map_zero,smul_zero,add_zero,map_zero] at e
  have hd := X.shade_pair s (X.d x)
  rw [e,add_zero] at hd
  rw [hd] at h
  rw [eq_neg_of_add_eq_zero_left h,neg_smul,smul_neg,smul_inv_smul₀ ht,neg_neg]

end Serre.Ch.Stack
end
end

end SerrePositiveModulesAux
