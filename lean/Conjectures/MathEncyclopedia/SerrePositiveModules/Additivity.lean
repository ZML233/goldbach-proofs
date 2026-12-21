import Conjectures.MathEncyclopedia.SerrePositiveModules.Resolutions

-- SPDX-License-Identifier: Apache-2.0
namespace SerrePositiveModulesAux

section
/-
Adapted for version 4.36 from lefttosolve2/open-math-agents (Apache-2.0)
proofs/SerreMultiplicityConjectures.intersectionMultiplicity_pos_of_unramified.R1.H2.lean
Unramified proof credited to treybeathard-jpg and mattdorman.
Names expanded, declarations reorganized and universe levels generalized.
-/

open IsLocalRing Module Ideal TensorProduct CategoryTheory Limits MonoidalCategory Pointwise Function

universe u

namespace Serre
section ChangeOfRings

/-- Finite-length additivity in `ℕ` for a short exact sequence. -/
lemma length_nat_add_of_exact {R : Type u} [CommRing R]
    {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (hA : Module.length R A ≠ ⊤) (hC : Module.length R C ≠ ⊤) :
    Module.length R B ≠ ⊤ ∧
      (Module.length R B).toNat = (Module.length R A).toNat + (Module.length R C).toNat := by
  have heq := Module.length_eq_add_of_exact f g hf hg hex
  rw [← ENat.natCast_toNat hA, ← ENat.natCast_toNat hC, ← Nat.cast_add] at heq
  rw [heq]
  exact ⟨ENat.natCast_ne_top _, ENat.toNat_natCast _⟩

/-- If `A → B → C` is exact at `B` and both `A` and `C` have finite length, then `B` has finite
length equal to `ℓ(range f) + ℓ(range g)`. -/
lemma length_nat_of_exact_middle {R : Type u} [CommRing R]
    {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hex : Function.Exact f g)
    (hA : Module.length R A ≠ ⊤) (hC : Module.length R C ≠ ⊤) :
    Module.length R B ≠ ⊤ ∧
      Module.length R (LinearMap.range f) ≠ ⊤ ∧
      Module.length R (LinearMap.range g) ≠ ⊤ ∧
      (Module.length R B).toNat =
        (Module.length R (LinearMap.range f)).toNat +
          (Module.length R (LinearMap.range g)).toNat := by
  have hrf_le : Module.length R (LinearMap.range f) ≤ Module.length R A :=
    Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have hrf_fin : Module.length R (LinearMap.range f) ≠ ⊤ :=
    ne_top_of_le_ne_top hA hrf_le
  have hrg_le : Module.length R (LinearMap.range g) ≤ Module.length R C :=
    Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.subtype_injective _)
  have hrg_fin : Module.length R (LinearMap.range g) ≠ ⊤ :=
    ne_top_of_le_ne_top hC hrg_le
  have hker_eq : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hex
  have hkeq : Module.length R (LinearMap.ker g) = Module.length R (LinearMap.range f) :=
    (LinearEquiv.ofEq _ _ hker_eq).length_eq
  have hker_fin : Module.length R (LinearMap.ker g) ≠ ⊤ := hkeq ▸ hrf_fin
  have hB := length_nat_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
    (Submodule.subtype_injective _) g.surjective_rangeRestrict
    (fun b => by
      constructor
      · intro hb
        have hb0 : g b = 0 := congrArg Subtype.val hb
        exact ⟨⟨b, hb0⟩, rfl⟩
      · rintro ⟨⟨b, hb⟩, rfl⟩
        exact Subtype.ext hb)
    hker_fin hrg_fin
  refine ⟨hB.1, hrf_fin, hrg_fin, ?_⟩
  rw [hB.2, hkeq]

end ChangeOfRings

noncomputable def torMapLeft {R:Type u} [CommRing R]
  {A B:Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (f:A →ₗ[R] B) (N:Type u) [AddCommGroup N] [Module R N] (i : ℕ) :
  torMod R A N i →ₗ[R] torMod R B N i :=
 (((Tor (ModuleCat.{u} R) i).map (ModuleCat.ofHom f)).app (ModuleCat.of R N)).hom
lemma tor_les_left {R:Type u} [CommRing R]
  {A B C:Type u} [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (i:A →ₗ[R] B) (p:B →ₗ[R] C)
  (hi:Injective i) (hp:Surjective p)
  (hip:LinearMap.range i=LinearMap.ker p)
  (N:Type u) [AddCommGroup N] [Module R N] :
  ∃ δ : ∀ n : ℕ,torMod R C N (n+1) →ₗ[R] torMod R A N n,(∀ n,Function.Exact (δ n) (torMapLeft i N n))∧(∀ n,Function.Exact (torMapLeft i N n) (torMapLeft p N n))∧(∀ n,Function.Exact (torMapLeft p N (n+1)) (δ n)):=by
 let PN:=projectiveResolution (ModuleCat.of R N);let FA:=(tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R A);let FB:=(tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R B);let FC:=(tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R C);let KA:=(FA.mapHomologicalComplex (ComplexShape.down ℕ)).obj PN.complex;let KB:=(FB.mapHomologicalComplex (ComplexShape.down ℕ)).obj PN.complex
 let KC:=(FC.mapHomologicalComplex (ComplexShape.down ℕ)).obj PN.complex;let ηi:FA ⟶ FB:=(tensoringLeft (ModuleCat.{u} R)).map (ModuleCat.ofHom i);let ηp:FB ⟶ FC:=(tensoringLeft (ModuleCat.{u} R)).map (ModuleCat.ofHom p);let fi:KA ⟶ KB:=(NatTrans.mapHomologicalComplex ηi (ComplexShape.down ℕ)).app PN.complex
 let fp:KB ⟶ KC:=(NatTrans.mapHomologicalComplex ηp (ComplexShape.down ℕ)).app PN.complex
 have q5:(fi ≫ fp)=0:=by
  apply HomologicalComplex.hom_ext;intro n
  have hpi:p.comp i=0:=by
   ext a;rw [LinearMap.comp_apply,LinearMap.zero_apply,← LinearMap.mem_ker,← hip];exact ⟨a,rfl⟩
  apply ModuleCat.hom_ext;apply TensorProduct.ext';intro a y;change p (i a) ⊗ₜ[R] y=0;have : p (i a)=0:=LinearMap.congr_fun hpi a;rw [this,zero_tmul]
 let S:ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ):=ShortComplex.mk fi fp q5
 have q3:S.ShortExact:=by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact;intro n;have q1:Module.Projective R (PN.complex.X n):=ModuleCat.projective_of_module_projective (P:=PN.complex.X n);have q2:Module.Flat R (PN.complex.X n):=inferInstance
  have q4:Mono (S.map (HomologicalComplex.eval _ _ n)).f:=by
   rw [ModuleCat.mono_iff_injective];exact Module.Flat.rTensor_preserves_injective_linearMap i hi
  have q7:Epi (S.map (HomologicalComplex.eval _ _ n)).g:=by
   rw [ModuleCat.epi_iff_surjective];exact LinearMap.rTensor_surjective (PN.complex.X n) hp
  have hex:(S.map (HomologicalComplex.eval _ _ n)).Exact:=by
   rw [ShortComplex.moduleCat_exact_iff];intro x hx;exact (rTensor_exact (PN.complex.X n) (LinearMap.exact_iff.mpr hip.symm) hp x).mp hx
  exact { exact:=hex,mono_f:=q4,epi_g:=q7 }
 let eA (n : ℕ) : torMod R A N n ≅ KA.homology n:=PN.isoLeftDerivedObj FA n;let eB (n : ℕ) : torMod R B N n ≅ KB.homology n:=PN.isoLeftDerivedObj FB n;let eC (n : ℕ) : torMod R C N n ≅ KC.homology n:=PN.isoLeftDerivedObj FC n;let δ (n : ℕ) : torMod R C N (n+1) →ₗ[R] torMod R A N n:=((eC (n+1)).hom ≫ q3.δ (n+1) n rfl ≫ (eA n).inv).hom
 have q0:∀ {X Y:Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
   (f:X →ₗ[R] Y) (n : ℕ) (x:torMod R X N n),
   let FX:=(tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R X);let FY:=(tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R Y);let η : FX ⟶ FY:=(tensoringLeft (ModuleCat.{u} R)).map (ModuleCat.ofHom f);let φ := (NatTrans.mapHomologicalComplex η (ComplexShape.down ℕ)).app PN.complex
   (PN.isoLeftDerivedObj FY n).hom.hom (torMapLeft f N n x)=(HomologicalComplex.homologyMap φ n).hom ((PN.isoLeftDerivedObj FX n).hom.hom x):=by
  intro X Y _ _ _ _ f n x FX FY η φ;have h0:=ProjectiveResolution.leftDerived_app_eq η PN n
  have h1:CategoryStruct.comp ((NatTrans.leftDerived η n).app (ModuleCat.of R N))
    (PN.isoLeftDerivedObj FY n).hom =
    CategoryStruct.comp (PN.isoLeftDerivedObj FX n).hom
     ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) n).map φ):=by
   rw [h0,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact congrArg (fun ψ : torMod R X N n ⟶ ((FY.mapHomologicalComplex _).obj PN.complex).homology n =>
   ψ.hom x) h1
 have htor_i (n : ℕ) (x:torMod R A N n) :
   (eB n).hom.hom (torMapLeft i N n x)=(HomologicalComplex.homologyMap S.f n).hom ((eA n).hom.hom x) :=
  q0 i n x
 have htor_p (n : ℕ) (x:torMod R B N n) :
   (eC n).hom.hom (torMapLeft p N n x)=(HomologicalComplex.homologyMap S.g n).hom ((eB n).hom.hom x) :=
  q0 p n x
 have iso_hom_inv {X Y:ModuleCat.{u} R} (e:X ≅ Y) (y:Y) : e.hom.hom (e.inv.hom y)=y :=
  congrArg (fun φ : Y ⟶ Y => φ.hom y) e.inv_hom_id
 have iso_inv_hom {X Y:ModuleCat.{u} R} (e:X ≅ Y) (x:X) : e.inv.hom (e.hom.hom x)=x :=
  congrArg (fun φ : X ⟶ X => φ.hom x) e.hom_inv_id
 refine ⟨δ,?_,?_,?_⟩
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (q3.homology_exact₁ (n+1) n rfl)
  have h1:torMapLeft i N n x=0↔(HomologicalComplex.homologyMap S.f n).hom ((eA n).hom.hom x)=0:=by
   rw [← htor_i n x];exact (eB n).toLinearEquiv.map_eq_zero_iff.symm
  rw [h1];constructor
  ·
   intro hx;obtain ⟨y,hy⟩:=hex ((eA n).hom.hom x) hx
   refine ⟨(eC (n+1)).inv.hom y,?_⟩
   change (eA n).inv.hom ((q3.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom ((eC (n+1)).inv.hom y)))=x;rw [iso_hom_inv (eC (n+1)) y,hy];exact iso_inv_hom (eA n) x
  ·
   rintro ⟨z,rfl⟩
   have q6:=congrArg (fun φ : S.X₃.homology (n+1) ⟶ S.X₂.homology n =>
    φ.hom ((eC (n+1)).hom.hom z)) (q3.δ_comp (n+1) n rfl)
   change (HomologicalComplex.homologyMap S.f n).hom
    ((eA n).hom.hom ((eA n).inv.hom ((q3.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom z))))=0
   rw [iso_hom_inv (eA n)];exact q6
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (q3.homology_exact₂ n)
  have h1:torMapLeft p N n x=0↔(HomologicalComplex.homologyMap S.g n).hom ((eB n).hom.hom x)=0:=by
   rw [← htor_p n x];exact (eC n).toLinearEquiv.map_eq_zero_iff.symm
  rw [h1];constructor
  ·
   intro hx;obtain ⟨y,hy⟩:=hex ((eB n).hom.hom x) hx
   refine ⟨(eA n).inv.hom y,?_⟩
   apply (eB n).toLinearEquiv.injective;change (eB n).hom.hom (torMapLeft i N n ((eA n).inv.hom y))=(eB n).hom.hom x;rw [htor_i n,iso_hom_inv (eA n) y,hy]
  ·
   rintro ⟨z,rfl⟩;rw [htor_i n]
   have hzero':(HomologicalComplex.homologyMap S.f n ≫ HomologicalComplex.homologyMap S.g n)=0:=by
    rw [← HomologicalComplex.homologyMap_comp,S.zero,HomologicalComplex.homologyMap_zero]
   exact congrArg (fun φ : S.X₁.homology n ⟶ S.X₃.homology n => φ.hom ((eA n).hom.hom z)) hzero'
 ·
  intro n x;have hex:=(ShortComplex.moduleCat_exact_iff _).mp (q3.homology_exact₃ (n+1) n rfl)
  have h1 : δ n x=0↔(q3.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom x)=0:=by
   change (eA n).inv.hom ((q3.δ (n+1) n rfl).hom ((eC (n+1)).hom.hom x))=0↔_;exact (eA n).toLinearEquiv.symm.map_eq_zero_iff
  rw [h1];constructor
  ·
   intro hx;obtain ⟨y,hy⟩:=hex ((eC (n+1)).hom.hom x) hx
   refine ⟨(eB (n+1)).inv.hom y,?_⟩
   apply (eC (n+1)).toLinearEquiv.injective;change (eC (n+1)).hom.hom (torMapLeft p N (n+1) ((eB (n+1)).inv.hom y))=(eC (n+1)).hom.hom x;rw [htor_p (n+1),iso_hom_inv (eB (n+1)) y,hy]
  ·
   rintro ⟨z,rfl⟩;rw [htor_p (n+1)]
   exact congrArg (fun φ : S.X₂.homology (n+1) ⟶ S.X₁.homology n =>
    φ.hom ((eB (n+1)).hom.hom z)) (q3.comp_δ (n+1) n rfl)
lemma torZeroEquiv_naturality_left {R:Type u} [CommRing R]
  {A B:Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (f:A →ₗ[R] B) (N:Type u) [AddCommGroup N] [Module R N] (x:torMod R A N 0) :
  torZeroEquiv R B N (torMapLeft f N 0 x)=LinearMap.rTensor N f (torZeroEquiv R A N x):=by
 let PN:=projectiveResolution (ModuleCat.of R N);let FA:=(tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R A);let FB:=(tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R B);let η : FA ⟶ FB:=(tensoringLeft (ModuleCat.{u} R)).map (ModuleCat.ofHom f)
 have hop:CategoryStruct.comp
   (HomologicalComplex.opcyclesMap ((NatTrans.mapHomologicalComplex η _).app PN.complex) 0)
   (PN.fromLeftDerivedZero' FB) =
   CategoryStruct.comp (PN.fromLeftDerivedZero' FA) (η.app (ModuleCat.of R N)):=by
  simp only [← cancel_epi (HomologicalComplex.pOpcycles _ _),HomologicalComplex.p_opcyclesMap_assoc,ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc];exact (η.naturality (PN.π.f 0)).symm
 have h1:CategoryStruct.comp ((NatTrans.leftDerived η 0).app (ModuleCat.of R N))
   (FB.fromLeftDerivedZero.app (ModuleCat.of R N)) =
   CategoryStruct.comp (FA.fromLeftDerivedZero.app (ModuleCat.of R N))
    (η.app (ModuleCat.of R N)):=by
  rw [ProjectiveResolution.fromLeftDerivedZero_eq PN FA,ProjectiveResolution.fromLeftDerivedZero_eq PN FB,ProjectiveResolution.leftDerived_app_eq η PN 0];simp only [Category.assoc,Iso.inv_hom_id_assoc];congr 1;let φ := (NatTrans.mapHomologicalComplex η (ComplexShape.down ℕ)).app PN.complex
  have hι : CategoryStruct.comp (HomologicalComplex.homologyMap φ 0)
    (HomologicalComplex.homologyι ((FB.mapHomologicalComplex _).obj PN.complex) 0) =
    CategoryStruct.comp
     (HomologicalComplex.homologyι ((FA.mapHomologicalComplex _).obj PN.complex) 0)
     (HomologicalComplex.opcyclesMap φ 0) :=
   HomologicalComplex.homologyι_naturality φ 0
  change CategoryStruct.comp (HomologicalComplex.homologyMap φ 0)
   (CategoryStruct.comp (HomologicalComplex.homologyι ((FB.mapHomologicalComplex _).obj PN.complex) 0)
    (PN.fromLeftDerivedZero' FB)) =
   CategoryStruct.comp
    (HomologicalComplex.homologyι ((FA.mapHomologicalComplex _).obj PN.complex) 0)
    (CategoryStruct.comp (PN.fromLeftDerivedZero' FA) (η.app (ModuleCat.of R N)))
  rw [← Category.assoc,hι,Category.assoc,hop]
 exact congrArg (fun φ : torMod R A N 0 ⟶ ModuleCat.of R (B ⊗[R] N) => φ.hom x) h1
lemma tor_succ_subsingleton_of_flat {R:Type u} [CommRing R]
  (M N:Type u) [AddCommGroup M] [Module R M] [Module.Flat R M]
  [AddCommGroup N] [Module R N] (i : ℕ) :
  Subsingleton (torMod R M N (i+1)):=by
 let PN:=projectiveResolution (ModuleCat.of R N);let F:=(tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R M);let e:torMod R M N (i+1) ≅ ((F.mapHomologicalComplex _).obj PN.complex).homology (i+1):=PN.isoLeftDerivedObj F (i+1)
 have hex:((F.mapHomologicalComplex _).obj PN.complex).ExactAt (i+1):=by
  rw [HomologicalComplex.exactAt_iff' _ (i+2) (i+1) i (by simp) (by simp)];rw [ShortComplex.moduleCat_exact_iff]
  have q1:Function.Exact (PN.complex.d (i+2) (i+1)).hom (PN.complex.d (i+1) i).hom:=by
   intro x;constructor
   · exact (ShortComplex.moduleCat_exact_iff _).mp (PN.exact_succ i) x
   ·
    rintro ⟨y,rfl⟩
    exact congrArg (fun φ : PN.complex.X (i+2) ⟶ PN.complex.X i => φ.hom y)
     (PN.complex.d_comp_d (i+2) (i+1) i)
  intro t ht;exact (Module.Flat.lTensor_exact M q1 t).mp ht
 have q0:IsZero (((F.mapHomologicalComplex _).obj PN.complex).homology (i+1)):=hex.isZero_homology;exact ModuleCat.isZero_iff_subsingleton.mp (IsZero.of_iso q0 e)
private lemma equivKerOfExact {R:Type u} [CommRing R]
  {A B C:ModuleCat.{u} R}
  (f:A →ₗ[R] B) (g:B →ₗ[R] C) (hf:Injective f) (hfg:Function.Exact f g) :
  Nonempty (A ≃ₗ[R] LinearMap.ker g):=by
 refine ⟨LinearEquiv.ofBijective
  {
   toFun:=fun a=>⟨f a,LinearMap.mem_ker.mpr ((hfg (f a)).mpr ⟨a,rfl⟩)⟩
   map_add':=fun x y=>Subtype.ext (map_add f x y)
   map_smul':=fun r x=>Subtype.ext (map_smul f r x) }
  ⟨fun x y h=>hf (congrArg Subtype.val h),fun ⟨b,hb⟩=>let ⟨a,ha⟩:=(hfg b).mp (LinearMap.mem_ker.mp hb);⟨a,Subtype.ext ha⟩⟩⟩
private lemma equivKerOfSquare {R:Type u} [CommRing R]
    {A B A' B':ModuleCat.{u} R}
    (f:A →ₗ[R] B) (f':A' →ₗ[R] B')
    (eA:A ≃ₗ[R] A') (eB:B ≃ₗ[R] B')
    (hsq:∀ a,eB (f a)=f' (eA a)) :
    Nonempty (LinearMap.ker f ≃ₗ[R] LinearMap.ker f') :=
  ⟨{ toFun:=fun x=>⟨eA x.1,by rw [LinearMap.mem_ker,← hsq x.1,LinearMap.mem_ker.mp x.2,map_zero]⟩
     invFun:=fun y=>⟨eA.symm y.1,by
       rw [LinearMap.mem_ker];apply eB.injective;rw [map_zero,hsq,eA.apply_symm_apply]
       exact LinearMap.mem_ker.mp y.2⟩
     map_add':=fun _ _=>Subtype.ext (map_add eA _ _)
     map_smul':=fun _ _=>Subtype.ext (map_smul eA _ _)
     left_inv:=fun _=>Subtype.ext (eA.symm_apply_apply _)
     right_inv:=fun _=>Subtype.ext (eA.apply_symm_apply _) }⟩
private lemma torSymm_step {R M N F K:Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup F] [Module R F] [Module.Projective R F] [Module.Flat R F]
  [AddCommGroup K] [Module R K]
  (incl:K →ₗ[R] F) (p:F →ₗ[R] M)
  (q1:Injective incl) (hp:Surjective p)
  (hex:LinearMap.range incl=LinearMap.ker p) :
  Nonempty (torMod R M N 1 ≃ₗ[R] torMod R N M 1) ∧
  (∀ k : ℕ,Nonempty (torMod R K N (k+1) ≃ₗ[R] torMod R N K (k+1))→Nonempty (torMod R M N (k+2) ≃ₗ[R] torMod R N M (k+2))):=by
 obtain ⟨δL,hL1,_,hL3⟩:=tor_les_left incl p q1 hp hex N;obtain ⟨δR,hR1,_,hR3⟩:=horseshoe_tor_les N incl p q1 hp hex;constructor
 ·
  have : Subsingleton (torMod R F N 1):=tor_succ_subsingleton_of_flat F N 0;have : Subsingleton (torMod R N F 1):=tor_succ_subsingleton_of_projective N F 0
  have hδL_inj:Injective (δL 0):=by
   rw [injective_iff_map_eq_zero];intro x hx;obtain ⟨y,rfl⟩:=(hL3 0 x).mp hx;rw [Subsingleton.elim y 0,map_zero]
  have hδR_inj:Injective (δR 0):=by
   rw [injective_iff_map_eq_zero];intro x hx;obtain ⟨y,rfl⟩:=(hR3 0 x).mp hx;rw [Subsingleton.elim y 0,map_zero]
  obtain ⟨eL1⟩:=equivKerOfExact (δL 0) (torMapLeft incl N 0) hδL_inj (hL1 0);obtain ⟨eR1⟩:=equivKerOfExact (δR 0) (torMap N incl 0) hδR_inj (hR1 0);let q2:torMod R K N 0 ≃ₗ[R] torMod R N K 0:=(torZeroEquiv R K N).trans ((TensorProduct.comm R K N).trans (torZeroEquiv R N K).symm);let q0:torMod R F N 0 ≃ₗ[R] torMod R N F 0:=(torZeroEquiv R F N).trans ((TensorProduct.comm R F N).trans (torZeroEquiv R N F).symm)
  have hsq:∀ x:torMod R K N 0,q0 (torMapLeft incl N 0 x)=torMap N incl 0 (q2 x):=fun x=>by
   apply (torZeroEquiv R N F).injective;rw [torZeroEquiv_naturality];simp only [q0,q2,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,torZeroEquiv_naturality_left]
   generalize torZeroEquiv R K N x=t
   induction t using TensorProduct.induction_on with
   | zero=>simp
   | tmul k n=>simp
   | add t₁ t₂ ih₁ ih₂=>simp [ih₁,ih₂]
  obtain ⟨eKer⟩:=equivKerOfSquare (torMapLeft incl N 0) (torMap N incl 0) q2 q0 hsq;exact ⟨eL1.trans (eKer.trans eR1.symm)⟩
 ·
  intro k ⟨eIH⟩;have : Subsingleton (torMod R F N (k+2)):=tor_succ_subsingleton_of_flat F N (k+1);have : Subsingleton (torMod R N F (k+2)):=tor_succ_subsingleton_of_projective N F (k+1);have : Subsingleton (torMod R F N (k+1)):=tor_succ_subsingleton_of_flat F N k;have : Subsingleton (torMod R N F (k+1)):=tor_succ_subsingleton_of_projective N F k
  have hδL_bij:Bijective (δL (k+1)):=by
   constructor
   ·
    rw [injective_iff_map_eq_zero];intro x hx;obtain ⟨y,rfl⟩:=(hL3 (k+1) x).mp hx;rw [Subsingleton.elim y 0,map_zero]
   · intro y;exact (hL1 (k+1) y).mp (Subsingleton.elim _ 0)
  have hδR_bij:Bijective (δR (k+1)):=by
   constructor
   ·
    rw [injective_iff_map_eq_zero];intro x hx;obtain ⟨y,rfl⟩:=(hR3 (k+1) x).mp hx;rw [Subsingleton.elim y 0,map_zero]
   · intro y;exact (hR1 (k+1) y).mp (Subsingleton.elim _ 0)
  exact ⟨(LinearEquiv.ofBijective (δL (k+1)) hδL_bij).trans
   (eIH.trans (LinearEquiv.ofBijective (δR (k+1)) hδR_bij).symm)⟩
lemma torSymm {R:Type u} [CommRing R] :
  ∀ (i : ℕ) (M N:Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],Nonempty (torMod R M N i ≃ₗ[R] torMod R N M i):=by
 intro i
 induction i with
 | zero =>
  intro M N _ _ _ _;exact ⟨(torZeroEquiv R M N).trans ((TensorProduct.comm R M N).trans (torZeroEquiv R N M).symm)⟩
 | succ i ih =>
  intro M N _ _ _ _;let F:=M →₀ R;let p:F →ₗ[R] M:=Finsupp.linearCombination R id
  have hp:Surjective p:=fun m =>
   ⟨Finsupp.single m 1,by
    dsimp only [p]
    rw [Finsupp.linearCombination_single,one_smul,id_eq]⟩
  let K:=LinearMap.ker p
  have q0:=torSymm_step (R:=R) (M:=M) (N:=N) (F:=F) (K := ↥K)
   K.subtype p Subtype.val_injective hp (Submodule.range_subtype K)
  cases i with
  | zero=>exact q0.1
  | succ k=>exact q0.2 k (ih (↥K) N)
lemma interMult_comm {R:Type u} [CommRing R]
  (M N:Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
  intersectionMultiplicity R M N=intersectionMultiplicity R N M:=by
 unfold intersectionMultiplicity
 refine finsum_congr fun i => ?_
 obtain ⟨e⟩:=torSymm (R:=R) i M N;rw [e.length_eq]

lemma support_subset_closedPoint_of_isFiniteLength {R : Type*} [CommRing R] [IsLocalRing R]
    {X : Type*} [AddCommGroup X] [Module R X] (h : IsFiniteLength R X) :
    Module.support R X ⊆ {IsLocalRing.closedPoint R} := by
  induction h with
  | of_subsingleton =>
    simp [Module.support_eq_empty]
  | @of_simple_quotient M _ _ N _ _ ih =>
    have hsupp := Module.support_of_exact (f := N.subtype) (g := N.mkQ)
      (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype]))
      N.injective_subtype N.mkQ_surjective
    rw [hsupp]
    refine Set.union_subset ih ?_
    obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R (M ⧸ N)›
    rw [IsLocalRing.eq_maximalIdeal hm] at e
    rw [e.support_eq]
    intro p hp
    have hle := Module.annihilator_le_of_mem_support hp
    rw [Ideal.annihilator_quotient] at hle
    simp only [Set.mem_singleton_iff]
    exact PrimeSpectrum.ext (le_antisymm (IsLocalRing.le_maximalIdeal p.isPrime.ne_top) hle)

lemma mem_support_tensorProduct_of_mem {R : Type*} [CommRing R]
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    {p : PrimeSpectrum R} (hM : p ∈ Module.support R M) (hN : p ∈ Module.support R N) :
    p ∈ Module.support R (M ⊗[R] N) := by
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hM hN ⊢
  let K := p.asIdeal.ResidueField
  have : Nontrivial (K ⊗[R] M) := hM
  have : Nontrivial (K ⊗[R] N) := hN
  have e : K ⊗[R] (M ⊗[R] N) ≃ₗ[K] (K ⊗[R] M) ⊗[K] (K ⊗[R] N) :=
    TensorProduct.AlgebraTensorModule.distribBaseChange R K M N
  refine e.toEquiv.nontrivial_congr.mpr ?_
  obtain ⟨u, hu⟩ := exists_ne (0 : K ⊗[R] M)
  obtain ⟨v, hv⟩ := exists_ne (0 : K ⊗[R] N)
  let bM := Module.Basis.ofVectorSpace K (K ⊗[R] M)
  let bN := Module.Basis.ofVectorSpace K (K ⊗[R] N)
  have hcoordM : ∃ i, bM.repr u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (bM.repr.injective (by ext i; simp [h i]))
  obtain ⟨i, hφ⟩ := hcoordM
  have hcoordN : ∃ j, bN.repr v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (bN.repr.injective (by ext j; simp [h j]))
  obtain ⟨j, hψ⟩ := hcoordN
  let φ : (K ⊗[R] M) →ₗ[K] K := bM.coord i
  let ψ : (K ⊗[R] N) →ₗ[K] K := bN.coord j
  let B : (K ⊗[R] M) ⊗[K] (K ⊗[R] N) →ₗ[K] K :=
    TensorProduct.lift (LinearMap.mk₂ K (fun x y => φ x * ψ y)
      (fun x₁ x₂ y => by simp [add_mul])
      (fun c x y => by simp [mul_assoc])
      (fun x y₁ y₂ => by simp [mul_add])
      (fun c x y => by simp [mul_left_comm]))
  refine ⟨⟨u ⊗ₜ[K] v, 0, fun h => ?_⟩⟩
  have hB : B (u ⊗ₜ[K] v) = B 0 := congrArg B h
  simp only [B, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_zero, mul_eq_zero] at hB
  rcases hB with h1 | h2
  · exact hφ h1
  · exact hψ h2

section SESAdditivity

lemma tor_length_ne_top_of_isFiniteLength_tensor
    {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (N A : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N]
    [AddCommGroup A] [Module R A] [Module.Finite R A]
    (hfin : IsFiniteLength R (N ⊗[R] A)) (i : ℕ) :
    Module.length R (torMod R N A i) ≠ ⊤ := by
  have hresA : HasFiniteProjRes R (maximalIdeal R).spanFinrank A :=
    hasFiniteProjRes_of_isRegularLocalRing R A
  let _ : Module.Finite R (torMod R N A i) :=
    tor_finite_of_hasFiniteProjRes N (maximalIdeal R).spanFinrank A hresA i
  let J : Ideal R := Module.annihilator R N ⊔ Module.annihilator R A
  have hann : ∀ r ∈ J, ∀ x : torMod R N A i, r • x = 0 := by
    intro r hr x
    rw [Submodule.mem_sup] at hr
    obtain ⟨u, hu, v, hv, rfl⟩ := hr
    rw [add_smul,
      tor_smul_eq_zero_left N A (Module.mem_annihilator.mp hu) i x,
      tor_smul_eq_zero_right N A (Module.mem_annihilator.mp hv) i x, add_zero]
  by_cases hJtop : J = ⊤
  · have h1 : (1 : R) ∈ J := hJtop ▸ Submodule.mem_top
    have _ : Subsingleton (torMod R N A i) :=
      ⟨fun x y => by
        have hx := hann 1 h1 x
        have hy := hann 1 h1 y
        rw [one_smul] at hx hy
        exact hx.trans hy.symm⟩
    simp
  · have hJrad : J.radical = maximalIdeal R := by
      refine le_antisymm ?_ ?_
      · exact (maximalIdeal.isMaximal R).isPrime.radical_le_iff.mpr
          (IsLocalRing.le_maximalIdeal hJtop)
      · rw [Ideal.radical_eq_sInf]
        refine le_sInf ?_
        rintro p ⟨hJp, hp⟩
        let q : PrimeSpectrum R := ⟨p, hp⟩
        have hqN : q ∈ Module.support R N :=
          (Module.mem_support_iff_of_finite (R := R) (M := N) (p := q)).mpr
            (le_sup_left.trans hJp)
        have hqA : q ∈ Module.support R A :=
          (Module.mem_support_iff_of_finite (R := R) (M := A) (p := q)).mpr
            (le_sup_right.trans hJp)
        have hqNA : q ∈ Module.support R (N ⊗[R] A) :=
          mem_support_tensorProduct_of_mem hqN hqA
        have hqc : q = IsLocalRing.closedPoint R :=
          Set.mem_singleton_iff.mp (support_subset_closedPoint_of_isFiniteLength hfin hqNA)
        have hp_eq : p = maximalIdeal R := congrArg PrimeSpectrum.asIdeal hqc
        exact hp_eq.symm.le
    exact length_ne_top_of_annihilated_radical_eq_maximalIdeal hJrad hann

lemma interMult_eq_sum_range
    {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (N A : Type u) [AddCommGroup N] [Module R N]
    [AddCommGroup A] [Module R A] [Module.Finite R A] :
    intersectionMultiplicity R N A =
      ∑ n ∈ Finset.range ((maximalIdeal R).spanFinrank + 1),
        (-1 : ℤ) ^ n * ((Module.length R (torMod R N A n)).toNat : ℤ) := by
  let d : ℕ := (maximalIdeal R).spanFinrank
  have hres : HasFiniteProjRes R d A := hasFiniteProjRes_of_isRegularLocalRing R A
  unfold intersectionMultiplicity
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (d + 1))]
  intro i hi
  simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hi ⊢
  by_contra hle
  have hlt : d < i := by omega
  have _ : Subsingleton (torMod R N A i) :=
    tor_subsingleton_of_hasFiniteProjRes N d A hres i hlt
  exact hi (by simp)

theorem additive_right
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M₁ M₂ M₃ N : Type u) [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁]
    [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₃]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hfin : IsFiniteLength R (M₂ ⊗[R] N)) :
    intersectionMultiplicity R N M₂ =
      intersectionMultiplicity R N M₁ + intersectionMultiplicity R N M₃ := by
  have hfin1 : IsFiniteLength R (M₁ ⊗[R] N) := isFiniteLength_tensor_of_injective f hf hfin
  have hfin3 : IsFiniteLength R (M₃ ⊗[R] N) := isFiniteLength_tensor_of_surjective g hg hfin
  have hfinN1 : IsFiniteLength R (N ⊗[R] M₁) := (TensorProduct.comm R M₁ N).isFiniteLength hfin1
  have hfinN2 : IsFiniteLength R (N ⊗[R] M₂) := (TensorProduct.comm R M₂ N).isFiniteLength hfin
  have hfinN3 : IsFiniteLength R (N ⊗[R] M₃) := (TensorProduct.comm R M₃ N).isFiniteLength hfin3
  have hL1 : ∀ i, Module.length R (torMod R N M₁ i) ≠ ⊤ :=
    tor_length_ne_top_of_isFiniteLength_tensor N M₁ hfinN1
  have hL2 : ∀ i, Module.length R (torMod R N M₂ i) ≠ ⊤ :=
    tor_length_ne_top_of_isFiniteLength_tensor N M₂ hfinN2
  have hL3 : ∀ i, Module.length R (torMod R N M₃ i) ≠ ⊤ :=
    tor_length_ne_top_of_isFiniteLength_tensor N M₃ hfinN3
  have hip : LinearMap.range f = LinearMap.ker g := (LinearMap.exact_iff.mp hfg).symm
  obtain ⟨δ, hδ_f, hf_g, hg_δ⟩ := horseshoe_tor_les N f g hf hg hip
  have hg0_surj : Function.Surjective (torMap N g 0) := by
    intro y
    obtain ⟨t, ht⟩ := LinearMap.lTensor_surjective N hg (torZeroEquiv R N M₃ y)
    refine ⟨(torZeroEquiv R N M₂).symm t, ?_⟩
    apply (torZeroEquiv R N M₃).injective
    rw [torZeroEquiv_naturality, LinearEquiv.apply_symm_apply, ht]
  let d : ℕ := (maximalIdeal R).spanFinrank
  let a (i : ℕ) : ℤ := ((Module.length R (torMod R N M₁ i)).toNat : ℤ)
  let b (i : ℕ) : ℤ := ((Module.length R (torMod R N M₂ i)).toNat : ℤ)
  let c (i : ℕ) : ℤ := ((Module.length R (torMod R N M₃ i)).toNat : ℤ)
  let r (k : ℕ) : ℤ := ((Module.length R (LinearMap.range (δ k))).toNat : ℤ)
  have h0 : b 0 - (a 0 + c 0) = - r 0 := by
    have hA0 := length_nat_of_exact_middle (δ 0) (torMap N f 0) (hδ_f 0) (hL3 1) (hL2 0)
    have hB0 := length_nat_of_exact_middle (torMap N f 0) (torMap N g 0) (hf_g 0) (hL1 0) (hL3 0)
    have hrg0 : Module.length R (LinearMap.range (torMap N g 0)) =
        Module.length R (torMod R N M₃ 0) :=
      (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hg0_surj)).length_eq
    have hrg0_nat : (Module.length R (LinearMap.range (torMap N g 0))).toNat =
        (Module.length R (torMod R N M₃ 0)).toNat := congrArg ENat.toNat hrg0
    dsimp only [a, b, c, r]
    omega
  have hstep (m : ℕ) : b (m + 1) - (a (m + 1) + c (m + 1)) = - r (m + 1) - r m := by
    have hCm := length_nat_of_exact_middle (torMap N g (m + 1)) (δ m) (hg_δ m)
      (hL2 (m + 1)) (hL1 m)
    have hBm := length_nat_of_exact_middle (torMap N f (m + 1)) (torMap N g (m + 1))
      (hf_g (m + 1)) (hL1 (m + 1)) (hL3 (m + 1))
    have hAm := length_nat_of_exact_middle (δ (m + 1)) (torMap N f (m + 1))
      (hδ_f (m + 1)) (hL3 (m + 2)) (hL2 (m + 1))
    dsimp only [a, b, c, r]
    omega
  have htele (k : ℕ) :
      ∑ n ∈ Finset.range (k + 1), (-1 : ℤ) ^ n * (b n - (a n + c n)) =
        (-1 : ℤ) ^ (k + 1) * r k := by
    induction k with
    | zero =>
      rw [Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one, neg_one_mul]
      exact h0
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hstep m]
      have hp : (-1 : ℤ) ^ (m + 2) = -((-1 : ℤ) ^ (m + 1)) := by rw [pow_succ]; ring
      rw [hp]
      ring
  have hrd : r d = 0 := by
    have hres3 : HasFiniteProjRes R d M₃ := hasFiniteProjRes_of_isRegularLocalRing R M₃
    have _ : Subsingleton (torMod R N M₃ (d + 1)) :=
      tor_subsingleton_of_hasFiniteProjRes N d M₃ hres3 (d + 1) (Nat.lt_succ_self d)
    have _ : Subsingleton (LinearMap.range (δ d)) :=
      ⟨fun ⟨_, ⟨u, hu⟩⟩ ⟨_, ⟨v, hv⟩⟩ =>
        Subtype.ext (hu.symm.trans ((congrArg (δ d) (Subsingleton.elim u v)).trans hv))⟩
    simp [r]
  have hsum0 : ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * (b n - (a n + c n)) = 0 := by
    rw [htele d, hrd, mul_zero]
  rw [interMult_eq_sum_range N M₂, interMult_eq_sum_range N M₁, interMult_eq_sum_range N M₃]
  change ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * b n =
    (∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * a n) +
    (∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * c n)
  have hlin :
      (∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * b n) -
      ((∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * a n) +
       (∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * c n)) =
      ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * (b n - (a n + c n)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  linarith

theorem biadditive :
    Biadditive.{u} := by
  intro R _ _ M₁ M₂ M₃ N _ _ _ _ _ _ _ _ _ _ _ _ f g hf hfg hg hfin
  have hright := additive_right R M₁ M₂ M₃ N f g hf hfg hg hfin
  refine ⟨?_, hright⟩
  rw [interMult_comm M₂ N, interMult_comm M₁ N, interMult_comm M₃ N]
  exact hright

end SESAdditivity

end Serre
end

section
/-
Adapted for version 4.36 from lefttosolve2/open-math-agents (Apache-2.0)
proofs/SerreMultiplicityConjectures.intersectionMultiplicity_pos_of_unramified.R1.H4.lean
Unramified proof credited to treybeathard-jpg and mattdorman.
Names expanded, declarations reorganized and universe levels generalized.
The argument for a common parameter is extended to the Hochster theta formula
even when the common quotient is singular.
-/

open IsLocalRing Module Ideal TensorProduct CategoryTheory Limits MonoidalCategory Pointwise Function

universe u

namespace Serre
section ChangeOfRings
lemma length_ker_coker_comp {R : Type u} [CommRing R]
    {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (α : A →ₗ[R] B) (β : B →ₗ[R] C)
    (hka : Module.length R (LinearMap.ker α) ≠ ⊤)
    (hkb : Module.length R (LinearMap.ker β) ≠ ⊤)
    (hca : Module.length R (B ⧸ LinearMap.range α) ≠ ⊤) :
    let J : Submodule R (LinearMap.range β) :=
      (LinearMap.range (β.comp α)).comap (LinearMap.range β).subtype
    Module.length R (LinearMap.ker (β.comp α)) ≠ ⊤ ∧
    Module.length R (LinearMap.range β ⧸ J) ≠ ⊤ ∧
    (Module.length R (LinearMap.ker (β.comp α))).toNat +
        (Module.length R (B ⧸ LinearMap.range α)).toNat =
      (Module.length R (LinearMap.ker α)).toNat +
        (Module.length R (LinearMap.ker β)).toNat +
        (Module.length R (LinearMap.range β ⧸ J)).toNat := by
  intro J
  let K : Submodule R B := LinearMap.ker β
  let I : Submodule R B := LinearMap.range α
  let IK : Submodule R K := I.comap K.subtype
  have hIK_fin : Module.length R IK ≠ ⊤ :=
    ne_top_of_le_ne_top hkb (Module.length_le_of_injective IK.subtype (Submodule.subtype_injective _))
  have hK_quot_fin : Module.length R (K ⧸ IK) ≠ ⊤ :=
    ne_top_of_le_ne_top hkb (Module.length_le_of_surjective IK.mkQ (Submodule.mkQ_surjective _))
  have hK_split := length_nat_add_of_exact IK.subtype IK.mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ IK) hIK_fin hK_quot_fin
  let incl : LinearMap.ker α →ₗ[R] LinearMap.ker (β.comp α) :=
    LinearMap.codRestrict (LinearMap.ker (β.comp α)) (LinearMap.ker α).subtype (fun x => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.mem_ker.mp x.2, map_zero])
  let proj : LinearMap.ker (β.comp α) →ₗ[R] IK :=
    LinearMap.codRestrict IK
      (LinearMap.codRestrict K (α.comp (LinearMap.ker (β.comp α)).subtype) (fun x => x.2))
      (fun x => ⟨x.1, rfl⟩)
  have hincl_inj : Function.Injective incl := fun x y h =>
    Subtype.ext (congrArg (fun u : LinearMap.ker (β.comp α) => u.1) h)
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨⟨b, hbK⟩, ⟨a, ha⟩⟩
    have ha_ker : a ∈ LinearMap.ker (β.comp α) := by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ha]
      exact hbK
    refine ⟨⟨a, ha_ker⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext; exact ha
  have hexA : Function.Exact incl proj := fun x => by
    constructor
    · intro hx
      have h0 : α x.1 = 0 := congrArg (fun u => u.1.1) hx
      exact ⟨⟨x.1, h0⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩
      apply Subtype.ext; apply Subtype.ext; exact ha
  have hA_split := length_nat_add_of_exact incl proj hincl_inj hproj_surj hexA hka hIK_fin
  let φ : (B ⧸ I) →ₗ[R] (LinearMap.range β ⧸ J) :=
    I.liftQ (J.mkQ.comp β.rangeRestrict) (by
      rintro b ⟨a, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨a, rfl⟩)
  have hφ_surj : Function.Surjective φ := by
    intro y
    obtain ⟨⟨c, ⟨b, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective J y
    exact ⟨Submodule.Quotient.mk b, rfl⟩
  have hqJ_fin : Module.length R (LinearMap.range β ⧸ J) ≠ ⊤ :=
    ne_top_of_le_ne_top hca (Module.length_le_of_surjective φ hφ_surj)
  let ψ : (K ⧸ IK) →ₗ[R] (B ⧸ I) :=
    IK.liftQ (I.mkQ.comp K.subtype) (fun k hk => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hk)
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective IK u
    rw [Submodule.Quotient.mk_eq_zero]
    exact (Submodule.Quotient.mk_eq_zero I).mp hu
  have hexB : Function.Exact ψ φ := by
    intro u
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I u
    constructor
    · intro hu
      have hmem : β.rangeRestrict b ∈ J := (Submodule.Quotient.mk_eq_zero J).mp hu
      obtain ⟨a, ha⟩ := hmem
      have hk : b - α a ∈ K := by
        rw [LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr ha.symm
      refine ⟨Submodule.Quotient.mk ⟨b - α a, hk⟩, ?_⟩
      change Submodule.Quotient.mk (b - α a) = Submodule.Quotient.mk b
      rw [Submodule.Quotient.eq]
      have : (b - α a) - b = -(α a) := by abel
      rw [this]
      exact neg_mem ⟨a, rfl⟩
    · rintro ⟨v, hv⟩
      obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective IK v
      rw [← hv]
      change Submodule.Quotient.mk (β.rangeRestrict k.1) = 0
      have hk0 : β.rangeRestrict k.1 = 0 := Subtype.ext k.2
      rw [hk0]
      rfl
  have hB_split := length_nat_add_of_exact ψ φ hψ_inj hφ_surj hexB hK_quot_fin hqJ_fin
  refine ⟨hA_split.1, hqJ_fin, ?_⟩
  dsimp only [K, I] at hK_split hA_split hB_split
  omega
noncomputable def liftBaseChange {S R X A : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup X] [Module S X] [AddCommMonoid A] [Module S A] [Module R A] [IsScalarTower S R A]
    (f : X →ₗ[S] A) : (R ⊗[S] X) →ₗ[R] A :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r =>
        { toFun := fun x => r • f x
          map_add' := fun x y => by rw [map_add, smul_add]
          map_smul' := fun s x => by
            change r • f (s • x) = s • (r • f x)
            rw [map_smul, smul_comm] }
      map_add' := fun r₁ r₂ => by ext x; exact add_smul r₁ r₂ (f x)
      map_smul' := fun c r => by ext x; exact mul_smul c r (f x) }
lemma projective_baseChange {S R X : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup X] [Module S X] [Module.Projective S X] :
    Module.Projective R (R ⊗[S] X) := by
  refine Module.Projective.of_lifting_property' fun {A B} _ _ _ _ f g hf => ?_
  let _ : Module S A := Module.compHom A (algebraMap S R)
  let _ : Module S B := Module.compHom B (algebraMap S R)
  have _ : IsScalarTower S R A := ⟨fun s r a => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  have _ : IsScalarTower S R B := ⟨fun s r b => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let gS : X →ₗ[S] B :=
    { toFun := fun x => g (1 ⊗ₜ[S] x)
      map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun s x => by
        change g (1 ⊗ₜ[S] (s • x)) = algebraMap S R s • g (1 ⊗ₜ[S] x)
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          ← mul_one (algebraMap S R s), ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul,
          smul_eq_mul, mul_one] }
  obtain ⟨hS, hhS⟩ := Module.projective_lifting_property (f.restrictScalars S) gS hf
  let h : (R ⊗[S] X) →ₗ[R] A := liftBaseChange hS
  refine ⟨h, ?_⟩
  apply TensorProduct.AlgebraTensorModule.ext
  intro r x
  change f (r • hS x) = g (r ⊗ₜ[S] x)
  rw [map_smul]
  have h1 : f (hS x) = g (1 ⊗ₜ[S] x) := LinearMap.congr_fun hhS x
  rw [h1, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
lemma smul_injective_of_projective_domain {S X : Type u} [CommRing S] [IsDomain S]
    [AddCommGroup X] [Module S X] [Module.Projective S X]
    {g : S} (hg : g ≠ 0) :
    Function.Injective (fun x : X => g • x) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination S (id : X → X)) LinearMap.id
    (Finsupp.linearCombination_id_surjective S X)
  intro x y hxy
  change g • x = g • y at hxy
  have h0 : g • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
  have hs0 : g • s (x - y) = 0 := by rw [← map_smul, h0, map_zero]
  have hsz : s (x - y) = 0 := by
    ext z
    have hz : g * (s (x - y)) z = 0 := congrArg (fun f : X →₀ S => f z) hs0
    exact (mul_eq_zero.mp hz).resolve_left hg
  have hxy0 : x - y = 0 := by
    have h1 : Finsupp.linearCombination S (id : X → X) (s (x - y)) = x - y :=
      LinearMap.congr_fun hs (x - y)
    rw [hsz, map_zero] at h1
    exact h1.symm
  exact sub_eq_zero.mp hxy0
lemma homology_zero_equiv_quot_range {R : Type u} [CommRing R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    Nonempty (K.homology 0 ≃ₗ[R] (K.X 0 ⧸ LinearMap.range (K.d 1 0).hom)) := by
  have hg0 : (K.sc' 1 0 0).g = 0 := K.shape 0 0 (by simp)
  have _ : IsIso (K.sc' 1 0 0).homologyι := ShortComplex.isIso_homologyι (K.sc' 1 0 0) hg0
  let e1 : K.homology 0 ≅ (K.sc' 1 0 0).homology :=
    K.homologyIsoSc' 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero
  let e2 : (K.sc' 1 0 0).homology ≅ (K.sc' 1 0 0).opcycles := asIso (K.sc' 1 0 0).homologyι
  let e3 : (K.sc' 1 0 0).opcycles ≅ ModuleCat.of R (K.X 0 ⧸ LinearMap.range (K.d 1 0).hom) :=
    (K.sc' 1 0 0).moduleCatOpcyclesIso
  exact ⟨(e1 ≪≫ e2 ≪≫ e3).toLinearEquiv⟩
lemma homology_succ_equiv_of_iso {R : Type u} [CommRing R]
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ)
    {A₀ A₁ A₂ : Type u} [AddCommGroup A₀] [Module R A₀]
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    (e₀ : A₀ ≃ₗ[R] K.X k) (e₁ : A₁ ≃ₗ[R] K.X (k + 1)) (e₂ : A₂ ≃ₗ[R] K.X (k + 2))
    (f : A₂ →ₗ[R] A₁) (g : A₁ →ₗ[R] A₀)
    (hf : ∀ x, e₁ (f x) = (K.d (k + 2) (k + 1)).hom (e₂ x))
    (hg : ∀ x, e₀ (g x) = (K.d (k + 1) k).hom (e₁ x)) :
    Nonempty (K.homology (k + 1) ≃ₗ[R]
      (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype)) := by
  let eH : K.homology (k + 1) ≅ (K.sc' (k + 2) (k + 1) k).moduleCatLeftHomologyData.H :=
    K.homologyIsoSc' (k + 2) (k + 1) k (ChainComplex.prev ℕ (k + 1)) (ChainComplex.next_nat_succ k) ≪≫
      (K.sc' (k + 2) (k + 1) k).moduleCatHomologyIso
  let eKer : LinearMap.ker g ≃ₗ[R] LinearMap.ker (K.d (k + 1) k).hom :=
    { toFun := fun x => ⟨e₁ x.1, by
        rw [LinearMap.mem_ker, ← hg x.1, x.2, map_zero]⟩
      invFun := fun y => ⟨e₁.symm y.1, by
        rw [LinearMap.mem_ker]
        apply e₀.injective
        rw [map_zero, hg, e₁.apply_symm_apply]
        exact y.2⟩
      map_add' := fun x y => Subtype.ext (map_add e₁ x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul e₁ r x.1)
      left_inv := fun x => Subtype.ext (e₁.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e₁.apply_symm_apply y.1) }
  have hsub : Submodule.map eKer.toLinearMap ((LinearMap.range f).comap (LinearMap.ker g).subtype) =
      LinearMap.range (K.sc' (k + 2) (k + 1) k).moduleCatToCycles := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨a, ha⟩, heq⟩
      refine ⟨e₂ a, Subtype.ext ?_⟩
      change (K.d (k + 2) (k + 1)).hom (e₂ a) = y
      rw [← hf a, ha]
      exact congrArg Subtype.val heq
    · rintro ⟨z, hz⟩
      have hz' : (K.d (k + 2) (k + 1)).hom z = y := congrArg Subtype.val hz
      let z' : K.X (k + 2) := z
      have hker_f : f (e₂.symm z') ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker]
        apply e₀.injective
        rw [map_zero, hg, hf, e₂.apply_symm_apply z']
        change (K.d (k + 1) k).hom ((K.d (k + 2) (k + 1)).hom z) = 0
        rw [hz']
        exact hy
      refine ⟨⟨f (e₂.symm z'), hker_f⟩, ⟨e₂.symm z', rfl⟩, Subtype.ext ?_⟩
      change e₁ (f (e₂.symm z')) = y
      rw [hf, e₂.apply_symm_apply z']
      exact hz'
  let eQ := Submodule.quotEquivOfEq _ _ hsub
  let eQuot : (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[R]
      (K.sc' (k + 2) (k + 1) k).moduleCatLeftHomologyData.H :=
    (Submodule.Quotient.equiv _ _ eKer rfl).trans eQ
  exact ⟨eH.toLinearEquiv.trans eQuot.symm⟩
noncomputable def baseChangeTensorEquiv
    {S R M X : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup X] [Module S X]
    (hsurj : Function.Surjective (algebraMap S R)) :
    (M ⊗[R] (R ⊗[S] X)) ≃ₗ[S] (M ⊗[S] X) := by
  let _ : SMulCommClass R S M := ⟨fun r s m => by
    obtain ⟨a, rfl⟩ := hsurj r
    rw [algebraMap_smul, algebraMap_smul, smul_comm]⟩
  let _ : SMulCommClass S R M := SMulCommClass.symm R S M
  let _ : Module R (M ⊗[S] X) := TensorProduct.leftModule
  let _ : IsScalarTower S R (M ⊗[S] X) := ⟨fun s r t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m x =>
      change ((s • r) • m) ⊗ₜ[S] x = s • ((r • m) ⊗ₜ[S] x)
      rw [smul_assoc, TensorProduct.smul_tmul']
    | add t₁ t₂ ih₁ ih₂ => rw [smul_add, smul_add, smul_add, ih₁, ih₂]⟩
  let inner (m : M) : (R ⊗[S] X) →ₗ[R] (M ⊗[S] X) :=
    liftBaseChange
      { toFun := fun x => m ⊗ₜ[S] x
        map_add' := fun x₁ x₂ => TensorProduct.tmul_add m x₁ x₂
        map_smul' := fun s x => TensorProduct.tmul_smul s m x }
  let fwdR : (M ⊗[R] (R ⊗[S] X)) →ₗ[R] (M ⊗[S] X) :=
    TensorProduct.lift
      { toFun := inner
        map_add' := fun m₁ m₂ => by
          apply TensorProduct.AlgebraTensorModule.ext; intro r x
          change (r • (m₁ + m₂)) ⊗ₜ[S] x = (r • m₁) ⊗ₜ[S] x + (r • m₂) ⊗ₜ[S] x
          rw [smul_add, TensorProduct.add_tmul]
        map_smul' := fun c m => by
          apply TensorProduct.AlgebraTensorModule.ext; intro r x
          change (r • (c • m)) ⊗ₜ[S] x = (c • (r • m)) ⊗ₜ[S] x
          rw [smul_comm] }
  let bwdS : (M ⊗[S] X) →ₗ[S] (M ⊗[R] (R ⊗[S] X)) :=
    TensorProduct.lift
      (LinearMap.mk₂ S (fun m x => m ⊗ₜ[R] ((1 : R) ⊗ₜ[S] x))
        (fun m₁ m₂ x => TensorProduct.add_tmul m₁ m₂ _)
        (fun s m x => (TensorProduct.smul_tmul' s m ((1 : R) ⊗ₜ[S] x)).symm)
        (fun m x₁ x₂ => by rw [TensorProduct.tmul_add, TensorProduct.tmul_add])
        (fun s m x => by
          change m ⊗ₜ[R] ((1 : R) ⊗ₜ[S] (s • x)) = s • (m ⊗ₜ[R] ((1 : R) ⊗ₜ[S] x))
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
            ← mul_one (algebraMap S R s), ← smul_eq_mul, ← TensorProduct.smul_tmul',
            TensorProduct.tmul_smul]
          exact algebraMap_smul R s (m ⊗ₜ[R] ((1 : R) ⊗ₜ[S] x))))
  refine LinearEquiv.ofLinearMap (fwdR.restrictScalars S) bwdS ?_ ?_
  · apply TensorProduct.ext'
    intro m x
    change ((1 : R) • m) ⊗ₜ[S] x = m ⊗ₜ[S] x
    rw [one_smul]
  · apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul m u =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul r x =>
        change (r • m) ⊗ₜ[R] ((1 : R) ⊗ₜ[S] x) = m ⊗ₜ[R] (r ⊗ₜ[S] x)
        rw [TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add u₁ u₂ ih₁ ih₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.tmul_add, map_add] at ih₁ ih₂ ⊢
        rw [ih₁, ih₂]
    | add t₁ t₂ ih₁ ih₂ =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
lemma baseChangeTensorEquiv_comm
    {S R M X Y : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
    (hsurj : Function.Surjective (algebraMap S R))
    (f : X →ₗ[S] Y) (t : M ⊗[R] (R ⊗[S] X)) :
    baseChangeTensorEquiv hsurj (LinearMap.lTensor M (LinearMap.baseChange R f) t) =
      LinearMap.lTensor M f (baseChangeTensorEquiv hsurj t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m u =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul r x => rfl
    | add u₁ u₂ ih₁ ih₂ =>
      simp only [TensorProduct.tmul_add, map_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
  | add t₁ t₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
lemma length_ker_lTensor_eq_range_delta {R : Type u} [CommRing R]
    (M : Type u) [AddCommGroup M] [Module R M]
    {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (i : A →ₗ[R] B) (δ : torMod R M C 1 →ₗ[R] torMod R M A 0)
    (hδ : Function.Exact δ (torMap M i 0)) :
    Module.length R (LinearMap.ker (LinearMap.lTensor M i)) =
      Module.length R (LinearMap.range δ) := by
  have hker_eq : LinearMap.ker (LinearMap.lTensor M i) =
      Submodule.map (torZeroEquiv R M A).toLinearMap (LinearMap.range δ) := by
    ext y
    obtain ⟨x, rfl⟩ := (torZeroEquiv R M A).surjective y
    constructor
    · intro hy
      have h0 : torMap M i 0 x = 0 := by
        apply (torZeroEquiv R M B).injective
        rw [map_zero, torZeroEquiv_naturality]
        exact hy
      obtain ⟨z, rfl⟩ := (hδ x).mp h0
      exact ⟨δ z, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, hz⟩
      have hx : x = δ z := (torZeroEquiv R M A).injective hz.symm
      rw [hx, LinearMap.mem_ker, ← torZeroEquiv_naturality, (hδ (δ z)).mpr ⟨z, rfl⟩, map_zero]
  rw [hker_eq]
  exact (Submodule.equivMapOfInjective (torZeroEquiv R M A).toLinearMap
    (torZeroEquiv R M A).injective (LinearMap.range δ)).symm.length_eq
lemma length_quot_ker_comp_of_surj {R : Type u} [CommRing R]
    {W X Y Z : Type u} [AddCommGroup W] [Module R W] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (d : W →ₗ[R] X) (p : X →ₗ[R] Y) (f : Y →ₗ[R] Z) (h : X →ₗ[R] Z)
    (hp : Function.Surjective p) (hh : h = f.comp p)
    (hker : LinearMap.ker p = LinearMap.range d) :
    Module.length R (LinearMap.ker h ⧸ (LinearMap.range d).comap (LinearMap.ker h).subtype) =
      Module.length R (LinearMap.ker f) := by
  let φ : LinearMap.ker h →ₗ[R] LinearMap.ker f :=
    LinearMap.codRestrict (LinearMap.ker f) (p.comp (LinearMap.ker h).subtype) (fun u => by
      change f (p u.1) = 0
      have hu : h u.1 = 0 := u.2
      exact (LinearMap.congr_fun hh u.1).symm.trans hu)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨b, hb⟩
    obtain ⟨u, rfl⟩ := hp b
    have hu : h u = 0 := (LinearMap.congr_fun hh u).trans hb
    exact ⟨⟨u, hu⟩, rfl⟩
  have hφ_ker : LinearMap.ker φ = (LinearMap.range d).comap (LinearMap.ker h).subtype := by
    ext ⟨u, hu⟩
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change p u = 0 ↔ u ∈ LinearMap.range d
    rw [← LinearMap.mem_ker, hker]
  exact ((Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (φ.quotKerEquivOfSurjective hφ_surj)).length_eq
lemma length_quot_ker_split {R : Type u} [CommRing R]
    {W V U X Y Z : Type u} [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (d : W →ₗ[R] X) (α : V →ₗ[R] U) (β : U →ₗ[R] X) (p : X →ₗ[R] Y) (γ : Y →ₗ[R] Z) (h : X →ₗ[R] Z)
    (hp : Function.Surjective p) (hh : h = γ.comp p)
    (hker_p : LinearMap.ker p = LinearMap.range β)
    (hrange_d : LinearMap.range d = LinearMap.range (β.comp α)) :
    Module.length R (LinearMap.ker h ⧸ (LinearMap.range d).comap (LinearMap.ker h).subtype) =
      Module.length R (LinearMap.range β ⧸
        (LinearMap.range (β.comp α)).comap (LinearMap.range β).subtype) +
        Module.length R (LinearMap.ker γ) := by
  let K0 := LinearMap.ker h
  let R1 : Submodule R K0 := (LinearMap.range d).comap K0.subtype
  let J : Submodule R (LinearMap.range β) :=
    (LinearMap.range (β.comp α)).comap (LinearMap.range β).subtype
  have hβ_le_K0 : LinearMap.range β ≤ K0 := by
    rw [← hker_p]
    intro u hu
    change h u = 0
    rw [LinearMap.congr_fun hh u, LinearMap.comp_apply, LinearMap.mem_ker.mp hu, map_zero]
  let f1 : (LinearMap.range β ⧸ J) →ₗ[R] (K0 ⧸ R1) :=
    J.liftQ (R1.mkQ.comp (LinearMap.codRestrict K0 (LinearMap.range β).subtype
      (fun x => hβ_le_K0 x.2))) (by
        rintro ⟨u, hu⟩ hJ
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        change u ∈ LinearMap.range d
        rw [hrange_d]
        exact hJ)
  let g1 : (K0 ⧸ R1) →ₗ[R] LinearMap.ker γ :=
    R1.liftQ (LinearMap.codRestrict (LinearMap.ker γ) (p.comp K0.subtype) (fun u => by
      change γ (p u.1) = 0
      exact (LinearMap.congr_fun hh u.1).symm.trans u.2)) (by
        rintro ⟨u, hu⟩ huR1
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        change p u = 0
        have hmem : u ∈ LinearMap.range (β.comp α) := hrange_d ▸ huR1
        obtain ⟨a, rfl⟩ := hmem
        have : β (α a) ∈ LinearMap.range β := ⟨α a, rfl⟩
        rw [← hker_p] at this
        exact this)
  have hf1_inj : Function.Injective f1 := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective J y
    rw [Submodule.Quotient.mk_eq_zero]
    have hmem : x.1 ∈ LinearMap.range d := (Submodule.Quotient.mk_eq_zero R1).mp hy
    rw [hrange_d] at hmem
    exact hmem
  have hg1_surj : Function.Surjective g1 := by
    rintro ⟨b, hb⟩
    obtain ⟨u, rfl⟩ := hp b
    have hu : u ∈ K0 := by change h u = 0; exact (LinearMap.congr_fun hh u).trans hb
    exact ⟨Submodule.Quotient.mk ⟨u, hu⟩, rfl⟩
  have hex1 : Function.Exact f1 g1 := by
    intro y
    obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective R1 y
    constructor
    · intro hy
      have h0 : p u = 0 := congrArg Subtype.val hy
      have huβ : u ∈ LinearMap.range β := by rw [← hker_p]; exact h0
      exact ⟨Submodule.Quotient.mk ⟨u, huβ⟩, rfl⟩
    · rintro ⟨z, hz⟩
      obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective J z
      rw [← hz]
      apply Subtype.ext
      change p v = 0
      rw [← LinearMap.mem_ker, hker_p]
      exact hv
  exact Module.length_eq_add_of_exact f1 g1 hf1_inj hg1_surj hex1
set_option maxHeartbeats 800000 in
lemma theta_common
    (S : Type u) [CommRing S] [IsRegularLocalRing S] [IsDomain S]
    (g : S) (hg_ne : g ≠ 0)
    (R : Type u) [CommRing R] [Algebra S R] 
    (hsurj : Function.Surjective (algebraMap S R))
    (hsurj_tmul : ∀ {X : Type u} [AddCommGroup X] [Module S X] (u : R ⊗[S] X),
      ∃ x : X, (1 : R) ⊗ₜ[S] x = u)
    (hone_tmul_zero_iff : ∀ {X : Type u} [AddCommGroup X] [Module S X] (x : X),
      (1 : R) ⊗ₜ[S] x = 0 ↔ ∃ y : X, g • y = x)
    (M : Type u) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Module.Finite S M] [Module.Finite R M]
    (N : Type u) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]
    [Module.Finite S N] [Module.Finite R N]
    (hgN : ∀ n : N, g • n = 0)
    (hTorR_len_fin : ∀ i, Module.length R (torMod R M N i) ≠ ⊤)
    (n : ℕ) (hn : (maximalIdeal S).spanFinrank ≤ n) :
    intersectionMultiplicity S M N =
      (-1 : ℤ) ^ (n+3) * (Module.length R (torMod R M N (n+3))).toNat +
      (-1 : ℤ) ^ (n+2) * (Module.length R (torMod R M N (n+2))).toNat := by
  let PN : ProjectiveResolution (ModuleCat.of S N) := projectiveResolution (ModuleCat.of S N)
  have hPN_proj (n : ℕ) : Module.Projective S (PN.complex.X n) :=
    ModuleCat.projective_of_module_projective (P := PN.complex.X n)
  have hPN_reg (n : ℕ) : Function.Injective (fun x : PN.complex.X n => g • x) := by
    let _ := hPN_proj n
    exact smul_injective_of_projective_domain hg_ne
  let εP : PN.complex.X 0 →ₗ[S] N := (PN.π.f 0).hom
  have hεP_surj : Function.Surjective εP :=
    (ModuleCat.epi_iff_surjective (PN.π.f 0)).mp inferInstance
  have hεP_comp (x : PN.complex.X 1) : εP ((PN.complex.d 1 0).hom x) = 0 :=
    congrArg (fun φ : PN.complex.X 1 ⟶ ModuleCat.of S N => φ.hom x) PN.complex_d_comp_π_f_zero
  have hεP_exact (x : PN.complex.X 0) (hx : εP x = 0) :
      ∃ y : PN.complex.X 1, (PN.complex.d 1 0).hom y = x := by
    let Quot := PN.complex.X 0 ⧸ LinearMap.range (PN.complex.d 1 0).hom
    let q : PN.complex.X 0 ⟶ ModuleCat.of S Quot :=
      ModuleCat.ofHom (LinearMap.range (PN.complex.d 1 0).hom).mkQ
    have hqw : (PN.complex.d 1 0 ≫ q) = 0 := by
      ext z; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩
    let desc : ModuleCat.of S N ⟶ ModuleCat.of S Quot :=
      PN.isColimitCokernelCofork.desc (CokernelCofork.ofπ q hqw)
    have hfac : (PN.π.f 0 ≫ desc) = q :=
      PN.isColimitCokernelCofork.fac (CokernelCofork.ofπ q hqw) WalkingParallelPair.one
    have hqx : q.hom x = 0 := by
      have h1 : desc.hom ((PN.π.f 0).hom x) = q.hom x :=
        congrArg (fun φ : PN.complex.X 0 ⟶ ModuleCat.of S Quot => φ.hom x) hfac
      have hx0 : (PN.π.f 0).hom x = (0 : N) := hx
      rw [← h1, hx0]
      exact map_zero desc.hom
    exact (Submodule.Quotient.mk_eq_zero _).mp hqx
  have hPN_exact (n : ℕ) (x : PN.complex.X (n + 1)) (hx : (PN.complex.d (n + 1) n).hom x = 0) :
      ∃ y : PN.complex.X (n + 2), (PN.complex.d (n + 2) (n + 1)).hom y = x :=
    (CategoryTheory.ShortComplex.moduleCat_exact_iff _).mp (PN.exact_succ n) x hx
  have hPN_dd (n : ℕ) (x : PN.complex.X (n + 2)) :
      (PN.complex.d (n + 1) n).hom ((PN.complex.d (n + 2) (n + 1)).hom x) = 0 :=
    congrArg (fun φ : PN.complex.X (n + 2) ⟶ PN.complex.X n => φ.hom x)
      (PN.complex.d_comp_d (n + 2) (n + 1) n)
  have hQ_proj (n : ℕ) : Module.Projective R ((R ⊗[S] PN.complex.X n)) := by
    let _ := hPN_proj n
    exact projective_baseChange
  let dQ (n : ℕ) : (R ⊗[S] PN.complex.X (n + 1)) →ₗ[R] (R ⊗[S] PN.complex.X n) :=
    LinearMap.baseChange R (PN.complex.d (n + 1) n).hom
  have hdQ_tmul (n : ℕ) (r : R) (x : PN.complex.X (n + 1)) :
      dQ n (r ⊗ₜ[S] x) = r ⊗ₜ[S] ((PN.complex.d (n + 1) n).hom x) := rfl
  have hdQ_sq (n : ℕ) (u : (R ⊗[S] PN.complex.X (n + 2))) : dQ n (dQ (n + 1) u) = 0 := by
    obtain ⟨x, rfl⟩ := hsurj_tmul u
    rw [hdQ_tmul, hdQ_tmul, hPN_dd n x, TensorProduct.tmul_zero]
  let εQ : (R ⊗[S] PN.complex.X 0) →ₗ[R] N := liftBaseChange εP
  have hεQ_tmul (r : R) (x : PN.complex.X 0) : εQ (r ⊗ₜ[S] x) = r • εP x := rfl
  have hεQ_surj : Function.Surjective εQ := fun n => by
    obtain ⟨x, rfl⟩ := hεP_surj n
    exact ⟨1 ⊗ₜ[S] x, by rw [hεQ_tmul, one_smul]⟩
  have hεQ_comp (u : (R ⊗[S] PN.complex.X 1)) : εQ (dQ 0 u) = 0 := by
    obtain ⟨x, rfl⟩ := hsurj_tmul u
    rw [hdQ_tmul, hεQ_tmul, hεP_comp x, smul_zero]
  have hεQ_exact (u : (R ⊗[S] PN.complex.X 0)) (hu : εQ u = 0) : ∃ v : (R ⊗[S] PN.complex.X 1), dQ 0 v = u := by
    obtain ⟨x, rfl⟩ := hsurj_tmul u
    rw [hεQ_tmul, one_smul] at hu
    obtain ⟨y, hy⟩ := hεP_exact x hu
    exact ⟨1 ⊗ₜ[S] y, by rw [hdQ_tmul, hy]⟩
  have hQ_exact_ge2 (n : ℕ) (u : (R ⊗[S] PN.complex.X (n + 2))) (hu : dQ (n + 1) u = 0) :
      ∃ v : (R ⊗[S] PN.complex.X (n + 3)), dQ (n + 2) v = u := by
    obtain ⟨x, rfl⟩ := hsurj_tmul u
    rw [hdQ_tmul] at hu
    obtain ⟨y, hy⟩ := (hone_tmul_zero_iff _).mp hu
    have hdy : (PN.complex.d (n + 1) n).hom y = 0 := by
      apply hPN_reg n
      dsimp only
      rw [smul_zero, ← map_smul, hy, hPN_dd n x]
    obtain ⟨z, hz⟩ := hPN_exact n y hdy
    have hdxz : (PN.complex.d (n + 2) (n + 1)).hom (x - g • z) = 0 := by
      rw [map_sub, map_smul, hz, hy, sub_self]
    obtain ⟨w, hw⟩ := hPN_exact (n + 1) (x - g • z) hdxz
    refine ⟨1 ⊗ₜ[S] w, ?_⟩
    rw [hdQ_tmul, hw, TensorProduct.tmul_sub]
    have hgz0 : (1 : R) ⊗ₜ[S] (g • z) = 0 := (hone_tmul_zero_iff _).mpr ⟨z, rfl⟩
    rw [hgz0, sub_zero]
  let B0 : Submodule R (R ⊗[S] PN.complex.X 0) := LinearMap.range (dQ 0)
  let _ : AddCommGroup B0 := Submodule.addCommGroup B0
  let Z1 : Submodule R (R ⊗[S] PN.complex.X 1) := LinearMap.ker (dQ 0)
  let _ : AddCommGroup Z1 := Submodule.addCommGroup Z1
  let dQ1_to_Z1 : (R ⊗[S] PN.complex.X 2) →ₗ[R] Z1 := LinearMap.codRestrict Z1 (dQ 1) (fun u => hdQ_sq 0 u)
  let B1 : Submodule R Z1 := LinearMap.range dQ1_to_Z1
  let _ : AddCommGroup B1 := Submodule.addCommGroup B1
  have hZ1_exists_y (u : Z1) :
      ∃ y : PN.complex.X 0, ∃ x : PN.complex.X 1,
        (1 : R) ⊗ₜ[S] x = u.1 ∧ g • y = (PN.complex.d 1 0).hom x := by
    obtain ⟨x, hx⟩ := hsurj_tmul u.1
    have h0 : (1 : R) ⊗ₜ[S] (PN.complex.d 1 0).hom x = 0 := by
      rw [← hdQ_tmul 0 1 x, hx]
      exact u.2
    obtain ⟨y, hy⟩ := (hone_tmul_zero_iff _).mp h0
    exact ⟨y, x, hx, hy⟩
  have hψ_well_def (u : Z1) (x₁ x₂ : PN.complex.X 1) (y₁ y₂ : PN.complex.X 0)
      (hx₁ : (1 : R) ⊗ₜ[S] x₁ = u.1) (hx₂ : (1 : R) ⊗ₜ[S] x₂ = u.1)
      (hy₁ : g • y₁ = (PN.complex.d 1 0).hom x₁)
      (hy₂ : g • y₂ = (PN.complex.d 1 0).hom x₂) :
      εP y₁ = εP y₂ := by
    have hdiff0 : (1 : R) ⊗ₜ[S] (x₁ - x₂) = 0 := by
      rw [TensorProduct.tmul_sub, hx₁, hx₂, sub_self]
    obtain ⟨z, hz⟩ := (hone_tmul_zero_iff _).mp hdiff0
    have hy_diff : y₁ - y₂ = (PN.complex.d 1 0).hom z := by
      apply hPN_reg 0
      dsimp only
      rw [smul_sub, hy₁, hy₂, ← map_sub, ← hz, map_smul]
    have hε0 : εP (y₁ - y₂) = 0 := by rw [hy_diff, hεP_comp z]
    rw [map_sub] at hε0
    exact sub_eq_zero.mp hε0
  let ψFun (u : Z1) : N := εP (Classical.choose (hZ1_exists_y u))
  have hψ_eq (u : Z1) (x : PN.complex.X 1) (y : PN.complex.X 0)
      (hx : (1 : R) ⊗ₜ[S] x = u.1) (hy : g • y = (PN.complex.d 1 0).hom x) :
      ψFun u = εP y := by
    have hspec := Classical.choose_spec (hZ1_exists_y u)
    obtain ⟨x0, hx0, hy0⟩ := hspec
    exact hψ_well_def u x0 x _ y hx0 hx hy0 hy
  let ψ : Z1 →ₗ[R] N :=
    { toFun := ψFun
      map_add' := fun u₁ u₂ => by
        obtain ⟨y₁, x₁, hx₁, hy₁⟩ := hZ1_exists_y u₁
        obtain ⟨y₂, x₂, hx₂, hy₂⟩ := hZ1_exists_y u₂
        rw [hψ_eq u₁ x₁ y₁ hx₁ hy₁, hψ_eq u₂ x₂ y₂ hx₂ hy₂, ← map_add]
        exact hψ_eq (u₁ + u₂) (x₁ + x₂) (y₁ + y₂)
          (by rw [TensorProduct.tmul_add, hx₁, hx₂]; rfl)
          (by rw [smul_add, map_add, hy₁, hy₂])
      map_smul' := fun r u => by
        obtain ⟨s, rfl⟩ := hsurj r
        obtain ⟨y, x, hx, hy⟩ := hZ1_exists_y u
        rw [hψ_eq u x y hx hy]
        change ψFun ((algebraMap S R s) • u) = (algebraMap S R s) • εP y
        rw [algebraMap_smul R s (εP y), ← map_smul]
        exact hψ_eq ((algebraMap S R s) • u) (s • x) (s • y)
          (by
            change (1 : R) ⊗ₜ[S] (s • x) = (algebraMap S R s) • u.1
            rw [← hx, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
              ← mul_one (algebraMap S R s), ← smul_eq_mul, ← TensorProduct.smul_tmul',
              smul_eq_mul, mul_one])
          (by rw [smul_comm, hy, map_smul]) }
  have hψ_surj : Function.Surjective ψ := fun n => by
    obtain ⟨y, rfl⟩ := hεP_surj n
    have hgy : εP (g • y) = 0 := by rw [map_smul]; exact hgN (εP y)
    obtain ⟨x, hx⟩ := hεP_exact (g • y) hgy
    have hu_mem : (1 : R) ⊗ₜ[S] x ∈ Z1 := by
      rw [LinearMap.mem_ker, hdQ_tmul, hx]
      exact (hone_tmul_zero_iff _).mpr ⟨y, rfl⟩
    refine ⟨⟨(1 : R) ⊗ₜ[S] x, hu_mem⟩, ?_⟩
    exact hψ_eq ⟨(1 : R) ⊗ₜ[S] x, hu_mem⟩ x y rfl hx.symm
  have hB1_eq_ker_ψ : B1 = LinearMap.ker ψ := by
    ext u
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨z, rfl⟩ := hsurj_tmul w
      rw [LinearMap.mem_ker]
      have h1 : ψ (dQ1_to_Z1 (1 ⊗ₜ[S] z)) = εP 0 :=
        hψ_eq (dQ1_to_Z1 (1 ⊗ₜ[S] z)) ((PN.complex.d 2 1).hom z) 0 rfl
          (by rw [smul_zero, hPN_dd 0 z])
      rw [h1, map_zero]
    · intro hu
      rw [LinearMap.mem_ker] at hu
      obtain ⟨y, x, hx, hy⟩ := hZ1_exists_y u
      have hεy : εP y = 0 := (hψ_eq u x y hx hy).symm.trans hu
      obtain ⟨z, hz⟩ := hεP_exact y hεy
      have hdxz : (PN.complex.d 1 0).hom (x - g • z) = 0 := by
        rw [map_sub, map_smul, hz, hy, sub_self]
      obtain ⟨w, hw⟩ := hPN_exact 0 (x - g • z) hdxz
      refine ⟨1 ⊗ₜ[S] w, Subtype.ext ?_⟩
      change dQ 1 (1 ⊗ₜ[S] w) = u.1
      rw [hdQ_tmul, hw, TensorProduct.tmul_sub, (hone_tmul_zero_iff _).mpr ⟨z, rfl⟩, sub_zero, hx]
  have hSES1 : LinearMap.range B0.subtype = LinearMap.ker εQ := by
    rw [Submodule.range_subtype]
    ext u
    exact ⟨by rintro ⟨v, rfl⟩; exact hεQ_comp v, fun hu => hεQ_exact u hu⟩
  have hSES2 : LinearMap.range Z1.subtype = LinearMap.ker (dQ 0).rangeRestrict := by
    rw [Submodule.range_subtype]
    ext u
    simp [Z1, LinearMap.mem_ker]
  have hSES3 : LinearMap.range B1.subtype = LinearMap.ker ψ := by
    rw [Submodule.range_subtype]
    exact hB1_eq_ker_ψ
  let dQ_shift (n : ℕ) : ModuleCat.of R ((R ⊗[S] PN.complex.X (n + 3))) ⟶ ModuleCat.of R ((R ⊗[S] PN.complex.X (n + 2))) :=
    ModuleCat.ofHom (dQ (n + 2))
  have hdQ_shift_sq (n : ℕ) : (dQ_shift (n + 1) ≫ dQ_shift n) = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro u; exact hdQ_sq (n + 2) u
  let Qshift : ChainComplex (ModuleCat.{u} R) ℕ :=
    ChainComplex.of (fun n => ModuleCat.of R ((R ⊗[S] PN.complex.X (n + 2)))) dQ_shift hdQ_shift_sq
  have hQshift_d (n : ℕ) : (Qshift.d (n + 1) n).hom = dQ (n + 2) := by
    change (ChainComplex.of.d (fun k => ModuleCat.of R ((R ⊗[S] PN.complex.X (k + 2)))) dQ_shift (n + 1) n).hom =
      dQ (n + 2)
    rw [ChainComplex.of_d]
    rfl
  let p2 : (R ⊗[S] PN.complex.X 2) →ₗ[R] B1 := dQ1_to_Z1.rangeRestrict
  have hp2_surj : Function.Surjective p2 := dQ1_to_Z1.surjective_rangeRestrict
  have hp2_comp (u : Qshift.X 1) : p2 ((Qshift.d 1 0).hom u) = 0 := by
    rw [hQshift_d 0]
    apply Subtype.ext; apply Subtype.ext
    exact hdQ_sq 1 u
  have hp2_exact (u : Qshift.X 0) (hu : p2 u = 0) :
      ∃ v : Qshift.X 1, (Qshift.d 1 0).hom v = u := by
    rw [hQshift_d 0]
    have h0 : dQ 1 u = 0 := congrArg (fun z : B1 => z.1.1) hu
    exact hQ_exact_ge2 0 u h0
  have hQshift_exact (n : ℕ) (u : Qshift.X (n + 1)) (hu : (Qshift.d (n + 1) n).hom u = 0) :
      ∃ v : Qshift.X (n + 2), (Qshift.d (n + 2) (n + 1)).hom v = u := by
    rw [hQshift_d n] at hu
    rw [hQshift_d (n + 1)]
    exact hQ_exact_ge2 (n + 1) u hu
  let PB1 : ProjectiveResolution (ModuleCat.of R B1) :=
    projectiveResolutionOfExact B1 Qshift (fun n => hQ_proj (n + 2)) p2
      hp2_surj hp2_comp hp2_exact hQshift_exact
  let eMQ (n : ℕ) : (M ⊗[R] (R ⊗[S] PN.complex.X n)) ≃ₗ[S] (M ⊗[S] PN.complex.X n) :=
    baseChangeTensorEquiv (S := S) (R := R) (M := M) (X := PN.complex.X n) hsurj
  have heMQ_comm (n : ℕ) (t : M ⊗[R] (R ⊗[S] PN.complex.X (n + 1))) :
      eMQ n (LinearMap.lTensor M (dQ n) t) =
        LinearMap.lTensor M (PN.complex.d (n + 1) n).hom (eMQ (n + 1) t) :=
    baseChangeTensorEquiv_comm (S := S) (R := R) (M := M) hsurj
      (PN.complex.d (n + 1) n).hom t
  let tensorS := (tensoringLeft (ModuleCat.{u} S)).obj (ModuleCat.of S M)
  let KSN : ChainComplex (ModuleCat.{u} S) ℕ := (tensorS.mapHomologicalComplex _).obj PN.complex
  have hTorS_iso (i : ℕ) : Nonempty (torMod S M N i ≃ₗ[S] KSN.homology i) :=
    ⟨(PN.isoLeftDerivedObj tensorS i).toLinearEquiv⟩
  have hTorS_zero : Nonempty (torMod S M N 0 ≃ₗ[S] ((M ⊗[R] (R ⊗[S] PN.complex.X 0)) ⧸ LinearMap.range (LinearMap.lTensor M (dQ 0)))) := by
    obtain ⟨e1⟩ := hTorS_iso 0
    obtain ⟨e2⟩ := homology_zero_equiv_quot_range KSN
    let q : KSN.X 0 →ₗ[S] ((M ⊗[R] (R ⊗[S] PN.complex.X 0)) ⧸ LinearMap.range (LinearMap.lTensor M (dQ 0))) :=
      ((Submodule.mkQ (LinearMap.range (LinearMap.lTensor M (dQ 0)))).restrictScalars S).comp
        (eMQ 0).symm.toLinearMap
    have hq_surj : Function.Surjective q :=
      (Submodule.mkQ_surjective _).comp (eMQ 0).symm.surjective
    have hq_ker : LinearMap.ker q = LinearMap.range (KSN.d 1 0).hom := by
      ext y
      change Submodule.Quotient.mk ((eMQ 0).symm y) = 0 ↔ y ∈ LinearMap.range (KSN.d 1 0).hom
      rw [Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨t, ht⟩
        let y' : M ⊗[S] PN.complex.X 0 := y
        refine ⟨eMQ 1 t, ?_⟩
        change LinearMap.lTensor M (PN.complex.d 1 0).hom (eMQ 1 t) = y'
        rw [← heMQ_comm 0 t, ht, (eMQ 0).apply_symm_apply y']
      · rintro ⟨z, rfl⟩
        let z' : M ⊗[S] PN.complex.X 1 := z
        refine ⟨(eMQ 1).symm z', ?_⟩
        apply (eMQ 0).injective
        rw [heMQ_comm 0, (eMQ 1).apply_symm_apply z']
        exact ((eMQ 0).apply_symm_apply (LinearMap.lTensor M (PN.complex.d 1 0).hom z')).symm
    let eQ0 : (KSN.X 0 ⧸ LinearMap.range (KSN.d 1 0).hom) ≃ₗ[S]
        ((M ⊗[R] (R ⊗[S] PN.complex.X 0)) ⧸ LinearMap.range (LinearMap.lTensor M (dQ 0))) :=
      (Submodule.quotEquivOfEq _ _ hq_ker.symm).trans (q.quotKerEquivOfSurjective hq_surj)
    exact ⟨e1.trans (e2.trans eQ0)⟩
  have hTorS_succ_len (k : ℕ) :
      Module.length S (torMod S M N (k + 1)) =
        Module.length R (LinearMap.ker (LinearMap.lTensor M (dQ k)) ⧸
          (LinearMap.range (LinearMap.lTensor M (dQ (k + 1)))).comap
            (LinearMap.ker (LinearMap.lTensor M (dQ k))).subtype) := by
    obtain ⟨e1⟩ := hTorS_iso (k + 1)
    let fS := (LinearMap.lTensor M (dQ (k + 1))).restrictScalars S
    let gS := (LinearMap.lTensor M (dQ k)).restrictScalars S
    obtain ⟨e2⟩ := homology_succ_equiv_of_iso KSN k (eMQ k) (eMQ (k + 1)) (eMQ (k + 2))
      fS gS (fun t => heMQ_comm (k + 1) t) (fun t => heMQ_comm k t)
    let KR := LinearMap.ker (LinearMap.lTensor M (dQ k))
    let RR : Submodule R KR := (LinearMap.range (LinearMap.lTensor M (dQ (k + 1)))).comap KR.subtype
    let q : LinearMap.ker gS →ₗ[S] (KR ⧸ RR) :=
      { toFun := fun u => Submodule.Quotient.mk ⟨u.1, u.2⟩
        map_add' := fun u v => rfl
        map_smul' := fun s u => by
          change Submodule.Quotient.mk (s • (⟨u.1, u.2⟩ : KR)) =
            s • Submodule.Quotient.mk (⟨u.1, u.2⟩ : KR)
          rfl }
    have hq_surj : Function.Surjective q := by
      intro w
      obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective RR w
      exact ⟨⟨u, hu⟩, rfl⟩
    have hq_ker : LinearMap.ker q = (LinearMap.range fS).comap (LinearMap.ker gS).subtype := by
      ext ⟨u, hu⟩
      change Submodule.Quotient.mk (⟨u, hu⟩ : KR) = 0 ↔ u ∈ LinearMap.range fS
      rw [Submodule.Quotient.mk_eq_zero]
      rfl
    let e3 : (LinearMap.ker gS ⧸ (LinearMap.range fS).comap (LinearMap.ker gS).subtype) ≃ₗ[S]
        (KR ⧸ RR) :=
      (Submodule.quotEquivOfEq _ _ hq_ker.symm).trans (q.quotKerEquivOfSurjective hq_surj)
    rw [e1.length_eq, e2.length_eq, e3.length_eq,
      Module.length_eq_of_surjective (S := S) (R := R) hsurj]
  let FR := (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R M)
  let KRB1 : ChainComplex (ModuleCat.{u} R) ℕ := (FR.mapHomologicalComplex _).obj PB1.complex
  have hTorS_ge3 (k : ℕ) :
      Module.length S (torMod S M N (k + 3)) = Module.length R (torMod R M B1 (k + 1)) := by
    have eR1 : torMod R M B1 (k + 1) ≃ₗ[R] KRB1.homology (k + 1) :=
      (PB1.isoLeftDerivedObj FR (k + 1)).toLinearEquiv
    obtain ⟨eR2⟩ := homology_succ_equiv_of_iso KRB1 k
      (LinearEquiv.refl R (M ⊗[R] (R ⊗[S] PN.complex.X (k + 2))))
      (LinearEquiv.refl R (M ⊗[R] (R ⊗[S] PN.complex.X (k + 3))))
      (LinearEquiv.refl R (M ⊗[R] (R ⊗[S] PN.complex.X (k + 4))))
      (LinearMap.lTensor M (dQ (k + 3)))
      (LinearMap.lTensor M (dQ (k + 2)))
      (fun t => by
        change LinearMap.lTensor M (dQ (k + 3)) t = LinearMap.lTensor M (Qshift.d (k + 2) (k + 1)).hom t
        rw [hQshift_d (k + 1)])
      (fun t => by
        change LinearMap.lTensor M (dQ (k + 2)) t = LinearMap.lTensor M (Qshift.d (k + 1) k).hom t
        rw [hQshift_d k])
    rw [hTorS_succ_len (k + 2), eR1.length_eq, eR2.length_eq]
  obtain ⟨δ1, hδ1_1, hδ1_2, hδ1_3⟩ := horseshoe_tor_les (R := R) M (A := B0) B0.subtype εQ
    (Submodule.subtype_injective B0) hεQ_surj hSES1
  obtain ⟨δ2, hδ2_1, hδ2_2, hδ2_3⟩ := horseshoe_tor_les (R := R) M (A := Z1) (C := B0)
    Z1.subtype (dQ 0).rangeRestrict
    (Submodule.subtype_injective Z1) (dQ 0).surjective_rangeRestrict hSES2
  obtain ⟨δ3, hδ3_1, hδ3_2, hδ3_3⟩ := horseshoe_tor_les (R := R) M (A := B1) (B := Z1) (C := N)
    B1.subtype ψ (Submodule.subtype_injective B1) hψ_surj hSES3
  have hTorB0_equiv (k : ℕ) :
      Nonempty (torMod R M N (k + 2) ≃ₗ[R] torMod R M B0 (k + 1)) := by
    let _ := hQ_proj 0
    have hsub1 : Subsingleton (torMod R M ((R ⊗[S] PN.complex.X 0)) (k + 1)) :=
      tor_succ_subsingleton_of_projective M ((R ⊗[S] PN.complex.X 0)) k
    have hsub2 : Subsingleton (torMod R M ((R ⊗[S] PN.complex.X 0)) (k + 2)) :=
      tor_succ_subsingleton_of_projective M ((R ⊗[S] PN.complex.X 0)) (k + 1)
    have hbij : Function.Bijective (δ1 (k + 1)) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨z, hz⟩ := (hδ1_3 (k + 1) x).mp hx
        rw [Subsingleton.elim z 0, map_zero] at hz
        exact hz.symm
      · intro y
        exact (hδ1_1 (k + 1) y).mp (Subsingleton.elim _ _)
    exact ⟨LinearEquiv.ofBijective (δ1 (k + 1)) hbij⟩
  have hTorZ1_equiv (k : ℕ) :
      Nonempty (torMod R M N (k + 3) ≃ₗ[R] torMod R M Z1 (k + 1)) := by
    let _ := hQ_proj 1
    have hsub1 : Subsingleton (torMod R M ((R ⊗[S] PN.complex.X 1)) (k + 1)) :=
      tor_succ_subsingleton_of_projective M ((R ⊗[S] PN.complex.X 1)) k
    have hsub2 : Subsingleton (torMod R M ((R ⊗[S] PN.complex.X 1)) (k + 2)) :=
      tor_succ_subsingleton_of_projective M ((R ⊗[S] PN.complex.X 1)) (k + 1)
    have hbij : Function.Bijective (δ2 (k + 1)) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨z, hz⟩ := (hδ2_3 (k + 1) x).mp hx
        rw [Subsingleton.elim z 0, map_zero] at hz
        exact hz.symm
      · intro y
        exact (hδ2_1 (k + 1) y).mp (Subsingleton.elim _ _)
    obtain ⟨e1⟩ := hTorB0_equiv (k + 1)
    exact ⟨e1.trans (LinearEquiv.ofBijective (δ2 (k + 1)) hbij)⟩
  let α : (M ⊗[R] B1) →ₗ[R] (M ⊗[R] Z1) := LinearMap.lTensor M B1.subtype
  let β : (M ⊗[R] Z1) →ₗ[R] (M ⊗[R] (R ⊗[S] PN.complex.X 1)) := LinearMap.lTensor M Z1.subtype
  let γ : (M ⊗[R] B0) →ₗ[R] (M ⊗[R] (R ⊗[S] PN.complex.X 0)) := LinearMap.lTensor M B0.subtype
  let Lp1 : (M ⊗[R] (R ⊗[S] PN.complex.X 1)) →ₗ[R] (M ⊗[R] B0) := LinearMap.lTensor M (dQ 0).rangeRestrict
  let Lp2 : (M ⊗[R] (R ⊗[S] PN.complex.X 2)) →ₗ[R] (M ⊗[R] B1) := LinearMap.lTensor M p2
  have hLp1_surj : Function.Surjective Lp1 :=
    LinearMap.lTensor_surjective M (dQ 0).surjective_rangeRestrict
  have hLp2_surj : Function.Surjective Lp2 :=
    LinearMap.lTensor_surjective M hp2_surj
  have hd0_fac : LinearMap.lTensor M (dQ 0) = γ.comp Lp1 := by
    rw [← LinearMap.lTensor_comp]; rfl
  have hd1_fac : LinearMap.lTensor M (dQ 1) = (β.comp α).comp Lp2 := by
    rw [LinearMap.comp_assoc, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]; rfl
  have hker_Lp1 : LinearMap.ker Lp1 = LinearMap.range β :=
    LinearMap.exact_iff.mp (lTensor_exact M (LinearMap.exact_iff.mpr hSES2.symm)
      (dQ 0).surjective_rangeRestrict)
  have hker_Lp2 : LinearMap.ker Lp2 = LinearMap.range (LinearMap.lTensor M (dQ 2)) := by
    have hex_d2 : Function.Exact (dQ 2) p2 := fun u => by
      constructor
      · intro hu
        have h0 : dQ 1 u = 0 := congrArg (fun z : B1 => z.1.1) hu
        exact hQ_exact_ge2 0 u h0
      · rintro ⟨v, rfl⟩
        apply Subtype.ext; apply Subtype.ext; exact hdQ_sq 1 v
    exact LinearMap.exact_iff.mp (lTensor_exact M hex_d2 hp2_surj)
  have hker_γ_len : Module.length R (LinearMap.ker γ) = Module.length R (torMod R M N 1) := by
    let _ := hQ_proj 0
    have hsub : Subsingleton (torMod R M ((R ⊗[S] PN.complex.X 0)) 1) :=
      tor_succ_subsingleton_of_projective M ((R ⊗[S] PN.complex.X 0)) 0
    have hδ1_inj : Function.Injective (δ1 0) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨z, hz⟩ := (hδ1_3 0 x).mp hx
      rw [Subsingleton.elim z 0, map_zero] at hz
      exact hz.symm
    rw [length_ker_lTensor_eq_range_delta M B0.subtype (δ1 0) (hδ1_1 0),
      (LinearEquiv.ofInjective (δ1 0) hδ1_inj).length_eq.symm]
  have hker_β_len : Module.length R (LinearMap.ker β) = Module.length R (torMod R M N 2) := by
    let _ := hQ_proj 1
    have hsub : Subsingleton (torMod R M ((R ⊗[S] PN.complex.X 1)) 1) :=
      tor_succ_subsingleton_of_projective M ((R ⊗[S] PN.complex.X 1)) 0
    have hδ2_inj : Function.Injective (δ2 0) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨z, hz⟩ := (hδ2_3 0 x).mp hx
      rw [Subsingleton.elim z 0, map_zero] at hz
      exact hz.symm
    obtain ⟨eB0⟩ := hTorB0_equiv 0
    rw [length_ker_lTensor_eq_range_delta M Z1.subtype (δ2 0) (hδ2_1 0),
      (LinearEquiv.ofInjective (δ2 0) hδ2_inj).length_eq.symm, eB0.length_eq]
  have hker_α_len : Module.length R (LinearMap.ker α) = Module.length R (LinearMap.range (δ3 0)) :=
    length_ker_lTensor_eq_range_delta M B1.subtype (δ3 0) (hδ3_1 0)
  have hcoker_α_len :
      Module.length R ((M ⊗[R] Z1) ⧸ LinearMap.range α) = Module.length R (torMod R M N 0) := by
    have hsurj : Function.Surjective (LinearMap.lTensor M ψ) :=
      LinearMap.lTensor_surjective M hψ_surj
    have hker : LinearMap.ker (LinearMap.lTensor M ψ) = LinearMap.range α :=
      LinearMap.exact_iff.mp (lTensor_exact M (LinearMap.exact_iff.mpr hSES3.symm) hψ_surj)
    let e1 := (Submodule.quotEquivOfEq _ _ hker.symm).trans
      ((LinearMap.lTensor M ψ).quotKerEquivOfSurjective hsurj)
    rw [e1.length_eq, (torZeroEquiv R M N).length_eq]
  have hs0_len : Module.length S (torMod S M N 0) = Module.length R (torMod R M N 0) := by
    obtain ⟨eS0⟩ := hTorS_zero
    rw [eS0.length_eq,
      Module.length_eq_of_surjective (S := S) (R := R) hsurj]
    have hrange_d0 : LinearMap.range (LinearMap.lTensor M (dQ 0)) = LinearMap.range γ := by
      rw [hd0_fac, LinearMap.range_comp, LinearMap.range_eq_top.mpr hLp1_surj, Submodule.map_top]
    have hsurj : Function.Surjective (LinearMap.lTensor M εQ) :=
      LinearMap.lTensor_surjective M hεQ_surj
    have hker : LinearMap.ker (LinearMap.lTensor M εQ) = LinearMap.range γ :=
      LinearMap.exact_iff.mp (lTensor_exact M (LinearMap.exact_iff.mpr hSES1.symm) hεQ_surj)
    let e := (Submodule.quotEquivOfEq _ _ (hrange_d0.trans hker.symm)).trans
      ((LinearMap.lTensor M εQ).quotKerEquivOfSurjective hsurj)
    rw [e.length_eq, (torZeroEquiv R M N).length_eq]
  have hs2_len : Module.length S (torMod S M N 2) = Module.length R (LinearMap.ker (β.comp α)) := by
    rw [hTorS_succ_len 1]
    exact length_quot_ker_comp_of_surj (LinearMap.lTensor M (dQ 2)) Lp2 (β.comp α)
      (LinearMap.lTensor M (dQ 1)) hLp2_surj hd1_fac hker_Lp2
  let J : Submodule R (LinearMap.range β) :=
    (LinearMap.range (β.comp α)).comap (LinearMap.range β).subtype
  have hs1_split : Module.length S (torMod S M N 1) =
      Module.length R (LinearMap.range β ⧸ J) + Module.length R (torMod R M N 1) := by
    rw [hTorS_succ_len 0, ← hker_γ_len]
    have hrange_d1 : LinearMap.range (LinearMap.lTensor M (dQ 1)) = LinearMap.range (β.comp α) := by
      ext y
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨Lp2 u, (LinearMap.congr_fun hd1_fac u).symm⟩
      · rintro ⟨b, rfl⟩
        obtain ⟨u, rfl⟩ := hLp2_surj b
        exact ⟨u, LinearMap.congr_fun hd1_fac u⟩
    exact length_quot_ker_split (LinearMap.lTensor M (dQ 1)) α β Lp1 γ
      (LinearMap.lTensor M (dQ 0)) hLp1_surj hd0_fac hker_Lp1 hrange_d1
  have hka_fin : Module.length R (LinearMap.ker α) ≠ ⊤ := by
    rw [hker_α_len]
    exact ne_top_of_le_ne_top (hTorR_len_fin 1)
      (Module.length_le_of_surjective (δ3 0).rangeRestrict (δ3 0).surjective_rangeRestrict)
  have hkb_fin : Module.length R (LinearMap.ker β) ≠ ⊤ := hker_β_len ▸ hTorR_len_fin 2
  have hca_fin : Module.length R ((M ⊗[R] Z1) ⧸ LinearMap.range α) ≠ ⊤ :=
    hcoker_α_len ▸ hTorR_len_fin 0
  have hKC := length_ker_coker_comp α β hka_fin hkb_fin hca_fin
  let s (i : ℕ) : ℤ := ((Module.length S (torMod S M N i)).toNat : ℤ)
  let t (i : ℕ) : ℤ := ((Module.length R (torMod R M N i)).toNat : ℤ)
  let r (k : ℕ) : ℤ := ((Module.length R (LinearMap.range (δ3 k))).toNat : ℤ)
  have hbase : s 0 - s 1 + s 2 = r 0 - t 1 + t 2 := by
    have hs0 : (Module.length S (torMod S M N 0)).toNat = (Module.length R (torMod R M N 0)).toNat :=
      congrArg ENat.toNat hs0_len
    have hs1 : (Module.length S (torMod S M N 1)).toNat =
        (Module.length R (LinearMap.range β ⧸ J)).toNat + (Module.length R (torMod R M N 1)).toNat := by
      have heq := hs1_split
      rw [← ENat.natCast_toNat hKC.2.1, ← ENat.natCast_toNat (hTorR_len_fin 1), ← Nat.cast_add] at heq
      rw [heq, ENat.toNat_natCast]
    have hs2 : (Module.length S (torMod S M N 2)).toNat =
        (Module.length R (LinearMap.ker (β.comp α))).toNat :=
      congrArg ENat.toNat hs2_len
    have hka : (Module.length R (LinearMap.ker α)).toNat =
        (Module.length R (LinearMap.range (δ3 0))).toNat :=
      congrArg ENat.toNat hker_α_len
    have hkb : (Module.length R (LinearMap.ker β)).toNat =
        (Module.length R (torMod R M N 2)).toNat :=
      congrArg ENat.toNat hker_β_len
    have hca : (Module.length R ((M ⊗[R] Z1) ⧸ LinearMap.range α)).toNat =
        (Module.length R (torMod R M N 0)).toNat :=
      congrArg ENat.toNat hcoker_α_len
    have hnat := hKC.2.2
    rw [← hs2, hca, hka, hkb] at hnat
    dsimp only [s, t, r, J] at *
    omega
  have hstep (m : ℕ) : s (m + 3) = r (m + 1) + r m + t (m + 3) - t (m + 1) := by
    obtain ⟨eZ⟩ := hTorZ1_equiv m
    have hZ_fin : Module.length R (torMod R M Z1 (m + 1)) ≠ ⊤ := by
      rw [← eZ.length_eq]; exact hTorR_len_fin (m + 3)
    have hZ_len : (Module.length R (torMod R M Z1 (m + 1))).toNat =
        (Module.length R (torMod R M N (m + 3))).toNat :=
      congrArg ENat.toNat eZ.length_eq.symm
    have hB1_mid := length_nat_of_exact_middle (δ3 (m + 1)) (torMap M B1.subtype (m + 1))
      (hδ3_1 (m + 1)) (hTorR_len_fin (m + 2)) hZ_fin
    have hZ1_mid := length_nat_of_exact_middle (torMap M B1.subtype (m + 1)) (torMap M ψ (m + 1))
      (hδ3_2 (m + 1)) hB1_mid.1 (hTorR_len_fin (m + 1))
    have hN_mid : (Module.length R (torMod R M N (m + 1))).toNat =
        (Module.length R (LinearMap.range (torMap M ψ (m + 1)))).toNat +
          (Module.length R (LinearMap.range (δ3 m))).toNat := by
      have hker_eq : LinearMap.ker (δ3 m) = LinearMap.range (torMap M ψ (m + 1)) :=
        LinearMap.exact_iff.mp (hδ3_3 m)
      have hrf_fin : Module.length R (LinearMap.ker (δ3 m)) ≠ ⊤ :=
        ne_top_of_le_ne_top (hTorR_len_fin (m + 1))
          (Module.length_le_of_injective (LinearMap.ker (δ3 m)).subtype (Submodule.subtype_injective _))
      have hrg_fin : Module.length R (LinearMap.range (δ3 m)) ≠ ⊤ :=
        ne_top_of_le_ne_top (hTorR_len_fin (m + 1))
          (Module.length_le_of_surjective (δ3 m).rangeRestrict (δ3 m).surjective_rangeRestrict)
      have hsplit := length_nat_add_of_exact (LinearMap.ker (δ3 m)).subtype (δ3 m).rangeRestrict
        (Submodule.subtype_injective _) (δ3 m).surjective_rangeRestrict
        (fun b => by
          constructor
          · intro hb; exact ⟨⟨b, congrArg Subtype.val hb⟩, rfl⟩
          · rintro ⟨⟨b, hb⟩, rfl⟩; exact Subtype.ext hb)
        hrf_fin hrg_fin
      rw [hsplit.2, (LinearEquiv.ofEq _ _ hker_eq).length_eq]
    have hs_eq : (Module.length S (torMod S M N (m + 3))).toNat =
        (Module.length R (torMod R M B1 (m + 1))).toNat :=
      congrArg ENat.toNat (hTorS_ge3 m)
    dsimp only [s, t, r]
    omega
  have hs_sub (i : ℕ) (hi : n < i) : Subsingleton (torMod S M N i) :=
    tor_subsingleton_of_hasFiniteProjRes M _ N (hasFiniteProjRes_of_isRegularLocalRing S N)
      i (hn.trans_lt hi)
  let d := n+1
  have hr_zero : r d = 0 := by
    have hB : Module.length R (torMod R M B1 (n+1)) = 0 := by
      rw [← hTorS_ge3 n]
      exact Module.length_eq_zero_iff.mpr (hs_sub _ (by omega))
    have : Subsingleton (torMod R M B1 d) := Module.length_eq_zero_iff.mp hB
    simp [r]
  have hs_zero (i : ℕ) (hi : d+2 < i) : s i = 0 := by
    have := hs_sub i (by omega)
    simp [s]
  have hsum_tail (n : ℕ) :
      ∑ m ∈ Finset.range n, (-1 : ℤ) ^ (m + 3) * s (m + 3) =
        (-1 : ℤ) ^ (n + 2) * r n - r 0 +
          (-1 : ℤ) ^ (n + 2) * t (n + 2) + (-1 : ℤ) ^ (n + 1) * t (n + 1) + t 1 - t 2 := by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      ring
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hstep k]
      have hp1 : (-1 : ℤ) ^ (k + 3) = -((-1 : ℤ) ^ (k + 2)) := by rw [pow_succ]; ring
      have hp2 : (-1 : ℤ) ^ (k + 2) = -((-1 : ℤ) ^ (k + 1)) := by rw [pow_succ]; ring
      rw [hp1, hp2]
      ring
  have hsum_theta : ∑ i ∈ Finset.range (d + 3), (-1 : ℤ) ^ i * s i =
      (-1 : ℤ) ^ (d+2) * t (d+2) + (-1 : ℤ) ^ (d+1) * t (d+1) := by
    have hsplit : ∑ i ∈ Finset.range (d + 3), (-1 : ℤ) ^ i * s i =
        (s 0 - s 1 + s 2) + ∑ m ∈ Finset.range d, (-1 : ℤ) ^ (m + 3) * s (m + 3) := by
      have h1 : d + 3 = 3 + d := by omega
      rw [h1, Finset.sum_range_add]
      have h3 : ∑ i ∈ Finset.range 3, (-1 : ℤ) ^ i * s i = s 0 - s 1 + s 2 := by
        simp [Finset.sum_range_succ]; ring
      rw [h3]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [add_comm 3 m]
    rw [hsplit, hbase, hsum_tail d, hr_zero]
    ring
  unfold intersectionMultiplicity
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (d + 3))]
  · exact hsum_theta
  · intro i hi
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hi ⊢
    by_contra hle
    have h0 : s i = 0 := hs_zero i (by omega)
    exact hi (by dsimp [s] at h0; rw [h0, mul_zero])

lemma vanish_common_parameter_aux
    (S : Type u) [CommRing S] [IsRegularLocalRing S] [IsDomain S]
    (g : S) (hg_ne : g ≠ 0)
    (R : Type u) [CommRing R] [Algebra S R] [IsRegularLocalRing R]
    (hsurj : Function.Surjective (algebraMap S R))
    (hsurj_tmul : ∀ {X : Type u} [AddCommGroup X] [Module S X] (u : R ⊗[S] X),
      ∃ x : X, (1 : R) ⊗ₜ[S] x = u)
    (hone_tmul_zero_iff : ∀ {X : Type u} [AddCommGroup X] [Module S X] (x : X),
      (1 : R) ⊗ₜ[S] x = 0 ↔ ∃ y : X, g • y = x)
    (P Q : Ideal S) (hPQ : (P ⊔ Q).radical = maximalIdeal S)
    (M : Type u) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
    [Module.Finite S M] [Module.Finite R M]
    (N : Type u) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower S R N]
    [Module.Finite S N] [Module.Finite R N]
    (hM_annP : ∀ a ∈ P, ∀ m : M, a • m = 0)
    (hN_annQ : ∀ a ∈ Q, ∀ n : N, a • n = 0)
    (hgN : ∀ n : N, g • n = 0) :
    intersectionMultiplicity S M N = 0 := by
  let d : ℕ := (maximalIdeal R).spanFinrank
  have hN_res : HasFiniteProjRes R d N := hasFiniteProjRes_of_isRegularLocalRing R N
  have hTorR_sub (i : ℕ) (hi : d < i) : Subsingleton (torMod R M N i) :=
    tor_subsingleton_of_hasFiniteProjRes M d N hN_res i hi
  have hTorR_fin (i : ℕ) : Module.Finite R (torMod R M N i) :=
    tor_finite_of_hasFiniteProjRes M d N hN_res i
  have hTorR_len_fin (i : ℕ) : Module.length R (torMod R M N i) ≠ ⊤ := by
    let _ : Module.Finite R (torMod R M N i) := hTorR_fin i
    let _ : Module S (torMod R M N i) := Module.compHom _ (algebraMap S R)
    let _ : IsScalarTower S R (torMod R M N i) :=
      ⟨fun s r x => by
        obtain ⟨a, rfl⟩ := hsurj r
        rw [Algebra.smul_def, mul_smul]; rfl⟩
    let _ : Module.Finite S (torMod R M N i) := by
      obtain ⟨r, g', hg'⟩ := exists_finite_free_surj (R := R) (torMod R M N i)
      let liftS : (Fin r → S) →ₗ[S] (Fin r → R) :=
        { toFun := fun v j => algebraMap S R (v j)
          map_add' := fun u v => by ext j; exact map_add _ _ _
          map_smul' := fun s v => by
            ext j
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def, map_mul] }
      have hliftS : Function.Surjective liftS := fun w => by
        refine ⟨fun j => Classical.choose (hsurj (w j)), ?_⟩
        ext j; exact Classical.choose_spec (hsurj (w j))
      exact Module.Finite.of_surjective ((g'.restrictScalars S).comp liftS) (hg'.comp hliftS)
    rw [← Module.length_eq_of_surjective (S := S) (R := R) hsurj]
    refine length_ne_top_of_annihilated_radical_eq_maximalIdeal hPQ fun a ha x => ?_
    rw [Submodule.mem_sup] at ha
    obtain ⟨p, hp, q, hq, rfl⟩ := ha
    change (algebraMap S R (p + q)) • x = 0
    rw [map_add, add_smul]
    have hp0 : (algebraMap S R p) • x = 0 :=
      tor_smul_eq_zero_left (R := R) M N (a := algebraMap S R p)
        (fun m => by rw [algebraMap_smul]; exact hM_annP p hp m) i x
    have hq0 : (algebraMap S R q) • x = 0 :=
      tor_smul_eq_zero_right (R := R) M N (b := algebraMap S R q)
        (fun n => by rw [algebraMap_smul]; exact hN_annQ q hq n) i x
    rw [hp0, hq0, add_zero]
  let n := max (maximalIdeal S).spanFinrank d
  rw [theta_common S g hg_ne R hsurj (@hsurj_tmul) (@hone_tmul_zero_iff)
    M N hgN hTorR_len_fin n (le_max_left _ _)]
  have h1 := hTorR_sub (n+3) (by omega)
  have h2 := hTorR_sub (n+2) (by omega)
  simp

theorem vanish_common_parameter
    (S : Type u) [CommRing S] [IsRegularLocalRing S]
    (g : S) (_hg_mem : g ∈ maximalIdeal S) (hg_ne : g ≠ 0)
    (hR_reg : IsRegularLocalRing (S ⧸ Ideal.span {g}))
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime]
    (hgP : g ∈ P) (hgQ : g ∈ Q)
    (hPQ : (P ⊔ Q).radical = maximalIdeal S) :
    intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0 := by
  let _ : IsDomain S := isDomain_of_isRegularLocalRing S
  let I : Ideal S := Ideal.span {g}
  have hI_le_P : I ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgP)
  have hI_le_Q : I ≤ Q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgQ)
  have hM_annP : ∀ a ∈ P, ∀ m : S ⧸ P, a • m = 0 := fun a ha m => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective m
    change Ideal.Quotient.mk P (a * s) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (P.mul_mem_right s ha)
  have hN_annQ : ∀ a ∈ Q, ∀ n : S ⧸ Q, a • n = 0 := fun a ha n => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective n
    change Ideal.Quotient.mk Q (a * s) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Q.mul_mem_right s ha)
  let _ : IsRegularLocalRing (S ⧸ I) := hR_reg
  let _ : Module (S ⧸ I) (S ⧸ P) :=
    Module.compHom (S ⧸ P) (Ideal.Quotient.lift I (Module.toAddMonoidEnd S (S ⧸ P))
      (fun a ha => AddMonoidHom.ext fun m => hM_annP a (hI_le_P ha) m))
  let _ : Module (S ⧸ I) (S ⧸ Q) :=
    Module.compHom (S ⧸ Q) (Ideal.Quotient.lift I (Module.toAddMonoidEnd S (S ⧸ Q))
      (fun a ha => AddMonoidHom.ext fun n => hN_annQ a (hI_le_Q ha) n))
  let _ : IsScalarTower S (S ⧸ I) (S ⧸ P) :=
    ⟨fun s r m => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      change (s * a) • m = s • (a • m)
      exact mul_smul s a m⟩
  let _ : IsScalarTower S (S ⧸ I) (S ⧸ Q) :=
    ⟨fun s r n => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      change (s * a) • n = s • (a • n)
      exact mul_smul s a n⟩
  let _ : Module.Finite S (S ⧸ P) :=
    Module.Finite.of_surjective (Submodule.mkQ P) (Submodule.mkQ_surjective P)
  let _ : Module.Finite S (S ⧸ Q) :=
    Module.Finite.of_surjective (Submodule.mkQ Q) (Submodule.mkQ_surjective Q)
  let _ : Module.Finite (S ⧸ I) (S ⧸ P) := Module.Finite.of_restrictScalars_finite S (S ⧸ I) (S ⧸ P)
  let _ : Module.Finite (S ⧸ I) (S ⧸ Q) := Module.Finite.of_restrictScalars_finite S (S ⧸ I) (S ⧸ Q)
  refine vanish_common_parameter_aux S g hg_ne (S ⧸ I) Ideal.Quotient.mk_surjective
    (fun {X} _ _ u => exists_one_tmul_eq I u)
    (fun {X} _ _ x => ?_) P Q hPQ (S ⧸ P) (S ⧸ Q) hM_annP hN_annQ (hN_annQ g hgQ)
  constructor
  · intro h0
    have hmem : x ∈ I • (⊤ : Submodule S X) :=
      mem_ideal_smul_top_of_one_tmul_eq_zero I h0
    have hle : I • (⊤ : Submodule S X) ≤ LinearMap.range (g • (LinearMap.id : X →ₗ[S] X)) := by
      rw [Submodule.smul_le]
      rintro a ha y -
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨s • y, by change g • (s • y) = (g * s) • y; rw [mul_smul]⟩
    obtain ⟨y, hy⟩ := hle hmem
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    rw [← TensorProduct.smul_tmul]
    have hg0 : g • (1 : S ⧸ I) = 0 := by
      change Ideal.Quotient.mk I (g * 1) = 0
      rw [mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hg0, TensorProduct.zero_tmul]
end ChangeOfRings
end Serre
end

section
/-
Adapted for version 4.36 from lefttosolve2/open-math-agents (Apache-2.0)
reductions/SerreMultiplicityConjectures.intersectionMultiplicity_pos_of_unramified.R1.lean
Reduction credited to treybeathard-jpg. Adapted to arbitrary ambient rings and universes.
Includes the H1 completion proof from proofs/ of the same repository.
-/

namespace SerreCompletionDim

open Ideal IsLocalRing Module TensorProduct

section Helpers

private def quotMap {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    (f : A →+* B) (h : I ≤ J.comap f) : A ⧸ I →+* B ⧸ J :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp f) fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (h ha)

private lemma quotMap_mk {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    (f : A →+* B) (h : I ≤ J.comap f) (a : A) :
    quotMap I J f h (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J (f a) :=
  rfl

end Helpers

section NoetherianCompletion

private lemma trunc_aeval_compat {A : Type*} [CommRing A] {s : Finset A}
    {m n : ℕ} (hle : m ≤ n)
    (hpow : ∀ k, MvPolynomial.idealOfVars (↥s) A ^ k ≤
      ((Ideal.span (s : Set A)) ^ k).comap
        (MvPolynomial.aeval (Subtype.val : ↥s → A)).toRingHom) :
    (Ideal.Quotient.factorPow (Ideal.span (s : Set A)) hle).comp
      ((quotMap (MvPolynomial.idealOfVars (↥s) A ^ n) ((Ideal.span (s : Set A)) ^ n)
        (MvPolynomial.aeval (Subtype.val : ↥s → A)).toRingHom (hpow n)).comp
        (MvPowerSeries.truncTotalAlgHom (↥s) A n).toRingHom) =
    (quotMap (MvPolynomial.idealOfVars (↥s) A ^ m) ((Ideal.span (s : Set A)) ^ m)
      (MvPolynomial.aeval (Subtype.val : ↥s → A)).toRingHom (hpow m)).comp
      (MvPowerSeries.truncTotalAlgHom (↥s) A m).toRingHom := by
  ext p
  change Ideal.Quotient.factorPow (Ideal.span (s : Set A)) hle
      (Ideal.Quotient.mk ((Ideal.span (s : Set A)) ^ n)
        ((MvPolynomial.aeval (Subtype.val : ↥s → A)) (MvPowerSeries.truncTotal n p))) =
    Ideal.Quotient.mk ((Ideal.span (s : Set A)) ^ m)
      ((MvPolynomial.aeval (Subtype.val : ↥s → A)) (MvPowerSeries.truncTotal m p))
  rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
  exact hpow m (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl p)

theorem adicCompletion_isNoetherianRing (A : Type*) [CommRing A] [IsNoetherianRing A]
    (J : Ideal A) : IsNoetherianRing (AdicCompletion J A) := by
  classical
  have hJfg : J.FG := Ideal.fg_of_isNoetherianRing J
  obtain ⟨s, hs⟩ := hJfg
  subst hs
  let J0 : Ideal A := Ideal.span (s : Set A)
  let φ : MvPolynomial (↥s) A →ₐ[A] A := MvPolynomial.aeval (Subtype.val : ↥s → A)
  have hmapV : (MvPolynomial.idealOfVars (↥s) A).map φ.toRingHom = J0 := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span]
    congr 1
    ext x
    simp [φ]
  have hpow : ∀ k : ℕ, MvPolynomial.idealOfVars (↥s) A ^ k ≤ (J0 ^ k).comap φ.toRingHom := by
    intro k
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hmapV]
  let f : (n : ℕ) → MvPowerSeries (↥s) A →+* A ⧸ J0 ^ n := fun n =>
    (quotMap (MvPolynomial.idealOfVars (↥s) A ^ n) (J0 ^ n) φ.toRingHom (hpow n)).comp
      (MvPowerSeries.truncTotalAlgHom (↥s) A n).toRingHom
  let Ψ : MvPowerSeries (↥s) A →+* AdicCompletion J0 A :=
    AdicCompletion.liftRingHom J0 f (fun {m n} hle => trunc_aeval_compat hle hpow)
  have hΨ_C : ∀ a : A, Ψ (MvPowerSeries.C a) = algebraMap A (AdicCompletion J0 A) a := by
    intro a
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
    have hC : MvPowerSeries.C (σ := ↥s) a =
        ((MvPolynomial.C a : MvPolynomial (↥s) A) : MvPowerSeries (↥s) A) :=
      (MvPolynomial.coe_C a).symm
    have hcommC : MvPowerSeries.truncTotalAlgHom (↥s) A n (MvPowerSeries.C a) =
        Ideal.Quotient.mk _ (MvPolynomial.C a) := by
      rw [hC]
      exact (MvPowerSeries.truncTotalAlgHom (↥s) A n).commutes (MvPolynomial.C a)
    change quotMap _ _ φ.toRingHom (hpow n)
      (MvPowerSeries.truncTotalAlgHom (↥s) A n (MvPowerSeries.C a)) = _
    rw [hcommC, quotMap_mk]
    simp [φ]
  have hΨ_X : ∀ i : ↥s, Ψ (MvPowerSeries.X i) = algebraMap A (AdicCompletion J0 A) i.val := by
    intro i
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
    have hX : MvPowerSeries.X i =
        ((MvPolynomial.X i : MvPolynomial (↥s) A) : MvPowerSeries (↥s) A) :=
      (MvPolynomial.coe_X i).symm
    have hcommX : MvPowerSeries.truncTotalAlgHom (↥s) A n (MvPowerSeries.X i) =
        Ideal.Quotient.mk _ (MvPolynomial.X i) := by
      rw [hX]
      exact (MvPowerSeries.truncTotalAlgHom (↥s) A n).commutes (MvPolynomial.X i)
    change quotMap _ _ φ.toRingHom (hpow n)
      (MvPowerSeries.truncTotalAlgHom (↥s) A n (MvPowerSeries.X i)) = _
    rw [hcommX, quotMap_mk]
    simp [φ]
  let K : Ideal (MvPowerSeries (↥s) A) := Ideal.span (Set.range (MvPowerSeries.X : ↥s → _))
  have hKmap : K.map Ψ = J0.map (algebraMap A (AdicCompletion J0 A)) := by
    dsimp only [K, J0]
    rw [Ideal.map_span, Ideal.map_span]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.val, i.property, (hΨ_X i).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨MvPowerSeries.X ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, hΨ_X ⟨a, ha⟩⟩
  have hJ0_complete : IsAdicComplete (J0.map (algebraMap A (AdicCompletion J0 A)))
      (AdicCompletion J0 A) := AdicCompletion.isAdicComplete_self J0 ⟨s, rfl⟩
  have hHaus : IsHausdorff (K.map Ψ) (AdicCompletion J0 A) := by
    rw [hKmap]
    exact hJ0_complete.toIsHausdorff
  have hModSurj : Function.Surjective ((Ideal.Quotient.mk (K.map Ψ)).comp Ψ) := by
    intro q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ J0 y)
    refine ⟨MvPowerSeries.C a, ?_⟩
    simp only [RingHom.coe_comp, Function.comp_apply, hΨ_C]
    rw [Ideal.Quotient.eq, hKmap, ← AdicCompletion.ker_evalOneₐ_eq_map J0 ⟨s, rfl⟩,
      RingHom.mem_ker, map_sub]
    change AdicCompletion.evalOneₐ J0 (algebraMap A (AdicCompletion J0 A) a) -
      AdicCompletion.evalOneₐ J0 y = 0
    simp [AdicCompletion.algebraMap_apply, AdicCompletion.evalOneₐ_of, ha]
  have hSurj : Function.Surjective Ψ :=
    surjective_of_mk_map_comp_surjective Ψ hModSurj
  exact isNoetherianRing_of_surjective (MvPowerSeries (↥s) A) (AdicCompletion J0 A) Ψ hSurj

end NoetherianCompletion

section QuotientAndKrull

theorem adicCompletion_quotient_equiv (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) [IsLocalRing (R ⧸ I)] :
    Nonempty ((AdicCompletion (maximalIdeal R) R ⧸
      I.map (algebraMap R (AdicCompletion (maximalIdeal R) R))) ≃+*
      AdicCompletion (maximalIdeal (R ⧸ I)) (R ⧸ I)) := by
  have hIle : I ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hI
  have hMaxMap : ((maximalIdeal R).map (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by simpa using hIle)
  have hMaxEq : maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) :=
    (IsLocalRing.eq_maximalIdeal hMaxMap).symm
  have hpow : ∀ n : ℕ, maximalIdeal R ^ n ≤
      (maximalIdeal (R ⧸ I) ^ n).comap (Ideal.Quotient.mk I) := by
    intro n
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hMaxEq]
  let g : (n : ℕ) → AdicCompletion (maximalIdeal R) R →+*
      (R ⧸ I) ⧸ maximalIdeal (R ⧸ I) ^ n := fun n =>
    (quotMap (maximalIdeal R ^ n) (maximalIdeal (R ⧸ I) ^ n) (Ideal.Quotient.mk I) (hpow n)).comp
      (AdicCompletion.evalₐ (maximalIdeal R) n).toRingHom
  have hg_compat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorPow (maximalIdeal (R ⧸ I)) hle).comp (g n) = g m := by
    intro m n hle
    ext x
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R x
    have hev : ∀ k, g k (AdicCompletion.mk (maximalIdeal R) R c) =
        Ideal.Quotient.mk (maximalIdeal (R ⧸ I) ^ k) (Ideal.Quotient.mk I (c.val k)) := by
      intro k
      change quotMap _ _ (Ideal.Quotient.mk I) (hpow k)
        (AdicCompletion.evalₐ (maximalIdeal R) k (AdicCompletion.mk (maximalIdeal R) R c)) = _
      rw [AdicCompletion.evalₐ_mk, quotMap_mk]
    simp only [RingHom.coe_comp, Function.comp_apply, hev, Ideal.Quotient.factorPow,
      Ideal.Quotient.factor_mk]
    have hcm : Ideal.Quotient.mk (maximalIdeal R ^ m) (c.val n) =
        Ideal.Quotient.mk (maximalIdeal R ^ m) (c.val m) :=
      AdicCompletion.Ideal.mk_eq_mk (maximalIdeal R) hle c
    rw [Ideal.Quotient.eq] at hcm ⊢
    rw [← map_sub]
    exact hpow m hcm
  let πHat : AdicCompletion (maximalIdeal R) R →+*
      AdicCompletion (maximalIdeal (R ⧸ I)) (R ⧸ I) :=
    AdicCompletion.liftRingHom (maximalIdeal (R ⧸ I)) g hg_compat
  have hsmul_eq : ∀ n : ℕ,
      (maximalIdeal R ^ n • (⊤ : Submodule R (R ⧸ I))).restrictScalars R =
      ((maximalIdeal (R ⧸ I) ^ n • (⊤ : Submodule (R ⧸ I) (R ⧸ I))).restrictScalars R) := by
    intro n
    ext q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    simp only [Submodule.restrictScalars_mem, Ideal.smul_top_eq_map]
    have hL : Ideal.map (algebraMap R (R ⧸ I)) (maximalIdeal R ^ n) = maximalIdeal (R ⧸ I) ^ n := by
      change Ideal.map (Ideal.Quotient.mk I) (maximalIdeal R ^ n) = _
      rw [Ideal.map_pow, hMaxEq]
    have hR : Ideal.map (algebraMap (R ⧸ I) (R ⧸ I)) (maximalIdeal (R ⧸ I) ^ n) =
        maximalIdeal (R ⧸ I) ^ n := Ideal.map_id _
    rw [hL, hR]
  have hSurj : Function.Surjective πHat := by
    intro y
    obtain ⟨b', rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal (R ⧸ I)) (R ⧸ I) y
    let b : AdicCompletion.AdicCauchySequence (maximalIdeal R) (R ⧸ I) :=
      ⟨b'.val, fun {m n} hle => by
        have hp := b'.property hle
        rw [SModEq.sub_mem] at hp ⊢
        exact (congrArg (fun S : Submodule R (R ⧸ I) => b'.val m - b'.val n ∈ S)
          (hsmul_eq m)).mpr hp⟩
    obtain ⟨x, hx⟩ := AdicCompletion.map_surjective (maximalIdeal R) I.mkQ_surjective
      (AdicCompletion.mk (maximalIdeal R) (R ⧸ I) b)
    refine ⟨x, ?_⟩
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R x
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_mk]
    have hcn : Submodule.Quotient.mk (p := (maximalIdeal R ^ n • ⊤ : Submodule R (R ⧸ I)))
        (I.mkQ (c n)) =
        Submodule.Quotient.mk (p := (maximalIdeal R ^ n • ⊤ : Submodule R (R ⧸ I))) (b n) := by
      have hcn0 := congrArg (fun u => u.val n) hx
      simpa [AdicCompletion.map_val_apply] using hcn0
    rw [Submodule.Quotient.eq] at hcn
    have hmemA : I.mkQ (c.val n) - b'.val n ∈
        (maximalIdeal (R ⧸ I) ^ n • (⊤ : Submodule (R ⧸ I) (R ⧸ I))) :=
      (congrArg (fun S : Submodule R (R ⧸ I) => I.mkQ (c.val n) - b'.val n ∈ S) (hsmul_eq n)).mp hcn
    have hgk : g n (AdicCompletion.mk (maximalIdeal R) R c) =
        Ideal.Quotient.mk (maximalIdeal (R ⧸ I) ^ n) (Ideal.Quotient.mk I (c.val n)) := by
      change quotMap _ _ (Ideal.Quotient.mk I) (hpow n)
        (AdicCompletion.evalₐ (maximalIdeal R) n (AdicCompletion.mk (maximalIdeal R) R c)) = _
      rw [AdicCompletion.evalₐ_mk, quotMap_mk]
    rw [hgk, Ideal.Quotient.eq]
    simpa using hmemA
  have hKer : RingHom.ker πHat = I.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) := by
    apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      have hmap0 : AdicCompletion.map (maximalIdeal R) I.mkQ x = 0 := by
        obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal R) R x
        ext n
        have hgn : g n (AdicCompletion.mk (maximalIdeal R) R c) = 0 := by
          have := congrArg (AdicCompletion.evalₐ (maximalIdeal (R ⧸ I)) n) hx
          simpa [πHat] using this
        have hgk : g n (AdicCompletion.mk (maximalIdeal R) R c) =
            Ideal.Quotient.mk (maximalIdeal (R ⧸ I) ^ n) (Ideal.Quotient.mk I (c.val n)) := by
          change quotMap _ _ (Ideal.Quotient.mk I) (hpow n)
            (AdicCompletion.evalₐ (maximalIdeal R) n (AdicCompletion.mk (maximalIdeal R) R c)) = _
          rw [AdicCompletion.evalₐ_mk, quotMap_mk]
        rw [hgk, Ideal.Quotient.eq_zero_iff_mem] at hgn
        have hmemA : I.mkQ (c.val n) ∈
            (maximalIdeal (R ⧸ I) ^ n • (⊤ : Submodule (R ⧸ I) (R ⧸ I))) := by
          simpa using hgn
        have hmemR : I.mkQ (c.val n) ∈ (maximalIdeal R ^ n • (⊤ : Submodule R (R ⧸ I))) :=
          (congrArg (fun S : Submodule R (R ⧸ I) => I.mkQ (c.val n) ∈ S) (hsmul_eq n)).mpr hmemA
        simpa [AdicCompletion.map_val_apply, Submodule.Quotient.mk_eq_zero] using hmemR
      obtain ⟨w, rfl⟩ := (AdicCompletion.map_exact I.injective_subtype
        (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective x).mp hmap0
      let eI := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (maximalIdeal R) I
      let eR := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (maximalIdeal R) R
      obtain ⟨t, rfl⟩ : ∃ t, eI t = w := ⟨eI.symm w, eI.apply_symm_apply w⟩
      have hcompat := congrArg (fun L => eR (L t))
        (AdicCompletion.tensor_map_id_left_eq_map (maximalIdeal R) I.subtype)
      simp only [eR, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply] at hcompat
      let idHat : AdicCompletion (maximalIdeal R) R →ₗ[AdicCompletion (maximalIdeal R) R]
          AdicCompletion (maximalIdeal R) R := LinearMap.id
      change eR (AlgebraTensorModule.map idHat I.subtype t) =
        AdicCompletion.map (maximalIdeal R) I.subtype (eI t) at hcompat
      rw [← hcompat]
      have hmem_t : ∀ s : AdicCompletion (maximalIdeal R) R ⊗[R] I,
          eR (AlgebraTensorModule.map idHat I.subtype s) ∈
            I.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) := by
        intro s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul u v =>
          have hval : eR (AlgebraTensorModule.map idHat I.subtype (u ⊗ₜ[R] v)) =
              u * algebraMap R (AdicCompletion (maximalIdeal R) R) v.val := by
            have h1 : eR (AlgebraTensorModule.map idHat I.subtype (u ⊗ₜ[R] v)) =
                u • AdicCompletion.of (maximalIdeal R) R v.val :=
              AdicCompletion.ofTensorProduct_tmul (maximalIdeal R) R u v.val
            rw [h1, AdicCompletion.algebraMap_apply]
            exact Subtype.ext (funext fun n => smul_eq_mul (u.val n) _)
          rw [hval]
          exact Ideal.mul_mem_left _ u (Ideal.mem_map_of_mem _ v.property)
        | add t1 t2 ih1 ih2 =>
          rw [map_add, map_add]
          exact Ideal.add_mem _ ih1 ih2
      exact hmem_t t
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker]
      apply AdicCompletion.ext_evalₐ
      intro n
      rw [AdicCompletion.evalₐ_liftRingHom, map_zero]
      change quotMap _ _ (Ideal.Quotient.mk I) (hpow n)
        (AdicCompletion.evalₐ (maximalIdeal R) n (algebraMap R (AdicCompletion (maximalIdeal R) R) r)) = 0
      rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, quotMap_mk]
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  exact ⟨(Ideal.quotEquivOfEq hKer.symm).trans (RingHom.quotientKerEquivOfSurjective hSurj)⟩

private lemma bot_height_eq_zero_of_isMaximal {B : Type*} [CommRing B]
    (m : Ideal B) [hm : m.IsMaximal] :
    ((m.map (Ideal.Quotient.mk m)).height) = 0 := by
  have hbot : m.map (Ideal.Quotient.mk m) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  rw [hbot]
  have hDom : IsDomain (B ⧸ m) := Ideal.Quotient.isDomain m
  have hPrimeBot : (⊥ : Ideal (B ⧸ m)).IsPrime := Ideal.isPrime_bot
  rw [(⟨⊥, hPrimeBot⟩ : PrimeSpectrum (B ⧸ m)).height_eq_orderHeight]
  rw [Order.height_eq_zero]
  intro q _
  exact bot_le

theorem ringKrullDim_adicCompletion_eq (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] :
    ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim A := by
  let B := AdicCompletion (maximalIdeal A) A
  have hNoethB : IsNoetherianRing B := adicCompletion_isNoetherianRing A (maximalIdeal A)
  have hOver : (maximalIdeal B).LiesOver (maximalIdeal A) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap A B)).symm⟩
  have hHeight := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal A) (maximalIdeal B)
  have hMapEq : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B :=
    (AdicCompletion.maximalIdeal_eq_map (R := A)).symm
  rw [hMapEq, bot_height_eq_zero_of_isMaximal (maximalIdeal B), add_zero] at hHeight
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B),
    ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A), hHeight]

end QuotientAndKrull

end SerreCompletionDim

open CategoryTheory Limits MonoidalCategory TensorProduct IsLocalRing

universe u

namespace Serre

theorem completion_invariants :
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
    IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
    ∀ (I : Ideal A),
      ringKrullDim (AdicCompletion (maximalIdeal A) A ⧸
        I.map (algebraMap A (AdicCompletion (maximalIdeal A) A))) =
      ringKrullDim (A ⧸ I) := by
  intro R _ _ _
  refine ⟨SerreCompletionDim.adicCompletion_isNoetherianRing R (IsLocalRing.maximalIdeal R), ?_⟩
  intro I
  by_cases hI : I = ⊤
  · subst hI
    rw [Ideal.map_top]
    have hSub1 : Subsingleton (AdicCompletion (IsLocalRing.maximalIdeal R) R ⧸
        (⊤ : Ideal (AdicCompletion (IsLocalRing.maximalIdeal R) R))) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    have hSub2 : Subsingleton (R ⧸ (⊤ : Ideal R)) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  · have hNontriv : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
    have hLocalQ : IsLocalRing (R ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    obtain ⟨e⟩ := SerreCompletionDim.adicCompletion_quotient_equiv R I hI
    rw [ringKrullDim_eq_of_ringEquiv e, SerreCompletionDim.ringKrullDim_adicCompletion_eq (R ⧸ I)]

lemma flat_baseChange_tor_iso
    (A : Type u) [CommRing A] (R : Type u) [CommRing R] [Algebra A R] [Module.Flat A R]
    (M₀ N₀ : Type u) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (i : ℕ) :
    Nonempty
      ((R ⊗[A] (((Tor (ModuleCat.{u} A) i).obj (ModuleCat.of A M₀)).obj (ModuleCat.of A N₀))) ≃ₗ[R]
        (((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R (R ⊗[A] M₀))).obj
          (ModuleCat.of R (R ⊗[A] N₀)))) := by
  let F : ModuleCat.{u} A ⥤ ModuleCat.{u} R := {
    obj := fun M => ModuleCat.of R (R ⊗[A] M)
    map := fun g => ModuleCat.ofHom (LinearMap.baseChange R g.hom)
    map_id := fun _ => by ext x; simp
    map_comp := fun _ _ => by ext x; simp
  }
  have hFAdd : F.Additive := {
    map_add := fun {X Y g₁ g₂} => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun (LinearMap.baseChange_add (A := R) g₁.hom g₂.hom) x
  }
  have hFExact : ∀ (S : ShortComplex (ModuleCat.{u} A)), S.Exact → (S.map F).Exact := by
    intro S hS
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
    exact Module.Flat.lTensor_exact (R := A) (M := R) hS
  have hFLim : PreservesFiniteLimits F :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr fun S hS => by
      refine ⟨hFExact S hS.exact, ?_⟩
      rw [ModuleCat.mono_iff_injective]
      exact Module.Flat.lTensor_preserves_injective_linearMap S.f.hom
        ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f)
  have hFColim : PreservesFiniteColimits F :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr fun S hS => by
      refine ⟨hFExact S hS.exact, ?_⟩
      rw [ModuleCat.epi_iff_surjective]
      exact LinearMap.lTensor_surjective R ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)
  have hFHom : F.PreservesHomology := inferInstance
  have hFProj : F.PreservesProjectiveObjects := {
    projective_obj := fun {X} hX => by
      have : Module.Projective A X := (IsProjective.iff_projective (R := A) X).mpr hX
      have : Module.Projective R (R ⊗[A] X) := Module.Projective.tensorProduct
      exact (IsProjective.iff_projective (R := R) (F.obj X)).mp this
  }
  let L_A := (tensoringLeft (ModuleCat.{u} A)).obj (ModuleCat.of A M₀)
  let L_R := (tensoringLeft (ModuleCat.{u} R)).obj (ModuleCat.of R (R ⊗[A] M₀))
  let compEquiv : ∀ (Q : ModuleCat.{u} A),
      (L_A ⋙ F).obj Q ≃ₗ[R] (F ⋙ L_R).obj Q := fun Q =>
    ((AlgebraTensorModule.assoc A A R R M₀ Q).symm).trans
      ((AlgebraTensorModule.cancelBaseChange A R R (R ⊗[A] M₀) Q).symm)
  let compIso : ∀ (Q : ModuleCat.{u} A), (L_A ⋙ F).obj Q ≅ (F ⋙ L_R).obj Q := fun Q =>
    { hom := ModuleCat.ofHom (X := (L_A ⋙ F).obj Q) (Y := (F ⋙ L_R).obj Q)
        (compEquiv Q).toLinearMap
      inv := ModuleCat.ofHom (X := (F ⋙ L_R).obj Q) (Y := (L_A ⋙ F).obj Q)
        (compEquiv Q).symm.toLinearMap
      hom_inv_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (compEquiv Q).symm_apply_apply x
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact (compEquiv Q).apply_symm_apply x }
  have hnat : ∀ {Q₁ Q₂ : ModuleCat.{u} A} (g : Q₁ ⟶ Q₂),
      CategoryStruct.comp ((L_A ⋙ F).map g) (compIso Q₂).hom =
        CategoryStruct.comp (compIso Q₁).hom ((F ⋙ L_R).map g) := by
    intro Q₁ Q₂ g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, hx₁, hx₂]
    | tmul r z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z₁ z₂ hz₁ hz₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, hz₁, hz₂]
      | tmul m q =>
        change compEquiv Q₂ (r ⊗ₜ[A] (m ⊗ₜ[A] g q)) =
          (LinearMap.lTensor (R ⊗[A] M₀) (LinearMap.baseChange R g.hom))
            (compEquiv Q₁ (r ⊗ₜ[A] (m ⊗ₜ[A] q)))
        rfl
  let P : ProjectiveResolution (ModuleCat.of A N₀) := projectiveResolution (ModuleCat.of A N₀)
  let FP : ProjectiveResolution (F.obj (ModuleCat.of A N₀)) := F.mapProjectiveResolution P
  let iso1 : F.obj (((Tor (ModuleCat.{u} A) i).obj (ModuleCat.of A M₀)).obj (ModuleCat.of A N₀)) ≅
      F.obj ((HomologicalComplex.homologyFunctor (ModuleCat.{u} A) _ i).obj
        ((L_A.mapHomologicalComplex _).obj P.complex)) :=
    F.mapIso (P.isoLeftDerivedObj L_A i)
  let K := (L_A.mapHomologicalComplex _).obj P.complex
  let iso2 : F.obj ((HomologicalComplex.homologyFunctor (ModuleCat.{u} A) _ i).obj K) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((F.mapHomologicalComplex _).obj K) :=
    ((K.sc i).mapHomologyIso F).symm
  let cpxIso : (F.mapHomologicalComplex _).obj K ≅
      (L_R.mapHomologicalComplex _).obj FP.complex :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => compIso (P.complex.X n))
      (fun i j _ => (hnat (P.complex.d i j)).symm)
  let iso3 : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((F.mapHomologicalComplex _).obj K) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((L_R.mapHomologicalComplex _).obj FP.complex) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).mapIso cpxIso
  let iso4 : (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ i).obj
        ((L_R.mapHomologicalComplex _).obj FP.complex) ≅
      ((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R (R ⊗[A] M₀))).obj
        (ModuleCat.of R (R ⊗[A] N₀)) :=
    (FP.isoLeftDerivedObj L_R i).symm
  exact ⟨(iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4).toLinearEquiv⟩

lemma flat_baseChange_interMult
    (A : Type u) [CommRing A] [IsLocalRing A]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (hm : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (M₀ N₀ : Type u) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (eM : R ⊗[A] M₀ ≃ₗ[R] M) (eN : R ⊗[A] N₀ ≃ₗ[R] N) :
    intersectionMultiplicity R M N = intersectionMultiplicity A M₀ N₀ := by
  rw [← interMult_congr eM eN]
  unfold intersectionMultiplicity
  congr 1
  ext i
  congr 2
  obtain ⟨eTor⟩ := flat_baseChange_tor_iso A R M₀ N₀ i
  rw [← eTor.length_eq, IsLocalRing.length_baseChange A R, hm]
  have hlen1 : Module.length R (R ⧸ maximalIdeal R) = 1 := by
    have hsimple : IsSimpleModule R (R ⧸ maximalIdeal R) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal R, inferInstance, ⟨LinearEquiv.refl R _⟩⟩
    exact Module.length_eq_one_iff.mpr hsimple
  rw [hlen1, mul_one]

lemma flat_baseChange_isFiniteLength_tensor_iff
    (A : Type u) [CommRing A] [IsLocalRing A]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (hm : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (M₀ N₀ : Type u) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (eM : R ⊗[A] M₀ ≃ₗ[R] M) (eN : R ⊗[A] N₀ ≃ₗ[R] N) :
    IsFiniteLength R (M ⊗[R] N) ↔ IsFiniteLength A (M₀ ⊗[A] N₀) := by
  let e : R ⊗[A] (M₀ ⊗[A] N₀) ≃ₗ[R] M ⊗[R] N :=
    ((AlgebraTensorModule.assoc A A R R M₀ N₀).symm).trans
      (((AlgebraTensorModule.cancelBaseChange A R R (R ⊗[A] M₀) N₀).symm).trans
        (AlgebraTensorModule.congr eM eN))
  rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff, ← e.length_eq,
    IsLocalRing.length_baseChange A R, hm]
  have hlen1 : Module.length R (R ⧸ maximalIdeal R) = 1 := by
    have hsimple : IsSimpleModule R (R ⧸ maximalIdeal R) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal R, inferInstance, ⟨LinearEquiv.refl R _⟩⟩
    exact Module.length_eq_one_iff.mpr hsimple
  rw [hlen1, mul_one]

lemma annihilator_baseChange
    (A : Type u) [CommRing A] (R : Type u) [CommRing R] [Algebra A R] [Module.Flat A R]
    (M₀ : Type u) [AddCommGroup M₀] [Module A M₀] [Module.Finite A M₀] :
    Module.annihilator R (R ⊗[A] M₀) = (Module.annihilator A M₀).map (algebraMap A R) := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := ‹Module.Finite A M₀›
    let φ : A →ₗ[A] (s → M₀) := {
      toFun := fun a i => a • (i : M₀)
      map_add' := fun a b => by ext i; exact add_smul a b (i : M₀)
      map_smul' := fun a b => by ext i; exact mul_smul a b (i : M₀)
    }
    have hker : LinearMap.ker φ = Module.annihilator A M₀ := by
      ext a
      simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Module.mem_annihilator, φ,
        LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro h m
        have hm : m ∈ Submodule.span A (s : Set M₀) := by rw [hs]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
        · intro x hx; exact h ⟨x, hx⟩
        · exact smul_zero a
        · intro x y _ _ hx hy; rw [smul_add, hx, hy, add_zero]
        · intro c x _ hx; rw [smul_comm, hx, smul_zero]
      · intro h i; exact h (i : M₀)
    have hexact : Function.Exact (Module.annihilator A M₀).subtype φ := by
      rw [LinearMap.exact_iff, hker, Submodule.range_subtype]
    have hflat := Module.Flat.lTensor_exact (R := A) (M := R) hexact
    intro r hr
    rw [Module.mem_annihilator] at hr
    have hzero : (LinearMap.lTensor R φ) (r ⊗ₜ[A] (1 : A)) = 0 := by
      have hdecomp : ∀ w : R ⊗[A] (s → M₀),
          w = ∑ i : s, (LinearMap.lTensor R (LinearMap.single A (fun _ : s => M₀) i))
            ((LinearMap.lTensor R (LinearMap.proj (R := A) (φ := fun _ : s => M₀) i)) w) := by
        intro w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add w₁ w₂ hw₁ hw₂ =>
          conv_lhs => rw [hw₁, hw₂]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by simp
        | tmul r' v =>
          have hv : v = ∑ i : s, LinearMap.single A (fun _ : s => M₀) i (v i) := by
            ext j; simp [LinearMap.single_apply, Finset.sum_apply]
          calc r' ⊗ₜ[A] v = r' ⊗ₜ[A] (∑ i : s, LinearMap.single A (fun _ : s => M₀) i (v i)) := by
                rw [← hv]
            _ = ∑ i : s, r' ⊗ₜ[A] (LinearMap.single A (fun _ : s => M₀) i (v i)) := by
                rw [TensorProduct.tmul_sum]
            _ = _ := by rfl
      rw [hdecomp ((LinearMap.lTensor R φ) (r ⊗ₜ[A] (1 : A)))]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hcomp : (LinearMap.lTensor R (LinearMap.proj (R := A) (φ := fun _ : s => M₀) i))
          ((LinearMap.lTensor R φ) (r ⊗ₜ[A] (1 : A))) = r ⊗ₜ[A] (i : M₀) := by
        simp [φ]
      rw [hcomp]
      have h2 := hr (1 ⊗ₜ[A] (i : M₀))
      have h3 : r ⊗ₜ[A] (i : M₀) = 0 := by
        simpa [TensorProduct.smul_tmul', mul_one] using h2
      rw [h3, map_zero]
    obtain ⟨z, hz⟩ := (hflat (r ⊗ₜ[A] (1 : A))).mp hzero
    have hrid := congrArg (Algebra.TensorProduct.rid A R R) hz
    have hlhs : Algebra.TensorProduct.rid A R R (r ⊗ₜ[A] (1 : A)) = r := by simp
    rw [hlhs] at hrid
    rw [← hrid]
    clear hz hzero hrid hr
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add]
      exact Ideal.add_mem _ hz₁ hz₂
    | tmul r' a =>
      have hval : Algebra.TensorProduct.rid A R R
          ((LinearMap.lTensor R (Module.annihilator A M₀).subtype) (r' ⊗ₜ[A] a)) =
          r' * algebraMap A R a.1 := by
        simp [Algebra.smul_def, mul_comm]
      rw [hval]
      exact Ideal.mul_mem_left _ r' (Ideal.mem_map_of_mem _ a.2)
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact smul_zero _
    | add x₁ x₂ hx₁ hx₂ => rw [smul_add, hx₁, hx₂, add_zero]
    | tmul r m =>
      change (algebraMap A R a * r) ⊗ₜ[A] m = 0
      rw [← Algebra.smul_def, TensorProduct.smul_tmul,
        Module.mem_annihilator.mp ha m, TensorProduct.tmul_zero]

lemma completion_reduction
    (A : Type u) [CommRing A] [IsRegularLocalRing A]
    (M₀ N₀ : Type u) [AddCommGroup M₀] [Module A M₀] [Module.Finite A M₀]
    [AddCommGroup N₀] [Module A N₀] [Module.Finite A N₀]
    (hfin : IsFiniteLength A (M₀ ⊗[A] N₀))
    (hdim : Module.supportDim A M₀ + Module.supportDim A N₀ = ringKrullDim A) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsRegularLocalRing S)
      (_ : IsAdicComplete (maximalIdeal S) S)
      (M₁ N₁ : Type u) (_ : AddCommGroup M₁) (_ : Module S M₁) (_ : Module.Finite S M₁)
      (_ : AddCommGroup N₁) (_ : Module S N₁) (_ : Module.Finite S N₁),
      IsFiniteLength S (M₁ ⊗[S] N₁) ∧
      Module.supportDim S M₁ + Module.supportDim S N₁ = ringKrullDim S ∧
      intersectionMultiplicity A M₀ N₀ = intersectionMultiplicity S M₁ N₁ := by
  let S : Type u := AdicCompletion (maximalIdeal A) A
  obtain ⟨hNoethS, hDimQuot⟩ := completion_invariants A
  have hmaxS : (maximalIdeal A).map (algebraMap A S) = maximalIdeal S :=
    (AdicCompletion.maximalIdeal_eq_map (R := A)).symm
  have hffS : Module.FaithfullyFlat A S := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hdimS : ringKrullDim S = ringKrullDim A := by
    have hbot := hDimQuot ⊥
    rw [Ideal.map_bot] at hbot
    rw [← ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S), hbot,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)]
  have hregS : IsRegularLocalRing S := by
    rw [isRegularLocalRing_iff, hdimS, AdicCompletion.spanFinrank_maximalIdeal_eq]
    exact IsRegularLocalRing.spanFinrank_maximalIdeal
  let M₁ : Type u := S ⊗[A] M₀
  let N₁ : Type u := S ⊗[A] N₀
  have hfinS : IsFiniteLength S (M₁ ⊗[S] N₁) :=
    (flat_baseChange_isFiniteLength_tensor_iff A S hmaxS M₀ N₀ M₁ N₁
      (LinearEquiv.refl S _) (LinearEquiv.refl S _)).mpr hfin
  have hdimM₁ : Module.supportDim S M₁ = Module.supportDim A M₀ := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      annihilator_baseChange A S M₀, hDimQuot]
  have hdimN₁ : Module.supportDim S N₁ = Module.supportDim A N₀ := by
    rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      Module.supportDim_eq_ringKrullDim_quotient_annihilator,
      annihilator_baseChange A S N₀, hDimQuot]
  have hdimS_sum : Module.supportDim S M₁ + Module.supportDim S N₁ = ringKrullDim S := by
    rw [hdimM₁, hdimN₁, hdim, hdimS]
  have hinterS : intersectionMultiplicity A M₀ N₀ = intersectionMultiplicity S M₁ N₁ :=
    (flat_baseChange_interMult A S hmaxS M₀ N₀ M₁ N₁
      (LinearEquiv.refl S _) (LinearEquiv.refl S _)).symm
  exact ⟨S, inferInstance, hregS, inferInstance, M₁, N₁, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hfinS, hdimS_sum, hinterS⟩

end Serre
end

end SerrePositiveModulesAux
