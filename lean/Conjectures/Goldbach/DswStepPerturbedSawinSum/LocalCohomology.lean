import Conjectures.Goldbach.DswStepPerturbedSawinSum.AffineCharts
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Incidence
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Garden
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Comparison
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Symbols

/- ThinOrderedRestriction -/
section
open Finset Fruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model

open FilteredRows

variable {B I J A K : Type} [Fintype B] [Field K] [LinearOrder (Option B)]

namespace Patch

variable (K : Type) [Field K] (A : Type) (a : B → K) (ha : Line.Nodes a)
    {M N L : Finset (Option B)}

abbrev baseMap (h : M ⊆ N) : Base K M →ₐ[Param B K] Base K N :=
  OpenRing.restrict K h

def transition (h : M ⊆ N) :
    ring K M A a →ₐ[Param B K] ring K N A a :=
  (Affine.specialize A a (Base K M) ha
    ((IsScalarTower.toAlgHom (Param B K) (Base K N) (ring K N A a)).comp
       (baseMap K h)) (data K N A a ha)).choose

lemma match_point (h : M ⊆ N) (i : A) :
    (data K M A a ha i).Matches (data K N A a ha i) (transition K A a ha h) :=
  (Affine.specialize A a (Base K M) ha
    ((IsScalarTower.toAlgHom (Param B K) (Base K N) (ring K N A a)).comp
       (baseMap K h)) (data K N A a ha)).choose_spec.1 i

lemma map_base (h : M ⊆ N) (z : Base K M) :
    transition K A a ha h (algebraMap (Base K M) (ring K M A a) z) =
      algebraMap (Base K N) (ring K N A a) (baseMap K h z) :=
  (Affine.specialize A a (Base K M) ha
    ((IsScalarTower.toAlgHom (Param B K) (Base K N) (ring K N A a)).comp
       (baseMap K h)) (data K N A a ha)).choose_spec.2 z

lemma add_compat {P R T : Type} [CommRing P] [CommRing R] [CommRing T]
    [Algebra P R] [Algebra P T] (f : R →ₐ[P] T) (x y : R) :
    f (x + y) = f x + f y := map_add f x y

lemma scalar_compat {P S U R T : Type} [CommRing P] [CommRing S] [CommRing U]
    [CommRing R] [CommRing T] [Algebra P S] [Algebra P U] [Algebra P R] [Algebra P T]
    [Algebra S R] [Algebra U T] (f : R →ₐ[P] T) (g : S →ₐ[P] U)
    (hc : ∀ c, f (algebraMap S R c) = algebraMap U T (g c)) (c : S) (x : R) :
    f (c • x) = g c • f x := by
  rw [Algebra.smul_def,map_mul,hc,Algebra.smul_def]

lemma transport_smul (h : M ⊆ N) (c : Base K M) (z : ring K M A a) :
    transition K A a ha h (c • z) =
      baseMap K h c • transition K A a ha h z :=
  scalar_compat (transition K A a ha h) (baseMap K h) (map_base K A a ha h) c z

lemma ext {φ ψ : ring K M A a →ₐ[Param B K] ring K N A a}
    (hx : ∀ i, φ (data K M A a ha i).x = ψ (data K M A a ha i).x) : φ = ψ := by
  let f := IsScalarTower.toAlgHom (Param B K) (Base K M) (ring K M A a)
  have hs : φ.comp f = ψ.comp f := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (denom K M))
    exact RingHom.ext fun z => ((φ.comp f).commutes z).trans ((ψ.comp f).commutes z).symm
  apply AlgHom.ext
  intro z
  obtain ⟨p,rfl⟩ := Affine.generated A a (Base K M) ha z
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C]
    exact DFunLike.congr_fun hs c
  | add p q hp hq => rw [map_add,add_compat φ,add_compat ψ,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,aeval_X,hp,hx]

def rings : Rings K (fun M => ring K M A a) where
  res h := (transition K A a ha h).restrictScalars K
  ident M z := DFunLike.congr_fun (ext K A a ha (M := M) (N := M)
    (φ := transition K A a ha (Subset.refl M)) (ψ := AlgHom.id _ _)
    (fun i => (match_point K A a ha (Subset.refl M) i).1)) z
  comp {M N L} h k z := by
    have he : (transition K A a ha k).comp (transition K A a ha h) =
        transition K A a ha (h.trans k) := by
      apply ext K A a ha
      intro i
      rw [AlgHom.comp_apply,(match_point K A a ha h i).1,(match_point K A a ha k i).1,
        (match_point K A a ha (h.trans k) i).1]
    exact DFunLike.congr_fun he z

lemma transport_atom (h : M ⊆ N) (i : A) (u : B →₀ ℕ) (k : ℕ) :
    transition K A a ha h ((data K M A a ha i).atom u k) =
      (data K N A a ha i).atom u k := by
  rw [← Point.read_atom,← Point.read_atom]
  exact Point.transport _ (match_point K A a ha h i) _

lemma transport_row (h : M ⊆ N) (i : A) (t : ℤ) (z : ring K M A a)
    (hz : z ∈ (data K M A a ha i).rowSpace (Base K M) t) :
    transition K A a ha h z ∈ (data K N A a ha i).rowSpace (Base K N) t := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨u,k,hk,rfl⟩ := hz
    rw [transport_atom]
    exact Point.belongs _ _ _ _ hk
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_compat]; exact Submodule.add_mem _ hx hy
  | smul c z _ hz => rw [transport_smul]; exact Submodule.smul_mem _ _ hz

variable [Fintype A]

lemma transport_rows (h : M ⊆ N) (t : ℤ) (z : ring K M A a)
    (hz : z ∈ rows (data K M A a ha) (Base K M) t) :
    transition K A a ha h z ∈ rows (data K N A a ha) (Base K N) t := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y,hy,rfl⟩ := hz
    rw [map_prod]
    exact rows_prod _ _ _ fun i => transport_row K A a ha h i t _ (hy i)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_compat]; exact Submodule.add_mem _ hx hy
  | smul c z _ hz => rw [transport_smul]; exact Submodule.smul_mem _ _ hz

variable (s : B → Kˣ) (ι : J ↪ Option B) (β : J → Kˣ)

def columns : Rings.Factors (fun M => ring K M A a) J :=
  fun M => columnEq (data K M A a ha) s ι β

lemma compatible : (rings K A a ha).Compatible (columns K A a ha s ι β) := by
  intro M N h i
  change transition K A a ha h (columnEq (data K M A a ha) s ι β i) =
    columnEq (data K N A a ha) s ι β i
  have he (c : K) : transition K A a ha h (algebraMap K (ring K M A a) c) =
      algebraMap K (ring K N A a) c :=
    ((transition K A a ha h).restrictScalars K).commutes c
  simp only [columnEq,Point.L,map_sub,map_mul,map_prod,he,fun i => (match_point K A a ha h i).1]

def layers (ε : ℕ) : Rings.Layers (rings K A a ha) (columns K A a ha s ι β) where
  space t M := (rows (data K M A a ha) (Base K M) ((ε : ℤ) + t)).restrictScalars K
  lower t M i x hx := by
    have h := rows_column (data K M A a ha) (Base K M) ι s β i
      (t := (ε : ℤ) + (↑(t+1) : ℤ)) (z := x) hx
    rw [show (ε : ℤ) + (↑(t+1) : ℤ) - 1 = (ε : ℤ) + t by omega] at h
    exact h
  keep h _ x hx := transport_rows K A a ha h _ x hx

variable [Fintype J] [LinearOrder J]

abbrev full :=
  (Rings.Layers.all (rings K A a ha) (columns K A a ha s ι β)).complex
    (compatible K A a ha s ι β)

abbrev bounded (ε : ℕ) :=
  (layers K A a ha s ι β ε).complex (compatible K A a ha s ι β)

theorem compare (ε : ℕ) (hj : Fintype.card J = Fintype.card B) :
    ((layers K A a ha s ι β ε).inclusion (compatible K A a ha s ι β)).link.Local := by
  apply Rings.Layers.comparison
  intro M hm t x hx y hy hd
  obtain ⟨c,hc⟩ := hm
  have hv (j : Option B) :
      algebraMap (Base K M) (ring K M A a) (parameter K (Base K M) j) =
        parameter K (ring K M A a) j :=
    (IsScalarTower.algebraMap_apply (Param B K) (Base K M) (ring K M A a) (X j)).symm
  have hM : ∃ i : Option B, IsUnit (parameter K (Base K M) i) :=
    ⟨c,invert K M _ hc⟩
  obtain ⟨u,z,hu,hz,hm',hu',hz'⟩ := chart_lift (data K M A a ha) (Base K M) ι
    (parameter K (Base K M)) s β hj hv hM (Affine.generated A a (Base K M) ha)
    (t := (ε : ℤ) + t) (x := x) (y := y) (mem_at.mpr hx) hy hd
  refine ⟨u,z,hu,hz,?_,hu',hz'⟩
  intro N
  change u N ∈ rows (data K M A a ha) (Base K M) ((ε : ℤ) + (↑(t+1) : ℤ))
  rw [Nat.cast_succ,← add_assoc]
  exact mem_at.mp hm' N

end Patch
end Fruit.Thin.Ordered.Model
end
end

/- ThinOrderedMaps -/
section
open Finset Fruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model.GardenMap

open OpenRing

variable {B J : Type} [Fintype B] [LinearOrder (Option B)] [Fintype J]
    (K : Type) [Field K] (A : Type) [Fintype A] (a : B → K) (ha : Line.Nodes a)
    (s : B → Kˣ) (ι : J ↪ Option B) (β : J → Kˣ)
    {M N : Finset (Option B)}

def roots : Rings.Factors (Ambient K A (I := Option B)) A :=
  fun M => Equation.eqn a (Chart K M)

lemma roots_formula (M : Finset (Option B)) (i : A) :
    roots K A a M i = Incidence.form
      (fun j => algebraMap K (Ambient K A M) (a j))
      (fun j => C (base K M (X j))) (X i) := rfl

lemma roots_compatible : (ambient K A).Compatible (roots K A a) := by
  intro M N h i
  change coefficient K A h (roots K A a M i) = _
  simp only [roots_formula,Incidence.form,Incidence.prod,Incidence.tail,map_add,map_sum,
    map_mul,map_prod,map_sub,AlgHom.commutes,coefficient_X,coefficient_C,along]

def source (M : Finset (Option B)) :
    Ambient K A M →ₐ[K] Patch.ring K M A a :=
  Ideal.Quotient.mkₐ K (Affine.equations A a (Chart K M))

lemma source_C (M : Finset (Option B)) (c : Chart K M) :
    source K A a M (C c) = algebraMap (Patch.Base K M) (Patch.ring K M A a) c := rfl

lemma source_X (M : Finset (Option B)) (i : A) :
    source K A a M (X i) = (Patch.data K M A a ha i).x := rfl

lemma source_natural (h : M ⊆ N) (p : Ambient K A M) :
    source K A a N (coefficient K A h p) =
      Patch.transition K A a ha h (source K A a M p) := by
  let ψ := (Patch.transition K A a ha h).restrictScalars K
  have he : (source K A a N).comp (coefficient K A h) = ψ.comp (source K A a M) := by
    apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro c
      change source K A a N (coefficient K A h (C c)) = ψ (source K A a M (C c))
      rw [coefficient_C]
      exact (Patch.map_base K A a ha h c).symm
    · intro i
      change source K A a N (coefficient K A h (X i)) = ψ (source K A a M (X i))
      rw [coefficient_X]
      exact (Patch.match_point K A a ha h i).1.symm
  exact DFunLike.congr_fun he p

lemma source_ker (M : Finset (Option B)) :
    RingHom.ker (source K A a M).toRingHom = Koszul.equations (roots K A a M) univ := by
  rw [Koszul.equations,coe_univ,Set.image_univ]
  exact Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem

def from_roots :
    Mixed.Collapse (ambient K A) (Patch.rings K A a ha)
      (roots K A a) (raw A a s ι β) (Patch.columns K A a ha s ι β) where
  q M := source K A a M
  natural h p := source_natural K A a ha h p
  kill M i := by
    change roots K A a M i ∈ RingHom.ker (source K A a M).toRingHom
    rw [source_ker]
    exact Ideal.subset_span ⟨i,mem_univ i,rfl⟩
  carry M j :=
    product_map A a s ι β (source K A a M) X
      (fun i => (Patch.data K M A a ha i).x) (source_X K A a ha M) j
  onto _ _ := Ideal.Quotient.mk_surjective
  ker M _ := source_ker K A a M
  reg M hm := by
    obtain ⟨j,hj⟩ := hm
    exact Equation.regular_root (A := A) (S := Chart K M) ha ⟨j,Patch.invert K M j hj⟩

abbrev ValuesRing := Garden.Quot A (node a ∘ ι) (values A s ι β)

abbrev target (M : Finset (Option B)) :
    Ambient K A M →ₐ[K] Chart (ValuesRing K A a s ι β) M :=
  faceMap A (node a ∘ ι) (values A s ι β) M

lemma raw_ideal (M : Finset (Option B)) (u : Finset J) :
    Koszul.equations (raw A a s ι β M) u =
      Garden.ideal A (node a ∘ ι) (values A s ι β) (Chart K M) u := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    rw [raw_column]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,hj,rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have h : raw A a s ι β M j ∈ Koszul.equations (raw A a s ι β M) u :=
      Ideal.subset_span ⟨j,hj,rfl⟩
    rw [raw_column] at h
    exact (Ideal.unit_mul_mem_iff_mem _ ((multiplier_unit A s ι j).map _)).mp h

lemma target_ker (M : Finset (Option B)) : RingHom.ker (target K A a s ι β M).toRingHom =
    Koszul.equations (raw A a s ι β M) univ := by
  rw [raw_ideal]
  exact Garden.onFace_ker _ _ _ _

include ha in
lemma raw_regular (hr : Fintype.card J ≤ Fintype.card A) (M : Finset (Option B)) :
    Koszul.Regular (raw A a s ι β M) := by
  intro u j hj x hx
  rw [raw_ideal,raw_column,mul_assoc] at hx
  rw [raw_ideal]
  apply Garden.regular A _ _ (node_inj a ι ha) hr (Chart K M) u j hj x
  exact (Ideal.unit_mul_mem_iff_mem _ ((multiplier_unit A s ι j).map _)).mp hx

/-- Root equations on the quotient, now linear in the cover variables. -/
def formOn {Q : Type} [CommRing Q] [Algebra K Q] (x : A → Q) :
    Rings.Factors (Chart Q (I := Option B)) A :=
  fun M i => Incidence.form (fun j => algebraMap K (Chart Q M) (a j)) (fun j => base Q M (X j))
    (algebraMap Q (Chart Q M) (x i))

lemma form_compatible {Q : Type} [CommRing Q] [Algebra K Q] (x : A → Q) :
    (rings Q Q).Compatible (formOn K A a x) := by
  intro M N h i
  change restrict Q h (formOn K A a x M i) = _
  have hc (z : Q) : restrict Q h (algebraMap Q (Chart Q M) z) =
      algebraMap Q (Chart Q N) z := ((restrict Q h).restrictScalars Q).commutes z
  have hk (z : K) : restrict Q h (algebraMap K (Chart Q M) z) =
      algebraMap K (Chart Q N) z :=
    (((restrict Q h).restrictScalars Q).restrictScalars K).commutes z
  simp only [formOn,Incidence.form,Incidence.prod,Incidence.tail,map_add,map_sum,map_mul,
    map_prod,map_sub,hc,hk,along]

lemma form_compatible_base {Q : Type} [CommRing Q] [Algebra K Q] (x : A → Q) :
    (rings K Q).Compatible (formOn K A a x) :=
  fun {_ _} h i => form_compatible K A a x h i

abbrev root := Garden.rootOn A (node a ∘ ι) (values A s ι β)

lemma carry_root (M : Finset (Option B)) (i : A) :
    target K A a s ι β M (roots K A a M i) = formOn K A a (root K A a s ι β) M i := by
  simp only [target,roots_formula,formOn,Incidence.form,Incidence.prod,Incidence.tail,map_add,
    map_sum,map_mul,map_prod,map_sub,AlgHom.commutes,faceMap_var,faceMap_X,root]

def from_columns (ha : Line.Nodes a) (hr : Fintype.card J ≤ Fintype.card A) :
    Mixed.Collapse (ambient K A) (rings K (ValuesRing K A a s ι β))
      (raw A a s ι β) (roots K A a) (formOn K A a (root K A a s ι β)) where
  q M := target K A a s ι β M
  natural h p := natural A _ _ h p
  kill M j := by
    change raw A a s ι β M j ∈ RingHom.ker (target K A a s ι β M).toRingHom
    rw [target_ker]
    exact Ideal.subset_span ⟨j,mem_univ j,rfl⟩
  carry M i := carry_root K A a s ι β M i
  onto M _ := Garden.onFace_surjective _ _ _ _
  ker M _ := target_ker K A a s ι β M
  reg M _ := raw_regular K A a ha s ι β hr M

end Fruit.Thin.Ordered.Model.GardenMap
end
end

/- ThinOrderedStretch -/
section
open Finset MvPolynomial Fruit.Rank
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Scale

open Model Model.GardenMap AddMonoidAlgebra

variable {B J : Type} [Fintype B] [Fintype J] [LinearOrder (Option B)]
    (K : Type) [Field K] (A : Type) [Fintype A]
    (a : B → K) (ha : Line.Nodes a) (s : B → Kˣ) (ι : J ↪ Option B)
    (β : J → Kˣ) (M : Finset (Option B))

abbrev chartMapOf (Q : Type) [CommRing Q] (M : Finset (Option B)) :
    OpenRing.Chart Q M →ₐ[Q] Series (OpenRing.Chart Q M) := chart Q M

lemma chart_X (Q : Type) [CommRing Q] (M : Finset (Option B)) (i : Option B) :
    Scale.Pure (chartMapOf Q M) 1 (OpenRing.base Q M (X i)) :=
  chart_var Q M i

def poly : OpenRing.Ambient K A M →ₐ[K] Series (OpenRing.Ambient K A M) :=
  aevalTower ((AddMonoidAlgebra.mapAlgHom ℤ
    (IsScalarTower.toAlgHom K (OpenRing.Chart K M) (OpenRing.Ambient K A M))).comp (chartMapOf K M))
    (fun i => constant K _ (X i))

lemma poly_X (i : A) : Scale.Pure (poly K A M) 0 (X i) := by
  rw [Pure,poly,aevalTower_X,shift_zero,one_mul]

lemma poly_var (j : Option B) : Scale.Pure (poly K A M) 1 (C (OpenRing.base K M (X j))) := by
  rw [Pure,poly,aevalTower_C,AlgHom.comp_apply,chart_X,shift_const,shift_const]
  exact mapRingHom_single (C : OpenRing.Chart K M →+* OpenRing.Ambient K A M) _ _

lemma fixed_mul {R : Type} [CommRing R] [Algebra K R] (F : R →ₐ[K] Series R)
    {n : ℤ} {x y : R} (hx : Scale.Pure F 0 x) (hy : Scale.Pure F n y) :
    Scale.Pure F n (x*y) := by
  simpa only [zero_add] using hx.mul hy

lemma pure_form {R : Type} [CommRing R] [Algebra K R] (F : R →ₐ[K] Series R)
    (v : Option B → R) (hv : ∀ i, Scale.Pure F 1 (v i)) (x : R) (hx : Scale.Pure F 0 x) :
    Scale.Pure F 1 (Incidence.form (fun j => algebraMap K R (a j)) v x) := by
  have hp (u : Finset B) : Scale.Pure F 0 (∏ j ∈ u, (x - algebraMap K R (a j))) := by
    simpa only [sum_const_zero] using pure_prod F u
      (fun j => x - algebraMap K R (a j)) (fun _ => 0)
      (fun j _ => hx.sub (pure_base F (a j)))
  unfold Incidence.form Incidence.prod Incidence.tail
  apply Scale.Pure.add
  · exact fixed_mul K F (hp univ) (hv none)
  · apply pure_sum
    intro j _
    exact fixed_mul K F (fixed_mul K F hx (hp (univ.erase j))) (hv (some j))

lemma pure_root (i : A) : Scale.Pure (poly K A M) 1 (roots K A a M i) := by
  rw [roots_formula]
  exact pure_form K a _ _ (poly_var K A M) _ (poly_X K A M i)

lemma pure_product {R : Type} [CommRing R] [Algebra K R] (F : R →ₐ[K] Series R)
    (x : A → R) (hx : ∀ i, Scale.Pure F 0 (x i)) (i : J) :
    Scale.Pure F 0 (product A a s ι β R x i) := by
  unfold product
  apply Scale.Pure.sub _ (pure_base F (β i : K))
  have h (j : A) :
      Scale.Pure F 0 (algebraMap K R (scale s (ι i) : K) *
        (x j - algebraMap K R (node a (ι i)))) :=
    fixed_mul K F (pure_base F _) ((hx j).sub (pure_base F _))
  simpa only [sum_const_zero] using pure_prod F univ
    (fun j => algebraMap K R (scale s (ι i) : K) * (x j - algebraMap K R (node a (ι i))))
    (fun _ : A => 0) (fun j _ => h j)

lemma pure_raw (i : J) : Scale.Pure (poly K A M) 0 (raw A a s ι β M i) :=
  pure_product K A a s ι β (poly K A M) X (poly_X K A M) i

private lemma respects_poly {R : Type} [CommRing R] [Algebra K R] (F : R →ₐ[K] Series R)
    (φ : OpenRing.Ambient K A M →ₐ[K] R)
    (hx : ∀ i, Scale.Pure F 0 (φ (X i)))
    (hv : ∀ j, Scale.Pure F 1 (φ (C (OpenRing.base K M (X j))))) :
    Respects (poly K A M) F φ.toRingHom := by
  let g := F.toRingHom.comp φ.toRingHom
  let h := (mapRingHom ℤ φ.toRingHom).comp (poly K A M).toRingHom
  have he : g = h := by
    apply MvPolynomial.ringHom_ext
    · have hc : g.comp C = h.comp C := by
        refine Garden.face_ext (R := K) (M := M) (g := g.comp C) (h := h.comp C) ?_ ?_
        · intro c
          apply Scale.map_eq (poly K A M) F (φ := φ.toRingHom)
            (pure_base (poly K A M) c)
          change Scale.Pure F 0 (φ (algebraMap K (OpenRing.Ambient K A M) c))
          rw [AlgHom.commutes]
          exact pure_base _ _
        · intro j
          exact Scale.map_eq _ _ (φ := φ.toRingHom) (poly_var K A M j) (hv j)
      exact DFunLike.congr_fun hc
    · intro i
      exact Scale.map_eq _ _ (φ := φ.toRingHom) (poly_X K A M i) (hx i)
  exact DFunLike.congr_fun he

lemma poly_res {N : Finset (Option B)} (h : M ⊆ N) :
    Respects (poly K A M) (poly K A N) (OpenRing.coefficient K A h).toRingHom := by
  apply respects_poly
  · intro i
    rw [OpenRing.coefficient_X]
    exact poly_X _ _ _ i
  · intro j
    rw [OpenRing.coefficient_C,OpenRing.along]
    exact poly_var _ _ _ j

def before : OpenRing.Ambient K A M →ₐ[K] Series (Patch.ring K M A a) :=
  (AddMonoidAlgebra.mapAlgHom ℤ (source K A a M)).comp (poly K A M)

lemma descends : Affine.equations A a (OpenRing.Chart K M) ≤
    RingHom.ker (before K A a M).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change mapRingHom ℤ (source K A a M).toRingHom (poly K A M (roots K A a M i)) = 0
  have hz : (source K A a M).toRingHom (roots K A a M i) = 0 := by
    change roots K A a M i ∈ RingHom.ker (source K A a M).toRingHom
    rw [source_ker]
    exact Ideal.subset_span ⟨i,mem_univ i,rfl⟩
  rw [pure_root,shift_const,mapRingHom_single,hz,AddMonoidAlgebra.single_zero]

def quotient : Patch.ring K M A a →ₐ[K] Series (Patch.ring K M A a) :=
  Ideal.Quotient.liftₐ (Affine.equations A a (OpenRing.Chart K M)) (before K A a M) (fun _ h => descends K A a M h)

lemma quotient_source : Respects (poly K A M) (quotient K A a M) (source K A a M).toRingHom :=
  fun x => DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp
    (Affine.equations A a (OpenRing.Chart K M)) (before K A a M)
    (fun _ h => descends K A a M h)) x

lemma quotient_var (j : Option B) :
    Scale.Pure (quotient K A a M) 1 (Model.parameter K (Patch.ring K M A a) j) :=
  map_pure _ _ (quotient_source K A a M) (poly_var K A M j)

lemma quotient_x (i : A) :
    Scale.Pure (quotient K A a M) 0 (Patch.data K M A a ha i).x :=
  map_pure _ _ (quotient_source K A a M) (poly_X K A M i)

lemma quotient_column (i : J) :
    Scale.Pure (quotient K A a M) 0 (Patch.columns K A a ha s ι β M i) := by
  have h := map_pure _ _ (quotient_source K A a M) (pure_raw K A a s ι β M i)
  have e : source K A a M (raw A a s ι β M i) = Patch.columns K A a ha s ι β M i :=
    (from_roots K A a ha s ι β).carry M i
  rw [← e]
  exact h

lemma select_source (n : ℤ) (x : OpenRing.Ambient K A M) :
    select (quotient K A a M) n (source K A a M x) =
      source K A a M (select (poly K A M) n x) :=
  select_map _ _ (quotient_source K A a M) _ _

lemma select_coefficient {N : Finset (Option B)} (h : M ⊆ N) (n : ℤ)
    (x : OpenRing.Ambient K A M) :
    select (poly K A N) n (OpenRing.coefficient K A h x) =
      OpenRing.coefficient K A h (select (poly K A M) n x) :=
  select_map _ _ (poly_res K A M h) _ _

lemma select_transition {N : Finset (Option B)} (h : M ⊆ N) (n : ℤ)
    (x : Patch.ring K M A a) :
    select (quotient K A a N) n (Patch.transition K A a ha h x) =
      Patch.transition K A a ha h (select (quotient K A a M) n x) := by
  have hs : Function.Surjective (source K A a M) := Ideal.Quotient.mk_surjective
  obtain ⟨p,rfl⟩ := hs x
  rw [← source_natural,select_source,select_coefficient,select_source,source_natural]


private lemma restricted_var (Q : Type) [CommRing Q] [Algebra K Q] (i : Option B) :
    Scale.Pure ((chartMapOf Q M).restrictScalars K) 1 (OpenRing.base Q M (X i)) :=
  chart_X Q M i

private lemma restricted_root (Q : Type) [CommRing Q] [Algebra K Q] (x : Q) :
    Scale.Pure ((chartMapOf Q M).restrictScalars K) 0
      (algebraMap Q (OpenRing.Chart Q M) x) :=
  pure_base (chartMapOf Q M) x

lemma target_respects :
    Respects (poly K A M) ((chartMapOf (ValuesRing K A a s ι β) M).restrictScalars K)
      (target K A a s ι β M).toRingHom := by
  apply respects_poly
  · intro i
    rw [target,faceMap_X]
    exact restricted_root K M (ValuesRing K A a s ι β) (root K A a s ι β i)
  · intro i
    rw [target,faceMap_var]
    exact restricted_var K M (ValuesRing K A a s ι β) i

lemma select_target (n : ℤ) (x : OpenRing.Ambient K A M) :
    select (chartMapOf (ValuesRing K A a s ι β) M) n (target K A a s ι β M x) =
      target K A a s ι β M (select (poly K A M) n x) :=
  select_map _ _ (target_respects K A a s ι β M) _ _

end Fruit.Thin.Ordered.Scale
end
end

/- ThinOrderedAnnihilate -/
section
open Finset Fruit.Rank
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.RootSheet

open OpenRing FilteredRows Model.GardenMap

variable {A I Q R : Type} [Fintype A] [LinearOrder A] [Fintype I] [LinearOrder I]
    [CommRing Q] [CommRing R]

theorem free (I A Q : Type) [Fintype I] [LinearOrder I] [Fintype A] [CommRing Q] :
    Module.Free Q (Space I A Q) := by
  letI : ∀ M : Finset I, Module.Free Q (Chart Q M) := free_chart Q
  exact Module.Free.pi Q (fun M : Finset I => Cube A (Chart Q M))

lemma kill_ideal (f : A → R) {x : Cube A R} (hx : Faces.koszul R f x = 0)
    {a : R} (ha : a ∈ Ideal.span (Set.range f)) :
    ∃ y, Faces.koszul R f y = a • x := by
  let U : Ideal R := (Faces.koszul R f (M := R)).range.comap
    (LinearMap.toSpanSingleton R (Cube A R) x)
  have h : Ideal.span (Set.range f) ≤ U := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Faces.create R i x,?_⟩
    have he := Faces.koszul_homotopy R f i x
    rw [hx,map_zero,add_zero] at he
    exact he
  exact h ha

variable {f : Rings.Factors (Chart Q (I := I)) A} (hf : (rings Q Q).Compatible f)

lemma chart_kill (c : Q)
    (hc : ∀ M : Finset I, M.Nonempty →
      algebraMap Q (Chart Q M) c ∈ Ideal.span (Set.range (f M)))
    (i : ℕ) (x : Space I A Q) (hx : x ∈ rows Q I A i)
    (hd : (complex hf).horizontal x = 0) :
    ∃ y ∈ rows Q I A i, (complex hf).horizontal y = c • x := by
  have one (M : Finset I) : ∃ y : Cube A (Chart Q M), (M.card ≠ i+1 → y = 0) ∧
      Diagram.orient Q M • Faces.koszul (Chart Q M) (f M) y = c • x M := by
    by_cases hm : M.card = i+1
    · have he : Diagram.orient Q M • Faces.koszul (Chart Q M) (f M) (x M) = 0 :=
        congrFun hd M
      have h0 : Faces.koszul (Chart Q M) (f M) (x M) = 0 := by
        have hs := congrArg (Diagram.orient Q M • ·) he
        rwa [← mul_smul,Diagram.orient_sq,one_smul,smul_zero] at hs
      obtain ⟨y,hy⟩ := kill_ideal (f M) h0 (hc M (card_pos.mp (by omega)))
      let d := (Faces.koszul (M := Chart Q M) (Chart Q M) (f M)).restrictScalars Q
      have hdy : d y = c • x M := by
        change Faces.koszul (Chart Q M) (f M) y = c • x M
        rw [hy,IsScalarTower.algebraMap_smul]
      refine ⟨Diagram.orient Q M • y,fun hn => (hn hm).elim,?_⟩
      change Diagram.orient Q M • d (Diagram.orient Q M • y) = _
      rw [map_smul,← mul_smul,Diagram.orient_sq,one_smul,hdy]
    · refine ⟨0,fun _ => rfl,?_⟩
      rw [map_zero,smul_zero,hx M hm,smul_zero]
  choose y hy hy' using one
  exact ⟨y,hy,funext hy'⟩

variable {K B : Type} [Field K] [Fintype B] [LinearOrder (Option B)]
    [Algebra K Q] (a : B → K) (x : A → Q)

lemma linear : LinearForms (formOn K A a x) := by
  intro M i
  let F := Scale.chartMapOf Q M
  exact Scale.pure_form K a (F.restrictScalars K) (fun j => base Q M (MvPolynomial.X j))
    (Scale.chart_X Q M) (algebraMap Q (Chart Q M) (x i)) (Scale.pure_base F (x i))

lemma minor_local (ha : Line.Nodes a) (s : Fin (Fintype.card B + 1) → A)
    (M : Finset (Option B)) (hm : M.Nonempty) :
    algebraMap Q (Chart Q M) (Matrix.vandermonde (fun i => x (s i))).det ∈
      Ideal.span (Set.range (formOn K A a x M)) := by
  obtain ⟨u,hu⟩ := hm
  have hv : IsUnit (base Q M (MvPolynomial.X u)) :=
    (IsUnit.prod_iff.mp (Garden.var_unit Q M)) u hu
  have h := Garden.minor_mem a ha (fun j => base Q M (MvPolynomial.X j)) ⟨u,hv⟩
    (fun i => algebraMap Q (Chart Q M) (x i)) s
  simp only [Matrix.det_vandermonde,map_prod,map_sub] at h ⊢
  exact h

theorem minor_kill (ha : Line.Nodes a) {b : ℕ} (hb : Fintype.card (Option B) = b+1)
    (s : Fin (b+1) → A) (i : ℕ)
    (z : Space (Option B) A Q) (hz : z ∈ rows Q (Option B) A i)
    (hd : (complex (form_compatible K A a x)).horizontal z = 0) :
    ∃ y ∈ rows Q (Option B) A i, (complex (form_compatible K A a x)).horizontal y =
      (Matrix.vandermonde (fun j => x (s j))).det • z := by
  have he : b = Fintype.card B := by rw [Fintype.card_option] at hb; omega
  subst b
  exact chart_kill (form_compatible K A a x) _ (minor_local a x ha s) i z hz hd

end Fruit.Thin.Ordered.RootSheet
end
end

/- ThinOrderedProjected -/
section
noncomputable section
namespace Fruit.Thin.Ordered

variable {K X Y Z W : Type*} [CommRing K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] [AddCommGroup W] [Module K W]
    {C : Grid K X} {B : Grid K Y} {T : Grid K Z} {A : Grid K W}

namespace Grid

def Filled (C : Grid K X) (t : ℕ) (z : ℕ → X) : Prop :=
  ∃ y, C.On (t+1) y ∧ C.total y = z

def startAt (x : X) : ℕ → X := fun i => Nat.casesOn i x (fun _ => 0)

lemma start_on {t : ℕ} {x : X} (hx : x ∈ C.cell t 0) : C.On t (startAt x) := by
  rintro (_ | i)
  · exact hx
  · exact zero_mem _

lemma start_cycle {x : X} (hd : C.D x = 0) (he : C.E x = 0) :
    C.total (startAt x) = 0 := by
  funext i
  rcases i with _ | _ | i
  · exact hd
  · change C.D 0 + C.E x = 0
    rw [map_zero,he,add_zero]
  · change C.D 0 + C.E 0 = 0
    rw [map_zero,map_zero,add_zero]

theorem Filled.boundary {t : ℕ} {x : X} (h : C.Filled t (startAt x)) :
    C.TotalBoundary t x := by
  obtain ⟨y,hy,hy'⟩ := h
  refine ⟨y,⟨?_,?_⟩,congrFun hy' 0⟩
  · intro i
    rw [Nat.zero_add]
    exact hy i
  · intro i
    rw [add_comm]
    exact congrFun hy' (i+1)

theorem edge_at {t b : ℕ} {x : X} (hw : C.Width b)
    (hm : ∀ a i, t+2 ≤ a → a ≤ b → i+1 < b → C.Vertical a i)
    (hb : C.TotalBoundary t x) : C.RowBoundary t x := by
  have hv (i : ℕ) : C.Vertical (t+1+i+1) (0+i) := by
    by_cases hi : t+1+i+1 ≤ b
    · exact hm _ _ (by omega) hi (by omega)
    · intro z hz _
      have h := hw _ _ (show b < t+1+i+1 by omega) z hz
      exact ⟨0,zero_mem _,(map_zero _).trans h.symm⟩
  obtain ⟨y,hy,h0⟩ := hb
  obtain ⟨z,hz,_⟩ := C.descend (r := b) hy hv
    (fun i hi => hw _ _ (show b < t+1+i by omega) _ (hy.1 i))
  refine ⟨y 0 - C.D (z 0), (C.cell _ _).sub_mem (hy.1 0)
    (C.down _ _ _ (hz.1 0)), hz.2.2, ?_⟩
  rw [map_sub,C.square,sub_zero,h0]

end Grid

namespace Link

variable (F : Link C B)

lemma send_zero : F.send 0 = 0 := funext fun _ => map_zero _

lemma send_add (x y : ℕ → X) : F.send (x+y) = F.send x + F.send y :=
  funext fun _ => map_add _ _ _

lemma send_cycle {x : ℕ → X} (h : C.total x = 0) : B.total (F.send x) = 0 := by
  rw [F.send_total,h,F.send_zero]

lemma back {t : ℕ} {x : ℕ → X} (hl : F.Local)
    (hx : C.On t x) (hd : C.total x = 0) (h : B.Filled t (F.send x)) :
    C.Filled t x := by
  obtain ⟨y,hy,hy'⟩ := h
  obtain ⟨u,hu,hu',_⟩ := F.lift hl hx hd hy hy'
  exact ⟨u,hu,hu'⟩

/-- Only the fixed-height direct summand on the target side is required.
The primitive produced by the comparison need not have a prescribed height. -/
theorem projected (P : Link C C) (Q : Link B B)
    (hl : F.Local) (hp : ∀ x, F.f (P.f x) = Q.f (F.f x))
    {t : ℕ} {y : ℕ → Y} (hy : B.On (t+1) y) (hd : B.total y = 0) (hq : Q.send y = y)
    (h : ∀ u, C.On (t+1) u → C.total u = 0 → C.Filled (t+1) (P.send u)) :
    B.Filled (t+1) y := by
  have he : B.total y = F.send 0 := hd.trans F.send_zero.symm
  obtain ⟨u,hu,hu',v,hv,hv'⟩ :=
    F.lift (j := t) hl (fun _ => zero_mem _) (map_zero _) hy he
  obtain ⟨z,hz,hz'⟩ := h u hu hu'
  have hh : F.send (P.send u) = Q.send (F.send u) := funext fun i => hp (u i)
  refine ⟨F.send z - Q.send v,fun i => Submodule.sub_mem _
    (F.send_on hz i) (Q.send_on hv i),?_⟩
  rw [map_sub,F.send_total,hz',hh,hv',Q.send_add,hq,Q.send_total,add_sub_cancel_right]

theorem zigzag (G : Link T A) (U : Link C T) (V : Link T C)
    (inv : ∀ x, V.f (U.f x) = x) (hl : G.Local)
    {t : ℕ} {x : ℕ → X} (hx : C.On t x) (hd : C.total x = 0)
    (h : A.Filled t (G.send (U.send x))) : C.Filled t x := by
  obtain ⟨z,hz,hz'⟩ := G.back hl (U.send_on hx) (U.send_cycle hd) h
  refine ⟨V.send z,V.send_on hz,?_⟩
  rw [V.send_total,hz']
  exact funext fun i => inv (x i)

end Link
end Fruit.Thin.Ordered
end
end

/- ThinOrderedFinish -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.RootSheet

open OpenRing Model.GardenMap

variable {I A Q K : Type} [Fintype I] [LinearOrder I] [Fintype A] [LinearOrder A]
    [CommRing Q] [CommRing K] [Algebra K Q]
    {f : Rings.Factors (Chart Q (I := I)) A} (hf : (rings Q Q).Compatible f)

abbrev viaBase (K : Type) [CommRing K] [Algebra K Q] (hf : (rings Q Q).Compatible f) :=
  (Rings.Layers.all (rings K Q) f).complex (fun {_ _} h i => hf h i)

lemma equal_D (K : Type) [CommRing K] [Algebra K Q] (x : Space I A Q) :
    (complex hf).horizontal x = (viaBase K hf).horizontal x := by
  funext M
  have he : Diagram.orient Q M = algebraMap K Q (Diagram.orient K M) := by
    rw [Diagram.orient,Diagram.orient,map_pow,map_neg,map_one]
  rw [LocalComplex.horiz,LocalComplex.horiz,he,IsScalarTower.algebraMap_smul]
  rfl

lemma equal_E (K : Type) [CommRing K] [Algebra K Q] (x : Space I A Q) :
    (complex hf).delta x = (viaBase K hf).delta x := by
  funext M
  rw [Diagram.delta_apply,Diagram.delta_apply]
  apply Finset.sum_congr rfl
  intro i _
  have he : Faces.sign Q i M = algebraMap K Q (Faces.sign K i M) := by
    rw [Faces.sign,Faces.sign,map_pow,map_neg,map_one]
  rw [he,IsScalarTower.algebraMap_smul]
  rfl

variable {b h t : ℕ} (hb : Fintype.card I = b+1) (hl : LinearForms f)

lemma equal_total (K : Type) [CommRing K] [Algebra K Q] (x : ℕ → Space I A Q) :
    (sheet hf b hb hl h).total x = (viaBase K hf).grid.total x := by
  funext i
  cases i with
  | zero =>
    rw [Sheet.total_zero,Grid.start]
    exact equal_D hf K _
  | succ i =>
    rw [Sheet.total_next,Grid.total_succ]
    exact congrArg₂ (· + ·) (equal_D hf K _) (equal_E hf K _)

def Height (h : ℕ) (x : ℕ → Space I A Q) : Prop :=
  ∀ i M (n : Finset A), part Q M ((h : ℤ)-n.card) (x i M n) = x i M n

lemma on_sheet {x : ℕ → Space I A Q} (hx : (viaBase K hf).grid.On t x) (hw : Height h x) :
    x ∈ (sheet hf b hb hl h).diagonal t := by
  apply (sheet hf b hb hl h).diagonal_mem.mpr
  intro i
  apply describe.mpr
  refine ⟨(hx i).1,fun M => ((hx i).2 M).1,?_⟩
  intro n M
  by_cases hn : n.card = t+i
  · rw [← hn]
    exact hw i M n
  · rw [component_at,((hx i).2 M).1 n hn,map_zero]

lemma off_sheet (K : Type) [CommRing K] [Algebra K Q]
    {x : ℕ → Space I A Q} (hx : x ∈ (sheet hf b hb hl h).diagonal t) :
    (viaBase K hf).grid.On t x := by
  intro i
  obtain ⟨hm,hn,_⟩ := describe.mp ((sheet hf b hb hl h).diagonal_mem.mp hx i)
  exact ⟨hm,fun M => ⟨hn M,fun _ => Submodule.mem_top⟩⟩

end Fruit.Thin.Ordered.RootSheet
end

open Finset Fruit.Rank
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.RootSheet

open OpenRing Model.GardenMap

variable {K B J A : Type} [Field K] [Fintype B] [Fintype J] [Fintype A]
    [LinearOrder (Option B)] [LinearOrder A]

/-- In positive degree only the selected height of the root complex
is needed on the quotient by the column equations. -/
theorem finish (a : B → K) (ha : Line.Nodes a) (α δ : J → K) (hα : Function.Injective α)
    (hb : Fintype.card J = Fintype.card B) (hr : Fintype.card J ≤ Fintype.card A)
    {h t : ℕ} (hh : h ≤ Fintype.card A - Fintype.card J)
    (z : ℕ → Space (Option B) A (Garden.Quot A α δ))
    (hz : (viaBase K (form_compatible K A a (Garden.rootOn A α δ))).grid.On (t+1) z)
    (hw : Height h z)
    (hd : (viaBase K (form_compatible K A a (Garden.rootOn A α δ))).grid.total z = 0) :
    (viaBase K (form_compatible K A a (Garden.rootOn A α δ))).grid.Filled (t+1) z := by
  let Q := Garden.Quot A α δ
  let V := Space (Option B) A Q
  let x := Garden.rootOn A α δ
  have hb' : Fintype.card (Option B) = Fintype.card J + 1 := by rw [Fintype.card_option,hb]
  have hf : (rings Q Q).Compatible (formOn K A a x) := form_compatible K A a x
  have hl := linear a x
  let C := sheet hf (Fintype.card J) hb' hl h
  letI : Module.Free Q V := free (Option B) A Q
  have h0 : z ∈ C.diagonal (t+1) := on_sheet hf hb' hl hz hw
  have h1 : C.total z = 0 := (equal_total (h := h) hf hb' hl K z).trans hd
  obtain ⟨y,hy,hy'⟩ := Garden.finish α δ hα hr C H
    (fun j hj _ hmem => hom_bottom h j (by omega) hmem)
    (fun j _ i _ hmem => hom_lower h (j+(i+1)) i hmem)
    (hom_high hf (Fintype.card J) hb' hl h)
    (minor_kill a x ha hb') t z h0 h1
  refine ⟨y,off_sheet hf hb' hl K hy,?_⟩
  exact (equal_total (h := h) hf hb' hl K y).symm.trans hy'

end Fruit.Thin.Ordered.RootSheet
end
end

/- ThinOrderedFrame -/
section
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.OpenRing

open Diagram

variable {K I L : Type} [CommRing K] [LinearOrder I] [Fintype I]
    {V : Finset I → Type} [∀ M, AddCommGroup (V M)] [∀ M, Module K (V M)]

abbrev Vector (K I L : Type) [CommRing K] [LinearOrder I] [Fintype I] (M : Finset I) :=
  L → Chart K M

def vectors (K I L : Type) [CommRing K] [LinearOrder I] [Fintype I] :
    Diagram K (Vector K I L) where
  res h := LinearMap.pi fun l =>
    ((diagram K).res h).comp (LinearMap.proj l)
  ident M x := funext fun l => (diagram K).ident M (x l)
  comp h k x := funext fun l => (diagram K).comp h k (x l)

/-- Coordinates for a single positive column. They need only be
invertible on the prescribed submodule of each chart. -/
structure Frame (C : LocalComplex K V) (t : ℕ) (L : Type) where
  f : ∀ M, Vector K I L M →ₗ[K] V M
  natural : Natural f (vectors K I L) C.toDiagram
  inj : ∀ M, Function.Injective (f M)
  range : ∀ M, (f M).range = C.cells t M

namespace Frame

variable {C : LocalComplex K V} {t : ℕ} (F : Frame C t L)

def coordinates (x : Sections (Vector K I L)) (l : L) : Cochain I K := fun M => x M l

lemma delta_coordinates (x : Sections (Vector K I L)) (l : L) :
    (diagram K).delta (coordinates x l) =
      coordinates ((vectors K I L).delta x) l := by
  funext M
  unfold coordinates
  rw [Diagram.delta_apply,Diagram.delta_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma into {j : ℕ} {x : Sections (Vector K I L)} (hx : Face j x) :
    applyAt F.f x ∈ C.cell t j := by
  refine ⟨?_,?_⟩
  · intro M hm
    change F.f M (x M) = 0
    rw [hx M hm,map_zero]
  · intro M
    rw [← F.range]
    exact ⟨_,rfl⟩

lemma read {j : ℕ} {x : Sections V} (hx : x ∈ C.cell t j) (hd : C.delta x = 0) :
    ∃ y : Sections (Vector K I L), (∀ l, AtSize (j+1) (coordinates y l)) ∧
      (∀ l, (diagram K).delta (coordinates y l) = 0) ∧ applyAt F.f y = x := by
  have hr (M : Finset I) : x M ∈ (F.f M).range := by rw [F.range]; exact hx.2 M
  choose y hy using fun M => LinearMap.mem_range.mp (hr M)
  have h : applyAt F.f y = x := funext hy
  refine ⟨y,?_,?_,h⟩
  · intro l M hm
    have e : y M = 0 := F.inj M ((hy M).trans ((hx.1 M hm).trans (map_zero (F.f M)).symm))
    rw [coordinates,e,Pi.zero_apply]
  · intro l
    have he := natural_delta F.natural y
    rw [h,hd] at he
    have he' : (vectors K I L).delta y = 0 :=
      funext fun M => F.inj M ((congrFun he M).trans (map_zero (F.f M)).symm)
    rw [delta_coordinates,he']
    rfl

include F in
theorem vertical (i : ℕ) (hi : i+2 < Fintype.card I) : C.grid.Vertical t i := by
  intro x hx hd
  obtain ⟨y,hy,hd',he⟩ := F.read hx hd
  choose z hz hz' using fun l => acyclic hi (hy l) (hd' l)
  let w : Sections (Vector K I L) := fun M l => z l M
  have hw : Face i w := fun M hm => funext fun l => hz l M hm
  refine ⟨applyAt F.f w,F.into hw,?_⟩
  have ht : (vectors K I L).delta w = y := by
    funext M l
    change coordinates ((vectors K I L).delta w) l M = _
    rw [← delta_coordinates]
    exact congrFun (hz' l) M
  exact (natural_delta F.natural w).symm.trans (by rw [ht,he])

theorem sections_onto (hi : 1 < Fintype.card I) {x : Sections V}
    (hx : x ∈ C.cell t 0) (hd : C.delta x = 0) :
    ∃ p : L → MvPolynomial I K, ∀ i, F.f {i} (fun l => base K {i} (p l)) = x {i} := by
  obtain ⟨y,hy,hd',he⟩ := F.read hx hd
  choose p hp using fun l => sections hi (hy l) (hd' l)
  refine ⟨p,fun i => ?_⟩
  rw [show (fun l => base K {i} (p l)) = y {i} from funext fun l => hp l i]
  exact congrFun he {i}

end Frame
end Fruit.Thin.Ordered.OpenRing
end
end

/- ThinOrderedCoordinates -/
section
open Finset Fruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model

open FilteredRows

section Extend

variable {L S R : Type} [CommRing S] [CommRing R] [Algebra S R] [Fintype L]

def combine (S : Type) [CommRing S] [Algebra S R] (b : L → R) : (L → S) →ₗ[S] R :=
  (Finsupp.linearCombination S b).comp (Finsupp.linearEquivFunOnFinite S S L).symm.toLinearMap

lemma combine_at (b : L → R) (x : L → S) :
    combine S b x = ∑ i, algebraMap S R (x i) * b i := by
  exact sum_eval b ((Finsupp.linearEquivFunOnFinite S S L).symm x)

lemma combine_range (b : L → R) :
    (combine S b).range = Submodule.span S (Set.range b) := by
  rw [combine,LinearEquiv.range_comp,Finsupp.range_linearCombination]

variable {U : Type} [CommRing U] [Algebra U S] [Algebra U R] [IsScalarTower U S R]

lemma combine_base (b : L → R) (x : L → U) :
    combine S b (fun l => algebraMap U S (x l)) = combine U b x := by
  rw [combine_at,combine_at]
  exact Finset.sum_congr rfl fun i _ => by rw [← IsScalarTower.algebraMap_apply U S R]

theorem combine_injective (b : L → R)
    (hi : Function.Injective (Finsupp.linearCombination U b))
    (hc : ∀ x : L → S, ∃ c : S, IsUnit c ∧ ∃ p : L → U, ∀ i, c * x i = algebraMap U S (p i)) :
    Function.Injective (combine S b) := by
  apply LinearMap.ker_eq_bot.mp
  refine eq_bot_iff.mpr ?_
  intro x hx
  obtain ⟨c,hu,p,hp⟩ := hc x
  have hh : combine S b (c • x) = 0 := by
    rw [map_smul,LinearMap.mem_ker.mp hx,smul_zero]
  have hz : c • x = fun i => algebraMap U S (p i) := funext hp
  rw [hz,combine_base] at hh
  have hp0 : p = 0 :=
    (Finsupp.linearEquivFunOnFinite U U L).symm.injective
      (hi (hh.trans (by rw [map_zero,map_zero])))
  change x = 0
  funext i
  apply hu.mul_left_cancel
  change c * x i = c * 0
  rw [hp,hp0,Pi.zero_apply,map_zero,mul_zero]

end Extend

namespace Patch

variable {B J : Type} [Fintype B] [LinearOrder (Option B)]
    (K : Type) [Field K] (M : Finset (Option B))

lemma clear {L : Type} [Fintype L] (x : L → Base K M) :
    ∃ c : Base K M, IsUnit c ∧ ∃ p : L → Param B K,
      ∀ i, c * x i = algebraMap (Param B K) (Base K M) (p i) := by
  let f := algebraMap (Param B K) (Base K M)
  choose d a ha using fun i => IsLocalization.Away.surj (denom K M) (x i)
  let n := univ.sup d
  have hn (i : L) : d i ≤ n := le_sup (f := d) (mem_univ i)
  refine ⟨f (denom K M)^n,(IsLocalization.Away.algebraMap_isUnit _).pow n,
    fun i => a i * denom K M ^ (n-d i),?_⟩
  intro i
  change f (denom K M)^n * x i = f (a i * denom K M ^ (n-d i))
  have h : x i * f (denom K M)^d i = f (a i) := ha i
  rw [map_mul,map_pow,← h,mul_assoc,← pow_add,Nat.add_sub_of_le (hn i),mul_comm]

variable (A : Type) [Fintype A] (a : B → K) (ha : Line.Nodes a) (E : ℕ → Finset B)

def vector (t : ℕ) (w : A → Letter E t) : ring K M A a :=
  ∏ i, (data K M A a ha i).seed E t (w i)

def coordinates (t : ℕ) :
    ((A → Letter E t) → Base K M) →ₗ[K] ring K M A a := by
  letI := alphabet E t
  exact (combine (Base K M) (vector K M A a ha E t)).restrictScalars K

lemma coordinates_apply (t : ℕ) (x : (A → Letter E t) → Base K M) :
    letI := alphabet E t
    coordinates K M A a ha E t x =
      ∑ w, algebraMap (Base K M) (ring K M A a) (x w) * vector K M A a ha E t w := by
  let _ := alphabet E t
  exact combine_at (vector K M A a ha E t) x

lemma coordinates_inj (hE : Valid E) (hb : 1 ≤ Fintype.card B)
    (t : ℕ) (ht : 0 < t) (ht' : t ≤ Fintype.card B + 1) :
    Function.Injective (coordinates K M A a ha E t) := by
  cases t with
  | zero => omega
  | succ t =>
    let _ := alphabet E (t+1)
    exact combine_injective (U := Param B K) (S := Base K M) (vector K M A a ha E (t+1))
      (word_injective E _ ha hE hb (universal K M A a ha) t (by omega))
      (clear K M)

lemma coordinates_mem (hE : Valid E) (t : ℕ) (ht : t ≤ Fintype.card B+1)
    (x : ring K M A a) :
    x ∈ (coordinates K M A a ha E t).range ↔
      x ∈ rows (data K M A a ha) (Base K M) t := by
  let _ := alphabet E t
  change x ∈ (combine (Base K M) (vector K M A a ha E t)).range ↔ _
  rw [combine_range,rows_eq E (data K M A a ha) (Base K M) ha hE t ht]
  rfl

lemma sum_compat {P R T L : Type} [CommRing P] [CommRing R] [CommRing T]
    [Algebra P R] [Algebra P T] [Fintype L] (f : R →ₐ[P] T) (v : L → R) :
    f (∑ i, v i) = ∑ i, f (v i) := map_sum f v univ

lemma coordinates_nat {N : Finset (Option B)} (h : M ⊆ N) (t : ℕ)
    (x : (A → Letter E t) → Base K M) :
    coordinates K N A a ha E t (fun w => baseMap K h (x w)) =
      transition K A a ha h (coordinates K M A a ha E t x) := by
  let _ := alphabet E t
  rw [coordinates_apply,coordinates_apply,sum_compat]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_mul,map_base,vector,vector,map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact ((data K M A a ha i).transport (match_point K A a ha h i) _).symm

lemma coordinates_global (t : ℕ) (p : (A → Letter E t) → Param B K) :
    letI := alphabet E t
    coordinates K M A a ha E t (fun w => OpenRing.base K M (p w)) =
      ordered (data K M A a ha) E t
        ((group B K _).symm (Finsupp.equivFunOnFinite.symm p)) := by
  let _ := alphabet E t
  rw [ordered_apply,LinearEquiv.apply_symm_apply]
  exact combine_base (S := Base K M) (vector K M A a ha E t) p

variable [Fintype J] [LinearOrder J] (s : B → Kˣ) (ι : J ↪ Option B)
    (β : J → Kˣ)

abbrev Keys (E : ℕ → Finset B) (A J : Type) (ε t : ℕ) :=
  {n : Finset J // n.card = t} × (A → Letter E (ε+t))

def assemble (ε t : ℕ) :
    (Keys E A J ε t → Base K M) →ₗ[K] Cube J (ring K M A a) :=
  LinearMap.pi fun n => if hn : n.card = t then
    (coordinates K M A a ha E (ε+t)).comp (LinearMap.pi fun w => LinearMap.proj (⟨n,hn⟩,w))
    else 0

lemma assemble_same (ε t : ℕ) (x : Keys E A J ε t → Base K M)
    {n : Finset J} (hn : n.card = t) :
    assemble K M A a ha E ε t x n =
      coordinates K M A a ha E (ε+t) (fun w => x (⟨n,hn⟩,w)) := by
  rw [assemble,LinearMap.pi_apply,dite_eq_left hn]
  rfl

lemma assemble_other (ε t : ℕ) (x : Keys E A J ε t → Base K M)
    {n : Finset J} (hn : n.card ≠ t) :
    assemble K M A a ha E ε t x n = 0 := by
  rw [assemble,LinearMap.pi_apply,dite_eq_right hn]
  rfl

def frame (hE : Valid E) (hb : 1 ≤ Fintype.card B) (ε t : ℕ)
    (ht : 0 < ε+t) (ht' : ε+t ≤ Fintype.card B+1) :
    OpenRing.Frame (bounded K A a ha s ι β ε) t (Keys E A J ε t) where
  f M := assemble K M A a ha E ε t
  natural {M N} h v := by
    let x : Keys E A J ε t → Base K M := v
    funext n
    change assemble K N A a ha E ε t (fun k => baseMap K h (x k)) n =
      transition K A a ha h (assemble K M A a ha E ε t x n)
    by_cases hn : n.card = t
    · rw [assemble_same _ _ _ _ _ _ _ _ _ hn,assemble_same _ _ _ _ _ _ _ _ _ hn]
      exact coordinates_nat K M A a ha E h (ε+t) (fun w => x (⟨n,hn⟩,w))
    · rw [assemble_other _ _ _ _ _ _ _ _ _ hn,assemble_other _ _ _ _ _ _ _ _ _ hn,map_zero]
  inj M := by
    change Function.Injective (assemble (J := J) K M A a ha E ε t)
    intro x y he
    funext k
    obtain ⟨⟨n,hn⟩,w⟩ := k
    have hh := congrFun he n
    rw [assemble_same _ _ _ _ _ _ _ _ _ hn,assemble_same _ _ _ _ _ _ _ _ _ hn] at hh
    exact congrFun (coordinates_inj K M A a ha E hE hb _ ht ht' hh) w
  range M := by
    change (assemble (J := J) K M A a ha E ε t).range =
      (layers K A a ha s ι β ε).part t M
    have hr (x : ring K M A a) : x ∈ (coordinates K M A a ha E (ε+t)).range ↔
        x ∈ (layers K A a ha s ι β ε).space t M := by
      have hz := coordinates_mem K M A a ha E hE _ ht' x
      rw [Nat.cast_add] at hz
      exact hz
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      refine ⟨fun n hn => assemble_other K M A a ha E ε t x hn,?_⟩
      intro n
      by_cases hn : n.card = t
      · rw [assemble_same _ _ _ _ _ _ _ _ _ hn,← hr]
        exact ⟨_,rfl⟩
      · rw [assemble_other _ _ _ _ _ _ _ _ _ hn]
        exact zero_mem _
    · intro y hy
      choose z hz using fun n => LinearMap.mem_range.mp ((hr (y n)).mpr (hy.2 n))
      refine ⟨fun k => z k.1.val k.2,?_⟩
      funext n
      by_cases hn : n.card = t
      · rw [assemble_same _ _ _ _ _ _ _ _ _ hn]
        exact hz n
      · rw [assemble_other _ _ _ _ _ _ _ _ _ hn,hy.1 n hn]

end Patch
end Fruit.Thin.Ordered.Model
end
end

/- ThinOrderedDegree -/
section
open Finset Fruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model

variable {A B J L K : Type} [Field K]

lemma group_coeff [Fintype B] (x : (L × Line.Mon B) →₀ K) (l : L) (m : Line.Mon B) :
    (group B K _ x l).coeff m = x (l,m) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero]
  | add x y hx hy =>
    simp only [map_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_add,hx,hy]
  | single z c =>
    obtain ⟨i,u⟩ := z
    have he : Finsupp.single (i,u) c = c • Tate.unitVec K (i,u) := by
      rw [Tate.unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,group_unit,Finsupp.smul_apply,coeff_smul,Finsupp.smul_apply,
      Tate.unitVec,Finsupp.single_apply,Finsupp.single_apply]
    by_cases hi : i = l
    · subst i
      simp only [ite_true,coeff_monomial,Prod.mk.injEq,true_and]
    · simp [hi]

/-- Shifted homogeneous pieces, allowing the nominal shift to exceed
the target when the polynomial is zero. -/
def Degree (p : Param B K) (s h : ℕ) : Prop :=
  ∀ m, p.coeff m ≠ 0 → s + m.degree = h

namespace Degree

variable {p q : Param B K} {s t h k : ℕ}

lemma mul (hp : Degree p s h) (hq : Degree q t k) : Degree (p*q) (s+t) (h+k) := by
  intro m hm
  rw [coeff_mul] at hm
  obtain ⟨⟨u,v⟩,huv,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hu := hp u (left_ne_zero_of_mul hn)
  have hv := hq v (right_ne_zero_of_mul hn)
  have he : u+v = m := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  rw [← he,map_add]
  omega

lemma sub (hp : Degree p s h) (hq : Degree q s h) : Degree (p-q) s h := by
  intro m hm
  by_cases he : p.coeff m = 0
  · apply hq
    intro he'
    exact hm (by rw [coeff_sub,he,he',sub_zero])
  · exact hp _ he

lemma mon (m : Line.Mon B) (c : K) : Degree (monomial m c) 0 m.degree := by
  intro u hu
  have h : m = u := by
    by_contra hn
    exact hu (by rw [coeff_monomial,ite_eq_right hn])
  rw [h,zero_add]

lemma const (c : K) : Degree (C c : Param B K) 0 0 := by
  simpa only [monomial_zero',map_zero] using mon (0 : Line.Mon B) c

lemma prod (x : A → Param B K) (u v : A → ℕ)
    (hf : ∀ i, Degree (x i) (u i) (v i)) (M : Finset A) :
    Degree (∏ i ∈ M, x i) (∑ i ∈ M, u i) (∑ i ∈ M, v i) := by
  induction M using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty,sum_empty]
    simpa only [map_one] using const (B := B) (1 : K)
  | @insert i M hi ih =>
    rw [prod_insert hi,sum_insert hi,sum_insert hi]
    exact (hf i).mul ih

end Degree

variable [Fintype B] [Fintype A] (E : ℕ → Finset B)

lemma entry_degree {t : ℕ} {a : B → K} {f : Image E K t}
    {G : Module.End K (Line.Space B K)} (hf : RowLaw E a t f G)
    (w : A → Letter E (t+1)) (z : A → Letter E t) :
    Degree (entry E t f w z) (weight E t z) (weight E (t+1) w) := by
  apply Degree.prod
  intro i m hm
  rw [group_coeff] at hm
  exact (hf _).1 _ hm

variable {a : B → K} {s : B → Kˣ} {ι : J ↪ Option B}
    {D : Arrows E K J} {β : J → Kˣ}

lemma edge_pure (hc : Correct E a s ι D) {t : ℕ} (ht : t ≤ Fintype.card B) (i : J)
    (w : A → Letter E (t+1)) (u : Line.Mon B) :
    Pure (weight E t) (weight E (t+1) w + u.degree)
      (edge E D β A t i (Tate.unitVec K (w,u))) := by
  rintro ⟨z,m⟩ h
  rw [← group_coeff,edge_unit] at h
  have hd := entry_degree E ((hc t ht).2 i) w z
  have hu := (Degree.const (B := B) (β i : K)).mul (entry_degree E (hc t ht).1 w z)
  rw [zero_add,zero_add] at hu
  have hm := (Degree.mon u (1 : K)).mul (hd.sub hu) m h
  change weight E t z + m.degree = weight E (t+1) w + u.degree
  omega

def select (w : L → ℕ) (h : ℕ) : Module.End K ((L × Line.Mon B) →₀ K) where
  toFun x := x.filter (fun z => w z.1 + z.2.degree = h)
  map_add' x y := by rw [Finsupp.filter_add]
  map_smul' c x := Finsupp.filter_smul

lemma select_pure (w : L → ℕ) (h : ℕ) (x : (L × Line.Mon B) →₀ K) :
    Pure w h (select w h x) := by
  intro z hz
  by_contra hn
  change (if w z.1 + z.2.degree = h then x z else 0) ≠ 0 at hz
  exact hz (ite_eq_right hn)

lemma selected {w : L → ℕ} {k : ℕ} {x : (L × Line.Mon B) →₀ K}
    (hx : Pure w k x) (h : ℕ) : select w h x = if k = h then x else 0 := by
  apply Finsupp.ext
  intro z
  change (if w z.1 + z.2.degree = h then x z else 0) = _
  by_cases hz : x z = 0
  · split_ifs <;> simp [hz]
  · rw [hx z hz]
    split <;> rfl

lemma pure_unit (w : L → ℕ) (l : L) (m : Line.Mon B) :
    Pure w (w l + m.degree) (Tate.unitVec K (l,m)) := by
  intro z hz
  have he : z = (l,m) := by
    by_contra hn
    exact hz (Finsupp.single_eq_of_ne hn)
  rw [he]

lemma select_edge (hc : Correct E a s ι D) {t : ℕ} (ht : t ≤ Fintype.card B) (i : J)
    (h : ℕ) (x : Dict E A K (t+1)) :
    select (weight E t) h (edge E D β A t i x) =
      edge E D β A t i (select (weight E (t+1)) h x) := by
  have he : (select (weight E t) h).comp (edge E D β A t i) =
      (edge E D β A t i).comp (select (weight E (t+1)) h) := by
    apply Tate.linear_test
    rintro ⟨w,u⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,
      selected (edge_pure E (β := β) hc ht i w u),selected (pure_unit _ _ _)]
    split
    · rfl
    · exact (map_zero _).symm
  exact LinearMap.congr_fun he x

variable [Fintype J] [LinearOrder J]

/-- Recover the original height only after descending the vertical
complex. The intermediate filtered lift may mix heights freely. -/
theorem restore (hc : Correct E a s ι D) {ε k h : ℕ} (ht : ε+k ≤ Fintype.card B)
    {x : Chain E A J K ε k} (hx : Level E ε h k x)
    (y : Chain E A J K ε (k+1)) (hy : ∀ M, M.card ≠ k+1 → y M = 0)
    (he : boundary E D β ε k y = x) :
    ∃ z, Level E ε h (k+1) z ∧ boundary E D β ε k z = x := by
  let z : Chain E A J K ε (k+1) := fun M => select (weight E (ε+k+1)) h (y M)
  refine ⟨z,⟨fun M hm => by unfold z; rw [hy M hm,map_zero],fun M => select_pure _ _ _⟩,?_⟩
  funext M
  have hh := selected (hx.2 M) h
  rw [ite_eq_left rfl] at hh
  apply Eq.trans _ hh
  rw [← he,boundary_apply,boundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,select_edge E hc ht]

end Fruit.Thin.Ordered.Model
end
end

/- ThinOrderedSections -/
section
open Finset Fruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model.Patch

open FilteredRows

variable {B J : Type} [Fintype B] [LinearOrder (Option B)]
    [Fintype J] [LinearOrder J] (K : Type) [Field K] (A : Type) [Fintype A]
    (a : B → K) (ha : Line.Nodes a) (s : B → Kˣ) (ι : J ↪ Option B)
    (β : J → Kˣ) (E : ℕ → Finset B)

abbrev Family (K A J : Type) [Field K] (a : B → K) :=
  ∀ M : Finset (Option B), Cube J (ring K M A a)

def evaluate (ε t : ℕ) (x : Chain E A J K ε t) : Family K A J a :=
  fun M => if M.card = 1 then Model.image (data K M A a ha) E ε t x else 0

lemma singleton (ε t : ℕ) (x : Chain E A J K ε t) (i : Option B) :
    evaluate K A a ha E ε t x {i} = Model.image (data K {i} A a ha) E ε t x :=
  ite_eq_left (card_singleton _)

lemma as_vector (M : Finset (Option B)) (t : ℕ) (x : Dict E A K t) :
    ordered (data K M A a ha) E t x =
      coordinates K M A a ha E t
        (fun w => OpenRing.base K M (group B K _ x w)) := by
  let _ := alphabet E t
  rw [coordinates_global]
  simp

lemma evaluated {ε t : ℕ} {x : Chain E A J K ε t} (hx : ∀ n : Finset J, n.card ≠ t → x n = 0)
    (hE : Valid E) (ht : ε+t ≤ Fintype.card B+1) :
    evaluate K A a ha E ε t x ∈ (bounded K A a ha s ι β ε).cell t 0 := by
  refine ⟨fun M hm => ite_eq_right hm,?_⟩
  intro M
  by_cases hm : M.card = 1
  · rw [evaluate,ite_eq_left hm]
    constructor
    · intro n hn
      rw [Model.image,hx n hn,map_zero]
    · intro n
      change ordered (data K M A a ha) E (ε+t) (x n) ∈
        rows (data K M A a ha) (Base K M) ((ε : ℤ) + t)
      rw [← Nat.cast_add,← coordinates_mem K M A a ha E hE _ ht,as_vector]
      exact ⟨_,rfl⟩
  · rw [evaluate,ite_eq_right hm]
    exact zero_mem _

lemma transition_ordered {M N : Finset (Option B)} (h : M ⊆ N)
    (t : ℕ) (x : Dict E A K t) :
    transition K A a ha h (ordered (data K M A a ha) E t x) =
      ordered (data K N A a ha) E t x := by
  rw [as_vector,as_vector]
  refine (coordinates_nat K M A a ha E h t
    (fun w => OpenRing.base K M (group B K _ x w))).symm.trans ?_
  exact congrArg (coordinates K N A a ha E t)
    (funext fun _ => OpenRing.along K h _)

lemma closed (ε t : ℕ) (x : Chain E A J K ε t) :
    (bounded K A a ha s ι β ε).delta (evaluate K A a ha E ε t x) = 0 := by
  let C := (bounded K A a ha s ι β ε).toDiagram
  let z : Family K A J a := fun M =>
    if M = ∅ then Model.image (data K M A a ha) E ε t x else 0
  have h : C.delta z = evaluate K A a ha E ε t x := by
    funext M
    by_cases hm : M.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hm
      have hs : Faces.sign K i {i} = 1 := by
        have hf : ({i} : Finset (Option B)).filter (· < i) = ∅ := by
          ext j
          simp only [mem_filter,mem_singleton,notMem_empty,iff_false]
          rintro ⟨rfl,hj⟩
          exact lt_irrefl _ hj
        rw [Faces.sign,hf,card_empty,pow_zero]
      have he (N : Finset (Option B)) (j : N ⊆ {i}) (hn : N = ∅) :
          C.res j (z N) = evaluate K A a ha E ε t x {i} := by
        rw [show z N = Model.image (data K N A a ha) E ε t x from ite_eq_left hn,singleton]
        exact funext fun n => transition_ordered K A a ha E j (ε+t) (x n)
      rw [C.delta_apply,sum_singleton,hs,one_smul]
      apply he
      exact @Finset.erase_singleton (Option B) (fun x y => LinearOrder.toDecidableEq x y) i
    · rw [C.delta_apply,evaluate,ite_eq_right hm]
      apply Finset.sum_eq_zero
      intro i hi
      have he (N : Finset (Option B)) (j : N ⊆ M) (hn : N.card + 1 = M.card) :
          Faces.sign K i M • C.res j (z N) = 0 := by
        have hne : N ≠ ∅ := by
          rintro rfl
          rw [card_empty] at hn
          exact hm hn.symm
        rw [show z N = 0 from ite_eq_right hne,map_zero,smul_zero]
      apply he
      exact @Finset.card_erase_add_one (Option B) M i (fun x y => LinearOrder.toDecidableEq x y) hi
  change C.delta _ = _
  rw [← h,C.square]

lemma horizontal_cycle {D : Arrows E K J} (hc : Correct E a s ι D) {ε k : ℕ}
    {x : Chain E A J K ε (k+1)} (hx : Cycle E D β ε k x)
    (ht : ε+k ≤ Fintype.card B) :
    (bounded K A a ha s ι β ε).horizontal (evaluate K A a ha E ε (k+1) x) = 0 := by
  funext M
  rw [LocalComplex.horiz,evaluate]
  by_cases hm : M.card = 1
  · rw [ite_eq_left hm]
    have hv := parameter_unit K M A a (card_pos.mp (by omega))
    have hz := cycle_eval E (data K M A a ha) s hc hv ht hx
    exact (congrArg (Diagram.orient K M • ·) hz).trans (smul_zero _)
  · rw [ite_eq_right hm,map_zero,smul_zero]
    rfl

theorem vertical (hE : Valid E) (hb : 1 ≤ Fintype.card B) (hj : Fintype.card J = Fintype.card B)
    (ε : ℕ) (hε : ε ≤ 1) (t i : ℕ) (ht : 0 < t) (ht' : t ≤ Fintype.card J)
    (hi : i+1 < Fintype.card J) :
    (bounded K A a ha s ι β ε).grid.Vertical t i := by
  let F := frame K A a ha E s ι β hE hb ε t (by omega) (by omega)
  exact F.vertical i (by rw [Fintype.card_option]; omega)

lemma global_sections (hE : Valid E) (hb : 1 ≤ Fintype.card B) {ε t : ℕ} (ht : 0 < ε+t)
    (ht' : ε+t ≤ Fintype.card B + 1) {u : Family K A J a}
    (hu : u ∈ (bounded K A a ha s ι β ε).cell t 0)
    (hv : (bounded K A a ha s ι β ε).delta u = 0) :
    ∃ y : Chain E A J K ε t, (∀ n : Finset J, n.card ≠ t → y n = 0) ∧
      ∀ i : Option B, Model.image (data K {i} A a ha) E ε t y = u {i} := by
  let _ := alphabet E (ε+t)
  let F := frame K A a ha E s ι β hE hb ε t ht ht'
  obtain ⟨p,hp⟩ := F.sections_onto (by rw [Fintype.card_option]; omega) hu hv
  let v := fun n : {n : Finset J // n.card = t} =>
    (group B K (A → Letter E (ε+t))).symm (Finsupp.equivFunOnFinite.symm (fun w => p (n,w)))
  let y : Chain E A J K ε t := fun n => if hn : n.card = t then v ⟨n,hn⟩ else 0
  refine ⟨y,fun n hn => dite_eq_right hn,?_⟩
  intro i
  rw [← hp i]
  funext n
  let u' : Keys E A J ε t → Base K {i} := fun l => OpenRing.base K {i} (p l)
  change ordered (data K {i} A a ha) E (ε+t) (y n) = assemble K {i} A a ha E ε t u' n
  by_cases hn : n.card = t
  · rw [assemble_same _ _ _ _ _ _ _ _ _ hn,show y n = v ⟨n,hn⟩ from dite_eq_left hn]
    exact (coordinates_global K {i} A a ha E (ε+t) (fun w => p (⟨n,hn⟩,w))).symm
  · rw [assemble_other _ _ _ _ _ _ _ _ _ hn,show y n = 0 from dite_eq_right hn,map_zero]

/-- In the last nonempty degree the next layer is zero. In all lower
degrees recover the primitive from actual global sections, and then
project once to the original height. -/
theorem return_to_words (hE : Valid E) (hj : Fintype.card J = Fintype.card B)
    {D : Arrows E K J} (hc : Correct E a s ι D)
    {ε k h : ℕ} (hε : ε ≤ 1) (hk : k < Fintype.card B)
    {x : Chain E A J K ε (k+1)} (hx : Level E ε h (k+1) x)
    (hr : (bounded K A a ha s ι β ε).grid.RowBoundary (k+1)
      (evaluate K A a ha E ε (k+1) x)) :
    ∃ y, Level E ε h (k+2) y ∧ boundary E D β ε (k+1) y = x := by
  obtain ⟨u,hu,hv,hd⟩ := hr
  have hb : 1 ≤ Fintype.card B := by omega
  let P := data K {none} A a ha
  have hinj : Function.Injective (ordered P E (ε+(k+1))) :=
    ordered_injective E P ha hE hb (universal K {none} A a ha) (ε+k) (by omega)
  have h0 : Faces.koszul (ring K {none} A a) (columnEq P s ι β) (u {none}) =
      Model.image P E ε (k+1) x := by
    have he := congrFun hd {none}
    change (bounded K A a ha s ι β ε).horizontal u {none} = _ at he
    rw [LocalComplex.horiz,Diagram.orient,card_singleton,show (-1 : K)^(1+1) = 1 by ring,
      one_smul,singleton] at he
    exact he
  by_cases ht : k+2 ≤ Fintype.card J
  · obtain ⟨y,hy,hy'⟩ := global_sections K A a ha s ι β E hE hb
      (ε := ε) (t := k+2) (by omega) (by omega) hu hv
    apply restore E hc (by omega) hx y hy
    funext n
    apply hinj
    change Model.image P E ε (k+1) (boundary E D β ε (k+1) y) n = _
    rw [boundary_eval P E s ι D β hc _ _ (by omega),hy' none,h0]
    rfl
  · have hz := (layers K A a ha s ι β ε).width (compatible K A a ha s ι β)
      _ _ (show Fintype.card J < k+2 by omega) u hu
    rw [hz,Pi.zero_apply,map_zero] at h0
    have hx0 : x = 0 := by
      funext n
      apply hinj
      rw [Pi.zero_apply,map_zero]
      exact (congrFun h0 n).symm
    exact ⟨0,⟨fun _ _ => rfl,fun _ _ h => False.elim (h rfl)⟩,(map_zero _).trans hx0.symm⟩

theorem from_affine (hE : Valid E) (hj : Fintype.card J = Fintype.card B)
    {D : Arrows E K J} (hc : Correct E a s ι D)
    {ε k h : ℕ} (hε : ε ≤ 1) (hk : k < Fintype.card B)
    {x : Chain E A J K ε (k+1)} (hx : Level E ε h (k+1) x)
    (hz : Cycle E D β ε k x)
    (hf : (full K A a ha s ι β).grid.TotalBoundary (k+1)
      (evaluate K A a ha E ε (k+1) x)) :
    ∃ y, Level E ε h (k+2) y ∧ boundary E D β ε (k+1) y = x := by
  have hu := evaluated K A a ha s ι β E hx.1 hE (by omega)
  have hd := horizontal_cycle K A a ha s ι β E hc hz (by omega)
  have hv := closed K A a ha s ι β E _ _ x
  let L := layers K A a ha s ι β ε
  have ht := L.return_boundary (compatible K A a ha s ι β)
    (compare K A a ha s ι β ε hj) hu hd hv hf
  apply return_to_words K A a ha s ι β E hE hj hc hε hk hx
  exact Grid.edge_at (L.width (compatible K A a ha s ι β))
    (fun t i h1 h2 h3 => vertical K A a ha s ι β E hE (by omega) hj ε hε t i (by omega) h2 h3)
    ht

end Fruit.Thin.Ordered.Model.Patch
end
end

/- FiberSymbolScale -/
section
open Finset Fruit.Rank
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model

variable {A B K R T : Type} [Fintype B] [Field K]
    [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]
    [Algebra (Param B K) R] {a : B → K}

namespace Point

/-- The relations force all moments of the differences to vanish.
Separation uses only units of the base field. -/
lemma moment_zero (ha : Line.Nodes a) (x : T) (z : B → T)
    (hz : ∀ i, (x - algebraMap K T (a i)) * z i = 0)
    (hs : x * ∑ i, z i = 0) (j : B) : z j = 0 := by
  have hi (i : B) : a i • z i = x * z i := by
    have he := hz i
    rw [sub_mul,sub_eq_zero] at he
    rw [Algebra.smul_def]
    exact he.symm
  have hp (k : ℕ) (i : B) : a i ^ k • (a i • z i) = x ^ (k+1) * z i := by
    induction k with
    | zero => rw [pow_zero,one_smul,pow_one,hi]
    | succ k ih =>
      rw [pow_succ',mul_smul,ih,← mul_smul_comm,hi,← mul_assoc,pow_succ x (k+1)]
  let W : Submodule K T := ⊥
  have hm (k : ℕ) (_ : k < (univ : Finset B).card) :
      (∑ i, a i ^ k • (a i • z i)) ∈ W := by
    simp_rw [hp]
    rw [← Finset.mul_sum,pow_succ,mul_assoc,hs,mul_zero]
    exact W.zero_mem
  exact Line.cancel_unit W (ha.1 j)
    (Line.moments W a ha.2 univ (fun i => a i • z i) hm j (mem_univ j))

variable (P : Point a R) (φ ψ : R →ₐ[K] T) (c : T)
    (hv : ∀ j : Option B, φ (parameter K R j) = c * ψ (parameter K R j))
    (hx : φ P.x = ψ P.x)

include hv hx in
lemma scale_y (ha : Line.Nodes a) (j : B) : φ (P.y j) = c * ψ (P.y j) := by
  apply sub_eq_zero.mp
  refine moment_zero ha (ψ P.x) (fun i => φ (P.y i) - c * ψ (P.y i)) ?_ ?_ j
  · intro i
    have he := hv (some i)
    rw [← P.pivot,map_mul,map_mul,map_sub,map_sub,φ.commutes,ψ.commutes,hx] at he
    rw [mul_sub,mul_left_comm _ c,he,sub_self]
  · have he := hv none
    rw [← P.star,map_neg,map_neg,map_mul,map_mul,map_sum,map_sum,hx,mul_neg,
      neg_inj] at he
    rw [sum_sub_distrib,← Finset.mul_sum,mul_sub,mul_left_comm _ c,he,sub_self]

include hx in
lemma scale_constant (k : ℕ) : φ (P.atom 0 k) = ψ (P.atom 0 k) := by
  rw [atom,MvPolynomial.monomial_zero',map_one,map_one,one_mul,map_pow,map_pow,hx]

include hx in
lemma scale_pack (Q : Polynomial K) :
    φ (P.read (Line.pack 0 Q)) = ψ (P.read (Line.pack 0 Q)) := by
  induction Q using Polynomial.induction_on' with
  | add Q S hQ hS => rw [map_add,map_add,map_add,map_add,hQ,hS]
  | monomial k b =>
    rw [Line.pack_term,map_smul,read_atom,map_smul,map_smul,scale_constant P φ ψ hx]

include hv hx in
lemma scale_seed (ha : Line.Nodes a) (E : ℕ → Finset B) (t : ℕ) (e : Letter E t) :
    φ (P.seed E t e) = c ^ offset E t e * ψ (P.seed E t e) := by
  cases t with
  | zero =>
    rw [seed,aug,Line.colAug,LinearMap.comp_apply,Line.change_unit,Line.evaluate_pack,
      Line.power_zero,one_apply_eq_self,offset,pow_zero,one_mul]
    exact P.scale_pack φ ψ hx _
  | succ t =>
    rw [seed,aug,Line.free_unit,Line.power_zero,one_apply_eq_self,offset]
    cases e with
    | inl k =>
      rw [Line.generatorShift,Line.seedVector,read_atom,pow_zero,one_mul]
      exact P.scale_constant φ ψ hx _
    | inr i =>
      rw [Line.generatorShift,Line.seedVector,read_atom,pow_one,
        ← zero_add (Line.inc i.val),atom_inc,map_mul,map_mul,
        P.scale_y φ ψ c hv hx ha,P.scale_constant φ ψ hx,mul_assoc]

end Point

variable (φ ψ : R →ₐ[K] T) (c : T)
    (hv : ∀ j : Option B, φ (parameter K R j) = c * ψ (parameter K R j))

include hv in
omit [Fintype B] in
lemma scale_parameter (u : Line.Mon B) :
    φ (algebraMap (Param B K) R (MvPolynomial.monomial u 1)) =
      c ^ u.degree * ψ (algebraMap (Param B K) R (MvPolynomial.monomial u 1)) := by
  induction hd : u.degree generalizing u with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff _).mp hd,MvPolynomial.monomial_zero',
      map_one,map_one,map_one,map_one,pow_zero,one_mul]
  | succ n ih =>
    obtain ⟨v,j,rfl⟩ := Line.peel (show 0 < u.degree by omega)
    rw [map_add,Line.degree_inc] at hd
    have he : MvPolynomial.monomial (v+Line.inc j) (1 : K) =
        MvPolynomial.X j * MvPolynomial.monomial v 1 := by
      rw [MvPolynomial.X,MvPolynomial.monomial_mul_monomial,one_mul,add_comm v,Line.inc]
    have hj := hv j
    unfold parameter at hj
    rw [he,map_mul,map_mul,map_mul,hj,ih v (by omega),pow_succ']
    ring

variable [Fintype A] [IsScalarTower K (Param B K) R]

include hv in
lemma ordered_scale_unit (ha : Line.Nodes a) (P : A → Point a R)
    (E : ℕ → Finset B) (hx : ∀ i, φ (P i).x = ψ (P i).x)
    (t : ℕ) (w : A → Letter E t) (u : Line.Mon B) :
    φ (ordered P E t (Tate.unitVec K (w,u))) =
      c ^ (weight E t w + u.degree) * ψ (ordered P E t (Tate.unitVec K (w,u))) := by
  rw [ordered_unit,map_mul,map_mul,scale_parameter φ ψ c hv,map_prod,map_prod]
  simp_rw [fun i => (P i).scale_seed φ ψ c hv (hx i) ha E t (w i)]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,weight,pow_add]
  ring

end Fruit.Thin.Ordered.Model
end

open Finset Fruit.Rank
noncomputable section
namespace Fruit.Thin.Ordered.Model

theorem ordered_scale {A B K R T : Type} [Fintype A] [Fintype B] [Field K]
    [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]
    [Algebra (Param B K) R] [IsScalarTower K (Param B K) R]
    {a : B → K} (ha : Line.Nodes a) (P : A → Point a R)
    (E : ℕ → Finset B) (φ ψ : R →ₐ[K] T) (c : T)
    (hv : ∀ j : Option B, φ (parameter K R j) = c * ψ (parameter K R j))
    (hx : ∀ i, φ (P i).x = ψ (P i).x)
    (t h : ℕ) (z : Dict E A K t) (hz : Pure (weight E t) h z) :
    φ (ordered P E t z) = c^h * ψ (ordered P E t z) := by
  have he : z = ∑ i ∈ z.support, Finsupp.single i (z i) := (Finsupp.sum_single z).symm
  rw [he,map_sum,map_sum,map_sum,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨w,u⟩ := i
  have hd : weight E t w + u.degree = h := hz _ (Finsupp.mem_support_iff.mp hi)
  have eq : Finsupp.single (w,u) (z (w,u)) = z (w,u) • Tate.unitVec K (w,u) := by
    rw [Tate.unitVec,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [eq,map_smul,map_smul,map_smul,ordered_scale_unit φ ψ c hv ha P E hx,
    hd,mul_smul_comm]

end Fruit.Thin.Ordered.Model
end
end

/- ThinOrderedBridge -/
section
open Finset Fruit.Rank
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model.Bridge

open GardenMap

variable {B J : Type} [Fintype B] [LinearOrder (Option B)] [Fintype J] [LinearOrder J]
    (K : Type) [Field K] (A : Type) [Fintype A] [LinearOrder A]
    (a : B → K) (ha : Line.Nodes a) (s : B → Kˣ) (ι : J ↪ Option B) (β : J → Kˣ)

lemma horizontal : (OpenRing.ambient K A).Compatible (roots K A a) :=
  roots_compatible K A a

lemma vertical : (OpenRing.ambient K A (I := Option B)).Compatible (raw A a s ι β) :=
  raw_compatible A a s ι β

def upstairs : Scale.Grading (OpenRing.ambient K A (I := Option B)) where
  F M := Scale.poly K A M
  natural h n x := Scale.select_coefficient K A _ h n x

def downstairs : Scale.Grading (Patch.rings K A a ha) where
  F M := Scale.quotient K A a M
  natural h n x := Scale.select_transition K A a ha _ h n x

abbrev forward := (Mixed.interchange (horizontal K A a) (vertical K A a s ι β)).link

abbrev backward := (Mixed.interchange (vertical K A a s ι β) (horizontal K A a)).link

abbrev left := ((from_roots K A a ha s ι β).arrow (horizontal K A a) (vertical K A a s ι β)
  (Patch.compatible K A a ha s ι β)).link

abbrev right (hr : Fintype.card J ≤ Fintype.card A) :=
  ((from_columns K A a s ι β ha hr).arrow (vertical K A a s ι β) (horizontal K A a)
    (form_compatible_base K A a (root K A a s ι β))).link

abbrev project (h : ℕ) := ((upstairs (B := B) K A).mixed
  (horizontal K A a) (vertical K A a s ι β)
  (fun M => Scale.pure_root K A a M) (fun M => Scale.pure_raw K A a s ι β M) h).link

abbrev part (h : ℕ) := ((downstairs K A a ha).cube (Patch.compatible K A a ha s ι β)
  (fun M => Scale.quotient_column K A a ha s ι β M) h).link

abbrev Family (K A B J : Type) [Field K] [LinearOrder (Option B)] [Fintype B] :=
  ∀ M : Finset (Option B), Mixed.Box A J (OpenRing.Ambient K A M)

lemma inverse (x : Family K A B J) :
    (backward K A a s ι β).f ((forward K A a s ι β).f x) = x :=
  funext fun M => Mixed.turn_twice (x M)

lemma commute (h : ℕ) (x : Family K A B J) :
    (left K A a ha s ι β).f ((project K A a s ι β h).f x) =
      (part K A a ha s ι β h).f ((left K A a ha s ι β).f x) := by
  funext M p
  change source K A a M
      (Scale.select (Scale.poly K A M) ((h : ℤ) - (∅ : Finset A).card) (x M ∅ p)) =
    Scale.select (Scale.quotient K A a M) h (source K A a M (x M ∅ p))
  rw [card_empty,Nat.cast_zero,sub_zero,Scale.select_source]

lemma projected_height (hr : Fintype.card J ≤ Fintype.card A) (h : ℕ)
    (x : ℕ → Family K A B J) :
    RootSheet.Height h ((right K A a ha s ι β hr).send
      ((forward K A a s ι β).send ((project K A a s ι β h).send x))) := by
  intro i M n
  let Q := ValuesRing K A a s ι β
  let v := Scale.select (Scale.poly K A M) ((h : ℤ) - n.card) (x i M n ∅)
  change OpenRing.part Q M ((h : ℤ) - n.card)
    (target K A a s ι β M ((-1)^(n.card * (∅ : Finset J).card) * v)) =
      target K A a s ι β M ((-1)^(n.card * (∅ : Finset J).card) * v)
  rw [card_empty,Nat.mul_zero,pow_zero,one_mul]
  unfold v
  rw [← Scale.select_target]
  exact OpenRing.part_twice Q _ _

lemma select_words (E : ℕ → Finset B) (M : Finset (Option B))
    (t h : ℕ) (z : Dict E A K t) (hz : Pure (weight E t) h z) :
    Scale.select (Scale.quotient K A a M) h (ordered (Patch.data K M A a ha) E t z) =
      ordered (Patch.data K M A a ha) E t z := by
  apply Scale.select_fixed
  rw [Scale.Pure,← Scale.shift_pow]
  refine ordered_scale ha _ E _ _ _ (Scale.quotient_var K A a M) ?_ t h z hz
  intro i
  have he := Scale.quotient_x K A a ha M i
  rw [Scale.Pure,Scale.shift_zero,one_mul] at he
  exact he

lemma selected (E : ℕ → Finset B) {ε t h : ℕ} {x : Chain E A J K ε t}
    (hx : Level E ε h t x) :
    (part K A a ha s ι β h).send (Grid.startAt (Patch.evaluate K A a ha E ε t x)) =
      Grid.startAt (Patch.evaluate K A a ha E ε t x) := by
  funext i
  cases i with
  | zero =>
    funext M n
    change Scale.select (Scale.quotient K A a M) h (Patch.evaluate K A a ha E ε t x M n) =
      Patch.evaluate K A a ha E ε t x M n
    by_cases hm : M.card = 1
    · rw [Patch.evaluate,ite_eq_left hm]
      exact select_words K A a ha E M _ _ _ (hx.2 n)
    · rw [Patch.evaluate,ite_eq_right hm,Pi.zero_apply,map_zero]
  | succ i => exact map_zero (part K A a ha s ι β h).f

theorem affine_boundary (hr : Fintype.card J ≤ Fintype.card A)
    (hb : Fintype.card J = Fintype.card B) (E : ℕ → Finset B)
    {ε t h : ℕ} (hh : h ≤ Fintype.card A - Fintype.card J)
    {x : Chain E A J K ε (t+1)} (hx : Level E ε h (t+1) x)
    (hm : Patch.evaluate K A a ha E ε (t+1) x ∈ (Patch.full K A a ha s ι β).cell (t+1) 0)
    (hd : (Patch.full K A a ha s ι β).horizontal (Patch.evaluate K A a ha E ε (t+1) x) = 0)
    (he : (Patch.full K A a ha s ι β).delta (Patch.evaluate K A a ha E ε (t+1) x) = 0) :
    (Patch.full K A a ha s ι β).grid.TotalBoundary (t+1) (Patch.evaluate K A a ha E ε (t+1) x) := by
  let F := left K A a ha s ι β
  let G := right K A a ha s ι β hr
  let U := forward K A a s ι β
  let V := backward K A a s ι β
  let P := project K A a s ι β h
  let Q := part K A a ha s ι β h
  have hl : F.Local := (from_roots K A a ha s ι β).local_link _ _ _
  have hg : G.Local := (from_columns K A a s ι β ha hr).local_link _ _ _
  apply Grid.Filled.boundary
  apply F.projected P Q hl (commute K A a ha s ι β h)
    (Grid.start_on hm) (Grid.start_cycle hd he) (selected K A a ha s ι β E hx)
  intro y hy hy'
  apply Link.zigzag G U V (inverse K A a s ι β) hg (P.send_on hy) (P.send_cycle hy')
  exact RootSheet.finish a ha (node a ∘ ι) (values A s ι β) (node_inj a ι ha) hb hr hh _
    (G.send_on (U.send_on (P.send_on hy))) (projected_height K A a ha s ι β hr h y)
    (G.send_cycle (U.send_cycle (P.send_cycle hy')))

end Fruit.Thin.Ordered.Model.Bridge
end
end

/- ThinOrderedExact -/
section
open Finset Fruit.Rank
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model

/-- Positive exactness of the ordered symbol complex for every retained
set of columns. The two auxiliary orders are internal to the proof. -/
theorem deleted_exact {A B J K : Type} [Fintype A] [Fintype B] [Fintype J]
    [LinearOrder J] [Field K] (E : ℕ → Finset B) (hE : Valid E)
    (a : B → K) (ha : Line.Nodes a) (s : B → Kˣ) (ι : J ↪ Option B)
    (β : J → Kˣ) (D : Arrows E K J) (hc : Correct E a s ι D)
    (hj : Fintype.card J = Fintype.card B) (hr : Fintype.card B ≤ Fintype.card A)
    {ε h : ℕ} (hε : ε ≤ 1) (hh : h ≤ Fintype.card A - Fintype.card B) :
    Exact E D β A ε h := by
  letI := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  letI := LinearOrder.lift' (Fintype.equivFin (Option B))
    (Fintype.equivFin (Option B)).injective
  intro k hk x hx hz
  apply Patch.from_affine K A a ha s ι β E hE hj hc hε hk hx hz
  apply Bridge.affine_boundary K A a ha s ι β (hj.le.trans hr) hj E (by omega) hx
  · have hm := Patch.evaluated K A a ha s ι β E hx.1 hE (by omega)
    exact ⟨hm.1,fun M => ⟨(hm.2 M).1,fun _ => Submodule.mem_top⟩⟩
  · exact Patch.horizontal_cycle K A a ha s ι β E hc hz (by omega)
  · exact Patch.closed K A a ha s ι β E _ _ x

end Fruit.Thin.Ordered.Model
end
end
