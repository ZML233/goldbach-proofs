import Conjectures.Goldbach.DswStepPerturbedSawinSum.Comparison
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Garden
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Symbols

/- ThinOrderedOpen -/
section
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.OpenRing

open Numerator Diagram

variable {I : Type} [LinearOrder I] [Fintype I] (K : Type) [CommRing K]

abbrev Chart (M : Finset I) := Localization.Away (den K M)

def base (M : Finset I) := algebraMap (MvPolynomial I K) (Chart K M)

def restrict {M N : Finset I} (h : M ⊆ N) : Chart K M →ₐ[MvPolynomial I K] Chart K N :=
  IsLocalization.Away.liftAlgHom (den K M)
    (f := Algebra.ofId (MvPolynomial I K) (Chart K N))
    (IsLocalization.Away.isUnit_of_dvd (den K N)
      (show den K M ∣ den K N from Finset.prod_dvd_prod_of_subset M N _ h))

lemma base_injective (M : Finset I) : Function.Injective (base K M) := by
  intro x y he
  obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq (den K M) he
  exact cancel K M n hn

lemma along {M N : Finset I} (h : M ⊆ N) (z : MvPolynomial I K) :
    restrict K h (base K M z) = base K N z :=
  (restrict K h).commutes z

lemma restrict_unique {M N : Finset I}
    (f g : Chart K M →ₐ[MvPolynomial I K] Chart K N) : f = g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (den K M))
  exact RingHom.ext fun z => (f.commutes z).trans (g.commutes z).symm

lemma restrict_comp {M N L : Finset I} (h : M ⊆ N) (k : N ⊆ L) (x : Chart K M) :
    restrict K k (restrict K h x) = restrict K (h.trans k) x :=
  DFunLike.congr_fun (restrict_unique K ((restrict K k).comp (restrict K h))
    (restrict K (h.trans k))) x

lemma restrict_inj {M N : Finset I} (h : M ⊆ N) :
    Function.Injective (restrict K h) := by
  intro x y he
  obtain ⟨n,z,hz⟩ := IsLocalization.Away.surj (den K M) (x-y)
  have e : restrict K h (base K M z) = 0 := by
    unfold base
    rw [← hz,map_mul,map_sub,he,sub_self,zero_mul]
  rw [along] at e
  have hz' := base_injective K N (e.trans (map_zero (base K N)).symm)
  rw [hz',map_zero] at hz
  exact sub_eq_zero.mp (((IsLocalization.Away.algebraMap_isUnit (den K M)).pow n).mul_left_eq_zero.mp hz)

def diagram : Diagram K (Chart K (I := I)) where
  res h := ((restrict K h).restrictScalars K).toLinearMap
  ident M x := DFunLike.congr_fun
    (restrict_unique K (restrict K (Subset.refl M)) (AlgHom.id _ _)) x
  comp h k x := restrict_comp K h k x

abbrev Cochain (I K : Type) [LinearOrder I] [Fintype I] [CommRing K] :=
  Sections (Chart K (I := I))

variable {K}

def AtSize (q : ℕ) (x : Cochain I K) : Prop := ∀ M, M.card ≠ q → x M = 0

def Common (n : ℕ) (x : Cochain I K) (y : Family I K) : Prop :=
  ∀ M, restrict K (subset_univ M) (x M) * base K univ (den K (univ : Finset I)) ^ n =
    base K univ (y M)

lemma complementary (K : Type) [CommRing K] (M : Finset I) :
    den K univ = den K M * den K (univ \ M) :=
  by rw [mul_comm]; exact (Finset.prod_sdiff (f := fun i => (X i : MvPolynomial I K))
    (subset_univ M)).symm

lemma common_at {M : Finset I} {n : ℕ} {z : Chart K M} {p : MvPolynomial I K}
    (hp : z * base K M (den K M)^n = base K M p) :
    restrict K (subset_univ M) z * base K univ (den K (univ : Finset I)) ^ n =
      base K univ (den K (univ \ M)^n * p) := by
  have h := congrArg (restrict K (subset_univ M)) hp
  rw [map_mul,map_pow,along,along] at h
  have hc := congrArg (base K (univ : Finset I)) (complementary K M)
  rw [hc,map_mul,mul_pow,← mul_assoc,h,map_mul,map_pow,mul_comm]

lemma common_exists {q : ℕ} {x : Cochain I K} (hx : AtSize q x) :
    ∃ n y, Common n x y ∧ Valid n q y := by
  choose d a ha using fun M => IsLocalization.Away.surj (den K M) (x M)
  let n := ∑ M, d M
  have hn (M : Finset I) : d M ≤ n := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ M)
  let p := fun M => a M * den K M^(n-d M)
  let y := fun M => den K (univ \ M)^n * p M
  have hy : Common n x y := by
    intro M
    apply common_at (p := p M)
    change x M * algebraMap (MvPolynomial I K) (Chart K M) (den K M)^n =
      algebraMap (MvPolynomial I K) (Chart K M) (a M * den K M^(n-d M))
    rw [map_mul,map_pow,← ha M,mul_assoc,← pow_add,Nat.add_sub_of_le (hn M)]
  refine ⟨n,y,hy,?_,fun M => dvd_mul_right _ _⟩
  intro M hm
  apply base_injective K univ
  rw [← hy M,hx M hm,map_zero,zero_mul,map_zero]

lemma rebuild {n q : ℕ} {y : Family I K} (hy : Valid n q y) :
    ∃ x : Cochain I K, Common n x y ∧ AtSize q x := by
  have hs (M : Finset I) : ∃ z : Chart K M,
      restrict K (subset_univ M) z * base K univ (den K (univ : Finset I)) ^ n =
        base K univ (y M) := by
    obtain ⟨p,hp⟩ := hy.2 M
    have hu : IsUnit (base K M (den K M)^n) :=
      (IsLocalization.Away.algebraMap_isUnit _).pow n
    obtain ⟨z,hz⟩ := (IsUnit.isUnit_iff_mulRight_bijective.mp hu).2 (base K M p)
    rw [hp]
    exact ⟨z,common_at hz⟩
  choose x hx using hs
  refine ⟨x,hx,?_⟩
  intro M hm
  have he := hx M
  rw [hy.1 M hm,map_zero] at he
  apply restrict_inj K (subset_univ M)
  rw [map_zero]
  have hu : IsUnit (base K univ (den K (univ : Finset I))^n) :=
    (IsLocalization.Away.algebraMap_isUnit _).pow n
  exact hu.mul_left_eq_zero.mp he

lemma common_delta {n : ℕ} {x : Cochain I K} {y : Family I K} (h : Common n x y) :
    Common n ((diagram K).delta x) (Faces.cech K y) := by
  intro M
  rw [Diagram.delta_apply,map_sum,Finset.sum_mul,Faces.cech,LinearMap.sum_apply,
    Finset.sum_apply,map_sum]
  refine Finset.sum_subset_zero_on_sdiff (subset_univ M) ?_ ?_
  · intro i hi
    rw [Faces.create_at,ite_eq_right (mem_sdiff.mp hi).2,map_zero]
  · intro i hi
    rw [Faces.create_at,ite_eq_left hi]
    let f := (restrict K (subset_univ M)).restrictScalars K
    let g := IsScalarTower.toAlgHom K (MvPolynomial I K) (Chart K (univ : Finset I))
    change f (Faces.sign K i M • restrict K (erase_subset i M) (x (M.erase i))) * _ =
      g (Faces.sign K i M • y (M.erase i))
    rw [map_smul,map_smul,smul_mul_assoc]
    exact congrArg (fun c => Faces.sign K i M • c)
      ((congrArg (fun c => c * base K univ (den K (univ : Finset I))^n)
        (restrict_comp K (erase_subset i M) (subset_univ M) (x (M.erase i)))).trans (h _))

lemma unique {n : ℕ} {x z : Cochain I K} {y : Family I K}
    (hx : Common n x y) (hz : Common n z y) : x = z := by
  funext M
  apply restrict_inj K (subset_univ M)
  have hu : IsUnit (base K univ (den K (univ : Finset I))^n) :=
    (IsLocalization.Away.algebraMap_isUnit _).pow n
  exact hu.mul_left_injective ((hx M).trans (hz M).symm)

theorem acyclic {q : ℕ} (hq : q+1 < Fintype.card I)
    {x : Cochain I K} (hx : AtSize (q+1) x) (hd : (diagram K).delta x = 0) :
    ∃ z, AtSize q z ∧ (diagram K).delta z = x := by
  obtain ⟨n,y,hy,hv⟩ := common_exists hx
  have he : Faces.cech K y = 0 := by
    funext M
    apply base_injective K univ
    rw [← common_delta hy M,hd,Pi.zero_apply,map_zero,zero_mul,Pi.zero_apply,map_zero]
  obtain ⟨p,hp,hp'⟩ := Numerator.fill hv he hq
  obtain ⟨z,hz,hm⟩ := rebuild hp
  have hc := common_delta hz
  rw [hp'] at hc
  exact ⟨z,hm,unique hc hy⟩

theorem sections (hi : 1 < Fintype.card I) {x : Cochain I K}
    (hx : AtSize 1 x) (hd : (diagram K).delta x = 0) :
    ∃ p : MvPolynomial I K, ∀ i : I, base K {i} p = x {i} := by
  obtain ⟨z,_,hz⟩ := acyclic (q := 0) hi hx hd
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj (den K (∅ : Finset I)) (z ∅)
  have hp' : z ∅ = base K ∅ p := by simpa [den,base] using hp
  refine ⟨p,?_⟩
  intro i
  have hzero (M : Finset I) (hm : M ⊆ {i}) (he : M = ∅) :
      (diagram K).res hm (z M) = base K {i} p := by
    subst M
    rw [hp']
    exact along K hm p
  have hs : Faces.sign K i {i} = 1 := by
    have hf : ({i} : Finset I).filter (· < i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hji,hlt⟩ := mem_filter.mp hj
      exact hlt.ne (mem_singleton.mp hji)
    rw [Faces.sign,hf,card_empty,pow_zero]
  rw [← hz,Diagram.delta_apply,sum_singleton,hs,one_smul]
  exact (hzero _ (erase_subset i {i}) (by simp)).symm

end Fruit.Thin.Ordered.OpenRing
end
end

/- ThinOrderedLaurent -/
section
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.OpenRing

open Numerator

abbrev Exp (I : Type) := I → ℤ
abbrev Series (I Q : Type) [CommRing Q] := AddMonoidAlgebra Q (Exp I)

variable {I : Type} [LinearOrder I] [Fintype I] (Q : Type) [CommRing Q]

def powers : (I →₀ ℕ) →+ Exp I where
  toFun d i := d i
  map_zero' := by ext i; simp
  map_add' d e := by ext i; simp

lemma powers_inj : Function.Injective (powers (I := I)) := by
  intro d e h
  ext i
  exact Nat.cast_injective (R := ℤ) (congrFun h i)

def ordinary : MvPolynomial I Q →ₐ[Q] Series I Q :=
  AddMonoidAlgebra.mapDomainAlgHom Q Q powers

lemma ordinary_monomial (d : I →₀ ℕ) (c : Q) :
    ordinary Q (monomial d c) = AddMonoidAlgebra.single (powers d) c :=
  AddMonoidAlgebra.mapDomain_single

lemma ordinary_inj : Function.Injective (ordinary Q (I := I)) :=
  AddMonoidAlgebra.mapDomain_injective powers_inj

lemma den_pow (M : Finset I) (n : ℕ) :
    ordinary Q (den Q M)^n = AddMonoidAlgebra.single (powers (n • Numerator.mark M)) 1 := by
  rw [← map_pow,den_mark,ordinary_monomial]

lemma single_unit {G : Type} [AddCommGroup G] (e : G) :
    IsUnit (AddMonoidAlgebra.single e (1 : Q)) := by
  apply IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-e) (1 : Q))
  rw [AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul]
  rfl

def expand (M : Finset I) : Chart Q M →ₐ[Q] Series I Q :=
  IsLocalization.Away.liftAlgHom (den Q M) (f := ordinary Q)
    (by rw [← pow_one (ordinary Q (den Q M)),den_pow]; exact single_unit Q _)

lemma expand_base (M : Finset I) (p : MvPolynomial I Q) :
    expand Q M (base Q M p) = ordinary Q p := by
  rw [expand,base,IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  rfl

lemma expand_inj (M : Finset I) : Function.Injective (expand Q M) := by
  intro x y he
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj (den Q M) (x-y)
  have h : ordinary Q p = 0 := by
    rw [← expand_base Q M,base,← hp,map_mul,map_sub,he,sub_self,zero_mul]
  have hp' := ordinary_inj Q (h.trans (map_zero (ordinary Q)).symm)
  rw [hp',map_zero] at hp
  exact sub_eq_zero.mp (((IsLocalization.Away.algebraMap_isUnit (den Q M)).pow n).mul_left_eq_zero.mp hp)

lemma expand_res {M N : Finset I} (h : M ⊆ N) (x : Chart Q M) :
    expand Q N (restrict Q h x) = expand Q M x := by
  have he : (expand Q N).toRingHom.comp (restrict Q h).toRingHom =
      (expand Q M).toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (den Q M))
    apply RingHom.ext
    intro p
    change expand Q N (restrict Q h (base Q M p)) = expand Q M (base Q M p)
    rw [along,expand_base,expand_base]
  exact DFunLike.congr_fun he x

def validExp (M : Finset I) (e : Exp I) : Prop := ∀ i, i ∉ M → 0 ≤ e i

lemma ordinary_support {p : MvPolynomial I Q} (e : Exp I)
    (h : (ordinary Q p).coeff e ≠ 0) (i : I) : 0 ≤ e i := by
  by_contra hn
  apply h
  rw [p.as_sum,map_sum,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun d _ => by
    have he : powers d ≠ e := by
      intro he
      apply hn
      rw [← he]
      exact Int.natCast_nonneg _
    rw [ordinary_monomial,AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne he.symm]

lemma support {M : Finset I} (x : Chart Q M) (e : Exp I)
    (h : (expand Q M x).coeff e ≠ 0) : validExp M e := by
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj (den Q M) x
  have he := congrArg (expand Q M) hp
  change expand Q M (x * base Q M (den Q M)^n) = expand Q M (base Q M p) at he
  rw [map_mul,map_pow,expand_base,den_pow,expand_base] at he
  have hne : (ordinary Q p).coeff (e + powers (n • Numerator.mark M)) ≠ 0 := by
    rw [← he,AddMonoidAlgebra.coeff_mul_single_add,mul_one]
    exact h
  intro i hi
  have hn := ordinary_support Q _ hne i
  change 0 ≤ e i + ((n • Numerator.mark M) i : ℤ) at hn
  simpa only [Finsupp.smul_apply,nsmul_eq_mul,mark_apply,ite_eq_right hi,mul_zero,
    Nat.cast_zero,add_zero] using hn

lemma shift {M : Finset I} {e : Exp I} (he : validExp M e) :
    ∃ n : ℕ, ∃ d : I →₀ ℕ, powers d = e + powers (n • Numerator.mark M) := by
  let n := univ.sup fun i => (-e i).toNat
  let z := e + powers (n • Numerator.mark M)
  have hz (i : I) : 0 ≤ z i := by
    change 0 ≤ e i + ((n • Numerator.mark M) i : ℤ)
    rw [Finsupp.smul_apply,nsmul_eq_mul,mark_apply]
    by_cases hi : i ∈ M
    · have hn : (-e i).toNat ≤ n := le_sup (f := fun j => (-e j).toNat) (mem_univ i)
      rw [ite_eq_left hi,mul_one,Nat.cast_id]
      omega
    · rw [ite_eq_right hi,mul_zero,Nat.cast_zero,add_zero]
      exact he _ hi
  let d := Finsupp.equivFunOnFinite.symm (fun i => (z i).toNat)
  refine ⟨n,d,?_⟩
  funext i
  exact Int.toNat_of_nonneg (hz i)

lemma contains {M : Finset I} {e : Exp I} (he : validExp M e) (c : Q) :
    ∃ x : Chart Q M, expand Q M x = AddMonoidAlgebra.single e c := by
  obtain ⟨n,d,hd⟩ := shift he
  have hu : IsUnit (base Q M (den Q M)^n) :=
    (IsLocalization.Away.algebraMap_isUnit _).pow n
  obtain ⟨x,hx⟩ := (IsUnit.isUnit_iff_mulRight_bijective.mp hu).2
    (base Q M (monomial d c))
  refine ⟨x,?_⟩
  apply (hu.map (expand Q M)).mul_left_injective
  change x * base Q M (den Q M)^n = base Q M (monomial d c) at hx
  change expand Q M x * expand Q M (base Q M (den Q M)^n) =
    AddMonoidAlgebra.single e c * expand Q M (base Q M (den Q M)^n)
  rw [← map_mul,hx,expand_base,ordinary_monomial,map_pow,expand_base,den_pow,
    AddMonoidAlgebra.single_mul_single,hd,mul_one]

def term (M : Finset I) (e : Exp I) : Chart Q M →ₗ[Q] Q := by
  refine ⟨⟨fun x => (expand Q M x).coeff e,?_⟩,?_⟩
  · intro x y
    rw [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  · intro c x
    exact congrArg (fun z : Series I Q => z.coeff e) ((expand Q M).toLinearMap.map_smul c x)

lemma term_res {M N : Finset I} (h : M ⊆ N) (e : Exp I) (x : Chart Q M) :
    term Q N e (restrict Q h x) = term Q M e x := by
  change (expand Q N (restrict Q h x)).coeff e = _
  rw [expand_res]
  rfl

lemma term_ext {M : Finset I} {x y : Chart Q M} (h : ∀ e, term Q M e x = term Q M e y) :
    x = y := expand_inj Q M (AddMonoidAlgebra.coeff_injective (Finsupp.ext h))

def unitTerm (M : Finset I) (e : Exp I) : Chart Q M :=
  if h : validExp M e then (contains Q h 1).choose else 0

lemma term_unit {M : Finset I} {e : Exp I} (he : validExp M e) (z : Exp I) :
    term Q M z (unitTerm Q M e) = if e = z then 1 else 0 := by
  change (expand Q M (unitTerm Q M e)).coeff z = _
  rw [unitTerm,dite_eq_left he,(contains Q he 1).choose_spec,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

def indices {M : Finset I} (x : Chart Q M) := (expand Q M x).coeff.support

lemma mem_indices {M : Finset I} {x : Chart Q M} {e : Exp I} :
    e ∈ indices Q x ↔ term Q M e x ≠ 0 := Finsupp.mem_support_iff

lemma as_terms {M : Finset I} (x : Chart Q M) :
    x = ∑ e ∈ indices Q x, term Q M e x • unitTerm Q M e := by
  apply term_ext Q
  intro z
  rw [map_sum]
  by_cases hz : z ∈ indices Q x
  · rw [Finset.sum_eq_single_of_mem z hz,map_smul,
      term_unit Q (support Q x z ((mem_indices Q).mp hz)),ite_eq_left rfl,smul_eq_mul,mul_one]
    intro e he hne
    rw [map_smul,term_unit Q (support Q x e ((mem_indices Q).mp he)),
      ite_eq_right hne,smul_zero]
  · rw [not_ne_iff.mp (mt (mem_indices Q).mpr hz)]
    symm
    apply Finset.sum_eq_zero
    intro e he
    rw [map_smul,term_unit Q (support Q x e ((mem_indices Q).mp he)),
      ite_eq_right (show e ≠ z from fun h => hz (h ▸ he)),smul_zero]

/-- Laurent monomials are a free basis even after an arbitrary coefficient
quotient. No condition on the characteristic is needed. -/
theorem free_chart (M : Finset I) : Module.Free Q (Chart Q M) := by
  let b := fun e : {e : Exp I // validExp M e} => unitTerm Q M e.val
  have hi : LinearIndependent Q b := by
    rw [linearIndependent_iff']
    intro s g h i hi
    have hh := congrArg (term Q M i.val) h
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hi] at hh
    · rw [map_smul,show b i = unitTerm Q M i.val from rfl,
        term_unit Q i.property,ite_eq_left rfl,smul_eq_mul,mul_one] at hh
      exact hh
    · intro j _ hji
      rw [map_smul,show b j = unitTerm Q M j.val from rfl,term_unit Q j.property,
        ite_eq_right (fun he => hji (Subtype.ext he)),smul_zero]
  apply Module.Free.of_basis (Module.Basis.mk hi ?_)
  intro x _
  rw [as_terms Q x]
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨⟨e,support Q x e ((mem_indices Q).mp he)⟩,rfl⟩

end Fruit.Thin.Ordered.OpenRing
end
end

/- ThinOrderedScale -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Scale

open AddMonoidAlgebra

abbrev Series (R : Type) [CommRing R] := AddMonoidAlgebra R ℤ

variable {K R S : Type} [CommRing K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

abbrev constant (K R : Type) [CommRing K] [CommRing R] [Algebra K R] :
    R →ₐ[K] Series R := AddMonoidAlgebra.singleZeroAlgHom

def shift (R : Type) [CommRing R] (n : ℤ) : Series R := single n 1

lemma shift_zero : shift R 0 = 1 := rfl

lemma shift_add (m n : ℤ) : shift R (m+n) = shift R m * shift R n := by
  rw [shift,shift,shift,single_mul_single,one_mul]

lemma shift_unit (n : ℤ) : IsUnit (shift R n) := by
  apply IsUnit.of_mul_eq_one (shift R (-n))
  rw [← shift_add,add_neg_cancel,shift_zero]

lemma shift_pow (n : ℕ) : shift R 1 ^ n = shift R n := by
  induction n with
  | zero => rw [pow_zero,Nat.cast_zero,shift_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,shift_add]

lemma shift_const (n : ℤ) (x : R) :
    shift R n * constant K R x = single n x := by
  change single n (1 : R) * single 0 x = _
  rw [single_mul_single,add_zero,one_mul]

variable (F : R →ₐ[K] Series R) (G : S →ₐ[K] Series S)

def Pure (F : R →ₐ[K] Series R) (n : ℤ) (x : R) : Prop :=
  F x = shift R n * constant K R x

lemma pure_base (c : K) : Pure F 0 (algebraMap K R c) := by
  rw [Pure,shift_zero,one_mul,F.commutes,(constant K R).commutes]

lemma Pure.add {F : R →ₐ[K] Series R} {n : ℤ} {x y : R}
    (hx : Pure F n x) (hy : Pure F n y) : Pure F n (x+y) := by
  rw [Pure,map_add,map_add,mul_add,hx,hy]

lemma Pure.sub {F : R →ₐ[K] Series R} {n : ℤ} {x y : R}
    (hx : Pure F n x) (hy : Pure F n y) : Pure F n (x-y) := by
  rw [Pure,map_sub,map_sub,mul_sub,hx,hy]

lemma Pure.mul {F : R →ₐ[K] Series R} {m n : ℤ} {x y : R}
    (hx : Pure F m x) (hy : Pure F n y) : Pure F (m+n) (x*y) := by
  rw [Pure,map_mul,map_mul,shift_add,hx,hy]
  ring

lemma pure_sum {L : Type} (s : Finset L) (x : L → R) (n : ℤ)
    (h : ∀ i ∈ s, Pure F n (x i)) : Pure F n (∑ i ∈ s, x i) := by
  rw [Pure,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl h

lemma pure_prod {L : Type} (s : Finset L) (x : L → R) (n : L → ℤ)
    (h : ∀ i ∈ s, Pure F (n i) (x i)) :
    Pure F (∑ i ∈ s, n i) (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,Pure,shift_zero,map_one,map_one,one_mul]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self _ _)).mul (ih (fun j hj => h _ (mem_insert_of_mem hj)))

def select (n : ℤ) : Module.End K R := by
  refine ⟨⟨fun x => (F x).coeff n,?_⟩,?_⟩
  · intro x y
    rw [map_add,coeff_add,Finsupp.add_apply]
  · intro c x
    change (F (c • x)).coeff n = c • (F x).coeff n
    rw [map_smul,coeff_smul,Finsupp.smul_apply]

lemma select_at (n : ℤ) (x : R) : select F n x = (F x).coeff n := rfl

lemma select_pure {m : ℤ} {x : R} (hx : Pure F m x) (n : ℤ) :
    select F n x = if m = n then x else 0 := by
  rw [select_at,hx,shift_const,coeff_single,Finsupp.single_apply]

lemma select_fixed {n : ℤ} {x : R} (hx : Pure F n x) : select F n x = x :=
  (select_pure F hx n).trans (ite_eq_left rfl)

lemma select_mul {x : R} {d : ℤ} (hx : Pure F d x) (n : ℤ) (y : R) :
    select F n (x*y) = x * select F (n-d) y := by
  rw [select_at,select_at,map_mul,hx,shift_const]
  have e : d + (n-d) = n := by omega
  exact (congrArg ((single d x * F y).coeff : ℤ → R) e.symm).trans
    (coeff_single_mul_add (F y) x d (n-d))

def Respects (φ : R →+* S) : Prop :=
  ∀ x, G (φ x) = mapRingHom ℤ φ (F x)

lemma select_map {φ : R →+* S} (h : Respects F G φ) (n : ℤ) (x : R) :
    select G n (φ x) = φ (select F n x) := by
  rw [select_at,select_at,h,coeff_mapRingHom]

lemma map_pure {φ : R →+* S} (h : Respects F G φ)
    {n : ℤ} {x : R} (hx : Pure F n x) : Pure G n (φ x) := by
  rw [Pure,h,hx,shift_const,shift_const,mapRingHom_single]

lemma map_eq {φ : R →+* S} {n : ℤ} {x : R}
    (hx : Pure F n x) (hy : Pure G n (φ x)) :
    G (φ x) = mapRingHom ℤ φ (F x) := by
  rw [hx,hy,shift_const,shift_const,mapRingHom_single]

end Fruit.Thin.Ordered.Scale
end

open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Scale

open Garden AddMonoidAlgebra

variable {I : Type} (Q : Type) [CommRing Q] (M : Finset I)

lemma twist_units :
    IsUnit (∏ i ∈ M, shift (Face Q M) 1 * constant Q (Face Q M) (varOn Q M i)) := by
  rw [Finset.prod_mul_distrib,Finset.prod_const,← map_prod]
  exact ((shift_unit _).pow _).mul ((var_unit Q M).map _)

def chart : Face Q M →ₐ[Q] Series (Face Q M) where
  toRingHom := fromFace (algebraMap Q (Series (Face Q M)))
    (fun i => shift (Face Q M) 1 * constant Q (Face Q M) (varOn Q M i)) (twist_units Q M)
  commutes' c := from_base _ _ _ _

lemma chart_var (i : I) : Pure (chart Q M) 1 (varOn Q M i) :=
  from_var (algebraMap Q (Series (Face Q M)))
    (fun j => shift (Face Q M) 1 * constant Q (Face Q M) (varOn Q M j)) (twist_units Q M) i

end Fruit.Thin.Ordered.Scale
end
end

/- ThinOrderedWeight -/
section
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.OpenRing

open Numerator

variable {I : Type} [LinearOrder I] [Fintype I] (Q : Type) [CommRing Q]
    {M : Finset I}

def weight (e : Exp I) : ℤ := ∑ i, e i

lemma weight_add (u v : Exp I) : weight (u+v) = weight u + weight v :=
  Finset.sum_add_distrib

private lemma cancel_weight {R : Type} [CommRing R] [Algebra Q R]
    (F : R →ₐ[Q] Scale.Series R) {m n : ℤ} {x y : R}
    (hu : IsUnit y) (hy : Scale.Pure F n y) (hxy : Scale.Pure F (m+n) (x*y)) :
    Scale.Pure F m x := by
  apply (hu.map F).mul_left_injective
  change F x * F y = Scale.shift R m * Scale.constant Q R x * F y
  rw [← map_mul,hxy,Scale.shift_add,map_mul,hy]
  ring

lemma weight_monomial (M : Finset I) (d : I →₀ ℕ) :
    Scale.Pure (Scale.chart Q M) (weight (powers d))
      (base Q M (monomial d 1)) := by
  have hs : weight (powers d) = ∑ i ∈ d.support, (d i : ℤ) := by
    symm
    exact Finset.sum_subset (subset_univ _) fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi,Nat.cast_zero]
  rw [hs,← MvPolynomial.prod_X_pow_eq_monomial,map_prod]
  apply Scale.pure_prod
  intro i _
  rw [map_pow]
  change Scale.Pure (Scale.chart Q M) (d i : ℤ) (Garden.varOn Q M i ^ d i)
  rw [Scale.Pure,map_pow,Scale.chart_var,mul_pow,Scale.shift_pow,map_pow]

lemma weight_unit {e : Exp I} (he : validExp M e) :
    Scale.Pure (Scale.chart Q M) (weight e) (unitTerm Q M e) := by
  obtain ⟨n,d,hd⟩ := shift he
  let u := base Q M (den Q M)^n
  have hu : IsUnit u := (IsLocalization.Away.algebraMap_isUnit _).pow n
  have hw : Scale.Pure (Scale.chart Q M) (weight (powers (n • Numerator.mark M))) u := by
    rw [show u = base Q M (den Q M ^ n) from (map_pow _ _ _).symm,den_mark]
    exact weight_monomial Q M _
  apply cancel_weight Q _ hu hw
  have hz : unitTerm Q M e * u = base Q M (monomial d 1) := by
    apply expand_inj Q M
    unfold u
    rw [map_mul,map_pow,expand_base,expand_base,den_pow,ordinary_monomial,hd,unitTerm,
      dite_eq_left he,(contains Q he 1).choose_spec,AddMonoidAlgebra.single_mul_single,one_mul]
  rw [hz,← weight_add,← hd]
  exact weight_monomial Q M d

def part (M : Finset I) (n : ℤ) : Module.End Q (Chart Q M) :=
  Scale.select (Scale.chart Q M) n

lemma part_unit {e : Exp I} (he : validExp M e) (n : ℤ) :
    part Q M n (unitTerm Q M e) = if weight e = n then unitTerm Q M e else 0 :=
  Scale.select_pure _ (weight_unit Q he) n

lemma term_part (n : ℤ) (x : Chart Q M) (e : Exp I) :
    term Q M e (part Q M n x) = if weight e = n then term Q M e x else 0 := by
  rw [as_terms Q x,map_sum,map_sum,map_sum]
  by_cases he : weight e = n
  · rw [ite_eq_left he]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hv := support Q x z ((mem_indices Q).mp hz)
    rw [map_smul,part_unit Q hv]
    by_cases h : z = e
    · subst z
      rw [ite_eq_left he]
    · split
      · rfl
      · rw [smul_zero,map_zero,map_smul,term_unit Q hv,ite_eq_right h,smul_zero]
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun z hz => ?_
    have hv := support Q x z ((mem_indices Q).mp hz)
    rw [map_smul,part_unit Q hv]
    by_cases h : z = e
    · subst z
      rw [ite_eq_right he,smul_zero,map_zero]
    · split
      · rw [map_smul,term_unit Q hv,ite_eq_right h,smul_zero]
      · rw [smul_zero,map_zero]

lemma part_fixed (n : ℤ) (x : Chart Q M) :
    part Q M n x = x ↔ ∀ e, term Q M e x ≠ 0 → weight e = n := by
  constructor
  · intro h e he
    by_contra hn
    have hz := term_part Q n x e
    rw [h,ite_eq_right hn] at hz
    exact he hz
  · intro h
    apply term_ext Q
    intro e
    rw [term_part]
    by_cases he : term Q M e x = 0
    · rw [he,ite_self]
    · rw [ite_eq_left (h e he)]

lemma part_twice (n : ℤ) (x : Chart Q M) : part Q M n (part Q M n x) = part Q M n x := by
  apply (part_fixed Q _ _).mpr
  intro e he
  by_contra hn
  exact he ((term_part Q n x e).trans (ite_eq_right hn))

lemma part_res {N : Finset I} (h : M ⊆ N) (n : ℤ) (x : Chart Q M) :
    part Q N n (restrict Q h x) = restrict Q h (part Q M n x) := by
  apply term_ext Q
  intro e
  rw [term_res,term_part,term_part,term_res]

end Fruit.Thin.Ordered.OpenRing
end
end

/- ThinOrderedContract -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.OpenRing

open Faces

variable {I : Type} [Fintype I] [LinearOrder I] (Q : Type) [CommRing Q]

def view (e : Exp I) : Cochain I Q →ₗ[Q] (Finset I → Q) :=
  LinearMap.pi fun M => (term Q M e).comp (LinearMap.proj M)

lemma view_at (e : Exp I) (x : Cochain I Q) (M : Finset I) :
    view Q e x M = term Q M e (x M) := rfl

lemma view_ext {x y : Cochain I Q} (h : ∀ e, view Q e x = view Q e y) : x = y :=
  funext fun M => term_ext Q fun e => congrFun (h e) M

lemma view_delta (e : Exp I) (x : Cochain I Q) :
    view Q e ((diagram Q).delta x) = cech Q (view Q e x) := by
  funext M
  rw [view_at,Diagram.delta_apply,map_sum,cech,LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_subset_zero_on_sdiff (subset_univ M) ?_ ?_
  · intro i hi
    rw [create_at,ite_eq_right (mem_sdiff.mp hi).2]
  · intro i hi
    rw [create_at,ite_eq_left hi,map_smul,view_at]
    exact congrArg (sign Q i M • ·) (term_res Q (erase_subset i M) e (x (M.erase i)))

def bad (e : Exp I) := univ.filter fun i => e i < 0

lemma allowed_at {x : Cochain I Q} {q : ℕ} (hx : AtSize q x) (e : Exp I) :
    allowed (bad e) q (view Q e x) := by
  intro M h
  constructor
  · by_contra hm
    exact h (by rw [view_at,hx _ hm,map_zero])
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2.not_ge (support Q (x M) e h i hn)

def retract (e : Exp I) : Module.End Q (Finset I → Q) :=
  if h : ∃ i, i ∉ bad e then remove Q h.choose else 0

lemma retract_valid (e : Exp I) (x : Cochain I Q) (M : Finset I)
    (h : retract Q e (view Q e x) M ≠ 0) : validExp M e := by
  rw [retract] at h
  split at h
  next hv =>
    rw [remove_at] at h
    have hne : view Q e x (insert hv.choose M) ≠ 0 := by
      intro hz
      exact h (by rw [hz,smul_zero,ite_self])
    intro i hi
    by_cases he : i = hv.choose
    · subst i
      exact le_of_not_gt fun hlt => hv.choose_spec (mem_filter.mpr ⟨mem_univ _,hlt⟩)
    exact support Q _ e hne i (fun hm => hi ((mem_insert.mp hm).resolve_left he))
  next => exact False.elim (h rfl)

private lemma assemble {s : Finset (Exp I)} {u : Exp I → Finset I → Q}
    (hv : ∀ e M, u e M ≠ 0 → validExp M e)
    (hf : ∀ e, e ∉ s → u e = 0) :
    ∃ y : Cochain I Q, ∀ e, view Q e y = u e := by
  let y : Cochain I Q := fun M => ∑ e ∈ s, u e M • unitTerm Q M e
  have hs (M : Finset I) (e z : Exp I) :
      term Q M z (u e M • unitTerm Q M e) = if e = z then u e M else 0 := by
    by_cases he : u e M = 0
    · rw [he,zero_smul,map_zero,ite_self]
    rw [map_smul,term_unit Q (hv e M he)]
    split <;> simp
  refine ⟨y,?_⟩
  intro z
  funext M
  rw [view_at,show y M = ∑ e ∈ s, u e M • unitTerm Q M e from rfl,map_sum]
  simp only [hs,Finset.sum_ite_eq']
  by_cases h : z ∈ s
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,hf z h,Pi.zero_apply]

private lemma retract_exists (x : Cochain I Q) :
    ∃ y : Cochain I Q, ∀ e, view Q e y = retract Q e (view Q e x) := by
  let s := univ.biUnion fun M => indices Q (x M)
  apply assemble Q (s := s) (fun e M => retract_valid Q e x M)
  intro e he
  have h : view Q e x = 0 := by
    funext M
    rw [view_at,Pi.zero_apply]
    by_contra hn
    exact he (mem_biUnion.mpr ⟨M,mem_univ _,(mem_indices Q).mpr hn⟩)
  rw [h,map_zero]

def hom : Module.End Q (Cochain I Q) := by
  refine ⟨⟨fun x => (retract_exists Q x).choose,?_⟩,?_⟩
  · intro x y
    apply view_ext Q
    intro e
    rw [(retract_exists Q (x+y)).choose_spec,map_add,map_add,map_add,
      (retract_exists Q x).choose_spec,(retract_exists Q y).choose_spec]
  · intro c x
    apply view_ext Q
    intro e
    rw [(retract_exists Q (c • x)).choose_spec,map_smul,map_smul,map_smul,
      (retract_exists Q x).choose_spec]
    rfl

lemma view_hom (e : Exp I) (x : Cochain I Q) :
    view Q e (hom Q x) = retract Q e (view Q e x) :=
  (retract_exists Q x).choose_spec e

lemma hom_size {q : ℕ} {x : Cochain I Q} (hx : AtSize (q+1) x) :
    AtSize q (hom Q x) := by
  intro M hm
  apply term_ext Q
  intro e
  rw [map_zero,← view_at,view_hom,retract]
  split
  next h =>
    by_contra hn
    exact hm (((allowed_at Q hx e).remove_mem Q h.choose_spec M hn).1)
  next => rfl

def OfWeight (n : ℤ) (x : Cochain I Q) : Prop :=
  ∀ M, part Q M n (x M) = x M

lemma view_weight {n : ℤ} {x : Cochain I Q} (hx : OfWeight Q n x)
    (e : Exp I) (he : weight e ≠ n) : view Q e x = 0 := by
  funext M
  by_contra hn
  exact he ((part_fixed Q n _).mp (hx M) e hn)

lemma hom_weight {n : ℤ} {x : Cochain I Q} (hx : OfWeight Q n x) :
    OfWeight Q n (hom Q x) := by
  intro M
  apply (part_fixed Q _ _).mpr
  intro e he
  by_contra hn
  exact he (by rw [← view_at,view_hom,view_weight Q hx e hn,map_zero]; rfl)

theorem hom_zero {x : Cochain I Q} {n : ℤ} (hx : AtSize 1 x) (hw : OfWeight Q n x)
    (hn : n < 0) : hom Q x = 0 := by
  apply view_ext Q
  intro e
  rw [map_zero,view_hom]
  by_cases he : weight e = n
  · have hb : (bad e).Nonempty := by
      by_contra h
      have h0 : 0 ≤ weight e := Finset.sum_nonneg fun i hi =>
        le_of_not_gt fun hl => h ⟨i,mem_filter.mpr ⟨hi,hl⟩⟩
      exact hn.not_ge (he ▸ h0)
    rw [retract]
    split
    next h => exact (allowed_at Q hx e).remove_bottom Q h.choose_spec hb
    next => rfl
  · rw [view_weight Q hw e he,map_zero]

theorem hom_cycle {q : ℕ} {x : Cochain I Q} (hx : AtSize q x) (hq : q < Fintype.card I) :
    (diagram Q).delta (hom Q x) + hom Q ((diagram Q).delta x) = x := by
  apply view_ext Q
  intro e
  rw [map_add,view_delta,view_hom,view_hom,view_delta,retract]
  split
  next h => exact cech_homotopy Q h.choose (view Q e x)
  next h =>
    have hz : view Q e x = 0 := by
      funext M
      by_contra hn
      obtain ⟨hc,hs⟩ := allowed_at Q hx e M hn
      have he : M = univ := eq_univ_of_forall fun i => hs (Classical.byContradiction fun hi => h ⟨i,hi⟩)
      rw [he,card_univ] at hc
      omega
    rw [hz,map_zero,map_zero,zero_add]
    rfl

end Fruit.Thin.Ordered.OpenRing
end
end

/- ThinOrderedCube -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered

open FilteredRows

variable {K S T I J : Type} [CommRing K] [CommRing S] [CommRing T] [Algebra K S]
    [Algebra K T] [Fintype J] [LinearOrder J]

namespace Faces

/-- Sign and coefficient of the incoming face in the actual cube. -/
theorem koszul_at (f : J → S) (x : Cube J S) (M : Finset J) :
    koszul S f x M = ∑ i ∈ univ \ M, f i * (sign S i M * x (insert i M)) := by
  rw [koszul,LinearMap.sum_apply,Finset.sum_apply]
  symm
  refine Finset.sum_subset_zero_on_sdiff (subset_univ (univ \ M)) ?_ ?_
  · intro i hi
    have him : i ∈ M := by simpa using hi
    rw [LinearMap.smul_apply,Pi.smul_apply,remove_at,ite_eq_left him,smul_zero]
  · intro i hi
    rw [LinearMap.smul_apply,Pi.smul_apply,remove_at,ite_eq_right (mem_sdiff.mp hi).2]
    rfl

theorem koszul_map (φ : S →+* T) (f : J → S) (g : J → T)
    (hf : ∀ i, φ (f i) = g i) (x : Cube J S) :
    koszul T g (fun M => φ (x M)) = fun M => φ (koszul S f x M) := by
  funext M
  rw [koszul_at,koszul_at,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,hf,sign,sign,map_pow,map_neg,map_one]

theorem koszul_only (f : J → S) {k : ℕ} {x : Cube J S}
    (hx : Only (k+1) x) : Only k (koszul S f x) := by
  intro M hm
  rw [koszul_at]
  apply Finset.sum_eq_zero
  intro i hi
  rw [hx _ (by rw [card_insert_of_notMem (mem_sdiff.mp hi).2]; omega),mul_zero,mul_zero]

theorem koszul_keep (f : J → S) {U V : Submodule K S}
    (h : ∀ i x, x ∈ U → f i * x ∈ V)
    {x : Cube J S} (hx : ∀ M, x M ∈ U) (M : Finset J) :
    koszul S f x M ∈ V := by
  rw [koszul_at]
  apply Submodule.sum_mem
  intro i _
  rw [mul_left_comm]
  have he : sign S i M = algebraMap K S (sign K i M) := by
    rw [sign,sign,map_pow,map_neg,map_one]
  rw [he,← Algebra.smul_def]
  exact V.smul_mem _ (h i _ (hx _))

end Faces

/-- Ring maps on the intersections of a cover. -/
structure Rings (K : Type) [CommRing K] {I : Type}
    (R : Finset I → Type) [∀ M, CommRing (R M)] [∀ M, Algebra K (R M)] where
  res : ∀ {M N : Finset I}, M ⊆ N → R M →ₐ[K] R N
  ident : ∀ M x, res (Finset.Subset.refl M) x = x
  comp : ∀ {M N L : Finset I} (h : M ⊆ N) (k : N ⊆ L) x, res k (res h x) = res (h.trans k) x

namespace Rings

variable {R : Finset I → Type} [∀ M, CommRing (R M)] [∀ M, Algebra K (R M)]
    (C : Rings K R)

def cube (J : Type) : Diagram K (fun M => Cube J (R M)) where
  res h := LinearMap.pi fun s => (C.res h).toLinearMap.comp (LinearMap.proj s)
  ident M x := funext fun N => C.ident M (x N)
  comp h k x := funext fun N => C.comp h k (x N)

abbrev Factors (R : Finset I → Type) (J : Type) := ∀ M, J → R M

def Compatible (f : Factors R J) : Prop :=
  ∀ {M N : Finset I} (h : M ⊆ N) i, C.res h (f M i) = f N i

structure Layers (C : Rings K R) (f : Factors R J) where
  space : ℕ → ∀ M, Submodule K (R M)
  lower : ∀ t M i x, x ∈ space (t+1) M → f M i * x ∈ space t M
  keep : ∀ {M N : Finset I} (h : M ⊆ N) t x, x ∈ space t M → C.res h x ∈ space t N

namespace Layers

variable {C} {f : Factors R J} (U : Layers C f)

def all (C : Rings K R) (f : Factors R J) : Layers C f where
  space _ _ := ⊤
  lower _ _ _ _ _ := Submodule.mem_top
  keep _ _ _ _ := Submodule.mem_top

def part (t : ℕ) (M : Finset I) : Submodule K (Cube J (R M)) := by
  let s := {x : Cube J (R M) | Only t x ∧ ∀ N, x N ∈ U.space t M}
  refine ⟨⟨⟨s,?_⟩,?_⟩,?_⟩
  · intro x y hx hy
    exact ⟨fun N h => by rw [Pi.add_apply,hx.1 N h,hy.1 N h,add_zero],
      fun N => (U.space t M).add_mem (hx.2 N) (hy.2 N)⟩
  · exact ⟨fun _ _ => rfl,fun _ => zero_mem _⟩
  · intro a x hx
    exact ⟨fun N h => by rw [Pi.smul_apply,hx.1 N h,smul_zero],
      fun N => (U.space t M).smul_mem a (hx.2 N)⟩

lemma part_iff {t : ℕ} {M : Finset I} {x : Cube J (R M)} :
    x ∈ U.part t M ↔ Only t x ∧ ∀ N, x N ∈ U.space t M := Iff.rfl

variable (hf : C.Compatible f)

def complex (hf : C.Compatible f) : LocalComplex K (fun M => Cube J (R M)) where
  toDiagram := C.cube J
  d M := (Faces.koszul (R M) (f M)).restrictScalars K
  cells := U.part
  natural h x := Faces.koszul_map (C.res h).toRingHom _ _ (hf h) x
  restrict h t x hx := by
    refine ⟨?_,fun N => U.keep h _ _ (hx.2 N)⟩
    intro N hn
    exact (congrArg (C.res h) (hx.1 N hn)).trans (map_zero _)
  lower M t x hx :=
    ⟨Faces.koszul_only (f M) hx.1,Faces.koszul_keep (f M) (U.lower t M) hx.2⟩
  square M x := Faces.koszul_square (R M) (f M) x

variable [Fintype I] [LinearOrder I]

lemma width : (U.complex hf).grid.Width (Fintype.card J) := by
  apply LocalComplex.width
  intro M t ht x hx
  exact funext fun N => hx.1 N ((card_le_univ N).trans_lt ht).ne

def inclusion : LocalComplex.Arrow (U.complex hf) ((all C f).complex hf) where
  f _ := LinearMap.id
  natural _ _ := rfl
  keep _ _ _ h := ⟨h.1,fun _ => Submodule.mem_top⟩
  comm _ _ := rfl

theorem comparison
    (h : ∀ M : Finset I, M.Nonempty → ∀ t (x : Cube J (R M)),
      (∀ N, x N ∈ U.space t M) → ∀ y : Cube J (R M), Only (t+1) y →
        Faces.koszul (R M) (f M) y = x →
          ∃ u z : Cube J (R M), Only (t+1) u ∧ Only (t+2) z ∧
            (∀ N, u N ∈ U.space (t+1) M) ∧
            Faces.koszul (R M) (f M) u = x ∧
            u = y + Faces.koszul (R M) (f M) z) :
    (U.inclusion hf).link.Local := by
  apply LocalComplex.Arrow.local_of_faces
  intro M hm t x hx _ y hy he
  obtain ⟨u,z,hu,hz,hm',hd,hv⟩ := h M hm t x hx.2 y hy.1 he
  exact ⟨u,⟨hu,hm'⟩,z,⟨hz,fun _ => Submodule.mem_top⟩,hd,hv⟩

/-- A total boundary in the unrestricted affine complex suffices.
No global exactness is required in the other heights. -/
theorem return_boundary {t : ℕ} {x : Diagram.Sections (fun M => Cube J (R M))}
    (hl : (U.inclusion hf).link.Local) (hx : x ∈ (U.complex hf).cell t 0)
    (hd : (U.complex hf).horizontal x = 0) (he : (U.complex hf).delta x = 0)
    (hb : ((all C f).complex hf).grid.TotalBoundary t x) :
    (U.complex hf).grid.TotalBoundary t x := by
  let F := (U.inclusion hf).link
  let z : ℕ → Diagram.Sections (fun M => Cube J (R M)) :=
    fun i => Nat.casesOn i x (fun _ => 0)
  have hz : (U.complex hf).grid.On t z := by
    rintro (_ | i)
    · exact hx
    · exact zero_mem _
  have hz' : (U.complex hf).grid.total z = 0 := by
    funext i
    rcases i with _ | _ | i
    · exact hd
    · change (U.complex hf).horizontal 0 + (U.complex hf).delta x = 0
      rw [map_zero,he,add_zero]
    · change (U.complex hf).horizontal 0 + (U.complex hf).delta 0 = 0
      rw [map_zero,map_zero,add_zero]
  obtain ⟨y,hy,hy'⟩ := hb
  have hy0 : ((all C f).complex hf).grid.On (t+1) y := by
    intro i
    simpa only [zero_add] using hy.1 i
  have hyd : ((all C f).complex hf).grid.total y = F.send z := by
    funext i
    cases i with
    | zero => exact hy'
    | succ i =>
      rw [Grid.total_succ,add_comm,hy.2]
      rfl
  obtain ⟨u,hu,hu',_⟩ := F.lift hl hz hz' hy0 hyd
  refine ⟨u,⟨?_,?_⟩,congrFun hu' 0⟩
  · intro i
    rw [Nat.zero_add]
    exact hu i
  · intro i
    rw [add_comm]
    exact congrFun hu' (i+1)

end Layers
end Rings
end Fruit.Thin.Ordered
end
end

/- ThinOrderedGarden -/
section
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.OpenRing

variable {I : Type} [Fintype I] [LinearOrder I] (K Q A : Type) [CommRing K]
    [CommRing Q] [Algebra K Q]

def rings : Rings K (Chart Q (I := I)) where
  res h := ((restrict Q h).restrictScalars Q).restrictScalars K
  ident M x := (diagram Q).ident M x
  comp h k x := restrict_comp Q h k x

abbrev Ambient (K A : Type) [CommRing K] (M : Finset I) :=
  MvPolynomial A (Chart K M)

def coefficient {M N : Finset I} (h : M ⊆ N) : Ambient K A M →ₐ[K] Ambient K A N :=
  MvPolynomial.mapAlgHom ((restrict K h).restrictScalars K)

lemma coefficient_C {M N : Finset I} (h : M ⊆ N) (c : Chart K M) :
    coefficient K A h (C c) = C (restrict K h c) := by
  rw [coefficient,mapAlgHom_apply,map_C]
  rfl

lemma coefficient_X {M N : Finset I} (h : M ⊆ N) (i : A) :
    coefficient K A h (X i) = X i := by
  rw [coefficient,mapAlgHom_apply,map_X]

def ambient : Rings K (Ambient K A (I := I)) where
  res h := coefficient K A h
  ident M x := by
    induction x using MvPolynomial.induction_on with
    | C c => rw [coefficient_C]; exact congrArg C ((diagram K).ident M c)
    | add x y hx hy => rw [map_add,hx,hy]
    | mul_X x i hx => rw [map_mul,hx,coefficient_X]
  comp h k x := by
    induction x using MvPolynomial.induction_on with
    | C c => rw [coefficient_C,coefficient_C,coefficient_C,restrict_comp]
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | mul_X x i hx => rw [map_mul,map_mul,map_mul,hx,coefficient_X,coefficient_X,coefficient_X]

end Fruit.Thin.Ordered.OpenRing

namespace Fruit.Thin.Ordered.Model.GardenMap

open Fruit.Garden OpenRing

variable {K I J B : Type} [Field K] [Fintype I] [LinearOrder I] [Fintype J]
    (A : Type) [Fintype A] (α δ : J → K) {M N : Finset I}

lemma transition (h : M ⊆ N) (c : Face K M) :
    chartMap A α δ N (restrict K h c) =
    restrict (Garden.Quot A α δ) h (chartMap A α δ M c) := by
  let Q := Garden.Quot A α δ
  have he : (chartMap A α δ N).comp (restrict K h).toRingHom =
      (restrict Q h).toRingHom.comp (chartMap A α δ M) := by
    apply face_ext
    · intro r
      change chartMap A α δ N (restrict K h (algebraMap K (Face K M) r)) =
        restrict Q h (chartMap A α δ M (algebraMap K (Face K M) r))
      have hk : restrict K h (algebraMap K (Face K M) r) =
          algebraMap K (Face K N) r := ((restrict K h).restrictScalars K).commutes r
      rw [hk,chartMap,chartMap,from_base,from_base]
      exact (((restrict Q h).restrictScalars Q).restrictScalars K).commutes r |>.symm
    · intro i
      change chartMap A α δ N (restrict K h (base K M (X i))) =
        restrict Q h (chartMap A α δ M (varOn K M i))
      rw [along]
      change chartMap A α δ N (varOn K N i) = _
      rw [chartMap,chartMap,from_var,from_var]
      exact (along Q h (X i)).symm
  exact DFunLike.congr_fun he c

def faceMap (M : Finset I) :
    Ambient K A M →ₐ[K] Chart (Garden.Quot A α δ) M :=
  Garden.onFace A α δ M

lemma faceMap_C (M : Finset I) (c : Chart K M) :
    faceMap A α δ M (C c) = chartMap A α δ M c :=
  Garden.onFace_C A α δ M c

lemma faceMap_X (M : Finset I) (i : A) :
    faceMap A α δ M (X i) =
      algebraMap (Garden.Quot A α δ) (Chart (Garden.Quot A α δ) M) (rootOn A α δ i) :=
  Garden.onFace_X A α δ M i

lemma faceMap_var (M : Finset I) (i : I) :
    faceMap A α δ M (C (base K M (X i))) = base (Garden.Quot A α δ) M (X i) :=
  Garden.onFace_var A α δ M i

lemma natural (h : M ⊆ N) (p : Ambient K A M) :
    faceMap A α δ N (coefficient K A h p) =
      restrict (Garden.Quot A α δ) h (faceMap A α δ M p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [coefficient_C,faceMap_C]
    exact (transition A α δ h c).trans
      (congrArg (restrict (Garden.Quot A α δ) h) (faceMap_C A α δ M c).symm)
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,coefficient_X,faceMap_X,faceMap_X]
    exact congrArg (_ * ·) (((restrict (Garden.Quot A α δ) h).restrictScalars
      (Garden.Quot A α δ)).commutes (rootOn A α δ i)).symm

variable (a : B → K) (s : B → Kˣ) (ι : J ↪ Option B) (β : J → Kˣ)

def values (i : J) := (β i : K) / (scale s (ι i) : K)^Fintype.card A

def multiplier (i : J) := (scale s (ι i) : K)^Fintype.card A

lemma multiplier_unit (i : J) : IsUnit (multiplier A s ι i) :=
  (scale s (ι i)).isUnit.pow _

lemma values_spec (i : J) : multiplier A s ι i * values A s ι β i = (β i : K) := by
  exact mul_div_cancel₀ _ (multiplier_unit A s ι i).ne_zero

def product (T : Type) [CommRing T] [Algebra K T] (x : A → T) (i : J) : T :=
  (∏ l, algebraMap K T (scale s (ι i) : K) *
    (x l - algebraMap K T (node a (ι i)))) - algebraMap K T (β i : K)

lemma product_map {T U : Type} [CommRing T] [CommRing U] [Algebra K T] [Algebra K U]
    (φ : T →ₐ[K] U) (x : A → T) (y : A → U) (h : ∀ i, φ (x i) = y i) (i : J) :
    φ (product A a s ι β T x i) = product A a s ι β U y i := by
  simp only [product,map_sub,map_prod,map_mul,AlgHom.commutes,h]

def raw : Rings.Factors (Ambient K A (I := I)) J :=
  fun M => product A a s ι β (Ambient K A M) X

lemma raw_compatible : (ambient K A (I := I)).Compatible (raw A a s ι β) :=
  fun {_ _} h i => product_map A a s ι β (coefficient K A h) _ _ (coefficient_X K A h) i

lemma raw_column (M : Finset I) (i : J) :
    raw A a s ι β M i =
      algebraMap K (Ambient K A M) (multiplier A s ι i) *
      column A (node a ∘ ι) (values A s ι β) (Chart K M) i := by
  have hc (u : K) : C (algebraMap K (Chart K M) u) =
      algebraMap K (Ambient K A M) u := rfl
  rw [raw,product,Finset.prod_mul_distrib,Finset.prod_const,card_univ,column,
    Function.comp_apply,hc,hc,mul_sub,← map_mul,values_spec,multiplier,map_pow]

lemma node_inj [Fintype B] (ha : Fruit.Rank.Line.Nodes a) :
    Function.Injective (node a ∘ ι) := by
  have hn : Function.Injective (node a) := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact False.elim ((ha.1 j).ne_zero h.symm)
    · exact False.elim ((ha.1 i).ne_zero h)
    · exact congrArg some (by
        by_contra hij
        exact (ha.2 i j hij).ne_zero (sub_eq_zero.mpr h))
  exact hn.comp ι.injective

end Fruit.Thin.Ordered.Model.GardenMap
end
end

/- ThinOrderedKoszul -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Koszul

open FilteredRows Faces

variable {R J : Type} [CommRing R] [Fintype J] [LinearOrder J] (f : J → R)

def equations (M : Finset J) : Ideal R := Ideal.span (f '' (M : Set J))

def Regular : Prop :=
  ∀ (M : Finset J) (j : J), j ∉ M → ∀ x, f j * x ∈ equations f M → x ∈ equations f M

lemma equation_mem {M : Finset J} {i : J} (hi : i ∈ M) : f i ∈ equations f M :=
  Ideal.subset_span ⟨i,hi,rfl⟩

lemma split_insert {M : Finset J} {i : J} {x : R}
    (hx : x ∈ equations f (insert i M)) :
    ∃ a : R, x - f i * a ∈ equations f M := by
  rw [equations,coe_insert,Set.image_insert_eq,Ideal.mem_span_insert] at hx
  obtain ⟨a,z,hz,he⟩ := hx
  refine ⟨a,?_⟩
  rw [he,mul_comm a,add_sub_cancel_left]
  exact hz

def Small (M : Finset J) (x : Cube J R) : Prop :=
  ∀ N, Disjoint N M → x N ∈ equations f M

private lemma recover (hr : Regular f) {M : Finset J} {j : J} (hj : j ∉ M)
    {w : Cube J R} (hw : koszul R f w = 0)
    (h : ∀ N, Disjoint N (insert j M) → w N ∈ equations f M) :
    Small f M w := by
  have hc := koszul_homotopy R f j w
  rw [hw,map_zero,add_zero] at hc
  intro N hn
  apply hr M j hj
  change (f j • w) N ∈ equations f M
  rw [← hc,koszul_at]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ∈ M
  · exact Ideal.mul_mem_right _ _ (equation_mem f hi)
  apply Ideal.mul_mem_left
  apply Ideal.mul_mem_left
  rw [create_at]
  split
  · exact (equations f M).smul_mem _ (h _ (disjoint_insert_erase hj |>.mpr
      (disjoint_insert_left.mpr ⟨hi,hn⟩)))
  · exact zero_mem _

private lemma extend (hr : Regular f) {M : Finset J} {j : J} (hj : j ∉ M)
    {x : Cube J R} (hx : koszul R f x = 0) {y : Cube J R}
    (hy : Small f (insert j M) (x - koszul R f y)) :
    ∃ u, Small f M (x - koszul R f u) := by
  have hex (N : Finset J) : ∃ a : R, Disjoint N (insert j M) →
      (x - koszul R f y) N - f j * a ∈ equations f M := by
    by_cases hn : Disjoint N (insert j M)
    · obtain ⟨a,ha⟩ := split_insert f (hy N hn)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose z hz using hex
  refine ⟨y + create R j z,recover f hr hj ?_ ?_⟩
  · rw [map_sub,hx,koszul_square,sub_zero]
  intro N hn
  have hc := congrFun (koszul_homotopy R f j z) N
  rw [Pi.add_apply,create_at,ite_eq_right (disjoint_insert_right.mp hn).1,
    Pi.smul_apply,add_zero,smul_eq_mul] at hc
  rw [map_add,Pi.sub_apply,Pi.add_apply,hc,← sub_sub]
  exact hz N hn

/-- Fill the augmented cube by prescribing coefficients away from a shrinking
set of equations. Multiplication by the removed equation recovers the other faces. -/
theorem resolve (hr : Regular f) {x : Cube J R} (hx : koszul R f x = 0)
    (he : x ∅ ∈ equations f univ) : ∃ y, koszul R f y = x := by
  have go (n : ℕ) (M : Finset J) (hn : Fintype.card J ≤ M.card + n) :
      ∃ y, Small f M (x - koszul R f y) := by
    induction n generalizing M with
    | zero =>
      have hm : M = univ := eq_of_subset_of_card_le (subset_univ M) (by
        rw [card_univ]; omega)
      subst M
      refine ⟨0,?_⟩
      rw [map_zero,sub_zero]
      intro N h
      have heq : N = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
        Finset.disjoint_left.mp h hi (mem_univ i)
      rw [heq]
      exact he
    | succ n ih =>
      by_cases hm : M = univ
      · subst M
        exact ih _ (by rw [card_univ]; omega)
      obtain ⟨j,_,hj⟩ := Finset.exists_of_ssubset
        (show M ⊂ univ from ⟨subset_univ M,fun h => hm (Finset.Subset.antisymm (subset_univ M) h)⟩)
      obtain ⟨y,hy⟩ := ih (insert j M) (by rw [card_insert_of_notMem hj]; omega)
      exact extend f hr hj hx hy
  obtain ⟨y,hy⟩ := go (Fintype.card J) ∅ (by simp)
  refine ⟨y,funext fun N => ?_⟩
  have h := hy N (by simp)
  have h0 : x N - koszul R f y N = 0 := by simpa [equations,Ideal.span_empty] using h
  exact (sub_eq_zero.mp h0).symm

theorem resolve_degree (hr : Regular f) {k : ℕ} {x : Cube J R}
    (hp : Only k x) (hx : koszul R f x = 0) (he : x ∅ ∈ equations f univ) :
    ∃ y, Only (k+1) y ∧ koszul R f y = x := by
  obtain ⟨z,hz⟩ := resolve f hr hx he
  refine ⟨project (k+1) z,project_only _ _,?_⟩
  rw [project_boundary,hz]
  funext M
  by_cases hm : M.card = k
  · exact ite_eq_left hm
  · rw [project,ite_eq_right hm,hp _ hm]

end Fruit.Thin.Ordered.Koszul
end
end

/- ThinOrderedMixed -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Mixed

open FilteredRows Faces

abbrev Box (A J R : Type) := Finset A → Finset J → R

variable {R S A J : Type} [CommRing R] [CommRing S] [Fintype A] [LinearOrder A]
    [Fintype J] [LinearOrder J] (f : A → R) (g : J → R)

def atPair (K : Type) [CommRing K] {V : Type} [AddCommGroup V] [Module K V]
    (n : Finset A) (p : Finset J) : Box A J V →ₗ[K] V :=
  ⟨⟨fun x => x n p,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def slice (p : Finset J) : Box A J R →ₗ[R] Cube A R :=
  LinearMap.pi fun n => atPair R n p

def left : Module.End R (Box A J R) :=
  LinearMap.pi fun n => LinearMap.pi fun p =>
    (LinearMap.proj n).comp ((koszul R f).comp (slice p))

def right : Module.End R (Box A J R) :=
  LinearMap.pi fun n => (-1 : R)^n.card • (koszul R g).comp (LinearMap.proj n)

def d : Module.End R (Box A J R) := left f + right g

def Level (t : ℕ) (x : Box A J R) : Prop := ∀ n p, n.card + p.card ≠ t → x n p = 0

lemma left_at (x : Box A J R) (n : Finset A) (p : Finset J) :
    left f x n p = koszul R f (slice p x) n := rfl

lemma right_at (x : Box A J R) (n : Finset A) (p : Finset J) :
    right g x n p = (-1 : R)^n.card * koszul R g (x n) p := rfl

lemma d_at (x : Box A J R) (n : Finset A) (p : Finset J) :
    d f g x n p = koszul R f (slice p x) n + (-1 : R)^n.card * koszul R g (x n) p := rfl

lemma slice_at (p : Finset J) (x : Box A J R) (n : Finset A) :
    slice p x n = x n p := rfl

lemma anti (x : Box A J R) : left f (right g x) + right g (left f x) = 0 := by
  funext n p
  rw [Pi.add_apply,Pi.add_apply,left_at,right_at,koszul_at,koszul_at]
  simp only [slice_at,right_at,left_at,koszul_at,Finset.mul_sum]
  rw [Finset.sum_comm (s := univ \ p),← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [card_insert_of_notMem (mem_sdiff.mp ha).2,pow_succ,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun _ _ => by ring

lemma square (x : Box A J R) : d f g (d f g x) = 0 := by
  have hl : left f (left f x) = 0 :=
    funext fun n => funext fun p => congrFun (koszul_square R f (slice p x)) n
  have hr : right g (right g x) = 0 := by
    funext n
    change (-1 : R)^n.card • koszul R g ((-1 : R)^n.card • koszul R g (x n)) = 0
    rw [map_smul,koszul_square,smul_zero,smul_zero]
  rw [d,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,hl,hr,zero_add,add_zero,anti]

lemma lower {x : Box A J R} {t : ℕ} (h : Level (t+1) x) : Level t (d f g x) := by
  intro n p hp
  rw [d_at,koszul_at,koszul_at]
  have hl : ∀ a ∈ univ \ n, f a * (sign R a n * slice p x (insert a n)) = 0 := by
    intro a ha
    rw [slice_at,h _ _ (by rw [card_insert_of_notMem (mem_sdiff.mp ha).2]; omega),
      mul_zero,mul_zero]
  rw [Finset.sum_eq_zero hl,zero_add]
  suffices ∑ j ∈ univ \ p, g j * (sign R j p * x n (insert j p)) = 0 by
    rw [this,mul_zero]
  exact Finset.sum_eq_zero fun j hj => by
    rw [h _ _ (by rw [card_insert_of_notMem (mem_sdiff.mp hj).2]; omega),mul_zero,mul_zero]

def cut (t : ℕ) (x : Box A J R) : Box A J R :=
  fun n p => if n.card + p.card = t then x n p else 0

lemma cut_level (t : ℕ) (x : Box A J R) : Level t (cut t x) :=
  fun _ _ h => ite_eq_right h

lemma cut_d (t : ℕ) (x : Box A J R) :
    d f g (cut (t+1) x) = cut t (d f g x) := by
  funext n p
  by_cases h : n.card + p.card = t
  · have he : cut t (d f g x) n p = d f g x n p := ite_eq_left h
    rw [he,d_at,d_at,koszul_at,koszul_at,koszul_at,koszul_at]
    congr 1
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [slice_at,slice_at,cut,ite_eq_left (by
        rw [card_insert_of_notMem (mem_sdiff.mp ha).2]; omega)]
    · congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [cut,ite_eq_left (by rw [card_insert_of_notMem (mem_sdiff.mp hj).2]; omega)]
  · exact (lower f g (cut_level _ x) _ _ h).trans (ite_eq_right h).symm

/-- Interchange the two exterior factors with their permutation sign. -/
def turn : Box A J R →ₗ[R] Box J A R :=
  LinearMap.pi fun p => LinearMap.pi fun n =>
    (-1 : R)^(n.card * p.card) • atPair R n p

lemma turn_at (x : Box A J R) (p : Finset J) (n : Finset A) :
    turn x p n = (-1 : R)^(n.card * p.card) * x n p := rfl

lemma turn_twice (x : Box A J R) : turn (turn x) = x := by
  funext n p
  rw [turn_at,turn_at,Nat.mul_comm p.card,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,
    one_mul]

lemma turn_level {x : Box A J R} {t : ℕ} (h : Level t x) : Level t (turn x) := by
  intro p n hp
  rw [turn_at,h _ _ (by omega),mul_zero]

lemma turn_d (x : Box A J R) : d g f (turn x) = turn (d f g x) := by
  funext p n
  rw [d_at,turn_at,d_at,mul_add]
  conv_rhs => rw [add_comm]
  simp only [koszul_at,Finset.mul_sum,slice_at,turn_at]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [card_insert_of_notMem (mem_sdiff.mp hj).2,Nat.mul_succ,pow_add]
    ring
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [card_insert_of_notMem (mem_sdiff.mp ha).2,Nat.succ_mul,pow_add]
    have h : (-1 : R)^p.card * (-1 : R)^p.card = 1 := by
      rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
    calc
      _ = ((-1 : R)^p.card * (-1 : R)^p.card) *
          ((-1 : R)^(n.card*p.card) * (f a * (sign R a n * x (insert a n) p))) := by ring
      _ = _ := by rw [h,one_mul]

def mapBox (φ : R →+* S) (x : Box A J R) : Box A J S := fun n p => φ (x n p)

lemma map_d (φ : R →+* S) (a : A → S) (b : J → S)
    (ha : ∀ i, φ (f i) = a i) (hb : ∀ j, φ (g j) = b j) (x : Box A J R) :
    d a b (mapBox φ x) = mapBox φ (d f g x) := by
  funext n p
  have h1 := congrFun (koszul_map φ f a ha (slice p x)) n
  have h2 := congrFun (koszul_map φ g b hb (x n)) p
  rw [d_at,mapBox,d_at,map_add,map_mul,map_pow,map_neg,map_one]
  exact congrArg₂ (· + ·) h1 (congrArg ((-1 : S)^n.card * ·) h2)

variable (φ : R →+* S)

def aug (x : Box A J R) : Cube J S := fun p => φ (x ∅ p)

lemma aug_d (hk : ∀ i, φ (f i) = 0) (b : J → S)
    (hb : ∀ j, φ (g j) = b j) (x : Box A J R) :
    aug φ (d f g x) = koszul S b (aug φ x) := by
  funext p
  rw [aug,d_at,card_empty,pow_zero,one_mul,map_add,koszul_at,map_sum]
  have hz : ∀ a ∈ univ \ (∅ : Finset A),
      φ (f a * (sign R a ∅ * slice p x (insert a ∅))) = 0 := by
    intro i _
    rw [map_mul,hk,zero_mul]
  rw [Finset.sum_eq_zero hz,zero_add]
  exact (congrFun (koszul_map φ g b hb (x ∅)) p).symm

lemma aug_level {t : ℕ} {x : Box A J R} (h : Level t x) : Only t (aug φ x) := by
  intro p hp
  rw [aug,h _ _ (by simpa using hp),map_zero]

lemma aug_surjective (hs : Function.Surjective φ) {t : ℕ} {y : Cube J S}
    (hy : Only t y) : ∃ x : Box A J R, Level t x ∧ aug φ x = y := by
  choose z hz using fun p => hs (y p)
  refine ⟨cut t (fun _ p => z p),cut_level _ _,?_⟩
  funext p
  rw [aug,cut,card_empty,zero_add]
  by_cases hp : p.card = t
  · rw [ite_eq_left hp,hz]
  · rw [ite_eq_right hp,map_zero,hy _ hp]

private lemma right_zero {x : Box A J R} (p : Finset J)
    (h : ∀ q : Finset J, p.card < q.card → ∀ n, x n q = 0) (n : Finset A) :
    right g x n p = 0 := by
  rw [right_at,koszul_at]
  suffices ∑ j ∈ univ \ p, g j * (sign R j p * x n (insert j p)) = 0 by
    rw [this,mul_zero]
  exact Finset.sum_eq_zero fun i hi => by
    rw [h _ (by rw [card_insert_of_notMem (mem_sdiff.mp hi).2]; omega),mul_zero,mul_zero]

private lemma fill_slice (hr : Koszul.Regular f) (hk : RingHom.ker φ = Koszul.equations f univ)
    {x : Box A J R} (hx : d f g x = 0) (he : aug φ x = 0) (p : Finset J)
    (h : ∀ q : Finset J, p.card < q.card → ∀ n, x n q = 0) :
    ∃ z : Cube A R, z ∅ = 0 ∧ koszul R f z = slice p x := by
  have h1 : koszul R f (slice p x) = 0 := by
    funext n
    have h2 := congrFun (congrFun hx n) p
    change left f x n p + right g x n p = 0 at h2
    rw [right_zero g p h,add_zero] at h2
    exact h2
  have h2 : slice p x ∅ ∈ Koszul.equations f univ := by
    rw [← hk]
    exact congrFun he p
  obtain ⟨z,hz⟩ := Koszul.resolve f hr h1 h2
  refine ⟨fun n => if n = ∅ then 0 else z n,ite_eq_left rfl,?_⟩
  rw [← hz]
  funext n
  rw [koszul_at,koszul_at]
  exact Finset.sum_congr rfl fun a _ => by rw [ite_eq_right (insert_ne_empty _ _)]

private lemma lift_kernel (hr : Koszul.Regular f)
    (hk : RingHom.ker φ = Koszul.equations f univ)
    {x : Box A J R} (hx : d f g x = 0) (he : aug φ x = 0) :
    ∃ y : Box A J R, (∀ p, y ∅ p = 0) ∧ d f g y = x := by
  have go (k : ℕ) (w : Box A J R) (hw : d f g w = 0) (hw0 : aug φ w = 0)
      (hh : ∀ p : Finset J, k ≤ p.card → ∀ n, w n p = 0) :
      ∃ y : Box A J R, (∀ p, y ∅ p = 0) ∧ d f g y = w := by
    induction k generalizing w with
    | zero =>
      exact ⟨0,fun _ => rfl,(map_zero _).trans
        (funext fun n => funext fun p => (hh p (Nat.zero_le _) n).symm)⟩
    | succ k ih =>
      have hh' (p : Finset J) : ∃ z : Cube A R, z ∅ = 0 ∧
          (p.card ≠ k → z = 0) ∧ (p.card = k → koszul R f z = slice p w) := by
        by_cases h : p.card = k
        · obtain ⟨z,hz,hz'⟩ := fill_slice f g φ hr hk hw hw0 p (fun q hq => hh q (by omega))
          exact ⟨z,hz,fun hn => (hn h).elim,fun _ => hz'⟩
        · exact ⟨0,rfl,fun _ => rfl,fun hn => (h hn).elim⟩
      choose z hz hz0 hzd using hh'
      let y : Box A J R := fun n p => z p n
      have h1 : d f g (w - d f g y) = 0 := by rw [map_sub,hw,square,sub_zero]
      have h2 : aug φ (w - d f g y) = 0 := by
        have ha : ∀ i, φ (f i) = 0 := by
          intro i
          change f i ∈ RingHom.ker φ
          rw [hk]
          exact Koszul.equation_mem f (mem_univ _)
        have hy : aug φ y = 0 := funext fun p => by
          change φ (z p ∅) = 0
          rw [hz,map_zero]
        have h := aug_d f g φ ha (φ ∘ g) (fun _ => rfl) y
        rw [hy,map_zero] at h
        funext p
        change φ (w ∅ p - d f g y ∅ p) = 0
        rw [map_sub,show φ (w ∅ p) = 0 from congrFun hw0 p,
          show φ (d f g y ∅ p) = 0 from congrFun h p,sub_zero]
      have h3 : ∀ p : Finset J, k ≤ p.card → ∀ n, (w - d f g y) n p = 0 := by
        intro p hp n
        have hy : ∀ q : Finset J, p.card < q.card → ∀ n, y n q = 0 := by
          intro q hq n
          change z q n = 0
          rw [hz0 q (by omega)]
          rfl
        change w n p - (left f y n p + right g y n p) = 0
        rw [right_zero g p hy,add_zero,left_at,show slice p y = z p from rfl,sub_eq_zero]
        by_cases h : p.card = k
        · exact (congrFun (hzd p h) n).symm
        · rw [hh p (by omega),hz0 p h,map_zero]
          rfl
      obtain ⟨u,hu,hu'⟩ := ih _ h1 h2 h3
      refine ⟨u+y,fun p => ?_,?_⟩
      · change u ∅ p + z p ∅ = 0
        rw [hu,hz,add_zero]
      · rw [map_add,hu',sub_add_cancel]
  exact go (Fintype.card J + 1) x hx he fun p hp => False.elim
    ((Nat.not_succ_le_self _) (hp.trans (card_le_univ p)))

theorem kernel (hr : Koszul.Regular f) (hk : RingHom.ker φ = Koszul.equations f univ)
    {t : ℕ} {x : Box A J R} (ht : Level t x) (hx : d f g x = 0)
    (he : aug φ x = 0) : ∃ y, Level (t+1) y ∧ d f g y = x ∧ aug φ y = 0 := by
  obtain ⟨y,hy,hy'⟩ := lift_kernel f g φ hr hk hx he
  refine ⟨cut (t+1) y,cut_level _ _,?_,?_⟩
  · rw [cut_d,hy']
    funext n p
    by_cases h : n.card + p.card = t
    · exact ite_eq_left h
    · rw [cut,ite_eq_right h,ht _ _ h]
  · funext p
    simp [aug,cut,hy]

end Fruit.Thin.Ordered.Mixed
end
end

/- ThinOrderedZigzag -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Mixed

open FilteredRows Faces Rings

variable {K I A J : Type} [CommRing K] [Fintype A] [LinearOrder A]
    [Fintype J] [LinearOrder J]
    {R S : Finset I → Type} [∀ M, CommRing (R M)] [∀ M, Algebra K (R M)]
    [∀ M, CommRing (S M)] [∀ M, Algebra K (S M)]

def space (K A J T : Type) [CommRing K] [CommRing T] [Algebra K T] (t : ℕ) :
    Submodule K (Box A J T) := by
  refine ⟨⟨⟨{x | Level t x},?_⟩,?_⟩,?_⟩
  · intro x y hx hy n p h
    exact (congrArg₂ (· + ·) (hx n p h) (hy n p h)).trans (add_zero _)
  · exact fun _ _ _ => rfl
  · intro c x hx n p h
    exact (congrArg (c • ·) (hx n p h)).trans (smul_zero _)

variable {C : Rings K R} {B : Rings K S} {f : Factors R A} {g : Factors R J}

def diagram (C : Rings K R) (A J : Type) : Diagram K (fun M => Box A J (R M)) where
  res h := LinearMap.pi fun n => LinearMap.pi fun p =>
    (C.res h).toLinearMap.comp (atPair K n p)
  ident M x := funext fun n => funext fun p => C.ident M (x n p)
  comp h k x := funext fun n => funext fun p => C.comp h k (x n p)

def complex (hf : C.Compatible f) (hg : C.Compatible g) :
    LocalComplex K (fun M => Box A J (R M)) where
  toDiagram := diagram C A J
  d M := (d (f M) (g M)).restrictScalars K
  cells t M := space K A J (R M) t
  natural h x := map_d _ _ (C.res h).toRingHom _ _ (hf h) (hg h) x
  restrict h t x hx n p hp := (congrArg (C.res h) (hx n p hp)).trans (map_zero _)
  lower M _ _ hx := lower (f M) (g M) hx
  square M x := square (f M) (g M) x

def interchange (hf : C.Compatible f) (hg : C.Compatible g) :
    LocalComplex.Arrow (complex hf hg) (complex hg hf) where
  f _ := turn.restrictScalars K
  natural h x := by
    funext p n
    change turn (mapBox (C.res h).toRingHom x) p n = C.res h (turn x p n)
    rw [turn_at,turn_at,map_mul,map_pow,map_neg,map_one]
    rfl
  keep _ _ _ hx := turn_level hx
  comm M x := (turn_d (f M) (g M) x).symm

/-- The quotient by the first group of equations on all affine faces. -/
structure Collapse (C : Rings K R) (B : Rings K S) (f : Factors R A)
    (g : Factors R J) (b : Factors S J) where
  q : ∀ M, R M →ₐ[K] S M
  natural : ∀ {M N : Finset I} (h : M ⊆ N) x, q N (C.res h x) = B.res h (q M x)
  kill : ∀ M i, q M (f M i) = 0
  carry : ∀ M j, q M (g M j) = b M j
  onto : ∀ M : Finset I, M.Nonempty → Function.Surjective (q M)
  ker : ∀ M : Finset I, M.Nonempty →
    RingHom.ker (q M).toRingHom = Koszul.equations (f M) univ
  reg : ∀ M : Finset I, M.Nonempty → Koszul.Regular (f M)

namespace Collapse

variable {b : Factors S J} (π : Collapse C B f g b)
    (hf : C.Compatible f) (hg : C.Compatible g) (hb : B.Compatible b)

def arrow (π : Collapse C B f g b) (hf : C.Compatible f) (hg : C.Compatible g)
    (hb : B.Compatible b) :
    LocalComplex.Arrow (complex hf hg) ((Layers.all B b).complex hb) where
  f M := LinearMap.pi fun p =>
    (π.q M).toLinearMap.comp (atPair K (∅ : Finset A) p)
  natural h x := funext fun p => π.natural h (x ∅ p)
  keep M t x hx := ⟨aug_level (π.q M).toRingHom hx,fun _ => Submodule.mem_top⟩
  comm M x := aug_d _ _ (π.q M).toRingHom (π.kill M) _ (π.carry M) x

theorem lift_face (M : Finset I) (hm : M.Nonempty) (t : ℕ) (x : Box A J (R M))
    (ht : Level t x) (hx : d (f M) (g M) x = 0)
    (y : Cube J (S M)) (hy : Only (t+1) y)
    (he : koszul (S M) (b M) y = aug (π.q M).toRingHom x) :
    ∃ u, Level (t+1) u ∧ d (f M) (g M) u = x ∧ aug (π.q M).toRingHom u = y := by
  let φ := (π.q M).toRingHom
  obtain ⟨z,hz,hz'⟩ := aug_surjective (A := A) φ (π.onto M hm) hy
  have hd : d (f M) (g M) (x - d (f M) (g M) z) = 0 := by
    rw [map_sub,hx,square,sub_zero]
  have h0 : aug φ (x - d (f M) (g M) z) = 0 := by
    have h := aug_d (f M) (g M) φ (π.kill M) _ (π.carry M) z
    rw [hz',he] at h
    funext p
    change φ (x ∅ p - d (f M) (g M) z ∅ p) = 0
    rw [map_sub,sub_eq_zero]
    exact (congrFun h p).symm
  have h1 : Level t (x - d (f M) (g M) z) :=
    (space K A J (R M) t).sub_mem ht (lower (f M) (g M) hz)
  obtain ⟨w,hw,hw',hw0⟩ := kernel _ _ φ (π.reg M hm) (π.ker M hm) h1 hd h0
  refine ⟨w+z,(space K A J (R M) (t+1)).add_mem hw hz,?_,?_⟩
  · rw [map_add,hw',sub_add_cancel]
  · funext p
    change φ (w ∅ p + z ∅ p) = y p
    rw [map_add,show φ (w ∅ p) = 0 from congrFun hw0 p,zero_add]
    exact congrFun hz' p

theorem lifts : (π.arrow hf hg hb).Lifts := by
  intro M hm t x ht hx y hy he
  obtain ⟨u,hu,hu',hu0⟩ := π.lift_face M hm t x ht hx y hy.1 he
  exact ⟨u,hu,0,zero_mem _,hu',by rw [map_zero,add_zero]; exact hu0⟩

variable [Fintype I] [LinearOrder I]

theorem local_link : (π.arrow hf hg hb).link.Local :=
  (π.arrow hf hg hb).local_of_faces (π.lifts hf hg hb)

end Collapse
end Fruit.Thin.Ordered.Mixed
end
end

/- ThinOrderedSelector -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Scale

open FilteredRows Faces Mixed

variable {A J K R : Type} [Fintype A] [LinearOrder A] [Fintype J] [LinearOrder J]
    [CommRing K] [CommRing R] [Algebra K R] (F : R →ₐ[K] Series R)

lemma fixed_sign (i : J) (p : Finset J) : Pure F 0 (sign R i p) := by
  have he : algebraMap K R (sign K i p) = sign R i p := by
    rw [sign,sign,map_pow,map_neg,map_one]
  rw [← he]
  exact pure_base F _

lemma fixed_parity (k : ℕ) : Pure F 0 ((-1 : R)^k) := by
  have he : algebraMap K R ((-1 : K)^k) = (-1 : R)^k := by rw [map_pow,map_neg,map_one]
  rw [← he]
  exact pure_base F _

def cubePart (h : ℤ) : Module.End K (Cube J R) :=
  LinearMap.pi fun p => (select F h).comp (LinearMap.proj p)

def mixedPart (h : ℤ) : Module.End K (Box A J R) :=
  LinearMap.pi fun n => LinearMap.pi fun p =>
    (select F (h - n.card)).comp (atPair K n p)

lemma cube_at (h : ℤ) (x : Cube J R) (p : Finset J) :
    cubePart F h x p = select F h (x p) := rfl

lemma mixed_at (h : ℤ) (x : Box A J R) (n : Finset A) (p : Finset J) :
    mixedPart F h x n p = select F (h-n.card) (x n p) := rfl

lemma select_koszul {d : ℤ} {f : J → R} (hf : ∀ j, Pure F d (f j))
    (x : Cube J R) (n : ℤ) (p : Finset J) :
    select F n (koszul R f x p) =
      koszul R f (cubePart F (n-d) x) p := by
  rw [koszul_at,koszul_at,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [select_mul F (hf i),select_mul F (fixed_sign F i p),sub_zero,cube_at]

lemma cube_comm {g : J → R} (hg : ∀ j, Pure F 0 (g j)) (h : ℤ) (x : Cube J R) :
    cubePart F h (koszul R g x) = koszul R g (cubePart F h x) := by
  funext p
  rw [cube_at,select_koszul F hg,sub_zero]

lemma mixed_comm {f : A → R} {g : J → R} (hf : ∀ i, Pure F 1 (f i))
    (hg : ∀ j, Pure F 0 (g j)) (h : ℤ) (x : Box A J R) :
    mixedPart F h (d f g x) = d f g (mixedPart F h x) := by
  funext n p
  rw [mixed_at,d_at,d_at,map_add,select_koszul F hf,select_mul F (fixed_parity F n.card),
    sub_zero,select_koszul F hg,sub_zero]
  have he : mixedPart F h x n = cubePart F (h-n.card) (x n) := rfl
  rw [he]
  congr 1
  rw [koszul_at,koszul_at]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [cube_at,slice_at,slice_at,mixed_at,card_insert_of_notMem (mem_sdiff.mp hi).2,
    Nat.cast_add,Nat.cast_one,sub_add_eq_sub_sub]

end Fruit.Thin.Ordered.Scale
end

open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Scale

open FilteredRows Mixed Rings

variable {K I A J : Type} [CommRing K] [Fintype A] [LinearOrder A] [Fintype J] [LinearOrder J]
    {R : Finset I → Type} [∀ M, CommRing (R M)] [∀ M, Algebra K (R M)]
    {C : Rings K R} {f : Factors R A} {g : Factors R J}

structure Grading (C : Rings K R) where
  F : ∀ M, R M →ₐ[K] Series (R M)
  natural : ∀ {M N : Finset I} (h : M ⊆ N) (n : ℤ) x,
    select (F N) n (C.res h x) = C.res h (select (F M) n x)

namespace Grading

variable (G : Grading C)

def Degree (f : Factors R A) (d : ℤ) : Prop := ∀ M i, Pure (G.F M) d (f M i)

def cube (hg : C.Compatible g) (h0 : G.Degree g 0) (h : ℤ) :
    LocalComplex.Arrow ((Layers.all C g).complex hg) ((Layers.all C g).complex hg) where
  f M := cubePart (G.F M) h
  natural k x := funext fun p => G.natural k h (x p)
  keep M t x hx := by
    refine ⟨?_,fun _ => Submodule.mem_top⟩
    intro p hp
    rw [cube_at,hx.1 p hp,map_zero]
  comm M x := cube_comm (G.F M) (h0 M) h x

def mixed (hf : C.Compatible f) (hg : C.Compatible g)
    (h1 : G.Degree f 1) (h0 : G.Degree g 0) (h : ℤ) :
    LocalComplex.Arrow (complex hf hg) (complex hf hg) where
  f M := mixedPart (G.F M) h
  natural k x := funext fun n => funext fun p => G.natural k _ (x n p)
  keep M t x hx n p hp := by rw [mixed_at,hx n p hp,map_zero]
  comm M x := mixed_comm (G.F M) (h1 M) (h0 M) h x

end Grading
end Fruit.Thin.Ordered.Scale
end
end

/- ThinOrderedSheet -/
section
open Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.RootSheet

open OpenRing FilteredRows

abbrev Space (I A Q : Type) [Fintype I] [LinearOrder I] [CommRing Q] :=
  ∀ M : Finset I, Cube A (Chart Q M)

variable {I A Q : Type} [Fintype I] [LinearOrder I] [Fintype A] [LinearOrder A]
    [CommRing Q]

def slot (Q : Type) [CommRing Q] (M : Finset I) (n : Finset A) :
    Space I A Q →ₗ[Q] Chart Q M :=
  ⟨⟨fun x => x M n,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def component (n : Finset A) : Space I A Q →ₗ[Q] Cochain I Q :=
  LinearMap.pi fun M => slot Q M n

lemma component_at (n : Finset A) (x : Space I A Q) (M : Finset I) :
    component n x M = x M n := rfl

lemma components {x y : Space I A Q} (h : ∀ n, component n x = component n y) :
    x = y := funext fun M => funext fun n => congrFun (h n) M

def H : Module.End Q (Space I A Q) :=
  LinearMap.pi fun M => LinearMap.pi fun n =>
    (LinearMap.proj M).comp ((OpenRing.hom Q).comp (component n))

lemma H_at (x : Space I A Q) (n : Finset A) :
    component n (H x) = OpenRing.hom Q (component n x) := rfl

def rows (Q I A : Type) [CommRing Q] [Fintype I] [LinearOrder I] (i : ℕ) :
    Submodule Q (Space I A Q) := by
  refine ⟨⟨⟨{x | Diagram.Face i x},?_⟩,?_⟩,?_⟩
  · intro x y hx hy M h
    rw [Pi.add_apply,hx M h,hy M h,add_zero]
  · exact fun _ _ => rfl
  · intro c x hx M h
    rw [Pi.smul_apply,hx M h,smul_zero]

def project (h t i : ℕ) : Module.End Q (Space I A Q) :=
  LinearMap.pi fun M => LinearMap.pi fun n =>
    if M.card = i+1 ∧ n.card = t then (part Q M ((h : ℤ)-t)).comp
      (slot Q M n) else 0

lemma project_at (h t i : ℕ) (x : Space I A Q) (M : Finset I) (n : Finset A) :
    project h t i x M n = if M.card = i+1 ∧ n.card = t then
      part Q M ((h : ℤ)-t) (x M n) else 0 := by
  rw [project,LinearMap.pi_apply,LinearMap.pi_apply]
  split <;> rfl

def cells (Q I A : Type) [CommRing Q] [Fintype I] [LinearOrder I] (h t i : ℕ) :
    Submodule Q (Space I A Q) :=
  LinearMap.ker (project h t i - LinearMap.id)

lemma mem_cells {h t i : ℕ} {x : Space I A Q} :
    x ∈ cells Q I A h t i ↔ project h t i x = x := by
  rw [cells,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]

lemma describe {h t i : ℕ} {x : Space I A Q} :
    x ∈ cells Q I A h t i ↔
    Diagram.Face i x ∧ (∀ M, Only t (x M)) ∧
      ∀ n, OfWeight Q ((h : ℤ)-t) (component n x) := by
  rw [mem_cells]
  constructor
  · intro he
    refine ⟨?_,?_,?_⟩
    · intro M hm
      funext n
      have hh := congrFun (congrFun he M) n
      rw [project_at,ite_eq_right (fun h => hm h.1)] at hh
      exact hh.symm
    · intro M n hn
      have hh := congrFun (congrFun he M) n
      rw [project_at,ite_eq_right (fun h => hn h.2)] at hh
      exact hh.symm
    · intro n M
      rw [← he,component_at,project_at]
      split
      · exact part_twice _ _ _
      · exact map_zero _
  · rintro ⟨hf,ho,hw⟩
    funext M n
    rw [project_at]
    split
    · exact hw n M
    next hn =>
      by_cases hm : M.card = i+1
      · exact (ho M n (fun e => hn ⟨hm,e⟩)).symm
      · rw [hf M hm]
        rfl

lemma into (h t i : ℕ) (x : Space I A Q) :
    project h t i x ∈ cells Q I A h t i := by
  rw [mem_cells]
  funext M n
  rw [project_at,project_at]
  split
  · exact part_twice _ _ _
  · rfl

variable {f : Rings.Factors (Chart Q (I := I)) A} (hf : (rings Q Q).Compatible f)

abbrev complex :=
  (Rings.Layers.all (rings Q Q) f).complex hf

lemma delta_component (x : Space I A Q) (n : Finset A) :
    component n ((complex hf).delta x) = (diagram Q).delta (component n x) := by
  funext M
  rw [component_at,Diagram.delta_apply,Diagram.delta_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma vertical_project (h t i : ℕ) (x : Space I A Q) :
    project h t (i+1) ((complex hf).delta x) = (complex hf).delta (project h t i x) := by
  apply components
  intro n
  funext M
  rw [component_at,project_at,← component_at n ((complex hf).delta x),delta_component,
    delta_component,Diagram.delta_apply,Diagram.delta_apply]
  by_cases hm : M.card = i+1+1 ∧ n.card = t
  · rw [ite_eq_left hm,map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have he := card_erase_add_one hj
    rw [map_smul,component_at,component_at,project_at,
      ite_eq_left (show (M.erase j).card = i+1 ∧ n.card = t from ⟨by omega,hm.2⟩)]
    exact congrArg (Faces.sign Q j M • ·) (part_res Q (erase_subset j M) _ _)
  · rw [ite_eq_right hm]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hn : ¬ ((M.erase j).card = i+1 ∧ n.card = t) := by
      have := card_erase_add_one hj
      omega
    rw [component_at,project_at,ite_eq_right hn,map_zero,smul_zero]

abbrev dilation (Q : Type) [CommRing Q] (M : Finset I) :
    Chart Q M →ₐ[Q] Scale.Series (Chart Q M) := Scale.chart Q M

lemma part_as_select (M : Finset I) (n : ℤ) :
    part Q M n = Scale.select (dilation Q M) n := rfl

def LinearForms (f : Rings.Factors (Chart Q (I := I)) A) : Prop :=
  ∀ M n, Scale.Pure (dilation Q M) 1 (f M n)

lemma horizontal_project (hl : LinearForms f) (h t i : ℕ) (x : Space I A Q) :
    project h t i ((complex hf).horizontal x) =
      (complex hf).horizontal (project h (t+1) i x) := by
  funext M n
  rw [project_at,LocalComplex.horiz,LocalComplex.horiz,Pi.smul_apply,Pi.smul_apply]
  change (if M.card = i+1 ∧ n.card = t then
    part Q M ((h : ℤ)-t) (Diagram.orient Q M • Faces.koszul (Chart Q M) (f M) (x M) n)
    else 0) = Diagram.orient Q M •
      Faces.koszul (Chart Q M) (f M) (project h (t+1) i x M) n
  by_cases hm : M.card = i+1 ∧ n.card = t
  · rw [ite_eq_left hm,map_smul,part_as_select,Scale.select_koszul _ (hl M)]
    congr 1
    rw [Faces.koszul_at,Faces.koszul_at]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hn : (insert j n).card = t+1 := by
      rw [card_insert_of_notMem (mem_sdiff.mp hj).2,hm.2]
    rw [Scale.cube_at,project_at,ite_eq_left (And.intro hm.1 hn),part_as_select,Nat.cast_add,Nat.cast_one,
      sub_add_eq_sub_sub]
  · rw [ite_eq_right hm]
    suffices Faces.koszul (Chart Q M) (f M) (project h (t+1) i x M) n = 0 by
      rw [this,smul_zero]
    rw [Faces.koszul_at]
    apply Finset.sum_eq_zero
    intro j hj
    have hn : ¬ (M.card = i+1 ∧ (insert j n).card = t+1) := by
      rw [card_insert_of_notMem (mem_sdiff.mp hj).2]
      omega
    rw [project_at,ite_eq_right hn,mul_zero,mul_zero]

variable (b : ℕ) (hb : Fintype.card I = b+1) (hl : LinearForms f) (h : ℕ)

def sheet (hb : Fintype.card I = b+1) (hl : LinearForms f) (h : ℕ) :
    Sheet Q (Space I A Q) (Fintype.card A) b where
  row := rows Q I A
  D := (complex hf).horizontal
  E := (complex hf).delta
  keep _ x hx M hm := by rw [LocalComplex.horiz,hx M hm,map_zero,smul_zero]
  up _ _ hx := (complex hf).toDiagram.up hx
  square := (complex hf).toDiagram.square
  anti := (complex hf).anti
  width _ hi _ hx := Diagram.beyond hb hx hi
  cell := cells Q I A h
  part _ _ _ hx := (describe.mp hx).1
  bound t _ ht x hx := by
    funext M n
    exact (describe.mp hx).2.1 M n ((card_le_univ _).trans_lt ht).ne
  lower t i x hx := mem_cells.mpr (by rw [horizontal_project hf hl,mem_cells.mp hx])
  raise t i x hx := mem_cells.mpr (by rw [vertical_project hf,mem_cells.mp hx])
  horizontal := (complex hf).grid.square
  proj := project h
  into := into h
  fix _ _ _ hx := mem_cells.mp hx
  projectD := horizontal_project hf hl h
  projectE := vertical_project hf h

lemma hom_lower (t i : ℕ) {x : Space I A Q} (hx : x ∈ cells Q I A h t (i+1)) :
    H x ∈ cells Q I A h t i := by
  obtain ⟨hv,ho,hw⟩ := describe.mp hx
  apply describe.mpr
  refine ⟨?_,?_,?_⟩
  · intro M hm
    funext n
    have hn : AtSize (i+1+1) (component n x) := fun N hN => congrFun (hv N hN) n
    exact hom_size Q hn _ hm
  · intro M n hn
    have he : component n x = 0 := funext fun N => ho N n hn
    rw [← component_at n (H x) M,H_at,he,map_zero]
    rfl
  · intro n
    rw [H_at]
    exact hom_weight Q (hw n)

lemma hom_bottom (j : ℕ) (hj : h < j) {x : Space I A Q} (hx : x ∈ cells Q I A h j 0) :
    H x = 0 := by
  obtain ⟨hv,_,hw⟩ := describe.mp hx
  apply components
  intro n
  have hn : AtSize 1 (component n x) := fun N hN => congrFun (hv N hN) n
  rw [H_at,map_zero]
  exact hom_zero Q hn (hw n) (by omega)

lemma hom_high
    (j : ℕ) (hj : Fintype.card A - b < j) (i : ℕ)
    (x : Space I A Q) (hx : x ∈ (sheet hf b hb hl h).cell (j+i) i) :
    (sheet hf b hb hl h).E (H x) + H ((sheet hf b hb hl h).E x) = x := by
  by_cases ht : Fintype.card A < j+i
  · rw [(sheet hf b hb hl h).bound _ _ ht x hx,map_zero,map_zero,map_zero,add_zero]
  have hq : i+1 < Fintype.card I := by omega
  change (complex hf).delta (H x) + H ((complex hf).delta x) = x
  apply components
  intro n
  have hn : AtSize (i+1) (component n x) :=
    fun N hN => congrFun ((describe.mp hx).1 N hN) n
  rw [map_add,delta_component,H_at,H_at,delta_component]
  exact hom_cycle Q hn hq

end Fruit.Thin.Ordered.RootSheet
end
end
