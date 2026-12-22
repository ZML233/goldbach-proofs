import Mathlib
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Parameters

/- Garden -/
section
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Garden

variable {K J : Type} [Field K] [Fintype J]
    (A : Type) [Fintype A] (α δ : J → K)

def column (S : Type) [CommRing S] [Algebra K S] (j : J) : MvPolynomial A S :=
  (∏ i : A, (X i - C (algebraMap K S (α j)))) - C (algebraMap K S (δ j))

def ideal (S : Type) [CommRing S] [Algebra K S] (M : Finset J) :
    Ideal (MvPolynomial A S) :=
  Ideal.span (column A α δ S '' (M : Set J))

abbrev Quot := MvPolynomial A K ⧸ ideal A α δ K univ

abbrev Slots (A J : Type) [Fintype A] [Fintype J] :=
  Fin (Fintype.card A - Fintype.card J)

def high (K A J : Type) [Field K] [Fintype A] [Fintype J] (u : Slots A J) :
    MvPolynomial A K :=
  (∏ i : A, (Polynomial.X - Polynomial.C (X i : MvPolynomial A K))).coeff
    (Fintype.card J + u.val)

def base : MvPolynomial (Slots A J) K →ₐ[K] Quot A α δ :=
  (Ideal.Quotient.mkₐ K (ideal A α δ K univ)).comp (aeval (high K A J))

end Fruit.Garden
end

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Garden

variable {K J S T Z : Type} [Field K] [Fintype J] [CommRing S] [Algebra K S] [CommRing T]
variable {A : Type} [Fintype A] {α δ : J → K} {M : Finset J}

abbrev Spare (M : Finset J) := {j : J // j ∉ M}
abbrev Record (A : Type) [Fintype A] (M : Finset J) := Spare M ⊕ Slots A J
abbrev World (A : Type) [Fintype A] (α δ : J → K) (S : Type) [CommRing S]
    [Algebra K S] (M : Finset J) := MvPolynomial A S ⧸ ideal A α δ S M

def poly (y : A → T) : Polynomial T :=
  ∏ i, (Polynomial.X - Polynomial.C (y i))

def offset (J : Type) [Fintype J] (u : Slots A J) := Fintype.card J + u.val

def label (A : Type) [Fintype A] (α δ : J → K) (S : Type) [CommRing S] [Algebra K S]
    (M : Finset J) : Record A M → MvPolynomial A S
  | .inl j => column A α δ S j.val
  | .inr u => (poly (X : A → MvPolynomial A S)).coeff (offset J u)

def roster (α δ : J → K) (S : Type) [CommRing S] [Algebra K S]
    (ρ : Record A M ≃ Z) : MvPolynomial Z S →+* World A α δ S M :=
  (Ideal.Quotient.mk (ideal A α δ S M)).comp
    (MvPolynomial.eval₂Hom C (label A α δ S M ∘ ρ.symm))

lemma roster_C (ρ : Record A M ≃ Z) (s : S) :
    roster α δ S ρ (C s) = Ideal.Quotient.mk (ideal A α δ S M) (C s) := by
  rw [roster,RingHom.comp_apply,eval₂Hom_C]

lemma roster_X (ρ : Record A M ≃ Z) (z : Record A M) :
    roster α δ S ρ (X (ρ z)) = Ideal.Quotient.mk (ideal A α δ S M) (label A α δ S M z) := by
  rw [roster,RingHom.comp_apply,eval₂Hom_X',Function.comp_apply,ρ.symm_apply_apply]

lemma map_poly (f : S →+* T) (y : A → S) :
    (poly y).map f = poly (f ∘ y) := by
  simp only [poly,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    Function.comp_apply]

lemma poly_renumber (y : A → T) {B : Type} [Fintype B] (e : B ≃ A) :
    poly (y ∘ e) = poly y :=
  Equiv.prod_comp e (fun t => Polynomial.X - Polynomial.C (y t))

theorem ideal_le (f : MvPolynomial A S →+* T) :
    ideal A α δ S M ≤ RingHom.ker f ↔ ∀ j ∈ M, f (column A α δ S j) = 0 := by
  rw [ideal,Ideal.span_le]
  exact ⟨fun h _ hj => h ⟨_,hj,rfl⟩,by
    rintro h _ ⟨j,hj,rfl⟩
    exact h j hj⟩

theorem comp_roster (ρ : Record A M ≃ Z) (g : MvPolynomial Z S →+* T)
    (u : World A α δ S M →+* T) :
    u.comp (roster α δ S ρ) = g ↔
      (∀ s, u (Ideal.Quotient.mk _ (C s)) = g (C s)) ∧
      ∀ z, u (Ideal.Quotient.mk _ (label A α δ S M z)) = g (X (ρ z)) := by
  constructor
  · intro he
    exact ⟨fun s => (congrArg u (roster_C ρ s).symm).trans (DFunLike.congr_fun he _),
      fun z => (congrArg u (roster_X ρ z).symm).trans (DFunLike.congr_fun he _)⟩
  rintro ⟨hc,hx⟩
  apply MvPolynomial.ringHom_ext
  · intro s
    rw [RingHom.comp_apply,roster_C,hc]
  intro z
  obtain ⟨w,rfl⟩ := ρ.surjective z
  rw [RingHom.comp_apply,roster_X,hx]

theorem same {u v : World A α δ S M →+* T}
    (hc : ∀ s : S, u (Ideal.Quotient.mk _ (C s)) = v (Ideal.Quotient.mk _ (C s)))
    (hx : ∀ i : A, u (Ideal.Quotient.mk _ (X i)) = v (Ideal.Quotient.mk _ (X i))) :
    u = v := by
  have he : u.comp (Ideal.Quotient.mk _) = v.comp (Ideal.Quotient.mk _) :=
    MvPolynomial.ringHom_ext hc hx
  exact RingHom.ext fun z => by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact DFunLike.congr_fun he x

end Fruit.Garden
end
end

/- GardenFace -/
section
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Garden

variable {I R T : Type} [CommRing R] [CommRing T]

abbrev Face (R : Type) [CommRing R] (M : Finset I) :=
  Localization.Away (∏ i ∈ M, (X i : MvPolynomial I R))

def varOn (R : Type) [CommRing R] (M : Finset I) (i : I) : Face R M :=
  algebraMap (MvPolynomial I R) (Face R M) (X i)

lemma var_unit (R : Type) [CommRing R] (M : Finset I) :
    IsUnit (∏ i ∈ M, varOn R M i) := by
  simp only [varOn,← map_prod]
  exact IsLocalization.Away.algebraMap_isUnit _

section Face
variable {M : Finset I} (f : R →+* T) (v : I → T) (hv : IsUnit (∏ i ∈ M, v i))

def fromFace (hv : IsUnit (∏ i ∈ M, v i)) : Face R M →+* T :=
  IsLocalization.Away.lift (∏ i ∈ M, (X i : MvPolynomial I R))
    (g:=eval₂Hom f v) (by simpa only [map_prod,eval₂Hom_X'] using hv)

lemma from_base (r : R) :
    fromFace f v hv (algebraMap R (Face R M) r) = f r := by
  change fromFace f v hv (algebraMap (MvPolynomial I R) (Face R M) (C r)) = _
  rw [fromFace,IsLocalization.Away.lift_eq,eval₂Hom_C]

lemma from_var (i : I) : fromFace f v hv (varOn R M i) = v i := by
  rw [varOn,fromFace,IsLocalization.Away.lift_eq,eval₂Hom_X']

theorem face_ext {g h : Face R M →+* T}
    (hr : ∀ r, g (algebraMap R (Face R M) r) = h (algebraMap R (Face R M) r))
    (hi : ∀ i, g (varOn R M i) = h (varOn R M i)) :
    g = h := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (∏ i ∈ M, (X i : MvPolynomial I R)))
  exact MvPolynomial.ringHom_ext hr hi

end Face

variable {K J : Type} [Field K] [Fintype J]
    (A : Type) [Fintype A] (α δ : J → K) (M : Finset I)

def rootOn (i : A) : Quot A α δ :=
  Ideal.Quotient.mk (ideal A α δ K univ) (X i)

abbrev chartMap : Face K M →+* Face (Quot A α δ) M :=
  fromFace (algebraMap K (Face (Quot A α δ) M)) (varOn _ M) (var_unit _ _)

def onFace : MvPolynomial A (Face K M) →ₐ[K] Face (Quot A α δ) M where
  toRingHom := eval₂Hom (chartMap A α δ M)
    (fun i => algebraMap (Quot A α δ) (Face (Quot A α δ) M) (rootOn A α δ i))
  commutes' x := by
    change eval₂Hom _ _ (C (algebraMap K (Face K M) x)) = _
    rw [eval₂Hom_C,chartMap,from_base]

theorem onFace_X (i : A) :
    onFace A α δ M (X i) =
      algebraMap (Quot A α δ) (Face (Quot A α δ) M) (rootOn A α δ i) :=
  eval₂Hom_X' _ _ _

theorem onFace_C (s : Face K M) :
    onFace A α δ M (C s) = chartMap A α δ M s := eval₂Hom_C _ _ _

theorem onFace_var (i : I) :
    onFace A α δ M (C (varOn K M i)) = varOn (Quot A α δ) M i := by
  rw [onFace_C,chartMap,from_var]

abbrev target := World A α δ (Face K M) univ
abbrev toTarget := Ideal.Quotient.mk (ideal A α δ (Face K M) univ)

lemma push_column {S : Type} [CommRing S] [Algebra K S] (j : J) :
    MvPolynomial.map (algebraMap K S) (column A α δ K j) = column A α δ S j := by
  simp [column]

lemma kill {S : Type} [CommRing S] [Algebra K S] (j : J) :
    Ideal.Quotient.mk (ideal A α δ S univ) (column A α δ S j) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,mem_univ _,rfl⟩)

def emit : Quot A α δ →+* target A α δ M :=
  Ideal.Quotient.lift _ ((toTarget A α δ M).comp (MvPolynomial.map (algebraMap K (Face K M))))
    (by
      have h : ideal A α δ K univ ≤
          RingHom.ker ((toTarget A α δ M).comp (MvPolynomial.map (algebraMap K (Face K M)))) := by
        apply (ideal_le _).mpr
        intro j _
        rw [RingHom.comp_apply,push_column]
        exact kill _ _ _ _
      exact fun _ hx => h hx)

def recover : Face (Quot A α δ) M →+* target A α δ M :=
  fromFace (emit A α δ M)
    (fun i => toTarget A α δ M (C (varOn K M i))) (by
      rw [← map_prod,← map_prod]
      exact ((var_unit _ _).map _).map _)

lemma emit_mk (x : MvPolynomial A K) :
    emit A α δ M (Ideal.Quotient.mk _ x) =
      toTarget A α δ M (MvPolynomial.map (algebraMap K (Face K M)) x) := rfl

lemma recover_root (i : A) :
    recover A α δ M (onFace A α δ M (X i)) = toTarget A α δ M (X i) := by
  rw [onFace_X,recover,from_base,rootOn,emit_mk,map_X]

lemma recover_chart : (recover A α δ M).comp (chartMap A α δ M) =
    (toTarget A α δ M).comp C := by
  apply face_ext
  · intro x
    rw [RingHom.comp_apply,chartMap,from_base,RingHom.comp_apply,
      IsScalarTower.algebraMap_apply K (Quot A α δ) (Face (Quot A α δ) M),
      recover,from_base]
    change emit A α δ M (Ideal.Quotient.mk _ (C x)) = _
    rw [emit_mk,map_C]
  intro i
  rw [RingHom.comp_apply,chartMap,from_var,recover,from_var]
  rfl

lemma recover_left : (recover A α δ M).comp (onFace A α δ M).toRingHom = toTarget A α δ M := by
  apply MvPolynomial.ringHom_ext
  · intro s
    change recover A α δ M (onFace A α δ M (C s)) = _
    rw [onFace_C]
    exact DFunLike.congr_fun (recover_chart A α δ M) s
  exact recover_root _ _ _ _

lemma land (x : MvPolynomial A K) :
    onFace A α δ M (MvPolynomial.map (algebraMap K (Face K M)) x) =
      algebraMap (Quot A α δ) (Face (Quot A α δ) M) (Ideal.Quotient.mk _ x) := by
  let q := Ideal.Quotient.mk (ideal A α δ K univ)
  have he : (onFace A α δ M).toRingHom.comp (MvPolynomial.map (algebraMap K (Face K M))) =
      (algebraMap (Quot A α δ) (Face (Quot A α δ) M)).comp q := by
    apply MvPolynomial.ringHom_ext
    · intro y
      rw [RingHom.comp_apply,map_C,RingHom.comp_apply]
      change onFace A α δ M (C _) = _
      rw [onFace_C,chartMap,from_base]
      exact IsScalarTower.algebraMap_apply K (Quot A α δ) (Face (Quot A α δ) M) y
    intro i
    rw [RingHom.comp_apply,map_X]
    exact onFace_X _ _ _ _ _
  exact DFunLike.congr_fun he x

theorem onFace_ker :
    RingHom.ker (onFace A α δ M).toRingHom =
      ideal A α δ (Face K M) univ := by
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change toTarget A α δ M x = 0
    rw [← recover_left,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]
  apply (ideal_le _).mpr
  intro j _
  change onFace A α δ M _ = 0
  rw [← push_column,land,kill,map_zero]

def returnMap : target A α δ M →+* Face (Quot A α δ) M :=
  Ideal.Quotient.lift _ (onFace A α δ M).toRingHom
    (fun x hx => RingHom.mem_ker.mp (by rw [onFace_ker]; exact hx))

lemma recover_right : (returnMap A α δ M).comp (recover A α δ M) = RingHom.id _ := by
  apply face_ext
  · intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.comp_apply,recover,from_base,emit_mk]
    exact land A α δ M y
  intro i
  rw [RingHom.comp_apply,recover,from_var]
  exact onFace_var _ _ _ _ _

theorem onFace_surjective : Function.Surjective (onFace A α δ M) := by
  intro x
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (recover A α δ M x)
  refine ⟨y,?_⟩
  have he := DFunLike.congr_fun (recover_right A α δ M) x
  rw [RingHom.comp_apply,← hy] at he
  exact he

end Fruit.Garden
end
end

/- ThinOrderedTower -/
section
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Tower

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {n : ℕ}

/-- Splitting with an ordering represents the functor of ordered
factorizations, even over nonreduced test rings. -/
def Universal (P : R[X]) (f : R →+* S) (x : Fin n → S) : Prop :=
  P.map f = ∏ i, (X - C (x i)) ∧
  ∀ (T : Type) [CommRing T] (g : R →+* T) (y : Fin n → T),
    P.map g = ∏ i, (X - C (y i)) →
      ∃! u : S →+* T, u.comp f = g ∧ ∀ i, u (x i) = y i

private lemma remove_first (P : R[X]) (f : R →+* S) (a : S) (Q : S[X])
    (hf : P.map f = (X-C a)*Q) (g : R →+* T) (y : Fin (n+1) → T)
    (h : P.map g = ∏ i, (X-C (y i))) (u : S →+* T)
    (hu : u.comp f = g) (ha : u a = y 0) :
    Q.map u = ∏ i : Fin n, (X-C (y i.succ)) := by
  have he := congrArg (fun w : S[X] => w.map u) hf
  change (P.map f).map u = ((X - C a)*Q).map u at he
  rw [Polynomial.map_map,hu,h,Fin.prod_univ_succ,Polynomial.map_mul,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,ha] at he
  have hd := congrArg (fun w : T[X] => w /ₘ (X - C (y 0))) he.symm
  simpa only [mul_divByMonic_cancel_left _ (monic_X_sub_C _)] using hd

private lemma extend_universal {P : R[X]} {Q : (AdjoinRoot P)[X]}
    (hf : P.map (AdjoinRoot.of P) = (X-C (AdjoinRoot.root P))*Q)
    (f : AdjoinRoot P →+* S) (x : Fin n → S) (h : Universal Q f x) :
    Universal P (f.comp (AdjoinRoot.of P))
      (Fin.cons (f (AdjoinRoot.root P)) x) := by
  constructor
  · rw [← Polynomial.map_map,hf,Polynomial.map_mul,Polynomial.map_sub,
      Polynomial.map_X,Polynomial.map_C,h.1,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
  · intro T _ g y hy
    have hz : P.eval₂ g (y 0) = 0 := by
      rw [Polynomial.eval₂_eq_eval_map,hy,Fin.prod_univ_succ,eval_mul,eval_sub,
        eval_X,eval_C,sub_self,zero_mul]
    let k := AdjoinRoot.lift g (y 0) hz
    have hk : k.comp (AdjoinRoot.of P) = g := AdjoinRoot.lift_comp_of hz
    have hr : k (AdjoinRoot.root P) = y 0 := AdjoinRoot.lift_root hz
    obtain ⟨u,⟨hu,hu'⟩,unique⟩ := h.2 T k (fun i => y i.succ)
      (remove_first P _ _ _ hf g y hy k hk hr)
    refine ⟨u,⟨?_,?_⟩,?_⟩
    · rw [← RingHom.comp_assoc,hu,hk]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero,← RingHom.comp_apply,hu,hr]
      · rw [Fin.cons_succ]
        exact hu' j
    · rintro v ⟨hv,hv'⟩
      apply unique
      refine ⟨AdjoinRoot.ringHom_ext ?_ ?_,?_⟩
      · rw [RingHom.comp_assoc,hv,hk]
      · rw [hr]
        simpa only [Fin.cons_zero,RingHom.comp_apply] using hv' 0
      · intro j
        simpa only [Fin.cons_succ] using hv' j.succ

/-- The successive monic root tower is finite free of rank n factorial.
Its algebra is characterized by ordered roots and an arbitrary base map. -/
theorem exists_ordered (n : ℕ) (R : Type) [CommRing R] [Nontrivial R]
    (P : R[X]) (hp : P.Monic) (hn : P.natDegree = n) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (ι : Type) (_ : Fintype ι),
      Fintype.card ι = Nat.factorial n ∧ Nonempty (Module.Basis ι R S) ∧
      ∃ x : Fin n → S, Universal P (algebraMap R S) x := by
  induction n generalizing R with
  | zero =>
    have he : P = 1 := eq_one_of_monic_natDegree_zero hp hn
    subst P
    refine ⟨R,inferInstance,Algebra.id R,Unit,inferInstance,by simp,
      ⟨Module.Basis.singleton Unit R⟩,Fin.elim0,by simp,?_⟩
    intro T _ g y _
    refine ⟨g,⟨rfl,fun i => Fin.elim0 i⟩,?_⟩
    exact fun u hu => hu.1
  | succ n ih =>
    let A := AdjoinRoot P
    have hpos : 0 < P.degree := by
      rw [degree_eq_natDegree hp.ne_zero,hn]
      exact_mod_cast Nat.succ_pos n
    letI : Nontrivial A := (AdjoinRoot.nontrivial_iff_of_monic hp).mpr hpos
    let a := AdjoinRoot.root P
    let f := AdjoinRoot.of P
    let Q := P.map f /ₘ (X-C a)
    have hf : P.map f = (X-C a)*Q :=
      (mul_divByMonic_eq_iff_isRoot.mpr (AdjoinRoot.isRoot_root P)).symm
    have hq : Q.Monic := (monic_X_sub_C a).of_mul_monic_left (by rw [← hf]; exact hp.map f)
    have hdeg : Q.natDegree = n := by
      unfold Q
      rw [natDegree_divByMonic _ (monic_X_sub_C a),hp.natDegree_map,hn,natDegree_X_sub_C]
      omega
    obtain ⟨S,inst,alg,ι,fi,hcard,⟨B⟩,x,hx⟩ := ih A Q hq hdeg
    let g := algebraMap A S
    letI : Algebra R S := (g.comp f).toAlgebra
    letI : IsScalarTower R A S := IsScalarTower.of_algebraMap_eq' rfl
    refine ⟨S,inst,inferInstance,Fin P.natDegree × ι,inferInstance,?_,
      ⟨(AdjoinRoot.powerBasisAux' hp).smulTower B⟩,_,extend_universal hf g x hx⟩
    rw [Fintype.card_prod,Fintype.card_fin,hn,hcard,Nat.factorial_succ]

end Fruit.Thin.Ordered.Tower
end

noncomputable section
open Polynomial Finset
open scoped Classical
namespace Fruit.Thin.Ordered.Tower

variable {J R : Type} [CommRing R] [Nontrivial R]

def Values (s : Finset J) (a y : J → R) (P : R[X]) : Prop :=
  P.Monic ∧ P.natDegree = s.card ∧ ∀ i ∈ s, P.eval (a i) = y i

/-- Monic interpolation remains unique over a ring containing
nilpotents as soon as the differences are units. -/
theorem interpolate (s : Finset J) (a : J → R)
    (ha : ∀ i j, i ≠ j → IsUnit (a i - a j)) (y : J → R) :
    ∃! P, Values s a y P := by
  induction s using Finset.induction_on generalizing y with
  | empty =>
    refine ⟨1,⟨monic_one,by simp,by simp⟩,?_⟩
    exact fun P h => eq_one_of_monic_natDegree_zero h.1 (by simpa using h.2.1)
  | @insert i s hi ih =>
    have hu (j : J) (hj : j ∈ s) := ha j i (by rintro rfl; exact hi hj)
    have hval (j : J) : ∃ c : R, j ∈ s → (a j-a i)*c = y j-y i := by
      by_cases hj : j ∈ s
      · have h := hu j hj
        refine ⟨↑h.unit⁻¹ * (y j-y i),fun _ => ?_⟩
        have hm : (a j-a i) * ↑h.unit⁻¹ = 1 := Units.mul_inv h.unit
        rw [← mul_assoc,hm,one_mul]
      · exact ⟨0,fun h => False.elim (hj h)⟩
    choose z hz using hval
    obtain ⟨Q,⟨hq,hdeg,hqv⟩,unique⟩ := ih z
    let G : R[X] := X-C (a i)
    have hg : G.Monic := monic_X_sub_C _
    have hgn : G.natDegree = 1 := natDegree_X_sub_C _
    have hgnq : (G*Q).natDegree = s.card+1 := by
      rw [hg.natDegree_mul hq,hdeg,hgn,Nat.add_comm]
    have hlt : (C (y i)).degree < (G*Q).degree :=
      degree_lt_degree (by rw [natDegree_C,hgnq]; omega)
    refine ⟨G*Q + C (y i),⟨(hg.mul hq).add_of_left hlt,?_,?_⟩,?_⟩
    · rw [natDegree_add_eq_left_of_degree_lt hlt,hgnq,card_insert_of_notMem hi]
    · intro j hj
      rw [eval_add,eval_mul,eval_C]
      unfold G
      rw [eval_sub,eval_X,eval_C]
      rcases mem_insert.mp hj with rfl | hj
      · rw [sub_self,zero_mul,zero_add]
      · rw [hqv j hj,hz j hj,sub_add_cancel]
    · rintro P ⟨hp,hd,hv⟩
      rw [card_insert_of_notMem hi] at hd
      let F := P - C (y i)
      have hf : F.Monic :=
        hp.sub_of_left (degree_lt_degree (by rw [natDegree_C,hd]; omega))
      have hn : F.natDegree = s.card+1 := by rw [show F = P-C (y i) from rfl,natDegree_sub_C,hd]
      have hroot : F.IsRoot (a i) := by
        rw [IsRoot,show F = P-C (y i) from rfl,eval_sub,hv i (mem_insert_self _ _),eval_C,
          sub_self]
      have hmul : G * (F /ₘ G) = F := mul_divByMonic_eq_iff_isRoot.mpr hroot
      have he : F /ₘ G = Q := by
        apply unique
        refine ⟨hg.of_mul_monic_left (by rw [hmul]; exact hf),?_,?_⟩
        · rw [natDegree_divByMonic _ hg,hn,hgn]
          omega
        · intro j hj
          apply (hu j hj).mul_right_injective
          change (a j-a i) * (F /ₘ G).eval (a j) = (a j-a i) * z j
          rw [hz j hj]
          have ht := congrArg (eval (a j)) hmul
          simpa only [G,F,eval_mul,eval_sub,eval_C,eval_X,hv j (mem_insert_of_mem hj)] using ht
      rw [he] at hmul
      exact (sub_eq_iff_eq_add.mp hmul.symm)

end Fruit.Thin.Ordered.Tower
end

open Polynomial Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Tower

variable {K B : Type} [Field K] [Fintype B]
    {r : ℕ}

private lemma unit_nodes (α : B → K) (hα : Function.Injective α)
    (T : Type) [CommRing T] [Algebra K T] (i j : B) (h : i ≠ j) :
    IsUnit (algebraMap K T (α i) - algebraMap K T (α j)) := by
  rw [← map_sub]
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hα.ne h))).map _

lemma eval_roots {T : Type} [CommRing T] (x : Fin r → T) (a : T) :
    (∏ i, (X - C (x i))).eval a = (-1 : T)^r * ∏ i, (x i - a) := by
  rw [eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  have h (i : Fin r) : a - x i = (-1 : T) * (x i - a) := by ring
  simp only [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

variable {T : Type} [CommRing T] [Nontrivial T] {b : ℕ}

lemma high_eq (P : T[X]) (hp : P.Monic) (hd : P.natDegree = r)
    (j : ℕ) (hj : r ≤ j) : P.coeff j = if j = r then 1 else 0 := by
  subst r
  rcases hj.eq_or_lt with he | hl
  · subst j
    rw [ite_eq_left rfl,hp.coeff_natDegree]
  · rw [ite_eq_right hl.ne',coeff_eq_zero_of_natDegree_lt hl]

/-- Values at b nodes and all coefficients from b up determine a
polynomial over every test algebra. -/
lemma unique_nodes (a : B → T) (ha : ∀ i j, i ≠ j → IsUnit (a i-a j))
    (P Q : T[X]) (he : ∀ i, P.eval (a i) = Q.eval (a i))
    (hc : ∀ k ≥ Fintype.card B, P.coeff k = Q.coeff k) : P = Q := by
  let b := Fintype.card B
  have hd : (P-Q).degree < (b : ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [coeff_sub,hc k hk,sub_self]
  let Y := (X : T[X])^b
  have hdeg : Y.degree = b := degree_X_pow _
  have h1 : Values univ a (fun i => a i^b) (Y+(P-Q)) := by
    refine ⟨monic_X_pow_add hd,?_,?_⟩
    · rw [natDegree_add_eq_left_of_degree_lt (show (P-Q).degree < Y.degree by rw [hdeg]; exact hd),card_univ]
      exact natDegree_X_pow _
    · intro i _
      rw [eval_add,eval_sub,he i,sub_self,add_zero]
      simp [Y]
  have h2 : Values univ a (fun i => a i^b) Y :=
    ⟨monic_X_pow _,by rw [card_univ]; exact natDegree_X_pow _,by simp [Y]⟩
  have h := (interpolate univ a ha (fun i => a i^b)).unique h1 h2
  exact sub_eq_zero.mp (add_left_cancel (h.trans (add_zero Y).symm))

def high (b r : ℕ) (z : Fin (r-b) → T) : T[X] :=
  ∑ i, C (z i) * X^(b+i.val)

private lemma high_degree (z : Fin (r-b) → T) : (high b r z).degree < (r : ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [high,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

private lemma high_coeff (z : Fin (r-b) → T) (i : Fin (r-b)) :
    (high b r z).coeff (b+i.val) = z i := by
  rw [high,finsetSum_coeff,sum_eq_single_of_mem i (mem_univ i)]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right (fun e => hj (Fin.ext (Nat.add_left_cancel e).symm))]

lemma prescribe (a : B → T) (ha : ∀ i j, i ≠ j → IsUnit (a i-a j))
    (hr : Fintype.card B ≤ r) (β : B → T) (z : Fin (r-Fintype.card B) → T) :
    ∃ P : T[X], P.Monic ∧ P.natDegree = r ∧ (∀ i, P.eval (a i) = β i) ∧
      ∀ i : Fin (r-Fintype.card B), P.coeff (Fintype.card B+i.val) = z i := by
  let b := Fintype.card B
  let U := X^r + high b r z
  obtain ⟨Q,⟨hq,hn,he⟩,_⟩ := interpolate univ a ha
    (fun i => β i - U.eval (a i) + a i^b)
  rw [card_univ] at hn
  let V := Q-X^b
  have hv : V.degree < (b : ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [show V = Q-X^b from rfl,coeff_sub,high_eq Q hq hn k hk,coeff_X_pow,sub_self]
  have hu : U.degree = (r : ℕ) := by
    unfold U
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact high_degree _),degree_X_pow]
  have hlt : V.degree < U.degree := by
    rw [hu]
    exact hv.trans_le (by exact_mod_cast hr)
  refine ⟨U+V,(monic_X_pow_add (high_degree z)).add_of_left hlt,?_,?_,?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt hlt,natDegree_eq_of_degree_eq_some hu]
  · intro i
    rw [eval_add,show V = Q-X^b from rfl,eval_sub,he i (mem_univ i),eval_pow,eval_X]
    change U.eval (a i) + ((β i - U.eval (a i) + a i^b) - a i^b) = β i
    rw [add_sub_cancel_right,add_comm,sub_add_cancel]
  · intro i
    have hv' := (degree_lt_iff_coeff_zero V b).mp hv (b+i.val) (by omega)
    change (U + V).coeff (b+i.val) = _
    rw [coeff_add,hv',add_zero,show U = X^r + high b r z from rfl,coeff_add,coeff_X_pow,
      ite_eq_right (by unfold b; omega),zero_add,high_coeff]

def Schedule (α β : B → K) (r : ℕ)
    (P : (MvPolynomial (Fin (r-Fintype.card B)) K)[X]) : Prop :=
  P.Monic ∧ P.natDegree = r ∧
  ∀ (R : Type) [CommRing R] [Algebra K R]
    (g : MvPolynomial (Fin (r-Fintype.card B)) K →ₐ[K] R) (x : Fin r → R),
    P.map g.toRingHom = ∏ i, (X-C (x i)) ↔
      (∀ j, ∏ i, (x i - algebraMap K R (α j)) = algebraMap K R (β j)) ∧
      ∀ j : Fin (r-Fintype.card B),
        (∏ i, (X-C (x i))).coeff (Fintype.card B+j.val) = g (MvPolynomial.X j)

/-- Only the retained nodes occur. The missing parameters are high
coefficients, so even small finite fields need no extra points. -/
theorem schedule (α : B → K) (hα : Function.Injective α) (β : B → K)
    (hr : Fintype.card B ≤ r) : ∃ P, Schedule α β r P := by
  let D := MvPolynomial (Fin (r-Fintype.card B)) K
  let a := fun i => algebraMap K D (α i)
  obtain ⟨P,hp,hd,hv,hc⟩ := prescribe a (unit_nodes α hα D) hr
    (fun i => (-1 : D)^r * algebraMap K D (β i)) MvPolynomial.X
  refine ⟨P,hp,hd,?_⟩
  intro R inst alg g x
  let a' := fun i => algebraMap K R (α i)
  let Q := ∏ i, (X - C (x i))
  have he (i : B) : (P.map g.toRingHom).eval (a' i) =
      (-1 : R)^r * algebraMap K R (β i) := by
    have hw : g.toRingHom (a i) = a' i := g.commutes (α i)
    rw [← hw,eval_map_apply,hv,map_mul,map_pow,map_neg,map_one]
    exact congrArg ((-1 : R)^r * ·) (g.commutes _)
  have he' (j : Fin (r-Fintype.card B)) :
      (P.map g.toRingHom).coeff (Fintype.card B+j.val) = g (MvPolynomial.X j) := by
    rw [coeff_map,hc]
    rfl
  constructor
  · intro h
    refine ⟨?_,fun i => by rw [← h]; exact he' i⟩
    intro j
    apply ((isUnit_one.neg : IsUnit (-1 : R)).pow r).mul_right_injective
    exact (eval_roots x (a' j)).symm.trans
      ((congrArg (eval (a' j)) h.symm).trans (he j))
  · rintro ⟨hy,hz⟩
    rcases subsingleton_or_nontrivial R with hsub | hn
    · exact Subsingleton.elim _ _
    have hq : Q.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)
    have hqn : Q.natDegree = r := by
      unfold Q
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))]
      simp
    apply unique_nodes a' (unit_nodes α hα R)
    · intro i
      rw [he,eval_roots]
      exact congrArg ((-1 : R)^r * ·) (hy i).symm
    · intro k hk
      by_cases hkr : r ≤ k
      · exact (high_eq _ (hp.map g.toRingHom) ((hp.natDegree_map _).trans hd) k hkr).trans
          (high_eq Q hq hqn k hkr).symm
      · let j : Fin (r-Fintype.card B) := ⟨k-Fintype.card B,by omega⟩
        rw [show k = Fintype.card B+j.val by unfold j; simp [Nat.add_sub_of_le hk]]
        exact (he' j).trans (hz j).symm

end Fruit.Thin.Ordered.Tower
end
end

/- GardenSplit -/
section
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Garden
open Thin.Ordered.Tower (Universal)

variable {K J S T Z : Type} [Field K] [Fintype J] [CommRing S] [Algebra K S] [CommRing T]
variable {A : Type} [Fintype A] {α δ : J → K} {M : Finset J}

def nodes (S : Type) [CommRing S] [Algebra K S] (α : J → K) (j : J) : MvPolynomial A S :=
  C (algebraMap K S (α j))

omit [Fintype A] [Fintype J] in
lemma nodes_unit (S : Type) [CommRing S] [Algebra K S] (hα : Function.Injective α)
    (i j : J) (hne : i ≠ j) : IsUnit (nodes (A:=A) S α i - nodes S α j) := by
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hα.ne hne))).map (algebraMap K S)
  rw [map_sub] at hu
  rw [nodes,nodes,← map_sub]
  exact hu.map _

def declared (α δ : J → K) (S : Type) [CommRing S] [Algebra K S]
    (ρ : Record A M ≃ Z) (j : J) : MvPolynomial Z S :=
  (if hj : j ∈ M then 0 else X (ρ (.inl ⟨j,hj⟩))) + nodes S δ j

def Presents (α δ : J → K) (S : Type) [CommRing S] [Algebra K S]
    (ρ : Record A M ≃ Z) (P : Polynomial (MvPolynomial Z S)) : Prop :=
  P.Monic ∧ P.natDegree = Fintype.card A ∧
  ∀ (T : Type) [CommRing T] (g : MvPolynomial Z S →+* T) (f : MvPolynomial A S →+* T),
    (∀ s, f (C s) = g (C s)) →
    (P.map g = poly (f ∘ X) ↔ ideal A α δ S M ≤ RingHom.ker f ∧
      ∀ z, f (label A α δ S M z) = g (X (ρ z)))

lemma poly_eval (f : MvPolynomial A S →+* T) (a : S) :
    (poly (f ∘ X)).eval (f (C a)) =
      (-1:T)^Fintype.card A * ∏ i : A, (f (X i) - f (C a)) := by
  rw [poly,Polynomial.eval_prod]
  simp only [Function.comp_apply,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have he (i : A) : f (C a) - f (X i) = -(f (X i) - f (C a)) := (neg_sub _ _).symm
  simp only [he,Finset.prod_neg,Finset.card_univ]

lemma label_high (f : MvPolynomial A S →+* T) (u : Slots A J) :
    f (label A α δ S M (.inr u)) = (poly (f ∘ X)).coeff (offset J u) := by
  rw [label,← map_poly,Polynomial.coeff_map]

lemma column_eval (f : MvPolynomial A S →+* T) (j : J) :
    (poly (f ∘ X)).eval (f (nodes S α j)) =
      (-1:T)^Fintype.card A * (f (column A α δ S j) + f (nodes S δ j)) := by
  rw [column,nodes,nodes,poly_eval,map_sub,sub_add_cancel,map_prod]
  simp only [map_sub]

theorem split_spec (ρ : Record A M ≃ Z) {P : Polynomial (MvPolynomial Z S)}
    (hp : P.Monic) (hn : P.natDegree = Fintype.card A)
    (hv : ∀ j, P.eval (nodes S α j) = (-1 : MvPolynomial Z S)^Fintype.card A *
      declared α δ S ρ j)
    (hw : ∀ u : Slots A J, P.coeff (offset J u) = X (ρ (.inr u)))
    (hα : Function.Injective α) : Presents α δ S ρ P := by
  refine ⟨hp,hn,?_⟩
  intro T inst g f hf
  have eval_match (j : J) :
      (P.map g).eval (f (nodes S α j)) = (poly (f ∘ X)).eval (f (nodes S α j)) ↔
      f (column A α δ S j) = if hj : j ∈ M then 0 else g (X (ρ (.inl ⟨j,hj⟩))) := by
    rw [column_eval (δ:=δ)]
    have hn₁ : f (nodes S α j) = g (nodes S α j) := hf _
    have hn₂ : f (nodes S δ j) = g (nodes S δ j) := hf _
    rw [hn₁,Polynomial.eval_map_apply,hv,map_mul,map_pow,map_neg,map_one,
      declared,map_add,hn₂,((isUnit_one.neg : IsUnit (-1:T)).pow (Fintype.card A)).mul_right_injective.eq_iff,add_left_inj]
    by_cases hj : j ∈ M <;> simp [hj,eq_comm]
  have high_match (u : Slots A J) : (P.map g).coeff (offset J u) = g (X (ρ (.inr u))) := by
    rw [Polynomial.coeff_map,hw]
  rw [ideal_le]
  constructor
  · intro he
    constructor
    · intro j hj
      simpa [hj] using (eval_match j).mp (by rw [he])
    rintro (j|u)
    · simpa [label,j.property] using (eval_match j.val).mp (by rw [he])
    rw [label_high,← he,high_match]
  rintro ⟨hm,hg⟩
  rcases subsingleton_or_nontrivial T with hsub|hnon
  · exact Subsingleton.elim _ _
  apply Thin.Ordered.Tower.unique_nodes (fun j => f (nodes S α j))
    (fun i j hij => by rw [← map_sub]; exact (nodes_unit S hα i j hij).map _)
  · intro j
    rw [eval_match]
    by_cases hj : j ∈ M
    · simpa [hj] using hm j hj
    simpa [hj,label] using hg (.inl ⟨j,hj⟩)
  intro l hl
  by_cases ht : Fintype.card A ≤ l
  · have hu : (poly (f ∘ X)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    have hd : (poly (f ∘ X)).natDegree = Fintype.card A := by
      rw [poly,Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C ((f ∘ X) i))]
      simp
    rw [Thin.Ordered.Tower.high_eq _ (hp.map g) ((hp.natDegree_map g).trans hn) l ht,
      Thin.Ordered.Tower.high_eq _ hu hd l ht]
  let u : Slots A J := ⟨l-Fintype.card J,by omega⟩
  have hco : ((poly (f ∘ X)).coeff (offset J u)) = (P.map g).coeff (offset J u) := by
    rw [← label_high (M:=M) (α:=α) (δ:=δ),hg,high_match]
  rw [show offset J u = l from Nat.add_sub_of_le hl] at hco
  exact hco.symm

theorem exists_presentation (ρ : Record A M ≃ Z) (δ : J → K) [Nontrivial S]
    (hα : Function.Injective α) (hr : Fintype.card J ≤ Fintype.card A) :
    ∃ P, Presents α δ S ρ P := by
  obtain ⟨P,hp,hn,hv,hw⟩ := Thin.Ordered.Tower.prescribe (nodes (A:=Z) S α)
    (nodes_unit S hα) hr (fun j => (-1 : MvPolynomial Z S)^Fintype.card A * declared α δ S ρ j)
    (fun u => X (ρ (.inr u)))
  exact ⟨P,split_spec ρ hp hn hv hw hα⟩

end Fruit.Garden
end

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Garden
open Thin.Ordered.Tower (Universal)

variable {K J S T Z : Type} [Field K] [Fintype J] [CommRing S] [Algebra K S] [CommRing T]
variable {A : Type} [Fintype A] {α δ : J → K} {M : Finset J}
variable {ρ : Record A M ≃ Z} {P : Polynomial (MvPolynomial Z S)}

theorem universal (h : Presents α δ S ρ P) :
    ∃ x : Fin (Fintype.card A) → World A α δ S M, Universal P (roster α δ S ρ) x := by
  let e := Fintype.equivFin A
  let q := Ideal.Quotient.mk (ideal A α δ S M)
  refine ⟨(q ∘ X) ∘ e.symm,?_,?_⟩
  · change P.map (roster α δ S ρ) = poly ((q ∘ X) ∘ e.symm)
    rw [poly_renumber]
    apply (h.2.2 _ (roster α δ S ρ) q (fun s => (roster_C ρ s).symm)).mpr
    exact ⟨fun _ hm => Ideal.Quotient.eq_zero_iff_mem.mpr hm,fun z => (roster_X ρ z).symm⟩
  intro T inst g y hy
  let f : MvPolynomial A S →+* T := eval₂Hom (g.comp C) (y ∘ e)
  have hf (s) : f (C s) = g (C s) := eval₂Hom_C _ _ _
  have hx (i : A) : f (X i) = y (e i) := eval₂Hom_X' _ _ _
  have hp : P.map g = poly (f ∘ X) := by
    rw [show f ∘ X = y ∘ e from funext hx,poly_renumber]
    exact hy
  obtain ⟨hm,hz⟩ := (h.2.2 T g f hf).mp hp
  let u := Ideal.Quotient.lift (ideal A α δ S M) f (fun _ hx => hm hx)
  have hu : u.comp (roster α δ S ρ) = g := (comp_roster _ _ _).mpr ⟨hf,hz⟩
  refine ⟨u,⟨hu,?_⟩,?_⟩
  · intro i
    change f (X (e.symm i)) = y i
    rw [hx,e.apply_symm_apply]
  rintro v ⟨hv,he⟩
  apply same
  · intro s
    exact ((comp_roster ρ g v).mp hv).1 s |>.trans (hf s).symm
  intro i
  have he' := he (e i)
  simp only [Function.comp_apply,e.symm_apply_apply] at he'
  exact he'.trans (hx i).symm

section Universal

variable {R U V : Type} [CommRing R] [CommRing U] [CommRing V]
variable {F : Polynomial R} {l : ℕ} {f : R →+* U} {g : R →+* V}
variable {x : Fin l → U} {y : Fin l → V}

lemma fixed (hh : Universal F f x) (u : U →+* U)
    (hf : u.comp f = f) (hx : ∀ i, u (x i) = x i) : u = RingHom.id U :=
  (hh.2 U f x hh.1).unique ⟨hf,hx⟩ ⟨rfl,fun _ => rfl⟩

lemma equivalence (hx : Universal F f x) (hy : Universal F g y) :
    ∃ u : U →+* V, u.comp f = g ∧ Function.Bijective u := by
  obtain ⟨u,⟨hu,he⟩,_⟩ := hx.2 V g y hy.1
  obtain ⟨v,⟨hv,hd⟩,_⟩ := hy.2 U f x hx.1
  have h₁ : v.comp u = RingHom.id U := by
    apply fixed hx
    · rw [RingHom.comp_assoc,hu,hv]
    intro i
    rw [RingHom.comp_apply,he,hd]
  have h₂ : u.comp v = RingHom.id V := by
    apply fixed hy
    · rw [RingHom.comp_assoc,hv,hu]
    intro i
    rw [RingHom.comp_apply,hd,he]
  exact ⟨u,hu,Function.bijective_iff_has_inverse.mpr
    ⟨v,fun x => DFunLike.congr_fun h₁ x,fun x => DFunLike.congr_fun h₂ x⟩⟩

lemma free_of_universal [Algebra R U] [Nontrivial R] (hf : F.Monic) (hn : F.natDegree = l)
    (hx : Universal F (algebraMap R U) x) : Module.Free R U := by
  obtain ⟨V,hV,aV,ι,hi,_,⟨b⟩,y,hy⟩ := Thin.Ordered.Tower.exists_ordered l R F hf hn
  obtain ⟨u,hu,hb⟩ := equivalence hy hx
  let L : V →ₗ[R] U := {
    toFun := u
    map_add' := map_add u
    map_smul' := by
      intro r v
      rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def,map_mul]
      exact congrArg (· * u v) (DFunLike.congr_fun hu r) }
  exact Module.Free.of_basis (b.map (LinearEquiv.ofBijective L hb))

end Universal

abbrev FreeBy {R U : Type} [CommRing R] [CommRing U] (f : R →+* U) : Prop :=
  letI : Algebra R U := f.toAlgebra
  Module.Free R U

lemma universal_free {R U : Type} [CommRing R] [CommRing U] [Nontrivial R]
    {F : Polynomial R} {l : ℕ} (f : R →+* U) {x : Fin l → U}
    (hf : F.Monic) (hn : F.natDegree = l) (hx : Universal F f x) : FreeBy f := by
  letI : Algebra R U := f.toAlgebra
  exact free_of_universal hf hn hx

lemma regular_var {U : Type} [CommRing U] (f : MvPolynomial Z S →+* U)
    (hf : FreeBy f) (z : Z) (u : U) (h : f (X z) * u = 0) : u = 0 := by
  letI : Algebra (MvPolynomial Z S) U := f.toAlgebra
  letI : Module.Free (MvPolynomial Z S) U := hf
  let g := Module.Free.chooseBasis (MvPolynomial Z S) U
  have hx : (X z : MvPolynomial Z S) • u = 0 := h
  apply g.repr.injective
  rw [map_zero]
  replace hx := congrArg g.repr hx
  rw [map_smul,map_zero] at hx
  apply Finsupp.ext
  intro i
  apply (MvPolynomial.X_mul_cancel_left_iff (i:=z)).mp
  rw [Finsupp.zero_apply,mul_zero]
  exact DFunLike.congr_fun hx i

theorem all_free (α δ : J → K) (hα : Function.Injective α)
    (hr : Fintype.card J ≤ Fintype.card A) (S : Type) [CommRing S] [Algebra K S]
    [Nontrivial S] (ρ : Record A M ≃ Z) :
    FreeBy (roster α δ S ρ) := by
  obtain ⟨P,hp⟩ := exists_presentation (S:=S) ρ δ hα hr
  obtain ⟨x,hx⟩ := universal hp
  exact universal_free _ hp.1 hp.2.1 hx

theorem regular {K J : Type} [Field K] [Fintype J]
    (A : Type) [Fintype A] (α δ : J → K)
    (hα : Function.Injective α) (hr : Fintype.card J ≤ Fintype.card A)
    (S : Type) [CommRing S] [Algebra K S]
    (M : Finset J) (j : J) (hj : j ∉ M) (x : MvPolynomial A S) :
    column A α δ S j * x ∈ ideal A α δ S M → x ∈ ideal A α δ S M := by
  intro h
  rcases subsingleton_or_nontrivial S with hsub|hnon
  · rw [Subsingleton.elim x 0]
    exact Ideal.zero_mem _
  let ρ := Equiv.refl (Record A M)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  let z : Record A M := .inl ⟨j,hj⟩
  apply regular_var (roster α δ S ρ) (all_free α δ hα hr S ρ) (ρ z)
  rw [roster_X,← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

theorem free {K J : Type} [Field K] [Fintype J]
    (A : Type) [Fintype A] (α δ : J → K)
    (hα : Function.Injective α) (hr : Fintype.card J ≤ Fintype.card A) :
    FreeBy (base A α δ).toRingHom := by
  letI : IsEmpty (Spare (univ : Finset J)) := ⟨fun i => i.property (mem_univ _)⟩
  let ρ : Record A (univ : Finset J) ≃ Slots A J := Equiv.emptySum _ _
  have he : (base A α δ).toRingHom = roster α δ K ρ := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [roster_C]
      change Ideal.Quotient.mk _ (aeval (high K A J) (C x)) = _
      rw [aeval_C]
      rfl
    intro u
    have hx : (base A α δ).toRingHom (X u) =
        Ideal.Quotient.mk _ (high K A J u) := by
      change Ideal.Quotient.mk _ (aeval (high K A J) (X u)) = _
      rw [aeval_X]
    rw [hx]
    exact (roster_X ρ (.inr u)).symm
  rw [he]
  exact all_free α δ hα hr K ρ

end Fruit.Garden
end
end

/- GardenDepth -/
section
open Finset MvPolynomial Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Garden

section Roots

variable {K J : Type} [Field K] [Fintype J]
    (A : Type) [Fintype A] (α δ : J → K)

theorem rootOn_eq (j : J) :
    ∏ t, (rootOn A α δ t - algebraMap K (Quot A α δ) (α j)) =
      algebraMap K (Quot A α δ) (δ j) := by
  let q := Ideal.Quotient.mkₐ K (ideal A α δ K univ)
  have h : q ((∏ i : A, (X i - algebraMap K (MvPolynomial A K) (α j))) -
      algebraMap K (MvPolynomial A K) (δ j)) = 0 := kill A α δ j
  rw [map_sub,map_prod,AlgHom.commutes,sub_eq_zero] at h
  simp only [map_sub,AlgHom.commutes] at h
  exact h

theorem rootOn_gen :
    Algebra.adjoin K (Set.range (rootOn A α δ)) = ⊤ := by
  let q := Ideal.Quotient.mkₐ K (ideal A α δ K univ)
  change Algebra.adjoin K (Set.range (q ∘ X)) = ⊤
  rw [Set.range_comp,Algebra.adjoin_image,MvPolynomial.adjoin_range_X,
    Algebra.map_top,AlgHom.range_eq_top]
  exact Ideal.Quotient.mk_surjective

end Roots

section Scalars

variable {R Q U : Type} [CommRing R] [CommRing Q] [AddCommGroup U] [Module Q U]
    [Module R U] {b : ℕ} (C : Atlas R U b)

def annihilators (hkeep : ∀ c : Q, ∀ i, ∀ z ∈ C.row i, c • z ∈ C.row i)
    (hd : ∀ c : Q, ∀ z, C.D (c • z) = c • C.D z) : Ideal Q := by
  let W := {a : Q | ∀ i, ∀ z ∈ C.row i, C.D z = 0 → ∃ y ∈ C.row i, C.D y = a • z}
  refine ⟨⟨⟨W, ?_⟩, ?_⟩, ?_⟩
  · intro a b ha hb i z hz h
    obtain ⟨u,hu,eu⟩ := ha i z hz h
    obtain ⟨v,hv,ev⟩ := hb i z hz h
    exact ⟨u+v,(C.row i).add_mem hu hv,by rw [map_add,eu,ev,add_smul]⟩
  · intro i z _ _
    exact ⟨0,zero_mem _,by rw [map_zero,zero_smul]⟩
  · intro c a ha i z hz h
    obtain ⟨u,hu,eu⟩ := ha i z hz h
    exact ⟨c • u,hkeep _ _ _ hu,by rw [hd,eu,smul_eq_mul,mul_smul]⟩

end Scalars

theorem depth {K J A Q U L : Type} [Field K] [Fintype A] [Fintype J]
    [CommRing Q] [Algebra K Q] [AddCommGroup U] [Module Q U]
    [Module (MvPolynomial (Fin (Fintype.card A - Fintype.card J)) K) U]
    (C : Sheet (MvPolynomial (Fin (Fintype.card A - Fintype.card J)) K)
      U (Fintype.card A) (Fintype.card J))
    (basis : Module.Basis L
      (MvPolynomial (Fin (Fintype.card A - Fintype.card J)) K) U)
    (hh : C.High (Fintype.card A - Fintype.card J))
    (g : MvPolynomial (Fin (Fintype.card A - Fintype.card J)) K →ₐ[K] Q)
    (hs : ∀ a z, g a • z = a • (z : U))
    (hkeep : ∀ c : Q, ∀ i, ∀ z ∈ C.row i, c • z ∈ C.row i)
    (hd : ∀ c : Q, ∀ z, C.D (c • z) = c • C.D z)
    (x : A → Q) (α δ : J → K) (hα : Function.Injective α)
    (he : ∀ j, ∏ t, (x t - algebraMap K Q (α j)) = algebraMap K Q (δ j))
    (hgen : Algebra.adjoin K (Set.range x) = ⊤)
    (hkill : ∀ s : Fin (Fintype.card J + 1) → A, ∀ i,
      ∀ z ∈ C.row i, C.D z = 0 → ∃ y ∈ C.row i, C.D y =
        (Matrix.vandermonde (fun j => x (s j))).det • z)
    (i : ℕ) (z : ℕ → U) (hz : z ∈ C.diagonal (i+1)) (hcycle : C.total z = 0) :
    ∃ y ∈ C.diagonal (i+2), C.total y = z := by
  let H := Fintype.card A - Fintype.card J
  by_cases h : H = 0
  · have hn : H < i+1 := by omega
    have hm : C.total z ∈ Sheet.levels U (⊥ : Ideal (MvPolynomial (Fin H) K)) := by
      rw [hcycle]
      exact zero_mem _
    obtain ⟨y,hy,heq⟩ := C.high_exact hh hn z hz hm
    refine ⟨y,hy,?_⟩
    apply Eq.symm
    apply sub_eq_zero.mp
    funext l
    have ht := Sheet.in_levels.mp heq l
    rw [cutBy_bot basis] at ht
    exact ht
  let w (j : ℕ) : Fin H := if h' : j < H then ⟨j,h'⟩ else ⟨0,Nat.pos_of_ne_zero h⟩
  have hw : ∀ j < H, ∀ l < j, w l ≠ w j := by
    intro j hj l hl e
    have e' := congrArg Fin.val e
    simp only [w,dite_eq_left (hl.trans hj),dite_eq_left hj] at e'
    exact hl.ne e'
  let I := annihilators C.toAtlas hkeep hd
  let T := Q ⧸ I
  let q := Ideal.Quotient.mkₐ K I
  have hk (a : MvPolynomial (Fin H) K) (ha : (q.comp g) a = 0) :
      C.toAtlas.LocalKill a := by
    have hmem : g a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ha
    intro l u hu hdu
    obtain ⟨v,hv,ev⟩ := hmem l u hu hdu
    exact ⟨v,hv,ev.trans (hs a u)⟩
  let e := (Fintype.equivFin J).symm
  have hi : Function.Injective (α ∘ e) := hα.comp e.injective
  have hr (j : Fin (Fintype.card J)) :
      ∏ t, ((q ∘ x) t - algebraMap K T ((α ∘ e) j)) =
        algebraMap K T ((δ ∘ e) j) := by
    simpa only [Function.comp_apply,map_prod,map_sub,AlgHom.commutes] using congrArg q (he (e j))
  have hm : Minors (Fintype.card J) (q ∘ x) := by
    intro s
    have hv : q (Matrix.vandermonde (fun j => x (s j))).det = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (show _ ∈ I from hkill s)
    simpa only [Function.comp_apply,Matrix.det_vandermonde,map_prod,map_sub] using hv
  have hg : Algebra.adjoin K (Set.range (q ∘ x)) = ⊤ := by
    rw [Set.range_comp,Algebra.adjoin_image,hgen,Algebra.map_top,AlgHom.range_eq_top]
    exact Ideal.Quotient.mk_surjective
  exact C.positive basis w hw (Nat.sub_le _ _) hh (q.comp g) hk hi hr hm hg i z hz hcycle

end Fruit.Garden
end

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Fruit.Garden

section Determinants

variable {S T : Type} [CommRing S] [CommRing T] {b : ℕ}

theorem expand_eval (f : S →+* T) {P : S[X]} (hp : P.natDegree ≤ b) (x : S) :
    ∑ i : Fin (b+1), (f x)^i.val * f (P.coeff i.val) = f (P.eval x) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp),map_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => f (P.coeff i * x ^ i))]
  exact sum_congr rfl fun i _ => by rw [map_mul,map_pow,mul_comm]

theorem minor_of_eval {P : S[X]} (hp : P.natDegree ≤ b) {a : S}
    (hu : IsUnit (P.eval a)) (x : Fin (b+1) → S) (I : Ideal S)
    (he : ∀ j, P.eval (x j) ∈ I) :
    (Matrix.vandermonde x).det ∈ I := by
  let f := Ideal.Quotient.mk I
  let M := Matrix.vandermonde (fun i => f (x i))
  let v : Fin (b+1) → S ⧸ I := fun i => f (P.coeff i.val)
  have h : M.mulVec v = 0 := by
    funext i
    rw [Matrix.mulVec_apply_eq_sum]
    exact (expand_eval f hp (x i)).trans (Ideal.Quotient.eq_zero_iff_mem.mpr (he i))
  have hz : M.det • v = 0 := by
    have hv := congrArg M.adjugate.mulVec h
    rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hv
  have hm : M.det = 0 := by
    apply (hu.map f).mul_right_cancel
    rw [zero_mul,← expand_eval f hp,Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hi : M.det * f (P.coeff i.val) = 0 := congrFun hz i
    rw [mul_left_comm,hi,mul_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [M,Matrix.det_vandermonde,map_prod,map_sub,f] using hm

end Determinants

end Fruit.Garden
end
end

/- GardenFinish -/
section
open Finset Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Garden

section ChangeRing

variable {Q U : Type} [CommRing Q] [AddCommGroup U] [Module Q U]
variable {r b : ℕ} (R : Type) [CommRing R] [Algebra R Q] [Module R U] [IsScalarTower R Q U]

def restrictSheet (C : Sheet Q U r b) : Sheet R U r b where
  row i := (C.row i).restrictScalars R
  D := C.D.restrictScalars R
  E := C.E.restrictScalars R
  keep := C.keep
  up := C.up
  square := C.square
  anti := C.anti
  width := C.width
  cell j i := (C.cell j i).restrictScalars R
  part j i := by
    intro x h
    exact C.part j i h
  bound := C.bound
  lower := C.lower
  raise := C.raise
  horizontal := C.horizontal
  proj j i := (C.proj j i).restrictScalars R
  into := C.into
  fix := C.fix
  projectD := C.projectD
  projectE := C.projectE

lemma restrict_total (C : Sheet Q U r b) (x : ℕ → U) :
    (restrictSheet R C).total x = C.total x := by
  funext i
  cases i <;> rfl

lemma restrict_high (C : Sheet Q U r b) (H : Module.End Q U)
    (hz : ∀ j, r-b < j → ∀ z ∈ C.cell j 0, H z = 0)
    (hl : ∀ j, r-b < j → ∀ i, ∀ z ∈ C.cell (j+(i+1)) (i+1), H z ∈ C.cell (j+(i+1)) i)
    (hc : ∀ j, r-b < j → ∀ i, ∀ z ∈ C.cell (j+i) i, C.E (H z) + H (C.E z) = z) :
    (restrictSheet R C).High (r-b) := by
  intro I j hj
  constructor
  · intro x hx h
    have he : H (C.E x) = x := by
      have e := hc j hj 0 x hx
      rw [hz j hj x hx,map_zero,zero_add] at e
      exact e
    rw [← he]
    exact cutBy_map (H.restrictScalars R) h
  intro i x hx h
  refine ⟨H x,hl j hj i x hx,?_⟩
  change x - C.E (H x) ∈ cutBy U I
  have he : x - C.E (H x) = H (C.E x) :=
    sub_eq_iff_eq_add'.mpr (hc j hj (i+1) x hx).symm
  rw [he]
  exact cutBy_map (H.restrictScalars R) h

end ChangeRing

section

variable {K J A Q U : Type} [Field K] [Fintype A] [Fintype J]
  [CommRing Q] [Algebra K Q] [AddCommGroup U] [Module Q U] [Module.Free Q U]

theorem from_free (C : Sheet Q U (Fintype.card A) (Fintype.card J))
    (g : MvPolynomial (Slots A J) K →ₐ[K] Q) (hg : FreeBy g.toRingHom)
    (H : Module.End Q U)
    (hz : ∀ j, Fintype.card A - Fintype.card J < j →
      ∀ z ∈ C.cell j 0, H z = 0)
    (hl : ∀ j, Fintype.card A - Fintype.card J < j → ∀ i,
      ∀ z ∈ C.cell (j+(i+1)) (i+1), H z ∈ C.cell (j+(i+1)) i)
    (hc : ∀ j, Fintype.card A - Fintype.card J < j → ∀ i,
      ∀ z ∈ C.cell (j+i) i, C.E (H z) + H (C.E z) = z)
    (x : A → Q) (α δ : J → K) (hα : Function.Injective α)
    (he : ∀ j, ∏ t, (x t - algebraMap K Q (α j)) = algebraMap K Q (δ j))
    (hgen : Algebra.adjoin K (Set.range x) = ⊤)
    (hkill : ∀ s : Fin (Fintype.card J + 1) → A, ∀ i,
      ∀ z ∈ C.row i, C.D z = 0 → ∃ y ∈ C.row i, C.D y =
        (Matrix.vandermonde (fun j => x (s j))).det • z)
    (i : ℕ) (z : ℕ → U) (h : z ∈ C.diagonal (i+1)) (hcycle : C.total z = 0) :
    ∃ y ∈ C.diagonal (i+2), C.total y = z := by
  let R := MvPolynomial (Slots A J) K
  letI : Algebra R Q := g.toRingHom.toAlgebra
  letI : Module.Free R Q := hg
  letI : Module R U := Module.restrictScalars R Q U
  letI : IsScalarTower R Q U := IsScalarTower.restrictScalars R Q U
  letI : Module.Free R U := Module.Free.trans (S := Q)
  let B := Module.Free.chooseBasis R U
  have hu := restrict_high R C H hz hl hc
  have hv : (restrictSheet R C).total z = 0 := (restrict_total R C z).trans hcycle
  obtain ⟨y,hy,heq⟩ := depth (restrictSheet R C) B hu g (fun _ _ => rfl)
    (fun c l _ hz' => (C.row l).smul_mem c hz')
    (fun c x' => map_smul C.D c x') x α δ hα he hgen hkill i z h hv
  exact ⟨y,hy,(restrict_total R C y).symm.trans heq⟩

end

theorem finish {K J A U : Type} [Field K] [Fintype A] [Fintype J]
    (α δ : J → K) (hα : Function.Injective α) (hr : Fintype.card J ≤ Fintype.card A)
    [AddCommGroup U] [Module (Quot A α δ) U] [Module.Free (Quot A α δ) U]
    (C : Sheet (Quot A α δ) U (Fintype.card A) (Fintype.card J))
    (H : Module.End (Quot A α δ) U)
    (hz : ∀ j, Fintype.card A - Fintype.card J < j →
      ∀ z ∈ C.cell j 0, H z = 0)
    (hl : ∀ j, Fintype.card A - Fintype.card J < j → ∀ i,
      ∀ z ∈ C.cell (j+(i+1)) (i+1), H z ∈ C.cell (j+(i+1)) i)
    (hc : ∀ j, Fintype.card A - Fintype.card J < j → ∀ i,
      ∀ z ∈ C.cell (j+i) i, C.E (H z) + H (C.E z) = z)
    (hkill : ∀ s : Fin (Fintype.card J + 1) → A, ∀ i,
      ∀ z ∈ C.row i, C.D z = 0 → ∃ y ∈ C.row i, C.D y =
        (Matrix.vandermonde (fun j => rootOn A α δ (s j))).det • z)
    (i : ℕ) (z : ℕ → U) (h : z ∈ C.diagonal (i+1)) (hcycle : C.total z = 0) :
    ∃ y ∈ C.diagonal (i+2), C.total y = z := by
  exact from_free C (base A α δ) (free A α δ hα hr) H hz hl hc (rootOn A α δ)
    α δ hα (rootOn_eq A α δ) (rootOn_gen A α δ) hkill i z h hcycle

end Fruit.Garden
end
end
