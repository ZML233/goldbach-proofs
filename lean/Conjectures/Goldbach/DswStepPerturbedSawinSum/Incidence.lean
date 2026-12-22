import Conjectures.Goldbach.DswStepPerturbedSawinSum.Comparison
import Mathlib
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Generators
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Coordinates
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Garden

/- ThinOrderedSpan -/
section
open Finset Fruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model

variable {A B J K S R : Type} [Fintype B] [Field K] [CommRing R]
    [Algebra K R] [Algebra (Param B K) R] [IsScalarTower K (Param B K) R]
    {a : B → K} (E : ℕ → Finset B)

def Valid : Prop :=
  ∀ t, 1 ≤ t → t ≤ Fintype.card B+1 → (E t).card = t-1

/-- The actual single row augmentation on every finite initial segment. -/
lemma aug_slice (ha : Line.Nodes a) (hE : Valid E)
    (t : ℕ) (ht : t ≤ Fintype.card B+1) (H : ℕ) :
    (Tate.slice K (Tate.wordWeight (offset E t)) H).map (aug E a t) = Line.block B K t H := by
  cases t with
  | zero =>
    have hw : Tate.wordWeight (offset E 0) = Line.colDegree (B := B) := by
      funext p
      exact zero_add _
    rw [hw,aug,Line.colAug,Submodule.map_comp,Line.change_onto a ha,Line.visible a 0 ha]
  | succ t =>
    exact Line.free_filtered a 0 ha (E (t+1)) (t+1) ht
      (by rw [hE _ (by omega) ht]; omega) H

lemma aug_mem (ha : Line.Nodes a) (hE : Valid E)
    (t : ℕ) (ht : t ≤ Fintype.card B+1) (e : Letter E t) :
    aug E a t (Tate.unitVec K (e,0)) ∈ Line.block B K t (offset E t e) := by
  rw [← aug_slice E ha hE _ ht]
  exact ⟨_,Tate.unit_mem (by simp [Tate.wordWeight]),rfl⟩

lemma aug_onto (ha : Line.Nodes a) (hE : Valid E)
    (t : ℕ) (ht : t ≤ Fintype.card B+1) (u : B →₀ ℕ) (k : ℕ)
    (hk : k+t ≤ u.degree + Fintype.card B) :
    ∃ x, aug E a t x = Line.atom K u k := by
  have h : Line.atom K u k ∈ Line.block B K t u.degree := Line.atom_mem le_rfl hk
  rw [← aug_slice E ha hE _ ht] at h
  obtain ⟨x,_,hx⟩ := h
  exact ⟨x,hx⟩

namespace Point

variable (P : Point a R) (S : Type) [CommRing S] [Algebra S R]
    [Algebra K S] [IsScalarTower K S R] [Algebra (Param B K) S]
    [IsScalarTower (Param B K) S R]

lemma seed_mem (ha : Line.Nodes a) (hE : Valid E)
    (t : ℕ) (ht : t ≤ Fintype.card B+1) (e : Letter E t) :
    P.seed E t e ∈ P.rowSpace S t := by
  have hm (H : ℕ) : Line.block B K t H ≤
      ((P.rowSpace S t).restrictScalars K).comap P.read := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,k,⟨_,hk⟩,rfl⟩
    change P.read (Line.atom K u k) ∈ P.rowSpace S t
    rw [P.read_atom]
    change k+t ≤ u.degree + Fintype.card B at hk
    exact P.belongs S _ _ (by omega)
  exact hm _ (aug_mem E ha hE t ht e)

theorem rowSpace_eq (ha : Line.Nodes a) (hE : Valid E)
    (t : ℕ) (ht : t ≤ Fintype.card B+1) :
    P.rowSpace S t = Submodule.span S (Set.range (P.seed E t)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,k,hk,rfl⟩
    obtain ⟨x,hx⟩ := aug_onto E ha hE t ht u k (by omega)
    rw [← P.read_atom,← hx,← P.row]
    let W := Submodule.span S (Set.range (P.seed E t))
    have hr : (Finsupp.linearCombination (Param B K) (P.seed E t)).range ≤
        W.restrictScalars (Param B K) := by
      rw [Finsupp.range_linearCombination]
      apply Submodule.span_le.mpr
      exact fun y hy => Submodule.subset_span (R := S) hy
    exact hr ⟨_,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact P.seed_mem E S ha hE t ht e

lemma diagonal :
    ∑ j, algebraMap (Param B K) R (X j) * P.seed E 0 j = 0 := by
  have hf : aug E a 0 (Line.diagonal B K (Tate.unitVec K ((),0))) = 0 := by
    rw [aug,Line.colAug,LinearMap.comp_apply,Line.change_diagonal,Line.evaluate_syzygy]
  have h := congrArg P.read hf
  rw [Line.diagonal_unit,map_sum,map_sum,map_zero] at h
  simpa only [P.row_unit,zero_add,Line.inc,MvPolynomial.X] using h

end Point

variable [Fintype A] (P : A → Point a R) (S : Type) [CommRing S] [Algebra S R]
    [Algebra K S] [IsScalarTower K S R] [Algebra (Param B K) S]
    [IsScalarTower (Param B K) S R]

theorem rows_eq (ha : Line.Nodes a) (hE : Valid E)
    (t : ℕ) (ht : t ≤ Fintype.card B+1) :
    rows P S t = Submodule.span S
      (Set.range fun w : A → Letter E t => ∏ i, (P i).seed E t (w i)) := by
  letI := alphabet E t
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    have hr (i : A) : y i ∈ (Finsupp.linearCombination S ((P i).seed E t)).range := by
      rw [Finsupp.range_linearCombination,← (P i).rowSpace_eq E S ha hE _ ht]
      exact hy i
    choose c hc using fun i => LinearMap.mem_range.mp (hr i)
    simp_rw [← hc,sum_eval]
    rw [Fintype.prod_sum]
    apply Submodule.sum_mem
    intro w _
    rw [Finset.prod_mul_distrib,← map_prod,← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact rows_prod P S _ fun i => (P i).seed_mem E S ha hE _ ht _

theorem relations_killed : Words.relations A (X : Option B → Param B K) ≤
    LinearMap.ker (wordEval P E 0) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,w,rfl⟩
  apply LinearMap.mem_ker.mpr
  let p := ∏ l ∈ univ.erase i, (P l).seed E 0 (w l)
  have he (j : Option B) :
      wordEval P E 0 ((X j : Param B K) • Words.word (Param B K) (Function.update w i j)) =
        algebraMap (Param B K) R (X j) * (P i).seed E 0 j * p := by
    rw [map_smul,wordEval,Words.word,Finsupp.linearCombination_single,one_smul,
      Algebra.smul_def,← Finset.mul_prod_erase _
        (fun l => (P l).seed E 0 (Function.update w i j l)) (mem_univ i),Function.update_self,
      mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]
  rw [Words.relation,map_sum]
  simp only [he,← Finset.sum_mul,(P i).diagonal E,zero_mul]

/-- The chart test used in the lattice detects zero at any point
of any nonempty parameter chart. In particular no chosen pivot is
imposed on the chart itself. -/
theorem saturated_eval (hv : ∃ c : Option B, IsUnit (parameter K R c))
    {z : Dict E A K 0} (hz : Words.saturatedRank A B K z = 0) :
    ordered P E 0 z = 0 := by
  let v : Option B → Param B K := X
  let x := Words.assemble A (Option B) K z
  have hx : Words.augment A v none ((Words.relations A v).mkQ x) = 0 :=
    Subtype.ext hz
  obtain ⟨c,hc⟩ := hv
  have hy := Words.all_charts v none (X_ne_zero _) hx c
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hy
  have hw := LinearMap.mem_ker.mp (relations_killed E P hy)
  rw [map_smul,Algebra.smul_def,map_pow] at hw
  exact (hc.pow (Fintype.card A)).mul_right_injective (hw.trans (mul_zero _).symm)

theorem cycle_eval (s : B → Kˣ) {ι : J ↪ Option B} {D : Arrows E K J} {β : J → Kˣ}
    [Fintype J] [LinearOrder J] (hc : Correct E a s ι D)
    (hv : ∃ c : Option B, IsUnit (parameter K R c))
    {ε k : ℕ} (ht : ε+k ≤ Fintype.card B)
    {x : Chain E A J K ε (k+1)} (hx : Cycle E D β ε k x) :
    Faces.koszul R (columnEq P s ι β) (image P E ε (k+1) x) = 0 := by
  rw [← boundary_eval P E s ι D β hc _ _ ht]
  funext M
  have h (t : ℕ) (z : Dict E A K t) (hz : Vanishes E t z) : ordered P E t z = 0 := by
    cases t with
    | zero => exact saturated_eval E P hv hz
    | succ t => rw [show z = 0 from hz,map_zero]
  exact h _ _ (hx M)

end Fruit.Thin.Ordered.Model
end
end

/- ThinOrderedDual -/
section
open Finset
open scoped Classical TensorProduct nonZeroDivisors
noncomputable section
namespace Fruit.Thin.Ordered.Separation

variable {S T U I A : Type} [CommRing S] [IsDomain S]
    [CommRing T] [Algebra S T] [CommRing U] [Algebra S U]

/-- Fractions are allowed only in the testing functional, never in
the domain of the dictionary. Arbitrary independent letters suffice. -/
theorem extract {g : I → T} (h : LinearIndependent S g) (i : I) :
    ∃ f : T →ₗ[S] FractionRing S, ∀ j, f (g j) = if j = i then 1 else 0 := by
  let m := LocalizedModule.mkLinearMap S⁰ T
  let v := m ∘ g
  have hv : LinearIndependent (FractionRing S) v :=
    h.of_isLocalizedModule (FractionRing S) S⁰ m
  let L := Finsupp.linearCombination (FractionRing S) v
  obtain ⟨b,hb⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hv)
  refine ⟨(((Finsupp.lapply i).comp b).restrictScalars S).comp m,?_⟩
  intro j
  have h1 : L (Finsupp.single j 1) = v j := by
    rw [show L = Finsupp.linearCombination (FractionRing S) v from rfl,
      Finsupp.linearCombination_single,one_smul]
  change b (v j) i = _
  rw [← h1,← LinearMap.comp_apply,hb,LinearMap.id_apply,Finsupp.single_apply]

def pairing (f : U →ₗ[S] FractionRing S) (e : T →ₗ[S] FractionRing S) :
    U ⊗[S] T →ₗ[S] FractionRing S :=
  (LinearMap.mul' S (FractionRing S)).comp (TensorProduct.map f e)

lemma pairing_prod (f : U →ₗ[S] FractionRing S) (e : T →ₗ[S] FractionRing S)
    (u : U) (t : T) :
    pairing f e ((Algebra.TensorProduct.includeRight : T →ₐ[S] U ⊗[S] T) t *
      (Algebra.TensorProduct.includeLeft : U →ₐ[S] U ⊗[S] T) u) = e t * f u := by
  rw [Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,pairing,LinearMap.comp_apply,
    TensorProduct.map_tmul,LinearMap.mul'_apply,mul_comm]

/-- Build one test algebra and one functional for each prescribed
word. In particular equality can be checked on nonreduced algebras
without constructing a simultaneous diagonalization of the letters. -/
theorem word {g : I → T} [Nonempty I] (h : LinearIndependent S g)
    (w : A → I) (s : Finset A) :
    ∃ (V : Type) (_ : CommRing V) (_ : Algebra S V)
      (c : A → T →ₐ[S] V) (f : V →ₗ[S] FractionRing S),
      ∀ z : A → I, f (∏ l ∈ s, c l (g (z l))) =
        ∏ l ∈ s, if z l = w l then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    let i := Classical.arbitrary I
    obtain ⟨e,he⟩ := extract h i
    refine ⟨T,inferInstance,inferInstance,fun _ => AlgHom.id S T,
      e.comp (LinearMap.mulLeft S (g i)),?_⟩
    intro z
    simp [he]
  | @insert i s hi ih =>
    obtain ⟨U,inst,alg,c,f,hf⟩ := ih
    obtain ⟨e,he⟩ := extract h (w i)
    let l : U →ₐ[S] U ⊗[S] T := Algebra.TensorProduct.includeLeft
    let r : T →ₐ[S] U ⊗[S] T := Algebra.TensorProduct.includeRight
    let d := fun j => if j = i then r else l.comp (c j)
    refine ⟨U ⊗[S] T,inferInstance,inferInstance,d,pairing f e,?_⟩
    intro z
    have hs : (∏ j ∈ s, d j (g (z j))) = l (∏ j ∈ s, c j (g (z j))) := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun j hj => by
        rw [show d j = l.comp (c j) from ite_eq_right (by rintro rfl; exact hi hj)]
        rfl
    rw [prod_insert hi,prod_insert hi,hs,show d i = r from ite_eq_left rfl]
    exact (pairing_prod f e _ _).trans (by rw [he,hf])

/-- Each coefficient is detected on some affine test object. The
word index need not be enumerated in the incoming expression. -/
theorem detect {g : I → T} [Nonempty I] [Fintype A] (h : LinearIndependent S g)
    (z : (A → I) →₀ S)
    (hz : ∀ (U : Type) [CommRing U] [Algebra S U] (c : A → T →ₐ[S] U),
      ∃ d : S, d ≠ 0 ∧ d • Finsupp.linearCombination S (fun w : A → I => ∏ l, c l (g (w l))) z = 0) :
    z = 0 := by
  apply Finsupp.ext
  intro w
  obtain ⟨U,inst,alg,c,f,hf⟩ := word h w univ
  have he (u : A → I) :
      f (∏ l, c l (g (u l))) = if u = w then 1 else 0 := by
    rw [hf]
    by_cases hu : u = w
    · subst u
      simp
    · rw [ite_eq_right hu]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
      exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)
  obtain ⟨d,hd,hd'⟩ := hz U c
  have h0 := congrArg f hd'
  rw [map_smul,map_zero,Algebra.smul_def] at h0
  have hn : algebraMap S (FractionRing S) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr hd
  replace h0 := (mul_eq_zero.mp h0).resolve_left hn
  rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum] at h0
  apply (IsFractionRing.injective S (FractionRing S))
  rw [Finsupp.zero_apply,map_zero]
  by_cases hw : w ∈ z.support
  · rw [Finset.sum_eq_single_of_mem w hw] at h0
    · rwa [map_smul,he,ite_eq_left rfl,Algebra.smul_def,mul_one] at h0
    · intro i _ hi
      rw [map_smul,he,ite_eq_right hi,smul_zero]
  · rw [Finsupp.notMem_support_iff.mp hw,map_zero]


lemma transport {L : Type} (φ : T →ₐ[S] U) (b : L → T) (x : L →₀ S) :
    φ (Finsupp.linearCombination S b x) = Finsupp.linearCombination S (φ ∘ b) x := by
  rw [Finsupp.linearCombination_apply,Finsupp.linearCombination_apply,Finsupp.sum,
    Finsupp.sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul φ _ _

theorem detect_away {g : I → T} [Nonempty I] [Fintype A] (h : LinearIndependent S g)
    (z : (A → I) →₀ S)
    (hz : ∀ (U : Type) [CommRing U] [Algebra S U]
      (_ : ∀ d : S, d ≠ 0 → IsUnit (algebraMap S U d))
      (c : A → T →ₐ[S] U),
      Finsupp.linearCombination S (fun w : A → I => ∏ l, c l (g (w l))) z = 0) :
    z = 0 := by
  apply detect h
  intro U _ _ c
  let M := Algebra.algebraMapSubmonoid U S⁰
  let L := Localization M
  let φ : U →ₐ[S] L := IsScalarTower.toAlgHom S U L
  have hu (d : S) (hd : d ≠ 0) : IsUnit (algebraMap S L d) := by
    rw [IsScalarTower.algebraMap_apply S U L]
    exact IsLocalization.map_units L
      ⟨algebraMap S U d,Algebra.mem_algebraMapSubmonoid_of_mem
        (⟨d,mem_nonZeroDivisors_iff_ne_zero.mpr hd⟩ : S⁰)⟩
  let b := fun w : A → I => ∏ l, c l (g (w l))
  have he : φ (Finsupp.linearCombination S b z) = 0 := by
    rw [transport]
    have hf : φ ∘ b = fun w : A → I => ∏ l, φ (c l (g (w l))) :=
      funext fun w => map_prod φ _ _
    rw [hf]
    exact hz L hu (fun i => φ.comp (c i))
  obtain ⟨⟨m,hm⟩,hm'⟩ := (IsLocalization.map_eq_zero_iff M L _).mp he
  obtain ⟨d,hd,rfl⟩ := hm
  exact ⟨d,mem_nonZeroDivisors_iff_ne_zero.mp hd,by rw [Algebra.smul_def]; exact hm'⟩

end Fruit.Thin.Ordered.Separation
end
end

/- ThinOrderedGeneric -/
section
open Finset Fruit.Rank MvPolynomial
open scoped Classical nonZeroDivisors
noncomputable section
namespace Fruit.Thin.Ordered.Model

variable {A B K R T : Type} [Fintype B] [Field K] [CommRing R] [CommRing T]
    [Algebra K R] [Algebra (Param B K) R] [IsScalarTower K (Param B K) R]
    [Algebra K T] [Algebra (Param B K) T] [IsScalarTower K (Param B K) T]
    {a : B → K} (E : ℕ → Finset B)

namespace Point

variable (P : Point a R)

theorem independent (ha : Line.Nodes a) (hE : Valid E) (hb : 1 ≤ Fintype.card B)
    (hr : Function.Injective P.read) (t : ℕ) (ht : t ≤ Fintype.card B) :
    LinearIndependent (Param B K) (P.seed E (t+1)) := by
  have hu : Function.Injective (aug E a (t+1)) :=
    Line.free_inj a 0 ha (E (t+1)) (t+1) hb (by omega) (by omega)
      (hE _ (by omega) (by omega))
  change Function.Injective (Finsupp.linearCombination (Param B K) (P.seed E (t+1)))
  intro x y h
  obtain ⟨u,rfl⟩ := (group B K (Letter E (t+1))).surjective x
  obtain ⟨v,rfl⟩ := (group B K (Letter E (t+1))).surjective y
  rw [P.row,P.row] at h
  rw [hu (hr h)]

/-- The universal one row graph is the polynomial ring in y and x.
It is essential here that read is injective on the whole atom space. -/
theorem graph (a : B → K) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (_ : Algebra (Param B K) T)
      (_ : IsScalarTower K (Param B K) T) (P : Point a T), Function.Injective P.read := by
  let T := Polynomial (MvPolynomial B K)
  let x : T := Polynomial.X
  let y : B → T := fun i => Polynomial.C (MvPolynomial.X i)
  let v : Option B → T := fun j => Option.elim j (-(x * ∑ i, y i))
    (fun i => (x-algebraMap K T (a i))*y i)
  let f : Param B K →ₐ[K] T := aeval v
  letI : Algebra (Param B K) T := f.toRingHom.toAlgebra
  letI : IsScalarTower K (Param B K) T := IsScalarTower.of_algHom f
  have hv (j : Option B) : parameter K T j = v j := aeval_X v j
  let U : Point a T := ⟨x,y,(hv none).symm,fun i => (hv (some i)).symm⟩
  refine ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,U,?_⟩
  have he : (aeval U.y : MvPolynomial B K →ₐ[K] T) = Polynomial.CAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  have hm (u : B →₀ ℕ) (k : ℕ) :
      U.read (Line.atom K u k) = Polynomial.C (monomial u (1 : K)) * Polynomial.X^k := by
    rw [read_atom,atom,he]
    rfl
  have hc (z : Line.Space B K) (i : Line.Index B) :
      ((U.read z).coeff i.2).coeff i.1 = z i := by
    induction z using Finsupp.induction_linear with
    | zero => simp only [map_zero,Polynomial.coeff_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    | add z w hz hw =>
      rw [map_add,Finsupp.add_apply]
      exact congrArg₂ (fun b d : K => b+d) hz hw
    | single j c =>
      obtain ⟨u,k⟩ := j
      obtain ⟨w,n⟩ := i
      have hg : Finsupp.single (u,k) c = c • Line.atom K u k := by
        rw [Line.atom,Finsupp.smul_single,smul_eq_mul,mul_one]
      rw [hg,map_smul,hm,Polynomial.coeff_smul,MvPolynomial.coeff_smul,
        Polynomial.coeff_C_mul_X_pow,Line.atom,Finsupp.smul_apply,Finsupp.single_apply]
      by_cases hk : n = k
      · subst n
        by_cases hw : w = u
        · subst w
          simp [MvPolynomial.coeff_monomial]
        simp [hw,Ne.symm hw,MvPolynomial.coeff_monomial]
      simp [hk,Ne.symm hk]
  intro z w h
  exact Finsupp.ext fun i => by rw [← hc z i,← hc w i,h]

def Matches (Q : Point a T) (φ : R →ₐ[Param B K] T) : Prop :=
  φ P.x = Q.x ∧ ∀ i, φ (P.y i) = Q.y i

lemma transport {Q : Point a T} {φ : R →ₐ[Param B K] T}
    (hφ : P.Matches Q φ) (z : Line.Space B K) : φ (P.read z) = Q.read z := by
  have he : (φ.restrictScalars K).comp (aeval P.y) = aeval Q.y := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    exact hφ.2 _
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero]
  | add z w hz hw => rw [map_add,map_add,hz,hw,map_add]
  | single i c =>
    obtain ⟨u,k⟩ := i
    have hg : Finsupp.single (u,k) c = c • Line.atom K u k := by
      rw [Line.atom,Finsupp.smul_single,smul_eq_mul,mul_one]
    have hs (b : R) : φ (c • b) = c • φ b := map_smul (φ.restrictScalars K) c b
    have hm (p : MvPolynomial B K) : φ (aeval P.y p) = aeval Q.y p := DFunLike.congr_fun he p
    rw [hg,map_smul,hs,map_smul,P.read_atom,Q.read_atom,atom,atom,map_mul,map_pow,hφ.1,hm]

def send (φ : R →ₐ[Param B K] T) : Point a T where
  x := φ P.x
  y i := φ (P.y i)
  star := by
    rw [← map_sum,← map_mul,← map_neg,P.star,parameter,φ.commutes]
    rfl
  pivot i := by
    have h : φ (algebraMap K R (a i)) = algebraMap K T (a i) :=
      (φ.restrictScalars K).commutes _
    rw [← h,← map_sub,← map_mul,P.pivot,parameter,φ.commutes]
    rfl

end Point

variable [Fintype A] (P : A → Point a R)

def UniversalAway : Prop :=
  ∀ (U : Type) [CommRing U] [Algebra K U] [Algebra (Param B K) U]
    [IsScalarTower K (Param B K) U]
    (_ : ∀ d : Param B K, d ≠ 0 → IsUnit (algebraMap (Param B K) U d))
    (Q : A → Point a U), ∃ φ : R →ₐ[Param B K] U, ∀ i, (P i).Matches (Q i) φ

lemma nonempty_positive (hE : Valid E) (hb : 1 ≤ Fintype.card B) (t : ℕ)
    (ht : t ≤ Fintype.card B) : Nonempty (Letter E (t+1)) := by
  by_cases h : t < Fintype.card B
  · exact ⟨Sum.inl ⟨0,by omega⟩⟩
  have he : 0 < (E (t+1)).card := by rw [hE _ (by omega) (by omega)]; omega
  obtain ⟨i,hi⟩ := card_pos.mp he
  exact ⟨Sum.inr ⟨i,hi⟩⟩

theorem word_injective (ha : Line.Nodes a) (hE : Valid E) (hb : 1 ≤ Fintype.card B)
    (hu : UniversalAway P) (t : ℕ) (ht : t ≤ Fintype.card B) :
    Function.Injective (wordEval P E (t+1)) := by
  obtain ⟨T,ringT,algK,algS,tower,Q,hQ⟩ := Point.graph a
  have hn := nonempty_positive E hE hb t ht
  have hi := Q.independent E ha hE hb hQ t ht
  apply LinearMap.ker_eq_bot.mp
  refine eq_bot_iff.mpr ?_
  intro z hz
  apply Separation.detect_away hi z
  intro U inst alg hs c
  letI : Algebra K U := ((algebraMap (Param B K) U).comp (algebraMap K (Param B K))).toAlgebra
  letI : IsScalarTower K (Param B K) U := IsScalarTower.of_algebraMap_eq' rfl
  let V := fun i => Q.send (c i)
  obtain ⟨φ,hφ⟩ := hu U hs V
  have hh := congrArg φ (LinearMap.mem_ker.mp hz)
  rw [wordEval,Separation.transport,map_zero] at hh
  have he : φ ∘ (fun w : A → Letter E (t+1) => ∏ i, (P i).seed E (t+1) (w i)) =
      fun w : A → Letter E (t+1) => ∏ i, c i (Q.seed E (t+1) (w i)) := by
    funext w
    rw [Function.comp_apply,map_prod]
    apply Finset.prod_congr rfl
    intro i _
    have hv : Q.Matches (V i) (c i) := ⟨rfl,fun _ => rfl⟩
    exact ((P i).transport (hφ i) _).trans (Q.transport hv _).symm
  rwa [he] at hh

theorem ordered_injective (ha : Line.Nodes a) (hE : Valid E) (hb : 1 ≤ Fintype.card B)
    (hu : UniversalAway P) (t : ℕ) (ht : t ≤ Fintype.card B) :
    Function.Injective (ordered P E (t+1)) := by
  intro x y h
  exact (group B K _).injective (word_injective E P ha hE hb hu t ht h)

end Fruit.Thin.Ordered.Model
end
end

/- ThinOrderedLine -/
section
open Finset Fruit.Rank
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Incidence

variable {B R : Type} [Fintype B] [CommRing R]

/-- Affine chart of the ordered universal binary divisor. -/
def tail (a : B → R) (x : R) (i : B) : R := ∏ j ∈ univ.erase i, (x-a j)

def prod (a : B → R) (x : R) : R := ∏ j, (x-a j)

def form (a : B → R) (v : Option B → R) (x : R) :=
  prod a x * v none + ∑ i, x * tail a x i * v (some i)

def value (a : B → R) (x : R) (y : B → R) : Option B → R
  | none => -(x * ∑ i, y i)
  | some i => (x-a i) * y i

lemma tail_factor (a : B → R) (x : R) (i : B) : (x-a i)*tail a x i = prod a x :=
  mul_prod_erase _ (fun j => x-a j) (mem_univ i)

lemma factor_other (a : B → R) (x : R) {i j : B} (h : i ≠ j) :
    (x-a i) ∣ x * tail a x j :=
  dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun k => x-a k) (mem_erase.mpr ⟨h,mem_univ _⟩)) _

lemma expression (a : B → R) (x : R) (v : Option B → R) :
    form a v x = (Line.root a).eval x * v none +
      ∑ i, (Line.minor a i).eval x * v (some i) := by
  simp only [form,prod,tail,Line.root,Line.minor,Polynomial.eval_prod,Polynomial.eval_mul,
    Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]

theorem value_root (a : B → R) (x : R) (y : B → R) : form a (value a x y) x = 0 := by
  have h (i : B) :
      x * tail a x i * ((x-a i)*y i) = prod a x * (x*y i) := by
    rw [← tail_factor a x i]
    ring
  simp only [form,value,h,← Finset.mul_sum,mul_neg,neg_add_cancel]

/-- The maximal minors of the single row generate the unit ideal.
All later arguments work in arbitrary coefficient algebras. -/
theorem unit_minors {a : B → R} (ha : Line.Nodes a) (x : R) (I : Ideal R)
    (hf : prod a x ∈ I) (hg : ∀ i, x * tail a x i ∈ I) : (1 : R) ∈ I := by
  by_contra hn
  have hi : I ≠ ⊤ := fun h => hn (by rw [h]; exact Submodule.mem_top)
  obtain ⟨P,hp,hsub⟩ := Ideal.exists_le_maximal I hi
  letI := hp.isPrime
  obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp (show (∏ j, (x-a j)) ∈ P from hsub hf)
  rcases hp.isPrime.mem_or_mem (hsub (hg i)) with hx | hm
  · exact Ideal.notMem_of_isUnit P (ha.1 i)
      (by simpa only [sub_sub_cancel] using P.sub_mem hx hi)
  · obtain ⟨j,hj,hj'⟩ := Ideal.IsPrime.prod_mem_iff.mp
      (show (∏ j ∈ univ.erase i, (x-a j)) ∈ P from hm)
    apply Ideal.notMem_of_isUnit P (ha.2 j i (mem_erase.mp hj).1)
    convert P.sub_mem hi hj' using 1
    abel

def reach (a : B → R) (x : R) (v : Option B → R) : Ideal R := by
  let U := {c : R | ∃ y : B → R, -(x * ∑ i, y i) = c*v none ∧
    ∀ i, (x-a i)*y i = c*v (some i)}
  refine ⟨⟨⟨U,?_⟩,?_⟩,?_⟩
  · rintro c d ⟨y,hy,hy'⟩ ⟨z,hz,hz'⟩
    refine ⟨y+z,?_,?_⟩
    · simp only [Pi.add_apply,sum_add_distrib,mul_add,neg_add,hy,hz,add_mul]
    · intro i
      rw [Pi.add_apply,mul_add,hy',hz',add_mul]
  · exact ⟨0,by simp,by simp⟩
  · rintro c d ⟨y,hy,hy'⟩
    refine ⟨c • y,?_,?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      rw [mul_left_comm,← mul_neg,hy,mul_assoc]
    · intro i
      rw [Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm,hy',mul_assoc]

lemma reach_prod {a : B → R} {x : R} {v : Option B → R} (h : form a v x = 0) :
    prod a x ∈ reach a x v := by
  refine ⟨fun i => tail a x i * v (some i),?_,?_⟩
  · unfold form at h
    simp only [mul_assoc,← Finset.mul_sum] at h
    exact (eq_neg_of_add_eq_zero_left h).symm
  · intro i
    rw [← mul_assoc,tail_factor]

lemma reach_minor {a : B → R} {x : R} {v : Option B → R} (h : form a v x = 0)
    (i : B) : x * tail a x i ∈ reach a x v := by
  let S := univ.erase i
  let z := fun j => x * (∏ k ∈ S.erase j, (x-a k)) * v (some j)
  have hz (j : B) (hj : j ≠ i) : (x-a j)*z j = x*tail a x i*v (some j) := by
    have hji : j ∈ S := mem_erase.mpr ⟨hj,mem_univ _⟩
    unfold z
    rw [← mul_assoc, mul_left_comm, mul_prod_erase _ (fun k => x-a k) hji] <;> rfl
  have he (j : B) (hj : j ∈ S) : (x-a i)*z j = x*tail a x j*v (some j) := by
    have hij : i ∈ univ.erase j :=
      mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,mem_univ _⟩
    have her : S.erase j = (univ.erase j).erase i := by
      ext k
      simp only [S,mem_erase]
      tauto
    unfold z
    rw [her,← mul_assoc, mul_left_comm, mul_prod_erase _ (fun k => x-a k) hij] <;> rfl
  let y := Function.update z i (-(tail a x i * v none) - ∑ j ∈ S, z j)
  have hy : y i = -(tail a x i * v none) - ∑ j ∈ S, z j := Function.update_self _ _ _
  have hrest : ∑ j ∈ S, y j = ∑ j ∈ S, z j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact Function.update_of_ne (mem_erase.mp hj).1 _ _
  refine ⟨y,?_,?_⟩
  · rw [← add_sum_erase _ _ (mem_univ i)]
    change -(x * (y i + ∑ j ∈ S, y j)) = _
    rw [hrest,hy,sub_add_cancel]
    ring
  · intro j
    by_cases hj : j = i
    · subst j
      unfold form at h
      rw [← add_sum_erase _ _ (mem_univ i)] at h
      rw [hy,mul_sub,mul_neg,← mul_assoc,tail_factor,
        Finset.mul_sum, Finset.sum_congr rfl he]
      unfold S
      linear_combination -h
    · rw [show y j = z j from Function.update_of_ne hj _ _]
      exact hz j hj

theorem solve {a : B → R} (ha : Line.Nodes a) {x : R} {v : Option B → R}
    (h : form a v x = 0) : ∃ y, value a x y = v := by
  obtain ⟨y,hy,hy'⟩ := unit_minors ha x _ (reach_prod h) (reach_minor h)
  refine ⟨y,?_⟩
  funext j
  cases j with
  | none => exact hy.trans (one_mul _)
  | some i => exact (hy' i).trans (one_mul _)

theorem injective {a : B → R} (ha : Line.Nodes a) (x : R) :
    Function.Injective (value a x) := by
  intro y z he
  have hz (j : B) : (x-a j)*(y j - z j) = 0 := by
    rw [mul_sub,sub_eq_zero]
    exact congrFun he (some j)
  have sx : x * ∑ j, (y j-z j) = 0 := by
    rw [sum_sub_distrib,mul_sub,sub_eq_zero]
    exact neg_injective (congrFun he none)
  funext i
  let I : Ideal R := LinearMap.ker (LinearMap.mul R R (y i-z i))
  have hmem (u : R) : u ∈ I ↔ u*(y i-z i) = 0 := by
    change (y i-z i)*u = 0 ↔ _
    rw [mul_comm]
  have hf : prod a x ∈ I := by
    rw [hmem,← tail_factor a x i,mul_comm (x-a i),mul_assoc,hz,mul_zero]
  have hg (j : B) : x*tail a x j ∈ I := by
    by_cases hj : i = j
    · subst j
      rw [hmem]
      have hsum : (x*tail a x i) * ∑ j, (y j-z j) = 0 := by
        rw [mul_comm x, mul_assoc,sx,mul_zero]
      rw [Finset.mul_sum,sum_eq_single i] at hsum
      · exact hsum
      · intro j _ hji
        obtain ⟨b,hb⟩ := factor_other a x hji
        rw [hb,mul_comm (x-a j),mul_assoc,hz,mul_zero]
      · simp
    · exact I.mem_of_dvd (factor_other a x hj) ((hmem _).mpr (hz i))
  exact sub_eq_zero.mp (by simpa using (hmem _).mp (unit_minors ha x I hf hg))

end Fruit.Thin.Ordered.Incidence
end

open Fruit.Rank
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Incidence

variable {B R : Type} [CommRing R]

def mon (y : B → R) (u : B →₀ ℕ) : R :=
  MvPolynomial.aeval y (MvPolynomial.monomial u (1 : R))

lemma mon_zero (y : B → R) : mon y 0 = 1 := by
  rw [mon,MvPolynomial.monomial_zero',map_one,map_one]

lemma mon_inc (y : B → R) (u : B →₀ ℕ) (i : B) :
    mon y (u+Line.inc i) = y i * mon y u := by
  unfold mon
  rw [← MvPolynomial.aeval_X (R := R) y i, ← map_mul,MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial,one_mul,add_comm u,Line.inc]

def read (x : R) (y : B → R) : Line.Space B R →ₗ[R] R :=
  Finsupp.linearCombination R fun z : Line.Index B => mon y z.1 * x ^ z.2

theorem read_atom (x : R) (y : B → R) (u : B →₀ ℕ) (k : ℕ) :
    read x y (Line.atom R u k) = mon y u * x^k := by
  rw [read, Line.atom, Finsupp.linearCombination_single, one_smul]

theorem read_pack (x : R) (y : B → R) (P : Polynomial R) :
    read x y (Line.pack 0 P) = P.eval x := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,Polynomial.eval_add]
  | monomial k c =>
    rw [Line.pack_term,map_smul,read_atom,mon_zero,one_mul,smul_eq_mul,Polynomial.eval_monomial]

variable [Fintype B]

theorem read_column (a : B → R) (x : R) (y : B → R) (j : Option B)
    (z : Line.Space B R) :
    read x y (Line.column a 0 j z) = value a x y j * read x y z := by
  have base (u : B →₀ ℕ) (k : ℕ) :
      read x y (Line.column a 0 j (Line.atom R u k)) =
        value a x y j * read x y (Line.atom R u k) := by
    cases j with
    | some i =>
      rw [Line.pivot,zero_mul,zero_smul,sub_zero,map_sub,map_smul,
        read_atom,read_atom,read_atom,mon_inc,smul_eq_mul,pow_succ,value]
      ring
    | none =>
      rw [Line.star,zero_mul,zero_smul,zero_sub,map_neg,map_sum,value,read_atom]
      simp only [read_atom,mon_inc,← Finset.sum_mul]
      ring
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => rw [map_add,map_add,hz,hw,map_add,mul_add]
  | single z c =>
    obtain ⟨u,k⟩ := z
    have he : Finsupp.single (u,k) c = c • Line.atom R u k := by
      rw [Line.atom,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,map_smul,base,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem read_power (a : B → R) (x : R) (y : B → R) (u : Option B →₀ ℕ)
    (z : Line.Space B R) :
    read x y (Line.power a 0 u z) = mon (value a x y) u * read x y z := by
  induction h : u.degree generalizing u with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff _).mp h,Line.power_zero,mon_zero,one_mul] <;> rfl
  | succ n ih =>
    obtain ⟨w,j,rfl⟩ := Line.peel (show 0 < u.degree by omega)
    rw [map_add,Line.degree_inc] at h
    rw [Line.power_inc,mul_apply_eq_comp,read_column,ih w (by omega),mon_inc,mul_assoc]

theorem read_zero (a : B → R) (x : R) (y : B → R) (v : Line.Mon B) (j : Option B) :
    read x y (Line.evaluate a 0 (Line.pack v (Line.coordinate a j))) =
      mon (value a x y) v * (Line.coordinate a j).eval x := by
  rw [Line.evaluate_pack,read_power,read_pack]

def seed (x : R) (y : B → R) (E : Finset B) (t : ℕ) :
    Line.Generator E t → R
  | .inl k => x^k.val
  | .inr i => y i.val

theorem read_positive (a : B → R) (x : R) (y : B → R) (E : Finset B) (t : ℕ)
    (e : Line.Generator E t) (v : Line.Mon B) :
    read x y (Line.freeAug a 0 E t (Tate.unitVec R (e,v))) =
      mon (value a x y) v * seed x y E t e := by
  rw [Line.free_unit,read_power]
  cases e with
  | inl k => rw [Line.seedVector,read_atom,mon_zero,one_mul,seed]
  | inr i =>
    have h : mon y (Line.inc i.val) = y i.val := by
      simpa only [zero_add,mon_zero,mul_one] using mon_inc y 0 i.val
    rw [Line.seedVector,read_atom,h,pow_zero,mul_one,seed]

/-- This is the common parameter used in every row of an ordered word.
The existence and uniqueness hold in nonreduced coefficient algebras. -/
theorem parameter_iff {a : B → R} (ha : Line.Nodes a) (x : R) (v : Option B → R) :
    form a v x = 0 ↔ ∃! y, value a x y = v := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := solve ha h
    exact ⟨y,hy,fun z hz => injective ha x (hz.trans hy.symm)⟩
  · rintro ⟨y,rfl,_⟩
    exact value_root _ _ _

end Fruit.Thin.Ordered.Incidence
end
end

/- ThinOrderedRegular -/
section
open Finset MvPolynomial Fruit.Rank
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model

section Equation

variable {S B A K : Type} [CommRing S] [Fintype B]

def polynomial (a : B → S) (v : Option B → S) : Polynomial S :=
  Incidence.form (fun j => Polynomial.C (a j)) (fun j => Polynomial.C (v j)) Polynomial.X

lemma at_value (a : B → S) (v : Option B → S) (x : S) :
    (polynomial a v).eval x = Incidence.form a v x := by
  simp only [polynomial,Incidence.form,Incidence.prod,Incidence.tail,Polynomial.eval_mul,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_prod,Polynomial.eval_finsetSum,
    Polynomial.eval_X,Polynomial.eval_C]

lemma unit_value {a : B → S} (ha : Line.Nodes a) {v : Option B → S}
    {i : Option B} (hv : IsUnit (v i)) :
    IsUnit ((polynomial a v).eval (Option.elim i 0 a)) := by
  rw [at_value,Incidence.form]
  cases i with
  | none =>
    change IsUnit (Incidence.prod a 0 * v none + ∑ i, (0 : S) * Incidence.tail a 0 i * v (some i))
    simp only [zero_mul,Finset.sum_const_zero,add_zero]
    have hu : IsUnit (Incidence.prod a 0) := by
      unfold Incidence.prod
      exact IsUnit.prod_univ_iff.mpr fun j => by simpa only [zero_sub] using (ha.1 j).neg
    exact hu.mul hv
  | some i =>
    have hz : Incidence.prod a (a i) = 0 := by
      unfold Incidence.prod
      exact Finset.prod_eq_zero (mem_univ i) (sub_self _)
    change IsUnit (Incidence.prod a (a i) * v none + ∑ j, a i * Incidence.tail a (a i) j * v (some j))
    rw [hz,zero_mul,zero_add,Finset.sum_eq_single_of_mem i (mem_univ i)]
    · have hu : IsUnit (Incidence.tail a (a i) i) := by
        unfold Incidence.tail
        exact IsUnit.prod_iff.mpr (fun j hj => ha.2 i j (mem_erase.mp hj).1.symm)
      exact ((ha.1 i).mul hu).mul hv
    · intro j _ hj
      have ht : Incidence.tail a (a i) j = 0 := by
        unfold Incidence.tail
        exact Finset.prod_eq_zero (mem_erase.mpr ⟨hj.symm,mem_univ i⟩) (sub_self _)
      rw [ht,mul_zero,zero_mul]

variable [Field K] {a : B → K}

lemma nodes_map (ha : Line.Nodes a) (R : Type) [CommRing R] [Algebra K R] :
    Line.Nodes fun i => algebraMap K R (a i) := by
  refine ⟨fun i => (ha.1 i).map _,fun i j h => ?_⟩
  rw [← map_sub]
  exact (ha.2 i j h).map _

end Equation
end Fruit.Thin.Ordered.Model
end
end

/- ThinOrderedIncidence -/
section
open Finset Fruit.Rank MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model

variable {A B J K R T : Type} [Fintype B] [Field K] [CommRing R] [CommRing T]
    [Algebra K R] [Algebra (Param B K) R] [IsScalarTower K (Param B K) R]
    [Algebra K T] [Algebra (Param B K) T] [IsScalarTower K (Param B K) T]
    {a : B → K}

def factor (a : B → K) (x : R) : R :=
  Incidence.form (fun i => algebraMap K R (a i)) (parameter K R) x

lemma factor_map (φ : R →ₐ[Param B K] T) (x : R) :
    φ (factor a x) = factor a (φ x) := by
  have hc (u : K) : φ (algebraMap K R u) = algebraMap K T u :=
    (φ.restrictScalars K).commutes u
  simp only [factor,Incidence.form,Incidence.prod,Incidence.tail,parameter,map_mul,map_add,
    map_prod,map_sum,map_sub,hc,φ.commutes]

namespace Point

variable (P : Point a R)

lemma value :
    Incidence.value (fun i => algebraMap K R (a i)) P.x P.y = parameter K R := by
  funext j
  cases j with
  | none => exact P.star
  | some i => exact P.pivot i

lemma root : factor a P.x = 0 := by
  rw [factor,← P.value]
  exact Incidence.value_root _ _ _

def fromRoot (ha : Line.Nodes a) {x : R} (hx : factor a x = 0) : Point a R := by
  let h := ((Incidence.parameter_iff (nodes_map ha R) x (parameter K R)).mp hx).exists
  exact ⟨x,h.choose,congrFun h.choose_spec none,fun i => congrFun h.choose_spec (some i)⟩

lemma match_of_x (ha : Line.Nodes a) {Q : Point a T} (φ : R →ₐ[Param B K] T)
    (hx : φ P.x = Q.x) : P.Matches Q φ := by
  have h := (P.send φ).value
  change Incidence.value _ (φ P.x) _ = _ at h
  rw [hx] at h
  have he := Incidence.injective (nodes_map ha T) Q.x (h.trans Q.value.symm)
  exact ⟨hx,fun i => congrFun he i⟩

end Point

namespace Affine

variable (A : Type) (a : B → K) (S : Type) [CommRing S] [Algebra K S]
    [Algebra (Param B K) S] [IsScalarTower K (Param B K) S]

def equations : Ideal (MvPolynomial A S) :=
  Ideal.span (Set.range fun i : A => factor a (X i : MvPolynomial A S))

abbrev RingOf := MvPolynomial A S ⧸ equations A a S

def coord (i : A) : RingOf A a S :=
  Ideal.Quotient.mk (equations A a S) (X i)

lemma coord_root (i : A) : factor a (coord A a S i) = 0 := by
  let q := Ideal.Quotient.mkₐ (Param B K) (equations A a S)
  change factor a (q (X i)) = 0
  rw [← factor_map]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

def points (ha : Line.Nodes a) (i : A) : Point a (RingOf A a S) :=
  Point.fromRoot ha (coord_root A a S i)

lemma point_x (ha : Line.Nodes a) (i : A) :
    (points A a S ha i).x = coord A a S i := rfl

lemma generated (ha : Line.Nodes a) :
    Function.Surjective (aeval (R := S) (fun i => (points A a S ha i).x)) := by
  have he : aeval (R := S) (fun i => (points A a S ha i).x) =
      Ideal.Quotient.mkₐ S (equations A a S) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  rw [he]
  exact Ideal.Quotient.mk_surjective

theorem specialize (ha : Line.Nodes a) (f : S →ₐ[Param B K] R) (P : A → Point a R) :
    ∃ φ : RingOf A a S →ₐ[Param B K] R,
      (∀ i, (points A a S ha i).Matches (P i) φ) ∧
      ∀ z, φ (algebraMap S (RingOf A a S) z) = f z := by
  let g := aevalTower f (fun i => (P i).x)
  have hk : equations A a S ≤ RingHom.ker g.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change g (factor a (X i)) = 0
    rw [factor_map]
    unfold g
    rw [aevalTower_X,(P i).root]
  let φ := Ideal.Quotient.liftₐ (equations A a S) g (fun z h => hk h)
  have hq (z : MvPolynomial A S) : φ (Ideal.Quotient.mk (equations A a S) z) = g z :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (equations A a S) g (fun z h => hk h)) z
  refine ⟨φ,fun i => (points A a S ha i).match_of_x ha φ ?_,?_⟩
  · rw [point_x,coord,hq]
    exact aevalTower_X _ _ _
  · intro z
    exact (hq (C z)).trans (aevalTower_C f _ z)

end Affine

namespace Patch

variable (K : Type) [Field K] (M : Finset (Option B))

def denom : Param B K := ∏ i ∈ M, X i

lemma denom_ne : denom K M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _

abbrev Base := Localization.Away (denom K M)

lemma invert (c : Option B) (hc : c ∈ M) : IsUnit (parameter K (Base K M) c) := by
  have hd : X c ∣ denom K M := Finset.dvd_prod_of_mem _ hc
  exact isUnit_of_dvd_unit (map_dvd (algebraMap (Param B K) (Base K M)) hd)
    (IsLocalization.Away.algebraMap_isUnit _)

variable (A : Type) (a : B → K) (ha : Line.Nodes a)

abbrev ring := Affine.RingOf A a (Base K M)

abbrev data := Affine.points A a (Base K M) ha

lemma universal : UniversalAway (data K M A a ha) := by
  intro U _ _ _ _ hu Q
  have h := hu (denom K M) (denom_ne K M)
  let f : Base K M →ₐ[Param B K] U :=
    IsLocalization.Away.liftAlgHom (denom K M)
      (f := Algebra.ofId (Param B K) U) h
  obtain ⟨φ,hφ,_⟩ := Affine.specialize A a (Base K M) ha f Q
  exact ⟨φ,hφ⟩

lemma parameter_unit (hm : M.Nonempty) :
    ∃ i : Option B, IsUnit (parameter K (ring K M A a) i) := by
  obtain ⟨i,hi⟩ := hm
  refine ⟨i,?_⟩
  rw [parameter,IsScalarTower.algebraMap_apply (Param B K) (Base K M)]
  exact (invert K M i hi).map _

end Patch
end Fruit.Thin.Ordered.Model
end
end

/- ThinOrderedRoot -/
section
open Finset MvPolynomial Fruit.Rank
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Model

section Regular

variable {S A : Type} [CommRing S]

lemma unit_constant (p q : Polynomial S) (hp : IsUnit (p.eval 0)) (h : p * q = 0) :
    q = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero] at hp
  ext n
  rw [Polynomial.coeff_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he : (p*q).coeff n = 0 := by rw [h,Polynomial.coeff_zero]
    rw [Polynomial.coeff_mul,sum_eq_single_of_mem (0,n)
      (mem_antidiagonal.mpr (zero_add n))] at he
    · exact hp.mul_right_eq_zero.mp he
    · rintro ⟨i,j⟩ hij hne
      have hi : i+j=n := mem_antidiagonal.mp hij
      have hj : j < n := by
        by_contra hn
        have hi' : i = 0 := by omega
        have hj' : j = n := by omega
        exact hne (Prod.ext hi' hj')
      exact mul_eq_zero_of_right _ (ih j hj)

/-- No monicity requirement on the root polynomial. Translating a
point where it is a unit to zero gives cancellation after any number
of equations in the other variables have been imposed. -/
theorem separate_variable (p : Polynomial S) (a : S) (ha : IsUnit (p.eval a))
    (M : Finset A) (i : A) (hi : i ∉ M) (x : MvPolynomial A S)
    (hx : Polynomial.aeval (X i : MvPolynomial A S) p * x ∈
      Ideal.span ((fun j => Polynomial.aeval (X j : MvPolynomial A S) p) '' (M : Set A))) :
    x ∈ Ideal.span ((fun j => Polynomial.aeval (X j : MvPolynomial A S) p) '' (M : Set A)) := by
  let I := Ideal.span ((fun j => Polynomial.aeval (X j : MvPolynomial A S) p) '' (M : Set A))
  let Q := MvPolynomial A S ⧸ I
  let q := Ideal.Quotient.mkₐ S I
  let c : Q →ₐ[S] Polynomial Q := Polynomial.CAlgHom
  let b := algebraMap S Q a
  let f : MvPolynomial A S →ₐ[S] Polynomial Q := MvPolynomial.aeval
    (fun j => if j = i then Polynomial.X + c b else c (q (X j)))
  have hk : I ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change f (Polynomial.aeval (X j) p) = 0
    have hj' : q (Polynomial.aeval (X j) p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span ⟨j,hj,rfl⟩)
    have he : f (X j) = (c.comp q) (X j) := by
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp only [f,aeval_X,ite_eq_right hji,AlgHom.comp_apply]
    rw [← Polynomial.aeval_algHom_apply,he,Polynomial.aeval_algHom_apply,
      AlgHom.comp_apply,hj',map_zero]
  have hu : IsUnit ((f (Polynomial.aeval (X i) p)).eval 0) := by
    let e : Polynomial Q →ₐ[S] Q := Polynomial.aevalTower (AlgHom.id S Q) 0
    have hz : e (f (X i)) = b := by
      rw [show f (X i) = Polynomial.X + c b by simp [f],map_add]
      change e Polynomial.X + e (Polynomial.C b) = b
      rw [show e Polynomial.X = 0 from Polynomial.aevalTower_X _ _,
        show e (Polynomial.C b) = b from Polynomial.aevalTower_C _ _ _,zero_add]
    have he : e (f (Polynomial.aeval (X i) p)) = algebraMap S Q (p.eval a) := by
      rw [← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply,hz]
      exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval a p
    have he' (z : Polynomial Q) : e z = z.eval 0 := by
      induction z using Polynomial.induction_on' with
      | add u v hu hv => rw [map_add,hu,hv,Polynomial.eval_add]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
          show e Polynomial.X = 0 from Polynomial.aevalTower_X _ _,
          show e (Polynomial.C a) = a from Polynomial.aevalTower_C _ _ _,
          Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
    rw [← he',he]
    exact ha.map _
  have hf : f x = 0 := by
    have h : f (Polynomial.aeval (X i) p * x) = 0 := hk hx
    rw [map_mul] at h
    exact unit_constant _ _ hu h
  let g : Polynomial Q →ₐ[S] Q := Polynomial.aevalTower (AlgHom.id S Q) (q (X i)-b)
  have hg : g.comp f = q := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply,f,aeval_X]
    split
    · subst j
      rw [map_add]
      change g Polynomial.X + g (Polynomial.C b) = q (X i)
      rw [show g Polynomial.X = q (X i)-b from Polynomial.aevalTower_X _ _,
        show g (Polynomial.C b) = b from Polynomial.aevalTower_C _ _ _,sub_add_cancel]
    · exact Polynomial.aevalTower_C _ _ _
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q x = 0
  rw [← hg,AlgHom.comp_apply,hf,map_zero]

end Regular

namespace Equation

variable {S B A K : Type} [CommRing S] [Fintype B]

variable [Field K] [Algebra K S] [Algebra (Param B K) S] [IsScalarTower K (Param B K) S]

def eqn (a : B → K) (S : Type) [CommRing S] [Algebra K S] [Algebra (Param B K) S]
    {A : Type} (i : A) : MvPolynomial A S := factor a (X i)

lemma eval_factor (a : B → K) (i : A) :
    Polynomial.aeval (X i : MvPolynomial A S)
      (polynomial (fun j => algebraMap K S (a j)) (parameter K S)) = eqn a S i := by
  have hp (i : Option B) :
      algebraMap S (MvPolynomial A S) (parameter K S i) =
        parameter K (MvPolynomial A S) i :=
    (IsScalarTower.algebraMap_apply (Param B K) S (MvPolynomial A S) (X i)).symm
  simp only [polynomial,Incidence.form,Incidence.prod,Incidence.tail,map_mul,map_add,map_sub,
    map_prod,map_sum,Polynomial.aeval_X,Polynomial.aeval_C,hp,
    ← IsScalarTower.algebraMap_apply K S (MvPolynomial A S),eqn,factor]

theorem regular_root {a : B → K} (ha : Line.Nodes a)
    (hv : ∃ j : Option B, IsUnit (parameter K S j))
    (M : Finset A) (i : A) (hi : i ∉ M) (x : MvPolynomial A S)
    (hx : eqn a S i * x ∈ Ideal.span (eqn a S '' (M : Set A))) :
    x ∈ Ideal.span (eqn a S '' (M : Set A)) := by
  obtain ⟨j,hj⟩ := hv
  let p := polynomial (fun i => algebraMap K S (a i)) (parameter K S)
  have he : (fun i : A => Polynomial.aeval (X i : MvPolynomial A S) p) = eqn a S :=
    funext (eval_factor a)
  rw [← he] at hx ⊢
  exact separate_variable p _ (unit_value (nodes_map ha S) hj) M i hi x hx

end Equation
end Fruit.Thin.Ordered.Model
end
end

/- GardenMinor -/
section
open Finset Polynomial Fruit.Rank Fruit.Thin.Ordered
open scoped Classical
noncomputable section
namespace Fruit.Garden

lemma degree_form {B S : Type} [Fintype B] [CommRing S] [Nontrivial S]
    (a : B → S) (v : Option B → S) :
    (Model.polynomial a v).natDegree ≤ Fintype.card B := by
  change (Line.root a * C (v none) + ∑ i, Line.minor a i * C (v (some i))).natDegree ≤ _
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_mul_C_le _ _).trans (Line.root_degree a).le
  · apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_mul_C_le _ _).trans (Line.minor_degree a i).le

theorem minor_mem {B A K S : Type} [Fintype B] [Field K]
    [CommRing S] [Algebra K S] (a : B → K) (ha : Line.Nodes a)
    (v : Option B → S) (hv : ∃ j, IsUnit (v j)) (x : A → S)
    (s : Fin (Fintype.card B + 1) → A) :
    (Matrix.vandermonde (fun j => x (s j))).det ∈
      Ideal.span (Set.range (fun i =>
        Incidence.form (fun j => algebraMap K S (a j)) v (x i))) := by
  rcases subsingleton_or_nontrivial S with hs | hs
  · rw [Subsingleton.elim (Matrix.vandermonde (fun j => x (s j))).det (0 : S)]
    exact zero_mem _
  obtain ⟨j,hj⟩ := hv
  have hn := Model.nodes_map ha S
  refine minor_of_eval (degree_form _ v) (Model.unit_value hn hj) _ _ ?_
  intro i
  rw [Model.at_value]
  exact Ideal.subset_span ⟨s i,rfl⟩

end Fruit.Garden
end
end
