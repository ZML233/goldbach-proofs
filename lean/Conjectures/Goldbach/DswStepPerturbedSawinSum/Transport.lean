import Conjectures.Goldbach.DswStepPerturbedSawinSum.Charges
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Parameters
import Conjectures.Goldbach.DswStepPerturbedSawinSum.SingleRow
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Cube

/- ThinOrderedLattice -/
section
open Dwork
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered

variable {p : ℕ} [Fact p.Prime] {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {I J : Type} {w : I → PosReal} {v : J → PosReal}

/-- A basis of the integral height truncation, indexed by its actual
low rows in the completed space. -/
structure LowBasis (τ : R →+* ℂ_[p]) (M : Type*) [AddCommGroup M] [Module R M]
    {I : Type} (w : I → PosReal) where
  rows : Finset I
  basis : Module.Basis rows R M
  unit : ∀ i ∈ rows, (w i).1 = 1

namespace LowBasis

variable {τ : R →+* ℂ_[p]} (A : LowBasis τ M w) (B : LowBasis τ N v)

/-- Only finite sums are used in extending the integral homotopy. -/
def point (x : M) : WeightedC0 p I w :=
  ∑ i : A.rows, τ (A.basis.repr x i) • WeightedC0.single i.val 1

theorem point_in (x : M) (i : A.rows) :
    A.point x i.val = τ (A.basis.repr x i) := by
  rw [point, WeightedC0.sum_apply, Finset.sum_eq_single i]
  · rw [WeightedC0.smul_apply, WeightedC0.single_apply_same, mul_one]
  · intro j _ hji
    have hn : i.val ≠ j.val := fun h => hji (Subtype.ext h.symm)
    rw [WeightedC0.smul_apply, WeightedC0.single_apply_ne hn, mul_zero]
  · simp

theorem point_out (x : M) {i : I} (hi : i ∉ A.rows) : A.point x i = 0 := by
  rw [point, WeightedC0.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hn : i ≠ j.val := by
    rintro rfl
    exact hi j.property
  rw [WeightedC0.smul_apply, WeightedC0.single_apply_ne hn, mul_zero]

theorem point_basis (i : A.rows) :
    A.point (A.basis i) = WeightedC0.single i.val 1 := by
  rw [point, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Finsupp.single_apply, Ne.symm hji]
  · simp

theorem point_norm (ht : ∀ c, ‖τ c‖ ≤ 1) (x : M) : ‖A.point x‖ ≤ 1 := by
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  intro i
  by_cases hi : i ∈ A.rows
  · rw [A.unit i hi, mul_one]
    change ‖A.point x (⟨i,hi⟩ : A.rows).val‖ ≤ 1
    rw [A.point_in]
    exact ht _
  · rw [A.point_out x hi, norm_zero, zero_mul]
    exact zero_le_one

theorem expansion (x : WeightedC0 p I w) :
    truncProj A.rows x = ∑ i : A.rows, x i.val • A.point (A.basis i) := by
  apply WeightedC0.ext
  intro i
  rw [truncProj_apply, WeightedC0.sum_apply]
  by_cases hi : i ∈ A.rows
  · rw [if_pos hi, Finset.sum_eq_single (⟨i,hi⟩ : A.rows)]
    · rw [WeightedC0.smul_apply, A.point_basis, WeightedC0.single_apply_same, mul_one]
    · intro j _ hji
      have hn : i ≠ j.val := fun h => hji (Subtype.ext h.symm)
      rw [WeightedC0.smul_apply, A.point_basis, WeightedC0.single_apply_ne hn, mul_zero]
    · simp
  · rw [if_neg hi]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [WeightedC0.smul_apply, A.point_out _ hi, mul_zero]).symm

theorem point_cut (x : M) : truncProj A.rows (A.point x) = A.point x := by
  apply WeightedC0.ext
  intro i
  by_cases hi : i ∈ A.rows
  · rw [truncProj_apply,if_pos hi]
  · rw [truncProj_apply,if_neg hi,A.point_out _ hi]

theorem on_cut {X : Type*} [AddCommGroup X] [Module ℂ_[p] X]
    (f : WeightedC0 p I w →ₗ[ℂ_[p]] X)
    (h : ∀ i, f (A.point (A.basis i)) = 0) (x : WeightedC0 p I w) :
    f (truncProj A.rows x) = 0 := by
  rw [A.expansion, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, h i, smul_zero]

/-- A basis test for agreement with an integral arrow. -/
theorem point_map (f : M →ₗ[R] N)
    (F : WeightedC0 p I w →ₗ[ℂ_[p]] WeightedC0 p J v)
    (h : ∀ i, F (A.point (A.basis i)) = B.point (f (A.basis i))) (x : M) :
    F (A.point x) = B.point (f x) := by
  have ha := A.expansion (A.point x)
  rw [A.point_cut] at ha
  rw [ha, map_sum]
  simp only [A.point_in, map_smul, h]
  apply WeightedC0.ext
  intro j
  rw [WeightedC0.sum_apply]
  by_cases hj : j ∈ B.rows
  · let k : B.rows := ⟨j,hj⟩
    change (∑ i : A.rows, (τ (A.basis.repr x i) • B.point (f (A.basis i))) k.val) =
      B.point (f x) k.val
    simp only [WeightedC0.smul_apply, B.point_in]
    conv_rhs => rw [← A.basis.sum_repr x]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_mul]
  · rw [B.point_out _ hj]
    exact Finset.sum_eq_zero fun i _ => by
      rw [WeightedC0.smul_apply, B.point_out _ hj, mul_zero]

theorem point_add (x y : M) : A.point (x+y) = A.point x + A.point y := by
  simp only [point,map_add,Finsupp.add_apply,add_smul,Finset.sum_add_distrib]

theorem point_zero : A.point 0 = 0 := by simp [point]

def entries (f : M →ₗ[R] N) (i : I) : WeightedC0 p J v :=
  if hi : i ∈ A.rows then B.point (f (A.basis ⟨i,hi⟩)) else 0

variable (ht : ∀ c, ‖τ c‖ ≤ 1) (f : M →ₗ[R] N)

include ht in
theorem entries_norm (i : I) : ‖A.entries B f i‖ ≤ 1 * (w i).1 := by
  by_cases hi : i ∈ A.rows
  · rw [entries, dif_pos hi, A.unit i hi, mul_one]
    exact B.point_norm ht _
  · rw [entries, dif_neg hi, norm_zero, one_mul]
    exact (w i).2.le

def liftMap (ht : ∀ c, ‖τ c‖ ≤ 1) (f : M →ₗ[R] N) :
    WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v :=
  WeightedC0.mkCLM (A.entries B f) 1 zero_le_one (A.entries_norm B ht f)

theorem lift_bound : ‖A.liftMap B ht f‖ ≤ 1 :=
  WeightedC0.norm_mkCLM_le _ _ _ _

theorem lift_point (x : M) : A.liftMap B ht f (A.point x) = B.point (f x) := by
  refine A.point_map B f (A.liftMap B ht f).toLinearMap ?_ x
  intro i
  change A.liftMap B ht f (A.point (A.basis i)) = _
  rw [A.point_basis, liftMap, WeightedC0.mkCLM_single, one_smul, entries, dif_pos i.property]

theorem lift_norm (x : WeightedC0 p I w) : ‖A.liftMap B ht f x‖ ≤ ‖x‖ :=
  ((A.liftMap B ht f).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (A.lift_bound B ht f))

end LowBasis

end Fruit.Thin.Ordered
end
end

/- ThinOrderedTransfer -/
section
open Dwork Fruit.Nuclear
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered

variable {p : ℕ} [Fact p.Prime] {I J L : Type}
    {w : I → PosReal} {v : J → PosReal} {u : L → PosReal}

/-- At the incoming position it suffices to know that the differential
sends the finite cutoff into the finite cutoff. -/
structure LowContraction
    (D : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p I w)
    (E : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p L u)
    (s : Finset I) (t : Finset J) where
  up : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v
  down : WeightedC0 p L u →L[ℂ_[p]] WeightedC0 p I w
  up_norm : ∀ x, ‖up x‖ ≤ ‖x‖
  down_norm : ∀ x, ‖down x‖ ≤ ‖x‖
  hom : ∀ x, D (up (truncProj s x)) + down (E (truncProj s x)) = truncProj s x
  subcomplex : ∀ y, truncProj s (D (truncProj t y)) = D (truncProj t y)

variable {D : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p I w}
    {E : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p L u} {s : Finset I} {t : Finset J}

section Extend

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    {τ : R →+* ℂ_[p]} {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- A finite integral splitting, together with a calculation on each
low basis vector, gives the required bounded homotopy on the completion. -/
def SplitAt.complete (S : SplitAt f g) (ht : ∀ c, ‖τ c‖ ≤ 1)
    (A : LowBasis τ M v) (B : LowBasis τ N w) (C : LowBasis τ P u)
    (hd : ∀ i, D (A.point (A.basis i)) = B.point (f (A.basis i)))
    (he : ∀ i, E (B.point (B.basis i)) = C.point (g (B.basis i))) :
    LowContraction D E B.rows A.rows := by
  let k := B.liftMap A ht S.up
  let l := C.liftMap B ht S.down
  have hD (x : M) : D (A.point x) = B.point (f x) :=
    A.point_map B f D.toLinearMap hd x
  refine ⟨k,l,B.lift_norm A ht _,C.lift_norm B ht _,?_,?_⟩
  · intro x
    rw [B.expansion, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, ← smul_add]
    unfold k l
    rw [B.lift_point, hD, he i, C.lift_point, ← B.point_add, S.hom]
  · intro y
    rw [A.expansion, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, hD, B.point_cut]

end Extend

namespace LowContraction

variable (S : LowContraction D E s t)

def lower : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w :=
  ContinuousLinearMap.id ℂ_[p] _ - D.comp S.up - S.down.comp E

def discarded : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p J v :=
  (ContinuousLinearMap.id ℂ_[p] _ - S.up.comp D).comp (truncProj t)

def upper : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p J v :=
  ContinuousLinearMap.id ℂ_[p] _ - S.up.comp D - S.discarded

theorem lower_eq (x : WeightedC0 p I w) :
    S.lower x = x - D (S.up x) - S.down (E x) := rfl

theorem upper_eq (y : WeightedC0 p J v) :
    S.upper y = y - S.up (D y) - S.discarded y := rfl

theorem lower_zero (x : WeightedC0 p I w) : S.lower (truncProj s x) = 0 := by
  rw [S.lower_eq, sub_sub, S.hom, sub_self]

theorem upper_zero (y : WeightedC0 p J v) : S.upper (truncProj t y) = 0 := by
  have h : truncProj t (truncProj t y) = truncProj t y := by
    apply WeightedC0.ext
    intro j
    by_cases hj : j ∈ t <;> simp [hj]
  rw [S.upper_eq, discarded, ContinuousLinearMap.comp_apply, h]
  exact sub_self _

theorem discard_cycle (hd : ∀ y, E (D y) = 0) (y : WeightedC0 p J v) :
    D (S.discarded y) = 0 := by
  have h := S.hom (D (truncProj t y))
  rw [S.subcomplex, hd, map_zero, add_zero] at h
  change D (truncProj t y - S.up (D (truncProj t y))) = 0
  rw [map_sub, h, sub_self]

theorem lower_norm (hd : ∀ y, ‖D y‖ ≤ ‖y‖) (he : ∀ x, ‖E x‖ ≤ ‖x‖)
    (x : WeightedC0 p I w) : ‖S.lower x‖ ≤ ‖x‖ :=
  contraction_of_formula S.lower (D.comp S.up).toLinearMap (S.down.comp E).toLinearMap
    S.lower_eq (fun y => (hd _).trans (S.up_norm y))
      (fun y => (S.down_norm _).trans (he y)) x

theorem upper_norm (hd : ∀ y, ‖D y‖ ≤ ‖y‖) (y : WeightedC0 p J v) :
    ‖S.upper y‖ ≤ ‖y‖ := by
  have hk (x : WeightedC0 p J v) : ‖S.up (D x)‖ ≤ ‖x‖ :=
    (S.up_norm _).trans (hd _)
  refine contraction_of_formula S.upper (S.up.comp D).toLinearMap S.discarded.toLinearMap
    S.upper_eq hk ?_ y
  intro x
  have hh : ‖truncProj t x‖ ≤ ‖x‖ :=
    ((truncProj t).le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_truncProj_le_one t))
  change ‖truncProj t x - S.up (D (truncProj t x))‖ ≤ ‖x‖
  rw [sub_eq_add_neg]
  exact (WeightedC0.norm_add_le_max _ _).trans
    (max_le hh (by rw [norm_neg]; exact (hk _).trans hh))

variable {I' J' : Type} {w' : I' → PosReal} {v' : J' → PosReal}
    {D' : WeightedC0 p J' v' →ₗ[ℂ_[p]] WeightedC0 p I' w'}
    {Z : Submodule ℂ_[p] (WeightedC0 p I' w')}
    {T : WeightedC0 p I' w' →L[ℂ_[p]] WeightedC0 p I w}
    {F : WeightedC0 p J' v' →L[ℂ_[p]] WeightedC0 p J v}

/-- One step, before the character projector. The incoming map needs
no exactness assumption at its own source degree. -/
theorem transfer (hd : ∀ y, ‖D y‖ ≤ ‖y‖) (he : ∀ x, ‖E x‖ ≤ ‖x‖)
    (hz : ∀ y, E (D y) = 0)
    (hc : ∀ y, D (F y) = T (D' y)) (hy : ∀ x ∈ Z, E (T x) = 0)
    {ρ : ℝ} (hr : 0 < ρ)
    (ht : ∀ i ∉ s, rowSup T i * ρ ≤ 1)
    (hf : ∀ i ∉ t, rowSup F i * ρ ≤ 1) :
    Transfer D' D.toLinearMap Z E.toLinearMap.ker
      T (S.lower.comp T) F (S.upper.comp F) (1/ρ) := by
  refine transfer_of_retract S.lower S.upper S.up.toLinearMap
    (S.down.comp E).toLinearMap S.discarded.toLinearMap
    S.lower_eq S.upper_eq ?_ (S.discard_cycle hz) hz hc hy
    (weighted_retract T _ s (S.lower_norm hd he) S.lower_zero hr ht)
    (weighted_retract F _ t (S.upper_norm hd) S.upper_zero hr hf)
  intro x hx
  change E x = 0 at hx
  change S.down (E x) = 0
  rw [hx, map_zero]

end LowContraction
end Fruit.Thin.Ordered
end
end

/- ThinOrderedLocal -/
section
noncomputable section
namespace Fruit.Thin.Ordered

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- Turn a surjective sum of the two homotopy terms into an identity.
The second use of the finite module lemma takes place on the image of
the outgoing differential, which need not be free in advance. -/
theorem split_of_surjective [Module.Finite R N] (D : M →ₗ[R] N) (E : N →ₗ[R] P)
    (K : N →ₗ[R] M) (L : P →ₗ[R] N) (hd : ∀ y, E (D y) = 0)
    (hs : Function.Surjective (D.comp K + L.comp E)) : Nonempty (SplitAt D E) := by
  let T := D.comp K + L.comp E
  let e := LinearEquiv.ofBijective T (OrzechProperty.bijective_of_surjective_endomorphism T hs)
  have hv (x : N) : E (L (E (e.symm x))) = E x := by
    have h : D (K (e.symm x)) + L (E (e.symm x)) = x := e.apply_symm_apply x
    simpa only [map_add,hd,zero_add] using congrArg E h
  let B := E.rangeRestrict.comp (L.comp (LinearMap.range E).subtype)
  have hB : Function.Surjective B := by
    intro z
    obtain ⟨x,hx⟩ := z.property
    exact ⟨E.rangeRestrict (e.symm x),Subtype.ext ((hv x).trans hx)⟩
  have hi := OrzechProperty.injective_of_surjective_endomorphism B hB
  have hu (x : N) : E (e.symm (L (E x))) = E x := by
    have h : B (E.rangeRestrict (e.symm (L (E x)))) = B (E.rangeRestrict x) :=
      Subtype.ext (hv (L (E x)))
    exact congrArg Subtype.val (hi h)
  let l := e.symm.toLinearMap.comp L
  let z : N →ₗ[R] N := LinearMap.id - l.comp E
  have hz (x : N) : E (e.symm (z x)) = 0 := by
    have h : B (E.rangeRestrict (e.symm (z x))) = B 0 := by
      rw [map_zero]
      apply Subtype.ext
      change E (L (E (e.symm (z x)))) = 0
      rw [hv]
      change E (x - e.symm (L (E x))) = 0
      rw [map_sub, hu, sub_self]
    exact congrArg Subtype.val (hi h)
  refine ⟨⟨K.comp (e.symm.toLinearMap.comp z), l, ?_⟩⟩
  intro x
  have h : D (K (e.symm (z x))) + L (E (e.symm (z x))) = z x := e.apply_symm_apply (z x)
  rw [hz, map_zero, add_zero] at h
  change D (K (e.symm (z x))) + l (E x) = x
  rw [h]
  exact sub_add_cancel _ _

section Residue

variable {k A B C : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] {φ : R →+* k}

theorem lift_arrow [Module.Free R N] (x : N →ₛₗ[φ] B) (y : M →ₛₗ[φ] A)
    (hy : Function.Surjective y) (f : B →ₗ[k] A) :
    ∃ F : N →ₗ[R] M, ∀ z, y (F z) = f (x z) := by
  let b := Module.Free.chooseBasis R N
  choose w hw using fun i => hy (f (x (b i)))
  let F := b.constr R w
  have he : y.comp F = f.comp x := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    unfold F
    rw [Module.Basis.constr_basis, hw]
  exact ⟨F, fun z => LinearMap.congr_fun he z⟩

/-- This lifting criterion works for the full valuation ring of the
completed algebraic closure. Only the middle reduction must detect the
Jacobson radical and only the middle module must be finite. -/
theorem split_of_residue [Module.Finite R N] [Module.Free R N] [Module.Free R P]
    (D : M →ₗ[R] N) (E : N →ₗ[R] P) (d : A →ₗ[k] B) (e : B →ₗ[k] C)
    (x : M →ₛₗ[φ] A) (y : N →ₛₗ[φ] B) (z : P →ₛₗ[φ] C)
    (hx : Function.Surjective x) (hy : Function.Surjective y)
    (hk : ∀ n, y n = 0 → n ∈ Ring.jacobson R • (⊤ : Submodule R N))
    (hd : ∀ m, y (D m) = d (x m)) (he : ∀ n, z (E n) = e (y n))
    (hz : ∀ m, E (D m) = 0) (ha : LinearMap.ker e ≤ LinearMap.range d) :
    Nonempty (SplitAt D E) := by
  obtain ⟨s⟩ := split_at d e ha
  obtain ⟨K,hK⟩ := lift_arrow y x hx s.up
  obtain ⟨L,hL⟩ := lift_arrow z y hy s.down
  apply split_of_surjective D E K L hz
  apply LinearMap.surjective_of_surjective_comp_mkQ _ (Ring.jacobson R) le_rfl
  intro t
  let J := Ring.jacobson R • (⊤ : Submodule R N)
  obtain ⟨n,rfl⟩ := J.mkQ_surjective t
  refine ⟨n,?_⟩
  change J.mkQ (D (K n) + L (E n)) = J.mkQ n
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  apply hk
  rw [map_sub,map_add,hd,hK,hL,he,s.hom,sub_self]

end Residue

namespace SplitAt

variable {D : M →ₗ[R] N} {E : N →ₗ[R] P}

theorem exact_cycle (S : SplitAt D E) (x : N) (hx : E x = 0) :
    ∃ y, D y = x := by
  refine ⟨S.up x,?_⟩
  simpa only [hx,map_zero,add_zero] using S.hom x

theorem range_projector (S : SplitAt D E) (h : ∀ y, E (D y) = 0) (x : N) :
    E (S.down (E x)) = E x := by
  simpa only [map_add,h,zero_add] using congrArg E (S.hom x)

theorem quotient_split (S : SplitAt D E) (h : ∀ y, E (D y) = 0) :
    ∃ u : (P ⧸ LinearMap.range E) →ₗ[R] P,
      ∀ x, (LinearMap.range E).mkQ (u x) = x := by
  let Q := LinearMap.range E
  let g : P →ₗ[R] P := LinearMap.id - E.comp S.down
  have hg : Q ≤ LinearMap.ker g := by
    rintro _ ⟨x,rfl⟩
    change E x - E (S.down (E x)) = 0
    rw [S.range_projector h, sub_self]
  refine ⟨Q.liftQ g hg,?_⟩
  intro x
  obtain ⟨z,rfl⟩ := Q.mkQ_surjective x
  change Q.mkQ (z - E (S.down z)) = Q.mkQ z
  have hz : Q.mkQ (E (S.down z)) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨_,rfl⟩
  rw [map_sub, hz, sub_zero]

end SplitAt

end Fruit.Thin.Ordered
end

open Dwork Finset
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Slices

variable {I J L k : Type} [Field k]

def level [Fintype I] (w : I → ℕ) (h : ℕ) := univ.filter fun i => w i = h

def Below (w : I → ℕ) (h : ℕ) (x : I → k) : Prop := ∀ i, h ≤ w i → x i = 0

def Lower (w : I → ℕ) (v : J → ℕ) (A : Matrix J I k) : Prop :=
  ∀ j i, w i < v j → A j i = 0

variable [Fintype I] [Fintype J] [Fintype L]
    {w : I → ℕ} {v : J → ℕ} {u : L → ℕ} {A : Matrix J I k} {B : Matrix L J k}

/-- The matrix of the differential at a single height. -/
def block (w : I → ℕ) (v : J → ℕ) (A : Matrix J I k) (h : ℕ) :
    Matrix (level v h) (level w h) k :=
  A.submatrix Subtype.val Subtype.val

omit [Fintype J] in
lemma Lower.below (ha : Lower w v A) {h : ℕ} {x : I → k} (hx : Below w h x) :
    Below v h (A.mulVecLin x) := by
  intro j hj
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : h ≤ w i
  · rw [hx i hi,mul_zero]
  · rw [ha j i (by omega),zero_mul]

theorem Lower.at_level (ha : Lower w v A) {h : ℕ} {x : I → k}
    (hx : Below w (h+1) x) (j : level v h) :
    A.mulVecLin x j.val = (block w v A h).mulVecLin (fun i => x i.val) j := by
  have hj : v j.val = h := (mem_filter.mp j.property).2
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum,
    Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum]
  change (∑ i, A j.val i * x i) = ∑ i : level w h, A j.val i.val * x i.val
  rw [Finset.sum_coe_sort (level w h) (fun i => A j.val i * x i)]
  symm
  refine Finset.sum_subset (subset_univ _) ?_
  intro i _ hi
  have hne : w i ≠ h := by simpa only [level,mem_filter,mem_univ,true_and] using hi
  rcases hne.lt_or_gt with hl | hg
  · rw [ha _ _ (by omega),zero_mul]
  · rw [hx i hg,mul_zero]

def ExactLevels (w : I → ℕ) (v : J → ℕ) (u : L → ℕ)
    (A : Matrix J I k) (B : Matrix L J k) (H : ℕ) : Prop :=
  ∀ h ≤ H, LinearMap.ker (block v u B h).mulVecLin ≤
    LinearMap.range (block w v A h).mulVecLin

/-- Lift one leading residue cycle by a primitive supported in exactly
the same layer. Then subtract and pass to the next lower layer. -/
theorem ExactLevels.exact_at {H : ℕ} (h : ExactLevels w v u A B H)
    (ha : Lower w v A) (hb : Lower v u B)
    (hz : ∀ x, B.mulVecLin (A.mulVecLin x) = 0) (hv : ∀ j, v j ≤ H) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.range A.mulVecLin := by
  have recStep (n : ℕ) (hn : n ≤ H+1) (x : J → k) (hx : Below v n x)
      (hbdy : B.mulVecLin x = 0) : ∃ y, A.mulVecLin y = x := by
    induction n generalizing x with
    | zero =>
      refine ⟨0,?_⟩
      rw [map_zero]
      exact funext fun j => (hx j (Nat.zero_le _)).symm
    | succ n ih =>
      have hc : (fun i : level v n => x i.val) ∈ LinearMap.ker (block v u B n).mulVecLin := by
        apply LinearMap.mem_ker.mpr
        funext j
        rw [← hb.at_level hx, hbdy, Pi.zero_apply, Pi.zero_apply]
      obtain ⟨y,hy⟩ := h n (by omega) hc
      let z : I → k := fun i => if hi : i ∈ level w n then y ⟨i,hi⟩ else 0
      have hzt : Below w (n+1) z := by
        intro i hi
        have hm : i ∉ level w n := by simp [level,show w i ≠ n by omega]
        exact dite_eq_right hm
      have hzr : (fun i : level w n => z i.val) = y :=
        funext fun i => dite_eq_left i.property
      have hr : Below v n (x - A.mulVecLin z) := by
        intro j hj
        rw [Pi.sub_apply]
        by_cases he : v j = n
        · let l : level v n := ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩
          have heq := ha.at_level hzt l
          rw [hzr,hy] at heq
          exact sub_eq_zero.mpr heq.symm
        · rw [hx j (by omega),ha.below hzt j (by omega),sub_zero]
      obtain ⟨q,hq⟩ := ih (by omega) _ hr (by rw [map_sub,hbdy,hz,sub_zero])
      exact ⟨q+z,by rw [map_add,hq,sub_add_cancel]⟩
  intro x hx
  exact recStep (H+1) le_rfl x (fun j hj => False.elim ((Nat.not_succ_le_self H)
    (hj.trans (hv j)))) (LinearMap.mem_ker.mp hx)

section Integral

variable {p : ℕ} [Fact p.Prime]

lemma red_radical (a : padicValSubring p) (ha : padicRed p a = 0) :
    a ∈ Ring.jacobson (padicValSubring p) := by
  rw [← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  intro y
  have hlt : ‖(y : ℂ_[p]) * (a : ℂ_[p])‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) y.property).trans_lt
      ((padicRed_eq_zero_iff p a).mp ha)
  have hn : ‖(y : ℂ_[p]) * (a : ℂ_[p]) + 1‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hlt.ne),
      norm_one,max_eq_right hlt.le]
  let z : padicValSubring p :=
    ⟨((y : ℂ_[p]) * (a : ℂ_[p]) + 1)⁻¹, by rw [mem_padicValSubring,norm_inv,hn,inv_one]⟩
  have he : z * (y*a+1) = 1 := by
    apply Subtype.ext
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero))
  refine ⟨z,?_⟩
  rw [mul_add,mul_one,← mul_assoc] at he
  rw [he,sub_self]
  exact zero_mem _

def residue (p : ℕ) [Fact p.Prime] (I : Type) :
    (I → padicValSubring p) →ₛₗ[padicRed p] (I → PadicResidueField p) := by
  refine ⟨⟨fun x i => padicRed p (x i),?_⟩,?_⟩
  · intro x y
    exact funext fun i => map_add (padicRed p) (x i) (y i)
  · intro c x
    exact funext fun i => map_mul (padicRed p) c (x i)

lemma residue_onto (p : ℕ) [Fact p.Prime] (I : Type) :
    Function.Surjective (residue p I) := by
  intro x
  choose y hy using fun i => (Ideal.Quotient.mk_surjective (x i))
  exact ⟨y,funext hy⟩

lemma residue_ker (x : I → padicValSubring p) (hx : residue p I x = 0) :
    x ∈ Ring.jacobson (padicValSubring p) • (⊤ : Submodule (padicValSubring p)
      (I → padicValSubring p)) := by
  let b := Pi.basisFun (padicValSubring p) I
  rw [← b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem_smul (red_radical (x i) (congrFun hx i)) Submodule.mem_top

def red (A : Matrix J I (padicValSubring p)) : Matrix J I (PadicResidueField p) :=
  A.map (padicRed p)

omit [Fintype J] in
lemma residue_mul (A : Matrix J I (padicValSubring p)) (x : I → padicValSubring p) :
    residue p J (A.mulVecLin x) = (red A).mulVecLin (residue p I x) := by
  funext j
  change padicRed p (A.mulVecLin x j) = _
  rw [Matrix.mulVecLin_apply,Matrix.mulVec_apply_eq_sum,Matrix.mulVecLin_apply,
    Matrix.mulVec_apply_eq_sum,map_sum]
  simp only [map_mul]
  rfl

theorem integral_split {H : ℕ} (D : Matrix J I (padicValSubring p))
    (E : Matrix L J (padicValSubring p))
    (h : ExactLevels w v u (red D) (red E) H)
    (ha : Lower w v (red D)) (hb : Lower v u (red E))
    (hz : ∀ x, E.mulVecLin (D.mulVecLin x) = 0) (hv : ∀ j, v j ≤ H) :
    Nonempty (SplitAt D.mulVecLin E.mulVecLin) := by
  have hz' (x : I → PadicResidueField p) : (red E).mulVecLin ((red D).mulVecLin x) = 0 := by
    obtain ⟨y,rfl⟩ := residue_onto p I x
    rw [← residue_mul,← residue_mul,hz,map_zero]
  exact split_of_residue D.mulVecLin E.mulVecLin (red D).mulVecLin (red E).mulVecLin
    (residue p I) (residue p J) (residue p L) (residue_onto _ _) (residue_onto _ _)
    residue_ker (residue_mul D) (residue_mul E) hz (h.exact_at ha hb hz' hv)

end Integral
end Fruit.Thin.Ordered.Slices
end
end

/- ThinOrderedTate -/
section
open Dwork Fruit.Rank Fruit.Nuclear
open scoped Classical
noncomputable section
namespace Fruit.Thin.Ordered.Slices

variable {p : ℕ} [Fact p.Prime] {I J L : Type}

/-- The low coordinates are the full initial segment, including the
last allowed height. -/
structure Cut (I : Type) (H : ℕ) where
  height : I → ℕ
  low : Finset I
  mem : ∀ i, i ∈ low ↔ height i ≤ H

namespace Cut

variable {H : ℕ} (A : Cut I H) (B : Cut J H) (C : Cut L H)

def weight (i : A.low) := A.height i.val

abbrev frame (p : ℕ) [Fact p.Prime] :
    LowBasis (padicValSubring p).subtype (A.low → padicValSubring p)
      (fun _ : I => PosReal.one) :=
  ⟨A.low,Pi.basisFun _ _,fun _ _ => rfl⟩

lemma coordinate (x : A.low → padicValSubring p) (i : A.low) :
    (A.frame p).point x i.val = (x i : ℂ_[p]) := by
  have he := (A.frame p).point_in x i
  rw [he]
  change (((Pi.basisFun (padicValSubring p) A.low).repr x i : padicValSubring p) :
    ℂ_[p]) = _
  rw [Pi.basisFun_repr]

lemma point_injective (p : ℕ) [Fact p.Prime] : Function.Injective (A.frame p).point := by
  intro x y hx
  funext i
  apply Subtype.ext
  exact (A.coordinate x i).symm.trans ((congrArg (fun z : Tate.Ball p I => z i.val) hx).trans
    (A.coordinate y i))

variable (D : Tate.Lattice p I →ₗ[padicValSubring p] Tate.Lattice p J)
    (E : Tate.Lattice p J →ₗ[padicValSubring p] Tate.Lattice p L)

def matrix : Matrix B.low A.low (padicValSubring p) :=
  fun j i => D (Finsupp.single i.val 1) j.val

lemma decreases (hd : Tate.Lower A.height B.height D) :
    Lower A.weight B.weight (red (A.matrix B D)) := by
  intro j i hij
  change padicRed p (D (Finsupp.single i.val 1) j.val) = 0
  rw [hd _ _ hij,map_zero]

lemma on_basis (hd : Tate.Lower A.height B.height D) (i : A.low) :
    Tate.extend D ((A.frame p).point ((A.frame p).basis i)) =
      (B.frame p).point ((A.matrix B D).mulVecLin ((A.frame p).basis i)) := by
  rw [(A.frame p).point_basis i]
  change Tate.extend D (Tate.basis p i.val) =
    (B.frame p).point ((A.matrix B D).mulVecLin (Pi.basisFun _ _ i))
  rw [Pi.basisFun_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  apply WeightedC0.ext
  intro j
  rw [Tate.extend_matrix]
  by_cases hj : j ∈ B.low
  · exact (B.coordinate (p := p) ((A.matrix B D).col i) ⟨j,hj⟩).symm
  have hi := (A.mem i.val).mp i.property
  have hlt : A.height i.val < B.height j :=
    hi.trans_lt (lt_of_not_ge (fun h => hj ((B.mem j).mpr h)))
  rw [hd _ _ hlt,(B.frame p).point_out _ (i := j) hj] <;> rfl

lemma on_point (hd : Tate.Lower A.height B.height D) (x : A.low → padicValSubring p) :
    Tate.extend D ((A.frame p).point x) =
      (B.frame p).point ((A.matrix B D).mulVecLin x) :=
  (A.frame p).point_map (B.frame p) _ (Tate.extend D).toLinearMap (A.on_basis B D hd) x

lemma square (hd : Tate.Lower A.height B.height D) (he : Tate.Lower B.height C.height E)
    (hz : E.comp D = 0) (x : A.low → padicValSubring p) :
    (B.matrix C E).mulVecLin ((A.matrix B D).mulVecLin x) = 0 := by
  apply C.point_injective p
  rw [← B.on_point C E he, ← A.on_point B D hd,
    ← ContinuousLinearMap.comp_apply, ← Tate.extend_comp, hz, Tate.extend_zero,
    zero_apply, LowBasis.point_zero]

def Symbols : Prop :=
  ExactLevels A.weight B.weight C.weight (red (A.matrix B D)) (red (B.matrix C E)) H

theorem contracted (hd : Tate.Lower A.height B.height D)
    (he : Tate.Lower B.height C.height E) (hz : E.comp D = 0)
    (hs : A.Symbols B C D E) :
    Nonempty (LowContraction (Tate.extend D) (Tate.extend E) B.low A.low) := by
  obtain ⟨S⟩ := integral_split (A.matrix B D) (B.matrix C E) hs
    (A.decreases B D hd) (B.decreases C E he) (A.square B C D E hd he hz)
    (fun j => (B.mem _).mp j.property)
  exact ⟨S.complete (τ := (padicValSubring p).subtype) (D := Tate.extend D) (E := Tate.extend E)
    (fun c => c.property) (A.frame p) (B.frame p) (C.frame p)
    (A.on_basis B D hd) (B.on_basis C E he)⟩

variable {ρ R : ℝ} {I' J' : Type}

lemma row_bound {T : Tate.Ball p I' →L[ℂ_[p]] Tate.Ball p I}
    (ht : Tate.Travel ρ A.height T) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hr : 0 < R) (hcost : ρ^(H+1) * R ≤ 1) (i : I) (hi : i ∉ A.low) :
    rowSup T i * R ≤ 1 := by
  have hh : H+1 ≤ A.height i := lt_of_not_ge fun h => hi ((A.mem i).mpr h)
  suffices rowSup T i ≤ ρ^(H+1) from
    (mul_le_mul_of_nonneg_right this hr.le).trans hcost
  apply (rowSup_le_iff (pow_nonneg hρ _)).mpr
  intro j
  change ‖T (Tate.basis p j) i‖ * (1 / 1 : ℝ) ≤ _
  rw [div_one,mul_one]
  exact (ht j i).trans (pow_le_pow_of_le_one hρ hρ' hh)

lemma bounded (x : Tate.Ball p I) : ‖Tate.extend D x‖ ≤ ‖x‖ :=
  ((Tate.extend D).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Tate.norm_extend D))

/-- Direct input to the positive spectral comparison. The two low
matrices and their reductions are computed from the ordered arrows. -/
theorem transfer (hd : Tate.Lower A.height B.height D)
    (he : Tate.Lower B.height C.height E) (hz : E.comp D = 0)
    (hs : A.Symbols B C D E)
    {D' : Tate.Ball p I' →ₗ[ℂ_[p]] Tate.Ball p J'}
    {Z : Submodule ℂ_[p] (Tate.Ball p J')}
    {T : Tate.Ball p J' →L[ℂ_[p]] Tate.Ball p J}
    {F : Tate.Ball p I' →L[ℂ_[p]] Tate.Ball p I}
    (hc : ∀ y, Tate.extend D (F y) = T (D' y))
    (hy : ∀ x ∈ Z, Tate.extend E (T x) = 0)
    (ht : Tate.Travel ρ B.height T) (hf : Tate.Travel ρ A.height F)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hr : 0 < R) (hcost : ρ^(H+1) * R ≤ 1) :
    ∃ U V, Transfer D' (Tate.extend D).toLinearMap Z (Tate.extend E).toLinearMap.ker
      T U F V (1/R) := by
  obtain ⟨S⟩ := A.contracted B C D E hd he hz hs
  have hsq (y : Tate.Ball p I) : Tate.extend E (Tate.extend D y) = 0 := by
    rw [← ContinuousLinearMap.comp_apply, ← Tate.extend_comp, hz, Tate.extend_zero,
      zero_apply]
  exact ⟨_,_,S.transfer (bounded D) (bounded E) hsq hc hy hr
    (B.row_bound ht hρ hρ' hr hcost) (A.row_bound hf hρ hρ' hr hcost)⟩

end Cut
end Fruit.Thin.Ordered.Slices
end
end

/- NuclearCubeSteps -/
section
open Dwork Finset Equiv Fruit.Rank.Tate
open Fruit.Fiber.Koszul (parity)
open Fruit.Digits (send send_mul mem_send)
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube

open Flat

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {t : ℕ} {side : Bool} {r : ℂ_[p]} {b d e : ℕ}

structure Transport (p : ℕ) [Fact p.Prime] (J : Type) (X : ℕ → Type) where
  π : Perm J
  T : ∀ t, Finset J → Op p X t

namespace Data
variable (C : Data p J X)

def action : Transport p J X := ⟨C.π,C.T⟩

def resting (D : ∀ t, J → Ball p (X (t+1)) →L[ℂ_[p]] Ball p (X t))
    (P : ∀ t, Op p X t) (hs : ∀ t i j x, D t i (D (t+1) j x) = D t j (D (t+1) i x))
    (hi : ∀ t x, P t (P t x) = P t x)
    (hc : ∀ t i x, P t (D t i x) = D t i (P (t+1) x)) : Data p J X :=
  ⟨1,D,fun _ _ => 0,P,fun _ _ _ => IsNuclear.zero,hs,by intros; simp,hi,
    by intros; simp,hc⟩

abbrev kernel (side : Bool) (t : ℕ) :=
  coinvariants (C.cutLower side t).toLinearMap (C.cutProj side t)

end Data

namespace Transport
variable (F G : Transport p J X)

abbrev whole (t : ℕ) : Ball p (Whole J X t) →L[ℂ_[p]] Ball p (Whole J X t) :=
  permute (facePerm F.π t) (fun I => F.T t I.val)

abbrev cut (side : Bool) (t : ℕ) :
    Ball p (Marked J X side t) →L[ℂ_[p]] Ball p (Marked J X side t) :=
  permute (slicePerm F.π side t) (fun u => F.T t u.val.2.val)

def comp : Transport p J X :=
  ⟨G.π * F.π,fun t I => (G.T t (send F.π I)).comp (F.T t I)⟩

def initial (p : ℕ) [Fact p.Prime] (J : Type) (X : ℕ → Type) : Transport p J X :=
  ⟨1,fun _ _ => 1⟩

omit [LinearOrder J] in
lemma move (I : Face J t) (x : Ball p (Whole J X t)) :
    get (facePerm F.π t I) (F.whole t x) = F.T t I.val (get I x) :=
  get_permute _ _ _ _

lemma move_cut (u : Slice J side t) (x : Ball p (Marked J X side t)) :
    get (slicePerm F.π side t u) (F.cut side t x) = F.T t u.val.2.val (get u x) :=
  get_permute _ _ _ _

omit [Fintype J] [LinearOrder J] in
lemma slice_mul (π τ : Perm J) (u : Slice J side t) :
    slicePerm (τ * π) side t u = slicePerm τ side t (slicePerm π side t u) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact Subtype.ext (send_mul π τ u.val.2.val)

omit [Fintype J] [LinearOrder J] in
lemma slice_one (u : Slice J side t) : slicePerm 1 side t u = u := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    ext j
    exact mem_send 1 u.val.2.val j

theorem cut_comp (side : Bool) (t : ℕ) :
    (F.comp G).cut side t = (G.cut side t).comp (F.cut side t) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Flat.ext
  intro u
  obtain ⟨u,rfl⟩ := (slicePerm (F.comp G).π side t).surjective u
  rw [move_cut,ContinuousLinearMap.comp_apply]
  change G.T t (send F.π u.val.2.val) (F.T t u.val.2.val (get u x)) =
    get (slicePerm (G.π * F.π) side t u) (G.cut side t (F.cut side t x))
  rw [slice_mul,G.move_cut,F.move_cut]
  rfl

lemma cut_initial (side : Bool) (t : ℕ) : (initial p J X).cut side t = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Flat.ext
  intro u
  have h := (initial p J X).move_cut u x
  change get (slicePerm 1 side t u) ((initial p J X).cut side t x) = get u x at h
  rwa [slice_one] at h

def run (f : ℕ → Transport p J X) : ℕ → Transport p J X
  | 0 => initial p J X
  | n+1 => (run f n).comp (f n)

omit [Fintype J] [LinearOrder J] in
lemma run_succ (f : ℕ → Transport p J X) (n : ℕ) :
    run f (n+1) = (run f n).comp (f n) := rfl

structure Chain (F : Transport p J X) (C E : Data p J X) : Prop where
  edge : ∀ t (I : Finset J), I.card = t → ∀ i ∉ I, ∀ x,
    F.T t I (parity ℂ_[p] i I • C.D t i x) =
      parity ℂ_[p] (F.π i) (send F.π I) • E.D t (F.π i) (F.T (t+1) (insert i I) x)
  project : ∀ t (I : Finset J), I.card = t → ∀ x, E.proj t (F.T t I x) = F.T t I (C.proj t x)

variable {F G} {C E H : Data p J X}

theorem Chain.full (h : F.Chain C E) (t : ℕ) (x : Ball p (Whole J X (t+1))) :
    E.lower t (F.whole (t+1) x) = F.whole t (C.lower t x) := by
  apply Flat.ext
  intro M
  obtain ⟨I,rfl⟩ := (facePerm F.π t).surjective M
  rw [F.move,E.lower_apply,C.lower_apply,map_sum,← Equiv.sum_comp F.π]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I.val
  · have hi' : F.π i ∈ (facePerm F.π t I).val := (mem_send _ _ _).mpr hi
    rw [E.edge_in _ _ hi',C.edge_in _ _ hi,map_zero]
  have hi' : F.π i ∉ (facePerm F.π t I).val := (mem_send _ _ _).not.mpr hi
  rw [E.edge_out _ _ hi',C.edge_out _ _ hi,face_insert _ _ _ hi,F.move,
    h.edge t I.val I.property i hi,face_val,above_val]

lemma spread_move (F : Transport p J X) (x : Ball p (Marked J X side t)) (j : J) :
    spread side (F.π j) (F.cut side t x) = F.whole t (spread side j x) := by
  apply Flat.ext
  intro I
  obtain ⟨I,rfl⟩ := (facePerm F.π t).surjective I
  rw [F.move]
  by_cases hi : matchesSide side j I
  · rw [spread_on ((matches_move F.π side j I).mpr hi),spread_on hi]
    exact F.move_cut ⟨(j,I),hi⟩ x
  rw [spread_off ((matches_move F.π side j I).not.mpr hi),spread_off hi,map_zero]

theorem Chain.lower (h : F.Chain C E) (side : Bool) (t : ℕ)
    (x : Ball p (Marked J X side (t+1))) :
    E.cutLower side t (F.cut side (t+1) x) = F.cut side t (C.cutLower side t x) := by
  apply Flat.ext
  intro u
  obtain ⟨u,rfl⟩ := (slicePerm F.π side t).surjective u
  rw [F.move_cut,E.cutLower_apply,C.cutLower_apply]
  change get (facePerm F.π t u.val.2)
    (E.lower t (spread side (F.π u.val.1) (F.cut side (t+1) x))) = _
  rw [F.spread_move,h.full,F.move]

theorem Chain.projection (h : F.Chain C E) (side : Bool) (t : ℕ)
    (x : Ball p (Marked J X side t)) :
    E.cutProj side t (F.cut side t x) = F.cut side t (C.cutProj side t x) := by
  apply Flat.ext
  intro u
  obtain ⟨u,rfl⟩ := (slicePerm F.π side t).surjective u
  rw [E.cut_project,F.move_cut,F.move_cut,C.cut_project,h.project _ _ u.val.2.property]

theorem Chain.relations (h : F.Chain C E) (side : Bool) (t : ℕ) :
    C.kernel side t ≤ (E.kernel side t).comap (F.cut side t).toLinearMap :=
  carries_coinvariants _ _ _ _ (fun x => ⟨_,(h.lower side t x).symm⟩) (h.projection side t)

def Low (F : Transport p J X) (C E : Data p J X) (side : Bool) (r : ℂ_[p]) (b d : ℕ) :=
  Carries (C.kernel side (bottom side)) (E.kernel side (bottom side))
    (F.cut side (bottom side)) r b d

def High (F : Transport p J X) (C E : Data p J X) (side : Bool) (t : ℕ) (R : ℝ) :=
  Shrink (C.cutLower side (t+1)).toLinearMap (E.cutLower side (t+1)).toLinearMap
    (C.cutLower side t).toLinearMap.ker (E.cutLower side t).toLinearMap.ker
    (F.cut side (t+1)) (F.cut side (t+2)) (1/R)

structure Paid (F : Transport p J X) (C E : Data p J X) (side : Bool)
    (r : ℂ_[p]) (b d : ℕ) : Prop where
  low : F.Low C E side r b d
  high : ∀ t, bottom side ≤ t → t+1 ≤ Fintype.card J → F.High C E side t (‖r‖^d)

theorem Paid.comp (f : F.Paid C E side r b d) (g : G.Paid E H side r b e) :
    (F.comp G).Paid C H side r b (d+e) where
  low := by
    unfold Low
    rw [cut_comp]
    exact g.low.comp f.low
  high t ht h := by
    unfold High
    have he : 1/‖r‖^(d+e) = 1/‖r‖^e * (1/‖r‖^d) := by
      rw [pow_add,one_div,one_div,one_div,mul_inv,mul_comm]
    rw [cut_comp,cut_comp,he]
    exact (g.high t ht h).comp (f.high t ht h)

theorem initial_paid (C : Data p J X) (side : Bool) (r : ℂ_[p]) (b : ℕ) :
    (initial p J X).Paid C C side r b 0 where
  low := by
    unfold Low
    rw [cut_initial]
    exact Carries.start _ _ _
  high t _ _ := by
    unfold High
    rw [cut_initial,cut_initial,pow_zero,div_one]
    refine ⟨zero_le_one,fun _ => rfl,fun _ hx => hx,C.cut_square side t,?_⟩
    exact fun x _ => ⟨0,by rw [one_apply_eq_self,map_zero,sub_zero,one_mul]⟩

theorem run_paid (f : ℕ → Transport p J X) (c : ℕ → Data p J X)
    (h : ∀ i < d, (f i).Paid (c i) (c (i+1)) side r b 1) :
    (run f d).Paid (c 0) (c d) side r b d := by
  induction d with
  | zero => exact initial_paid _ _ _ _
  | succ d ih =>
    exact (ih fun i hi => h i (by omega)).comp (h d (Nat.lt_succ_self _))

theorem Chain.low (hc : F.Chain C E)
    {s : Finset (Marked J X side (bottom side))}
    (h : RowCut (F.cut side (bottom side)) s ‖r‖) (hr : 1 ≤ ‖r‖)
    (W : Submodule ℂ_[p] (Ball p (Marked J X side (bottom side)) ⧸ E.kernel side (bottom side)))
    (hw : Within W b) (hl : ∀ x, (E.kernel side (bottom side)).mkQ (truncProj s x) ∈ W) :
    F.Low C E side r b 1 :=
  h.carries hr (hc.relations side _) W hw hl

theorem Chain.high (hc : F.Chain C E)
    {s : Finset (Marked J X side (t+1))} {u : Finset (Marked J X side (t+2))}
    (S : Thin.Ordered.LowContraction (E.cutLower side (t+1)) (E.cutLower side t) s u)
    (hd : ∀ y, ‖E.cutLower side (t+1) y‖ ≤ ‖y‖)
    (he : ∀ x, ‖E.cutLower side t x‖ ≤ ‖x‖)
    {R : ℝ} (hr : 0 < R) (ht : ∀ j ∉ s, rowSup (F.cut side (t+1)) j * R ≤ 1) :
    F.High C E side t R := by
  have hy (x : Ball p (Marked J X side (t+1))) (hx : C.cutLower side t x = 0) :
      E.cutLower side t (F.cut side (t+1) x) = 0 := by
    rw [hc.lower,hx,map_zero]
  refine ⟨by positivity,hc.lower side (t+1),hy,E.cut_square side t,?_⟩
  intro x hx
  have h := weighted_retract _ S.lower s (S.lower_norm hd he) S.lower_zero hr ht
  have h' := ((S.lower.comp (F.cut side (t+1))).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [ContinuousLinearMap.comp_apply,S.lower_eq,hy x hx,map_zero,sub_zero] at h'
  exact ⟨S.up (F.cut side (t+1) x),h'⟩

theorem paid (hl : F.Low C E side r b 1)
    (hh : ∀ t, bottom side ≤ t → t+1 ≤ Fintype.card J → F.High C E side t ‖r‖) :
    F.Paid C E side r b 1 :=
  ⟨hl,by rw [pow_one]; exact hh⟩

theorem cut_ext (hπ : F.π = G.π)
    (ht : ∀ t (I : Finset J), I.card = t → F.T t I = G.T t I)
    (side : Bool) (t : ℕ) : F.cut side t = G.cut side t := by
  have he : (fun u : Slice J side t => F.T t u.val.2.val) =
      fun u => G.T t u.val.2.val := funext fun u => ht t _ u.val.2.property
  unfold cut
  rw [hπ,he]

theorem close (C : Data p J X) (h : F.Paid C C side r b d)
    (hπ : F.π = C.π)
    (ht : ∀ t (I : Finset J), I.card = t → F.T t I = C.T t I) :
    C.Certificate side r b d := by
  have he : ∀ t, F.cut side t = C.cutOp side t :=
    cut_ext (G := C.action) hπ ht side
  constructor
  · have hl := h.low
    unfold Low at hl
    rw [he] at hl
    exact hl
  · intro t ht' hm
    have hh := h.high t ht' hm
    unfold High at hh
    rw [he,he] at hh
    exact hh

theorem certificate (C : Data p J X) (f : ℕ → Transport p J X) (c : ℕ → Data p J X)
    (h₀ : c 0 = C) (hd : c d = C)
    (h : ∀ i < d, (f i).Paid (c i) (c (i+1)) side r b 1)
    (hπ : (run f d).π = C.π)
    (ht : ∀ t (I : Finset J), I.card = t → (run f d).T t I = C.T t I) :
    C.Certificate side r b d := by
  have he := run_paid f c h
  rw [h₀,hd] at he
  exact close C he hπ ht

end Transport

section Decay

variable {I A : Type} [Fintype I] {h : A → ℕ} {ρ : ℝ}

omit [Fintype I] in
lemma Flat.basis_pair (i : I) (a : A) :
    put i (basis p a) = basis p (i,a) := Raw.along_basis p (Prod.mk i) a

theorem Flat.travel (π : Perm I) (T : I → Ball p A →L[ℂ_[p]] Ball p A)
    (hρ : 0 ≤ ρ) (ht : ∀ i, Travel ρ h (T i)) :
    Travel ρ (fun z : I × A => h z.2) (permute π T) := by
  rintro ⟨i,a⟩ ⟨j,u⟩
  rw [← Flat.basis_pair i a,permute_put]
  change ‖get j (put (π i) (T i (basis p a))) u‖ ≤ ρ ^ h u
  by_cases he : j = π i
  · subst j
    rw [get_put]
    exact ht i a u
  rw [get_other he,WeightedC0.zero_apply,norm_zero]
  exact pow_nonneg hρ _

def marks (I : Type) [Fintype I] (s : Finset A) := (univ : Finset I) ×ˢ s

theorem Flat.travel_rows {T : Ball p (I × A) →L[ℂ_[p]] Ball p (I × A)}
    (ht : Travel (Raw.rate p) (fun z : I × A => h z.2) T)
    {n : ℕ} (s : Finset A) (hs : 8 ≤ n) (hl : ∀ a ∉ s, n+2 ≤ h a)
    (hn : IsNuclear T) :
    RowCut T (marks I s) ((Real.sqrt p)^(n+3)) := by
  have hρ := (Raw.rate_pos p).le
  have hu := (Raw.rate_lt_one p).le
  apply cut_of_rows _ hs hn
  · intro j i
    exact (ht i j).trans (pow_le_one₀ hρ hu)
  · rintro ⟨j,a⟩ hj i
    have ha : a ∉ s := fun h => hj (mem_product.mpr ⟨mem_univ _,h⟩)
    exact (ht i (j,a)).trans (pow_le_pow_of_le_one hρ hu (hl a ha))

end Decay

namespace Transport
variable {F : Transport p J X} {C E : Data p J X}
    {h : X t → ℕ} {n m k : ℕ}

theorem travel (F : Transport p J X) (side : Bool) (t : ℕ) {w : X t → ℕ}
    (ht : ∀ I : Finset J, I.card = t → Travel (Raw.rate p) w (F.T t I)) :
    Travel (Raw.rate p) (fun z : Marked J X side t => w z.2) (F.cut side t) :=
  Flat.travel _ _ (Raw.rate_pos p).le fun u => ht _ u.val.2.property

theorem rows (F : Transport p J X) (side : Bool) (t : ℕ) {w : X t → ℕ}
    (ht : ∀ I : Finset J, I.card = t → Travel (Raw.rate p) w (F.T t I))
    (hn : ∀ I : Finset J, I.card = t → IsNuclear (F.T t I))
    (s : Finset (X t)) (hs : 8 ≤ n) (hl : ∀ a ∉ s, n+2 ≤ w a) :
    RowCut (F.cut side t) (marks (Slice J side t) s) ((Real.sqrt p)^(n+3)) :=
  Flat.travel_rows (F.travel side t ht) s hs hl
    (Flat.nuclear _ _ fun u => hn _ u.val.2.property)

set_option maxHeartbeats 650000 in
theorem Chain.low_columns (hc : F.Chain C E) (hm : J ≃ Fin m)
    (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    {w : X (bottom side) → ℕ} (s : Finset (X (bottom side)))
    (hR : RowCut (F.cut side (bottom side)) (marks (Slice J side (bottom side)) s)
      ((Real.sqrt p)^(n-m+3)))
    (hs : ∀ a ∈ s, w a < n-m+2)
    (hb : let U := columnSpan (E.kernel side (bottom side)) (marks (Slice J side (bottom side)) s)
            (fun z => hm z.1.val.1) (fun z => w z.2)
          ∀ i h, h ≤ n-m+1 → LayerCost (U i h) (U i (h+1)) (Rank.columnBound n (m-1) k)) :
    F.Low C E side r (Rank.endpoint n m k) 1 := by
  rw [← hr] at hR
  have h1 : 1 ≤ ‖r‖ := by rw [hr]; exact one_le_pow₀ (sqrt_base p)
  have hh (z : Marked J X side (bottom side)) (hz : z ∈ marks (Slice J side (bottom side)) s) :
      w z.2 < n-m+2 := hs _ (mem_product.mp hz).2
  exact RowCut.graded (n := n) (m := m) (t := k) (U := C.kernel side (bottom side))
    (V := E.kernel side (bottom side)) (tag := fun z => hm z.1.val.1)
    (height := fun z => w z.2) hR h1 (hc.relations side _) hh hb

end Transport


namespace Transport

variable {C E H : Data p J X} {F G : Transport p J X}

lemma Chain.comp (f : F.Chain C E) (g : G.Chain E H) : (F.comp G).Chain C H where
  edge t I ht i hi x := by
    have h₁ : (send F.π I).card = t := (Digits.send_card _ _).trans ht
    have h₂ : F.π i ∉ send F.π I := (mem_send _ _ _).not.mpr hi
    have h₃ : send F.π (insert i I) = insert (F.π i) (send F.π I) := by
      rw [send,map_insert]
      rfl
    simp only [Transport.comp,ContinuousLinearMap.comp_apply,f.edge t I ht i hi,
      g.edge t _ h₁ _ h₂,send_mul,Perm.mul_apply,h₃]
  project t I ht x := by
    change H.proj t (G.T t (send F.π I) (F.T t I x)) = _
    rw [g.project _ _ ((Digits.send_card _ _).trans ht),f.project t I ht]
    rfl

lemma initial_chain (C : Data p J X) : (initial p J X).Chain C C where
  edge t I _ i _ x := by
    have he : send (1 : Perm J) I = I := by
      ext j
      exact mem_send 1 I j
    change parity ℂ_[p] i I • C.D t i x = parity ℂ_[p] i (send 1 I) • C.D t i x
    rw [he]
  project _ _ _ _ := rfl

theorem run_chain (f : ℕ → Transport p J X) (c : ℕ → Data p J X)
    (h : ∀ i < d, (f i).Chain (c i) (c (i+1))) :
    (run f d).Chain (c 0) (c d) := by
  induction d with
  | zero => exact initial_chain _
  | succ d ih =>
    exact (ih fun i hi => h i (by omega)).comp (h d (Nat.lt_succ_self _))

def NuclearAt (F : Transport p J X) := ∀ t (I : Finset J), I.card = t → IsNuclear (F.T t I)

omit [Fintype J] [LinearOrder J] in
theorem NuclearAt.finish (hn : G.NuclearAt) (F : Transport p J X) : (F.comp G).NuclearAt :=
  fun t _ hi => (hn t _ ((Digits.send_card _ _).trans hi)).comp_right _

omit [Fintype J] [LinearOrder J] in
lemma run_nuclear (f : ℕ → Transport p J X) (hd : 0 < d) (h : (f (d-1)).NuclearAt) :
    (run f d).NuclearAt := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact h.finish (run f u)

def Chain.closeData (h : F.Chain C C) (hn : F.NuclearAt) : Data p J X :=
  ⟨F.π,C.D,F.T,C.proj,hn,C.square,h.edge,C.idem,h.project,C.proj_d⟩

lemma Paid.to_certificate (h : F.Paid C C side r b d) (hc : F.Chain C C) (hn : F.NuclearAt) :
    (hc.closeData hn).Certificate side r b d :=
  ⟨h.low,h.high⟩

def runData (f : ℕ → Transport p J X) (c : ℕ → Data p J X) (hd : 0 < d)
    (hend : c d = c 0) (hc : ∀ i < d, (f i).Chain (c i) (c (i+1)))
    (hn : (f (d-1)).NuclearAt) : Data p J X :=
  (show (run f d).Chain (c 0) (c 0) by
    have h := run_chain f c hc
    rw [hend] at h
    exact h).closeData (run_nuclear f hd hn)

theorem runData_cert (f : ℕ → Transport p J X) (c : ℕ → Data p J X) (hd : 0 < d)
    (hend : c d = c 0) (hc : ∀ i < d, (f i).Chain (c i) (c (i+1)))
    (hn : (f (d-1)).NuclearAt)
    (h : ∀ i < d, (f i).Paid (c i) (c (i+1)) side r b 1) :
    (runData f c hd hend hc hn).Certificate side r b d := by
  have h' := run_paid f c h
  rw [hend] at h'
  exact ⟨h'.low,h'.high⟩

end Transport


namespace Transport

variable (f : ℕ → Transport p J X)

omit [Fintype J] [LinearOrder J] in
lemma run_perm {n : ℕ} (h : ∀ i < n, (f i).π = 1) : (run f n).π = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n).π * (run f n).π = 1
    rw [h n (Nat.lt_succ_self _),one_mul]
    exact ih fun i hi => h i (by omega)

omit [Fintype J] [LinearOrder J] in
lemma last_perm {n : ℕ} (h : ∀ i < n, (f i).π = 1) : (run f (n+1)).π = (f n).π := by
  change (f n).π * (run f n).π = (f n).π
  rw [run_perm f h,mul_one]

omit [Fintype J] [LinearOrder J] in
lemma word {n : ℕ} (h : ∀ i < n, (f i).π = 1) (t : ℕ) (I : Finset J) :
    (run f (n+1)).T t I = Word.compose (fun i => (f i).T t I) (n+1) := by
  have he : send (1 : Perm J) I = I := by
    ext j
    exact mem_send 1 I j
  induction n with
  | zero =>
    change ((f 0).T t (send 1 I)).comp 1 = _
    rw [he]
    rfl
  | succ n ih =>
    change ((f (n+1)).T t (send (run f (n+1)).π I)).comp ((run f (n+1)).T t I) = _
    rw [run_perm f h,he,ih (fun i hi => h i (by omega))]
    rfl

theorem word_certificate (C : Data p J X) (c : ℕ → Data p J X)
    (h₀ : c 0 = C) (hd : c (d+1) = C)
    (h : ∀ i < d+1, (f i).Paid (c i) (c (i+1)) side r b 1)
    (hi : ∀ i < d, (f i).π = 1) (hπ : (f d).π = C.π)
    (ht : ∀ t (I : Finset J), I.card = t →
      Word.compose (fun i => (f i).T t I) (d+1) = C.T t I) :
    C.Certificate side r b (d+1) :=
  certificate C f c h₀ hd h ((last_perm f hi).trans hπ)
    fun t I hI => (word f hi t I).trans (ht t I hI)

end Transport

end Fruit.Nuclear.Cube
end
end

/- NuclearCubeSymbols -/
section
open Dwork Finset Equiv Fruit.Rank
open Fruit.Rank.Tate (Ball Lattice Lower Travel basis)
open Fruit.Thin.Ordered.Slices (Cut)
open Fruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace Fruit.Nuclear.Cube

open Flat

variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [LinearOrder J]
    {X : ℕ → Type} {t n m k : ℕ} {side : Bool} {r : ℂ_[p]}

section IntegralMatrix

variable {I K : Type}

structure Bounded (a : I → ℕ) (b : K → ℕ)
    (F : Ball p I →L[ℂ_[p]] Ball p K) : Prop where
  norm : ∀ i j, ‖F (basis p i) j‖ ≤ 1
  lower : ∀ i j, a i < b j → F (basis p i) j = 0

namespace Bounded
variable {a : I → ℕ} {b : K → ℕ} {F : Ball p I →L[ℂ_[p]] Ball p K}

theorem from_lower {L : Lattice p I →ₗ[padicValSubring p] Lattice p K}
    (h : Lower a b L) : Bounded a b (Tate.extend L) where
  norm i j := by
    rw [Tate.extend_matrix]
    exact (L (Finsupp.single i 1) j).property
  lower i j hij := by rw [Tate.extend_matrix,h i j hij]; rfl

variable (hf : ∀ h, {j | b j ≤ h}.Finite) (h : Bounded a b F)

def column (i : I) : Lattice p K :=
  Finsupp.onFinset (hf (a i)).toFinset (fun j => ⟨F (basis p i) j,h.norm i j⟩) (by
    intro j hj
    apply (hf (a i)).mem_toFinset.mpr
    exact le_of_not_gt fun hl => hj (Subtype.ext (h.lower i j hl)))

def integral : Lattice p I →ₗ[padicValSubring p] Lattice p K :=
  Finsupp.linearCombination _ (column hf h)

lemma entry (i : I) (j : K) :
    (integral hf h (Finsupp.single i 1) j : ℂ_[p]) = F (basis p i) j := by
  rw [integral,Finsupp.linearCombination_single,one_smul]
  rfl

lemma integral_lower : Lower a b (integral hf h) := by
  intro i j hij
  exact Subtype.ext ((entry hf h i j).trans (h.lower i j hij))

lemma recover : Tate.extend (integral hf h) = F := by
  apply ext_single
  intro i
  apply WeightedC0.ext
  intro j
  change Tate.extend (integral hf h) (basis p i) j = F (basis p i) j
  rw [Tate.extend_matrix,entry]

end Bounded

theorem extend_faithful (L : Lattice p I →ₗ[padicValSubring p] Lattice p K)
    (h : Tate.extend L = 0) : L = 0 := by
  apply Tate.linear_test
  intro i
  ext j
  change (L (Finsupp.single i 1) j : ℂ_[p]) = 0
  rw [← Tate.extend_matrix,h,zero_apply,WeightedC0.zero_apply]

end IntegralMatrix

structure Heights (X : ℕ → Type) where
  h : ∀ t, X t → ℕ
  finite : ∀ t h', {j | h t j ≤ h'}.Finite

namespace Heights

variable (w : Heights X)

def onMark (t : ℕ) (z : Marked J X side t) := w.h t z.2

omit [LinearOrder J] in
theorem onMark_finite (side : Bool) (t H : ℕ) :
    {z : Marked J X side t | w.onMark t z ≤ H}.Finite := by
  exact (Set.finite_univ.prod (w.finite t H)).subset fun z hz => ⟨Set.mem_univ _,hz⟩

def initial (J : Type) [Fintype J] [LinearOrder J] (side : Bool) (t H : ℕ) :
    Cut (Marked J X side t) H where
  height := w.onMark t
  low := marks (Slice J side t) (w.finite t H).toFinset
  mem z := by simp only [marks,mem_product,mem_univ,true_and,Set.Finite.mem_toFinset]; rfl

end Heights

section Coefficients

omit [Fintype J] in
lemma parity_unit (p : ℕ) [Fact p.Prime] (i : J) (I : Finset J) :
    ‖parity ℂ_[p] i I‖ = 1 := by rw [parity,norm_pow,norm_neg,norm_one,one_pow]

omit [Fintype J] in
lemma sum_unit (s : Finset J) (f : J → ℂ_[p]) (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,norm_zero]; exact zero_le_one
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i) ih)

lemma spread_put (u : Slice J side t) (x : Ball p (X t)) (j : J) (I : Face J t) :
    get I (spread side j (put u x)) = if j = u.val.1 ∧ I = u.val.2 then x else 0 := by
  by_cases h : matchesSide side j I
  · rw [spread_on h]
    split
    · rename_i he
      have he' : (⟨(j,I),h⟩ : Slice J side t) = u := Subtype.ext (Prod.ext he.1 he.2)
      rw [he',get_put]
    · rename_i he
      exact get_other (fun e => he ⟨congrArg (fun z => z.val.1) e,congrArg (fun z => z.val.2) e⟩) _
  rw [spread_off h]
  split
  · rename_i he
    exact (h (by rw [he.1,he.2]; exact u.property)).elim
  · rfl

lemma face_point (u : Slice J side t) (a : X t) (j : J) (I : Face J t) :
    get I (spread side j (basis p (u,a))) =
      if j = u.val.1 ∧ I = u.val.2 then basis p a else 0 := by
  rw [← Flat.basis_pair,spread_put]

namespace Data

variable (C : Data p J X)

theorem bounded_cut (w : Heights X) (side : Bool) (t : ℕ)
    (hd : ∀ i, Bounded (w.h (t+1)) (w.h t) (C.D t i)) :
    Bounded (w.onMark (side := side) (t+1)) (w.onMark t) (C.cutLower side t) := by
  constructor
  · rintro ⟨u,a⟩ ⟨v,b⟩
    rw [← get_apply v,cutLower_apply,C.lower_apply,WeightedC0.sum_apply]
    apply sum_unit
    intro i
    by_cases hi : i ∈ v.val.2.val
    · rw [C.edge_in _ _ hi,WeightedC0.zero_apply,norm_zero]
      exact zero_le_one
    rw [C.edge_out _ _ hi,face_point,WeightedC0.smul_apply,norm_mul,parity_unit,one_mul]
    split
    · exact (hd i).norm a b
    · rw [map_zero,WeightedC0.zero_apply,norm_zero]
      exact zero_le_one
  · rintro ⟨u,a⟩ ⟨v,b⟩ hab
    rw [← get_apply v,cutLower_apply,C.lower_apply,WeightedC0.sum_apply]
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ v.val.2.val
    · rw [C.edge_in _ _ hi,WeightedC0.zero_apply]
    rw [C.edge_out _ _ hi,face_point,WeightedC0.smul_apply]
    split
    · rw [(hd i).lower a b hab,mul_zero]
    · rw [map_zero,WeightedC0.zero_apply,mul_zero]

end Data
end Coefficients

/- The caller supplies integral, degree-nonincreasing individual
   arrows. The matrix for all marked copies is computed from these. -/
structure Integral (C : Data p J X) (w : Heights X) : Prop where
  edge : ∀ t i, Bounded (w.h (t+1)) (w.h t) (C.D t i)

namespace Integral
variable {C : Data p J X} {w : Heights X} (A : Integral C w)

def matrix (side : Bool) (t : ℕ) :
    Lattice p (Marked J X side (t+1)) →ₗ[padicValSubring p] Lattice p (Marked J X side t) :=
  Bounded.integral (w.onMark_finite side t) (C.bounded_cut w side t (A.edge t))

lemma lower (side : Bool) (t : ℕ) :
    Lower (w.onMark (side := side) (t+1)) (w.onMark t) (A.matrix side t) :=
  Bounded.integral_lower _ _

lemma recover (side : Bool) (t : ℕ) :
    Tate.extend (A.matrix side t) = C.cutLower side t :=
  Bounded.recover _ _

lemma entry (side : Bool) (t : ℕ) (u : Marked J X side (t+1)) (v : Marked J X side t) :
    (A.matrix side t (Finsupp.single u 1) v : ℂ_[p]) = C.cutLower side t (basis p u) v :=
  Bounded.entry _ _ u v

lemma square (side : Bool) (t : ℕ) :
    (A.matrix side t).comp (A.matrix side (t+1)) = 0 := by
  apply extend_faithful
  rw [Tate.extend_comp,recover,recover]
  exact ContinuousLinearMap.ext (C.cut_square side t)

def Symbols (side : Bool) (t H : ℕ) : Prop :=
  (w.initial J side (t+2) H).Symbols (w.initial J side (t+1) H) (w.initial J side t H)
    (A.matrix side (t+1)) (A.matrix side t)

theorem contraction {H : ℕ} (hs : A.Symbols side t H) :
    Nonempty (Thin.Ordered.LowContraction (C.cutLower side (t+1)) (C.cutLower side t)
      (w.initial J side (t+1) H).low (w.initial J side (t+2) H).low) := by
  have h := (w.initial J side (t+2) H).contracted (w.initial J side (t+1) H)
    (w.initial J side t H) _ _ (A.lower side (t+1)) (A.lower side t) (A.square side t) hs
  rwa [A.recover,A.recover] at h

include A in
lemma norm (side : Bool) (t : ℕ) (x : Ball p (Marked J X side (t+1))) :
    ‖C.cutLower side t x‖ ≤ ‖x‖ := by
  rw [← A.recover side t]
  exact Cut.bounded _ _

end Integral

namespace Transport

variable {C E : Data p J X} {F : Transport p J X} {w : Heights X}

theorem Chain.high_symbols (hc : F.Chain C E) (A : Integral E w)
    (hn : 8 ≤ n) (hs : A.Symbols side t (n+1))
    (ht : ∀ I : Finset J, I.card = t+1 → Travel (Raw.rate p) (w.h (t+1)) (F.T (t+1) I)) :
    F.High C E side t ((Real.sqrt p)^(n+3)) := by
  have hr : 0 < (Real.sqrt p)^(n+3) := zero_lt_one.trans_le (one_le_pow₀ (sqrt_base p))
  obtain ⟨S⟩ := A.contraction hs
  exact hc.high S (A.norm side (t+1)) (A.norm side t) hr
    ((w.initial J side (t+1) (n+1)).row_bound (F.travel side (t+1) ht)
      (Raw.rate_pos p).le (Raw.rate_lt_one p).le hr (rate_gap p hn le_rfl))

theorem rows_of_height (F : Transport p J X) (w : Heights X) (side : Bool) (t : ℕ)
    (hn : 8 ≤ n) (ht : ∀ I : Finset J, I.card = t →
      Travel (Raw.rate p) (w.h t) (F.T t I)) :
    RowCut (F.cut side t) (w.initial J side t (n+1)).low ((Real.sqrt p)^(n+3)) := by
  apply travel_cut (F.travel side t ht)
    (finite_height (fun h => (w.onMark_finite side t h).subset fun _ hx => Nat.le_of_lt hx)) hn
  intro j hj
  exact lt_of_not_ge fun hj' => hj (((w.initial J side t (n+1)).mem j).mpr hj')

def Layers (E : Data p J X) (w : Heights X) (side : Bool) (a : J ≃ Fin m)
    (n k : ℕ) : Prop :=
  let u := bottom side
  let U := columnSpan (E.kernel side u) (w.initial J side u (n-m+1)).low
    (fun z => a z.1.val.1) (w.onMark u)
  ∀ i h, h ≤ n-m+1 → LayerCost (U i h) (U i (h+1)) (Rank.columnBound n (m-1) k)

theorem Chain.paid_symbols (hc : F.Chain C E) (A : Integral E w)
    (hm : J ≃ Fin m) (hp : 0 < m) (hn : 8 ≤ n-m) (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (ht : ∀ t, bottom side ≤ t → t ≤ Fintype.card J →
      ∀ I : Finset J, I.card = t → Travel (Raw.rate p) (w.h t) (F.T t I))
    (hs : ∀ t, bottom side ≤ t → t+1 ≤ Fintype.card J → A.Symbols side t (n-m+1))
    (hl : Layers E w side hm n k) :
    F.Paid C E side r (Rank.endpoint n m k) 1 := by
  have hbase : bottom side ≤ Fintype.card J := by
    have h := Fintype.card_congr hm
    rw [Fintype.card_fin] at h
    cases side <;> simp [bottom]
    omega
  refine paid ?_ ?_
  · have hcut := F.rows_of_height w side (bottom side) hn (ht _ le_rfl hbase)
    exact hc.low_columns hm hr (w := w.h (bottom side)) (w.finite _ (n-m+1)).toFinset
      hcut (fun a ha => Nat.lt_succ_of_le ((w.finite _ _).mem_toFinset.mp ha)) hl
  intro t h₁ h₂
  rw [hr]
  exact hc.high_symbols A hn (hs t h₁ h₂) (ht _ (by omega) h₂)

end Transport

namespace Transport

variable {d : ℕ} {f : ℕ → Transport p J X} {c : ℕ → Data p J X} {w : ℕ → Heights X}

/- Only the target heights enter the decay and the symbol tests.
   Each phase can use its own differential and projection. -/
structure Schedule (f : ℕ → Transport p J X) (c : ℕ → Data p J X)
    (w : ℕ → Heights X) (d : ℕ) : Prop where
  positive : 0 < d
  back : c d = c 0
  chain : ∀ i < d, (f i).Chain (c i) (c (i+1))
  integral : ∀ i < d, Integral (c (i+1)) (w (i+1))
  travel : ∀ i < d, ∀ t (I : Finset J), I.card = t →
    Travel (Raw.rate p) ((w (i+1)).h t) ((f i).T t I)

namespace Schedule

variable (S : Schedule f c w d)

include S in
lemma nuclear (i : ℕ) (hi : i < d) : (f i).NuclearAt := by
  intro t I ht
  let a := w (i+1)
  have hs := finite_height (h := a.h t)
    (fun h => (a.finite t h).subset fun _ hx => Nat.le_of_lt hx)
  have hp := (Raw.rate_pos p).le
  refine IsNuclear.of_tendsto_row_bound (b := fun j => Raw.rate p ^ a.h t j)
    (fun j => pow_nonneg hp _) (fun j k => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hp (Raw.rate_lt_one p)).comp hs)
  change ‖(f i).T t I (basis p k) j‖ * (1 / 1 : ℝ) ≤ _
  rw [div_one,mul_one]
  exact S.travel i hi t I ht k j

def period : Data p J X :=
  runData f c S.positive S.back S.chain (S.nuclear _ (Nat.sub_lt S.positive Nat.one_pos))

lemma period_perm : S.period.π = (run f d).π := rfl

lemma period_op (t : ℕ) (I : Finset J) : S.period.T t I = (run f d).T t I := rfl

lemma period_proj (t : ℕ) : S.period.proj t = (c 0).proj t := rfl

structure Tests (a : J ≃ Fin m) (n k : ℕ) (side : Bool) : Prop where
  high : ∀ i (hi : i < d), ∀ t, bottom side ≤ t → t+1 ≤ Fintype.card J →
    (S.integral i hi).Symbols side t (n-m+1)
  low : ∀ i < d, Layers (c (i+1)) (w (i+1)) side a n k

variable {a : J ≃ Fin m}

theorem certificate (hp : 0 < m) (hn : 8 ≤ n-m)
    (hr : ‖r‖ = (Real.sqrt p)^(n-m+3)) (h : S.Tests a n k side) :
    S.period.Certificate side r (Rank.endpoint n m k) d := by
  apply runData_cert
  intro i hi
  exact (S.chain i hi).paid_symbols (S.integral i hi) a hp hn hr
    (fun t _ _ => S.travel i hi t) (h.high i hi) (h.low i hi)

theorem charges (hp : 0 < m) (hn : 8 ≤ n-m)
    (hr : ‖r‖ = (Real.sqrt p)^(n-m+3)) (h : ∀ side, S.Tests a n k side)
    {U V : Block p} (he : ∀ l, 1 ≤ l → U.trace l - V.trace l = S.period.alternating l) :
    RootBound U.op V.op (‖r‖^d) ((‖r‖^d)^Rank.endpoint n m k) ∧
    RootBound V.op U.op (‖r‖^d) ((‖r‖^d)^Rank.endpoint n m k) := by
  have hR : 0 < ‖r‖^d := by
    rw [hr]
    exact zero_lt_one.trans_le (one_le_pow₀ (one_le_pow₀ (sqrt_base p)))
  exact S.period.charges (a.symm ⟨0,hp⟩) hR
    (S.certificate hp hn hr (h false)) (S.certificate hp hn hr (h true)) he

theorem model (hp : 0 < m) (hn : 8 ≤ n-m)
    (hr : ‖r‖ = (Real.sqrt p)^(n-m+3)) (h : ∀ side, S.Tests a n k side)
    {T : ℕ → ℤ} (he : ∀ l, 1 ≤ l → (T l : ℂ_[p]) = S.period.alternating l) :
    Spectrum.Model p ((Real.sqrt p ^ d)^(n-m+3))
      (((Real.sqrt p ^ d)^(n-m+3))^(2*m*(n-m+2)*Rank.columnBound n (m-1) k)) T := by
  have hm := (Fintype.card_congr a).trans (Fintype.card_fin m)
  exact S.period.model (a.symm ⟨0,hp⟩) hm hr
    (S.certificate hp hn hr (h false)) (S.certificate hp hn hr (h true)) he

end Schedule
end Transport

end Fruit.Nuclear.Cube
end
end
