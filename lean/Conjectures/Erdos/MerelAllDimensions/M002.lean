import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M000

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.WittJet.Weight
section
abbrev sourceTypeUp0828.{u} {α : Sort u} (_ : α) : Sort u := α
section Family
open SetLike
variable {K A B M : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] [AddCommMonoid M]
  {𝒜 : M → Submodule K A}
instance SetLike.GradedMonoid.map [CommSemiring B] [Algebra K B] [GradedMonoid 𝒜]
    (f : A →ₐ[K] B) : GradedMonoid fun c ↦ (𝒜 c).map f.toLinearMap where
  one_mem := ⟨1, one_mem_graded 𝒜, map_one f⟩
  mul_mem := by
    rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem_graded ha hb, map_mul f a b⟩
variable (𝒜) [GradedMonoid 𝒜]
theorem Submodule.graded_pow_le (c : M) (m : ℕ) : 𝒜 c ^ m ≤ 𝒜 (m • c) := by
  induction m with
  | zero => simpa using one_mem_graded 𝒜
  | succ m ih =>
    rw [succ_nsmul]
    exact mul_le.mpr fun _ hx _ hy => mul_mem_graded (ih hx) hy
noncomputable def SetLike.reesRing : Subalgebra K (AddMonoidAlgebra A M) where
  carrier := {f | ∀ c, f.coeff c ∈ 𝒜 c}; add_mem' hf hg c := add_mem (hf c) (hg c)
  mul_mem' hf hg c := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine sum_mem fun a _ => sum_mem fun b _ => ite_mem.mpr ⟨?_, fun _ => zero_mem _⟩
    rintro rfl
    exact mul_mem_graded (hf a) (hg b)
  algebraMap_mem' a := (Finsupp.comap_lsingle_submodule 𝒜 0).ge (algebraMap_mem_graded 𝒜 a)
theorem SetLike.single_mem_reesRing {c : M} {a : A} : .single c a ∈ reesRing 𝒜 ↔ a ∈ 𝒜 c :=
  SetLike.ext_iff.1 (Finsupp.comap_lsingle_submodule 𝒜 c) a
end Family
namespace MvPolynomial
variable {σ M R : Type*} [CommSemiring R] [AddCommMonoid M] {w : σ → M} {c c' : M}
  {f g : MvPolynomial σ R}
instance srcUp08281 : sourceTypeUp0828 (@WeightedHomogeneousSubmodule.gradedMonoid) := @WeightedHomogeneousSubmodule.gradedMonoid
section Filtration
variable (R) [PartialOrder M]
noncomputable def weightLE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | Finsupp.weight w a ≤ c}
noncomputable def weightGE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | c ≤ Finsupp.weight w a}
variable {R}
theorem mem_weightLE : f ∈ weightLE R w c ↔ ∀ a ∈ f.support, Finsupp.weight w a ≤ c :=
  mem_restrictSupport_iff R
theorem mem_weightGE : f ∈ weightGE R w c ↔ ∀ a ∈ f.support, c ≤ Finsupp.weight w a :=
  mem_restrictSupport_iff R
theorem mem_weightLE_one_iff_totalDegree_le {d : ℕ} :
    f ∈ weightLE R (1 : σ → ℕ) d ↔ f.totalDegree ≤ d := by
  simp [mem_weightLE, totalDegree, Finsupp.weight_apply]
theorem monomial_mem_weightLE (a : σ →₀ ℕ) (r : R) :
    monomial a r ∈ weightLE R w (Finsupp.weight w a) := by
  simp [weightLE]
theorem monomial_mem_weightGE (a : σ →₀ ℕ) (r : R) :
    monomial a r ∈ weightGE R w (Finsupp.weight w a) :=
  monomial_mem_weightLE (M := Mᵒᵈ) a r
theorem X_mem_weightLE (v : σ) : X v ∈ weightLE R w (w v) := by
  simp [X, weightLE, Finsupp.weight_single]
theorem X_mem_weightGE (v : σ) : X v ∈ weightGE R w (w v) :=
  X_mem_weightLE (M := Mᵒᵈ) v
theorem weightLE_mono : Monotone (weightLE R w) :=
  fun _ _ h => restrictSupport_mono R fun _ ha => ha.trans h
theorem exists_mem_weightLE [IsDirectedOrder M] (w : σ → M) (f : MvPolynomial σ R) :
    ∃ c, f ∈ weightLE R w c :=
  (f.support.finite_toSet.image (Finsupp.weight w)).bddAbove.imp fun _ hc ↦
    mem_weightLE.2 fun a ha ↦ hc ⟨a, ha, rfl⟩
variable [IsOrderedAddMonoid M]
theorem weightLE_le_weightLE_nsmul {w' : σ → ℕ} {d : ℕ} (hc : 0 ≤ c) (le : ∀ v, w v ≤ w' v • c) :
    weightLE R w' d ≤ weightLE R w (d • c) :=
  restrictSupport_mono R fun a ha ↦ calc
    a.weight w ≤ a.weight w' • c := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, smul_assoc]
      grw [le]
    _ ≤ d • c := nsmul_le_nsmul_left hc ha
theorem mem_weightLE_of_totalDegree_le {d : ℕ} (hc : 0 ≤ c) (hf : f.totalDegree ≤ d)
    (hw : ∀ v, w v ≤ c := by simp) : f ∈ weightLE R w (d • c) :=
  weightLE_le_weightLE_nsmul hc (by simpa) (mem_weightLE_one_iff_totalDegree_le.2 hf)
instance gradedMonoid_weightLE (w : σ → M) : SetLike.GradedMonoid (weightLE R w) where
  one_mem := monomial_mem_weightLE 0 1
  mul_mem _ _ _ _ hf hg := restrictSupport_mono R
    (Set.add_subset_iff.2 fun _ ha _ hb ↦ (map_add ..).trans_le (add_le_add ha hb))
    ((restrictSupport_add ..).ge (Submodule.mul_mem_mul hf hg))
instance gradedMonoid_weightGE (w : σ → M) : SetLike.GradedMonoid (weightGE R w) :=
  gradedMonoid_weightLE (M := Mᵒᵈ) w
end Filtration
section Substitution
variable {A τ : Type*} [CommSemiring A] [SetLike τ A] [AddSubmonoidClass τ A] (𝒜 : M → τ)
  [SetLike.GradedMonoid 𝒜] {φ : R →+* A} {x : σ → A}
theorem IsWeightedHomogeneous.eval₂_mem (hf : f.IsWeightedHomogeneous w c) (hφ : ∀ r, φ r ∈ 𝒜 0)
    (hx : ∀ v, x v ∈ 𝒜 (w v)) : eval₂ φ x f ∈ 𝒜 c := by
  rw [eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hf (mem_support_iff.mp ha), ← zero_add (Finsupp.weight w a), Finsupp.weight_apply]
  exact SetLike.mul_mem_graded (hφ _) (SetLike.prod_pow_mem_graded 𝒜 w x a fun v _ => hx v)
theorem eval₂_mem_of_mem_weightLE [PartialOrder M] (mono : Monotone fun c ↦ (𝒜 c : Set A))
    (hφ : ∀ r, φ r ∈ 𝒜 0) (hx : ∀ v, x v ∈ 𝒜 (w v)) (hf : f ∈ weightLE R w c) :
    eval₂ φ x f ∈ 𝒜 c := by
  rw [f.as_sum, eval₂_sum]
  exact sum_mem fun a ha => mono (mem_weightLE.mp hf a ha)
    ((isWeightedHomogeneous_monomial w a _ rfl).eval₂_mem 𝒜 hφ hx)
variable [Algebra R A] (ℬ : M → Submodule R A) [SetLike.GradedMonoid ℬ]
theorem IsWeightedHomogeneous.aeval_mem (hf : f.IsWeightedHomogeneous w c)
    (hx : ∀ v, x v ∈ ℬ (w v)) : aeval x f ∈ ℬ c :=
  hf.eval₂_mem ℬ (SetLike.algebraMap_mem_graded ℬ) hx
theorem aeval_mem_of_mem_weightLE [PartialOrder M] (mono : Monotone ℬ) (hx : ∀ v, x v ∈ ℬ (w v))
    (hf : f ∈ weightLE R w c) : aeval x f ∈ ℬ c :=
  eval₂_mem_of_mem_weightLE ℬ mono (SetLike.algebraMap_mem_graded ℬ) hx hf
end Substitution
theorem exists_ne_zero_forall_eq_zero_of_card_lt {σ K C : Type*} [Field K] {S : Set (σ →₀ ℕ)}
    (f : C → Module.Dual K (MvPolynomial σ K)) (fewer : ENat.card C < S.encard) :
    ∃ P ∈ restrictSupport K S, P ≠ 0 ∧ ∀ c, f c P = 0 := by
  have : Finite C := ENat.card_lt_top.1 fewer.lt_top
  let Φ := LinearMap.pi f ∘ₗ (restrictSupport K S).subtype
  obtain ⟨P, solves, ne_zero⟩ := Φ.ker.ne_bot_iff.1 fun injective ↦ fewer.not_ge <| by
    have independent := (basisRestrictSupport K S).linearIndependent.map' Φ injective
    simpa [rank_pi] using Cardinal.toENat.monotone' independent.cardinal_lift_le_rank
  exact ⟨P, P.2, by simpa, congrFun solves⟩
end MvPolynomial
end

-- Lib.Polynomial.Multivariate.TotalDegree
section
namespace MvPolynomial
section Semiring
variable {R σ τ : Type*} [CommSemiring R]
open Classical in
theorem support_subset_finsupp_range [Fintype σ] {p : MvPolynomial σ R} {D : ℕ}
    (hD : p.totalDegree ≤ D) : p.support ⊆ Finset.univ.finsupp fun _ ↦ Finset.range (D + 1) :=
  fun _ ha ↦ Finset.mem_finsupp_iff.2 ⟨Finset.subset_univ _, fun i _ ↦
    Finset.mem_range_succ_iff.2 <|
      (p.monomial_le_degreeOf i ha).trans ((p.degreeOf_le_totalDegree i).trans hD)⟩
theorem card_support_le_pow_of_totalDegree_le [Fintype σ] {p : MvPolynomial σ R} {D : ℕ}
    (hD : p.totalDegree ≤ D) : p.support.card ≤ (D + 1) ^ Fintype.card σ := by
  simpa using Finset.card_le_card (support_subset_finsupp_range hD)
theorem exists_finset_card_le_of_totalDegree_le [Fintype σ] (C : Finset R) (κ : ℕ) :
    ∃ T : Finset (MvPolynomial σ R), T.card ≤ C.card ^ (κ + 1) ^ Fintype.card σ ∧
      ∀ f : MvPolynomial σ R, f.totalDegree ≤ κ → (∀ α, f.coeff α ∈ C) → f ∈ T := by
  classical
  let exponents : Finset (σ →₀ ℕ) := Finset.univ.finsupp fun _ => Finset.range (κ + 1)
  refine ⟨(exponents.finsupp fun _ => C).image AddMonoidAlgebra.ofCoeff,
    Finset.card_image_le.trans (by simp [exponents]), fun f degree_le coeff_mem => ?_⟩
  exact Finset.mem_image.2 ⟨f.coeff, Finset.mem_finsupp_iff.2
    ⟨support_subset_finsupp_range degree_le, fun α _ => coeff_mem α⟩, rfl⟩
theorem totalDegree_aeval_le_mul {S : Type*} [CommSemiring S] [Algebra R S]
    {f : σ → MvPolynomial τ S} {n : ℕ} (hf : ∀ i, (f i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * n := by
  have weighted : p ∈ weightLE R (fun _ ↦ n) (p.totalDegree * n) :=
    mem_weightLE_of_totalDegree_le n.zero_le le_rfl
  simp only [← mem_weightLE_one_iff_totalDegree_le] at hf ⊢
  exact eval₂_mem_of_mem_weightLE _ weightLE_mono
    (fun _ ↦ SetLike.algebraMap_mem_graded ..) hf weighted
theorem totalDegree_le_iff_fin_two {f : MvPolynomial (Fin 2) R} {n : ℕ} :
    f.totalDegree ≤ n ↔ ∀ e ∈ f.support, e 0 + e 1 ≤ n := by
  simp [totalDegree, Finsupp.sum_fintype]
theorem totalDegree_map_le {S : Type*} [CommSemiring S] (φ : R →+* S) (p : MvPolynomial σ R) :
    (p.map φ).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)
theorem totalDegree_pderiv_lt {i : σ} {p : MvPolynomial σ R} (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, top⟩ : ∃ m ∈ (pderiv i p).support, (pderiv i p).totalDegree = m.degree :=
    Finset.exists_mem_eq_sup _ (support_nonempty.2 hp) _
  rw [mem_support_iff, coeff_pderiv] at hm
  have le : (m + .single i 1).degree ≤ p.totalDegree :=
    le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  simpa [top] using le
theorem totalDegree_pderiv_le (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  obtain zero | ne := eq_or_ne (pderiv i p) 0
  · simp [zero]
  · exact (totalDegree_pderiv_lt ne).le
end Semiring
variable {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι (MvPolynomial σ R)} {D : ℕ}
theorem totalDegree_det_le (hA : ∀ i j, (A i j).totalDegree ≤ D) :
    A.det.totalDegree ≤ D * Fintype.card ι := by
  simpa [mem_weightLE_one_iff_totalDegree_le, mul_comm] using Matrix.det_mem_graded_sum_add_sum
    (weightLE R 1) (r := fun _ ↦ D) (c := 0) (by simpa [mem_weightLE_one_iff_totalDegree_le])
end MvPolynomial
end

-- Lib.WittJet.Teichmuller
section
open Finset MvPolynomial
noncomputable section
abbrev WittJet.valueAt {ι : Type*} {p : ℕ} [Fact p.Prime] {K S : Type*} [CommRing K] [CommRing S]
    [Algebra K S] (z : ι → WittVector p S) : MvPolynomial ι (WittVector p K) → WittVector p S :=
  eval₂ (WittVector.map (algebraMap K S)) z
namespace WittVector
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
variable (p) in
def coeffSubring (n : ℕ) (R : Subring A) : Subring (WittVector p A) :=
  ((truncate n).comp (map R.subtype)).range.comap (truncate n)
theorem mem_coeffSubring {n : ℕ} {R : Subring A} {x : WittVector p A} :
    x ∈ coeffSubring p n R ↔ ∀ j < n, x.coeff j ∈ R := by
  suffices (∃ y : WittVector p R, ∀ j < n, y.coeff j = x.coeff j) ↔ ∀ j < n, x.coeff j ∈ R by
    simpa [coeffSubring, TruncatedWittVector.ext_iff, Fin.forall_iff]
  refine ⟨fun ⟨y, hy⟩ j hj => hy j hj ▸ (y.coeff j).2, fun h => ?_⟩
  exact ⟨mk p fun j => if hj : j < n then ⟨_, h j hj⟩ else 0, fun j hj => by simp [hj]⟩
theorem pow_coeff_zero (x : WittVector p A) (k : ℕ) : (x ^ k).coeff 0 = x.coeff 0 ^ k :=
  map_pow constantCoeff x k
theorem coeff_teichmuller_mul (s : A) (x : WittVector p A) (j : ℕ) :
    (teichmuller p s * x).coeff j = s ^ p ^ j * x.coeff j := by
  have first : IsPoly p fun _ _ a ↦ teichmuller p (a.coeff 0) :=
    ⟨fun (i : ℕ) ↦ if i = 0 then X 0 else 0, fun _ _ a ↦ funext fun (i : ℕ) ↦ by
      cases i <;> simp [teichmuller_coeff_pos]⟩
  have left : IsPoly₂ p fun _ _ a x ↦ teichmuller p (a.coeff 0) * x := mulIsPoly₂.comp
  have right : IsPoly₂ p fun _ _ a x ↦ mk p fun (i : ℕ) ↦ a.coeff 0 ^ p ^ i * x.coeff i :=
    ⟨fun (i : ℕ) ↦ X (0, 0) ^ p ^ i * X (1, i), by simp [peval]⟩
  suffices teichmuller p s * x = mk p fun (i : ℕ) ↦ s ^ p ^ i * x.coeff i from congr(coeff $this j)
  refine left.ext right (fun R _ a x n ↦ ?_) A (teichmuller p s) x
  rw [map_mul, ghostComponent_teichmuller]
  simp only [ghostComponent_apply, aeval_wittPolynomial, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (mem_range_succ_iff.mp hi)]
  ring
variable [CharP A p]
theorem ker_constantCoeff_pow_le (n : ℕ) :
    RingHom.ker constantCoeff ^ n ≤ RingHom.ker (truncate (p := p) (R := A) n) := by
  induction n with
  | zero => exact fun _ _ ↦ (mem_ker_truncate ..).2 (by simp)
  | succ n ih =>
    refine Ideal.mul_le.2 fun x hx y hy ↦ (mem_ker_truncate ..).2 fun _ ↦ ?_
    have x_zero : ∀ i < n, x.coeff i = 0 := (mem_ker_truncate ..).1 (ih hx)
    have y_zero : ∀ i < 1, y.coeff i = 0 := by simpa using hy
    rw [eq_iterate_verschiebung x_zero, eq_iterate_verschiebung y_zero, iterate_verschiebung_mul]
    exact iterate_verschiebung_coeff_eq_zero _
theorem ghostComponent_eq_pow (m : ℕ) (x : WittVector p A) :
    ghostComponent m x = x.coeff 0 ^ p ^ m := by
  simp [ghostComponent_apply, aeval_wittPolynomial, sum_range_succ']
theorem truncate_pow_prime_pow_eq_teichmuller (x : WittVector p A) (m : ℕ) :
    truncate (m + 1) (x ^ p ^ m) = truncate (m + 1) (teichmuller p (ghostComponent m x)) := by
  let I : Ideal (WittVector p A) := RingHom.ker constantCoeff
  have head : x - teichmuller p (x.coeff 0) ∈ I := (RingHom.sub_mem_ker_iff _).2 rfl
  have congruent : x ^ p ^ m ≡ teichmuller p (x.coeff 0) ^ p ^ m [SMOD I ^ (m + 1)] :=
    (SModEq.sub_mem.2 head).pow_pow_add_one (by simp [I]) m
  simpa [sub_eq_zero, ghostComponent_eq_pow] using
    ker_constantCoeff_pow_le _ (SModEq.sub_mem.1 congruent)
theorem natCast_dvd_iff_coeff_zero_eq_zero [PerfectRing A p] {x : WittVector p A} :
    (p : WittVector p A) ∣ x ↔ x.coeff 0 = 0 := by
  rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero]
theorem natCast_dvd_sub_iff [PerfectRing A p] {x y : WittVector p A} :
    (p : WittVector p A) ∣ x - y ↔ x.coeff 0 = y.coeff 0 := by
  rw [natCast_dvd_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_sub, sub_eq_zero]
  rfl
instance [PerfectRing A p] :
    IsAdicComplete (RingHom.ker (constantCoeff (p := p) (R := A))) (WittVector p A) := by
  rw [ker_constantCoeff]
  infer_instance
variable (p A) in
def ofPadicInt : ℤ_[p] →+* WittVector p A :=
  (map (ZMod.castHom dvd_rfl A)).comp (equiv p).symm.toRingHom
end WittVector
end
end

-- Lib.ValuedLattice.Basic
section
open Filter Topology Set
theorem uniformContinuous_uncurry_of_dist_le {α β γ : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {f : α → β → γ}
    (h : ∀ a a' b b', dist (f a b) (f a' b') ≤
      dist a a' + dist b b') : UniformContinuous f.uncurry :=
  (LipschitzWith.uncurry (fun b => .mk_one fun a a' => by simpa using h a a' b b)
    fun a => .mk_one fun b b' => by simpa using h a a b b').uniformContinuous
theorem DenseRange.exists_continuous_extension {ι α β : Type*} [PseudoMetricSpace α]
    [MetricSpace β] [CompleteSpace β] {a : ι → α} {b : ι → β} (dense : DenseRange a)
    (dist_le : ∀ i j, dist (b i) (b j) ≤ dist (a i) (a j)) :
    ∃ f : α → β, Continuous f ∧ ∀ i, f (a i) = b i := by
  let := PseudoMetricSpace.induced a inferInstance
  have inducing : IsUniformInducing a := ⟨rfl⟩
  have uniform : UniformContinuous b := (LipschitzWith.mk_one dist_le).uniformContinuous
  exact ⟨_, (uniformContinuous_uniformly_extend inducing dense uniform).continuous,
    uniformly_extend_of_ind inducing dense uniform⟩
theorem Set.mem_uIcc_of_apply {α β : Type*} [Lattice α] [Lattice β] {e : α → β}
    (le_iff : ∀ {a b}, e a ≤ e b ↔ a ≤ b) {x y z : α} (mem : e z ∈ uIcc (e x) (e y)) :
    z ∈ uIcc x y :=
  have mono : Monotone e := fun _ _ => le_iff.2
  ⟨le_iff.1 ((mono.map_inf_le x y).trans mem.1), le_iff.1 (mem.2.trans (mono.le_map_sup x y))⟩
class IsSortingLattice (X : Type*) [PseudoMetricSpace X] [Lattice X] (p : outParam ℕ) : Prop where
  sort (x x' y y' : X) :
    dist (x ⊓ y) (x' ⊓ y') ^ p + dist (x ⊔ y) (x' ⊔ y') ^ p ≤ dist x x' ^ p + dist y y' ^ p
namespace IsSortingLattice
variable {X : Type*} [PseudoMetricSpace X] [Lattice X] {p : ℕ} [IsSortingLattice X p] [NeZero p]
include p
theorem dist_inf_le (x x' y y' : X) : dist (x ⊓ y) (x' ⊓ y') ≤ dist x x' + dist y y' :=
  le_of_pow_le_pow_left₀ (NeZero.ne p) (by positivity) <|
    (le_of_add_le_of_nonneg_left (sort ..) (by positivity)).trans
      (pow_add_pow_le dist_nonneg dist_nonneg (NeZero.ne p))
theorem dist_sup_le (x x' y y' : X) : dist (x ⊔ y) (x' ⊔ y') ≤ dist x x' + dist y y' :=
  le_of_pow_le_pow_left₀ (NeZero.ne p) (by positivity) <|
    (le_of_add_le_of_nonneg_right (sort ..) (by positivity)).trans
      (pow_add_pow_le dist_nonneg dist_nonneg (NeZero.ne p))
instance (priority := 100) : TopologicalLattice X where
  continuous_inf := (uniformContinuous_uncurry_of_dist_le dist_inf_le).continuous
  continuous_sup := (uniformContinuous_uncurry_of_dist_le dist_sup_le).continuous
instance (priority := 100) [T2Space X] : OrderClosedTopology X :=
  ⟨by simpa only [← inf_eq_left] using isClosed_eq continuous_inf continuous_fst⟩
end IsSortingLattice
open IsSortingLattice
theorem completeSpace_of_monotone_or_antitone {L : Type*} [MetricSpace L] [Lattice L] {p : ℕ}
    [IsSortingLattice L p] [NeZero p]
    (converges : ∀ {u : ℕ → L}, Monotone u ∨ Antitone u → CauchySeq u →
      ∃ z, Tendsto u atTop (𝓝 z)) : CompleteSpace L := by
  refine Metric.complete_of_convergent_controlled_sequences (1 / 2 / 2 ^ ·) (fun _ => by positivity)
    fun u fast => ?_
  replace fast (n) : dist (u n) (u (n + 1)) < 1 / 2 / 2 ^ n := fast n _ _ le_rfl n.le_succ
  let j (n : ℕ) := partialSups fun k => u (n + k)
  have slow (n k : ℕ) : dist (j n k) (j n (k + 1)) ≤ 1 / 2 ^ n / 2 / 2 ^ k :=
    calc _ = dist (j n k ⊔ u (n + k)) (j n k ⊔ u (n + k + 1)) := by
          rw [sup_of_le_left (le_partialSups (fun k => u (n + k)) k), partialSups_add_one, add_assoc]
      _ ≤ 1 / 2 / 2 ^ (n + k) := by grw [dist_sup_le, dist_self, zero_add, fast]
      _ = _ := by ring
  choose J limit using fun n =>
    converges (.inl (j n).monotone) (cauchySeq_of_le_geometric_two (slow n))
  have near (n : ℕ) : dist (J n) (u n) ≤ 1 / 2 ^ n := by
    simpa [j, dist_comm] using dist_le_of_le_geometric_two_of_tendsto₀ (slow n) (limit n)
  have cauchy : CauchySeq J := cauchySeq_of_le_geometric_two (C := 4) fun n => by
    grw [dist_triangle4_right _ _ (u n), near, near, fast]
    exact le_of_eq (by ring)
  have lub (n : ℕ) : IsLUB (Set.range fun k => u (n + k)) (J n) := by
    simpa only [IsLUB, j, upperBounds_range_partialSups] using
      isLUB_of_tendsto_atTop (j n).monotone (limit n)
  have anti : Antitone J := antitone_nat_of_succ_le fun n =>
    (lub _).mono (lub n) (Set.range_subset_iff.2 fun k => ⟨1 + k, by simp [add_assoc]⟩)
  obtain ⟨z, hz⟩ := converges (.inr anti) cauchy
  exact ⟨z, hz.congr_dist <| squeeze_zero (fun _ => dist_nonneg) near <|
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)⟩
def submodularGap {α : Type*} [Lattice α] (f : α → ℝ) (x y : α) : ℝ :=
  f x + f y - f (x ⊔ y) - f (x ⊓ y)
class ValuedLattice (L : Type*) [Lattice L] where
  val : L → ℝ
  val_sup_add_val_inf : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  val_mono : Monotone val
export ValuedLattice (val)
class MetricLattice (L : Type*) [Lattice L] extends ValuedLattice L, MetricSpace L where
  dist_eq : ∀ a b, dist a b = val (a ⊔ b) - val (a ⊓ b)
  val_mono := fun a b le => by
    simpa [le] using (dist_nonneg (x := a) (y := b)).trans_eq (dist_eq a b)
class CompleteMetricLattice (L : Type*) extends
    Lattice L, BoundedOrder L, MetricLattice L, CompleteSpace L where
  val_bot : val (⊥ : L) = 0
namespace MetricLattice
export ValuedLattice (val val_sup_add_val_inf val_mono)
variable {L L' : Type*} [Lattice L] [Lattice L'] {a b c : L}
section Valued
variable [ValuedLattice L]
theorem val_inf_supermodular (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  rw [← val_sup_add_val_inf (u ⊓ a), ← inf_inf_distrib_left]
  exact add_le_add_left (val_mono le_inf_sup) _
def relVal (a b : L) : ℝ := val a - val (a ⊓ b)
theorem relVal_nonneg (a b : L) : 0 ≤ relVal a b :=
  sub_nonneg.mpr (val_mono inf_le_left)
theorem relVal_eq_val_sup_sub (a b : L) : relVal a b = val (a ⊔ b) - val b := by
  rw [relVal]
  linarith [val_sup_add_val_inf a b]
theorem relVal_of_le (h : a ≤ b) : relVal a b = 0 := by
  rw [relVal, inf_of_le_left h, sub_self]
theorem relVal_of_ge (h : b ≤ a) : relVal a b = val a - val b := by
  rw [relVal, inf_eq_right.mpr h]
theorem val_sub_val (a b : L) : val a - val b = relVal a b - relVal b a := by
  rw [relVal, relVal, inf_comm b a]
  ring
theorem relVal_triangle (a b c : L) : relVal a c ≤ relVal a b + relVal b c := by
  simp only [relVal, inf_comm a b]
  linarith [val_inf_supermodular b a c, val_mono (inf_le_left : b ⊓ (a ⊔ c) ≤ b),
    val_mono (inf_le_right : b ⊓ (a ⊓ c) ≤ a ⊓ c)]
theorem relVal_mono {a a' b b' : L} (ha : a ≤ a') (hb : b' ≤ b) : relVal a b ≤ relVal a' b' := by
  linarith [relVal_triangle a a' b, relVal_triangle a' b' b, relVal_of_le ha, relVal_of_le hb]
theorem relVal_inf_le (a b b' : L) : relVal a (b ⊓ b') ≤ relVal a b + relVal a b' := by
  simp only [relVal]
  linarith [val_inf_supermodular a b b', val_mono (inf_le_left : a ⊓ (b ⊔ b') ≤ a)]
theorem relVal_le_of_le_sup (h : a ≤ b ⊔ c) : relVal a c ≤ relVal b c :=
  (relVal_mono h le_rfl).trans_eq (by simp [relVal_eq_val_sup_sub])
theorem relVal_le_of_inf_le (h : a ⊓ b ≤ c) : relVal a c ≤ relVal a b :=
  (relVal_mono le_rfl h).trans_eq (by simp [relVal])
theorem relVal_inf_add_relVal_sup_le (a b a' b' : L) :
    relVal (a ⊓ a') (b ⊓ b') + relVal (a ⊔ a') (b ⊔ b') ≤ relVal a b + relVal a' b' := by
  have le : a ⊓ b ⊔ a' ⊓ b' ≤ (a ⊔ a') ⊓ (b ⊔ b') := by order
  simp only [relVal, inf_inf_inf_comm a a']
  linarith [val_mono le, val_sup_add_val_inf a a', val_sup_add_val_inf (a ⊓ b) (a' ⊓ b')]
theorem relVal_finset_inf_le_sum [OrderTop L] {ι : Type*} (s : Finset ι) (a : L) (b : ι → L) :
    relVal a (s.inf b) ≤ ∑ i ∈ s, relVal a (b i) :=
  s.apply_sup_le_sum (α := Lᵒᵈ) (f := relVal (L := L) a) (relVal_of_le le_top) (relVal_inf_le ..)
end Valued
variable [MetricLattice L] [MetricLattice L']
theorem dist_of_le (h : a ≤ b) : dist a b = val b - val a := by
  rw [dist_eq, sup_of_le_right h, inf_of_le_left h]
theorem eq_of_le_of_val_le (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  dist_le_zero.1 (by rwa [dist_of_le h, sub_nonpos])
instance (priority := 100) : IsModularLattice L where
  sup_inf_le_assoc_of_le {x} y z hxz := by
    refine (eq_of_le_of_val_le (a := x ⊔ y ⊓ z) (by order) ?_).ge
    have join : (x ⊔ y) ⊓ z ⊔ y = x ⊔ y ⊓ z ⊔ y := by order
    have meet : (x ⊔ y) ⊓ z ⊓ y = (x ⊔ y ⊓ z) ⊓ y := by order
    rw [← add_le_add_iff_right (val y), ← val_sup_add_val_inf, join, meet, val_sup_add_val_inf]
theorem relVal_nonpos_iff : relVal a b ≤ 0 ↔ a ≤ b :=
  ⟨fun h => inf_eq_left.1 (eq_of_le_of_val_le inf_le_left (sub_nonpos.1 h)),
    fun h => (relVal_of_le h).le⟩
theorem tendsto_iff_tendsto_val {ι : Type*} {l : Filter ι} {u : ι → L}
    (h : ∀ i, u i ≤ a ∨ a ≤ u i) :
    Tendsto u l (𝓝 a) ↔ Tendsto (val ∘ u) l (𝓝 (val a)) := by
  have dist_val (i) : dist (u i) a = dist (val (u i)) (val a) := by
    rw [dist_eq, Real.dist_eq, ← max_sub_min_eq_abs']
    obtain le | le := h i <;> simp [le, val_mono le]
  simp only [Metric.tendsto_nhds, dist_val, Function.comp_apply]
theorem dist_eq_val_add_sub (a b : L) : dist a b = val a + val b - 2 * val (a ⊓ b) := by
  linarith [dist_eq a b, val_sup_add_val_inf a b]
theorem dist_add_dist_eq (low : (a ⊔ c) ⊓ b ≤ c) (high : c ≤ a ⊔ b) :
    dist a c + dist c b = dist a b := by
  have modular := val_sup_add_val_inf (a ⊔ c) b
  rw [show (a ⊔ c) ⊓ b = c ⊓ b by order, show a ⊔ c ⊔ b = a ⊔ b by order] at modular
  simp only [dist_eq_val_add_sub]
  linarith [val_sup_add_val_inf a c, val_sup_add_val_inf a b]
theorem dist_add_dist_sub_le {a' : L} (le : a' ≤ a) (h : a ⊓ b ≤ c) :
    dist a c + dist c b - dist a b ≤ dist a' c + dist c b - dist a' b := by
  have change : relVal (a ⊓ b) a' ≤ relVal (a ⊓ c) a' := relVal_mono (le_inf inf_le_left h) le_rfl
  simp only [dist_eq_val_add_sub, relVal, inf_right_comm a _ a', inf_of_le_right le] at change ⊢
  linarith
theorem relVal_eq_dist (a b : L) : relVal a b = dist (a ⊓ b) a := (dist_of_le inf_le_left).symm
theorem dist_eq_relVal_add_relVal (a b : L) : dist a b = relVal a b + relVal b a := by
  rw [dist_eq_val_add_sub, relVal, relVal, inf_comm b a]
  ring
instance (priority := 100) : IsSortingLattice L 1 where
  sort a b a' b' := by
    simp only [pow_one, dist_eq_relVal_add_relVal]
    linarith [relVal_inf_add_relVal_sup_le a b a' b', relVal_inf_add_relVal_sup_le b a b' a']
theorem lipschitzWith_val : LipschitzWith 1 (val : L → ℝ) := .of_le_add fun a b => by
  linarith [val_sub_val a b, dist_eq_relVal_add_relVal a b, relVal_nonneg b a]
theorem lipschitzWith_inf (u : L) : LipschitzWith 1 (u ⊓ ·) :=
  .mk_one fun a b => by simpa using dist_inf_le u u a b
theorem continuous_val : Continuous (val : L → ℝ) := lipschitzWith_val.continuous
theorem dist_apply_le_of_val_sub_le {f : L → L'} (hf : Monotone f)
    (gap : val (f (a ⊔ b)) - val (f (a ⊓ b)) ≤ val (a ⊔ b) - val (a ⊓ b)) :
    dist (f a) (f b) ≤ dist a b := by
  grw [dist_eq, dist_eq, ← gap, val_mono (hf.le_map_sup a b), val_mono (hf.map_inf_le a b)]
instance : MetricLattice Lᵒᵈ where
  toMetricSpace := inferInstance
  val (a : L) := -val a
  val_sup_add_val_inf (a b : L) := by
    change -val (a ⊓ b) + -val (a ⊔ b) = -val a + -val b
    linarith [val_sup_add_val_inf a b]
  dist_eq (a b : L) := (dist_eq a b).trans (neg_sub_neg _ _).symm
variable [CompleteSpace L]
instance : CompleteSpace Lᵒᵈ := ‹CompleteSpace L›
section Net
variable {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι] {u : ι → L} {C : ℝ}
theorem exists_tendsto_of_antitone (anti : Antitone u) (le : ∀ i, C ≤ val (u i)) :
    ∃ b, Tendsto u atTop (𝓝 b) := by
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun η pos => ?_⟩)
  obtain ⟨n, almost_inf⟩ : ∃ n, val (u n) < (⨅ i, val (u i)) + η / 2 :=
    exists_lt_of_ciInf_lt (by linarith)
  have near : ∀ᶠ j in atTop, dist (u j) (u n) < η / 2 := (eventually_ge_atTop n).mono fun j ge => by
    linarith [dist_of_le (anti ge), ciInf_le ⟨C, forall_mem_range.2 le⟩ j]
  exact ⟨Metric.ball (u n) (η / 2), near, fun _ h _ h' =>
    Metric.ball_half_subset _ (Metric.mem_ball_comm.1 h') h⟩
theorem exists_tendsto_of_monotone (mono : Monotone u) (le : ∀ i, val (u i) ≤ C) :
    ∃ b, Tendsto u atTop (𝓝 b) :=
  exists_tendsto_of_antitone (L := Lᵒᵈ) mono fun i => neg_le_neg (le i)
end Net
instance (priority := 100) : SupConvergenceClass L where
  tendsto_coe_atTop_isLUB a s ha := by
    obtain trivial | directed := eq_or_neBot (atTop : Filter s)
    · simp [trivial]
    obtain ⟨_, _⟩ := atTop_neBot_iff.1 directed
    obtain ⟨b, hb⟩ := exists_tendsto_of_monotone (Subtype.mono_coe (· ∈ s))
      fun x => val_mono (ha.1 x.2)
    rwa [ha.unique (by simpa using isLUB_of_tendsto_atTop (Subtype.mono_coe (· ∈ s)) hb)]
instance (priority := 100) : InfConvergenceClass L :=
  ⟨SupConvergenceClass.tendsto_coe_atTop_isLUB (α := Lᵒᵈ)⟩
theorem exists_isLUB [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  have mono : Monotone fun F : Finset s => F.sup Subtype.val := fun _ _ => Finset.sup_mono
  obtain ⟨b, limit⟩ := exists_tendsto_of_monotone mono fun _ => val_mono le_top
  exact ⟨b, fun a ha => by simpa using mono.ge_of_tendsto limit {⟨a, ha⟩},
    fun c upper => le_of_tendsto' limit fun F => Finset.sup_le fun a _ => upper a.2⟩
end MetricLattice
namespace CompleteMetricLattice
open MetricLattice
noncomputable instance (priority := 100) {L : Type*} [i : CompleteMetricLattice L] :
    CompleteLattice L where
  __ := i
  sSup s := (exists_isLUB s).choose
  sInf s := (exists_isLUB (lowerBounds s)).choose
  isLUB_sSup s := (exists_isLUB s).choose_spec
  isGLB_sInf s := isLUB_lowerBounds.1 (exists_isLUB (lowerBounds s)).choose_spec
variable {L : Type*} [CompleteMetricLattice L]
theorem val_nonneg (a : L) : 0 ≤ val a :=
  val_bot.symm.trans_le (val_mono bot_le)
theorem val_le_val_top (a : L) : val a ≤ val (⊤ : L) :=
  val_mono le_top
theorem eq_bot_of_val_nonpos {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (eq_of_le_of_val_le bot_le (by rwa [val_bot])).symm
theorem eq_top_of_val_top_le {a : L} (h : val (⊤ : L) ≤ val a) : a = ⊤ :=
  eq_of_le_of_val_le le_top h
theorem val_sup_le (a b : L) : val (a ⊔ b) ≤ val a + val b := by
  linarith [val_sup_add_val_inf a b, val_nonneg (a ⊓ b)]
theorem val_finset_sup_le_sum {ι : Type*} (s : Finset ι) (a : ι → L) :
    val (s.sup a) ≤ ∑ i ∈ s, val (a i) :=
  s.apply_sup_le_sum val_bot (val_sup_le ..)
theorem relVal_le_relVal_sup_add_val (a b c : L) : relVal a b ≤ relVal a (c ⊔ b) + val c := by
  have le : relVal c b ≤ val c := sub_le_self _ (val_nonneg _)
  grw [relVal_triangle a (c ⊔ b), relVal_le_of_le_sup le_rfl, le]
noncomputable instance (S : L) : CompleteMetricLattice (Iic S) where
  val a := val a.1
  val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1
  dist_eq a b := dist_eq a.1 b.1
  val_bot := val_bot
  toCompleteSpace := isClosed_Iic.completeSpace_coe
end CompleteMetricLattice
section Hom
open MetricLattice CompleteMetricLattice
variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
variable (L L') in
structure MetricLatticeHom extends BoundedOrderHom L L' where
  val_map : ∀ a, val (toFun a) = val a
  map_bot' := eq_bot_of_val_nonpos ((val_map ⊥).trans val_bot).le
instance : CoeFun (MetricLatticeHom L L') fun _ => L → L' := ⟨fun f => f.toFun⟩
theorem MetricLatticeHom.lipschitzWith (f : MetricLatticeHom L L') : LipschitzWith 1 (f : L → L') :=
  .mk_one fun _ _ => dist_apply_le_of_val_sub_le f.monotone' (by rw [f.val_map, f.val_map])
theorem MetricLatticeHom.continuous (f : MetricLatticeHom L L') : Continuous (f : L → L') :=
  f.lipschitzWith.continuous
end Hom
end

-- Lib.NumberField.House.MeanLogNorm
section
open Module Real
open scoped BigOperators
namespace NumberField
variable {F : Type*} [Field F] [NumberField F]
noncomputable def normalizedLogAbsNorm (x : F) : ℝ := log |(Algebra.norm ℚ x : ℝ)| / finrank ℚ F
theorem normalizedLogAbsNorm_nonneg (a : 𝓞 F) : 0 ≤ normalizedLogAbsNorm (a : F) := by
  rw [normalizedLogAbsNorm, ← Algebra.coe_norm_int, Rat.cast_intCast, log_abs]
  positivity [log_intCast_nonneg (Algebra.norm ℤ a)]
@[simp]
theorem normalizedLogAbsNorm_natCast (n : ℕ) : normalizedLogAbsNorm (n : F) = log n := by
  simp [normalizedLogAbsNorm, Algebra.norm_natCast, finrank_pos.ne']
@[simp]
theorem normalizedLogAbsNorm_one : normalizedLogAbsNorm (1 : F) = 0 := by
  simp [normalizedLogAbsNorm]
theorem normalizedLogAbsNorm_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedLogAbsNorm (x * y) = normalizedLogAbsNorm x + normalizedLogAbsNorm y := by
  simp [normalizedLogAbsNorm, log_mul, hx, hy, add_div]
theorem abs_norm_eq_prod_embeddings (x : F) :
    |(Algebra.norm ℚ x : ℝ)| = ∏ σ : F →+* ℂ, ‖σ x‖ := by
  rw [← Complex.norm_ratCast, ← norm_prod, ← eq_ratCast (algebraMap ℚ ℂ),
    Algebra.norm_eq_prod_embeddings ℚ ℂ x]
  exact congrArg _ (Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) _ _ fun _ ↦ rfl).symm
theorem exists_dvd_natCast_le_pow {z : 𝓞 F} (ne : z ≠ 0) {R : ℝ} (le : house (z : F) ≤ R) :
    ∃ N : ℕ, 0 < N ∧ z ∣ N ∧ N ≤ R ^ finrank ℚ F := by
  refine ⟨(Ideal.span {z}).absNorm, by simpa [pos_iff_ne_zero],
    Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _), ?_⟩
  calc _ = |(Algebra.norm ℚ (z : F) : ℝ)| := by simp [← Algebra.coe_norm_int]
    _ ≤ _ := by
      grw [abs_norm_eq_prod_embeddings, norm_embedding_le_house, Finset.prod_const,
        Finset.card_univ, Embeddings.card, le]
      exact house_nonneg _
theorem sum_log_norm_embedding (x : F) :
    ∑ σ : F →+* ℂ, log ‖σ x‖ = log (Algebra.norm ℚ x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [← log_prod (by simp [hx]), ← abs_norm_eq_prod_embeddings, log_abs]
theorem normalizedLogAbsNorm_eq_expect (x : F) :
    normalizedLogAbsNorm x = 𝔼 σ : F →+* ℂ, log ‖σ x‖ := by
  rw [normalizedLogAbsNorm, log_abs, ← sum_log_norm_embedding, Fintype.expect_eq_sum_div_card,
    Embeddings.card]
theorem log_le_normalizedLogAbsNorm {x : F} {q : ℝ} (hq : 0 < q) (h : ∀ σ : F →+* ℂ, q ≤ ‖σ x‖) :
    log q ≤ normalizedLogAbsNorm x := by
  rw [normalizedLogAbsNorm_eq_expect]
  exact Finset.le_expect Finset.univ_nonempty fun σ _ => log_le_log hq (h σ)
theorem normalizedLogAbsNorm_le_log_of_house_le {x : F} {q : ℝ} (hq : 1 ≤ q) (h : house x ≤ q) :
    normalizedLogAbsNorm x ≤ log q := by
  rw [normalizedLogAbsNorm_eq_expect]
  refine Finset.expect_le Finset.univ_nonempty fun σ _ => ?_
  obtain rfl | hx := eq_or_ne x 0
  · simpa using log_nonneg hq
  · exact log_le_log (by simpa) ((norm_embedding_le_house x σ).trans h)
end NumberField
end

-- Lib.NumberField.House.Bounds
section
open Module
namespace NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] {B : ℝ}
theorem house_le_iff_forall_embedding {x : K} : house x ≤ B ↔ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ B :=
  canonicalEmbedding.norm_le_iff x B
theorem house_le_iff_forall_infinitePlace {x : K} :
    house x ≤ B ↔ ∀ w : InfinitePlace K, w x ≤ B := by
  rw [house_le_iff_forall_embedding, InfinitePlace.le_iff_le]
theorem house_map_le {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ) (x : K) :
    house (φ x) ≤ house x :=
  house_le_iff_forall_embedding.2 fun τ ↦ norm_embedding_le_house x (τ.comp φ)
theorem house_sub_le (x y : K) : house (x - y) ≤ house x + house y := by
  simpa only [house, map_sub] using norm_sub_le _ _
namespace House
noncomputable scoped instance normedCommRing : NormedCommRing (𝓞 K) :=
  .induced _ _ ((canonicalEmbedding K).comp (algebraMap _ K))
    ((canonicalEmbedding_injective K).comp RingOfIntegers.coe_injective)
@[simp] theorem norm_eq_house (a : 𝓞 K) : ‖a‖ = house (a : K) := rfl
scoped instance : NormOneClass (𝓞 K) := ⟨by simp [house]⟩
end House
theorem ratCast_trace_eq_sum (x : K) : (Algebra.trace ℚ K x : ℂ) = ∑ τ : K →+* ℂ, τ x := by
  rw [← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings ℂ]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ ↦ rfl).symm
theorem abs_trace_le_finrank_mul_house (θ : K) :
    |(Algebra.trace ℚ K θ : ℝ)| ≤ finrank ℚ K * house θ :=
  calc |(Algebra.trace ℚ K θ : ℝ)| = ‖∑ τ : K →+* ℂ, τ θ‖ := by simp [← ratCast_trace_eq_sum]
    _ ≤ ∑ _τ : K →+* ℂ, house θ := norm_sum_le_of_le _ fun τ _ ↦ norm_embedding_le_house θ τ
    _ = finrank ℚ K * house θ := by simp [Embeddings.card]
theorem det_sq_mul_abs_discr_le {ι : Type*} [Fintype ι] [DecidableEq ι] (ω : Basis ι ℤ (𝓞 K))
    {u : ι → 𝓞 K} (le : ∀ i, house (u i : K) ≤ B) :
    ω.det u ^ 2 * |(discr K : ℝ)| ≤ (finrank ℚ K * B) ^ (2 * finrank ℚ K) := by
  set d := finrank ℚ K
  have discr_eq : Algebra.discr ℤ u = ω.det u ^ 2 * discr K := by
    rw [ω.det_apply, ← discr_eq_discr K ω, ← Algebra.discr_of_matrix_vecMul, ω.toMatrix_map_vecMul]
  have trace_le (i j) : |(Algebra.trace ℤ _ (u i * u j) : ℝ)| ≤ d * B ^ 2 := by
    grw [← Rat.cast_intCast, Algebra.coe_trace_int, abs_trace_le_finrank_mul_house,
      RingOfIntegers.coe_eq_algebraMap, map_mul, house_mul_le, sq,
      mul_le_mul_of_nonneg (le i) (le j) (house_nonneg _) ((house_nonneg _).trans (le j))]
  calc _ = |(Algebra.discr ℤ u : ℝ)| := by simp [discr_eq]
    _ ≤ d.factorial * (d * B ^ 2) ^ d := by
        simpa [Algebra.discr_def, Int.cast_det, ← finrank_eq_card_basis ω, RingOfIntegers.rank]
          using! Matrix.det_le (abv := .abs) trace_le
    _ ≤ _ := by
        grw [d.factorial_le_pow]
        exact le_of_eq (by push_cast; ring)
end NumberField
end

-- Lib.Complex.Holomorphic.Cauchy
section
open Complex Filter Metric Set Topology
section
namespace SeveralVariables
end SeveralVariables
open SeveralVariables
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {c : E} {r R M : ℝ} {U : Set E} {L : E →L[ℂ] F} {κ : NNReal}
theorem SeveralVariables.norm_sub_le_of_forall_mem_ball_norm_le (hf : DifferentiableOn ℂ f (ball c r))
    (hM : ∀ z ∈ ball c r, ‖f z‖ ≤ M) {z : E} (hz : z ∈ ball c r) :
    ‖f z - f c‖ ≤ 2 * M / r * ‖z - c‖ := by
  have maps : MapsTo f (ball c r) (closedBall (f c) (M + M)) := fun y hy ↦ mem_closedBall_iff_norm.2
    (norm_sub_le_of_le (hM y hy) (hM c (mem_ball_self (pos_of_mem_ball hz))))
  simpa [dist_eq_norm, two_mul] using dist_le_div_mul_dist_of_mapsTo_ball hf maps hz
variable (F) in
theorem SeveralVariables.eventually_norm_sub_lt (hU : U ∈ 𝓝 c) (M : ℝ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ z in 𝓝 c,
    ∀ f : E → F, DifferentiableOn ℂ f U → (∀ y ∈ U, ‖f y‖ ≤ M) → ‖f z - f c‖ < ε := by
  obtain ⟨r, hr, subset⟩ := Metric.mem_nhds_iff.1 hU
  have small : ∀ᶠ z in 𝓝 c, 2 * M / r * ‖z - c‖ < ε :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  filter_upwards [small, ball_mem_nhds c hr] with z small hz f hf le
  exact small.trans_le'
    (norm_sub_le_of_forall_mem_ball_norm_le (hf.mono subset) (le · <| subset ·) hz)
theorem SeveralVariables.norm_fderiv_le_of_forall_mem_ball_norm_le (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (hM : ∀ z ∈ ball c r, ‖f z‖ ≤ M) :
    ‖fderiv ℂ f c‖ ≤ M / r := by
  have reflect : MapsTo (fun z ↦ c - (z - c)) (ball c r) (ball c r) := fun z hz ↦ by
    simpa [dist_eq_norm, -neg_sub] using hz
  have derivative := (hf.differentiableAt (ball_mem_nhds c hr)).hasFDerivAt
  have odd : HasFDerivAt (fun z ↦ f z - f (c - (z - c))) ((2 : ℂ) • fderiv ℂ f c) c := by
    simpa [two_smul] using derivative.fun_sub <| HasFDerivAt.comp (g := f) c
      (by simpa using derivative) (((hasFDerivAt_id c).sub_const c).const_sub c)
  have schwarz := norm_fderiv_le_div_of_mapsTo_ball (R₂ := M + M)
    (hf.fun_sub (hf.fun_comp (by fun_prop) reflect))
    (fun z hz ↦ by simpa using norm_sub_le_of_le (hM z hz) (hM _ (reflect hz))) hr
  rw [odd.fderiv, norm_smul, Complex.norm_two, add_div] at schwarz
  linarith
theorem SeveralVariables.norm_fderiv_le_of_mem_ball (hf : DifferentiableOn ℂ f (ball c R))
    (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M) (lt : r < R) {D : ℝ} (le : M ≤ D * (R - r)) :
    ∀ y ∈ ball c r, ‖fderiv ℂ f y‖ ≤ D := fun y hy ↦ by
  have subset : ball y (R - r) ⊆ ball c R := ball_subset_ball' (by linarith [mem_ball.1 hy])
  grw [norm_fderiv_le_of_forall_mem_ball_norm_le (sub_pos.2 lt) (hf.mono subset)
    fun z hz ↦ hM z (subset hz), div_le_iff₀ (sub_pos.2 lt), le]
theorem SeveralVariables.approximatesLinearOn_ball (hf : DifferentiableOn ℂ f (ball c R))
    (near : ∀ z ∈ ball c R, ‖f z - L z‖ ≤ M) (lt : r < R) (le : M ≤ κ * (R - r)) :
    ApproximatesLinearOn f L (ball c r) κ := by
  have difference : DifferentiableOn ℂ (f - ⇑L) (ball c R) := hf.sub L.differentiableOn
  have lipschitz : LipschitzOnWith κ (f - ⇑L) (ball c r) :=
    (convex_ball c r).lipschitzOnWith_of_nnNorm_fderiv_le (fun y hy ↦ difference.differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball lt.le hy)))
      (norm_fderiv_le_of_mem_ball difference near lt le)
  exact lipschitz.approximatesLinearOn
theorem ApproximatesLinearOn.norm_fderiv_sub_le_of_mem_nhds
    (near : ApproximatesLinearOn f L U κ) (hU : U ∈ 𝓝 c) (hf : DifferentiableAt ℂ f c) :
    ‖fderiv ℂ f c - L‖ ≤ κ :=
  (hf.hasFDerivAt.sub L.hasFDerivAt).le_of_lipschitzOn hU near.lipschitzOnWith
theorem ApproximatesLinearOn.isUnit_fderiv [CompleteSpace E] {f : E → E}
    (near : ApproximatesLinearOn f (1 : E →L[ℂ] E) U κ) (hU : U ∈ 𝓝 c) (hf : DifferentiableAt ℂ f c)
    (lt : κ < 1) : IsUnit (fderiv ℂ f c) := by
  simpa using isUnit_one_sub_of_norm_lt_one
    ((norm_sub_rev ..).trans_lt ((near.norm_fderiv_sub_le_of_mem_nhds hU hf).trans_lt lt))
end
end

-- Lib.Complex.Levi.Basic
section
open Complex
namespace SeveralVariables
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]
noncomputable def leviFormDiag (φ : E → F) (z : E) : QuadraticMap ℝ E F :=
  let H := LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ φ) z).toLinearMap₁₂
  (4⁻¹ : ℝ) • (H + H.comp (I • .id))
theorem leviFormDiag_apply (φ : E → F) (z v : E) : leviFormDiag φ z v =
    (4⁻¹ : ℝ) • (fderiv ℝ (fderiv ℝ φ) z v v + fderiv ℝ (fderiv ℝ φ) z (I • v) (I • v)) := rfl
end SeveralVariables
end

-- Lib.Complex.Holomorphic.LogDerivBound
section
open Filter Metric Topology
theorem Differentiable.meromorphic {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f :=
  fun z => (hf.analyticAt z).meromorphicAt
theorem Differentiable.meromorphicOrderAt_eq_zero_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ρ : ℂ} : meromorphicOrderAt f ρ = 0 ↔ f ρ ≠ 0 :=
  (hf.analyticAt ρ).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff
protected theorem Differentiable.dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (dslope f c) :=
  fun z => ((hf.analyticAt z).dslope c).differentiableAt
theorem Meromorphic.exists_differentiable {f : ℂ → ℂ} (hf : Meromorphic f)
    (nonneg : ∀ ρ, 0 ≤ meromorphicOrderAt f ρ) :
    ∃ g, Differentiable ℂ g ∧ ∀ s, AnalyticAt ℂ f s → g s = f s := by
  refine ⟨toMeromorphicNFOn f .univ, fun ρ => AnalyticAt.differentiableAt ?_, fun s analytic => ?_⟩
  · rw [← (meromorphicNFOn_toMeromorphicNFOn f _ trivial).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn trivial]
    exact nonneg ρ
  · rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf.meromorphicOn trivial,
      toMeromorphicNFAt_eq_self.2 analytic.meromorphicNFAt]
theorem Complex.sub_one_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 :=
  ne_zero_of_re_pos (by simpa)
theorem MeromorphicOn.eq_of_eqOn_one_lt_re {f g : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hU : IsPreconnected U) (mem : 2 ∈ U)
    (eq : ∀ s : ℂ, 1 < s.re → f s = g s) {ρ : ℂ} (hρ : ρ ∈ U) (left : AnalyticAt ℂ f ρ)
    (right : AnalyticAt ℂ g ρ) : f ρ = g ρ := by
  have near : f =ᶠ[𝓝 2] g :=
    (Complex.continuous_re.continuousAt.eventually_const_lt (by simp)).mono eq
  have top : meromorphicOrderAt (f - g) ρ = ⊤ :=
    (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU mem hρ
      (meromorphicOrderAt_eq_top_iff.2 (mem_nhdsWithin_of_mem_nhds (eventuallyEq_iff_sub.1 near)))
  simpa [top, sub_eq_zero] using
    (left.sub right).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff
theorem ContinuousAt.tendsto_sub_mul_zero {g : ℂ → ℂ} {ρ : ℂ} (hg : ContinuousAt g ρ) (U : Set ℂ) :
    Tendsto (fun s => (s - ρ) * g s) (𝓝[U] ρ) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds <| by simpa using (tendsto_id.sub_const ρ).mul hg
theorem logDeriv_sub_zpow_mul {g : ℂ → ℂ} {ρ s : ℂ} (n : ℤ) (apart : s - ρ ≠ 0)
    (hg : DifferentiableAt ℂ g s) (ne : g s ≠ 0) :
    logDeriv (fun z => (z - ρ) ^ n * g z) s = n / (s - ρ) + logDeriv g s := by
  rw [logDeriv_fun_mul (f := fun z => (z - ρ) ^ n) s (zpow_ne_zero n apart) ne
    (by fun_prop (disch := exact .inl apart)) hg, logDeriv_fun_zpow (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]
theorem tendsto_sub_mul_logDeriv {f : ℂ → ℂ} {ρ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f ρ) (order : meromorphicOrderAt f ρ = n) :
    Tendsto (fun s => (s - ρ) * logDeriv f s) (𝓝[≠] ρ) (𝓝 n) := by
  obtain ⟨g, hg, ne, eq : f =ᶠ[𝓝[≠] ρ] fun s => (s - ρ) ^ n * g s⟩ :=
    (meromorphicOrderAt_eq_int_iff hf).1 order
  have regular : ContinuousAt (logDeriv g) ρ := (hg.deriv.div hg ne).continuousAt
  refine tendsto_sub_nhds_zero_iff.1 ((regular.tendsto_sub_mul_zero _).congr' ?_)
  filter_upwards [logDeriv_congr_nhdsNE eq, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hg.eventually_analyticAt.and (hg.continuousAt.eventually_ne ne))] with s eq hs ⟨analytic, ne⟩
  have apart : s - ρ ≠ 0 := sub_ne_zero.2 hs
  rw [eq, logDeriv_sub_zpow_mul n apart analytic.differentiableAt ne]
  field
theorem InnerProductSpace.HarmonicOnNhd.harnack_inequality {u : ℂ → ℝ} {R : ℝ} {z : ℂ}
    (hu : HarmonicOnNhd u (ball 0 R)) (pos : ∀ w ∈ ball 0 R, 0 < u w) (hz : z ∈ ball 0 R) :
    u z ≤ (R + ‖z‖) / (R - ‖z‖) * u 0 := by
  obtain ⟨F, hF, re_eq⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have hR : 0 < R := pos_of_mem_ball hz
  have centre : 0 ∈ ball (0 : ℂ) R := mem_ball_self hR
  have gap : 0 < R - ‖z‖ := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have borel : ‖F 0 - F z‖ ≤ 2 * u 0 * ‖z‖ / (R - ‖z‖) :=
    Complex.borelCaratheodory_zero (pos 0 centre) (hF.differentiableOn.const_sub _)
      (fun w hw ↦ by simpa [← re_eq hw, ← re_eq centre] using (pos w hw).le) hR hz (sub_self _)
  calc u z = u 0 + (F z - F 0).re := by simp [← re_eq hz, ← re_eq centre]
    _ ≤ u 0 + 2 * u 0 * ‖z‖ / (R - ‖z‖) := by grw [Complex.re_le_norm, norm_sub_rev, borel]
    _ = _ := by field
namespace Complex
theorem norm_logDeriv_le {g : ℂ → ℂ} {c z : ℂ} {R C : ℝ} (hC : 1 < C)
    (hg : DifferentiableOn ℂ g (ball c R)) (ne_zero : ∀ w ∈ ball c R, g w ≠ 0)
    (norm_le : ∀ w ∈ ball c R, ‖g w‖ ≤ C * ‖g c‖) (hz : z ∈ ball c R) :
    ‖logDeriv g z‖ ≤ 8 * Real.log C * R / (R - dist z c) ^ 2 := by
  have hR : 0 < R := pos_of_mem_ball hz
  obtain ⟨l, zero, primitive : ∀ w ∈ ball c R, HasDerivAt l (logDeriv g w) w⟩ :=
    ((hg.deriv isOpen_ball).div hg ne_zero).isExactOn_ball.with_val_at c 0
  have hl : DifferentiableOn ℂ l (ball c R) := fun w hw ↦
    (primitive w hw).differentiableAt.differentiableWithinAt
  obtain ⟨a, ne, eq : Set.EqOn g (fun w ↦ a * exp (l w)) _⟩ :=
    (logDeriv_eqOn_iff hg hl.cexp isOpen_ball (convex_ball c R).isPreconnected (by simp) ne_zero).1
      fun w hw ↦ by simp [logDeriv_apply (exp <| l ·), (primitive w hw).cexp.deriv]
  have re_le (w) (hw : w ∈ ball c R) : (l w).re ≤ Real.log C := by
    rw [Real.le_log_iff_exp_le (one_pos.trans hC), ← norm_exp]
    simpa [eq hw, eq (mem_ball_self hR), zero, ne, mul_comm C] using norm_le w hw
  set δ := (R - dist z c) / 2 with hδ
  have pos : 0 < δ := by linarith [mem_ball.1 hz]
  have inside : closedBall z δ ⊆ ball c R := closedBall_subset_ball' (by linarith)
  have shift : Set.MapsTo (c + ·) (ball 0 R) (ball c R) := fun w hw ↦ by simpa using hw
  have near (w) (hw : w ∈ sphere z δ) : ‖l w‖ ≤ 2 * Real.log C * R / δ :=
    have far : ‖w - c‖ + δ ≤ R := by
      linarith [dist_eq_norm w c, dist_triangle w z c, mem_sphere.1 hw]
    calc _ ≤ 2 * Real.log C * ‖w - c‖ / (R - ‖w - c‖) := by
          simpa using borelCaratheodory_zero (z := w - c) (Real.log_pos hC)
            (hl.comp (by fun_prop) shift) (fun w hw ↦ re_le _ (shift hw)) hR (by simp; linarith)
            (by simpa)
      _ ≤ _ := by
          have := Real.log_pos hC
          gcongr <;> linarith
  calc _ = ‖deriv l z‖ := by rw [(primitive z hz).deriv]
    _ ≤ 2 * Real.log C * R / δ / δ :=
        norm_deriv_le_of_forall_mem_sphere_norm_le pos (hl.diffContOnCl_ball inside) near
    _ = _ := by field
theorem norm_iteratedDeriv_logDeriv_le {f g : ℂ → ℂ} {c : ℂ} {r R C : ℝ} (hC : 1 < C)
    (hr : r ∈ Set.Ioo 0 R) (hf : DifferentiableOn ℂ f (ball c R))
    (hg : DifferentiableOn ℂ g (ball c R)) (f_ne : ∀ w ∈ ball c R, f w ≠ 0)
    (g_ne : ∀ w ∈ ball c R, g w ≠ 0) (f_le : ∀ w ∈ ball c R, ‖f w‖ ≤ C * ‖f c‖)
    (div_le : ∀ w ∈ ball c R, ‖(f / g) w‖ ≤ C * ‖(f / g) c‖) (k : ℕ) :
    ‖iteratedDeriv k (logDeriv g) c‖ ≤
      k.factorial * (16 * Real.log C * R / (R - r) ^ 2) / r ^ k := by
  have inside : closedBall c r ⊆ ball c R := closedBall_subset_ball hr.2
  refine norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr.1
    (((hg.deriv isOpen_ball).div hg g_ne).diffContOnCl_ball inside) fun z hz => ?_
  have mem : z ∈ ball c R := inside (sphere_subset_closedBall hz)
  have near := isOpen_ball.mem_nhds mem
  calc _ = ‖logDeriv f z - logDeriv (f / g) z‖ := by
        simp [logDeriv_div z (f_ne z mem) (g_ne z mem) (hf.differentiableAt near)
          (hg.differentiableAt near)]
    _ ≤ _ := norm_sub_le_of_le (norm_logDeriv_le hC hf f_ne f_le mem) <|
        norm_logDeriv_le hC (hf.div hg g_ne) (fun w hw => div_ne_zero (f_ne w hw) (g_ne w hw))
          div_le mem
    _ = _ := by
        rw [mem_sphere.1 hz]
        ring
end Complex
end

-- Lib.Complex.Holomorphic.QParam
section
open Complex Filter Metric Set Topology
open UpperHalfPlane hiding I
open scoped Real
section
namespace Complex
end Complex
open Complex
open Function.Periodic
theorem Complex.qParam_add (h : ℝ) (z w : ℂ) : qParam h (z + w) = qParam h z * qParam h w := by
  simp [qParam, mul_add, add_div, exp_add]
theorem Complex.qParam_add_one (z : ℂ) : qParam 1 (z + 1) = qParam 1 z := by
  simp [qParam, mul_add, exp_add]
theorem Real.twenty_le_exp_three : 20 ≤ Real.exp 3 :=
  calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
    _ ≤ Real.exp 1 ^ 3 := by grw [Real.exp_one_gt_d9]
    _ = Real.exp 3 := by simp
open Real in
theorem Complex.norm_qParam_le {z : ℂ} (hz : 1 / 2 ≤ z.im) : ‖qParam 1 z‖ ≤ 1 / 20 := by
  grw [norm_qParam_le_of_one_half_le_im hz, ← pi_gt_three, Real.exp_neg, ← twenty_le_exp_three,
    one_div]
noncomputable abbrev Complex.puncturedDisc : Set ℂ := ball 0 1 \ {0}
theorem Complex.exists_qParam_eq {h : ℝ} (pos : 0 < h) {q : ℂ} (mem : q ∈ ball 0 1) (ne : q ≠ 0) :
    ∃ u : ℍ, qParam h u = q :=
  ⟨⟨_, im_invQParam_pos_of_norm_lt_one pos (by simpa using mem) ne⟩, qParam_right_inv pos.ne' ne⟩
section
variable {X : Type*} [TopologicalSpace X] {f : ℂ → X} {y : ℍ → X}
variable (f y) in
structure Complex.ExtendsOverPuncture : Prop where
  continuousOn : ContinuousOn f (ball 0 1)
  apply_qParam (u : ℍ) : f (qParam 1 u) = y u
theorem Complex.ExtendsOverPuncture.tendsto (h : ExtendsOverPuncture f y) : Tendsto y atImInfty (𝓝 (f 0)) :=
  ((h.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).tendsto.comp
    (qParam_tendsto_atImInfty one_pos)).congr h.apply_qParam
theorem Complex.ExtendsOverPuncture.comp (h : ExtendsOverPuncture f y) {X' : Type*} [TopologicalSpace X']
    {g : X → X'} (hg : Continuous g) : ExtendsOverPuncture (g ∘ f) (g ∘ y) :=
  ⟨hg.comp_continuousOn h.continuousOn, fun u ↦ congrArg g (h.apply_qParam u)⟩
theorem Complex.ExtendsOverPuncture.vadd_one (h : ExtendsOverPuncture f y) (u : ℍ) :
    y ((1 : ℝ) +ᵥ u) = y u := by
  simp [← h.apply_qParam, add_comm, qParam_add_one]
end
theorem Complex.exists_eq_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : ℂ → E} (hF : DifferentiableOn ℂ F (ball 0 1)) (ne : ∀ u : ℍ, F (qParam 1 u) ≠ 0) :
    ∃ (ν : ℕ) (G : ℂ → E), G 0 ≠ 0 ∧ ContinuousOn G (ball 0 1) ∧
      ∀ q, F q = q ^ ν • G q := by
  have disc : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  obtain ⟨p, series⟩ := hF.analyticAt disc
  have p_ne : p ≠ 0 := fun zero ↦
    have ⟨u, value⟩ : ∃ u : ℍ, F (qParam 1 u) = 0 :=
      ((qParam_tendsto_atImInfty one_pos).eventually (series.locally_zero_iff.2 zero)).exists
    ne u value
  have quotient (n) : DifferentiableOn ℂ ((Function.swap dslope 0)^[n] F) (ball 0 1) :=
    Function.Iterate.rec (DifferentiableOn ℂ · (ball 0 1)) hF
      (fun _ ↦ (differentiableOn_dslope disc).2) n
  exact ⟨p.order, _, series.iterate_dslope_fslope_ne_zero p_ne, (quotient _).continuousOn,
    by simpa using series.eq_pow_order_mul_iterate_dslope⟩
end
end

-- Lib.Analysis.TensorPowerTrick
section
open Asymptotics Filter
theorem le_apply_zero {α : Type*} [TopologicalSpace α] [Preorder α] [ClosedIciTopology α] {a : α}
    {f : ℝ → α} (le : ∀ ε > 0, a ≤ f ε) (hf : Continuous f := by fun_prop) : a ≤ f 0 :=
  ge_of_tendsto hf.continuousWithinAt (eventually_nhdsWithin_of_forall (s := .Ioi 0) le)
open Set in
theorem Real.le_of_forall_le_half {α : Type*} {N : α → ℝ} {K : Set α} {δ : ℝ}
    (bounded : ∃ C, ∀ x ∈ K, N x ≤ C)
    (halves : ∀ M ≥ δ, (∀ x ∈ K, N x ≤ M) → ∀ x ∈ K, N x ≤ (δ + M) / 2) : ∀ x ∈ K, N x ≤ δ := by
  intro x hx
  by_contra! lt
  obtain ⟨M, bound, least⟩ := Real.exists_isLUB ⟨_, mem_image_of_mem N hx⟩
    (bounded.imp fun _ ↦ forall_mem_image.2)
  have M_gt : δ < M := lt.trans_le (bound ⟨x, hx, rfl⟩)
  have half : M ≤ (δ + M) / 2 :=
    least (forall_mem_image.2 (halves M M_gt.le (forall_mem_image.1 bound)))
  linarith
theorem Real.eventually_mul_log_le_self (C : ℝ) : ∀ᶠ x : ℝ in atTop, C * Real.log x ≤ x := by
  filter_upwards [(isLittleO_log_id_atTop.const_mul_left C).eventuallyLE,
    eventually_ge_atTop 0] with x le nonneg
  exact (le_abs_self _).trans (le.trans_eq (abs_of_nonneg nonneg))
section
variable {ι : Type*} {l : Filter ι} {r e : ι → ℝ} {a b c : ℝ} (hr : Tendsto r l atTop)
include hr
theorem le_of_frequently_mul_le_add_of_isLittleO (he : e =o[l] r)
    (h : ∃ᶠ i in l, r i * a ≤ r i * b + e i) : a ≤ b := by
  have divided : ∃ᶠ i in l, a - b ≤ e i / r i :=
    h.mp ((hr.eventually_gt_atTop 0).mono fun i pos le => (le_div_iff₀ pos).2 (by linarith))
  exact sub_nonpos.1 (ge_of_tendsto_of_frequently he.tendsto_div_nhds_zero divided)
theorem le_of_frequently_mul_le_add (h : ∃ᶠ i in l, r i * a ≤ r i * b + c) : a ≤ b :=
  le_of_frequently_mul_le_add_of_isLittleO hr ((isLittleO_const_id_atTop c).comp_tendsto hr) h
end
theorem le_of_forall_nat_mul_le_add {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b :=
  le_of_frequently_mul_le_add tendsto_natCast_atTop_atTop (.of_forall h)
theorem le_of_frequently_nat_mul_le_add_log {a b c d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, n * a ≤ n * b + c + d * Real.log (n + 1)) : a ≤ b := by
  have shift : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have error : (fun x => a - b + c + d * Real.log x) =o[atTop] id :=
    (isLittleO_const_id_atTop _).add (Real.isLittleO_log_id_atTop.const_mul_left d)
  refine le_of_frequently_mul_le_add_of_isLittleO shift (error.comp_tendsto shift)
    (h.mono fun n le => ?_)
  simp only [Function.comp]
  linarith
theorem mul_log_eq_mul_log_of_pow_le_pow {a b : ℝ} {M N : ℕ} (hM : 0 < M) (hN : 1 < N)
    (le : ∀ k j : ℕ, M ^ k ≤ N ^ j → k * a ≤ j * b)
    (ge : ∀ j k : ℕ, N ^ j ≤ M ^ k → j * b ≤ k * a) :
    a * Real.log N = b * Real.log M := by
  have nonneg : 0 ≤ b := by simpa using le 0 1 (by simpa using hN.le)
  choose j lower upper using fun k => exists_nat_pow_near (Nat.one_le_pow k M hM) hN
  have log_ge (k : ℕ) : j k * Real.log N ≤ k * Real.log M := by
    simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 (lower k))
  have log_le (k : ℕ) : k * Real.log M ≤ (j k + 1) * Real.log N := by
    simpa using Real.log_le_log (by positivity) (Nat.cast_le.2 (upper k).le)
  have value_le (k : ℕ) : k * a ≤ (j k + 1) * b := mod_cast le k _ (upper k).le
  apply le_antisymm <;> refine le_of_forall_nat_mul_le_add (c := b * Real.log N) fun k => ?_
  · linear_combination Real.log N * value_le k + b * log_ge k
  · linear_combination Real.log N * ge _ k (lower k) + b * log_le k
open NNReal in
theorem Real.eq_mul_of_superadditive {g : ℝ≥0 → ℝ} (nonneg : ∀ v, 0 ≤ g v)
    (le : ∀ s t, g s + g t ≤ g (s + t))
    (scaling : ∃ᶠ r in atTop, ∀ v, g (r * v) ≤ r * g v) (v : ℝ≥0) : g v = v * g 1 := by
  have multiples (d u : ℝ≥0) (n : ℕ) : n * g d ≤ g (n * d + u) := by
    induction n with
    | zero => simp [nonneg]
    | succ n ih =>
      simp only [n.cast_succ, add_one_mul, add_right_comm _ d]
      grw [← le, ← ih]
  have compare (a d : ℝ≥0) : a * g d ≤ g (a * d) := by
    refine le_of_frequently_mul_le_add (c := g d) (tendsto_coe_atTop.2 tendsto_id)
      (scaling.mono fun r scale => show r * (a * g d) ≤ r * g (a * d) + g d from ?_)
    let n := ⌊r * a⌋₊
    obtain ⟨u, eq⟩ : ∃ u, r * a = n + u := exists_add_of_le (Nat.floor_le zero_le)
    have lt : (r * a : ℝ) < n + 1 := mod_cast Nat.lt_floor_add_one (r * a)
    have fits : n * g d ≤ r * g (a * d) := by grw [← scale, ← mul_assoc, eq, add_mul, ← multiples]
    have near : r * a * g d ≤ (n + 1) * g d := mul_le_mul_of_nonneg_right lt.le (nonneg d)
    linear_combination near + fits
  refine le_antisymm ?_ (by simpa using compare v 1)
  obtain rfl | pos := eq_zero_or_pos v
  · simpa using le 0 0
  · simpa [pos.ne', inv_mul_le_iff₀, pos] using compare v⁻¹ v
theorem le_of_eventually_mul_sq_le {a b : ℝ} (c d : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, a * n ^ 2 ≤ b * n ^ 2 + c * n + d) : a ≤ b := by
  refine le_of_frequently_mul_le_add (c := c + |d|) tendsto_natCast_atTop_atTop
    (Eventually.frequently ?_)
  filter_upwards [h, (eventually_ge_atTop (1 : ℝ)).natCast_atTop] with n le one_le
  nlinarith [le_abs_self d, abs_nonneg d]
theorem le_of_forall_pow_le_pow_mul_exp {x y c d : ℝ} (hy : 0 ≤ y)
    (h : ∀ n : ℕ, 0 < n → x ^ n ≤ y ^ n * Real.exp (c + d * Real.log (n + 1))) : x ≤ y := by
  obtain hx | hx := le_or_gt x 0
  · exact hx.trans hy
  have y_pos : 0 < y := hy.lt_of_ne fun zero => hx.not_ge (by simpa [← zero] using h 1)
  rw [← Real.log_le_log_iff hx y_pos]
  refine le_of_frequently_nat_mul_le_add_log (c := c) (d := d)
    ((eventually_gt_atTop 0).frequently.mono fun n pos => ?_)
  simpa [Real.log_mul, y_pos.ne', add_assoc] using Real.log_le_log (by positivity) (h n pos)
theorem Real.le_of_forall_lt_exp {a b : ℝ} (hb : 0 ≤ b) (h : ∀ x, b < exp x → a ≤ exp x) : a ≤ b :=
  le_of_forall_gt_imp_ge_of_dense fun y lt => by
    simpa only [exp_log (hb.trans_lt lt), lt, forall_const] using h (log y)
theorem Real.le_mul_exp_of_forall_lt_exp {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ x, b < exp x → a ≤ exp (c + x)) : a ≤ b * exp c :=
  (div_le_iff₀ (exp_pos c)).1 <| le_of_forall_lt_exp hb fun x lt => by
    simpa [div_le_iff₀' (exp_pos c), exp_add] using h x lt
end

-- Lib.Analysis.SumBounds
section
open Finset
theorem pi_norm_le_sum {ι E : Type*} [Fintype ι] [SeminormedAddGroup E] (x : ι → E) :
    ‖x‖ ≤ ∑ i, ‖x i‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    single_le_sum (fun j _ ↦ norm_nonneg (x j)) (mem_univ i)
theorem pi_norm_sq_le_dotProduct {ι : Type*} [Fintype ι] (x : ι → ℝ) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  grw [sq, ← CStarRing.norm_star_mul_self, pi_norm_le_sum]
  simp [dotProduct]
theorem Finset.add_le_sum_add_card_mul {ι : Type*} {s : Finset ι} {t : ι → ℝ} {h : ℝ}
    (lower : ∀ b ∈ s, -h ≤ t b) {a : ι} (mem : a ∈ s) :
    t a + h ≤ ∑ b ∈ s, t b + #s * h := by
  simpa [sum_add_distrib] using
    single_le_sum (fun b hb ↦ neg_le_iff_add_nonneg.1 (lower b hb)) mem
namespace Real
theorem sum_exp_neg_pow_natAbs_le {s : ℝ} (pos : 0 < s) (t : Finset ℤ) :
    ∑ z ∈ t, exp (-s) ^ z.natAbs ≤ 1 + 2 / s := by
  set x := exp (-s)
  have x_le : x * (s + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add, neg_add_cancel, exp_zero]
  have geometric :=
    hasSum_geometric_of_lt_one (exp_nonneg _) (exp_lt_one_iff.2 (neg_neg_of_pos pos) : x < 1)
  have both : HasSum (fun z : ℤ => x ^ z.natAbs) ((1 - x)⁻¹ + (1 - x)⁻¹ * x) :=
    .of_nat_of_neg_add_one geometric (geometric.mul_right x)
  grw [sum_le_hasSum t (by bound) both, ← mul_one_add, inv_mul_le_iff₀ (by simpa [x])]
  field_simp
  linarith
theorem exp_neg_mul_mul_pow_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (c : ℕ) :
    exp (-(a * t)) * (1 + t) ^ c ≤ (1 + c / a) ^ c := by
  obtain rfl | pos := c.eq_zero_or_pos
  · simpa using mul_nonneg ha.le ht
  have base : 1 + t ≤ (1 + a * t / c) * (1 + c / a) :=
    le_of_le_of_eq (le_add_of_nonneg_right (by positivity : 0 ≤ a * t / c + c / a)) (by field)
  grw [base, mul_pow, one_add_div_pow_le_exp (by nlinarith), exp_neg,
    inv_mul_cancel_left₀ (exp_ne_zero _)]
theorem sum_Icc_filter_dvd_le {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) {q : ℕ} (hq : 0 < q) (M : ℕ) :
    ∑ m ∈ Icc 1 M with q ∣ m, f m ≤ ∑ k ∈ Icc 1 M, f (q * k) := by
  rw [← sum_image (mul_right_injective₀ hq.ne').injOn]
  refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ hf m
  obtain ⟨hm, k, rfl⟩ := mem_filter.1 hm
  exact mem_image_of_mem _ (by grind [Nat.le_mul_of_pos_left k hq, Nat.pos_of_mul_pos_left])
end Real
theorem norm_tsum_sub_sum_le {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ι → E}
    (A : Finset ι) {B : ℝ} (others : ∀ S : Finset ι, (∀ i ∈ S, i ∉ A) → ∑ i ∈ S, ‖f i‖ ≤ B) :
    ‖∑' i, f i - ∑ i ∈ A, f i‖ ≤ B := by
  have partial_le (S : Finset {i // i ∉ A}) : ∑ i ∈ S, ‖f i‖ ≤ B := by
    simpa using others (S.map (.subtype _)) fun _ => Finset.property_of_mem_map_subtype S
  have summable := summable_of_sum_le (fun _ => norm_nonneg _) partial_le
  rw [← (A.summable_compl_iff.1 summable.of_norm).sum_add_tsum_compl (s := A), add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm summable).trans (summable.tsum_le_of_sum_le partial_le)
open MeasureTheory in
theorem RCLike.hasSum_pi_prod {𝕜 L κ : Type*} [RCLike 𝕜] [Fintype L] [Countable κ] {f : L → κ → 𝕜}
    {s : L → 𝕜} (hf : ∀ l, HasSum (f l) (s l)) :
    HasSum (fun n : L → κ ↦ ∏ l, f l (n l)) (∏ l, s l) := by
  let _ : MeasurableSpace κ := ⊤
  have count : Measure.pi (fun _ : L ↦ .count) = (.count : Measure (L → κ)) :=
    Measure.ext_of_singleton fun n ↦ by simp
  have integrable (l) : Integrable (f l) .count := integrable_count_iff.2 (hf l).summable.norm
  have product : Integrable (fun n : L → κ ↦ ∏ l, f l (n l)) .count :=
    count ▸ .fintype_prod integrable
  rw [(integrable_count_iff.1 product).of_norm.hasSum_iff]
  simpa [count, integral_countable, product, integrable, (hf _).tsum_eq] using
    integral_fintype_prod_eq_prod f (μ := fun _ ↦ .count)
theorem Real.exists_hasSum_pi_prod_le (ι : Type*) {κ : Type*} [Fintype ι] [Countable κ] {g : κ → ℝ}
    {B} (nonneg : 0 ≤ g) (sum_le : ∀ t, ∑ k ∈ t, g k ≤ B) :
    ∃ G ≤ B ^ Fintype.card ι, HasSum (fun n : ι → κ ↦ ∏ i, g (n i)) G := by
  refine ⟨_, ?_, RCLike.hasSum_pi_prod fun _ ↦ (summable_of_sum_le nonneg sum_le).hasSum⟩
  grw [prod_const, Real.tsum_le_of_sum_le nonneg sum_le, card_univ]
  exact tsum_nonneg nonneg
theorem sum_inv_one_add_norm_pow_le {ι : Type*} [Fintype ι] (S : Finset (ι → ℤ)) :
    ∑ x ∈ S, (1 + ‖x‖)⁻¹ ^ (2 * Fintype.card ι) ≤ 3 ^ Fintype.card ι := by
  let g (m : ℤ) := (1 + ‖m‖)⁻¹ ^ 2
  have half : HasSum (fun m : ℕ ↦ g m) (.pi ^ 2 / 6) := by
    simpa [g, add_comm] using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have line : HasSum g (.pi ^ 2 / 6 + .pi ^ 2 / 6 - g 0) :=
    half.of_nat_of_neg (by simpa [g] using half)
  have sum_le (t) : ∑ m ∈ t, g m ≤ 3 := by
    grw [sum_le_hasSum t (by bound) line, Real.pi_lt_d2]
    norm_num [g]
  obtain ⟨G, G_le, product⟩ := Real.exists_hasSum_pi_prod_le ι (fun _ ↦ by positivity) sum_le
  grw [← G_le, ← sum_le_hasSum S (fun _ _ ↦ by positivity) product]
  simp only [pow_mul, ← card_univ, ← prod_const, g]
  gcongr with x _ i
  exact norm_le_pi_norm x i
end

-- Lib.Analysis.RealVariable.Supergradient
section
open Set
theorem integral_supergradient {φ g : ℝ → ℝ} {a b : ℝ} (le : a ≤ b)
    (support : ∀ s ≥ a, ∀ t ≥ a, φ t - φ s ≤ (t - s) * g s) :
    IntervalIntegrable g MeasureTheory.volume a b ∧ ∫ t in a..b, g t = φ b - φ a := by
  have anti : AntitoneOn g (Icc a b) := antitoneOn_iff_forall_lt.2 fun s hs t ht lt =>
    le_of_mul_le_mul_left (by linarith [support s hs.1 t ht.1, support t ht.1 s hs.1])
      (sub_pos.2 lt)
  refine ⟨(anti.mono (uIcc_of_le le).le).intervalIntegrable, ?_⟩
  have lipschitz : LipschitzOnWith _ φ (Icc a b) :=
    .of_le_add_mul' (max |g b| |g a|) fun t ht s hs => by
      grw [← sub_le_iff_le_add', support s hs.1 t ht.1, le_abs_self (_ * _), abs_mul,
        abs_le_max_abs_abs (anti hs ⟨le, le_rfl⟩ hs.2) (anti ⟨le_rfl, le⟩ hs hs.1), mul_comm,
        Real.dist_eq]
  have continuous : AbsolutelyContinuousOnInterval φ a b :=
    (lipschitz.mono (uIcc_of_le le).le).absolutelyContinuousOnInterval
  rw [← continuous.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [continuous.ae_differentiableAt] with s differentiable hs
  have lt : a < s := ((uIoc_of_le le).le hs).1
  have max : IsLocalMax (fun t => φ t - t * g s) s := by
    filter_upwards [Ici_mem_nhds lt] with t ht
    linarith [support s lt.le t ht]
  have slope : HasDerivAt (fun t => φ t - t * g s) (deriv φ s - g s) s :=
    (differentiable (uIoc_subset_uIcc hs)).hasDerivAt.sub (hasDerivAt_mul_const _)
  exact (sub_eq_zero.1 (max.hasDerivAt_eq_zero slope)).symm
end

-- Lib.Analysis.Normed.MarkovKakutani
section
open Set Filter Topology Finset
variable {E : Type*} [AddCommMonoid E] [DistribMulAction ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]
theorem IsCompact.exists_forall_apply_eq_of_finset {X A : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} (compact : IsCompact C) {T : A → X → X} (continuous : ∀ a, Continuous (T a))
    (finite : ∀ s : Finset A, ∃ x ∈ C, ∀ a ∈ s, T a x = x) : ∃ x ∈ C, ∀ a, T a x = x := by
  simpa [Set.Nonempty] using compact.inter_iInter_nonempty (fun a => {x | T a x = x})
    (fun a => isClosed_eq (continuous a) continuous_id) (by simpa [Set.Nonempty])
namespace IsCompact
variable {M : Type*} [FunLike M E E] [DistribMulActionHomClass M ℝ E E] {C : Set E}
  (compact : IsCompact C) (convex : Convex ℝ C) (nonempty : C.Nonempty)
include compact convex nonempty
theorem exists_apply_eq (T : M) (maps : MapsTo T C C) (continuous : Continuous T)
    (zero_smul : ∀ x : E, (0 : ℝ) • x = 0) : ∃ x ∈ C, T x = x := by
  obtain ⟨x, hx⟩ := nonempty
  let K := Icc (0 : ℝ) 1 ×ˢ C ×ˢ C ∩ {(ε, y, w) | T y + ε • x = y + ε • w}
  have hK : IsCompact K := (isCompact_Icc.prod (compact.prod compact)).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))
  obtain ⟨⟨ε, y, w⟩, ⟨⟨⟨nonneg, -⟩, hy, hw⟩, eq : T y + ε • x = y + ε • w⟩, least⟩ :=
    hK.exists_isMinOn ⟨(1, x, T x), by simp [K, hx, maps hx, add_comm]⟩ continuousOn_fst
  let a := (1 + ε)⁻¹
  have sum : a + a * ε = 1 := by simp [a, field]
  have pos : 0 < a := by positivity
  have next : (a * ε, a • T y + (a * ε) • x, T w) ∈ K :=
    ⟨⟨⟨by positivity, by linarith⟩, convex (maps hy) hx pos.le (by positivity) sum, maps hw⟩, by
      simpa [smul_smul, add_right_comm] using congr(a • T $eq + (a * ε) • x)⟩
  obtain rfl : ε = 0 := by
    have le : ε ≤ a * ε := least next
    nlinarith [mul_nonneg pos.le nonneg]
  exact ⟨y, hy, by simpa [zero_smul] using eq⟩
theorem exists_forall_apply_eq_of_commute {A : Type*} (T : A → M)
    (maps : ∀ a, MapsTo (T a) C C) (comm : ∀ a b, ∀ x ∈ C, T a (T b x) = T b (T a x))
    (continuous : ∀ a, Continuous (T a) := by fun_prop)
    (zero_smul : ∀ x : E, (0 : ℝ) • x = 0 := by simp) : ∃ x ∈ C, ∀ a, T a x = x := by
  classical
  refine compact.exists_forall_apply_eq_of_finset continuous fun s => ?_
  induction s using Finset.induction generalizing C with
  | empty => simpa
  | insert b s _ ih =>
    let D := C ∩ {x | T b x = x}
    have fixed : D.Nonempty :=
      compact.exists_apply_eq convex nonempty (T b) (maps b) (continuous b) zero_smul
    have fixes : Convex ℝ {x | T b x = x} :=
      fun x (hx : _ = _) y (hy : _ = _) _ _ _ _ _ => by simp [hx, hy]
    have keeps (a) : MapsTo (T a) D D := fun x hx =>
      ⟨maps a hx.1, (comm b a x hx.1).trans (congrArg _ hx.2)⟩
    simpa [D, and_assoc] using ih (compact.inter_right (isClosed_eq (continuous b) continuous_id))
      (convex.inter fixes) fixed keeps fun a a' x hx => comm a a' x hx.1
end IsCompact
theorem IsCompact.exists_forall_comp_eq {X A : Type*} {C : Set (X → E)}
    (compact : IsCompact C) (convex : Convex ℝ C) (nonempty : C.Nonempty) {σ : A → X → X}
    (comm : ∀ a b, (σ a).Commute (σ b)) (invariant : ∀ a, ∀ k ∈ C, k ∘ σ a ∈ C)
    (zero_smul : ∀ x : E, (0 : ℝ) • x = 0 := by simp) : ∃ k ∈ C, ∀ a, k ∘ σ a = k :=
  let T (a) : (X → E) →+[ℝ] X → E :=
    { toFun k := k ∘ σ a, map_smul' _ _ := rfl, map_zero' := rfl, map_add' _ _ := rfl }
  compact.exists_forall_apply_eq_of_commute convex nonempty T invariant
    (comm := fun a b k _ => congrArg (k ∘ ·) (comm b a).comp_eq)
    (continuous := fun a => continuous_pi fun q => continuous_apply (σ a q))
    (zero_smul := fun k => funext fun q => zero_smul (k q))
theorem IsCompact.exists_forall_comp_smul_eq {G X : Type*} [Group G] [MulAction G X]
    {C : Set (X → ℝ)} (compact : IsCompact C) (convex : Convex ℝ C) (nonempty : C.Nonempty)
    (invariant : ∀ g : G, ∀ k ∈ C, k ∘ (g • ·) ∈ C)
    (locallyFinite : ∀ s : Finset G, ∃ H : Subgroup G, Finite H ∧ ∀ g ∈ s, g ∈ H) :
    ∃ k ∈ C, ∀ g : G, k ∘ (g • ·) = k := by
  obtain ⟨φ, hφ⟩ := nonempty
  refine compact.exists_forall_apply_eq_of_finset (by fun_prop) fun s => ?_
  obtain ⟨H, _, subset⟩ := locallyFinite s
  have := Fintype.ofFinite H
  let mean := ∑ h : H, (Fintype.card H : ℝ)⁻¹ • φ ∘ (h.1 • ·)
  have mem : mean ∈ C :=
    convex.sum_mem (fun _ _ => by positivity) (by simp) fun h _ => invariant h φ hφ
  refine ⟨mean, mem, fun g hg => funext fun x => ?_⟩
  simp only [mean, Function.comp_apply, Finset.sum_apply]
  exact Fintype.sum_equiv (.mulRight ⟨g, subset g hg⟩) _ _ (by simp [mul_smul])
variable {X : Type*} [Add X] [Zero X] {R : X → X → ℝ → Prop}
variable (R) in
structure IsPriceList : Prop where
  trans {a b c x y} : R a b x → R b c y → R a c (y + x)
  /-- Right translation preserves the relation. -/ add_right {a b x} : R a b x → ∀ e, R (a + e) (b + e) x
  /-- Interchanging the two right summands has zero cost. -/ add_right_comm a d e : R (a + d + e) (a + e + d) 0
  zero_add a : R a (0 + a) 0 ∧ R (0 + a) a 0
  exists_price a b : ∃ x, R a b x
  bddBelow : BddBelow {x | R 0 0 x}
variable (R) in
def respectingPrices : Set (X → ℝ) := {η | η 0 = 0 ∧ ∀ a b x, R a b x → η b ≤ η a + x}
variable (R) in
def additiveValues : Set (X → ℝ) := respectingPrices R ∩ {η | ∀ a b, η (a + b) = η a + η b}
omit [Add X] in
theorem convex_respectingPrices : Convex ℝ (respectingPrices R) := by
  intro η hη η' hη' s t hs ht sum
  refine ⟨by simp [hη.1, hη'.1], fun a b x price => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination s * hη.2 a b x price + t * hη'.2 a b x price + x * sum
theorem convex_additiveValues : Convex ℝ (additiveValues R) :=
  convex_respectingPrices.inter fun η hη η' hη' _ _ _ _ _ a b => by
    simp [hη a b, hη' a b, mul_add, add_add_add_comm]
theorem comp_mem_additiveValues {η} (hη : η ∈ additiveValues R) {σ : X → X} (zero : σ 0 = 0)
    (add : ∀ a b, σ (a + b) = σ a + σ b) (keeps : ∀ a b x, R a b x → R (σ a) (σ b) x) :
    η ∘ σ ∈ additiveValues R := by
  obtain ⟨⟨at_zero, respects⟩, additive⟩ := hη
  exact ⟨⟨by simpa [zero], fun a b x price => respects _ _ x (keeps a b x price)⟩,
    fun a b => by simpa [add] using additive ..⟩
namespace IsPriceList
variable (h : IsPriceList R)
include h
theorem isCompact_respectingPrices : IsCompact (respectingPrices R) := by
  choose x price using h.exists_price
  have bounded : respectingPrices R ⊆ Icc (-x · 0) (x 0) := fun η hη =>
    ⟨fun a => by simpa [hη.1, neg_le_iff_add_nonneg] using hη.2 a 0 _ (price a 0),
      fun a => by simpa [hη.1] using hη.2 0 a _ (price 0 a)⟩
  refine isCompact_Icc.of_isClosed_subset ?_ bounded
  simp only [respectingPrices, ofPred_and, ofPred_forall]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter <| isClosed_iInter fun a =>
    isClosed_iInter fun b => isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)
theorem isCompact_additiveValues : IsCompact (additiveValues R) :=
  h.isCompact_respectingPrices.inter_right (isClosed_setOfPred_map_add X ℝ)
theorem respectingPrices_nonempty : (respectingPrices R).Nonempty := by
  let γ (a) := sInf {x | R 0 a x}
  refine ⟨(γ · - γ 0), sub_self _, fun a b x price => ?_⟩
  obtain ⟨m, hm⟩ := h.bddBelow
  obtain ⟨z, back⟩ := h.exists_price b 0
  have bounded : m - z ∈ lowerBounds {y | R 0 b y} :=
    fun y hy => sub_le_iff_le_add'.2 (hm (h.trans hy back))
  have least : γ b - x ≤ γ a := le_csInf (h.exists_price 0 a) fun y hy =>
    sub_le_iff_le_add'.2 (csInf_le ⟨_, bounded⟩ (h.trans hy price))
  linarith
theorem additiveValues_nonempty : (additiveValues R).Nonempty := by
  let T (e : X) : (X → ℝ) →L[ℝ] X → ℝ := .pi fun a => .proj (a + e) - .proj (0 + e)
  have maps (e) : MapsTo (T e) (respectingPrices R) (respectingPrices R) := fun η hη =>
    ⟨sub_self _, fun a b x price => by
      simpa [T, sub_add_eq_add_sub] using hη.2 _ _ x (h.add_right price e)⟩
  have comm (d e) : ∀ η ∈ respectingPrices R, T d (T e η) = T e (T d η) := fun η hη => by
    have le (a d e) : η (a + e + d) ≤ η (a + d + e) := by
      simpa using hη.2 _ _ 0 (h.add_right_comm a d e)
    simp [T, (le _ d e).antisymm (le _ e d)]
  obtain ⟨η, hη, fixed⟩ := h.isCompact_respectingPrices.exists_forall_apply_eq_of_commute
    convex_respectingPrices h.respectingPrices_nonempty T maps comm
  refine ⟨η, hη, fun a b => ?_⟩
  have increment : η (a + b) - η (0 + b) = η a := congrFun (fixed b) a
  linarith [hη.2 _ _ _ (h.zero_add b).1, hη.2 _ _ _ (h.zero_add b).2]
end IsPriceList
end

-- Lib.Analysis.Integral.Profile
section
open MeasureTheory Set NNReal Filter Topology
namespace Real
variable {a b : ℝ}
noncomputable def mulHaar : Measure ℝ := volume.map exp
deriving SFinite
theorem mulHaar_apply (U : Set ℝ) : mulHaar U = volume (exp ⁻¹' U) :=
  isOpenEmbedding_exp.measurableEmbedding.map_apply ..
theorem mulHaar_absolutelyContinuous : mulHaar ≪ volume := fun U null => by
  have subset : exp ⁻¹' U ⊆ log '' (U \ {0}) :=
    fun x mem => ⟨exp x, ⟨mem, exp_ne_zero x⟩, log_exp x⟩
  rw [mulHaar_apply]
  exact measure_mono_null subset <| addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
    (differentiableOn_log.mono (sdiff_subset_compl ..)) (measure_mono_null sdiff_subset null)
theorem integral_mulHaar (f : ℝ → ℝ) : ∫ μ, f μ ∂mulHaar = ∫ μ in Ioi 0, f μ / μ := by
  rw [mulHaar, isOpenEmbedding_exp.measurableEmbedding.integral_map, ← integral_comp_exp]
  simp [mul_div_cancel₀]
theorem integral_mulHaar_comp_div (pos : 0 < a) (f : ℝ → ℝ) :
    ∫ μ, f (μ / a) ∂mulHaar = ∫ μ, f μ ∂mulHaar := by
  simpa [mulHaar, isOpenEmbedding_exp.measurableEmbedding.integral_map, exp_sub, exp_log pos] using
    integral_sub_right_eq_self (f ∘ exp) (log a)
theorem mulHaar_Ioc (ha : 0 < a) (hb : 0 < b) : mulHaar (Ioc a b) = .ofReal (log (b / a)) := by
  have preimage : exp ⁻¹' Ioc a b = Ioc (log a) (log b) := by
    simp [Set.ext_iff, log_lt_iff_lt_exp ha, le_log_iff_exp_le hb]
  rw [mulHaar_apply, preimage, volume_Ioc, log_div hb.ne' ha.ne']
theorem isFiniteMeasure_mulHaar_restrict_Ioc (pos : 0 < a) (b : ℝ) :
    IsFiniteMeasure (mulHaar.restrict (Ioc a b)) := by
  rw [isFiniteMeasure_restrict]
  obtain le | le := le_total a b
  · simp [mulHaar_Ioc pos (pos.trans_le le)]
  · simp [le]
theorem measurePreserving_rpow_div (one_lt : 1 < a) (pos : 0 < b) :
    MeasurePreserving (a ^ · / b) (ENNReal.ofReal (log a) • volume.restrict (Icc (0 : ℝ) 1))
      (mulHaar.restrict (Ioc (1 / b) (a / b))) := by
  have slope := log_pos one_lt
  have affine : (a ^ · / b) = exp ∘ (· + -log b) ∘ (log a * ·) := funext fun u => by
    simp [← sub_eq_add_neg, exp_sub, exp_log pos, rpow_def_of_pos (one_pos.trans one_lt)]
  have scale : MeasurePreserving (log a * ·) (ENNReal.ofReal |log a| • volume) volume :=
    ⟨by fun_prop, by rw [Measure.map_smul _ (by fun_prop), smul_map_volume_mul_left slope.ne']⟩
  have whole : MeasurePreserving (a ^ · / b : ℝ → ℝ) (ENNReal.ofReal |log a| • volume) mulHaar :=
    affine ▸ .comp ⟨measurable_exp, rfl⟩ ((measurePreserving_add_right ..).comp scale)
  have mono := (strictMono_rpow_of_base_gt_one one_lt).div_const pos
  have interval : (a ^ · / b) ⁻¹' Ioc (1 / b) (a / b) = Ioc (0 : ℝ) 1 := by
    simpa [preimage] using (OrderEmbedding.ofStrictMono _ mono).preimage_Ioc 0 1
  rw [← restrict_Ioc_eq_restrict_Icc, ← interval, ← Measure.restrict_smul, ← abs_of_pos slope]
  exact whole.restrict_preimage measurableSet_Ioc
end Real
namespace MeasureTheory
def profiles : Subalgebra ℝ≥0 (ℝ → ℝ≥0) where
  carrier := {f | Measurable f ∧ BddAbove (range f)}; add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.range_add hg.2⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.range_mul hg.2⟩
  algebraMap_mem' c := ⟨measurable_const, c, forall_mem_range.2 fun _ => le_rfl⟩
def Profile : Type := profiles
deriving CommSemiring, Algebra ℝ≥0
namespace Profile
instance : FunLike Profile ℝ ℝ≥0 := ⟨Subtype.val, Subtype.val_injective⟩
theorem ext {γ δ : Profile} (h : ∀ μ, γ μ = δ μ) : γ = δ := DFunLike.ext _ _ h
theorem measurable (γ : Profile) : Measurable γ := γ.2.1
theorem exists_upper_bound (γ : Profile) : ∃ C : ℝ≥0, ∀ μ, γ μ ≤ C :=
  γ.2.2.imp fun _ hC μ => hC (mem_range_self μ)
theorem exists_uniform_bound_of_finite {σ : Type*} [Finite σ] (γ : σ → Profile) :
    ∃ C : ℝ≥0, ∀ s μ, γ s μ ≤ C := by
  choose C le using fun s => (γ s).exists_upper_bound
  exact (Finite.exists_le C).imp fun _ bound s μ => (le s μ).trans (bound s)
def ofLE (f : ℝ → ℝ≥0) (hf : Measurable f) (γ : Profile) (h : ∀ μ, f μ ≤ γ μ) : Profile :=
  ⟨f, hf, .range_mono γ h γ.2.2⟩
@[simp] theorem coe_ofLE (f : ℝ → ℝ≥0) (hf : Measurable f) (γ : Profile) (h : ∀ μ, f μ ≤ γ μ) :
    ⇑(ofLE f hf γ h) = f := rfl
noncomputable instance : Sub Profile :=
  ⟨fun γ δ => ofLE (fun μ => γ μ - δ μ) (γ.measurable.sub δ.measurable) γ fun _ => tsub_le_self⟩
noncomputable instance : Min Profile :=
  ⟨fun γ δ => ofLE (fun μ => min (γ μ) (δ μ)) (γ.measurable.min δ.measurable) γ
    fun _ => min_le_left ..⟩
instance : PartialOrder Profile := .lift (fun γ => (γ : ℝ → ℝ≥0)) DFunLike.coe_injective
instance : IsZeroApply Profile where
instance : IsOneApply Profile where
instance : IsAddApply Profile where
instance : IsSMulApply ℝ≥0 Profile where
instance : IsSubApply Profile where
instance : IsMulApply Profile where
@[simp] theorem inf_apply (γ δ : Profile) (μ : ℝ) : (γ ⊓ δ) μ = min (γ μ) (δ μ) := rfl
noncomputable def indicator (γ : Profile) (S : Set ℝ) (hS : MeasurableSet S := by measurability) :
    Profile :=
  ofLE (S.indicator γ) (γ.measurable.indicator hS) γ (indicator_le_self S γ ·)
@[simp] theorem coe_indicator (γ : Profile) (S : Set ℝ) (hS : MeasurableSet S) :
    ⇑(γ.indicator S hS) = S.indicator γ := rfl
noncomputable def ramp (t : ℝ≥0) : Profile :=
  ofLE (fun μ => min μ.toNNReal t) (by fun_prop) (t • 1) fun _ =>
    (min_le_right ..).trans (by simp)
variable (m : Measure ℝ) [IsFiniteMeasure m]
theorem integrable (γ : Profile) : Integrable (fun μ => (γ μ : ℝ)) m :=
  have ⟨C, le⟩ := γ.exists_upper_bound
  .of_bound (by have meas := γ.measurable; fun_prop) C (.of_forall (by simpa))
theorem integrable_mul (γ δ : Profile) : Integrable (fun μ => (γ μ * δ μ : ℝ)) m :=
  (γ * δ).integrable m
def superlevel (γ : Profile) (θ : ℝ≥0) : {U : Set ℝ // MeasurableSet U} :=
  ⟨{μ | θ ≤ γ μ}, measurableSet_le measurable_const γ.measurable⟩
theorem superlevel_mono {γ δ : Profile} {θ θ' : ℝ≥0} (le : γ ≤ δ) (ge : θ' ≤ θ) :
    γ.superlevel θ ≤ δ.superlevel θ' :=
  fun μ mem => ge.trans (le_trans mem (le μ))
theorem superlevel_eq_top {γ : Profile} {θ : ℝ≥0} (le : ∀ μ, θ ≤ γ μ) : γ.superlevel θ = ⊤ :=
  top_unique fun μ _ => le μ
theorem superlevel_eq_bot {γ : Profile} {θ : ℝ≥0} (lt : ∀ μ, γ μ < θ) : γ.superlevel θ = ⊥ :=
  bot_unique fun μ => (lt μ).not_ge
theorem tendsto_measureReal_superlevel (γ : Profile) (θ : ℝ≥0) :
    Tendsto (fun s => m.real (γ.superlevel s)) (𝓝[<] θ) (𝓝 (m.real (γ.superlevel θ))) := by
  refine (ENNReal.tendsto_toReal (by finiteness)).comp <|
    tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure _ m
      (fun s => (γ.superlevel s).2) fun μ => ?_
  obtain le | lt := le_or_gt θ (γ μ)
  · exact eventually_nhdsWithin_of_forall fun s below => iff_of_true (le_trans below.le le) le
  · filter_upwards [Ioo_mem_nhdsLT lt] with s mem using iff_of_false mem.1.not_ge lt.not_ge
theorem integral_sum_measureReal_superlevel {ι : Type} (s : Finset ι) (γ : ι → Profile)
    (m : ι → Measure ℝ) [∀ i, IsFiniteMeasure (m i)] :
    ∫ t in Ioi (0 : ℝ), ∑ i ∈ s, (m i).real ((γ i).superlevel t.toNNReal) =
      ∑ i ∈ s, ∫ μ, (γ i μ : ℝ) ∂m i := by
  have nonneg (i) : 0 ≤ᵐ[m i] fun μ => (γ i μ : ℝ) := .of_forall fun μ => coe_nonneg _
  have integrableOn (i) : IntegrableOn (fun t : ℝ => (m i).real {μ | t ≤ γ i μ}) (Ioi 0) := by
    refine integrable_toReal_of_lintegral_ne_top
      (Antitone.measurable fun _ _ le => by gcongr).aemeasurable ?_
    rw [← lintegral_eq_lintegral_meas_le _ (nonneg i) (by have meas := (γ i).measurable; fun_prop)]
    exact (integrable _ _).lintegral_lt_top.ne
  simp only [superlevel, Real.toNNReal_le_iff_le_coe,
    integral_finsetSum s fun i _ => integrableOn i,
    (integrable _ _).integral_eq_integral_meas_le (nonneg _)]
theorem integral_integral_sum_superlevel {ι : Type} (s : Finset ι) (γ δ : ι → Profile) :
    ∫ t in Ioi (0 : ℝ), ∫ t' in Ioi (0 : ℝ),
      ∑ i ∈ s, m.real ((γ i).superlevel t.toNNReal ∩ (δ i).superlevel t'.toNNReal) =
      ∑ i ∈ s, ∫ μ, (γ i μ * δ i μ : ℝ) ∂m := by
  let weighted (i) := m.withDensity fun μ => δ i μ
  have finite (i) : IsFiniteMeasure (weighted i) := by
    simpa using isFiniteMeasure_withDensity_ofReal ((δ i).integrable m).2
  have weighted_apply (i U) : (weighted i).real U = ∫ μ in U, (δ i μ : ℝ) ∂m := by
    simp [weighted, withDensity_real_apply', lintegral_coe_eq_integral _ (integrable _ _),
      integral_nonneg, Pi.le_def]
  calc _ = ∫ t in Ioi (0 : ℝ), ∑ i ∈ s, (weighted i).real ((γ i).superlevel t.toNNReal) := by
        simp [weighted_apply, ← integral_sum_measureReal_superlevel,
          measureReal_restrict_apply (superlevel _ _).2, inter_comm]
    _ = ∑ i ∈ s, ∫ μ, (γ i μ : ℝ) ∂weighted i := integral_sum_measureReal_superlevel s γ weighted
    _ = _ := by
        simp [weighted, integral_withDensity_eq_integral_smul (measurable _), NNReal.smul_def,
          mul_comm]
end Profile
end MeasureTheory
end

-- Lib.Analysis.Ultrametric
section
namespace IsUltrametricDist
variable {E : Type*} [SeminormedAddGroup E] [IsUltrametricDist E] {x y : E} {e : ℝ}
theorem norm_add_le_of_both_le (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e) : ‖x + y‖ ≤ e :=
  (norm_add_le_max x y).trans (max_le hx hy)
theorem norm_sub_le_of_both_le (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e) : ‖x - y‖ ≤ e :=
  sub_eq_add_neg x y ▸ norm_add_le_of_both_le hx (by simpa)
theorem norm_add_lt_of_both_lt (hx : ‖x‖ < e) (hy : ‖y‖ < e) : ‖x + y‖ < e :=
  (norm_add_le_max x y).trans_lt (max_lt hx hy)
theorem norm_sub_lt_of_both_lt (hx : ‖x‖ < e) (hy : ‖y‖ < e) : ‖x - y‖ < e :=
  sub_eq_add_neg x y ▸ norm_add_lt_of_both_lt hx (by simpa)
theorem norm_eq_of_norm_sub_lt (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  simpa [h.le] using norm_add_eq_max_of_norm_ne_norm h.ne
end IsUltrametricDist
instance {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [IsUltrametricDist X]
    [IsUltrametricDist Y] : IsUltrametricDist (X × Y) where
  dist_triangle_max x y z := by
    grw [Prod.dist_eq, dist_triangle_max x.1 y.1, dist_triangle_max x.2 y.2, max_max_max_comm]
    rfl
end

-- Lib.Circuit.Defs
section
open Finset
namespace Circuit
section ShortList
open Fintype (card)
variable {α β : Type} {Q : ℕ}
abbrev ShortList (α : Type) (Q := 4) := {l : List α // l.length ≤ Q}
variable (Q) in
abbrev places (l : List α) (i : Fin Q) : Option α := l[i.1]?
theorem places_injective : (fun l : ShortList α Q => places Q l.1).Injective :=
  fun l l' eq => Subtype.ext <|
    List.ext_getElem?' fun i hi => congrFun eq ⟨i, hi.trans_le (max_le l.2 l'.2)⟩
noncomputable instance [Fintype α] : Fintype (ShortList α Q) := .ofInjective _ places_injective
theorem card_subtype_length_le [Fintype α] : card (ShortList α Q) ≤ (card α + 1) ^ Q := by
  simpa using Fintype.card_le_of_injective _ (places_injective (α := α))
theorem ShortList.length_le (x : ShortList α Q) : x.1.length ≤ Q := x.2
def ShortList.map (f : α → β) (l : ShortList α) : ShortList β := ⟨l.1.map f, by simpa using l.2⟩
end ShortList
end Circuit
end

-- Lib.Circuit.Shellsort
section
open Finset
open scoped Fin.CommRing Fin.IntCast
namespace Shellsort
variable {V : Type} [LinearOrder V] [BoundedOrder V] {J : ℕ} [NeZero J] {b g h n t : ℕ}
  {y : Fin J → Fin b → V}
def extend (z : Fin b → V) (i : ℤ) : V :=
  if i < 0 then ⊥ else if lt : i.toNat < b then z ⟨_, lt⟩ else ⊤
variable (y) in
def row (u : ℤ) : V := extend (y u) (u / J)
theorem row_add (j : Fin J) (i δ : ℤ) : row y (j.1 + J * i + δ) =
    extend (y (j + δ)) (i + δ / J + if j + δ < j then 1 else 0) := by
  have quotient : (j.1 + δ) / J = δ / J + if (J : ℤ) ≤ j.1 + δ % J then 1 else 0 := by
    simp [Int.add_ediv_of_pos, NeZero.pos J, ← Int.natCast_ediv, ← Int.natCast_emod,
      Nat.div_eq_of_lt, Nat.mod_eq_of_lt]
  have carry : (J : ℤ) ≤ j.1 + δ % J ↔ j + δ < j := by
    grind [Fin.val_intCast, Fin.val_add_eq_ite]
  simp [row, add_right_comm _ _ δ, Int.add_mul_ediv_left, NeZero.ne, quotient, carry]
  ring_nf
@[simp] theorem row_place (j : Fin J) (i : Fin b) : row y (j.1 + J * i.1) = y j i := by
  simpa [extend, not_lt_of_ge] using row_add (y := y) j i.1 0
theorem row_of_neg {u : ℤ} (neg : u < 0) : row y u = ⊥ := by
  have : u / J < 0 := Int.ediv_neg_of_neg_of_pos neg (mod_cast NeZero.pos J)
  grind [row, extend]
theorem row_of_le {u : ℤ} (le : b * J ≤ u) : row y u = ⊤ := by
  have : b ≤ u / J := Int.le_ediv_of_mul_le (mod_cast NeZero.pos J) le
  grind [row, extend]
abbrev entries (y : Fin J → Fin b → V) : Multiset V := univ.val.map ↿y
theorem map_row : univ.val.map (fun u : Fin (b * J) => row y u.1) = entries y := by
  rw [← Multiset.map_univ_val_equiv ((Equiv.prodComm ..).trans finProdFinEquiv), Multiset.map_map]
  exact Multiset.map_congr rfl fun (j, i) _ => row_place j i
variable (g y) in
def Ordered : Prop := ∀ u, row y u ≤ row y (u + g)
theorem Ordered.le (ordered : Ordered g y) {u v : ℤ} (apart : u + g = v) : row y u ≤ row y v :=
  apart ▸ ordered u
theorem ordered_of_le (le : b * J ≤ g) : Ordered g y := fun u => by
  obtain neg | nonneg := lt_or_ge u 0
  · simp [row_of_neg neg]
  · simp [row_of_le (show b * J ≤ u + g by lia)]
theorem Ordered.eq_of_entries_eq {x} (hx : Ordered 1 x) (hy : Ordered 1 y)
    (eq : entries x = entries y) : x = y := by
  let list (z : Fin J → Fin b → V) := List.ofFn fun u : Fin (b * J) => row z u.1
  have sorted {z} (hz : Ordered 1 z) : (list z).SortedLE := Monotone.sortedLE_ofFn fun u v le =>
    monotone_int_of_le_succ hz (Int.ofNat_le.2 le)
  have perm : (list x).Perm (list y) := by
    simp only [list, ← Multiset.coe_eq_coe, ← Fin.univ_val_map, map_row, eq]
  have rows : list x = list y := perm.eq_of_sortedLE (sorted hx) (sorted hy)
  ext j i
  simpa using congrFun (List.ofFn_inj.1 rows) (finProdFinEquiv (i, j))
theorem Ordered.two_mul (ordered : Ordered g y) : Ordered (2 * g) y := fun u =>
  (ordered u).trans (ordered.le (by lia))
variable (h y) in
def pass (j : Fin J) (i : Fin b) : V :=
  let u : ℤ := j.1 + J * i.1
  max (row y (u - h)) (min (y j i) (row y (u + h)))
theorem row_pass (u : ℤ) :
    row (pass h y) u = max (row y (u - h)) (min (row y u) (row y (u + h))) := by
  obtain neg | nonneg := lt_or_ge u 0
  · simp [row_of_neg neg, row_of_neg (show u - h < 0 by omega)]
  obtain le | lt := le_or_gt (b * J : ℤ) u
  · simp [row_of_le le, row_of_le (show b * J ≤ u + h by omega)]
  obtain ⟨⟨i, j⟩, eq⟩ := finProdFinEquiv.surjective (⟨u.toNat, by lia⟩ : Fin (b * J))
  obtain rfl : j.1 + J * i.1 = u := by grind [finProdFinEquiv]
  simp [pass]
theorem Ordered.pass (ordered : Ordered g y) : Ordered g (pass h y) := fun u => by
  simp only [row_pass, add_sub_right_comm, add_right_comm u g]
  gcongr <;> apply ordered
theorem Ordered.foldr_pass (ordered : Ordered g y) (l : List ℕ) :
    Ordered g (l.foldr Shellsort.pass y) :=
  l.rec ordered fun _ _ => .pass
theorem ordered_pass_self (two : Ordered (2 * h) y) (three : Ordered (3 * h) y) :
    Ordered h (pass h y) := fun u => by
  have third : row y (u - h) ≤ row y (u + h) := two.le (by lia)
  have fourth : row y (u - h) ≤ row y (u + h + h) := three.le (by lia)
  rw [row_pass, row_pass, add_sub_cancel_right, max_comm]
  exact max_le_max (min_le_left ..) (le_min third fourth)
theorem entries_pass (two : Ordered (2 * h) y) : entries (pass h y) = entries y := by
  let x := row y
  have apart (u) : x (u - h) ≤ x (u + h) := two.le (by lia)
  let partner (u : ℤ) := if x u < x (u - h) then u - h else if x (u + h) < x u then u + h else u
  have back (u) : partner (partner u) = u := by grind [apart (u - h), apart (u + h), apart u]
  have takes (u) : row (pass h y) u = x (partner u) := by
    have := apart u
    simp only [row_pass, partner]
    split_ifs <;> order
  let inside := univ.image fun u : Fin (b * J) => (u.1 : ℤ)
  have moved (u) (ne : partner u ≠ u) : u ∈ inside := by
    have : 0 ≤ u ∧ u < b * J := by grind [takes u, row_of_neg, row_of_le]
    exact mem_image.2 ⟨⟨u.toNat, by lia⟩, by simpa using this.1⟩
  have total (z : Fin J → Fin b → V) : entries z = ∑ u ∈ inside, {row z u} := by
    rw [sum_image (by simp [Set.InjOn, Fin.ext_iff]), ← map_row]
    exact (Multiset.bind_singleton ..).symm
  simpa only [total, takes] using! (Function.Involutive.toPerm _ back).sum_comp _ ({x ·}) moved
theorem ordered_foldr_iterate (far : b * J ≤ 2 ^ n * h) (three : Ordered (3 * h) y) :
    let z := (List.iterate (2 * ·) h n).foldr pass y
    Ordered h z ∧ entries z = entries y := by
  induction n generalizing h with
  | zero => exact ⟨ordered_of_le (by simpa using far), rfl⟩
  | succ n ih =>
    obtain ⟨two, same⟩ := ih (h := 2 * h) (by rwa [← mul_assoc])
      (by simpa only [mul_left_comm] using three.two_mul)
    exact ⟨ordered_pass_self two (three.foldr_pass _), (entries_pass two).trans same⟩
theorem exists_passes_ordered (far : b * J ≤ 2 ^ n * h) :
    ∃ l : List ℕ, l.length ≤ n ^ 2 ∧ ∀ y : Fin J → Fin b → V,
      Ordered h (l.foldr pass y) ∧ entries (l.foldr pass y) = entries y := by
  induction n generalizing h with
  | zero => exact ⟨[], le_rfl, fun y => ⟨ordered_of_le (by simpa using far), rfl⟩⟩
  | succ n ih =>
    obtain ⟨l, length, sorts⟩ := ih (h := 3 * h) (far.trans (by nlinarith [pow_succ 2 n]))
    refine ⟨.iterate (2 * ·) h (n + 1) ++ l, by grind [List.length_iterate], fun y => ?_⟩
    obtain ⟨three, same⟩ := sorts y
    rw [List.foldr_append, ← same]
    exact ordered_foldr_iterate far three
theorem exists_passes_eq_iff (hN : b * J ≤ 2 ^ t) : ∃ l : List ℕ, l.length ≤ t ^ 2 ∧
    ∀ x y : Fin J → Fin b → V,
      l.foldr pass x = l.foldr pass y ↔ entries x = entries y := by
  obtain ⟨l, length, sorts⟩ := exists_passes_ordered (V := V) (hN.trans_eq (mul_one _).symm)
  refine ⟨l, length, fun x y => ?_⟩
  rw [← (sorts x).2, ← (sorts y).2]
  exact ⟨congrArg entries, (sorts x).1.eq_of_entries_eq (sorts y).1⟩
end Shellsort
end

-- Lib.Topology.CompactMinimal
section
theorem IsCompact.exists_le_minimal {α : Type*} [TopologicalSpace α] [Preorder α]
    [ClosedIicTopology α] {s : Set α} (hs : IsCompact s) {x : α} (hx : x ∈ s) :
    ∃ m ≤ x, Minimal (· ∈ s) m := by
  refine zorn_ge_nonempty₀ s (fun c subset chain y hy => ?_) x hx
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have directed : Directed (· ≥ ·) fun x : c => x.1 := chain.directedOn.directed_val
  obtain ⟨b, hb, le⟩ := hs.inter_iInter_nonempty (fun x : c => Set.Iic x.1) (fun _ => isClosed_Iic)
    fun u => (directed.finset_le u).elim fun b le => ⟨b.1, subset b.2, Set.mem_iInter₂.2 le⟩
  exact ⟨b, hb, fun x hx => Set.mem_iInter.1 le ⟨x, hx⟩⟩
end

-- Lib.Topology.ProperCovering
section
open Filter Set Topology
variable {X E E' : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace E'] {p : X → E} {s : Set E}
theorem IsLocallyInjective.isLocalHomeomorph (inj : IsLocallyInjective p)
    (continuous : Continuous p) (isOpenMap : IsOpenMap p) : IsLocalHomeomorph p := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x ↦ ?_
  obtain ⟨N, isOpen, mem, injOn⟩ := inj x
  exact ⟨N, isOpen.mem_nhds mem, .of_continuous_injective_isOpenMap
    (continuous.comp continuous_subtype_val) injOn.injective
    (isOpenMap.comp isOpen.isOpenMap_subtype_val)⟩
theorem IsLocalHomeomorph.finite_fiber (hp : IsLocalHomeomorph p) {y : E}
    (compact : IsCompact (p ⁻¹' {y})) : (p ⁻¹' {y}).Finite :=
  compact.finite <| hp.isLocalHomeomorphOn.isDiscrete_of_image
    (subsingleton_singleton.anti (image_preimage_subset ..)).isDiscrete
theorem IsLocalHomeomorph.isCoveringMapOn_of_isProperMap [T2Space X] (hp : IsLocalHomeomorph p)
    (isOpen : IsOpen s) (mem : ∀ x, p x ∈ s) (proper : IsProperMap (s.codRestrict p mem)) :
    IsCoveringMapOn p s :=
  have locally : IsLocalHomeomorph (s.codRestrict p mem) := .of_comp (g := Subtype.val) hp
    isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph proper.continuous
  .of_isCoveringMap_subtype isOpen _ <| isCoveringMap_iff_isCoveringMapOn_univ.2 <|
    proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun _ _ ↦ locally.finite_fiber (proper.isCompact_preimage isCompact_singleton))
      locally.isLocalHomeomorphOn
theorem IsSeparatedMap.t2Space [T2Space E] (sep : IsSeparatedMap p) (hp : Continuous p) :
    T2Space X where
  t2 x y hxy := by
    by_cases same_fiber : p x = p y
    · exact sep x y same_fiber hxy
    · exact separated_by_continuous hp same_fiber
theorem IsCoveringMapOn.isLocalHomeomorph (hp : IsCoveringMapOn p s)
    (mem : ∀ x, p x ∈ s) : IsLocalHomeomorph p :=
  isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (hp.isLocalHomeomorphOn.mono fun x _ ↦ mem x)
theorem IsEvenlyCovered.of_lifts [T2Space X] [PreconnectedSpace E'] (hp : Continuous p)
    (inj : IsLocallyInjective p) {e : E' → E} (he : IsOpenEmbedding e)
    (lifts : ∀ x w, p x = e w → ∃ σ : C(E', X), p ∘ σ = e ∧ σ w = x) (w : E') :
    IsEvenlyCovered p (e w) (p ⁻¹' {e w}) := by
  let I := {σ : C(E', X) // p ∘ σ = e}
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have above (σ : I) (v) : p (σ.1 v) = e v := congrFun σ.2 v
  let T (v : E' × I) : p ⁻¹' range e := ⟨v.2.1 v.1, v.1, (above ..).symm⟩
  have injective : T.Injective := fun (v, σ) (v', τ) eq ↦ by
    obtain rfl : v = v' := he.injective (by simpa only [T, above] using congr(p $eq))
    have same : ⇑σ.1 = τ.1 := (T2Space.isSeparatedMap p).eq_of_comp_eq inj
      σ.1.continuous τ.1.continuous (σ.2.trans τ.2.symm) v congr($eq)
    exact Prod.ext rfl (Subtype.ext (DFunLike.coe_injective same))
  have surjective : T.Surjective := fun ⟨x, v, hx⟩ ↦ by
    obtain ⟨σ, hσ, rfl⟩ := lifts x v hx.symm
    exact ⟨(v, ⟨σ, hσ⟩), rfl⟩
  have continuous : Continuous T :=
    continuous_prod_of_discrete_right.2 fun σ ↦ σ.1.continuous.subtype_mk _
  have sheet (σ : I) : IsOpenMap σ.1 := .of_nhds_le fun v ↦ by
    obtain ⟨N, hN, injOn⟩ := isLocallyInjective_iff_nhds.1 inj (σ.1 v)
    refine (map_le_map_iff_of_injOn hN (σ.1.continuousAt v hN) injOn).1 ?_
    rw [map_map, σ.2, he.map_nhds_eq]
    exact hp.tendsto' _ _ (above σ v)
  have isOpenMap : IsOpenMap T :=
    isOpenMap_prod_of_discrete_right.2 fun σ ↦ (sheet σ).subtype_mk _
  let T' := IsHomeomorph.homeomorph T ⟨continuous, isOpenMap, injective, surjective⟩
  have base (x) : e (T'.symm x).1 = p x := (above ..).symm.trans (have eqStep1 := T'.apply_symm_apply x; congr(p ($eqStep1)))
  exact to_isEvenlyCovered_preimage
    ⟨‹_›, range e, ⟨w, rfl⟩, he.isOpen_range, he.isOpen_range.preimage hp,
    T'.symm.trans (he.toHomeomorph.prodCongr (.refl I)), base⟩
theorem IsCoveringMapOn.exists_continuousOn_lift {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] (hp : IsCoveringMapOn p s) {U : Set T} (convex : Convex ℝ U) {f : T → E}
    (hf : ContinuousOn f U) (maps : MapsTo f U s) {a : T} (ha : a ∈ U) {y : X} (hy : p y = f a) :
    ∃ τ : T → X, ContinuousOn τ U ∧ (∀ x ∈ U, p (τ x) = f x) ∧ τ a = y := by
  have := convex.contractibleSpace ⟨a, ha⟩
  have := convex.locallyPathConnectedSpace
  obtain ⟨t, ⟨through, lifts⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨_, continuousOn_iff_continuous_domRestrict.1 hf⟩ (a₀ := ⟨a, ha⟩) hy fun x ↦ maps x.2
  obtain ⟨τ, τ_eq : U.domRestrict τ = t⟩ := Subtype.exists_pi_extension (ne := fun _ ↦ ⟨y⟩) t
  have continuous := t.continuous
  rw [← τ_eq] at through lifts continuous
  exact ⟨τ, continuousOn_iff_continuous_domRestrict.2 continuous,
    fun x hx ↦ congrFun lifts ⟨x, hx⟩, through⟩
end

-- Lib.Topology.SmoothAction
section
open Filter Topology
theorem exists_ringHom_eventually_smul_eq {G R : Type*} [Monoid G] [Semiring R]
    [MulSemiringAction G R] {l : Filter G} [l.NeBot]
    (constant : ∀ x : R, ∃ y, ∀ᶠ g in l, g • x = y) :
    ∃ f : R →+* R, ∀ x, ∀ᶠ g in l, g • x = f x := by
  choose f limit using constant
  let : TopologicalSpace R := ⊥
  have := discreteTopology_bot R
  have pointwise : Tendsto (fun g x ↦ MulSemiringAction.toRingHom G R g x) l (𝓝 f) := by
    simpa [tendsto_pi_nhds] using limit
  exact ⟨{ monoidHomOfTendsto f _ pointwise, addMonoidHomOfTendsto f _ pointwise with }, limit⟩
namespace MonoidHom
variable {G A R : Type*} [Group G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Semiring R] [MulSemiringAction G R] (ι : G →* A)
theorem tendsto_mul_comap_nhds (a b : A) :
    Tendsto (fun g : G × G ↦ g.1 * g.2) ((𝓝 a).comap ι ×ˢ (𝓝 b).comap ι)
      ((𝓝 (a * b)).comap ι) := by
  simpa only [tendsto_comap_iff, Function.comp_def, map_mul] using
    (tendsto_comap.comp tendsto_fst).mul (tendsto_comap.comp tendsto_snd)
theorem exists_extension_of_smooth (dense : DenseRange ι)
    (smooth : ∀ x : R, ∀ᶠ g in (𝓝 1).comap ι, g • x = x) :
    ∃ ρ : A →* R →+* R, (∀ g x, ρ (ι g) x = g • x) ∧ ∀ x, IsLocallyConstant (ρ · x) := by
  have (a : A) : ((𝓝 a).comap ι).NeBot :=
    comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 (dense a))
  have constant (a) (x : R) : ∃ y, ∀ᶠ g in (𝓝 a).comap ι, g • x = y := by
    have quotient : ∀ᶠ g in (𝓝 a⁻¹).comap ι ×ˢ (𝓝 a).comap ι, (g.1 * g.2) • x = x :=
      (ι.tendsto_mul_comap_nhds _ _).eventually (p := (· • x = x)) (by simpa using smooth x)
    obtain ⟨g, hg⟩ := quotient.curry.exists
    exact ⟨g⁻¹ • x, hg.mono fun g' eq ↦ by rw [eq_inv_smul_iff, ← mul_smul, eq]⟩
  choose ρ limit using fun a ↦ exists_ringHom_eventually_smul_eq (constant a)
  have extension (g x) : ρ (ι g) x = g • x :=
    ((eventually_comap.1 (limit (ι g) x)).self_of_nhds g rfl).symm
  have mul (a b x) : ρ (a * b) x = ρ a (ρ b x) := by
    obtain ⟨⟨g, h⟩, product, left, right⟩ :=
      (((ι.tendsto_mul_comap_nhds a b).eventually (limit (a * b) x)).and
        ((limit a (ρ b x)).prod_mk (limit b x))).exists
    rw [← product, mul_smul, right, left]
  have one : ρ 1 = 1 := RingHom.ext (by simpa using extension 1)
  refine ⟨⟨⟨ρ, one⟩, fun a b ↦ RingHom.ext (mul a b)⟩, extension,
    fun x ↦ (IsLocallyConstant.iff_eventually_eq _).2 fun a ↦ ?_⟩
  filter_upwards [(eventually_comap.1 (limit a x)).eventually_nhds] with b near
  obtain ⟨g, at_a, at_b⟩ := ((eventually_comap.2 near).and (limit b x)).exists
  exact at_b.symm.trans at_a
end MonoidHom
end

-- Lib.Polynomial.BinomialModP
section
theorem Nat.not_dvd_choose_of_pow_dvd {p a D j : ℕ} [hp : Fact p.Prime] (dvd : p ^ a ∣ D)
    (le : D ≤ j) (lt : j < p ^ (a + 1)) : ¬p ∣ j.choose D := by
  have no_carry (i) (mem : i ∈ Finset.Ico 1 (a + 1)) : D % p ^ i + (j - D) % p ^ i < p ^ i := by
    have low : p ^ i ∣ D := (pow_dvd_pow p (by grind)).trans dvd
    simpa [Nat.mod_eq_zero_of_dvd low] using Nat.mod_lt _ (pow_pos hp.out.pos i)
  rw [hp.out.dvd_iff_one_le_factorization (Nat.choose_pos le).ne',
    Nat.factorization_choose hp.out le (Nat.log_lt_of_lt_pow' a.succ_ne_zero lt),
    Finset.filter_false_of_mem fun i mem => (no_carry i mem).not_ge]
  simp
end

-- Lib.Probability.Balanced
section
open Function
namespace Discrete
variable {α β γ δ : Type} {f f' : α → β}
def IsBalanced (f : α → β) : Prop := ∃ (γ : Type) (r : α → γ), Bijective fun a => (f a, r a)
theorem isBalanced_fst : IsBalanced (Prod.fst : α × β → α) := ⟨_, Prod.snd, bijective_id⟩
theorem isBalanced_snd : IsBalanced (Prod.snd : α × β → β) := ⟨_, Prod.fst, Prod.swap_bijective⟩
namespace IsBalanced
theorem of_bijective (hf : Bijective f) : IsBalanced f :=
  ⟨Unit, fun _ => (), (Equiv.prodPUnit β).symm.bijective.comp hf⟩
theorem comp {g : β → γ} : IsBalanced g → IsBalanced f → IsBalanced (g ∘ f) :=
  fun ⟨_, _, hg⟩
    ⟨_, _, hf⟩ => ⟨_, _, (Equiv.prodAssoc ..).bijective.comp ((hg.prodMap bijective_id).comp hf)⟩
theorem prodMap {g : γ → δ} : IsBalanced f → IsBalanced g → IsBalanced (Prod.map f g) :=
  fun ⟨_, _, hf⟩ ⟨_, _, hg⟩ => ⟨_, _, (Equiv.prodProdProdComm ..).bijective.comp (hf.prodMap hg)⟩
theorem piMap {σ : Type} {α β : σ → Type} {f : ∀ i, α i → β i} (hf : ∀ i, IsBalanced (f i)) :
    IsBalanced (Pi.map f) := by
  choose γ r bijective using hf
  exact ⟨_, _, (Equiv.arrowProdEquivProdArrow ..).bijective.comp (.piMap bijective)⟩
theorem surjective [Nonempty α] : IsBalanced f → Surjective f := fun ⟨_, r, hf⟩ =>
  have := Nonempty.map r ‹_›
  Prod.fst_surjective.comp hf.2
theorem of_fibre_equiv (e : ∀ b, {a // f a = b} ≃ γ) : IsBalanced f :=
  ⟨_, _, ((Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e)).bijective⟩
theorem of_surjective_addMonoidHom [AddGroup α] [AddGroup β] (f : α →+ β) (hf : Surjective f) :
    IsBalanced f :=
  of_fibre_equiv (f.fiberEquivKerOfSurjective hf)
variable [Finite α] [Nonempty α]
theorem card_preimage (hf : IsBalanced f) (p : β → Prop) :
    Nat.card {a // p (f a)} = Nat.card {b // p b} * (Nat.card α / Nat.card β) := by
  have := Finite.of_surjective f hf.surjective
  have := Nonempty.map f ‹_›
  obtain ⟨γ, r, bijective⟩ := hf
  let e := Equiv.ofBijective _ bijective
  have part : {a // p (f a)} ≃ {b // p b} × γ :=
    (e.subtypeEquiv fun _ => .rfl).trans Equiv.prodSubtypeFstEquivSubtypeProd
  simp [Nat.card_congr part, Nat.card_congr e, Nat.card_pos]
theorem exists_perm (hf : IsBalanced f) (hf' : IsBalanced f') : ∃ e : Equiv.Perm α, f ∘ e = f' :=
  have same (b) : Nat.card {a // f' a = b} = Nat.card {a // f a = b} :=
    (hf'.card_preimage (· = b)).trans (hf.card_preimage (· = b)).symm
  ⟨_, funext (Equiv.ofFiberEquiv_map fun b => (Finite.card_eq.1 (same b)).some)⟩
theorem of_comp {g : β → γ} (h : IsBalanced (g ∘ f)) (hf : IsBalanced f) : IsBalanced g := by
  have := Finite.of_surjective f hf.surjective
  let k := Nat.card α / Nat.card β
  have ne : k ≠ 0 := fun zero => by simpa [k, zero, Nat.card_pos.ne'] using hf.card_preimage ⊤
  have fibre (c) : Nat.card {b // g b = c} * k = Nat.card α / Nat.card γ := by
    simpa [k, ← hf.card_preimage] using h.card_preimage (· = c)
  exact of_fibre_equiv fun c => Finite.equivFinOfCardEq (Nat.eq_div_of_mul_eq_left ne (fibre c))
end IsBalanced
theorem isBalanced_id : IsBalanced (id : α → α) := .of_bijective bijective_id
theorem isBalanced_restrict {σ τ : Type} {α : σ → Type} {i : τ → σ} (hi : Injective i) :
    IsBalanced fun (a : ∀ s, α s) t => a (i t) := by
  classical
  exact (IsBalanced.of_bijective
    (Equiv.piCongrLeft (fun s : Set.range i => α s) (.ofInjective i hi)).symm.bijective).comp
    ⟨_, _, (Equiv.piEquivPiSubtypeProd (· ∈ Set.range i) α).bijective⟩
theorem isBalanced_eval {σ : Type} {α : σ → Type} (s : σ) : IsBalanced fun a : ∀ s, α s => a s := by
  classical exact ⟨_, _, (Equiv.piSplitAt s α).bijective⟩
theorem bijective_shear [AddGroup α] (κ : β → α) : Bijective fun q : α × β => (q.1 + κ q.2, q.2) :=
  (Equiv.prodCongrLeft fun b => .addRight (κ b)).bijective
end Discrete
end

-- Lib.CommAlg.Localization.AdjoinInv
section
theorem Subalgebra.isLocalization_away {k K : Type*} [CommRing k] [Field K] [Algebra k K]
    {R : Type*} [CommRing R] [Algebra k R] {B : Subalgebra k K} (f : R →ₐ[k] B)
    (injective : Function.Injective f) {c : R} (hc : (f c : K) ≠ 0)
    (eq : B = Algebra.adjoin k (insert (f c : K)⁻¹ (Set.range fun a ↦ (f a : K)))) :
    letI := f.toAlgebra
    IsLocalization.Away c B := by
  let := f.toAlgebra
  have unit : IsUnit (f c) :=
    Submonoid.isUnit_iff_and.2 ⟨hc, eq.ge (Algebra.subset_adjoin (.inl rfl))⟩
  let A := (B.val.comp f).range
  have cleared : B ≤ A.saturation (.powers (f c : K)) (Submonoid.powers_le.2 ⟨c, rfl⟩) :=
    eq.le.trans <| Algebra.adjoin_le <|
      Set.insert_subset ⟨f c, Submonoid.mem_powers _, by simp [hc]⟩ A.le_saturation
  have fraction (b : B) : ∃ (n : ℕ) (a : R), b * f c ^ n = f a := by
    obtain ⟨_, ⟨n, rfl⟩, a, ha⟩ := cleared b.2
    exact ⟨n, a, Subtype.ext (by simpa [mul_comm] using ha.symm)⟩
  exact .mk c unit fraction fun a a' h ↦ ⟨0, by rw [injective h]⟩
end
