import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M003
import Conjectures.Erdos.MerelAllDimensions.M004
import Conjectures.Erdos.MerelAllDimensions.M005

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.WittJet.Isobaric
section
open MvPolynomial
section
namespace WittVector
end WittVector
open WittVector
variable {p : ℕ} [Fact p.Prime] {K A M : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [AddCommMonoid M]
def WittVector.IsIsobaricBelow (𝒜 : M → Submodule K A) (n : ℕ) (c : M) (x : WittVector p A) : Prop :=
  ∀ j < n, x.coeff j ∈ 𝒜 (p ^ j • c)
variable {n : ℕ} {𝒜 : M → Submodule K A} {c c' : M} {x y : WittVector p A}
theorem WittVector.IsIsobaricBelow.zero : IsIsobaricBelow 𝒜 n c (0 : WittVector p A) := fun j _ => by simp
theorem WittVector.IsIsobaricBelow.of_truncate_eq (hx : IsIsobaricBelow 𝒜 n c x)
    (eq : truncate n y = truncate n x) : IsIsobaricBelow 𝒜 n c y := fun j hj ↦ by
  simpa only [← coeff_truncate _ ⟨j, hj⟩, eq] using hx j hj
theorem WittVector.IsIsobaricBelow.teichmuller {a : A} (ha : a ∈ 𝒜 c) :
    IsIsobaricBelow 𝒜 n c (teichmuller p a) := by
  rintro (_ | j) _
  · simpa using ha
  · simp [teichmuller_coeff_pos]
omit [Fact p.Prime] in
theorem WittVector.IsIsobaricBelow.coeff_zero_mem (hn : 0 < n) (hx : IsIsobaricBelow 𝒜 n c x) :
    x.coeff 0 ∈ 𝒜 c := by
  simpa using hx 0 hn
omit [Fact p.Prime] in
theorem WittVector.IsIsobaricBelow.mono [PartialOrder M] [IsOrderedAddMonoid M] (mono : Monotone 𝒜)
    (hx : IsIsobaricBelow 𝒜 n c x) (hc : c ≤ c') : IsIsobaricBelow 𝒜 n c' x :=
  fun j hj => mono (nsmul_le_nsmul_right hc _) (hx j hj)
variable [SetLike.GradedMonoid 𝒜]
theorem WittVector.isIsobaricBelow_iff_mem_reesRing :
    IsIsobaricBelow 𝒜 n c x ↔
      teichmuller p (.single c 1) * map AddMonoidAlgebra.singleZeroRingHom x ∈
        coeffSubring p n (SetLike.reesRing 𝒜).toSubring := by
  simp [IsIsobaricBelow, mem_coeffSubring, coeff_teichmuller_mul, SetLike.single_mem_reesRing]
theorem WittVector.IsIsobaricBelow.ghostComponent_mem [CharP A p] (hn : 0 < n) (hx : IsIsobaricBelow 𝒜 n c x)
    (m : ℕ) : ghostComponent m x ∈ 𝒜 (p ^ m • c) :=
  ghostComponent_eq_pow m x ▸ SetLike.pow_mem_graded (p ^ m) (hx.coeff_zero_mem hn)
variable (p n 𝒜) in
noncomputable def WittVector.isobaricBelow (c : M) : AddSubgroup (WittVector p A) :=
  .ofSub {x | IsIsobaricBelow 𝒜 n c x} ⟨0, .zero⟩ fun x hx y hy => by
    rw [Set.mem_ofPred_eq, isIsobaricBelow_iff_mem_reesRing] at hx hy ⊢
    simpa only [← sub_eq_add_neg, map_sub, mul_sub] using sub_mem hx hy
section
namespace WittVector.IsIsobaricBelow
end WittVector.IsIsobaricBelow
open WittVector.IsIsobaricBelow
theorem WittVector.IsIsobaricBelow.add (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c y) :
    IsIsobaricBelow 𝒜 n c (x + y) :=
  (isobaricBelow p n 𝒜 c).add_mem hx hy
theorem WittVector.IsIsobaricBelow.sub (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c y) :
    IsIsobaricBelow 𝒜 n c (x - y) :=
  (isobaricBelow p n 𝒜 c).sub_mem hx hy
theorem WittVector.IsIsobaricBelow.sum {α : Type*} {s : Finset α} {f : α → WittVector p A}
    (hf : ∀ a ∈ s, IsIsobaricBelow 𝒜 n c (f a)) : IsIsobaricBelow 𝒜 n c (∑ a ∈ s, f a) :=
  (isobaricBelow p n 𝒜 c).sum_mem hf
theorem WittVector.IsIsobaricBelow.const (a : WittVector p K) : IsIsobaricBelow 𝒜 n 0 (map (algebraMap K A) a) :=
  fun j _ => by simpa using SetLike.algebraMap_mem_graded 𝒜 (a.coeff j)
theorem WittVector.IsIsobaricBelow.one : IsIsobaricBelow 𝒜 n 0 (1 : WittVector p A) := by
  simpa using const (𝒜 := 𝒜) (1 : WittVector p K)
theorem WittVector.IsIsobaricBelow.mul (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c' y) :
    IsIsobaricBelow 𝒜 n (c + c') (x * y) := by
  rw [isIsobaricBelow_iff_mem_reesRing] at hx hy ⊢
  rw [← mul_one (1 : A), ← AddMonoidAlgebra.single_mul_single, map_mul, map_mul, mul_mul_mul_comm]
  exact mul_mem hx hy
instance WittVector.gradedMonoid_isobaricBelow :
    SetLike.GradedMonoid (isobaricBelow p n 𝒜) where
  one_mem := one
  mul_mem _ _ _ _ := mul
theorem WittVector.IsIsobaricBelow.pow (hx : IsIsobaricBelow 𝒜 n c x) (e : ℕ) : IsIsobaricBelow 𝒜 n (e • c) (x ^ e) :=
  SetLike.pow_mem_graded (A := isobaricBelow p n 𝒜) e hx
theorem WittVector.IsIsobaricBelow.teichmuller_pow_mul [CharP A p] {m e : ℕ} {u : WittVector p A} (hn : n ≤ m + 1)
    (hu : IsIsobaricBelow 𝒜 n c u) (hx : IsIsobaricBelow 𝒜 n c' (u ^ e * x)) :
    IsIsobaricBelow 𝒜 n (m • c + c') (WittVector.teichmuller p (u.coeff 0 ^ (e + m)) * x) := by
  let y := WittVector.teichmuller p (u.coeff 0) - u
  have hy : IsIsobaricBelow 𝒜 n c y :=
    .sub (fun j hj ↦ teichmuller (hu.coeff_zero_mem hj.pos) j hj) hu
  have term {i k} (sum_eq : i + k = e + m) :
      IsIsobaricBelow 𝒜 n (m • c + c') (y ^ i * (u ^ k * x)) := by
    obtain lt | ⟨l, rfl⟩ := (lt_or_ge m i).imp_right exists_add_of_le
    ·
      have y_mem : y ∈ RingHom.ker constantCoeff := (RingHom.sub_mem_ker_iff _).2 rfl
      have power_eq : truncate n y ^ n = 0 := by
        simpa using ker_constantCoeff_pow_le n (Ideal.pow_mem_pow y_mem n)
      exact zero.of_truncate_eq (by simp [pow_eq_zero_of_le (hn.trans lt) power_eq])
    ·
      obtain rfl : k = l + e := by omega
      simpa only [pow_add, add_nsmul, mul_assoc] using ((hy.pow i).mul (hu.pow l)).mul hx
  rw [map_pow, ← sub_add_cancel (WittVector.teichmuller p _) u, (Commute.all y u).add_pow',
    Finset.sum_mul]
  refine sum fun ⟨i, k⟩ mem ↦ ?_
  rw [smul_mul_assoc, mul_assoc]
  exact (isobaricBelow p n 𝒜 _).nsmul_mem (term (by simpa using mem)) _
end
theorem WittJet.isIsobaricBelow_eval₂ [PartialOrder M] [IsOrderedAddMonoid M]
    (mono : Monotone 𝒜) {ι : Type*} {ω : ι → M} {z : ι → WittVector p A}
    (hz : ∀ i, IsIsobaricBelow 𝒜 n (ω i) (z i)) {f} (hf : f ∈ weightLE (WittVector p K) ω c) :
    IsIsobaricBelow 𝒜 n c (WittJet.valueAt z f) :=
  eval₂_mem_of_mem_weightLE (isobaricBelow p n 𝒜)
    (fun _ _ le _ => (IsIsobaricBelow.mono mono · le)) IsIsobaricBelow.const hz hf
end
end

-- Lib.WittJet.Basic
alias Up0817_funext_iff := funext_iff
section
open MvPolynomial WittVector
noncomputable section
namespace WittJet
variable {ι κ : Type*}
abbrev WittIndex (ι : Type*) (n : ℕ) : Type _ := Σ _ : ι, Fin n
abbrev JetRing (K : Type*) [CommSemiring K] (ι : Type*) (n : ℕ) : Type _ :=
  MvPolynomial (WittIndex ι n) K
def coordWeight {M : Type*} [AddCommMonoid M] (p : ℕ) (n : ℕ) (ω : ι → M) :
    WittIndex ι n → M :=
  fun v => p ^ (v.2 : ℕ) • ω v.1
abbrev totalWeightLE (p : ℕ) (K : Type*) [CommSemiring K] (n : ℕ) (d : ℕ) :
    Submodule K (JetRing K ι n) :=
  weightLE K (coordWeight p n (1 : ι → ℕ)) d
section Weight
variable {p : ℕ} {n : ℕ} {K M M' : Type*} [CommSemiring K] [AddCommMonoid M]
  [AddCommMonoid M'] {P : JetRing K ι n}
theorem weight_coordWeight_map (φ : M →+ M') (ω : ι → M) (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun i => φ (ω i)) α =
      φ (Finsupp.weight (coordWeight p n ω) α) := by
  simp only [Finsupp.weight_apply, map_finsuppSum, coordWeight, map_nsmul]
theorem coordWeight_prod (ω : ι → M) (ω' : ι → M') (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun i => (ω i, ω' i)) α =
      (Finsupp.weight (coordWeight p n ω) α, Finsupp.weight (coordWeight p n ω') α) :=
  Prod.ext (weight_coordWeight_map (.fst M M') _ α).symm
    (weight_coordWeight_map (.snd M M') _ α).symm
theorem weight_coordWeight_add (ω ω' : ι → M) (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun i => ω i + ω' i) α =
      Finsupp.weight (coordWeight p n ω) α + Finsupp.weight (coordWeight p n ω') α := by
  simp [Finsupp.weight_apply, coordWeight]
variable (p) in
abbrev monomialWeight : (WittIndex ι n →₀ ℕ) →+ ℕ := Finsupp.weight (coordWeight p n (1 : ι → ℕ))
theorem weight_coordWeight_const (c : M) (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun _ => c) α = monomialWeight p α • c := by
  simpa using weight_coordWeight_map (p := p) (multiplesHom M c) 1 α
theorem mem_weightLE_const_of_mem_totalWeightLE [PartialOrder M] [IsOrderedAddMonoid M] {k : ℕ}
    {c : M} (hc : 0 ≤ c) (hP : P ∈ totalWeightLE p K n k) :
    P ∈ weightLE K (coordWeight p n fun _ => c) (k • c) :=
  weightLE_le_weightLE_nsmul hc (by simp [coordWeight]) hP
theorem coordWeight_one_ne_zero [NeZero p] (v : WittIndex ι n) :
    coordWeight p n (1 : ι → ℕ) v ≠ 0 := by
  simp [coordWeight, NeZero.ne p]
theorem totalDegree_le_of_mem_totalWeightLE [NeZero p] {d : ℕ} (hP : P ∈ totalWeightLE p K n d) :
    P.totalDegree ≤ d := by
  simpa using mem_weightLE_one_iff_totalDegree_le.1 <| weightLE_le_weightLE_nsmul zero_le_one
    (by simp [Nat.one_le_iff_ne_zero, coordWeight_one_ne_zero]) hP
theorem monomialWeight_pos [NeZero p] {I : WittIndex ι n →₀ ℕ} (hI : I ≠ 0) :
    0 < monomialWeight p I :=
  have ⟨v, hv⟩ := Finsupp.ne_iff.1 hI
  (Nat.pos_of_ne_zero hv).trans_le (Finsupp.le_weight _ (coordWeight_one_ne_zero v) I)
variable (p) in
def multidegree (I : WittIndex ι n →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.weight (coordWeight p n fun l => Finsupp.single l 1) I
theorem weight_multidegree (ω : ι → M) (I : WittIndex ι n →₀ ℕ) :
    Finsupp.weight ω (multidegree p I) = Finsupp.weight (coordWeight p n ω) I := by
  simp only [multidegree, ← weight_coordWeight_map, Finsupp.weight_single, one_smul]
theorem isWeightedHomogeneous_coordWeight {d : ι →₀ ℕ}
    (hP : P.IsWeightedHomogeneous (coordWeight p n (Finsupp.single · 1)) d) (ω : ι → M) :
    P.IsWeightedHomogeneous (coordWeight p n ω) (d.weight ω) := fun I hI ↦ by
  rw [← weight_multidegree, show multidegree p I = d from hP hI]
variable [Fintype ι]
theorem multidegree_apply (I : WittIndex ι n →₀ ℕ) (l : ι) :
    multidegree p I l = ∑ j : Fin n, p ^ (j : ℕ) * I ⟨l, j⟩ := by
  classical
  simp [multidegree, Finsupp.weight_eq_sum, Fintype.sum_sigma, coordWeight, Finsupp.single_apply,
    mul_comm]
theorem weight_eq_sum_multidegree_smul (ω : ι → M) (I : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n ω) I = ∑ l, multidegree p I l • ω l := by
  rw [← weight_multidegree, Finsupp.weight_eq_sum]
variable {e : ℕ} (hP : ∀ α ∈ P.support, ∀ l, multidegree p α l ≤ e)
include hP
theorem mem_weightLE_smul_sum_of_multidegree_le [PartialOrder M] [IsOrderedAddMonoid M] {ω : ι → M}
    (hω : 0 ≤ ω) : P ∈ weightLE K (coordWeight p n ω) (e • ∑ l, ω l) :=
  mem_weightLE.2 fun α hα ↦ by
    rw [weight_eq_sum_multidegree_smul, Finset.smul_sum]
    exact Finset.sum_le_sum fun l _ ↦ nsmul_le_nsmul_left (hω l) (hP α hα l)
theorem mem_totalWeightLE_of_multidegree_le : P ∈ totalWeightLE p K n (Fintype.card ι * e) := by
  simpa [mul_comm] using mem_weightLE_smul_sum_of_multidegree_le hP (ω := (1 : ι → ℕ)) bot_le
end Weight
variable (p : ℕ) (K : Type*) [CommRing K] (n : ℕ)
def genericWittPoint : ι → WittVector p (JetRing K ι n) := fun l =>
  WittVector.mk p fun j => if h : j < n then X ⟨l, j, h⟩ else 0
variable {p} in
def eval {S : Type*} [CommRing S] [Algebra K S] (z : ι → WittVector p S) :
    JetRing K ι n →ₐ[K] S :=
  aeval fun v => (z v.1).coeff v.2
variable {p K n} {S S' : Type*} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
theorem coeff_genericWittPoint (v : WittIndex ι n) :
    (genericWittPoint p K n v.1).coeff v.2 = X v := by
  simp [genericWittPoint]
@[simp]
theorem eval_X (z : ι → WittVector p S) (v : WittIndex ι n) :
    eval K n z (X v) = (z v.1).coeff v.2 :=
  aeval_X _ v
theorem eval_genericWittPoint (F : JetRing K ι n) :
    eval K n (genericWittPoint p S n) F = map (algebraMap K S) F := by
  simp only [eval, coeff_genericWittPoint, map_eq_eval₂Hom_C_comp]
  rfl
section Isobaric
variable {M : Type*} [AddCommMonoid M] {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜]
  {ω : ι → M} {z : ι → WittVector p S} {P : JetRing K ι n} {c : M}
theorem isIsobaricBelow_genericWittPoint {ℬ : M → Submodule K (JetRing S ι n)} {l : ι}
    (h : ∀ j : Fin n, X ⟨l, j⟩ ∈ ℬ (p ^ (j : ℕ) • c)) :
    IsIsobaricBelow ℬ n c (genericWittPoint p S n l) :=
  fun j hj ↦ by simpa [genericWittPoint, hj] using h ⟨j, hj⟩
variable [PartialOrder M]
theorem eval_mem_of_isIsobaricBelow (mono : Monotone 𝒜)
    (hz : ∀ l, IsIsobaricBelow 𝒜 n (ω l) (z l))
    (hP : P ∈ weightLE K (coordWeight p n ω) c) :
    eval K n z P ∈ 𝒜 c :=
  aeval_mem_of_mem_weightLE 𝒜 mono (fun v : WittIndex ι n => hz v.1 v.2 v.2.isLt) hP
variable [IsOrderedAddMonoid M]
theorem eval_mem_nsmul_of_mem_totalWeightLE (mono : Monotone 𝒜) (hc : 0 ≤ c)
    (hz : ∀ l, IsIsobaricBelow 𝒜 n c (z l)) {k : ℕ}
    (hP : P ∈ totalWeightLE p K n k) : eval K n z P ∈ 𝒜 (k • c) :=
  eval_mem_of_isIsobaricBelow mono hz (mem_weightLE_const_of_mem_totalWeightLE hc hP)
end Isobaric
variable [Fact p.Prime]
theorem eval_zero (F : JetRing K ι n) :
    eval K n (0 : ι → WittVector p K) F = MvPolynomial.constantCoeff F := by
  simp [eval]
theorem exists_eval_eq (f : JetRing K ι n →ₐ[K] S) : ∃ z : ι → WittVector p S, eval K n z = f :=
  ⟨map f.toRingHom ∘ genericWittPoint p K n, by ext; simp [coeff_genericWittPoint]⟩
theorem eval_injective {K : Type*} [Field K] [Infinite K] :
    Function.Injective fun (P : JetRing K ι n) (ξ : ι → WittVector p K) => eval K n ξ P := by
  refine fun P Q h => MvPolynomial.funext fun a => ?_
  obtain ⟨ξ, hξ⟩ := exists_eval_eq (p := p) (K := K) (aeval a)
  simpa [hξ] using congrFun h ξ
theorem exists_eval_ne_zero {K : Type*} [Field K] [Infinite K] {P : JetRing K ι n} (ne : P ≠ 0) :
    ∃ ξ : ι → WittVector p K, eval K n ξ P ≠ 0 := by
  simpa [Up0817_funext_iff] using (eval_injective (p := p)).ne ne
theorem eval_eq_of_truncate_eq {z z' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l)) :
    eval K n z = eval K n z' := by
  ext ⟨l, j⟩
  simpa using congrArg (TruncatedWittVector.coeff j) (h l)
theorem apply_eval_of_truncate_eq (f : S →ₐ[K] S') {z : ι → WittVector p S}
    {z' : ι → WittVector p S'}
    (h : ∀ l, truncate n (WittVector.map (f : S →+* S') (z l)) = truncate n (z' l))
    (F : JetRing K ι n) : f (eval K n z F) = eval K n z' F :=
  eval_eq_of_truncate_eq (K := K) h ▸ comp_aeval_apply ..
end WittJet
end
end

-- Lib.WittJet.Pullback
section
open MvPolynomial WittVector
noncomputable section
namespace WittJet
variable {ι κ : Type*} {p : ℕ} [Fact p.Prime] {K S T : Type*} [CommRing K] [CommRing S]
  [CommRing T] [Algebra K S]
def pullback (n : ℕ) (Ξ : κ → MvPolynomial ι (WittVector p S)) :
    JetRing K κ n →ₐ[K] JetRing S ι n :=
  eval K n fun c => valueAt (genericWittPoint p S n) (Ξ c)
variable {n : ℕ} {Ξ : κ → MvPolynomial ι (WittVector p S)}
section Eval
variable [Algebra S T] [Algebra K T] [IsScalarTower K S T]
theorem map_valueAt (w : ι → WittVector p S) (q) :
    (valueAt (K := K) w q).map (algebraMap S T) = valueAt (WittVector.map (algebraMap S T) ∘ w) q :=
  (eval₂_comp_left ..).trans <| congrArg (eval₂ · _ q) <| by
    ext a j
    simp [← IsScalarTower.algebraMap_apply]
theorem eval_pullback (z : ι → WittVector p T) (P : JetRing K κ n) :
    eval S n z (pullback n Ξ P) = eval K n (fun c => valueAt z (Ξ c)) P := by
  refine apply_eval_of_truncate_eq ((eval S n z).restrictScalars K) (fun c => ?_) P
  simp only [eval₂_comp_left]
  congr 1
  · ext a j
    simp
  · ext l j
    simp [genericWittPoint]
end Eval
section Weight
variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {ω : ι → M}
  {ω' : κ → M} {c : M} {P : JetRing K κ n}
theorem pullback_mem_weightLE (hΞ : ∀ c, Ξ c ∈ weightLE _ ω (ω' c))
    (hP : P ∈ weightLE K (coordWeight p n ω') c) :
    pullback n Ξ P ∈ weightLE S (coordWeight p n ω) c := by
  let 𝒜 := weightLE S (coordWeight p n ω)
  have mono : Monotone 𝒜 := weightLE_mono
  have value (i) : (valueAt (genericWittPoint p S n) (Ξ i)).IsIsobaricBelow 𝒜 n (ω' i) :=
    isIsobaricBelow_eval₂ mono (fun l ↦ isIsobaricBelow_genericWittPoint fun j ↦
      X_mem_weightLE (w := coordWeight p n ω) ⟨l, j⟩) (hΞ i)
  have const (a : K) : C (algebraMap K S a) ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 _
  exact eval₂_mem_of_mem_weightLE 𝒜 mono const (fun v ↦ value v.1 v.2 v.2.isLt) hP
theorem pullback_mem_totalWeightLE {k d : ℕ} (hΞ : ∀ c, (Ξ c).totalDegree ≤ k)
    (hP : P ∈ totalWeightLE p K n d) : pullback n Ξ P ∈ totalWeightLE p S n (d * k) :=
  pullback_mem_weightLE (fun c ↦ mem_weightLE_one_iff_totalDegree_le.2 (hΞ c))
    (mem_weightLE_const_of_mem_totalWeightLE k.zero_le hP)
theorem multidegree_pullback_le [Fintype κ] {d : ℕ}
    (hP : ∀ α ∈ P.support, ∀ c, multidegree p α c ≤ d)
    {α} (hα : α ∈ (pullback n Ξ P).support) (j : ι) :
    multidegree p α j ≤ d * ∑ c, (Ξ c).degreeOf j := by
  classical
  have degree_le (c) : Ξ c ∈ weightLE _ (Pi.single j 1) ((Ξ c).degreeOf j) :=
    mem_weightLE.2 fun γ hγ ↦ by grw [Finsupp.weight_single_one_apply, monomial_le_degreeOf j hγ]
  rw [← Finsupp.weight_single_one_apply, weight_multidegree]
  exact pullback_mem_weightLE degree_le (mem_weightLE_smul_sum_of_multidegree_le hP bot_le) hα
theorem pullback_mem_weightGE (hΞ : ∀ c, Ξ c ∈ weightGE _ ω (ω' c))
    (hP : P ∈ weightGE K (coordWeight p n ω') c) :
    pullback n Ξ P ∈ weightGE S (coordWeight p n ω) c :=
  pullback_mem_weightLE (M := Mᵒᵈ) hΞ hP
end Weight
end WittJet
end
end

-- Lib.WittJet.Hasse
section
open MvPolynomial Finsupp
noncomputable section
namespace WittJet
variable {ι : Type*} (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K] (n : ℕ)
variable {p K} in
def translate {S : Type*} [CommRing S] [Algebra K S] (y : ι → WittVector p S) :
    JetRing K ι n →ₐ[K] JetRing S ι n :=
  pullback n fun l => C (y l) + X l
variable {n} in
def hasseDeriv (I : WittIndex ι n →₀ ℕ) : Module.End K (JetRing K ι n) :=
  (lcoeff (JetRing K ι n) I).restrictScalars K ∘ₗ
    (translate n (genericWittPoint p K n)).toLinearMap
variable {p K n} {S : Type*} [CommRing S] [Algebra K S] {F G : JetRing K ι n}
  {I J a : WittIndex ι n →₀ ℕ}
theorem hasseDeriv_eq_coeff_taylor (I : WittIndex ι n →₀ ℕ) (F : JetRing K ι n) :
    hasseDeriv p K I F = (translate n (genericWittPoint p K n) F).coeff I := rfl
section Translate
theorem translate_eq_eval (y : ι → WittVector p S) : translate n y =
    eval K n fun l => WittVector.map C (y l) + genericWittPoint p S n l := by
  simp [translate, pullback]
theorem eval_translate {S' : Type*} [CommRing S'] [Algebra K S'] [Algebra S S']
    [IsScalarTower K S S']
    (z : ι → WittVector p S') (y : ι → WittVector p S) (F : JetRing K ι n) :
    eval S n z (translate n y F) =
      eval K n (fun l => WittVector.map (algebraMap S S') (y l) + z l) F := by
  simp [translate, eval_pullback]
theorem eval_translate_eq_eval_add (z y : ι → WittVector p S) (F : JetRing K ι n) :
    eval S n z (translate n y F) = eval K n (y + z) F := by
  simp [eval_translate, WittVector.map_id, Pi.add_def]
@[simp] theorem translate_zero (F : JetRing K ι n) :
    translate n (0 : ι → WittVector p K) F = F := by
  simp [translate_eq_eval, eval_genericWittPoint, map_id]
theorem translate_translate (y y' : ι → WittVector p K) (F : JetRing K ι n) :
    translate n y (translate n y' F) = translate n (y + y') F := by
  simp [translate_eq_eval y, eval_translate, translate_eq_eval (y + y'), add_left_comm, add_assoc]
theorem coeff_translate (y : ι → WittVector p S) (I : WittIndex ι n →₀ ℕ) (F : JetRing K ι n) :
    (translate n y F).coeff I = eval K n y (hasseDeriv p K I F) := by
  have specialize :
      mapAlgHom (eval K n y) (translate n (genericWittPoint p K n) F) = translate n y F := by
    rw [translate_eq_eval, translate_eq_eval]
    refine apply_eval_of_truncate_eq _ (fun l => ?_) F
    simp only [map_add]
    congr 1 <;> ext j <;> simp [genericWittPoint]
  rw [← specialize, mapAlgHom_apply, coeff_map]
  rfl
theorem translate_hasseDeriv (y : ι → WittVector p S) (I : WittIndex ι n →₀ ℕ) (F : JetRing K ι n) :
    translate n y (hasseDeriv p K I F) = hasseDeriv p S I (translate n y F) := by
  conv_lhs => rw [translate_eq_eval, ← coeff_translate, translate_eq_eval]
  conv_rhs => rw [hasseDeriv_eq_coeff_taylor, translate_eq_eval (genericWittPoint p S n),
    eval_translate]
  simp only [map_add, add_assoc]
  rfl
theorem translate_mem_weightLE {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {ω : ι → M} {c : M} (hω : 0 ≤ ω) (y : ι → WittVector p S)
    (hF : F ∈ weightLE K (coordWeight p n ω) c) :
    translate n y F ∈ weightLE S (coordWeight p n ω) c :=
  pullback_mem_weightLE
    (fun l ↦ add_mem (weightLE_mono (hω l) (monomial_mem_weightLE 0 _)) (X_mem_weightLE l)) hF
end Translate
section Rules
@[simp]
theorem hasseDeriv_zero (F : JetRing K ι n) : hasseDeriv p K 0 F = F := by
  rw [hasseDeriv_eq_coeff_taylor, ← constantCoeff_eq, ← eval_zero (p := p)]
  simp [eval_translate, eval_genericWittPoint, map_id, WittVector.map_id]
theorem translate_sub_mem {N : Submodule K (JetRing K ι n)} (y : ι → WittVector p K)
    (mem : ∀ I ≠ 0, hasseDeriv p K I F ∈ N) : translate n y F - F ∈ N := by
  let G := translate n (genericWittPoint p K n) F - C F
  have coeff_mem (I) : G.coeff I ∈ N := by
    obtain rfl | ne := eq_or_ne I 0
    · simp [G, ← hasseDeriv_eq_coeff_taylor]
    · simpa [G, coeff_C_of_ne_zero ne] using! mem I ne
  have taylor := calc translate n y F - F
    _ = eval _ n (WittVector.map C ∘ y) G := by
      simp [G, eval_translate_eq_eval_add, translate_eq_eval y, Pi.add_def, add_comm]
    _ = ∑ I ∈ G.support, (∏ v ∈ I.support, (y v.1).coeff v.2 ^ I v) • G.coeff I := by
      simp [eval, eval_eq, smul_eq_C_mul, mul_comm]
  exact taylor ▸ sum_mem fun I _ ↦ N.smul_mem _ (coeff_mem I)
theorem hasseDeriv_mul_of_forall_eq_zero (F : JetRing K ι n) {H : JetRing K ι n}
    (zero : ∀ J ≤ I, J ≠ 0 → hasseDeriv p K J H = 0) :
    hasseDeriv p K I (F * H) = hasseDeriv p K I F * H := by
  classical
  rw [hasseDeriv_eq_coeff_taylor, map_mul, coeff_mul, Finset.sum_eq_single_of_mem (I, 0) (by simp)]
  · simp only [← hasseDeriv_eq_coeff_taylor, hasseDeriv_zero]
  · rintro ⟨L, J⟩ mem ne
    obtain rfl : L + J = I := by simpa using mem
    exact mul_eq_zero_of_right _ (zero J le_add_self (by rintro rfl; simp at ne))
theorem hasseDeriv_mul_pow_char_pow_of_lt [CharP K p] {m : ℕ} (hI : ∀ v, I v < p ^ m)
    (F H : JetRing K ι n) :
    hasseDeriv p K I (F * H ^ p ^ m) = hasseDeriv p K I F * H ^ p ^ m := by
  refine hasseDeriv_mul_of_forall_eq_zero F fun J le ne ↦ ?_
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 ne
  have not_dvd : ¬p ^ m ∣ J v :=
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hv) ((le v).trans_lt (hI v))
  rw [hasseDeriv_eq_coeff_taylor, map_pow, ← map_iterateFrobenius_expand, coeff_map,
    coeff_expand_of_not_dvd _ not_dvd, map_zero]
end Rules
section Support
variable {S : Set (WittIndex ι n)}
theorem eval_add_mem_of_mem_supported {T : Type*} [CommRing T] [Algebra K T] {A : Subalgebra K T}
    (hS : IsLowerSet S) (hF : F ∈ supported K S) {x z : ι → WittVector p T}
    (hx : ∀ v ∈ S, (x v.1).coeff v.2 ∈ A) (hz : ∀ v ∈ S, (z v.1).coeff v.2 ∈ A) :
    eval K n (fun l ↦ x l + z l) F ∈ A := by
  refine Algebra.adjoin_le (S := A.comap (eval K n fun l ↦ x l + z l)) ?_ hF
  rintro _ ⟨⟨l, j⟩, hj, rfl⟩
  have mem {x : ι → WittVector p T} (hx : ∀ v ∈ S, (x v.1).coeff v.2 ∈ A) :
      x l ∈ WittVector.coeffSubring p (j + 1) A.toSubring :=
    WittVector.mem_coeffSubring.2 fun i hi ↦
      hx ⟨l, i, hi.trans_le j.2⟩ (hS (Sigma.mk_le_mk_iff.2 (Nat.le_of_lt_succ hi)) hj)
  simpa using WittVector.mem_coeffSubring.1 (add_mem (mem hx) (mem hz)) j j.val.lt_succ_self
theorem translate_mem_supported {T : Type*} [CommRing T] [Algebra K T] (hS : IsLowerSet S)
    (hF : F ∈ supported K S) (y : ι → WittVector p T) : translate n y F ∈ supported T S := by
  rw [translate_eq_eval]
  exact eval_add_mem_of_mem_supported (A := (supported T S).restrictScalars K) hS hF
    (fun v _ ↦ (supported T S).algebraMap_mem _)
    fun v hv ↦ Algebra.subset_adjoin ⟨v, hv, (coeff_genericWittPoint v).symm⟩
theorem hasseDeriv_mem_supported (hS : IsLowerSet S) (hF : F ∈ supported K S)
    (I : WittIndex ι n →₀ ℕ) : hasseDeriv p K I F ∈ supported K S := by
  obtain ⟨G, hG⟩ :
      translate n (genericWittPoint p K n) F ∈ (mapAlgHom (supported K S).val).range := by
    rw [translate_eq_eval]
    refine eval_add_mem_of_mem_supported (T := JetRing (JetRing K ι n) ι n) hS hF
      (fun v hv => ?_) fun v _ => ?_
    · exact ⟨C ⟨X v, Algebra.subset_adjoin ⟨v, hv, rfl⟩⟩, by simp [coeff_genericWittPoint]⟩
    · exact ⟨X v, by simp [coeff_genericWittPoint]⟩
  simp [hasseDeriv_eq_coeff_taylor, ← hG, coeff_map]
theorem hasseDeriv_mul_of_mem_supported (hS : IsLowerSet S) (hG : G ∈ supported K S)
    (hI : ∀ v ∈ S, I v = 0) (F : JetRing K ι n) :
    hasseDeriv p K I (G * F) = G * hasseDeriv p K I F := by
  rw [mul_comm, mul_comm G]
  refine hasseDeriv_mul_of_forall_eq_zero F fun J le ne ↦ by_contra fun hJ ↦ ?_
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 ne
  have v_mem : v ∈ S := MvPolynomial.mem_supported.1 (translate_mem_supported hS hG _)
    (support_subset_vars_of_mem_support (MvPolynomial.mem_support_iff.2 hJ) (by simpa using hv))
  exact hv (by simpa [hI v v_mem] using le v)
end Support
end WittJet
end
end

-- Lib.WittJet.Normalized
section
open MvPolynomial
noncomputable section
namespace WittJet
variable {ι : Type*} (p : ℕ) (K : Type*) [CommRing K] (n : ℕ)
variable {n} in
abbrev normalizedWeight (ω : ι → ℝ) : WittIndex ι n → ℝ :=
  coordWeight p n (ω / (p : ι → ℝ) ^ (n - 1))
variable {n} in
theorem weight_normalizedWeight (a : WittIndex ι n →₀ ℕ) :
    a.weight (normalizedWeight p 1) = monomialWeight p a / p ^ (n - 1) :=
  (weight_coordWeight_const (1 / p ^ (n - 1) : ℝ) a).trans (by ring)
theorem weightLE_normalizedWeight_one [NeZero p] (k : ℕ) :
    weightLE K (normalizedWeight p (1 : ι → ℝ)) k = totalWeightLE p K n (k * p ^ (n - 1)) := by
  ext F
  have pos : (0 : ℝ) < p ^ (n - 1) := mod_cast Nat.pos_of_neZero _
  simp_rw [mem_weightLE, weight_normalizedWeight, div_le_iff₀ pos]
  norm_cast
variable {p K n} {ω : ι → ℝ} {c : ℝ}
theorem translate_mem_weightLE_normalizedWeight [Fact p.Prime] (hω : 0 ≤ ω) (y : ι → WittVector p K)
    {F : JetRing K ι n} (hF : F ∈ weightLE K (normalizedWeight p ω) c) :
    translate n y F ∈ weightLE K (normalizedWeight p ω) c :=
  translate_mem_weightLE (fun l => div_nonneg (hω l) (by simp)) y hF
theorem pow_prime_pow_mem_graded [NeZero p] {S : Type*} [CommRing S] [Algebra K S]
    {𝒜 : ℝ → Submodule K S} [SetLike.GradedMonoid 𝒜] {y : S} {n j : ℕ} (hj : j < n)
    (hy : y ∈ 𝒜 (p ^ j • (c / p ^ (n - 1)))) :
    y ^ p ^ (n - 1 - j) ∈ 𝒜 c := by
  have power := SetLike.pow_mem_graded (p ^ (n - 1 - j)) hy
  rw [smul_smul, pow_sub_mul_pow p (Nat.le_sub_one_of_lt hj)] at power
  simpa [mul_div_cancel₀, NeZero.ne p] using power
end WittJet
end
end

-- Lib.WittJet.Order
alias Up0824_funext := funext
section
open MvPolynomial
open WittVector (ofPadicInt)
noncomputable section
namespace MvPolynomial
variable {κ R : Type*} [CommRing R] {c : ℝ}
theorem mem_weightGE_zero {w : κ → ℝ} (hw : 0 ≤ w) (f : MvPolynomial κ R) : f ∈ weightGE R w 0 :=
  mem_weightGE.2 fun _ _ ↦ Finset.sum_nonneg fun v _ ↦ nsmul_nonneg (hw v) _
theorem eval₂_sub_eval₂_mem {A τ : Type*} [CommRing A] [SetLike τ A] [AddSubmonoidClass τ A]
    {𝒜 : ℝ → τ} [SetLike.GradedMonoid 𝒜] (top : ∀ a, a ∈ 𝒜 0) (φ : R →+* A)
    {x y : κ → A} (congruent : ∀ l, x l - y l ∈ 𝒜 c) (f) : eval₂ φ x f - eval₂ φ y f ∈ 𝒜 c := by
  let I : Ideal A :=
    ⟨.ofClass (𝒜 c), fun a _ mem ↦ by simpa using! SetLike.mul_mem_graded (top a) mem⟩
  refine (Ideal.Quotient.eq (I := I)).1 ?_
  rw [eval₂_comp_left, eval₂_comp_left]
  exact (have eqStep1 := Up0824_funext fun l ↦ Ideal.Quotient.eq.2 (congruent l); congr(eval₂ _ ($eqStep1) f))
end MvPolynomial
namespace WittJet
variable {ι κ : Type*} {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] {n : ℕ}
  (y : ι → WittVector p K) (w : WittIndex ι n → ℝ) {θ θ' : ℝ}
def vanishingOrderGE (θ : ℝ) : Submodule K (JetRing K ι n) :=
  (weightGE K w θ).comap (translate n y).toLinearMap
instance : SetLike.GradedMonoid (vanishingOrderGE y w) where
  one_mem := by simpa [vanishingOrderGE] using SetLike.one_mem_graded _
  mul_mem θ θ' F G hF hG := by
    simpa [vanishingOrderGE] using SetLike.mul_mem_graded (A := weightGE K w) hF hG
variable {y w}
theorem mem_vanishingOrderGE {F} :
    F ∈ vanishingOrderGE y w θ ↔ translate n y F ∈ weightGE K w θ := Iff.rfl
theorem vanishingOrderGE_anti (h : θ ≤ θ') : vanishingOrderGE y w θ' ≤ vanishingOrderGE y w θ :=
  Submodule.comap_mono (weightLE_mono (M := ℝᵒᵈ) h)
theorem mem_vanishingOrderGE_origin_iff {w' : WittIndex ι n → ℝ} (neg : w' = -w) {F} :
    F ∈ vanishingOrderGE (0 : ι → WittVector p K) w' (-θ) ↔ F ∈ weightLE K w θ := by
  simp [neg, mem_vanishingOrderGE, mem_weightGE, mem_weightLE, Finsupp.weight_apply]
theorem mem_vanishingOrderGE_zero (hw : 0 ≤ w) {F} : F ∈ vanishingOrderGE y w 0 :=
  mem_weightGE_zero hw _
variable (y w) in
theorem coeff_sub_mem_vanishingOrderGE (v : WittIndex ι n) :
    (genericWittPoint p K n v.1 - (y v.1).map C).coeff v.2 ∈ vanishingOrderGE y w (w v) := by
  have eq : (genericWittPoint p K n v.1 - (y v.1).map C).coeff v.2 =
      translate n (-y) (X v : JetRing K ι n) := by
    simp [translate, pullback, sub_eq_neg_add]
  rw [mem_vanishingOrderGE, eq, translate_translate, add_neg_cancel, translate_zero]
  exact X_mem_weightGE v
theorem pullback_mem_vanishingOrderGE {Φ : κ → MvPolynomial ι (WittVector p K)} {F : JetRing K _ n}
    (hF : F ∈ vanishingOrderGE (fun c ↦ (Φ c).eval y) (normalizedWeight p 1) θ) :
    pullback n Φ F ∈ vanishingOrderGE y (normalizedWeight p 1) θ := by
  let t : ℝ := 1 / p ^ (n - 1)
  let Ψ (c) := eval₂ C (fun l ↦ C (y l) + X l) (Φ c) - C ((Φ c).eval y)
  have order (c) : Ψ c ∈ weightGE _ (fun _ ↦ t) t := by
    unfold Ψ
    rw [eval₂_comp]
    exact eval₂_sub_eval₂_mem (mem_weightGE_zero fun _ ↦ by positivity) _
      (fun l ↦ by simpa using X_mem_weightGE l) _
  have expansion : translate n y (pullback n Φ F) =
      pullback n Ψ (translate n (fun c ↦ (Φ c).eval y) F) := by
    rw [translate_eq_eval, eval_pullback, pullback, eval_translate]
    simp [Ψ, valueAt, ← eval₂_assoc]
  rw [mem_vanishingOrderGE, expansion]
  exact pullback_mem_weightGE order hF
variable (K n) in
def padicEval [CharP K p] (z : ι → ℤ_[p]) : JetRing K ι n →ₐ[K] K := eval K n (ofPadicInt p K ∘ z)
end WittJet
end
end

-- Lib.WittJet.PolynomialMap
section
open MvPolynomial
noncomputable section
theorem MvPolynomial.map_eq_sum {σ S V : Type*} [CommSemiring S] [AddCommMonoid V] [Module S V]
    (f : MvPolynomial σ S →ₗ[S] V) (P : MvPolynomial σ S) :
    f P = ∑ I ∈ P.support, P.coeff I • f (monomial I 1) := by
  simp only [← map_smul, ← map_sum, smul_eq_mul, mul_one, support_sum_monomial_coeff]
namespace WittJet
variable {ι : Type*} {p : ℕ} {K : Type*} [Field K] {n : ℕ} {V V' : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  {A : (WittIndex ι n →₀ ℕ) → Submodule K V} {f : (ι → WittVector p K) → V}
  {u : (WittIndex ι n →₀ ℕ) →₀ V} {C : Submodule K V}
variable (p K) in
def polynomialMap : ((WittIndex ι n →₀ ℕ) →₀ V) →ₗ[K] (ι → WittVector p K) → V :=
  Finsupp.lsum K fun I => .pi fun ξ => eval K n ξ (monomial I 1) • .id
theorem polynomialMap_apply (ξ) :
    polynomialMap p K u ξ = ∑ I ∈ u.support, eval K n ξ (monomial I 1) • u I := by
  simp [polynomialMap, Finsupp.sum]
variable (p A) in
def polynomialMaps : Submodule K ((ι → WittVector p K) → V) :=
  (Finsupp.submodule A).map (polynomialMap p K)
theorem monomial_mem_polynomialMaps {I a} (mem : a ∈ A I) :
    (eval K n · (monomial I 1) • a) ∈ polynomialMaps p A :=
  ⟨.single I a, (Finsupp.comap_lsingle_submodule A I).ge mem, by ext; simp [polynomialMap]⟩
theorem const_mem_polynomialMaps [Fact p.Prime] (hf : f ∈ polynomialMaps p A) :
    (fun _ => f 0) ∈ polynomialMaps p A := by
  classical
  obtain ⟨u, hu, rfl⟩ := hf
  have value : polynomialMap p K u 0 = u 0 := by
    simp [polynomialMap_apply, eval_zero, constantCoeff_monomial, ite_eq_right_iff.2 Eq.symm]
  simpa [value] using monomial_mem_polynomialMaps (p := p) (hu 0)
theorem mul_mem_polynomialMaps {𝒜 : Type*} [Ring 𝒜] [Algebra K 𝒜]
    {A A' A'' : (WittIndex ι n →₀ ℕ) → Submodule K 𝒜} {f g} (hf : f ∈ polynomialMaps p A)
    (hg : g ∈ polynomialMaps p A') (mem : ∀ {a b I J}, a ∈ A I → b ∈ A' J → a * b ∈ A'' (I + J)) :
    f * g ∈ polynomialMaps p A'' := by
  obtain ⟨⟨u, hu, rfl⟩, u', hu', rfl⟩ := And.intro hf hg
  have expand : polynomialMap p K u * polynomialMap p K u' =
      ∑ I ∈ u.support, ∑ J ∈ u'.support, (eval K n · (monomial (I + J) 1) • (u I * u' J)) := by
    ext1
    simp [polynomialMap_apply, Finset.sum_mul_sum, smul_smul, ← map_mul, add_comm]
  rw [expand]
  exact sum_mem fun I _ => sum_mem fun J _ => monomial_mem_polynomialMaps (mem (hu I) (hu' J))
theorem map_polynomialMap {σ : Type*} [Fintype σ] [DecidableEq σ] (μ : (σ → V) →ₘₗ[K] V')
    (u : σ → (WittIndex ι n →₀ ℕ) →₀ V) (ξ : σ → ι → WittVector p K) :
    μ (fun i => polynomialMap p K (u i) (ξ i)) = ∑ I ∈ Fintype.piFinset (u · |>.support),
      (∏ i, eval K n (ξ i) (monomial (I i) 1)) • μ fun i => u i (I i) := by
  simp [polynomialMap_apply, μ.map_sum_finset, μ.map_smul_univ]
theorem add_mem_polynomialMaps [Fact p.Prime] (hf : f ∈ polynomialMaps p A) (w) {A'}
    (le : ∀ I, ∀ J ∈ (translate n w (monomial I (1 : K))).support, A I ≤ A' J) :
    (f <| w + ·) ∈ polynomialMaps p A' := by
  obtain ⟨u, hu, rfl⟩ := hf
  let P (I) := translate n w (monomial I (1 : K))
  have expand : (polynomialMap p K u <| w + ·) = ∑ I ∈ u.support, ∑ J ∈ (P I).support,
      (eval K n · (monomial J 1) • (P I).coeff J • u I) := by
    ext ξ
    have value (Q) : eval K n ξ Q = ∑ J ∈ Q.support, Q.coeff J • eval K n ξ (monomial J 1) :=
      map_eq_sum (eval K n ξ).toLinearMap Q
    simp [polynomialMap_apply, ← eval_translate_eq_eval_add, value (P _), P, Finset.sum_smul,
      smul_smul, mul_comm]
  rw [expand]
  exact sum_mem fun I _ => sum_mem fun J hJ =>
    monomial_mem_polynomialMaps ((A' J).smul_mem _ (le I J hJ (hu I)))
theorem coeff_mem_of_forall_polynomialMap_mem [Infinite K] [Fact p.Prime] {g : JetRing K ι n}
    (hg : g ≠ 0) (mem : ∀ ε, eval K n ε g ≠ 0 → polynomialMap p K u ε ∈ C) (I) : u I ∈ C := by
  classical
  by_contra notMem
  obtain ⟨φ, φ_ne, le_ker⟩ := Submodule.exists_le_ker_of_notMem notMem
  let F : JetRing K ι n := ∑ J ∈ u.support, monomial J (φ (u J))
  have F_value (ε) : eval K n ε F = φ (polynomialMap p K u ε) := by
    simp [F, polynomialMap_apply, eval, eval_monomial, mul_comm]
  have F_coeff : F.coeff I = φ (u I) := by simp +contextual [F]
  have F_ne : F ≠ 0 := ne_zero_iff.2 ⟨I, F_coeff ▸ φ_ne⟩
  obtain ⟨ε, value_ne, generic⟩ : ∃ ε, φ (polynomialMap p K u ε) ≠ 0 ∧ eval K n ε g ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff, F_value] using
      exists_eval_ne_zero (p := p) (mul_ne_zero F_ne hg)
  exact value_ne (le_ker (mem ε generic))
theorem exists_ne_zero_forall_eval_ne_zero_iff [Fact p.Prime] [Fintype ι]
    (w : ι → WittVector p K) : ∃ g : JetRing K ι n, g ≠ 0 ∧ ∀ ε : ι → WittVector p K,
      eval K n ε g ≠ 0 ↔ ∀ v : WittIndex ι n, ((w + ε) v.1).coeff v.2 ≠ 0 := by
  let g := translate n w (∏ v, X v : JetRing K ι n)
  have value (ε : ι → WittVector p K) :
      eval K n ε g ≠ 0 ↔ ∀ v : WittIndex ι n, ((w + ε) v.1).coeff v.2 ≠ 0 := by
    simp [g, eval_translate_eq_eval_add, Finset.prod_eq_zero_iff, Sigma.forall]
  have at_ones : eval K n (.mk p 1 - w ·) g ≠ 0 := by simp [value]
  exact ⟨g, ne_zero_of_map at_ones, value⟩
end WittJet
end
end

-- Lib.Polynomial.Homogeneous.FormRing
section
open Submodule SetLike
noncomputable section
open scoped Pointwise in
theorem Submodule.pow_subset_graded {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    (ℬ : ℝ → Submodule K B) [SetLike.GradedMonoid ℬ] {s : Set B} {e} (hs : s ⊆ ℬ e) (m : ℕ) :
    s ^ m ⊆ ℬ (m • e) :=
  (Set.pow_subset_pow_left hs).trans ((pow_subset_pow _).trans (graded_pow_le ℬ e m))
namespace GradedAlgebra
variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
  (𝒜 : ℝ → Submodule K B) [GradedAlgebra 𝒜] {C C' : Submodule K B} {f : B} {d e : ℝ}
def coreIdeal (d : ℝ) (C : Submodule K B) : Ideal B where
  carrier := {f | ∀ g, proj 𝒜 d (g * f) ∈ C}; add_mem' hf hf' g := by simpa only [mul_add, map_add] using add_mem (hf g) (hf' g)
  zero_mem' g := by simp
  smul_mem' a f hf g := by simpa only [smul_eq_mul, mul_assoc] using hf (g * a)
variable {𝒜}
theorem coreIdeal_inf : coreIdeal 𝒜 d (C ⊓ C') = coreIdeal 𝒜 d C ⊓ coreIdeal 𝒜 d C' :=
  Ideal.ext fun _ ↦ forall_and
theorem mem_of_mem_coreIdeal (form : f ∈ 𝒜 d) (mem : f ∈ coreIdeal 𝒜 d C) : f ∈ C := by
  simpa [DirectSum.decompose_of_mem_same 𝒜 form] using mem 1
theorem coreIdeal_mono (le : 𝒜 d ⊓ C ≤ C') : coreIdeal 𝒜 d C ≤ coreIdeal 𝒜 d C' :=
  fun _ mem g ↦ le ⟨Subtype.prop _, mem g⟩
theorem mem_coreIdeal (form : f ∈ 𝒜 e) (mul_mem : ∀ g ∈ 𝒜 (d - e), g * f ∈ C) :
    f ∈ coreIdeal 𝒜 d C := fun g ↦ by
  rw [← sub_add_cancel d e, proj_apply, DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 form]
  exact mul_mem _ (Subtype.prop _)
theorem mem_coreIdeal_of_mem {ℬ : ℝ → Submodule K B} [SetLike.GradedMonoid ℬ] (top : ∀ g, g ∈ ℬ 0)
    {r} (form : f ∈ 𝒜 e) (mem : f ∈ ℬ r) : f ∈ coreIdeal 𝒜 d (ℬ r) :=
  mem_coreIdeal form fun g _ ↦ by simpa using mul_mem_graded (top g) mem
theorem span_pow_le_coreIdeal {ℬ : ℝ → Submodule K B} [SetLike.GradedMonoid ℬ] (top : ∀ g, g ∈ ℬ 0)
    {s : Set B} (form : s ⊆ 𝒜 e) (mem : s ⊆ ℬ 1) (r : ℕ) : .span s ^ r ≤ coreIdeal 𝒜 d (ℬ r) :=
  (span_pow ..).trans_le <| Ideal.span_le.2 fun _ hf ↦ mem_coreIdeal_of_mem top
    (pow_subset_graded 𝒜 form r hf) (by simpa using pow_subset_graded ℬ mem r hf)
end GradedAlgebra
end
end

-- New.Vojta.AuxiliaryPolynomial.Level
section
open MvPolynomial
noncomputable section
namespace WittVector
variable {p : ℕ} [Fact p.Prime] {K S M : Type*} [CommRing K] [CommRing S] [Algebra K S]
  [AddCommMonoid M] {𝒜 : M → Submodule K S} {n : ℕ} {c c' t : M} {x y : WittVector p S}
variable (𝒜 n c t x) in
def IsIsobaricWithPole : Prop :=
  ∀ j < n, x.coeff j ∈ 𝒜 (p ^ j • (c + j • t))
omit [Fact p.Prime] in
theorem isIsobaricWithPole_two : x.IsIsobaricWithPole 𝒜 2 c t ↔
    x.coeff 0 ∈ 𝒜 c ∧ x.coeff 1 ∈ 𝒜 (p • (c + t)) := by
  simp [IsIsobaricWithPole, Nat.le_one_iff_eq_zero_or_eq_one, -smul_add]
variable [PartialOrder M] [IsOrderedAddMonoid M] (mono : Monotone 𝒜) (ht : 0 ≤ t)
include mono ht
omit [Fact p.Prime] in
theorem IsIsobaricBelow.withPole (hx : x.IsIsobaricBelow 𝒜 n c) : x.IsIsobaricWithPole 𝒜 n c t :=
  fun j hj ↦ hx.mono mono (le_add_of_nonneg_right (nsmul_nonneg ht j)) j hj
theorem IsIsobaricWithPole.add [SetLike.GradedMonoid 𝒜] (hx : x.IsIsobaricWithPole 𝒜 n c t)
    (hy : y.IsIsobaricWithPole 𝒜 n c t) : (x + y).IsIsobaricWithPole 𝒜 n c t := by
  intro j hj
  have isobaric {z : WittVector p S} (hz : z.IsIsobaricWithPole 𝒜 n c t) :
      z.IsIsobaricBelow 𝒜 (j + 1) (c + j • t) :=
    fun a ha ↦ mono (by grw [nsmul_le_nsmul_left ht (Nat.le_of_lt_succ ha)]) (hz a (by omega))
  exact (isobaric hx).add (isobaric hy) j j.lt_succ_self
theorem IsIsobaricWithPole.mul [SetLike.GradedMonoid 𝒜] [CharP S p]
    (hx : x.IsIsobaricWithPole 𝒜 n c t) (hy : y.IsIsobaricWithPole 𝒜 n c' t) :
    (x * y).IsIsobaricWithPole 𝒜 n (c + c') t := by
  induction n generalizing x y c c' t with
  | zero => exact nofun
  | succ n ih =>
  let x' := x.shift 1
  have split : teichmuller p (x.coeff 0) + verschiebung x' = x := by
    ext j
    rw [coeff_add_of_disjoint _ _ _ (by rintro (_ | _) <;> simp [teichmuller_coeff_pos])]
    cases j <;> simp [x', teichmuller_coeff_pos, shift_coeff, add_comm]
  rw [← split, add_mul, ← verschiebung_mul_frobenius]
  refine .add mono ht (fun j hj ↦ ?_) ?_
  ·
    simpa [coeff_teichmuller_mul, add_assoc] using
      SetLike.mul_mem_graded (SetLike.pow_mem_graded (p ^ j) (hx 0 n.succ_pos)) (hy j hj)
  have shifted : x'.IsIsobaricWithPole 𝒜 n (p • (c + t)) (p • t) :=
    fun j hj ↦ mono (le_of_eq (by module)) (hx (1 + j) (by omega))
  have power : (frobenius y).IsIsobaricWithPole 𝒜 n (p • c') (p • t) := fun j hj ↦ by
    rw [coeff_frobenius_charP]
    exact mono (le_of_eq (by module)) (SetLike.pow_mem_graded p (hy j (by omega)))
  rintro (_ | j) hj
  · simp
  · exact mono (le_of_eq (by module)) (ih (nsmul_nonneg ht p) shifted power j (by omega))
end WittVector
namespace WittJet
open WittVector
variable {ι κ : Type*}
def levelWeight (p : ℕ) (n : ℕ) : WittIndex ι n → ℕ := fun v => v.2 * p ^ (v.2 : ℕ)
variable {p : ℕ} {K : Type*} [CommRing K]
theorem eval_mem_of_isIsobaricWithPole {S M : Type*} [CommRing S] [Algebra K S] [AddCommMonoid M]
    [PartialOrder M] {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜) {n : ℕ}
    {c t μ : M} {z : ι → WittVector p S} (hz : ∀ l, (z l).IsIsobaricWithPole 𝒜 n c t)
    {F : JetRing K ι n}
    (hF : ∀ α ∈ F.support, monomialWeight p α • c + α.weight (levelWeight p n) • t ≤ μ) :
    eval K n z F ∈ 𝒜 μ := by
  let w : WittIndex ι n → M := fun ⟨_, j⟩ ↦ p ^ j.val • (c + j.val • t)
  have weight_eq (α : WittIndex ι n →₀ ℕ) :
      α.weight w = monomialWeight p α • c + α.weight (levelWeight p n) • t := by
    simp [w, Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, Finset.sum_add_distrib,
      smul_smul, coordWeight, levelWeight, mul_comm]
  exact aeval_mem_of_mem_weightLE (w := w) 𝒜 mono (fun ⟨l, j⟩ ↦ hz l j j.2)
    (mem_weightLE.2 fun α hα ↦ (weight_eq α).trans_le (hF α hα))
variable [Fact p.Prime] [CharP K p]
theorem pullback_mem_weightLE_levelWeight {n : ℕ}
    (Ξ : κ → MvPolynomial ι (WittVector p K)) {F : JetRing K κ n} {s : ℕ}
    (hF : F ∈ weightLE K (levelWeight p n) s) :
    pullback n Ξ F ∈ weightLE K (levelWeight p n) s := by
  let 𝒜 := weightLE K (levelWeight (ι := ι) p n)
  have mono : Monotone 𝒜 := weightLE_mono
  let x : ι → _ := genericWittPoint p K n
  have generic (l) : (x l).IsIsobaricWithPole 𝒜 n 0 1 := fun j hj ↦ by
    simpa [x, genericWittPoint, hj, levelWeight, mul_comm] using
      X_mem_weightLE (w := levelWeight p n) ⟨l, j, hj⟩
  have value (f) : (eval₂ (WittVector.map C) x f).IsIsobaricWithPole 𝒜 n 0 1 := by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using (IsIsobaricBelow.const a).withPole mono zero_le
    | add f g hf hg => simpa using hf.add mono zero_le hg
    | mul_X f l hf => simpa using hf.mul mono zero_le (generic l)
  exact eval_mem_of_isIsobaricWithPole mono (fun l ↦ value (Ξ l)) fun α hα ↦ by simpa using hF hα
end WittJet
end
end

-- New.Vojta.AuxiliaryPolynomial.Gibbs
section
open Real Function
open ENNReal (ofReal)
open scoped ENNReal
noncomputable section
namespace JetCount
section Law
variable {σ : Type*} [Fintype σ] {ω : σ → ℕ} {β : ℝ}
variable (ω β) in
def gibbsProb (a : σ → ℕ) : ℝ≥0∞ := ∏ v with ω v ≠ 0, geometricProb (ω v * β) (a v)
theorem gibbsProb_eq (a : σ →₀ ℕ) :
    gibbsProb ω β a = gibbsProb ω β 0 * ofReal (exp (-β)) ^ a.weight ω := by
  have ratio_eq (v) : ofReal (exp (-(ω v * β))) = ofReal (exp (-β)) ^ ω v := by
    rw [← ENNReal.ofReal_pow (exp_nonneg _), ← exp_nat_mul, mul_neg]
  have weight_eq : ∑ v with ω v ≠ 0, a v * ω v = a.weight ω := by
    simp +contextual [Finset.sum_filter_of_ne, Finsupp.weight_eq_sum]
  simp only [gibbsProb, geometricProb, ratio_eq, Finset.prod_mul_distrib, ← pow_mul',
    Finset.prod_pow_eq_pow_sum, weight_eq, Pi.zero_apply, pow_zero, mul_one]
theorem tsum_gibbsProb (hω : ∀ v, ω v ≠ 0) (hβ : 0 < β) : ∑' a, gibbsProb ω β a = 1 := by
  have total (v) : ∑' n, geometricProb (ω v * β) n = 1 := by
    simpa using tsum_ite_geometricProb_eq (by positivity [hω v]) 0
  simp [gibbsProb, hω, ENNReal.tsum_pi_prod fun v ↦ geometricProb (ω v * β), total]
end Law
variable (p : ℕ) {m : ℕ} (β : ℝ)
def higherWeight (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ (j + 1 : ℕ) * α j
variable (m) in
def gibbsMean (f : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' α : Fin m → ℕ,
  gibbsProb (fun j : Fin m ↦ (j + 1) * p ^ (j + 1 : ℕ)) β α * f (higherWeight p α)
variable (m) in
def meanDeficit (c : ℕ) : ℝ≥0∞ := gibbsMean p m β fun n ↦ (c - n : ℕ)
variable (m) in
def tailBound (c : ℝ) : ℝ≥0∞ := ofReal (m * exp (-β * c))
variable {p β} {f g : ℕ → ℝ≥0∞}
theorem gibbsMean_zero : gibbsMean p 0 β f = f 0 := by simp [gibbsMean, gibbsProb, higherWeight]
theorem gibbsMean_mono (le : ∀ n, f n ≤ g n) : gibbsMean p m β f ≤ gibbsMean p m β g :=
  tsum_le_tsum fun _ ↦ mul_le_mul_right (le _) _
theorem gibbsMean_add :
    gibbsMean p m β (fun n ↦ f n + g n) = gibbsMean p m β f + gibbsMean p m β g := by
  simp only [gibbsMean, mul_add, tsum_add]
theorem gibbsMean_const_mul (c : ℝ≥0∞) :
    gibbsMean p m β (fun n ↦ c * f n) = c * gibbsMean p m β f := by
  simp only [gibbsMean, mul_left_comm _ c, ENNReal.tsum_mul_left]
theorem two_mul_meanDeficit_le {c c' t : ℕ} (le : 2 * t ≤ c + c') :
    2 * meanDeficit p m β t ≤ meanDeficit p m β c + meanDeficit p m β c' := by
  simp only [meanDeficit, ← gibbsMean_const_mul, ← gibbsMean_add]
  exact gibbsMean_mono fun n ↦ mod_cast by omega
variable [NeZero p] (hβ : 0 < β)
theorem gibbsMean_succ : gibbsMean p (m + 1) β f =
    ∑' a, geometricProb ((m + 1) * (β * p ^ (m + 1))) a *
      gibbsMean p m β fun n ↦ f (n + p ^ (m + 1) * a) := by
  simp only [gibbsMean, ← ENNReal.tsum_mul_left]
  rw [← (Fin.snocEquiv _).tsum_eq, tsum_prod']
  simp [gibbsProb, higherWeight, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, mul_assoc,
    mul_left_comm, mul_comm β, NeZero.ne p]
include hβ
theorem gibbsMean_const (c : ℝ≥0∞) : gibbsMean p m β (fun _ ↦ c) = c := by
  rw [gibbsMean, ENNReal.tsum_mul_right, tsum_gibbsProb (by simp [NeZero.ne p]) hβ, one_mul]
theorem meanDeficit_le_self (c : ℕ) : meanDeficit p m β c ≤ c := by
  unfold meanDeficit
  refine le_trans ?_ (gibbsMean_const (p := p) (m := m) hβ (c : ℝ≥0∞)).le
  exact gibbsMean_mono fun n ↦ by exact_mod_cast Nat.sub_le c n
theorem gibbsMean_succ_le {k A A' : ℝ} (hk : 0 < m + 1 + k)
    (hA' : A * ((m + 1) / (m + 1 + k) * exp (max k 0 * (β * p ^ (m + 1)))) ≤ A')
    (mean_le : ∀ s : ℕ, gibbsMean p m β (f <| · + s) ≤ ofReal (A * exp (-(k * β * s)))) :
    gibbsMean p (m + 1) β f ≤ ofReal A' := by
  set t := β * p ^ (m + 1)
  have t_pos : 0 < t := by positivity [NeZero.pos p]
  calc _ ≤ ofReal A * ∑' a, geometricProb ((m + 1) * t) a * ofReal (exp (-(k * t * a))) := by
        grw [gibbsMean_succ, mean_le]
        simp [t, ENNReal.ofReal_mul' (exp_nonneg _), ← ENNReal.tsum_mul_left, mul_left_comm,
          mul_assoc]
    _ ≤ ofReal A * ofReal ((m + 1) / (m + 1 + k) * exp (max k 0 * t)) := by
        grw [tsum_geometricProb_mul_exp_le (by positivity) (by nlinarith), ← add_mul,
          mul_div_mul_right _ _ t_pos.ne', max_mul_of_nonneg _ _ t_pos.le, zero_mul]
    _ ≤ _ := by grw [← ENNReal.ofReal_mul' (by positivity), hA']
theorem gibbsMean_tail_le_tailBound (hm : 0 < m) (c : ℤ) :
    gibbsMean p m β (fun n ↦ if c ≤ n then 1 else 0) ≤ tailBound m β c := by
  change _ ≤ ofReal (m * exp (-β * c))
  induction m, hm using Nat.le_induction generalizing c with
  | base =>
    have p_pos : (0 : ℝ) < p := mod_cast NeZero.pos p
    have le_iff (a : ℕ) : c ≤ p * a ↔ (c / p : ℝ) ≤ a := by
      rw [div_le_iff₀' p_pos]
      norm_cast
    calc _ = ∑' a : ℕ, if (c / p : ℝ) ≤ a then geometricProb (β * p) a else 0 := by
          simp [gibbsMean_succ, gibbsMean_zero, le_iff]
      _ ≤ ofReal (exp (-(β * p * (c / p)))) := tsum_ite_geometricProb_le (by positivity) _
      _ = _ := by simp [mul_assoc, mul_div_cancel₀ _ p_pos.ne']
  | succ m hm ih =>
    have shifted (s : ℕ) : gibbsMean p m β (fun n ↦ if c ≤ n + s then 1 else 0) ≤
        ofReal (m * exp (-β * c) * exp (β * s)) := by
      simpa [mul_assoc, ← exp_add, mul_sub, neg_add_eq_sub] using ih (c - s)
    have m_pos : (0 : ℝ) < m := mod_cast hm
    exact gibbsMean_succ_le hβ (k := -1) (A := m * exp (-β * c)) (by simpa) (by simp [field])
      (by simpa using shifted)
theorem meanDeficit_le (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) (c : ℕ) :
    meanDeficit p m β c ≤
      ofReal ((k / (m + k) * exp (β * (c + 2 * p ^ m))) ^ k / (exp 1 * k * β)) := by
  let C (m : ℕ) (c : ℝ) := (k / (m + k) * exp (β * (c + 2 * p ^ m))) ^ k / (exp 1 * k * β)
  suffices mean_le : ∀ c : ℝ, gibbsMean p m β (fun n ↦ ofReal (c - n)) ≤ ofReal (C m c) by
    simpa [meanDeficit, ENNReal.ofReal_sub] using mean_le c
  intro c
  induction m generalizing c with
  | zero =>
    have le_exp : c ≤ exp (β * (c + 2)) ^ k / (exp 1 * k * β) := by
      grw [← exp_nat_mul, ← exp_one_mul_le_exp, le_div_iff₀ (by positivity)]
      linarith [show 0 ≤ exp 1 * k * β by positivity]
    simpa [C, gibbsMean_zero, hk.ne'] using ENNReal.ofReal_le_ofReal le_exp
  | succ m ih =>
    have shift (s : ℕ) : C m (c - s) = C m c * exp (-(k * β * s)) := by
      simp only [C, sub_add_eq_add_sub, mul_sub, exp_sub, exp_neg, mul_assoc, exp_nat_mul]
      ring
    refine gibbsMean_succ_le hβ (k := k) (A := C m c) (by positivity) ?_ fun s ↦ by
      simpa [shift, sub_sub, add_comm] using ih (c - s)
    have bernoulli : ((m + 1) / (m + 1 + k) : ℝ) ≤ ((m + k) / (m + 1 + k)) ^ k := by
      grw [← one_add_mul_sub_le_pow (neg_one_lt_zero.le.trans (by positivity))]
      exact le_of_eq (by field)
    have double : (2 * p ^ m : ℝ) ≤ p ^ (m + 1) :=
      mod_cast (Nat.mul_le_mul_right _ hp).trans (pow_succ' ..).ge
    unfold C
    grw [max_eq_left k.cast_nonneg, bernoulli, double]
    push_cast [two_mul, mul_add, exp_add, exp_nat_mul, mul_pow, div_pow]
    exact le_of_eq (by field)
end JetCount
end
end

-- New.Vojta.AuxiliaryPolynomial.SiegelLemma
section
open MvPolynomial WittJet
open ENNReal (ofReal)
open scoped ENNReal
noncomputable section
variable {σ : Type} {K : Type*} [Field K] {ω : σ → ℕ} {β : ℝ}
namespace JetCount
variable [Fintype σ]
variable (ω β) in
def expectedCard (B : Set (σ →₀ ℕ)) : ℝ≥0∞ := ∑' a : B, gibbsProb ω β a.1
variable {Q Q' : MvPolynomial σ K → Prop} {c c' : ℝ≥0∞}
variable (ω β) in
def CostLE (Q : MvPolynomial σ K → Prop) (c : ℝ≥0∞) : Prop :=
  ∃ (κ : Type) (L : κ → Module.End K (MvPolynomial σ K)) (a : κ → σ →₀ ℕ),
    (∀ k s, Set.MapsTo (L k) (weightLE K ω s) (weightLE K ω s)) ∧ ∑' k, gibbsProb ω β (a k) ≤ c ∧
    ∀ P, (∀ k, a k ∉ (L k P).support) → Q P
theorem costLE_notMem (B : Set (σ →₀ ℕ)) :
    CostLE ω β (fun P : MvPolynomial σ K ↦ ∀ a ∈ P.support, a ∉ B) (expectedCard ω β B) :=
  ⟨B, fun _ ↦ .id, (·.1), fun _ _ ↦ Set.mapsTo_id _, le_rfl,
    fun _ absent a ha mem ↦ absent ⟨a, mem⟩ ha⟩
namespace CostLE
theorem mono (h : CostLE ω β Q c) (imp : ∀ P, Q P → Q' P) (le : c ≤ c') : CostLE ω β Q' c' :=
  have ⟨κ, L, a, keeps, cost, ensures⟩ := h
  ⟨κ, L, a, keeps, cost.trans le, fun P hP ↦ imp P (ensures P hP)⟩
theorem comp (h : CostLE ω β Q c) {Φ : Module.End K (MvPolynomial σ K)}
    (hΦ : ∀ s, Set.MapsTo Φ (weightLE K ω s) (weightLE K ω s)) :
    CostLE ω β (fun P ↦ Q (Φ P)) c :=
  have ⟨κ, L, a, keeps, cost, ensures⟩ := h
  ⟨κ, fun k ↦ L k ∘ₗ Φ, a, fun k s ↦ (keeps k s).comp (hΦ s), cost, fun P ↦ ensures (Φ P)⟩
protected theorem allIndices {κ : Type} {Q : κ → MvPolynomial σ K → Prop} {c : κ → ℝ≥0∞}
    (h : ∀ k, CostLE ω β (Q k) (c k)) : CostLE ω β (fun P ↦ ∀ k, Q k P) (∑' k, c k) := by
  choose κ' L a keeps cost ensures using h
  exact ⟨Σ k, κ' k, fun k ↦ L k.1 k.2, fun k ↦ a k.1 k.2, fun k ↦ keeps k.1 k.2,
    (tsum_sigma' _).trans_le (tsum_le_tsum cost),
    fun P hP k ↦ ensures k P fun k' ↦ hP ⟨k, k'⟩⟩
protected theorem and (h : CostLE ω β Q c) (h' : CostLE ω β Q' c') :
    CostLE ω β (fun P ↦ Q P ∧ Q' P) (c + c') :=
  (CostLE.allIndices (Q := ![Q, Q']) (c := ![c, c']) (Fin.forall_fin_two.2 ⟨h, h'⟩)).mono
    (fun _ ↦ Fin.forall_fin_two.1) (by simp)
theorem of_isWeightedHomogeneous {Γ κ : Type} [AddCommMonoid Γ] {w : σ → Γ} (deg : κ → Γ)
    {c : κ → ℝ≥0∞}
    (sum : ∀ (s : Finset Γ) (P : Γ → _), (∀ d ∈ s, Q (P d)) → Q (∑ d ∈ s, P d))
    (h : ∀ k, CostLE ω β (fun P ↦ P.IsWeightedHomogeneous w (deg k) → Q P) (c k)) :
    CostLE ω β (fun P ↦ (∀ a ∈ P.support, ∃ k, deg k = a.weight w) → Q P) (∑' k, c k) := by
  classical
  have keeps (d s) {P} (hP : P ∈ weightLE K ω s) :
      weightedHomogeneousComponent w d P ∈ weightLE K ω s := by
    refine mem_weightLE.2 fun a ha ↦ mem_weightLE.1 hP a ?_
    rw [support_weightedHomogeneousComponent] at ha
    exact Finset.mem_of_mem_filter a ha
  refine (CostLE.allIndices fun k ↦ (h k).comp (keeps (deg k))).mono (fun P each occurs ↦ ?_) le_rfl
  let s := P.support.image (Finsupp.weight w)
  have sum_eq : P = ∑ d ∈ s, weightedHomogeneousComponent w d P :=
    (sum_weightedHomogeneousComponent w P).symm.trans <| finsum_eq_sum_of_support_subset _
      fun d hd ↦ not_not.1 (mt (weightedHomogeneousComponent_eq_zero_of_notMem w P d) hd)
  refine sum_eq ▸ sum s _ (Finset.forall_mem_image.2 fun a ha ↦ ?_)
  obtain ⟨k, eq⟩ := occurs a ha
  exact eq ▸ each k (weightedHomogeneousComponent_isWeightedHomogeneous _ P)
end CostLE
theorem tsum_ite_eq_mul_encard {A : Type*} (R : A → Prop) [DecidablePred R] (c : ℝ≥0∞) :
    ∑' a, (if R a then c else 0) = c * {a | R a}.encard := by
  rw [mul_comm, ← ENNReal.tsum_set_const, tsum_subtype _ fun _ ↦ c]
  simp [Set.indicator_apply]
theorem tsum_pow_eq_tsum_mul_encard {A : Type*} (hβ : 0 < β) (f : A → ℕ) :
    ∑' a, ofReal (Real.exp (-β)) ^ f a = ∑' s, geometricProb β s * {a | f a ≤ s}.encard := by
  simp only [← tsum_ite_geometricProb_eq hβ, ← tsum_ite_eq_mul_encard]
  exact tsum_comm
theorem CostLE.exists_ne_zero_of_lt_expectedCard (h : CostLE ω β Q c) (hβ : 0 < β)
    {S : Set (σ →₀ ℕ)} (lt : c < expectedCard ω β S) : ∃ P ∈ restrictSupport K S, P ≠ 0 ∧ Q P := by
  obtain ⟨κ, L, a, keeps, cost, ensures⟩ := h
  obtain ⟨t, fewer⟩ :
      ∃ t, {k | (a k).weight ω ≤ t}.encard < {b : S | b.1.weight ω ≤ t}.encard := by
    contrapose! lt with encard_le
    refine cost.trans' ?_
    simp only [expectedCard, gibbsProb_eq, ENNReal.tsum_mul_left, tsum_pow_eq_tsum_mul_encard hβ]
    gcongr with t
    exact encard_le t
  obtain ⟨P, mem, ne_zero, solves⟩ := exists_ne_zero_forall_eq_zero_of_card_lt
    (fun k ↦ lcoeff K (a k.1) ∘ₗ L k.1) (fewer.trans_eq (Subtype.val_injective.encard_image _).symm)
  have low : P ∈ weightLE K ω t := restrictSupport_mono K (by simp) mem
  refine ⟨P, restrictSupport_mono K (by simp) mem, ne_zero, ensures P fun k occurs ↦ ?_⟩
  have level_le : (a k).weight ω ≤ t := keeps k t low occurs
  exact mem_support_iff.1 occurs (solves ⟨k, level_le⟩)
variable {p m : ℕ} [NeZero p] {ι : Type} [Fintype ι]
theorem expectedCard_forall (R : ι → ℕ → ℕ → Prop) :
    expectedCard (levelWeight p (m + 1)) β {a | ∀ l, R l (a ⟨l, 0⟩) (multidegree p a l)} =
      ∏ l, gibbsMean p m β fun n ↦ {c | R l c (c + n)}.encard := by
  classical
  obtain ⟨E, E_zero, E_succ⟩ : ∃ E : (ι → ℕ × (Fin m → ℕ)) ≃ (WittIndex ι (m + 1) →₀ ℕ),
      (∀ x l, E x ⟨l, 0⟩ = (x l).1) ∧ ∀ x l (j : Fin m), E x ⟨l, j.succ⟩ = (x l).2 j :=
    ⟨(Equiv.piCongrRight fun _ ↦ Fin.consEquiv _).trans
      ((Equiv.piCurry fun _ _ ↦ ℕ).symm.trans Finsupp.equivFunOnFinite.symm),
      fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have degree_eq (x l) : multidegree p (E x) l = (x l).1 + higherWeight p (x l).2 := by
    simp [multidegree_apply, Fin.sum_univ_succ, E_zero, E_succ, higherWeight, mul_comm]
  let prob (a : WittIndex ι (m + 1) →₀ ℕ) := gibbsProb (levelWeight p _) β a
  let law := gibbsProb (fun j : Fin m ↦ (j + 1) * p ^ (j + 1 : ℕ)) β
  have prob_eq (x) : prob (E x) = ∏ l, law (x l).2 := by
    simp [prob, law, gibbsProb, Finset.prod_filter, Fintype.prod_sigma, Fin.prod_univ_succ,
      levelWeight, E_succ, NeZero.ne p]
  let w (l : ι) (y : ℕ × (Fin m → ℕ)) :=
    if R l y.1 (y.1 + higherWeight p y.2) then law y.2 else 0
  have mean_eq (l : ι) : (gibbsMean p m β fun n ↦ {c | R l c (c + n)}.encard) = ∑' y, w l y := by
    rw [tsum_prod', tsum_comm]
    exact tsum_congr fun α ↦ (tsum_ite_eq_mul_encard ..).symm
  calc _ = ∑' x : ι → ℕ × (Fin m → ℕ), ∏ l, w l (x l) := by
        rw [expectedCard, tsum_subtype _ prob, ← E.tsum_eq]
        simp [Set.indicator, E_zero, prob_eq, degree_eq, w, Finset.prod_ite_zero]
    _ = _ := by simp only [ENNReal.tsum_pi_prod, mean_eq]
theorem expectedCard_multidegree_lt (c : ι → ℕ) :
    expectedCard (levelWeight p (m + 1)) β {a | ∀ l, multidegree p a l < c l} =
      ∏ l, meanDeficit p m β (c l) := by
  simp only [expectedCard_forall fun l _ d ↦ d < c l, meanDeficit]
  congr! with l _ n
  simp [← Nat.lt_sub_iff_add_lt, Set.Nat.encard_range]
end JetCount
end
end

-- Lib.Padic.Exponential.Logarithm
section
open Filter Topology NormedSpace IsUltrametricDist
open scoped Nat NNReal
theorem Padic.tendsto_factorial_nhds_zero {l : ℕ} [Fact l.Prime] :
    Tendsto (fun k : ℕ ↦ (k ! : ℚ_[l])) atTop (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε pos ↦ ?_
  obtain ⟨j, lt⟩ : ∃ j : ℕ, (l : ℝ) ^ (-j : ℤ) < ε := PadicInt.exists_pow_neg_lt l pos
  filter_upwards [eventually_ge_atTop (l ^ j)] with k le
  have dvd : (l ^ j : ℤ) ∣ k ! := mod_cast Nat.dvd_factorial (NeZero.pos _) le
  exact ((norm_int_le_pow_iff_dvd _ j).2 dvd).trans_lt lt
theorem IsUltrametricDist.norm_pow_succ_sub_pow_succ_le {A : Type*} [SeminormedRing A]
    [IsUltrametricDist A] {x y : A} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (k : ℕ) :
    ‖x ^ (k + 1) - y ^ (k + 1)‖ ≤ r ^ k * ‖x - y‖ := by
  have nonneg : 0 ≤ r := (norm_nonneg x).trans hx
  induction k with
  | zero => simp
  | succ k ih =>
    have split : x ^ (k + 1 + 1) - y ^ (k + 1 + 1) =
        x * (x ^ (k + 1) - y ^ (k + 1)) + (x - y) * y ^ (k + 1) := by
      simp [mul_sub, sub_mul, ← pow_succ']
    grw [split, norm_add_le_max, norm_mul_le, norm_mul_le, ih, hx, norm_pow_le' y k.add_one_pos,
      hy]
    exact max_le (le_of_eq (by ring)) (le_of_eq (by ring))
section Tangent
variable (l : ℕ) [Fact l.Prime] {𝔸 : Type*} [Ring 𝔸] [Algebra ℚ_[l] 𝔸] [TopologicalSpace 𝔸]
def HasPadicLog (g A : 𝔸) : Prop :=
  Tendsto (fun k : ℕ => (k ! : ℚ_[l])⁻¹ • (g ^ (k)! - 1)) atTop (𝓝 A)
namespace HasPadicLog
variable {l} {g h A B : 𝔸}
theorem one : HasPadicLog l (1 : 𝔸) 0 := by simp [HasPadicLog, tendsto_const_nhds]
variable (hg : HasPadicLog l g A)
include hg
theorem unique [T2Space 𝔸] (hB : HasPadicLog l g B) : A = B := tendsto_nhds_unique hg hB
theorem map {𝔹 : Type*} [Ring 𝔹] [Algebra ℚ_[l] 𝔹] [TopologicalSpace 𝔹] {f : 𝔸 →+* 𝔹}
    (continuous : Continuous f) : HasPadicLog l (f g) (f A) :=
  ((continuous.tendsto A).comp hg).congr fun k ↦ by simp [map_inv_natCast_smul f ℚ_[l] ℚ_[l]]
theorem mem_subalgebra {S : Subalgebra ℚ_[l] 𝔸} (closed : IsClosed (S : Set 𝔸)) (mem : g ∈ S) :
    A ∈ S :=
  closed.mem_of_tendsto hg <| .of_forall fun _ ↦ S.smul_mem (sub_mem (pow_mem mem _) S.one_mem) _
variable [IsTopologicalRing 𝔸] [ContinuousSMul ℚ_[l] 𝔸]
theorem tendsto_pow_factorial_nhds_one : Tendsto (g ^ ·!) atTop (𝓝 1) := by
  simpa [Nat.factorial_ne_zero] using
    ((Padic.tendsto_factorial_nhds_zero (l := l)).smul hg).add_const 1
theorem mul_of_commute (hh : HasPadicLog l h B) (commute : Commute g h) :
    HasPadicLog l (g * h) (A + B) := by
  simpa [HasPadicLog, ← smul_add, sub_mul,
    commute.mul_pow] using (Tendsto.mul hg hh.tendsto_pow_factorial_nhds_one).add hh
theorem pow (m : ℕ) : HasPadicLog l (g ^ m) (m • A) := by
  induction m with
  | zero => simpa using one
  | succ m ih => simpa only [succ_nsmul, pow_succ] using ih.mul_of_commute hg (.pow_self g m)
omit [ContinuousSMul ℚ_[l] 𝔸] in
theorem conj (P : 𝔸ˣ) : HasPadicLog l (P * g * P⁻¹.1) (P * A * P⁻¹.1) := by
  simpa [HasPadicLog, mul_sub, sub_mul, Units.conj_pow] using (hg.const_mul P.1).mul_const P⁻¹.1
end HasPadicLog
end Tangent
section
namespace Padic
end Padic
open Padic
variable {p : ℕ} [hp : Fact p.Prime]
theorem Padic.one_div_prime_pos : (0 : ℝ) < 1 / p := one_div_pos.2 (mod_cast hp.out.pos)
theorem Padic.one_div_prime_lt_one : (1 : ℝ) / p < 1 :=
  (div_lt_one (mod_cast hp.out.pos)).2 (mod_cast hp.out.one_lt)
theorem Padic.inv_sq_lt_one_div : (p : ℝ)⁻¹ ^ 2 < 1 / p :=
  one_div (p : ℝ) ▸ pow_lt_self_of_lt_one₀ one_div_prime_pos one_div_prime_lt_one one_lt_two
theorem Padic.norm_inv_factorial_succ_le_pow (k : ℕ) : ‖((k + 1)! : ℚ_[p])⁻¹‖ ≤ p ^ k := by
  have legendre : multiplicity p (k + 1)! < k + 1 :=
    multiplicity_factorial_lt_of_ne_zero p k.succ_ne_zero
  calc ‖((k + 1)! : ℚ_[p])⁻¹‖ = p ^ multiplicity p (k + 1)! := by
        simp [norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 (k + 1).factorial_ne_zero)]
    _ ≤ p ^ k := pow_le_pow_right₀ (mod_cast hp.out.pos) (Nat.le_of_lt_succ legendre)
variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A] {x y g : A}
variable (p A) in
theorem Padic.one_div_le_radius : .ofReal (1 / p) ≤ (expSeries ℚ_[p] A).radius := by
  refine FormalMultilinearSeries.le_radius_of_eventually_le _ (1 / p) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  grw [expSeries, norm_smul, norm_inv_factorial_succ_le_pow,
    ContinuousMultilinearMap.norm_mkPiAlgebraFin_succ_le, Real.coe_toNNReal _ (by positivity)]
  simp [pow_succ, hp.out.ne_zero]
theorem Padic.mem_eball_expSeries (hx : ‖x‖ < 1 / p) :
    x ∈ Metric.eball 0 (expSeries ℚ_[p] A).radius :=
  Metric.eball_subset_eball (one_div_le_radius p A) (by simpa using hx)
theorem Padic.hasSum_exp [CompleteSpace A] (hx : ‖x‖ < 1 / p) :
    HasSum (fun k : ℕ ↦ (k ! : ℚ_[p])⁻¹ • x ^ k) (exp x) :=
  expSeries_hasSum_exp_of_mem_ball' x (mem_eball_expSeries hx)
variable (p A) in
theorem Padic.hasStrictFDerivAt_exp_zero [CompleteSpace A] :
    HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℚ_[p] A : A →L[ℚ_[p]] A) 0 :=
  hasStrictFDerivAt_exp_zero_of_radius_pos
    ((ENNReal.ofReal_pos.2 one_div_prime_pos).trans_le (one_div_le_radius p A))
theorem Padic.exists_hasStrictFDerivAt_exp_eq [CompleteSpace A] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℚ_[p] E] {f : E → A} {f' : E →L[ℚ_[p]] A} {a : E} (hf : HasStrictFDerivAt f f' a)
    (one : f a = 1) : ∃ y, y a = 0 ∧ HasStrictFDerivAt y f' a ∧ ∀ᶠ t in 𝓝 a, exp (y t) = f t := by
  have smooth := hasStrictFDerivAt_exp_zero p A
  rw [← exp_zero] at one
  refine ⟨fun t ↦ smooth.localInverse exp _ 0 (f t), ?_, ?_, ?_⟩
  · simp only [one, smooth.localInverse_apply_image]
  · exact HasStrictFDerivAt.comp (g' := .id ℚ_[p] A) a
      (by simpa [one] using! smooth.to_localInverse) hf
  · exact hf.continuousAt.eventually (by simpa [one] using smooth.eventually_right_inverse)
theorem Padic.hasPadicLog_of_exp_eq [CompleteSpace A] (eq : ∀ᶠ k in atTop, exp (k ! • x) = g ^ k !) :
    HasPadicLog p g x := by
  have derivative : HasDerivAt (fun t : ℚ_[p] ↦ exp (t • x)) x 0 := by
    simpa using hasDerivAt_exp_smul_const_of_mem_ball x (0 : ℚ_[p])
      (mem_eball_expSeries (by simpa using hp.out.pos))
  have small : Tendsto (fun k : ℕ ↦ (k ! : ℚ_[p])) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_factorial_nhds_zero, by simp [Nat.factorial_ne_zero]⟩
  refine (derivative.tendsto_slope_zero.comp small).congr' (eq.mono fun k hk ↦ ?_)
  simp [Nat.cast_smul_eq_nsmul, ← hk]
variable [IsUltrametricDist A] [CompleteSpace A]
theorem Padic.lipschitzOnWith_exp_sub {r : ℝ≥0} (hr : (r : ℝ) < 1 / p) :
    LipschitzOnWith (p * r) (fun x : A ↦ exp x - x) (Metric.closedBall 0 r) := by
  refine .of_dist_le_mul fun x hx y hy ↦ ?_
  rw [mem_closedBall_zero_iff] at hx hy
  have le_one : (p * r : ℝ) ≤ 1 := (le_div_iff₀' (mod_cast hp.out.pos)).1 hr.le
  have tail : HasSum (fun k : ℕ ↦ ((k + 2)! : ℚ_[p])⁻¹ • (x ^ (k + 2) - y ^ (k + 2)))
      (exp x - x - (exp y - y)) := by
    simpa [Finset.sum_range_succ, smul_sub, sub_sub_sub_comm] using
      (hasSum_nat_add_iff' 2).2 ((hasSum_exp (hx.trans_lt hr)).sub (hasSum_exp (hy.trans_lt hr)))
  rw [dist_eq_norm, dist_eq_norm, ← tail.tsum_eq]
  refine norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k ↦ ?_
  grw [norm_smul, norm_inv_factorial_succ_le_pow, norm_pow_succ_sub_pow_succ_le hx hy, ← mul_assoc,
    ← mul_pow, pow_le_of_le_one (by positivity) le_one k.succ_ne_zero]
  simp
theorem Padic.exists_exp_eq (hg : ‖g - 1‖ < 1 / p) : ∃ x, ‖x‖ < 1 / p ∧ exp x = g := by
  let B : Set A := Metric.closedBall 0 ‖g - 1‖₊
  let T (x : A) : A := g - (exp x - x)
  have lt_one : p * ‖g - 1‖₊ < 1 := (lt_div_iff₀' (mod_cast hp.out.pos)).1 hg
  have contracts : LipschitzOnWith (p * ‖g - 1‖₊) T B := fun x hx y hy ↦
    (edist_sub_left ..).trans_le (lipschitzOnWith_exp_sub (r := ‖g - 1‖₊) hg hx hy)
  have maps : Set.MapsTo T B B := by
    intro x hx
    grw [Metric.mem_closedBall, IsUltrametricDist.dist_triangle_max _ (T 0),
      contracts.dist_le_mul x hx 0 (by simp [B]), lt_one.le]
    simpa [T, B] using hx
  obtain ⟨x, hx, fixed, -⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps ⟨lt_one, contracts.mapsToRestrict maps⟩
    (Metric.mem_closedBall_self (norm_nonneg _)) (edist_ne_top _ _)
  exact ⟨x, (mem_closedBall_zero_iff.1 hx).trans_lt hg, by grind [fixed.eq]⟩
theorem Padic.exp_nsmul (hx : ‖x‖ < 1 / p) (m : ℕ) : exp (m • x) = exp x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul, exp_add_of_commute_of_mem_ball ((Commute.refl x).smul_left m)
      (mem_eball_expSeries ((norm_nsmul_le x m).trans_lt hx)) (mem_eball_expSeries hx), ih,
      pow_succ]
theorem Padic.hasPadicLog_exp (hx : ‖x‖ < 1 / p) : HasPadicLog p (exp x) x :=
  hasPadicLog_of_exp_eq (.of_forall fun _ ↦ exp_nsmul hx _)
theorem Padic.exp_eq_of_hasPadicLog (hg : ‖g - 1‖ < 1 / p) (log : HasPadicLog p g x) :
    ‖x‖ < 1 / p ∧ exp x = g := by
  obtain ⟨y, hy, rfl⟩ := exists_exp_eq hg
  rw [log.unique (hasPadicLog_exp hy)]
  exact ⟨hy, rfl⟩
theorem HasPadicLog.exists_exp_nsmul_eq (log : HasPadicLog p g x) :
    ∃ m > 0, ‖m • x‖ < 1 / p ∧ exp (m • x) = g ^ m := by
  obtain ⟨k, near⟩ : ∃ k : ℕ, ‖g ^ (k)! - 1‖ < 1 / p :=
    (log.tendsto_pow_factorial_nhds_one.eventually
      (eventually_norm_sub_lt 1 one_div_prime_pos)).exists
  exact ⟨_, k.factorial_pos, exp_eq_of_hasPadicLog near (log.pow _)⟩
theorem Padic.exists_hasPadicLog_of_pow {m : ℕ} (pos : 0 < m) (hg : ‖g ^ m - 1‖ < 1 / p) :
    ∃ x, HasPadicLog p g x := by
  obtain ⟨y, hy, exp_eq⟩ := exists_exp_eq hg
  refine ⟨(m : ℚ_[p])⁻¹ • y, hasPadicLog_of_exp_eq ((eventually_ge_atTop m).mono fun k le ↦ ?_)⟩
  obtain ⟨c, eq⟩ := Nat.dvd_factorial pos le
  rw [eq, pow_mul, ← exp_eq, ← exp_nsmul hy, mul_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p] m,
    smul_inv_smul₀ (mod_cast pos.ne')]
end
end

-- Lib.PowerSeries.Exponential
section
open scoped PowerSeries
namespace PowerSeries
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] {g h : A⟦X⟧}
theorem constantCoeff_subst_exp (hg : constantCoeff g = 0) :
    constantCoeff ((exp A).subst g) = 1 :=
  (constantCoeff_subst_of_constantCoeff_zero hg _).trans constantCoeff_exp
theorem subst_add_exp (hg : constantCoeff g = 0) (hh : constantCoeff h = 0) :
    (exp A).subst (g + h) = (exp A).subst g * (exp A).subst h := by
  have : HasUniqueDiv A := .of_module_rat A
  have chain {g} (hg : constantCoeff g = 0) :
      derivative ((exp A).subst g : A⟦X⟧) = (exp A).subst g * derivative g := by
    rw [derivative_subst (.of_constantCoeff_zero' hg), derivative_exp]
  have unit : IsUnit ((exp A).subst (-(g + h)) : A⟦X⟧) := by
    simp [isUnit_iff_constantCoeff, constantCoeff_subst_exp, hg, hh]
  refine unit.mul_right_cancel (derivative.ext ?_ (by simp [constantCoeff_subst_exp, hg, hh]))
  simp [chain, hg, hh]
  ring
noncomputable def ofPowerSums : AddChar (ℕ → A) A⟦X⟧ where
  toFun η := (exp A).subst (mk fun M => -(M : ℚ)⁻¹ • η M)
  map_zero_eq_one' := by simpa using! subst_zero_eq_C_constantCoeff (f := exp A)
  map_add_eq_mul' η ξ := by
    rw [← subst_add_exp (by simp) (by simp)]
    simp only [Pi.add_apply, smul_add]
    rfl
theorem constantCoeff_ofPowerSums (η : ℕ → A) : constantCoeff (ofPowerSums η) = 1 :=
  constantCoeff_subst_exp (by simp)
theorem map_ofPowerSums (φ : A →+* B) (η : ℕ → A) :
    map φ (ofPowerSums η) = ofPowerSums fun M => φ (η M) := by
  let g : A⟦X⟧ := mk fun M => -(M : ℚ)⁻¹ • η M
  have exponent : map φ g = mk fun M => -(M : ℚ)⁻¹ • φ (η M) := by
    ext
    simp [g, map_rat_smul]
  calc map φ ((exp A).subst g) = (map φ (exp A)).subst (map φ g) :=
        map_subst (.of_constantCoeff_zero' (by simp [g])) _
    _ = _ := by
        rw [map_exp, exponent]
        rfl
theorem ofPowerSums_binomial {a : ℕ} (ha : a ≠ 0) (w : A) :
    ofPowerSums (fun M : ℕ => ∑ x ∈ M.divisorsAntidiagonal with x.2 = a, a • w ^ x.1) =
      1 - C w * X ^ a := by
  simp only [Finset.sum_filter, Finset.sum_ite_eq',
    Nat.sum_divisorsAntidiagonal' fun k b : ℕ => if b = a then a • w ^ k else 0]
  let l := rescale (-w) (log A)
  have coeff_l (k : ℕ) : coeff k l = -(k : ℚ)⁻¹ • w ^ k := by
    simp +contextual [l, div_eq_mul_inv, pow_succ, ← mul_assoc, ← mul_pow, Algebra.smul_def,
      mul_comm (w ^ k)]
  have exponent : (mk fun M : ℕ => -(M : ℚ)⁻¹ • if a ∈ M.divisors then a • w ^ (M / a) else 0) =
      expand a ha l := ext fun M => by
    by_cases dvd : a ∣ M
    · obtain ⟨k, rfl⟩ := dvd
      simp +contextual [coeff_l, ha, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, -nsmul_eq_mul]
    · simp [dvd, coeff_expand]
  have linear : (exp A).subst l = rescale (-w) (1 + X) := by
    simp only [l, ← subst_exp_log, rescale_eq_subst, subst_comp_subst_apply .log (.smul_X' _)]
  have small : HasSubst l := .of_constantCoeff_zero' (by simpa using coeff_l 0)
  calc _ = (exp A).subst (expand a ha l) := congr((exp A).subst $exponent)
    _ = expand a ha ((exp A).subst l) := (expand_subst a ha small _).symm
    _ = _ := by simp [linear, sub_eq_add_neg, expand_C]
end PowerSeries
end

-- Lib.LaurentSeries.Pole
section
open Finset
open scoped LaurentSeries
noncomputable section
section
namespace LaurentSeries
end LaurentSeries
open LaurentSeries
variable {R R' : Type*} [CommRing R] [CommRing R']
theorem LaurentSeries.algHom_smul {A : Type*} [Semiring A] [Algebra R A] (j : A →ₐ[R] R⸨X⸩) (c : R) (a : A) :
    j (c • a) = c • j a := by
  rw [Algebra.smul_def, map_mul, j.commutes, smul_eq_algebraMap_mul]
section Order
variable {i j n : ℤ} {y z : R⸨X⸩}
theorem LaurentSeries.exists_neg_le_orderTop (y : R⸨X⸩) : ∃ d : ℕ, (-d : ℤ) ≤ y.orderTop :=
  ⟨(-y.order).toNat,
    le_orderTop_iff.2 fun _ hm ↦ HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
theorem LaurentSeries.le_of_le_orderTop (hy : n ≤ y.orderTop) {m : ℤ} (hm : y.coeff m ≠ 0) : n ≤ m :=
  mod_cast hy.trans (HahnSeries.orderTop_le_of_coeff_ne_zero hm)
theorem LaurentSeries.le_orderTop_iff_valuation_le {F : Type*} [Field F] {f : F⸨X⸩} :
    n ≤ f.orderTop ↔ Valued.v f ≤ .exp (-n) :=
  le_orderTop_iff.trans (valuation_le_iff_coeff_lt_eq_zero F).symm
theorem LaurentSeries.zero_le_orderTop_coe (g : PowerSeries R) : 0 ≤ (g : R⸨X⸩).orderTop :=
  le_orderTop_iff.2 fun _ hm ↦ by rw [PowerSeries.coeff_coe, ite_eq_left hm]
theorem LaurentSeries.le_orderTop_mono (hy : i ≤ y.orderTop) (le : n ≤ i := by omega) : n ≤ y.orderTop :=
  (WithTop.coe_le_coe.2 le).trans hy
theorem LaurentSeries.le_orderTop_of_coeff_eq_zero (hy : n ≤ y.orderTop) {w : R'⸨X⸩}
    (zero : ∀ m, y.coeff m = 0 → w.coeff m = 0 := by simp +contextual) : n ≤ w.orderTop :=
  le_orderTop_iff.2 fun m hm ↦ zero m (le_orderTop_iff.1 hy m hm)
theorem LaurentSeries.le_orderTop_add {n : WithTop ℤ} (hy : n ≤ y.orderTop) (hz : n ≤ z.orderTop) :
    n ≤ (y + z).orderTop :=
  (le_min hy hz).trans HahnSeries.min_orderTop_le_orderTop_add
theorem LaurentSeries.le_orderTop_sub {n : WithTop ℤ} (hy : n ≤ y.orderTop) (hz : n ≤ z.orderTop) :
    n ≤ (y - z).orderTop :=
  (le_min hy hz).trans HahnSeries.min_orderTop_le_orderTop_sub
theorem LaurentSeries.le_orderTop_smul {n : WithTop ℤ} (hy : n ≤ y.orderTop) (c : R) : n ≤ (c • y).orderTop :=
  hy.trans (HahnSeries.orderTop_le_orderTop_smul c y)
theorem LaurentSeries.le_orderTop_mul (hy : i ≤ y.orderTop) (hz : j ≤ z.orderTop) (le : n ≤ i + j := by omega) :
    n ≤ (y * z).orderTop :=
  le_orderTop_mono ((add_le_add hy hz).trans HahnSeries.orderTop_add_le_mul) le
end Order
section LeadingTerm
variable {φ ψ : R⸨X⸩}
structure LaurentSeries.StartsWith (φ : R⸨X⸩) (n : ℤ) (c : R) : Prop where
  le : n ≤ φ.orderTop
  coeff_eq : φ.coeff n = c
theorem LaurentSeries.startsWith_order (φ : R⸨X⸩) : StartsWith φ φ.order (φ.coeff φ.order) :=
  ⟨le_orderTop_iff.2 fun _ => HahnSeries.coeff_eq_zero_of_lt_order, rfl⟩
theorem LaurentSeries.startsWith_single (n : ℤ) (c : R) : StartsWith (HahnSeries.single n c) n c :=
  ⟨HahnSeries.orderTop_single_le, HahnSeries.coeff_single_same n c⟩
theorem LaurentSeries.startsWith_ofPowerSeries (P : PowerSeries R) :
    StartsWith (HahnSeries.ofPowerSeries ℤ R P) 0 (P.coeff 0) :=
  ⟨zero_le_orderTop_coe P, coeff_coe_powerSeries P 0⟩
theorem LaurentSeries.startsWith_zero_iff {n : ℤ} : StartsWith φ n 0 ↔ (n + 1 : ℤ) ≤ φ.orderTop := by
  grind [StartsWith, le_orderTop_iff]
section
namespace LaurentSeries.StartsWith
end LaurentSeries.StartsWith
open LaurentSeries.StartsWith
variable {n k : ℤ} {c d : R}
theorem LaurentSeries.StartsWith.eq_zero (hφ : StartsWith φ n c) : ∀ m < n, φ.coeff m = 0 := le_orderTop_iff.1 hφ.le
theorem LaurentSeries.StartsWith.le_orderTop (hφ : StartsWith φ n c) (le : k ≤ n := by omega) : k ≤ φ.orderTop :=
  le_orderTop_mono hφ.le le
theorem LaurentSeries.StartsWith.mul (hφ : StartsWith φ n c) (hψ : StartsWith ψ k d) :
    StartsWith (φ * ψ) (n + k) (c * d) :=
  ⟨le_orderTop_mul hφ.le hψ.le, by
    rw [HahnSeries.coeff_mul, sum_eq_single (n, k)] <;>
      grind [StartsWith, eq_zero, Finset.mem_antidiagonal, HahnSeries.mem_support]⟩
theorem LaurentSeries.StartsWith.add (hφ : StartsWith φ n c) (hψ : StartsWith ψ n d) : StartsWith (φ + ψ) n (c + d) :=
  ⟨le_orderTop_add hφ.le hψ.le, by simp [hφ.coeff_eq, hψ.coeff_eq]⟩
theorem LaurentSeries.StartsWith.smul (hφ : StartsWith φ n c) (d : R) : StartsWith (d • φ) n (d * c) :=
  ⟨le_orderTop_smul hφ.le d, by simp [hφ.coeff_eq]⟩
theorem LaurentSeries.StartsWith.le_orderTop_sub_iff (hψ : StartsWith ψ n c) :
    (n + 1 : ℤ) ≤ (φ - ψ).orderTop ↔ StartsWith φ n c := by
  have agree : (n + 1 : ℤ) ≤ (φ - ψ).orderTop ↔ ∀ m ≤ n, φ.coeff m = ψ.coeff m := by
    grind [le_orderTop_iff, HahnSeries.coeff_sub]
  grind [StartsWith, le_orderTop_iff]
theorem LaurentSeries.StartsWith.le_orderTop_sub (hφ : StartsWith φ n c) (hψ : StartsWith ψ n c)
    (le : k ≤ n + 1 := by omega) : k ≤ (φ - ψ).orderTop :=
  le_orderTop_mono (hψ.le_orderTop_sub_iff.2 hφ) le
theorem LaurentSeries.StartsWith.map (hφ : StartsWith φ n c) (e : R →+* R') : StartsWith (mapRingHom e φ) n (e c) :=
  ⟨le_orderTop_of_coeff_eq_zero hφ.le, by simp [hφ.coeff_eq]⟩
theorem LaurentSeries.StartsWith.rescale_unit (hφ : StartsWith φ n c) (μ : Rˣ) :
    StartsWith (rescale μ φ) n (↑(μ ^ n) * c) :=
  ⟨le_orderTop_of_coeff_eq_zero hφ.le, by simp [hφ.coeff_eq]⟩
theorem LaurentSeries.StartsWith.derivative (hφ : StartsWith φ n c) : StartsWith (derivative R φ) (n - 1) (n * c) :=
  ⟨le_orderTop_iff.2 fun m hm ↦ by simp [hφ.eq_zero (m + 1) (by omega)], by simp [hφ.coeff_eq]⟩
theorem LaurentSeries.StartsWith.prod {ι : Type*} {s : Finset ι} {φ : ι → R⸨X⸩} {n : ι → ℤ} {c : ι → R}
    (hφ : ∀ i ∈ s, StartsWith (φ i) (n i) (c i)) :
    StartsWith (∏ i ∈ s, φ i) (∑ i ∈ s, n i) (∏ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => exact startsWith_single 0 1
  | cons i s hi ih => simp_all [mul]
theorem LaurentSeries.StartsWith.pow (hφ : StartsWith φ n c) (e : ℕ) : StartsWith (φ ^ e) (e * n) (c ^ e) := by
  simpa using prod (s := .range e) fun _ _ => hφ
theorem LaurentSeries.StartsWith.ne_zero (hφ : StartsWith φ n c) (hc : c ≠ 0) : φ ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (hφ.coeff_eq.trans_ne hc)
theorem LaurentSeries.StartsWith.order_eq (hφ : StartsWith φ n c) (hc : c ≠ 0) : φ.order = n :=
  (HahnSeries.order_le_of_coeff_ne_zero (hφ.coeff_eq.trans_ne hc)).antisymm <|
    (HahnSeries.le_order_iff_forall (hφ.ne_zero hc)).2 hφ.eq_zero
theorem LaurentSeries.startsWith_iff_order_eq (hc : c ≠ 0) :
    StartsWith φ n c ↔ φ.order = n ∧ φ.leadingCoeff = c := by
  rw [HahnSeries.leadingCoeff_eq]
  exact ⟨fun hφ ↦ by simp [hφ.order_eq hc, hφ.coeff_eq], by grind [startsWith_order φ]⟩
theorem LaurentSeries.StartsWith.isUnit (hφ : StartsWith φ n c) (hc : IsUnit c) : IsUnit φ := by
  nontriviality R
  refine HahnSeries.isUnit_of_isUnit_leadingCoeff_AddUnitOrder ?_ (AddGroup.isAddUnit _)
  rwa [HahnSeries.leadingCoeff_eq, hφ.order_eq hc.ne_zero, hφ.coeff_eq]
variable {K : Type*} [Field K] {φ ψ : K⸨X⸩} {c d : K}
theorem LaurentSeries.StartsWith.inv (hφ : StartsWith φ n c) (hc : c ≠ 0) : StartsWith φ⁻¹ (-n) c⁻¹ := by
  have ne := hφ.ne_zero hc
  have start := startsWith_order φ⁻¹
  have one := hφ.mul start
  rw [mul_inv_cancel₀ ne, startsWith_iff_order_eq (by simp [hc, ne])] at one
  convert start <;> grind [HahnSeries.order_one, HahnSeries.leadingCoeff_one]
theorem LaurentSeries.StartsWith.div (hφ : StartsWith φ n c) (hψ : StartsWith ψ k d) (hd : d ≠ 0) :
    StartsWith (φ / ψ) (n - k) (c / d) := by
  simpa [div_eq_mul_inv, sub_eq_add_neg] using hφ.mul (hψ.inv hd)
theorem LaurentSeries.StartsWith.zpow (hφ : StartsWith φ n 1) (k : ℤ) : StartsWith (φ ^ k) (k * n) 1 := by
  obtain ⟨e, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using hφ.pow e
  · simpa using (hφ.pow e).inv (by simp)
theorem LaurentSeries.StartsWith.transcendental (hφ : StartsWith φ n c) (hn : n ≠ 0) (hc : c ≠ 0 := by simp) :
    Transcendental K φ := by
  have : (Valued.v : Valuation K⸨X⸩ _).IsTrivialOn K :=
    ⟨fun c hc ↦ by simp [valuation_eq_exp_neg_order, hc, algebraMap_apply]⟩
  have ne := hφ.ne_zero hc
  exact Valued.v.transcendental_of_ne_one K φ ne
    (by simp [valuation_eq_exp_neg_order ne, hφ.order_eq hc, hn])
end
end LeadingTerm
theorem LaurentSeries.order_mapRingHom {e : R →+* R'} (he : Function.Injective e) (f : R⸨X⸩) :
    (mapRingHom e f).order = f.order := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · exact ((startsWith_order f).map e).order_eq (by simpa [map_eq_zero_iff e he])
theorem LaurentSeries.le_orderTop_pow {i n : ℤ} {y : R⸨X⸩} (hy : i ≤ y.orderTop) (m : ℕ)
    (le : n ≤ m * i := by omega) : n ≤ (y ^ m).orderTop :=
  (StartsWith.pow ⟨hy, rfl⟩ m).le_orderTop le
theorem LaurentSeries.le_orderTop_map {n : ℤ} {y : R⸨X⸩} (hy : n ≤ y.orderTop) (e : R →+* R') :
    n ≤ (mapRingHom e y).orderTop :=
  le_orderTop_of_coeff_eq_zero hy
theorem LaurentSeries.exists_startsWith_smul {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {j : A →ₐ[F] F⸨X⸩} {a : A} (ne : j a ≠ 0) {m : ℤ} (order_eq : (j a).order = m) :
    ∃ c : F, StartsWith (j (c • a)) m 1 := by
  subst order_eq
  let c := (j a).coeff (j a).order
  exact ⟨c⁻¹, by simpa [algHom_smul, c, ne] using (startsWith_order (j a)).smul c⁻¹⟩
theorem LaurentSeries.exists_coeff_sub_eq_zero {K L : Type*} [CommRing K] [CommRing L]
    [Algebra K L] [Algebra R K] [Algebra R L] [IsScalarTower R K L] {ι : L →ₐ[K] K⸨X⸩}
    (M : Submodule R L) {Γ : Set ℕ} (ξ : K⸨X⸩)
    (monic : ∀ j ∈ Γ, ∃ e ∈ M, StartsWith (ι e) (-j) 1)
    (rational : ∀ e ∈ M, ∀ j ∈ Γ, (ξ - ι e).coeff (-j) ∈ (algebraMap R K).range) :
    ∃ e ∈ M, ∀ j ∈ Γ, (ξ - ι e).coeff (-j) = 0 := by
  obtain ⟨d, pole⟩ := exists_neg_le_orderTop ξ
  suffices ∀ i ≤ d + 1, ∃ e ∈ M, ∀ j ∈ Γ, i ≤ j → (ξ - ι e).coeff (-j) = 0 by simpa using this 0
  intro i le
  induction le using Nat.decreasingInduction with
  | self => exact ⟨0, zero_mem M, fun j _ le ↦ by simpa using le_orderTop_iff.1 pole _ (by omega)⟩
  | of_succ i _ ih =>
    obtain ⟨e, mem, zero⟩ := ih
    obtain hi | hi := em' (i ∈ Γ)
    · exact ⟨e, mem, by grind⟩
    obtain ⟨a, ha, leading⟩ := monic i hi
    obtain ⟨c, hc⟩ := rational e mem i hi
    refine ⟨e + c • a, add_mem mem (M.smul_mem c ha), fun j hj le ↦ ?_⟩
    rw [map_add, ← sub_sub, HahnSeries.coeff_sub, ← algebraMap_smul K, algHom_smul, hc]
    obtain rfl | lt := le.eq_or_lt
    · simp [leading.coeff_eq]
    · simp [zero j hj lt, leading.eq_zero (-j) (by omega)]
theorem LaurentSeries.zero_le_orderTop_hasseDeriv {y : R⸨X⸩} (hy : 0 ≤ y.orderTop) (n : ℕ) :
    0 ≤ (hasseDeriv R n y).orderTop := le_orderTop_iff.2 fun k lt ↦ by
  obtain neg | nonneg := lt_or_ge (k + n) 0
  · simp [le_orderTop_iff.1 hy _ neg]
  · lift k + n to ℕ using nonneg with i i_eq
    simp [← i_eq, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (show i < n by omega)]
theorem LaurentSeries.one_le_orderTop_of_derivative [CharZero R] [NoZeroDivisors R] {y : R⸨X⸩}
    (simple : (-1 : ℤ) ≤ (derivative R y).orderTop) (zero : y.coeff 0 = 0) :
    1 ≤ y.orderTop := le_orderTop_iff.2 fun m _ ↦ by
  obtain rfl | ne := eq_or_ne m 0
  · exact zero
  · simpa [ne] using le_orderTop_iff.1 simple (m - 1) (by omega)
theorem LaurentSeries.coeff_neg_one_pow_mul_derivative_eq_zero (y : R⸨X⸩) (m : ℕ) :
    (y ^ m * derivative R y).coeff (-1) = 0 := by
  let S := MvPolynomial R ℤ
  let e : S →+* R := MvPolynomial.counit R
  obtain ⟨z, rfl⟩ : ∃ z, mapRingHom e z = y :=
    exists_mapRingHom_eq fun _ ↦ MvPolynomial.counit_surjective R _
  have exact : derivative S (z ^ (m + 1)) = (m + 1) • (z ^ m * derivative S z) :=
    derivation.leibniz_pow z (m + 1)
  have zero : (z ^ m * derivative S z).coeff (-1) = 0 := by
    simpa [-nsmul_eq_mul] using congr(($exact).coeff (-1)).symm
  have commutes : derivative R (mapRingHom e z) = mapRingHom e (derivative S z) := by
    ext
    simp
  rw [commutes, ← map_pow, ← map_mul, coeff_mapRingHom, zero, map_zero]
theorem LaurentSeries.coeff_neg_one_inv_mul_derivative_eq_order {F : Type*} [Field F] (y : F⸨X⸩) :
    (y⁻¹ * derivative F y).coeff (-1) = y.order := by
  obtain rfl | ne := eq_or_ne y 0
  · simp
  have start := startsWith_order y
  simpa [ne, inv_mul_eq_div] using (start.derivative.div start (by simpa)).coeff_eq
end
end
end

-- Lib.Modular.Expansions.LaurentSeries
section
open scoped LaurentSeries
namespace LaurentSeries
variable {R : Type*} [CommRing R] {φ : R⸨X⸩} {n : ℤ}
theorem exists_neg_le_orderTop_of_finite {ι : Type*} [Finite ι] (φ : ι → R⸨X⸩) :
    ∃ A : ℕ, ∀ i, (-A : ℤ) ≤ (φ i).orderTop := by
  choose A hA using fun i => exists_neg_le_orderTop (φ i)
  exact (Finite.exists_le A).imp fun a ha i => le_orderTop_mono (hA i) (by grind [ha i])
theorem le_orderTop_prod {ι : Type*} {s : Finset ι} {φ : ι → R⸨X⸩} {k : ι → ℤ}
    (hφ : ∀ i ∈ s, k i ≤ (φ i).orderTop) (le : n ≤ ∑ i ∈ s, k i) : n ≤ (∏ i ∈ s, φ i).orderTop :=
  (StartsWith.prod fun i hi => ⟨hφ i hi, rfl⟩).le_orderTop le
theorem hasSum_coeff_mul_ofPowerSeries [TopologicalSpace R] (φ : R⸨X⸩) (g : ℕ → R) (n : ℤ) :
    HasSum (fun m : ℕ => φ.coeff (n - m) * g m)
      ((φ * HahnSeries.ofPowerSeries ℤ R (.mk g)).coeff n) := by
  have sum := hasSum_coeff_mul (.ofPowerSeries ℤ R (.mk g)) φ n
  rw [← Nat.cast_injective.hasSum_iff (by rintro (_ | _) <;> simp [PowerSeries.coeff_coe])] at sum
  simpa [mul_comm, Function.comp_def] using sum
variable (e : ℕ) [NeZero e]
noncomputable def substXPow : R⸨X⸩ →ₐ[R] R⸨X⸩ where
  __ := HahnSeries.embDomainRingHom (.mulLeft (e : ℤ)) (mul_right_injective₀ (NeZero.ne _))
    fun _ _ ↦ mul_le_mul_iff_right₀ (mod_cast NeZero.pos e)
  commutes' c := by simpa only [algebraMap_eq_hahnSeriesC] using! HahnSeries.embDomainRingHom_C
theorem coeff_substXPow (f : R⸨X⸩) (n : ℤ) : (substXPow e f).coeff (e * n) = f.coeff n :=
  HahnSeries.embDomain_coeff
theorem coeff_substXPow_eq_ite (f : R⸨X⸩) (n : ℤ) :
    (substXPow e f).coeff n = if (e : ℤ) ∣ n then f.coeff (n / e) else 0 := by
  split_ifs with dvd
  · rw [← coeff_substXPow e f, Int.mul_ediv_cancel' dvd]
  · exact HahnSeries.embDomain_of_notMem_range fun ⟨m, eq⟩ ↦ dvd ⟨m, eq.symm⟩
theorem substXPow_coe (g : PowerSeries R) :
    substXPow e (g : R⸨X⸩) = g.expand e (NeZero.ne e) := by
  ext n
  obtain neg | nonneg := lt_or_ge n 0
  · simp [coeff_substXPow_eq_ite, PowerSeries.coeff_coe, neg,
      Int.ediv_neg_of_neg_of_pos neg (Nat.cast_pos.2 (NeZero.pos e))]
  · lift n to ℕ using nonneg
    simp only [coeff_substXPow_eq_ite, ← Int.natCast_ediv, Int.natCast_dvd_natCast,
      coeff_coe_powerSeries, PowerSeries.coeff_expand]
variable {e} in
theorem le_orderTop_substXPow_iff :
    (e * n : ℤ) ≤ (substXPow e φ).orderTop ↔ n ≤ φ.orderTop := by
  have order_eq : (substXPow e φ).orderTop = φ.orderTop.map ((e : ℤ) * ·) :=
    HahnSeries.orderTop_embDomain
  rw [order_eq, ← WithTop.map_coe ((e : ℤ) * ·), WithTop.map_le_iff _ (by simp [NeZero.pos e])]
theorem StartsWith.substXPow {n : ℤ} {c : R} (hφ : StartsWith φ n c) :
    StartsWith (substXPow e φ) (e * n) c where
  le := le_orderTop_substXPow_iff.2 hφ.le
  coeff_eq := by rw [coeff_substXPow, hφ.coeff_eq]
theorem StartsWith.rescale {g : PowerSeries R} {n : ℕ} {c : R} (hg : StartsWith (g : R⸨X⸩) n c)
    (ζ : R) : StartsWith (g.rescale ζ : R⸨X⸩) n (ζ ^ n * c) where
  le := le_orderTop_of_coeff_eq_zero hg.le fun _ _ ↦ by simp_all [PowerSeries.coeff_coe]
  coeff_eq := by simp [← hg.coeff_eq]
theorem mapRingHom_substXPow {S : Type*} [CommRing S] (ρ : R →+* S) (φ : R⸨X⸩) :
    mapRingHom ρ (substXPow e φ) = substXPow e (mapRingHom ρ φ) := by
  ext
  simp [coeff_substXPow_eq_ite, apply_ite ρ]
theorem pow_char_eq {p : ℕ} [Fact p.Prime] [CharP R p] (φ : R⸨X⸩) :
    φ ^ p = mapRingHom (frobenius R p) (substXPow p φ) := by
  have : CharP R⸨X⸩ p := charP_of_injective_ringHom HahnSeries.C_injective p
  have eq : frobenius R⸨X⸩ p = (mapRingHom (frobenius R p)).comp (substXPow p).toRingHom :=
    IsLocalization.ringHom_ext (.powers (PowerSeries.X (R := R))) <| RingHom.ext fun g ↦ by
      ext m
      simp [coe_algebraMap, frobenius_def, ← map_pow, ← g.map_frobenius_expand p (NeZero.ne p),
        substXPow_coe, PowerSeries.coeff_coe, PowerSeries.coeff_expand, NeZero.ne p]
  exact congr($eq φ)
end LaurentSeries
section
namespace Modular
end Modular
open Modular
open LaurentSeries
section Coefficients
variable {R : Type*} [CommRing R] {φ : R⸨X⸩}
noncomputable def Modular.coeffSubring (S : Subring R) : Subring R⸨X⸩ :=
  (mapRingHom S.subtype).range.copy {φ | ∀ n, φ.coeff n ∈ S} <| Set.ext fun _ =>
    ⟨fun mem => exists_mapRingHom_eq fun n => ⟨⟨_, mem n⟩, rfl⟩,
      fun ⟨g, eq⟩ n => eq ▸ (g.coeff n).2⟩
theorem Modular.coeffSubring_eq_range (S : Subring R) : coeffSubring S = (mapRingHom S.subtype).range :=
  Subring.copy_eq ..
theorem Modular.single_mem_coeffSubring {S : Subring R} (n : ℤ) {c : R} (hc : c ∈ S) :
    HahnSeries.single n c ∈ coeffSubring S :=
  fun m => by simp [HahnSeries.coeff_single, ite_mem, hc]
theorem Modular.smul_mem_coeffSubring {S : Subring R} {c : R} (hc : c ∈ S) (hφ : φ ∈ coeffSubring S) :
    c • φ ∈ coeffSubring S :=
  fun n => mul_mem hc (hφ n)
theorem Modular.ofPowerSeries_mem_coeffSubring {S : Subring R} {g : PowerSeries R}
    (hg : ∀ n, g.coeff n ∈ S) : HahnSeries.ofPowerSeries ℤ R g ∈ coeffSubring S :=
  fun n => by simp [PowerSeries.coeff_coe, ite_mem, hg]
theorem map_units_zpow {A K : Type*} [Ring A] [Field K] (f : A →+* K) (u : Aˣ) (k : ℤ) :
    f (u ^ k : Aˣ) = f u ^ k :=
  map_zpow (f.toMonoidHom.comp (Units.coeHom A)) u k
theorem LaurentSeries.StartsWith.zpow_mem_coeffSubring {K : Type*} [Field K] {S : Subring K}
    {φ : K⸨X⸩} {n : ℤ} {c : K} (start : StartsWith φ n c) (hφ : φ ∈ coeffSubring S) (k : ℤ)
    (inv : c⁻¹ ∈ S := by simp) (ne : c ≠ 0 := by simp) : φ ^ k ∈ coeffSubring S := by
  obtain ⟨g, rfl⟩ := (coeffSubring_eq_range S).le hφ
  obtain ⟨pole, rfl⟩ := start
  have start : StartsWith g n (g.coeff n) :=
    ⟨le_orderTop_of_coeff_eq_zero pole fun _ zero => Subtype.ext zero, rfl⟩
  obtain ⟨u, rfl⟩ : IsUnit g :=
    start.isUnit (.of_mul_eq_one ⟨_, inv⟩ (Subtype.ext (mul_inv_cancel₀ ne)))
  exact (coeffSubring_eq_range S).ge ⟨_, map_units_zpow ..⟩
theorem Modular.substXPow_mem_coeffSubring {S : Subring R} (e : ℕ) [NeZero e] (hφ : φ ∈ coeffSubring S) :
    substXPow e φ ∈ coeffSubring S :=
  fun n => by simp [coeff_substXPow_eq_ite, ite_mem, hφ _]
end Coefficients
open ZMod (stdAddChar)
variable {N : ℕ} [NeZero N]
theorem Modular.stdAddChar_natCast_mul (a : ℕ) [NeZero a] (t : ℤ) :
    stdAddChar (a * t : ZMod (N * a)) = stdAddChar (t : ZMod N) := by
  simp only [← Int.cast_natCast (R := ZMod _) a, ← Int.cast_mul, ZMod.stdAddChar_coe]
  exact congrArg _ (by push_cast; field [NeZero.ne (a : ℂ)])
theorem Modular.sum_stdAddChar (x : ZMod N) : ∑ t, stdAddChar (t * x) = if x = 0 then (N : ℂ) else 0 := by
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
theorem Modular.eq_zero_of_eq_stdAddChar_mul {t : ZMod N} (ht : t ≠ 0) {z : ℂ}
    (eigen : z = stdAddChar t * z) : z = 0 :=
  eq_zero_of_mul_eq_self_left
    (((ZMod.isPrimitive_stdAddChar N).zmod_char_eq_one_iff _ _).not.2 ht) eigen.symm
theorem Modular.stdAddChar_pow_eq_one (t : ZMod N) : stdAddChar t ^ N = 1 := by
  simp [← AddChar.map_nsmul_eq_pow]
variable (N) in
noncomputable def Modular.cyclotomicIntegers : Subring ℂ :=
  (Algebra.adjoin ℤ {z | z ^ N = 1}).toSubring
theorem Modular.stdAddChar_mem_cyclotomicIntegers (t : ZMod N) : stdAddChar t ∈ cyclotomicIntegers N :=
  Algebra.subset_adjoin (stdAddChar_pow_eq_one t)
theorem Modular.cyclotomicIntegers_le (O : ValuationSubring ℂ) : cyclotomicIntegers N ≤ O.toSubring :=
  Algebra.adjoin_le (S := subalgebraOfSubring O.toSubring) fun _ root =>
    (O.pow_mem_iff (NeZero.ne N)).1 (root.symm ▸ one_mem O)
end
end

-- Lib.CommAlg.Submodule.Pencil
section
open Module IntermediateField Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin Pointwise
section
namespace Submodule
end Submodule
open Submodule
section Span
variable {R S A : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring A] [Algebra R S]
  [Algebra R A] [Algebra S A] [IsScalarTower R S A]
variable (S) in
theorem Submodule.span_coe_mul (T T' : Submodule R A) :
    span S (T * T' : Submodule R A) = span S (T : Set A) * span S (T' : Set A) := by
  rw [span_mul_span, ← span_span_of_tower R S (_ * _), ← span_mul_span, span_eq, span_eq]
variable (S) in
theorem Submodule.span_coe_pow (T : Submodule R A) (l : ℕ) :
    span S (T ^ l : Submodule R A) = span S (T : Set A) ^ l := by
  rw [span_pow, ← span_span_of_tower R S (_ ^ _), ← span_pow, span_eq]
end Span
instance {R S V : Type*} [Semiring R] [Semiring S] [Module R S] [AddCommMonoid V] [Module R V]
    [Module S V] [IsScalarTower R S V] (U : Submodule R V) [Module.Finite R U] :
    Module.Finite S (span S (U : Set V)) :=
  .of_fg FG.of_finite.span
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {y : K} {T U : Submodule k K}
def Submodule.colonBy (U : Submodule k K) (y : K) : Submodule k K :=
  (span (Algebra.adjoin k {y}) (U : Set K)).restrictScalars k ⊓ U.comap (LinearMap.mulLeft k y)
theorem Submodule.finiteDimensional_colonBy (U : Submodule k K) [FiniteDimensional k U] (hy : y ≠ 0) :
    FiniteDimensional k (U.colonBy y) :=
  .of_injective ((LinearMap.mulLeft k y).restrict (q := U) fun _ ↦ And.right)
    fun _ _ eq ↦ Subtype.ext (mul_left_cancel₀ hy congr($eq))
theorem Submodule.one_le_colonBy (one : 1 ∈ U) (mem : y ∈ U) : 1 ≤ U.colonBy y :=
  one_le.2 ⟨subset_span one, by simpa⟩
theorem Submodule.mul_colonBy_le (T U : Submodule k K) : T * U.colonBy y ≤ (T * U).colonBy y :=
  mul_le.2 fun _ hf g ⟨mem, (product : y * g ∈ U)⟩ ↦
    ⟨(span_coe_mul _ T U).ge (mul_mem_mul (subset_span hf) mem),
      by simpa [mul_left_comm] using mul_mem_mul hf product⟩
theorem Valuation.max_mul_le_of_mem_colonBy {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [v.IsTrivialOn k] {γ : Γ} {f : K} (hf : f ∈ U.colonBy y)
    (bound : ∀ g ∈ U, v g ≤ γ) : max (v y) 1 * v f ≤ γ := by
  obtain regular | pole := le_total (v y) 1
  ·
    have polynomial (c : Algebra.adjoin k {y}) : v (algebraMap _ K c) ≤ 1 :=
      (RingHom.id K).apply_mem_of_mem_adjoin (S := v.valuationSubring) c.2
        (Valuation.IsTrivialOn.valuation_algebraMap_le_one v) (by simpa)
    simpa [regular] using v.le_of_mem_span hf.1 polynomial bound
  ·
    simpa [pole] using bound _ hf.2
theorem Submodule.finrank_colonBy_add (U : Submodule k K) [FiniteDimensional k U] (hy : Transcendental k y) :
    finrank k (U.colonBy y) + (U : Set K).finrank k⟮y⟯ = finrank k U := by
  let R := Algebra.adjoin k {y}
  let e : k[X] ≃ₐ[k] R := algEquivOfTranscendental k y hy
  have e_X : (e X : K) = y := congrArg Subtype.val (algEquivOfTranscendental_apply_X y hy)
  set M := span R (U : Set K)
  have : IsPrincipalIdealRing R := .of_surjective e e.surjective
  let ε : R →ₐ[k] k := (aeval 0).comp e.symm.toAlgHom
  algebraize [ε.toRingHom]
  have ker_ε : RingHom.ker ε = Ideal.span {e X} := Ideal.ext <| e.surjective.forall.2 <| by
    simp [ε, Ideal.mem_span_singleton, map_dvd_iff, X_dvd_iff, coeff_zero_eq_eval_zero]
  let π := (TensorProduct.mk R k M 1).restrictScalars k
  have π_eq_zero (x : M) : π x = 0 ↔ ∃ z ∈ M, y * z = x := by
    have ker_π : (TensorProduct.mk R k M 1).ker = RingHom.ker ε • ⊤ :=
      TensorProduct.ker_mk_one fun c ↦ ⟨_, ε.commutes c⟩
    rw [ker_ε, ideal_span_singleton_smul] at ker_π
    exact (SetLike.ext_iff.1 ker_π x).trans
      (by simp [mem_smul_pointwise_iff_exists, Subtype.ext_iff, Subalgebra.smul_def, e_X])
  let ι : U →ₗ[k] M := U.inclusionSpan R
  have onto : (π ∘ₗ ι).range = ⊤ := by
    have spans : span k (π '' Set.range ι) = ⊤ :=
      (baseChange_span ..).symm.trans (by rw [U.span_range_inclusionSpan R, baseChange_top])
    rwa [← Set.range_comp, ← LinearMap.coe_comp, ← LinearMap.coe_range, span_eq] at spans
  have kernel : (U.colonBy y).map (LinearMap.mulLeft k y) = (π ∘ₗ ι).ker.map U.subtype := by
    rw [colonBy, ← map_inf_eq_map_inf_comap]
    ext
    simp [π_eq_zero, ι, M, R]
  have nullity : finrank k (U.colonBy y) = finrank k (π ∘ₗ ι).ker := by
    rw [← finrank_map_subtype_eq, ← kernel]
    exact (equivMapOfInjective _ (mul_right_injective₀ hy.ne_zero) _).finrank_eq
  have rank : (U : Set K).finrank k⟮y⟯ = finrank k (π ∘ₗ ι).range := by
    have : Module.Flat R k⟮y⟯ := IsLocalization.flat _ (nonZeroDivisors R)
    rw [Set.finrank, onto, finrank_top, finrank_baseChange, finrank_span_eq_finrank_span R k⟮y⟯]
  rw [rank, nullity, add_comm, LinearMap.finrank_range_add_finrank_ker]
instance [FiniteDimensional k T] [FiniteDimensional k U] : FiniteDimensional k ↥(T * U) :=
  .of_fg (.mul .of_finite .of_finite)
instance [FiniteDimensional k T] (l : ℕ) : FiniteDimensional k ↥(T ^ l) :=
  .of_fg (.pow .of_finite l)
theorem Submodule.finrank_pow_mul_add_le (hy : Transcendental k y) [FiniteDimensional k T]
    [FiniteDimensional k U] (le : T ≤ U.colonBy y) (l : ℕ) (Z : Submodule k K)
    [FiniteDimensional k Z] :
    finrank k ↥(T ^ l * Z) + l * (↑(T ^ l * Z) : Set K).finrank k⟮y⟯ ≤
      finrank k ↥(U ^ l * Z) := by
  induction l generalizing Z with
  | zero => rw [pow_zero, pow_zero, zero_mul, add_zero]
  | succ l ih =>
  let V := T ^ l * (U * Z)
  have := V.finiteDimensional_colonBy hy.ne_zero
  have step : T ^ (l + 1) * Z ≤ V.colonBy y := by
    grw [show V = T ^ l * Z * U by ring, ← mul_colonBy_le, ← le, pow_succ, mul_right_comm]
  have rank_le : (↑(T ^ (l + 1) * Z) : Set K).finrank k⟮y⟯ ≤ (V : Set K).finrank k⟮y⟯ :=
    finrank_mono (span_le.2 fun _ hf ↦ span_subset_span (Algebra.adjoin k {y}) _ _ (step hf).1)
  have rest : finrank k V + l * (V : Set K).finrank k⟮y⟯ ≤ finrank k ↥(U ^ l * (U * Z)) :=
    ih (U * Z)
  grw [finrank_mono step, rank_le, pow_succ, mul_assoc]
  linarith [V.finrank_colonBy_add hy]
theorem Submodule.pow_mul_finrank_le_of_algebraicIndependent {k K : Type} [Field k] [Field K] [Algebra k K]
    {n l : ℕ} (hl : l ≠ 0)
    {z : Fin n → K} (hz : AlgebraicIndependent k z) {H : Submodule k K} [FiniteDimensional k H]
    (one : 1 ∈ H) (mem : ∀ i, z i ∈ H) (W : Submodule k K) [FiniteDimensional k W] :
    l ^ n * finrank k W ≤ finrank k ↥((W * H ^ n) ^ l) := by
  induction n generalizing k with
  | zero =>
    obtain rfl | ⟨f, hf, ne⟩ := (eq_or_ne W ⊥).imp_right exists_mem_ne_zero_of_ne_bot
    · simp
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 hl.pos
    rw [pow_zero, pow_zero, mul_one, one_mul, pow_succ,
      ← finrank_span_singleton_mul (pow_ne_zero l ne)]
    exact finrank_mono (by grw [(span_singleton_le_iff_mem ..).2 (pow_mem_pow W hf l)])
  | succ n on_member =>
  have hy : Transcendental k (z 0) := hz.transcendental 0
  have tail : AlgebraicIndependent k⟮z 0⟯ (z ∘ Fin.succ) := by
    rw [algebraicIndependent_adjoin_iff, ← Set.image_singleton (f := z)]
    exact (hz.adjoin_of_disjoint (s := {0}) disjoint_compl_right).comp
      (fun i : Fin n ↦ ⟨i.succ, i.succ_ne_zero⟩)
      fun _ _ eq ↦ Fin.succ_injective n congr($eq)
  set y := z 0
  suffices bound : ∀ (U : Submodule k K) [FiniteDimensional k U], W ≤ U.colonBy y →
      l ^ (n + 1) * finrank k W ≤ finrank k ↥((U * H ^ n) ^ l) by
    rw [pow_succ' H, ← mul_assoc]
    exact bound (W * H) (by grw [← mul_colonBy_le, ← one_le_colonBy one (mem 0), mul_one])
  induction eq : finrank k W using Nat.strong_induction_on generalizing W with | _ N ih =>
  subst eq
  intro U _ le
  let W' := W.colonBy y
  have := W.finiteDimensional_colonBy hy.ne_zero
  let ρ := (W : Set K).finrank k⟮y⟯
  have split : finrank k W' + ρ = finrank k W := W.finrank_colonBy_add hy
  obtain zero | pos := ρ.eq_zero_or_pos
  · rw [W.eq_bot_iff.2 (span_eq_bot.1 (finrank_eq_zero.1 zero))]
    simp
  let T := (W * H ^ n) ^ l
  have rank : l ^ n * ρ ≤ (T : Set K).finrank k⟮y⟯ := by
    rw [Set.finrank, span_coe_pow, span_coe_mul, span_coe_pow]
    exact on_member tail (subset_span one) (fun i ↦ subset_span (mem _)) _
  calc l ^ (n + 1) * finrank k W = l ^ (n + 1) * finrank k W' + l * (l ^ n * ρ) := by
        rw [← split]; ring
    _ ≤ finrank k T + l * (T : Set K).finrank k⟮y⟯ := by
      grw [ih _ (by omega) W' rfl W le_rfl, rank]
    _ ≤ finrank k ↥((U * H ^ n) ^ l) := by
      rw [show T = W ^ l * (H ^ n) ^ l from mul_pow .., mul_pow U]
      exact finrank_pow_mul_add_le hy le l _
end
end

-- Lib.Valuation.LinearAlgebra.EigenProjection
section
open AbsoluteValue
namespace Matrix
variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {v : AbsoluteValue K ℝ}
  [Fact (IsNonarchimedean v)] {A : Matrix ι ι K} {a : K} {c : ℝ}
theorem abs_le_matrixNorm_of_mem_spectrum (ha : a ∈ spectrum K A) : v a ≤ v.matrixNorm A := by
  obtain ⟨x, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
  refine le_of_mul_le_mul_right ?_ (v.supNorm_pos ne)
  grw [← supNorm_smul, ← eigen, supNorm_mulVec_le]
theorem IsDiagonalizable.matrixNorm_eigenProj_le [DecidableEq K] {κ : Type} {s : Finset κ}
    {μ : κ → K} (hA : A.IsDiagonalizable (μ '' s)) (A_le : v.matrixNorm A ≤ c)
    (μ_le : ∀ i, v (μ i) ≤ c) (a : K) :
    v.matrixNorm (A.eigenProj a) ≤ ∏ i ∈ s with μ i ≠ a, c / v (a - μ i) := by
  obtain ⟨P, d, rfl⟩ := hA.exists_eq_conjDiagonal
  let f (i : κ) : ι → K := (a - μ i)⁻¹ • (d - μ i • 1)
  have product : Set.indicator {a} 1 ∘ d = ∏ i ∈ s with μ i ≠ a, f i := funext fun j ↦ by
    obtain eq | other := eq_or_ne (d j) a
    ·
      simp +contextual [f, eq, Finset.prod_eq_one, sub_eq_zero, eq_comm (a := a)]
    ·
      obtain ⟨i, hi : i ∈ s, eq⟩ := hA.spectrum_subset (a := d j) (by simp)
      simp [f, other, Finset.prod_eq_zero (i := i), hi, eq]
  rw [eigenProj, applyFun_conjDiagonal, product]
  calc _ ≤ ∏ i ∈ s with μ i ≠ a, v.matrixNorm (conjDiagonal P (f i)) :=
        Finset.le_prod_of_submultiplicative_of_nonneg (fun d ↦ v.matrixNorm (conjDiagonal P d))
          (fun _ ↦ matrixNorm_nonneg) (by simp [matrixNorm_one_le])
          (by simp [matrixNorm_mul_le]) _ f
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ matrixNorm_nonneg) fun i _ ↦ by
        simp only [f, map_smul, map_sub, map_one, matrixNorm_smul, map_inv₀]
        grw [matrixNorm_sub_le_max, A_le, matrixNorm_smul, matrixNorm_one_le, mul_one, μ_le,
          max_self, inv_mul_eq_div]
theorem matrixNorm_eigenProj_conjDiagonal_le [DecidableEq K] {P : GL ι K} {d : ι → K}
    (le : v.matrixNorm (conjDiagonal P d) ≤ c) (a : K) :
    v.matrixNorm ((conjDiagonal P d).eigenProj a) ≤ ∏ i with d i ≠ a, c / v (a - d i) :=
  (isDiagonalizable_conjDiagonal P d _).matrixNorm_eigenProj_le le
    (fun i ↦ (abs_le_matrixNorm_of_mem_spectrum (by simp)).trans le) a
theorem matrixNorm_eigenProj_conjDiagonal_le_pow {P : GL ι K} {d : ι → K} {r : ℝ}
    (le : v.matrixNorm (conjDiagonal P d) ≤ c) (hc : 1 ≤ c) (hr : 1 ≤ r)
    (gap : a ∈ Set.range d → ∀ i, d i ≠ a → r⁻¹ ≤ v (d i - a)) :
    v.matrixNorm ((conjDiagonal P d).eigenProj a) ≤ (c * r) ^ Fintype.card ι := by
  classical
  by_cases! occurs : a ∉ Set.range d
  ·
    have zero : Set.indicator {a} 1 ∘ d = (0 : ι → K) :=
      funext fun i ↦ Set.indicator_of_notMem (fun eq ↦ occurs ⟨i, eq⟩) _
    rw [eigenProj, applyFun_conjDiagonal, zero, map_zero]
    exact (v.matrixNorm_le_iff (by positivity)).2 fun _ _ ↦ by simpa using by positivity
  calc _ ≤ ∏ i with d i ≠ a, c / v (a - d i) := matrixNorm_eigenProj_conjDiagonal_le le a
    _ ≤ ∏ i with d i ≠ a, c / r⁻¹ := by
        gcongr with i hi
        exact (gap occurs i (by simpa using hi)).trans_eq (v.map_sub ..)
    _ ≤ _ := by
        grw [div_inv_eq_mul, Finset.prod_const, Finset.card_le_univ]
        exact one_le_mul_of_one_le_of_one_le hc hr
end Matrix
end

-- Lib.Valuation.Polynomial.Symmetric
section
open Finset
namespace Finset
variable {R : Type*} [CommRing R] {s : Finset R}
theorem esymm_val (s : Finset R) (j : ℕ) :
    s.val.esymm j = ∑ t ∈ s.powersetCard j, ∏ x ∈ t, x := by
  simpa using esymm_map_val id s j
theorem map_esymm_mem_graded {S σ : Type*} [CommRing S] [SetLike σ S] [AddSubmonoidClass σ S]
    (A : ℕ → σ) [SetLike.GradedMonoid A] (f : R →+* S) {d : ℕ} (mem : ∀ x ∈ s, f x ∈ A d) (j : ℕ) :
    f (s.val.esymm j) ∈ A (d * j) := by
  simp only [esymm_val, map_sum, map_prod]
  refine sum_mem fun t ht ↦ ?_
  obtain ⟨subset, rfl⟩ := mem_powersetCard.1 ht
  simpa [mul_comm] using SetLike.prod_mem_graded A _ f fun x hx ↦ mem x (subset hx)
theorem smul_esymm {G : Type*} [Group G] [MulSemiringAction G R] (g : G)
    (mapsTo : ∀ x ∈ s, g • x ∈ s) (j : ℕ) : g • s.val.esymm j = s.val.esymm j := by
  have permutes : s.map (MulAction.toPerm g).toEmbedding = s :=
    map_eq_of_subset (by simpa [subset_iff, -mem_map_equiv] using mapsTo)
  conv_rhs => rw [← permutes, map_val, esymm_map_val]
  simp [esymm_val, smul_sum, smul_prod']
end Finset
namespace Valuation
variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ)
open Polynomial in
theorem exists_pow_le_map_esymm {s : Multiset R} {x : R} (mem : x ∈ s) :
    ∃ j ∈ Icc 1 s.card, v x ^ j ≤ v (s.esymm j) := by
  obtain zero | pos := eq_zero_or_pos (v x)
  · exact ⟨1, mem_Icc.2 ⟨le_rfl, Multiset.card_pos_iff_exists_mem.2 ⟨x, mem⟩⟩, by simp [zero]⟩
  by_contra! lt
  set n := s.card
  let t (i) := (-1) ^ (i + 1) * (s.esymm (i + 1) * x ^ (n - (i + 1)))
  have root : (s.map (X - C ·)).prod.IsRoot x :=
    dvd_iff_isRoot.1 (Multiset.dvd_prod (Multiset.mem_map_of_mem _ mem))
  have vieta : ∑ i ∈ range n, t i = -x ^ n := by
    simpa [s.prod_X_sub_X_eq_sum_esymm, eval_finsetSum, sum_range_succ', add_eq_zero_iff_eq_neg]
      using root
  have small (i) (hi : i ∈ range n) : v (t i) < v x ^ n := by
    simpa [t, pow_mul_pow_sub _ (mem_range.1 hi)] using
      mul_lt_mul_of_pos_right (lt (i + 1) (by simpa using hi)) (pow_pos pos (n - (i + 1)))
  simpa [vieta] using v.map_sum_lt (pow_pos pos n).ne' small
theorem forall_le_iff_map_esymm_le {s : Multiset R} {γ : Γ} :
    (∀ x ∈ s, v x ≤ γ) ↔ ∀ j : ℕ, v (s.esymm j) ≤ γ ^ j := by
  refine ⟨fun le (j : ℕ) ↦ multiset_sum_mem (S := v.leAddSubgroup (γ ^ j)) _ ?_,
    fun le x mem ↦ ?_⟩
  ·
    simp only [Multiset.forall_mem_map_iff, Multiset.mem_powersetCard]
    rintro t ⟨sub, rfl⟩
    simpa [map_multiset_prod] using Multiset.prod_le_pow_card (t.map v) γ
      (by simpa using fun x hx ↦ le x (Multiset.mem_of_le sub hx))
  · obtain ⟨j, hj, bound⟩ := v.exists_pow_le_map_esymm mem
    exact le_of_pow_le_pow_left₀ (by grind) zero_le (bound.trans (le j))
end Valuation
end
