import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.BaseRingAndMonic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Coprime.Basic

namespace Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112

/-!
# Generic Fiber Side Restriction (`lem:restriction`)

Original formalization of Section 6 (`lem:restriction` and side spaces)
from the CC BY 4.0 paper:
Claude Fable 5.2, ChatGPT-6 Pro, GPT-6.2 Astra, GPT-6.3 Astra, and Tomoya Kobayashi,
Weakly F-regular local domains that are not strongly F-regular: Applications to
localization at one element, test ideals, and uniformity for Frobenius powers (December 2026).

We work over the characteristic-2 fraction field `K = (ZMod 2)[t]_{(t)}[1/t]` in
`SK = P3 K = K[x, y, z]` and establish:
1. The spaces `V d m` and univariate side spaces `WZ d s` / `W d s`, with `finrank_W`.
2. Dehomogenization homomorphisms `evalSideX`, `evalSideY`, `evalSideZ` and the
   multiplicative restriction map `rho d m : V d m →ₗ[K] W d m`.
3. `lem:restriction`: `ker_rho`, exact dimension `finrank_V`, surjectivity `rho_surjective`,
   and surjectivity `nfMap_surjective` of the triple normal-form projection.
-/

/-!
## Part 1: Characteristic-2 helpers, exponent tuples, `V d m`, and `WZ d s` / `W d s`
-/

/-- Ambient 3-variable polynomial ring `K[x, y, z]` on the generic fiber. -/
abbrev SK : Type := P3 K

theorem char2_add_self_K (a : K) : a + a = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc
    a + a = (2 : K) * a := by ring
    _ = 0 * a := by rw [h2]
    _ = 0 := zero_mul a

theorem char2_neg_K (a : K) : -a = a :=
  neg_eq_of_add_eq_zero_right (char2_add_self_K a)

theorem char2_poly_ext {p q : Polynomial K}
    (h : ∀ n : ℕ, p.coeff n = q.coeff n) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

theorem char2_add_self_poly (p : Polynomial K) : p + p = 0 := by
  apply char2_poly_ext
  intro n
  rw [Polynomial.coeff_add, Polynomial.coeff_zero, char2_add_self_K]

theorem char2_neg_poly (p : Polynomial K) : -p = p :=
  neg_eq_of_add_eq_zero_right (char2_add_self_poly p)

theorem char2_add_pow_two_pow_poly (p q : Polynomial K) (e : ℕ) :
    (p + q) ^ (2 ^ e) = p ^ (2 ^ e) + q ^ (2 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, pow_mul]
    have hsq : ∀ u v : Polynomial K, (u + v) ^ 2 = u ^ 2 + v ^ 2 := by
      intro u v
      calc
        (u + v) ^ 2 = u ^ 2 + v ^ 2 + (u * v + u * v) := by ring
        _ = u ^ 2 + v ^ 2 + 0 := by rw [char2_add_self_poly]
        _ = u ^ 2 + v ^ 2 := add_zero _
    exact hsq _ _

theorem finrank_range_add_ker_sub_sub {R : Type*} [DivisionRing R]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {S₁ : Submodule R M₁} [Module.Finite R S₁] {S₂ : Submodule R M₂}
    (f : S₁ →ₗ[R] S₂) :
    Module.finrank R (LinearMap.range f) + Module.finrank R (LinearMap.ker f) =
      Module.finrank R S₁ :=
  LinearMap.finrank_range_add_finrank_ker f

theorem finrank_range_add_ker_sub_mod {R : Type*} [DivisionRing R]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {S₁ : Submodule R M₁} [Module.Finite R S₁]
    (f : S₁ →ₗ[R] M₂) :
    Module.finrank R (LinearMap.range f) + Module.finrank R (LinearMap.ker f) =
      Module.finrank R S₁ :=
  LinearMap.finrank_range_add_finrank_ker f

theorem finrank_range_add_ker_prod_sub {R : Type*} [DivisionRing R]
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    {S₁ : Submodule R M₁} {S₂ : Submodule R M₂} {S₃ : Submodule R M₃}
    [Module.Finite R S₁] [Module.Finite R S₂]
    (f : S₁ × S₂ →ₗ[R] S₃) :
    Module.finrank R (LinearMap.range f) + Module.finrank R (LinearMap.ker f) =
      Module.finrank R (S₁ × S₂) :=
  LinearMap.finrank_range_add_finrank_ker f

theorem finrank_prod_sub {R : Type*} [DivisionRing R]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {S₁ : Submodule R M₁} {S₂ : Submodule R M₂}
    [Module.Finite R S₁] [Module.Finite R S₂] :
    Module.finrank R (S₁ × S₂) = Module.finrank R S₁ + Module.finrank R S₂ :=
  Module.finrank_prod

theorem eq_top_of_finrank_eq_sub {R : Type*} [DivisionRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    {S₀ : Submodule R M} [Module.Finite R S₀]
    {S : Submodule R S₀}
    (h : Module.finrank R S = Module.finrank R S₀) : S = ⊤ :=
  Submodule.eq_top_of_finrank_eq h

theorem eq_top_of_finrank_eq_mod {R : Type*} [DivisionRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {S : Submodule R M}
    (h : Module.finrank R S = Module.finrank R M) : S = ⊤ :=
  Submodule.eq_top_of_finrank_eq h

/-- Construct a `Fin 3 →₀ ℕ` exponent vector from `(α, β, γ)`. -/
noncomputable def mkExp (α β γ : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.cons α (Finsupp.cons β (Finsupp.cons γ (0 : Fin 0 →₀ ℕ)))

@[simp]
theorem mkExp_zero (α β γ : ℕ) : mkExp α β γ 0 = α := rfl

@[simp]
theorem mkExp_one (α β γ : ℕ) : mkExp α β γ 1 = β := rfl

@[simp]
theorem mkExp_two (α β γ : ℕ) : mkExp α β γ 2 = γ := rfl

theorem eq_mkExp_iff (μ : Fin 3 →₀ ℕ) (α β γ : ℕ) :
    μ = mkExp α β γ ↔ μ 0 = α ∧ μ 1 = β ∧ μ 2 = γ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;> simp [h0, h1, h2]

theorem mkExp_add (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℕ) :
    mkExp α₁ β₁ γ₁ + mkExp α₂ β₂ γ₂ = mkExp (α₁ + α₂) (β₁ + β₂) (γ₁ + γ₂) := by
  ext i
  fin_cases i <;> simp [Finsupp.add_apply]

theorem mkExp_inj {α₁ β₁ γ₁ α₂ β₂ γ₂ : ℕ}
    (h : mkExp α₁ β₁ γ₁ = mkExp α₂ β₂ γ₂) : α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg (fun u : Fin 3 →₀ ℕ => u 0) h
  · simpa using congrArg (fun u : Fin 3 →₀ ℕ => u 1) h
  · simpa using congrArg (fun u : Fin 3 →₀ ℕ => u 2) h

theorem monomial_eq_mul (μ : Fin 3 →₀ ℕ) (c : K) :
    MvPolynomial.monomial μ c = MvPolynomial.C c * xVar ^ (μ 0) * yVar ^ (μ 1) * zVar ^ (μ 2) := by
  rw [MvPolynomial.monomial_eq]
  have hprod : (μ.prod fun n e => (MvPolynomial.X n : SK) ^ e) =
      ∏ i : Fin 3, (MvPolynomial.X i : SK) ^ (μ i) := by
    rw [Finsupp.prod]
    exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hprod, Fin.prod_univ_three]
  simp [xVar, yVar, zVar, mul_assoc]

theorem deltaVar_eq_monomial : (deltaVar : SK) = MvPolynomial.monomial (mkExp 1 1 1) 1 := by
  rw [monomial_eq_mul]
  simp [deltaVar]

theorem fin3_weight_eq (μ : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) μ = μ 0 + μ 1 + μ 2 := by
  change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) μ = μ 0 + μ 1 + μ 2
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_apply]
  have hsum : ∑ i ∈ μ.support, μ i = ∑ i : Fin 3, μ i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      Finsupp.notMem_support_iff.mp hi
  rw [hsum, Fin.sum_univ_three]

theorem isHomogeneous_iff_sum {d : ℕ} {f : SK} :
    f.IsHomogeneous d ↔ ∀ μ : Fin 3 →₀ ℕ, f.coeff μ ≠ 0 → μ 0 + μ 1 + μ 2 = d := by
  constructor
  · intro hf μ hμ
    rw [← fin3_weight_eq]
    exact hf hμ
  · intro hf μ hμ
    rw [fin3_weight_eq]
    exact hf μ hμ

@[simp]
theorem cyc_K_C (c : K) : cyc K (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [cyc]

@[simp]
theorem cyc_symm_C (c : K) : (cyc K).symm (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [cyc]

@[simp]
theorem mapDomain_fin3Cycle_zero (μ : Fin 3 →₀ ℕ) :
    (μ.mapDomain fin3Cycle) 0 = μ 2 := by
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

@[simp]
theorem mapDomain_fin3Cycle_one (μ : Fin 3 →₀ ℕ) :
    (μ.mapDomain fin3Cycle) 1 = μ 0 := by
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

@[simp]
theorem mapDomain_fin3Cycle_two (μ : Fin 3 →₀ ℕ) :
    (μ.mapDomain fin3Cycle) 2 = μ 1 := by
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

theorem mapDomain_fin3Cycle_mkExp (α β γ : ℕ) :
    (mkExp α β γ).mapDomain fin3Cycle = mkExp γ α β := by
  ext i
  fin_cases i <;> simp

theorem mapDomain_fin3Cycle_symm_mkExp (α β γ : ℕ) :
    (mkExp α β γ).mapDomain fin3Cycle.symm = mkExp β γ α := by
  ext i
  fin_cases i <;> simp

theorem cyc_symm_deltaVar : (cyc K).symm (deltaVar : SK) = deltaVar :=
  ((cyc K).symm_apply_eq).mpr cyc_deltaVar.symm

theorem mem_Jz_pow_iff_cyc_mem_Jx_pow (n : ℕ) (f : SK) :
    f ∈ Jz tK ^ n ↔ cyc K f ∈ Jx tK ^ n := by
  rw [mem_Jz_pow_iff_symm_mem_Jy_pow, mem_Jy_pow_iff_symm_mem_Jx_pow]
  have h : (cyc K).symm ((cyc K).symm f) = cyc K f := by
    apply (cyc K).injective
    apply (cyc K).injective
    simp [cyc_cube]
  rw [h]

/-- The `K`-vector space `V(d, m) = J_x^m ∩ J_y^m ∩ J_z^m ∩ (S_K)_{d + 3m}`. -/
noncomputable def V (d m : ℕ) : Submodule K SK :=
  (Jx tK ^ m ⊓ Jy tK ^ m ⊓ Jz tK ^ m).restrictScalars K ⊓
    MvPolynomial.homogeneousSubmodule (Fin 3) K (d + 3 * m)

theorem mem_V_iff {d m : ℕ} {f : SK} :
    f ∈ V d m ↔
      f ∈ Jx tK ^ m ∧ f ∈ Jy tK ^ m ∧ f ∈ Jz tK ^ m ∧ f.IsHomogeneous (d + 3 * m) := by
  simp only [V, Submodule.mem_inf, Submodule.restrictScalars_mem,
    MvPolynomial.mem_homogeneousSubmodule]
  tauto

theorem V_zero_eq (d : ℕ) : V d 0 = MvPolynomial.homogeneousSubmodule (Fin 3) K d := by
  ext f
  simp [mem_V_iff]

theorem cyc_mem_V {d m : ℕ} {f : SK} (hf : f ∈ V d m) : cyc K f ∈ V d m := by
  rcases mem_V_iff.mp hf with ⟨hx, hy, hz, hH⟩
  rw [mem_V_iff]
  refine ⟨?_, ?_, ?_, cyc_isHomogeneous hH⟩
  · exact (mem_Jz_pow_iff_cyc_mem_Jx_pow m f).mp hz
  · rw [mem_Jy_pow_iff_symm_mem_Jx_pow, AlgEquiv.symm_apply_apply]
    exact hx
  · rw [mem_Jz_pow_iff_symm_mem_Jy_pow, AlgEquiv.symm_apply_apply]
    exact hy

theorem cyc_symm_mem_V {d m : ℕ} {f : SK} (hf : f ∈ V d m) : (cyc K).symm f ∈ V d m := by
  have h2 := cyc_mem_V (cyc_mem_V hf)
  have heq : cyc K (cyc K f) = (cyc K).symm f := by
    apply (cyc K).injective
    simp [cyc_cube]
  rwa [heq] at h2

theorem mul_mem_V {d₁ m₁ d₂ m₂ : ℕ} {f g : SK} (hf : f ∈ V d₁ m₁) (hg : g ∈ V d₂ m₂) :
    f * g ∈ V (d₁ + d₂) (m₁ + m₂) := by
  rcases mem_V_iff.mp hf with ⟨hx₁, hy₁, hz₁, hH₁⟩
  rcases mem_V_iff.mp hg with ⟨hx₂, hy₂, hz₂, hH₂⟩
  rw [mem_V_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pow_add]; exact Ideal.mul_mem_mul hx₁ hx₂
  · rw [pow_add]; exact Ideal.mul_mem_mul hy₁ hy₂
  · rw [pow_add]; exact Ideal.mul_mem_mul hz₁ hz₂
  · have hdeg : (d₁ + 3 * m₁) + (d₂ + 3 * m₂) = (d₁ + d₂) + 3 * (m₁ + m₂) := by omega
    rw [← hdeg]
    exact hH₁.mul hH₂

theorem pow_mem_V {d m : ℕ} {f : SK} (hf : f ∈ V d m) (k : ℕ) :
    f ^ k ∈ V (k * d) (k * m) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul, zero_mul, mem_V_iff]
    refine ⟨by simp, by simp, by simp, ?_⟩
    simpa using MvPolynomial.isHomogeneous_one (Fin 3) K
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact mul_mem_V ih hf

theorem xVar_isHomogeneous : (xVar : SK).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X K 0

theorem yVar_isHomogeneous : (yVar : SK).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X K 1

theorem zVar_isHomogeneous : (zVar : SK).IsHomogeneous 1 :=
  MvPolynomial.isHomogeneous_X K 2

theorem deltaVar_isHomogeneous : (deltaVar : SK).IsHomogeneous 3 := by
  unfold deltaVar
  have h := (xVar_isHomogeneous.mul yVar_isHomogeneous).mul zVar_isHomogeneous
  simpa using h

theorem deltaVar_mem_V : (deltaVar : SK) ∈ V 0 1 := by
  rw [mem_V_iff, pow_one, pow_one, pow_one]
  have hx : (xVar : SK) ∈ Jx tK := Ideal.subset_span (by simp)
  have hy : (yVar : SK) ∈ Jy tK := Ideal.subset_span (by simp)
  have hz : (zVar : SK) ∈ Jz tK := Ideal.subset_span (by simp)
  refine ⟨?_, ?_, ?_, by simpa using deltaVar_isHomogeneous⟩
  · unfold deltaVar
    rw [mul_assoc]
    exact Ideal.mul_mem_right _ _ hx
  · unfold deltaVar
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hy)
  · unfold deltaVar
    exact Ideal.mul_mem_left _ _ hz

theorem deltaVar_mul_mem_V {d m : ℕ} {g : SK} (hg : g ∈ V d m) :
    deltaVar * g ∈ V d (m + 1) := by
  have h := mul_mem_V deltaVar_mem_V hg
  have hd : 0 + d = d := zero_add d
  have hm : 1 + m = m + 1 := Nat.add_comm 1 m
  rwa [hd, hm] at h

theorem xVar_pow_mul_mem_V {d m q : ℕ} {g : SK} (hg : g ∈ V d m) :
    xVar ^ q * g ∈ V (d + q) m := by
  rcases mem_V_iff.mp hg with ⟨hx, hy, hz, hH⟩
  rw [mem_V_iff]
  refine ⟨Ideal.mul_mem_left _ _ hx, Ideal.mul_mem_left _ _ hy, Ideal.mul_mem_left _ _ hz, ?_⟩
  have hdeg : 1 * q + (d + 3 * m) = (d + q) + 3 * m := by omega
  rw [← hdeg]
  exact (xVar_isHomogeneous.pow q).mul hH

theorem yVar_pow_mul_mem_V {d m q : ℕ} {g : SK} (hg : g ∈ V d m) :
    yVar ^ q * g ∈ V (d + q) m := by
  rcases mem_V_iff.mp hg with ⟨hx, hy, hz, hH⟩
  rw [mem_V_iff]
  refine ⟨Ideal.mul_mem_left _ _ hx, Ideal.mul_mem_left _ _ hy, Ideal.mul_mem_left _ _ hz, ?_⟩
  have hdeg : 1 * q + (d + 3 * m) = (d + q) + 3 * m := by omega
  rw [← hdeg]
  exact (yVar_isHomogeneous.pow q).mul hH

theorem zVar_pow_mul_mem_V {d m q : ℕ} {g : SK} (hg : g ∈ V d m) :
    zVar ^ q * g ∈ V (d + q) m := by
  rcases mem_V_iff.mp hg with ⟨hx, hy, hz, hH⟩
  rw [mem_V_iff]
  refine ⟨Ideal.mul_mem_left _ _ hx, Ideal.mul_mem_left _ _ hy, Ideal.mul_mem_left _ _ hz, ?_⟩
  have hdeg : 1 * q + (d + 3 * m) = (d + q) + 3 * m := by omega
  rw [← hdeg]
  exact (zVar_isHomogeneous.pow q).mul hH

/-- The side space `W(d, s)` for integer shift `s : ℤ`: triples `(px, py, pz)` of degree `≤ d`
    satisfying the cyclic corner compatibility equations in characteristic 2. -/
noncomputable def WZ (d : ℕ) (s : ℤ) :
    Submodule K (Polynomial K × Polynomial K × Polynomial K) :=
  { carrier :=
      {p | (∀ k > d, p.1.coeff k = 0) ∧
           (∀ k > d, p.2.1.coeff k = 0) ∧
           (∀ k > d, p.2.2.coeff k = 0) ∧
           p.2.1.coeff d = tK ^ s * p.1.coeff 0 ∧
           p.2.2.coeff d = tK ^ s * p.2.1.coeff 0 ∧
           p.1.coeff d = tK ^ s * p.2.2.coeff 0},
    zero_mem' := by simp, add_mem' := by
      rintro ⟨px₁, py₁, pz₁⟩ ⟨px₂, py₂, pz₂⟩
        ⟨hx₁, hy₁, hz₁, gxy₁, gyz₁, gzx₁⟩ ⟨hx₂, hy₂, hz₂, gxy₂, gyz₂, gzx₂⟩
      refine ⟨fun k hk => by simp [hx₁ k hk, hx₂ k hk],
        fun k hk => by simp [hy₁ k hk, hy₂ k hk],
        fun k hk => by simp [hz₁ k hk, hz₂ k hk],
        by simp [gxy₁, gxy₂, mul_add],
        by simp [gyz₁, gyz₂, mul_add],
        by simp [gzx₁, gzx₂, mul_add]⟩,
    smul_mem' := by
      rintro c ⟨px, py, pz⟩ ⟨hx, hy, hz, gxy, gyz, gzx⟩
      refine ⟨fun k hk => by simp [hx k hk],
        fun k hk => by simp [hy k hk],
        fun k hk => by simp [hz k hk],
        by simp [gxy]; ring,
        by simp [gyz]; ring,
        by simp [gzx]; ring⟩ }

theorem mem_WZ_iff {d : ℕ} {s : ℤ} {p : Polynomial K × Polynomial K × Polynomial K} :
    p ∈ WZ d s ↔
      (∀ k > d, p.1.coeff k = 0) ∧
      (∀ k > d, p.2.1.coeff k = 0) ∧
      (∀ k > d, p.2.2.coeff k = 0) ∧
      p.2.1.coeff d = tK ^ s * p.1.coeff 0 ∧
      p.2.2.coeff d = tK ^ s * p.2.1.coeff 0 ∧
      p.1.coeff d = tK ^ s * p.2.2.coeff 0 := Iff.rfl

/-- The side space `W(d, s)` for natural-number shift `s : ℕ`. -/
noncomputable abbrev W (d s : ℕ) : Submodule K (Polynomial K × Polynomial K × Polynomial K) :=
  WZ d (s : ℤ)

theorem mem_W_iff {d s : ℕ} {p : Polynomial K × Polynomial K × Polynomial K} :
    p ∈ W d s ↔
      (∀ k > d, p.1.coeff k = 0) ∧
      (∀ k > d, p.2.1.coeff k = 0) ∧
      (∀ k > d, p.2.2.coeff k = 0) ∧
      p.2.1.coeff d = tK ^ s * p.1.coeff 0 ∧
      p.2.2.coeff d = tK ^ s * p.2.1.coeff 0 ∧
      p.1.coeff d = tK ^ s * p.2.2.coeff 0 := by
  simp [W, mem_WZ_iff]

private theorem coeff_mul_eq_of_deg_le {d₁ d₂ : ℕ} {p q : Polynomial K}
    (hp : ∀ k > d₁, p.coeff k = 0) (hq : ∀ k > d₂, q.coeff k = 0) :
    (∀ k > d₁ + d₂, (p * q).coeff k = 0) ∧
      (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
  constructor
  · intro k hk
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    by_cases h1 : x.1 > d₁
    · rw [hp x.1 h1, zero_mul]
    · have h2 : x.2 > d₂ := by omega
      rw [hq x.2 h2, mul_zero]
  · rw [Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
    · intro x hx hne
      have hsum : x.1 + x.2 = d₁ + d₂ := Finset.mem_antidiagonal.mp hx
      by_cases h1 : x.1 > d₁
      · rw [hp x.1 h1, zero_mul]
      · have h2 : x.2 > d₂ := by
          by_contra hle
          apply hne
          ext <;> omega
        rw [hq x.2 h2, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

theorem mul_mem_WZ {d₁ d₂ : ℕ} {s₁ s₂ : ℤ}
    {p q : Polynomial K × Polynomial K × Polynomial K}
    (hp : p ∈ WZ d₁ s₁) (hq : q ∈ WZ d₂ s₂) :
    (p.1 * q.1, p.2.1 * q.2.1, p.2.2 * q.2.2) ∈ WZ (d₁ + d₂) (s₁ + s₂) := by
  rcases mem_WZ_iff.mp hp with ⟨hpx, hpy, hpz, gpxy, gpyz, gpzx⟩
  rcases mem_WZ_iff.mp hq with ⟨hqx, hqy, hqz, gqxy, gqyz, gqzx⟩
  have mx := coeff_mul_eq_of_deg_le hpx hqx
  have my := coeff_mul_eq_of_deg_le hpy hqy
  have mz := coeff_mul_eq_of_deg_le hpz hqz
  rw [mem_WZ_iff]
  refine ⟨mx.1, my.1, mz.1, ?_, ?_, ?_⟩
  · rw [my.2, Polynomial.mul_coeff_zero, gpxy, gqxy, zpow_add₀ tK_ne_zero]; ring
  · rw [mz.2, Polynomial.mul_coeff_zero, gpyz, gqyz, zpow_add₀ tK_ne_zero]; ring
  · rw [mx.2, Polynomial.mul_coeff_zero, gpzx, gqzx, zpow_add₀ tK_ne_zero]; ring

theorem mul_mem_W {d₁ d₂ s₁ s₂ : ℕ}
    {p q : Polynomial K × Polynomial K × Polynomial K}
    (hp : p ∈ W d₁ s₁) (hq : q ∈ W d₂ s₂) :
    (p.1 * q.1, p.2.1 * q.2.1, p.2.2 * q.2.2) ∈ W (d₁ + d₂) (s₁ + s₂) := by
  simpa [W, Nat.cast_add] using mul_mem_WZ hp hq

private theorem coeff_fin_sum_monomial (d : ℕ) (f : Fin d → K) (c : K) (k : ℕ) :
    ((∑ j : Fin d, Polynomial.monomial j.1 (f j)) + Polynomial.monomial d c).coeff k =
      if hk : k < d then f ⟨k, hk⟩ else if k = d then c else 0 := by
  rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  by_cases hk : k < d
  · have hne : d ≠ k := by omega
    rw [dite_eq_left hk, ite_eq_right hne, add_zero]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hbk
      have hne' : b.1 ≠ k := fun h => hbk (Fin.ext h)
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · rw [dite_eq_right hk]
    have hsum0 : ∑ j : Fin d, (Polynomial.monomial j.1 (f j)).coeff k = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : j.1 ≠ k := by omega
      simp [hne]
    rw [hsum0, zero_add]
    by_cases hkd : k = d
    · rw [ite_eq_left hkd, ite_eq_left hkd.symm]
    · rw [ite_eq_right hkd, ite_eq_right (Ne.symm hkd)]

/-- Explicit `K`-linear equivalence `WZ d s ≃ₗ[K] (Fin 3 × Fin d → K)` for `1 ≤ d`. -/
noncomputable def equivWZ (d : ℕ) (s : ℤ) (hd : 1 ≤ d) :
    WZ d s ≃ₗ[K] (Fin 3 × Fin d → K) where
  toFun p ij :=
    match ij.1 with
    | ⟨0, _⟩ => p.1.1.coeff ij.2.1
    | ⟨1, _⟩ => p.1.2.1.coeff ij.2.1
    | ⟨2, _⟩ => p.1.2.2.coeff ij.2.1
  map_add' p q := by
    ext ⟨i, j⟩
    fin_cases i <;> simp
  map_smul' c p := by
    ext ⟨i, j⟩
    fin_cases i <;> simp
  invFun f :=
    let z0 : Fin d := ⟨0, by omega⟩
    ⟨((∑ j : Fin d, Polynomial.monomial j.1 (f (0, j))) +
        Polynomial.monomial d (tK ^ s * f (2, z0)),
      (∑ j : Fin d, Polynomial.monomial j.1 (f (1, j))) +
        Polynomial.monomial d (tK ^ s * f (0, z0)),
      (∑ j : Fin d, Polynomial.monomial j.1 (f (2, j))) +
        Polynomial.monomial d (tK ^ s * f (1, z0))),
     by
      have h0 : (0 : ℕ) < d := by omega
      have hdn : ¬ (d < d) := lt_irrefl d
      rw [mem_WZ_iff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        rw [coeff_fin_sum_monomial, dite_eq_right (by omega), ite_eq_right (by omega)]
      · intro k hk
        rw [coeff_fin_sum_monomial, dite_eq_right (by omega), ite_eq_right (by omega)]
      · intro k hk
        rw [coeff_fin_sum_monomial, dite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [coeff_fin_sum_monomial, dite_eq_right hdn, ite_eq_left rfl,
          coeff_fin_sum_monomial, dite_eq_left h0]
      · rw [coeff_fin_sum_monomial, dite_eq_right hdn, ite_eq_left rfl,
          coeff_fin_sum_monomial, dite_eq_left h0]
      · rw [coeff_fin_sum_monomial, dite_eq_right hdn, ite_eq_left rfl,
          coeff_fin_sum_monomial, dite_eq_left h0]⟩
  left_inv p := by
    rcases p with ⟨⟨px, py, pz⟩, hp⟩
    rcases mem_WZ_iff.mp hp with ⟨hpx, hpy, hpz, gxy, gyz, gzx⟩
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply char2_poly_ext; intro k
      rw [coeff_fin_sum_monomial]
      split_ifs with hk hkd
      · rfl
      · subst hkd; exact gzx.symm
      · exact (hpx k (by omega)).symm
    · apply char2_poly_ext; intro k
      rw [coeff_fin_sum_monomial]
      split_ifs with hk hkd
      · rfl
      · subst hkd; exact gxy.symm
      · exact (hpy k (by omega)).symm
    · apply char2_poly_ext; intro k
      rw [coeff_fin_sum_monomial]
      split_ifs with hk hkd
      · rfl
      · subst hkd; exact gyz.symm
      · exact (hpz k (by omega)).symm
  right_inv f := by
    ext ⟨i, j⟩
    fin_cases i
    · change ((∑ k : Fin d, Polynomial.monomial k.1 (f (0, k))) + _).coeff j.1 = f (0, j)
      rw [coeff_fin_sum_monomial, dite_eq_left j.2]
    · change ((∑ k : Fin d, Polynomial.monomial k.1 (f (1, k))) + _).coeff j.1 = f (1, j)
      rw [coeff_fin_sum_monomial, dite_eq_left j.2]
    · change ((∑ k : Fin d, Polynomial.monomial k.1 (f (2, k))) + _).coeff j.1 = f (2, j)
      rw [coeff_fin_sum_monomial, dite_eq_left j.2]

theorem finite_WZ (d : ℕ) (s : ℤ) (hd : 1 ≤ d) : Module.Finite K (WZ d s) :=
  Module.Finite.equiv (equivWZ d s hd).symm

theorem finrank_WZ (d : ℕ) (s : ℤ) (hd : 1 ≤ d) : Module.finrank K (WZ d s) = 3 * d := by
  rw [(equivWZ d s hd).finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_fin]

theorem finrank_W (d s : ℕ) (hd : 1 ≤ d) : Module.finrank K (W d s) = 3 * d :=
  finrank_WZ d (s : ℤ) hd

/-!
## Part 2: Dehomogenization maps `evalSideX/Y/Z`, `Dpoly`, and restriction `rho`
-/

/-- Dehomogenization onto the side `x = 0` via `(x, y, z) ↦ (0, T, 1)`. -/
noncomputable def evalSideX : SK →ₐ[K] Polynomial K :=
  MvPolynomial.aeval ![0, Polynomial.X, 1]

/-- Dehomogenization onto the side `y = 0` via `(x, y, z) ↦ (1, 0, T)`. -/
noncomputable def evalSideY : SK →ₐ[K] Polynomial K :=
  evalSideX.comp (cyc K).symm.toAlgHom

/-- Dehomogenization onto the side `z = 0` via `(x, y, z) ↦ (T, 1, 0)`. -/
noncomputable def evalSideZ : SK →ₐ[K] Polynomial K :=
  evalSideX.comp (cyc K).toAlgHom

@[simp]
theorem evalSideX_xVar : evalSideX (xVar : SK) = 0 := by
  simp [evalSideX, xVar]

@[simp]
theorem evalSideX_yVar : evalSideX (yVar : SK) = Polynomial.X := by
  simp [evalSideX, yVar]

@[simp]
theorem evalSideX_zVar : evalSideX (zVar : SK) = 1 := by
  simp [evalSideX, zVar]

@[simp]
theorem evalSideX_C (c : K) : evalSideX (MvPolynomial.C c) = Polynomial.C c := by
  simp [evalSideX]

@[simp]
theorem evalSideY_xVar : evalSideY (xVar : SK) = 1 := by
  simp [evalSideY]

@[simp]
theorem evalSideY_yVar : evalSideY (yVar : SK) = 0 := by
  simp [evalSideY]

@[simp]
theorem evalSideY_zVar : evalSideY (zVar : SK) = Polynomial.X := by
  simp [evalSideY]

@[simp]
theorem evalSideY_C (c : K) : evalSideY (MvPolynomial.C c) = Polynomial.C c := by
  simp [evalSideY]

@[simp]
theorem evalSideZ_xVar : evalSideZ (xVar : SK) = Polynomial.X := by
  simp [evalSideZ]

@[simp]
theorem evalSideZ_yVar : evalSideZ (yVar : SK) = 1 := by
  simp [evalSideZ]

@[simp]
theorem evalSideZ_zVar : evalSideZ (zVar : SK) = 0 := by
  simp [evalSideZ]

@[simp]
theorem evalSideZ_C (c : K) : evalSideZ (MvPolynomial.C c) = Polynomial.C c := by
  simp [evalSideZ]

@[simp]
theorem evalSideX_deltaVar : evalSideX (deltaVar : SK) = 0 := by
  simp [deltaVar]

@[simp]
theorem evalSideY_deltaVar : evalSideY (deltaVar : SK) = 0 := by
  simp [deltaVar]

@[simp]
theorem evalSideZ_deltaVar : evalSideZ (deltaVar : SK) = 0 := by
  simp [deltaVar]

@[simp]
theorem evalSideX_cyc (f : SK) : evalSideX (cyc K f) = evalSideZ f := rfl

@[simp]
theorem evalSideY_cyc (f : SK) : evalSideY (cyc K f) = evalSideX f := by
  simp [evalSideY]

@[simp]
theorem evalSideZ_cyc (f : SK) : evalSideZ (cyc K f) = evalSideY f := by
  change evalSideX (cyc K (cyc K f)) = evalSideX ((cyc K).symm f)
  have h : cyc K (cyc K f) = (cyc K).symm f := by
    apply (cyc K).injective
    simp [cyc_cube]
  rw [h]

/-- The monic side cubic `Dpoly = T^3 + t` in `K[T]`. -/
noncomputable def Dpoly : Polynomial K :=
  Polynomial.X ^ 3 + Polynomial.C tK

theorem Dpoly_monic : Dpoly.Monic :=
  Polynomial.monic_X_pow_add_C tK (by decide)

theorem Dpoly_pow_monic (m : ℕ) : (Dpoly ^ m).Monic :=
  Dpoly_monic.pow m

theorem Dpoly_natDegree : Dpoly.natDegree = 3 := by
  unfold Dpoly
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow 3
  · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    decide

theorem Dpoly_pow_natDegree (m : ℕ) : (Dpoly ^ m).natDegree = 3 * m := by
  rw [Dpoly_monic.natDegree_pow, Dpoly_natDegree, mul_comm]

theorem Dpoly_pow_degree (m : ℕ) : (Dpoly ^ m).degree = (3 * m : ℕ) := by
  rw [Polynomial.degree_eq_natDegree (Dpoly_pow_monic m).ne_zero, Dpoly_pow_natDegree]

theorem Dpoly_coeff_zero : Dpoly.coeff 0 = tK := by
  simp [Dpoly]

theorem Dpoly_pow_coeff_zero (m : ℕ) : (Dpoly ^ m).coeff 0 = tK ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Polynomial.mul_coeff_zero, ih, Dpoly_coeff_zero, pow_succ]

theorem Dpoly_pow_coeff_top (m : ℕ) : (Dpoly ^ m).coeff (3 * m) = 1 := by
  rw [← Dpoly_pow_natDegree m]
  exact (Dpoly_pow_monic m).leadingCoeff

theorem Dpoly_pow_coeff_gt (m k : ℕ) (hk : k > 3 * m) : (Dpoly ^ m).coeff k = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  rw [Dpoly_pow_natDegree]
  exact hk

@[simp]
theorem evalSideX_Dx : evalSideX (Dx tK) = Dpoly := by
  simp [Dx, Dpoly]

@[simp]
theorem evalSideY_Dy : evalSideY (Dy tK) = Dpoly := by
  rw [Dy, evalSideY_cyc, evalSideX_Dx]

@[simp]
theorem evalSideZ_Dz : evalSideZ (Dz tK) = Dpoly := by
  rw [Dz, evalSideZ_cyc, evalSideY_Dy]

theorem Dpoly_pow_dvd_evalSideX {m : ℕ} {f : SK} (hf : f ∈ Jx tK ^ m) :
    Dpoly ^ m ∣ evalSideX f := by
  have hmap : Ideal.map evalSideX.toRingHom (Jx tK) = Ideal.span {Dpoly} := by
    rw [Jx, Ideal.map_span]
    have himg : evalSideX.toRingHom '' ({xVar, Dx tK} : Set SK) = {0, Dpoly} := by
      ext p
      simp
    rw [himg]
    ext p
    simp [Ideal.mem_span_singleton]
  have hmap_pow : Ideal.map evalSideX.toRingHom (Jx tK ^ m) = Ideal.span {Dpoly ^ m} := by
    rw [Ideal.map_pow, hmap, Ideal.span_singleton_pow]
  have hmem : evalSideX f ∈ Ideal.span {Dpoly ^ m} := by
    rw [← hmap_pow]
    exact Ideal.mem_map_of_mem evalSideX.toRingHom hf
  exact Ideal.mem_span_singleton.mp hmem

theorem Dpoly_pow_dvd_evalSideY {m : ℕ} {f : SK} (hf : f ∈ Jy tK ^ m) :
    Dpoly ^ m ∣ evalSideY f :=
  Dpoly_pow_dvd_evalSideX ((mem_Jy_pow_iff_symm_mem_Jx_pow tK m f).mp hf)

theorem Dpoly_pow_dvd_evalSideZ {m : ℕ} {f : SK} (hf : f ∈ Jz tK ^ m) :
    Dpoly ^ m ∣ evalSideZ f :=
  Dpoly_pow_dvd_evalSideX ((mem_Jz_pow_iff_cyc_mem_Jx_pow m f).mp hf)

theorem divByMonic_mul_eq_self {p q : Polynomial K} (hp : p.Monic) :
    Polynomial.divByMonic (p * q) p = q := by
  refine (Polynomial.div_modByMonic_unique q 0 hp ⟨by ring, ?_⟩).1
  rw [Polynomial.degree_zero, Polynomial.degree_eq_natDegree hp.ne_zero]
  exact WithBot.bot_lt_coe _

theorem mul_divByMonic_of_dvd {p q : Polynomial K} (hp : p.Monic) (hdvd : p ∣ q) :
    p * Polynomial.divByMonic q p = q := by
  have hmod : Polynomial.modByMonic q p = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hp).mpr hdvd
  have hspec := Polynomial.modByMonic_add_div q p
  rw [hmod, zero_add] at hspec
  exact hspec

private theorem divByMonic_add_of_dvd {p q r : Polynomial K} (hr : r.Monic)
    (hp : r ∣ p) (hq : r ∣ q) :
    Polynomial.divByMonic (p + q) r = Polynomial.divByMonic p r + Polynomial.divByMonic q r := by
  have h1 := mul_divByMonic_of_dvd hr hp
  have h2 := mul_divByMonic_of_dvd hr hq
  conv_lhs => rw [← h1, ← h2]
  rw [← mul_add, divByMonic_mul_eq_self hr]

private theorem divByMonic_smul_of_dvd {c : K} {p r : Polynomial K} (hr : r.Monic)
    (hp : r ∣ p) :
    Polynomial.divByMonic (c • p) r = c • Polynomial.divByMonic p r := by
  have h1 := mul_divByMonic_of_dvd hr hp
  conv_lhs => rw [← h1]
  rw [← mul_smul_comm, divByMonic_mul_eq_self hr]

private theorem evalSideX_monomial (μ : Fin 3 →₀ ℕ) (c : K) :
    evalSideX (MvPolynomial.monomial μ c) =
      if μ 0 = 0 then Polynomial.monomial (μ 1) c else 0 := by
  rw [monomial_eq_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    evalSideX_C, evalSideX_xVar, evalSideX_yVar, evalSideX_zVar, one_pow, mul_one]
  by_cases h0 : μ 0 = 0
  · rw [ite_eq_left h0, h0, pow_zero, mul_one, Polynomial.C_mul_X_pow_eq_monomial]
  · rw [ite_eq_right h0, zero_pow h0, mul_zero, zero_mul]

theorem evalSideX_coeff_of_isHomogeneous {N : ℕ} {f : SK} (hf : f.IsHomogeneous N) (k : ℕ) :
    (evalSideX f).coeff k =
      if k ≤ N then f.coeff (mkExp 0 k (N - k)) else 0 := by
  conv_lhs => rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff]
  simp_rw [evalSideX_monomial]
  by_cases hk : k ≤ N
  · rw [ite_eq_left hk]
    by_cases hmem : mkExp 0 k (N - k) ∈ f.support
    · rw [Finset.sum_eq_single (mkExp 0 k (N - k))]
      · simp
      · intro μ hμ hne
        by_cases h0 : μ 0 = 0
        · rw [ite_eq_left h0, Polynomial.coeff_monomial_apply]
          have hdeg : μ 0 + μ 1 + μ 2 = N :=
            isHomogeneous_iff_sum.mp hf μ (MvPolynomial.mem_support_iff.mp hμ)
          have h1 : μ 1 ≠ k := by
            intro heq
            exact hne ((eq_mkExp_iff μ 0 k (N - k)).mpr ⟨h0, heq, by omega⟩)
          rw [ite_eq_right h1]
        · rw [ite_eq_right h0, Polynomial.coeff_zero]
      · intro hnot
        exact absurd hmem hnot
    · have hc0 : f.coeff (mkExp 0 k (N - k)) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hc0]
      refine Finset.sum_eq_zero fun μ hμ => ?_
      by_cases h0 : μ 0 = 0
      · rw [ite_eq_left h0, Polynomial.coeff_monomial_apply]
        have hdeg : μ 0 + μ 1 + μ 2 = N :=
          isHomogeneous_iff_sum.mp hf μ (MvPolynomial.mem_support_iff.mp hμ)
        have h1 : μ 1 ≠ k := by
          intro heq
          have hμeq : μ = mkExp 0 k (N - k) :=
            (eq_mkExp_iff μ 0 k (N - k)).mpr ⟨h0, heq, by omega⟩
          exact hmem (hμeq ▸ hμ)
        rw [ite_eq_right h1]
      · rw [ite_eq_right h0, Polynomial.coeff_zero]
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    by_cases h0 : μ 0 = 0
    · rw [ite_eq_left h0, Polynomial.coeff_monomial_apply]
      have hdeg : μ 0 + μ 1 + μ 2 = N :=
        isHomogeneous_iff_sum.mp hf μ (MvPolynomial.mem_support_iff.mp hμ)
      have h1 : μ 1 ≠ k := by omega
      rw [ite_eq_right h1]
    · rw [ite_eq_right h0, Polynomial.coeff_zero]

private theorem coeff_divByMonic_Dpoly_pow_gt {d m : ℕ} {p : Polynomial K}
    (hp : ∀ k > d + 3 * m, p.coeff k = 0) (hdvd : Dpoly ^ m ∣ p) :
    ∀ k > d, (Polynomial.divByMonic p (Dpoly ^ m)).coeff k = 0 := by
  set q := Polynomial.divByMonic p (Dpoly ^ m)
  have hmul : Dpoly ^ m * q = p := mul_divByMonic_of_dvd (Dpoly_pow_monic m) hdvd
  intro k hk
  by_contra hne
  have hq0 : q ≠ 0 := fun hz => hne (by simp [hz])
  have hk_le : k ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero hne
  have hp_deg : p.natDegree = 3 * m + q.natDegree := by
    rw [← hmul, Polynomial.natDegree_mul (Dpoly_pow_monic m).ne_zero hq0, Dpoly_pow_natDegree]
  have hp_lc : p.coeff p.natDegree ≠ 0 := by
    refine Polynomial.leadingCoeff_ne_zero.mpr ?_
    rw [← hmul]
    exact mul_ne_zero (Dpoly_pow_monic m).ne_zero hq0
  exact hp_lc (hp p.natDegree (by omega))

private theorem coeff_top_divByMonic_Dpoly_pow {d m : ℕ} {p : Polynomial K}
    (hp : ∀ k > d + 3 * m, p.coeff k = 0) (hdvd : Dpoly ^ m ∣ p) :
    p.coeff (d + 3 * m) = (Polynomial.divByMonic p (Dpoly ^ m)).coeff d := by
  set q := Polynomial.divByMonic p (Dpoly ^ m)
  have hmul : Dpoly ^ m * q = p := mul_divByMonic_of_dvd (Dpoly_pow_monic m) hdvd
  have hq_gt : ∀ k > d, q.coeff k = 0 := coeff_divByMonic_Dpoly_pow_gt hp hdvd
  have htop := (coeff_mul_eq_of_deg_le (Dpoly_pow_coeff_gt m) hq_gt).2
  rw [Nat.add_comm (3 * m) d, hmul, Dpoly_pow_coeff_top m, one_mul] at htop
  exact htop

private theorem coeff_zero_divByMonic_Dpoly_pow {m : ℕ} {p : Polynomial K}
    (hdvd : Dpoly ^ m ∣ p) :
    p.coeff 0 = tK ^ m * (Polynomial.divByMonic p (Dpoly ^ m)).coeff 0 := by
  have hmul : Dpoly ^ m * Polynomial.divByMonic p (Dpoly ^ m) = p :=
    mul_divByMonic_of_dvd (Dpoly_pow_monic m) hdvd
  conv_lhs => rw [← hmul]
  rw [Polynomial.mul_coeff_zero, Dpoly_pow_coeff_zero]

private theorem rho_mem_W {d m : ℕ} {f : SK} (hf : f ∈ V d m) :
    (Polynomial.divByMonic (evalSideX f) (Dpoly ^ m),
     Polynomial.divByMonic (evalSideY f) (Dpoly ^ m),
     Polynomial.divByMonic (evalSideZ f) (Dpoly ^ m)) ∈ W d m := by
  rcases mem_V_iff.mp hf with ⟨hx, hy, hz, hH⟩
  have hdx := Dpoly_pow_dvd_evalSideX hx
  have hdy := Dpoly_pow_dvd_evalSideY hy
  have hdz := Dpoly_pow_dvd_evalSideZ hz
  have hHy : ((cyc K).symm f).IsHomogeneous (d + 3 * m) := cyc_symm_isHomogeneous hH
  have hHz : (cyc K f).IsHomogeneous (d + 3 * m) := cyc_isHomogeneous hH
  have hpx_gt : ∀ k > d + 3 * m, (evalSideX f).coeff k = 0 := fun k hk => by
    rw [evalSideX_coeff_of_isHomogeneous hH k, ite_eq_right (by omega)]
  have hpy_gt : ∀ k > d + 3 * m, (evalSideY f).coeff k = 0 := fun k hk => by
    change (evalSideX ((cyc K).symm f)).coeff k = 0
    rw [evalSideX_coeff_of_isHomogeneous hHy k, ite_eq_right (by omega)]
  have hpz_gt : ∀ k > d + 3 * m, (evalSideZ f).coeff k = 0 := fun k hk => by
    change (evalSideX (cyc K f)).coeff k = 0
    rw [evalSideX_coeff_of_isHomogeneous hHz k, ite_eq_right (by omega)]
  rw [mem_W_iff]
  refine ⟨coeff_divByMonic_Dpoly_pow_gt hpx_gt hdx,
    coeff_divByMonic_Dpoly_pow_gt hpy_gt hdy,
    coeff_divByMonic_Dpoly_pow_gt hpz_gt hdz, ?_, ?_, ?_⟩
  · rw [← coeff_top_divByMonic_Dpoly_pow hpy_gt hdy, ← coeff_zero_divByMonic_Dpoly_pow hdx]
    change (evalSideX ((cyc K).symm f)).coeff (d + 3 * m) = (evalSideX f).coeff 0
    rw [evalSideX_coeff_of_isHomogeneous hHy, evalSideX_coeff_of_isHomogeneous hH]
    simp [coeff_cyc_symm, mapDomain_fin3Cycle_mkExp]
  · rw [← coeff_top_divByMonic_Dpoly_pow hpz_gt hdz, ← coeff_zero_divByMonic_Dpoly_pow hdy]
    change (evalSideX (cyc K f)).coeff (d + 3 * m) = (evalSideX ((cyc K).symm f)).coeff 0
    rw [evalSideX_coeff_of_isHomogeneous hHz, evalSideX_coeff_of_isHomogeneous hHy]
    simp [coeff_cyc, coeff_cyc_symm, mapDomain_fin3Cycle_mkExp, mapDomain_fin3Cycle_symm_mkExp]
  · rw [← coeff_top_divByMonic_Dpoly_pow hpx_gt hdx, ← coeff_zero_divByMonic_Dpoly_pow hdz]
    change (evalSideX f).coeff (d + 3 * m) = (evalSideX (cyc K f)).coeff 0
    rw [evalSideX_coeff_of_isHomogeneous hH, evalSideX_coeff_of_isHomogeneous hHz]
    simp [coeff_cyc, mapDomain_fin3Cycle_symm_mkExp]

/-- Restriction map `ρ_m : V(d, m) → W(d, m)` dividing each side dehomogenization by `Dpoly^m`. -/
noncomputable def rho (d m : ℕ) : V d m →ₗ[K] W d m where
  toFun f :=
    ⟨(Polynomial.divByMonic (evalSideX f.1) (Dpoly ^ m),
      Polynomial.divByMonic (evalSideY f.1) (Dpoly ^ m),
      Polynomial.divByMonic (evalSideZ f.1) (Dpoly ^ m)),
     rho_mem_W f.2⟩
  map_add' f g := by
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change Polynomial.divByMonic (evalSideX (f.1 + g.1)) (Dpoly ^ m) =
        Polynomial.divByMonic (evalSideX f.1) (Dpoly ^ m) +
        Polynomial.divByMonic (evalSideX g.1) (Dpoly ^ m)
      rw [map_add]
      exact divByMonic_add_of_dvd (Dpoly_pow_monic m)
        (Dpoly_pow_dvd_evalSideX (mem_V_iff.mp f.2).1)
        (Dpoly_pow_dvd_evalSideX (mem_V_iff.mp g.2).1)
    · change Polynomial.divByMonic (evalSideY (f.1 + g.1)) (Dpoly ^ m) =
        Polynomial.divByMonic (evalSideY f.1) (Dpoly ^ m) +
        Polynomial.divByMonic (evalSideY g.1) (Dpoly ^ m)
      rw [map_add]
      exact divByMonic_add_of_dvd (Dpoly_pow_monic m)
        (Dpoly_pow_dvd_evalSideY (mem_V_iff.mp f.2).2.1)
        (Dpoly_pow_dvd_evalSideY (mem_V_iff.mp g.2).2.1)
    · change Polynomial.divByMonic (evalSideZ (f.1 + g.1)) (Dpoly ^ m) =
        Polynomial.divByMonic (evalSideZ f.1) (Dpoly ^ m) +
        Polynomial.divByMonic (evalSideZ g.1) (Dpoly ^ m)
      rw [map_add]
      exact divByMonic_add_of_dvd (Dpoly_pow_monic m)
        (Dpoly_pow_dvd_evalSideZ (mem_V_iff.mp f.2).2.2.1)
        (Dpoly_pow_dvd_evalSideZ (mem_V_iff.mp g.2).2.2.1)
  map_smul' c f := by
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change Polynomial.divByMonic (evalSideX (c • f.1)) (Dpoly ^ m) =
        c • Polynomial.divByMonic (evalSideX f.1) (Dpoly ^ m)
      rw [map_smul]
      exact divByMonic_smul_of_dvd (Dpoly_pow_monic m)
        (Dpoly_pow_dvd_evalSideX (mem_V_iff.mp f.2).1)
    · change Polynomial.divByMonic (evalSideY (c • f.1)) (Dpoly ^ m) =
        c • Polynomial.divByMonic (evalSideY f.1) (Dpoly ^ m)
      rw [map_smul]
      exact divByMonic_smul_of_dvd (Dpoly_pow_monic m)
        (Dpoly_pow_dvd_evalSideY (mem_V_iff.mp f.2).2.1)
    · change Polynomial.divByMonic (evalSideZ (c • f.1)) (Dpoly ^ m) =
        c • Polynomial.divByMonic (evalSideZ f.1) (Dpoly ^ m)
      rw [map_smul]
      exact divByMonic_smul_of_dvd (Dpoly_pow_monic m)
        (Dpoly_pow_dvd_evalSideZ (mem_V_iff.mp f.2).2.2.1)

theorem rho_fst_spec {d m : ℕ} (f : V d m) :
    Dpoly ^ m * (rho d m f).1.1 = evalSideX f.1 :=
  mul_divByMonic_of_dvd (Dpoly_pow_monic m) (Dpoly_pow_dvd_evalSideX (mem_V_iff.mp f.2).1)

theorem rho_snd_fst_spec {d m : ℕ} (f : V d m) :
    Dpoly ^ m * (rho d m f).1.2.1 = evalSideY f.1 :=
  mul_divByMonic_of_dvd (Dpoly_pow_monic m) (Dpoly_pow_dvd_evalSideY (mem_V_iff.mp f.2).2.1)

theorem rho_snd_snd_spec {d m : ℕ} (f : V d m) :
    Dpoly ^ m * (rho d m f).1.2.2 = evalSideZ f.1 :=
  mul_divByMonic_of_dvd (Dpoly_pow_monic m) (Dpoly_pow_dvd_evalSideZ (mem_V_iff.mp f.2).2.2.1)

private theorem divByMonic_mul_Dpoly_pow {m₁ m₂ : ℕ} {p₁ p₂ q₁ q₂ : Polynomial K}
    (h₁ : Dpoly ^ m₁ * q₁ = p₁) (h₂ : Dpoly ^ m₂ * q₂ = p₂) :
    Polynomial.divByMonic (p₁ * p₂) (Dpoly ^ (m₁ + m₂)) = q₁ * q₂ := by
  have heq : p₁ * p₂ = Dpoly ^ (m₁ + m₂) * (q₁ * q₂) := by
    rw [← h₁, ← h₂, pow_add]
    ring
  rw [heq, divByMonic_mul_eq_self (Dpoly_pow_monic (m₁ + m₂))]

theorem rho_mul {d₁ m₁ d₂ m₂ : ℕ} {f g : SK} (hf : f ∈ V d₁ m₁) (hg : g ∈ V d₂ m₂) :
    (rho (d₁ + d₂) (m₁ + m₂) ⟨f * g, mul_mem_V hf hg⟩).1 =
      ((rho d₁ m₁ ⟨f, hf⟩).1.1 * (rho d₂ m₂ ⟨g, hg⟩).1.1,
       (rho d₁ m₁ ⟨f, hf⟩).1.2.1 * (rho d₂ m₂ ⟨g, hg⟩).1.2.1,
       (rho d₁ m₁ ⟨f, hf⟩).1.2.2 * (rho d₂ m₂ ⟨g, hg⟩).1.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change Polynomial.divByMonic (evalSideX (f * g)) (Dpoly ^ (m₁ + m₂)) = _
    rw [map_mul]
    exact divByMonic_mul_Dpoly_pow (rho_fst_spec ⟨f, hf⟩) (rho_fst_spec ⟨g, hg⟩)
  · change Polynomial.divByMonic (evalSideY (f * g)) (Dpoly ^ (m₁ + m₂)) = _
    rw [map_mul]
    exact divByMonic_mul_Dpoly_pow (rho_snd_fst_spec ⟨f, hf⟩) (rho_snd_fst_spec ⟨g, hg⟩)
  · change Polynomial.divByMonic (evalSideZ (f * g)) (Dpoly ^ (m₁ + m₂)) = _
    rw [map_mul]
    exact divByMonic_mul_Dpoly_pow (rho_snd_snd_spec ⟨f, hf⟩) (rho_snd_snd_spec ⟨g, hg⟩)

private theorem divByMonic_pow_Dpoly_pow {m k : ℕ} {p q : Polynomial K}
    (h : Dpoly ^ m * q = p) :
    Polynomial.divByMonic (p ^ k) (Dpoly ^ (k * m)) = q ^ k := by
  have heq : p ^ k = Dpoly ^ (k * m) * q ^ k := by
    rw [← h, mul_pow, ← pow_mul, mul_comm m k]
  rw [heq, divByMonic_mul_eq_self (Dpoly_pow_monic (k * m))]

theorem rho_pow {d m : ℕ} {f : SK} (hf : f ∈ V d m) (k : ℕ) :
    (rho (k * d) (k * m) ⟨f ^ k, pow_mem_V hf k⟩).1 =
      ((rho d m ⟨f, hf⟩).1.1 ^ k,
       (rho d m ⟨f, hf⟩).1.2.1 ^ k,
       (rho d m ⟨f, hf⟩).1.2.2 ^ k) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change Polynomial.divByMonic (evalSideX (f ^ k)) (Dpoly ^ (k * m)) = _
    rw [map_pow]
    exact divByMonic_pow_Dpoly_pow (rho_fst_spec ⟨f, hf⟩)
  · change Polynomial.divByMonic (evalSideY (f ^ k)) (Dpoly ^ (k * m)) = _
    rw [map_pow]
    exact divByMonic_pow_Dpoly_pow (rho_snd_fst_spec ⟨f, hf⟩)
  · change Polynomial.divByMonic (evalSideZ (f ^ k)) (Dpoly ^ (k * m)) = _
    rw [map_pow]
    exact divByMonic_pow_Dpoly_pow (rho_snd_snd_spec ⟨f, hf⟩)

/-!
## Part 3: Lemma `lem:restriction` (kernel, dimension squeeze, surjectivity of `rho` and `nfMap`)
-/

theorem isCoprime_Dpoly_X : IsCoprime Dpoly Polynomial.X := by
  refine ⟨Polynomial.C tK⁻¹, Polynomial.C tK⁻¹ * Polynomial.X ^ 2, ?_⟩
  unfold Dpoly
  calc
    Polynomial.C tK⁻¹ * (Polynomial.X ^ 3 + Polynomial.C tK) +
        Polynomial.C tK⁻¹ * Polynomial.X ^ 2 * Polynomial.X
      = (Polynomial.C tK⁻¹ * Polynomial.X ^ 3 + Polynomial.C tK⁻¹ * Polynomial.X ^ 3) +
          Polynomial.C (tK⁻¹ * tK) := by rw [Polynomial.C_mul]; ring
    _ = 0 + Polynomial.C (tK⁻¹ * tK) := by rw [char2_add_self_poly]
    _ = 1 := by rw [zero_add, inv_mul_cancel₀ tK_ne_zero, map_one]

private theorem exists_deltaVar_mul_of_evalSides_zero {N : ℕ} {f : SK}
    (hf : f.IsHomogeneous N)
    (hx : evalSideX f = 0) (hy : evalSideY f = 0) (hz : evalSideZ f = 0) :
    ∀ μ ∈ f.support, 1 ≤ μ 0 ∧ 1 ≤ μ 1 ∧ 1 ≤ μ 2 := by
  intro μ hμ
  have hne : f.coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
  have hdeg : μ 0 + μ 1 + μ 2 = N := isHomogeneous_iff_sum.mp hf μ hne
  refine ⟨?_, ?_, ?_⟩
  · by_contra h0
    have hμ0 : μ 0 = 0 := by omega
    have hμeq : μ = mkExp 0 (μ 1) (N - μ 1) :=
      (eq_mkExp_iff μ 0 (μ 1) (N - μ 1)).mpr ⟨hμ0, rfl, by omega⟩
    have hev := congrArg (fun p : Polynomial K => p.coeff (μ 1)) hx
    rw [Polynomial.coeff_zero, evalSideX_coeff_of_isHomogeneous hf, ite_eq_left (by omega),
      ← hμeq] at hev
    exact hne hev
  · by_contra h1
    have hμ1 : μ 1 = 0 := by omega
    have hHy : ((cyc K).symm f).IsHomogeneous N := cyc_symm_isHomogeneous hf
    have hev := congrArg (fun p : Polynomial K => p.coeff (μ 2)) hy
    change (evalSideX ((cyc K).symm f)).coeff (μ 2) = 0 at hev
    rw [evalSideX_coeff_of_isHomogeneous hHy, ite_eq_left (by omega), coeff_cyc_symm,
      mapDomain_fin3Cycle_mkExp] at hev
    have hμeq : μ = mkExp (N - μ 2) 0 (μ 2) :=
      (eq_mkExp_iff μ (N - μ 2) 0 (μ 2)).mpr ⟨by omega, hμ1, rfl⟩
    rw [← hμeq] at hev
    exact hne hev
  · by_contra h2
    have hμ2 : μ 2 = 0 := by omega
    have hHz : (cyc K f).IsHomogeneous N := cyc_isHomogeneous hf
    have hev := congrArg (fun p : Polynomial K => p.coeff (μ 0)) hz
    change (evalSideX (cyc K f)).coeff (μ 0) = 0 at hev
    rw [evalSideX_coeff_of_isHomogeneous hHz, ite_eq_left (by omega), coeff_cyc,
      mapDomain_fin3Cycle_symm_mkExp] at hev
    have hμeq : μ = mkExp (μ 0) (N - μ 0) 0 :=
      (eq_mkExp_iff μ (μ 0) (N - μ 0) 0).mpr ⟨rfl, by omega, hμ2⟩
    rw [← hμeq] at hev
    exact hne hev

private theorem factor_deltaVar_of_evalSides_zero {N : ℕ} {f : SK}
    (hf : f.IsHomogeneous N)
    (hx : evalSideX f = 0) (hy : evalSideY f = 0) (hz : evalSideZ f = 0) :
    ∃ g : SK, g.IsHomogeneous (N - 3) ∧ f = deltaVar * g := by
  have hpos := exists_deltaVar_mul_of_evalSides_zero hf hx hy hz
  refine ⟨∑ μ ∈ f.support, MvPolynomial.monomial (mkExp (μ 0 - 1) (μ 1 - 1) (μ 2 - 1)) (f.coeff μ),
    ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
    have hdeg : μ 0 + μ 1 + μ 2 = N :=
      isHomogeneous_iff_sum.mp hf μ (MvPolynomial.mem_support_iff.mp hμ)
    have hp := hpos μ hμ
    refine isHomogeneous_iff_sum.mpr fun ν hν => ?_
    rw [MvPolynomial.coeff_monomial] at hν
    split_ifs at hν with hEq
    · subst hEq
      simp only [mkExp_zero, mkExp_one, mkExp_two]
      omega
    · exact absurd rfl hν
  · conv_lhs => rw [f.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hp := hpos μ hμ
    rw [deltaVar_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, mkExp_add]
    congr 2
    exact (eq_mkExp_iff μ (1 + (μ 0 - 1)) (1 + (μ 1 - 1)) (1 + (μ 2 - 1))).mpr
      ⟨by omega, by omega, by omega⟩

/-- Evaluation of the inner variable `z` at `1` on `(K[z])[y]`. -/
private noncomputable def evZ1 : Polynomial (Polynomial K) →+* Polynomial K :=
  Polynomial.mapRingHom (Polynomial.evalRingHom (1 : K))

private theorem evZ1_dyMonic : evZ1 (dyMonic tK) = Dpoly := by
  simp [evZ1, dyMonic, Dpoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C]

private theorem evZ1_eq_zero_of_homog {M : ℕ} {r : Polynomial (Polynomial K)}
    (hr : ∀ β γ : ℕ, (r.coeff β).coeff γ ≠ 0 → β + γ = M)
    (h0 : evZ1 r = 0) : r = 0 := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext; intro β
  apply char2_poly_ext; intro γ
  rw [Polynomial.coeff_zero, Polynomial.coeff_zero]
  by_contra hne
  have hsum : β + γ = M := hr β γ hne
  have hev : (r.coeff β).eval 1 = 0 := by
    have h := congrArg (fun p : Polynomial K => p.coeff β) h0
    simpa [evZ1, Polynomial.coeff_map] using h
  have hsingle : r.coeff β = Polynomial.monomial γ ((r.coeff β).coeff γ) := by
    apply char2_poly_ext; intro j
    rw [Polynomial.coeff_monomial_apply]
    by_cases hj : γ = j
    · subst hj; rw [ite_eq_left rfl]
    · rw [ite_eq_right hj]
      by_contra hcj
      have hsum' : β + j = M := hr β j hcj
      omega
  rw [hsingle, Polynomial.eval_monomial, one_pow, mul_one] at hev
  exact hne hev

theorem deltaVar_mul_mem_Jx_pow_imp {d m : ℕ} (hm : 1 ≤ m) {g : SK}
    (hg : g.IsHomogeneous (d + 3 * (m - 1))) (hfg : deltaVar * g ∈ Jx tK ^ m) :
    g ∈ Jx tK ^ (m - 1) := by
  rw [mem_Jx_pow_iff_nfX_eq_zero] at hfg ⊢
  set R := nfX tK (m - 1) g
  have hR_hom : R.IsHomogeneous (d + 3 * (m - 1)) := nfX_isHomogeneous tK (m - 1) _ hg
  apply (splitXYZ K).injective
  rw [map_zero]
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext; intro α
  rw [Polynomial.coeff_zero]
  by_cases hα : α < m - 1
  · set k := m - 1 - α
    set p := (splitXYZ K g).coeff α
    set r := (splitXYZ K R).coeff α
    have hr_mod : r = Polynomial.modByMonic p ((dyMonic tK) ^ k) := by
      simp [r, R, p, k, splitXYZ_nfX_coeff, hα]
    have hfg_α : (dyMonic tK) ^ k ∣ (splitXYZ K (deltaVar * g)).coeff (α + 1) := by
      have hα1 : α + 1 < m := by omega
      have h0 : (splitXYZ K (nfX tK m (deltaVar * g))).coeff (α + 1) = 0 := by
        rw [hfg, map_zero, Polynomial.coeff_zero]
      rw [splitXYZ_nfX_coeff, ite_eq_left hα1] at h0
      have hk_eq : m - (α + 1) = k := by omega
      rw [hk_eq] at h0
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (dyMonic_pow_monic tK k)).mp h0
    have hsplit_delta : splitXYZ K (deltaVar : SK) =
        Polynomial.X * Polynomial.C (Polynomial.X * Polynomial.C Polynomial.X) := by
      simp [deltaVar, map_mul]
      ring
    have hcoeff_fg : (splitXYZ K (deltaVar * g)).coeff (α + 1) =
        (Polynomial.X * Polynomial.C Polynomial.X) * p := by
      rw [map_mul, hsplit_delta, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [hcoeff_fg] at hfg_α
    have hdvd_ev : Dpoly ^ k ∣ Polynomial.X * evZ1 p := by
      have hmap := map_dvd evZ1 hfg_α
      have hev_dy : evZ1 ((dyMonic tK) ^ k) = Dpoly ^ k := by
        rw [map_pow, evZ1_dyMonic]
      have hev_yz : evZ1 (Polynomial.X * Polynomial.C Polynomial.X) = Polynomial.X := by
        simp [evZ1, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
      rw [hev_dy, map_mul, hev_yz] at hmap
      exact hmap
    have hdvd_p : Dpoly ^ k ∣ evZ1 p :=
      (isCoprime_Dpoly_X.pow_left).dvd_of_dvd_mul_left hdvd_ev
    have hdvd_r : Dpoly ^ k ∣ evZ1 r := by
      have hspec := Polynomial.modByMonic_add_div p ((dyMonic tK) ^ k)
      rw [← hr_mod] at hspec
      have hev_spec := congrArg evZ1 hspec
      rw [map_add, map_mul, map_pow, evZ1_dyMonic] at hev_spec
      have hsub : evZ1 r = evZ1 p - Dpoly ^ k * evZ1 (Polynomial.divByMonic p ((dyMonic tK) ^ k)) :=
        eq_sub_of_add_eq hev_spec
      rw [hsub]
      exact dvd_sub hdvd_p (dvd_mul_right _ _)
    have hdeg_r : (evZ1 r).degree < (Dpoly ^ k).degree := by
      have h1 : (evZ1 r).degree ≤ r.degree := Polynomial.degree_map_le
      have h2 : r.degree < ((dyMonic tK) ^ k).degree := by
        rw [hr_mod]
        exact Polynomial.degree_modByMonic_lt p (dyMonic_pow_monic tK k)
      rw [dyMonic_pow_degree] at h2
      rw [Dpoly_pow_degree]
      exact lt_of_le_of_lt h1 h2
    have hev_r0 : evZ1 r = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_r hdeg_r
    refine evZ1_eq_zero_of_homog (M := d + 3 * (m - 1) - α) ?_ hev_r0
    intro β γ hne
    have hRne : R.coeff (mkExp α β γ) ≠ 0 := by
      unfold mkExp
      rwa [← splitXYZ_coeff_coeff_coeff]
    have hsum := isHomogeneous_iff_sum.mp hR_hom (mkExp α β γ) hRne
    simp only [mkExp_zero, mkExp_one, mkExp_two] at hsum
    omega
  · rw [splitXYZ_nfX_coeff, ite_eq_right hα]

theorem ker_rho (d m : ℕ) (hm : 1 ≤ m) (f : V d m) :
    rho d m f = 0 ↔ ∃ g ∈ V d (m - 1), (f : SK) = deltaVar * g := by
  constructor
  · intro h0
    have hx : evalSideX f.1 = 0 := by
      have h := rho_fst_spec f
      rw [h0] at h
      simpa using h.symm
    have hy : evalSideY f.1 = 0 := by
      have h := rho_snd_fst_spec f
      rw [h0] at h
      simpa using h.symm
    have hz : evalSideZ f.1 = 0 := by
      have h := rho_snd_snd_spec f
      rw [h0] at h
      simpa using h.symm
    rcases mem_V_iff.mp f.2 with ⟨hfx, hfy, hfz, hH⟩
    obtain ⟨g, hgH, hfg⟩ := factor_deltaVar_of_evalSides_zero hH hx hy hz
    have hdeg_eq : d + 3 * m - 3 = d + 3 * (m - 1) := by omega
    rw [hdeg_eq] at hgH
    refine ⟨g, mem_V_iff.mpr ⟨?_, ?_, ?_, hgH⟩, hfg⟩
    · exact deltaVar_mul_mem_Jx_pow_imp hm hgH (hfg ▸ hfx)
    · rw [mem_Jy_pow_iff_symm_mem_Jx_pow]
      have hgy : ((cyc K).symm g).IsHomogeneous (d + 3 * (m - 1)) := cyc_symm_isHomogeneous hgH
      have hfy' : deltaVar * (cyc K).symm g ∈ Jx tK ^ m := by
        rw [← cyc_symm_deltaVar, ← map_mul, ← hfg]
        exact (mem_Jy_pow_iff_symm_mem_Jx_pow tK m f.1).mp hfy
      exact deltaVar_mul_mem_Jx_pow_imp hm hgy hfy'
    · rw [mem_Jz_pow_iff_cyc_mem_Jx_pow]
      have hgz : (cyc K g).IsHomogeneous (d + 3 * (m - 1)) := cyc_isHomogeneous hgH
      have hfz' : deltaVar * cyc K g ∈ Jx tK ^ m := by
        rw [← cyc_deltaVar, ← map_mul, ← hfg]
        exact (mem_Jz_pow_iff_cyc_mem_Jx_pow m f.1).mp hfz
      exact deltaVar_mul_mem_Jx_pow_imp hm hgz hfz'
  · rintro ⟨g, _, hfg⟩
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change Polynomial.divByMonic (evalSideX f.1) (Dpoly ^ m) = 0
      rw [hfg, map_mul, evalSideX_deltaVar, zero_mul, Polynomial.zero_divByMonic]
    · change Polynomial.divByMonic (evalSideY f.1) (Dpoly ^ m) = 0
      rw [hfg, map_mul, evalSideY_deltaVar, zero_mul, Polynomial.zero_divByMonic]
    · change Polynomial.divByMonic (evalSideZ f.1) (Dpoly ^ m) = 0
      rw [hfg, map_mul, evalSideZ_deltaVar, zero_mul, Polynomial.zero_divByMonic]

theorem deltaVar_ne_zero : (deltaVar : SK) ≠ 0 := by
  intro h
  have h1 : (deltaVar : SK).coeff (mkExp 1 1 1) = 1 := by
    rw [deltaVar_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
  rw [h] at h1
  simp at h1

private noncomputable def kerRhoMap (d m : ℕ) : V d m →ₗ[K] LinearMap.ker (rho d (m + 1)) where
  toFun g :=
    ⟨⟨deltaVar * g.1, deltaVar_mul_mem_V g.2⟩,
     (ker_rho d (m + 1) (Nat.succ_pos m) _).mpr ⟨g.1, g.2, rfl⟩⟩
  map_add' g₁ g₂ := by
    apply Subtype.ext; apply Subtype.ext; exact mul_add deltaVar g₁.1 g₂.1
  map_smul' c g := by
    apply Subtype.ext; apply Subtype.ext
    change deltaVar * (c • g.1) = c • (deltaVar * g.1)
    exact mul_smul_comm c deltaVar g.1

/-- Linear equivalence `V d m ≃ₗ[K] ker (rho d (m + 1))` given by multiplication by `deltaVar`. -/
noncomputable def kerRhoEquiv (d m : ℕ) : V d m ≃ₗ[K] LinearMap.ker (rho d (m + 1)) :=
  LinearEquiv.ofBijective (kerRhoMap d m)
    ⟨fun g₁ g₂ h => by
       have hval : deltaVar * g₁.1 = deltaVar * g₂.1 := congrArg (fun u => u.1.1) h
       exact Subtype.ext (mul_left_cancel₀ deltaVar_ne_zero hval),
     fun ⟨f, hf⟩ => by
       obtain ⟨g, hg, hfg⟩ := (ker_rho d (m + 1) (Nat.succ_pos m) f).mp hf
       refine ⟨⟨g, hg⟩, ?_⟩
       apply Subtype.ext; apply Subtype.ext; exact hfg.symm⟩

/-- Finite set of all degree-`N` monomial exponent triples in `Fin 3 →₀ ℕ`. -/
noncomputable def homogSet (N : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Finset.range (N + 1)).sigma (fun α => Finset.range (N + 1 - α))).image
    (fun p => mkExp p.1 p.2 (N - p.1 - p.2))

theorem mem_homogSet_iff (N : ℕ) (μ : Fin 3 →₀ ℕ) :
    μ ∈ homogSet N ↔ μ 0 + μ 1 + μ 2 = N := by
  simp only [homogSet, Finset.mem_image, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩
    dsimp only at hα hβ ⊢
    simp only [mkExp_zero, mkExp_one, mkExp_two]
    omega
  · intro hsum
    refine ⟨⟨μ 0, μ 1⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
    dsimp only
    exact ((eq_mkExp_iff μ (μ 0) (μ 1) (N - μ 0 - μ 1)).mpr ⟨rfl, rfl, by omega⟩).symm

private theorem sum_range_sub_eq_choose (N : ℕ) :
    ∑ α ∈ Finset.range (N + 1), (N + 1 - α) = Nat.choose (N + 2) 2 := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero]
    have hshift : ∀ x ∈ Finset.range (N + 1), N + 1 + 1 - (x + 1) = N + 1 - x := fun x _ => by omega
    rw [Finset.sum_congr rfl hshift, ih]
    rw [Nat.choose_succ_succ (N + 2) 1, Nat.choose_one_right, Nat.add_comm]

theorem card_homogSet (N : ℕ) : (homogSet N).card = Nat.choose (N + 2) 2 := by
  unfold homogSet
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_sigma]
    simp [sum_range_sub_eq_choose]
  · rintro ⟨α₁, β₁⟩ _ ⟨α₂, β₂⟩ _ hEq
    rcases mkExp_inj hEq with ⟨rfl, rfl, _⟩
    rfl

/-- Explicit `K`-linear equivalence `homogeneousSubmodule (Fin 3) K N ≃ₗ[K] (homogSet N → K)`. -/
noncomputable def equivHomog (N : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 3) K N ≃ₗ[K] (homogSet N → K) where
  toFun f μ := f.1.coeff μ.1
  map_add' f g := by ext μ; simp
  map_smul' c f := by ext μ; simp
  invFun c :=
    ⟨∑ μ : homogSet N, MvPolynomial.monomial μ.1 (c μ),
     by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ _ => ?_
      refine isHomogeneous_iff_sum.mpr fun ν hν => ?_
      rw [MvPolynomial.coeff_monomial] at hν
      split_ifs at hν with hEq
      · subst hEq
        exact (mem_homogSet_iff N μ.1).mp μ.2
      · exact absurd rfl hν⟩
  left_inv f := by
    apply Subtype.ext
    ext ν
    rw [MvPolynomial.coeff_sum]
    by_cases hν : ν ∈ homogSet N
    · rw [Finset.sum_eq_single ⟨ν, hν⟩]
      · simp
      · intro b _ hbn
        have hne : b.1 ≠ ν := fun h => hbn (Subtype.ext h)
        simp [MvPolynomial.coeff_monomial, hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · have hc0 : f.1.coeff ν = 0 := by
        by_contra hne
        exact hν ((mem_homogSet_iff N ν).mpr (isHomogeneous_iff_sum.mp f.2 ν hne))
      rw [hc0]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : b.1 ≠ ν := fun h => hν (h ▸ b.2)
      simp [MvPolynomial.coeff_monomial, hne]
  right_inv c := by
    ext μ
    dsimp only
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single μ]
    · simp
    · intro b _ hbm
      have hne : b.1 ≠ μ.1 := fun h => hbm (Subtype.ext h)
      simp [MvPolynomial.coeff_monomial, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot

instance instFiniteHomogeneousSubmodule (N : ℕ) :
    Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin 3) K N) :=
  Module.Finite.equiv (equivHomog N).symm

theorem finrank_homogeneousSubmodule (N : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin 3) K N) = Nat.choose (N + 2) 2 := by
  rw [(equivHomog N).finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_coe, card_homogSet]

instance instFiniteV (d m : ℕ) : Module.Finite K (V d m) := by
  have hle : V d m ≤ MvPolynomial.homogeneousSubmodule (Fin 3) K (d + 3 * m) := inf_le_right
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- Normal-form exponent index sets for `J_x^m`, `J_y^m`, `J_z^m` in degree `d + 3 * m`. -/
noncomputable def Exdm (d m : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (homogSet (d + 3 * m)).filter fun μ => μ 0 < m ∧ μ 1 < 3 * (m - μ 0)

noncomputable def Eydm (d m : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (homogSet (d + 3 * m)).filter fun μ => μ 1 < m ∧ μ 2 < 3 * (m - μ 1)

noncomputable def Ezdm (d m : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (homogSet (d + 3 * m)).filter fun μ => μ 2 < m ∧ μ 0 < 3 * (m - μ 2)

theorem mem_Exdm_iff (d m : ℕ) (μ : Fin 3 →₀ ℕ) :
    μ ∈ Exdm d m ↔ μ 0 + μ 1 + μ 2 = d + 3 * m ∧ μ 0 < m ∧ μ 1 < 3 * (m - μ 0) := by
  simp [Exdm, mem_homogSet_iff]

theorem mem_Eydm_iff (d m : ℕ) (μ : Fin 3 →₀ ℕ) :
    μ ∈ Eydm d m ↔ μ 0 + μ 1 + μ 2 = d + 3 * m ∧ μ 1 < m ∧ μ 2 < 3 * (m - μ 1) := by
  simp [Eydm, mem_homogSet_iff]

theorem mem_Ezdm_iff (d m : ℕ) (μ : Fin 3 →₀ ℕ) :
    μ ∈ Ezdm d m ↔ μ 0 + μ 1 + μ 2 = d + 3 * m ∧ μ 2 < m ∧ μ 0 < 3 * (m - μ 2) := by
  simp [Ezdm, mem_homogSet_iff]

private theorem two_mul_sum_three_sub (m : ℕ) :
    2 * ∑ α ∈ Finset.range m, 3 * (m - α) = 3 * m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero]
    have hshift : ∀ x ∈ Finset.range m, 3 * (m + 1 - (x + 1)) = 3 * (m - x) := fun x _ => by omega
    rw [Finset.sum_congr rfl hshift, mul_add, ih]
    ring

theorem card_Exdm (d m : ℕ) : (Exdm d m).card = 3 * m * (m + 1) / 2 := by
  set S := (Finset.range m).sigma (fun α => Finset.range (3 * (m - α)))
  have heq : Exdm d m = S.image (fun p => mkExp p.1 p.2 (d + 3 * m - p.1 - p.2)) := by
    ext μ
    simp only [mem_Exdm_iff, Finset.mem_image, S, Finset.mem_sigma, Finset.mem_range]
    constructor
    · rintro ⟨hsum, h0, h1⟩
      refine ⟨⟨μ 0, μ 1⟩, ⟨h0, h1⟩, ?_⟩
      dsimp only
      exact ((eq_mkExp_iff μ (μ 0) (μ 1) (d + 3 * m - μ 0 - μ 1)).mpr ⟨rfl, rfl, by omega⟩).symm
    · rintro ⟨⟨α, β⟩, ⟨hα, hβ⟩, rfl⟩
      dsimp only at hα hβ ⊢
      simp only [mkExp_zero, mkExp_one, mkExp_two]
      exact ⟨by omega, hα, hβ⟩
  rw [heq, Finset.card_image_of_injOn]
  · rw [Finset.card_sigma]
    simp only [Finset.card_range]
    have h2 := two_mul_sum_three_sub m
    omega
  · rintro ⟨α₁, β₁⟩ _ ⟨α₂, β₂⟩ _ hEq
    rcases mkExp_inj hEq with ⟨rfl, rfl, _⟩
    rfl

theorem card_Eydm (d m : ℕ) : (Eydm d m).card = 3 * m * (m + 1) / 2 := by
  have heq : Eydm d m = (Exdm d m).image (Finsupp.mapDomain fin3Cycle) := by
    ext μ
    simp only [mem_Eydm_iff, Finset.mem_image, mem_Exdm_iff]
    constructor
    · rintro ⟨hsum, h1, h2⟩
      refine ⟨μ.mapDomain fin3Cycle.symm, ⟨?_, ?_, ?_⟩, ?_⟩
      · simp; omega
      · simpa using h1
      · simpa using h2
      · rw [← Finsupp.mapDomain_comp]
        have hc : fin3Cycle ∘ fin3Cycle.symm = id := funext fin3Cycle.apply_symm_apply
        rw [hc, Finsupp.mapDomain_id]
    · rintro ⟨ν, ⟨hsum, h0, h1⟩, rfl⟩
      simp only [mapDomain_fin3Cycle_zero, mapDomain_fin3Cycle_one, mapDomain_fin3Cycle_two]
      exact ⟨by omega, h0, h1⟩
  rw [heq, Finset.card_image_of_injective _ (Finsupp.mapDomain_injective fin3Cycle.injective),
    card_Exdm]

theorem card_Ezdm (d m : ℕ) : (Ezdm d m).card = 3 * m * (m + 1) / 2 := by
  have heq : Ezdm d m = (Eydm d m).image (Finsupp.mapDomain fin3Cycle) := by
    ext μ
    simp only [mem_Ezdm_iff, Finset.mem_image, mem_Eydm_iff]
    constructor
    · rintro ⟨hsum, h2, h0⟩
      refine ⟨μ.mapDomain fin3Cycle.symm, ⟨?_, ?_, ?_⟩, ?_⟩
      · simp; omega
      · simpa using h2
      · simpa using h0
      · rw [← Finsupp.mapDomain_comp]
        have hc : fin3Cycle ∘ fin3Cycle.symm = id := funext fin3Cycle.apply_symm_apply
        rw [hc, Finsupp.mapDomain_id]
    · rintro ⟨ν, ⟨hsum, h1, h2⟩, rfl⟩
      simp only [mapDomain_fin3Cycle_zero, mapDomain_fin3Cycle_one, mapDomain_fin3Cycle_two]
      exact ⟨by omega, h1, h2⟩
  rw [heq, Finset.card_image_of_injective _ (Finsupp.mapDomain_injective fin3Cycle.injective),
    card_Eydm]

/-- Triple normal-form coordinate projection map on degree `d + 3 * m` forms. -/
noncomputable def nfMap (d m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 3) K (d + 3 * m) →ₗ[K]
      (Exdm d m → K) × (Eydm d m → K) × (Ezdm d m → K) where
  toFun f :=
    (fun μ => (nfX tK m f.1).coeff μ.1,
     fun μ => (nfY tK m f.1).coeff μ.1,
     fun μ => (nfZ tK m f.1).coeff μ.1)
  map_add' f g := by
    refine Prod.ext (funext fun μ => by simp)
      (Prod.ext (funext fun μ => by simp) (funext fun μ => by simp))
  map_smul' c f := by
    refine Prod.ext (funext fun μ => by simp)
      (Prod.ext (funext fun μ => by simp) (funext fun μ => by simp))

private theorem ker_nfMap_iff (d m : ℕ)
    (f : MvPolynomial.homogeneousSubmodule (Fin 3) K (d + 3 * m)) :
    f ∈ LinearMap.ker (nfMap d m) ↔ f.1 ∈ V d m := by
  rw [LinearMap.mem_ker, mem_V_iff, mem_Jx_pow_iff_nfX_eq_zero, mem_Jy_pow_iff_nfY_eq_zero,
    mem_Jz_pow_iff_nfZ_eq_zero]
  have hH : f.1.IsHomogeneous (d + 3 * m) := f.2
  constructor
  · intro h0
    have hx0 : ∀ μ : Exdm d m, (nfX tK m f.1).coeff μ.1 = 0 := congrFun (congrArg Prod.fst h0)
    have hy0 : ∀ μ : Eydm d m, (nfY tK m f.1).coeff μ.1 = 0 := congrFun (congrArg (fun p => p.2.1) h0)
    have hz0 : ∀ μ : Ezdm d m, (nfZ tK m f.1).coeff μ.1 = 0 := congrFun (congrArg (fun p => p.2.2) h0)
    refine ⟨?_, ?_, ?_, hH⟩
    · ext μ
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_contra hne
      have hsup := nfX_support_subset tK m f.1 (MvPolynomial.mem_support_iff.mpr hne)
      have hdeg := isHomogeneous_iff_sum.mp (nfX_isHomogeneous tK m _ hH) μ hne
      exact hne (hx0 ⟨μ, (mem_Exdm_iff d m μ).mpr ⟨hdeg, hsup.1, hsup.2⟩⟩)
    · ext μ
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_contra hne
      have hsup := nfY_support_subset tK m f.1 (MvPolynomial.mem_support_iff.mpr hne)
      have hdeg := isHomogeneous_iff_sum.mp (nfY_isHomogeneous tK m _ hH) μ hne
      exact hne (hy0 ⟨μ, (mem_Eydm_iff d m μ).mpr ⟨hdeg, hsup.1, hsup.2⟩⟩)
    · ext μ
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_contra hne
      have hsup := nfZ_support_subset tK m f.1 (MvPolynomial.mem_support_iff.mpr hne)
      have hdeg := isHomogeneous_iff_sum.mp (nfZ_isHomogeneous tK m _ hH) μ hne
      exact hne (hz0 ⟨μ, (mem_Ezdm_iff d m μ).mpr ⟨hdeg, hsup.1, hsup.2⟩⟩)
  · rintro ⟨hx, hy, hz, _⟩
    refine Prod.ext (funext fun μ => by simp [nfMap, hx])
      (Prod.ext (funext fun μ => by simp [nfMap, hy]) (funext fun μ => by simp [nfMap, hz]))

private noncomputable def kerNfMapEquiv (d m : ℕ) :
    LinearMap.ker (nfMap d m) ≃ₗ[K] V d m where
  toFun f := ⟨f.1.1, (ker_nfMap_iff d m f.1).mp f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨⟨g.1, (mem_V_iff.mp g.2).2.2.2⟩, (ker_nfMap_iff d m _).mpr g.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem two_mul_choose_two (n : ℕ) :
    2 * Nat.choose (n + 2) 2 = (n + 2) * (n + 1) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ (n + 2) * (n + 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + 1) * (k + k + 1), by ring⟩
    · exact ⟨(2 * k + 3) * (k + 1), by ring⟩
  rcases heven with ⟨q, hq⟩
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub, hq]
  omega

private theorem dim_identity (d m : ℕ) :
    Nat.choose (d + 3 * m + 2) 2 =
      Nat.choose (d + 2) 2 + 3 * m * d + 3 * (3 * m * (m + 1) / 2) := by
  have h1 := two_mul_choose_two (d + 3 * m)
  have h2 := two_mul_choose_two d
  have h3 : 2 * (3 * m * (m + 1) / 2) = 3 * m * (m + 1) := by
    have heven : 2 ∣ m * (m + 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    rcases heven with ⟨q, hq⟩
    have hmul : 3 * m * (m + 1) = 2 * (3 * q) := by
      calc
        3 * m * (m + 1) = 3 * (m * (m + 1)) := by ring
        _ = 3 * (2 * q) := by rw [hq]
        _ = 2 * (3 * q) := by ring
    omega
  have hquad : (d + 3 * m + 2) * (d + 3 * m + 1) =
      (d + 2) * (d + 1) + 2 * (3 * m * d) + 3 * (3 * m * (m + 1)) := by ring
  omega

private theorem finrank_nfMap_codomain (d m : ℕ) :
    Module.finrank K ((Exdm d m → K) × (Eydm d m → K) × (Ezdm d m → K)) =
      3 * (3 * m * (m + 1) / 2) := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul, mul_one, card_Exdm, card_Eydm, card_Ezdm]
  omega

private theorem finrank_V_ge (d m : ℕ) :
    Nat.choose (d + 2) 2 + 3 * m * d ≤ Module.finrank K (V d m) := by
  have hrn := finrank_range_add_ker_sub_mod (nfMap d m)
  rw [finrank_homogeneousSubmodule, (kerNfMapEquiv d m).finrank_eq] at hrn
  have hle : Module.finrank K (LinearMap.range (nfMap d m)) ≤
      Module.finrank K ((Exdm d m → K) × (Eydm d m → K) × (Ezdm d m → K)) :=
    Submodule.finrank_le _
  rw [finrank_nfMap_codomain] at hle
  have hid := dim_identity d m
  omega

private theorem finrank_V_le (d m : ℕ) (hd : 1 ≤ d) :
    Module.finrank K (V d m) ≤ Nat.choose (d + 2) 2 + 3 * m * d := by
  induction m with
  | zero =>
    rw [V_zero_eq, finrank_homogeneousSubmodule]
    simp
  | succ m ih =>
    have hrn := finrank_range_add_ker_sub_sub (rho d (m + 1))
    have hker : Module.finrank K (LinearMap.ker (rho d (m + 1))) = Module.finrank K (V d m) :=
      (kerRhoEquiv d m).finrank_eq.symm
    have : Module.Finite K (W d (m + 1)) := finite_WZ d ((m + 1 : ℕ) : ℤ) hd
    have hrange : Module.finrank K (LinearMap.range (rho d (m + 1))) ≤ 3 * d := by
      calc
        Module.finrank K (LinearMap.range (rho d (m + 1)))
          ≤ Module.finrank K (W d (m + 1)) := Submodule.finrank_le _
        _ = 3 * d := finrank_W d (m + 1) hd
    rw [hker] at hrn
    have hmul : 3 * (m + 1) * d = 3 * m * d + 3 * d := by ring
    omega

/-- Exact dimension formula from `lem:restriction`(1). -/
theorem finrank_V (d m : ℕ) (hd : 1 ≤ d) :
    Module.finrank K (V d m) = Nat.choose (d + 2) 2 + 3 * m * d :=
  le_antisymm (finrank_V_le d m hd) (finrank_V_ge d m)

/-- Surjectivity of the triple normal-form projection (`lem:restriction`(3)). -/
theorem nfMap_surjective (d m : ℕ) (hd : 1 ≤ d) : Function.Surjective (nfMap d m) := by
  rw [← LinearMap.range_eq_top]
  apply eq_top_of_finrank_eq_mod
  have hrn := finrank_range_add_ker_sub_mod (nfMap d m)
  rw [finrank_homogeneousSubmodule, (kerNfMapEquiv d m).finrank_eq, finrank_V d m hd] at hrn
  rw [finrank_nfMap_codomain]
  have hid := dim_identity d m
  omega

/-- Explicit lifting of compatible normal forms (`lem:restriction`(3) in projector form). -/
theorem exists_homog_nf_eq (d m : ℕ) (hd : 1 ≤ d) {rx ry rz : SK}
    (hrxH : rx.IsHomogeneous (d + 3 * m))
    (hryH : ry.IsHomogeneous (d + 3 * m))
    (hrzH : rz.IsHomogeneous (d + 3 * m))
    (hrx : nfX tK m rx = rx) (hry : nfY tK m ry = ry) (hrz : nfZ tK m rz = rz) :
    ∃ F : SK, F.IsHomogeneous (d + 3 * m) ∧
      nfX tK m F = rx ∧ nfY tK m F = ry ∧ nfZ tK m F = rz := by
  obtain ⟨F, hF⟩ := nfMap_surjective d m hd
    (fun μ => rx.coeff μ.1, fun μ => ry.coeff μ.1, fun μ => rz.coeff μ.1)
  have hx0 : ∀ μ : Exdm d m, (nfX tK m F.1).coeff μ.1 = rx.coeff μ.1 :=
    congrFun (congrArg Prod.fst hF)
  have hy0 : ∀ μ : Eydm d m, (nfY tK m F.1).coeff μ.1 = ry.coeff μ.1 :=
    congrFun (congrArg (fun p => p.2.1) hF)
  have hz0 : ∀ μ : Ezdm d m, (nfZ tK m F.1).coeff μ.1 = rz.coeff μ.1 :=
    congrFun (congrArg (fun p => p.2.2) hF)
  refine ⟨F.1, F.2, ?_, ?_, ?_⟩
  · ext μ
    by_cases hμ : μ ∈ Exdm d m
    · exact hx0 ⟨μ, hμ⟩
    · have h1 : (nfX tK m F.1).coeff μ = 0 := by
        by_contra hne
        have hsup := nfX_support_subset tK m F.1 (MvPolynomial.mem_support_iff.mpr hne)
        have hdeg := isHomogeneous_iff_sum.mp (nfX_isHomogeneous tK m _ F.2) μ hne
        exact hμ ((mem_Exdm_iff d m μ).mpr ⟨hdeg, hsup.1, hsup.2⟩)
      have h2 : rx.coeff μ = 0 := by
        by_contra hne
        have hne' : (nfX tK m rx).coeff μ ≠ 0 := by rwa [hrx]
        have hsup := nfX_support_subset tK m rx (MvPolynomial.mem_support_iff.mpr hne')
        have hdeg := isHomogeneous_iff_sum.mp hrxH μ hne
        exact hμ ((mem_Exdm_iff d m μ).mpr ⟨hdeg, hsup.1, hsup.2⟩)
      rw [h1, h2]
  · ext μ
    by_cases hμ : μ ∈ Eydm d m
    · exact hy0 ⟨μ, hμ⟩
    · have h1 : (nfY tK m F.1).coeff μ = 0 := by
        by_contra hne
        have hsup := nfY_support_subset tK m F.1 (MvPolynomial.mem_support_iff.mpr hne)
        have hdeg := isHomogeneous_iff_sum.mp (nfY_isHomogeneous tK m _ F.2) μ hne
        exact hμ ((mem_Eydm_iff d m μ).mpr ⟨hdeg, hsup.1, hsup.2⟩)
      have h2 : ry.coeff μ = 0 := by
        by_contra hne
        have hne' : (nfY tK m ry).coeff μ ≠ 0 := by rwa [hry]
        have hsup := nfY_support_subset tK m ry (MvPolynomial.mem_support_iff.mpr hne')
        have hdeg := isHomogeneous_iff_sum.mp hryH μ hne
        exact hμ ((mem_Eydm_iff d m μ).mpr ⟨hdeg, hsup.1, hsup.2⟩)
      rw [h1, h2]
  · ext μ
    by_cases hμ : μ ∈ Ezdm d m
    · exact hz0 ⟨μ, hμ⟩
    · have h1 : (nfZ tK m F.1).coeff μ = 0 := by
        by_contra hne
        have hsup := nfZ_support_subset tK m F.1 (MvPolynomial.mem_support_iff.mpr hne)
        have hdeg := isHomogeneous_iff_sum.mp (nfZ_isHomogeneous tK m _ F.2) μ hne
        exact hμ ((mem_Ezdm_iff d m μ).mpr ⟨hdeg, hsup.1, hsup.2⟩)
      have h2 : rz.coeff μ = 0 := by
        by_contra hne
        have hne' : (nfZ tK m rz).coeff μ ≠ 0 := by rwa [hrz]
        have hsup := nfZ_support_subset tK m rz (MvPolynomial.mem_support_iff.mpr hne')
        have hdeg := isHomogeneous_iff_sum.mp hrzH μ hne
        exact hμ ((mem_Ezdm_iff d m μ).mpr ⟨hdeg, hsup.1, hsup.2⟩)
      rw [h1, h2]

/-- Lifting any triple of homogeneous forms modulo `(J_x^m, J_y^m, J_z^m)` (`lem:restriction`(3)). -/
theorem exists_homog_sub_mem_J_pow (d m : ℕ) (hd : 1 ≤ d) {hx hy hz : SK}
    (hhx : hx.IsHomogeneous (d + 3 * m))
    (hhy : hy.IsHomogeneous (d + 3 * m))
    (hhz : hz.IsHomogeneous (d + 3 * m)) :
    ∃ F : SK, F.IsHomogeneous (d + 3 * m) ∧
      F - hx ∈ Jx tK ^ m ∧ F - hy ∈ Jy tK ^ m ∧ F - hz ∈ Jz tK ^ m := by
  obtain ⟨F, hFH, hFx, hFy, hFz⟩ := exists_homog_nf_eq d m hd
    (nfX_isHomogeneous tK m _ hhx) (nfY_isHomogeneous tK m _ hhy) (nfZ_isHomogeneous tK m _ hhz)
    (nfX_idempotent tK m hx) (nfY_idempotent tK m hy) (nfZ_idempotent tK m hz)
  refine ⟨F, hFH, ?_, ?_, ?_⟩
  · rw [mem_Jx_pow_iff_nfX_eq_zero, map_sub, hFx, sub_self]
  · rw [mem_Jy_pow_iff_nfY_eq_zero, map_sub, hFy, sub_self]
  · rw [mem_Jz_pow_iff_nfZ_eq_zero, map_sub, hFz, sub_self]

private noncomputable def kerRhoZeroMap (d : ℕ) (h3 : 3 ≤ d) :
    MvPolynomial.homogeneousSubmodule (Fin 3) K (d - 3) →ₗ[K] LinearMap.ker (rho d 0) where
  toFun g :=
    ⟨⟨deltaVar * g.1, by
        rw [V_zero_eq, MvPolynomial.mem_homogeneousSubmodule]
        have h := deltaVar_isHomogeneous.mul g.2
        have hdeg : 3 + (d - 3) = d := by omega
        rwa [hdeg] at h⟩,
     by
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change Polynomial.divByMonic (evalSideX (deltaVar * g.1)) (Dpoly ^ 0) = 0
          rw [map_mul, evalSideX_deltaVar, zero_mul, Polynomial.zero_divByMonic]
        · change Polynomial.divByMonic (evalSideY (deltaVar * g.1)) (Dpoly ^ 0) = 0
          rw [map_mul, evalSideY_deltaVar, zero_mul, Polynomial.zero_divByMonic]
        · change Polynomial.divByMonic (evalSideZ (deltaVar * g.1)) (Dpoly ^ 0) = 0
          rw [map_mul, evalSideZ_deltaVar, zero_mul, Polynomial.zero_divByMonic]⟩
  map_add' g₁ g₂ := by
    apply Subtype.ext; apply Subtype.ext; exact mul_add deltaVar g₁.1 g₂.1
  map_smul' c g := by
    apply Subtype.ext; apply Subtype.ext
    change deltaVar * (c • g.1) = c • (deltaVar * g.1)
    exact mul_smul_comm c deltaVar g.1

private theorem ker_rho_zero_finrank (d : ℕ) (hd : 1 ≤ d) :
    Module.finrank K (LinearMap.ker (rho d 0)) + 3 * d = Nat.choose (d + 2) 2 := by
  by_cases h3 : 3 ≤ d
  · have heq : MvPolynomial.homogeneousSubmodule (Fin 3) K (d - 3) ≃ₗ[K]
        LinearMap.ker (rho d 0) :=
      LinearEquiv.ofBijective (kerRhoZeroMap d h3)
        ⟨fun g₁ g₂ h => Subtype.ext (mul_left_cancel₀ deltaVar_ne_zero (congrArg (fun u => u.1.1) h)),
         fun ⟨f, hf⟩ => by
           have hx : evalSideX f.1 = 0 := by
             have h := rho_fst_spec f; rw [hf] at h; simpa using h.symm
           have hy : evalSideY f.1 = 0 := by
             have h := rho_snd_fst_spec f; rw [hf] at h; simpa using h.symm
           have hz : evalSideZ f.1 = 0 := by
             have h := rho_snd_snd_spec f; rw [hf] at h; simpa using h.symm
           have hH : f.1.IsHomogeneous d := by simpa using (mem_V_iff.mp f.2).2.2.2
           obtain ⟨g, hgH, hfg⟩ := factor_deltaVar_of_evalSides_zero hH hx hy hz
           refine ⟨⟨g, hgH⟩, ?_⟩
           apply Subtype.ext; apply Subtype.ext; exact hfg.symm⟩
    rw [← heq.finrank_eq, finrank_homogeneousSubmodule]
    have h1 := two_mul_choose_two d
    have h2 := two_mul_choose_two (d - 3)
    have hsub1 : d - 3 + 2 = d - 1 := by omega
    have hsub2 : d - 3 + 1 = d - 2 := by omega
    rw [hsub1, hsub2] at h2
    rw [hsub1]
    have hquad : (d + 2) * (d + 1) = (d - 1) * (d - 2) + 2 * (3 * d) := by
      set k := d - 3
      have hd3 : d = k + 3 := by omega
      have h1' : d - 1 = k + 2 := by omega
      have h2' : d - 2 = k + 1 := by omega
      rw [h1', h2', hd3]
      ring
    omega
  · have hbot : LinearMap.ker (rho d 0) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf
      have hx : evalSideX f.1 = 0 := by
        have h := rho_fst_spec f; rw [hf] at h; simpa using h.symm
      have hy : evalSideY f.1 = 0 := by
        have h := rho_snd_fst_spec f; rw [hf] at h; simpa using h.symm
      have hz : evalSideZ f.1 = 0 := by
        have h := rho_snd_snd_spec f; rw [hf] at h; simpa using h.symm
      have hH : f.1.IsHomogeneous d := by simpa using (mem_V_iff.mp f.2).2.2.2
      have hpos := exists_deltaVar_mul_of_evalSides_zero hH hx hy hz
      apply Subtype.ext
      ext μ
      change f.1.coeff μ = (0 : SK).coeff μ
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_contra hne
      have hp := hpos μ (MvPolynomial.mem_support_iff.mpr hne)
      have hdeg := isHomogeneous_iff_sum.mp hH μ hne
      omega
    rw [hbot, finrank_bot, zero_add]
    have hd12 : d = 1 ∨ d = 2 := by omega
    rcases hd12 with rfl | rfl <;> decide

/-- Surjectivity of `rho d m : V d m → W d m` (`lem:restriction`(2)). -/
theorem rho_surjective (d m : ℕ) (hd : 1 ≤ d) : Function.Surjective (rho d m) := by
  rw [← LinearMap.range_eq_top]
  have : Module.Finite K (W d m) := finite_WZ d (m : ℤ) hd
  apply eq_top_of_finrank_eq_sub
  rw [finrank_W d m hd]
  cases m with
  | zero =>
    have hrn := finrank_range_add_ker_sub_sub (rho d 0)
    rw [finrank_V d 0 hd] at hrn
    have hk := ker_rho_zero_finrank d hd
    omega
  | succ m =>
    have hrn := finrank_range_add_ker_sub_sub (rho d (m + 1))
    rw [finrank_V d (m + 1) hd, (kerRhoEquiv d m).finrank_eq.symm, finrank_V d m hd] at hrn
    have hmul : 3 * (m + 1) * d = 3 * m * d + 3 * d := by ring
    omega

end Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112
