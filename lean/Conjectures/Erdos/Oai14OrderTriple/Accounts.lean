import Conjectures.Erdos.Oai14OrderTriple.Ledger2
import Conjectures.Erdos.Oai14OrderTriple.Reflection
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
SPDX-License-Identifier: Apache-2.0
Symmetry of the two-variable archimedean interaction.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Edges Edges.Patch NumberField.ComplexEmbedding OAI.NumberTheory.Beal.Cone
open scoped ComplexConjugate
variable (τ : K →+* ℂ) (σ ρ : Gal(K/ℚ))
variable (f : α → Band) (a b a' : Profile K α) (x : ℝ)
omit [IsGalois ℚ K] in
lemma kernel_swap (x y : ℝ) : Patch.kernel τ σ ρ x y = Patch.kernel τ ρ σ y x := by
  have he : related (mark τ σ) (mark τ ρ) ↔ related (mark τ ρ) (mark τ σ) :=
    ⟨equivalence.symm,equivalence.symm⟩
  unfold Patch.kernel
  rw [he,eq_comm (a:=σ)]
  simp only [← neg_sub x y,hook_neg,add_comm y x]

omit [IsGalois ℚ K] in
lemma interaction_swap (I J : Band) : interaction τ σ ρ I J = interaction τ ρ σ J I := by
  simp only [interaction,curl,kernel_swap τ σ ρ]
  ring

omit [IsGalois ℚ K] in
lemma arch_terms :
    archAt τ f a b =
      (∑ σ, ∑ i, a i σ * b i σ * (start (f i).lo⁻¹ - start (f i).hi⁻¹)) -
        (∑ σ, ∑ i, ∑ ρ, ∑ j, a i σ * b j ρ * interaction τ σ ρ (f i) (f j))/2 := by
  simp only [archAt,bandBill,mul_sub (a _ _),sum_sub_distrib,mul_div_assoc',mul_sum,
    ← sum_div,mul_assoc]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
A calculus of symmetric quadratic forms for the packet account.
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter
open scoped Classical BigOperators
variable {X ι : Type} [AddCommGroup X] [Module ℝ X]
structure Law (W : X → X → ℝ) : Prop where
  symm : ∀ a b, W a b = W b a
  lin : ∀ a b c x, W (a+x • b) c = W a c + x * W b c

namespace Law
variable {W : X → X → ℝ} (h : Law W)
include h

lemma add (a b c : X) : W (a+b) c = W a c + W b c := by
  simpa using h.lin a b c 1

lemma zero (c : X) : W 0 c = 0 := by
  have he := h.add 0 0 c
  rw [add_zero] at he
  linarith

lemma scale (a b : X) (x : ℝ) : W (x • a) b = x * W a b := by
  simpa [h.zero] using h.lin 0 a b x

lemma sub (a b c : X) : W (a-b) c = W a c - W b c := by
  simpa [sub_eq_add_neg] using h.lin a b c (-1)

lemma sum (s : Finset ι) (a : ι → X) (b : X) : W (∑ i ∈ s, a i) b =
    ∑ i ∈ s, W (a i) b := by
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [sum_insert hi,h.add,ih,sum_insert hi]

lemma double (a b : X) : W (a+b) (a+b) = W a a + 2*W a b + W b b := by
  rw [h.add,h.symm a,h.add,h.symm b (a+b),h.add,h.symm b a]
  ring

lemma square (a : X) (x : ℝ) : W (x • a) (x • a) = x^2 * W a a := by
  rw [h.scale,h.symm,h.scale,pow_two,mul_assoc]

end Law

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Bilinearity of the real form.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Edges Edges.Patch NumberField.ComplexEmbedding OAI.NumberTheory.Beal.Cone
open scoped ComplexConjugate
variable (τ : K →+* ℂ) (σ ρ : Gal(K/ℚ))
variable (f : α → Band) (a b a' : Profile K α) (x : ℝ)
lemma flip_pair {ι κ : Type} [Fintype ι] [Fintype κ] (p : ι → κ → ι → κ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, p i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, p i j k l := by
  have he (i : ι) : (∑ j, ∑ k, ∑ l, p i j k l) = ∑ k, ∑ j, ∑ l, p i j k l := sum_comm
  simp only [he]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => by
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun l i => ∑ j, p i j k l)]
    exact sum_congr rfl fun _ _ => sum_comm

omit [IsGalois ℚ K] in
lemma arch_sym : archAt τ f a b = archAt τ f b a := by
  rw [arch_terms,arch_terms,flip_pair]
  congr 1
  · exact sum_congr rfl fun σ _ => sum_congr rfl fun i _ => by rw [mul_comm (a i σ)]
  congr 1
  refine sum_congr rfl fun ρ _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun σ _ => sum_congr rfl fun i _ => ?_
  rw [interaction_swap,mul_comm (a i σ)]

omit [IsGalois ℚ K] in
lemma real_sym : realForm f a b = realForm f b a := by
  unfold realForm
  congr 1
  exact funext fun τ => arch_sym τ f a b

omit [IsGalois ℚ K] in
lemma real_lin : realForm f (a+x • b) a' = realForm f a a' + x * realForm f b a' := by
  simp only [realForm,archAt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
    sum_add_distrib,mul_assoc,← mul_sum,expect_add_distrib,← mul_expect]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Variance with unequal positive shares.
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter
open scoped Classical BigOperators
variable {X ι : Type} [AddCommGroup X] [Module ℝ X]
namespace Law
variable {W : X → X → ℝ} (h : Law W)
include h

lemma deviation (a p : X) (s : ℝ) (hs : 0 < s) :
    W (a-s • p) (a-s • p)/s = W a a / s - 2*W a p + s*W p p := by
  rw [h.sub,h.symm a,h.sub,h.scale,h.symm p a,h.symm (s • p),h.sub,h.scale,
    h.symm a (s • p),h.scale,h.symm p a,h.symm p (s • p),h.scale]
  field_simp
  ring

lemma variance [Fintype ι] (s : ι → ℝ) (hs : ∀ i, 0 < s i) (he : ∑ i, s i = 1)
    (a : ι → X) (p : X) (hp : ∑ i, a i = p) :
    ∑ i, W (a i - s i • p) (a i - s i • p) / s i =
      (∑ i, W (a i) (a i) / s i) - W p p := by
  simp only [fun i => h.deviation (a i) p (s i) (hs i),sum_add_distrib,sum_sub_distrib,
    ← sum_mul,← mul_sum,← h.sum,hp,he]
  ring
end Law

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The basic bilinear forms in the transfer inequality.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
variable (hζ : IsPrimitiveRoot ζ M) (Q : Finset Nat.Primes)
omit [IsGalois ℚ K] in
lemma law_inner (f : α → Band) : Law (inner (K:=K) f) where
  symm a b := by simp only [inner,mul_comm]
  lin a b c x := by
    simp only [inner,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      sum_add_distrib,mul_add,mul_sum,mul_assoc,mul_left_comm x]

omit [IsGalois ℚ K] in
lemma law_real (f : α → Band) : Law (realForm (K:=K) f) :=
  ⟨real_sym f,real_lin f⟩

omit [IsGalois ℚ K] in
lemma mass_lin (f : α → Band) (a b : Profile K α) (x : ℝ) :
    mass f (a+x • b) = mass f a + x * mass f b := by
  simp only [mass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,
    mul_add,mul_sum,mul_left_comm x]

omit [IsGalois ℚ K] in
lemma length_lin (f : α → Band) (a b : Profile K α) (x : ℝ) :
    length f (a+x • b) = length f a + x * length f b := by
  simp only [length,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,
    mul_add,mul_sum,mul_left_comm x]

omit [IsGalois ℚ K] in
lemma law_joint (f : α → Band) : Law (joint (K:=K) f) where
  symm a b := by unfold joint; ring
  lin a b c x := by rw [joint,mass_lin,length_lin,joint,joint]; ring

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Combining the elementary laws with normalized place weights.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
variable (hζ : IsPrimitiveRoot ζ M) (Q : Finset Nat.Primes)
def duty : ℝ :=
  ∑ v ∈ places K Q, v.place.weight * (2 * levy v (L v))

def debt (a b : Profile K α) : ℝ :=
  ∑ v ∈ places K Q, v.place.weight * raw (V v) (L v) a b

def basic (a b : Profile K α) :=
  realForm f a b + joint f a b + (duty L Q * inner f a b - debt V L Q a b)

lemma law_debt : Law (debt V L Q) where
  symm a b := sum_congr rfl fun v _ => by rw [raw_sym]
  lin a b c x := by simp only [debt,raw_lin,mul_add,mul_sum,sum_add_distrib,mul_left_comm x]

lemma law_basic : Law (basic V L Q) where
  symm a b := by
    rw [basic,basic,real_sym,(law_joint f).symm,(law_inner f).symm,(law_debt V L Q).symm]
  lin a b c x := by
    simp only [basic,real_lin,(law_joint f).lin,(law_inner f).lin,(law_debt V L Q).lin]
    ring

lemma law_finite : Law (finite V L hζ Q) where
  symm a b := sum_congr rfl fun v _ => by rw [local_sym]
  lin a b c x := by simp only [finite,local_lin,mul_add,mul_sum,sum_add_distrib,mul_left_comm x]

lemma law_augmented : Law (augmented V L hζ Q) where
  symm a b := by
    rw [augmented,augmented,real_sym,(law_joint f).symm,(law_finite V L hζ Q).symm]
  lin a b c x := by
    simp only [augmented,real_lin,(law_joint f).lin,(law_finite V L hζ Q).lin]
    ring

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Using the augmentation only on the squared deviations.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
variable (hζ : IsPrimitiveRoot ζ M) (Q : Finset Nat.Primes)
lemma basic_le (a : Profile K α) : basic V L Q a a ≤ augmented V L hζ Q a a := by
  refine add_le_add le_rfl ?_
  rw [duty,debt,sum_mul,← sum_sub_distrib]
  refine sum_le_sum fun v _ => ?_
  rw [mul_assoc,← mul_sub]
  exact mul_le_mul_of_nonneg_left (raw_diagonal _ _ _ _) v.place.weight_pos.le

def varianceCost {ι : Type} [Fintype ι] (W : Profile K α → Profile K α → ℝ)
    (s : ι → ℝ) (y : ι → Profile K α) (p : Profile K α) :=
  (∑ i, W (y i) (y i)/s i) - W p p

lemma variance_le {ι : Type} [Fintype ι] (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (he : ∑ i, s i = 1) (y : ι → Profile K α) (p : Profile K α) (hp : ∑ i, y i = p) :
    varianceCost (basic V L Q) s y p ≤ varianceCost (augmented V L hζ Q) s y p := by
  unfold varianceCost
  rw [← (law_basic V L Q).variance s hs he y p hp,
    ← (law_augmented V L hζ Q).variance s hs he y p hp]
  exact sum_le_sum fun i _ => div_le_div_of_nonneg_right (basic_le _ _ _ _ _) (hs i).le

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The normalized diagonal dominates the logarithmic root discriminant.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
variable (hζ : IsPrimitiveRoot ζ M) (Q : Finset Nat.Primes)
open OrderTriple.Graph OAI.NumberTheory.ABC

lemma duty_lower :
    ∀ᶠ Q in atTop, logRootDiscriminant K ≤ duty L Q := by
  filter_upwards [all_charges (1:Gal(K/ℚ)) (discr K:K)] with Q hQ
  have he : atInfinity (discr K:K) = log |(discr K:ℝ)| := by
    simp [atInfinity]
  rw [logRootDiscriminant,← he,← hQ,localSum,duty,sum_div]
  refine sum_le_sum fun v _ => ?_
  rw [chargeAt,map_intCast,mul_div_assoc,levy,← mul_div_assoc 2]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_
    (Nat.cast_nonneg _)) v.place.weight_pos.le
  let _ := LinearOrder.lift' (Fintype.equivFin (Branch v.resPrime K))
    (Fintype.equivFin (Branch v.resPrime K)).injective
  simpa only [pow_zero,div_one] using ((L v).prism K).diag_discr 0

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The linear correction to a rescaled kernel.
-/
noncomputable section
namespace OrderTriple.Edges.Patch
open Real Finset NumberField
open scoped Classical Topology BigOperators
variable {K D : Type} [Field K] [NumberField K] (τ : K →+* ℂ)
  {c p q r s : ℝ} (G : Patch K D) (i j : D)
lemma hook_div (x : ℝ) (hc : 0 < c) :
    hook (x/c) = (hook x - |x| *log c)/c := by
  by_cases hx : x = 0
  · simp [hx,hook]
  rw [hook,hook,abs_div,abs_of_pos hc,log_div hx hc.ne']
  ring

def correction (σ ρ : Gal(K/ℚ)) (x y : ℝ) :=
  if related (mark τ σ) (mark τ ρ) then
    if σ = ρ then |y-x| else -|y+x|
  else 0

lemma kernel_div (σ ρ : Gal(K/ℚ)) (x y : ℝ) (hc : 0 < c) :
    kernel τ σ ρ (x/c) (y/c) = (kernel τ σ ρ x y - correction τ σ ρ x y * log c)/c := by
  unfold kernel correction
  split
  · split
    · rw [← sub_div,hook_div _ hc]
    rw [← add_div,hook_div _ hc]
    ring
  ring

lemma curl_div (σ ρ : Gal(K/ℚ)) (p q r s : ℝ) (hc : 0 < c) :
    curl (kernel τ σ ρ) (p/c) (q/c) (r/c) (s/c) =
      (curl (kernel τ σ ρ) p q r s - curl (correction τ σ ρ) p q r s * log c)/c := by
  simp only [curl,kernel_div τ _ _ _ _ hc]
  ring

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
The correction vanishes between distinct occupied intervals.
-/
noncomputable section
namespace OrderTriple.Edges.Patch
open Real Finset NumberField
open scoped Classical Topology BigOperators
variable {K D : Type} [Field K] [NumberField K] (τ : K →+* ℂ)
  {c p q r s : ℝ} (G : Patch K D) (i j : D)
lemma correction_eq :
    curl (correction τ (G.label i) (G.label j)) (G.p i) (G.q i) (G.p j) (G.q j) =
      if i = j then 2 * G.w i else 0 := by
  have hi := G.lt i
  have hj := G.lt j
  have pi := G.high i
  have pj := G.high j
  have qi := G.pos i
  have qj := G.pos j
  by_cases he : i = j
  · subst j
    simp only [curl,correction,w,related,true_or,ite_true,sub_self,abs_zero,
      abs_of_nonneg (sub_nonneg.mpr hi.le),abs_of_nonpos (sub_nonpos.mpr hi.le)]
    ring
  rw [ite_eq_right he]
  by_cases h : G.label i = G.label j
  · simp only [curl,correction,h,related,true_or,ite_true]
    rcases G.sep h he with h|h
    · rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      ring
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring
  simp only [curl,correction,ite_eq_right h]
  split
  · rw [abs_of_pos (by positivity),abs_of_pos (by positivity),
      abs_of_pos (by positivity),abs_of_pos (by positivity)]
    ring
  ring

lemma start_div (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) :
    Sign.start (p/c) (q/c) = (Sign.start p q - (p-q)*log c/2)/c := by
  unfold Sign.start Energy.F
  rw [log_div hp.ne' hc.ne',log_div hq.ne' hc.ne']
  ring

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
Cancellation of logarithmic scale terms in the real price.
-/
noncomputable section
namespace OrderTriple.Edges.Patch
open Real Finset NumberField
open scoped Classical Topology BigOperators
variable {K D : Type} [Field K] [NumberField K] (τ : K →+* ℂ)
  {c p q r s : ℝ} (G : Patch K D) (i j : D)
variable [Fintype D]

lemma zoomAt (hc : 0 < c) :
    (∑ i, Sign.start (G.p i/c) (G.q i/c)) -
    (∑ i, ∑ j, curl (kernel τ (G.label i) (G.label j))
      (G.p i/c) (G.q i/c) (G.p j/c) (G.q j/c))/4 =
    ((∑ i, Sign.start (G.p i) (G.q i)) -
    (∑ i, ∑ j, curl (kernel τ (G.label i) (G.label j))
      (G.p i) (G.q i) (G.p j) (G.q j))/4)/c := by
  simp only [fun i => start_div (G.high i) (G.pos i) hc,
    curl_div τ _ _ _ _ _ _ hc,correction_eq,← sum_div,sum_sub_distrib,← sum_mul]
  simp only [sum_ite_eq,mem_univ,ite_true,← mul_sum,w,sum_sub_distrib]
  ring

lemma zoom (hc : 0 < c) :
    value (endings G.label (fun i => G.p i / c) (fun i => G.q i / c)) =
      value (endings G.label G.p G.q)/c := by
  rw [spread,spread,expect_div]
  exact congrArg _ (funext fun τ => zoomAt τ G hc)

end OrderTriple.Edges.Patch
end

/-
SPDX-License-Identifier: Apache-2.0
The characteristic profile of one row of marked intervals.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
def realOrders (w : Orders K α) : Profile K α := fun i σ => w i σ
def markedProfile := realOrders (Mosaic.binary Y)

omit [Fintype α] in
lemma marked_val (i : α) (σ : Gal(K/ℚ)) :
    markedProfile Y i σ = if i ∈ Y σ then 1 else 0 := by
  simp [markedProfile,realOrders,Mosaic.binary]

lemma marked_sum (F : Gal(K/ℚ) → α → ℝ) :
    ∑ i : Mark Y, F i.1 i.2.val = ∑ σ, ∑ j, markedProfile Y j σ * F σ j := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun σ _ => ?_
  simp only [marked_val,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  exact sum_coe_sort _ (F σ)

lemma marked_inner :
    inner (tile G z) (markedProfile Y) (markedProfile Y) = R G z Y := by
  have h (i : α) (σ : Gal(K/ℚ)) : markedProfile Y i σ * markedProfile Y i σ =
      markedProfile Y i σ := by rw [marked_val]; split <;> simp
  simp only [inner,h]
  simp only [marked_val,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [← sum_filter,filter_mem_eq_inter,univ_inter]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Removing the leaf share from the archimedean rate.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
variable [IsTotallyComplex K]
open Edges.Patch

lemma rate_zoom :
    unitRate G z Y l = (𝔼 τ : K →+* ℂ,
      ((∑ i : Mark Y, Sign.start (tile G z i.2.val).lo⁻¹ (tile G z i.2.val).hi⁻¹) -
        (∑ i : Mark Y, ∑ j : Mark Y, curl (Patch.kernel τ i.1 j.1)
          (tile G z i.2.val).lo⁻¹ (tile G z i.2.val).hi⁻¹
          (tile G z j.2.val).lo⁻¹ (tile G z j.2.val).hi⁻¹)/4))/T.share l := by
  rw [unitRate,rate_eq]
  have h := zoom (patch G z Y zero_lt_one) (T.share_pos l)
  rw [spread] at h
  rw [spread]
  conv_rhs at h => rw [spread]
  simpa only [patch,one_div,div_one] using h

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The diagonal and pair terms restricted to the selected intervals.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
omit [LinearOrder α] [Fintype α] in
lemma price_start (I : Band) :
    start I.lo⁻¹ - start I.hi⁻¹ =
      2 * Sign.start I.lo⁻¹ I.hi⁻¹ - I.width * log (2 * π) := by
  simp only [start,Sign.start,Energy.F,Kummer.offset,Band.width,one_div]
  ring

lemma marked_front :
    (∑ σ, ∑ i, markedProfile Y i σ * markedProfile Y i σ *
      (start (tile G z i).lo⁻¹ - start (tile G z i).hi⁻¹)) =
    2 * (∑ i : Mark Y, Sign.start (tile G z i.2.val).lo⁻¹ (tile G z i.2.val).hi⁻¹) -
      R G z Y * log (2 * π) := by
  rw [show R G z Y = ∑ i : Mark Y, (tile G z i.2.val).width from by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun σ _ => (sum_coe_sort _ (fun i => (tile G z i).width)).symm,
    mul_sum,sum_mul,← sum_sub_distrib]
  simp only [← price_start]
  rw [marked_sum Y (fun _ i => start (tile G z i).lo⁻¹ - start (tile G z i).hi⁻¹)]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun i _ => by rw [marked_val]; split <;> simp

lemma marked_pair (τ : K →+* ℂ) :
    (∑ i : Mark Y, ∑ j : Mark Y, interaction τ i.1 j.1 (tile G z i.2.val) (tile G z j.2.val)) =
      ∑ σ, ∑ i, ∑ ρ, ∑ j, markedProfile Y i σ * markedProfile Y j ρ *
        interaction τ σ ρ (tile G z i) (tile G z j) := by
  rw [marked_sum Y (fun σ i => ∑ j : Mark Y, interaction τ σ j.1 (tile G z i) (tile G z j.2.val))]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun i _ => ?_
  rw [marked_sum Y (fun ρ j => interaction τ σ ρ (tile G z i) (tile G z j))]
  simp only [mul_sum,mul_assoc]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The two linear moments of the selected intervals.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
lemma marked_mass : mass (tile G z) (markedProfile Y) = R G z Y := by
  simp only [mass,marked_val,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [← sum_filter,filter_mem_eq_inter,univ_inter]

lemma marked_length : length (tile G z) (markedProfile Y) = span G Y := by
  simp only [length,marked_val,mul_sum,mul_ite,mul_one,mul_zero,tile,Arc.band_len,Mesh.part]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [← sum_filter,filter_mem_eq_inter,univ_inter]; rfl

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Matching the rate with the expected real form.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
variable [IsTotallyComplex K]
lemma marked_rate :
    unitRate G z Y l =
      ((realForm (tile G z) (markedProfile Y) (markedProfile Y) +
        R G z Y * log (2 * π))/2)/T.share l := by
  rw [rate_zoom,realForm]
  congr 1
  conv_rhs =>
    arg 1
    arg 2
    rw [← Fintype.expect_const (ι:=K →+* ℂ) (a:=R G z Y * log (2 * π))]
  rw [← expect_add_distrib,expect_div]
  congr 1
  funext τ
  rw [arch_terms,marked_front,← marked_pair]
  unfold interaction
  ring

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The spectral part of the quadratic form equals twice the local contact.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local 
variable [IsGalois ℚ K] {f : α → Band} {v : FinPlace K} (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
omit [LinearOrder α] in
lemma raw_match (B : Mosaic v.resPrime f) (C : Fontaine v.resPrime) (a : Profile K α) :
    raw B C a a = 2 * Graph.spectrum B (C.prism K) a := by
  simp only [raw,Graph.spectrum,Prism.quadratic,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [LinearOrder α] in
lemma debt_spectrum (a : Profile K α) :
    debt V L Q a a = 2 * localSum Q (fun v => Graph.spectrum (V v) ((L v).prism K) a) := by
  simp only [debt,localSum,raw_match,mul_sum,mul_left_comm (2:ℝ)]

omit [LinearOrder α] in
lemma debt_match (a : Orders K α) :
    debt V L Q (realOrders a) (realOrders a) =
    2 * localSum Q (fun v => (V v).contact ((L v).prism K) a) := by
  rw [debt_spectrum]
  rfl

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The complete coefficient of one leaf.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
variable [IsTotallyComplex K]

def shell (f : α → Band) (D : ℝ) (a : Profile K α) :=
  realForm f a a + joint f a a + D * inner f a a

lemma leaf_value :
    2 * constantPart G z 0 Y l =
      shell (tile G z) (OAI.NumberTheory.ABC.logRootDiscriminant K) (markedProfile Y) /
        T.share l := by
  rw [constantPart,marked_rate,shell,joint,marked_mass,marked_length,marked_inner,
    Width.sphereTerm,log_mul (by positivity : (2:ℝ)*π ≠ 0) (exp_pos 1).ne',log_exp]
  ring

lemma leaf_le {D : ℝ} (hD : OAI.NumberTheory.ABC.logRootDiscriminant K ≤ D) :
    2 * constantPart G z 0 Y l ≤ shell (tile G z) D (markedProfile Y) / T.share l := by
  rw [leaf_value,shell,shell,marked_inner]
  exact div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hD (R_pos G z Y))) (T.share_pos l).le

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
A packet is the sum of its binary leaf profiles.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
def atom (Y : Pattern T K α) (l : T.Loc) := markedProfile (row Y l)
def packet (Y : Pattern T K α) := realOrders (atOutput Y)

omit [LinearOrder α] [Fintype α] in
lemma atom_eval (Y : Pattern T K α) (i : α) (σ : Gal(K/ℚ)) :
    (∑ l, atom Y l) i σ = ∑ l, atom Y l i σ := by
  rw [Finset.sum_apply,Finset.sum_apply]

omit [LinearOrder α] [Fintype α] in
lemma atom_sum (Y : Pattern T K α) : ∑ l, atom Y l = packet Y := by
  ext j σ
  rw [atom_eval]
  simp only [packet,atom,atOutput,realOrders,onLeaf,Nat.cast_sum,markedProfile]

lemma packet_mass (Y : Pattern T K α) : mass (tile G z) (packet Y) = volume G z Y := by
  exact mass_output

lemma packet_length {n : ℕ} (Y : ℕ → Pattern T K α) (j : Fin (n+1)) :
    length (tile G z) (packet (Y j.val)) = wager G Y j := by
  have h : length (tile G z) (packet (Y j.val)) =
      ∑ l : T.Loc, length (tile G z) (atom (Y j.val) l) := by
    rw [← atom_sum]
    simp only [length,atom_eval,mul_sum]
    rw [sum_comm (f:=fun l i => ∑ σ, (tile G z i).len * atom (Y j.val) l i σ)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [h,wager,Fintype.sum_prod_type]
  exact sum_congr rfl fun l _ => marked_length G z (row (Y j.val) l)

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Accounting for all leaf terms of a packet.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local 
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
omit [IsTotallyComplex K] in
lemma debt_atoms :
    ∑ l, debt V L Q (atom X l) (atom X l) / T.share l =
      2 * localSum Q (fun v => total_contact (V v) ((L v).prism K) X) := by
  have he (l : T.Loc) : atom X l = realOrders (onLeaf X l) := rfl
  simp only [he,debt_match,total_contact,localSum,mul_sum,← mul_div_assoc,sum_div]
  rw [sum_comm]

lemma atom_fee (hD : OAI.NumberTheory.ABC.logRootDiscriminant K ≤ duty L Q) :
    2 * (residual G z 0 X - localSum Q (fun v => total_contact (V v) ((L v).prism K) X)) ≤
      ∑ l, basic V L Q (atom X l) (atom X l)/T.share l := by
  rw [mul_sub,← debt_atoms,Press.residual,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  refine (sub_le_sub (leaf_le G z (row X i) i hD) le_rfl).trans ?_
  rw [← sub_div,basic,← add_sub_assoc]
  exact le_rfl

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Preservation of all order moments by a filtration isomorphism.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OrderTriple.Graph Finset Matrix
open scoped Classical BigOperators
variable {K I J : Type} [Field K] [CharZero K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {b : I → ℕ} {q : J → ℕ}
omit [CharZero K] in
lemma trace_pass (P : Passage K b q) (f : ℕ → K) :
    ∑ i, f (b i) = ∑ j, f (q j) := by
  have h (i : I) (j : J) : f (b i) * (P.via i j * P.rev j i) =
      f (q j) * (P.rev j i * P.via i j) := by
    by_cases hx : P.via i j = 0
    · simp [hx]
    by_cases hy : P.rev j i = 0
    · simp [hy]
    rw [le_antisymm (P.support i j hx) (P.reverse j i hy),mul_comm (P.via i j)]
  calc
    _ = ∑ i, f (b i) * (P.via * P.rev) i i := by simp [P.right]
    _ = ∑ j, f (q j) * (P.rev * P.via) j j := by
      simp only [Matrix.mul_apply,Finset.mul_sum,h]
      exact sum_comm
    _ = _ := by simp [P.left]

lemma trace_power (P : Passage K b q) (k : ℕ) :
    ∑ j, (q j:ℝ)^k = ∑ i, (b i:ℝ)^k := by
  have h : ∑ j, (q j)^k = ∑ i, (b i)^k := by
    exact_mod_cast (trace_pass P (fun n => (n:K)^k)).symm
  exact_mod_cast h

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Uniform averages of scalar offsets on a surjective unit quotient.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local 
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : Endowment K} {A₁ : Tariff E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : Tariff E G rank)
omit [IsTotallyComplex K] in
lemma quotient_average {m : ℕ} [NeZero m] (ψ : Gal(K/ℚ) →* (ZMod m)ˣ)
    (hψ : Function.Surjective ψ) (F : (ZMod m)ˣ → ℝ) :
    ∑ σ, F (ψ σ) = finrank ℚ K * (Quadratic.fraction m * ∑ u, F u) := by
  have h₁ (σ : Gal(K/ℚ)) : ∑ u, F (ψ σ * u) = ∑ u, F u :=
    Equiv.sum_comp (Equiv.mulLeft (ψ σ)) F
  have h₂ (u : (ZMod m)ˣ) : ∑ σ, F (ψ σ * u) = ∑ σ, F (ψ σ) := by
    obtain ⟨τ,rfl⟩ := hψ u
    simp only [← map_mul]
    exact Equiv.sum_comp (Equiv.mulRight τ) (fun σ => F (ψ σ))
  have he := sum_comm (s:=univ) (t:=univ) (f:=fun σ u => F (ψ σ * u))
  simp only [h₁,h₂,sum_const,nsmul_eq_mul,card_univ] at he
  rw [← Nat.card_eq_fintype_card (α:=Gal(K/ℚ)),IsGalois.card_aut_eq_finrank] at he
  rw [Quadratic.fraction,mul_left_comm,he,inv_mul_cancel_left₀]
  exact_mod_cast (Fintype.card_pos (α:=(ZMod m)ˣ)).ne'

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Integration of linear and quadratic moments across the mesh.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local 
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : Endowment K} {A₁ : Tariff E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : Tariff E G rank)
omit [IsGalois ℚ K] [IsTotallyComplex K] [LinearOrder α] [DecidableEq J] in
lemma mass_family (f : α → Band) (g : J → Profile K α) :
    mass f (fun i σ => ∑ j, g j i σ) = ∑ j, mass f (g j) := by
  simp only [mass,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun j i => ∑ σ, (f i).width*g j i σ)]
  exact sum_congr rfl fun _ _ => sum_comm

omit [IsGalois ℚ K] [IsTotallyComplex K] [LinearOrder α] in
lemma mass_plus (f : α → Band) (a b : Profile K α) :
    mass f (fun i σ => a i σ + b i σ) = mass f a + mass f b := by
  simp only [mass,sum_add_distrib,mul_add]

omit [IsGalois ℚ K] [IsTotallyComplex K] [LinearOrder α] in
lemma mass_times (f : α → Band) (a : Profile K α) (x : ℝ) :
    mass f (fun i σ => x * a i σ) = x * mass f a := by
  simp only [mass,mul_sum,mul_left_comm x]

omit [IsTotallyComplex K] [LinearOrder α] in
lemma flat_square (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (f : α → Band) (q : α → ℕ) :
    mass (K:=K) f (fun i _ => (q i:ℝ)^2) = finrank ℚ K * squareR f q := by
  simp only [mass,sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank,squareR,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Measuring a reciprocal interval, including the empty case.
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
def slice (x y t : ℝ) := if x < t⁻¹ ∧ t⁻¹ ≤ y then (1:ℝ) else 0

lemma slice_score (hc : 0 < c) (h₁ : c ≤ 1) (hd : 5 ≤ d) (hx : 1/5 ≤ x) (hy : y ≤ 1) :
    Scored c d (slice x y) (max 0 (y-x)) := by
  have hcd : c ≤ d := by linarith
  by_cases he : x < y
  · have hxp : 0 < x := by linarith
    have hyp := hxp.trans he
    have hle : y⁻¹ ≤ x⁻¹ := (inv_lt_inv₀ hyp hxp).mpr he |>.le
    have hs : Set.Ico y⁻¹ x⁻¹ ⊆ Set.Ico c d := by
      intro t ht
      exact ⟨le_trans (le_trans h₁ (one_le_inv₀ hyp |>.mpr hy)) ht.1,
        ht.2.trans_le (le_trans ((inv_le_comm₀ hxp (by norm_num : (0:ℝ)<5)).mpr
          (by rwa [← one_div])) hd)⟩
    rw [max_eq_right (sub_nonneg.mpr he.le)]
    have h := (Scored.whole (inv_pos.mpr hyp) hle).cut hle hcd hs
    rw [inv_inv,inv_inv] at h
    refine h.congr hcd ?_
    intro t ht
    have hp := hc.trans_le ht.1
    simp only [slice,Set.mem_Ico,inv_le_comm₀ hyp hp,lt_inv_comm₀ hxp hp,and_comm]
  rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt he))]
  have h := (Scored.whole hc hcd).scale 0
  simp only [zero_mul] at h
  exact h.congr hcd fun _ _ => (ite_eq_right fun h => he (h.1.trans_le h.2)).symm

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Cell intersections at a positive frequency ratio in either direction.
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
def cell (A : Cell) (t : ℝ) := A.order * slice A.lo A.hi t

lemma cell_down (A B : Cell) (t : ℝ) (hr : 0 < r) :
    cell A t * cell B (t/r) =
    B.order * A.order * slice (max (B.lo/r) A.lo) (min (B.hi/r) A.hi) t := by
  simp only [cell,slice,max_lt_iff,le_min_iff,div_lt_iff₀ hr,le_div_iff₀ hr,inv_div,
    div_eq_mul_inv r t,mul_comm t⁻¹ r]
  split_ifs <;> first | ring1 | tauto

lemma cell_up (A B : Cell) (t : ℝ) (hr : 0 < r) :
    cell A t * cell B (r*t) =
    A.order * B.order * slice (max (A.lo) (B.lo*r)) (min A.hi (B.hi*r)) t := by
  rw [cell,cell]
  simp only [slice,max_lt_iff,le_min_iff]
  rw [mul_inv_rev,← div_eq_mul_inv]
  simp only [lt_div_iff₀ hr,div_le_iff₀ hr]
  split_ifs <;> first | ring1 | tauto

def inCore (A : Cell) := 1/5 ≤ A.lo ∧ A.hi ≤ 1

lemma score_down (hc : 0 < c) (h₁ : c ≤ 1) (hd : 5 ≤ d) (h : inCore A) (B : Cell)
    (hr : 0 < r) :
    Scored c d (fun t => cell A t * cell B (t/r)) (intersection B A r) := by
  refine ((slice_score hc h₁ hd (h.1.trans (le_max_right (B.lo/r) _))
    ((min_le_right (B.hi/r) _).trans h.2)).scale (B.order*A.order)).congr (by linarith) ?_
  exact fun t _ => (cell_down A B t hr).symm

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Both prime shifts in the autocorrelation of a reciprocal cell.
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
lemma score_up (hc : 0 < c) (h₁ : c ≤ 1) (hd : 5 ≤ d) (h : inCore A) (B : Cell)
    (hr : 0 < r) :
    Scored c d (fun t => cell A t * cell B (r*t) /r) (intersection A B r) := by
  have hs := ((slice_score hc h₁ hd (h.1.trans (le_max_left _ (B.lo*r)))
    ((min_le_left _ (B.hi*r)).trans h.2)).scale (A.order*B.order)).scale r⁻¹
  refine (hs.val ?_).congr (by linarith) ?_
  · rw [inv_mul_eq_div,mul_div_assoc,← max_div_div_right hr.le,zero_div,sub_div,
      ← min_div_div_right hr.le,← max_div_div_right hr.le,mul_div_cancel_right₀ _ hr.ne',
      mul_div_cancel_right₀ _ hr.ne']
    rfl
  exact fun t _ => by rw [cell_up A B t hr,inv_mul_eq_div]

lemma paired_cell (hc : 0 < c) (h₁ : c ≤ 1) (hd : 5 ≤ d) (h : inCore A) (B : Cell)
    (hr : 0 < r) :
    Scored c d (fun t => cell A t * (cell B (t/r) + cell B (r*t) / r))
      (intersection B A r + intersection A B r) := by
  exact ((score_down hc h₁ hd h B hr).add (score_up hc h₁ hd h B hr)).congr
    (by linarith) fun _ _ => by ring

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The multiplicity of each cover in reciprocal coordinates.
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
def baseFn (k : Cover) (t : ℝ) := (Column.multiplicity k t : ℝ)

lemma low_core : inCore DL := by norm_num [inCore,DL]
lemma high_core : inCore DH := by norm_num [inCore,DH]
lemma x_core : inCore X := by norm_num [inCore,X]

lemma cell_val (A : Cell) (hl : 0 < A.lo) (hh : 0 < A.hi) (ht : 0 < t) :
    cell A t = A.order * (if A.hi⁻¹ ≤ t ∧ t < A.lo⁻¹ then 1 else 0) := by
  simp only [cell,slice,lt_inv_comm₀ hl ht,inv_le_comm₀ ht hh,and_comm]

lemma base_d (ht : 0 < t) : baseFn .D t = cell DL t + cell DH t := by
  rw [cell_val _ (by norm_num [DL]) (by norm_num [DL]) ht,
    cell_val _ (by norm_num [DH]) (by norm_num [DH]) ht]
  norm_num [baseFn,Column.multiplicity,DL,DH]
  split_ifs <;> norm_num <;> grind

lemma base_x (ht : 0 < t) : baseFn .X t = cell X t := by
  rw [cell_val _ (by norm_num [X]) (by norm_num [X]) ht]
  norm_num [baseFn,Column.multiplicity,X]
  split_ifs <;> norm_num <;> grind

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The common-profile score of the two shifts.
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
lemma base_pair (k : Cover) (hc : 0 < c) (h₁ : c ≤ 1) (hd : 5 ≤ d) (hr : 0 < r) :
    Scored c d (fun t => baseFn k t * (baseFn k (t/r) + baseFn k (r*t) / r))
      (2*overlap k r) := by
  cases k
  · have h := (((paired_cell hc h₁ hd low_core DL hr).add
      (paired_cell hc h₁ hd low_core DH hr)).add
      (paired_cell hc h₁ hd high_core DL hr)).add
      (paired_cell hc h₁ hd high_core DH hr)
    refine (h.val ?_).congr (by linarith) ?_
    · rw [overlap]; ring
    intro t ht
    have hp := hc.trans_le ht.1
    rw [base_d hp,base_d (div_pos hp hr),base_d (mul_pos hr hp)]
    ring
  refine ((paired_cell hc h₁ hd x_core X hr).val ?_).congr (by linarith) ?_
  · rw [overlap,two_mul]
  intro t ht
  have hp := hc.trans_le ht.1
  rw [base_x hp,base_x (div_pos hp hr),base_x (mul_pos hr hp)]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Reindexing the scalar contact on the available prime shifts.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
lemma jump_contact (p : Nat.Primes) (k : Cover) (hN : 4 ≤ N) :
    log p.val * ∑ j ∈ jumps p N, Energy.overlap k (p.val^j:ℕ) = Energy.contact k p := by
  let S := (jumps p N).image Nat.pred
  have hh : Function.support (fun i : ℕ => Energy.overlap k (p.val^(i+1):ℕ)) ⊆ ↑S := by
    intro i hi
    have hle : p.val^(i+1) ≤ 4 := by
      by_contra! h
      exact hi (Energy.large k (by exact_mod_cast h))
    exact mem_image.mpr ⟨i+1,jumps_mem.mpr ⟨by omega,hle.trans hN⟩,rfl⟩
  rw [Energy.contact,finsum_eq_sum_of_support_subset _ hh]
  unfold S
  rw [sum_image]
  · exact congrArg (log p.val * ·) (sum_congr rfl fun j hj => by
      rw [show j.pred + 1 = j from Nat.succ_pred_eq_of_pos (jumps_mem.mp hj).1])
  intro i hi j hj he
  exact (Nat.succ_pred_eq_of_pos (jumps_mem.mp hi).1).symm.trans
    ((congrArg Nat.succ he).trans (Nat.succ_pred_eq_of_pos (jumps_mem.mp hj).1))

lemma extend_flat (u : ZMod M) (x : ℝ) : extend (fun _ => x) u = x := by
  unfold extend
  split
  · rw [sum_const,card_univ,nsmul_eq_mul,count_units,
      mul_div_cancel_left₀ _ (sub_pos.mpr (aux_one M)).ne']
  rfl

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The finite pairing of a common order with itself.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
def baseSignal (k : Cover) (t : ℝ) : UnitsM M → ℝ := fun _ => baseFn k t

lemma base_read (k : Cover) (p : Nat.Primes) (j : UnitsM M) (hc : 0 < c)
    (h₁ : c ≤ 1) (hd : 5 ≤ d) (hN : 4 ≤ N) :
    Scored c d (fun t => baseFn k t * readPrime p N (baseSignal k) t j)
      (-(2*Energy.contact k p)) := by
  have hr (i : ℕ) : 0 < ((p.val^i:ℕ):ℝ) := by exact_mod_cast pow_pos p.prop.pos i
  have h := (Scored.sum (jumps p N) (fun i _ => base_pair k hc h₁ hd (hr i))).scale (-log p.val)
  refine (h.val ?_).congr (by linarith) ?_
  · rw [← mul_sum,← jump_contact p k hN]; ring
  intro t _
  unfold readPrime down up baseSignal
  simp only [extend_flat,sub_self,mul_zero,zero_sub,← mul_sum]
  ring

omit [Fintype α] [IsGalois ℚ K] in
lemma base_enc {q : α → ℕ} {k : Cover} (hζ : IsPrimitiveRoot ζ M)
    (he : Graph.Depicts f q k) :
    Encoded f hζ (fun i _ => (q i:ℝ)) (baseSignal k) where
  atBand i t ht := by funext σ; simp [baseSignal,baseFn,he.val i t ht]
  away t _ ho := by
    have he' : Column.multiplicity k t = 0 := by
      by_contra! h
      exact (not_exists.mpr ho) (he.cover t (Nat.pos_of_ne_zero h))
    funext j; simp [baseSignal,baseFn,he']

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
A positive common integration interval for every finite mesh.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
lemma any_span (f : α → Band) : ∃ c d, Inside f c d ∧ c ≤ 1 ∧ 5 ≤ d := by
  let S := insert 1 (univ.image fun i => (f i).lo)
  let U := insert 5 (univ.image fun i => (f i).hi)
  have hs : S.Nonempty := insert_nonempty _ _
  have hu : U.Nonempty := insert_nonempty _ _
  have hc : S.min' hs ≤ 1 := min'_le _ _ (mem_insert_self ..)
  have hd : 5 ≤ U.max' hu := le_max' _ _ (mem_insert_self ..)
  refine ⟨_,_,⟨?_,by linarith,?_⟩,hc,hd⟩
  · have hh : ∀ x ∈ S, 0 < x := by
      intro x hx
      rcases mem_insert.mp hx with rfl|h
      · norm_num
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (f i).pos
    exact hh _ (min'_mem _ _)
  intro i t ht
  exact ⟨le_trans (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))) ht.1,
    ht.2.trans_le (le_max' U (f i).hi (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))⟩

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Evaluation of the polarized form on the unshifted base orders.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
lemma base_total (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
    {q : α → ℕ} {k : Cover} (he : Graph.Depicts f q k) :
    localForm A F hζ (fun i _ => q i) (fun i _ => q i) =
      Module.finrank ℚ K * (-(2 * Energy.contact k v.resPrime)) := by
  obtain ⟨c,d,hf,hc,hd⟩ := any_span f
  obtain ⟨N,hN⟩ := exists_nat_ge (max (d/c) 4)
  have hn' := (div_le_iff₀ hf.start).mp ((le_max_left _ _).trans hN)
  have h4 : 4 ≤ N := by exact_mod_cast ((le_max_right _ _).trans hN)
  have hb := base_enc hζ he
  have h := score_prime A F hf hn' hb hb.records
  have hl (σ : Gal(K/ℚ)) (_ : σ ∈ univ) := base_read k v.resPrime (shade hζ σ) hf.start hc hd h4
  apply h.unique
  have hh := Scored.sum univ hl
  rw [sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank] at hh
  exact hh

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The remaining base charge is exactly a discriminant diagonal.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open OrderTriple.Graph Module
include hζ in
lemma base_debit (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime)
    {q : α → ℕ} {k : Cover} (he : Graph.Depicts f q k) :
    finrank ℚ K * (Energy.contact k v.resPrime/2) + residualBase A F q =
      levy v F * (finrank ℚ K * squareR f q)/2 := by
  let a : Profile K α := fun i _ => q i
  have ht := base_total A F hζ he
  change localForm A F hζ a a = _ at ht
  have hi : inner f a a = finrank ℚ K * squareR f q := by
    simpa only [inner,mass,a,sq] using flat_square K f q
  have hl := local_uniform A F hζ (fun i => (q i:ℝ))
  change localForm A F hζ a a = 2 * levy v F * inner f a a - raw A F a a at hl
  rw [hl,hi,raw_match] at ht
  change 2 * levy v F * _ - 2 * A.contact (F.prism K) (allBranches K q) = _ at ht
  have hd : (F.prism K).diag 0 = levy v F * finrank ℚ K := by
    rw [levy,div_mul_cancel₀ _ (by exact_mod_cast finrank_pos.ne')]
  rw [residualBase,hd]
  linear_combination ht/4

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Exact first moment of the base on every mesh depicting a cover.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas 
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Energy
lemma cell_measure {I : Cell} (hc : 0 < c) (h₁ : c ≤ 1) (hd : 5 ≤ d)
    (hh : inCore I) (hI : I.lo ≤ I.hi) :
    Scored c d (cell I) I.mass := by
  have he := (slice_score hc h₁ hd hh.1 hh.2).scale I.order
  rw [max_eq_right (sub_nonneg.mpr hI)] at he
  exact he

lemma base_measure (k : Cover) (hc : 0 < c) (h₁ : c ≤ 1) (hd : 5 ≤ d) :
    Scored c d (baseFn k) (R k) := by
  cases k
  · exact ((cell_measure hc h₁ hd low_core (by norm_num [DL])).add
      (cell_measure hc h₁ hd high_core (by norm_num [DH]))).congr (by linarith)
        fun _ ht => (base_d (hc.trans_le ht.1)).symm
  exact (cell_measure hc h₁ hd x_core (by norm_num [X])).congr (by linarith)
    fun _ ht => (base_x (hc.trans_le ht.1)).symm

lemma depicts_mass {q : α → ℕ} {k : Cover} (he : Graph.Depicts f q k) (hs : Apart f) :
    Graph.weightR f q = R k := by
  obtain ⟨c,d,hf,hc,hd⟩ := any_span f
  have h := score_partition hf (y:=fun i => (q i:ℝ)) (Y:=baseFn k) hs
    (fun i t ht => by rw [baseFn,he.val i t ht]) (by
      intro t _ hh
      have he' : Column.multiplicity k t = 0 := Nat.eq_zero_of_not_pos
        fun h => (not_exists.mpr hh) (he.cover t h)
      simp [baseFn,he'])
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans
    (h.unique (base_measure k hf.start hc hd))

end OrderTriple.Torus
end
