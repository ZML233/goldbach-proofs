import Conjectures.Erdos.Oai14OrderTriple.Normalized2
import Conjectures.Erdos.Oai14OrderTriple.Residual

/-
SPDX-License-Identifier: Apache-2.0
An exceptional residual profile and its cyclotomic resolution.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable  {f : α → Band} {B H₀ p c D : ℝ}
variable {σ₀ : Gal(K/ℚ)} (x : UnitsM M)
structure RareProfile (α : Type) (hζ : IsPrimitiveRoot ζ M) (σ₀ : Gal(K/ℚ)) where
  common : α → UnitsM M → ℕ
  special : α → UnitsM M → ℕ
  side : Bool
  outside : ∀ i y, y ≠ Torus.shade hζ σ₀ → special i y = common i y
  ordered : ∀ i y, if side then common i y ≤ special i y else special i y ≤ common i y

def representative (x : UnitsM M) : PartOf (Torus.shade hζ) x :=
  ⟨(shade_onto hζ x).choose,(shade_onto hζ x).choose_spec⟩

namespace RareProfile
variable (P : RareProfile α hζ σ₀)
def source (ω : α × Gal(K/ℚ)) :=
  if ω.2 = σ₀ then P.special ω.1 (Torus.shade hζ ω.2) else P.common ω.1 (Torus.shade hζ ω.2)

def resolved (g : Gal(K/ℚ)) (y : UnitsM M) (i : α) :=
  if g = (representative hζ (Torus.shade hζ g)).val then
    P.special i (Torus.shade hζ g*y)
  else P.common i (Torus.shade hζ g*y)

def pick (σ₀ : Gal(K/ℚ)) (ω : α × Gal(K/ℚ)) : PartOf (Torus.shade hζ) x :=
  if h : Torus.shade hζ (σ₀*ω.2⁻¹) = x then ⟨σ₀*ω.2⁻¹,h⟩ else representative hζ x

def ordinary (ω : α × Gal(K/ℚ)) := P.common ω.1 (x*Torus.shade hζ ω.2)
def exception (ω : α × Gal(K/ℚ)) := P.special ω.1 (x*Torus.shade hζ ω.2)

end RareProfile

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Determine the exceptional position in each fibre before and after the sort.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable  {f : α → Band} {B H₀ p c D : ℝ}
variable {σ₀ : Gal(K/ℚ)} (x : UnitsM M)
variable (P : RareProfile α hζ σ₀)
omit [Fintype α] [LinearOrder α]
omit [IsGalois ℚ K] in
lemma shade_criterion (g σ : Gal(K/ℚ)) :
    Torus.shade hζ (g*σ⁻¹) = x ↔ x*Torus.shade hζ σ = Torus.shade hζ g := by
  rw [shade_mul,show Torus.shade hζ σ⁻¹ = (Torus.shade hζ σ)⁻¹ by
    rw [Torus.shade,Torus.shade,map_inv],eq_comm,eq_mul_inv_iff_mul_eq]

lemma resolve_before :
    insidePart (translated (P.source hζ)).ord (Torus.shade hζ) x =
      markedOne (P.ordinary hζ x) (P.exception hζ x) (RareProfile.pick hζ x σ₀) := by
  funext ω g
  change P.source hζ (changeSlot g.val ω) = _
  simp only [RareProfile.source,changeSlot,shade_mul,g.property,markedOne,
    RareProfile.ordinary,RareProfile.exception]
  by_cases h : Torus.shade hζ (σ₀*ω.2⁻¹) = x
  · rw [RareProfile.pick,dite_eq_left h]
    simp only [Subtype.ext_iff,eq_mul_inv_iff_mul_eq]
  rw [P.outside _ _ (mt (shade_criterion hζ x σ₀ ω.2).mpr h),ite_self,ite_self]

lemma resolve_after :
    insidePart (decoded (Torus.shade hζ) (P.resolved hζ)).ord (Torus.shade hζ) x =
      markedOne (P.ordinary hζ x) (P.exception hζ x) (fun _ => representative hζ x) := by
  funext ω g
  change P.resolved hζ g.val (Torus.shade hζ ω.2) ω.1 = _
  simp only [RareProfile.resolved,g.property,markedOne,RareProfile.ordinary,
    RareProfile.exception,Subtype.ext_iff]
  rw [show (representative hζ (Torus.shade hζ g.val)).val = (representative hζ x).val from congrArg (fun u => (representative hζ u).val) g.property]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
A terminal for all exceptional scalar profiles, with a size bound depending only on the field.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable  {f : α → Band} {B H₀ p c D : ℝ}
variable {σ₀ : Gal(K/ℚ)} (x : UnitsM M)
variable (P : RareProfile α hζ σ₀)
omit [Fintype α] [LinearOrder α]
def sortSize (K : Type) [Field K] [NumberField K] := (Fintype.card Gal(K/ℚ):ℝ)^2

lemma sort_every : ∃ s, Nonempty (Step (translated (P.source hζ))
    (decoded (Torus.shade hζ) (P.resolved hζ)) s (sortSize K)) := by
  apply sort_by_part K (χ:=Torus.shade hζ) (f:=(translated (P.source hζ)).ord)
    (f':=(decoded (Torus.shade hζ) (P.resolved hζ)).ord)
  intro y
  rw [resolve_before,resolve_after]
  have hp : respects P.side (P.ordinary hζ y) (P.exception hζ y) := by
    unfold respects
    split
    · intro ω; simpa [*,RareProfile.ordinary,RareProfile.exception] using
        P.ordered ω.1 (y*Torus.shade hζ ω.2)
    intro ω; simpa [*,RareProfile.ordinary,RareProfile.exception] using
      P.ordered ω.1 (y*Torus.shade hζ ω.2)
  have h : (Fintype.card (PartOf (Torus.shade hζ) y):ℝ) ≤ Fintype.card Gal(K/ℚ) :=
    Nat.cast_le.mpr (Fintype.card_subtype_le _)
  apply arrange_rare K _ _ hp (w:=Fintype.card Gal(K/ℚ)) (by positivity)
  · linarith [add_one_le_exp (Fintype.card Gal(K/ℚ):ℝ)]
  rw [sortSize,pow_two]
  exact mul_le_mul_of_nonneg_right h (by positivity)

def RareProfile.exit : Terminal (Torus.shade hζ) (P.source hζ) (sortSize K) :=
  ⟨P.resolved hζ,(sort_every hζ P).choose,(sort_every hζ P).choose_spec.some⟩

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Both the conjugate pairing and the archimedean kernel are equivariant under simultaneous translation.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable  {f : α → Band} {B H₀ p c D : ℝ}
variable {σ₀ : Gal(K/ℚ)} (x : UnitsM M)
open OrderTriple.Edges OrderTriple.Edges.Patch NumberField.ComplexEmbedding
open scoped ComplexConjugate
variable (φ₀ : K →+* ℂ) (g : Gal(K/ℚ))
omit [LinearOrder α]
omit [IsGalois ℚ K] in
lemma mark_mult (σ : Gal(K/ℚ)) (x : K) :
    mark φ₀ (g*σ) x = mark φ₀ σ (g⁻¹ x) := by
  rw [Edges.mark,Edges.mark,RingHom.comp_apply,RingHom.comp_apply, mul_inv_rev]
  rfl

lemma twin_mult (σ : Gal(K/ℚ)) :
    twin φ₀ (g*σ) = g * twin φ₀ σ := by
  apply mark_inj φ₀
  ext x
  rw [mark_twin,mark_mult,mark_twin]
  change conj (mark φ₀ (g*σ) x) = conj (mark φ₀ σ (g⁻¹ x))
  rw [mark_mult]

lemma interaction_mult (σ ρ : Gal(K/ℚ)) (I J : Band) :
    interaction φ₀ (g*σ) (g*ρ) I J = interaction φ₀ σ ρ I J := by
  simp only [Torus.interaction,curl,Torus.kernel_eq,twin_mult,mul_right_inj]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Identify the exact quadratic data needed for invariance under a change of rows.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable  {f : α → Band} {B H₀ p c D : ℝ}
variable {σ₀ : Gal(K/ℚ)} (x : UnitsM M)
open OrderTriple.Edges OrderTriple.Edges.Patch NumberField.ComplexEmbedding
open scoped ComplexConjugate
variable (φ₀ : K →+* ℂ) (g : Gal(K/ℚ))
omit [LinearOrder α]
def samePairs (A B : I → Profile K α) :=
  ∀ (φ : K →+* ℂ) (σ ρ : Gal(K/ℚ)), ρ = σ ∨ ρ = twin φ σ → ∀ i j,
    ∑ t, A t i σ * A t j ρ = ∑ t, B t i σ * B t j ρ

omit [DecidableEq I] in
lemma real_sum_eq {A B : I → Profile K α} (h : samePairs A B) :
    ∑ t, realForm f (A t) (A t) = ∑ t, realForm f (B t) (B t) := by
  simp only [realForm,← expect_sum_comm]
  refine expect_congr rfl fun φ _ => ?_
  simp only [arch_terms,sum_sub_distrib,← sum_div]
  congr 1
  · conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul,← sum_mul,h φ σ σ (Or.inl rfl)]
  congr 1
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_mul,← sum_mul]
  by_cases he : ρ = σ ∨ ρ = twin φ σ
  · rw [h φ σ ρ he]
  rw [not_or] at he
  simp [Torus.interaction,curl,Torus.kernel_eq,he.1,he.2]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Invariance of the real bilinear form under translating an entire packet.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable  {f : α → Band} {B H₀ p c D : ℝ}
variable {σ₀ : Gal(K/ℚ)} (x : UnitsM M)
open OrderTriple.Edges OrderTriple.Edges.Patch NumberField.ComplexEmbedding
open scoped ComplexConjugate
variable (φ₀ : K →+* ℂ) (g : Gal(K/ℚ))
omit [LinearOrder α]
def movedBy (A : Profile K α) : Profile K α := fun i σ => A i (g*σ)

lemma move_real (A B : Profile K α) :
    realForm f (movedBy g A) (movedBy g B) = realForm f A B := by
  refine expect_congr rfl fun φ _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun σ => sum_congr rfl fun i _ => ?_
  simp only [movedBy,Equiv.coe_mulLeft,bandBill]
  have he := Fintype.sum_equiv (Equiv.mulLeft g)
    (fun ρ => ∑ j, B j (g*ρ) * Torus.interaction φ σ ρ (f i) (f j))
    (fun ρ => ∑ j, B j ρ * Torus.interaction φ (g*σ) ρ (f i) (f j))
    (fun ρ => by simp only [Equiv.coe_mulLeft,interaction_mult])
  rw [he]

def asRow (A : α × Gal(K/ℚ) → ℕ) : Profile K α := fun i σ => A (i,σ)
def realCost (f : α → Band) (A : α × Gal(K/ℚ) → ℕ) := realForm f (asRow A) (asRow A)

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Map the exceptional member of one or two distinct fibres to the chosen representatives.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable  {f : α → Band} {B H₀ p c D : ℝ}
variable {σ₀ : Gal(K/ℚ)} (x : UnitsM M)
variable (P : RareProfile α hζ σ₀)
omit [Fintype α] [LinearOrder α]
def moveToCenter (a : Gal(K/ℚ)) :=
  Equiv.swap a (representative hζ (Torus.shade hζ a)).val

lemma keep_shade (a b : Gal(K/ℚ)) :
    Torus.shade hζ (moveToCenter hζ a b) = Torus.shade hζ b := by
  unfold moveToCenter
  by_cases h : b = a
  · rw [h,Equiv.swap_apply_left,(representative hζ (Torus.shade hζ a)).property]
  by_cases h' : b = (representative hζ (Torus.shade hζ a)).val
  · rw [h',Equiv.swap_apply_right,(representative hζ (Torus.shade hζ a)).property]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

lemma keep_other {a b : Gal(K/ℚ)} (hne : Torus.shade hζ b ≠ Torus.shade hζ a) :
    moveToCenter hζ a b = b :=
  Equiv.swap_apply_of_ne_of_ne (ne_of_apply_ne _ hne) (by
    intro h; rw [h,(representative hζ (Torus.shade hζ a)).property] at hne; contradiction)

lemma two_centers (a b : Gal(K/ℚ)) (hab : a = b ∨ Torus.shade hζ a ≠ Torus.shade hζ b) :
    ∃ e : Equiv.Perm Gal(K/ℚ), (∀ g, Torus.shade hζ (e g) = Torus.shade hζ g) ∧
      e a = (representative hζ (Torus.shade hζ a)).val ∧
      e b = (representative hζ (Torus.shade hζ b)).val := by
  rcases hab with h|h
  · subst b
    exact ⟨moveToCenter hζ a,keep_shade _ _,Equiv.swap_apply_left ..,Equiv.swap_apply_left ..⟩
  refine ⟨(moveToCenter hζ a).trans (moveToCenter hζ b),?_,?_,?_⟩
  · intro g; rw [Equiv.trans_apply,keep_shade,keep_shade]
  · rw [Equiv.trans_apply,keep_other hζ (by rw [keep_shade]; exact h)]
    exact Equiv.swap_apply_left ..
  rw [Equiv.trans_apply,keep_other hζ h.symm]
  exact Equiv.swap_apply_left ..

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
For odd comparison primes complex-conjugate labels lie in distinct fibres.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable  {f : α → Band} {B H₀ p c D : ℝ}
variable {σ₀ : Gal(K/ℚ)} (x : UnitsM M)
variable (P : RareProfile α hζ σ₀)
omit [Fintype α] [LinearOrder α]
lemma opposite_ne (hM : 2 < M) (x : UnitsM M) : x.val ≠ -x.val := by
  intro h
  have ht : (2 : ZMod M)*x.val = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h
  have hd := (ZMod.natCast_eq_zero_iff 2 M).mp (by
    norm_num
    exact (mul_eq_zero.mp ht).resolve_right x.ne_zero)
  exact (Nat.le_of_dvd (by decide) hd).not_gt hM

lemma opposite_labels (hM : 2 < M) (φ : K →+* ℂ) (σ : Gal(K/ℚ)) :
    Torus.shade hζ (twin φ σ) ≠ Torus.shade hζ σ := by
  intro h
  exact opposite_ne hM _ ((congrArg Units.val h).symm.trans (twin_shade φ σ hζ))

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Reproduce the full original exceptional profile with any permutation sending its exception to the distinguished slot.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : Endowment K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : Tariff E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : Depicts (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable  {f : α → Band} {B H₀ p c D : ℝ}
variable {σ₀ : Gal(K/ℚ)} (x : UnitsM M)
variable (P : RareProfile α hζ σ₀)
omit [Fintype α] [LinearOrder α]
lemma matched_value {e : Equiv.Perm Gal(K/ℚ)} (he : ∀ g, Torus.shade hζ (e g) = Torus.shade hζ g)
    (σ : Gal(K/ℚ)) (h : e (σ₀*σ⁻¹) = (representative hζ (Torus.shade hζ (σ₀*σ⁻¹))).val)
    (g : Gal(K/ℚ)) (i : α) :
    P.resolved hζ (e g) (Torus.shade hζ σ) i = P.source hζ (i,g*σ) := by
  have hd : (representative hζ (Torus.shade hζ (e g))).val =
      (representative hζ (Torus.shade hζ g)).val :=
    congrArg (fun x => (representative hζ x).val) (he g)
  simp only [RareProfile.resolved,RareProfile.source,hd,he,shade_mul]
  by_cases hk : Torus.shade hζ (σ₀*σ⁻¹) = Torus.shade hζ g
  · have h₁ : (representative hζ (Torus.shade hζ g)).val = e (σ₀*σ⁻¹) :=
      (congrArg (fun x => (representative hζ x).val) hk.symm).trans h.symm
    rw [h₁,e.injective.eq_iff,eq_mul_inv_iff_mul_eq]
  rw [P.outside _ _ (mt (shade_criterion hζ _ σ₀ σ).mpr hk),ite_self,ite_self]

end OrderTriple.Exchange
end
