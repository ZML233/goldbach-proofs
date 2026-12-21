import Conjectures.Erdos.Oai14OrderTriple.Accounts3
import Conjectures.Erdos.Oai14OrderTriple.Normalized2

/-
SPDX-License-Identifier: Apache-2.0
Join a family of symmetric degrees and ordinary terminal lines into one block index.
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
variable {I' J' : Type}
def mixed (n : ℕ) : I' ⊕ J' → ℕ := Sum.elim (fun _ => n) (fun _ => 0)

def flattenMixed (n : ℕ) : BlockIndex (mixed (I':=I') (J':=J') n) ≃
    ((Σ _ : I', N n) ⊕ J') where
  toFun
    | ⟨.inl g,i⟩ => .inl ⟨g,i⟩
    | ⟨.inr a,_⟩ => .inr a
  invFun
    | .inl ⟨g,i⟩ => ⟨.inl g,i⟩
    | .inr a => ⟨.inr a,(0 : N 0)⟩
  left_inv := by
    rintro ⟨g|a,i⟩
    · rfl
    have he : i = (0:N 0) := @Subsingleton.elim (Fin 1) inferInstance i 0
    rw [he]
  right_inv := by rintro (⟨_,_⟩|_) <;> rfl

def collapse (s : J' → ℤ) : I' ⊕ J' → ℤ := label _ s

lemma collapse_order (s : J' → ℤ) (n : ℕ) (i : BlockIndex (mixed (I':=I') (J':=J') n)) :
    label (Σ _ : I', N n) s (flattenMixed n i) = collapse s i.fst := by
  rcases i with ⟨g|a,i⟩ <;> rfl

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Choose any total order refining a finite integer grading.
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
variable {I' J' : Type}
lemma order_refines [Fintype I'] (s : I' → ℤ) :
    ∃ h : LinearOrder I', letI := h; Monotone s := by
  let f := fun i => toLex (s i,Fintype.equivFin I' i)
  have hf : Function.Injective f := fun _ _ h =>
    (Fintype.equivFin I').injective (congrArg (fun x => (ofLex x).2) h)
  refine ⟨LinearOrder.lift' f hf,?_⟩
  intro i j h
  have he : f i ≤ f j := h
  rcases Prod.Lex.le_iff.mp he with h'|⟨h',_⟩
  · exact (show s i < s j from h').le
  exact (show s i = s j from h').le

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
The last active and scalar target written as one family of blocks.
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
variable {α : Type}
def fullModel (b : α → Gal(K/ℚ) → BlockIndex rank → ℕ) :
    Space K (α × Gal(K/ℚ)) (BlockIndex rank) where
  ord ω := b ω.1 ω.2
  face ω := blockDiagonal' (fun h => (B h).face ω.2)

def gradeBy (rank : H → ℕ) (s : H → ℤ) (i : BlockIndex rank) := s i.fst

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Active and terminal blocks in the same tariff.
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
variable {I' J' : Type}
variable {α S : Type} (χ : Gal(K/ℚ) → S)
    (R : Reference z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
    (a d : α → ℕ) (o : I → Gal(K/ℚ) → S → α → ℕ)
abbrev Parts (K : Type) [Field K] [NumberField K] (I : Type) :=
  Gal(K/ℚ) ⊕ (Σ _ : I, Gal(K/ℚ))

def formsAt (I : Type) (R : Reference z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4)) :
    ∀ h : Parts K I, BlockForm z (mixed n h)
  | .inl g => R.block g hc
  | .inr _ => scalarBlock z

def extras : Parts K I → S → α → ℕ
  | .inl _ => fun _ => d
  | .inr ⟨i,g⟩ => o i g

def progression (n : ℕ) (a d : α → ℕ) (ω : α × Gal(K/ℚ)) (i : N n) :=
  d ω.1 + i.val*a ω.1

def mainFamily (R : Reference z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
    (a d : α → ℕ) := (R.bases hc).live Prod.snd (progression n a d)

def prescribed (n : ℕ) (u : α) (τ : Gal(K/ℚ))
    (i : BlockIndex (mixed n : Parts K I → ℕ)) :=
  extras d o i.1 (χ τ) u + i.2.val*a u

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Reindex the shifted symmetric and decoded terminal outputs without changing their faces.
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
variable {I' J' : Type}
variable {α S : Type} (χ : Gal(K/ℚ) → S)
    (R : Reference z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
    (a d : α → ℕ) (o : I → Gal(K/ℚ) → S → α → ℕ)
variable [LinearOrder (Parts K I)] 
def togetherFinal (R : Reference z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
    (a d : α → ℕ) (o : I → Gal(K/ℚ) → S → α → ℕ) :
    Same (fullModel (formsAt I R hc) (prescribed χ a d o n))
      ((shiftedFamily (mainFamily R hc a d)).plus (finalRows χ o)) where
  e := flattenMixed n
  ord := by
    rintro ω ⟨g|b,i⟩
    · rfl
    have hi : i = (0 : N 0) := @Subsingleton.elim (Fin 1) _ i _
    rw [hi]
    change o b.fst b.snd (χ ω.2) ω.1 + 0*a ω.1 = o b.fst b.snd (χ ω.2) ω.1
    simp
  face := by
    rintro ω ⟨g|b,i⟩ ⟨g'|b',j⟩
    · by_cases h : g = g'
      · subst g'
        simp [fullModel,flattenMixed,shiftedFamily,Space.plus,Space.family]
        erw [blockDiagonal'_apply_eq]; rfl
      simp [fullModel,flattenMixed,shiftedFamily,Space.plus,Space.family,blockDiagonal'_apply',h]
      erw [blockDiagonal'_apply_ne _ _ _ h]
    · simp [fullModel,flattenMixed,Space.plus,blockDiagonal'_apply']
    · simp [fullModel,flattenMixed,Space.plus,blockDiagonal'_apply']
    let : DecidableEq (Parts K I) := LinearOrder.toDecidableEq
    have hi : i = (0 : N 0) := @Subsingleton.elim (Fin 1) _ i _
    have hj : j = (0 : N 0) := @Subsingleton.elim (Fin 1) _ j _

    simp only [fullModel,flattenMixed,Space.plus,finalRows,Space.family,Equiv.coe_fn_mk,
      fromBlocks_apply₂₂,decoded,Space.plain]
    by_cases h : b = b'
    · subst b'; rw [blockDiagonal'_apply_eq,show i = j from hi.trans hj.symm]; change (1 : Matrix (N 0) (N 0) K) j j = _; exact (Matrix.one_apply_eq _).trans (congrArg (fun A : Matrix (Σ _ : I, Gal(K/ℚ)) (Σ _ : I, Gal(K/ℚ)) K => A b b) (blockDiagonal'_one (m':=fun _ : I => Gal(K/ℚ))) |>.trans (Matrix.one_apply_eq _)).symm
    rw [blockDiagonal'_apply_ne _ _ _ (show (Sum.inr b : Parts K I) ≠ .inr b' by simp [h])]
    exact ((congrArg (fun A : Matrix (Σ _ : I, Gal(K/ℚ)) (Σ _ : I, Gal(K/ℚ)) K => A b b') (blockDiagonal'_one (m':=fun _ : I => Gal(K/ℚ)))).trans (Matrix.one_apply_ne h)).symm

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Assign a distinct nonzero symbol to each packet and reserve the empty symbol.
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
def identifier (i : I) : Fin (Fintype.card I+1) := ((Fintype.equivFin I) i).succ

def catalogue (X : I → Pattern T K α) : ℕ → Pattern T K α
  | 0 => fun _ => ∅
  | i+1 => if h : i < Fintype.card I then X ((Fintype.equivFin I).symm ⟨i,h⟩) else fun _ => ∅

omit [Fintype α] [LinearOrder α] [DecidableEq I] in
lemma catalogue_get (X : I → Pattern T K α) (i : I) : catalogue X (identifier i).val = X i := by
  simp [catalogue,identifier]

def tallyAt (X : Pattern T K α) (ω : α × Gal(K/ℚ)) :=
  (univ.filter fun l => ω.1 ∈ X (l,ω.2)).card

omit [Fintype α] [DecidableEq I] in
lemma tally_counts (X : I → Pattern T K α) (ω : α × Gal(K/ℚ)) (i : I) :
    Graph.counts (catalogue X) identifier ω.1 ω.2 i = tallyAt (X i) ω := by
  simp only [Graph.counts,layers,catalogue_get]
  rfl

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous translates give the required balance at every leaf.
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
variable {ι₀ ρ : (α × Gal(K/ℚ) → ℕ) → ℝ → Prop} (P : Deck ι₀)
    (X : P.I → Pattern T K α)
def shiftPattern (X : Pattern T K α) (g : Gal(K/ℚ)) : Pattern T K α :=
  fun k => X (k.1,g*k.2)

def inputsOf (X : P.I → Pattern T K α) (j : Copies P) := shiftPattern (X j.fst) j.snd

omit [Fintype α] [LinearOrder α] in
lemma input_balanced : BalancedRows (inputsOf P X) := by
  intro l τ f
  rw [Fintype.sum_sigma,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun g => ?_
  simp [Press.row,inputsOf,shiftPattern]

def fromPatterns (X : J → Pattern T K α) :=
  Space.plain K (fun ω j => tallyAt (X j) ω)

def matchInputs (h : ∀ i, tallyAt (X i) = P.ord i) :
    Same (fromPatterns (inputsOf P X)) P.copies := by
  let f := fun (ω : α × Gal(K/ℚ)) i g => P.ord i (changeSlot g ω)
  refine (Same.plain K (Equiv.refl _) ?_).trans (Same.flatPlain K f)
  intro ω j
  change tallyAt (X j.fst) (changeSlot j.snd ω) = P.ord j.fst (changeSlot j.snd ω)
  rw [h]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
After translation only the active degrees contribute to the dimension and error allowance.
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
lemma scaled_size (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] (n : ℕ) :
    mainSize K (mixed n : Parts K I → ℕ) =
      Fintype.card Gal(K/ℚ) * (finrank ℚ K * Sym.index n) := by
  have hz : Sym.index 0 = 0 := by simp [Sym.index,N]
  simp [mainSize,totalIndex,Fintype.sum_sum_type,mixed,hz,mul_left_comm]

lemma scaled_span (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] (n : ℕ) :
    spanSize (mixed n : Parts K I → ℕ) =
      Fintype.card Gal(K/ℚ) * ((n+1:ℝ)*n) := by
  simp [spanSize,Fintype.sum_sum_type,mixed]

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Cancel the positive common multiplicity in the global comparison.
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
variable [IsTotallyComplex K] {f : α → Band} {B H₀ p c D : ℝ}
lemma cancel_copies {x m y a b e p q z h c d : ℝ}
    (hx : 2*(e*x)*y ≤ a + (e*m + b) + h*z)
    (ha : a ≤ e*p) (hb : b ≤ e*q) (hc : p+q ≤ c)
    (hz : z ≤ e*d) (hh : 0 ≤ h) (he : 0 < e) :
    2*x*y ≤ c+m + h*d := by
  apply le_of_mul_le_mul_left _ he
  have h₁ := mul_le_mul_of_nonneg_left hc he.le
  have h₂ := mul_le_mul_of_nonneg_left hz hh
  linear_combination hx+ha+hb+h₁+h₂

end OrderTriple.Exchange
end
