import Conjectures.Erdos.Oai14OrderTriple.Lengths

/-
SPDX-License-Identifier: Apache-2.0
Recovering the projective height from the monic archimedean and finite costs.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : Endowment K} {A₁ : Tariff E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
variable {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    (D₀ : Delivery C E.z Y sym A₁.orders)
    (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A)
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [IsGalois ℚ K]
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}
def heightRow (x : K) := (𝔼 σ : K →+* ℂ, log (Bridge.size .hex σ (monic x)))/2

omit [IsGalois ℚ K] in
lemma height_row (E : Endowment K) :
    heightRow E.z - wsum (fun v => Spectral.delta v (monic E.z)) = Bridge.ht .hex E.y / 2 := by
  have he : E.y = E.y 0 • monic E.z := by
    ext i
    fin_cases i
    · simp [monic]
    exact E.normal.symm
  have h0 : monic E.z ≠ 0 := fun h => one_ne_zero (α:=K)
    (show (1:K) = 0 from congrFun h 0)
  conv => rhs; rw [he,ht_smul .hex E.first h0]
  unfold heightRow Bridge.ht
  ring

omit [IsGalois ℚ K] in
lemma pivot_delta (h : Accept E.cover E.y v (E.w v) (r v) (E.f v)) :
    chargeAt v 1 ((E.flag v).pivot (monic E.z)) = Spectral.delta v (monic E.z) := by
  have hp : (E.flag v).pivot E.y ≠ 0 := h.2.1
  rw [pivot_monic E.normal] at hp
  have hu : ‖v.embedding ((E.flag v).slope E.y)‖ ≤ 1 := by
    change ‖v.embedding ((E.f v).slope E.y)‖ ≤ 1
    simpa [VBound] using h.2.2.1
  rw [slope_monic E.normal E.first,v.norm_embedding,Flag.slope,map_div₀,
    div_le_iff₀ (v.abv.pos (right_ne_zero_of_mul hp)),one_mul] at hu
  rw [Spectral.delta,(E.flag v).max_abv_eq,max_eq_left hu,
    chargeAt,Jets.emb_apply,← v.norm_embedding]
  simp

omit [IsGalois ℚ K] in
lemma charge_height (h : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v)) :
    ∀ᶠ Q in atTop, heightRow E.z -
      localSum Q (fun v => chargeAt v 1 ((E.flag v).pivot (monic E.z))) = Bridge.ht .hex E.y / 2 := by
  filter_upwards [sum_total (total_wsum (finite_delta (monic E.z)))] with Q hh
  simp only [fun v => pivot_delta (h v),hh,height_row]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Separating the common energy, the finite heights and the flag allowance.
-/
noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open Placement.Terrace Atlas OrderTriple.Graph OrderTriple.Column Spectral
variable {K : Type} [Field K] [NumberField K] {H J α : Type} [Fintype H] [Fintype J]
    [LinearOrder H] [DecidableEq J] [LinearOrder α] [Fintype α] {rank : H → ℕ} {T : Layout}
    {G : Mesh α} {Y : ℕ → Pattern T K α} {n : ℕ} {sym : J → Fin (n+1)}
    {E : Endowment K} {A₁ : Tariff E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
open Relief Module
variable {Q : Finset Nat.Primes} {A D : ℝ}
    {C : RationalForms K J rank} {γ : BlockIndex rank → ℝ}
    {β : α → Gal(K/ℚ) → BlockIndex rank → ℕ}
    {size : Channel J rank → ℝ}
variable {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    (D₀ : Delivery C E.z Y sym A₁.orders)
    (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A)
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [IsGalois ℚ K]
variable {γ' : FinPlace K → BlockIndex rank → ℝ}
open OrderTriple.Sym OrderTriple.Short Cyclic Cyclic.Bridge Weighted OrderTriple.Mass
variable {s : Shape} {F : Flag} {j : ℕ}
def mainSize (K : Type) [Field K] [NumberField K] (rank : H → ℕ) : ℝ :=
  finrank ℚ K * totalIndex rank

def residualAt (A₁ : Tariff E G rank) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin)) :=
  (station M).deposits Y (Graph.symbols rank sym) -
    packetCharges ((ground v).prism K) M (Graph.counts Y sym) +
    means ((ground v).prism K) M rank A₁.base (extraOrder A₁) +
    totalIndex rank * (finrank ℚ K * (Energy.contact E.cover v.resPrime/2) +
      residualBase M (ground v) A₁.base)

def marked (E : Endowment K) (rank : H → ℕ) (v : FinPlace K) :=
  profileLog rank fun _ => Shape.hex.penalty (E.flag v)

def flagError (E : Endowment K) (rank : H → ℕ) (v : FinPlace K) :=
  (finrank ℚ K:ℝ) * unsigned rank (E.flag v)

omit [LinearOrder H] in
lemma degree_real (v : FinPlace K) : degreeR v = finrank ℚ K := by
  rw [degreeR,← Fintype.card_congr (branches v),← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]

omit [DecidableEq J] [LinearOrder H] in
lemma separate_cost (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin))
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.R E.cover)
    (D : ℝ) :
    grossAt A₁ Y sym r v M - flagPay K (E.flag v) (marked E rank v) D =
      mainSize K rank * (r v + Energy.R E.cover *
        chargeAt v 1 ((E.flag v).pivot (monic E.z))) +
      residualAt A₁ Y sym v M - D * flagError E rank v := by
  rw [grossAt,monicIncome,hr,Endowment.principal,degree_real,marked,flag_exact]
  have hw : (E.flag v).w = E.w v * lp v := rfl
  have he : Shape.hex.penalty (E.flag v) = Shape.hex.penalty (E.f v) := rfl
  rw [hw,he,mul_add (lp v),mul_div_cancel₀ _ (lp_pos v).ne']
  unfold mainSize residualAt flagError
  ring

end OrderTriple.Press
end
