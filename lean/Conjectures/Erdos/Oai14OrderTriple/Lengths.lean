import Conjectures.Erdos.Oai14OrderTriple.GraphBalance2
import Conjectures.Erdos.Oai14OrderTriple.Lengths2

/-
SPDX-License-Identifier: Apache-2.0
Hypotheses for the graph inequality and its normalized, temperature-free objective.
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
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : Depicts (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
structure Session (A₁ : Tariff E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (Q : Finset Nat.Primes) : Prop where
  hm : Matches A₁ Y sym
  hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val)
  hS : E.includes (places K Q)
  hem : ∀ k, Y 0 k = ∅
  hdr : 1 < productPrimes Q

def revenue (ho : Organized R E.z Y sym A₁.orders) (r : FinPlace K → ℝ)
    (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (X' : FinPlace K → Tensor.RowData K (Channel J rank)) (Q : Finset Nat.Primes) (ε : ℝ) :=
  ∑ v ∈ places K Q, v.place.weight *
    ((station (M v)).deposits Y (Graph.symbols rank sym) + score ho (M v) r -
      effect (X' v) (E.flag v) - ε)

omit [DecidableEq J] [IsTotallyComplex K] [Nonempty J] in
lemma revenue_cont : Continuous (revenue ho r M X' Q) := by
  unfold revenue
  fun_prop

omit [Nonempty J] in
include hy in
lemma revenue_eq {Z : Tensor.RowData K (Channel J rank)}
    {Z' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hb : Graph.Basis R U d (Reduction.bare G Y (Graph.symbols rank sym)) Z)
    (hv : ∀ v ∈ places K Q, Variant R U d (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (Z' v)) :
    revenue ho r M X' Q ε = advantage (fun v => station (M v)) Y sym A₁ d Z Z'
      (fun v => score ho (M v) r + pivotFee G A₁.orders d - ε) Q := by
  refine sum_congr rfl fun v he => ?_
  rw [hb.shift_eq (hv v he),effect,effect,((hv v he).combo.equal (hy v))]
  ring

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Summed length estimates for any fixed model at all archimedean embeddings.
-/
noncomputable section
namespace OrderTriple.Graph
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice ProbeCalculus Spectral NumberField Real Filter Finset
open OrderTriple.Sym OrderTriple.Short OrderTriple.Neutral
open scoped Classical Topology Matrix
variable {K : Type} [Field K] [NumberField K] {P H : Type} [Fintype P] [Fintype H]
    {rank : H → ℕ} {h h' : H} {n : ℕ}
open Placement Placement.Terrace OrderTriple.Tensor OrderTriple.Reduction Matrix
variable [LinearOrder H] [DecidableEq P] {L : Forms K P rank} {size : Channel P rank → ℝ}
    {X X' : Tensor.RowData K (Channel P rank)} {a b : H → Bool} {F : Spectral.Flag}
    {U w : ℝ} {d : H → ℝ}
variable {I : Type} [Fintype I] [DecidableEq I]
    {Y₀ : Tensor.RowData K I} {σ : K →+* ℂ} {i : I} {r g l : ℝ}
open Module
variable {k : BlockIndex rank} {γ : BlockIndex rank → ℝ} {A D : ℝ} 
    {m : Matrix P (BlockIndex rank) ℂ}
variable {M : RationalForms K P rank}
lemma Model.valid (hm : Model M F a γ D) (size : Channel P rank → ℝ)
    (hc : (Fintype.card (Channel P rank):ℝ) ≤ exp g) (hg : 0 ≤ g) :
    ∀ᶠ A in atTop, estimate size M F a γ (D+1+g) A := by
  have he : ∀ᶠ A : ℝ in atTop, ∀ σ k j, ‖(hm σ k).some.x j‖ ≤
      exp (size (.inr j) - (γ k-A-D-1)) :=
    eventually_all.mpr fun σ => eventually_all.mpr fun k => (hm σ k).some.sufficient size
  filter_upwards [he] with A hh L X hx hl σ k
  exact hx.radius (hm σ k).some (hl σ).some (hh σ k) hc hg

lemma estimate.total (he : estimate size M F a γ D A) (hx : Combo L size F a X)
    (hl : ∀ σ : K →+* ℂ, Nonempty (Multiple (atField σ M) σ L size A))
    (k : BlockIndex rank) :
    |length X (.inr k) - finrank ℚ K * (γ k-A)| ≤ finrank ℚ K * D := by
  have ht : |∑ σ, (X.len σ (.inr k) - (γ k-A))| ≤ ∑ _ : K →+* ℂ, D :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => he hx hl σ k)
  simpa only [length,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Embeddings.card,mul_sub] using ht

end OrderTriple.Graph
end

/-
SPDX-License-Identifier: Apache-2.0
The ledger with intrinsic determinants and archimedean metrics separated.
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
def grossAt (A₁ : Tariff E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (r : FinPlace K → ℝ) (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin)) :=
  (station M).deposits Y (Graph.symbols rank sym) +
    totalIndex rank * monicIncome M (ground v) A₁.base E.z (E.flag v) (E.principal r v) +
    means ((ground v).prism K) M rank A₁.base (extraOrder A₁) -
    packetCharges ((ground v).prism K) M (Graph.counts Y sym)

def gross (A₁ : Tariff E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (r : FinPlace K → ℝ) (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (Q : Finset Nat.Primes) :=
  localSum Q (fun v => grossAt A₁ Y sym r v (M v))

lemma gross_identity :
    ∀ᶠ Q in atTop, ∀ X', revenue (delivered D₀ e) r M X' Q 0 =
      gross A₁ Y sym r M Q -
        (totalPrice D₀ e G A₁.origin - ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j)) -
        localSum Q (fun v => effect (X' v) (E.flag v)) := by
  filter_upwards [integrated_chart D₀ e G A₁.origin] with Q hQ X'
  rw [← hQ,gross,← local_sub,← local_sub]
  refine sum_congr rfl fun v _ => ?_
  simp only [score,netAt,grossAt]
  congr 1
  exact (show ∀ a b c d e f : ℝ, a+(b+c-d-e)-f-0 = a+b+c-e-d-f by intros; ring) _ _ _ _ _ _

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Cancellation of the global enlargement against the total horizontal mass.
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
def fixedPay (A₁ : Tariff E G rank) (γ : BlockIndex rank → ℝ) (D : ℝ) :=
  ∑ i : BlockIndex rank, A₁.discount i.1 *
    (assigned G A₁.orders i - finrank ℚ K * (γ i - D))

def narrow (G : Mesh α) (z : ℝ) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  ∑ j, volume G z (Y (sym j).val) * Reduction.bare G Y sym j

omit [IsGalois ℚ K] [DecidableEq J] [LinearOrder H] in
lemma fixed_pay (hm : Matches A₁ Y sym)
    (h : ∀ i, |Graph.length X (.inr i) - finrank ℚ K * (γ i-A)| ≤ finrank ℚ K * D) :
    Graph.saving G A₁.orders X A₁.discount 0 ≤ fixedPay A₁ γ D +
      volumes G A₁.origin Y (Graph.symbols rank sym) * A := by
  rw [show volumes G A₁.origin Y (Graph.symbols rank sym) =
    finrank ℚ K * ∑ i : BlockIndex rank, A₁.discount i.1 from hm,Graph.saving,fixedPay,
    Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ha := (abs_le.mp (h i)).1
  linarith [mul_le_mul_of_nonneg_left ha (A₁.discount_pos i.1)]

omit [IsGalois ℚ K] [DecidableEq J] [LinearOrder H] in
lemma enlargement_cost (hem : ∀ k, Y 0 k = ∅) :
    volumes G A₁.origin Y (Graph.symbols rank sym) * A + narrow G A₁.origin Y sym ≤
      ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j) := by
  rw [pure_volumes rank hem,volumes,narrow,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (e.log_min j) (unit_cost_nonneg ..)

end OrderTriple.Press
end
