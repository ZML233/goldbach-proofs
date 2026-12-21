import Conjectures.Erdos.Oai14OrderTriple.Hermitian
import Conjectures.Erdos.Oai14OrderTriple.Ledger3

/-
SPDX-License-Identifier: Apache-2.0
Linear and constant parts of the unflagged metric contribution.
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
variable [IsTotallyComplex K] [Nonempty J]
    (hw : Witnessed (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, Session A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .hex D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.R E.cover)
    (hpay : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
def tracePrice (A₁ : Tariff E G rank) :=
  (finrank ℚ K:ℝ) * ∑ h, A₁.discount h * totalLog (rank h)

def intervalPay (A₁ : Tariff E G rank) :=
  ∑ i : BlockIndex rank, A₁.discount i.1 * assigned G A₁.orders i

def fullRate (A₁ : Tariff E G rank) :=
  finrank ℚ K * ∑ i : BlockIndex rank, A₁.discount i.1

omit [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [LinearOrder H] in
lemma pure_exact (A₁ : Tariff E G rank) (D : ℝ) :
    fixedPay A₁ (profileLog rank (fun _ => naturalLog .hex)) D =
      intervalPay A₁ - tracePrice A₁ + D * fullRate A₁ := by
  rw [fixedPay,intervalPay,tracePrice,fullRate,← monotone_price rank
    (fun _ => naturalLog .hex) A₁.discount]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def credit (A₁ : Tariff E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  nominal G A₁.origin 0 Y (Graph.symbols rank sym) - narrow G A₁.origin Y sym + intervalPay A₁

def pressure (E : Endowment K) (r : FinPlace K → ℝ) :=
  wsum r - Energy.R E.cover * (Bridge.ht .hex E.y / 2)

def allowance (A₁ : Tariff E G rank) (Q : Finset Nat.Primes) :=
  fullRate A₁ + localSum Q (flagError E rank)

def quota (A₁ : Tariff E G rank) :=
  tracePrice A₁ + mainSize K rank * (Energy.R E.cover * heightRow E.z)

end OrderTriple.Press
end
