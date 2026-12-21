import Conjectures.Erdos.Oai14OrderTriple.Lengths3
import Conjectures.Erdos.Oai14OrderTriple.Transfer2

/-
SPDX-License-Identifier: Apache-2.0
Collecting weighted flag errors and the finite term of the height.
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
def residue (A₁ : Tariff E G rank) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (Q : Finset Nat.Primes) :=
  localSum Q (fun v => residualAt A₁ Y sym v (M v))

omit [IsTotallyComplex K] [Nonempty J] [DecidableEq J] [LinearOrder H] in
include hr hpay hfin in
lemma difference (D : ℝ) :
    ∀ᶠ Q in atTop, gross A₁ Y sym r M Q -
      localSum Q (fun v => flagPay K (E.flag v) (marked E rank v) D) =
        mainSize K rank * (wsum r + Energy.R E.cover * (heightRow E.z - Bridge.ht .hex E.y/2)) +
          residue A₁ Y sym M Q - D * localSum Q (flagError E rank) := by
  filter_upwards [charge_height hpay,sum_total (total_wsum hfin)] with Q hh hs
  rw [gross,← local_sub]
  simp only [fun v => separate_cost (A₁:=A₁) (r:=r) (Y:=Y) (sym:=sym) v (M v) hr D,
    local_add,local_sub,local_mul,hs,residue]
  rw [show heightRow E.z - Bridge.ht .hex E.y/2 =
    localSum Q (fun v => chargeAt v 1 ((E.flag v).pivot (monic E.z))) by linarith]

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
The metric transfer inequality after eliminating the basis, the scale and the local representatives.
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
variable {B : ℝ}
    (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D₀ e G A₁.origin ≤ quota A₁ + B)

include hw ss hc hF hg hr hpay hfin hp in
theorem metric_transfer :
    ∀ᶠ Q in atTop, mainSize K rank * pressure E r ≤
      credit A₁ Y sym - residue A₁ Y sym M Q +
      B + (D+w+1+w) * allowance A₁ Q := by
  have hu : (Fintype.card (BlockIndex rank) : ℝ) ≤ exp w := by
    refine le_trans ?_ hc
    simp [Channel]
  have he := graph_metric D₀ hw ss
    (hF.pure hu (Cyclic.Shape.bare 1 Matrix.det_one)) (fun v => hF.perturb hu (E.flag v)) hg hc hp
  filter_upwards [he,difference (M:=M) (Y:=Y) (sym:=sym) hr hpay hfin (D+w+1+w)] with Q hQ h₁
  rw [pure_exact] at hQ
  unfold credit allowance pressure
  unfold quota at hQ
  unfold marked at h₁
  linarith

end OrderTriple.Press
end
