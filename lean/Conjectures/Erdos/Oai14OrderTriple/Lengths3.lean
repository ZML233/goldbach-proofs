import Conjectures.Erdos.Oai14OrderTriple.Ledger3

/-
SPDX-License-Identifier: Apache-2.0
A single finite-dimensional estimate combining both archimedean comparisons.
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
omit [LinearOrder α] [Fintype α] [IsGalois ℚ K] in
lemma variant_pay
    (hy : ∀ v, Combo e.L (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v)
      (fun _ => true) (X' v))
    (hm : ∀ v ∈ E.core, estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (E.flag v) (fun _ => true) (γ' v) D A) :
    localSum Q (fun v => effect (X' v) (E.flag v)) ≤
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) D) := by
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
  by_cases hv : v ∈ E.core
  · exact flag_bound _ _ (estimate.total (hm v hv) (hy v) e.multiples)
  exact (flag_void v (X' v) (E.core_includes v hv)).le

variable [IsTotallyComplex K] [Nonempty J]
    (hw : Witnessed (A₁:=A₁) M r E A₁.base)
    (h₁ : estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (Cyclic.Shape.bare 1 Matrix.det_one) (fun _ => false) γ D A)
    (h₂ : ∀ v ∈ E.core, estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (E.flag v) (fun _ => true) (γ' v) D A)

include hw h₁ h₂ in
lemma tableau_bound (ss : Session A₁ Y sym Q)
    (he : ∀ X', revenue (delivered D₀ e) r M X' Q 0 =
      gross A₁ Y sym r M Q -
        (totalPrice D₀ e G A₁.origin - ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j)) -
        localSum Q (fun v => effect (X' v) (E.flag v))) :
    gross A₁ Y sym r M Q ≤ nominal G A₁.origin 0 Y (Graph.symbols rank sym) -
      narrow G A₁.origin Y sym + fixedPay A₁ γ D + totalPrice D₀ e G A₁.origin +
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) D) := by
  let w := Reduction.bare G Y (Graph.symbols rank sym)
  obtain ⟨X,hx⟩ := Graph.fixed e.L w
  choose Z hz using fun v => Graph.combo e.L w (E.flag v) (fun _ => true)
  have hh := uniform_trial (delivered D₀ e) hx hz ss hw
  rw [he] at hh
  have hp := fixed_pay ss.hm (h₁.total (hx.combo _) e.multiples)
  have hq := variant_pay (Q:=Q) e hz h₂
  have hc := enlargement_cost (A₁:=A₁) e ss.hem
  linarith

end OrderTriple.Press
end

/-
SPDX-License-Identifier: Apache-2.0
Transfer from integral graph models to rational packets with bounded metric distortion.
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
variable [IsTotallyComplex K] [Nonempty J]
    (hw : Witnessed (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, Session A₁ Y sym Q)
    (h₁ : Model C (Cyclic.Shape.bare 1 Matrix.det_one) (fun _ => false) γ D)
    (h₂ : ∀ v, Model C (E.flag v) (fun _ => true) (γ' v) D)
    (hg : 0 ≤ w) (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    {B : ℝ} (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D₀ e G A₁.origin ≤ B)

include hw ss h₁ h₂ hg hc hp in
theorem graph_metric :
    ∀ᶠ Q in atTop, gross A₁ Y sym r M Q ≤
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) -
      narrow G A₁.origin Y sym + fixedPay A₁ γ (D+1+w) + B +
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) (D+1+w)) := by
  let s := Reduction.bare G Y (Graph.symbols rank sym)
  have hh : ∀ᶠ A in atTop, ∀ v ∈ E.core,
      estimate s C (E.flag v) (fun _ => true) (γ' v) (D+1+w) A :=
    (eventually_all_finset _).mpr fun v _ => (h₂ v).valid s hc hg
  obtain ⟨A,⟨e⟩,hu,hv⟩ := ((enlarge C s).and ((h₁.valid s hc hg).and hh)).exists
  filter_upwards [ss,gross_identity (M:=M) (r:=r) D₀ e] with Q hQ he
  exact (tableau_bound D₀ e hw hu hv hQ he).trans
    (by gcongr; exact hp e)

end OrderTriple.Press
end
