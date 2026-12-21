import Conjectures.Goldbach.FcxSquareSmall.Balance
import Conjectures.Goldbach.FcxSquareSmall.Measure
import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2

/-
SPDX-License-Identifier: Apache-2.0
Comparing the finite-place income to the graph costs.
Adapted for the interval [1,2) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include Lengths, Accounts2, Hermitian, GraphBalance3, Ledger3, Transfer2, Accounts3, Lengths3, Transfer.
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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsIso (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
structure SessionIso (A₁ : TariffIso E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (Q : Finset Nat.Primes) : Prop where
  hm : MatchesIso A₁ Y sym
  hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val)
  hS : E.includes (places K Q)
  hem : ∀ k, Y 0 k = ∅
  hdr : 1 < productPrimes Q

def revenueIso (ho : Organized R E.z Y sym A₁.orders) (r : FinPlace K → ℝ)
    (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (X' : FinPlace K → Tensor.RowData K (Channel J rank)) (Q : Finset Nat.Primes) (ε : ℝ) :=
  ∑ v ∈ places K Q, v.place.weight *
    ((station (M v)).deposits Y (Graph.symbols rank sym) + scoreIso ho (M v) r -
      effect (X' v) (E.flag v) - ε)

omit [DecidableEq J] [IsTotallyComplex K] [Nonempty J] in
lemma revenue_contIso : Continuous (revenueIso ho r M X' Q) := by
  unfold revenueIso
  fun_prop

omit [Nonempty J] in
include hy in
lemma revenue_eqIso {Z : Tensor.RowData K (Channel J rank)}
    {Z' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hb : Graph.Basis R U d (Reduction.bare G Y (Graph.symbols rank sym)) Z)
    (hv : ∀ v ∈ places K Q, Variant R U d (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (Z' v)) :
    revenueIso ho r M X' Q ε = advantageIso (fun v => station (M v)) Y sym A₁ d Z Z'
      (fun v => scoreIso ho (M v) r + pivotFee G A₁.orders d - ε) Q := by
  refine sum_congr rfl fun v he => ?_
  rw [hb.shift_eq (hv v he),effect,effect,((hv v he).combo.equal (hy v))]
  ring

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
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
def grossAtIso (A₁ : TariffIso E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (r : FinPlace K → ℝ) (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin)) :=
  (station M).deposits Y (Graph.symbols rank sym) +
    totalIndex rank * monicIncome M (ground v) A₁.base E.z (E.flag v) (E.principal r v) +
    means ((ground v).prism K) M rank A₁.base (extraOrderIso A₁) -
    packetCharges ((ground v).prism K) M (Graph.counts Y sym)

def grossIso (A₁ : TariffIso E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    (r : FinPlace K → ℝ) (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (Q : Finset Nat.Primes) :=
  localSum Q (fun v => grossAtIso A₁ Y sym r v (M v))

lemma gross_identityIso :
    ∀ᶠ Q in atTop, ∀ X', revenueIso (delivered D₀ e) r M X' Q 0 =
      grossIso A₁ Y sym r M Q -
        (totalPrice D₀ e G A₁.origin - ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j)) -
        localSum Q (fun v => effect (X' v) (E.flag v)) := by
  filter_upwards [integrated_chart D₀ e G A₁.origin] with Q hQ X'
  rw [← hQ,grossIso,← local_sub,← local_sub]
  refine sum_congr rfl fun v _ => ?_
  simp only [scoreIso,netAt,grossAtIso]
  congr 1
  exact (show ∀ a b c d e f : ℝ, a+(b+c-d-e)-f-0 = a+b+c-e-d-f by intros; ring) _ _ _ _ _ _

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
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
def fixedPayIso (A₁ : TariffIso E G rank) (γ : BlockIndex rank → ℝ) (D : ℝ) :=
  ∑ i : BlockIndex rank, A₁.discount i.1 *
    (assigned G A₁.orders i - finrank ℚ K * (γ i - D))

omit [IsGalois ℚ K] [DecidableEq J] [LinearOrder H] in
lemma fixed_payIso (hm : MatchesIso A₁ Y sym)
    (h : ∀ i, |Graph.length X (.inr i) - finrank ℚ K * (γ i-A)| ≤ finrank ℚ K * D) :
    Graph.saving G A₁.orders X A₁.discount 0 ≤ fixedPayIso A₁ γ D +
      volumes G A₁.origin Y (Graph.symbols rank sym) * A := by
  rw [show volumes G A₁.origin Y (Graph.symbols rank sym) =
    finrank ℚ K * ∑ i : BlockIndex rank, A₁.discount i.1 from hm,Graph.saving,fixedPayIso,
    Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ha := (abs_le.mp (h i)).1
  linarith [mul_le_mul_of_nonneg_left ha (A₁.discount_pos i.1)]

omit [IsGalois ℚ K] [DecidableEq J] [LinearOrder H] in
lemma enlargement_costIso (hem : ∀ k, Y 0 k = ∅) :
    volumes G A₁.origin Y (Graph.symbols rank sym) * A + narrow G A₁.origin Y sym ≤
      ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j) := by
  rw [pure_volumes rank hem,volumes,narrow,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (e.log_min j) (unit_cost_nonneg ..)

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffIso E G rank)
def centralIso (h : H) : Profile K α := meanField a.base (extraOrderIso a h) (rank h)

omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_oneIso (h : H) (u : α) (σ : Gal(K/ℚ)) :
    ∑ i : N (rank h), (a.orders u σ ⟨h,i⟩:ℝ) =
      (rank h + 1:ℝ) * centralIso G a h u σ := by
  simp only [TariffIso.orders,countAt,TariffIso.profile,Nat.cast_add,Nat.cast_mul,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,← sum_mul,sum_coords,centralIso,meanField,extraOrderIso]
  simp only [N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_squareIso (h : H) (u : α) (σ : Gal(K/ℚ)) :
    ∑ i : N (rank h), (a.orders u σ ⟨h,i⟩:ℝ)^2 =
      (rank h + 1:ℝ) * (centralIso G a h u σ)^2 + index (rank h)/2 * (a.base u:ℝ)^2 := by
  let m := centralIso G a h u σ
  let l (i : N (rank h)) := (i.val:ℝ)-(rank h:ℝ)/2
  have h₀ : ∑ i, l i = 0 := by
    simp only [l,sum_sub_distrib,sum_coords,sum_const,card_univ,nsmul_eq_mul]
    simp only [N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]; ring
  have h₁ : ∑ i, (l i)^2 = index (rank h)/2 := by rw [index_square]; unfold l; ring
  have he (i : N (rank h)) : (a.orders u σ ⟨h,i⟩:ℝ)^2 =
      m^2 + 2*m*a.base u * l i + (l i)^2 * (a.base u:ℝ)^2 := by
    simp only [TariffIso.orders,countAt,TariffIso.profile,Nat.cast_add,Nat.cast_mul,m,
      centralIso,meanField,extraOrderIso,l]
    ring
  simp only [he,sum_add_distrib,← mul_sum,h₀,mul_zero,add_zero,← sum_mul,h₁,
    sum_const,nsmul_eq_mul,card_univ]
  simp [m,N]

end OrderTriple.Torus
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffIso E G rank)
omit [LinearOrder H] [Fintype H] [IsTotallyComplex K] in
lemma central_massIso (hs : Function.Surjective a.residue) (h : H) :
    mass (tile G a.origin) (centralIso G a h) = finrank ℚ K * a.discount h := by
  let L (x : (ZMod a.m)ˣ) : Layers α := ⟨a.profile.band,a.offset h x⟩
  have he (σ : Gal(K/ℚ)) :
      ∑ i, (tile G a.origin i).width * centralIso G a h i σ =
      (L (a.residue σ)).R + (rank h:ℝ) * (a.profile.R/2) := by
    simp only [Layers.R,sum_div,mul_sum,← sum_add_distrib,centralIso,meanField,L,extraOrderIso]
    refine sum_congr rfl fun i _ => ?_
    change (tile G a.origin i).width * _ =
      (a.offset h (a.residue σ) i:ℝ) * (tile G a.origin i).width +
      (rank h:ℝ) * ((a.base i:ℝ) * (tile G a.origin i).width / 2)
    ring
  simp only [mass,mul_sum]
  rw [sum_comm]
  simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    quotient_average a.residue hs (fun j => (L j).R)]
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,TariffIso.discount,Short.delta,
    Scalar.mean,mul_add]

end OrderTriple.Torus
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffIso E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)

include D in
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma trace_oneIso (u : α) (σ : Gal(K/ℚ)) :
    ∑ j, packet (Y (sym j).val) u σ = ∑ h, (rank h+1:ℝ) * centralIso G a h u σ := by
  have ht := trace_power (D u σ).toPassage 1
  simp only [pow_one,count_output,Fintype.sum_sigma,central_oneIso] at ht
  exact ht

include D in
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma trace_twoIso (u : α) (σ : Gal(K/ℚ)) :
    ∑ j, packet (Y (sym j).val) u σ * packet (Y (sym j).val) u σ =
      (∑ h, (rank h+1:ℝ) * (centralIso G a h u σ * centralIso G a h u σ)) +
      totalIndex rank/2 * (a.base u:ℝ)^2 := by
  have ht := trace_power (D u σ).toPassage 2
  simp only [count_output,Fintype.sum_sigma,central_squareIso,sum_add_distrib,
    ← sum_mul,← sum_div] at ht
  simp only [← sq]
  exact ht

end OrderTriple.Torus
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffIso E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
include D in
omit [IsTotallyComplex K] in
lemma row_squaresIso :
    (∑ j, inner (tile G a.origin) (packet (Y (sym j).val)) (packet (Y (sym j).val))) =
    (∑ h, (rank h+1:ℝ) * inner (tile G a.origin) (centralIso G a h) (centralIso G a h)) +
    totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base) := by
  let f := tile G a.origin
  let y (j : J) := packet (Y (sym j).val)
  let g (j : J) : Profile K α := fun i σ => y j i σ * y j i σ
  let p (h : H) : Profile K α := fun i σ => centralIso G a h i σ * centralIso G a h i σ
  let m (h : H) : Profile K α := fun i σ => (rank h+1:ℝ) * p h i σ
  let b : Profile K α := fun i _ => (a.base i:ℝ)^2
  have he : (fun i σ => ∑ j, g j i σ) =
      fun i σ => (∑ h, m h i σ) + totalIndex rank/2 * b i σ :=
    funext fun i => funext fun σ => trace_twoIso G Y sym a D i σ
  have hm (h : H) : mass f (m h) = (rank h+1:ℝ) * mass f (p h) := mass_times f (p h) _
  change ∑ j, mass f (g j) = _
  rw [← mass_family,he,mass_plus f _ (fun i σ => totalIndex rank/2 * b i σ),mass_family,
    mass_times f b]
  simp only [hm,b,flat_square]
  rfl

end OrderTriple.Torus
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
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
omit [IsGalois ℚ K] in
lemma height_rowIso (E : EndowmentIso K) :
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
lemma pivot_deltaIso (h : AcceptIso E.cover E.y v (E.w v) (r v) (E.f v)) :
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
lemma charge_heightIso (h : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v)) :
    ∀ᶠ Q in atTop, heightRow E.z -
      localSum Q (fun v => chargeAt v 1 ((E.flag v).pivot (monic E.z))) = Bridge.ht .hex E.y / 2 := by
  filter_upwards [sum_total (total_wsum (finite_delta (monic E.z)))] with Q hh
  simp only [fun v => pivot_deltaIso (h v),hh,height_rowIso]

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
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
def residualAtIso (A₁ : TariffIso E G rank) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin)) :=
  (station M).deposits Y (Graph.symbols rank sym) -
    packetCharges ((ground v).prism K) M (Graph.counts Y sym) +
    means ((ground v).prism K) M rank A₁.base (extraOrderIso A₁) +
    totalIndex rank * (finrank ℚ K * (Energy.contactIso E.cover v.resPrime/2) +
      residualBase M (ground v) A₁.base)

def markedIso (E : EndowmentIso K) (rank : H → ℕ) (v : FinPlace K) :=
  profileLog rank fun _ => Shape.hex.penalty (E.flag v)

def flagErrorIso (E : EndowmentIso K) (rank : H → ℕ) (v : FinPlace K) :=
  (finrank ℚ K:ℝ) * unsigned rank (E.flag v)

omit [DecidableEq J] [LinearOrder H] in
lemma separate_costIso (v : FinPlace K) (M : Mosaic v.resPrime (tile G A₁.origin))
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RIso E.cover)
    (D : ℝ) :
    grossAtIso A₁ Y sym r v M - flagPay K (E.flag v) (markedIso E rank v) D =
      mainSize K rank * (r v + Energy.RIso E.cover *
        chargeAt v 1 ((E.flag v).pivot (monic E.z))) +
      residualAtIso A₁ Y sym v M - D * flagErrorIso E rank v := by
  rw [grossAtIso,monicIncome,hr,EndowmentIso.principal,degree_real,markedIso,flag_exact]
  have hw : (E.flag v).w = E.w v * lp v := rfl
  have he : Shape.hex.penalty (E.flag v) = Shape.hex.penalty (E.f v) := rfl
  rw [hw,he,mul_add (lp v),mul_div_cancel₀ _ (lp_pos v).ne']
  unfold mainSize residualAtIso flagErrorIso
  ring

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentIso K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffIso E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesIso A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)
variable [Nonempty J] {banks : ∀ v, Bank G A₁.origin v}
    (hp' : ∀ v ∈ places K Q, Payable (U':=U') (banks v) Y sym (R₂ v) D g (t₀ v))

include ch hb ho ht hd hm hD hv hp' hbal hst hw hF hS hw' se in
lemma Checked.netIso :
    advantageIso banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin F.ε Y (Graph.symbols rank sym) +
      trialError K (Channel J rank) Q g := by
  have hlo := ch.lowerIso se hb ho ht hD hv hp' hst.far hw'.lower
  have hup := ch.upperIso se hb ho ht hd hm hv hbal hst hw hF hS hw'
  have h₁ := (mul_le_mul_iff_right₀ (volume_pos I q A')).mp (hlo.trans hup)
  unfold trialError
  linarith only [h₁]

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentIso K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffIso E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}
variable [Nonempty A'] (ch : Checked L v₀ a j X' (Graph.symbols rank sym) U' R₁ paid)
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesIso A₁ Y sym)
variable {B : ∀ v : FinPlace K, Bank G z v} {t₀ : FinPlace K → ℝ}
    {Q : Finset Nat.Primes} (hD : D = productPrimes Q)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
variable [IsGalois ℚ K] [IsTotallyComplex K]
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hst : Stage G Y n g F.ε A₁.origin) (hw : 1 ≤ w₀) (hF : Formula L.C)
    (hS : E.includes (places K Q)) (hw' : Wide G A₁.origin (places K Q) g)
variable [Nonempty J] {banks : ∀ v, Bank G A₁.origin v}
    (hp' : ∀ v ∈ places K Q, Payable (U':=U') (banks v) Y sym (R₂ v) D g (t₀ v))

include hb ho ht hd hm hD hv hp' hbal hst hw hF hS hw' se in
lemma dossier_costIso (hx : Dossier L v₀ U' (Graph.symbols rank sym) R₁) :
    advantageIso banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin F.ε Y (Graph.symbols rank sym) +
      trialError K (Channel J rank) Q g := by
  obtain ⟨A,fi,pop,dec,a₁,X₀,i₀,p₀,hh,h₁,h₂,h₃⟩ := hx
  have eq : dec = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dec
  have hc : Checked L v₀ a₁ i₀ X₀ (Graph.symbols rank sym) U' R₁ p₀ :=
    ⟨hh,h₁,h₂,h₃⟩
  exact hc.netIso se hb ho ht hd hm hD hv hbal hst hw hF hS hw' hp'

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentIso K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffIso E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}

variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J]
    {Q : Finset Nat.Primes} {banks : ∀ v, Bank G A₁.origin v} {t₀ : FinPlace K → ℝ}
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesIso A₁ Y sym)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hw : 1 ≤ w₀) (hS : E.includes (places K Q))
    (hem : ∀ k, Y 0 k = ∅)
    (hdr : 1 < productPrimes Q)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w₀)
    (hp' : ∀ v ∈ places K Q, Bid (banks v) Y sym R U' d (E.flag v) (t₀ v))
include hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' se in
theorem all_historiesIso (he : 0 < ε) :
    ∀ᶠ g : Rate in atTop,
      advantageIso banks Y sym A₁ d R₁ R₂ t₀ Q ≤
        Graph.saving G A₁.orders R₁ A₁.discount 0 +
        nominal G A₁.origin ε Y (Graph.symbols rank sym) +
        trialError K (Channel J rank) Q g := by
  obtain ⟨C₁,hC⟩ := supply_prices (supply_denseIso E)
  have hf : Falling R₁.rank R₁.depth U' := by
    rw [hb.rank_eq,hb.depth]
    exact ht.untouched J rank
  have hi : Function.Injective R₁.rank := by rw [hb.rank_eq]; apply distinct
  have hc := calibration profiles bose se (frames K) hdr he hem
    (ht.pos.le.trans ht.top) hb.normal hi hf.ordered hf.bound hb.width
  have hj : ∀ᶠ g : Rate in atTop, ∀ v ∈ places K Q,
      Payable (U':=U') (banks v) Y sym (R₂ v) (productPrimes Q) g (t₀ v) :=
    (eventually_all_finset _).mpr fun v hx =>
      (hp' v hx).payable (hv v hx) (hwt v hx) (Nat.zero_lt_of_lt hdr) ht
  filter_upwards [hc,hj,stage (G:=G) (Y:=Y) (n:=n) A₁.origin he,wide G A₁.origin (places K Q)]
    with g hg hj hs hw'
  obtain ⟨p,⟨r⟩⟩ := hg C₁
  rw [← p.tolerance] at hs ⊢
  exact dossier_costIso se hb ho ht hd hm rfl hv hbal hs hw
    (by rw [p.data.price]; exact hC) hS hw' hj r

end OrderTriple.Press
end

noncomputable section
namespace OrderTriple.Press
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
variable {K X α : Type} [Field K] [NumberField K] {A : Env X}
    [LinearOrder α] [Fintype α] {T : Layout} {I : Sector} {z c t u H ε : ℝ}
    {g : Rate} {n : ℕ}
open Scale Shaping Shaping.Batch Width ProbeCalculus Module
variable {D q : ℕ} {S : Sites K D} {b : Batch S T q} {η C ρ ξ : ℝ}
    {G : Mesh α} {Y : ℕ → Pattern T K α}
variable {P : ℕ → Nat.Primes} {p₀ : Nat.Primes}
variable {U : Fan η T I} {F : Shop b U H}
variable {N₀ : ℕ} {Z : Slots K P p₀ n N₀ (g.r 40) (radius g (Axis n)) (padding g)}
variable {V : Terrace F Z G Y ρ (g.r 2) ξ (g.n 100) (g.n 10000)}
    {M : Book T K} {A₀ : Load K T q} {o a : ℕ}
open Terrace Tensor
variable [NeZero q] 
    {v₀ : FinPlace K} {L : Ladder V} (hp : Mounted L v₀)
    (ha : a < g.n 10000)
    (x : ℕ → Pick (g.n 100) n) (i : T.Loc) {j : Fin (g.n 100)} (k : Fin (n+1))
open Hall Reduction OrderTriple.Graph
variable {A' J : Type} [Fintype A'] [Fintype J] [DecidableEq J]
    {X' : History K (Pick (g.n 100) n) A'} {U' : ℝ} {m : ℕ}
    (hx : Primed L.office X' a (g.n 10000) U')
local instance : Costs := Cone.costs
local instance : Bose := bose
local instance : Profiles := profiles
open Relief
variable {S₀ : Finset (FinPlace K)} {P' : Finset Nat.Primes} {v : FinPlace K}
variable (h : ShortTrial L X' a U') (hf : Wide G z S₀ g)
    (se : Degree.SegreTheory)

open Atlas Polar Polar.Bridge Exchange

open Spectral
variable {H' : Type} [Fintype H'] [LinearOrder H'] {rank : H' → ℕ} {w₀ : ℝ}
    {E : EndowmentIso K} {sym : J → Fin (n+1)} {R : Forms K J rank} {d : H' → ℝ}
    {paid : α → Gal(K/ℚ) → ℕ → Channel J rank → Prop}
    {A₁ : TariffIso E G rank} {R₁ : Tensor.RowData K (Channel J rank)}
    {R₂ : FinPlace K → Tensor.RowData K (Channel J rank)}

variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J]
    {Q : Finset Nat.Primes} {banks : ∀ v, Bank G A₁.origin v} {t₀ : FinPlace K → ℝ}
    (hb : Graph.Basis R U' d (bare G Y (Graph.symbols rank sym)) R₁)
    (ho : Organized R E.z Y sym A₁.orders)
    (ht : Tiers w₀ U' d) (hd : ∀ i, 2*|A₁.discount i| ≤ w₀)
    (hm : MatchesIso A₁ Y sym)
    (hv : ∀ v ∈ places K Q, Variant R U' d (bare G Y (Graph.symbols rank sym)) (E.flag v) (R₂ v))
    (hbal : BalancedRows (fun i => Y (Graph.symbols rank sym i).val))
    (hw : 1 ≤ w₀) (hS : E.includes (places K Q))
    (hem : ∀ k, Y 0 k = ∅)
    (hdr : 1 < productPrimes Q)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w₀)
    (hp' : ∀ v ∈ places K Q, Bid (banks v) Y sym R U' d (E.flag v) (t₀ v))
include hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' se in
theorem graph_balanceIso :
    advantageIso banks Y sym A₁ d R₁ R₂ t₀ Q ≤
      Graph.saving G A₁.orders R₁ A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  have he := (nominal_cont G A₁.origin Y (Graph.symbols rank sym)).continuousWithinAt
    (x:=0) (s:=Set.Ioi 0)
  refine ge_of_tendsto (tendsto_const_nhds.add he) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hh := all_historiesIso se hb ho ht hd hm hv hbal hw hS hem hdr hwt hp' hε
  simpa only [add_zero] using ge_of_tendsto
    (tendsto_const_nhds.add (trial_error K (Channel J rank) Q)) hh

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsIso (tile G A₁.origin) A₁.base E.cover)
include hpay hs in
lemma arrivalsIso :
    ∃ M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin), ∀ v, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ {U d}, Tiers a U d →
        Bid (station (M v)) Y sym R U d (E.flag v)
          (scoreIso ho (M v) r + pivotFee G A₁.orders d - ε) := by
  obtain ⟨x,h₀,he⟩ := E.lift_point
  choose M hm using fun v => select_portfolioIso hpay hs
    (mosaic_tiles G A₁.origin v).some.separate h₀ he v
  refine ⟨M,fun v ε hε => ?_⟩
  have late := chosen_ordersIso (q:=A₁.base) (O:=extraOrderIso A₁) ho symbol_limit h₀ he
    (station (M v)).ready (hm v)
  filter_upwards [late (ε/2) (half_pos hε)] with a ha U d hd
  have h := ha hd (ε/2) (half_pos hε)
  rw [obligation_eq, sub_sub,add_halves] at h
  exact ⟨U,hd.pos.le.trans hd.top,h⟩

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsIso (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
variable (ss : SessionIso A₁ Y sym Q)
    (ha : ∀ v, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ {U d}, Tiers a U d →
        Bid (station (M v)) Y sym R U d (E.flag v)
          (scoreIso ho (M v) r + pivotFee G A₁.orders d - ε))

local instance : Costs := Cone.costs
include hx hy ss in
lemma gross_boundIso (ht : Tiers w U d) (hw : 1 ≤ w) (hd : ∀ i, 2*|A₁.discount i| ≤ w)
    (hwt : ∀ v ∈ places K Q, ∀ i : BlockIndex rank, 2*|Short.flagWeight (E.flag v) i.2| ≤ w)
    (hbids : ∀ v ∈ places K Q, Bid (station (M v)) Y sym R U d (E.flag v)
      (scoreIso ho (M v) r + pivotFee G A₁.orders d - ε)) :
    revenueIso ho r M X' Q ε ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  obtain ⟨Z,hb⟩ := ht.basis R (Reduction.bare G Y (Graph.symbols rank sym))
  have hz (v : FinPlace K) : ∃ W, v ∈ places K Q →
      Variant R U d (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) W := by
    by_cases hv : v ∈ places K Q
    · obtain ⟨W,hh⟩ := ht.variant R (Reduction.bare G Y (Graph.symbols rank sym)) (hwt v hv)
      exact ⟨W,fun _ => hh⟩
    exact ⟨X,fun h => (hv h).elim⟩
  choose Z' hv using hz
  have hh := graph_balanceIso (banks:=fun v => station (M v))
    (t₀:=fun v => scoreIso ho (M v) r + pivotFee G A₁.orders d - ε)
    Degree.segreTheory hb ho ht hd ss.hm hv ss.hbal hw ss.hS ss.hem ss.hdr hwt hbids
  rw [revenue_eqIso ho hy hb hv]
  let F := Cyclic.Shape.bare 1 Matrix.det_one
  unfold Graph.saving at hh ⊢
  rw [(hx.combo F).equal (hb.combo F)]
  exact hh

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsIso (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
variable (ss : SessionIso A₁ Y sym Q)
    (ha : ∀ v, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ a in atTop, ∀ {U d}, Tiers a U d →
        Bid (station (M v)) Y sym R U d (E.flag v)
          (scoreIso ho (M v) r + pivotFee G A₁.orders d - ε))

include hx hy ss ha in
lemma trial_limitIso :
    revenueIso ho r M X' Q 0 ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  refine le_of_tendsto (revenue_contIso ho |>.continuousWithinAt (x:=0) (s:=Set.Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hh : ∀ᶠ w in atTop, ∀ v ∈ places K Q, ∀ {U d}, Tiers w U d →
      Bid (station (M v)) Y sym R U d (E.flag v)
        (scoreIso ho (M v) r + pivotFee G A₁.orders d - ε) :=
    (eventually_all_finset _).mpr fun v _ => ha v ε hε
  have hd : ∀ᶠ w in atTop, ∀ i, 2*|A₁.discount i| ≤ w :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have hw : ∀ᶠ w in atTop, ∀ v ∈ places K Q, ∀ i : BlockIndex rank,
      2*|Short.flagWeight (E.flag v) i.2| ≤ w :=
    (eventually_all_finset _).mpr fun _ _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨w,hb,h₁,h₂,h₃⟩ := (hh.and (hd.and (hw.and (eventually_ge_atTop 1)))).exists
  obtain ⟨U,d,ht⟩ := tiers H (lt_of_lt_of_le zero_lt_one h₃)
  exact gross_boundIso ho hx hy ss ht h₃ h₁ h₂ (fun v hv => hb v hv ht)

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
    {w U ε z : ℝ} {d : H → ℝ} {v : FinPlace K} {r : FinPlace K → ℝ}
variable [IsGalois ℚ K]
open OrderTriple.Mass
variable (ho : Organized R E.z Y sym A₁.orders)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hs : DepictsIso (tile G A₁.origin) A₁.base E.cover)
open Relief Module
variable [IsTotallyComplex K] [Nonempty J] {Q : Finset Nat.Primes}
    {M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin)}
    {X : Tensor.RowData K (Channel J rank)} {X' : FinPlace K → Tensor.RowData K (Channel J rank)}
    (hx : Graph.Fixed R (Reduction.bare G Y (Graph.symbols rank sym)) X)
    (hy : ∀ v, Combo R (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v) (fun _ => true) (X' v))
def WitnessedIso (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (r : FinPlace K → ℝ) (E : EndowmentIso K) (q : α → ℕ) :=
  ∃ x : Fin 2 → 𝓞 K, x 0 ≠ 0 ∧ (x 0:K)*E.z = x 1 ∧ ∀ v, SelectedIso E r q x v (M v)

omit [Fintype H] [LinearOrder H] [IsTotallyComplex K] [Nonempty J] in
include hpay hs in
lemma witnessesIso :
    ∃ M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin),
      WitnessedIso (A₁:=A₁) M r E A₁.base := by
  obtain ⟨x,h₀,he⟩ := E.lift_point
  choose M hm using fun v => select_portfolioIso hpay hs
    (mosaic_tiles G A₁.origin v).some.separate h₀ he v
  exact ⟨M,x,h₀,he,hm⟩

include hx hy in
lemma uniform_trialIso (ss : SessionIso A₁ Y sym Q)
    (hw : WitnessedIso (A₁:=A₁) M r E A₁.base) :
    revenueIso ho r M X' Q 0 ≤ Graph.saving G A₁.orders X A₁.discount 0 +
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) := by
  obtain ⟨x,h₀,he,hm⟩ := hw
  refine trial_limitIso ho hx hy ss ?_
  intro v ε hε
  have late := chosen_ordersIso (q:=A₁.base) (O:=extraOrderIso A₁) ho symbol_limit h₀ he
    (station (M v)).ready (hm v)
  filter_upwards [late (ε/2) (half_pos hε)] with a ha U d hd
  have h := ha hd (ε/2) (half_pos hε)
  rw [obligation_eq, sub_sub,add_halves] at h
  exact ⟨U,hd.pos.le.trans hd.top,h⟩

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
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
    (hw : WitnessedIso (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionIso A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .hex D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RIso E.cover)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
def tracePriceIso (A₁ : TariffIso E G rank) :=
  (finrank ℚ K:ℝ) * ∑ h, A₁.discount h * totalLog (rank h)

def intervalPayIso (A₁ : TariffIso E G rank) :=
  ∑ i : BlockIndex rank, A₁.discount i.1 * assigned G A₁.orders i

def fullRateIso (A₁ : TariffIso E G rank) :=
  finrank ℚ K * ∑ i : BlockIndex rank, A₁.discount i.1

omit [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [LinearOrder H] in
lemma pure_exactIso (A₁ : TariffIso E G rank) (D : ℝ) :
    fixedPayIso A₁ (profileLog rank (fun _ => naturalLog .hex)) D =
      intervalPayIso A₁ - tracePriceIso A₁ + D * fullRateIso A₁ := by
  rw [fixedPayIso,intervalPayIso,tracePriceIso,fullRateIso,← monotone_price rank
    (fun _ => naturalLog .hex) A₁.discount]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def creditIso (A₁ : TariffIso E G rank) (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1)) :=
  nominal G A₁.origin 0 Y (Graph.symbols rank sym) - narrow G A₁.origin Y sym + intervalPayIso A₁

def pressureIso (E : EndowmentIso K) (r : FinPlace K → ℝ) :=
  wsum r - Energy.RIso E.cover * (Bridge.ht .hex E.y / 2)

def allowanceIso (A₁ : TariffIso E G rank) (Q : Finset Nat.Primes) :=
  fullRateIso A₁ + localSum Q (flagErrorIso E rank)

def quotaIso (A₁ : TariffIso E G rank) :=
  tracePriceIso A₁ + mainSize K rank * (Energy.RIso E.cover * heightRow E.z)

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffIso E G rank)
omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_lengthIso (h : H) :
    (∑ i : N (rank h), assigned G a.orders ⟨h,i⟩) =
      (rank h + 1:ℝ)*length (tile G a.origin) (centralIso G a h) := by
  unfold assigned length
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  have he : (tile G a.origin u).len = G.step u := by rw [Press.tile,Arc.band_len]; rfl
  rw [he,mul_sum,mul_sum]
  exact sum_congr rfl fun σ _ => by rw [← mul_sum,central_oneIso,mul_left_comm]

omit [LinearOrder H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_payIso :
    intervalPayIso a =
      ∑ h, (rank h+1:ℝ) * (a.discount h * length (tile G a.origin) (centralIso G a h)) := by
  rw [intervalPayIso,Fintype.sum_sigma]
  exact sum_congr rfl fun h _ => by dsimp only; rw [← mul_sum,central_lengthIso,mul_left_comm]

end OrderTriple.Torus
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffIso E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
include D in
omit [IsTotallyComplex K] in
lemma row_volumesIso (hs : Function.Surjective a.residue) :
    (∑ j, mass (tile G a.origin) (packet (Y (sym j).val))) = fullRateIso a := by
  let f := tile G a.origin
  let y (j : J) := packet (Y (sym j).val)
  let m (h : H) : Profile K α := fun i σ => (rank h+1:ℝ) * centralIso G a h i σ
  have he : (fun i σ => ∑ j, y j i σ) = fun i σ => ∑ h, m h i σ :=
    funext fun i => funext fun σ => trace_oneIso G Y sym a D i σ
  change ∑ j, mass f (y j) = _
  rw [← mass_family,he,mass_family,fullRateIso,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [show mass f (m h) = _ from mass_times f (centralIso G a h) (rank h+1:ℝ),
    central_massIso G a hs]
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
  simp [N]

include D in
omit [IsTotallyComplex K] in
lemma match_rowsIso (hs : Function.Surjective a.residue) (hem : ∀ k, Y 0 k = ∅) :
    MatchesIso a Y sym := by
  rw [MatchesIso,pure_volumes rank hem,volumes]
  simpa only [packet_mass] using! row_volumesIso G Y sym a D hs

end OrderTriple.Torus
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffIso E G rank)
def exposureIso (E : EndowmentIso K) :=
  (finrank ℚ K:ℝ) * ∑ v ∈ E.core, v.place.weight * (E.flag v).w

omit [IsGalois ℚ K] [IsTotallyComplex K] [LinearOrder H] in
lemma flags_boundIso (E : EndowmentIso K) (rank : H → ℕ) (hq : E.core ⊆ places K Q) :
    localSum Q (flagErrorIso E rank) ≤ exposureIso E * spanSize rank := by
  have he (v : FinPlace K) : v.place.weight * flagErrorIso E rank v ≤
      (finrank ℚ K:ℝ) * (v.place.weight * (E.flag v).w) * spanSize rank := by
    have h := mul_le_mul_of_nonneg_left (unsigned_bound rank (E.flag v))
      (mul_nonneg v.place.weight_pos.le (Nat.cast_nonneg (finrank ℚ K)))
    unfold flagErrorIso
    linear_combination h
  rw [exposureIso,mul_sum,sum_mul]
  refine (sum_le_sum (s:=places K Q) fun v _ => he v).trans ?_
  apply le_of_eq
  symm
  apply sum_subset hq
  intro v _ hv
  have hz : (E.flag v).w = 0 := mul_eq_zero_of_left (E.core_includes v hv) _
  simp [hz]

end OrderTriple.Torus
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffIso E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
open OrderTriple.Mass
variable [Nonempty J] {w B Z : ℝ} {r : FinPlace K → ℝ}
omit [IsTotallyComplex K] [Nonempty J] in
include D in
lemma allowance_boundIso (hs : Function.Surjective a.residue) :
    ∀ᶠ Q in atTop, allowanceIso a Q ≤ (∑ j, mass (tile G a.origin) (packet (Y (sym j).val))) +
      exposureIso E * spanSize rank := by
  filter_upwards [enough_primes E.finite] with Q hQ
  rw [Press.allowanceIso,row_volumesIso G Y sym a D hs]
  exact add_le_add le_rfl (flags_boundIso Q E rank
    (fun v hv => hQ v (Set.Finite.mem_toFinset _ |>.mp hv)))

end OrderTriple.Torus
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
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
lemma variant_payIso
    (hy : ∀ v, Combo e.L (Reduction.bare G Y (Graph.symbols rank sym)) (E.flag v)
      (fun _ => true) (X' v))
    (hm : ∀ v ∈ E.core, estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (E.flag v) (fun _ => true) (γ' v) D A) :
    localSum Q (fun v => effect (X' v) (E.flag v)) ≤
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) D) := by
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
  by_cases hv : v ∈ E.core
  · exact flag_bound _ _ (estimate.total (hm v hv) (hy v) e.multiples)
  exact (flag_voidIso v (X' v) (E.core_includes v hv)).le

variable [IsTotallyComplex K] [Nonempty J]
    (hw : WitnessedIso (A₁:=A₁) M r E A₁.base)
    (h₁ : estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (Cyclic.Shape.bare 1 Matrix.det_one) (fun _ => false) γ D A)
    (h₂ : ∀ v ∈ E.core, estimate (Reduction.bare G Y (Graph.symbols rank sym)) C
      (E.flag v) (fun _ => true) (γ' v) D A)

include hw h₁ h₂ in
lemma tableau_boundIso (ss : SessionIso A₁ Y sym Q)
    (he : ∀ X', revenueIso (delivered D₀ e) r M X' Q 0 =
      grossIso A₁ Y sym r M Q -
        (totalPrice D₀ e G A₁.origin - ∑ j, volume G A₁.origin (Y (sym j).val) * log (e.t j)) -
        localSum Q (fun v => effect (X' v) (E.flag v))) :
    grossIso A₁ Y sym r M Q ≤ nominal G A₁.origin 0 Y (Graph.symbols rank sym) -
      narrow G A₁.origin Y sym + fixedPayIso A₁ γ D + totalPrice D₀ e G A₁.origin +
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) D) := by
  let w := Reduction.bare G Y (Graph.symbols rank sym)
  obtain ⟨X,hx⟩ := Graph.fixed e.L w
  choose Z hz using fun v => Graph.combo e.L w (E.flag v) (fun _ => true)
  have hh := uniform_trialIso (delivered D₀ e) hx hz ss hw
  rw [he] at hh
  have hp := fixed_payIso ss.hm (h₁.total (hx.combo _) e.multiples)
  have hq := variant_payIso (Q:=Q) e hz h₂
  have hc := enlargement_costIso (A₁:=A₁) e ss.hem
  linarith

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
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
    (hw : WitnessedIso (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionIso A₁ Y sym Q)
    (h₁ : Model C (Cyclic.Shape.bare 1 Matrix.det_one) (fun _ => false) γ D)
    (h₂ : ∀ v, Model C (E.flag v) (fun _ => true) (γ' v) D)
    (hg : 0 ≤ w) (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    {B : ℝ} (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D₀ e G A₁.origin ≤ B)

include hw ss h₁ h₂ hg hc hp in
theorem graph_metricIso :
    ∀ᶠ Q in atTop, grossIso A₁ Y sym r M Q ≤
      nominal G A₁.origin 0 Y (Graph.symbols rank sym) -
      narrow G A₁.origin Y sym + fixedPayIso A₁ γ (D+1+w) + B +
      localSum Q (fun v => flagPay K (E.flag v) (γ' v) (D+1+w)) := by
  let s := Reduction.bare G Y (Graph.symbols rank sym)
  have hh : ∀ᶠ A in atTop, ∀ v ∈ E.core,
      estimate s C (E.flag v) (fun _ => true) (γ' v) (D+1+w) A :=
    (eventually_all_finset _).mpr fun v _ => (h₂ v).valid s hc hg
  obtain ⟨A,⟨e⟩,hu,hv⟩ := ((enlarge C s).and ((h₁.valid s hc hg).and hh)).exists
  filter_upwards [ss,gross_identityIso (M:=M) (r:=r) D₀ e] with Q hQ he
  exact (tableau_boundIso D₀ e hw hu hv hQ he).trans
    (by gcongr; exact hp e)

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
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
    (hw : WitnessedIso (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionIso A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .hex D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RIso E.cover)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
def residueIso (A₁ : TariffIso E G rank) (Y : ℕ → Pattern T K α)
    (sym : J → Fin (n+1)) (M : ∀ v : FinPlace K, Mosaic v.resPrime (tile G A₁.origin))
    (Q : Finset Nat.Primes) :=
  localSum Q (fun v => residualAtIso A₁ Y sym v (M v))

omit [IsTotallyComplex K] [Nonempty J] [DecidableEq J] [LinearOrder H] in
include hr hpay hfin in
lemma differenceIso (D : ℝ) :
    ∀ᶠ Q in atTop, grossIso A₁ Y sym r M Q -
      localSum Q (fun v => flagPay K (E.flag v) (markedIso E rank v) D) =
        mainSize K rank * (wsum r + Energy.RIso E.cover * (heightRow E.z - Bridge.ht .hex E.y/2)) +
          residueIso A₁ Y sym M Q - D * localSum Q (flagErrorIso E rank) := by
  filter_upwards [charge_heightIso hpay,sum_total (total_wsum hfin)] with Q hh hs
  rw [grossIso,← local_sub]
  simp only [fun v => separate_costIso (A₁:=A₁) (r:=r) (Y:=Y) (sym:=sym) v (M v) hr D,
    local_add,local_sub,local_mul,hs,residueIso]
  rw [show heightRow E.z - Bridge.ht .hex E.y/2 =
    localSum Q (fun v => chargeAt v 1 ((E.flag v).pivot (monic E.z))) by linarith]

end OrderTriple.Press
end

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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} {R : Forms K J rank}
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
    (hw : WitnessedIso (A₁:=A₁) M r E A₁.base)
    (ss : ∀ᶠ Q in atTop, SessionIso A₁ Y sym Q)
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .hex D)
    (hg : 0 ≤ w)
    (hr : weightR (tile G A₁.origin) A₁.base = Energy.RIso E.cover)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
variable {B : ℝ}
    (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D₀ e G A₁.origin ≤ quotaIso A₁ + B)

include hw ss hc hF hg hr hpay hfin hp in
theorem metric_transferIso :
    ∀ᶠ Q in atTop, mainSize K rank * pressureIso E r ≤
      creditIso A₁ Y sym - residueIso A₁ Y sym M Q +
      B + (D+w+1+w) * allowanceIso A₁ Q := by
  have hu : (Fintype.card (BlockIndex rank) : ℝ) ≤ exp w := by
    refine le_trans ?_ hc
    simp [Channel]
  have he := graph_metricIso D₀ hw ss
    (hF.pure hu (Cyclic.Shape.bare 1 Matrix.det_one)) (fun v => hF.perturb hu (E.flag v)) hg hc hp
  filter_upwards [he,differenceIso (M:=M) (Y:=Y) (sym:=sym) hr hpay hfin (D+w+1+w)] with Q hQ h₁
  rw [pure_exactIso] at hQ
  unfold creditIso allowanceIso pressureIso
  unfold quotaIso at hQ
  unfold markedIso at h₁
  linarith

end OrderTriple.Press
end

