import Conjectures.Erdos.Oai14OrderTriple.Accounts
import Conjectures.Erdos.Oai14OrderTriple.Lengths

/-
SPDX-License-Identifier: Apache-2.0
Unmarked channels incur no positive net charge.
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
omit [IsTotallyComplex K] [IsGalois ℚ K] [LinearOrder α] [Fintype α] in
lemma empty_atom (hem : ∀ k, X k = ∅) (l : T.Loc) : atom X l = 0 := by
  funext i σ
  simp [atom,markedProfile,realOrders,Mosaic.binary,row,hem]

lemma empty_cost (hem : ∀ k, X k = ∅) (hD : OAI.NumberTheory.ABC.logRootDiscriminant K ≤ duty L Q) :
    Press.residual G z 0 X - localSum Q (fun v => total_contact (V v) ((L v).prism K) X) ≤ 0 := by
  have h := atom_fee G z Q V L X hD
  simp only [empty_atom X hem,(law_basic V L Q).zero,zero_div,sum_const_zero] at h
  linarith

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The full contribution of a packet after subtracting its local cost.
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
def packetCost (f : α → Band) (W : Profile K α → Profile K α → ℝ)
    (X : Pattern T K α) :=
  realForm f (packet X) (packet X) + varianceCost W T.share (atom X) (packet X)

def intake (X : Pattern T K α) :=
  Press.residual G z 0 X - localSum Q (fun v => total_contact (V v) ((L v).prism K) X)
    - mass (tile G z) (packet X) * (length (tile G z) (packet X) / finrank ℚ K)
    + localSum Q (fun v => (V v).contact ((L v).prism K) (atOutput X))

lemma packet_cost {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    (hD : OAI.NumberTheory.ABC.logRootDiscriminant K ≤ duty L Q) :
    2 * intake G z Q V L X ≤ packetCost (tile G z) (augmented V L hζ Q) X +
      duty L Q * inner (tile G z) (packet X) (packet X) := by
  have hf := atom_fee G z Q V L X hD
  have hv := variance_le V L hζ Q T.share T.share_pos T.sum_share (atom X) (packet X) (atom_sum X)
  have hd : debt V L Q (packet X) (packet X) =
      2 * localSum Q (fun v => (V v).contact ((L v).prism K) (atOutput X)) :=
    debt_match Q V L (atOutput X)
  unfold varianceCost at hv
  rw [basic,hd,joint] at hv
  unfold intake packetCost varianceCost
  linear_combination hv + hf

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Removing unused channels from the net packet expression.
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
omit [DecidableEq J] [LinearOrder H] in
lemma idle_account (rank : H → ℕ) (hem : ∀ k, Y 0 k = ∅)
    (hD : OAI.NumberTheory.ABC.logRootDiscriminant K ≤ duty (ground (K:=K)) Q) :
    nominal G z 0 Y (Graph.symbols rank sym) -
      localSum Q (fun v => (station (V v)).deposits Y (Graph.symbols rank sym)) ≤
    ∑ j, (Press.residual G z 0 (Y (sym j).val) -
      localSum Q (fun v => total_contact (V v) ((ground v).prism K) (Y (sym j).val))) := by
  unfold nominal Bank.deposits
  simp only [station,local_sum,← sum_sub_distrib]
  rw [Fintype.sum_sum_type]
  exact add_le_of_nonpos_right (sum_nonpos fun _ _ =>
    empty_cost G z Q V ground _ hem hD)

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The total packet account.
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
def netInput (rank : H → ℕ) :=
  nominal G z 0 Y (Graph.symbols rank sym) -
    localSum Q (fun v => (station (V v)).deposits Y (Graph.symbols rank sym)) -
    narrow G z Y sym +
    localSum Q (fun v => packetCharges ((ground v).prism K) (V v) (Graph.counts Y sym))

omit [DecidableEq J] [LinearOrder H] in
lemma input_le (rank : H → ℕ) (hem : ∀ k, Y 0 k = ∅)
    (hD : OAI.NumberTheory.ABC.logRootDiscriminant K ≤ duty (ground (K:=K)) Q) :
    netInput G z Q V Y sym rank ≤ ∑ j, intake G z Q V ground (Y (sym j).val) := by
  unfold netInput
  refine (add_le_add (sub_le_sub (idle_account G z Q V Y sym rank hem hD) le_rfl) le_rfl).trans ?_
  simp only [intake,narrow,packet_mass,packet_length,Reduction.bare,packetCharges,
    count_output,local_sum,sum_add_distrib,sum_sub_distrib]
  exact le_rfl

omit [DecidableEq J] [LinearOrder H] in
lemma whole_input (rank : H → ℕ) (hem : ∀ k, Y 0 k = ∅)
    (hD : OAI.NumberTheory.ABC.logRootDiscriminant K ≤ duty (ground (K:=K)) Q) :
    2 * netInput G z Q V Y sym rank ≤
      (∑ j, packetCost (tile G z) (augmented V ground hζ Q) (Y (sym j).val)) +
      duty (ground (K:=K)) Q *
        ∑ j, inner (tile G z) (packet (Y (sym j).val)) (packet (Y (sym j).val)) := by
  refine (mul_le_mul_of_nonneg_left (input_le G z Q V Y sym rank hem hD) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j _ => packet_cost G z Q V ground _ hζ hD

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The first and second moments within one symmetric block.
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
lemma sum_coords (n : ℕ) : (∑ i : N n, (i.val:ℝ)) = ((n:ℝ)+1)*n/2 := linear_eq n

def central (h : H) : Profile K α := meanField a.base (extraOrder a h) (rank h)

omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_one (h : H) (u : α) (σ : Gal(K/ℚ)) :
    ∑ i : N (rank h), (a.orders u σ ⟨h,i⟩:ℝ) =
      (rank h + 1:ℝ) * central G a h u σ := by
  simp only [Tariff.orders,countAt,Tariff.profile,Nat.cast_add,Nat.cast_mul,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,← sum_mul,sum_coords,central,meanField,extraOrder]
  simp only [N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_square (h : H) (u : α) (σ : Gal(K/ℚ)) :
    ∑ i : N (rank h), (a.orders u σ ⟨h,i⟩:ℝ)^2 =
      (rank h + 1:ℝ) * (central G a h u σ)^2 + index (rank h)/2 * (a.base u:ℝ)^2 := by
  let m := central G a h u σ
  let l (i : N (rank h)) := (i.val:ℝ)-(rank h:ℝ)/2
  have h₀ : ∑ i, l i = 0 := by
    simp only [l,sum_sub_distrib,sum_coords,sum_const,card_univ,nsmul_eq_mul]
    simp only [N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]; ring
  have h₁ : ∑ i, (l i)^2 = index (rank h)/2 := by rw [index_square]; unfold l; ring
  have he (i : N (rank h)) : (a.orders u σ ⟨h,i⟩:ℝ)^2 =
      m^2 + 2*m*a.base u * l i + (l i)^2 * (a.base u:ℝ)^2 := by
    simp only [Tariff.orders,countAt,Tariff.profile,Nat.cast_add,Nat.cast_mul,m,
      central,meanField,extraOrder,l]
    ring
  simp only [he,sum_add_distrib,← mul_sum,h₀,mul_zero,add_zero,← sum_mul,h₁,
    sum_const,nsmul_eq_mul,card_univ]
  simp [m,N]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The degree-normalized discount is the mass of the mean row.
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
omit [LinearOrder H] [Fintype H] [IsTotallyComplex K] in
lemma central_mass (hs : Function.Surjective a.residue) (h : H) :
    mass (tile G a.origin) (central G a h) = finrank ℚ K * a.discount h := by
  let L (x : (ZMod a.m)ˣ) : Layers α := ⟨a.profile.band,a.offset h x⟩
  have he (σ : Gal(K/ℚ)) :
      ∑ i, (tile G a.origin i).width * central G a h i σ =
      (L (a.residue σ)).R + (rank h:ℝ) * (a.profile.R/2) := by
    simp only [Layers.R,sum_div,mul_sum,← sum_add_distrib,central,meanField,L,extraOrder]
    refine sum_congr rfl fun i _ => ?_
    change (tile G a.origin i).width * _ =
      (a.offset h (a.residue σ) i:ℝ) * (tile G a.origin i).width +
      (rank h:ℝ) * ((a.base i:ℝ) * (tile G a.origin i).width / 2)
    ring
  simp only [mass,mul_sum]
  rw [sum_comm]
  simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    quotient_average a.residue hs (fun j => (L j).R)]
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,Tariff.discount,Short.delta,
    Scalar.mean,mul_add]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The packet and block moments agree at each slot.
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
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)

include D in
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma trace_one (u : α) (σ : Gal(K/ℚ)) :
    ∑ j, packet (Y (sym j).val) u σ = ∑ h, (rank h+1:ℝ) * central G a h u σ := by
  have ht := trace_power (D u σ).toPassage 1
  simp only [pow_one,count_output,Fintype.sum_sigma,central_one] at ht
  exact ht

include D in
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma trace_two (u : α) (σ : Gal(K/ℚ)) :
    ∑ j, packet (Y (sym j).val) u σ * packet (Y (sym j).val) u σ =
      (∑ h, (rank h+1:ℝ) * (central G a h u σ * central G a h u σ)) +
      totalIndex rank/2 * (a.base u:ℝ)^2 := by
  have ht := trace_power (D u σ).toPassage 2
  simp only [count_output,Fintype.sum_sigma,central_square,sum_add_distrib,
    ← sum_mul,← sum_div] at ht
  simp only [← sq]
  exact ht

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The second moment correction in the discriminant diagonal.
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
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
include D in
omit [IsTotallyComplex K] in
lemma row_squares :
    (∑ j, inner (tile G a.origin) (packet (Y (sym j).val)) (packet (Y (sym j).val))) =
    (∑ h, (rank h+1:ℝ) * inner (tile G a.origin) (central G a h) (central G a h)) +
    totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base) := by
  let f := tile G a.origin
  let y (j : J) := packet (Y (sym j).val)
  let g (j : J) : Profile K α := fun i σ => y j i σ * y j i σ
  let p (h : H) : Profile K α := fun i σ => central G a h i σ * central G a h i σ
  let m (h : H) : Profile K α := fun i σ => (rank h+1:ℝ) * p h i σ
  let b : Profile K α := fun i _ => (a.base i:ℝ)^2
  have he : (fun i σ => ∑ j, g j i σ) =
      fun i σ => (∑ h, m h i σ) + totalIndex rank/2 * b i σ :=
    funext fun i => funext fun σ => trace_two G Y sym a D i σ
  have hm (h : H) : mass f (m h) = (rank h+1:ℝ) * mass f (p h) := mass_times f (p h) _
  change ∑ j, mass f (g j) = _
  rw [← mass_family,he,mass_plus f _ (fun i σ => totalIndex rank/2 * b i σ),mass_family,
    mass_times f b]
  simp only [hm,b,flat_square]
  rfl

end OrderTriple.Torus
end
