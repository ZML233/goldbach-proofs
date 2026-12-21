import Conjectures.Goldbach.FctBalanced.Price
import Conjectures.Goldbach.FctBalanced.Charge

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)

def centralGP (h : H) : Profile K α := meanField a.base (extraOrderGP a h) (rank h)

omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_oneGP (h : H) (u : α) (σ : Gal(K/ℚ)) :
    ∑ i : N (rank h), (a.orders u σ ⟨h,i⟩:ℝ) =
      (rank h + 1:ℝ) * centralGP G a h u σ := by
  simp only [TariffGP.orders,countAt,TariffGP.profile,Nat.cast_add,Nat.cast_mul,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,← sum_mul,sum_coords,centralGP,meanField,extraOrderGP]
  simp only [N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_squareGP (h : H) (u : α) (σ : Gal(K/ℚ)) :
    ∑ i : N (rank h), (a.orders u σ ⟨h,i⟩:ℝ)^2 =
      (rank h + 1:ℝ) * (centralGP G a h u σ)^2 + index (rank h)/2 * (a.base u:ℝ)^2 := by
  let m := centralGP G a h u σ
  let l (i : N (rank h)) := (i.val:ℝ)-(rank h:ℝ)/2
  have h₀ : ∑ i, l i = 0 := by
    simp only [l,sum_sub_distrib,sum_coords,sum_const,card_univ,nsmul_eq_mul]
    simp only [N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]; ring
  have h₁ : ∑ i, (l i)^2 = index (rank h)/2 := by rw [index_square]; unfold l; ring
  have he (i : N (rank h)) : (a.orders u σ ⟨h,i⟩:ℝ)^2 =
      m^2 + 2*m*a.base u * l i + (l i)^2 * (a.base u:ℝ)^2 := by
    simp only [TariffGP.orders,countAt,TariffGP.profile,Nat.cast_add,Nat.cast_mul,m,
      centralGP,meanField,extraOrderGP,l]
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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)
omit [LinearOrder H] [Fintype H] [IsTotallyComplex K] in
lemma central_massGP (hs : Function.Surjective a.residueGP) (h : H) :
    mass (tile G a.origin) (centralGP G a h) = finrank ℚ K * a.discount h := by
  let L (x : (ZMod a.m)ˣ) : Layers α := ⟨a.profile.band,a.offset h x⟩
  have he (σ : Gal(K/ℚ)) :
      ∑ i, (tile G a.origin i).width * centralGP G a h i σ =
      (L (a.residueGP σ)).R + (rank h:ℝ) * (a.profile.R/2) := by
    simp only [Layers.R,sum_div,mul_sum,← sum_add_distrib,centralGP,meanField,L,extraOrderGP]
    refine sum_congr rfl fun i _ => ?_
    change (tile G a.origin i).width * _ =
      (a.offset h (a.residueGP σ) i:ℝ) * (tile G a.origin i).width +
      (rank h:ℝ) * ((a.base i:ℝ) * (tile G a.origin i).width / 2)
    ring
  simp only [mass,mul_sum]
  rw [sum_comm]
  simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    quotient_average a.residueGP hs (fun j => (L j).R)]
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,TariffGP.discount,Short.delta,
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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)

include D in
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma trace_oneGP (u : α) (σ : Gal(K/ℚ)) :
    ∑ j, packet (Y (sym j).val) u σ = ∑ h, (rank h+1:ℝ) * centralGP G a h u σ := by
  have ht := trace_power (D u σ).toPassage 1
  simp only [pow_one,count_output,Fintype.sum_sigma,central_oneGP] at ht
  exact ht

include D in
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma trace_twoGP (u : α) (σ : Gal(K/ℚ)) :
    ∑ j, packet (Y (sym j).val) u σ * packet (Y (sym j).val) u σ =
      (∑ h, (rank h+1:ℝ) * (centralGP G a h u σ * centralGP G a h u σ)) +
      totalIndex rank/2 * (a.base u:ℝ)^2 := by
  have ht := trace_power (D u σ).toPassage 2
  simp only [count_output,Fintype.sum_sigma,central_squareGP,sum_add_distrib,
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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
include D in
omit [IsTotallyComplex K] in
lemma row_squaresGP :
    (∑ j, inner (tile G a.origin) (packet (Y (sym j).val)) (packet (Y (sym j).val))) =
    (∑ h, (rank h+1:ℝ) * inner (tile G a.origin) (centralGP G a h) (centralGP G a h)) +
    totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base) := by
  let f := tile G a.origin
  let y (j : J) := packet (Y (sym j).val)
  let g (j : J) : Profile K α := fun i σ => y j i σ * y j i σ
  let p (h : H) : Profile K α := fun i σ => centralGP G a h i σ * centralGP G a h i σ
  let m (h : H) : Profile K α := fun i σ => (rank h+1:ℝ) * p h i σ
  let b : Profile K α := fun i _ => (a.base i:ℝ)^2
  have he : (fun i σ => ∑ j, g j i σ) =
      fun i σ => (∑ h, m h i σ) + totalIndex rank/2 * b i σ :=
    funext fun i => funext fun σ => trace_twoGP G Y sym a D i σ
  have hm (h : H) : mass f (m h) = (rank h+1:ℝ) * mass f (p h) := mass_times f (p h) _
  change ∑ j, mass f (g j) = _
  rw [← mass_family,he,mass_plus f _ (fun i σ => totalIndex rank/2 * b i σ),mass_family,
    mass_times f b]
  simp only [hm,b,flat_square]
  rfl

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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)
omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_lengthGP (h : H) :
    (∑ i : N (rank h), assigned G a.orders ⟨h,i⟩) =
      (rank h + 1:ℝ)*length (tile G a.origin) (centralGP G a h) := by
  unfold assigned length
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  have he : (tile G a.origin u).len = G.step u := by rw [Press.tile,Arc.band_len]; rfl
  rw [he,mul_sum,mul_sum]
  exact sum_congr rfl fun σ _ => by rw [← mul_sum,central_oneGP,mul_left_comm]

omit [LinearOrder H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_payGP :
    intervalPayGP a =
      ∑ h, (rank h+1:ℝ) * (a.discount h * length (tile G a.origin) (centralGP G a h)) := by
  rw [intervalPayGP,Fintype.sum_sigma]
  exact sum_congr rfl fun h _ => by dsimp only; rw [← mul_sum,central_lengthGP,mul_left_comm]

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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
include D in
omit [IsTotallyComplex K] in
lemma row_volumesGP (hs : Function.Surjective a.residueGP) :
    (∑ j, mass (tile G a.origin) (packet (Y (sym j).val))) = fullRateGP a := by
  let f := tile G a.origin
  let y (j : J) := packet (Y (sym j).val)
  let m (h : H) : Profile K α := fun i σ => (rank h+1:ℝ) * centralGP G a h i σ
  have he : (fun i σ => ∑ j, y j i σ) = fun i σ => ∑ h, m h i σ :=
    funext fun i => funext fun σ => trace_oneGP G Y sym a D i σ
  change ∑ j, mass f (y j) = _
  rw [← mass_family,he,mass_family,fullRateGP,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [show mass f (m h) = _ from mass_times f (centralGP G a h) (rank h+1:ℝ),
    central_massGP G a hs]
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
  simp [N]

include D in
omit [IsTotallyComplex K] in
lemma match_rowsGP (hs : Function.Surjective a.residueGP) (hem : ∀ k, Y 0 k = ∅) :
    MatchesGP a Y sym := by
  rw [MatchesGP,pure_volumes rank hem,volumes]
  simpa only [packet_mass] using! row_volumesGP G Y sym a D hs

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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)

def exposureGP (E : EndowmentGP K) :=
  (finrank ℚ K:ℝ) * ∑ v ∈ E.core, v.place.weight * (E.flag v).w

omit [IsGalois ℚ K] [IsTotallyComplex K] [LinearOrder H] in
lemma flags_boundGP (E : EndowmentGP K) (rank : H → ℕ) (hq : E.core ⊆ places K Q) :
    localSum Q (flagErrorGP E rank) ≤ exposureGP E * spanSize rank := by
  have he (v : FinPlace K) : v.place.weight * flagErrorGP E rank v ≤
      (finrank ℚ K:ℝ) * (v.place.weight * (E.flag v).w) * spanSize rank := by
    have h := mul_le_mul_of_nonneg_left (unsigned_bound rank (E.flag v))
      (mul_nonneg v.place.weight_pos.le (Nat.cast_nonneg (finrank ℚ K)))
    unfold flagErrorGP
    linear_combination h
  rw [exposureGP,mul_sum,sum_mul]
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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
open OrderTriple.Mass
variable [Nonempty J] {w B Z : ℝ} {r : FinPlace K → ℝ}
omit [IsTotallyComplex K] [Nonempty J] in
include D in
lemma allowance_boundGP (hs : Function.Surjective a.residueGP) :
    ∀ᶠ Q in atTop, allowanceGP a Q ≤ (∑ j, mass (tile G a.origin) (packet (Y (sym j).val))) +
      exposureGP E * spanSize rank := by
  filter_upwards [enough_primes E.finite] with Q hQ
  rw [Press.allowanceGP,row_volumesGP G Y sym a D hs]
  exact add_le_add le_rfl (flags_boundGP Q E rank
    (fun v hv => hQ v (Set.Finite.mem_toFinset _ |>.mp hv)))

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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))

omit [LinearOrder H] [IsTotallyComplex K] in
lemma mean_accountGP (hs : Function.Surjective a.residueGP) :
    2 * (intervalPayGP a -
      localSum Q (fun v => means ((ground v).prism K) (U v) rank a.base (extraOrderGP a))) ≤
    (∑ h, (rank h + 1:ℝ) * blockCost (tile G a.origin) (augmented U ground hζ Q) (centralGP G a h))
      - duty (ground (K:=K)) Q *
        ∑ h, (rank h+1:ℝ) * inner (tile G a.origin) (centralGP G a h) (centralGP G a h) := by
  rw [central_payGP]
  simp only [means,local_sum,local_mul,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun h _ => ?_
  have hb := basic_le U ground hζ Q (centralGP G a h)
  rw [basic,joint,debt_spectrum,central_massGP G a hs] at hb
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [mul_div_cancel_left₀ _ hn,div_mul_eq_mul_div,← mul_assoc,mul_right_comm _ (finrank ℚ K:ℝ),
    mul_div_cancel_right₀ _ hn] at hb
  unfold blockCost
  change 2 * (_ - (rank h + 1:ℝ) * localSum Q (fun v =>
    Graph.spectrum (U v) ((ground v).prism K) (centralGP G a h))) ≤ _
  linear_combination (rank h + 1:ℝ) * hb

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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
omit [LinearOrder H] [DecidableEq J] in
include hζ in
lemma decomposeGP (he : DepictsGP (tile G a.origin) a.base E.cover) :
    2 * (Press.creditGP a Y sym - Press.residueGP a Y sym U Q) =
      2 * netInput G a.origin Q U Y sym rank +
      2 * (intervalPayGP a - localSum Q
        (fun v => means ((ground v).prism K) (U v) rank a.base (extraOrderGP a))) -
      duty (ground (K:=K)) Q *
        (totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base)) := by
  have hb : localSum Q (fun v => totalIndex rank * (finrank ℚ K *
        (Energy.contactGP E.cover v.resPrime/2) + residualBase (U v) (ground v) a.base)) * 2 =
      duty (ground (K:=K)) Q *
        (totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base)) := by
    rw [localSum,duty,sum_mul,sum_mul]
    exact sum_congr rfl fun v _ => by rw [base_debitGP (hζ:=hζ) _ _ he]; ring
  unfold Press.creditGP Press.residueGP netInput
  simp only [residualAtGP,local_add,local_sub]
  rw [← hb]
  ring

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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))

include D in
theorem balance_creditGP (he : DepictsGP (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueGP) (hem : ∀ k, Y 0 k = ∅) :
    ∀ᶠ Q in atTop, 2 * (Press.creditGP a Y sym - Press.residueGP a Y sym U Q) ≤
      totalCost (tile G a.origin) (augmented U ground hζ Q)
        (fun j => Y (sym j).val) rank (centralGP G a) := by
  filter_upwards [duty_lower (ground (K:=K))] with Q hQ
  rw [decomposeGP G Q Y sym hζ a U he,totalCost]
  have hp := whole_input G a.origin Q U Y sym hζ rank hem hQ
  rw [row_squaresGP G Y sym a D] at hp
  have hm := mean_accountGP G Q hζ a U hs
  linear_combination hp + hm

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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))

omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma includes_eventuallyGP (E : EndowmentGP K) :
    ∀ᶠ Q in atTop, E.includes (places K Q) := by
  filter_upwards [enough_primes E.finite] with Q hQ v hv
  exact of_not_not fun h => hv (hQ v h)

include D in
omit [IsTotallyComplex K] in
lemma open_sessionGP (hs : Function.Surjective a.residueGP) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val)) : ∀ᶠ Q in atTop, SessionGP a Y sym Q := by
  filter_upwards [prime_product,includes_eventuallyGP E] with Q hQ hi
  refine ⟨match_rowsGP G Y sym a D hs hem,?_,hi,hem,hQ⟩
  intro l τ f
  simp only [Graph.symbols,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fin.val_zero]
  rw [show (∑ j, ∑ i ∈ row (Y (sym j).val) l τ, f i) = _ from hb l τ f]
  simp [row,hem]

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
    {E : EndowmentGP K} {A₁ : TariffGP E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGP E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
open OrderTriple.Mass
variable [Nonempty J] {w B Z : ℝ} {r : FinPlace K → ℝ}
def roomGP (E : EndowmentGP K) (f : α → Band) (X : J → Pattern T K α) (rank : H → ℕ) :=
  (∑ j, mass f (packet (X j))) + exposureGP E * spanSize rank

include D in
theorem compare_allGP (he : DepictsGP (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueGP) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val))
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .square Z) (hg : 0 ≤ w) (hz : 0 ≤ Z)
    (hpay : ∀ v, AcceptGP E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
    (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D e G a.origin ≤ quotaGP a + B) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressureGP E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q)
        (fun j => Y (sym j).val) rank (centralGP G a) +
      2 * (B + (Z+w+1+w) * roomGP E (tile G a.origin) (fun j => Y (sym j).val) rank) := by
  obtain ⟨V,hV⟩ := witnessesGP (A₁:=a) hpay he
  refine ⟨V,?_⟩
  have ht := metric_transferGP D hV (open_sessionGP G Y sym a D hs hem hb) hc hF hg
    (depicts_massGP he (tile_apart' G a.origin)) hpay hfin hp
  filter_upwards [ht,balance_creditGP G Y sym hζ a D V he hs hem,
    allowance_boundGP G Y sym a D hs] with Q ht' hu ha
  unfold roomGP
  have h₁ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ Z+w+1+w)
  linear_combination 2 * ht' + hu + 2 * h₁

end OrderTriple.Torus
end
