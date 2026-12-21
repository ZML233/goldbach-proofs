import Conjectures.Goldbach.FcxValues.ShortMetric
import Conjectures.Goldbach.FcxValues.ShortPrecision

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.ShortConvert.
-/

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Centre with distinct profile names.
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)

def centralGLG (h : H) : Profile K α := meanField a.base (extraOrderGLG a h) (rank h)

omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_oneGLG (h : H) (u : α) (σ : Gal(K/ℚ)) :
    ∑ i : N (rank h), (a.orders u σ ⟨h,i⟩:ℝ) =
      (rank h + 1:ℝ) * centralGLG G a h u σ := by
  simp only [TariffGLG.orders,countAt,TariffGLG.profile,Nat.cast_add,Nat.cast_mul,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,← sum_mul,sum_coords,centralGLG,meanField,extraOrderGLG]
  simp only [N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_squareGLG (h : H) (u : α) (σ : Gal(K/ℚ)) :
    ∑ i : N (rank h), (a.orders u σ ⟨h,i⟩:ℝ)^2 =
      (rank h + 1:ℝ) * (centralGLG G a h u σ)^2 + index (rank h)/2 * (a.base u:ℝ)^2 := by
  let m := centralGLG G a h u σ
  let l (i : N (rank h)) := (i.val:ℝ)-(rank h:ℝ)/2
  have h₀ : ∑ i, l i = 0 := by
    simp only [l,sum_sub_distrib,sum_coords,sum_const,card_univ,nsmul_eq_mul]
    simp only [N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]; ring
  have h₁ : ∑ i, (l i)^2 = index (rank h)/2 := by rw [index_square]; unfold l; ring
  have he (i : N (rank h)) : (a.orders u σ ⟨h,i⟩:ℝ)^2 =
      m^2 + 2*m*a.base u * l i + (l i)^2 * (a.base u:ℝ)^2 := by
    simp only [TariffGLG.orders,countAt,TariffGLG.profile,Nat.cast_add,Nat.cast_mul,m,
      centralGLG,meanField,extraOrderGLG,l]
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)
omit [LinearOrder H] [Fintype H] [IsTotallyComplex K] in
lemma central_massGLG (hs : Function.Surjective a.residueGLG) (h : H) :
    mass (tile G a.origin) (centralGLG G a h) = finrank ℚ K * a.discount h := by
  let L (x : (ZMod a.m)ˣ) : Layers α := ⟨a.profile.band,a.offset h x⟩
  have he (σ : Gal(K/ℚ)) :
      ∑ i, (tile G a.origin i).width * centralGLG G a h i σ =
      (L (a.residueGLG σ)).R + (rank h:ℝ) * (a.profile.R/2) := by
    simp only [Layers.R,sum_div,mul_sum,← sum_add_distrib,centralGLG,meanField,L,extraOrderGLG]
    refine sum_congr rfl fun i _ => ?_
    change (tile G a.origin i).width * _ =
      (a.offset h (a.residueGLG σ) i:ℝ) * (tile G a.origin i).width +
      (rank h:ℝ) * ((a.base i:ℝ) * (tile G a.origin i).width / 2)
    ring
  simp only [mass,mul_sum]
  rw [sum_comm]
  simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    quotient_average a.residueGLG hs (fun j => (L j).R)]
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,TariffGLG.discount,Short.delta,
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)

include D in
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma trace_oneGLG (u : α) (σ : Gal(K/ℚ)) :
    ∑ j, packet (Y (sym j).val) u σ = ∑ h, (rank h+1:ℝ) * centralGLG G a h u σ := by
  have ht := trace_power (D u σ).toPassage 1
  simp only [pow_one,count_output,Fintype.sum_sigma,central_oneGLG] at ht
  exact ht

include D in
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma trace_twoGLG (u : α) (σ : Gal(K/ℚ)) :
    ∑ j, packet (Y (sym j).val) u σ * packet (Y (sym j).val) u σ =
      (∑ h, (rank h+1:ℝ) * (centralGLG G a h u σ * centralGLG G a h u σ)) +
      totalIndex rank/2 * (a.base u:ℝ)^2 := by
  have ht := trace_power (D u σ).toPassage 2
  simp only [count_output,Fintype.sum_sigma,central_squareGLG,sum_add_distrib,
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
include D in
omit [IsTotallyComplex K] in
lemma row_squaresGLG :
    (∑ j, inner (tile G a.origin) (packet (Y (sym j).val)) (packet (Y (sym j).val))) =
    (∑ h, (rank h+1:ℝ) * inner (tile G a.origin) (centralGLG G a h) (centralGLG G a h)) +
    totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base) := by
  let f := tile G a.origin
  let y (j : J) := packet (Y (sym j).val)
  let g (j : J) : Profile K α := fun i σ => y j i σ * y j i σ
  let p (h : H) : Profile K α := fun i σ => centralGLG G a h i σ * centralGLG G a h i σ
  let m (h : H) : Profile K α := fun i σ => (rank h+1:ℝ) * p h i σ
  let b : Profile K α := fun i _ => (a.base i:ℝ)^2
  have he : (fun i σ => ∑ j, g j i σ) =
      fun i σ => (∑ h, m h i σ) + totalIndex rank/2 * b i σ :=
    funext fun i => funext fun σ => trace_twoGLG G Y sym a D i σ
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)
omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_lengthGLG (h : H) :
    (∑ i : N (rank h), assigned G a.orders ⟨h,i⟩) =
      (rank h + 1:ℝ)*length (tile G a.origin) (centralGLG G a h) := by
  unfold assigned length
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  have he : (tile G a.origin u).len = G.step u := by rw [Press.tile,Arc.band_len]; rfl
  rw [he,mul_sum,mul_sum]
  exact sum_congr rfl fun σ _ => by rw [← mul_sum,central_oneGLG,mul_left_comm]

omit [LinearOrder H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_payGLG :
    intervalPayGLG a =
      ∑ h, (rank h+1:ℝ) * (a.discount h * length (tile G a.origin) (centralGLG G a h)) := by
  rw [intervalPayGLG,Fintype.sum_sigma]
  exact sum_congr rfl fun h _ => by dsimp only; rw [← mul_sum,central_lengthGLG,mul_left_comm]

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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
include D in
omit [IsTotallyComplex K] in
lemma row_volumesGLG (hs : Function.Surjective a.residueGLG) :
    (∑ j, mass (tile G a.origin) (packet (Y (sym j).val))) = fullRateGLG a := by
  let f := tile G a.origin
  let y (j : J) := packet (Y (sym j).val)
  let m (h : H) : Profile K α := fun i σ => (rank h+1:ℝ) * centralGLG G a h i σ
  have he : (fun i σ => ∑ j, y j i σ) = fun i σ => ∑ h, m h i σ :=
    funext fun i => funext fun σ => trace_oneGLG G Y sym a D i σ
  change ∑ j, mass f (y j) = _
  rw [← mass_family,he,mass_family,fullRateGLG,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [show mass f (m h) = _ from mass_times f (centralGLG G a h) (rank h+1:ℝ),
    central_massGLG G a hs]
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
  simp [N]

include D in
omit [IsTotallyComplex K] in
lemma match_rowsGLG (hs : Function.Surjective a.residueGLG) (hem : ∀ k, Y 0 k = ∅) :
    MatchesGLG a Y sym := by
  rw [MatchesGLG,pure_volumes rank hem,volumes]
  simpa only [packet_mass] using! row_volumesGLG G Y sym a D hs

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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)

def exposureGLG (E : EndowmentGLG K) :=
  (finrank ℚ K:ℝ) * ∑ v ∈ E.core, v.place.weight * (E.flag v).w

omit [IsGalois ℚ K] [IsTotallyComplex K] [LinearOrder H] in
lemma flags_boundGLG (E : EndowmentGLG K) (rank : H → ℕ) (hq : E.core ⊆ places K Q) :
    localSum Q (flagErrorGLG E rank) ≤ exposureGLG E * spanSize rank := by
  have he (v : FinPlace K) : v.place.weight * flagErrorGLG E rank v ≤
      (finrank ℚ K:ℝ) * (v.place.weight * (E.flag v).w) * spanSize rank := by
    have h := mul_le_mul_of_nonneg_left (unsigned_bound rank (E.flag v))
      (mul_nonneg v.place.weight_pos.le (Nat.cast_nonneg (finrank ℚ K)))
    unfold flagErrorGLG
    linear_combination h
  rw [exposureGLG,mul_sum,sum_mul]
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
open OrderTriple.Mass
variable [Nonempty J] {w B Z : ℝ} {r : FinPlace K → ℝ}
omit [IsTotallyComplex K] [Nonempty J] in
include D in
lemma allowance_boundGLG (hs : Function.Surjective a.residueGLG) :
    ∀ᶠ Q in atTop, allowanceGLG a Q ≤ (∑ j, mass (tile G a.origin) (packet (Y (sym j).val))) +
      exposureGLG E * spanSize rank := by
  filter_upwards [enough_primes E.finite] with Q hQ
  rw [Press.allowanceGLG,row_volumesGLG G Y sym a D hs]
  exact add_le_add le_rfl (flags_boundGLG Q E rank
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))

omit [LinearOrder H] [IsTotallyComplex K] in
lemma mean_accountGLG (hs : Function.Surjective a.residueGLG) :
    2 * (intervalPayGLG a -
      localSum Q (fun v => means ((ground v).prism K) (U v) rank a.base (extraOrderGLG a))) ≤
    (∑ h, (rank h + 1:ℝ) * blockCost (tile G a.origin) (augmented U ground hζ Q) (centralGLG G a h))
      - duty (ground (K:=K)) Q *
        ∑ h, (rank h+1:ℝ) * inner (tile G a.origin) (centralGLG G a h) (centralGLG G a h) := by
  rw [central_payGLG]
  simp only [means,local_sum,local_mul,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun h _ => ?_
  have hb := basic_le U ground hζ Q (centralGLG G a h)
  rw [basic,joint,debt_spectrum,central_massGLG G a hs] at hb
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [mul_div_cancel_left₀ _ hn,div_mul_eq_mul_div,← mul_assoc,mul_right_comm _ (finrank ℚ K:ℝ),
    mul_div_cancel_right₀ _ hn] at hb
  unfold blockCost
  change 2 * (_ - (rank h + 1:ℝ) * localSum Q (fun v =>
    Graph.spectrum (U v) ((ground v).prism K) (centralGLG G a h))) ≤ _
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
omit [LinearOrder H] [DecidableEq J] in
include hζ in
lemma decomposeGLG (he : DepictsGLG (tile G a.origin) a.base E.cover) :
    2 * (Press.creditGLG a Y sym - Press.residueGLG a Y sym U Q) =
      2 * netInput G a.origin Q U Y sym rank +
      2 * (intervalPayGLG a - localSum Q
        (fun v => means ((ground v).prism K) (U v) rank a.base (extraOrderGLG a))) -
      duty (ground (K:=K)) Q *
        (totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base)) := by
  have hb : localSum Q (fun v => totalIndex rank * (finrank ℚ K *
        (Energy.contactGLG E.cover v.resPrime/2) + residualBase (U v) (ground v) a.base)) * 2 =
      duty (ground (K:=K)) Q *
        (totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base)) := by
    rw [localSum,duty,sum_mul,sum_mul]
    exact sum_congr rfl fun v _ => by rw [base_debitGLG (hζ:=hζ) _ _ he]; ring
  unfold Press.creditGLG Press.residueGLG netInput
  simp only [residualAtGLG,local_add,local_sub]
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))

include D in
theorem balance_creditGLG (he : DepictsGLG (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueGLG) (hem : ∀ k, Y 0 k = ∅) :
    ∀ᶠ Q in atTop, 2 * (Press.creditGLG a Y sym - Press.residueGLG a Y sym U Q) ≤
      totalCost (tile G a.origin) (augmented U ground hζ Q)
        (fun j => Y (sym j).val) rank (centralGLG G a) := by
  filter_upwards [duty_lower (ground (K:=K))] with Q hQ
  rw [decomposeGLG G Q Y sym hζ a U he,totalCost]
  have hp := whole_input G a.origin Q U Y sym hζ rank hem hQ
  rw [row_squaresGLG G Y sym a D] at hp
  have hm := mean_accountGLG G Q hζ a U hs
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))

omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma includes_eventuallyGLG (E : EndowmentGLG K) :
    ∀ᶠ Q in atTop, E.includes (places K Q) := by
  filter_upwards [enough_primes E.finite] with Q hQ v hv
  exact of_not_not fun h => hv (hQ v h)

include D in
omit [IsTotallyComplex K] in
lemma open_sessionGLG (hs : Function.Surjective a.residueGLG) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val)) : ∀ᶠ Q in atTop, SessionGLG a Y sym Q := by
  filter_upwards [prime_product,includes_eventuallyGLG E] with Q hQ hi
  refine ⟨match_rowsGLG G Y sym a D hs hem,?_,hi,hem,hQ⟩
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
    {E : EndowmentGLG K} {A₁ : TariffGLG E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffGLG E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
open OrderTriple.Mass
variable [Nonempty J] {w B Z : ℝ} {r : FinPlace K → ℝ}
def roomGLG (E : EndowmentGLG K) (f : α → Band) (X : J → Pattern T K α) (rank : H → ℕ) :=
  (∑ j, mass f (packet (X j))) + exposureGLG E * spanSize rank

include D in
theorem compare_allGLG (he : DepictsGLG (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueGLG) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val))
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .square Z) (hg : 0 ≤ w) (hz : 0 ≤ Z)
    (hpay : ∀ v, AcceptGLG E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
    (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D e G a.origin ≤ quotaGLG a + B) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressureGLG E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q)
        (fun j => Y (sym j).val) rank (centralGLG G a) +
      2 * (B + (Z+w+1+w) * roomGLG E (tile G a.origin) (fun j => Y (sym j).val) rank) := by
  obtain ⟨V,hV⟩ := witnessesGLG (A₁:=a) hpay he
  refine ⟨V,?_⟩
  have ht := metric_transferGLG D hV (open_sessionGLG G Y sym a D hs hem hb) hc hF hg
    (depicts_massGLG he (tile_apart' G a.origin)) hpay hfin hp
  filter_upwards [ht,balance_creditGLG G Y sym hζ a D V he hs hem,
    allowance_boundGLG G Y sym a D hs] with Q ht' hu ha
  unfold roomGLG
  have h₁ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ Z+w+1+w)
  linear_combination 2 * ht' + hu + 2 * h₁

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FctBalanced.Convert with distinct profile names.
Adapted from Conjectures.Erdos.Oai14OrderTriple (OpenAI NumberTheory).
The short square profile has multiplicity two on [1,2) and one on [2,3).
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
open OrderTriple.Press
lemma mean_logsizeGLG (z : K) (i : N n) :
    (𝔼 φ : K →+* ℂ, logsize (radialGLG φ z) i) = logsize (heightRowGLG z) i := by
  simp only [logsize,slopeLog,radialGLG,heightRowGLG,expect_add_distrib,Fintype.expect_const,
    ← mul_expect,← expect_div]

lemma ReferenceGLG.major (R : ReferenceGLG z n) (σ : Gal(K/ℚ)) (i : N n) :
    atInfinity (acted σ R.A⁻¹ i i) ≤ logsize (heightRowGLG z) i := by
  rw [acted_apply,at_invariant]
  have ha : -logsize (heightRowGLG z) i ≤ atInfinity (R.A i i) := by
    rw [← mean_logsizeGLG,← expect_neg_distrib,atInfinity]
    refine Finset.expect_le_expect fun φ _ => ?_
    have h := (R.aim φ).1 i
    exact (lt_log_iff_exp_lt ((exp_pos _).trans h)).mpr h |>.le
  have he := upper_unit R.upper R.unit i
  have hn := he.trans_ne one_ne_zero
  have ht := times_log (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  rw [he,unit_log] at ht
  linarith

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press
structure BlockFormGLG (z : K) (n : ℕ) where
  face : Gal(K/ℚ) → Matrix (N n) (N n) K
  raw : Matrix (N n) (N n) K
  good : ∀ φ : K →+* ℂ, Good (raw.map φ * lens .square n) 2
  via : Gal(K/ℚ) → Matrix (N n) (N n) K
  rev : Gal(K/ℚ) → Matrix (N n) (N n) K
  right : ∀ σ, via σ * rev σ = 1
  left : ∀ σ, rev σ * via σ = 1
  pv : ∀ σ, (via σ).IsUpperTriangular
  pr : ∀ σ, (rev σ).IsUpperTriangular
  major : ∀ σ i, atInfinity (via σ i i) ≤ logsize (heightRowGLG z) i
  correct : ∀ σ, via σ * face σ * raw = route n z σ

def ReferenceGLG.block (R : ReferenceGLG z n) (g : Gal(K/ℚ))
    (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4)) : BlockFormGLG z n where
  face σ := acted g⁻¹ ((R.bases hc).mat (g*σ))
  raw := acted g⁻¹ R.raw
  good := good_acted _ R.normalized _
  via σ := acted σ R.A⁻¹
  rev σ := acted σ R.A
  right σ := by rw [← acted_mul,Matrix.nonsing_inv_mul _ R.unit,acted_one]
  left σ := by rw [← acted_mul,Matrix.mul_nonsing_inv _ R.unit,acted_one]
  pv σ := acted_upper σ (upper_inverse R.upper R.unit)
  pr σ := acted_upper σ R.upper
  major := R.major
  correct σ := by
    have hh := congrArg (acted g⁻¹) (R.correct (g*σ) hc)
    rwa [acted_mul,acted_mul,acted_mul_action,acted_route,inv_mul_cancel_left] at hh

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}

lemma lens_zeroGLG : lens .square 0 = 1 := by
  have he : (baseLog : N 0 → ℝ) = 0 := funext base_zero
  rw [lens,rep_scalar,he,scale_zero,Matrix.one_mul]

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
def scalarBlockGLG (z : K) : BlockFormGLG z 0 where
  face _ := 1
  raw := 1
  good φ := by
    rw [lens_zeroGLG,Matrix.map_one _ (map_zero φ) (map_one φ),Matrix.mul_one]
    have h : Controls (1 : Matrix (N 0) (N 0) ℂ) 2 :=
      (Controls.orthogonal (by simp)).widen (by norm_num)
    exact ⟨by simp,h,by simpa using h⟩
  via _ := 1
  rev _ := 1
  right _ := Matrix.one_mul _
  left _ := Matrix.one_mul _
  pv _ := fun i j h => Matrix.one_apply_ne (ne_of_gt h)
  pr _ := fun i j h => Matrix.one_apply_ne (ne_of_gt h)
  major _ i := by simp [logsize_zero]
  correct _ := by simp [route,rep_scalar]

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGLG z (rank h))

def correctionGLG (hb : Rising b) (τ : Gal(K/ℚ)) : Passage K b b where
  via := blockDiagonal' (fun h => (B h).via τ)
  rev := blockDiagonal' (fun h => (B h).rev τ)
  right := by rw [← blockDiagonal'_mul]; simp only [BlockFormGLG.right]; exact blockDiagonal'_one
  left := by rw [← blockDiagonal'_mul]; simp only [BlockFormGLG.left]; exact blockDiagonal'_one
  support := block_rises hb _ (fun h => (B h).pv τ)
  reverse := block_rises hb _ (fun h => (B h).pr τ)

def rawFormGLG (C : RationalForms K J rank) := C * blockDiagonal' (fun h => (B h).raw)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGLG z (rank h))
lemma cut_boundGLG (D : BlockFormGLG z n) (g : N n → ℕ) (τ : Gal(K/ℚ)) (l : ℕ) :
    atInfinity (trim g l (D.via τ) (Equiv.refl _)).det ≤
      ∑ i, if l < g i then logsize (heightRowGLG z) i else 0 := by
  have ht : (trim g l (D.via τ) (Equiv.refl _)).IsUpperTriangular := by
    intro i j hij
    rw [trim_apply]
    split
    · exact D.pv τ hij
    exact Matrix.one_apply_ne (ne_of_gt hij)
  have hn : ∀ i, D.via τ i i ≠ 0 := by
    have hh := congrArg Matrix.det (D.right τ)
    rw [det_mul,det_one,det_of_isUpperTriangular (D.pv τ)] at hh
    exact fun i => prod_ne_zero_iff.mp (left_ne_zero_of_mul (ne_zero_of_eq_one hh)) i (mem_univ _)
  rw [det_of_isUpperTriangular ht,prod_log]
  · refine sum_le_sum fun i _ => ?_
    rw [trim_apply]
    split
    · exact D.major τ i
    simp
  intro i _
  rw [trim_apply]
  split
  · exact hn i
  simp

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGLG z (rank h))
def FacesAtGLG (τ : Gal(K/ℚ)) (L : Lift K b q) (C : RationalForms K J rank) :=
  ∀ i j, i.fst ≤ j.fst → (L.via * C) i j = blockDiagonal' (fun h => (B h).face τ) i j

lemma face_eqGLG (hb : Rising b) (L : Lift K b q) (ha : FacesAtGLG B τ L C)
    (i j : BlockIndex rank) (h : i.fst ≤ j.fst) :
    ((correctionGLG B hb τ).via * L.via * rawFormGLG B C) i j =
      blockDiagonal' (fun k => route (rank k) z τ) i j := by
  rw [rawFormGLG,← Matrix.mul_assoc,Matrix.mul_assoc (correctionGLG B hb τ).via L.via C]
  rw [show (correctionGLG B hb τ).via = blockDiagonal' (fun k => (B k).via τ) from rfl,
    sandwich _ _ ha i j h,← blockDiagonal'_mul,← blockDiagonal'_mul]
  simp only [BlockFormGLG.correct]

def chartGLG (hb : Rising b) (L : Lift K b q) (ha : FacesAtGLG B τ L C) :
    Tableau (rawFormGLG B C) z τ q b where
  toPassage := compose (correctionGLG B hb τ) L.toPassage
  block := by
    rintro ⟨a,i⟩ ⟨d,j⟩ h
    exact (face_eqGLG B hb L ha _ _ h.le).trans (blockDiagonal'_apply_ne _ _ _ h.ne)
  diag k i j := (face_eqGLG B hb L ha ⟨k,i⟩ ⟨k,j⟩ le_rfl).trans (blockDiagonal'_apply_eq _ _ _ _)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGLG z (rank h))
lemma correct_logGLG (hb : Rising b) (τ : Gal(K/ℚ)) (l : ℕ) :
    atInfinity (trim b l (correctionGLG B hb τ).via (Equiv.refl _)).det ≤
      ∑ i : BlockIndex rank, if l < b i then logsize (heightRowGLG z) i.snd else 0 := by
  let g := fun (h : H) (i : N (rank h)) => b ⟨h,i⟩
  let U := fun h => (B h).via τ
  let e := fun h => Equiv.refl (N (rank h))
  have hn := trim_ne (correctionGLG B hb τ) l (Equiv.refl _) (fun _ => rfl)
  have he : trim b l (correctionGLG B hb τ).via (Equiv.refl _) =
      blockDiagonal' (fun h => trim (g h) l (U h) (e h)) := block_trim (c:=g) U e l
  rw [he,block_prod] at hn ⊢
  rw [prod_log _ _ (prod_ne_zero_iff.mp hn),Fintype.sum_sigma]
  exact sum_le_sum fun h _ => cut_boundGLG (B h) (g h) τ l

lemma chart_logGLG (hb : Rising b) (L : Lift K b q) (ha : FacesAtGLG B τ L C)
    {l : ℕ} (d : Belt b l ≃ Belt q l) :
    atInfinity (cutMatrix (chartGLG B hb L ha).via d).det ≤
      ∑ i : BlockIndex rank, if l < b i then logsize (heightRowGLG z) i.snd else 0 := by
  let U := correctionGLG B hb τ
  let e := Equiv.refl (BlockIndex rank)
  have he : ∀ i, b i = b (e i) := fun i => rfl
  rw [cut_log _ (e.trans L.tag) L.aligned]
  change atInfinity (trim b l (U.via * L.via) (e.trans L.tag)).det ≤ _
  rw [trim_mul _ b _ _ _ _ _ he U.support,det_mul,det_submatrix_equiv_self,
      times_log (trim_ne U l e he) (trim_ne L.toPassage l _ L.aligned),L.clean,add_zero]
  exact correct_logGLG B hb τ l

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGLG z (rank h))

def regular_blocksGLG (φ : K →+* ℂ) :
    Graph.Regular ((blockDiagonal' (fun h => (B h).raw)).map φ * metric .square rank) 2 := by
  rw [blockDiagonal'_map _ _ (map_zero φ),metric,← blockDiagonal'_mul]
  let g := fun h => ((B h).good φ).asRegular
  exact {
    inv := blockDiagonal' (fun h => (g h).inv)
    left := by rw [← blockDiagonal'_mul]; simp only [fun h => (g h).left]; exact blockDiagonal'_one
    right := by rw [← blockDiagonal'_mul]; simp only [fun h => (g h).right]; exact blockDiagonal'_one
    ok := blocks_controls _ (fun h => (g h).ok)
    back := blocks_controls _ (fun h => (g h).back)
  }

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGLG z (rank h))
lemma stable_formGLG {D : ℝ} (hc : (Fintype.card (BlockIndex rank):ℝ) ≤ exp w)
    (hC : Hinge C D) : StableFrame (rawFormGLG B C) .square (D+2+w) := by
  intro φ
  rw [atField,rawFormGLG,mapped_mul,Matrix.mul_assoc]
  let x := hC.view φ
  let y := regular_blocksGLG B φ
  exact ⟨{
    inv := y.inv * x.inv
    left := by rw [← Matrix.mul_assoc,Matrix.mul_assoc y.inv,x.left,Matrix.mul_one,y.left]
    right := by rw [← Matrix.mul_assoc,Matrix.mul_assoc (C.map φ),y.right,Matrix.mul_one,x.right]
    ok := x.ok.mul y.ok hc
    back := (y.back.mul x.back hc).widen (by rw [add_comm (2:ℝ)])
  }⟩

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGLG z (rank h))
lemma chart_priceGLG (hb : Rising b) (L : Lift K b q) (ha : FacesAtGLG B τ L C)
    {size : Channel J rank → ℝ} {A : ℝ} (e : Enlargement (rawFormGLG B C) size A)
    (m : ℕ) (hq : ∀ j, q j ≤ m) :
    (chartGLG B hb L ha).price e m ≤
      ∑ i : BlockIndex rank, (b i:ℝ) * logsize (heightRowGLG z) i.snd := by
  apply (sum_le_sum (s:=range m) (fun l _ =>
    chart_logGLG B hb L ha ((chartGLG B hb L ha).prepared e |>.label l))).trans_eq
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h : b i ≤ m := (L.aligned i).trans_le (hq _)
  have he : (range m).filter (fun l => l < b i) = range (b i) := by
    ext l
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun a => a.trans_le h
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul]

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGLG z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGLG K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGLG E G rank)
omit [LinearOrder H] [Fintype H] in
lemma orders_risingGLG (u : α) (τ : Gal(K/ℚ)) : Rising (a.orders u τ) := by
  intro h i j hij
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

omit [LinearOrder H] in
lemma orders_logGLG (u : α) (τ : Gal(K/ℚ)) :
    ∑ i : BlockIndex rank, (a.orders u τ i:ℝ) * logsize (heightRowGLG E.z) i.snd =
      totalIndex rank * a.base u * heightRowGLG E.z +
      ∑ h, centralGLG G a h u τ * totalLog (rank h) := by
  rw [Fintype.sum_sigma,totalIndex,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  change ∑ i : N (rank h), ((a.offset h (a.residueGLG τ) u + i.val*a.base u : ℕ):ℝ)
    * logsize (heightRowGLG E.z) i = _
  simp only [Nat.cast_add,Nat.cast_mul]
  simp_rw [add_comm (a.offset h (a.residueGLG τ) u:ℝ),mul_comm _ (a.base u:ℝ)]
  simpa only [centralGLG,meanField,extraOrderGLG,mul_comm (a.base u:ℝ) (Sym.index (rank h))]
    using packet_logsize (rank h) (heightRowGLG E.z) (a.base u) (a.offset h (a.residueGLG τ) u)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGLG z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentGLG K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffGLG E G rank)
variable (F : ∀ h, BlockFormGLG E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAtGLG F τ (L u τ) C)
def assemblyGLG (ha : ∀ u τ, FacesAtGLG F τ (L u τ) C) : Delivery (rawFormGLG F C) E.z Y sym a.orders :=
  fun u τ => chartGLG F (orders_risingGLG a u τ) (L u τ) (ha u τ)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGLG z (rank h))
variable {α : Type}
def fullModelGLG (b : α → Gal(K/ℚ) → BlockIndex rank → ℕ) :
    Space K (α × Gal(K/ℚ)) (BlockIndex rank) where
  ord ω := b ω.1 ω.2
  face ω := blockDiagonal' (fun h => (B h).face ω.2)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGLG z (rank h))
variable {I' J' : Type}
variable {α S : Type} (χ : Gal(K/ℚ) → S)
    (R : ReferenceGLG z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
    (a d : α → ℕ) (o : I → Gal(K/ℚ) → S → α → ℕ)

def formsAtGLG (I : Type) (R : ReferenceGLG z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4)) :
    ∀ h : Parts K I, BlockFormGLG z (mixed n h)
  | .inl g => R.block g hc
  | .inr _ => scalarBlockGLG z

def mainFamilyGLG (R : ReferenceGLG z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
    (a d : α → ℕ) := (R.bases hc).live Prod.snd (progression n a d)

end OrderTriple.Exchange
end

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
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGLG z (rank h))
variable {I' J' : Type}
variable {α S : Type} (χ : Gal(K/ℚ) → S)
    (R : ReferenceGLG z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
    (a d : α → ℕ) (o : I → Gal(K/ℚ) → S → α → ℕ)
variable [LinearOrder (Parts K I)]
def togetherFinalGLG (R : ReferenceGLG z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
    (a d : α → ℕ) (o : I → Gal(K/ℚ) → S → α → ℕ) :
    Same (fullModelGLG (formsAtGLG I R hc) (prescribed χ a d o n))
      ((shiftedFamily (mainFamilyGLG R hc a d)).plus (finalRows χ o)) where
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
        simp [fullModelGLG,flattenMixed,shiftedFamily,Space.plus,Space.family]
        erw [blockDiagonal'_apply_eq]; rfl
      simp [fullModelGLG,flattenMixed,shiftedFamily,Space.plus,Space.family,blockDiagonal'_apply',h]
      erw [blockDiagonal'_apply_ne _ _ _ h]
    · simp [fullModelGLG,flattenMixed,Space.plus,blockDiagonal'_apply']
    · simp [fullModelGLG,flattenMixed,Space.plus,blockDiagonal'_apply']
    let : DecidableEq (Parts K I) := LinearOrder.toDecidableEq
    have hi : i = (0 : N 0) := @Subsingleton.elim (Fin 1) _ i _
    have hj : j = (0 : N 0) := @Subsingleton.elim (Fin 1) _ j _

    simp only [fullModelGLG,flattenMixed,Space.plus,finalRows,Space.family,Equiv.coe_fn_mk,
      fromBlocks_apply₂₂,decoded,Space.plain]
    by_cases h : b = b'
    · subst b'; rw [blockDiagonal'_apply_eq,show i = j from hi.trans hj.symm]; change (1 : Matrix (N 0) (N 0) K) j j = _; exact (Matrix.one_apply_eq _).trans (congrArg (fun A : Matrix (Σ _ : I, Gal(K/ℚ)) (Σ _ : I, Gal(K/ℚ)) K => A b b) (blockDiagonal'_one (m':=fun _ : I => Gal(K/ℚ))) |>.trans (Matrix.one_apply_eq _)).symm
    rw [blockDiagonal'_apply_ne _ _ _ (show (Sum.inr b : Parts K I) ≠ .inr b' by simp [h])]
    exact ((congrArg (fun A : Matrix (Σ _ : I, Gal(K/ℚ)) (Σ _ : I, Gal(K/ℚ)) K => A b b') (blockDiagonal'_one (m':=fun _ : I => Gal(K/ℚ)))).trans (Matrix.one_apply_ne h)).symm

end OrderTriple.Exchange
end
