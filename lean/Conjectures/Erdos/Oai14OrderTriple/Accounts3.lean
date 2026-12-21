import Conjectures.Erdos.Oai14OrderTriple.Accounts2
import Conjectures.Erdos.Oai14OrderTriple.Transfer2

/-
SPDX-License-Identifier: Apache-2.0
The total length cost of the monomial rows is paid at the block mean.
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
omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_length (h : H) :
    (∑ i : N (rank h), assigned G a.orders ⟨h,i⟩) =
      (rank h + 1:ℝ)*length (tile G a.origin) (central G a h) := by
  unfold assigned length
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  have he : (tile G a.origin u).len = G.step u := by rw [Press.tile,Arc.band_len]; rfl
  rw [he,mul_sum,mul_sum]
  exact sum_congr rfl fun σ _ => by rw [← mul_sum,central_one,mul_left_comm]

omit [LinearOrder H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_pay :
    intervalPay a =
      ∑ h, (rank h+1:ℝ) * (a.discount h * length (tile G a.origin) (central G a h)) := by
  rw [intervalPay,Fintype.sum_sigma]
  exact sum_congr rfl fun h _ => by dsimp only; rw [← mul_sum,central_length,mul_left_comm]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Exact matching of the total packet weight and total discount.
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
lemma row_volumes (hs : Function.Surjective a.residue) :
    (∑ j, mass (tile G a.origin) (packet (Y (sym j).val))) = fullRate a := by
  let f := tile G a.origin
  let y (j : J) := packet (Y (sym j).val)
  let m (h : H) : Profile K α := fun i σ => (rank h+1:ℝ) * central G a h i σ
  have he : (fun i σ => ∑ j, y j i σ) = fun i σ => ∑ h, m h i σ :=
    funext fun i => funext fun σ => trace_one G Y sym a D i σ
  change ∑ j, mass f (y j) = _
  rw [← mass_family,he,mass_family,fullRate,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [show mass f (m h) = _ from mass_times f (central G a h) (rank h+1:ℝ),
    central_mass G a hs]
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
  simp [N]

include D in
omit [IsTotallyComplex K] in
lemma match_rows (hs : Function.Surjective a.residue) (hem : ∀ k, Y 0 k = ∅) :
    Matches a Y sym := by
  rw [Matches,pure_volumes rank hem,volumes]
  simpa only [packet_mass] using! row_volumes G Y sym a D hs

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
A uniform quadratic allowance for the absolute finite flag weights.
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
def spanSize (rank : H → ℕ) := ∑ h, (rank h + 1:ℝ) * rank h

def exposure (E : Endowment K) :=
  (finrank ℚ K:ℝ) * ∑ v ∈ E.core, v.place.weight * (E.flag v).w

omit [LinearOrder H] in
lemma unsigned_bound (rank : H → ℕ) (A : Spectral.Flag) :
    unsigned rank A ≤ spanSize rank * A.w := by
  rw [unsigned,Fintype.sum_sigma,spanSize,sum_mul]
  refine sum_le_sum fun h _ => ?_
  have he (i : N (rank h)) : |flagWeight A i| ≤ (rank h:ℝ) * A.w := by
    rw [flagWeight,abs_mul,abs_of_nonneg A.w_nonneg]
    apply mul_le_mul_of_nonneg_right _ A.w_nonneg
    have hi : (i.val:ℝ) ≤ rank h := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    exact abs_le.mpr ⟨by linarith [(Nat.cast_nonneg (α:=ℝ) i.val)],by linarith⟩
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  simp [N,mul_assoc]

omit [IsGalois ℚ K] [IsTotallyComplex K] [LinearOrder H] in
lemma flags_bound (E : Endowment K) (rank : H → ℕ) (hq : E.core ⊆ places K Q) :
    localSum Q (flagError E rank) ≤ exposure E * spanSize rank := by
  have he (v : FinPlace K) : v.place.weight * flagError E rank v ≤
      (finrank ℚ K:ℝ) * (v.place.weight * (E.flag v).w) * spanSize rank := by
    have h := mul_le_mul_of_nonneg_left (unsigned_bound rank (E.flag v))
      (mul_nonneg v.place.weight_pos.le (Nat.cast_nonneg (finrank ℚ K)))
    unfold flagError
    linear_combination h
  rw [exposure,mul_sum,sum_mul]
  refine (sum_le_sum (s:=places K Q) fun v _ => he v).trans ?_
  apply le_of_eq
  symm
  apply sum_subset hq
  intro v _ hv
  have hz : (E.flag v).w = 0 := mul_eq_zero_of_left (E.core_includes v hv) _
  simp [hz]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
From adaptivity and surjectivity to a bound independent of the comparison prime set.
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
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
open OrderTriple.Mass
variable [Nonempty J] {w B Z : ℝ} {r : FinPlace K → ℝ}
omit [IsTotallyComplex K] [Nonempty J] in
include D in
lemma allowance_bound (hs : Function.Surjective a.residue) :
    ∀ᶠ Q in atTop, allowance a Q ≤ (∑ j, mass (tile G a.origin) (packet (Y (sym j).val))) +
      exposure E * spanSize rank := by
  filter_upwards [enough_primes E.finite] with Q hQ
  rw [Press.allowance,row_volumes G Y sym a D hs]
  exact add_le_add le_rfl (flags_bound Q E rank
    (fun v hv => hQ v (Set.Finite.mem_toFinset _ |>.mp hv)))

lemma tile_apart' (G : Mesh α) (z : ℝ) : Apart (Press.tile G z) := by
  intro i j t hi hj
  rcases lt_trichotomy i j with h|h|h
  · exact (hi.2.not_ge ((tile_le G z h).trans hj.1)).elim
  · exact h
  exact (hj.2.not_ge ((tile_le G z h).trans hi.1)).elim

end OrderTriple.Torus
end
