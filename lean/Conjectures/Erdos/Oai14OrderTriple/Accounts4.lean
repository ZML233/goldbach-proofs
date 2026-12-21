import Conjectures.Erdos.Oai14OrderTriple.Accounts3
import Conjectures.Erdos.Oai14OrderTriple.Transfer

/-
SPDX-License-Identifier: Apache-2.0
The mean part of the account for all blocks.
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
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))

def blockCost (f : α → Band) (W : Profile K α → Profile K α → ℝ) (m : Profile K α) :=
  W m m - realForm f m m

omit [LinearOrder H] [IsTotallyComplex K] in
lemma mean_account (hs : Function.Surjective a.residue) :
    2 * (intervalPay a -
      localSum Q (fun v => means ((ground v).prism K) (U v) rank a.base (extraOrder a))) ≤
    (∑ h, (rank h + 1:ℝ) * blockCost (tile G a.origin) (augmented U ground hζ Q) (central G a h))
      - duty (ground (K:=K)) Q *
        ∑ h, (rank h+1:ℝ) * inner (tile G a.origin) (central G a h) (central G a h) := by
  rw [central_pay]
  simp only [means,local_sum,local_mul,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun h _ => ?_
  have hb := basic_le U ground hζ Q (central G a h)
  rw [basic,joint,debt_spectrum,central_mass G a hs] at hb
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [mul_div_cancel_left₀ _ hn,div_mul_eq_mul_div,← mul_assoc,mul_right_comm _ (finrank ℚ K:ℝ),
    mul_div_cancel_right₀ _ hn] at hb
  unfold blockCost
  change 2 * (_ - (rank h + 1:ℝ) * localSum Q (fun v =>
    Graph.spectrum (U v) ((ground v).prism K) (central G a h))) ≤ _
  linear_combination (rank h + 1:ℝ) * hb

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Reduction of the global credit to packet and block terms.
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
omit [LinearOrder H] [DecidableEq J] in
include hζ in
lemma decompose (he : Depicts (tile G a.origin) a.base E.cover) :
    2 * (Press.credit a Y sym - Press.residue a Y sym U Q) =
      2 * netInput G a.origin Q U Y sym rank +
      2 * (intervalPay a - localSum Q
        (fun v => means ((ground v).prism K) (U v) rank a.base (extraOrder a))) -
      duty (ground (K:=K)) Q *
        (totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base)) := by
  have hb : localSum Q (fun v => totalIndex rank * (finrank ℚ K *
        (Energy.contact E.cover v.resPrime/2) + residualBase (U v) (ground v) a.base)) * 2 =
      duty (ground (K:=K)) Q *
        (totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base)) := by
    rw [localSum,duty,sum_mul,sum_mul]
    exact sum_congr rfl fun v _ => by rw [base_debit (hζ:=hζ) _ _ he]; ring
  unfold Press.credit Press.residue netInput
  simp only [residualAt,local_add,local_sub]
  rw [← hb]
  ring

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
Exact cancellation of all degree-weighted discriminant terms.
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
def totalCost (f : α → Band) (W : Profile K α → Profile K α → ℝ)
    (X : J → Pattern T K α) (n : H → ℕ) (m : H → Profile K α) :=
  (∑ j, packetCost f W (X j)) + ∑ h, (n h+1:ℝ) * blockCost f W (m h)

include D in
theorem balance_credit (he : Depicts (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residue) (hem : ∀ k, Y 0 k = ∅) :
    ∀ᶠ Q in atTop, 2 * (Press.credit a Y sym - Press.residue a Y sym U Q) ≤
      totalCost (tile G a.origin) (augmented U ground hζ Q)
        (fun j => Y (sym j).val) rank (central G a) := by
  filter_upwards [duty_lower (ground (K:=K))] with Q hQ
  rw [decompose G Q Y sym hζ a U he,totalCost]
  have hp := whole_input G a.origin Q U Y sym hζ rank hem hQ
  rw [row_squares G Y sym a D] at hp
  have hm := mean_account G Q hζ a U hs
  linear_combination hp + hm

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
The global comparison hypotheses for every sufficiently large prime set.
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
lemma prime_product : ∀ᶠ Q in atTop, 1 < productPrimes Q := by
  filter_upwards [eventually_ge_atTop ({Energy.p₂} : Finset Nat.Primes)] with Q hQ
  have h : 0 < ∏ p ∈ Q.erase Energy.p₂, p.val := prod_pos fun p _ => p.prop.pos
  rw [productPrimes,← mul_prod_erase _ _ (hQ (mem_singleton_self _))]
  exact Energy.p₂.prop.one_lt.trans_le (Nat.le_mul_of_pos_right _ h)

omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma includes_eventually (E : Endowment K) :
    ∀ᶠ Q in atTop, E.includes (places K Q) := by
  filter_upwards [enough_primes E.finite] with Q hQ v hv
  exact of_not_not fun h => hv (hQ v h)

include D in
omit [IsTotallyComplex K] in
lemma open_session (hs : Function.Surjective a.residue) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val)) : ∀ᶠ Q in atTop, Session a Y sym Q := by
  filter_upwards [prime_product,includes_eventually E] with Q hQ hi
  refine ⟨match_rows G Y sym a D hs hem,?_,hi,hem,hQ⟩
  intro l τ f
  simp only [Graph.symbols,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fin.val_zero]
  rw [show (∑ j, ∑ i ∈ row (Y (sym j).val) l τ, f i) = _ from hb l τ f]
  simp [row,hem]

end OrderTriple.Torus
end

/-
SPDX-License-Identifier: Apache-2.0
A presentation inequality with no comparison-prime-dependent metric remainder.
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
def room (E : Endowment K) (f : α → Band) (X : J → Pattern T K α) (rank : H → ℕ) :=
  (∑ j, mass f (packet (X j))) + exposure E * spanSize rank

include D in
theorem compare_all (he : Depicts (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residue) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val))
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .hex Z) (hg : 0 ≤ w) (hz : 0 ≤ Z)
    (hpay : ∀ v, Accept E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
    (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D e G a.origin ≤ quota a + B) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressure E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q)
        (fun j => Y (sym j).val) rank (central G a) +
      2 * (B + (Z+w+1+w) * room E (tile G a.origin) (fun j => Y (sym j).val) rank) := by
  obtain ⟨V,hV⟩ := witnesses (A₁:=a) hpay he
  refine ⟨V,?_⟩
  have ht := metric_transfer D hV (open_session G Y sym a D hs hem hb) hc hF hg
    (depicts_mass he (tile_apart' G a.origin)) hpay hfin hp
  filter_upwards [ht,balance_credit G Y sym hζ a D V he hs hem,
    allowance_bound G Y sym a D hs] with Q ht' hu ha
  unfold room
  have h₁ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ Z+w+1+w)
  linear_combination 2 * ht' + hu + 2 * h₁

end OrderTriple.Torus
end
