import Conjectures.Goldbach.FcxSquareSmall.Payments
import Conjectures.Erdos.Oai14OrderTriple.SpectralPrice2

/-
SPDX-License-Identifier: Apache-2.0
Translated profiles and the global comparison program.
Adapted for the interval [1,2) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include Normalized2, Accounts4, Translations.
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
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentIso K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffIso E G rank)
omit [LinearOrder H] [Fintype H] in
lemma orders_risingIso (u : α) (τ : Gal(K/ℚ)) : Rising (a.orders u τ) := by
  intro h i j hij
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

omit [LinearOrder H] in
lemma orders_logIso (u : α) (τ : Gal(K/ℚ)) :
    ∑ i : BlockIndex rank, (a.orders u τ i:ℝ) * logsize (heightRow E.z) i.snd =
      totalIndex rank * a.base u * heightRow E.z +
      ∑ h, centralIso G a h u τ * totalLog (rank h) := by
  rw [Fintype.sum_sigma,totalIndex,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  change ∑ i : N (rank h), ((a.offset h (a.residue τ) u + i.val*a.base u : ℕ):ℝ)
    * logsize (heightRow E.z) i = _
  simp only [Nat.cast_add,Nat.cast_mul]
  simp_rw [add_comm (a.offset h (a.residue τ) u:ℝ),mul_comm _ (a.base u:ℝ)]
  simpa only [centralIso,meanField,extraOrderIso,mul_comm (a.base u:ℝ) (Sym.index (rank h))]
    using packet_logsize (rank h) (heightRow E.z) (a.base u) (a.offset h (a.residue τ) u)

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
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentIso K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffIso E G rank)
variable (F : ∀ h, BlockForm E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAt F τ (L u τ) C)
def assemblyIso (ha : ∀ u τ, FacesAt F τ (L u τ) C) : Delivery (rawForm F C) E.z Y sym a.orders :=
  fun u τ => chart F (orders_risingIso a u τ) (L u τ) (ha u τ)

end OrderTriple.Exchange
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
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))

omit [LinearOrder H] [IsTotallyComplex K] in
lemma mean_accountIso (hs : Function.Surjective a.residue) :
    2 * (intervalPayIso a -
      localSum Q (fun v => means ((ground v).prism K) (U v) rank a.base (extraOrderIso a))) ≤
    (∑ h, (rank h + 1:ℝ) * blockCost (tile G a.origin) (augmented U ground hζ Q) (centralIso G a h))
      - duty (ground (K:=K)) Q *
        ∑ h, (rank h+1:ℝ) * inner (tile G a.origin) (centralIso G a h) (centralIso G a h) := by
  rw [central_payIso]
  simp only [means,local_sum,local_mul,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun h _ => ?_
  have hb := basic_le U ground hζ Q (centralIso G a h)
  rw [basic,joint,debt_spectrum,central_massIso G a hs] at hb
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [mul_div_cancel_left₀ _ hn,div_mul_eq_mul_div,← mul_assoc,mul_right_comm _ (finrank ℚ K:ℝ),
    mul_div_cancel_right₀ _ hn] at hb
  unfold blockCost
  change 2 * (_ - (rank h + 1:ℝ) * localSum Q (fun v =>
    Graph.spectrum (U v) ((ground v).prism K) (centralIso G a h))) ≤ _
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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffIso E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
omit [LinearOrder H] [DecidableEq J] in
include hζ in
lemma decomposeIso (he : DepictsIso (tile G a.origin) a.base E.cover) :
    2 * (Press.creditIso a Y sym - Press.residueIso a Y sym U Q) =
      2 * netInput G a.origin Q U Y sym rank +
      2 * (intervalPayIso a - localSum Q
        (fun v => means ((ground v).prism K) (U v) rank a.base (extraOrderIso a))) -
      duty (ground (K:=K)) Q *
        (totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base)) := by
  have hb : localSum Q (fun v => totalIndex rank * (finrank ℚ K *
        (Energy.contactIso E.cover v.resPrime/2) + residualBase (U v) (ground v) a.base)) * 2 =
      duty (ground (K:=K)) Q *
        (totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base)) := by
    rw [localSum,duty,sum_mul,sum_mul]
    exact sum_congr rfl fun v _ => by rw [base_debitIso (hζ:=hζ) _ _ he]; ring
  unfold Press.creditIso Press.residueIso netInput
  simp only [residualAtIso,local_add,local_sub]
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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffIso E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
include D in
theorem balance_creditIso (he : DepictsIso (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residue) (hem : ∀ k, Y 0 k = ∅) :
    ∀ᶠ Q in atTop, 2 * (Press.creditIso a Y sym - Press.residueIso a Y sym U Q) ≤
      totalCost (tile G a.origin) (augmented U ground hζ Q)
        (fun j => Y (sym j).val) rank (centralIso G a) := by
  filter_upwards [duty_lower (ground (K:=K))] with Q hQ
  rw [decomposeIso G Q Y sym hζ a U he,totalCost]
  have hp := whole_input G a.origin Q U Y sym hζ rank hem hQ
  rw [row_squaresIso G Y sym a D] at hp
  have hm := mean_accountIso G Q hζ a U hs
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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffIso E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma includes_eventuallyIso (E : EndowmentIso K) :
    ∀ᶠ Q in atTop, E.includes (places K Q) := by
  filter_upwards [enough_primes E.finite] with Q hQ v hv
  exact of_not_not fun h => hv (hQ v h)

include D in
omit [IsTotallyComplex K] in
lemma open_sessionIso (hs : Function.Surjective a.residue) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val)) : ∀ᶠ Q in atTop, SessionIso a Y sym Q := by
  filter_upwards [prime_product,includes_eventuallyIso E] with Q hQ hi
  refine ⟨match_rowsIso G Y sym a D hs hem,?_,hi,hem,hQ⟩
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
    {E : EndowmentIso K} {A₁ : TariffIso E G rank} 
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffIso E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
open OrderTriple.Mass
variable [Nonempty J] {w B Z : ℝ} {r : FinPlace K → ℝ}
def roomIso (E : EndowmentIso K) (f : α → Band) (X : J → Pattern T K α) (rank : H → ℕ) :=
  (∑ j, mass f (packet (X j))) + exposureIso E * spanSize rank

include D in
theorem compare_allIso (he : DepictsIso (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residue) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val))
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .hex Z) (hg : 0 ≤ w) (hz : 0 ≤ Z)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
    (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D e G a.origin ≤ quotaIso a + B) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressureIso E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q)
        (fun j => Y (sym j).val) rank (centralIso G a) +
      2 * (B + (Z+w+1+w) * roomIso E (tile G a.origin) (fun j => Y (sym j).val) rank) := by
  obtain ⟨V,hV⟩ := witnessesIso (A₁:=a) hpay he
  refine ⟨V,?_⟩
  have ht := metric_transferIso D hV (open_sessionIso G Y sym a D hs hem hb) hc hF hg
    (depicts_massIso he (tile_apart' G a.origin)) hpay hfin hp
  filter_upwards [ht,balance_creditIso G Y sym hζ a D V he hs hem,
    allowance_boundIso G Y sym a D hs] with Q ht' hu ha
  unfold roomIso
  have h₁ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ Z+w+1+w)
  linear_combination 2 * ht' + hu + 2 * h₁

end OrderTriple.Torus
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
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentIso K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffIso E G rank)
variable [IsGalois ℚ K]
omit [LinearOrder H] in
lemma log_quotaIso (he : DepictsIso (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residue) :
    widthSum (tile G a.origin)
      (fun u τ => ∑ i : BlockIndex rank, (a.orders u τ i:ℝ)*logsize (heightRow E.z) i.snd) =
      quotaIso a := by
  simp only [widthSum,orders_logIso,sum_add_distrib,mul_add,Press.quotaIso,add_comm (tracePriceIso a)]
  congr 1
  · have ht := depicts_massIso he (tile_apart' G a.origin)
    rw [← ht,mainSize,weightR,Layers.R,sum_mul, mul_sum]
    simp only [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
    exact sum_congr rfl fun _ _ => by ring
  have hh (u : α) :
      ∑ τ, ∑ h, centralIso G a h u τ * totalLog (rank h) =
        ∑ h, (∑ τ, centralIso G a h u τ) * totalLog (rank h) := by
    rw [sum_comm]
    simp only [sum_mul]
  simp only [hh,mul_sum,← mul_assoc]
  rw [sum_comm,tracePriceIso,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_mul,← mul_assoc,← central_massIso G a hs h]
  simp only [Torus.mass,mul_sum]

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
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentIso K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffIso E G rank)
variable (F : ∀ h, BlockForm E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAt F τ (L u τ) C)
variable [IsGalois ℚ K]
lemma assembly_priceIso (he : DepictsIso (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residue)
    {size : Channel J rank → ℝ} {A : ℝ} (e : Enlargement (rawForm F C) size A) :
    totalPrice (assemblyIso Y sym a F L ha) e G a.origin ≤ Press.quotaIso a := by
  rw [← log_quotaIso a he hs]
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun τ _ => ?_) (Band.width_pos _).le
  exact chart_price F (orders_risingIso a u τ) (L u τ) (ha u τ) e _ (fun _ => layers_le)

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
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentIso K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffIso E G rank)
variable (F : ∀ h, BlockForm E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAt F τ (L u τ) C)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [Nonempty α]
    {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    {D : ℝ} {r : FinPlace K → ℝ}
include ha in
lemma use_chartIso (he : DepictsIso (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residue) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val))
    (hc : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (hC : Hinge C D)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressureIso E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q)
        (fun j => Y (sym j).val) rank (centralIso G a) +
      (8*D+10) * roomIso E (tile G a.origin) (fun j => Y (sym j).val) rank := by
  have heq := Fintype.card_congr (L (Classical.arbitrary α) 1).tag
  have hbc : (Fintype.card (BlockIndex rank):ℝ) ≤ exp D := heq.symm ▸ hc
  have hcc : (Fintype.card (Channel J rank):ℝ) ≤ exp (D+1) := by
    rw [Fintype.card_sum,heq,Nat.cast_add,exp_add]
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (exp_pos D).le
    linarith
  obtain ⟨V,hV⟩ := compare_allIso G Y sym hζ a (assemblyIso Y sym a F L ha) he hs hem hb hcc
    (stable_form F hbc hC) (by positivity) (by positivity) hpay hfin
    (B:=0) (fun e => by rw [add_zero]; exact assembly_priceIso Y sym a F L ha he hs e)
  refine ⟨V,?_⟩
  filter_upwards [hV] with Q hh using hh.trans_eq (by ring)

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
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentIso K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffIso E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [Nonempty α]
    {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    {D : ℝ} {r : FinPlace K → ℝ} {s : H → ℤ}
    (F : ∀ h, BlockForm E.z (rank h)) (X : J → Pattern T K α)
lemma use_stepIso (he : DepictsIso (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residue) (hb : BalancedRows X)
    (hc : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (S : Step (fromPatterns X) (fullModel F a.orders) (gradeBy rank s) D)
    (hord : Monotone s)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressureIso E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q) X rank (centralIso G a) +
      (8*D+10) * roomIso E (tile G a.origin) X rank := by
  have hp : fromPatterns X = Space.plain K
      (fun ω : α × Gal(K/ℚ) => Graph.counts (catalogue X) identifier ω.1 ω.2) :=
    congrArg (Space.plain K) (funext fun ω => funext fun i => (tally_counts X ω i).symm)
  rw [hp] at S
  let L := fun u τ => S.link (u,τ)
  have ha : ∀ u τ, FacesAt F τ (L u τ) S.coord := by
    intro u τ i j hij
    have h := S.lead (u,τ) i j (hord hij)
    simp only [Space.plain,Matrix.mul_one] at h
    exact h
  have hh : (fun j : J => catalogue X (identifier j).val) = X := funext (catalogue_get X)
  have h := use_chartIso (catalogue X) identifier a F L ha hζ he hs (fun _ => rfl)
    (by rw [hh]; exact hb) hc hd S.tame hpay hfin
  rwa [hh] at h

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
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentIso K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffIso E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsIso (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
def takeTariffIso (hζ : IsPrimitiveRoot ζ M) (n : ℕ) (he : DepictsIso (tile G u) v E.cover)
    (d : α → ℕ) (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) :
    TariffIso E G (mixed n : Parts K I → ℕ) where
  origin := u
  base := v
  enough := (depicts_massIso he (tile_apart' G u)).ge
  m := M
  nz := inferInstance
  residue := project hζ
  lawIso := Quadratic.frob_residues hζ
  offset j q := extras d o j q⁻¹

omit [Fintype I] [DecidableEq I] in
lemma tariff_ordersIso (n : ℕ) :
    (takeTariffIso hζ n he d o).orders = prescribed (Torus.shade hζ) v d o n := by
  ext a σ i
  rfl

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
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentIso K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffIso E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsIso (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] [Nonempty J] [Nonempty α]
   {D : ℝ} {r : FinPlace K → ℝ}
   (R : Reference E.z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
   (X : J → Pattern T K α)
lemma use_mixedIso (hb : BalancedRows X) (hx : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (S : Step (fromPatterns X) ((shiftedFamily (mainFamily R hc v d)).plus
        (finalRows (Torus.shade hζ) o)) (label _ (whole st)) D)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G u),
    ∀ᶠ Q in atTop, 2 * mainSize K (mixed n : Parts K I → ℕ) * pressureIso E r ≤
      totalCost (tile G u) (augmented V ground hζ Q) X (mixed n)
        (centralIso G (takeTariffIso hζ n he d o)) +
      (8*D+10) * roomIso E (tile G u) X (mixed n : Parts K I → ℕ) := by
  let s : Parts K I → ℤ := collapse (whole st)
  obtain ⟨ord,ho⟩ := order_refines s
  let _ : DecidableEq (Parts K I) := ord.toDecidableEq
  let B := formsAt I R hc
  let a := takeTariffIso hζ n he d o
  let U : Step (fromPatterns X) (fullModel B a.orders) (gradeBy _ s) D := by
    rw [show a.orders = _ from tariff_ordersIso hζ he o n]
    apply S.pull (Same.refl _) (togetherFinal (Torus.shade hζ) R hc v d o)
    intro i j hij
    change label _ (whole st) (flattenMixed n i) ≤ label _ (whole st) (flattenMixed n j)
    rw [collapse_order,collapse_order]
    exact hij
  exact use_stepIso a hζ B X he (project_onto hζ) hb hx hd U ho hpay hfin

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
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentIso K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffIso E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsIso (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
omit [DecidableEq I] in
lemma active_costIso (n : ℕ) (W : Profile K α → Profile K α → ℝ) :
    (∑ j : Parts K I, (mixed n j+1:ℝ)*blockCost (tile G u) W
        (centralIso G (takeTariffIso hζ n he d o) j)) =
      Fintype.card Gal(K/ℚ) * ((n+1:ℝ) * blockCost (tile G u) W (midpoint n v d)) +
      ∑ i, residualCost (tile G u) hζ W (o i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  · rw [← nsmul_eq_mul,← card_univ,← sum_const]
    exact sum_congr rfl fun _ _ => rfl
  refine sum_congr rfl fun i _ => sum_congr rfl fun g _ => ?_
  have h : centralIso G (takeTariffIso hζ n he d o) (.inr ⟨i,g⟩) =
      terminalProfile hζ (o i) g := by
    funext a τ
    change (↑(0:ℕ):ℝ)/2 * v a + _ = _
    rw [Nat.cast_zero,zero_div,zero_mul,zero_add]
    rfl
  rw [h,show mixed n (Sum.inr (⟨i,g⟩ : Σ _ : I, Gal(K/ℚ)) : Parts K I) = 0 from rfl]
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
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentIso K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffIso E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsIso (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] {f : α → Band} {B H₀ p c D : ℝ}
variable {ι₀ ρ : (α × Gal(K/ℚ) → ℕ) → ℝ → Prop} 
    (P : Deck ι₀) (R₀ : Deck ρ) (X : P.I → Pattern T K α)
    (L : ∀ i, Terminal (Torus.shade hζ) (R₀.ord i) H₀)
    (hx : ∀ i, feasibleInput f hζ B (P.fee i) (X i))
    (hl : ∀ i, feasibleOutput f hζ (R₀.fee i) (L i).value)
omit [LinearOrder α] [IsTotallyComplex K] in
include hx in
omit [DecidableEq I] in
lemma room_boundIso (E : EndowmentIso K) (n : ℕ) (hB : 0 ≤ B) (hp : P.count ≤ p) :
    roomIso E f (inputsOf P X) (mixed n : Parts K I → ℕ) ≤
      Fintype.card Gal(K/ℚ)*(p*B+exposureIso E*((n+1:ℝ)*n)) := by
  rw [Torus.roomIso,scaled_span,mul_add,mul_left_comm (Fintype.card Gal(K/ℚ):ℝ) (exposureIso E)]
  apply add_le_add_left
  apply (sum_le_sum (g:=fun _ => B) fun j _ => (hx j.fst).1 j.snd).trans
  rw [sum_const,card_univ,nsmul_eq_mul,card_copies,mul_assoc]
  gcongr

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
  {C : RationalForms K J rank} (B : ∀ h, BlockForm z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentIso K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffIso E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] 
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsIso (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] {f : α → Band} {B H₀ p c D : ℝ}
variable [Nonempty α] 
   {r : FinPlace K → ℝ} {g₀ : ℝ}
   (R : Reference E.z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
   (A : Program (onMenu (tile G u) hζ T B) (mayExit (tile G u) hζ H₀)
     (empty K (α × Gal(K/ℚ))) (mainFamily R hc v d) p c D)
include A he in
lemma price_programIso (hg : 0 ≤ g₀) (hw : (Fintype.card Gal(K/ℚ):ℝ) ≤ exp g₀)
    (hB : 0 ≤ B) (hH : 0 ≤ H₀)
    (hpay : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G u),
    ∀ᶠ Q in atTop, 2 * (finrank ℚ K * Sym.index n) * pressureIso E r ≤
      c + (n+1:ℝ)*blockCost (tile G u) (augmented V ground hζ Q) (midpoint n v d) +
      (8*(D+H₀+(D+g₀))+10) * (p*B+exposureIso E*((n+1:ℝ)*n)) := by
  choose X hX hx using A.P.valid
  choose L hl using A.R.valid
  let _ : Nonempty (Copies A.P) := A.hasPackets
  let o' := fun i => (L i).value
  let t' := fine A.stamp (fun i => (L i).stamp)
  let Y := inputsOf A.P X
  let U : Step (fromPatterns Y) ((shiftedFamily (mainFamily R hc v d)).plus
      (finalRows (Torus.shade hζ) o')) (label _ (whole t')) (D+H₀+(D+g₀)) :=
    (A.finished L hH hw).pull (matchInputs A.P X hX) (Same.refl _) (fun _ _ h => h)
  have hd : 0 ≤ D := zero_le_one.trans A.pos
  have hu := (A.inputBound hw).trans (exp_le_exp.mpr (by linarith : D+g₀ ≤ D+H₀+(D+g₀)))
  obtain ⟨V,hV⟩ := use_mixedIso hζ he o' t' R hc Y (input_balanced _ _) hu
    (by positivity) U hpay hfin
  refine ⟨V,?_⟩
  filter_upwards [hV,all_packets hζ A.P X hx V,all_outputs hζ A.R L hl V] with Q h₁ h₂ h₃
  rw [scaled_size,totalCost,active_costIso] at h₁
  exact cancel_copies h₁ h₂ h₃ A.cost
    (room_boundIso (I:=A.R.I) hζ A.P X hx E n hB A.amount)
    (by positivity) (by positivity)

end OrderTriple.Exchange
end

