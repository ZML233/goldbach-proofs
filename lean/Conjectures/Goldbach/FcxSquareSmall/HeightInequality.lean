import Conjectures.Goldbach.FcxSquareSmall.Spectrum
import Conjectures.Goldbach.FcxSquareSmall.Program
import Conjectures.Goldbach.FcxSquareSmall.Comparison

/-
SPDX-License-Identifier: Apache-2.0
Apply the graph estimates and complete the isolated comparison.
Adapted for the interval [1,2) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include ClosePrime, SpectralPrice2.
-/

noncomputable section
namespace OrderTriple.Completion
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open Energy Column Mass
open scoped Classical BigOperators
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {k : CoverIso} {ε : ℝ}
open OrderTriple.Graph OrderTriple.Press

def GoalIso (k : CoverIso) (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ∀ E : EndowmentIso K, E.cover = k → ∀ r : FinPlace K → ℝ,
    (∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v)) → r.HasFiniteSupport →
    2 * pressureIso E r ≤ archIso E.cover + ε

lemma neededIso (h : GoalIso k K ε) (he : 0 < ε) : NeededIso k K ε := by
  intro y h₀ hir hq f w r T hw hr hv hb
  let E : EndowmentIso K := ⟨k,y,h₀,hir,hq,f,w,fun v => (hv v).1,hw,hb⟩
  have hh := h E rfl r hv (eventually_cofinite.mp hr.eventually)
  change 2 * (wsum r - RIso k * (ht .hex y / 2)) ≤ archIso k + ε at hh
  linarith only [hr.eq,he,hh]

end OrderTriple.Completion
end
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : CoverIso)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentIso K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
def pricedIso (E : EndowmentIso K) (r : FinPlace K → ℝ)
    (B Z l d₀ j : ℕ) (w : ℝ) (s : Rates) :=
  let e := Fintype.card Gal(K/ℚ)
  e * Sym.index (2*l) * (2*pressureIso E r - archIso E.cover) ≤
    costMain e l d₀ (traceLimit B) (reflectedIso E.cover) (s.costQuota j) +
      matrixError B Z e l j w (s.packetQuota j) (exposureIso E)

include hb hB hn in
lemma realized_priceIso [NeZero N] (hz : 8*l ≤ s.Z) (hj : j*d₀ = l)
    (hc : (Fintype.card (MonoIdx l):ℝ) ≤ exp (w-4)) (hc' : Capacity (MonoIdx l) s w)
    (hp : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport) :
    pricedIso E r B Z l d₀ j w s := by
  let a := targetRecipeIso E.cover hB hz
  let R := chooseRef E.z (2*l)
  obtain ⟨A⟩ := run_districts a hb (R.bases hc) hc' hj
  have he : DepictsIso (tile (grid N) 0) (a.orders N) E.cover :=
    depicts_shapeIso E.cover (hB.trans hn)
  obtain ⟨V,hV⟩ := price_programIso (G:=grid N) (u:=0) (E:=E) (T:=T.tree)
    (B:=leafBudget K T.tree) (H₀:=sortSize K) (d:=a.shifts N)
    hζ he R hc A (by positivity) (cast_le_exp (Fintype.card Gal(K/ℚ)))
    (by unfold leafBudget; positivity) (by unfold sortSize; positivity) hp hf
  obtain ⟨Q,hQ,hcQ⟩ := (hV.and (center_costIso hζ E.cover hB hz hn V)).exists
  have hs : solo (a.coeff N) = diagonalIso E.cover := solo_valueIso E.cover (hB.trans hn)
  have hd : duet (a.coeff N) = reflectedIso E.cover := duet_valueIso E.cover (hB.trans hn)
  have he' : Exchange.midpoint (K:=K) (2*l) (a.orders N) (a.shifts N) =
      centerOrder K (targetRecipeIso E.cover hB hz) N := rfl
  unfold units at hcQ
  rw [int_degree,he',hcQ,hs,hd,← count_rows,leaf_price] at hQ
  exact simplify_price rfl (diagonal_subIso E.cover) hQ

end OrderTriple.Realization
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : CoverIso)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentIso K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)
include hp hf hB
lemma dyadic_priceIso {h : ℕ} (hz : 8*l ≤ 2^h-1) (hl : 1 ≤ l) (hj : j*d₀ = l)
    (hw : wide M B) (h₀ : 0 ≤ C) (hr : 2*(2^h-1) ≤ k*H)
    (hd : Module.finrank ℚ K ≤ d*M) (hC : CoreBound hζ B C)
    (hc : (Fintype.card (MonoIdx l):ℝ) ≤ exp (w-4))
    (hc' : Capacity (MonoIdx l) (charges hw h₀ d hr) w) :
    pricedIso E r B (2^h-1) l d₀ j w (charges hw h₀ d hr) := by
  let _ : NeZero (2^h-1) := ⟨by omega⟩
  obtain ⟨L⟩ := leaf_map (Portions B (2^h-1)) h
  obtain ⟨n,hb,hn⟩ := ((all_banks hζ hw L h₀ hr hd hC).and (eventually_ge_atTop B)).exists
  let _ : NeZero n := ⟨by omega⟩
  exact realized_priceIso hζ hB hn hb hz hj hc hc' hp hf

end OrderTriple.Realization
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : CoverIso)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentIso K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)
include hζ hp hf hB
lemma field_estimateIso (hw : wide M B) (hd : Module.finrank ℚ K ≤ d*M)
    (hδ : 0 < δ) (hz : 4*traceLimit B ≤ δ)
    (hj : 1 ≤ j) (hβ : 2 * |reflectedIso E.cover| ≤ δ*j)
    (ht : leakage B d M ≤ tolerance δ j) :
    2*pressureIso E r ≤ archIso E.cover + 8*δ := by
  obtain ⟨C,h₀,hC⟩ := core_quadratic hζ B
  have hη := tolerance_pos hδ j
  obtain ⟨k,hk,hK⟩ := choose_depth C hη
  obtain ⟨U,hU⟩ := exists_tall hj k
  let e := Fintype.card Gal(K/ℚ)
  have he : 1 ≤ e := Fintype.card_pos
  let D := matrixFactor e j (4+U) * loadScale B e k j (exposureIso E)
  obtain ⟨a,h,H,ha,hl,hL,hL',hr,hr',hc,hD⟩ := choose_sizes hδ hη hk hj C D
  let s := charges hw h₀ d hr
  have hq : Quiet s (tolerance δ j) :=
    charges_quiet hw h₀ hr ht hη hk hK hc (by omega) hr'
  obtain ⟨hw₁,hw₂⟩ := hU.sufficient ha (show s.k = k from rfl)
  have hP := dyadic_priceIso hζ hB hp hf hL hl rfl hw h₀ hr hd hC hw₁ hw₂
  have hR := small_matrix hδ he ha hU rfl hL' (show s.k = k from rfl) hD
  exact four_errors hδ he hl rfl hz hβ (quota_bound hq hδ hL') hR hP

end OrderTriple.Realization
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : CoverIso)
    (hB : 4 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentIso K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, AcceptIso E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)
lemma clips_existIso (c : CoverIso) (hδ : 0 < δ) :
    ∃ j : ℕ, 1 ≤ j ∧ 2 * |reflectedIso c| ≤ δ*j := by
  obtain ⟨j,hj⟩ := exists_nat_ge (2 * |reflectedIso c| / δ)
  exact ⟨j+1,Nat.succ_pos _,(div_le_iff₀' hδ).mp (hj.trans (by simp))⟩

theorem suffices_boundIso (c : CoverIso) : Completion.SufficesIso c := by
  intro ε hε d
  let δ := ε/8
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨B,hB,hz⟩ := cutoff_exists hδ
  obtain ⟨j,hj,hβ⟩ := clips_existIso c hδ
  obtain ⟨M,hp,hw,ht⟩ := prime_choice B d (tolerance_pos hδ j)
  refine ⟨M,hp,?_⟩
  let _ : Fact M.Prime := ⟨hp⟩
  let _ : NeZero B := ⟨by omega⟩
  intro K _ _ _ _ ζ hζ hd
  refine Completion.neededIso ?_ hε
  intro E hc r ha hf
  rw [← hc] at hβ
  have h := field_estimateIso hζ hB ha hf hw hd hδ hz hj hβ ht
  exact h.trans_eq (by unfold δ; ring)

end OrderTriple.Realization
end
