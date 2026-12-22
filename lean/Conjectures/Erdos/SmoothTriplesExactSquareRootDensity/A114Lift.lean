import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A095Lift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A097MarkedGraph
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A104Bipartition
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A105Subdirect

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Lift.Coordinates
/-! # Polynomial lifting in a fixed number of horizontal coordinates -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

open ArrayChowla.PrimeTwist.Spectrum

variable {ι α : Type*} {d b : ℕ} {Q h T : ℝ}

def intPoly (d : ℕ) (a : ℕ → ℤ) : ℤ[X] := ∑ i ∈ range (d+1), mono i (a i)

theorem intPoly_degree (d : ℕ) (a : ℕ → ℤ) : (intPoly d a).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (mono_degree i (a i)).trans (Nat.le_of_lt_succ (mem_range.mp hi))

theorem intPoly_cast (d : ℕ) (a : ℕ → ℤ) :
    integerPart (intPoly d a) = series d (fun i => (a i:ℝ)) := by
  rw [integerPart,intPoly,← coe_mapRingHom,map_sum]
  simp [coe_mapRingHom,series,mono]

theorem intPoly_eval (d : ℕ) (a : ℕ → ℤ) (t : ℝ) :
    (integerPart (intPoly d a)).eval t = rightEval d a t := by
  rw [intPoly_cast,series_eval]
  rfl

theorem rightEval_of_coeff {p : ℤ[X]} (hp : p.natDegree ≤ d) (t : ℝ) :
    rightEval d p.coeff t = (integerPart p).eval t := by
  have h : (integerPart p).natDegree ≤ d := natDegree_map_le.trans hp
  have hc : (integerPart p).coeff = fun i => (p.coeff i:ℝ) := by
    ext i
    simp [integerPart]
  rw [← eval_of_coeff h,hc]
  rfl

def component (d : ℕ) (v : α → ℕ → ι → ℝ) (i : ι) (a : α) :=
  series d (fun j => v a j i)

theorem component_degree (d : ℕ) (v : α → ℕ → ι → ℝ) (i : ι) (a : α) :
    (component d v i a).natDegree ≤ d := series_degree _ _

theorem component_eval (d : ℕ) (v : α → ℕ → ι → ℝ) (i : ι) (a : α) (t : ℝ) :
    (component d v i a).eval t = vectorEval d (v a) t i := series_eval _ _ _

def inputCost (d : ℕ) := interpolation d * 2^d

theorem inputCost_ge (d : ℕ) : 1 ≤ inputCost d :=
  one_le_mul_of_one_le_of_one_le (interpolation_ge d) (one_le_pow₀ (by norm_num))

theorem floor_error (t : ℝ) : |t - (⌊t⌋ : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one t]

/-- A bounded real polynomial on the common window has small translated coefficients
at the integral basepoint. The extra power of two pays for the shift. -/
theorem horizontal_near {p : ℝ[X]} {r : ℤ[X]} {u : ℝ}
    (hq : 0 < Q) (hh : 2 ≤ h/Q) (hp : p.natDegree ≤ d) (hr : r.natDegree ≤ d)
    (he : ∀ t : ℝ, |t-u| ≤ h/Q → |b*p.eval t - (integerPart r).eval t| ≤ T^2)
    {i : ℕ} (hi : i ≤ d) :
    Near ((b:ℝ) * (taylor (⌊u⌋:ℝ) p).coeff i) (inputCost d * T^2 * (Q/h)^i) := by
  let g := C (b:ℝ)*p - integerPart r
  have hd : g.natDegree ≤ d := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans hp) (natDegree_map_le.trans hr))
  have h0 : 0 < h := by linarith [(le_div_iff₀ hq).mp hh]
  have hg (t : ℝ) (ht : |t-(⌊u⌋:ℝ)| ≤ h/Q/2) : |g.eval t| ≤ T^2 := by
    have hu : |t-u| ≤ h/Q := by
      apply (abs_sub_le _ (⌊u⌋:ℝ) _).trans
      rw [abs_sub_comm (⌊u⌋:ℝ)]
      linarith [floor_error u]
    simpa only [g,Polynomial.eval_sub,eval_mul,eval_C] using he t hu
  have hm := translated_bound hd (by positivity) hg hi
  unfold g at hm
  rw [map_sub,taylor_mul,taylor_C,coeff_sub,coeff_C_mul,integer_taylor] at hm
  refine ⟨(taylor ⌊u⌋ r).coeff i,?_⟩
  calc
    _ ≤ interpolation d * T^2 / (h/Q/2)^i := (le_div_iff₀ (by positivity)).mpr hm
    _ = (interpolation d * 2^i) * T^2 * (Q/h)^i := by
      rw [div_pow,div_pow,div_pow]
      field_simp
    _ ≤ _ := by
      have := zero_lt_one.trans_le (interpolation_ge d)
      unfold inputCost
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
          (by positivity)) (by positivity)) (by positivity)

variable [Fintype ι] {B : Bracket ι} {E : Edges α} {x : α → ℝ}
  {v : α → ℕ → ι → ℝ} {z : α → ℕ → ℝ}

theorem Raw.compatible (he : Raw B d b E x v z Q h T)
    (hq : 0 < Q) (hh : 2 ≤ h/Q) (hb : 0 < b) (hbt : (b:ℝ) ≤ T) (i : ι) :
    Compatible E x (component d v i) d b Q h (inputCost d * T^2) := by
  intro a l p q hp
  obtain ⟨c,D,⟨e⟩⟩ := he hp
  let u := h*x a/q
  refine ⟨⌊u⌋,?_,?_⟩
  · rw [abs_sub_comm]
    exact (floor_error u).trans (by linarith)
  intro j _ hj
  apply horizontal_near hq hh (edge_degree (component_degree d v i) _ _ _ _)
    (intPoly_degree d (fun j => c j i)) _ hj
  intro t ht
  rw [edge_eval,component_eval,component_eval,e.horizontal,intPoly_eval]
  simp only [Pi.add_apply,rightVector]
  have hT : 0 ≤ T := (Nat.cast_nonneg b).trans hbt
  calc
    _ = |(b:ℝ)*(e.e i).eval t| := by
      congr 1
      field_simp
      ring
    _ ≤ T^2 := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg b),sq]
      exact mul_le_mul hbt (e.esmall t ht i) (abs_nonneg _) hT

end

section

open Filter ErdosGRH ArrayChowla.PrimeTwist

variable {ι α : Type*} {I : Finset ι} {P : Finset ℕ} {d b₀ i n j : ℕ}
  {Y Q h K M T L a c N : ℝ}
  {E : Edges α} {x : α → ℝ} {v : α → ℕ → ι → ℝ} {S : Finset α}

def Coord (p : α → ℝ[X]) (x : α → ℝ) (S : Finset α) (d : ℕ) (Y h K : ℝ) : Prop :=
  ∃ (b : ℕ) (τ : ℝ), 0 < b ∧ (b:ℝ) ≤ K ∧ |τ| ≤ K * Y^(d+1) ∧
    ∀ r ∈ S, Approx (p r) d b (h*x r) h τ K

def Coordinates (E : Edges α) (x : α → ℝ) (v : α → ℕ → ι → ℝ)
    (P : Finset ℕ) (I : Finset ι) (d : ℕ) (Y h K : ℝ) : Prop :=
  ∃ S : Finset α, Y * (P.card:ℝ)^2 / K ≤ countEdges E S S ∧
    ∀ i ∈ I, Coord (component d v i) x S d Y h K

theorem Coord.restrict {p : α → ℝ[X]} {S' : Finset α}
    (hC : Coord p x S d Y h K) (hy : 0 ≤ Y) (hK : K ≤ M) (hs : S' ⊆ S) :
    Coord p x S' d Y h M := by
  obtain ⟨b,τ,hb,hb',ht,h⟩ := hC
  refine ⟨b,τ,hb,hb'.trans hK,ht.trans (mul_le_mul_of_nonneg_right hK (by positivity)),?_⟩
  intro r hr
  obtain ⟨c,R,hR,he⟩ := h r (hs hr)
  exact ⟨c,R,hR,fun t ht => (he t ht).trans hK⟩

theorem add_coordinate [DecidableEq α] [DecidableEq ι] {i : ι} {K' : ℝ}
    (hy : 0 < Y) (hm : 0 < M) (hm' : M ≤ K') (hl : M*L ≤ K') (hK : K ≤ K')
    (hI : ∀ r ∈ I, Coord (component d v r) x S d Y h K)
    (hstep : Result (induced E S) x (component d v i) P d Y h L M) :
    Coordinates E x v P (insert i I) d Y h K' := by
  obtain ⟨V,b,τ,he,hb,hb',ht,hp⟩ := hstep
  rw [count_induced] at he
  refine ⟨V ∩ S,(div_le_div_of_nonneg_left (by positivity) hm hm').trans he,?_⟩
  intro r hr
  rcases mem_insert.mp hr with rfl | hr
  · refine ⟨b,τ,hb,hb'.trans hm',ht.trans
      (mul_le_mul_of_nonneg_right hl (by positivity)),?_⟩
    intro u hu
    obtain ⟨c,R,hR,hs⟩ := hp u (mem_inter.mp hu).1
    exact ⟨c,R,hR,fun t ht => (hs t ht).trans hl⟩
  exact (hI r hr).restrict hy.le hK inter_subset_right

theorem fixed_power (A : ℝ) : ∃ j : ℕ, ∀ T : ℝ, 2 ≤ T → A ≤ T^j := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt A (by norm_num : (1:ℝ)<2)
  exact ⟨j,fun _ ht => hj.le.trans (pow_le_pow_left₀ (by norm_num) ht j)⟩

theorem inverse_gap (hN : 1 ≤ N) (hT : 0 < T) (ht : T ≤ N^c) (hc : c * (n:ℝ) ≤ a) :
    N^(-a) ≤ 1/T^n := by
  have hN' := zero_lt_one.trans_le hN
  rw [Real.rpow_neg hN'.le,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_left₀ hT.le ht n).trans (by
    rw [← Real.rpow_mul_natCast hN'.le]
    exact Real.rpow_le_rpow_of_exponent_le hN hc)

/-- Any fixed cost in T fits into a single Q by choosing a smaller exponent. -/
theorem eventually_power (hGRH : DirichletLNonvanishingRightOfHalf)
    (j : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q →
    Q ^ 3 ≤ Y → ∀ T : ℝ, 2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^c → A*T^j ≤ Q := by
  obtain ⟨hc,hc'⟩ := next_margin zero_lt_one j
  refine ⟨_,hc,?_⟩
  filter_upwards [eventually_scale hGRH,eventually_counts hGRH (eventually_afford hc' hA)]
    with Y hs hy
  intro Q hlo hup T ht ht'
  have hy' := hs Q hlo hup
  have hT : 0 < T := by linarith
  have h2 := hy Q hlo hup (1/T) Q (by positivity) hy'.qpos hy'.count (by
    rw [Real.rpow_neg hy'.npos.le,← one_div]
    exact one_div_le_one_div_of_le hT ht')
  rwa [one_div,inv_pow,div_inv_eq_mul] at h2

theorem power_lower (hT : 2 ≤ T) (hn : 0 < n) : T ≤ T^n := by
  simpa using pow_le_pow_right₀ (by linarith : 1 ≤ T) hn

theorem decrease_gap (hN : 1 ≤ N) (hc : c ≤ a) (ht : T ≤ N^c) :
    T ≤ N^a := ht.trans (Real.rpow_le_rpow_of_exponent_le hN hc)

theorem transition_size {A : ℝ}
    (hT : 2 ≤ T) (hA : A * inputCost d ≤ T^j) (ha : 0 < A)
    (i n : ℕ) :
    let M := A/(1/T^(i+1))^n
    let K := T^(i+j+(i+1)*n+2)
    0 < M ∧ M ≤ K ∧ M * (inputCost d*T^2) ≤ K ∧ T^i ≤ K := by
  have ht : 1 ≤ T := by linarith
  have h0 := zero_lt_one.trans_le ht
  let M := A/(1/T^(i+1))^n
  let K := T^(i+j+(i+1)*n+2)
  have hm : 0 < M := by unfold M; positivity
  have hl : 1 ≤ inputCost d * T^2 := one_le_mul_of_one_le_of_one_le
    (inputCost_ge d) (one_le_pow₀ ht)
  have hmk : M * (inputCost d * T^2) ≤ K := by
    unfold M K
    rw [one_div,inv_pow,div_inv_eq_mul,← pow_mul,pow_add T (i+j+(i+1)*n) 2,
      pow_add T (i+j) ((i+1)*n),
      pow_add T i j]
    calc
      _ = (A * inputCost d) * T^((i+1)*n) * T^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (hA.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht))) (by positivity))
        (by positivity)
  exact ⟨hm,(le_mul_of_one_le_right hm.le hl).trans hmk,hmk,
    pow_le_pow_right₀ ht (by omega)⟩

theorem induced_density [Fintype α] [DecidableEq α]
    (hp : Positions E x P Y Q) (ht : 2 ≤ T)
    (he : Y * (P.card:ℝ)^2 / T^n ≤ countEdges E S S) :
    1 / T^(n+1) * (Fintype.card α:ℝ) * (P.card:ℝ)^2 ≤
      countEdges (induced E S) univ univ := by
  have h0 : 0 < T := by linarith
  have hsize : (Fintype.card α:ℝ) ≤ 2*Y := by simpa using hp.card_bound univ
  apply le_trans _ (next_density hsize (by positivity) he)
  have hm : 2 * T^n ≤ T^(n+1) := by
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  gcongr

theorem scale_height (hq : 1 ≤ Q) (hh : Q^20 ≤ h) (hL : L ≤ Q) :
    Q^5 * L ≤ h := by
  calc
    _ ≤ Q^5 * Q := mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans hq) _)
    _ = Q^6 := by ring
    _ ≤ _ := (pow_le_pow_right₀ hq (show 6 ≤ 20 by decide)).trans hh

def Family.{u,v} (r d : ℕ) : Prop :=
  ∃ (j : ℕ) (a : ℝ), 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q^3 ≤ Y →
      ∀ {α : Type u} {ι : Type v} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {v : α → ℕ → ι → ℝ} {h T : ℝ} {b₀ : ℕ}
        (I : Finset ι), I.card = r → Positions E x (dyadicPrimes Q) Y Q → Balanced E →
        2 ≤ T → T ≤ ((dyadicPrimes Q).card:ℝ)^a → Q^20 ≤ h →
        Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ T * countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ T →
        (∀ i : ι, Compatible E x (component d v i) d b₀ Q h (inputCost d*T^2)) →
        Coordinates E x v (dyadicPrimes Q) I d Y h (T^j)

universe u v

theorem family_zero (d : ℕ) : Family.{u,v} 0 d := by
  refine ⟨1,1,zero_lt_one,Eventually.of_forall ?_⟩
  intro Y Q _ _ α ι inst dec ne E x v h T b₀ I hI _ _ ht _ _ he _ _ _
  rw [Finset.card_eq_zero.mp hI]
  refine ⟨univ,?_,by simp⟩
  rw [pow_one,div_le_iff₀' (by linarith : 0 < T)]
  exact he

theorem family_step (hGRH : DirichletLNonvanishingRightOfHalf)
    {r : ℕ} (ih : Family.{u,v} r d) : Family.{u,v} (r+1) d := by
  obtain ⟨l,a,ha,hI⟩ := ih
  obtain ⟨A,n,b,hA,hb,hp⟩ := uniform_result.{u} hGRH d 1
  obtain ⟨j,hj⟩ := fixed_power (A*inputCost d)
  obtain ⟨c,hc,hcost⟩ := eventually_power hGRH 2
    (zero_lt_one.trans_le (inputCost_ge d))
  let e := min densityGap (b/((l+1:ℕ)+1:ℝ))
  have hgap := next_margin hb (l+1)
  let w := min a (min c e)
  refine ⟨l+j+(l+1)*n+2,w,lt_min ha (lt_min hc hgap.1),?_⟩
  filter_upwards [hI,hp,hcost,eventually_scale hGRH] with Y hprev hstep hpow hs
  intro Q hlo hup α ι inst dec ne E x v h T b₀ I hcard hpos hsym ht hT hh he h₀ h₀' hf
  classical
  have hN : (1:ℝ) ≤ (dyadicPrimes Q).card := by linarith [(hs Q hlo hup).n16]
  have hT' : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT'
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < I.card)
  have hc' : (I.erase i).card = r := by rw [card_erase_of_mem hi,hcard,Nat.add_sub_cancel]
  obtain ⟨S,hS,hcoord⟩ := hprev Q hlo hup (I.erase i) hc' hpos hsym ht
    (decrease_gap hN (show w ≤ a from min_le_left _ _) hT) hh he h₀ h₀' hf
  have hW : w ≤ min c e := min_le_right _ _
  have hL := hpow Q hlo hup T ht (decrease_gap hN (hW.trans (min_le_left _ _)) hT)
  have hδ := inverse_gap hN hT₀ (decrease_gap hN (hW.trans (min_le_right _ _)) hT)
    hgap.2.le
  have hδ' : 1/T^(l+1) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hT') (by positivity)
  have hden : (b₀:ℝ) ≤ 1/(1/T^(l+1))^1 := by
    rw [pow_one,one_div,one_div,inv_inv]
    exact h₀'.trans (power_lower ht (Nat.succ_pos _))
  have hcomp : Compatible (induced E S) x (component d v i) d b₀ Q h (inputCost d*T^2) :=
    fun {_ _ _ _} h => hf i (mem_induced.mp h).2.2
  have hresult := hstep Q hlo hup (hpos.sub (induced_le E S)) (hsym.induced S)
    (one_le_mul_of_one_le_of_one_le (inputCost_ge d) (one_le_pow₀ hT'))
    (scale_height hpos.hQ hh hL) hδ hδ' (induced_density hpos ht hS) h₀ hden
    (component_degree d v i) hcomp
  obtain ⟨hm,hm',hL',hk⟩ := transition_size ht (hj T ht) (zero_lt_one.trans_le hA) l n
  rw [← insert_erase hi]
  exact add_coordinate hpos.ypos hm hm' hL' hk hcoord hresult

theorem family (hGRH : DirichletLNonvanishingRightOfHalf)
    (r d : ℕ) : Family.{u,v} r d := by
  induction r with
  | zero => exact family_zero d
  | succ r ih => exact family_step hGRH ih

end

section

open ArrayChowla.PrimeTwist.Spectrum

variable {ι α : Type*} {Y Q h Z T M K τ x₀ : ℝ} {d b b₀ n r : ℕ}
  {p : ℝ[X]} {E : Edges α} {P : Finset ℕ} {x : α → ℝ} {v : α → ℕ → ι → ℝ}

def roundedPart (b n : ℕ) (c : ℝ) (R : ℤ[X]) (j : ℕ) : ℤ :=
  (C ⌊(b:ℝ)*c⌋).coeff j + ((b/n:ℕ):ℤ)*R.coeff j

theorem rounded_eval {R : ℤ[X]} (hd : R.natDegree ≤ d) (hn : 0 < n) (hbn : n ∣ b)
    (c t : ℝ) :
    rightEval d (roundedPart b n c R) t =
      (⌊(b:ℝ)*c⌋:ℝ) + b * ((integerPart R).eval t / n) := by
  unfold roundedPart
  rw [right_add,coefficient_clear hn hbn,rightEval_of_coeff hd,
    rightEval_of_coeff (p := C ⌊(b:ℝ)*c⌋) (by simp)]
  simp [integerPart]

theorem Approx.adjust (hp : Approx p d n (h*x₀) h τ M) (hd : p.natDegree ≤ d)
    (hh : 0 < h) (hz : 1 ≤ Z) (hy : 2*Z ≤ Y) (hx : Y ≤ x₀)
    (hn : 0 < n) (hbn : n ∣ b) (hm : 0 < M) (ht : |τ| ≤ M * Y^(d+1)) :
    ∃ R : ℕ → ℤ, ∀ t : ℝ, |t-h*x₀| ≤ Z*h →
      |(b:ℝ)*p.eval t - rightEval d R t - ((b:ℝ)*τ/Y)*Y * Real.log (t/(h*x₀))| ≤
        b * (windowFactor d Z * M) + 1 := by
  obtain ⟨c,R,hR,he⟩ := hp
  have h0 : 0 < Y := by linarith
  have he' (s : ℝ) (hs : |s-h*x₀| ≤ h) :
      |deviation (resid p c R n) τ (h*x₀) s| ≤ M := by
    rw [resid_formula]
    exact he s hs
  refine ⟨roundedPart b n c R,?_⟩
  intro t hlt
  have her := enlarge_error (resid_degree c n hd hR) hh hz hy hx hm ht he' hlt
  rw [rounded_eval hR hn hbn,div_mul_cancel₀ _ h0.ne']
  have hie : (b:ℝ)*p.eval t -
      ((⌊(b:ℝ)*c⌋:ℝ) + b * ((integerPart R).eval t / n)) -
      (b:ℝ)*τ * Real.log (t/(h*x₀)) =
      b * deviation (resid p c R n) τ (h*x₀) t + ((b:ℝ)*c-⌊(b:ℝ)*c⌋) := by
    rw [resid_formula]
    ring
  rw [hie]
  refine (abs_add_le _ _).trans (add_le_add ?_ (floor_error _))
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left her (Nat.cast_nonneg _)

/-- The same integral polynomial subtraction works on every retained comparison. -/
def Aligned (E : Edges α) (P : Finset ℕ) (x : α → ℝ) (v : α → ℕ → ι → ℝ)
    (d b₀ : ℕ) (Y h Z K : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (R : α → ℕ → ι → ℤ) (W : ι → ℝ),
    0 < b ∧ (b:ℝ) ≤ K ∧ b₀ ∣ b ∧ Y * (P.card:ℝ)^2 ≤ K * countEdges E S S ∧
    (∀ i, |W i| ≤ K * Y^d) ∧ ∀ a ∈ S, ∀ t : ℝ, |t-h*x a| ≤ Z*h →
    ∀ i : ι, |vectorEval (2*d) (normalVector d b (v a) (R a)) t i -
      W i * Y * Real.log (t/(h*x a))| ≤ K

theorem common_denominator [Fintype ι] {n : ι → ℕ}
    (hb₀ : 0 < b₀) (hb₀' : (b₀:ℝ) ≤ T) (hn : ∀ i, 0 < n i)
    (hn' : ∀ i, (n i:ℝ) ≤ M) :
    ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ T * M^(Fintype.card ι) ∧ b₀ ∣ b ∧ ∀ i, n i ∣ b := by
  have ht := (Nat.cast_nonneg b₀).trans hb₀'
  refine ⟨b₀ * ∏ i, n i,Nat.mul_pos hb₀ (prod_pos fun i _ => hn i),?_,
    dvd_mul_right _ _,fun i => dvd_mul_of_dvd_right (dvd_prod_of_mem n (mem_univ i)) _⟩
  rw [Nat.cast_mul,Nat.cast_prod]
  refine mul_le_mul hb₀' ?_ (by positivity) ht
  simpa only [prod_const,card_univ] using
    (prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg (α := ℝ) (n i))
      (fun i _ => hn' i))

theorem align_budget (hm : 1 ≤ M) (hz : 0 < Z)
    (hb : (b:ℝ) ≤ T * M^r) (hT : 1 ≤ T)
    (hk : (windowFactor d Z + 1) * (T * M^r * M) ≤ K) :
    M ≤ K ∧ (b:ℝ) ≤ K ∧ (b:ℝ)*M ≤ K ∧ b * (windowFactor d Z * M) + 1 ≤ K := by
  have hM := zero_lt_one.trans_le hm
  have h1 := one_le_mul_of_one_le_of_one_le hT (one_le_pow₀ (n := r) hm)
  have h2 := one_le_mul_of_one_le_of_one_le h1 hm
  have hw := window_pos d hz
  have h3 : T * M^r * M ≤ K :=
    (le_mul_of_one_le_left (zero_le_one.trans h2) (by linarith : 1 ≤ windowFactor d Z + 1)).trans hk
  refine ⟨(le_mul_of_one_le_left hM.le h1).trans h3,
    hb.trans ((le_mul_of_one_le_right (zero_le_one.trans h1) hm).trans h3),
    (mul_le_mul_of_nonneg_right hb hM.le).trans h3,?_⟩
  apply le_trans _ hk
  linarith only [h2,mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ windowFactor d Z * M)]

theorem Coordinates.align [Fintype ι]
    (hc : Coordinates E x v P univ d Y h M) (hp : Positions E x P Y Q)
    (hh : 0 < h) (hz : 1 ≤ Z) (hy : 2*Z ≤ Y) (hm : 1 ≤ M)
    (hb₀ : 0 < b₀) (hb₀' : (b₀:ℝ) ≤ T) (ht : 1 ≤ T)
    (hk : (windowFactor d Z + 1) * (T * M^(Fintype.card ι) * M) ≤ K) :
    Aligned E P x v d b₀ Y h Z K := by
  obtain ⟨S,hS,hcoord⟩ := hc
  have hall : ∀ i, ∃ (n : ℕ) (τ : ℝ), 0 < n ∧ (n:ℝ) ≤ M ∧ |τ| ≤ M * Y^(d+1) ∧
      ∀ a ∈ S, Approx (component d v i a) d n (h*x a) h τ M :=
    fun i => hcoord i (mem_univ i)
  choose n τ hn hn' hτ ha using hall
  obtain ⟨b,hb,hb',hd,hd'⟩ := common_denominator hb₀ hb₀' hn hn'
  obtain ⟨hmk,hbk,hbmk,hb'k⟩ := align_budget hm (zero_lt_one.trans_le hz) hb' ht hk
  have hM := zero_lt_one.trans_le hm
  have hY := hp.ypos
  have hadj (a : α) (i : ι) : ∃ r : ℕ → ℤ, a ∈ S → ∀ t : ℝ, |t-h*x a| ≤ Z*h →
      |(b:ℝ)*(component d v i a).eval t - rightEval d r t -
        (b*τ i/Y)*Y*Real.log (t/(h*x a))| ≤ K := by
    by_cases h : a ∈ S
    · obtain ⟨r,hr⟩ := (ha i a h).adjust (component_degree _ _ _ _) hh hz hy
        (hp.scale a).1 (hn i) (hd' i) hM (hτ i)
      exact ⟨r,fun _ t ht => (hr t ht).trans hb'k⟩
    exact ⟨0,fun ha => (h ha).elim⟩
  choose r hr using hadj
  refine ⟨S,b,(fun a j i => r a i j),(fun i => b*τ i/Y),hb,hbk,hd,?_,?_,?_⟩
  · rw [div_le_iff₀' hM] at hS
    exact hS.trans (mul_le_mul_of_nonneg_right hmk (Nat.cast_nonneg _))
  · intro i
    rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg b),abs_of_pos hY,div_le_iff₀ hY]
    have h1 := mul_le_mul_of_nonneg_left (hτ i) (Nat.cast_nonneg b : (0:ℝ) ≤ b)
    rw [← mul_assoc] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_right hbmk (by positivity : 0 ≤ Y^(d+1))).trans_eq
      (by rw [pow_succ,mul_assoc]))
  intro a ha' t hlt i
  have hh' := hr a i ha' t hlt
  rw [component_eval] at hh'
  rw [normalVector_eval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,rightVector,Nat.cast_one,div_one]
  exact hh'

end

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.Lift.Normalize
/-! # Horizontal normalization with polynomial losses -/

noncomputable section

namespace ArrayChowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter ErdosGRH ArrayChowla.PrimeTwist ArrayChowla.PrimeTwist.Spectrum

variable {ι α : Type*} {Y Q h Z T K m w r₀ : ℝ} {d b b₀ p q A : ℕ}
  {E : Edges α} {P : Finset ℕ} {x : α → ℝ} {v : α → ℕ → ι → ℝ}
  {z : α → ℕ → ℝ} {W : ι → ℝ} {R : α → ℕ → ι → ℤ} {a l : α}

/-- A bounded integral polynomial on the comparison window is constant, even when
the center of the range of values is an arbitrary real number. -/
theorem right_constant {f : ℕ → ℤ}
    (hf : ∀ t : ℝ, |t-m| ≤ r₀ → |rightEval d f t - w| ≤ K)
    (hr : max 1 (interpolation d * K) < r₀) :
    ∀ t : ℝ, rightEval d f t = f 0 := by
  let g := series d (fun i => (f i:ℝ)) - C w
  have hg : g.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le (series_degree _ _) (by simp))
  have hc (i : ℕ) (hi : 0 < i) (hi' : i ≤ d) : ∃ z : ℤ, g.coeff i * (1:ℝ)^i = z := by
    refine ⟨f i,?_⟩
    rw [show g = _ from rfl,coeff_sub,series_coeff hi',coeff_C,ite_eq_right hi.ne',
      sub_zero,one_pow,mul_one]
  have hsmall (t : ℝ) (ht : |t-m| ≤ r₀) : |g.eval t| ≤ K := by
    rw [show g = _ from rfl,Polynomial.eval_sub,series_eval,eval_C]
    exact hf t ht
  have hdeg := const_of_clear hg zero_lt_one hc hsmall (by rwa [one_mul])
  intro t
  have h := congrArg (fun f : ℝ[X] => f.eval t) (eq_C_of_natDegree_le_zero hdeg.le)
  dsimp only [g] at h
  rw [Polynomial.eval_sub,series_eval,eval_C,eval_C,coeff_sub,series_coeff (Nat.zero_le _),
    coeff_C_zero] at h
  exact sub_left_inj.mp h

def moved (b b₀ p q : ℕ) (c L R : ℕ → ι → ℤ) (i : ι) (j : ℕ) :=
  clearHorizontal b b₀ c j i + stretch p R j i - stretch q L j i

theorem moved_eval (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (d p q : ℕ) (c L R : ℕ → ι → ℤ) (i : ι) (t : ℝ) :
    rightEval d (moved b b₀ p q c L R i) t =
      ((b:ℝ) • rightVector d b₀ c t + rightVector d 1 R (p*t) -
        rightVector d 1 L (q*t)) i := by
  rw [← horizontal_clear hb₀ hd,← stretch_eval,← stretch_eval]
  rw [show moved b b₀ p q c L R i = fun j =>
    clearHorizontal b b₀ c j i + stretch p R j i - stretch q L j i by rfl,right_sub,right_add]
  simp only [rightVector,Pi.add_apply,Pi.sub_apply,Nat.cast_one,div_one]

variable [Fintype ι] {B : Bracket ι} {c : ℕ → ι → ℤ} {D : ℕ → ℤ}

theorem moved_value (hb₀ : 0 < b₀) (hd : b₀ ∣ b)
    (e : RawEdge B d b₀ (v a) (v l) (z a) (z l) p q c D T m r₀)
    (R : α → ℕ → ι → ℤ) (i : ι) (t : ℝ) :
    rightEval d (moved b b₀ p q c (R a) (R l) i) t =
      vectorEval (2*d) (normalVector d b (v a) (R a)) (q*t) i -
      vectorEval (2*d) (normalVector d b (v l) (R l)) (p*t) i -
      b * (e.e i).eval t := by
  rw [moved_eval hb₀ hd,normalVector_eval,normalVector_eval,e.horizontal]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- The two charts differ by a constant after dilation. Thus the adjusted right
factor, which has integral coefficients, is exactly constant on the horizontal space. -/
theorem moved_constant (hp : Positions E x P Y Q) (he : (p,q) ∈ E a l)
    (hh : 0 < h) (hy : 12 ≤ Y) (hz : 6 ≤ Z)
    (hb₀ : 0 < b₀) (hd : b₀ ∣ b) (hb : (b:ℝ) ≤ K)
    (e : RawEdge B d b₀ (v a) (v l) (z a) (z l) p q c D T (h*x a/q) (h/Q))
    (ha : ∀ t : ℝ, |t-h*x a| ≤ Z*h → ∀ i, |vectorEval (2*d)
      (normalVector d b (v a) (R a)) t i - W i * Y * Real.log (t/(h*x a))| ≤ K)
    (hl : ∀ t : ℝ, |t-h*x l| ≤ Z*h → ∀ i, |vectorEval (2*d)
      (normalVector d b (v l) (R l)) t i - W i * Y * Real.log (t/(h*x l))| ≤ K)
    (hr : max 1 (interpolation d * (2*K+K*T)) < h/Q) :
    ∃ C : ι → ℤ, ∀ t : ℝ, (b:ℝ) • rightVector d b₀ c t + rightVector d 1 (R l) (p*t)
      - rightVector d 1 (R a) (q*t) = fun i => (C i:ℝ) := by
  let f := moved b b₀ p q c (R a) (R l)
  refine ⟨fun i => f i 0,?_⟩
  intro t
  funext i
  rw [← moved_eval hb₀ hd]
  apply right_constant (w := W i * Y * Real.log (q*x l/(p*x a))) (m := h*x a/q) _ hr
  intro u hu
  have hm : |h*x a/q - h*x a/q| ≤ h/Q := by
    rw [sub_self,abs_zero]
    exact (div_pos hh hp.qpos).le
  obtain ⟨h₁,h₂⟩ := two_centers hp he hh hm hu
  have ha' := ha _ (h₁.trans (mul_le_mul_of_nonneg_right hz hh.le)) i
  have hl' := hl _ (h₂.trans (mul_le_mul_of_nonneg_right hz hh.le)) i
  have he' : |(b:ℝ) * (e.e i).eval u| ≤ K*T := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hb (e.esmall u hu i) (abs_nonneg _) ((Nat.cast_nonneg b).trans hb)
  rw [moved_value hb₀ hd e,← dilated_logs hp he hy hh h₁,mul_sub]
  apply (le_of_eq _).trans ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans ((add_le_add ha' hl').trans_eq (two_mul K).symm)) he'))
  congr 1
  ring

theorem window_height (hq : 16 ≤ Q) (hh : Q^20 ≤ h) :
    Q^4 ≤ h/Q := by
  have h1 : 1 ≤ Q := by linarith
  rw [le_div_iff₀ (by linarith : 0 < Q),← pow_succ]
  exact (pow_le_pow_right₀ h1 (show 5 ≤ 20 by decide)).trans hh

theorem rigid_height (hq : 16 ≤ Q) (hh : Q^20 ≤ h)
    (hi : interpolation d ≤ Q) (hk : K ≤ Q) (ht : T ≤ K) (ht' : 2 ≤ T) :
    max 1 (interpolation d * (2*K+K*T)) < h/Q := by
  have hq' : 0 < Q := by linarith
  have h1 : 1 < Q := by linarith
  have h2 : 2*K+K*T ≤ 2*Q^2 := by
    have h := mul_le_mul hk (ht.trans hk) (by linarith) hq'.le
    nlinarith
  apply lt_of_lt_of_le _ (window_height hq hh)
  apply max_lt (one_lt_pow₀ h1 (by decide))
  apply lt_of_le_of_lt (mul_le_mul hi h2 (by nlinarith) hq'.le)
  have h3 : 2 * Q^3 < Q * Q^3 :=
    mul_lt_mul_of_pos_right (by linarith) (by positivity)
  linarith

def chartRadius (A : ℕ) : ℝ := 4 * ((A+3:ℕ):ℝ)

theorem chartRadius_ge (A : ℕ) : 6 ≤ chartRadius A := by
  unfold chartRadius
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) A]

omit [Fintype ι] in
theorem chart_control {x₀ : ℝ} {v₀ : ℕ → ι → ℝ} {M : ℝ}
    (hy : 0 < Y) (hx : Y ≤ x₀) (hx' : x₀ ≤ 2*Y) (hh : 0 < h)
    (hZ : 2*chartRadius A ≤ Y) (hk : K ≤ M)
    (he : ∀ t : ℝ, |t-h*x₀| ≤ chartRadius A * h → ∀ i,
      |vectorEval d v₀ t i - W i * Y * Real.log (t/(h*x₀))| ≤ K) :
    HorizontalControl W d A M h Y x₀ v₀ := by
  intro u hu i
  have hx₀ := hy.trans_le hx
  have hz : ((A+3:ℕ):ℝ) ≤ Y := by unfold chartRadius at hZ; linarith
  have he' := he _ (chartPoint_window hy hx₀ hx' hh hu hz) i
  have hlog : Real.log (chartPoint h x₀ Y u / (h*x₀)) = u/Y := by
    rw [chartPoint,mul_div_cancel_left₀ _ (by positivity),Real.log_exp]
  rw [hlog,show W i * Y * (u/Y) = u * W i by field_simp] at he'
  exact he'.trans hk

theorem Aligned.normalize (ha : Aligned E (dyadicPrimes Q) x v d b₀ Y h (chartRadius A) K)
    (hp : Positions E x (dyadicPrimes Q) Y Q) (hs : Scale Y Q (dyadicPrimes Q).card)
    (hb₀ : 0 < b₀) (ht : 2 ≤ T) (htk : T ≤ K) (hk : K ≤ Q)
    (hz : 2*chartRadius A ≤ Y) (hi : interpolation d ≤ Q)
    (hh : Q^20 ≤ h) (hr : Raw B d b₀ E x v z Q h T) :
    Normalized B d A b₀ E x v z Y Q h (K^2*T) := by
  obtain ⟨S,b,R,W,hb,hb',hd,hS,hW,hf⟩ := ha
  have hq := hp.qpos
  have hh' : 0 < h := lt_of_lt_of_le (by positivity) hh
  have ht₀ : 0 ≤ T := by linarith
  have hk₀ : 1 ≤ K := by linarith
  have hbig : K ≤ K^2*T := (le_self_pow₀ hk₀ (show 2 ≠ 0 by decide)).trans
    (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  refine ⟨S,b,R,W,hb,hb'.trans hbig,hd,hS.trans ?_,?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right hbig (by unfold countEdges; positivity)
  · intro i
    have h : K ≤ Y^3 := (hk.trans hs.upper).trans (le_self_pow₀ hp.hY (by decide))
    rw [pow_add,mul_comm]
    exact (hW i).trans (mul_le_mul_of_nonneg_right h (pow_nonneg hp.ypos.le _))
  · intro i hi
    exact chart_control hp.ypos (hp.scale i).1 (hp.scale i).2 hh' hz hbig (hf i hi)
  intro i j p q h₁ h₂ he
  obtain ⟨c,D,⟨e⟩⟩ := hr he
  have hrigid := rigid_height hs.q16 hh hi hk htk ht
  obtain ⟨C,hC⟩ := moved_constant hp he hh' (by linarith [hs.y16]) (chartRadius_ge A)
    hb₀ hd hb' e (hf i h₁) (hf j h₂) hrigid
  obtain ⟨D',⟨e'⟩⟩ := e.normalize hb₀ hb hd ht₀ (R i) (R j) C hC
  have hle := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg b) hb' 2) ht₀
  refine ⟨C,D',⟨e'.e,e'.g,e'.edeg,e'.gdeg,?_,?_,e'.horizontal,e'.central⟩⟩
  · exact fun t ht i => (e'.esmall t ht i).trans hle
  exact fun t ht => (e'.gsmall t ht).trans hle

universe u v

/-- Horizontal normalization with a uniform cost and no replacement edges.
The exponent depends only on the horizontal dimension, degree and chart radius. -/
theorem normalization (hGRH : DirichletLNonvanishingRightOfHalf) (r d A : ℕ) :
    Normalization.{u,v} r d A := by
  obtain ⟨n,a,ha,hfamily⟩ := family.{u,v} hGRH r d
  obtain ⟨j,hj⟩ := fixed_power (windowFactor d (chartRadius A) + 1)
  let m := j + (1+n*r+n)
  have hm : 0 < m := by unfold m; omega
  obtain ⟨c,hc,hpow⟩ := eventually_power hGRH m zero_lt_one
  refine ⟨m*2+1,min a c,Nat.succ_pos _,lt_min ha hc,?_⟩
  filter_upwards [hfamily,hpow,eventually_scale hGRH,eventually_ge_atTop (2*chartRadius A),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (interpolation d))]
    with Y hf hp hs hz hi
  intro Q hlo hup α ι fin inst dec ne B b₀ E x v z h T hr hpos hsym ht hT hh he hb₀ hb₀' hraw
  have hsc := hs Q hlo hup
  have hN : (1:ℝ) ≤ (dyadicPrimes Q).card := by linarith [hsc.n16]
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ := zero_lt_one.trans_le hT₁
  have hQ := hpos.qpos
  have h₀ : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hK : T^m ≤ Q := by
    simpa only [one_mul] using hp Q hlo hup T ht (decrease_gap hN (min_le_right _ _) hT)
  have hwidth : 2 ≤ h/Q := (show (2:ℝ) ≤ Q by linarith [hsc.q16]).trans
    ((le_self_pow₀ hpos.hQ (show 4 ≠ 0 by decide)).trans (window_height hsc.q16 hh))
  have hcoord := hf Q hlo hup univ (card_univ.trans hr) hpos hsym ht
    (decrease_gap hN (min_le_left _ _) hT) hh he hb₀ hb₀'
    (hraw.compatible hQ hwidth hb₀ hb₀')
  have hcost : (windowFactor d (chartRadius A) + 1) * (T * (T^n)^(Fintype.card ι) * T^n)
      ≤ T^m := by
    rw [hr,← pow_mul]
    unfold m
    rw [pow_add T j (1+n*r+n),pow_add T (1+n*r) n,pow_add T 1 (n*r),pow_one]
    exact mul_le_mul_of_nonneg_right (hj T ht) (by positivity)
  have halign := hcoord.align hpos h₀ (by linarith [chartRadius_ge A]) hz (one_le_pow₀ hT₁)
    hb₀ hb₀' hT₁ hcost
  rw [pow_succ,pow_mul]
  exact halign.normalize hpos hsc hb₀ ht (power_lower ht hm) hK hz (hi.trans hsc.log_q)
    hh hraw

end Poly
end
end ArrayChowla.Lift
end

-- Chowla.Subdirect.Factors
/-! # Polynomial left and right factors of a linked comparison -/

noncomputable section

noncomputable section

namespace ArrayChowla.Subdirect

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop ArrayChowla.Pair ArrayChowla.Terminal ArrayChowla.PrimeTwist.Spectrum
open scoped TensorProduct Classical

variable {s d b m : ℕ} {G : Geometry s d} {H r : ℝ}
  (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L)

/-- Each row is evaluated on the untransformed endpoint. Its rational
matrix already incorporates the selected automorphism. -/
def observation (i : Bool) (j : Option (Fin F.k)) :
    (ℝ ⊗[ℚ] (Bool → G.L)) →ₗ[ℝ] ℝ :=
  (realForm (F.probe (transport φ i) j)).comp (realificationLieHom (evaluate G.L i)).toLinearMap

def values (i : Bool) (g : JointPath G) (j : Option (Fin F.k)) (n : ℕ) :=
  observation F φ i j (coefficients g.coord.val (Finsupp.single () n))

def block {ι R : Type*} [CommRing R] (s b : ℕ) (v : Option ι → ℕ → R) : Factors ι R s where
  u j := shifted s b (v (some j))
  z := shifted s b (v none)
  hu _ := shifted_degree _ _ _
  hz := shifted_degree _ _ _

theorem eval_some (i : Bool) (g : JointPath G) (j : Fin F.k) (t : ℚ) :
    coeffEval s (values F φ i g (some j)) t = F.realHorizontal (atTime φ i g t) j := by
  exact (coeffEval_apply (observation F φ i (some j)) _ (qval_degree g) t).trans
    (F.real_probe_some (transport φ i) j (realificationLieHom (evaluate G.L i) (qval g t)))

theorem eval_none (i : Bool) (g : JointPath G) (t : ℚ) :
    coeffEval s (values F φ i g none) t = F.realScalar (atTime φ i g t) := by
  exact (coeffEval_apply (observation F φ i none) _ (qval_degree g) t).trans
    (F.real_probe_none (transport φ i) (realificationLieHom (evaluate G.L i) (qval g t)))

def slow (i : Bool) (g : JointPath G) (b : ℕ) :=
  block s b (values F φ i g)

theorem slow_v (i : Bool) (g : JointPath G) (t : ℚ) :
    (slow F φ i g b).v t = F.realHorizontal (atTime φ i g (t-b)) := by
  funext j
  refine (shifted_eval s b (values F φ i g (some j)) (RingHom.id ℝ) t).trans ?_
  simpa only [Rat.cast_sub,Rat.cast_natCast,RingHom.id_apply] using eval_some F φ i g j (t-b)

theorem slow_w (i : Bool) (g : JointPath G) (t : ℚ) :
    (slow F φ i g b).w t = F.realScalar (atTime φ i g (t-b)) := by
  refine (shifted_eval s b (values F φ i g none) (RingHom.id ℝ) t).trans ?_
  simpa only [Rat.cast_sub,Rat.cast_natCast,RingHom.id_apply] using eval_none F φ i g (t-b)

variable {F φ}

theorem slow_bounded {g : JointPath G} (hH : 0 < H)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp r) g) (hr : 0 ≤ r) (hd : (d:ℝ) ≤ r) (hF : F.Bounds G.model.basis r)
    (hφ : ∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r+2)^8)
    (i : Bool) {t : ℝ} (ht : |t-b| ≤ 2*H) :
    (slow F φ i g b).SmallAt t (windowCost s d r) := by
  have h (j : Option (Fin F.k)) (n : ℕ) :
      |values F φ i g j n| * H^n ≤ slowCost d r :=
    realForm_scaled _ (F.probe_bound _ hr hd hF (transport_bound hr hφ i) j) (by positivity)
      (fun a => proj_slow hH hE i a n)
  have hv (j) : |(shifted s b (values F φ i g j)).eval t| ≤ windowCost s d r := by
    rw [show (shifted s b (values F φ i g j)).eval t = _ from
      shifted_eval _ _ _ (RingHom.id ℝ) _]
    exact shifted_value_bound hH (slowCost_nonneg _ _) (h j) ht
  exact ⟨fun j => hv (some j),hv none⟩

theorem integer_eval {v : ℕ → ℝ} {z : ℕ → ℤ} (hz : ∀ n, v n = (z n:ℝ)/m) (t : ℚ) :
    (shifted s b z).eval₂ (Int.castRingHom ℝ) (t:ℝ) / m = coeffEval s v ((t-b:ℚ):ℝ) := by
  rw [shifted_eval, Rat.cast_sub, Rat.cast_natCast, coeffEval, coeffEval, Finset.sum_div]
  simp only [hz, div_mul_eq_mul_div, Int.coe_castRingHom]

variable (F φ)

/-- Shift by an integer before multiplying the rational factors. This
preserves the common denominator of the projected coefficients. -/
theorem right_factors (b : ℕ) (i : Bool) {g : JointPath G} (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m g) :
    ∃ P : Factors (Fin F.k) ℤ s, ∀ t : ℚ,
      P.rv (m*F.common φ G.model.basis) t = F.realHorizontal (atTime φ i g (t-b)) ∧
      P.rwz (m*F.common φ G.model.basis) t = F.realScalar (atTime φ i g (t-b)) := by
  have h (j : Option (Fin F.k)) (n : ℕ) :
      ∃ a : ℤ, values F φ i g j n = (a:ℝ)/(m*F.common φ G.model.basis : ℕ) :=
    F.probe_grid φ i j hm (fun a => proj_grid hm hV i a n)
  choose z hz using h
  refine ⟨block s b z, fun t => ⟨?_,?_⟩⟩
  · funext j
    exact (integer_eval (s := s) (b := b) (hz (some j)) t).trans
      (eval_some F φ i g j (t-b))
  · exact (integer_eval (s := s) (b := b) (hz none) t).trans
      (eval_none F φ i g (t-b))

end ArrayChowla.Subdirect
end
end

-- Chowla.Subdirect.Linked
/-! # Projection of a linked comparison to an explicit two-step edge -/

noncomputable section

noncomputable section

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open ArrayChowla.Direct ArrayChowla.StepDrop ArrayChowla.Pair ArrayChowla.Terminal ArrayChowla.PrimeTwist.Spectrum
open scoped TensorProduct Classical

namespace ArrayChowla.Subdirect

variable {s d b m q : ℕ} {G : Geometry s d} {E g R : JointPath G}
  {F : Frame G.L d} {φ : G.L ≃ₗ⁅ℚ⁆ G.L} {T : Nil G} {i : Bool}

/-- Read a factorized orbit from one endpoint at a rational cofactor.
The shift b sits inside the affine pullback. The resulting endpoint
therefore uses the original time q t in both projected coordinates. -/
theorem endpoint (hs : 2 ≤ s) (ha : Aligned G (E*g*R) i b q T)
    {P : Factors (Fin F.k) ℤ s}
    (hP : ∀ t : ℚ, P.rv m t = F.realHorizontal (atTime φ i R (t-b)) ∧
      P.rwz m t = F.realScalar (atTime φ i R (t-b))) (t : ℚ) :
    let X := slow F φ i E b
    let u := F.realHorizontal (atTime φ i g (t-b))
    let a := F.realScalar (atTime φ i g (t-b))
    vectorEval (2*s) (horiz F (transport φ i) T) (q*(t:ℝ)) = X.v t + u + P.rv m t ∧
    coeffEval (2*s) (vertical F (transport φ i) T) (q*(t:ℝ)) =
      X.w t + a + F.bracket.apply (X.v t) u + P.rwz m t +
      F.bracket.apply (X.v t + u) (P.rv m t) := by
  have hd : DegreeLE wt (2*s) T.orbit.log :=
    fun α h => T.orbit.degreeLE α ((show s ≤ 2*s by omega).trans_lt h)
  have he : realificationLieHom (transport φ i).toLieHom
      (eval (fun _ => q*t) T.orbit.log) =
      lieBCH s (lieBCH s (atTime φ i E (t-b)) (atTime φ i g (t-b)))
        (atTime φ i R (t-b)) := by
    rw [← atTime_aligned φ ha,atTime_mul,atTime_mul]
  dsimp only
  rw [horiz, vertical, show (q:ℝ)*t = ((q*t:ℚ):ℝ) by simp,
    orbitV_eval _ _ _ hd,orbitZ_eval _ _ _ hd,he]
  simp only [F.realHorizontal_BCH (show 1 ≤ s by omega), F.realScalar_BCH hs,
    (hP t).1,(hP t).2,slow_v,slow_w, and_self]

end ArrayChowla.Subdirect

namespace ArrayChowla.Terminal
open Subdirect

variable {s d h u v p q : ℕ} {G : Geometry s d} {A T : Nil G} {Q r : ℝ}

/-- The automorphism and the single right denominator are the only
    parameters left to select before the graph partition. -/
theorem Linked.raw (hl : Linked G h u v p q A T (MarkedGraph.width h Q) r)
    (F : Frame G.L d) (hF : F.Bounds G.model.basis r)
    (hh : 0 < h) (hQ : 0 < Q) (hq : Q ≤ q) (hs : 2 ≤ s)
    (hsr : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r) : Projected F h u p q A T Q r := by
  obtain ⟨b,hb,hb',_,_,K,g,hsplit,hA,hT,φ,hid,hφ,hψ⟩ := hl
  obtain ⟨E,w,R,m,rfl,hE,hm,hm',hR,hw⟩ := hsplit
  have hr := (Nat.cast_nonneg s).trans hsr
  have hH : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  let n := m * F.common φ G.model.basis
  have hn : 0 < n := Nat.mul_pos hm (F.common_pos _ _)
  refine ⟨φ,hφ,hψ,n^2,pow_pos hn _,denom_bound hr hm' (F.common_bound φ hr hd hF hφ),?_⟩
  obtain ⟨P,hP⟩ := right_factors F φ b false hm hR
  obtain ⟨P',hP'⟩ := right_factors F φ b true hm hR
  -- Project before cancelling the middle element. This keeps each
  -- error of degree at most s until a single pair of factors is multiplied.
  have he : Matches F.bracket s n (horiz F .refl A) (horiz F φ T)
      (vertical F .refl A) (vertical F φ T) p q
      (slow F φ false E b) (slow F φ true E b) P P' := by
    intro t
    have h₁ := endpoint (φ := φ) hs hA hP t
    have h₂ := endpoint (φ := φ) hs hT hP' t
    dsimp only at h₁ h₂
    rw [atTime_middle φ hid hw] at h₁
    exact ⟨_,_,h₁.1,h₂.1,h₁.2,h₂.2⟩
  refine he.raw hn ?_
  intro t ht
  have ht' : |t-b| ≤ 2 * MarkedGraph.width h Q :=
    shifted_near hQ hq hb hb' ht
  have h₁ := slow_bounded hH hE hr hd hF hφ false ht'
  have h₂ := slow_bounded hH hE hr hd hF hφ true ht'
  have h₃ := Factors.smooth_small F.bracket _ _ hF.bracket
    (windowCost_nonneg s d r) h₁ h₂
  have hbnd := final_bound hr hsr hd F.hk.le
  exact ⟨fun i => (h₃.1 i).trans hbnd,h₃.2.trans hbnd⟩

end ArrayChowla.Terminal
end
end
