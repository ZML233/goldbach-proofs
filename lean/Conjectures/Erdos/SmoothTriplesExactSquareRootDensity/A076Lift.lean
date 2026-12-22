import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A018MarkedArithmetic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A056Lift
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A057Lift

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Lift.Finish
/-! # Applying both mixing estimates to the last surviving graph -/

noncomputable section

namespace ArrayChowla.Lift

open Finset Filter ArrayChowla.Paths
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {E G : Edges α}
  {X φ ψ : α → ℝ} {P : Finset ℕ} {U W : Finset α} {V : ℕ → Finset α}
  {Y Q H t D σ β : ℝ} {k m : ℕ}

omit [Fintype α] [DecidableEq α] in
theorem Synchronized.larger (h : Synchronized G U X φ P k Y Q H t D σ)
    (hle : G ≤ E) (hu : U ⊆ W) : Synchronized E W X φ P k Y Q H t D σ := by
  obtain ⟨S,b,z,hb,hB,hS,hc,hz,hφ⟩ := h
  refine ⟨S,b,z,hb,hB,hS.trans hu,hc.trans ?_,hz,hφ⟩
  exact Nat.cast_le.mpr (sum_le_sum fun x _ => sum_le_sum fun y _ => card_le_card (hle x y))

theorem left_reserve (h : Design (1/Y) (kernel Y P E) U W V t D σ β)
    (hy : 0 < Y) (ht : t ≤ 1) (hs : 24 * σ ≤ t^3) :
    U ⊆ V 4 ∧ D/2 * Y + 2 * (σ*Y) ≤ U.card := by
  have ht0 := h.dpos.le.trans h.small
  have hl : t^3 ≤ t := by
    simpa only [pow_one] using pow_le_pow_of_le_one ht0 ht (show 1 ≤ 3 by decide)
  have hle : D/2 + 2*σ ≤ t := by linarith [h.small]
  refine ⟨?_,?_⟩
  · apply subset_trans _ (h.nested (Nat.zero_le 4))
    rw [h.start]
    exact subset_union_left
  rw [← mul_assoc,← add_mul]
  exact (mul_le_mul_of_nonneg_right hle hy.le).trans ((mass_ge hy).mp h.left)

/-- All remaining quantitative data at the terminal height. -/
structure LastScale (Y Q : ℝ) (P : Finset ℕ) (k : ℕ) : Prop where
  scale : Scale Y Q P.card
  exponent_small : 16 * (exponent k : ℝ) ≤ Real.log Y
  wide : 2 * width k ≤ Y
  loss : MixingSize P.card k

theorem LastScale.apply (h : LastScale Y Q P k) (hk : 0 < k)
    (hp : Positions E X P Y Q) (hH : 1 ≤ H)
    (hφ : Phase E ψ k (1 / (10*(m*H)))) (hm : Q^(rounds Y) ≤ (m:ℝ))
    (hψ : ∀ x, Near (m * ψ x - φ x) 0)
    (hd : Design (1/Y) (kernel Y P E) U W V t D σ β)
    (ht : t ≤ 1) (hs : 24 * σ ≤ t^3) (hσ : 0 < σ) (hβ : 0 < β)
    (hD : (P.card:ℝ)^(-(1:ℝ)/10) ≤ D/2)
    (htwist : TwistedMix E (V 4) P k (Y^(exponent k)) (residueError P.card) (residueCost k))
    (hspace : SpatialMix E (V 4) X P Y Q (width k) (locationError (width k) P.card) locationCost) :
    Synchronized E (V 4) X φ P k Y Q (1 / (10*H)) (maxDen k (D/2))
      (errorBound k (D/2)) (retained k (D/2)) := by
  have hy := hp.ypos
  have hm' := (pow_pos hp.qpos (rounds Y)).trans_le hm
  have hH' := zero_lt_one.trans_le hH
  have hP := Nat.cast_pos.mp h.scale.npos
  obtain ⟨hu,hU⟩ := left_reserve hd hy ht hs
  have hd' : 0 < D/2 := half_pos hd.dpos
  have hmin (x) (hx : x ∈ V 4) : D/2*(P.card : ℝ)^2 ≤ (row E (V 4) x).card :=
    (mul_le_mul_of_nonneg_right (half_le_self hd.dpos.le) (sq_nonneg _)).trans
      (design_minimum hy hP hd x hx)
  have hwalk := h.scale.walk_size _ (hp.card_bound (V 4))
  have hfinal := hp.high_lift hk hP hφ (by positivity)
    (fun x hx => h.scale.degree hD (hmin x hx)) hwalk
    (h.scale.power_bound k) (h.scale.small_error h.exponent_small hm hH)
    hd' hmin (design_reaches hy hP hβ hd) hu hU (by positivity)
    (h.scale.factors hD h.exponent_small) htwist (h.loss.residue_le hD)
    (maxDen_pos hk hd') le_rfl (h.loss.den_lt h.scale hD)
    h.wide locationCost_pos.le (h.loss.location_le h.scale hk hD) hspace
  have hret := hfinal.return_scale (fun x _ => hψ x)
  rw [show (m:ℝ) * (1/(10*(m*H))) = 1/(10*H) by field_simp] at hret
  exact hret

/-- Terminal statement including its coefficient and denominator constants. -/
def Terminal (Y Q : ℝ) (P : Finset ℕ) (k : ℕ) : Prop :=
  ∀ {α : Type*} [Fintype α] [DecidableEq α] {E : Edges α} {X φ ψ : α → ℝ}
    {U W : Finset α} {V : ℕ → Finset α} {H t D σ β : ℝ} {m : ℕ},
    Positions E X P Y Q → 1 ≤ H →
    Phase E ψ k (1 / (10*(m*H))) → Q^(rounds Y) ≤ (m:ℝ) →
    (∀ x, Near (m * ψ x - φ x) 0) →
    Design (1/Y) (kernel Y P E) U W V t D σ β →
    t ≤ 1 → 24 * σ ≤ t^3 → 0 < σ → 0 < β → (P.card:ℝ)^(-(1:ℝ)/10) ≤ D/2 →
    Synchronized E (V 4) X φ P k Y Q (1 / (10*H)) (maxDen k (D/2))
      (errorBound k (D/2)) (retained k (D/2))

open ErdosGRH ArrayChowla.PrimeTwist

theorem eventually_terminal (hGRH : DirichletLNonvanishingRightOfHalf) (hk : 0 < k) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      Terminal Y Q (dyadicPrimes Q) k := by
  filter_upwards [eventually_scale hGRH,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16 * (exponent k : ℝ))),
    eventually_ge_atTop (2*width k),
    eventually_counts hGRH (eventually_mixing_size k),
    eventually_twisted hGRH (exponent k) (Nat.cast_nonneg _),
    eventually_spatial hGRH] with Y hs hex hw hm htw hsp
  intro Q hq hu α inst dec E X φ ψ U W V H t D σ β m hp hH hφ hl hψ hd ht hs' hσ hβ hD
  have hlast : LastScale Y Q (dyadicPrimes Q) k := ⟨hs Q hq hu,hex,hw,hm Q hq hu⟩
  have hQ := hlast.scale
  have hN := Nat.cast_pos.mp hQ.npos
  refine hlast.apply hk hp hH hφ hl hψ hd ht hs' hσ hβ hD ?_ ?_
  · have hh := htw Q hQ.lower hQ.upper hN E X hp (V 4) k hk
    rw [Real.rpow_natCast] at hh
    exact hh
  exact hsp Q hQ.lower hQ.upper hN E X hp (V 4) (width k) (by unfold width cost; positivity)

end
end ArrayChowla.Lift
end

-- Chowla.MarkedGraph.Location
/-! # Locality and multiplicity of the cofactor overlaps -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
open ArrayChowla.Levels.Band

open ArrayChowla.Lift

variable {ι : Type*} {P U : Finset ℕ} {Q : ℝ}
  {X h M p q : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ}

theorem nat_sep (m n : ℕ) (h : m ≠ n) : 1 ≤ |(m:ℝ) - n| := by
  rcases lt_or_gt_of_ne h with lt | gt
  · have h₁ : (m:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt lt
    linarith only [h₁,neg_le_abs ((m:ℝ)-n)]
  · have h₁ : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt gt
    linarith only [h₁,le_abs_self ((m:ℝ)-n)]

theorem overlap_le (a : Scale X h Q) {x : ℕ} {u v : ℕ → ℂ}
    (hs : Supported x h u) (hu : UnitTest u) (hv : UnitTest v) (hq : Q ≤ q) :
    ‖overlap M u v p q‖ ≤ 2 * width h Q := by
  let S := (range M).filter fun t => u (q*t) ≠ 0
  have ht : ∑ t ∈ range M, pair u v p q t = ∑ t ∈ S, pair u v p q t := by
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hm'
    have he : u (q*m) = 0 := by
      by_contra hn
      exact hm' (mem_filter.mpr ⟨hm,hn⟩)
    simp [pair,he]
  have h₁ : ∀ t ∈ S, 0 ≤ (q:ℝ)*t-x ∧ (q:ℝ)*t-x ≤ h := by
    intro t ht
    obtain ⟨hl,hr⟩ := hs _ (mem_filter.mp ht).2
    exact ⟨sub_nonneg.mpr (by exact_mod_cast hl),
      (sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast hr.le))⟩
  have h₂ : ∀ t ∈ S, ∀ w ∈ S, |(t:ℝ)-w| ≤ width h Q := by
    intro t ht w hw
    have hq₀ := a.qpos
    rw [width,le_div_iff₀ hq₀,mul_comm]
    apply (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans
    rw [← abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q),← abs_mul,mul_sub,abs_le]
    constructor <;> linarith only [(h₁ t ht).1,(h₁ t ht).2,(h₁ w hw).1,(h₁ w hw).2]
  rw [overlap,ht]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _t ∈ S, (1:ℝ))
  · apply sum_le_sum
    intro t _
    rw [pair,norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans (hv _)
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply (separated_count S Nat.cast nat_sep (zero_le_one.trans a.wide) h₂).trans
  linarith only [a.wide]

theorem supported_loc {x y : ℕ} {u v : ℕ → ℂ}
    (a : Scale X h Q) (hu : Supported x h u) (hv : Supported y h v)
    (hp : (p:ℝ) ≤ 2*Q) (hq : (q:ℝ) ≤ 2*Q) (he : overlap M u v p q ≠ 0) :
    |p * position h x - q * position h y| ≤ Q/10 := by
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hx₁,hx₂⟩ := hu (q*t) (left_ne_zero_of_mul ht)
  have hv' : v (p*t) ≠ 0 := fun h => ht (by simp [pair,h])
  obtain ⟨hy₁,hy₂⟩ := hv _ hv'
  have hu₁ : (p:ℝ)*x ≤ p*(q*t:ℝ) := by exact_mod_cast Nat.mul_le_mul_left p hx₁
  have hu₂ : (p:ℝ)*(q*t:ℝ) ≤ p*(x+h:ℝ) := by exact_mod_cast Nat.mul_le_mul_left p hx₂.le
  have hv₁ : (q:ℝ)*y ≤ q*(p*t:ℝ) := by exact_mod_cast Nat.mul_le_mul_left q hy₁
  have hv₂ : (q:ℝ)*(p*t:ℝ) ≤ q*(y+h:ℝ) := by exact_mod_cast Nat.mul_le_mul_left q hy₂.le
  have hh := a.hpos
  have hc : 0 < (100:ℝ)*h := by positivity
  have hp₁ := mul_le_mul_of_nonneg_right hp hh.le
  have hq₁ := mul_le_mul_of_nonneg_right hq hh.le
  have h₁ := mul_pos a.qpos hh
  rw [position,position,← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hc,
    div_le_iff₀ hc,abs_le]
  constructor <;> linarith only [hu₁,hu₂,hv₁,hv₂,hp₁,hq₁,h₁]

def live (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) : Edges ι :=
  fun i l => (U ×ˢ U).filter (fun pq => overlap M (f i) (f l) pq.1 pq.2 ≠ 0)

theorem mem_live {i l : ι} : (p,q) ∈ live M U f i l ↔
    p ∈ U ∧ q ∈ U ∧ overlap M (f i) (f l) p q ≠ 0 := by
  simp [live,and_assoc]

theorem Blocks.positions (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (M : ℕ) :
    Positions (live M U f) (fun i => position h (z i)) U (height X h) Q := by
  have hh := a.hpos
  have ht : 0 < 100*(h:ℝ) := by positivity
  refine ⟨a.one.trans a.small,a.one,?_,?_,g.outer,g.band,?_,?_⟩
  · intro i
    obtain ⟨hi,hj⟩ := b.extent i
    unfold height position
    rw [← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hi) ht.le,
      div_le_div_of_nonneg_right (by exact_mod_cast hj.le) ht.le⟩
  · intro i l hne
    rw [position,position,← sub_div,abs_div,abs_of_pos ht,one_le_div ht]
    rcases b.sep _ _ hne with hl | hr
    · have h : (z i:ℝ)+100*h ≤ z l := by exact_mod_cast hl
      linarith only [h,neg_le_abs ((z i:ℝ)-z l)]
    · have h : (z l:ℝ)+100*h ≤ z i := by exact_mod_cast hr
      linarith only [h,le_abs_self ((z i:ℝ)-z l)]
  · intro i l p q he
    exact ⟨(mem_live.mp he).1,(mem_live.mp he).2.1⟩
  · intro i l p q he
    obtain ⟨hp,hq,hne⟩ := mem_live.mp he
    exact supported_loc a (hf _) (hf _) (g.band _ hp).2 (g.band _ hq).2 hne

theorem diag_iff {T : ι → ℝ} {Y : ℝ} {E : Edges ι} (hpos : Positions E T U Y Q)
    (hQ : Q ≤ Y) {i l : ι} (h : (p,q) ∈ E i l) : i = l ↔ p = q := by
  have he := hpos.loc h
  have hp := (hpos.band p (hpos.labels h).1).1
  have hq := hpos.qpos
  constructor
  · rintro rfl
    by_contra hne
    rw [← sub_mul,abs_mul,abs_of_pos (hpos.xpos i)] at he
    have h₁ := le_mul_of_one_le_left (hpos.xpos i).le (nat_sep p q hne)
    linarith only [he,h₁,(hpos.scale i).1,hQ,hq]
  · rintro rfl
    by_contra hne
    rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg p)] at he
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) p) (hpos.sep i l hne)
    linarith only [he,h₁,hp,hq]

end ArrayChowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Edges
/-! # Counting significant labelled overlaps and excluding the diagonal -/

noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
open ArrayChowla.Levels.Band

open ArrayChowla.Lift

variable {ι : Type*} {P U : Finset ℕ} {Q δ : ℝ}
  {X h M p q : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ} {i l : ι}

def strong (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) (δ : ℝ) : Edges ι :=
  fun i l => (live M U f i l).filter fun pq =>
    pq.1 ≠ pq.2 ∧ δ ≤ ‖overlap M (f i) (f l) pq.1 pq.2‖

def loops (E : Edges ι) : Edges ι :=
  fun i l => (E i l).filter fun pq => pq.1 = pq.2

theorem mem_strong : (p,q) ∈ strong M U f δ i l ↔
    (p,q) ∈ live M U f i l ∧ p ≠ q ∧ δ ≤ ‖overlap M (f i) (f l) p q‖ := by
  simp [strong]

theorem strong_sub : strong M U f δ ≤ live M U f :=
  fun _ _ => filter_subset ..

theorem overlap_symm (A B : ℕ → ℂ) (p q M : ℕ) :
    overlap M B A q p = conj (overlap M A B p q) := by
  simp only [overlap,pair,map_sum,map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem strong_balanced : Balanced (strong M U f δ) := by
  intro i l p q h
  obtain ⟨he,hpq,ht⟩ := mem_strong.mp h
  obtain ⟨hp,hq,hn⟩ := mem_live.mp he
  rw [mem_strong,mem_live,overlap_symm,RCLike.norm_conj]
  exact ⟨⟨hq,hp,by simpa using hn⟩,hpq.symm,ht⟩

variable [Fintype ι]

theorem count_max {E : Edges ι} {T : ι → ℝ} {Y : ℝ} (a : Positions E T U Y Q) :
    countEdges E univ univ ≤ 2*Y*(U.card:ℝ)^2 := by
  classical
  rw [count_rows]
  apply le_trans (b := ∑ _i : ι, (U.card:ℝ)^2)
  · exact sum_le_sum fun i _ => by exact_mod_cast a.labelling.row_le univ i
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (a.card_bound univ) (by positivity)

theorem loops_max {E : Edges ι} {T : ι → ℝ} {Y : ℝ} (a : Positions E T U Y Q) :
    countEdges (loops E) univ univ ≤ 2*Y*U.card := by
  classical
  rw [count_rows]
  have hr (i : ι) : (row (loops E) univ i).card ≤ U.card := by
    have hs : row (loops E) univ i ⊆ row E univ i := by
      rintro ⟨l,p,q⟩ h
      exact mem_row.mpr ⟨mem_univ _,(mem_filter.mp (mem_row.mp h).2).1⟩
    apply le_trans _ (card_image_le (s := U) (f := fun p => (p,p)))
    apply card_le_card_of_injOn Prod.snd _ ((a.labelling.row_inj _ _).mono hs)
    rintro ⟨l,p,q⟩ h
    obtain ⟨he,hpq⟩ := mem_filter.mp (mem_row.mp h).2
    exact mem_image.mpr ⟨p,(a.labels he).1,Prod.ext rfl hpq⟩
  apply le_trans (b := ∑ _i : ι, (U.card:ℝ))
  · exact sum_le_sum fun i _ => Nat.cast_le.mpr (hr i)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (a.card_bound univ) (by positivity)

theorem overlapSum_eq (M : ℕ) (U : Finset ℕ) (f : ι → ℕ → ℂ) :
    overlapSum M U f =
      ∑ i, ∑ l, ∑ pq ∈ live M U f i l, ‖overlap M (f i) (f l) pq.1 pq.2‖ := by
  unfold overlapSum
  rw [← sum_product']
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  symm
  apply sum_subset (filter_subset _ _)
  intro pq hp he
  have hn : overlap M (f i) (f l) pq.1 pq.2 = 0 := by
    by_contra h
    exact he (mem_filter.mpr ⟨hp,h⟩)
  simp [hn]

omit [Fintype ι] in theorem pair_sum_le (a : Scale X h Q)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 ≤ δ) (i l : ι) (M : ℕ) :
    (∑ pq ∈ live M U f i l, ‖overlap M (f i) (f l) pq.1 pq.2‖) ≤
      (live M U f i l).card * δ +
        (loops (live M U f) i l).card * (2 * width h Q) +
        (strong M U f δ i l).card * (2 * width h Q) := by
  let r := 2 * width h Q
  have hr : 0 ≤ r := by unfold r; linarith only [a.wide]
  let L := live M U f i l
  let H (pq : ℕ × ℕ) := pq.1 ≠ pq.2 ∧ δ ≤ ‖overlap M (f i) (f l) pq.1 pq.2‖
  apply le_trans (b := ∑ pq ∈ L, (δ + (if pq.1 = pq.2 then r else 0) +
      if H pq then r else 0))
  · refine sum_le_sum ?_
    rintro ⟨p,q⟩ hpq
    have hq := (mem_live.mp hpq).2.1
    have h₁ := overlap_le (M := M) (p := p) a (hf i) (hu i) (hu l) (g.band q hq).1
    change ‖overlap M (f i) (f l) p q‖ ≤ δ + (if p = q then r else 0) +
      if H (p,q) then r else 0
    by_cases ht : H (p,q)
    · rw [ite_eq_left ht]
      exact le_add_of_nonneg_of_le (add_nonneg hδ (by split <;> positivity)) h₁
    rw [ite_eq_right ht,add_zero]
    by_cases he : p = q
    · rw [ite_eq_left he]
      exact le_add_of_nonneg_of_le hδ h₁
    rw [ite_eq_right he,add_zero]
    exact (lt_of_not_ge fun h => ht ⟨he,h⟩).le
  · rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    exact le_rfl

theorem overlapSum_le (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 ≤ δ) (M : ℕ) :
    overlapSum M U f ≤ 2 * height X h * (U.card:ℝ)^2 * δ +
      2 * height X h * U.card * (2 * width h Q) +
      countEdges (strong M U f δ) univ univ * (2 * width h Q) := by
  have hs := b.positions a g hf M
  rw [overlapSum_eq]
  have ht := sum_le_sum (s := (univ : Finset ι)) fun i _ =>
    sum_le_sum (s := (univ : Finset ι)) fun l _ => pair_sum_le a g hf hu hδ i l M
  apply ht.trans
  have hw : 0 ≤ width h Q := zero_le_one.trans a.wide
  have h₁ := mul_le_mul_of_nonneg_right (count_max hs) hδ
  have h₂ := mul_le_mul_of_nonneg_right (loops_max hs) (show 0 ≤ 2*width h Q by positivity)
  simp only [sum_add_distrib,← sum_mul]
  simp only [countEdges,Nat.cast_sum] at h₁ h₂ ⊢
  exact add_le_add (add_le_add h₁ h₂) le_rfl

end ArrayChowla.MarkedGraph
end
end

-- Chowla.MarkedGraph.Graph
/-! # The dense symmetric graph of tests -/

-- A different signal can be used at each outer scale. A global instance
-- would identify those choices and make uniformity impossible to state.
noncomputable section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArrayChowla.MarkedGraph
open ArrayChowla.Levels.Band


open ArrayChowla.Lift

/-- Each edge labelled (p,q) at (i,l) correlates the q-dilate of i
against the p-dilate of l, on their common support. -/
structure Graph {ι : Type*} [Fintype ι] (E : Edges ι) (z : ι → ℕ)
    (f : ι → ℕ → ℂ) (U : Finset ℕ) (X h : ℕ) (Q δ : ℝ) : Prop where
  positions : Positions E (fun i => position h (z i)) U (height X h) Q
  balanced : Balanced E
  dense : δ * height X h * (U.card:ℝ)^2 ≤ countEdges E univ univ
  off : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → i ≠ l ∧ p ≠ q
  large : ∀ ⦃i l p q⦄, (p,q) ∈ E i l →
    δ * width h Q ≤ ‖overlap (length X Q) (f i) (f l) p q‖

variable {ι : Type*} [Fintype ι] {P U : Finset ℕ} {Q σ δ η κ : ℝ}
  {X h j : ℕ} {z : ι → ℕ} {f : ι → ℕ → ℂ}

theorem graph_of_overlap (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hn : 4 ≤ η^2 * U.card)
    (ha : 3 * η^2 * height X h * width h Q * (U.card:ℝ)^2 ≤
      overlapSum (length X Q) U f) :
    Graph (strong (length X Q) U f (η^2/4 * width h Q)) z f U X h Q (η^2/4) := by
  have hs := b.positions a g hf (length X Q)
  refine ⟨hs.sub strong_sub,strong_balanced,?_,?_,?_⟩
  · have hw : 0 < width h Q := zero_lt_one.trans_le a.wide
    have hy := a.ypos
    have ht := ha.trans (overlapSum_le a b g hf hu
      (show 0 ≤ η^2/4 * width h Q by positivity) _)
    apply le_of_mul_le_mul_right _ hw
    have h₁ := mul_le_mul_of_nonneg_right hn
      (show 0 ≤ height X h * width h Q * U.card by positivity)
    linarith only [ht,h₁,show 0 ≤ η^2 * height X h * width h Q * (U.card:ℝ)^2 by positivity]
  · intro i l p q he
    obtain ⟨h₁,h₂,_⟩ := mem_strong.mp he
    exact ⟨(diag_iff hs a.small h₁).not.mpr h₂,h₂⟩
  · exact fun _ _ _ _ he => (mem_strong.mp he).2.2


/-- A significant total over the vertices suffices for extraction.
No compatibility of the chosen phases across vertices is used. -/
theorem extract {rowTag : ℕ} [σ₀ : Signal rowTag] (act : Acts U) (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hη : 0 < η)
    (hb : η * X ≤ ∑ i, ‖score P U j h (z i) (f i)‖)
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (hk : 128 * κ ≤ η^2) (hn : 4 ≤ η^2 * U.card) :
    ∃ E, Graph E z f U X h Q (η^2/4) := by
  have : Nonempty ι := by
    by_contra! h
    have ht := a.xpos
    have h₁ : 0 < η * X := by positivity
    simpa using (not_le_of_gt h₁) (by simpa using hb)
  exact ⟨_, graph_of_overlap a b g hf hu hn (b.overlaps act a g hf hη hb ha hk)⟩

/-- Vertex density and a per-vertex lower bound in the sliding
normalization imply an explicit graph density. -/
theorem extract_per_vertex {rowTag : ℕ} [σ₀ : Signal rowTag] (act : Acts U) (a : Scale X h Q) (b : Blocks X h z)
    (g : Primes P U Q) (hf : ∀ i, Supported (z i) h (f i)) (hu : ∀ i, UnitTest (f i))
    (hδ : 0 < δ) (hσ : 0 < σ) (hv : δ * height X h ≤ Fintype.card ι)
    (hb : ∀ i, σ*h ≤ ‖score P U j h (z i) (f i)‖)
    (ha : Discrepancy P U j (length X Q) (step h Q) f κ)
    (hk : 128 * κ ≤ (δ * σ / 100)^2) (hn : 4 ≤ (δ * σ / 100)^2 * U.card) :
    ∃ E, Graph E z f U X h Q ((δ * σ / 100)^2/4) :=
  extract act a b g hf hu (by positivity) (score_lower a hδ hσ hv hb) ha hk hn

end ArrayChowla.MarkedGraph
end
end

-- Chowla.Forbidden.Graph
/-! # Removing forbidden labels from the actual graph of tests -/

noncomputable section
noncomputable section
open Finset ArrayChowla.Clusters ArrayChowla.Lift ArrayChowla.MarkedGraph
open scoped Classical
namespace ArrayChowla.Forbidden

variable {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ : ℝ}

private def banned (E : Edges ι) (B : ι → Finset ℕ) : Finset (Arc ι) :=
  univ.biUnion fun x => ((row E univ x).filter fun a =>
    a.2.1 ∈ B x ∨ a.2.2 ∈ B x).image (Prod.mk x)

private lemma mem_banned {x y : ι} {p q : ℕ} {B : ι → Finset ℕ} :
    (x,y,p,q) ∈ banned E B ↔ (p,q) ∈ E x y ∧ (p ∈ B x ∨ q ∈ B x) := by
  simp [banned]

private lemma banned_bound (a : Labelling E U) (B : ι → Finset ℕ) :
    ((banned E B).card : ℝ) ≤ 2 * (∑ i, ((B i).card : ℝ)) * U.card := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,mul_sum,sum_mul]
  refine sum_le_sum fun x _ => ?_
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  let S := (row E univ x).filter fun a => a.2.1 ∈ B x ∨ a.2.2 ∈ B x
  have hle := a.delete_cost univ x (B x) (B x) false S
    (filter_subset _ _) (fun z hz => (mem_filter.mp hz).2.imp_right Or.inl)
  apply (Nat.cast_le.mpr hle).trans
  simp only [Bool.toNat_false,add_zero,Nat.cast_mul,← two_mul]
  exact le_rfl

/-- A weighted cost bound suffices. This allows a few vertices to lose
every label, while all other vertices lose only the exceptional ones. -/
theorem prune (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ) (B : ι → Finset ℕ)
    (hb : 8 * (∑ i, ((B i).card : ℝ)) ≤ δ * height X h * U.card) :
    ∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      ∀ ⦃i l p q⦄, (p,q) ∈ E' i l → p ∉ B i ∧ q ∉ B i ∧ q ∉ B l ∧ p ∉ B l := by
  let D := banned E B
  have hsub := remove_le E D
  refine ⟨remove E D,hsub,⟨a.positions.sub hsub,a.balanced.remove D,?_,?_,?_⟩,?_⟩
  · have hc := banned_bound a.positions.labelling B
    have hd := remove_cost E D
    have he := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) U.card)
    change (D.card : ℝ) ≤ _ at hc
    linarith only [a.dense,hc,hd,he]
  · exact fun _ _ _ _ he => a.off (hsub _ _ he)
  · intro i l p q he
    have hq := a.positions.qpos
    exact (mul_le_mul_of_nonneg_right (half_le_self hδ)
      (show 0 ≤ MarkedGraph.width h Q by unfold MarkedGraph.width; positivity)).trans (a.large (hsub _ _ he))
  intro i l p q he
  obtain ⟨he',h₁,h₂⟩ := mem_remove.mp he
  have hx : ¬(p ∈ B i ∨ q ∈ B i) := fun hx => h₁ (mem_banned.mpr ⟨he',hx⟩)
  have hy : ¬(q ∈ B l ∨ p ∈ B l) := fun hy => h₂ (mem_banned.mpr ⟨a.balanced he',hy⟩)
  exact ⟨(not_or.mp hx).1,(not_or.mp hx).2,not_or.mp hy⟩

/-- Delete both directions at an exceptional set V and both labels at
both endpoints everywhere else. Cost is polynomial in the label bound. -/
theorem prune_outside (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ)
    (V : Finset ι) (B : ι → Finset ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hv : 16 * (V.card : ℝ) ≤ δ * height X h)
    (hk : 32 * K ≤ δ * U.card)
    (hb : ∀ i ∉ V, ((B i).card : ℝ) ≤ K) :
    ∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      ∀ ⦃i l p q⦄, (p,q) ∈ E' i l → i ∉ V ∧ l ∉ V ∧
        p ∉ B i ∧ q ∉ B i ∧ q ∉ B l ∧ p ∉ B l := by
  let C (i : ι) := if i ∈ V then U else B i
  have hc : (∑ i, ((C i).card : ℝ)) ≤ V.card * (U.card : ℝ) +
      (univ : Finset ι).card * K := by
    calc
      _ ≤ ∑ i, ((if i ∈ V then (U.card : ℝ) else 0) + K) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ V
        · simpa only [C,ite_eq_left hi] using le_add_of_nonneg_right (a := (U.card : ℝ)) hK
        simpa only [C,ite_eq_right hi,zero_add] using hb i hi
      _ = _ := by
        rw [sum_add_distrib,← sum_filter]
        simp
  have hmass : 8 * (∑ i, ((C i).card : ℝ)) ≤ δ * height X h * U.card := by
    have h₁ := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) U.card)
    have h₂ := mul_le_mul_of_nonneg_right hk a.positions.ypos.le
    have h₃ := mul_le_mul_of_nonneg_right (a.positions.card_bound univ) hK
    linarith only [hc,h₁,h₂,h₃]
  obtain ⟨E',hs,ha,he⟩ := prune a hδ C hmass
  refine ⟨E',hs,ha,?_⟩
  intro i l p q hm
  have ht := he hm
  obtain ⟨hp,hq⟩ := ha.positions.labels hm
  have hi : i ∉ V := fun hi => ht.1 (by simpa only [C,ite_eq_left hi] using hp)
  have hl : l ∉ V := fun hl => ht.2.2.1 (by simpa only [C,ite_eq_left hl] using hq)
  exact ⟨hi,hl,by simpa only [C,ite_eq_right hi,ite_eq_right hl] using ht⟩

end ArrayChowla.Forbidden
end
end

-- Chowla.Bipartition.Cut
/-! # A bipartition keeping directed comparisons -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace ArrayChowla.Bipartition
open Lift

variable {α : Type*} {E : Edges α} {x y : α} {p q : ℕ}

def forward (σ : α → Bool) (E : Edges α) : Edges α :=
  fun x y => if σ x = false ∧ σ y = true then E x y else ∅

theorem mem_forward {σ : α → Bool} :
    (p,q) ∈ forward σ E x y ↔ σ x = false ∧ σ y = true ∧ (p,q) ∈ E x y := by
  unfold forward
  split <;> simp_all

private def toggle (x : α) : Equiv.Perm (α → Bool) where
  toFun f i := if i = x then !(f i) else f i
  invFun f i := if i = x then !(f i) else f i
  left_inv f := by funext i; by_cases h : i=x <;> simp [h]
  right_inv f := by funext i; by_cases h : i=x <;> simp [h]

private theorem toggle_eval (x i : α) (f : α → Bool) :
    toggle x f i = if i = x then !(f i) else f i := rfl

variable [Fintype α]

private theorem average_pair (E : Edges α) (x y : α)
    (hoff : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ≠ y) :
    (∑ _σ : α → Bool, ((E x y).card : ℝ)) =
      4 * ∑ σ : α → Bool, ((forward σ E x y).card : ℝ) := by
  by_cases he : x=y
  · have h₀ : E x y = ∅ := eq_empty_iff_forall_notMem.mpr fun ⟨p,q⟩ hp => hoff hp he
    simp [forward,h₀]
  let f (σ : α → Bool) : ℝ := (forward σ E x y).card
  have ht (σ : α → Bool) :
      ((E x y).card:ℝ) =
        f σ + f (toggle x σ) + f (toggle y σ) + f (toggle x (toggle y σ)) := by
    cases hx : σ x <;> cases hy : σ y <;>
      simp [f,forward,toggle_eval,hx,hy,he,Ne.symm he]
  have h₁ := Equiv.sum_comp (toggle x) f
  have h₂ := Equiv.sum_comp (toggle y) f
  have h₃ := Equiv.sum_comp (toggle y) (fun σ => f (toggle x σ))
  change (∑ σ, f (toggle x (toggle y σ))) = ∑ σ, f (toggle x σ) at h₃
  rw [sum_congr rfl (fun σ _ => ht σ),sum_add_distrib,sum_add_distrib,sum_add_distrib]
  change (∑ σ, f σ) + _ + _ + _ = 4 * ∑ σ, f σ
  linarith

theorem exists_forward (E : Edges α) (hoff : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ≠ y) :
    ∃ σ : α → Bool, countEdges E univ univ ≤ 4 * countEdges (forward σ E) univ univ := by
  have havg : (∑ _σ : α → Bool, countEdges E univ univ) =
      ∑ σ : α → Bool, 4 * countEdges (forward σ E) univ univ := by
    simp only [countEdges,Nat.cast_sum,mul_sum]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum]
    exact average_pair E x y hoff
  obtain ⟨σ,_,hσ⟩ := exists_le_of_sum_le univ_nonempty havg.le
  exact ⟨σ,hσ⟩

/-- Reverse the comparison and swap the labels on the return edge. -/
def mirror (D : Edges α) : Edges α :=
  fun x y => D x y ∪ (D y x).image Prod.swap

omit [Fintype α] in
theorem mem_mirror : (p,q) ∈ mirror E x y ↔ (p,q) ∈ E x y ∨ (q,p) ∈ E y x := by
  rw [mirror,mem_union]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    obtain ⟨⟨u,v⟩,hu,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (v,u) = (p,q) from e)
    exact Or.inr hu
  rintro (h|h)
  · exact Or.inl h
  exact Or.inr (mem_image_of_mem Prod.swap h)

omit [Fintype α] in
theorem mirror_balanced (E : Edges α) : Balanced (mirror E) := by
  intro i j a b h
  exact mem_mirror.mpr (mem_mirror.mp h).symm

omit [Fintype α] in
theorem mirror_le {D : Edges α} (h : D ≤ E) (hb : Balanced E) : mirror D ≤ E := by
  rintro i j ⟨p,q⟩ h'
  rcases mem_mirror.mp h' with he|he
  · exact h _ _ he
  · exact hb (h _ _ he)

theorem doubled (E : Edges α) (σ : α → Bool) :
    countEdges (mirror (forward σ E)) univ univ = 2 * countEdges (forward σ E) univ univ := by
  have h (x y : α) : (mirror (forward σ E) x y).card =
      (forward σ E x y).card + (forward σ E y x).card := by
    have hd : Disjoint (forward σ E x y) ((forward σ E y x).image Prod.swap) := by
      refine disjoint_left.mpr ?_
      rintro ⟨p,q⟩ hf hb
      obtain ⟨⟨u,v⟩,hg,_⟩ := mem_image.mp hb
      have ht := mem_forward.mp hf
      have ht' := mem_forward.mp hg
      simp [ht.1] at ht'
    rw [mirror,card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective]
  simp only [countEdges,h,sum_add_distrib,Nat.cast_add,two_mul]
  rw [sum_comm (f := fun x y => (forward σ E y x).card)]

/-- There is a balanced subgraph made entirely of the retained directed
edges and their inverses. Its total count is at least half the directed
count before cutting. -/
theorem symmetrize {D : Edges α} (hb : Balanced E) (hs : D ≤ E)
    (hoff : ∀ ⦃x y p q⦄, (p,q) ∈ D x y → x ≠ y) :
    ∃ σ : α → Bool, ∃ E' : Edges α, E' ≤ E ∧ Balanced E' ∧
      countEdges D univ univ ≤ 2 * countEdges E' univ univ ∧
      ∀ ⦃x y p q⦄, (p,q) ∈ E' x y →
        (σ x = false ∧ σ y = true ∧ (p,q) ∈ D x y) ∨
        (σ y = false ∧ σ x = true ∧ (q,p) ∈ D y x) := by
  obtain ⟨σ,hσ⟩ := exists_forward D hoff
  have hf : forward σ D ≤ D := by
    rintro x y ⟨p,q⟩ hxy
    exact (mem_forward.mp hxy).2.2
  refine ⟨σ,_,mirror_le (hf.trans hs) hb,mirror_balanced _,?_,?_⟩
  · rw [doubled]
    linarith
  · intro x y p q h
    exact (mem_mirror.mp h).imp mem_forward.mp mem_forward.mp

end ArrayChowla.Bipartition
end
end

-- Chowla.Bipartition.Selection
/-! # Selecting a common rational comparison -/

noncomputable section
noncomputable section
open Finset
open scoped Classical

namespace ArrayChowla.Bipartition
open Lift

variable {α γ : Type*} [Fintype α] {E : Edges α} {C : Finset γ}

/-- An edge can have more than one admissible label. Overlap only
improves the sum of the counts. -/
theorem pigeonhole (E : Edges α) (h : 0 < countEdges E univ univ)
    (R : γ → α → α → ℕ → ℕ → Prop)
    (hr : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c ∈ C, R c x y p q) :
    ∃ c ∈ C, ∃ D : Edges α, D ≤ E ∧
      countEdges E univ univ ≤ C.card * countEdges D univ univ ∧
      ∀ ⦃x y p q⦄, (p,q) ∈ D x y → R c x y p q := by
  let G : γ → Edges α :=
    fun c x y => (E x y).filter (fun z => R c x y z.1 z.2)
  have hrow (x y : α) : ((E x y).card:ℝ) ≤ ∑ c ∈ C, ((G c x y).card:ℝ) := by
    have hsub : E x y ⊆ C.biUnion (fun c => G c x y) := by
      rintro ⟨p,q⟩ he
      obtain ⟨c,hc,hp⟩ := hr he
      exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨he,hp⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hsum : countEdges E univ univ ≤ ∑ c ∈ C, countEdges (G c) univ univ := by
    simp only [countEdges,Nat.cast_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun y _ => hrow x y
  have hn : C.Nonempty := by
    by_contra h₀
    rw [not_nonempty_iff_eq_empty.mp h₀,sum_empty] at hsum
    exact h.not_ge hsum
  obtain ⟨c,hc,hm⟩ := C.exists_max_image (fun d => countEdges (G d) univ univ) hn
  refine ⟨c,hc,G c,fun _ _ => filter_subset ..,hsum.trans ?_,
    fun _ _ _ _ hp => (mem_filter.mp hp).2⟩
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hm

/-- First fix the common label, then retain the directed crossing and
its mirror. The second other reverses both endpoint and labels. -/
theorem directed (h : 0 < countEdges E univ univ)
    (hb : Balanced E) (ho : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ≠ y)
    (R : γ → α → α → ℕ → ℕ → Prop)
    (hr : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c ∈ C, R c x y p q) :
    ∃ c ∈ C, ∃ σ : α → Bool, ∃ F : Edges α, F ≤ E ∧ Balanced F ∧
      countEdges E univ univ ≤ 2*C.card * countEdges F univ univ ∧
      ∀ ⦃x y p q⦄, (p,q) ∈ F x y →
        (σ x = false ∧ σ y = true ∧ R c x y p q) ∨
        (σ y = false ∧ σ x = true ∧ R c y x q p) := by
  obtain ⟨c,hc,D,hD,hd,hp⟩ := pigeonhole E h R hr
  obtain ⟨σ,F,hF,hf,hm,hr⟩ := symmetrize hb hD (fun x y _ _ he => ho (hD x y he))
  refine ⟨c,hc,σ,F,hF,hf,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg C.card)]
  intro x y p q he
  rcases hr he with ⟨ha,hb,hd⟩|⟨ha,hb,hd⟩
  · exact Or.inl ⟨ha,hb,hp hd⟩
  · exact Or.inr ⟨ha,hb,hp hd⟩

end ArrayChowla.Bipartition
end
end

-- Chowla.PrimeTwist.Delete
/-!
# Deleting all vertices with a local witness

An ordered pair of prime labels determines at most one neighbor of a given
vertex. On a balanced graph, deleting a vertex therefore costs at most twice
the number of ordered pairs of labels. If every sufficiently large induced
graph contains a witness, the full graph has many witnesses.
-/

noncomputable section
open Finset ArrayChowla.Lift
namespace ArrayChowla.PrimeTwist.Spectrum

variable {ι : Type*} {E : Edges ι} {P : Finset ℕ} {S : Finset ι}
  {Y T : ℝ}

private theorem mass_rows_le (h : Labelling E P) (U V : Finset ι) :
    countEdges E U V ≤ U.card * (P.card:ℝ)^2 := by
  classical
  rw [count_rows]
  calc
    _ ≤ ∑ _i ∈ U, (P.card:ℝ)^2 := sum_le_sum fun i _ => by exact_mod_cast h.row_le V i
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem mass_symm (h : Balanced E) (U V : Finset ι) :
    countEdges E U V = countEdges E V U := by
  unfold countEdges
  rw [sum_comm]
  exact congrArg Nat.cast (sum_congr rfl fun j _ => sum_congr rfl fun i _ => h.card i j)

private theorem mass_partition (E : Edges ι) (U V : Finset ι)
    (f : ι → Prop) [DecidablePred f] :
    countEdges E U V =
      countEdges E (U.filter f) V + countEdges E (U.filter fun i => ¬ f i) V := by
  unfold countEdges
  rw [← Nat.cast_add, sum_filter_add_sum_filter_not]

theorem delete_bound (hl : Labelling E P) (hb : Balanced E) (S : Finset ι)
    (f : ι → Prop) [DecidablePred f] :
    countEdges E S S ≤ 2 * (S.filter f).card * (P.card:ℝ)^2 +
      countEdges E (S.filter fun i => ¬ f i) (S.filter fun i => ¬ f i) := by
  let U := S.filter f
  let V := S.filter fun i => ¬ f i
  have h₁ : countEdges E S S = countEdges E U S + countEdges E V S :=
    mass_partition E S S f
  have h₂ : countEdges E V S = countEdges E U V + countEdges E V V :=
    (mass_symm hb V S).trans (mass_partition E S V f)
  change countEdges E S S ≤ 2 * U.card * (P.card:ℝ)^2 + countEdges E V V
  rw [h₁,h₂]
  linarith only [mass_rows_le hl U S,mass_rows_le hl U V]

/-- If every subset retaining at least a fraction `T⁻²` of the reference mass
contains a witness, there are at least `Y / T³` vertices with witnesses. -/
theorem many_of_supported (hl : Labelling E P) (hb : Balanced E)
    (ht : 2 ≤ T) (hm : Y * (P.card:ℝ)^2 ≤ T * countEdges E S S)
    (f : ι → Prop)
    (hs : ∀ U ⊆ S, Y * (P.card:ℝ)^2 ≤ T^2 * countEdges E U U → ∃ i ∈ U, f i) :
    ∃ V ⊆ S, Y ≤ T^3 * V.card ∧ ∀ i ∈ V, f i := by
  classical
  let U := S.filter fun i => ¬ f i
  let V := S.filter f
  have ht₀ : 0 ≤ T := by linarith
  have hu : T^2 * countEdges E U U < Y * (P.card:ℝ)^2 := by
    apply lt_of_not_ge
    intro h
    obtain ⟨i,hi,hf⟩ := hs U (filter_subset _ _) h
    exact (mem_filter.mp hi).2 hf
  have hu' : 2*T * countEdges E U U < Y * (P.card:ℝ)^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show 2*T ≤ T^2 by nlinarith) (by unfold countEdges; positivity)) hu
  have hd : countEdges E S S ≤ 2 * V.card * (P.card:ℝ)^2 + countEdges E U U :=
    delete_bound hl hb S f
  have hy : Y ≤ 4*T * V.card := by
    by_contra! hn
    linarith only [hm,hu',mul_le_mul_of_nonneg_left hd ht₀,
      mul_le_mul_of_nonneg_right hn.le (sq_nonneg (P.card:ℝ))]
  refine ⟨V, filter_subset _ _, hy.trans ?_, fun i hi => (mem_filter.mp hi).2⟩
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by nlinarith) ht₀

end ArrayChowla.PrimeTwist.Spectrum
end
