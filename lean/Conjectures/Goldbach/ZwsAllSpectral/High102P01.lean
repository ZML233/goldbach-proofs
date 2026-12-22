import Conjectures.Goldbach.ZwsAllSpectral.Common02
import Conjectures.Goldbach.ZwsAll.Batch02
import Conjectures.Goldbach.ZwsAll.Batch04
import Conjectures.Goldbach.ZwsAll.Batch06
import Conjectures.Goldbach.ZwsAll.Batch07
import Conjectures.Goldbach.ZwsAll.Batch08
import Conjectures.Goldbach.ZwsAll.Batch09
import Conjectures.Goldbach.ZwsAll.Batch10
import Conjectures.Goldbach.ZwsAll.Batch11
import Conjectures.Goldbach.ZwsAll.Batch16
import Conjectures.Goldbach.ZwsAll.Batch17
import Conjectures.Goldbach.ZwsAll.Batch18
import Conjectures.Goldbach.ZwsAll.Batch19
import Conjectures.Goldbach.ZwsAll.Batch24
import Conjectures.Goldbach.ZwsAll.Batch28
import Conjectures.Goldbach.ZwsAll.Batch30
import Conjectures.Goldbach.ZwsAll.Batch37
import Conjectures.Goldbach.ZwsAll.Batch40
import Conjectures.Goldbach.ZwsAll.Batch41
import Conjectures.Goldbach.ZwsAll.Batch44
import Conjectures.Goldbach.ZwsAll.BetaSharp
import Main
import Mathlib
import Conjectures.Goldbach.ZwsAllSpectral.Blend01
import Conjectures.Goldbach.ZwsAllSpectral.Reflect04

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace ChenTent
namespace Medium
section
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s : ℕ} {L : ℝ}
def num (i : ℕ) := 267 + i
def edge (L : ℝ) (i : ℕ) := L * (num i:ℝ)/3000
def raw (i : ℕ) := up
  ((logval 1000 (2000-num i)+up D 1000000000)*3000) (3000-num (i+1))
def rate (i : ℕ) : ℝ := raw i / (D:ℝ)
def cost (i : ℕ) := raw i * logval (num i) (num (i+1))
def charge (i : ℕ) : ℝ := (cost i:ℝ)/(D:ℝ)^2
def unit (L : ℝ) (q : ℕ) :=
  (log ((B L q - L/3)/(L/3)) + 1/1000000000) * L / B L q / q
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert :
    (List.range 733).all (fun i => decide (raw (i+1) ≤ raw i)) = true ∧
    ((List.range 733).map cost).sum + raw 0 * (up D 4000) =
      11386322765947370905698833704519 := by decide +kernel
end
section
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s : ℕ} {L : ℝ}
section
theorem rates (hi : i < 733) : rate (i+1) ≤ rate i := by
  have he := List.all_eq_true.mp cert.1 i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at he
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he) D_pos.le
theorem rate_pos (i : ℕ) : 0 ≤ rate i :=
  div_nonneg (Nat.cast_nonneg _) D_pos.le
theorem inc (i : ℕ) (hL : 250 ≤ L) : edge L i ≤ edge L (i+1) := by
  have h0 : 0 < L := by linarith
  unfold edge
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by unfold num; omega)) h0.le) (by norm_num)
theorem start (L : ℝ) : edge L 0 = 0.089*L := by norm_num [edge,num]; ring
theorem finish (L : ℝ) : edge L 733 = L/3 := by norm_num [edge,num]; ring
set_option maxHeartbeats 5000000 in
theorem delta (hL : 250 ≤ L) (i : ℕ) :
    rate i * (log (edge L (i+1)/(0.089*L)) - log (edge L i/(0.089*L))) ≤ charge i := by
  have h0 : 0 < L := by linarith
  have h₁ : 0 < edge L i := by unfold edge num; positivity
  have h₂ : 0 < edge L (i+1) := by unfold edge num; positivity
  have h₃ : 0 < (num i:ℝ) := by unfold num; positivity
  rw [←log_div (by positivity) (by positivity),div_div_div_cancel_right₀ (by positivity)]
  have he : edge L (i+1)/edge L i = (num (i+1):ℝ)/num i := by
    unfold edge
    field_simp
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left
    (logval_bound (by unfold num; omega) (by unfold num; omega)) (rate_pos i))
  rw [rate,div_mul_div_comm,charge,cost,Nat.cast_mul,pow_two]
end
section
lemma eq_cost_any (f : ℕ → ℕ) (c : ℝ) (k : ℕ) : ∑ i ∈ range k, (f i:ℝ)/c =
    (((List.range k).map f).sum:ℝ)/c := by
  have e (m : ℕ) : ∑ i ∈ range m, f i = ((List.range m).map f).sum := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih, List.range_succ]; simp
  rw [←sum_div,←Nat.cast_sum,e]
lemma eq_cost (k : ℕ) : ∑ i ∈ range k, charge i =
    (((List.range k).map cost).sum:ℝ)/(D:ℝ)^2 := eq_cost_any cost ((D:ℝ)^2) k
lemma raw_init : rate 0 * 0.00025 ≤ ((raw 0 * up D 4000 : ℕ):ℝ) / (D:ℝ)^2 := by
  have hu := up_bound (a:=D) (b:=4000) (by norm_num)
  have hp : 0.00025 ≤ (up D 4000:ℝ)/D := by
    rw [le_div_iff₀ D_pos]
    push_cast at hu
    linarith only [hu]
  refine (mul_le_mul_of_nonneg_left hp (rate_pos 0)).trans_eq ?_
  rw [rate,div_mul_div_comm,Nat.cast_mul,pow_two]
theorem price_aux (k m : ℕ) (he : ((List.range k).map cost).sum + raw 0 * up D 4000 = m) :
    rate 0 * 0.00025 + ∑ i ∈ range k, charge i ≤ (m:ℝ)/(D:ℝ)^2 := by
  rw [eq_cost,← he,Nat.cast_add,add_div]
  rw [add_comm (rate 0 * 0.00025)]
  exact add_le_add le_rfl raw_init
theorem price :
    rate 0 * 0.00025 + ∑ i ∈ range 733, charge i ≤ 0.5615 := by
  have hl : (↑(11386322765947370905698833704519:ℕ):ℝ)/(D:ℝ)^2 ≤ 0.5615 := by norm_num [D]
  exact (price_aux _ _ cert.2).trans hl
end
section
set_option maxHeartbeats 5000000 in
lemma box (hL : 250 ≤ L) (hi : i < 733)
    (hl : edge L i < log q) (hu : log q ≤ edge L (i+1)) :
    unit L q ≤ rate i * (1/(q:ℝ)) := by
  have hn : num i ≤ 999 := by unfold num; omega
  have hn' : num (i+1) ≤ 1000 := by unfold num; omega
  have h0 : 0 < L := by linarith
  have h₁ : 0 < L/3 := by linarith
  have hx : (num (i+1):ℝ) ≤ 1000 := by exact_mod_cast hn'
  have hq : log q ≤ L/3 := by
    unfold edge at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hx h0.le]
  have hb : 0 < B L q := by unfold B; linarith
  have ht : (B L q - L/3)/(L/3) ≤ (↑(2000-num i:ℕ):ℝ)/1000 := by
    rw [Nat.cast_sub (show num i ≤ 2000 by omega),Nat.cast_ofNat,div_le_div_iff₀ h₁ (by norm_num)]
    unfold B
    unfold edge at hl
    linarith only [hl]
  have hp : 0 < (B L q - L/3)/(L/3) := div_pos (by unfold B; linarith) h₁
  have hg : log ((B L q - L/3)/(L/3)) ≤ (logval 1000 (2000-num i):ℝ)/D := by
    apply (log_le_log hp ht).trans
    simpa using logval_bound (a:=1000) (b:=2000-num i) (by decide) (by omega)
  have hd : (1:ℝ)/1000000000 ≤ (up D 1000000000:ℝ)/D := by
    rw [div_le_div_iff₀ (by norm_num) D_pos,one_mul,mul_comm]
    have hh := up_bound (a:=D) (b:=1000000000) (by norm_num)
    rw [div_le_iff₀ (by norm_num)] at hh
    simpa [mul_comm] using hh
  have hv := up_bound (a:=(logval 1000 (2000-num i)+up D 1000000000)*3000)
    (b:=3000-num (i+1)) (by exact_mod_cast (show 0 < 3000-num (i+1) by omega))
  change _ ≤ (raw i : ℝ) at hv
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < 3000-num (i+1) by omega))] at hv
  push_cast [Nat.cast_sub (show num (i+1) ≤ 3000 by omega)] at hv
  have hr : (log ((B L q - L/3)/(L/3)) + 1/1000000000) * 3000 ≤
      rate i * (3000 - num (i+1)) := by
    refine (mul_le_mul_of_nonneg_right (add_le_add hg hd)
      (by norm_num : (0:ℝ) ≤ 3000)).trans ?_
    rw [rate,←add_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hv D_pos.le
  have h₂ : L * (3000 - num (i+1)) ≤ 3000 * B L q := by
    unfold edge at hu
    unfold B
    linarith only [hu]
  have h₃ : 0 ≤ rate i := div_nonneg (Nat.cast_nonneg _) D_pos.le
  unfold unit
  rw [←div_eq_mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left hr h0.le,mul_le_mul_of_nonneg_left h₂ h₃]
lemma endpoint {u : ℝ} (h : 22 ≤ u) : u * exp (-u/2) ≤ 0.001 := by
  have hp : (22000:ℝ) ≤ exp 11 := by
    calc
      _ ≤ (2.7:ℝ)^11 := by norm_num
      _ ≤ (exp 1)^11 := by gcongr; linarith only [exp_one_gt_d9]
      _ = _ := by rw [←exp_nat_mul]; norm_num
  have hh : u / 22 ≤ exp (u/2-11) := by linarith [add_one_le_exp (u/2-11)]
  have he := mul_le_mul hp hh (by linarith) (exp_pos _).le
  rw [←exp_add,show 11+(u/2-11)=u/2 by ring] at he
  rw [neg_div,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [he]
end
section
def under (L : ℝ) (S : Finset ℕ) (i : ℕ) := S.filter fun p : ℕ => log p ≤ edge L i
def mass (L : ℝ) (S : Finset ℕ) (i : ℕ) := ∑ p ∈ under L S i, 1/(p:ℝ)
def target (L : ℝ) (S : Finset ℕ) (i : ℕ) := ∑ p ∈ under L S i, unit L p
def spare (L : ℝ) (S : Finset ℕ) (i : ℕ) :=
  log (edge L i/(0.089*L)) + 0.00025 - mass L S i
variable {S : Finset ℕ}
set_option maxHeartbeats 5000000 in
lemma spare_pos (g : GRH) (hL : 250 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p)
    (i : ℕ) : 0 ≤ spare L S i := by
  have h₀ : 0 < L := by linarith
  have hu : 22 ≤ 0.089*L := by linarith
  have hv : 0.089*L ≤ edge L i := by
    rw [← start]
    exact monotone_nat_of_le_succ (fun k => inc k hL) (Nat.zero_le _)
  have hh := SignedReflection.Reciprocal.t2 g (by linarith : 15 ≤ 0.089*L) hv (under L S i)
    (fun p hp => by
      obtain ⟨hm,hu⟩ := mem_filter.mp hp
      obtain ⟨hpr,hp'⟩ := hs p hm
      have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      exact ⟨hpr,(le_log_iff_exp_le h₁).mp hp'.le,(log_le_iff_le_exp h₁).mp hu⟩)
  unfold spare mass
  linarith only [hh,endpoint hu,endpoint (hu.trans hv)]
lemma box_sum (hL : 250 ≤ L) (hi : i < 733) (S : Finset ℕ) :
    target L S (i+1) - target L S i ≤ rate i * (mass L S (i+1) - mass L S i) := by
  simp only [target, mass, under, sum_filter, ← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro q _
  by_cases hq : log q ≤ edge L i
  · simp [hq,hq.trans (inc _ hL)]
  by_cases hq' : log q ≤ edge L (i+1)
  · simpa [hq,hq'] using box (q:=q) hL hi (lt_of_not_ge hq) hq'
  simp [hq,hq']
set_option maxHeartbeats 5000000 in
lemma grid_step (g : GRH) (hL : 250 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p)
    (k : ℕ) (hk : k ≤ 733) :
    target L S k + rate k * spare L S k ≤
      rate 0 * 0.00025 + ∑ i ∈ range k, charge i := by
  induction k with
  | zero =>
    have he : under L S 0 = ∅ := by
      rw [under,start]
      exact filter_eq_empty_iff.mpr fun p hp => (hs p hp).2.not_ge
    have hh : 0.089 * L ≠ 0 := by linarith
    simp [target,spare,mass,he,start,div_self hh]
  | succ k ih =>
    have hi : k < 733 := hk
    have h₀ := mul_le_mul_of_nonneg_right (rates hi) (spare_pos g hL hs (k+1))
    apply le_trans (add_le_add le_rfl h₀)
    rw [sum_range_succ]
    have h₁ := ih hi.le
    unfold spare at h₁ ⊢
    linarith only [h₁,box_sum hL hi S,delta hL k]
theorem grid (g : GRH) (hL : 250 ≤ L) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p ∧ log p ≤ L/3) :
    ∑ q ∈ S, unit L q ≤ rate 0 * 0.00025 + ∑ i ∈ range 733, charge i := by
  have hr : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p :=
    fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩
  have htt : under L S 733 = S := by
    rw [under,finish]
    exact filter_true_of_mem fun p hp => (hs p hp).2.2
  have hm := grid_step g hL hr 733 le_rfl
  have h := (le_add_of_nonneg_right (mul_nonneg (rate_pos _) (spare_pos g hL hr 733))).trans hm
  rwa [target,htt] at h
end
end
end Medium
section
open Finset Real ArithmeticFunction DirichletCharacter
open SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
open scoped Classical
variable {N X n d f : ℕ}
lemma center_sum [NeZero d] (hc : N.Coprime d) (X : ℕ) :
    (∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * center X χ.conductor) =
      2 * (X:ℂ) := by
  have hu := (ZMod.isUnit_iff_coprime N d).mpr hc
  have hi : IsUnit (N : ZMod d)⁻¹ := by
    have h : IsUnit ((N:ℤ) : ZMod d) := by simpa using hu
    simpa using ZMod.isUnit_inv h
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · rw [MulChar.one_apply hi]
    simp [center,conductor_one]
  · intro χ _ hn
    have hne := mt eq_one_iff_conductor_eq_one.mpr hn
    simp [center,hne]
def mass (N d : ℕ) : ℝ := ap N d (clean N (N/4))
end
namespace Late
section
open Real
variable {a u x : ℝ} {N p : ℕ}
structure Band (a : ℝ) : Prop where
  lo : 0.24999 ≤ a
  hi : a ≤ 1/4
theorem Band.pos (ha : Band a) : 0 < a := by linarith only [ha.lo]
def alpha (N : ℕ) : ℝ := ((N/4 : ℕ) : ℝ) / N
theorem band (hn : 100000 ≤ N) : Band (alpha N) := by
  have h₁ : (N:ℝ) ≤ 4*((N/4 : ℕ) : ℝ) + 3 := by exact_mod_cast (show N ≤ 4*(N/4)+3 by omega)
  have h₂ : 4*((N/4 : ℕ) : ℝ) ≤ (N:ℝ) := by exact_mod_cast (show 4*(N/4) ≤ N by omega)
  have h₃ : (100000:ℝ) ≤ N := by exact_mod_cast hn
  have h₄ : (0:ℝ)<N := by linarith only [h₃]
  exact ⟨(le_div_iff₀ h₄).mpr (by linarith only [h₁,h₃]),
    (div_le_iff₀ h₄).mpr (by linarith only [h₂])⟩
def shape (u : ℝ) := u * max 0 (min (u-1) (3-u)) / 3
def H (a x : ℝ) := shape ((1-x)/a)
theorem shape_left (hu : 1 ≤ u) (hv : u ≤ 2) : shape u = u*(u-1)/3 := by
  rw [shape,min_eq_left (by linarith),max_eq_right (by linarith)]
theorem shape_right (hu : 2 ≤ u) (hv : u ≤ 3) : shape u = u*(3-u)/3 := by
  rw [shape,min_eq_right (by linarith),max_eq_right (by linarith)]
theorem shape_zero (hu : u ≤ 1 ∨ 3 ≤ u) : shape u = 0 := by
  have hm : min (u-1) (3-u) ≤ 0 := by
    rcases hu with h|h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  rw [shape,max_eq_left hm,mul_zero,zero_div]
theorem shape_bounds (u : ℝ) : 0 ≤ shape u ∧ shape u ≤ 2/3 := by
  by_cases h : u ≤ 1 ∨ 3 ≤ u
  · rw [shape_zero h]
    norm_num
  push Not at h
  rcases le_total u 2 with hu|hu
  · rw [shape_left h.1.le hu]
    constructor
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u+1 by linarith)]
  rw [shape_right hu h.2.le]
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ u-1 by linarith)]
theorem H_bounds (a x : ℝ) : 0 ≤ H a x ∧ H a x ≤ 2/3 := shape_bounds _
theorem H_supp (ha : Band a) (hx : H a x ≠ 0) : 1-3*a < x ∧ x < 1-a := by
  have h₁ : ¬ ((1-x)/a ≤ 1 ∨ 3 ≤ (1-x)/a) := fun h => hx (shape_zero h)
  push Not at h₁
  constructor
  · linarith only [(div_lt_iff₀ ha.pos).mp h₁.2]
  · linarith only [(lt_div_iff₀ ha.pos).mp h₁.1]
theorem H_range (ha : Band a) (hx : H a x ≠ 0) : 1/4 ≤ x ∧ x ≤ 0.751 := by
  obtain ⟨hl,hr⟩ := H_supp ha hx
  constructor <;> linarith only [ha.hi,ha.lo,hl,hr]
theorem H_continuous (a : ℝ) : Continuous (H a) := by unfold H shape; fun_prop
set_option maxHeartbeats 5000000 in
theorem H_row (hn : 4 ≤ N) (hp : p ≤ N) :
    H (alpha N) (↑(N-p:ℕ)/(N:ℝ)) = tent (N/4) p / 3 := by
  have hx : 0 < N/4 := by omega
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hX : (0:ℝ) < ((N/4:ℕ):ℝ) := by positivity
  rw [H,Nat.cast_sub hp,alpha,show (1-((N:ℝ)-p)/N) / (((N/4:ℕ):ℝ)/N)
    = (p:ℝ)/((N/4:ℕ):ℝ) by field_simp; ring]
  by_cases h : p ≤ N/4 ∨ 3*(N/4) ≤ p
  · rw [tent_zero hx h,zero_div]
    apply shape_zero
    rcases h with h|h
    · exact Or.inl ((div_le_one hX).mpr (by exact_mod_cast h))
    · exact Or.inr ((le_div_iff₀ hX).mpr (by exact_mod_cast h))
  push Not at h
  by_cases hz : p < 2*(N/4)
  · rw [tent_left hx h.1.le hz,shape_left ((one_le_div hX).mpr (by exact_mod_cast h.1.le))
        ((div_le_iff₀ hX).mpr (by exact_mod_cast hz.le))]
  rw [tent_right hx (not_lt.mp hz) h.2,shape_right ((le_div_iff₀ hX).mpr
      (by exact_mod_cast (not_lt.mp hz))) ((div_le_iff₀ hX).mpr (by exact_mod_cast h.2.le))]
def cap (b x : ℝ) := if 0 < x then (1-x) * max 0 (b-x) else 0
set_option maxHeartbeats 5000000 in
theorem shape_hats (u : ℝ) : shape u =
    u*(max 0 (u-1)-2*max 0 (u-2)+max 0 (u-3))/3 := by
  rcases le_total u 1 with h₁|h₁
  · rw [shape_zero (Or.inl h₁),max_eq_left (by linarith : u-1 ≤ 0),
      max_eq_left (by linarith : u-2 ≤ 0),max_eq_left (by linarith : u-3 ≤ 0)]
    ring
  rcases le_total u 2 with h₂|h₂
  · rw [shape_left h₁ h₂,max_eq_right (by linarith : 0 ≤ u-1),
      max_eq_left (by linarith : u-2 ≤ 0),max_eq_left (by linarith : u-3 ≤ 0)]
    ring
  rcases le_total u 3 with h₃|h₃
  · rw [shape_right h₂ h₃,max_eq_right (by linarith : 0 ≤ u-1),
      max_eq_right (by linarith : 0 ≤ u-2),max_eq_left (by linarith : u-3 ≤ 0)]
    ring
  rw [shape_zero (Or.inr h₃),max_eq_right (by linarith : 0 ≤ u-1),
    max_eq_right (by linarith : 0 ≤ u-2),max_eq_right (by linarith : 0 ≤ u-3)]
  ring
set_option maxHeartbeats 5000000 in
theorem H_caps (ha : Band a) (x : ℝ) : H a x =
    (cap (1-a) x - 2*cap (1-2*a) x + cap (1-3*a) x) / (3*a^2) := by
  by_cases hx : 0 < x
  · have h₀ := ha.pos
    have he (j : ℝ) : max 0 ((1-x)/a - j) = max 0 (1-j*a-x) / a := by
      rw [show (1-x)/a-j = (1-j*a-x)/a by field_simp; ring]
      rcases le_total 0 (1-j*a-x) with h|h
      · rw [max_eq_right h,max_eq_right (div_nonneg h h₀.le)]
      rw [max_eq_left h,max_eq_left (div_nonpos_of_nonpos_of_nonneg h h₀.le),zero_div]
    simp only [H,shape_hats,he,cap,hx,ite_true,one_mul]
    field_simp
  have hz : H a x = 0 := by
    by_contra h
    linarith only [(H_range ha h).1,hx]
  simp [hz,cap,hx]
end
section
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered.Cell
variable {f g : ℝ → ℂ} {a b c d : ℝ}
structure Envelope (f : ℝ → ℂ) (c : ℝ) : Prop where
  decay : Decay f
  bound : ∀ t : ℝ, ‖mellin f (line t)‖ ≤ c * (t^2+15/4)⁻¹
theorem Envelope.relax (h : Envelope f c) (hcd : c ≤ d) : Envelope f d :=
  ⟨h.decay,fun t => (h.bound t).trans (mul_le_mul_of_nonneg_right hcd (by positivity))⟩
theorem Envelope.sub (h : Envelope f c) (k : Envelope g d) :
    Envelope (fun x => f x - g x) (c+d) := by
  refine ⟨h.decay.sub k.decay,fun t => ?_⟩
  rw [(hasMellin_sub (h.decay.direct t) (k.decay.direct t)).2,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.bound t) (k.bound t))
theorem Envelope.mul (h : Envelope f c) (ha : 0 ≤ a) :
    Envelope (fun x => (a:ℂ) * f x) (a*c) := by
  refine ⟨h.decay.mul _,fun t => ?_⟩
  have he := (hasMellin_const_smul (h.decay.direct t) (a:ℂ)).2
  simp only [smul_eq_mul] at he
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bound t) ha
theorem Envelope.scale (h : Envelope f c) (hb : 0 < b) :
    Envelope (fun x => f (b⁻¹*x)) (√b*c) := by
  refine ⟨h.decay.scale (inv_pos.mpr hb),fun t => ?_⟩
  rw [mellin_comp_mul_left f _ (inv_pos.mpr hb),smul_eq_mul,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr hb)]
  have hs : b⁻¹ ^ (-line t).re = √b := by
    rw [show (-line t).re = -(1/2:ℝ) by simp [line],Real.inv_rpow hb.le,
      Real.rpow_neg hb.le,inv_inv,Real.sqrt_eq_rpow]
  rw [hs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bound t) (sqrt_nonneg _)
theorem zero_decay (t : ℝ) : ‖rational 0 t‖ ≤ 5 * (t^2+15/4)⁻¹ := by
  have hl : t^2+15/4 ≤ 5*‖denom 0 t‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [denom,norm_mul,mul_pow,mul_pow,shift_sq,shift_sq]
    push_cast
    nlinarith [sq_nonneg t, sq_nonneg (t^2)]
  have h₀ := norm_pos_iff.mpr (denom_ne 0 t)
  have h₁ : 0 < t^2+15/4 := by positivity
  rw [rational,norm_inv]
  field_simp
  linarith only [hl]
set_option maxHeartbeats 5000000 in
theorem envelope_zero : Envelope (basis 0) 5 := by
  have h (t : ℝ) : ‖mellin (basis 0) (line t)‖ ≤ 5 * (t^2+15/4)⁻¹ := by
    rw [(basis_value 0 t).2]
    exact zero_decay t
  refine ⟨⟨fun t => (basis_value 0 t).1,?_⟩,h⟩
  have hc : Continuous (fun t => mellin (basis 0) (line t)) := by
    simp_rw [(basis_value 0 _).2]
    refine Continuous.inv₀ ?_ (fun t => mul_ne_zero (shift_ne _ _) (shift_ne _ _))
    unfold shift line
    fun_prop
  refine (integrable_inv_one_add_sq.const_mul 5).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => (h t).trans ?_)
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by linarith)) (by norm_num)
theorem envelope_one : Envelope (basis 1) 1 := by
  refine ⟨basis_decay le_rfl,fun t => ?_⟩
  rw [one_mul,(basis_value 1 t).2]
  exact first_decay t
set_option maxHeartbeats 5000000 in
theorem cap_basis (hb : 0 < b) (x : ℝ) : (cap b x : ℂ) =
    (b:ℂ) * (basis 0 (b⁻¹*x) - (b:ℂ) * basis 1 (b⁻¹*x)) := by
  by_cases hx : 0 < x ∧ x ≤ b
  · have ht : b⁻¹*x ∈ Set.Ioc (0:ℝ) 1 := by
      rw [inv_mul_eq_div]
      exact ⟨div_pos hx.1 hb,(div_le_one hb).mpr hx.2⟩
    simp only [cap,hx.1,ite_true,max_eq_right (sub_nonneg.mpr hx.2),basis,
      mode,Set.indicator_of_mem ht]
    push_cast
    have hb' : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    field_simp
  have ht : b⁻¹*x ∉ Set.Ioc (0:ℝ) 1 := by
    rw [inv_mul_eq_div]
    exact fun h => hx ⟨(div_pos_iff_of_pos_right hb).mp h.1,(div_le_one hb).mp h.2⟩
  have hz : cap b x = 0 := by
    unfold cap
    split
    · rename_i h
      rw [max_eq_left (sub_nonpos.mpr (not_le.mp (fun he => hx ⟨h,he⟩)).le),mul_zero]
    rfl
  simp [hz,basis,mode,ht]
theorem envelope_cap (hb : 0 < b) (hb' : b ≤ 1) :
    Envelope (fun x => (cap b x : ℂ)) (6*b) := by
  have hb₁ : √b ≤ 1 := by rw [Real.sqrt_le_iff]; exact ⟨by norm_num,by simpa using hb'⟩
  have he := (((envelope_zero.sub (envelope_one.mul hb.le)).scale hb).mul hb.le)
  simp_rw [cap_basis hb]
  refine he.relax ?_
  rw [mul_comm 6]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) hb₁).trans
    (by linarith only [hb'])) hb.le
set_option maxHeartbeats 5000000 in
theorem envelope_H (ha : Band a) :
    Envelope (fun x => (H a x : ℂ)) 100 := by
  have h₀ := ha.pos
  have h₁ := envelope_cap (b:=1-a) (by linarith only [ha.hi]) (by linarith)
  have h₂ := envelope_cap (b:=1-2*a) (by linarith only [ha.hi]) (by linarith)
  have h₃ := envelope_cap (b:=1-3*a) (by linarith only [ha.hi]) (by linarith)
  have h := (h₁.sub ((h₂.mul (a:=2) (by norm_num)).sub h₃)).mul
    (a:=(3*a^2)⁻¹) (by positivity)
  have he (x : ℝ) : (H a x:ℂ) = (((3*a^2)⁻¹:ℝ):ℂ) *
      ((cap (1-a) x:ℂ) - ((↑(2:ℝ):ℂ) * cap (1-2*a) x - cap (1-3*a) x)) := by
    rw [H_caps ha]
    push_cast
    ring
  simp_rw [he]
  refine h.relax ?_
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
  nlinarith only [ha.lo,sq_nonneg (a - 0.24999)]
theorem scaled_H (ha : Band a) (N : ℕ) (hn : 0 < N) :
    Envelope (fun x => (H a (x/N):ℂ)) (√N*100) := by
  simp_rw [div_eq_inv_mul]
  exact (envelope_H ha).scale (Nat.cast_pos.mpr hn)
end
namespace Sharp
section
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered.Cell
section
variable {a b : ℝ}
def power (b t : ℝ) : ℂ := (b:ℂ) * ((↑(b⁻¹):ℂ) ^ (-line t))
def factor (b t : ℝ) : ℂ := (1-(b:ℂ)) * line t + 2
def piece (b t : ℝ) : ℂ := power b t * factor b t
def total (a t : ℝ) : ℂ :=
  piece (1-a) t - ((2:ℂ) * piece (1-2*a) t - piece (1-3*a) t)
theorem norm_power (hb : 0 < b) (t : ℝ) : ‖power b t‖ = b*√b := by
  rw [power,norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.le,
    Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr hb)]
  rw [show (-line t).re = -(1/2:ℝ) by simp [line],Real.inv_rpow hb.le,
    Real.rpow_neg hb.le,inv_inv,Real.sqrt_eq_rpow]
theorem power_zero (hb : 0 < b) : power b 0 = ((b*√b:ℝ):ℂ) := by
  rw [power,show -line 0 = ((↑(-(1/2):ℝ)):ℂ) by simp [line],
    ←Complex.ofReal_cpow (inv_pos.mpr hb).le, Real.inv_rpow hb.le,
    Real.rpow_neg hb.le,inv_inv,Real.sqrt_eq_rpow,Complex.ofReal_mul]
theorem line_sq (t : ℝ) : ‖line t‖^2 = 1/4 + t^2 := by
  have h := shift_sq 0 t
  norm_num [shift] at h
  exact h
theorem line_ne (t : ℝ) : line t ≠ 0 := by simpa [shift] using shift_ne 0 t
theorem factor_sq (b t : ℝ) :
    ‖factor b t‖^2 = (1-b)^2*(1/4+t^2) + (6-2*b) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [factor,line]
  ring
set_option maxHeartbeats 5000000 in
theorem cap_exact (hb : 0 < b) (t : ℝ) :
    mellin (fun x => (cap b x : ℂ)) (line t) = piece b t * rational 1 t / line t := by
  let f := fun x => basis 0 x - (b:ℂ) * basis 1 x
  have hmul := hasMellin_const_smul (basis_value 1 t).1 (b:ℂ)
  simp only [smul_eq_mul] at hmul
  have hsub := hasMellin_sub (basis_value 0 t).1 hmul.1
  have hscaled := ((envelope_zero.sub (envelope_one.mul hb.le)).scale hb).decay.direct t
  have he := (hasMellin_const_smul hscaled (b:ℂ)).2
  simp only [smul_eq_mul] at he
  simp_rw [cap_basis hb]
  rw [he]
  change (b:ℂ) * mellin (fun x => f (b⁻¹*x)) (line t) = _
  rw [mellin_comp_mul_left f _ (inv_pos.mpr hb),smul_eq_mul]
  unfold f
  rw [hsub.2,hmul.2,(basis_value 0 t).2,(basis_value 1 t).2]
  have h0 := line_ne t
  have h1 : line t + 1 ≠ 0 := by simpa [shift] using shift_ne 1 t
  have h2 : line t + 2 ≠ 0 := by simpa [shift] using shift_ne 2 t
  simp only [piece,power,factor,rational,denom,shift,Nat.cast_zero,Nat.cast_one,
    zero_add,add_zero,show (1:ℕ)+1 = 2 from rfl,Nat.cast_ofNat]
  field_simp
  ring
set_option maxHeartbeats 5000000 in
theorem exact_H (ha : Band a) (t : ℝ) :
    mellin (fun x => (H a x : ℂ)) (line t) =
      (((3*a^2)⁻¹:ℝ):ℂ) * (total a t * rational 1 t / line t) := by
  have hb : 0 < 1-a := by linarith only [ha.hi]
  have hc : 0 < 1-2*a := by linarith only [ha.hi]
  have hd : 0 < 1-3*a := by linarith only [ha.hi]
  have h₁ := (envelope_cap hb (by linarith [ha.lo])).decay.direct t
  have h₂ := (envelope_cap hc (by linarith [ha.lo])).decay.direct t
  have h₃ := (envelope_cap hd (by linarith [ha.lo])).decay.direct t
  have hm := hasMellin_const_smul h₂ ((↑(2:ℝ)):ℂ)
  simp only [smul_eq_mul] at hm
  have hn := hasMellin_sub hm.1 h₃
  have hs := hasMellin_sub h₁ hn.1
  have hl := (hasMellin_const_smul hs.1 (↑((3*a^2)⁻¹:ℝ):ℂ)).2
  simp only [smul_eq_mul] at hl
  have he (x : ℝ) : (H a x:ℂ) = (((3*a^2)⁻¹:ℝ):ℂ) *
      ((cap (1-a) x:ℂ) - ((↑(2:ℝ):ℂ) * cap (1-2*a) x - cap (1-3*a) x)) := by
    rw [H_caps ha]
    push_cast
    ring
  simp_rw [he]
  rw [hl,hs.2,hn.2,hm.2,cap_exact hb,cap_exact hc,cap_exact hd]
  unfold total
  push_cast
  ring
end
section
variable {a b c : ℝ}
theorem size_sq (hb : 0 < b) : (b*√b)^2 = b^3 := by
  rw [mul_pow, Real.sq_sqrt hb.le]; ring
theorem size_upper (hb : 0 < b) (hc : b ≤ c) {d : ℝ} (hd : 0 ≤ d) (hs : c^3 ≤ d^2) :
    b * √b ≤ d := by
  apply le_of_sq_le_sq _ hd
  rw [size_sq hb]
  exact (pow_le_pow_left₀ hb.le hc _).trans hs
theorem size_lower (hb : 0 < b) (hc : b ≤ c) {d : ℝ} (hs : d^2 ≤ b^3) :
    d ≤ c * √c := by
  have h : 0 < c := hb.trans_le hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq h]
  exact hs.trans (pow_le_pow_left₀ hb.le hc _)
theorem size_one (ha : Band a) : (1-a)*√(1-a) ≤ 0.64954 :=
  size_upper (by linarith only [ha.hi]) (show 1-a ≤ 0.75001 by linarith only [ha.lo])
    (by norm_num) (by norm_num)
theorem size_two (ha : Band a) : (1-2*a)*√(1-2*a) ≤ 0.35358 :=
  size_upper (by linarith only [ha.hi]) (show 1-2*a ≤ 0.50002 by linarith only [ha.lo])
    (by norm_num) (by norm_num)
theorem size_three (ha : Band a) : (1-3*a)*√(1-3*a) ≤ 0.12503 :=
  size_upper (by linarith only [ha.hi]) (show 1-3*a ≤ 0.25003 by linarith only [ha.lo])
    (by norm_num) (by norm_num)
set_option maxHeartbeats 5000000 in
theorem norm_const (ha : Band a) (t : ℝ) :
    ‖mellin (fun x => (H a x : ℂ)) (line t)‖ ≤
      (mellin (fun x => (H a x : ℂ)) (line 0)).re := by
  have h := (envelope_H ha).decay.direct 0
  unfold MellinConvergent IntegrableOn at h
  unfold mellin
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine Eq.trans ?_ (integral_re h)
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  have hp : 0 < x := hx
  change ‖(x:ℂ) ^ (line t - 1) • (H a x : ℂ)‖ =
    ((x:ℂ) ^ (line 0 - 1) • (H a x : ℂ)).re
  rw [norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.norm_real,
    Real.norm_of_nonneg (H_bounds _ _).1,smul_eq_mul,
    show line 0-1 = ((↑(-(1/2):ℝ)):ℂ) by norm_num [line],
    ←Complex.ofReal_cpow hp.le,←Complex.ofReal_mul,Complex.ofReal_re]
  norm_num [line]
theorem zero_piece (hb : 0 < b) : piece b 0 =
    (↑(b * √b * ((1-b)/2+2)):ℂ) := by
  rw [piece,power_zero hb,factor]
  rw [show line 0 = (1/2:ℂ) by norm_num [line]]
  push_cast
  ring
set_option maxHeartbeats 5000000 in
theorem real_H (ha : Band a) :
    (mellin (fun x => (H a x : ℂ)) (line 0)).re =
      ((1-a)*√(1-a)*(a/2+2) - 2*((1-2*a)*√(1-2*a)*(a+2)) +
        (1-3*a)*√(1-3*a)*(3*a/2+2)) / (3*a^2*(15/8)) := by
  have h : mellin (fun x => (H a x : ℂ)) (line 0) =
      Complex.ofReal (((1-a)*√(1-a)*(a/2+2) - 2*((1-2*a)*√(1-2*a)*(a+2)) +
        (1-3*a)*√(1-3*a)*(3*a/2+2)) / (3*a^2*(15/8))) := by
    rw [exact_H ha,total,zero_piece (by linarith only [ha.hi]),
      zero_piece (by linarith only [ha.hi]), zero_piece (by linarith only [ha.hi])]
    norm_num [rational,denom,shift,line]
    ring
  rw [h,Complex.ofReal_re]
set_option maxHeartbeats 5000000 in
theorem low_mass (ha : Band a) (t : ℝ) :
    ‖mellin (fun x => (H a x : ℂ)) (line t)‖ ≤ 0.2455 := by
  have h₀ := ha.pos
  refine (norm_const ha t).trans ?_
  rw [real_H ha,div_le_iff₀ (by positivity)]
  have h₂ : 0.35355 ≤ (1-2*a)*√(1-2*a) :=
    size_lower (by norm_num : (0:ℝ) < 1/2) (by linarith only [ha.hi]) (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_right (size_one ha) (by positivity : 0 ≤ a/2+2)
  have h₃ := mul_le_mul_of_nonneg_right (size_three ha) (by positivity : 0 ≤ 3*a/2+2)
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ a+2),ha.lo,ha.hi,
    pow_le_pow_left₀ (by norm_num) ha.lo 2]
end
end
section
open Real SpectralChen.Intervals.Rows.Ordered.Cell
variable {a b c d x t u : ℝ}
set_option maxHeartbeats 5000000 in
theorem piece_bound (hb : 0 < b) (hu : b ≤ 1) (hx : 1-b ≤ x)
    (hc : b*√b ≤ c) (hd : 0 ≤ d) (h₁ : x ≤ d) (ht : u ≤ t^2)
    (h₂ : 4+2*x ≤ (d^2-x^2)*(1/4+u)) :
    ‖piece b t‖ ≤ c * d * ‖line t‖ := by
  have h₀ : 0 ≤ 1-b := by linarith
  have hx' := h₀.trans hx
  have hn : 0 ≤ d^2-x^2 := sub_nonneg.mpr (pow_le_pow_left₀ hx' h₁ _)
  have he : ‖factor b t‖ ≤ d * ‖line t‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [factor_sq,mul_pow,line_sq]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ hx 2)
      (by positivity : (0:ℝ) ≤ 1/4+t^2),hx,
      mul_le_mul_of_nonneg_left ht hn,h₂]
  rw [piece,norm_mul,norm_power hb,mul_assoc c]
  exact mul_le_mul hc he (norm_nonneg _) ((by positivity : 0 ≤ b*√b).trans hc)
theorem from_total (ha : Band a) (hc : 0 ≤ c)
    (h : ‖total a t‖ ≤ c * (3*a^2) * ‖line t‖) :
    ‖mellin (fun x => (H a x : ℂ)) (line t)‖ ≤ c * (t^2+15/4)⁻¹ := by
  have hp := ha.pos
  have hl := norm_pos_iff.mpr (line_ne t)
  rw [exact_H ha,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    norm_div,norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul h (first_decay t)
      (norm_nonneg _) (by positivity)) hl.le) (by positivity :
        0 ≤ (3*a^2)⁻¹)).trans_eq ?_
  field_simp
end
end Sharp
section
open Real Finset MeasureTheory SignedReflection.Targets SignedReflection.Reciprocal
variable {a R b y w t : ℝ}
def poly (R m s t : ℝ) := s*((R-t)*((R-t)-m))
def slope (R m s t : ℝ) := s*(2*t+(m-2*R))
def errArea (R m s b t : ℝ) := -s*(2/3*t^3+(m-2*R)/2*t^2)+0.000003*b*R*t
theorem poly_deriv (R m s t : ℝ) : HasDerivAt (poly R m s) (slope R m s t) t := by
  have h := (hasDerivAt_id' t).const_sub R
  convert (h.fun_mul (h.sub_const m)).const_mul s using 1
  · rfl
  · unfold slope
    ring
theorem errArea_deriv (R m s b t : ℝ) :
    HasDerivAt (errArea R m s b) (-slope R m s t*t+0.000003*b*R) t := by
  convert (((((hasDerivAt_id' t).pow 3).const_mul (2/3)).add
    (((hasDerivAt_id' t).pow 2).const_mul ((m-2*R)/2))).const_mul (-s)).add
    ((hasDerivAt_id' t).const_mul (0.000003*b*R)) using 1
  · rfl
  · unfold slope
    norm_num
    ring
def slab (R b : ℝ) :=
    (∑ p ∈ Ioc ⌊R-3*b⌋₊ ⌊R-2*b⌋₊, poly R (3*b) (-1) p * thetaWeight 1 p)
    + ∑ p ∈ Ioc ⌊R-2*b⌋₊ ⌊R-b⌋₊, poly R b 1 p * thetaWeight 1 p
theorem H_poly_left (ha : 0 < a) (hR : 0 < R) (hl : R-3*(a*R) ≤ t)
    (hr : t ≤ R-2*(a*R)) :
    H a (t/R) * (3*(a*R)^2) = poly R (3*(a*R)) (-1) t := by
  have h₁ : 2 ≤ (1-t/R)/a := by
    apply (le_div_iff₀ ha).mpr
    linarith only [(div_le_iff₀ hR).mpr (show t ≤ (1-2*a)*R by linarith only [hr])]
  have h₂ : (1-t/R)/a ≤ 3 := by
    apply (div_le_iff₀ ha).mpr
    linarith only [(le_div_iff₀ hR).mpr (show (1-3*a)*R ≤ t by linarith only [hl])]
  rw [H,shape_right h₁ h₂,poly]
  field_simp
  ring
theorem H_poly_right (ha : 0 < a) (hR : 0 < R) (hl : R-2*(a*R) ≤ t)
    (hr : t ≤ R-a*R) :
    H a (t/R) * (3*(a*R)^2) = poly R (a*R) 1 t := by
  have h₁ : 1 ≤ (1-t/R)/a := by
    apply (le_div_iff₀ ha).mpr
    linarith only [(div_le_iff₀ hR).mpr (show t ≤ (1-a)*R by linarith only [hr])]
  have h₂ : (1-t/R)/a ≤ 2 := by
    apply (div_le_iff₀ ha).mpr
    linarith only [(le_div_iff₀ hR).mpr (show (1-2*a)*R ≤ t by linarith only [hl])]
  rw [H,shape_left h₁ h₂,poly]
  field_simp
end
section
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
variable {a R t : ℝ} {p : ℕ}
theorem theta_nonneg (p : ℕ) : 0 ≤ thetaWeight 1 p := by
  unfold thetaWeight
  split
  · exact log_natCast_nonneg _
  exact le_rfl
theorem theta_prime (hp : p.Prime) : thetaWeight 1 p = log p := by
  rw [thetaWeight,ite_eq_left ⟨hp,by simpa only [Nat.dvd_one] using hp.ne_one⟩]
theorem first_nonzero (ha : Band a) (hR : 0 < R) (ht : H a (t/R) ≠ 0) :
    R-3*(a*R) < t ∧ t < R-a*R := by
  obtain ⟨h₁,h₂⟩ := H_supp ha ht
  constructor
  · linarith only [(lt_div_iff₀ hR).mp h₁]
  · linarith only [(div_lt_iff₀ hR).mp h₂]
theorem end_zero (ha : Band a) (hR : 0 < R) (ht : R ≤ t) : H a (t/R) = 0 := by
  by_contra h
  linarith only [(H_range ha h).2,(one_le_div hR).mpr ht]
set_option maxHeartbeats 5000000 in
theorem theta_slab (ha : Band a) (hR : 0 < R) (S : Finset ℕ) :
    (∑ p ∈ S, H a (p/R)*thetaWeight 1 p)*(3*(a*R)^2) ≤ slab R (a*R) := by
  let U := R-3*(a*R)
  let V := R-2*(a*R)
  let W := R-a*R
  have ha' := ha.pos
  have hu : 0 ≤ U := by
    unfold U
    linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le,hR]
  have hv : 0 ≤ V := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le,hR]
  have hw : 0 ≤ W := by
    unfold W
    linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le,hR]
  let F := fun p : ℕ => H a (p/R)*thetaWeight 1 p * (3*(a*R)^2)
  have hf (p : ℕ) : 0 ≤ F p :=
    mul_nonneg (mul_nonneg (H_bounds _ _).1 (theta_nonneg _)) (by positivity)
  let T := S.filter fun p : ℕ => H a (p/R) ≠ 0
  have he : ∑ p ∈ S, F p = ∑ p ∈ T, F p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp h
    have hz : H a (p/R) = 0 := by
      by_contra hn
      exact h (mem_filter.mpr ⟨hp,hn⟩)
    simp [F,hz]
  have ht : ∀ p ∈ T, U < p ∧ (p:ℝ) < W := fun p h =>
    first_nonzero ha hR (mem_filter.mp h).2
  rw [sum_mul]
  change ∑ p ∈ S, F p ≤ _
  rw [he,←sum_filter_add_sum_filter_not T (fun p : ℕ => (p:ℝ) ≤ V)]
  unfold slab
  apply add_le_add
  · refine (sum_le_sum_of_subset_of_nonneg (t:=Ioc ⌊U⌋₊ ⌊V⌋₊) ?_
      (fun p _ _ => hf p)).trans_eq ?_
    · intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(Nat.floor_lt hu).mpr (ht p h).1,Nat.le_floor h'⟩
    · refine sum_congr rfl fun p hp => ?_
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
      unfold F
      rw [mul_right_comm,H_poly_left ha' hR ((Nat.floor_lt hu).mp hl).le
        ((Nat.cast_le.mpr hr).trans (Nat.floor_le hv))]
  refine (sum_le_sum_of_subset_of_nonneg (t:=Ioc ⌊V⌋₊ ⌊W⌋₊) ?_
    (fun p _ _ => hf p)).trans_eq ?_
  · intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hv).mpr (not_le.mp h'),Nat.le_floor (ht p h).2.le⟩
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
    unfold F
    rw [mul_right_comm,H_poly_right ha' hR ((Nat.floor_lt hv).mp hl).le
      ((Nat.cast_le.mpr hr).trans (Nat.floor_le hw))]
end
namespace Flex
open Real Finset MeasureTheory SignedReflection.Targets SignedReflection.Reciprocal
open scoped ArithmeticFunction
variable {a R b y w x u : ℝ} {p : ℕ}
set_option maxHeartbeats 5000000 in
lemma theta_flex_nat (g : GRH) (N : ℕ) (hn : 0 < N) (hu : 80 ≤ u) (hN : log N ≤ 12*u) :
    0.999999 * exp u ≤ thetaN N (exp u) ∧ thetaN N (exp u) ≤ 1.000001 * exp u := by
  have he : (10:ℝ)^12 ≤ exp (80/2) := calc
    _ ≤ (2.7:ℝ)^30 := by norm_num
    _ ≤ (exp 1)^30 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp (↑(30:ℕ)*1) := (exp_nat_mul 1 30).symm
    _ ≤ _ := exp_le_exp.mpr (by norm_num)
  have h₀ : rel 80 ≤ 0.00000001 := by
    rw [rel,neg_div, exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)]
    linarith only [he]
  have h₁ := (rel_decreasing (by norm_num) hu).trans h₀
  have h₂ : exp (u/2) * u^2 ≤ 0.00000025 * exp u := by
    rw [rel,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)] at h₁
    have hx : exp (u/2) * exp (u/2) = exp u := by rw [← exp_add,add_halves]
    linarith only [hx,mul_le_mul_of_nonneg_left h₁ (exp_pos (u/2)).le]
  have h₃ := abs_le.mp (psi_error g (by linarith : 9 ≤ u))
  have h₄ := Chebyshev.psi_sub_theta_le (one_le_exp_iff.mpr (by linarith : 0 ≤ u))
  have h₅ := Chebyshev.theta_le_psi (exp u)
  have hψ : Chebyshev.psi (exp u) = psi (exp u) := by
    rw [psi,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),ArithmeticFunction.map_zero,zero_add]
    rfl
  rw [hψ,sqrt_exp,log_exp] at h₄
  rw [hψ] at h₅
  obtain ⟨hl,hr⟩ := theta_delete N hn.ne' (exp u)
  have h₆ : 80 * (exp (u/2) * u) ≤ exp (u/2) * u^2 := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ exp (u/2) * u by
      have : 0 < u := by linarith
      positivity)]
  have h₇ : u ≤ exp (u/2) * u := le_mul_of_one_le_left (by linarith)
    (one_le_exp_iff.mpr (by linarith))
  constructor <;> linarith only [hl,hr,h₃.1,h₃.2,h₂,h₄,h₅,h₆,h₇,hN,exp_pos u]
lemma theta_flex (g : GRH) (N : ℕ) (hn : 0 < N) (hu : 80 ≤ u) (hN : log N ≤ 12*u) (hx : exp u ≤ x) :
    0.999999 * x ≤ thetaN N x ∧ thetaN N x ≤ 1.000001 * x := by
  have hx₀ := (exp_pos _).trans_le hx
  have hlog := (le_log_iff_exp_le hx₀).mpr hx
  simpa only [exp_log hx₀] using theta_flex_nat g N hn (hu.trans hlog) (by linarith)
set_option maxHeartbeats 5000000 in
theorem poly_flex (g : GRH) (m s : ℝ) (hy : exp 80 ≤ y) (hw : y ≤ w)
    (hR : w ≤ R) (hs : ∀ t ∈ Set.Icc y w, |slope R m s t| ≤ 3*b) :
    (∑ p ∈ Ioc ⌊y⌋₊ ⌊w⌋₊, poly R m s p * thetaWeight 1 p)
      ≤ poly R m s w * thetaN 1 w - poly R m s y * thetaN 1 y +
        (errArea R m s b w - errArea R m s b y) := by
  have hy' := (exp_pos _).trans_le hy
  have hR' := (hy'.trans_le hw).trans_le hR
  have hc : ContinuousOn (slope R m s) (Set.Icc y w) := by unfold slope; fun_prop
  have hd : deriv (poly R m s) = slope R m s := funext fun t => (poly_deriv R m s t).deriv
  have he := sum_mul_eq_sub_sub_integral_mul (thetaWeight 1) hy'.le hw
    (f := poly R m s) (fun t _ => (poly_deriv R m s t).differentiableAt)
    (by rw [hd]; exact hc.integrableOn_Icc)
  rw [hd] at he
  have hi : IntegrableOn (fun t => slope R m s t * thetaN 1 t) (Set.Icc y w) :=
    integrableOn_mul_sum_Icc (thetaWeight 1) hy'.le hc.integrableOn_Icc
  have hj : (∫ t in Set.Ioc y w, -(slope R m s t * thetaN 1 t)) ≤
      errArea R m s b w - errArea R m s b y := by
    refine integral_le_diff (V := fun t => -slope R m s t*t+0.000003*b*R)
      hw hi.neg (by unfold slope; fun_prop) (fun t _ => errArea_deriv R m s b t) ?_
    intro t ht
    have hθ := theta_flex g 1 (by decide) (le_refl (80:ℝ)) (by norm_num)
      (hy.trans ht.1)
    have h₁ : |thetaN 1 t-t| ≤ 0.000001*R := abs_le.mpr (by
      constructor <;> linarith only [ht.2,hR,hθ.1,hθ.2])
    have h₂ := hs t ht
    have h₃ := mul_le_mul h₂ h₁ (abs_nonneg _) ((abs_nonneg _).trans h₂)
    rw [← abs_mul] at h₃
    linarith only [(abs_le.mp h₃).1]
  rw [integral_neg] at hj
  rw [he]
  unfold thetaN at hj ⊢
  linarith only [hj]
set_option maxHeartbeats 5000000 in
theorem slab_flex (g : GRH) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp 82 ≤ R) :
    slab R b ≤ 2*b^3 + 0.000006*b^2*R := by
  have he : 4*exp 80 ≤ R := by
    refine le_trans ?_ hR
    have h₀ : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    have h₁ := mul_le_mul h₀ h₀ (by norm_num) (exp_pos _).le
    rw [← exp_add] at h₁
    exact (show 4*exp 80 ≤ exp (1+1)*exp 80 by
      linarith only [mul_le_mul_of_nonneg_right h₁ (exp_pos 80).le]).trans_eq
      (by rw [← exp_add]; norm_num)
  have h₁ := poly_flex (R:=R) (b:=b) (y:=R-3*b) (w:=R-2*b) g (3*b) (-1)
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  have h₂ := poly_flex (R:=R) (b:=b) (y:=R-2*b) (w:=R-b) g b 1
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold poly errArea
  ring
def kappa : ℝ := 1 + 1.4/666
def test (a R : ℝ) (p : ℕ) := kappa * (H a (p/R)*thetaWeight 1 p)
theorem test_zero (ha : Band a) (hR : 0 < R) (h : R ≤ p) : test a R p = 0 := by
  rw [test,end_zero ha hR h,zero_mul,mul_zero]
set_option maxHeartbeats 5000000 in
theorem test_sum (g : GRH) (ha : Band a) {u : ℝ} (hu : 82 ≤ u) (hR : 0 < R)
    (S : Finset ℕ) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test a R p) ≤ 1.00212/6*R := by
  by_cases h : exp u ≤ R
  · have ha' := ha.pos
    have hc : a*R ≤ R/4 := by linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le]
    have hh := (theta_slab ha hR S).trans (slab_flex g (mul_pos ha' hR)
      hc ((exp_le_exp.mpr hu).trans h))
    unfold test
    rw [← mul_sum]
    apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
    rw [mul_assoc kappa]
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ kappa by norm_num [kappa])).trans ?_
    unfold kappa
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (a*R)),
      mul_nonneg (sq_nonneg (a*R)) hR.le]
  rw [sum_eq_zero (fun p hp => test_zero ha hR ((not_le.mp h).trans (hs p hp)).le)]
  positivity
end Flex
section
open Real Finset
variable {N X d : ℕ} {u a b : ℝ}
def step (a b c u : ℝ) := if a ≤ u ∧ u ≤ b then c else 0
set_option maxHeartbeats 5000000 in
theorem cover (u : ℝ) :
    shape u ≤ step 1 (3/2) (1/4) u + step (3/2) (5/2) (2/3) u +
      step (5/2) 3 (5/12) u := by
  have hp (x y z : ℝ) (hz : 0 ≤ z) : 0 ≤ step x y z u := by
    unfold step
    split <;> linarith
  have h₁ := hp 1 (3/2) (1/4) (by norm_num)
  have h₂ := hp (3/2) (5/2) (2/3) (by norm_num)
  have h₃ := hp (5/2) 3 (5/12) (by norm_num)
  by_cases h : u ≤ 1 ∨ 3 ≤ u
  · rw [shape_zero h]
    exact add_nonneg (add_nonneg h₁ h₂) h₃
  push Not at h
  rcases le_total u (3/2) with hl|hl
  · rw [step,ite_eq_left ⟨h.1.le,hl⟩,shape_left h.1.le (by linarith)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ u+1/2 by linarith),h₂,h₃]
  rcases le_total u (5/2) with hr|hr
  · rw [show step (3/2) (5/2) (2/3) u = 2/3 by rw [step,ite_eq_left ⟨hl,hr⟩]]
    linarith only [(shape_bounds u).2,h₁,h₃]
  rw [show step (5/2) 3 (5/12) u = 5/12 by rw [step,ite_eq_left ⟨hr,h.2.le⟩],
    shape_right (by linarith) h.2.le]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ u-1/2 by linarith),h₁,h₂]
def ray (X N t : ℕ) := (↑(N-t:ℕ) : ℝ)/X
theorem ray_eq (hn : 4 ≤ N) {t : ℕ} (ht : t ≤ N) :
    H (alpha N) (↑t/N) = shape (ray (N/4) N t) := by
  have hx : 0 < N/4 := by omega
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hX : (0:ℝ) < ((N/4:ℕ):ℝ) := by positivity
  rw [H,alpha,ray,Nat.cast_sub ht]
  congr 1
  field_simp
set_option maxHeartbeats 5000000 in
theorem ray_bound (N : ℕ) (hX : 0 < X) (hd : 0 < d) (ha : 0 ≤ a) (hab : a ≤ b)
    {c : ℝ} (hc : 0 ≤ c) :
    (∑ t ∈ range N, if d ∣ N-t then step a b c (ray X N t) else 0) ≤
      ((b-a)*(X:ℝ)/d + 1)*c := by
  let S := (range N).filter (fun t => d ∣ N-t ∧ (a ≤ ray X N t ∧ ray X N t ≤ b))
  have hx : (0:ℝ) < X := by positivity
  have hd' : (0:ℝ) < d := by positivity
  have he : (∑ t ∈ range N, if d ∣ N-t then step a b c (ray X N t) else 0)
      = (S.card:ℝ)*c := by
    rw [← nsmul_eq_mul,← sum_const]
    unfold S
    rw [sum_filter]
    exact sum_congr rfl fun t _ => by simp only [step,ite_and]
  rw [he]
  apply mul_le_mul_of_nonneg_right _ hc
  let l := ⌈a*X/d⌉₊
  let r := ⌊b*X/d⌋₊
  have hs : S.card ≤ (Icc l r).card := by
    refine card_le_card_of_injOn (fun t => (N-t)/d) ?_ ?_
    · intro t ht
      obtain ⟨_,hdiv,hl,hr⟩ := mem_filter.mp ht
      have hmul : (↑((N-t)/d:ℕ):ℝ)*d = ↑(N-t:ℕ) := by
        exact_mod_cast Nat.div_mul_cancel hdiv
      exact mem_Icc.mpr ⟨Nat.ceil_le.mpr ((div_le_iff₀ hd').mpr
          (by rw [hmul]; exact (le_div_iff₀ hx).mp hl)),
        Nat.le_floor ((le_div_iff₀ hd').mpr
          (by rw [hmul]; exact (div_le_iff₀ hx).mp hr))⟩
    intro t ht u hu heq
    have ht' := mem_range.mp (mem_filter.mp ht).1
    have hu' := mem_range.mp (mem_filter.mp hu).1
    have hdiv := congrArg (fun n : ℕ => d*n) heq
    change d*((N-t)/d)=d*((N-u)/d) at hdiv
    rw [Nat.mul_div_cancel' (mem_filter.mp ht).2.1,Nat.mul_div_cancel'
        (mem_filter.mp hu).2.1] at hdiv
    omega
  rw [Nat.card_Icc] at hs
  refine (Nat.cast_le.mpr hs).trans ?_
  rcases le_total l (r+1) with h|h
  · rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    have h₀ : 0 ≤ b := ha.trans hab
    have hl : a*X/d ≤ (l:ℝ) := Nat.le_ceil _
    have hr : (r:ℝ) ≤ b*X/d := Nat.floor_le (by positivity)
    rw [sub_mul,sub_div]
    linarith only [hl,hr]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  exact add_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hab) hx.le) hd'.le) zero_le_one
set_option maxHeartbeats 5000000 in
theorem lattice_mass (hn : 4 ≤ N) (hd : 0 < d) (hlarge : 64 ≤ (N:ℝ)/d) :
    (∑ t ∈ range N, if d ∣ N-t then H (alpha N) (↑t/N) else 0)
      ≤ 0.2814*((N:ℝ)/d) := by
  have hx : 0 < N/4 := by omega
  have h₁ := ray_bound (a:=1) (b:=3/2) (c:=1/4) N hx hd (by norm_num) (by norm_num) (by norm_num)
  have h₂ := ray_bound (a:=3/2) (b:=5/2) (c:=2/3) N hx hd (by norm_num) (by norm_num) (by norm_num)
  have h₃ := ray_bound (a:=5/2) (b:=3) (c:=5/12) N hx hd (by norm_num) (by norm_num) (by norm_num)
  refine le_trans ?_ ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_)
  · rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    rw [ray_eq hn (mem_range.mp ht).le]
    split
    · exact cover _
    simp
  have h₄ : 4*((N/4:ℕ):ℝ) ≤ N := by exact_mod_cast (show 4*(N/4) ≤ N by omega)
  have h₅ := div_le_div_of_nonneg_right h₄ (Nat.cast_nonneg (α:=ℝ) d)
  simp only [mul_div_assoc] at h₅ ⊢
  linarith only [h₅,hlarge]
end
end Late
end ChenTent
namespace SpectralChen.Intervals.Rows.Ordered.Cell
open Finset Real
open scoped Classical
variable (c : Cell) {N t : ℕ} {D : ℝ} {F : ℕ → ℝ}
open ChenTent.Late
def tWeight (N t : ℕ) := log t * (ChenTent.tent (N/4) t/3)
theorem tWeight_nonneg (hn : 4 ≤ N) (t : ℕ) : 0 ≤ tWeight N t :=
  mul_nonneg (log_natCast_nonneg _) (div_nonneg
    (ChenTent.tent_bounds (by omega : 0 < N/4) t).1 (by norm_num))
def tTripleWeight (N : ℕ) (z y : ℝ) :=
  ∑ t ∈ rows .first N z, tWeight N t * triples y (N-t) / 2
def tDensity (N : ℕ) (i : Triple) : ℝ :=
  c.b / 4 * c.G (log i.2.1) * c.G (log i.2.2) * H (alpha N) ((prod i:ℝ)/N)
def tL (N : ℕ) (F : ℕ → ℝ) : ℝ := ∑ i ∈ c.sample N, c.tDensity N i * F (prod i)
theorem tL_eq (N : ℕ) (F : ℕ → ℝ) :
    c.tL N F = c.b / 4 * ∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long,
      c.G (log r) * c.G (log s) * H (alpha N) ((↑(q*r*s : ℕ):ℝ)/N) * F (q*r*s) := by
  simp only [tL, sample, sum_product, tDensity, prod, mul_sum, mul_assoc]
theorem tDensity_nonneg (N : ℕ) (i : Triple) : 0 ≤ c.tDensity N i :=
  mul_nonneg (mul_nonneg (mul_nonneg (by have := c.bpos; positivity) (c.G_bounds _).1)
    (c.G_bounds _).1) (H_bounds _ _).1
theorem tDensity_le (N : ℕ) (i : Triple) :
    c.tDensity N i ≤ c.b / 4 * H (alpha N) ((prod i:ℝ)/N) := by
  have hp : 0 ≤ c.b / 4 := by have := c.bpos; positivity
  exact mul_le_mul ((mul_le_of_le_one_right (mul_nonneg hp (c.G_bounds _).1)
    (c.G_bounds _).2).trans (mul_le_of_le_one_right hp (c.G_bounds _).2))
    le_rfl (H_bounds _ _).1 hp
def tMass (N u : ℕ) := ∑ i ∈ c.fiber N u, c.tDensity N i
theorem tMass_nonneg (N u : ℕ) : 0 ≤ c.tMass N u :=
  sum_nonneg fun i _ => c.tDensity_nonneg N i
set_option maxHeartbeats 5000000 in
theorem tCovered_mass (hn : 4 ≤ N) (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z)
    {I : Finset Triple} (hi : ∀ i ∈ I, c.Covers N t i) :
    I.card * (tWeight N t / 4) ≤ c.tMass N (N-t) := by
  obtain ⟨ht',hp,_⟩ := mem_rows.mp ht
  have hs : I ⊆ c.fiber N (N-t) := fun i h =>
    mem_filter.mpr ⟨(hi i h).1,(hi i h).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f := c.tDensity N) (fun i _ _ => c.tDensity_nonneg _ _))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i h => ?_
  obtain ⟨_,he,hr,hs⟩ := hi i h
  rw [tDensity,hr,hs,he]
  rw [H_row hn ht'.le]
  have ht₁ := (log_le_log (by exact_mod_cast hp.pos : (0:ℝ)<t)
    (by exact_mod_cast ht'.le : (t:ℝ) ≤ N)).trans hl
  have ht₂ := (ChenTent.tent_bounds (by omega : 0 < N/4) t).1
  unfold tWeight
  linarith only [mul_le_mul_of_nonneg_right ht₁ ht₂]
def tCharge (N t : ℕ) : ℝ := tWeight N t * triples c.y (N-t) / 2
set_option maxHeartbeats 5000000 in
theorem tCharge_le (hn : 4 ≤ N) (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z) :
    c.tCharge N t ≤ c.tMass N (N-t) := by
  unfold tCharge
  rw [triples_eq]
  by_cases h : NoMedium (N-t) c.y
  · obtain ⟨I,he,hi⟩ := c.six_orders hl ht h
    have hm := c.tCovered_mass hn hl ht hi
    rw [he] at hm
    simp only [ite_eq_left h,ite_eq_right (c.exclusive h),add_zero]
    norm_num at hm ⊢
    linarith [tWeight_nonneg hn t]
  rw [ite_eq_right h,zero_add]
  by_cases h1 : OneMedium (N-t) c.y
  · obtain ⟨I,he,hi⟩ := c.two_orders hl ht h1
    have hm := c.tCovered_mass hn hl ht hi
    rw [he] at hm
    rw [ite_eq_left h1]
    norm_num at hm ⊢
    linarith
  simpa [h1] using c.tMass_nonneg N (N-t)
set_option maxHeartbeats 5000000 in
theorem tSum_mass (hF : ∀ u, 0 ≤ F u) (N : ℕ) :
    (∑ t ∈ rows .first N c.z, c.tMass N (N-t) * F (N-t)) ≤ c.tL N F := by
  let R := rows .first N c.z
  let U := R.image (fun t => N-t)
  have he : (∑ u ∈ U, c.tMass N u * F u) =
      ∑ t ∈ R, c.tMass N (N-t) * F (N-t) := by
    refine sum_image ?_
    intro a ha b hb he
    have ha' := (mem_rows.mp ha).1
    have hb' := (mem_rows.mp hb).1
    dsimp at he
    omega
  rw [← he]
  let A := (c.sample N).filter fun i => prod i ∈ U
  have ha : ∀ i ∈ A, prod i ∈ U := fun _ hi => (mem_filter.mp hi).2
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show A ⊆ c.sample N from filter_subset _ _)
    (f := fun i => c.tDensity N i * F (prod i))
    (fun i _ _ => mul_nonneg (c.tDensity_nonneg N i) (hF _)))
  rw [← sum_fiberwise_of_maps_to ha]
  refine sum_le_sum fun u hu => ?_
  have hf : A.filter (fun i => prod i = u) = c.fiber N u := by
    ext i
    simp only [A,fiber,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hu⟩,h.2⟩⟩
  rw [hf,tMass,sum_mul]
  exact le_of_eq (sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])
set_option maxHeartbeats 5000000 in
theorem tTest (hn : 4 ≤ N) (hl : log N ≤ c.b) (hD : D ≤ ((N/4:ℕ):ℝ))
    (hF : ∀ u, 0 ≤ F u) (ht : c.Target N D F) :
    tTripleWeight N c.z c.y ≤ c.tL N F := by
  refine le_trans ?_ (c.tSum_mass hF N)
  apply sum_le_sum
  intro t h
  by_cases hs : (t:ℝ) ≤ D
  · have hsmall : t ≤ N/4 := by exact_mod_cast hs.trans hD
    rw [tWeight,ChenTent.tent_zero (by omega : 0 < N/4) (Or.inl hsmall)]
    simpa using mul_nonneg (c.tMass_nonneg N (N-t)) (hF (N-t))
  rcases Nat.eq_zero_or_pos (triples c.y (N-t)) with he|hp
  · rw [he,Nat.cast_zero,mul_zero,zero_div]
    exact mul_nonneg (c.tMass_nonneg _ _) (hF _)
  rw [ht t h (not_le.mp hs) hp,mul_one]
  exact c.tCharge_le hn hl h
variable {k : ℕ}
def tLatticeSum (N : ℕ) (D : ℝ) (F : ℕ → ℝ) :=
  ∑ u ∈ lattice N D, H (alpha N) ((u:ℝ)/N) * F u
theorem tDensity_zero (hn : 0 < N) {i : Triple} (hi : N ≤ prod i) :
    c.tDensity N i = 0 := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hu : 1 ≤ (prod i:ℝ)/N := (one_le_div hn').mpr (by exact_mod_cast hi)
  have hw : H (alpha N) ((prod i:ℝ)/N) = 0 := by
    apply shape_zero
    exact Or.inl ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu)
      (by unfold alpha; positivity)).trans zero_le_one)
  exact le_antisymm (by simpa [hw] using c.tDensity_le N i) (c.tDensity_nonneg N i)
set_option maxHeartbeats 5000000 in
theorem tLattice_bound (hn : 0 < N) (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    (hk : ∀ u, (c.fiber N u).card ≤ k) (hF : ∀ u, 0 ≤ F u) :
    c.tL N F ≤ (k:ℝ) * (c.b/4) * tLatticeSum N c.z F := by
  let A := (c.sample N).filter fun i => prod i < N
  have hs : A ⊆ c.sample N := filter_subset _ _
  have hm : ∀ i ∈ A, prod i ∈ lattice N c.z := fun i hi =>
    mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hi).2,c.sample_unit hz ha (hs hi)⟩
  unfold tL tLatticeSum
  rw [← sum_subset hs (by
    intro i hi h
    have hle : N ≤ prod i := le_of_not_gt (fun ht => h (mem_filter.mpr ⟨hi,ht⟩))
    rw [c.tDensity_zero hn hle,zero_mul]),← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum fun u _ => ?_
  let T := A.filter (fun i => prod i = u)
  have hc : T.card ≤ k := (card_le_card (show T ⊆ c.fiber N u from fun _ h =>
    mem_filter.mpr ⟨hs (mem_filter.mp h).1,(mem_filter.mp h).2⟩)).trans (hk u)
  have hw := (H_bounds (alpha N) ((u:ℝ)/N)).1
  have hb : 0 ≤ c.b/4 := by have := c.bpos; positivity
  calc
    _ ≤ ∑ _i ∈ T, c.b/4 * H (alpha N) ((u:ℝ)/N) * F u := by
      refine sum_le_sum fun i hi => ?_
      have hd := c.tDensity_le N i
      rw [(mem_filter.mp hi).2] at hd ⊢
      exact mul_le_mul_of_nonneg_right hd (hF u)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hb) hw) (hF u)
end SpectralChen.Intervals.Rows.Ordered.Cell
namespace SignedReflection
namespace Packets.HalfLine
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q d : ℕ}
open High
def tS (N q : ℕ) : ℝ :=
  ∑ n ∈ rows .first N (halfZ N), if q ∣ N-n then Cell.tWeight N n else 0
lemma tNoCommon {n p : ℕ} (hn : n < N) (hc : n.Coprime N)
    (hp : p.Prime) (hd : p ∣ N-n) : ¬ p ∣ N := by
  intro h
  have he := Nat.dvd_gcd ((Nat.dvd_sub_iff_right hn.le h).mp hd) h
  rw [hc.gcd_eq_one] at he
  exact hp.not_dvd_one he
end
section
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open Real Finset
open scoped Classical
theorem t_prime_clean_bound {N n : ℕ} (hn : 4 ≤ N) (ht : n < N) :
    ChenTent.clean N (N/4) n ≤ 2 * log N := by
  rw [mul_comm]
  have hL := log_natCast_nonneg N
  unfold ChenTent.clean ChenTent.raw
  split
  · rename_i h
    rw [ArithmeticFunction.vonMangoldt_apply_prime h.1]
    exact mul_le_mul (log_le_log (Nat.cast_pos.mpr h.1.pos)
      (Nat.cast_le.mpr ht.le)) (ChenTent.tent_bounds (by omega : 0 < N/4) n).2
      (ChenTent.tent_bounds (by omega : 0 < N/4) n).1 hL
  exact mul_nonneg hL (by norm_num)
theorem t_prime_mass_cap {N d : ℕ} (hn : 4 ≤ N) (hd : 0 < d) :
    ChenTent.mass N d ≤ ((N:ℝ)/d) * (2*log N) := by
  unfold ChenTent.mass ap
  rw [← sum_filter]
  have hcard := lattice_count (J:=[d]) (by simpa using hd) N
  simp only [List.prod_cons,List.prod_nil,mul_one] at hcard
  calc
    _ ≤ ∑ _ ∈ (range N).filter (fun n => d ∣ N-n), 2*log N :=
      sum_le_sum fun n h => t_prime_clean_bound hn (mem_range.mp (mem_filter.mp h).1)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num) (log_natCast_nonneg _))
end
section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent
open SignedReflection.Reciprocal.Clock
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q d : ℕ}
open High
def tDebit (N : ℕ) : ℝ :=
  (∑ q ∈ band N (halfZ N) (halfY N), tS N q) / 2 +
  (∑ q ∈ band N (halfZ N) (halfY N), tS N (sq q)) / 2 +
  ∑ q ∈ outer N (halfY N), tS N (sq q)
lemma tS_nonneg (hn : 4 ≤ N) (q : ℕ) : 0 ≤ tS N q :=
  sum_nonneg fun _ _ => ite_nonneg (Cell.tWeight_nonneg hn _) le_rfl
lemma t_sum_S (N : ℕ) (s : Finset ℕ) (d : ℕ → ℕ) :
    (∑ q ∈ s, tS N (d q)) =
    ∑ t ∈ rows .first N (halfZ N), Cell.tWeight N t * hits s d (N-t) := by
  unfold tS hits
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_boole,mul_sum]
  simp
lemma tDebit_exact (N : ℕ) : tDebit N =
    ∑ n ∈ rows .first N (halfZ N),
      Cell.tWeight N n * (ordinary .first N (halfZ N) (halfY N) (N-n):ℝ) / 2 := by
  have h := t_sum_S N (band N (halfZ N) (halfY N)) id
  simp only [id_eq] at h
  rw [tDebit,h,t_sum_S,t_sum_S]
  simp only [ordinary,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,sum_div,←sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  ring
lemma t_active (N : ℕ) :
    (∑ q ∈ band N (halfZ N) (halfY N), tS N q) = ∑ q ∈ marks N, tS N q := by
  rw [marks,activeBand,sum_filter]
  refine sum_congr rfl fun q hq => ?_
  by_cases hd : q ∣ N
  · rw [ite_eq_right (not_not.mpr hd)]
    refine sum_eq_zero fun t ht => ?_
    obtain ⟨hl,_,hc,_⟩ := mem_rows.mp ht
    have hp := (mem_filter.mp (mem_filter.mp hq).1).2.1
    exact ite_eq_right (fun h => tNoCommon hl hc hp h hd)
  · rw [ite_eq_left hd]
lemma t_cap {n : ℕ} (hn : 4 ≤ N) (ht : n ∈ rows .first N (halfZ N)) :
    Cell.tWeight N n ≤ 2 * log N / 3 := by
  obtain ⟨hl,hp,hc,_⟩ := mem_rows.mp ht
  have hh := t_prime_clean_bound hn hl
  rw [ChenTent.clean,ite_eq_left ⟨hp,hc⟩,ChenTent.raw,
    ArithmeticFunction.vonMangoldt_apply_prime hp] at hh
  rw [Cell.tWeight,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (by norm_num)
set_option maxHeartbeats 5000000 in
lemma t_cap_d (hn : 4 ≤ N) (hd : 0 < d) :
    tS N d ≤ ((N:ℝ)/d) * (2 * log N / 3) := by
  let s := (rows .first N (halfZ N)).filter (fun t => d ∣ N-t)
  have ht (t : ℕ) (h : t ∈ s) : t < N ∧ d ∣ N-t :=
    ⟨(mem_rows.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hc : s.card ≤ N / d := by
    have hi : s.card ≤ (Icc 1 (N/d)).card := by
      refine card_le_card_of_injOn (fun t => (N-t)/d) ?_ ?_
      · intro t h
        obtain ⟨hl,he⟩ := ht t h
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr
          (by simpa using Nat.le_of_dvd (by omega : 0 < N-t) he),
          Nat.div_le_div_right (Nat.sub_le _ _)⟩
      · intro t h u h' e
        obtain ⟨hl,he⟩ := ht t h
        obtain ⟨hl',he'⟩ := ht u h'
        have hmul := congrArg (fun n : ℕ => d*n) e
        change d*((N-t)/d) = d*((N-u)/d) at hmul
        rw [Nat.mul_div_cancel' he,Nat.mul_div_cancel' he'] at hmul
        omega
    simpa using hi
  have hc' : (s.card:ℝ) ≤ (N:ℝ)/d := (Nat.cast_le.mpr hc).trans Nat.cast_div_le
  rw [tS,←sum_filter]
  have hL := log_natCast_nonneg N
  calc
    _ ≤ ∑ _t ∈ s, 2 * log N/3 := sum_le_sum fun t h => t_cap hn (mem_filter.mp h).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc' (by positivity)
lemma tSquare_piece (hn : 4 ≤ N) (hp : q.Prime) :
    tS N (sq q) ≤
      (N:ℝ) * (2*log N/3) * (1/((q:ℝ)-1) - 1/(q:ℝ)) := by
  have hq : (1:ℝ) < q := by exact_mod_cast hp.one_lt
  have hq' : (0:ℝ) < q := by linarith
  have hq'' : 0 < (q:ℝ)-1 := by linarith
  have h : 1/(q:ℝ)^2 ≤ 1/((q:ℝ)-1)-1/(q:ℝ) := by
    field_simp
    linarith
  have hL := log_natCast_nonneg N
  apply (t_cap_d hn (pow_pos hp.pos 2)).trans
  rw [Nat.cast_pow,show (N:ℝ)/(q:ℝ)^2 * (2*log N/3) =
      (N:ℝ)*(2*log N/3)*(1/(q:ℝ)^2) by ring]
  exact mul_le_mul_of_nonneg_left h (by positivity)
end
end Packets.HalfLine
namespace Reciprocal
open Targets Finset Real
variable {u v : ℝ}
set_option maxHeartbeats 5000000 in
theorem endpoint_short (hu : 80 ≤ u) :
    u * exp (-u/2) ≤ 1/10^14 := by
  have hx : (10:ℝ)^16 ≤ exp (19*u/40) := calc
    _ ≤ (2.7:ℝ)^38 := by norm_num
    _ ≤ (exp 1)^38 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp (↑(38:ℕ)*1) := (exp_nat_mul 1 38).symm
    _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hu])
  have hl : u/40 ≤ exp (u/40) := by linarith only [add_one_le_exp (u/40)]
  have hm := mul_le_mul hx hl (by linarith) (exp_pos _).le
  rw [← exp_add,show 19*u/40 + u/40 = u/2 by ring] at hm
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num)]
  linarith only [hm,hu]
set_option maxHeartbeats 5000000 in
theorem t2_short (g : GRH) (hu : 80 ≤ u) (huv : u ≤ v) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/((p:ℝ)-1)) ≤ log (v/u) + 1/1000000000000 := by
  have he : 2 ≤ exp u := by linarith only [hu,add_one_le_exp u]
  have he' : exp u ≤ exp v := exp_le_exp.mpr huv
  have hr := reciprocal_tail (by positivity : 0 < exp u/2) (show exp u/2 ≤ exp v by linarith)
    s (fun p hp => ⟨by linarith only [he,(hs p hp).2.1], (hs p hp).2.2⟩)
  rw [sum_sub_distrib] at hr
  have hl : 1/(exp u/2) ≤ u * exp (-u/2) := by
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_right hu (exp_pos u).le,
      exp_le_exp.mpr (show u/2 ≤ u by linarith),exp_pos u]
  linarith only [hr, hl, endpoint_short hu, endpoint_short (hu.trans huv),
    t2 g (by linarith) huv s hs, show 0 ≤ 1 / exp v by positivity]
end Reciprocal
end SignedReflection
namespace ChenTent.Late
section
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (A B scale scale_eq scale_pos grid short_interval unit)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
theorem log_quarter {x : ℝ} (hx : 1/4 ≤ x) : -log x ≤ 1.4 := by
  have hh := log_le_log (by norm_num : 0 < (1/4:ℝ)) hx
  rw [log_div one_ne_zero (by norm_num),log_one,show (4:ℝ) = 2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)] at hh
  linarith only [log_two_lt_d9,hh]
def longMass (d : Cell) (N q : ℕ) := ∑ r ∈ d.long, ∑ s ∈ d.long,
  d.G (log r) * d.G (log s) * H (alpha N) ((q:ℝ)*r*s/N)
end
namespace Mid
section
open Flex (slab_flex)
open Real Finset MeasureTheory SignedReflection.Targets SignedReflection.Reciprocal
open scoped ArithmeticFunction
variable {a R b y w x u : ℝ} {p : ℕ}
def kappa : ℝ := 1 + 1.4/166
def test (a R : ℝ) (p : ℕ) := kappa * (H a (p/R)*thetaWeight 1 p)
theorem test_zero (ha : Band a) (hR : 0 < R) (h : R ≤ p) : test a R p = 0 := by
  rw [test,end_zero ha hR h,zero_mul,mul_zero]
set_option maxHeartbeats 5000000 in
theorem test_sum (g : GRH) (ha : Band a) {u : ℝ} (hu : 82 ≤ u) (hR : 0 < R)
    (S : Finset ℕ) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test a R p) ≤ 1.0085/6*R := by
  by_cases h : exp u ≤ R
  · have ha' := ha.pos
    have hc : a*R ≤ R/4 := by linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le]
    have hh := (theta_slab ha hR S).trans (slab_flex g (mul_pos ha' hR)
      hc ((exp_le_exp.mpr hu).trans h))
    unfold test
    rw [← mul_sum]
    apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
    rw [mul_assoc kappa]
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ kappa by norm_num [kappa])).trans ?_
    unfold kappa
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (a*R)),
      mul_nonneg (sq_nonneg (a*R)) hR.le]
  rw [sum_eq_zero (fun p hp => test_zero ha hR ((not_le.mp h).trans (hs p hp)).le)]
  positivity
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
def A (L : ℝ) := L / 3
theorem large_nat (hL : 250 ≤ log N) : 100000 ≤ N := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hL
    norm_num at hL
  have hh : 100000 ≤ (N:ℝ) := by
    calc
      _ ≤ (2:ℝ)^17 := by norm_num
      _ ≤ (exp 1)^17 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
      _ = _ := (exp_nat_mul 1 17).symm
      _ ≤ exp (log N) := exp_le_exp.mpr (by push_cast; linarith)
      _ = _ := exp_log (by positivity)
  exact_mod_cast hh
set_option maxHeartbeats 5000000 in
lemma symmetric (d : Cell) (hv : Band (alpha N)) (hn : 0 < N) (hq : q.Prime) (hb : 0 ≤ B (log N) q)
    (hr : r.Prime) (hs : s.Prime) (hrL : 83 ≤ log r) (hsL : 83 ≤ log s) :
    B (log N) q * (d.G (log r) * d.G (log s) * H (alpha N) ((q:ℝ)*r*s/N)) ≤
      test (alpha N) (scale N q r) s + test (alpha N) (scale N q s) r := by
  let x := (q:ℝ)*r*s/N
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hw : d.G (log r)*d.G (log s)*H (alpha N) x ≤ H (alpha N) x :=
    mul_le_of_le_one_left (H_bounds _ _).1
      ((mul_le_of_le_one_right (d.G_bounds _).1 (d.G_bounds _).2).trans (d.G_bounds _).2)
  apply le_trans (mul_le_mul_of_nonneg_left hw hb)
  have hx₁ : (s:ℝ)/scale N q r = x := scale_eq hn hq hr s
  have hx₂ : (r:ℝ)/scale N q s = x := by
    rw [scale_eq hn hq hs]
    unfold x
    ring
  rw [test,test,theta_prime hr,theta_prime hs,hx₁,hx₂]
  by_cases hz : H (alpha N) x = 0
  · simp [hz]
  have he : B (log N) q = log r + log s - log x := by
    unfold B x
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  have hB : B (log N) q ≤ kappa*(log r + log s) := by
    unfold kappa
    linarith only [log_quarter (H_range hv hz).1,he,hrL,hsL]
  linarith only [mul_le_mul_of_nonneg_right hB (H_bounds (alpha N) x).1]
set_option maxHeartbeats 5000000 in
lemma row_bound (g : GRH) (hn : 0 < N) (hL : 250 ≤ log N) (hq : q.Prime)
    (hlog : log q ≤ log N / 3) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ A (log N) < log p) :
    (∑ r ∈ S, ∑ s ∈ S, test (alpha N) (scale N q r) s) ≤
      1.0085/6 * ((N:ℝ)/q) *
        (log ((B (log N) q - A (log N))/A (log N)) + 1/1000000000) := by
  let a := A (log N)
  let b := B (log N) q - a
  let T := S.filter fun r : ℕ => log r ≤ b
  have ha : 83 ≤ a := by unfold a A; linarith
  have hab : a ≤ b := by unfold b B a A; linarith
  have hlow : ∀ s ∈ S, exp a < (s:ℝ) := fun s h =>
    (lt_log_iff_exp_lt (by exact_mod_cast (hs s h).1.pos)).mp (hs s h).2
  have hsum : (∑ r ∈ T, 1/(r:ℝ)) ≤ log (b/a) + 1/1000000000 := by
    have hh := t2 g (by linarith) hab T (by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1,(hlow p h).le,
        (log_le_iff_le_exp (by exact_mod_cast (hs p h).1.pos)).mp h'⟩)
    linarith only [hh,endpoint_short (by linarith : 80 ≤ a),endpoint_short (by linarith : 80 ≤ b)]
  have hdel : (∑ r ∈ S, ∑ s ∈ S, test (alpha N) (scale N q r) s) =
      ∑ r ∈ T, ∑ s ∈ S, test (alpha N) (scale N q r) s := by
    symm
    apply sum_subset (filter_subset _ _)
    intro r hr hr'
    have hor : b < log r := lt_of_not_ge (fun h => hr' (mem_filter.mpr ⟨hr,h⟩))
    have h₀ := hq.pos
    have h₁ := (hs r hr).1.pos
    have hX := scale_pos hn hq (hs r hr).1
    have hx : scale N q r < exp a := by
      apply (log_lt_iff_lt_exp hX).mp
      rw [scale,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
      unfold b B at hor
      linarith only [hor]
    exact sum_eq_zero fun s h => test_zero (band (large_nat hL)) hX (hx.trans (hlow s h)).le
  rw [hdel]
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity :
    0 ≤ 1.0085/6 * ((N:ℝ)/q)))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hp := (hs r (mem_filter.mp hr).1).1
  refine (test_sum g (band (large_nat hL)) (u:=a) (by linarith) (scale_pos hn hq hp) S hlow).trans_eq ?_
  unfold scale
  have := hp.pos
  have := hq.pos
  field_simp
end
section
open ChenTent.Medium (unit grid price)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
set_option maxHeartbeats 5000000 in
theorem per_prime (g : GRH) (hn : 0 < N) (hL : 250 ≤ log N)
    (hq : q.Prime) (_hz : 0.089*log N < log q) (hl : log q ≤ log N/3) (d : Cell)
    (hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p) :
    log N / 4 * longMass d N q ≤
      ((N:ℝ)/6 * (1.0085/2)) * unit (log N) q := by
  have hb : 0 < B (log N) q := by unfold B; linarith
  have hs₀ : ∀ p ∈ d.long, 83 ≤ log p := fun p hp => by
    have hh := (hs p hp).2
    unfold A at hh
    linarith only [hh,hL]
  have he : B (log N) q * longMass d N q ≤
      2 * ∑ r ∈ d.long, ∑ s ∈ d.long, test (alpha N) (scale N q r) s := by
    unfold longMass
    simp only [mul_sum]
    have h := sum_le_sum (s := d.long) fun r hr => sum_le_sum (s := d.long) fun s h =>
      symmetric d (band (large_nat hL)) hn hq hb.le (hs r hr).1 (hs s h).1 (hs₀ r hr) (hs₀ s h)
    simp only [sum_add_distrib] at h
    have ht : (∑ r ∈ d.long, ∑ s ∈ d.long, test (alpha N) (scale N q s) r) =
        ∑ r ∈ d.long, ∑ s ∈ d.long, test (alpha N) (scale N q r) s := sum_comm
    rw [ht,← two_mul] at h
    simpa only [mul_sum] using h
  have hrow := row_bound g hn hL hq hl d.long hs
  have h₁ := he.trans (mul_le_mul_of_nonneg_left hrow (by norm_num))
  apply le_of_mul_le_mul_left _ hb
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ log N / 4 by linarith)
  unfold unit
  unfold A at h₂
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq.pos
  field_simp at h₂ ⊢
  linarith only [h₂]
theorem short_interval (d : Cell) (hb : d.b = log N)
    (hz : 0.089 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y)
    (hq : q ∈ d.short N) :
    Nat.Prime q ∧ 0.089*log N < log q ∧ log q ≤ log N/3 := by
  rw [short,Q] at hq
  obtain ⟨hr,hpr,hz',-⟩ := mem_filter.mp hq
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hpr.pos
  have hu := (log_le_iff_le_exp hq₀).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans
      (Nat.floor_le (exp_pos _).le))
  exact ⟨hpr,hz.trans_lt ((lt_log_iff_exp_lt hq₀).mpr hz'),by linarith only [hu,hb,hy]⟩
set_option maxHeartbeats 5000000 in
theorem cell_main (g : GRH) (hL : 250 ≤ log N) (d : Cell) (hb : d.b = log N)
    (hz : 0.089 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * 0.2832 := by
  have hn : 0 < N := by have := large_nat hL; omega
  have hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p := by
    intro p hp
    obtain ⟨_,hpr,hlo,-⟩ := mem_filter.mp hp
    exact ⟨hpr,hy.trans_lt hlo⟩
  have hy' : log N/3 ≤ d.Y := by linarith only [hy,d.hpos]
  have hshort : ∀ q ∈ d.short N, Nat.Prime q ∧ 0.089*log N < log q ∧ log q ≤ log N/3 :=
    fun _ hq => short_interval d hb hz hy' hq
  have h₁ := (grid g hL (d.short N) hshort).trans price
  have he : d.tL N (fun _ => 1) = ∑ q ∈ d.short N, log N / 4 * longMass d N q := by
    rw [tL_eq,hb,mul_sum]
    simp only [longMass,Nat.cast_mul,mul_one]
  rw [he]
  calc
    _ ≤ ∑ q ∈ d.short N, ((N:ℝ)/6 * (1.0085/2)) * unit (log N) q :=
      sum_le_sum fun q hq => per_prime g hn hL (hshort q hq).1
        (hshort q hq).2.1 (hshort q hq).2.2 d hs
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) N),
        Nat.cast_nonneg (α := ℝ) N]
end
end Mid
end ChenTent.Late
namespace SpectralChen
namespace Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory ChenTent.Late
variable {N n d : ℕ}
def tScaled (N : ℕ) (x : ℝ) : ℂ := H (alpha N) (x/N)
theorem tScaled_continuous (N : ℕ) : Continuous (tScaled N) :=
  by unfold tScaled H shape; fun_prop
def tTransform (N : ℕ) (τ : ℝ) := mellin (tScaled N) (line τ)
def tWave (N n : ℕ) (τ : ℝ) := Fourier.mellin τ n * tTransform N τ
structure tConvergence (N : ℕ) : Prop where
  direct : MellinConvergent (tScaled N) ((1/2:ℝ):ℂ)
  vertical : Complex.VerticalIntegrable (mellin (tScaled N)) (1/2)
theorem tWave_integrable (h : tConvergence N) (hn : 0 < n) :
    Integrable (tWave N n) := by
  have hf : Continuous (fun τ => Fourier.mellin τ n) := by
    simp only [mellin_eq, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0),line]
    fun_prop
  have hi := h.vertical
  unfold Complex.VerticalIntegrable at hi
  have hi' : Integrable (tTransform N) volume := by
    unfold tTransform line
    convert hi using 1
  exact Integrable.bdd_mul hi'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall
      (fun τ => (Fourier.mellin_norm τ n).le))
theorem tInversion (h : tConvergence N) (hn : 0 < n) :
    (1 / (2*π) : ℝ) • (∫ τ, tWave N n τ) = (H (alpha N) ((n:ℝ)/N) : ℂ) := by
  have he := mellinInv_mellin_eq (1/2) (tScaled N) (Nat.cast_pos.mpr hn)
    h.direct h.vertical (tScaled_continuous N).continuousAt
  simpa [tWave,tTransform,mellin_eq,line,mellinInv,tScaled,smul_eq_mul]
    using he
theorem tConvergence_of (hn : 0 < N) (ha : Band (alpha N)) : tConvergence N := by
  have hd : Decay (tScaled N) := (scaled_H ha N hn).decay
  constructor
  · simpa [line] using hd.direct 0
  · unfold Complex.VerticalIntegrable
    exact hd.vertical
variable (c : Cell) {D J B₁ : ℝ}
def tIntegrand (N : ℕ) (F : ℕ → ℝ) (τ : ℝ) : ℂ :=
  ∑ i ∈ c.sample N, c.multiplier i F * tWave N (prod i) τ
set_option maxHeartbeats 5000000 in
theorem tL_mellin (h : tConvergence N) (F : ℕ → ℝ) :
    (c.tL N F : ℂ) =
      ((c.b / 4:ℝ):ℂ) * ((1 / (2*π) : ℝ) • (∫ τ, c.tIntegrand N F τ)) := by
  have hp (i : Triple) (hi : i ∈ c.sample N) : 0 < prod i := by
    obtain ⟨hq,h'⟩ := mem_product.mp hi
    obtain ⟨hr,hs⟩ := mem_product.mp h'
    exact Nat.mul_pos (Nat.mul_pos (mem_filter.mp hq).2.1.pos (mem_filter.mp hr).2.1.pos)
      (mem_filter.mp hs).2.1.pos
  unfold tL tIntegrand
  rw [Complex.ofReal_sum,integral_finsetSum _ (fun i hi =>
    (tWave_integrable h (hp i hi)).const_mul (c.multiplier i F)),smul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_const_mul, ← mul_smul_comm, tInversion h (hp i hi)]
  unfold tDensity multiplier
  push_cast
  ring
open SpectralChen.Intervals.Fourier
theorem tResidue_eq (N d : ℕ) (τ : ℝ) :
    c.tIntegrand N (residue N d) τ =
      (c.rectangle N τ).original N d * tTransform N τ := by
  simp only [tIntegrand,sample,sum_product,Rectangle.original,rectangle,sum_mul]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  dsimp only [multiplier,prod,tWave,residue]
  simp only [Nat.cast_mul,mellin_mul,Complex.ofReal_mul,apply_ite Complex.ofReal]
  split_ifs <;> push_cast <;> ring
set_option maxHeartbeats 5000000 in
theorem tReference_eq (N d : ℕ) (τ : ℝ) (hu : ∀ p ∈ c.long, p.Coprime d) :
    c.tIntegrand N (reference d) τ = (c.rectangle N τ).main d * tTransform N τ := by
  simp only [tIntegrand,sample,sum_product,Rectangle.main,rectangle]
  rw [sum_filter,mul_sum,sum_div,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  rw [pow_two,sum_mul,sum_mul,sum_div,sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [mul_sum,sum_mul,sum_div,sum_mul]
  refine sum_congr rfl fun s hs => ?_
  dsimp only [multiplier,prod,tWave,reference]
  have h₁ := hu r hr
  have h₂ := hu s hs
  simp only [Nat.coprime_mul_iff_left,mellin_mul,Complex.ofReal_mul,apply_ite Complex.ofReal]
  split_ifs <;> first | (exfalso; tauto) | (push_cast; ring)
def tEnergy (N : ℕ) (K : ℝ → ℝ) :=
  (1 / (2*π)) * ∫ τ, K τ ^ 2 * ‖tTransform N τ‖
set_option maxHeartbeats 5000000 in
theorem tIntegrated (ha : Band (alpha N)) (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) {K : ℝ → ℝ} (hk : ∀ τ, 0 ≤ K τ)
    (ht : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K τ)
    (hi : Integrable (fun τ => K τ ^ 2 * ‖tTransform N τ‖)) :
    |c.tL N (residue N d) - c.tL N (reference d)| ≤
      c.b / 4 * c.cost N d * tEnergy N K := by
  let F := residue N d - reference d
  have he : c.tL N F = c.tL N (residue N d) - c.tL N (reference d) := by
    simp only [tL,F,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have hτ (τ : ℝ) : c.tIntegrand N F τ =
      ((c.rectangle N τ).original N d - (c.rectangle N τ).main d) * tTransform N τ := by
    rw [sub_mul,← c.tResidue_eq,← c.tReference_eq N d τ (c.long_unit hD hY hd)]
    simp only [tIntegrand,F,multiplier,Pi.sub_apply,mul_sub,Complex.ofReal_sub,
      sub_mul,sum_sub_distrib]
  have hpt (τ : ℝ) : ‖c.tIntegrand N F τ‖ ≤ c.cost N d * (K τ ^ 2 * ‖tTransform N τ‖) := by
    rw [hτ τ,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (c.actual hz hD hY hd hc τ (hk τ) (ht τ)) (norm_nonneg _)
  have hi' := norm_integral_le_of_norm_le (hi.const_mul (c.cost N d))
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at hi'
  have hb := c.bpos
  rw [← he,← Real.norm_eq_abs,← Complex.norm_real,c.tL_mellin (tConvergence_of hn ha),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi'
    (by positivity : (0:ℝ) ≤ 1/(2*π))) (by positivity : 0 ≤ c.b / 4)).trans_eq ?_
  unfold tEnergy
  ring
set_option maxHeartbeats 5000000 in
theorem tKernel_energy (ha : Band (alpha N)) (hn : 0 < N) {K : ℝ → ℝ} (hK : Continuous K)
    (hi : Integrable (fun τ => K τ ^ 2 * (τ^2 + 15/4)⁻¹)) :
    Integrable (fun τ => K τ ^ 2 * ‖tTransform N τ‖) ∧
    tEnergy N K ≤ (√(N:ℝ)*100) * ((1 / (2*π)) * ∫ τ, K τ ^ 2 * (τ^2 + 15/4)⁻¹) := by
  have hl : Integrable (tTransform N) := by
    have h := (tConvergence_of hn ha).vertical
    unfold Complex.VerticalIntegrable at h
    unfold tTransform line
    convert h using 1
  have hu (τ : ℝ) :
      ‖K τ ^ 2 * ‖tTransform N τ‖‖ ≤ (√(N:ℝ)*100) * (K τ ^ 2 * (τ^2 + 15/4)⁻¹) := by
    rw [Real.norm_of_nonneg (by positivity),mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((scaled_H ha N hn).bound τ) (sq_nonneg _)
  have ht := (hi.const_mul (√(N:ℝ)*100)).mono'
    ((hK.pow 2).aestronglyMeasurable.mul hl.norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall hu)
  refine ⟨ht,?_⟩
  have hb := integral_mono ht (hi.const_mul (√(N:ℝ)*100)) (fun τ => (le_abs_self _).trans (hu τ))
  rw [integral_const_mul] at hb
  rw [tEnergy,mul_left_comm (√(N:ℝ)*100)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)
set_option maxHeartbeats 5000000 in
theorem tT8_T9 (ha : Band (alpha N)) (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 d J B₁) :
    |c.tL N (residue N d) - c.tL N (reference d)| ≤
      c.b / 4 * c.cost N d * ((√(N:ℝ)*100) * Moment.price (B₁+J*log d) J) := by
  have hC := add_nonneg hb (mul_nonneg hj (log_natCast_nonneg d))
  have h := Moment.T8 hC hj
  have he := tKernel_energy ha hn (Moment.major_continuous _ _) h.1
  have hl : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ Moment.major (B₁+J*log d) J τ := by
    intro τ f hf χ hχ
    have hfd := Finset.mem_erase.mp hf
    have hd0 := (Nat.mem_divisors.mp hfd.2).2
    have hf0 : 0 < (f:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hfd.2
    have hfd' := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_divisors hfd.2)
    have hlog := log_le_log hf0 (by exact_mod_cast hfd' : (f:ℝ) ≤ d)
    refine (ht τ f hf χ hχ).trans ?_
    rw [log_mul hf0.ne' (by positivity),Moment.major]
    linarith only [mul_le_mul_of_nonneg_left hlog hj]
  refine (c.tIntegrated ha hn hz hD hY hd hc (Moment.major_pos hC hj) hl he.1).trans ?_
  have := c.bpos
  exact mul_le_mul_of_nonneg_left (he.2.trans (mul_le_mul_of_nonneg_left h.2 (by positivity)))
    (by unfold cost; positivity)
open SmoothingLimit
end Intervals.Rows.Ordered.Cell
namespace Resolvent
section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open Real Finset
open ChenTent.Late
def tReflection (c : Cell) (N : ℕ) : Average :=
  weightedRows N (c.sample N) prod (fun a => c.tDensity N a / ((N:ℝ)/6))
def tReflectedRef (c : Cell) (N : ℕ) (P : List ℕ) : Average :=
  ∑ a ∈ c.sample N, (c.tDensity N a / ((N:ℝ)/6)) • conditional (P ++ seven) (prod a)
def tReflectedSample (c : Cell) (N : ℕ) (P : List ℕ) (key C : ℝ) : Sample :=
  ⟨N,1,true,key,C,tReflection c N,tReflectedRef c N P,P⟩
variable {c : Cell} {N u : ℕ} {P I J A : List ℕ}
theorem tReflection_eq (f : Outcome → ℝ) :
    tReflection c N f = c.tL N (fun u => f (residue N u)) / ((N:ℝ)/6) := by
  unfold tReflection
  rw [Cell.tL,Finset.sum_div]
  simp only [weightedRows,LinearMap.coe_mk,AddHom.coe_mk,div_mul_eq_mul_div]
theorem tReflected_trace {c : Cell} {N : ℕ} {P J : List ℕ}
    (hP : (P ++ seven).Nodup) (hnd : J.Nodup) (hJ : J ⊆ P ++ seven)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬p ∣ N) :
    (tReflection c N - tReflectedRef c N P) (bits N J) =
      (c.tL N (Cell.residue N J.prod) - c.tL N (Cell.reference J.prod)) / ((N:ℝ)/6) := by
  rw [LinearMap.sub_apply,tReflection_eq,sub_div]
  simp only [tReflectedRef,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Cell.tL,trace_residue hnd hp ha,conditional_hits hP hnd hJ hp ha,
    div_mul_eq_mul_div,Finset.sum_div]
end
namespace Finite
open SpectralChen.Intervals.Rows.Ordered
section
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open Real Finset
variable {c : Cell} {N : ℕ} {I J : List ℕ}
set_option maxHeartbeats 5000000 in
theorem midReflection_mixed {M : ℝ} (hN : 0 < N) (hz : 2 ≤ c.z) (ha : c.Z ≤ c.Y-c.h)
    (hb : 0.20 ≤ M) (hsep : c.b-2*c.Y ≤ c.Y-c.h) (hd : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (hact : ∀ p ∈ J, ¬p ∣ N) (ho : ∀ p ∈ J, 3 ≤ p)
    (I : List ℕ) :
    0 ≤ tReflection c N (joint N I J) ∧
    tReflection c N (joint N I J) ≤ 12*c.b * M * (J.map g).prod := by
  rw [tReflection_eq]
  constructor
  · exact div_nonneg (sum_nonneg (fun a _ => mul_nonneg (c.tDensity_nonneg N a)
      (residue_nonnegative N (prod a) I J))) (by positivity)
  let F := fun u => joint N I J (residue N u)
  have hk := c.tLattice_bound hN hz ha (c.fiber_two hsep N) (F:=F)
    (fun u => residue_nonnegative N u I J)
  have hj := list_primes_pos hp
  have hw : Cell.tLatticeSum N c.z F ≤ (N:ℝ)/J.prod * (2/3) := by
    unfold Cell.tLatticeSum
    calc
      _ ≤ ∑ u ∈ Cell.lattice N c.z, if J.prod ∣ N-u then (2:ℝ)/3 else 0 := by
        apply sum_le_sum
        intro u hu
        have hn := mem_range.mp (mem_filter.mp hu).1
        have hb' := (ChenTent.Late.H_bounds (ChenTent.Late.alpha N) ((u:ℝ)/N)).2
        dsimp only [F,joint,bits]
        rw [hit_prod hn hd hp hact,mask_value _ hn]
        split_ifs <;> norm_num; exact hb'
      _ ≤ ∑ u ∈ range N, if J.prod ∣ N-u then (2:ℝ)/3 else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by split <;> norm_num
      _ ≤ _ := by
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (lattice_count hj N) (by norm_num)
  have hd' := hk.trans (mul_le_mul_of_nonneg_left hw
    (by have := c.bpos; positivity))
  refine (div_le_div_of_nonneg_right hd' (by positivity : (0:ℝ) ≤ (N:ℝ)/6)).trans ?_
  have hG := prod_nat_g ho
  have hℓ := c.bpos
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [mul_le_mul hb hG (by norm_num) (by linarith)]
structure MidInput (c : Cell) (N : ℕ) (P : List ℕ) (C M : ℝ) : Prop where
  positive : 0 < N
  large : 1 ≤ log N
  height : c.b ≤ 1.05 * log N
  lower : 0.20 ≤ M
  cutoff : 2 ≤ c.z
  support : c.Z ≤ c.Y - c.h
  separated : c.b-2*c.Y ≤ c.Y-c.h
  nodup : (P ++ seven).Nodup
  primes : ∀ p ∈ P ++ seven, Nat.Prime p ∧ 3 ≤ p
  min : 3.6 ≤ log N * v (P ++ seven)
  scale : 1 ≤ C
  mass : c.tL N (fun _ => 1) ≤ M * ((N:ℝ)/6)
  survival : ∀ a ∈ c.sample N, prod a < N →
    prob (N * prod a) (P ++ seven) ≤ C * v (P ++ seven)
namespace MidInput
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key : ℝ}
    (h : MidInput c N P C M)
include h
set_option maxHeartbeats 5000000 in
theorem reference_bound {B : ℝ} (hB : 0 ≤ B)
    (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (hu : ∀ a ∈ c.sample N, prod a < N → prob (N * prod a) I ≤ B) :
    0 ≤ tReflectedRef c N P (joint N I A) ∧
    tReflectedRef c N P (joint N I A) ≤ B * M * (A.map g).prod := by
  have hf := he
  have hd := h.nodup
  have hp := h.primes
  rw [hf] at hd hp
  have hg := g_product_pos (A:=A) fun p hm => (hp p (by simp [ha.subset hm])).2
  have hn := h.positive
  have hw (a : Cell.Triple) := div_nonneg (c.tDensity_nonneg N a)
    (by positivity : (0:ℝ) ≤ (N:ℝ)/6)
  have hsum : ∑ a ∈ c.sample N, c.tDensity N a / ((N:ℝ)/6) ≤ M := by
    rw [←sum_div,div_le_iff₀ (by positivity)]
    simpa [Cell.tL] using h.mass
  simp only [tReflectedRef,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hf]
  constructor
  · apply sum_nonneg
    intro a _
    exact mul_nonneg (hw a) (conditional_bound hd hp ha).1
  calc
    _ ≤ ∑ a ∈ c.sample N, c.tDensity N a / ((N:ℝ)/6) * (B*(A.map g).prod) := by
      apply sum_le_sum
      intro a hm
      by_cases hl : prod a < N
      · apply mul_le_mul_of_nonneg_left _ (hw a)
        exact (conditional_bound hd hp ha).2.trans (mul_le_mul_of_nonneg_right
          (hu a hm hl) hg.le)
      · rw [c.tDensity_zero hn (not_lt.mp hl),zero_div,zero_mul,zero_mul]
    _ ≤ _ := by
      rw [←sum_mul]
      linarith only [mul_le_mul_of_nonneg_right hsum (mul_nonneg hB hg.le)]
set_option maxHeartbeats 5000000 in
theorem reference_main (he : P ++ seven = J ++ I) (ha : A.Sublist J) :
    tReflectedRef c N P (joint N I A) ≤ C * v I * M * (A.map g).prod := by
  have hf := he
  have hd := h.nodup
  have hp := h.primes
  have hv : 0 < v (P ++ seven) := (prob_range (N:=N) hd (fun p hm => (hp p hm).2)).2.2
  rw [hf] at hd hp
  have ht : 0 < v I := (prob_range (N:=N) (hd.sublist (List.sublist_append_right _ _)) (fun p hm => (hp p (by simp [hm])).2)).2.2
  have hc := h.scale
  apply (h.reference_bound (B:=C * v I) (by
    exact mul_nonneg (zero_le_one.trans hc) ht.le) he ha ?_).2
  intro a hm hl
  have hu := prob_prefix (N:=N * prod a) hd (fun p h => (hp p h).2)
  rw [←hf] at hu
  apply le_of_mul_le_mul_right _ hv
  exact hu.trans ((mul_le_mul_of_nonneg_right (h.survival a hm hl) ht.le).trans_eq (by ring))
set_option maxHeartbeats 5000000 in
theorem finite_product_cap :
    Lattice (tReflectedSample c N P key C) (M/0.2814) 1.007 (12*c.b) (P++seven) := by
  have hm := h.lower
  have hs : 0 < M / 0.2814 := div_pos (by linarith only [hm]) (by norm_num)
  have hu : unitPrice (tReflectedSample c N P key C) (M/0.2814) = M := by
    simp [unitPrice,tReflectedSample,Sample.M]
    ring
  have hp := h.primes
  refine ⟨h.large,h.scale,hs,Nat.one_pos,fun p hm => (hp p hm).2,
    by linarith only [c.bmin],?_,?_,?_⟩
  · have hl := h.large
    have hl' : 0 < log N := by linarith
    simp only [Sample.lam,Sample.L,tReflectedSample]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h.min hl'.le,h.height]
  · intro J I A he ha hact
    rw [hu]
    have hs' := ha.trans (show J.Sublist (P ++ seven) by rw [he]; exact List.sublist_append_left _ _)
    exact midReflection_mixed h.positive h.cutoff h.support h.lower h.separated (h.nodup.sublist hs')
      (fun p hm => (hp p (hs'.subset hm)).1) hact (fun p hm => (hp p (hs'.subset hm)).2) I
  · intro J I A he ha _
    rw [hu]
    have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
    have hr := h.reference_bound zero_le_one he ha
      (fun _ _ _ => (prob_range (h.nodup.sublist hi)
        (fun p hm => (hp p (hi.subset hm)).2)).2.1)
    rw [one_mul] at hr
    exact ⟨hr.1,hr.2,h.reference_main he ha⟩
theorem product_seed {r t h' : ℝ} (hr : c.b ≤ r) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t h' (P++seven) []
      (fun _ => (13*r,1.007)) := by
  have hc := h.finite_product_cap (key:=key)
  apply hc.seed
  have hu := (lam_small hc.large 1).2.1
  linarith only [hr,c.bpos,mul_le_mul_of_nonneg_right hu c.bpos.le]
end MidInput
end
section
open Real SignedStep
namespace MidInput
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key t w : ℝ}
    {F : ℕ → ℝ} (h : MidInput c N P C M)
include h
set_option maxHeartbeats 5000000 in
theorem amplitude (hL : 42 ≤ log N)
    (hb : ProductBound N (tReflection c N - tReflectedRef c N P) (A ++ I) F)
    (hf : ModulusCost F) (he : P ++ seven = J ++ I) (ha : A.Sublist J) :
    |value (tReflectedSample c N P key C) (M / 0.2814) I A| ≤
      1.00001 * 2 ^ I.length / v I * (A.prod * F A.prod / M) := by
  let D := tReflectedSample c N P key C
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hM : 0 < M := by linarith only [h.lower]
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hA : A.Sublist (P ++ seven) := (List.sublist_append_left _ _).trans hs
  have hp := fun p hm => h.primes p (hA.subset hm)
  have ho := fun p hm => (h.primes p (hi.subset hm)).2
  have hv : 0 < v I := (prob_range (N:=N) (h.nodup.sublist hi) ho).2.2
  have hu := hb.packet_bound (A:=A) (I:=I) (J:=[]) hf D h.large ho
    (fun p hm => (hp p hm).2) (by simpa using h.nodup.sublist hs) (by simp) 1
  simp only [bits,List.map_nil,List.prod_nil,mul_one] at hu
  have hx : D.lam 1 ≤ 0.0000025 := by
    have hL' : 42 ≤ D.L := hL
    have hh : 0 < D.L := by linarith
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL']
  have hF := hf.pos A.prod
  have hz := factor_le D (show 0 < C*0.2814 by positivity) (fun p hm => (hp p hm).1)
  have hfac : D.factor A ≤ (A.prod:ℝ) / 0.2814 := by
    have hle : D.factor A ≤ ((1*A.prod:ℕ):ℝ)/(C*0.2814) := hz.2
    rw [one_mul] at hle
    exact hle.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith only [h.scale]))
  change |value D _ _ _| ≤ _
  rw [value,E,SignedStep.measure,abs_div,abs_mul,abs_of_pos (show 0 < v I * (M/0.2814)
    by positivity),abs_of_nonneg hz.1]
  simp_rw [mul_comm (prefixMask _ _ _)]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul hfac hu (abs_nonneg _) (by positivity))
    (by positivity))
  have hh := mul_le_mul_of_nonneg_right (show 1+4*D.lam 1 ≤ 1.00001 by linarith only [hx])
    (show 0 ≤ 2 ^ I.length * F A.prod by positivity)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity))
  exact le_of_eq (by ring)
set_option maxHeartbeats 5000000 in
theorem price {B : Bounds}
    (hL : 42 ≤ log N)
    (hb : ∀ A : List ℕ, A.Sublist J → log A.prod + log I.prod ≤ t →
      ProductBound N (tReflection c N - tReflectedRef c N P) (A ++ I) F)
    (hf : ModulusCost F) (he : P ++ seven = J ++ I)
    (hp : ∀ (d : ℕ), 0 < d → ∀ k : ℕ, log I.prod ≤ k*w → k*w ≤ t - log d →
      1.00001 * 2 ^ I.length / v I * (d * F d / M) ≤ Min.min (B k).1 (B k).2) :
    ∀ A : List ℕ, A.Sublist J → ∀ k, log I.prod ≤ (k:ℕ)*w →
      Fits (tReflectedSample c N P key C) t w A k →
      Encloses (B k) (value (tReflectedSample c N P key C) (M/0.2814) I A) := by
  intro A ha k hi hk
  have hA : A.Sublist (P ++ seven) := by
    rw [he]
    exact ha.trans (List.sublist_append_left _ _)
  have hprime := fun p hm => (h.primes p (hA.subset hm)).1
  have hpos := list_primes_pos hprime
  rw [Fits,logProduct_eq _ Nat.one_pos hprime] at hk
  change k*w ≤ t - log ((1*A.prod:ℕ):ℝ) at hk
  rw [one_mul] at hk
  have hbd := (h.amplitude (key:=key) hL (hb A ha (by linarith)) hf he ha).trans
    (hp A.prod hpos k hi hk)
  exact ⟨(le_abs_self _).trans ((le_min_iff.mp hbd).1),
    (neg_le_abs _).trans ((le_min_iff.mp hbd).2)⟩
end MidInput
end
end Finite
end Resolvent
end SpectralChen
end
