import Conjectures.Goldbach.FcxValues.GWRealize
import Conjectures.Goldbach.FcxValues.ShortCap

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.GWOdd.
-/

/-
SPDX-License-Identifier: Apache-2.0
Comparison for a family of directions on the square using the three-interval estimate.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace LargeProfile.Extended
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open NumberField Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Spectral Weighted Cyclic.Bridge
open scoped Classical BigOperators

def Gain (p : Nat.Primes) (t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∃ (w : ℝ) (A : Flag), 0 ≤ w ∧ A.pivot (row t) ≠ 0 ∧
    VBound p.val (A.slope (row t)) 0 ∧
    ∀ F : Jets.Fontaine p, Column.PayGW F ((A.slope (row t) : PadicAlgCl p.val) : ℂ_[p]) .D w
      (Energy.RGW .D * g + Shape.square.penalty A*w)

def Net (p : Nat.Primes) (t : PadicAlgCl p.val) (d : ℝ) :=
  Gain p t (d + |padVal t|/2)

variable {K : Type} [Field K] [NumberField K]

lemma quote {t : K} {v : FinPlace K} {d : ℝ}
    (h : Net v.resPrime (v.embedding t) d) :
    QuoteGW .D (row t) v (d * lp v - correction t v) := by
  obtain ⟨w,A,hw,hp,hb,hf⟩ := h
  have he : (fun i => v.embedding (row t i)) = row (v.embedding t) := by
    ext i
    fin_cases i <;> simp [row]
  refine ⟨w,A,hw,?_,?_,fun F => ?_⟩
  · rw [← he,← Flag.map_pivot] at hp
    exact (map_ne_zero _).mp hp
  · rwa [Flag.map_slope,he]
  rw [Flag.map_slope,he,sub_add_cancel,corr_val,sub_neg_eq_add,← add_mul,
    ← mul_assoc,mul_div_cancel_right₀ _ (lp_pos v).ne']
  exact hf F

variable {ι : Type} [Fintype ι]
def Earnings (p : Nat.Primes) (t : ι → PadicAlgCl p.val) (g : ℝ) :=
  ∃ d : ι → ℝ, (∀ i, Net p (t i) (d i)) ∧ g ≤ ∑ i, d i

lemma in_field [IsGalois ℚ K] {i : K} {t : ι → K} {H : ℝ} {g : Nat.Primes → ℝ}
    (h : MarkBoundGW .D K (-0.42030 - Cover.feeGW .D))
    (hi : i^2 = -1) (hw : ∃ w : K, Shape.hex.Root w) (h₂ : ∃ a : K, a^2 = 2)
    (hs : ∀ j, Separated i (t j)) (hg : g.HasFiniteSupport)
    (ha : ∀ σ : K →+* ℂ, ∑ j, cost (σ (t j)) ≤ H)
    (hl : ∀ v : FinPlace K, Earnings v.resPrime (fun j => v.embedding (t j)) (g v.resPrime)) :
    primeSum g ≤ H - Fintype.card ι * 0.42030 := by
  have hn (j) : row (t j) 0 ≠ 0 ∧ ∀ r : ℚ, row (t j) 1 ≠ r*row (t j) 0 := by
    refine ⟨one_ne_zero,fun r => ?_⟩
    change t j ≠ (r:K)*1
    rw [mul_one]
    exact nonrational hi (hs j) r
  have hr (j) : ReadyGW (row (t j)) := by
    refine ⟨hw,h₂,?_⟩
    intro _
    change Nonempty (Split (t j / 1))
    rw [div_one]
    exact splitting hi (hs j)
  choose C hC he using fun j => total (t j)
  have hp : Total (fun v : FinPlace K => g v.resPrime * lp v) (primeSum g) :=
    total_resPrime K (hg.mul_left (fun p => log p.val))
  have hb := h.sum hn hr (hp.sub (Total.sum (s:=Finset.univ) fun j _ => hC j)) (by
    intro v
    obtain ⟨d,hd,hg'⟩ := hl v
    refine ⟨_,fun j => quote (t:=t j) (hd j),?_⟩
    rw [Finset.sum_sub_distrib,← Finset.sum_mul]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hg' (lp_pos v).le) le_rfl)
  have ha' := Finset.expect_le Finset.univ_nonempty (fun σ _ => ha σ)
  rw [Finset.expect_sum_comm] at ha'
  simp_rw [← he] at ha'
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha' hb
  linarith only [ha',hb]

local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

private lemma totally_complex {K : Type} [Field K] {s : Shape} {w : K} (h : s.Root w) :
    IsTotallyComplex K := by
  constructor
  intro v
  refine ⟨v.embedding, fun hv ↦ ?_, v.mk_embedding⟩
  exact (h.map v.embedding).conj_ne (RingHom.congr_fun hv w)

theorem comparison {i : Qbar} {t : ι → Qbar} {H : ℝ} {g : Nat.Primes → ℝ}
    (hi : i^2 = -1) (hs : ∀ j, Identifies i (t j)) (hg : g.HasFiniteSupport)
    (ha : ∀ σ : Qbar →+* ℂ, ∑ j, cost (σ (t j)) ≤ H)
    (hl : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      Earnings p (fun j => σ (t j)) (g p)) :
    primeSum g ≤ H - Fintype.card ι * 0.42030 := by
  obtain ⟨a,ha'⟩ := IsAlgClosed.exists_pow_nat_eq (2:Qbar) (show 0<2 by decide)
  obtain ⟨w,hw⟩ := Shape.hex.exists_root Qbar
  obtain ⟨K,_,_,_,f,hf,hK⟩ := realizationGW
    ((((Set.finite_range t).insert i).insert a).insert w)
    (Realization.suffices_boundGW .D) (sub_pos.mpr (fee_upperGW .D))
  obtain ⟨w',rfl⟩ := hf (Set.mem_insert _ _)
  obtain ⟨a',rfl⟩ := hf (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨i',rfl⟩ := hf (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  choose z hz using fun j => hf (show t j ∈ _ from .inr (.inr (.inr ⟨j,rfl⟩)))
  have hw' : Shape.hex.Root w' := f.injective (by simpa [Shape.Root] using hw)
  refine in_field (t:=z) (i:=i') (hK (totally_complex hw'))
    (f.injective (by rw [map_pow,map_neg,map_one,hi])) ⟨w',hw'⟩
    ⟨a',f.injective (by rw [map_pow,map_ofNat,ha'])⟩ ?_ hg ?_ ?_
  · exact fun j => sep f (by rw [hz]; exact hs j)
  · intro σ
    obtain ⟨τ,rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply,hz] using ha τ
  intro v
  obtain ⟨τ,hτ⟩ := Emb.exists_comp_eq f v.embedding
  rw [← hτ]
  simpa only [RingHom.comp_apply,hz] using hl v.resPrime τ

end LargeProfile.Extended
end

/-
SPDX-License-Identifier: Apache-2.0
Local gains for the profile on [8,23), including joint readings at 2.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace LargeProfile.Extended
open OrderTriple OrderTriple.Column Real MeasureTheory
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral Jets
open scoped Classical Matrix

def income (s w c d : ℝ) :=
  cut 8 9 w c + cut 9 16 w d + cut 9 16 w (2*c-d) + cut 16 23 w c -
    ((log 2 + log 23 - 2*log 3)/2+s)*w

theorem income_eq (s w c d : ℝ) (hd : d ≤ c) :
    income s w c d = amount 8 9 (one w c) + amount 9 16 (two w c d) +
      amount 16 23 (one w c) - s*w := by
  have hv : amount 9 16 (two w c d) = cut 9 16 w d + cut 9 16 w (2*c-d) - (log 16-log 9)*w := by
    have hi (x : ℝ) : IntervalIntegrable (fun t => min w (x * exp (-t))) volume (log 9) (log 16) :=
      Continuous.intervalIntegrable (by fun_prop) ..
    rw [amount,cut,cut,← intervalIntegral.integral_add (hi _) (hi _),
      show (log 16-log 9) * w = ∫ _t in log 9..log 16, w by rw [intervalIntegral.integral_const,smul_eq_mul],
      ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [two, sub_mul]
    have h := mul_le_mul_of_nonneg_right hd (exp_pos (-t)).le
    grind
  have hu (a b : ℝ) : amount a b (one w c) = cut a b w c - (log b - log a)*(w/2) := by
    have hi : Continuous fun t => min w (c * exp (-t)) := by fun_prop
    rw [amount,cut, show (log b - log a)*(w/2) = ∫ _t in log a..log b, w/2 by
        rw [intervalIntegral.integral_const, smul_eq_mul],
      ← intervalIntegral.integral_sub (hi.intervalIntegrable ..) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [one]
    grind
  have he := B_valueGW .D
  unfold BGW at he
  rw [hv,hu,hu,income,← he]
  ring

lemma scaling (s w d c : ℝ) (hc : 0 ≤ c) :
    income s (c*w) c (c*d) = c * income s w 1 d := by
  unfold income
  have eq (a b : ℝ) : cut a b (c*w) c = c * cut a b w 1 := by
    simpa only [mul_one] using cut_smul a b w 1 hc
  rw [eq, eq, show 2*c-c*d=c*(2*1-d) by ring,cut_smul _ _ _ _ hc,cut_smul _ _ _ _ hc]
  ring

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {g g' c d s w : ℝ}

def Chart (t : PadicAlgCl p.val) (s c d : ℝ) : Prop :=
  ∃ A : Flag, Shape.square.penalty A = s ∧ A.pivot (row t) ≠ 0 ∧
    JBound (A.slope (row t)) c d

lemma Gain.mono (h : Gain p t g) (e : g' ≤ g) : Gain p t g' := by
  obtain ⟨w,A,hw,hp,hv,h⟩ := h
  refine ⟨w,A,hw,hp,hv,fun F => ?_⟩
  have he := add_le_add_left (mul_le_mul_of_nonneg_left e (Energy.mass_posGW .D).le)
    (Shape.square.penalty A*w)
  cases h F with
  | iso hf hh hj hg => exact .iso hf hh hj (he.trans hg)
  | dyad hp hf hh hj hn hg => exact .dyad hp hf hh hj (he.trans hn) (he.trans hg)

lemma Net.mono (h : Net p t g) (e : g' ≤ g) : Net p t g' :=
  Gain.mono h (add_le_add_left e _)

lemma Chart.iso (h : Chart t s c d) (hc : 0 ≤ c) (hd : d ≤ c) (hw : 0 ≤ w)
    (hg : 431/3312*g ≤ income s w c d) : Gain p t g := by
  obtain ⟨A,rfl,hp,hj⟩ := h
  refine ⟨w,A,hw,hp,hj.val.mono hc,fun F => .iso
    (one_seg F hj.val.coe _ _ _)
    (two_seg F hj.val.coe (deriv_val F hj) hc hw _ _) (one_seg F hj.val.coe _ _ _) ?_⟩
  rw [income_eq _ _ _ _ hd] at hg
  rw [Energy.R_valGW]
  exact le_sub_iff_add_le.mp hg

lemma Chart.rate {a b : ℝ} (h : Chart t s c d) (hc : 0 ≤ c)
    (ha : a ≤ 1) (hd : c*a ≤ d) (hw : 0 ≤ w) (hg : 431/3312*b ≤ income s w 1 a) :
    Gain p t (c*b) := by
  have hh : Chart t s c (c*a) := by
    obtain ⟨A,he,hp,hj⟩ := h
    exact ⟨A,he,hp,hj.mono le_rfl hd⟩
  refine hh.iso hc (mul_le_of_le_one_right hc ha) (mul_nonneg hc hw) ?_
  rw [scaling _ _ _ _ hc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hg hc

lemma Chart.loss (h : Chart t s c d) (hc : 0 ≤ c) (hd : d ≤ 0) :
    Gain p t (161/431*d) := by
  obtain ⟨A,rfl,hp,hj⟩ := h
  have hj' := hj.mono hc (show -(-d) ≤ d by linarith)
  refine ⟨0,A,le_rfl,hp,hj'.val,fun F => .iso
    (one_seg F hj'.val.coe _ _ _)
    (two_seg F hj'.val.coe (deriv_val F hj') le_rfl le_rfl _ _)
    (one_seg F hj'.val.coe _ _ _) ?_⟩
  rw [Energy.R_valGW,amount,amount,zero_two (by norm_num) (by norm_num) (neg_nonneg.mpr hd)]
  simp [amount,one]
  linarith

lemma Chart.dyad (h : Chart t s c d) (hp' : p.val = 2) (hc : 0 ≤ c)
    (hg : 431/3312*g ≤ (1/8-1/9)*(min 1 c/2) + (1/9-2/23)*joint (1/2) 0 c d +
      (2/23-1/16)*min 0 d) : Gain p t g := by
  obtain ⟨A,rfl,hp,hj⟩ := h
  refine ⟨0,A,le_rfl,hp,hj.val.mono hc,fun F => ?_⟩
  obtain ⟨δ,hδ,he⟩ := choose_deriv F (deriv_val F hj) c
  have hd := (joint_seg F hj.val.coe he hδ le_rfl (by simpa using hc : 2*0 ≤ c)
    zero_lt_one zero_lt_one (by norm_num)).2 0 (by simp)
  rw [show (p.val:ℝ) = 2 by exact_mod_cast hp'] at hd
  have ht : Three F ((A.slope (row t) : PadicAlgCl p.val) : ℂ_[p]) 0 (joint (1/2) 0 c d) := by
    simpa [jointF_eq] using hd
  rw [Energy.R_valGW,mul_zero,add_zero]
  refine .dyad hp' (Duo.silent F hp' (hj.val.mono (min_le_right 1 c)).coe
    (le_min zero_le_one hc) (min_le_left ..)) ht
    (silentTwoXA F (hj.val.mono hc).coe ((deriv_val F hj).mono (min_le_right 0 d))
      (min_le_left ..)) ?_ hg
  have hjt : joint (1/2) 0 c d ≤ 1 := by
    unfold joint
    exact (min_le_right ..).trans ((min_le_right ..).trans
      ((min_le_left ..).trans (by norm_num)))
  linarith only [hg,hjt,min_le_left 1 c,min_le_left 0 d]

end LargeProfile.Extended
end

/-
SPDX-License-Identifier: Apache-2.0
Integral charts for Gaussian directions.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace LargeProfile.Extended
open Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral
open scoped Matrix

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {c d g : ℝ}

lemma Chart.direct (h : JBound t c d) : Chart t 0 c d := by
  let A := Shape.bare !![1,0;0,1] (by simp [Matrix.det_fin_two])
  refine ⟨A,?_,?_,?_⟩
  · rw [Shape.penalty_eq,Shape.Q_alpha]
    norm_num [Shape.D,Shape.e,A,Shape.bare,Flag.α]
  · simp [A,Shape.bare,Flag.pivot,Flag.β,row]
  simpa [A,Shape.bare,Flag.slope,Flag.cross,Flag.pivot,Flag.α,Flag.β,row] using h

lemma Chart.inverse (ht : t ≠ 0) (h : JBound t⁻¹ c d) : Chart t 0 c d := by
  let A := Shape.bare !![0,-1;1,0] (by simp [Matrix.det_fin_two])
  refine ⟨A,?_,?_,?_⟩
  · rw [Shape.penalty_eq,Shape.Q_alpha]
    norm_num [Shape.D,Shape.e,A,Shape.bare,Flag.α]
  · simp [A,Shape.bare,Flag.pivot,Flag.β,row,ht]
  simpa [A,Shape.bare,Flag.slope,Flag.cross,Flag.pivot,Flag.α,Flag.β,row] using h.neg

lemma Chart.right (h : JBound (t-1) c d) : Chart t (log 2/2) c d := by
  let A := Shape.bare !![1,1;0,1] (by simp [Matrix.det_fin_two])
  refine ⟨A,?_,?_,?_⟩
  · rw [Shape.penalty_eq,Shape.Q_alpha]
    norm_num [Shape.D,Shape.e,A,Shape.bare,Flag.α]
  · simp [A,Shape.bare,Flag.pivot,Flag.β,row]
  simpa [A,Shape.bare,Flag.slope,Flag.cross,Flag.pivot,Flag.α,Flag.β,row] using h

lemma Chart.left (h : JBound (t+1) c d) : Chart t (log 2/2) c d := by
  let A := Shape.bare !![1,-1;0,1] (by simp [Matrix.det_fin_two])
  refine ⟨A,?_,?_,?_⟩
  · rw [Shape.penalty_eq,Shape.Q_alpha]
    norm_num [Shape.D,Shape.e,A,Shape.bare,Flag.α]
  · simp [A,Shape.bare,Flag.pivot,Flag.β,row]
  simpa [A,Shape.bare,Flag.slope,Flag.cross,Flag.pivot,Flag.α,Flag.β,row] using h

lemma Chart.change (h : Chart t c g d) {g' d' : ℝ} (hv : g' ≤ g) (hd : d' ≤ d) :
    Chart t c g' d' := by
  obtain ⟨A,h₁,h₂,h₃⟩ := h
  exact ⟨A,h₁,h₂,h₃.mono hv hd⟩

lemma Gain.net (h : Gain p t g) (hv : VExact p.val t 0) : Net p t g := by
  rw [Net,show padVal t = 0 from hv.log_eq,abs_zero,zero_div,add_zero]
  exact h

lemma Gain.adjust (h : Gain p t g) (hv : VExact p.val t c) :
    Net p t (g - |c|/2) := by
  rw [Net,show padVal t = c from hv.log_eq,sub_add_cancel]
  exact h

end LargeProfile.Extended
end

/-
SPDX-License-Identifier: Apache-2.0
Explicit local lower bounds for both chart lengths.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace LargeProfile.Extended
open OrderTriple Real
open OAI.NumberTheory.Beal

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {c d : ℝ}


private lemma log8 : log 8 = 3*log 2 := by
  rw [show (8:ℝ) = 2^3 by norm_num,log_pow,Nat.cast_ofNat]

private lemma log9 : log 9 = 2*log 3 := by
  rw [show (9:ℝ) = 3^2 by norm_num,log_pow,Nat.cast_ofNat]

private lemma log16 : log 16 = 4*log 2 := by
  rw [show (16:ℝ) = 2^4 by norm_num,log_pow,Nat.cast_ofNat]

private lemma log15625d1449 : 2377998531/1000000000 ≤ log ((15625:ℝ)/1449) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 15625 1449 2377998531 2377998534 (by decide) (by decide +kernel)).1

private lemma log3125d207 : 2714470767/1000000000 ≤ log ((3125:ℝ)/207) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 3125 207 2714470767 2714470770 (by decide) (by decide +kernel)).1

theorem value_short :
    431/3312*0.3733804 ≤ income 0 (483/6250) 1 (5/6) := by
  rw [income,cut_eval (z:=9),cut_eval (z:=15625/1449),cut_eval (z:=3125/207),
    cut_eval (z:=16)] <;> norm_num [log8,log9,log16]
  linarith only [lx23.1,lx23.2,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log_three_gt_d9,log15625d1449,log3125d207]

lemma Chart.short (h : Chart t 0 c d) (hc : 0 ≤ c)
    (hd : c*(5/6) ≤ d) : Gain p t (c*0.3733804) :=
  h.rate hc (by norm_num) hd (by norm_num) value_short

private lemma log200000d16143 : 2516830846/1000000000 ≤ log ((200000:ℝ)/16143) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 200000 16143 2516830846 2516830849 (by decide) (by decide +kernel)).1

private lemma log100000d5381 : 2922295954/1000000000 ≤ log ((100000:ℝ)/5381) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 100000 5381 2922295954 2922295957 (by decide) (by decide +kernel)).1

theorem value_long :
    431/3312*0.1727825 ≤ income (log 2/2) (5381/100000) 1 (2/3) := by
  rw [income,cut_eval (z:=9),cut_eval (z:=200000/16143),cut_eval (z:=16),
    cut_eval (z:=100000/5381)] <;> norm_num [log8,log9,log16]
  linarith only [lx23.1,lx23.2,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log_three_gt_d9,log200000d16143,log100000d5381]

lemma Chart.long (h : Chart t (log 2/2) c d) (hc : 0 ≤ c)
    (hd : c*(2/3) ≤ d) : Gain p t (c*0.1727825) :=
  h.rate hc (by norm_num) hd (by norm_num) value_long

private lemma log200000d19659 : 2319782116/1000000000 ≤ log ((200000:ℝ)/19659) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 200000 19659 2319782116 2319782119 (by decide) (by decide +kernel)).1

theorem value_short3 :
    431/3312*0.3295464 ≤ income 0 (6553/100000) 1 (2/3) := by
  rw [income,cut_eval (z:=9),cut_eval (z:=200000/19659),cut_eval (z:=16),
    cut_eval (z:=16)] <;> norm_num [log8,log9,log16]
  linarith only [lx23.1,lx23.2,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log_three_gt_d9,log200000d19659]

lemma Chart.short3 (h : Chart t 0 c d) (hc : 0 ≤ c)
    (hd : c*(2/3) ≤ d) : Gain p t (c*0.3295464) :=
  h.rate hc (by norm_num) hd (by norm_num) value_short3

private lemma log25000d2771 : 2199667557/1000000000 ≤ log ((25000:ℝ)/2771) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 25000 2771 2199667557 2199667560 (by decide) (by decide +kernel)).1

private lemma log50000d2771 : 2892814738/1000000000 ≤ log ((50000:ℝ)/2771) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 50000 2771 2892814738 2892814741 (by decide) (by decide +kernel)).1

theorem value_short2 :
    431/3312*0.2775448 ≤ income 0 (2771/50000) 1 (1/2) := by
  rw [income,cut_eval (z:=9),cut_eval (z:=25000/2771),cut_eval (z:=16),
    cut_eval (z:=50000/2771)] <;> norm_num [log8,log9,log16]
  linarith only [lx23.1,lx23.2,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log_three_gt_d9,log25000d2771,log50000d2771]

lemma Chart.short2 (h : Chart t 0 c d) (hc : 0 ≤ c)
    (hd : c*(1/2) ≤ d) : Gain p t (c*0.2775448) :=
  h.rate hc (by norm_num) hd (by norm_num) value_short2

private lemma log2500d233 : 2373007556/1000000000 ≤ log ((2500:ℝ)/233) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 2500 233 2373007556 2373007559 (by decide) (by decide +kernel)).1

private lemma log5000d233 : 3066154736/1000000000 ≤ log ((5000:ℝ)/233) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 5000 233 3066154736 3066154739 (by decide) (by decide +kernel)).1

theorem value_long2 :
    431/3312*0.1420218 ≤ income (log 2/2) (233/5000) 1 (1/2) := by
  rw [income,cut_eval (z:=9),cut_eval (z:=2500/233),cut_eval (z:=16),
    cut_eval (z:=5000/233)] <;> norm_num [log8,log9,log16]
  linarith only [lx23.1,lx23.2,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log_three_gt_d9,log2500d233,log5000d233]

lemma Chart.long2 (h : Chart t (log 2/2) c d) (hc : 0 ≤ c)
    (hd : c*(1/2) ≤ d) : Gain p t (c*0.1420218) :=
  h.rate hc (by norm_num) hd (by norm_num) value_long2

private lemma log10000d999 : 2303585592/1000000000 ≤ log ((10000:ℝ)/999) := by
  simpa only [Int.cast_ofNat,Nat.cast_ofNat] using
    (enclose 10000 999 2303585592 2303585595 (by decide) (by decide +kernel)).1

theorem value_longLow :
    431/3312*0.0958331 ≤ income (log 2/2) (333/10000) 1 (1/3) := by
  rw [income,cut_eval (z:=9),cut_eval (z:=10000/999),cut_eval (z:=16),
    cut_eval (z:=23)] <;> norm_num [log8,log9,log16]
  linarith only [lx23.1,lx23.2,log_two_lt_d9,log_two_gt_d9,log_three_lt_d9,log_three_gt_d9,log10000d999]

lemma Chart.longLow (h : Chart t (log 2/2) c d) (hc : 0 ≤ c)
    (hd : c*(1/3) ≤ d) : Gain p t (c*0.0958331) :=
  h.rate hc (by norm_num) hd (by norm_num) value_longLow

end LargeProfile.Extended
end

/-
SPDX-License-Identifier: Apache-2.0
Angular and radial estimates for the twelve points away from the prime two.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace LargeProfile.Extended.Odd
open LargeProfile.Odd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Real

def score (h k n : ℝ) :=
  0.1727825*k - 0.0923258*min 0 h - 161/431*(h-min 0 h) + 161/431*(n/12-(if n=11 then 1/12 else 0))

variable {p : Nat.Primes} {Y a e i r : PadicAlgCl p.val} {x y n h k b z d : ℝ}

lemma exterior (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : 0 ≤ z)
    (ha : VExact p.val a h) (hh : h < 0) (hA : VExact p.val (A a) k) :
    Net p (mark i a e) (score h k n) := by
  have hA' := vA_small h2 le_rfl ha (by linarith)
  have hk := hA.unique hA'
  have hB := vB_left h2 h3 ha hA' (by linarith)
  have he := equation u v ha hA' hB
  have hy : 0 < y := by linarith [u.n0]
  have hn := (u.at_y hy).2
  have hw := vW h2 ha hA'
  have hj := jet_quartic h2 u.ratY hw (vW27 hA' hB) (v.quartic hA'.ne) (by linarith)
    (l:=2*0+3*h-2*h-1) (by linarith) (by rw [le_min_iff]; constructor <;> linarith)
  have hj' : JExact (A a) (2*h) (2*h-1) := by
    simpa using pull_small h2 le_rfl ha hh hA' hj zero_le_one le_rfl
  have hc : JExact (2*i*A a) (-(-2*h)) (-(-2*h)-1) :=
    exactJet (j_coefficient h2 hi hj' le_rfl) rfl (by ring) (by ring)
  obtain ⟨hh',hv⟩ := short_chart (p:=p) (mark_ne hi v.aux) hc
    (mark_relation hi v.aux) (by linarith) zero_le_one
  have ht := Chart.short hh' (by linarith) (by linarith [u.y3 hy])
  rw [Net,hv,score,min_eq_right hh.le,hn,ite_eq_right (by norm_num : (0:ℝ) ≠ 11)]
  exact ht.mono (by linarith)

lemma from_lane (v : Lane Y a e r) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0) (hs : VExact p.val (r-1) 0)
    (hj : JBound r 0 d) (hd : d ≤ 0) : Net p (mark i a e) (161/431*d) := by
  have h := Chart.direct (p:=p) (v.jet_mark hi h2 hj hd)
  exact (h.loss le_rfl hd).net (v.unit_mark hi h2 hs)

lemma long_lane (v : Lane Y a e r) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0) (hs : VExact p.val (r-1) 0)
    (hj : JBound r 0 0) (hA : JExact (A a) k (k-1)) (hk : 3 ≤ k) :
    Net p (mark i a e) (k*0.1727825) := by
  have hv := v.unit_mark hi h2 hs
  have h₁ := integral_unit (v.jet_mark hi h2 hj le_rfl) hv
  have h₂ := (j_coefficient h2 hi hA le_rfl).mul_loss h₁
  rw [← mark_relation hi v.aux,zero_add,add_zero] at h₂
  have hh : Chart (p:=p) (mark i a e) (log 2/2) (k-0) (k-0-1) := by
    rcases h₂.peel_sq_one h2 (by linarith) (by linarith) with h|h
    · exact Chart.right h.1.bound
    exact Chart.left h.1.bound
  rw [sub_zero] at hh
  exact (hh.long (by linarith) (by linarith)).net hv

lemma centre (u : Entry Y x y n) (v : Lane Y a e r) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : 0 ≤ z)
    (ha : VExact p.val a 0) (hA : VExact p.val (A a) k) :
    Net p (mark i a e) (score 0 k n) := by
  have hB := val (v.toPoint.ne u.cube.val.ne).2
  have he := equation u v.toPoint ha hA hB
  have hk := hA.bound_iff.mp (vA_int ha.bound)
  have hb := hB.bound_iff.mp (vB_int ha.bound)
  have hn : n=0 := by
    rcases u.n0.eq_or_lt with h|h
    · exact h.symm
    linarith [(u.at_n h).2]
  have hs := v.s_unit h2 ha.bound
  have hr : VBound p.val r 0 := by simpa using hs.bound.add VExact.one.bound
  have hD := v.vD h2 hs ha
  have hQ := v.vQ hs h2 hB
  have hj := off_zero u v h2 h3 hz hr hD hQ hn hb (by linarith)
  have hp : score 0 k n = k*0.1727825 := by rw [hn,score]; norm_num; ring
  rw [hp]
  rcases hk.eq_or_lt with h|h
  · exact (from_lane (p:=p) v hi h2 hs hj le_rfl).mono (by linarith)
  have hq := v.vQ hs h2 (vB_left h2 h3 ha hA (by linarith))
  have hh := hQ.unique hq
  norm_num at hq
  have he' : k=y-n := by linarith
  rw [he']
  exact long_lane v hi h2 hs hj (v.jet_A h2 hs hj hq hD u)
    (by linarith [u.y3 (by linarith)])

end LargeProfile.Extended.Odd
end

noncomputable section
namespace LargeProfile.Extended.Odd
open LargeProfile.Odd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
variable {p : Nat.Primes} {Y a e i r : PadicAlgCl p.val} {x y n h k b z : ℝ}

lemma positive (u : Entry Y x y n) (v : Lane Y a e r) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1)
    (ha : VExact p.val a h) (hh : 0 < h) (hA : VExact p.val (A a) k) :
    Net p (mark i a e) (score h k n) := by
  have hk := hA.unique (vA_large h2 ha (by linarith) hh)
  have hs := v.s_unit h2 (ha.bound.mono hh.le)
  have hr : VBound p.val r 0 := by simpa using hs.bound.add VExact.one.bound
  have hD := v.vD h2 hs ha
  have hb := val (v.toPoint.ne u.cube.val.ne).2
  have hQ := v.vQ hs h2 hb
  rw [score,min_eq_left hh.le,hk]
  rcases classify (p:=p) u v.toPoint h2 h3 hz ha hh hb with
    ⟨rfl,rfl,rfl,hb'⟩|⟨hn,he,hb'⟩
  · have hj := at_three u v h2 h3 hr hD hQ rfl hb'
    exact (from_lane (p:=p) v hi h2 hs hj (by norm_num)).mono (by norm_num)
  have hj := at_pole u v h2 h3 hz hr hD hQ hn he hb'
  have hl : loss n z ≤ 0 := by unfold loss; rcases hz with h|h <;> split <;> linarith
  exact (from_lane (p:=p) v hi h2 hs hj hl).mono (by unfold loss; linarith)

lemma at_point (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1) :
    Net p (mark i a e) (score (padVal a) (padVal (A a)) n) := by
  have ha := val v.nz
  have hA := val (v.ne u.cube.val.ne).1
  have hz' : 0 ≤ z := by rcases hz with h|h <;> linarith
  rcases lt_trichotomy (padVal a) 0 with h|h|h
  · exact exterior u v hi h2 h3 hz' ha h hA
  · rw [h] at ha ⊢
    exact centre u (lane v) hi h2 h3 hz' ha hA
  exact positive u (lane v) hi h2 h3 hz ha h hA

end LargeProfile.Extended.Odd
end

noncomputable section
namespace LargeProfile.Extended.Odd
open LargeProfile.Odd
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Finset
variable {p : Nat.Primes} {Y i : PadicAlgCl p.val} {x y n z : ℝ}
    {a e : Index → PadicAlgCl p.val}

lemma total (u : Entry Y x y n) (f : Family Y a e) (hi : i^2 = -1)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 0)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) z) (hz : z = 0 ∨ z = 1) :
    Earnings p (fun j => mark i (a j) (e j))
      (0.0923258*y - 1449/431*z - (if n=11 then 161/431 else 0)) := by
  refine ⟨fun j => score (padVal (a j)) (padVal (A (a j))) n,
    fun j => at_point u (f.pt j) hi h2 h3 hz,?_⟩
  have hs := negative_sum (p:=p) u f h2 h3 hz
  simp only [score,sum_add_distrib,sum_sub_distrib,← mul_sum,prod_A u f h2,
    prod_constant u f h2 h3,hs,sum_const,card_univ,Fintype.card_fin,Index,nsmul_eq_mul]
  norm_num
  split <;> linarith

end LargeProfile.Extended.Odd
end
