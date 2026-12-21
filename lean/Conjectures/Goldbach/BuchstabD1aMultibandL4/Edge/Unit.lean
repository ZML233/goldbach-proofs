import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Short
/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, L1 LocalBridge and LocalTiles,
PortWangSieveS1BaseCountLowerPremise.MotionEstimates and
Dyadic2kLitHighModulusGhClosure.Part011 (d48a8dcf).
The distribution argument here is for a single physical rectangle with
its own short-side moment estimate and a restricted range of cuts. -/
noncomputable section
namespace L4Edge
open WangS7 FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus
open scoped Classical
variable {opt : BOptions}
private theorem physical_move (h : AdaptedBound opt moveRemainder) (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k →
      MixedMoveAt opt J P a k L (shortBudget J (r4CostPow J+2*(a+1)+2+1)) := by
  let b := r4CostPow J+2*(a+1)+2
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [adjusted_variance h J P b,ht.eventually (r7_outer_bound J),
    ht.eventually (r7_move_replacement J (a+1)),r7_trim_error J P (a+1),
    hlog.eventually_ge_atTop 2] with k hv hc he htrim hl
  intro L hL hlo hup
  dsimp only [MixedMoveAt]
  intro M N B A hp hi ha Q D R hs hr γ ell hg hℓ hu hshape
  have hf := trim_physical hp L
  have hl' : 2 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have hl₀ : 0 < Real.log ((2^k:ℕ):ℝ) := by linarith
  have hq := hs.qpos
  have hd := hs.dpos
  have h₁ : ‖moveAverage (2^k) L M N Q D R B (trim L A) γ ell‖ ≤
      (((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(a+1))/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (move_cauchy _ _ _ _ _ _ _ _ _ _ _).trans ?_
    refine (mul_le_mul (hc P M N Q D R B A γ hp hs hg)
      (hv L hL hlo hup M N B A hp ha Q D R hs hr ell hℓ hu hshape)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
    exact r4_absorb (by positivity) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hp.upper) hl' _ _
  have h₂ := he L hL hlo hup P M N Q D R B (trim L A) γ ell hf (trim_inside hi) hs hg hℓ
  have h₃ := norm_sub_le (moveAverage (2^k) L M N Q D R B (trim L A) γ ell)
    (moveAverage (2^k) L M N Q D R B (trim L A) γ ell -
      moveForm (2^k) L Q D R γ ell (r4Rect L M N B (trim L A)))
  rw [sub_sub_cancel] at h₃
  have h₄ := h₃.trans ((add_le_add h₁ h₂).trans_eq (add_halves _))
  have h₅ := htrim L hL hlo hup M N B A hp hi Q D R hs γ ell hg hℓ hu
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₅ h₄).trans ?_)
  rw [← two_mul, pow_succ (Real.log _) a]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right hl'
    (show 0 ≤ ((2^k:ℕ):ℝ) * (Real.log ((2^k:ℕ):ℝ))^a by positivity) using 1 <;> ring

open private FIGold.Rect.form_eq from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.Rect.mask_weight from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.Rect.mask_units from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
private lemma sum_blocks {J k : ℕ} {x C : ℝ} {piece : ℕ → ℝ} (hc : 0 ≤ C)
    (h : ∀ Q D R : ℕ, Scale (2^k) (hbSplit x) Q D R →
      (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ span x →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
        (∀ L : ℕ, opt (2^k) J Q D R x
          (fun d r => if L.Coprime r then ell d r else 0)) →
        ‖r4Form (2^k) Q D R γ ell piece‖ ≤ C)
    (α β : ℕ → ℝ) (hf : WangS7.APFactor J k x α β) (hb : Available opt (2^k) J x α β) :
    ‖hbTest (r7Pairs k) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) 1 1‖ ≤
      ((k:ℝ)+1)^3 * C := by
  have hone (n : ℕ) : ‖(1 : ℕ → ℂ) n‖ ≤ 1 := by simp
  rw [r7_split]
  refine (norm_sum_le _ _).trans ?_
  have hh (t : ℕ × ℕ × ℕ) (_ : t ∈ r4Tags k) : ‖r7Sum k t piece α β 1 1‖ ≤ C := by
    rcases t with ⟨Q,D,R⟩
    by_cases hn : r7Sum k (Q,D,R) piece α β 1 1 = 0
    · rwa [hn, norm_zero]
    have hs := r7_scale_of_ne (hf) hn
    obtain ⟨h₁, h₂⟩ := r7_coefficients (D := D) (R := R) (hf) hone hone
    rw [r7_form_eq (hf) hs]
    unfold r7Sum hbTest at hn
    obtain ⟨p,hsl,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hp,htag⟩ := mem_filter.mp hsl
    have hα : α p.1 ≠ 0 := by intro he; simp [he] at hw
    have hβ : β p.2 ≠ 0 := by intro he; simp [r3SmallBeta,he] at hw
    exact h Q D R hs hs.rmax _ _ (fun q _ d _ => h₁ q d) h₂
      (hb p.1 p.2 hα hβ Q D R htag)
  apply (sum_le_sum hh).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast r4_card_tags k) hc

private lemma collect (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (L : ℕ) (x : ℝ) (F : ArithmeticFunction ℝ),
      (∀ Q D R : ℕ, Scale (2^k) (hbSplit x) Q D R →
        (R : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ span x →
        ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D (2^k) γ → R4Lambda J D R (2^k) ell →
        (∀ Z : ℕ, opt (2^k) J Q D R x (fun d r => if Z.Coprime r then ell d r else 0)) →
        ‖r4Form (2^k) Q D R γ ell (fun h => apCentered L h F)‖ ≤
          ((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(A+4)) →
      BlockTest opt J k L x F ((((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^A)/2) := by
  filter_upwards [r4_log_budget A] with k hk L x F hf α β hα hbins
  have := Real.log_natCast_nonneg (2^k)
  exact (sum_blocks (by positivity) hf α β hα hbins).trans hk

private theorem final_budget (J A : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := ((2^k:ℕ):ℝ);
                        ((k:ℝ)+1)^J * (H / (Real.log H)^(A+(J+1))) ≤ H/(Real.log H)^A := by
  let d := 1+(Real.log 2)⁻¹
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop (d^J)] with k h₁ h₂
  let H := ((2^k:ℕ):ℝ)
  let L := Real.log H
  have hl : 1 ≤ L := h₁
  have hl₀ := zero_lt_one.trans_le hl
  have h₂' : d^J ≤ L := h₂
  have hh : 0 < H := by unfold H; positivity
  have hn : 0 < Real.log 2 := by exact Real.log_pos (by norm_num)
  have he : L = k * Real.log 2 := by simp [L,H,Real.log_pow]
  have hk : (k:ℝ) + 1 ≤ d*L := by
    have hu : (Real.log 2)⁻¹ * L = k := by rw [he]; field_simp
    unfold d
    rw [add_mul,one_mul,hu]
    linarith
  change ((k:ℝ)+1)^J * (H/L^(A+(J+1))) ≤ H/L^A
  calc
    _ ≤ (d*L)^J * (H/L^(A+(J+1))) := by gcongr
    _ = (d^J/L)*(H/L^A) := by rw [pow_add,mul_pow,pow_succ]; field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one hl₀).mpr h₂')


private theorem use_cut {m x C : ℝ} {w : ArithmeticFunction ℝ} {J k L : ℕ}
    (hk : 400 ≤ k) (h : Ready m J k w) (hx : m-0.0001 ≤ x) (hx' : x ≤ 1/2)
    (F : ArithmeticFunction ℝ) (hC : 0 ≤ C)
    (ht : BlockTest (BoxOptions hybridShape) (4*J+5) k L x F C) :
    |weightedError (r7Above (49999/100000) k) w (fun r => apCentered L r F)| ≤
      (1+(k:ℝ))^(4*J+5) * C := by
  obtain ⟨N,b,α,β,hb,hab,hc⟩ := h x hx hx'
  refine (abs_weightedError_le_of_factorization (fun r hr => hc r hr)
    hb (by positivity) (fun i => Four.raw_factor (shape := hybridShape) (K := 4*J+5) hybrid_stable (by omega) (hab i).1
      (hab i).2 hC ht)).trans ?_
  have hk' : (400:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (1:ℝ) ≤ 1+k := by simp
  calc
    _ ≤ (1+(k:ℝ))^J * ((1+(k:ℝ)) * (1+k) * ((1+k)^3*C)) := by gcongr; linarith
    _ = (1+(k:ℝ))^(J+5) * C := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk₀ (by omega)) hC


theorem unit_test : UnitTest := by
  intro _ m J P a
  let K := 4*J+5
  let Z := a+(K+1)
  let c := r4CostPow K + 2*(Z+4+1)+2+1
  let opt := BoxOptions hybridShape
  have h : AdaptedBound opt moveRemainder :=
    adjusted_sum (good_of_square hybrid_square) adjusted_bad adjusted_mix adjusted_pp
  have hp : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine ⟨exponent K c,?_⟩
  filter_upwards [physical_move h K P (Z+4),collect (opt:=opt) K Z,
    hp.eventually (short K c),hp.eventually r4_two_mem,final_budget K a,
    eventually_ge_atTop 400] with k hw hc hv h₂ hf hk L heven hlo hhi w hs M D B A hphys hi hx hshort
  have ht : BlockTest opt K k L (Real.log D / Real.log (2^k:ℕ))
      (B*A) ((((2^k:ℕ):ℝ)/(Real.log ((2^k:ℕ):ℝ))^Z)/2) := by
    apply hc
    intro Q D' R hscale hR γ ell hγ he hbox
    rw [FIGold.Rect.form_eq hlo h₂ hphys hi Q D' R γ ell]
    exact hw L heven hlo hhi _ _ _ _ hphys hi
      (hv P M D B A hphys hshort) Q D' R hscale hR γ _
      hγ (FIGold.Rect.mask_weight L he) (FIGold.Rect.mask_units L ell) (hbox L)
  have hl := Real.log_natCast_nonneg (2^k)
  refine (use_cut hk hs hx hphys.exponent.2 (B*A) (by positivity) ht).trans ?_
  simp only [add_comm (k:ℝ) 1] at hf
  exact le_trans (mul_le_mul_of_nonneg_left (half_le_self (by positivity)) (by positivity)) hf

end L4Edge
end
