import Conjectures.BrownianBuriedPoints.FiniteArms.Sections

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

open Real
variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {i j : ℕ} {z w : ℂ}

def ρ (i : ℕ) := (1/2:ℝ)^(i+2)

lemma rho_pos (i : ℕ) : 0 < ρ i := by unfold ρ; positivity

lemma rho_anti : StrictAnti ρ := by
  apply strictAnti_nat_of_succ_lt
  intro i
  unfold ρ
  rw [show i+1+2=i+2+1 by omega,pow_succ]
  exact mul_lt_of_lt_one_right (by positivity) (by norm_num)

lemma rho_lt (i : ℕ) : ρ i < 1/2 :=
  (rho_anti.antitone (Nat.zero_le i)).trans_lt (by norm_num [ρ])

lemma rho_one (i : ℕ) : ρ i < 1 := (rho_lt i).trans (by norm_num)
lemma rho_abs (i : ℕ) : ‖(ρ i:ℂ)‖ = ρ i := by
  rw [Complex.norm_real,Real.norm_of_nonneg (rho_pos _).le]

lemma rho_succ (i : ℕ) : ρ (i+1) = ρ i / 2 := by
  unfold ρ
  rw [show i+1+2=i+2+1 by omega,pow_succ]
  ring

lemma rho_add (i j : ℕ) : ρ (i+(j+2)) = ρ i * ρ j := by
  unfold ρ
  rw [← pow_add,show i+(j+2)+2=i+2+(j+2) by omega]

lemma rho_log (i : ℕ) : log (ρ i) = -(i+2:ℝ)*log 2 := by
  rw [ρ,log_pow,one_div,log_inv,Nat.cast_add,Nat.cast_ofNat]
  ring

/-- The zeroth test is free. The next test asks for arms at radius ρ i. -/
def check (z : ℂ) : ℕ → Set Ω
  | 0 => univ
  | i+1 => goal z 1 (ρ i) 2

def dropAt (z : ℂ) (i : ℕ) := check z i \ check z (i+1)
def prob (μ : Measure Ω) (i : ℕ) := μ.real (check 0 i)
def cost (μ : Measure Ω) (i : ℕ) := prob μ i - prob μ (i+1)
def clean (j : ℕ) := AnnulusHitOuter (ρ (j+1)) 1 (ρ j)
def joint (μ : Measure Ω) (j : ℕ) := μ.real (clean j ∩ check (ρ j) (j+1))

lemma check_zero (i : ℕ) : check 0 (i+1) = arms (ρ i) 2 := by rw [check,goal_unit]

lemma check_anti (z : ℂ) : Antitone (check z) := by
  apply antitone_nat_of_succ_le
  rintro (_|i)
  · exact subset_univ _
  intro f hf
  exact cross.clip (S := run z 1 f) (a := ρ (i+1)) (b := 1/2) hf
    (rho_anti.antitone (Nat.le_succ i)) (rho_lt i) le_rfl (fun _ hx _ _ => hx)

lemma check_meas (μ : Measure Ω) [IsProbabilityMeasure μ] (z : ℂ) (i : ℕ) :
    NullMeasurableSet (check z i) μ := by
  cases i with
  | zero => exact MeasurableSet.univ.nullMeasurableSet
  | succ i => exact measurable_goal μ z (rho_lt i)

lemma prob_zero (μ : Measure Ω) [IsProbabilityMeasure μ] : prob μ 0 = 1 := by
  rw [prob,check,probReal_univ]

lemma prob_eq (μ : Measure Ω) (i : ℕ) : prob μ (i+1) = μ.real (arms (ρ i) 2) := by
  rw [prob,check_zero]

lemma prob_anti (μ : Measure Ω) [IsProbabilityMeasure μ] : Antitone (prob μ) :=
  fun _ _ h => measureReal_mono (check_anti 0 h)

lemma prob_nn (μ : Measure Ω) (i : ℕ) : 0 ≤ prob μ i := measureReal_nonneg

lemma cost_nn (μ : Measure Ω) [IsProbabilityMeasure μ] (i : ℕ) : 0 ≤ cost μ i :=
  sub_nonneg.mpr (prob_anti μ (Nat.le_succ i))

lemma check_value (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hz : ‖z‖ ≤ ρ i) :
    (P.prod P).real (check z (i+1)) = prob (P.prod P) (i+1) := by
  rw [check,prob_eq]
  exact goal_value hB hz (rho_pos _) (rho_lt _)

lemma drop_value (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hz : ‖z‖ ≤ ρ i) :
    (P.prod P).real (dropAt z i) = cost (P.prod P) i := by
  have hv : (P.prod P).real (check z i) = prob (P.prod P) i := by
    cases i with
    | zero => rw [check,prob_zero,probReal_univ]
    | succ i => exact check_value hB (hz.trans (rho_anti.antitone (Nat.le_succ _)))
  have he := measureReal_inter_add_sdiff₀ (s := check z i) (check_meas (P.prod P) z (i+1))
  rw [inter_eq_self_of_subset_right (check_anti z (Nat.le_succ i)),check_value hB hz,hv] at he
  unfold dropAt cost
  linarith

lemma escape_value (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {R : ℝ} (hR : ρ j < R) :
    (P.prod P).real (AnnulusHitOuter (ρ (j+1)) R (ρ j)) =
      log 2 / (log R - log (ρ (j+1))) := by
  have h := rho_anti (Nat.lt_succ_self j)
  rw [annulusExitProb_eq_log hB (rho_pos _) (h.trans hR) (h.trans_eq (rho_abs _).symm)
    ((rho_abs j).trans_lt hR),rho_abs,log_div (rho_pos _).ne' (rho_pos _).ne',
    log_div ((rho_pos _).trans hR).ne' (rho_pos _).ne',rho_log j,rho_log (j+1),Nat.cast_succ]
  ring

lemma clean_value (hB : IsBrownianReal (fun t (x : F) => x t) P) (j : ℕ) :
    (P.prod P).real (clean j) = 1/((j:ℝ)+3) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [clean,escape_value hB (rho_one _),log_one,rho_log,Nat.cast_succ,
    show (0:ℝ) - -((j:ℝ)+1+2)*log 2 = ((j:ℝ)+3)*log 2 by ring]
  field_simp

lemma portion_value (hB : IsBrownianReal (fun t (x : F) => x t) P) (hij : i < j) :
    (P.prod P).real (AnnulusHitOuter (ρ (j+1)) (ρ i) (ρ j)) =
      1/(((j-i:ℕ):ℝ)+1) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [escape_value hB (rho_anti hij),rho_log,rho_log,Nat.cast_succ,
    show -((i:ℝ)+2)*log 2 - -((j:ℝ)+1+2)*log 2 = (((j-i:ℕ):ℝ)+1)*log 2 by
      rw [Nat.cast_sub hij.le]; ring]
  field_simp

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
