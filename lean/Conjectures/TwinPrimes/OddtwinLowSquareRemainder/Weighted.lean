import Mathlib
import Conjectures.Goldbach.DswLeastPrimeSignedBand

section
/- Adapted from DswLeastPrimeSignedBand.Setup and SingleRow.
   Retain a bounded weight attached to each marked polynomial. -/
open OddCarrier Polynomial Finset Filter
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace DswLeastPrime.Weighted
noncomputable section
open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound
variable (w : Poly → ℝ)
def muw (D Y : Poly) : ℝ := w D * OddGoldbach.μ Y
lemma muw_le (hw : ∀ D, |w D| ≤ 1) (D Y : Poly) : |muw w D Y| ≤ 1 := by
  rw [muw,abs_mul]
  exact (mul_le_mul (hw D) (mu_le Y) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
def targetRealSum (d u U : ℝ) (y n : ℕ) (a : 𝓚) (h : Poly) (f : Multiset ℕ → ℝ) : ℝ :=
  ∑ F ∈ monics n,
    let G := dswG a h F
    if dswRough y (F * G) ∧ (∃ j ∈ degType F, (j : ℝ) < d * (n : ℝ))
    then f (degType F) * (∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G), muw w D (G /ₘ D)) else 0

def relaxedCell (d : ℝ) (y n : ℕ) (a : 𝓚) (h : Poly) (f : Multiset ℕ → ℝ) (v u' : ℕ) : ℝ :=
  ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
    ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
      if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
      then shareW d n f v X * muw w D Y else 0
theorem exact_cell_eq_target {d u U : ℝ} {y n : ℕ} {a : 𝓚} {h : Poly}
    (hn : 0 < n) (hd0 : 0 < d) (hd1 : d < 1) (hU : U < 1 / 2)
    (ha : a ≠ 0) (hh_top : h - C (1 - a) * X ^ n ∈ vectors n)
    (f : Multiset ℕ → ℝ) :
    targetRealSum w d u U y n a h f =
      ∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n,
        ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * muw w D Y else 0 := by
  have hrhs_fib :
      ∀ v ∈ primeDegRange d y n, ∀ u' ∈ degRange u U n,
        (∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * muw w D Y else 0) =
        ∑ F ∈ monics n,
          let G := dswG a h F
          if dswRough y (F * G) then
            (∑ E ∈ (Slice.outer v h).filter (· ∣ F), shareW d n f v (F /ₘ E)) *
            (∑ D ∈ (Slice.marks y u' h).filter (· ∣ G), muw w D (G /ₘ D))
          else 0 := by
    intro v hv u' hu'
    have hvn : v ≤ n := le_of_lt (mem_Ioo.mp (mem_filter.mp hv).1).2
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hu').1)
    have hstep1 :
        ∀ E ∈ Slice.outer v h, ∀ D ∈ Slice.marks y u' h,
          (∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * muw w D Y else 0) =
          ∑ F ∈ monics n,
            if E ∣ F ∧ D ∣ dswG a h F ∧ dswRough y (F * dswG a h F)
            then shareW d n f v (F /ₘ E) * muw w D (dswG a h F /ₘ D) else 0 := by
      intro E hE D hD
      have hEm : monicAt v E := Slice.outer_monic hE
      have hDm : monicAt u' D := Slice.marks_monic hD
      have hinner : ∀ X ∈ monics (n - v),
          (∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * muw w D Y else 0) =
          if D ∣ dswG a h (E * X) ∧ dswRough y ((E * X) * dswG a h (E * X))
          then shareW d n f v X * muw w D (dswG a h (E * X) /ₘ D) else 0 := by
        intro X hX
        have hEX : E * X ∈ monics n := by
          rw [mem_monics] at hX ⊢
          have hm := monicAt_mul hEm hX
          rwa [Nat.add_sub_of_le hvn] at hm
        have hG : dswG a h (E * X) ∈ monics n := G_mem_monics hh_top hEX
        by_cases hcond : D ∣ dswG a h (E * X) ∧ dswRough y ((E * X) * dswG a h (E * X))
        · rw [ite_eq_left hcond]
          obtain ⟨⟨Y₀, hGY₀⟩, hrEXG⟩ := hcond
          have hY₀m : Y₀ ∈ monics (n - u') := by
            rw [mem_monics] at hG ⊢
            have hmY : Y₀.Monic := hDm.1.of_mul_monic_left (hGY₀ ▸ hG.1)
            have hdeg := hG.2
            rw [hGY₀, natDegree_mul hDm.1.ne_zero hmY.ne_zero, hDm.2] at hdeg
            exact ⟨hmY, by omega⟩
          have hdivY : dswG a h (E * X) /ₘ D = Y₀ := by
            rw [hGY₀, mul_divByMonic_cancel_left Y₀ hDm.1]
          rw [sum_eq_single_of_mem Y₀ hY₀m]
          · rw [hdivY, ite_eq_left ⟨hGY₀, hGY₀ ▸ hrEXG⟩]
          · intro Y _ hne
            exact ite_eq_right fun hc => hne (mul_left_cancel₀ hDm.1.ne_zero (hc.1.symm.trans hGY₀))
        · rw [ite_eq_right hcond]
          refine sum_eq_zero fun Y _ => ite_eq_right fun hc => hcond ?_
          have hGeq : dswG a h (E * X) = D * Y := hc.1
          exact ⟨⟨Y, hGeq⟩, hGeq.symm ▸ hc.2⟩
      rw [sum_congr rfl hinner]
      let g : Poly → Poly := fun X => E * X
      have hginj : Function.Injective g := fun X₁ X₂ he => mul_left_cancel₀ hEm.1.ne_zero he
      have hgmaps : (monics (n - v)).image g = (monics n).filter (E ∣ ·) := by
        ext F
        simp only [mem_image, mem_filter, g]
        constructor
        · rintro ⟨X, hX, rfl⟩
          have hEX : E * X ∈ monics n := by
            rw [mem_monics] at hX ⊢
            have hm := monicAt_mul hEm hX
            rwa [Nat.add_sub_of_le hvn] at hm
          exact ⟨hEX, dvd_mul_right E X⟩
        · rintro ⟨hF, ⟨X, rfl⟩⟩
          have hXm : X ∈ monics (n - v) := by
            rw [mem_monics] at hF ⊢
            have hmX : X.Monic := hEm.1.of_mul_monic_left hF.1
            have hdeg := hF.2
            rw [natDegree_mul hEm.1.ne_zero hmX.ne_zero, hEm.2] at hdeg
            exact ⟨hmX, by omega⟩
          exact ⟨X, hXm, rfl⟩
      have hsum_img :
          (∑ X ∈ monics (n - v),
            if D ∣ dswG a h (E * X) ∧ dswRough y ((E * X) * dswG a h (E * X))
            then shareW d n f v X * muw w D (dswG a h (E * X) /ₘ D) else 0) =
          ∑ F ∈ (monics n).filter (E ∣ ·),
            if D ∣ dswG a h F ∧ dswRough y (F * dswG a h F)
            then shareW d n f v (F /ₘ E) * muw w D (dswG a h F /ₘ D) else 0 := by
        rw [← hgmaps, sum_image (fun X₁ _ X₂ _ he => hginj he)]
        refine sum_congr rfl fun X _ => ?_
        simp only [g, mul_divByMonic_cancel_left X hEm.1]
      rw [hsum_img, sum_filter]
      refine sum_congr rfl fun F _ => ?_
      by_cases hEF : E ∣ F <;> simp [hEF]
    have hsum1 :
        (∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * muw w D Y else 0) =
        ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h, ∑ F ∈ monics n,
          if E ∣ F ∧ D ∣ dswG a h F ∧ dswRough y (F * dswG a h F)
          then shareW d n f v (F /ₘ E) * muw w D (dswG a h F /ₘ D) else 0 :=
      sum_congr rfl fun E hE => sum_congr rfl fun D hD => hstep1 E hE D hD
    rw [hsum1]
    simp_rw [sum_comm (s := Slice.marks y u' h) (t := monics n)]
    rw [sum_comm (s := Slice.outer v h) (t := monics n)]
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : dswRough y (F * dswG a h F)
    · rw [ite_eq_left hr, sum_mul]
      simp_rw [mul_sum, sum_filter]
      refine sum_congr rfl fun E _ => ?_
      by_cases hEF : E ∣ F
      · rw [ite_eq_left hEF]
        refine sum_congr rfl fun D _ => ?_
        by_cases hDG : D ∣ dswG a h F <;> simp [hr, hEF, hDG]
      · rw [ite_eq_right hEF]
        exact sum_eq_zero fun D _ => ite_eq_right fun hc => hEF hc.1
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun E _ => sum_eq_zero fun D _ => ite_eq_right fun hc => hr hc.2.2
  have houter :
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n,
        ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * muw w D Y else 0) =
      ∑ F ∈ monics n,
        let G := dswG a h F
        if dswRough y (F * G) then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
            shareW d n f v (F /ₘ E)) *
          (∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G),
            muw w D (G /ₘ D))
        else 0 := by
    rw [sum_congr rfl fun v hv => sum_congr rfl fun u' hu' => hrhs_fib v hv u' hu']
    simp_rw [sum_comm (s := degRange u U n) (t := monics n)]
    rw [sum_comm (s := primeDegRange d y n) (t := monics n)]
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : dswRough y (F * dswG a h F)
    · rw [ite_eq_left hr, sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u' _ => ?_
      rw [ite_eq_left hr]
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun v _ => sum_eq_zero fun u' _ => ite_eq_right hr
  rw [houter]
  unfold targetRealSum
  refine sum_congr rfl fun F hF => ?_
  by_cases hr : dswRough y (F * dswG a h F)
  · rw [ite_eq_left hr]
    obtain ⟨hsqFG, hroughFG⟩ := (dswRough_iff y (F * dswG a h F)).mp hr
    obtain ⟨hcopFh, hcopGh, _, hsqF, hsqG⟩ := coprime_of_squarefree_mul_affine ha hsqFG
    have hroughF : OddGoldbach.rough y F := (rough_mul.mp hroughFG).1
    have hroughG : OddGoldbach.rough y (dswG a h F) := (rough_mul.mp hroughFG).2
    have hG : dswG a h F ∈ monics n := G_mem_monics hh_top hF

    have hfiltE : ∀ v, (Slice.outer v h).filter (· ∣ F) = (primes v).filter (· ∣ F) := by
      intro v
      ext E
      simp only [Slice.outer, mem_filter]
      exact ⟨fun ⟨⟨hE, _⟩, hd⟩ => ⟨hE, hd⟩,
        fun ⟨hE, hd⟩ => ⟨⟨hE, hcopFh.of_isCoprime_of_dvd_left hd⟩, hd⟩⟩
    simp_rw [hfiltE]
    rw [pluck_sum_eq hd0 hd1 hF hsqF hroughF f]
    by_cases hex : ∃ j ∈ degType F, (j : ℝ) < d * (n : ℝ)
    · rw [ite_eq_left ⟨hr, hex⟩, ite_eq_left hex]
    · rw [ite_eq_right (fun hc => hex hc.2), ite_eq_right hex, zero_mul]
  · rw [ite_eq_right (fun hc => hr hc.1), ite_eq_right hr]
set_option maxHeartbeats 1500000 in
theorem targetRealSum_sub_relaxed_le (hw : ∀ D, |w D| ≤ 1) {d u U : ℝ} {y n Q : ℕ} {a : 𝓚} {h : Poly}
    (hn : 0 < n) (hd0 : 0 < d) (hd1 : d < 1) (hU : U < 1 / 2)
    (ha : a ≠ 0) (hh0 : h ≠ 0) (hh_top : h - C (1 - a) * X ^ n ∈ vectors n)
    (hQ : n / (y + 1) ≤ Q) (f : Multiset ℕ → ℝ) (hf : ∀ t, |f t| ≤ 1) :
    |targetRealSum w d u U y n a h f -
      ∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, relaxedCell w d y n a h f v u'| ≤
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y := by
  rw [exact_cell_eq_target w hn hd0 hd1 hU ha hh_top f]
  have hrel_fib :
      ∀ v ∈ primeDegRange d y n, ∀ u' ∈ degRange u U n,
        relaxedCell w d y n a h f v u' =
        ∑ F ∈ monics n,
          let G := dswG a h F
          if OddGoldbach.rough y F ∧ OddGoldbach.rough y G then
            (∑ E ∈ (Slice.outer v h).filter (· ∣ F), shareW d n f v (F /ₘ E)) *
            (∑ D ∈ (Slice.marks y u' h).filter (· ∣ G), muw w D (G /ₘ D))
          else 0 := by
    intro v hv u' hu'
    have hvn : v ≤ n := le_of_lt (mem_Ioo.mp (mem_filter.mp hv).1).2
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hu').1)
    have hstep1 :
        ∀ E ∈ Slice.outer v h, ∀ D ∈ Slice.marks y u' h,
          (∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
            then shareW d n f v X * muw w D Y else 0) =
          ∑ F ∈ monics n,
            if E ∣ F ∧ D ∣ dswG a h F ∧ OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
            then shareW d n f v (F /ₘ E) * muw w D (dswG a h F /ₘ D) else 0 := by
      intro E hE D hD
      have hEm : monicAt v E := Slice.outer_monic hE
      have hDm : monicAt u' D := Slice.marks_monic hD
      have hinner : ∀ X ∈ monics (n - v),
          (∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
            then shareW d n f v X * muw w D Y else 0) =
          if D ∣ dswG a h (E * X) ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (dswG a h (E * X))
          then shareW d n f v X * muw w D (dswG a h (E * X) /ₘ D) else 0 := by
        intro X hX
        have hEX : E * X ∈ monics n := by
          rw [mem_monics] at hX ⊢
          have hm := monicAt_mul hEm hX
          rwa [Nat.add_sub_of_le hvn] at hm
        have hG : dswG a h (E * X) ∈ monics n := G_mem_monics hh_top hEX
        by_cases hcond : D ∣ dswG a h (E * X) ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (dswG a h (E * X))
        · rw [ite_eq_left hcond]
          obtain ⟨⟨Y₀, hGY₀⟩, hrEX, hrG⟩ := hcond
          have hY₀m : Y₀ ∈ monics (n - u') := by
            rw [mem_monics] at hG ⊢
            have hmY : Y₀.Monic := hDm.1.of_mul_monic_left (hGY₀ ▸ hG.1)
            have hdeg := hG.2
            rw [hGY₀, natDegree_mul hDm.1.ne_zero hmY.ne_zero, hDm.2] at hdeg
            exact ⟨hmY, by omega⟩
          have hdivY : dswG a h (E * X) /ₘ D = Y₀ := by
            rw [hGY₀, mul_divByMonic_cancel_left Y₀ hDm.1]
          rw [sum_eq_single_of_mem Y₀ hY₀m]
          · rw [hdivY, ite_eq_left ⟨hGY₀, hrEX, hGY₀ ▸ hrG⟩]
          · intro Y _ hne
            exact ite_eq_right fun hc => hne (mul_left_cancel₀ hDm.1.ne_zero (hc.1.symm.trans hGY₀))
        · rw [ite_eq_right hcond]
          refine sum_eq_zero fun Y _ => ite_eq_right fun hc => hcond ?_
          have hGeq : dswG a h (E * X) = D * Y := hc.1
          exact ⟨⟨Y, hGeq⟩, hc.2.1, hGeq.symm ▸ hc.2.2⟩
      rw [sum_congr rfl hinner]
      let g : Poly → Poly := fun X => E * X
      have hginj : Function.Injective g := fun X₁ X₂ he => mul_left_cancel₀ hEm.1.ne_zero he
      have hgmaps : (monics (n - v)).image g = (monics n).filter (E ∣ ·) := by
        ext F
        simp only [mem_image, mem_filter, g]
        constructor
        · rintro ⟨X, hX, rfl⟩
          have hEX : E * X ∈ monics n := by
            rw [mem_monics] at hX ⊢
            have hm := monicAt_mul hEm hX
            rwa [Nat.add_sub_of_le hvn] at hm
          exact ⟨hEX, dvd_mul_right E X⟩
        · rintro ⟨hF, ⟨X, rfl⟩⟩
          have hXm : X ∈ monics (n - v) := by
            rw [mem_monics] at hF ⊢
            have hmX : X.Monic := hEm.1.of_mul_monic_left hF.1
            have hdeg := hF.2
            rw [natDegree_mul hEm.1.ne_zero hmX.ne_zero, hEm.2] at hdeg
            exact ⟨hmX, by omega⟩
          exact ⟨X, hXm, rfl⟩
      have hsum_img :
          (∑ X ∈ monics (n - v),
            if D ∣ dswG a h (E * X) ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (dswG a h (E * X))
            then shareW d n f v X * muw w D (dswG a h (E * X) /ₘ D) else 0) =
          ∑ F ∈ (monics n).filter (E ∣ ·),
            if D ∣ dswG a h F ∧ OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
            then shareW d n f v (F /ₘ E) * muw w D (dswG a h F /ₘ D) else 0 := by
        rw [← hgmaps, sum_image (fun X₁ _ X₂ _ he => hginj he)]
        refine sum_congr rfl fun X _ => ?_
        simp only [g, mul_divByMonic_cancel_left X hEm.1]
      rw [hsum_img, sum_filter]
      refine sum_congr rfl fun F _ => ?_
      by_cases hEF : E ∣ F <;> simp [hEF]
    unfold relaxedCell
    rw [sum_congr rfl fun E hE => sum_congr rfl fun D hD => hstep1 E hE D hD]
    simp_rw [sum_comm (s := Slice.marks y u' h) (t := monics n)]
    rw [sum_comm (s := Slice.outer v h) (t := monics n)]
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
    · rw [ite_eq_left hr, sum_mul]
      simp_rw [mul_sum, sum_filter]
      refine sum_congr rfl fun E _ => ?_
      by_cases hEF : E ∣ F
      · rw [ite_eq_left hEF]
        refine sum_congr rfl fun D _ => ?_
        by_cases hDG : D ∣ dswG a h F <;> simp [hr, hEF, hDG]
      · rw [ite_eq_right hEF]
        exact sum_eq_zero fun D _ => ite_eq_right fun hc => hEF hc.1
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun E _ => sum_eq_zero fun D _ => ite_eq_right fun hc => hr hc.2.2
  have hex_fib :
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n,
        ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * muw w D Y else 0) =
      ∑ F ∈ monics n,
        let G := dswG a h F
        if dswRough y (F * G) then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
            shareW d n f v (F /ₘ E)) *
          (∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G),
            muw w D (G /ₘ D))
        else 0 := by
    rw [← exact_cell_eq_target w hn hd0 hd1 hU ha hh_top f]
    unfold targetRealSum
    refine sum_congr rfl fun F hF => ?_
    by_cases hr : dswRough y (F * dswG a h F)
    · rw [ite_eq_left hr]
      obtain ⟨hsqFG, hroughFG⟩ := (dswRough_iff y (F * dswG a h F)).mp hr
      obtain ⟨hcopFh, hcopGh, _, hsqF, hsqG⟩ := coprime_of_squarefree_mul_affine ha hsqFG
      have hroughF : OddGoldbach.rough y F := (rough_mul.mp hroughFG).1
      have hroughG : OddGoldbach.rough y (dswG a h F) := (rough_mul.mp hroughFG).2
      have hG : dswG a h F ∈ monics n := G_mem_monics hh_top hF

      have hfiltE : ∀ v, (Slice.outer v h).filter (· ∣ F) = (primes v).filter (· ∣ F) := by
        intro v
        ext E
        simp only [Slice.outer, mem_filter]
        exact ⟨fun ⟨⟨hE, _⟩, hd⟩ => ⟨hE, hd⟩,
          fun ⟨hE, hd⟩ => ⟨⟨hE, hcopFh.of_isCoprime_of_dvd_left hd⟩, hd⟩⟩
      simp_rw [hfiltE]
      rw [pluck_sum_eq hd0 hd1 hF hsqF hroughF f]
      by_cases hex : ∃ j ∈ degType F, (j : ℝ) < d * (n : ℝ)
      · rw [ite_eq_left ⟨hr, hex⟩, ite_eq_left hex]
      · rw [ite_eq_right (fun hc => hex hc.2), ite_eq_right hex, zero_mul]
    · rw [ite_eq_right (fun hc => hr hc.1), ite_eq_right hr]
  have hrel_tot :
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, relaxedCell w d y n a h f v u') =
      ∑ F ∈ monics n,
        let G := dswG a h F
        if OddGoldbach.rough y F ∧ OddGoldbach.rough y G then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
            shareW d n f v (F /ₘ E)) *
          (∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G),
            muw w D (G /ₘ D))
        else 0 := by
    rw [sum_congr rfl fun v hv => sum_congr rfl fun u' hu' => hrel_fib v hv u' hu']
    simp_rw [sum_comm (s := degRange u U n) (t := monics n)]
    rw [sum_comm (s := primeDegRange d y n) (t := monics n)]
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
    · rw [ite_eq_left hr, sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u' _ => ?_
      rw [ite_eq_left hr]
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun v _ => sum_eq_zero fun u' _ => ite_eq_right hr
  rw [hex_fib, hrel_tot, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  set B := (monics n).filter fun F =>
    OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) ∧ ¬ Squarefree (F * dswG a h F)
  have hpt : ∀ F ∈ monics n,
      |(if dswRough y (F * dswG a h F) then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
            shareW d n f v (F /ₘ E)) *
          (∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ dswG a h F),
            muw w D (dswG a h F /ₘ D))
        else 0) -
       (if OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
            shareW d n f v (F /ₘ E)) *
          (∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ dswG a h F),
            muw w D (dswG a h F /ₘ D))
        else 0)| ≤
      if F ∈ B then (n : ℝ) * (2 : ℝ) ^ Q else 0 := by
    intro F hF
    rw [dswRough_iff, rough_mul]
    by_cases hr : OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
    · by_cases hsq : Squarefree (F * dswG a h F)
      · rw [ite_eq_left ⟨hsq, hr⟩, ite_eq_left hr, sub_self, abs_zero]
        split_ifs <;> positivity
      · have hFB : F ∈ B := mem_filter.mpr ⟨hF, hr.1, hr.2, hsq⟩
        rw [ite_eq_right (fun hc => hsq hc.1), ite_eq_left hr, ite_eq_left hFB,
          zero_sub, abs_neg, abs_mul]
        have hFmon := mem_monics.mp hF
        have hGmon := mem_monics.mp (G_mem_monics hh_top hF)
        have hE_bound :
            |∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
              shareW d n f v (F /ₘ E)| ≤ (n : ℝ) := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_sum fun v _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun E _ => shareW_abs_le hf v (F /ₘ E))).trans ?_
          simp only [sum_const, nsmul_eq_mul, mul_one]
          have hdisj : (primeDegRange d y n : Set ℕ).PairwiseDisjoint
              fun v => (Slice.outer v h).filter (· ∣ F) := by
            intro v₁ _ v₂ _ hne
            change Disjoint ((Slice.outer v₁ h).filter (· ∣ F)) ((Slice.outer v₂ h).filter (· ∣ F))
            rw [Finset.disjoint_left]
            intro E hE₁ hE₂
            have hd1 := (Slice.outer_monic (mem_filter.mp hE₁).1).2
            have hd2 := (Slice.outer_monic (mem_filter.mp hE₂).1).2
            exact hne (hd1.symm.trans hd2)
          have hsubF : (primeDegRange d y n).biUnion (fun v => (Slice.outer v h).filter (· ∣ F)) ⊆
              factors F := by
            intro E hE
            obtain ⟨v, _, hEv⟩ := mem_biUnion.mp hE
            obtain ⟨hEo, hEd⟩ := mem_filter.mp hEv
            obtain ⟨hEm, hEi, _⟩ := mem_primes.mp (mem_filter.mp hEo).1
            exact (mem_factors hFmon.1.ne_zero).mpr ⟨hEm, hEi, hEd⟩
          have hnat : (∑ v ∈ primeDegRange d y n, ((Slice.outer v h).filter (· ∣ F)).card) ≤ n := by
            rw [← card_biUnion hdisj]
            exact (card_le_card hsubF).trans ((factors_card hFmon.1.ne_zero).trans hFmon.2.le)
          exact_mod_cast hnat
        have hD_bound :
            |∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ dswG a h F),
              muw w D (dswG a h F /ₘ D)| ≤ (2 : ℝ) ^ Q := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_sum fun u' _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun D _ => muw_le w hw D (dswG a h F /ₘ D))).trans ?_
          simp only [sum_const, nsmul_eq_mul, mul_one]
          have hdisj : (degRange u U n : Set ℕ).PairwiseDisjoint
              fun u' => (Slice.marks y u' h).filter (· ∣ dswG a h F) := by
            intro u₁ _ u₂ _ hne
            change Disjoint ((Slice.marks y u₁ h).filter (· ∣ dswG a h F)) ((Slice.marks y u₂ h).filter (· ∣ dswG a h F))
            rw [Finset.disjoint_left]
            intro D hD₁ hD₂
            have hd1 := (Slice.marks_monic (mem_filter.mp hD₁).1).2
            have hd2 := (Slice.marks_monic (mem_filter.mp hD₂).1).2
            exact hne (hd1.symm.trans hd2)
          set U_div := (degRange u U n).biUnion fun u' => (Slice.marks y u' h).filter (· ∣ dswG a h F)
          have hU_card : U_div.card ≤ 2 ^ Q := by
            refine (rough_divisors (a := y) hGmon.1.ne_zero ?_).trans
              (Nat.pow_le_pow_right (by decide) (by rw [hGmon.2]; exact hQ))
            intro D hD
            obtain ⟨u', _, hDu'⟩ := mem_biUnion.mp hD
            obtain ⟨hDm, hDd⟩ := mem_filter.mp hDu'
            exact ⟨(Slice.marks_monic hDm).1, hDd, Slice.marks_rough hDm⟩
          have hnat : (∑ u' ∈ degRange u U n, ((Slice.marks y u' h).filter (· ∣ dswG a h F)).card) ≤ 2 ^ Q := by
            rw [← card_biUnion hdisj]
            exact hU_card
          exact_mod_cast hnat
        exact mul_le_mul hE_bound hD_bound (abs_nonneg _) (Nat.cast_nonneg n)
    · rw [ite_eq_right (fun hc => hr hc.2), ite_eq_right hr, sub_self, abs_zero]
      split_ifs <;> positivity
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_filter]
  have hfeq : (monics n).filter (· ∈ B) = B := by
    ext F
    simp only [mem_filter, B]
    tauto
  rw [hfeq, sum_const, nsmul_eq_mul, mul_comm (B.card : ℝ)]
  have hbad := bad_pairs_count (y := y) ha hh0 hh_top
  calc
    (n : ℝ) * (2 : ℝ) ^ Q * (B.card : ℝ)
        ≤ (n : ℝ) * (2 : ℝ) ^ Q * ((3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y) :=
          mul_le_mul_of_nonneg_left hbad (by positivity)
    _ = (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y := by ring
theorem relaxedCell_eq_activeA {d : ℝ} {y n v u' : ℕ} {a : 𝓚} {h : Poly}
    (ha : a ≠ 0) (hv : y < v) (huv : u' + v ≤ n) (f : Multiset ℕ → ℝ)
    (A₀ C₀ : Poly × Poly → Poly)
    (hAC : ∀ r ∈ activeA y n v u' a h, (A₀ r, C₀ r) ∈ originA a h r.1 r.2 (n - v) (n - u')) :
    relaxedCell w d y n a h f v u' =
      ∑ r ∈ activeA y n v u' a h,
        ∑ x ∈ vectors (n - u' - v),
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C a * r.1 * x
          if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
          then shareW d n f v A * muw w r.2 C_val else 0 := by
  unfold relaxedCell
  have h1 :
      (∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
        ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
          if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
          then shareW d n f v X * muw w D Y else 0) =
      ∑ r ∈ Slice.outer v h ×ˢ Slice.marks y u' h,
        ∑ p ∈ originA a h r.1 r.2 (n - v) (n - u'),
          if OddGoldbach.rough y (r.1 * p.1) ∧ OddGoldbach.rough y (r.2 * p.2)
          then shareW d n f v p.1 * muw w r.2 p.2 else 0 := by
    rw [sum_product]
    refine sum_congr rfl fun E _ => sum_congr rfl fun D _ => ?_
    rw [originA, sum_filter, sum_product]
    refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
    by_cases he : D * Y = C a * E * X + h
    · have he' : C a * (E * X) + h = D * Y := by linear_combination -he
      simp [he, he']
    · have he' : ¬ C a * (E * X) + h = D * Y := fun h0 => he (by linear_combination -h0)
      simp [he, he']
  rw [h1, activeA, sum_filter]
  refine sum_congr rfl fun r hr => ?_
  by_cases hne : (originA a h r.1 r.2 (n - v) (n - u')).Nonempty
  · rw [ite_eq_left hne]
    have hr_act : r ∈ activeA y n v u' a h := mem_filter.mpr ⟨hr, hne⟩
    obtain ⟨hE, hD⟩ := mem_product.mp hr
    have h0 := hAC r hr_act
    have hcop := coprime_of_originA hE (mem_filter.mp h0).2
    have hrE : OddGoldbach.rough y r.1 := Pick.prime_rough (mem_filter.mp hE).1 hv
    have hrD : OddGoldbach.rough y r.2 := Slice.marks_rough hD
    rw [originA_bij (g := fun X Y =>
      if OddGoldbach.rough y (r.1 * X) ∧ OddGoldbach.rough y (r.2 * Y)
      then shareW d n f v X * muw w r.2 Y else 0)
      ha huv (Slice.outer_monic hE) (Slice.marks_monic hD) hcop h0]
    refine sum_congr rfl fun x _ => ?_
    rw [rough_unit_factor hrE, rough_unit_factor hrD]
  · rw [ite_eq_right hne, not_nonempty_iff_eq_empty.mp hne, sum_empty]

end
end DswLeastPrime.Weighted
end

