import Conjectures.Goldbach.RoughMaximalSiftedSignedPrimeRows.Defs

noncomputable section
open Finset Filter
open scoped Classical
namespace QSgn

variable {N q t n : ℕ} {ξ σ : ℝ} {w : ℕ → ℕ → ℝ}

def pos (w : ℕ → ℕ → ℝ) := fun p m => |w p m|
def pref (N t : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) := ∑ n ∈ Ico 1 t, Z N ξ w n
def hit (N q t : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) :=
  ∑ n ∈ Ico 1 t, if q ∣ N-n then Z N ξ w n else 0
def devP (N q t : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) :=
  |hit N q t ξ w - pref N t ξ w / q.totient|
def fee (N q t : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) :=
  dev N q ξ (rowPart t w) + dev N q ξ (primePart t w)

theorem pos_rows (hw : rows N ξ w) : rows N ξ (pos w) := by
  refine ⟨fun p hp m hm => ⟨by simpa [pos] using (hw.1 p hp m hm).1,
    fun a => (hw.1 p hp m hm).2 (fun h => a (by simp [pos,h]))⟩,?_⟩
  intro m hm
  obtain ⟨V,hV,hc⟩ := hw.2 m hm
  exact ⟨V,hV,fun p hp r hr h => (abs_abs_sub_abs_le _ _).trans (hc p hp r hr h)⟩

theorem z_abs (N n : ℕ) (ξ : ℝ) (w : ℕ → ℕ → ℝ) : |Z N ξ w n| ≤ Z N ξ (pos w) n := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  unfold pos
  split <;> simp

theorem z_bound (hw : rows N ξ w) (hn : n ∈ Ico 1 N) : |Z N ξ w n| ≤ 8 * Real.log N := by
  obtain ⟨hn0,hnN⟩ := mem_Ico.mp hn
  let S := (P N ξ).filter fun p => p ∣ n
  have hs : S ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2.1,hd,by omega⟩
  have hc : (S.card:ℝ) ≤ 2 * Real.log N :=
    (Nat.cast_le.mpr (card_le_card hs)).trans ((PrimeVariation.few_factors hn0).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast hn0 : 0 < (n:ℝ))
        (by exact_mod_cast hnN.le)) (by norm_num)))
  unfold Z
  rw [← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ S, (4:ℝ) := by
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      have hp0 := (mem_Icc.mp (mem_filter.mp hp).1).1
      exact (hw.1 p hp _ (mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hd) hp0,
        (Nat.div_le_self n p).trans hnN.le⟩)).1
    _ = (S.card:ℝ) * 4 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by linarith only [hc]

theorem z_support (hw : rows N ξ w) (hn : n ∈ Ico 1 N) (hne : Z N ξ w n ≠ 0) :
    n.Coprime N := by
  obtain ⟨hn0,hnN⟩ := mem_Ico.mp hn
  by_contra h
  refine hne (sum_eq_zero fun p hp => ?_)
  split
  · rename_i hd
    have hp0 := (mem_Icc.mp (mem_filter.mp hp).1).1
    by_contra he
    have hh := ((hw.1 p hp _ (mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hd) hp0,
      (Nat.div_le_self n p).trans hnN.le⟩)).2 he).2.1
    rw [Nat.mul_div_cancel' hd] at hh
    exact h hh
  · rfl

private theorem expand (ht : t ≤ N) (f : ℕ → ℝ) :
    (∑ n ∈ Ico 1 t, f n * Z N ξ w n) =
      ∑ p ∈ P N ξ, ∑ m ∈ Icc 1 N, if p*m < t then f (p*m) * w p m else 0 := by
  unfold Z
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro p hp
  have hp0 := (mem_Icc.mp (mem_filter.mp hp).1).1
  rw [← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun i _ => p*i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,hit⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hp0 (mem_Icc.mp hi).1,hit⟩,dvd_mul_right p i⟩
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left hp0 eq
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Ico.mp hn
    exact ⟨n/p,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) hp0,
      (Nat.div_le_self n p).trans (hb.le.trans ht)⟩, by rwa [Nat.mul_div_cancel' hd]⟩,
      Nat.mul_div_cancel' hd⟩
  · intro i _
    rw [Nat.mul_div_cancel_left _ hp0]

theorem pref_wt (hw : rows N ξ w) :
    Real.log N / N * pref N N ξ (pos w) = wt N ξ w := by
  have h := expand (N := N) (t := N) (ξ := ξ) (w := pos w) le_rfl (fun _ => 1)
  simp only [one_mul] at h
  unfold pref wt
  rw [h]
  congr 1
  refine sum_congr rfl fun p hp => sum_congr rfl fun m hm => ?_
  unfold pos
  split
  · rfl
  · rename_i h
    have hh : w p m = 0 := by by_contra hh; exact h ((hw.1 p hp m hm).2 hh).1
    simp [hh]

theorem prefix_cost (ht : t ≤ N) : devP N q t ξ w ≤ fee N q t ξ w := by
  have h₁ := expand (N := N) (t := t) (ξ := ξ) (w := w) ht (fun _ => 1)
  simp only [one_mul] at h₁
  have hs : pref N t ξ w = PrimeVariation.total N (P N ξ) (rowPart t w) +
      PrimeVariation.total N (P N ξ) (primePart t w) := by
    unfold pref PrimeVariation.total
    rw [h₁, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hm,_⟩ := mem_Icc.mp hm
    by_cases h : m = 1
    · subst m; simp [rowPart,primePart]
    · simp [rowPart,primePart,h,show 2 ≤ m by omega]
  have h₂ := expand (N := N) (t := t) (ξ := ξ) (w := w) ht
    (fun n => if q ∣ N-n then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul] at h₂
  have hu : hit N q t ξ w = PrimeVariation.hits N q (P N ξ) (rowPart t w) +
      PrimeVariation.hits N q (P N ξ) (primePart t w) := by
    unfold hit PrimeVariation.hits
    rw [h₂, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have ha := (mem_Icc.mp hm).1
    by_cases h : p*m < t
    · have he : q ∣ N-p*m ↔ (p*m) % q = N % q := (Nat.modEq_iff_dvd' (h.le.trans ht)).symm
      by_cases h1 : m = 1
      · subst m
        simp only [mul_one] at h he
        simp [h,he,rowPart,primePart]
      · simp [rowPart,primePart,h,h1,he,show 2 ≤ m by omega]
    · by_cases h1 : m = 1
      · subst m; simp only [mul_one] at h; simp [rowPart,primePart,h]
      · simp [h,rowPart,primePart,h1]
  unfold devP fee dev PrimeVariation.deviation
  rw [hs,hu,add_div,show ∀ a b c d : ℝ, a+b-(c+d) = (a-c)+(b-d) by intros; ring]
  exact abs_add_le _ _

end QSgn
