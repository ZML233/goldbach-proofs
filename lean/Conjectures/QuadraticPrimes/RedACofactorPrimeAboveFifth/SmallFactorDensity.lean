import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Rates

/- Bounds for the small factors in successive intervals of the logarithmic size. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Breeze

def cut : ℝ := 3 * cell.val

lemma cut_pos : 0 < cut := by norm_num [cut, cell]

def picked (X : ℕ) (d : Bool) (p : ℕ) : Prop :=
  if d then score X p < fine else fine ≤ score X p

def selected (X : ℕ) (d : Bool) (T : Parts) := T.filter (picked X d)

def mix (X : ℕ) (d : Bool) (B : Parts) :=
  let q := fractionOf (size X (low X fine B) / cut) (size X B / cut)
  if d then q else 1 - q

lemma small_le (X : ℕ) (B : Parts) : size X (low X fine B) ≤ size X B :=
  Profile.size_le (X := X) (filter_subset _ _)

lemma mix_bounds (X : ℕ) (d : Bool) (B : Parts) :
    0 ≤ mix X d B ∧ mix X d B ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := ratio_bounds (div_nonneg (size_nn X (low X fine B)) cut_pos.le)
    (div_le_div_of_nonneg_right (small_le X B) cut_pos.le)
  cases d
  · simp only [mix, Bool.false_eq_true, ↓reduceIte]
    exact ⟨sub_nonneg.mpr h₂,sub_le_self _ h₁⟩
  · exact ⟨h₁,h₂⟩

lemma selected_low (X : ℕ) (B : Parts) : selected X true B = low X fine B := by
  ext p
  simp [selected,picked,low]

lemma selected_high (X : ℕ) (B : Parts) : selected X false B = tall X fine B := by
  ext p
  simp [selected,picked,tall]

lemma mix_mul (X : ℕ) (d : Bool) (B : Parts) :
    mix X d B * size X B = size X (selected X d B) := by
  have h := ratio_mul (div_nonneg (size_nn X (low X fine B)) cut_pos.le)
    (div_le_div_of_nonneg_right (small_le X B) cut_pos.le)
  rw [← mul_div_assoc] at h
  have h' := (div_left_inj₀ cut_pos.ne').mp h
  cases d
  · rw [selected_high]
    simp only [mix,Bool.false_eq_true,↓reduceIte,sub_mul,one_mul,h']
    exact sub_eq_of_eq_add (split_size X fine B).symm
  · rw [selected_low]
    exact h'

def weightedLine (X : ℕ) (d : Bool) (Q : Parts) (l h : ℝ) :=
  ∑ B ∈ Sift.line X Q l h, mix X d B * mon dens B

lemma weighted_le (X : ℕ) (d : Bool) (Q : Parts) (l h : ℝ) :
    weightedLine X d Q l h ≤ totalD (Sift.line X Q l h) :=
  sum_le_sum fun B _ => mul_le_of_le_one_left (mon_nn dens_nn _) (mix_bounds X d B).2

lemma weighted_first (X : ℕ) (d : Bool) (Q : Parts) (l h : ℝ) :
    (∑ B ∈ Sift.line X Q l h, size X (selected X d B) * mon dens B) =
    ∑ p ∈ selected X d Q, wt X p * totalD (Sift.line X (Q.erase p) (l-score X p) (h-score X p)) := by
  have hi (B : Parts) (ht : B ∈ Sift.line X Q l h) :
      size X (selected X d B) * mon dens B =
      ∑ p ∈ selected X d Q, score X p * (if p ∈ B then mon dens B else 0) := by
    simp only [mul_ite,mul_zero,← sum_filter]
    have he : {p ∈ selected X d Q | p ∈ B} = selected X d B := by
      ext p
      simp only [selected,mem_filter]
      exact ⟨fun ⟨⟨_,hp⟩,hb⟩ => ⟨hb,hp⟩,fun ⟨hb,hp⟩ => ⟨⟨(line_mem.mp ht).1 hb,hp⟩,hb⟩⟩
    rw [he,size,sum_mul]
  rw [sum_congr rfl hi,sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sum,line_point X _ _ (mem_filter.mp hp).1,wt,mul_assoc]

variable {X : ℕ} {P Q : Parts} {d : Bool} {l h a b ε : ℝ}

theorem weighted_narrow (hn : Narrow X Q ε) (hl : l ≤ h) (hh : h ≤ 1)
    (hr : ∀ p ∈ selected X d Q, a ≤ score X p ∧ score X p < b) :
    l * weightedLine X d Q l h ≤ (h-l+3*ε) * totalD (Sift.line X Q (l-b) (h-a)) := by
  have hfirst : l * weightedLine X d Q l h ≤
      ∑ B ∈ Sift.line X Q l h, size X (selected X d B) * mon dens B := by
    rw [weightedLine,mul_sum]
    refine sum_le_sum fun B ht => ?_
    rw [← mul_assoc,← mix_mul,mul_comm l]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (line_mem.mp ht).2.1
      (mix_bounds X d B).1) (mon_nn dens_nn B)
  have hh' (p : ℕ) (hp : p ∈ selected X d Q) :
      totalD (Sift.line X (Q.erase p) (l-score X p) (h-score X p)) ≤
      ∑ T ∈ Sift.line X Q (l-b) (h-a),
        if l-size X T ≤ score X p ∧ score X p < h-size X T then mon dens T else 0 := by
    rw [← sum_filter]
    apply totalD_mono
    intro T ht
    obtain ⟨hs,h₁,h₂⟩ := line_mem.mp ht
    obtain ⟨ha,hb⟩ := hr p hp
    exact mem_filter.mpr ⟨line_mem.mpr ⟨hs.trans (erase_subset _ _),
      by linarith only [hb,h₁],by linarith only [ha,h₂]⟩,
      by linarith only [h₁],by linarith only [h₂]⟩
  rw [weighted_first] at hfirst
  refine (hfirst.trans (sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left (hh' p hp) (wt_nn X p))).trans ?_
  simp only [mul_sum]
  rw [sum_comm,totalD,mul_sum]
  refine sum_le_sum fun T _ => ?_
  simp only [mul_ite,mul_zero,← sum_filter,← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mon_nn dens_nn T)
  have ht := hn.sub (show selected X d Q ⊆ Q from filter_subset _ _)
    (l-size X T) (h-size X T) (by linarith only [hl]) (by linarith only [hh,size_nn X T])
  rw [sub_sub_sub_cancel_right] at ht
  exact ht

end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Breeze

variable {X i m c n k a b : ℕ} {P Q : Parts} {d : Bool} {w ε v : ℝ}

lemma mix_zero (hh : size X Q < fine) : mix X false Q = 0 := by
  have he : low X fine Q = Q := filter_true_of_mem fun p hp =>
    lt_of_le_of_lt (single_le_sum (f := score X) (fun j _ => score_nn X j) hp) hh
  simp [mix,he,ratio_full]

def first (m c i : ℕ) (d : Bool) := if d then i-(c+1) else i-m
def last (c i : ℕ) (d : Bool) := if d then i+1 else (i+1)-c

lemma span_estimate (X : ℕ) (Q : Parts) (hw : 0 < w) (i : ℕ) (h : a ≤ b)
    (u : ℕ → ℝ) (hu : ∀ j < i+1, row X Q w j ≤ u j) :
    totalD (Sift.line X Q (i*w-b*w) ((i+1)*w-a*w)) ≤
      ∑ j ∈ Ico (i-b) (i+1-a), u j := by
  have hs : i-b ≤ i+1-a := by omega
  have hn : Sift.line X Q (i*w-b*w) ((i+1)*w-a*w) ⊆
      Sift.line X Q ((↑(i-b):ℝ)*w) ((↑(i+1-a):ℝ)*w) := by
    intro T ht
    obtain ⟨ht,h₁,h₂⟩ := line_mem.mp ht
    refine line_mem.mpr ⟨ht,?_,?_⟩
    · by_cases h : b ≤ i
      · simpa only [Nat.cast_sub h,sub_mul] using h₁
      rw [Nat.sub_eq_zero_of_le (by omega : i ≤ b), Nat.cast_zero,zero_mul]
      exact size_nn _ _
    by_cases h : a ≤ i+1
    · simpa only [Nat.cast_sub h,Nat.cast_add,Nat.cast_one,sub_mul] using h₂
    have h' : ((i:ℝ)+1) ≤ a := by exact_mod_cast (by omega : i+1 ≤ a)
    linarith only [h₂,size_nn X T,mul_le_mul_of_nonneg_right h' hw.le]
  refine (totalD_mono hn).trans ?_
  have h' : ((i-b:ℕ):ℝ)*w ≤ ((i+1-a:ℕ):ℝ)*w :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hw.le
  rw [line_mass X Q h',←line_sum X Q hw.le,←line_sum X Q hw.le,←sum_Ico_eq_sub _ hs]
  exact sum_le_sum fun j hj => hu j ((mem_Ico.mp hj).2.trans_le (Nat.sub_le ..))

def SliceBound (m c n : ℕ) (w ε : ℝ) (u : ℕ → ℝ) (o : Bool → ℕ → ℝ) :=
  ∀ d i, i < n → u i ≤ o d i ∨
    (d = false ∧ i < c ∧ 0 ≤ o d i) ∨
    (0 < i ∧ (w + 3*ε) * (∑ j ∈ Ico (first m c i d) (last c i d), u j)
      ≤ i*w*o d i)

set_option maxHeartbeats 650000 in
theorem slice_bound (ha : adequate X P ε) (hn : Narrow X P ε) (he : 0 < ε)
    (hq : Q ⊆ P) (hw : 0 < w) (hr : ∀ p ∈ Q, score X p < m*w)
    (hc : c*w ≤ fine) (hc' : fine ≤ (c+1)*w) (hm : c ≤ m)
    (hh : n*w ≤ 1) {u : ℕ → ℝ} (hu : DickmanBound m n w ε u)
    {o : Bool → ℕ → ℝ} (ho : SliceBound m c n w ε u o) (hi : i < n) (d : Bool) :
    weightedLine X d Q (i*w) ((i+1)*w) ≤ o d i * Z X P 1 := by
  have hz := Z_nn X P 1
  have hrow (j : ℕ) (hj : j < i+1) := dickman ha hn he hq hw hr hh hu
    (show j < n from (Nat.le_of_lt_succ hj).trans_lt hi)
  rcases ho d i hi with h|⟨rfl,h₁,h₂⟩|⟨hi',hstep⟩
  · exact (weighted_le X d Q _ _).trans ((hrow i (Nat.lt_succ_self _)).trans
      (mul_le_mul_of_nonneg_right h hz))
  · apply le_trans _ (mul_nonneg h₂ hz)
    apply le_of_eq
    apply sum_eq_zero
    intro B hb
    have h₃ : size X B < fine := (line_mem.mp hb).2.2.trans_le
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast h₁ : (i:ℝ)+1 ≤ c) hw.le).trans hc)
    rw [mix_zero h₃,zero_mul]
  let a := if d then 0 else c
  let b := if d then c+1 else m
  have hab : a ≤ b := by cases d <;> simp [a,b,hm]
  have hp (p : ℕ) (h : p ∈ selected X d Q) : a*w ≤ score X p ∧ score X p < b*w := by
    cases d
    · rw [selected_high] at h
      exact ⟨hc.trans (tall_iff.mp h).2,hr p (tall_iff.mp h).1⟩
    · rw [selected_low] at h
      refine ⟨?_,(low_iff.mp h).2.trans_le (by simpa [b] using hc')⟩
      simp [a,score_nn]
  have h₁ := weighted_narrow (hn.sub hq) (l := i*w) (h := (i+1)*w)
    (by linarith only [hw]) ((mul_le_mul_of_nonneg_right (by exact_mod_cast hi :
      (i:ℝ)+1 ≤ n) hw.le).trans hh) hp
  rw [show ((i:ℝ)+1)*w-i*w=w by ring] at h₁
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < i*w by positivity)
  refine h₁.trans ((mul_le_mul_of_nonneg_left
    (span_estimate X Q hw i hab (fun j => u j * Z X P 1) hrow) (by positivity)).trans ?_)
  have hf : i-b = first m c i d := by cases d <;> rfl
  have hl : i+1-a = last c i d := by cases d <;> rfl
  rw [hf,hl,←sum_mul,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hstep hz

end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Breeze

def grid : ℕ := 120
def lengthD : ℕ := 27 * grid
def radiusD : ℕ := 3 * grid
def nearD : ℕ := 173
def scaleD : ℕ := 100000000000000
def tick : ℝ := cell.val / grid
def margin : ℝ := tick / (4 * scaleD)

lemma tick_pos : 0 < tick := by norm_num [tick,grid,cell]
lemma scaleD_pos : (0 : ℝ) < scaleD := by norm_num [scaleD]
lemma margin_pos : 0 < margin :=
  div_pos tick_pos (mul_pos (by norm_num) scaleD_pos)

def stepD (s : ℕ → ℕ) (i : ℕ) : ℕ := s (i+1) - s i

def validD (s : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (s i ≤ s (i+1)) &&
    (decide (scaleD+1 ≤ stepD s i) ||
      (decide (radiusD ≤ i) && decide
        ((scaleD+1)*(s (i+1)-s (i-radiusD)) ≤ i * scaleD * stepD s i)))

def omegaD (s : ℕ → ℕ) (d : Bool) (i : ℕ) :=
  if i = 0 then if d then stepD s i else 0 else
    min (stepD s i)
      (((scaleD+1)*(s (last nearD i d) - s (first radiusD nearD i d)) + i*scaleD-1)
        / (i*scaleD))

def testD (s : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => validD s n && testD s n

lemma testD_valid (s : ℕ → ℕ) {i n : ℕ} (h : testD s n) (hi : i < n) :
    s i ≤ s (i+1) ∧ (scaleD+1 ≤ stepD s i ∨
      (radiusD ≤ i ∧ (scaleD+1)*(s (i+1)-s (i-radiusD)) ≤ i * scaleD * stepD s i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [testD,Bool.and_eq_true] at h
    obtain rfl|hn := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi)
    · simpa [validD] using h.1
    exact ih h.2 hn

def unitD : ℝ := tick / scaleD

lemma unitD_pos : 0 < unitD := div_pos tick_pos scaleD_pos

def realD (v : ℕ) : ℝ := v * unitD

lemma realD_top : realD (scaleD+1) = tick + 4*margin := by
  unfold realD unitD margin
  push_cast
  have h := scaleD_pos
  field_simp

lemma realD_le {v u : ℕ} (h : v ≤ u) : realD v ≤ realD u :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) unitD_pos.le

lemma realD_nn (v : ℕ) : 0 ≤ realD v :=
  mul_nonneg (Nat.cast_nonneg _) unitD_pos.le

lemma stepD_sum (s : ℕ → ℕ) (ht : testD s lengthD)
    {a b : ℕ} (ha : a ≤ b) (hb : b ≤ lengthD) :
    ∑ j ∈ Ico a b, realD (stepD s j) ≤ realD (s b - s a) := by
  have h : (∑ j ∈ Ico a b, stepD s j) = s b - s a := by
    unfold stepD
    have hz : (∑ j ∈ Ico a b, (s (j+1) - s j)) + s a = s b := by
      induction b, ha using Nat.le_induction with
      | base => simp
      | succ b ha ih =>
        have he := (testD_valid s ht (Nat.lt_of_succ_le hb)).1
        have hh := ih (by omega)
        rw [sum_Ico_succ_top ha]
        omega
    omega
  rw [←h]
  unfold realD
  rw [Nat.cast_sum,sum_mul]

lemma realD_step {i x y : ℕ} (h : (scaleD+1)*x ≤ i*scaleD*y) :
    (tick + 3*margin) * realD x ≤ i*tick*realD y := by
  have he : (↑(scaleD+1:ℕ):ℝ)*x ≤ (i:ℝ)*scaleD*y := by exact_mod_cast h
  have h' := mul_le_mul_of_nonneg_right he (mul_nonneg unitD_pos.le unitD_pos.le)
  have h'' : tick = scaleD * unitD := by
    unfold unitD
    exact (mul_div_cancel₀ tick scaleD_pos.ne').symm
  refine (mul_le_mul_of_nonneg_right (show tick+3*margin ≤ realD (scaleD+1) by
    rw [realD_top]; linarith only [margin_pos]) (realD_nn x)).trans ?_
  unfold realD
  rw [h'']
  linarith only [h']

end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Breeze

theorem realD_bound (s : ℕ → ℕ) (ht : testD s lengthD) :
    DickmanBound radiusD lengthD tick margin (fun i => realD (stepD s i)) := by
  intro i hi
  rcases (testD_valid s ht hi).2 with h|⟨hm,h⟩
  · exact Or.inl (realD_top.symm.le.trans (realD_le h))
  refine Or.inr ⟨hm,?_,?_⟩
  · have h' : (radiusD:ℝ)*tick ≤ i*tick :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) tick_pos.le
    apply lt_of_lt_of_le _ h'
    norm_num [radiusD,tick,margin,scaleD,grid,cell]
  have hs := stepD_sum s ht (show i-radiusD ≤ i+1 by omega) (show i+1 ≤ lengthD from hi)
  rw [sum_Ico_succ_top (Nat.sub_le ..)] at hs
  exact (mul_le_mul_of_nonneg_left hs (by have := margin_pos; have := tick_pos; positivity :
    0 ≤ tick+3*margin)).trans (realD_step h)

lemma round_up (n d : ℕ) (hd : 0 < d) : n ≤ d * ((n+d-1)/d) := by
  have h := Nat.mod_lt (n+d-1) hd
  have h' := Nat.mod_add_div (n+d-1) d
  omega

theorem omegaD_bound (s : ℕ → ℕ) (ht : testD s lengthD) :
    SliceBound radiusD nearD lengthD tick margin (fun i => realD (stepD s i))
      (fun d i => realD (omegaD s d i)) := by
  intro d i hi
  by_cases h : stepD s i ≤ omegaD s d i
  · exact Or.inl (realD_le h)
  by_cases h₀ : i = 0
  · subst i
    cases d
    · exact Or.inr (Or.inl ⟨rfl,by decide,realD_nn _⟩)
    · simp [omegaD] at h
  refine Or.inr (Or.inr ⟨Nat.pos_of_ne_zero h₀,?_⟩)
  have hs : first radiusD nearD i d ≤ last nearD i d := by
    cases d <;> simp [first,last,radiusD,nearD,grid] <;> omega
  have hb : last nearD i d ≤ lengthD := by
    cases d <;> simp [last] <;> omega
  refine (mul_le_mul_of_nonneg_left (stepD_sum s ht hs hb) (by
    have := margin_pos; have := tick_pos; positivity : 0 ≤ tick+3*margin)).trans ?_
  apply realD_step
  unfold omegaD at h ⊢
  rw [ite_eq_right h₀] at h ⊢
  rw [le_min_iff] at h
  rw [min_eq_right (le_of_not_ge (fun h' => h ⟨le_rfl,h'⟩))]
  exact round_up _ _ (Nat.mul_pos (Nat.pos_of_ne_zero h₀) (by decide : 0 < scaleD))

end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
namespace Rosser
open Columns.Grid
namespace Scope
namespace Desk
namespace Engine
namespace Breeze

def streamD : ℕ := 0xe4777ed0d70a3c00e4777ed0d5653b00e4777ed0d3bc1600e4777ed0d20ec100e4777ed0d05d3300e4777ed0cea76100e4777ed0cced4000e4777ed0cb2ec500e4777ed0c96be600e4777ed0c7a49800e4777ed0c5d8cf00e4777ed0c4088100e4777ed0c233a200e4777ed0c05a2700e4777ed0be7c0500e4777ed0bc993000e4777ed0bab19c00e4777ed0b8c53d00e4777ed0b6d40800e4777ed0b4ddf000e4777ed0b2e2ea00e4777ed0b0e2e900e4777ed0aedde100e4777ed0acd3c500e4777ed0aac48800e4777ed0a8b01e00e4777ed0a6967a00e4777ed0a4778f00e4777ed0a2535000e4777ed0a029b000e4777ed09dfaa100e4777ed09bc61600e4777ed0998c0100e4777ed0974c5500e4777ed095070300e4777ed092bbfe00e4777ed0906b3700e4777ed08e14a100e4777ed08bb82c00e4777ed08955cb00e4777ed086ed6e00e4777ed0847f0700e4777ed0820a8700e4777ed07f8fde00e4777ed07d0efd00e4777ed07a87d500e4777ed077fa5700e4777ed075667200e4777ed072cc1700e4777ed0702b3600e4777ed06d83bf00e4777ed06ad5a100e4777ed06820cc00e4777ed065652f00e4777ed062a2ba00e4777ed05fd95b00e4777ed05d090200e4777ed05a319d00e4777ed057531a00e4777ed0546d6800e4777ed051807600e4777ed04e8c3100e4777ed04b908700e4777ed0488d6600e4777ed04582bc00e4777ed042707600e4777ed03f568100e4777ed03c34ca00e4777ed0390b3e00e4777ed035d9ca00e4777ed032a05a00e4777ed02f5eda00e4777ed02c153600e4777ed028c35b00e4777ed025693400e4777ed02206ac00e4777ed01e9baf00e4777ed01b282800e4777ed017ac0200e4777ed014272800e4777ed010998400e4777ed00d030000e4777ed009638700e4777ed005bb0200e4777ed002095c00e4777ecffe4e7d00e4777ecffa8a4f00e4777ecff6bcbb00e4777ecff2e5aa00e4777ecfef050400e4777ecfeb1ab200e4777ecfe7269c00e4777ecfe328aa00e4777ecfdf20c400e4777ecfdb0ed100e4777ecfd6f2b800e4777ecfd2cc6000e4777ecfce9bb000e4777ecfca608f00e4777ecfc61ae300e4777ecfc1ca9200e4777ecfbd6f8200e4777ecfb9099800e4777ecfb498ba00e4777ecfb01ccc00e4777ecfab95b400e4777ecfa7035600e4777ecfa2659600e4777ecf9dbc5900e4777ecf99078200e4777ecf9446f400e4777ecf8f7a9300e4777ecf8aa24200e4777ecf85bde300e4777ecf80cd5900e4777ecf7bd08600e4777ecf76c74b00e4777ecf71b18a00e4777ecf6c8f2500e4777ecf675ffc00e4777ecf6223f000e4777ecf5cdae200e4777ecf5784b100e4777ecf52213d00e4777ecf4cb06600e4777ecf47320b00e4777ecf41a60b00e4777ecf3c0c4400e4777ecf36649400e4777ecf30aeda00e4777ecf2aeaf300e4777ecf2518bc00e4777ecf1f381200e4777ecf1948d100e4777ecf134ad600e4777ecf0d3dfd00e4777ecf07222100e4777ecf00f71e00e4777ecefabcce00e4777ecef4730c00e4777eceee19b200e4777ecee7b09a00e4777ecee1379e00e4777ecedaae9600e4777eced4155c00e4777ececd6bc700e4777ecec6b1b000e4777ecebfe6ee00e4777eceb90b5800e4777eceb21ec600e4777eceab210d00e4777ecea4120400e4777ece9cf18000e4777ece95bf5700e4777ece8e7b5e00e4777ece87256900e4777ece7fbd4c00e4777ece7842da00e4777ece70b5e700e4777ece69164600e4777ece6163c900e4777ece599e4200e4777ece51c58200e4777ece49d95b00e4777ece41d99d00e4777ece39c61800e4777ece319e9c00e4777ece2962f900e4777ece2112fd00e4777ece18ae7600e4777ece10353300e4777ece07a70000e4777ecdff03ab00e4777ecdf64b0000e4777ecded7ccc00e4777ecde498d900e4777ecddb9ef300e4777ecdd28ee400e4777ecdc9687600e4777ecdc02b7300e4777ecdb6d7a300e4777ecdad6ccf00e4777ecda3eabf00e4777ecd9a513b00e4777ecd90a00900e4777ecd86d6f000e4777ecd7cf5b500e4777ecd72fc1e00e4777ecd68e9ef00e4777ecd5ebeed00e4777ecd547adb00e4777ecd4a1d7c00e4777ecd3fa69300e4777ecd3515e100e4777ecd2a6b2800e4777ecd1fa62800e4777ecd14c6a200e4777ecd09cc5500e4777eccfeb70000e4777eccf3866100e4777ecce83a3600e4777eccdcd23c00e4777eccd14e3000e4777eccc5adcd00e4777eccb9f0cf00e4777eccae16f000e4777ecca21fe900e4777ecc960b7400e4777ecc89d94a00e4777ecc7d892300e4777ecc711ab500e4777ecc648db800e4777ecc57e1e100e4777ecc4b16e500e4777ecc3e2c7900e4777ecc31225000e4777ecc23f81d00e4777ecc16ad9300e4777ecc09426400e4777ecbfbb64000e4777ecbee08d700e4777ecbe039d900e4777ecbd248f400e4777ecbc435d600e4777ecbb6002d00e4777ecba7a7a400e4777ecb992be700e4777ecb8a8ca100e4777ecb7bc97c00e4777ecb6ce22100e4777ecb5dd63900e4777ecb4ea56a00e4777ecb3f4f5c00e4777ecb2fd3b400e4777ecb20321800e4777ecb106a2c00e4777ecb007b9300e4777ecaf065ef00e4777ecae028e200e4777ecacfc40d00e4777ecabf370f00e4777ecaae818800e4777eca9da31500e4777eca8c9b5400e4777eca7b69e100e4777eca6a0e5700e4777eca58885000e4777eca46d76600e4777eca34fb3200e4777eca22f34a00e4777eca10bf4500e4777ec9fe5eb900e4777ec9ebd13a00e4777ec9d9165c00e4777ec9c62db200e4777ec9b316cc00e4777ec99fd13c00e4777ec98c5c9000e4777ec978b85700e4777ec964e41f00e4777ec950df7400e4777ec93ca9e000e4777ec92842ef00e4777ec913aa2900e4777ec8fedf1600e4777ec8e9e13c00e4777ec8d4b02200e4777ec8bf4b4c00e4777ec8a9b23d00e4777ec893e47800e4777ec87de17e00e4777ec867a8ce00e4777ec85139e700e4777ec83a944700e4777ec823b76a00e4777ec80ca2cc00e4777ec7f555e600e4777ec7ddd03100e4777ec7c6112400e4777ec7ae183500e4777ec795e4d900e4777ec77d768300e4777ec764cca600e4777ec74be6b300e4777ec732c41900e4777ec719644700e4777ec6ffc6a900e4777ec6e5eaab00e4777ec6cbcfb700e4777ec6b1753600e4777ec696da9000e4777ec67bff2a00e4777ec660e26900e4777ec64583b000e4777ec629e26100e4777ec60dfddb00e4777ec5f1d57e00e4777ec5d568a700e4777ec5b8b6b200e4777ec59bbef900e4777ec57e80d400e4777ec560fb9b00e4777ec5432ea300e4777ec525194100e4777ec506bac700e4777ec4e8128500e4777ec4c91fcb00e4777ec4a9e1e700e4777ec48a582400e4777ec46a81cd00e4777ec44a5e2a00e4777ec429ec8300e4777ec4092c1c00e4777ec3e81c3900e4777ec3c6bc1c00e4777ec3a50b0500e4777ec383083200e4777ec360b2e000e4777ec33e0a4900e4777ec31b0da600e4777ec2f7bc2e00e4777ec2d4151600e4777ec2b0179200e4777ec28bc2d300e4777ec267160800e4777ec242105f00e4777ec21cb10400e4777ec1f6f72000e4777ec1d0e1dc00e4777ec1aa705c00e4777ec183a1c500e4777ec15c753900e4777ec134e9d700e4777ec10cfebd00e4777ec0e4b30600e4777ec0bc05cc00e4777ec092f62600e4777ec069832900e4777ec03fabe800e4777ec0156f7500e4777ebfeaccdd00e4777ebfbfc32e00e4777ebf94517100e4777ebf6876af00e4777ebf3c31ed00e4777ebf0f822f00e4777ebee2667600e4777ebeb4ddc000e4777ebe86e70a00e4777ebe58814e00e4777ebe29ab8400e4777ebdfa64a100e4777ebdcaab9700e4777ebd9a7f5700e4777ebd69decf00e4777ebd38c8ea00e4777ebd073c9100e4777ebcd538aa00e4777ebca2bc1800e4777ebc6fc5bd00e4777ebc3c547700e4777ebc08672200e4777ebbd3fc9600e4777ebb9f13ab00e4777ebb69ab3400e4777ebb33c20200e4777ebafd56e300e4777ebac668a200e4777eba8ef60800e4777eba56fddb00e4777eba1e7edd00e4777eb9e577cf00e4777eb9abe76d00e4777eb971cc7100e4777eb937259300e4777eb8fbf18700e4777eb8c02efe00e4777eb883dca500e4777eb846f92800e4777eb809832e00e4777eb7cb795d00e4777eb78cda5500e4777eb74da4b500e4777eb70dd71800e4777eb6cd701600e4777eb68c6e4400e4777eb64ad03300e4777eb608947000e4777eb5c5b98700e4777eb5823dfe00e4777eb53e205900e4777eb4f95f1800e4777eb4b3f8b800e4777eb46debb300e4777eb427367e00e4777eb3dfd78b00e4777eb397cd4800e4777eb34f162100e4777eb305b07c00e4777eb2bb9abd00e4777eb270d34400e4777eb225586c00e4777eb1d9288e00e4777eb18c41fe00e4777eb13ea30c00e4777eb0f04a0400e4777eb0a1352f00e4777eb05162d200e4777eb000d12d00e4777eafaf7e7c00e4777eaf5d68f700e4777eaf0a8ed300e4777eaeb6ee4000e4777eae62856900e4777eae0d527600e4777eadb7538a00e4777ead6086c400e4777ead08ea3f00e4777eacb07c1100e4777eac573a4b00e4777eabfd22fb00e4777eaba2342a00e4777eab466bdb00e4777eaae9c80f00e4777eaa8c46c000e4777eaa2de5e400e4777ea9cea36d00e4777ea96e7d4800e4777ea90d715c00e4777ea8ab7d8d00e4777ea8489fb900e4777ea7e4d5b900e4777ea7801d6100e4777ea71a748100e4777ea6b3d8e300e4777ea64c484c00e4777ea5e3c07b00e4777ea57a3f2c00e4777ea50fc21400e4777ea4a446e300e4777ea437cb4400e4777ea3ca4cdc00e4777ea35bc94c00e4777ea2ec3e2d00e4777ea27ba91500e4777ea20a079300e4777ea197573100e4777ea123957300e4777ea0aebfd700e4777ea038d3d600e4777e9fc1cee200e4777e9f49ae6900e4777e9ed06fd100e4777e9e56107a00e4777e9dda8dc000e4777e9d5de4f700e4777e9ce0136e00e4777e9c61166e00e4777e9be0eb3800e4777e9b5f8f0800e4777e9adcff1300e4777e9a59388900e4777e99d4389100e4777e994dfc4e00e4777e98c680db00e4777e983dc34c00e4777e97b3c0b000e4777e9728760d00e4777e969be06400e4777e960dfcae00e4777e957ec7de00e4777e94ee3edf00e4777e945c5e9500e4777e93c923de00e4777e93348b8f00e4777e929e927700e4777e9207355d00e4777e916e710200e4777e90d4421d00e4777e9038a56000e4777e8f9b977400e4777e8efd14fa00e4777e8e5d1a8d00e4777e8dbba4be00e4777e8d18b01800e4777e8c74391d00e4777e8bce3c4700e4777e8b26b60800e4777e8a7da2cb00e4777e89d2fef100e4777e8926c6d400e4777e8878f6c500e4777e87c98b0c00e4777e87187fea00e4777e8665d19600e4777e85b17c3f00e4777e84fb7c0b00e4777e8443cd1700e4777e838a6b7800e4777e82cf533a00e4777e8212805e00e4777e8153eede00e4777e80939aaa00e4777e7fd17fa900e4777e7f0d99b800e4777e7e47e4aa00e4777e7d805c4a00e4777e7cb6fc5900e4777e7bebc08e00e4777e7b1ea49600e4777e7a4fa41400e4777e797ebaa200e4777e78abe3cf00e4777e77d71b1f00e4777e77005c0e00e4777e7627a20c00e4777e754ce88000e4777e74702ac500e4777e7391642c00e4777e72b08ffb00e4777e71cda96e00e4777e70e8abb600e4777e700191f800e4777e6f18574f00e4777e6e2cf6ca00e4777e6d3f6b6d00e4777e6c4fb03100e4777e6b5dc00400e4777e6a6995c700e4777e69732c5100e4777e687a7e6b00e4777e677f86d400e4777e6682403f00e4777e6582a55200e4777e6480b0a700e4777e637c5ccd00e4777e6275a44400e4777e616c818200e4777e6060eeef00e4777e5f52e6e700e4777e5e4263b900e4777e5d2f5fa700e4777e5c19d4e500e4777e5b01bd9b00e4777e59e713e400e4777e58c9d1cc00e4777e57a9f15300e4777e56876c6b00e4777e55623cf700e4777e543a5cce00e4777e530fc5b800e4777e51e2716f00e4777e50b2599f00e4777e4f7f77e600e4777e4e49c5d200e4777e4d113ce400e4777e4bd5d68d00e4777e4a978c3000e4777e4956572000e4777e481230a300e4777e46cb11ed00e4777e4580f42400e4777e4433d05f00e4777e42e39fa500e4777e41905aec00e4777e4039fb1b00e4777e3ee0790a00e4777e3d83cd7f00e4777e3c23f13000e4777e3ac0dcc300e4777e395a88cd00e4777e37f0edd300e4777e3684044800e4777e3513c48e00e4777e33a026f700e4777e322923c200e4777e30aeb31e00e4777e2f30cd2700e4777e2daf69e800e4777e2c2a815900e4777e2aa20b6200e4777e2915ffd600e4777e2786567800e4777e25f306f700e4777e245c08ef00e4777e22c153ea00e4777e2122df5e00e4777e1f80a2ae00e4777e1dda952a00e4777e1c30ae0e00e4777e1a82e48300e4777e18d12f9d00e4777e171b865c00e4777e1561dfad00e4777e13a4326600e4777e11e2754b00e4777e101c9f0a00e4777e0e52a63c00e4777e0c84816500e4777e0ab226f400e4777e08db8d4100e4777e0700aa9000e4777e0521750f00e4777e033de2d400e4777e0155e9e100e4777dff69802000e4777dfd789b6500e4777dfb83316d00e4777df98937de00e4777df78aa44600e4777df5876c1c00e4777df37f84c000e4777df172e37a00e4777def617d7900e4777ded4b47d500e4777deb30378c00e4777de910418400e4777de6eb5a8a00e4777de4c1775300e4777de2928c7800e4777de05e8e7b00e4777dde2571c400e4777ddbe72a9f00e4777dd9a3ad4000e4777dd75aedbf00e4777dd50ce01a00e4777dd2b9783400e4777dd060a9d600e4777dce0268ab00e4777dcb9ea84500e4777dc9355c1800e4777dc6c6777e00e4777dc451edb300e4777dc1d7b1d700e4777dbf57b6ee00e4777dbcd1efde00e4777dba464f6f00e4777db7b4c84e00e4777db51d4d0700e4777db27fd00b00e4777dafdc43aa00e4777dad329a1700e4777daa82c56600e4777da7ccb78c00e4777da510625e00e4777da24db79200e4777d9f84a8bd00e4777d9cb5275500e4777d99df24af00e4777d9702920000e4777d941f605b00e4777d913580b300e4777d8e44e3d800e4777d8b4d7a7800e4777d884f352100e4777d854a043c00e4777d823dd81100e4777d7f2aa0c400e4777d7c104e5600e4777d78eed0a500e4777d75c6176a00e4777d7296123b00e4777d6f5eb08800e4777d6c1fe19e00e4777d68d994a300e4777d658bb89800e4777d62363c5900e4777d5ed90e9b00e4777d5b741ded00e4777d580758b700e4777d5492ad3a00e4777d5116099000e4777d4d915bab00e4777d4a04915400e4777d466f982d00e4777d42d25dae00e4777d3f2ccf2600e4777d3b7ed9bc00e4777d37c86a6b00e4777d34096e0600e4777d3041d13400e4777d2c71807100e4777d2898680e00e4777d24b6743100e4777d20cb90d300e4777d1cd7a9c200e4777d18daaa9e00e4777d14d47eda00e4777d10c511bc00e4777d0cac4e5c00e4777d088a1fa300e4777d045e704c00e4777d00292ae300e4777cfbea39c500e4777cf7a1871d00e4777cf34efce800e4777ceef284f200e4777cea8c08d500e4777ce61b71fa00e4777ce1a0a99800e4777cdd1b98b300e4777cd88c281d00e4777cd3f2407500e4777ccf4dca2600e4777cca9ead6700e4777cc5e4d23a00e4777cc120206d00e4777cbc507f9800e4777cb775d71d00e4777cb2900e2800e4777cad9f0bae00e4777ca8a2b66e00e4777ca39af4ed00e4777c9e87ad7900e4777c9968c62800e4777c943e24d700e4777c8f07af2800e4777c89c54a8400e4777c8476dc1900e4777c7f1c48da00e4777c79b5757f00e4777c7442468300e4777c6ec2a02500e4777c6936666700e4777c639d7d0e00e4777c5df7c79f00e4777c5845296200e4777c5285856000e4777c4cb8be6100e4777c46deb6ee00e4777c40f7514f00e4777c3b026f8b00e4777c34fff36600e4777c2eefbe6300e4777c28d1b1c000e4777c22a5ae7a00e4777c1c6b954900e4777c162346a000e4777c0fcca2ac00e4777c0967895600e4777c02f3da4000e4777bfc7174c400e4777bf5e037f600e4777bef4002a000e4777be890b34500e4777be1d2281e00e4777bdb043f1a00e4777bd426d5dd00e4777bcd39c9c000e4777bc63cf7d000e4777bbf303cce00e4777bb813752d00e4777bb0e67d1400e4777ba9a9305900e4777ba25b6a8500e4777b9afd06d000e4777b938de02200e4777b8c0dd11200e4777b847cb3e600e4777b7cda629000e4777b7526b6af00e4777b6d61898f00e4777b658ab42800e4777b5da20f1b00e4777b55a772b500e4777b4d9ab6eb00e4777b457bb35a00e4777b3d4a3f4900e4777b350631a500e4777b2caf610100e4777b2445a39500e4777b1bc8cf4000e4777b1338b98400e4777b0a95378700e4777b01de1e1000e4777af913418a00e4777af03475ff00e4777ae7418f1b00e4777ade3a602800e4777ad51ebc1000e4777acbee755a00e4777ac2a95e2a00e4777ab94f484100e4777aafe004fa00e4777aa65b654c00e4777a9cc139c700e4777a9311529300e4777a894b7f7200e4777a7f6f8fbc00e4777a757d525f00e4777a6b7495df00e4777a6155285400e4777a571ed76a00e4777a4cd1705f00e4777a426cc00400e4777a37f092ba00e4777a2d5cb47200e4777a22b0f0ad00e4777a17ed127900e4777a0d10e47100e4777a021c30bd00e47779f70ec11000e47779ebe85ea800e47779e0a8d24b00e47779d54fe44800e47779c9dd5c7500e47779be51022f00e47779b2aa9c5800e47779a6e9f15600e477799b0ec71300e477798f18e2fb00e47779830809fb00e4777976dc008000e477796a948a7700e477795e316b4a00e4777951b265e100e4777945173c9f00e47779385fb16200e477792b8b858300e477791e9a79d200e47779118c4e9700e477790460c39100e47778f71797f300e47778e9b08a6600e47778dc2b590400e47778ce87c15a00e47778c0c5806500e47778b2e4529200e47778a4e3f3bc00e4777896c41f2b00e4777888848f9200e477787a24ff1100e477786ba5272f00e477785d04c0dc00e477784e43847000e477783f6129a700e47778305d67a200e477782137f4e500e4777811f0875700e477780286d43e00e47777f2fa904000e47777e34b6f6000e47777d37924ff00e47777c38363d900e47777b369de0200e47777a32c44e900e4777792ca495300e4777782439b5b00e477777197ea7100e4777760c6e55600e477774fd03a1f00e477773eb3963000e477772d70a63b00e477771c07164000e477770a76918b00e47776f8bec2b200e47776e6df539500e47776d4d7ed5900e47776c2a8386b00e47776b04fdc7b00e477769dce807c00e477768b23caa300e47776784f606400e477766550e67100e47776522800b900e477763ed4526700e477762b557ddd00e4777617ab24b600e4777603d4e7c300e47775efd2670900e47775dba341c100e47775c747165400e47775b2bd825b00e477759e06229d00e477758920930c00e47775740c6ec500e477755ec9500e00e477754956d05300e4777533b4882600e477751de20f3b00e4777507defc6900e47774f1aae5a600e47774db45600500e47774c4adffb600e47774ade4580400e4777496e7fb5100e477747fb87b1600e47774685567e000e4777450be515000e4777438f2c61700e4777420f253f400e4777408bc87b400e47773f050ed2e00e47773d7af0f4300e47773bed677db00e47773a5c6afe100e477738c7f3f4500e4777372ffacf600e4777359477ee400e477733f5639f900e47773252b621c00e477730ac67a2c00e47772f02703fd00e47772d54c805900e47772ba366efa00e477729ee44e8c00e4777283559ca800e477726789d5d200e477724b80757700e477722f38f5ec00e4777212b2d06b00e47771f5ed7d1000e47771d8e872d600e47771bba3279800e477719e1d100b00e4777180559fbe00e47771624c491600e4777144007d4d00e477712571ac6f00e47771069f455800e47770e788b5b100e47770c82d69ed00e47770a88ccd4800e4777088a649c400e477706879482500e4777048052ff100e477702749676b00e477700645539200e4776fe4f8581e00e4776fc361d77d00e4776fa18132d100e4776f7f55c9ee00e4776f5cdefb5400e4776f3a1c243100e4776f170ca05a00e4776ef3afca4c00e4776ed004fb2600e4776eac0b8aa900e4776e87c2cf3200e4776e632a1dba00e4776e3e40c9d300e4776e190625a300e4776df37981e300e4776dcd9a2ddb00e4776da767776000e4776d80e0aad100e4776d5a05131300e4776d32d3f98e00e4776d0b4ca62b00e4776ce36e5f5200e4776cbb3869e300e4776c92aa093700e4776c69c27f1b00e4776c40810bcc00e4776c16e4edf600e4776beced62b000e4776bc299a57700e4776b97e8f02d00e4776b6cda7b1600e4776b416d7cd200e4776b15a12a5c00e4776ae974b70600e4776abce7547600e4776a8ff832a200e4776a62a67fcd00e4776a34f1688300e4776a06d8179600e47769d859b61a00e47769a9756b6200e477697a2a5cfd00e477694a77aeb100e477691a5c827800e47768e9d7f87e00e47768b8e92f1900e47768878f42cb00e4776855c94e3900e4776823966a2c00e47767f0f5ad8800e47767bde62d4e00e477678a66fc9300e4776756772c7f00e477672215cc4800e47766ed41e93000e47766b7fa8e7e00e47766823ec57d00e477664c0d957500e47766156603a900e47765de47135300e47765a6afc59f00e477656e9f19a600e4776536140c6d00e47764fd0d98de00e47764c38ab7c400e47764898a5fc800e477644f0b856b00e47764140d1b0400e47763d88e10b900e477639c8d547d00e477636009d20a00e47763230272dc00e47762e5761e2f00e47762a763b8f800e4776268ca25e200e4776229a8454800e47761e9fcf53200e47761a9c7114e00e47761690572ee00e4776127b6f10200e47760e5da601300e47760a36e923e00e477606072572f00e477601ce47c1e00e4775fd8c3cbc800e4775f940f0e6a00e4775f4ec509be00e4775f08e480f500e4775ec26c34b000e4775e7b5ae2fd00e4775e33af475100e4775deb681a8400e4775da28412cb00e4775d5901e3b100e4775d0ee03e1500e4775cc41dd02200e4775c78b9454b00e4775c2cb1464500e4775be004790100e4775b92b180a700e4775b44b6fd9100e4775af6138d4600e4775aa6c5ca7100e4775a56cc4cde00e4775a0625a97500e47759b4d0723300e4775962cb362300e477591014815a00e47758bcaadcf000e47758688ccefb00e4775813b8da8800e47757be2d7f9600e4775767e93b0f00e4775710ea86c200e47756b92fd95c00e4775660b7a66500e4775607805e3600e47755ad886df500e4775552ce3f8d00e47754f75039a800e477549b0cbfa900e477543e0231a700e47753e02eec6200e477538191494200e4775322279e4b00e47752c1f03e1a00e4775260e977dd00e47751ff11974c00e477519c66e4a200e4775138e7a49600e47750d492185600e477506f647d7c00e47750095d0e0b00e4774fa27a006500e4774f3ab9874600e4774ed219d1bb00e4774e68990b1b00e4774dfe355b0000e4774d92ece54000e4774d26bdc9e500e4774cb9a6252600e4774c4ba40f5e00e4774bdcb59d0600e4774b6cd8deac00e4774afc0be0ec00e4774a8a4cac6900e4774a179945c300e47749a3efad9100e477492f4de05800e47748b9b1d68300e477484319845a00e47747cb82d9fd00e4774752ebc35900e47746d952281f00e477465eb3ebbe00e47745e30eed5900e47745666107c000e47744e8a8116600e4774469e1dc5800e47743ea0c363700e477436924e82b00e47742e729b6de00e477426418627200e47741dfeea67700e477415aaa39e300e47740d448cf0800e477404cc8138d00e4773fc425b06200e4773f3a5f49b800e4773eaf727ef900e4773e235ceabb00e4773d961c22ba00e4773d07adb7cd00e4773c780f35dd00e4773be73e23d900e4773b553803b000e4773ac1fa524400e4773a2d82876100e4773997ce15b400e4773900da6ac000e4773868a4eed300e47737cf2b04fe00e47737346a0b0800e47736985f596700e47735fb08433200e477355c62161800e47734bc6a1a5700e477341b1d92ae00e477337879bc5500e47732d47bcef200e477322f20fc8b00e477318866717f00e47730e049547900e4773036c6c66400e4772f8bdbe26200e4772edf85bdbf00e4772e31c167e500e4772d828bea5300e4772cd1e2489000e4772c1fc1801e00e4772b6c26887000e4772ab70e52df00e4772a0075ca9b00e477294859d4a200e477288eb74fb300e47727d38b144000e4772716d1f46500e477265888bbd900e4772598ac2fe300e47724d7390f4c00e47724142c125400e477234f81eaa500e477228937434600e47721c148c08d00e47720f7b3001400e477202c7298a900e4771f5f841a4500e4771e90e40dfb00e4771dc08ef5ed00e4771cee814d3d00e4771c1ab7880000e4771b452e133100e4771a6de154a100e4771994cdaaed00e47718b9ef6d6d00e47717dd42ec2600e47716fec46fbd00e477161e70396900e477153c4282e400e4771458377e5d00e47713724b566700e477128a7a2dee00e47711a0c0202700e47710b519408000e4770fc7819a9100e4770ed7f5320f00e4770de67002bc00e4770cf2ee005500e4770bfd6b168600e4770b05e328da00e4770a0c5212aa00e4770910b3a70e00e477081303b0cc00e47707133df24b00e47706115e258000e477050d5ffbdf00e47704073f1e4b00e47702fef72d0500e47701f483bf9b00e47700e7e064d800e476ffd908a2b400e476fec7f7f64200e476fdb4a9d3a000e476fc9f19a5e400e476fb8742cf0d00e476fa6d20a7f000e476f950ae802700e476f831e79e0000e476f710c73e6b00e476f5ed4894e800e476f4c766cb7400e476f39f1d027900e476f2746650bb00e476f1473dc34300e476f0179e5d5200e476eee583184800e476edb0e6e39700e476ec79c4a4ac00e476eb401736df00e476ea03d96b5d00e476e8c506091600e476e78397ccab00e476e63f89685900e476e4f8d583e400e476e3af76bc8700e476e26367a4dc00e476e114a2c4ca00e476dfc322997100e476de6ee1951400e476dd17da1f0600e476dbbe06939500e476da616143f500e476d901e4762c00e476d79f8a64fa00e476d63a4d3fc600e476d4d2272a8a00e476d367123dbb00e476d1f908863400e476d08804052000e476cf13feafe500e476cd9cf2700c00e476cc22d9232d00e476caa5ac9ad700e476c925669c7a00e476c7a200e15000e476c61b75164600e476c491bcdbe500e476c304d1c63b00e476c174ad5cc300e476bfe1491a4e00e476be4a9e6ceb00e476bcb0a6b5d000e476bb135b494100e476b972b56e7700e476b7ceae5f8900e476b6273f495400e476b47c614b6000e476b2ce0d77ca00e476b11c3cd32700e476af66e8546f00e476adae08e4e200e476abf1975fec00e476aa318c930f00e476a86de13dc700e476a6a68e117100e476a4db8bb12f00e476a30cd2b1ce00e476a13a5b99ad00e4769f641ee0a100e4769d8a14efda00e4769bac3621c700e47699ca7ac1fb00e47697e4db0d1400e47695fb4f309a00e476940dcf4ae900e476921c536b0f00e4769026d390b500e4768e2d47abfe00e4768c2fa79d6d00e4768a2deb35c700e47688280a35f700e476861dfc4eee00e476840fb9218900e47681fd383e7100e4767fe67125fd00e4767dcb5b481400e4767babee041000e476798820a89e00e476775fea739f00e476753342920b00e4767302201fcf00e47670cc7a27b000e4766e9247a32a00e4766c537f7a5100e4766a101883af00e47667c809842700e476657b492ed200e4766329ce24df00e47660d38ef57100e4765e78821d8000e4765c189e07b600e47659b3d90c4d00e476574a2970ef00e47654db85689300e4765267e3135900e4764fef387e6a00e4764d717ba3d400e4764aeea26a6700e4764866a2a59100e47645d972153d00e47643470665ab00e47640af552f5100e4763e1253f6b200e4763b6ff82c3d00e47638c8372c2700e476361b063e4600e47633685a95eb00e47630b02951be00e4762df2677b9600e4762b2f0a085600e476286605d7c500e47625974fb46700e47622c2dc535600e4761fe8a0541e00e4761d0890409100e4761a22a08ca300e4761736c5964100e4761444f3a52800e476114d1eeabe00e4760e4f3b81e800e4760b4b3d6ee200e4760841189f1500e4760530c0e8ef00e476021a2a0bb600e475fefd47af6200e475fbda0d646f00e475f8b06ea3b400e475f5805ece3800e475f249d12d0800e475ef0cb8f10800e475ebc90932ca00e475e87eb4f26100e475e52daf173400e475e1d5ea6fd200e475de7759b1c600e475db11ef796600e475d7a59e49a900e475d432588bf800e475d0b8108fff00e475cd36b88b7e00e475c9ae429a1b00e475c61ea0bd3200e475c287c4dba700e475bee9a0c1b500e475bb442620bc00e475b797468f1400e475b3e2f387d900e475b0271e6abc00e475ac63b87bd000e475a898b2e35800e475a4c5fead9500e475a0eb8cca9500e4759d094e0dfe00e475991f332edc00e475952d2cc76b00e47591332b54e700e4758d311f375400e4758926f8b14b00e4758514a7e7c500e47580fa1ce1e500e4757cd74788c300e47578ac17a73500e47574787ce99800e475703c66dd9b00e4756bf7c4f20600e47567aa86768200e47563549a9b6400e4755ef5f0717100e4755a8e76e9a700e475561e1cd50300e47551a4d0e44900e4754d2281a7c800e47548971d8f2000e475440292e90a00e4753f64cfe31800e4753abdc2897e00e475360d58c6d200e47531538063d300e4752c9027072b00e47527c33a353100e47522eca74fac00e4751e0c5b959500e47519224422d800e475142e4df01500e4750f3065d26300e4750a28787b0c00e475051672775000e474fffa40302400e474fad3cde9ef00e474f5a307c44b00e474f067d9b9c100e474eb222f9f8700e474e5d1f5253e00e474e07715d4ae00e474db117d118100e474d5a116190100e474d025cc01d200e474ca9f89bbac00e474c50e3a0f1700e474bf71c79d2400e474b9ca1cdf2500e474b41724266800e474ae58c79bef00e474a88ef1402500e474a2b98aea9a00e4749cd87e49b700e47496ebb4e27400e47490f318100f00e4748aee9103c100e47484de08c47300e4747ec1682e7300e474789897f32500e47472638098ba00e4746c220a79df00e47465d41dc57400e4745f79a27e3800e4745912807a7e00e474529e9f63dd00e4744c1de6b6df00e47445903dc2b100e4743ef58ba8d300e474384db75cc300e4743198a7a3af00e4742ad643142000e47424067015a700e4741d2914e08800e474163e177d6800e4740f455dc4f600e474083ecd5f9600e474012a4bc50b00e473fa07be3c1f00e473f2d709da4c00e473eb9813836500e473e44abfe93d00e473dceef38b4c00e473d58492b65700e473ce0b81841600e473c683a3dad500e473beecdd6d1d00e473b74711b95600e473af9224096700e473a7cdf7725d00e4739ffa6ed40900e47398176cd8a400e4739024d3f46b00e473882286654400e473801066325800e47377ee552bb600e4736fbc34e9ed00e4736779e6cdaa00e4735f274bff5400e47356c4456eaa00e4734e50b3d25b00e47345cc77a7a100e4733d377131dc00e4733491807a2a00e4732bda854f0200e47323125f43c800e4731a38edb06a00e473114e0fb0f200e4730851a4252000e472ff4389affd00e472f6239eb77200e472ecf1c163dd00e472e3adcf9fa300e472da57a716c500e472d0ef25367200e472c774272c9a00e472bde689e77f00e472b4462a154600e472aa92e4238800e472a0cc943ee000e47296f316527c00e4728d064607aa00e4728305fec56700e47278f21bafeb00e4726eca77a83700e472648eed4ba000e4725a3f56f35900e4724fdb8eb3ff00e47245636e5d2400e4723ad6cf78d600e47230358b4b2800e472257f7ad1bc00e4721ab476c34700e4720fd4578f1a00e47204def55ca700e471f9d4280b0600e471eeb3c7307a00e471e37daa19f500e471d831a7ca9a00e471cccf96fb4000e471c1574e19f400e471b5c8a3497a00e471aa236c60cc00e4719e677eea9c00e4719294b024d100e47186aad5000500e4717aa9c21f0300e4716e914bd64400e4716261462b6a00e471561984d4bc00e47149b9db389f00e4713d421c6d1200e47130b21b372400e4712409aa0a6f00e47117489b088d00e4710a6ec0009000e470fd7bea6e7700e470f06feb7aa500e470e34a93f95200e470d60bb46a0100e470c8b31cf6f200e470bb409d749300e470adb40560f200e470a00d23e32e00e470924bc7cae500e470846fbf8fa300e4707678d9505100e4706866e2d29f00e4705a39a9827400e4704bf0fa715600e4703d8ca255d700e4702f0c6d8afe00e4702070280fae00e47011b79d861000e47002e29932fa00e46ff3f0e5fd5300e46fe4e24e6d7c00e46fd5b69cacb100e46fc66d9a846d00e46fb707115dd000e46fa782ca40fd00e46f97e08dd47c00e46f8820245c9b00e46f784155bacb00e46f6843e96d0200e46f5827a68d1400e46f47ec53d01100e46f3791b785a100e46f271797975e00e46f167db9882e00e46f05c3e2739a00e46ef4e9d70d2700e46ee3ef5b9fad00e46ed2d4340cab00e46ec19823cb9d00e46eb03aede94f00e46e9ebc55073200e46e8d1c1b5aab00e46e7b5a02ac6400e46e6975cc579e00e46e576f39497d00e46e45460a005900e46e32f9fe8b0700e46e208ad6882800e46e0df851257200e46dfb422d1ef900e46de86828be7b00e46dd56a01daa300e46dc24775d65300e46daf00419fe800e46d9b9421b07e00e46d8802d20b3400e46d744c0e3c6f00e46d606f91591a00e46d4c6d15fde600e46d3844564e8900e46d23f50bf4fe00e46d0f7ef020be00e46cfae1bb85fe00e46ce61d265cea00e46cd130e860dc00e46cbc1cb8cf9700e46ca6e04e687c00e46c917b5f6bc100e46c7beda199a400e46c6636ca31a200e46c50568df1a500e46c3a4ca1153a00e46c2418b754bd00e46c0dba83e48a00e46bf731b9742b00e46be07e0a2d8200e46bc99f27b3f600e46bb294c3239d00e46b9b5e8d106400e46b83fc35853800e46b6c6d6c032a00e46b54b1df809600e46b3cc93e684600e46b24b336989300e46b0c6f75628900e46af3fda7890400e46adb5d793fd100e46ac28e962ac900e46aa990a95cf000e46a90635d578d00e46a77065c094400e46a5d794ecd2e00e46a43bbde69f000e46a29cdb310d000e46a0fae745cc800e469f55dc9519c00e469dadb585ae600e469c026c74b2a00e469a53fbb5ae200e4698a25d9278d00e4696ed8c4b2b700e469535821610800e46937a391f94900e4691bbab8a36d00e468ff9d36e79500e468e34aadad1700e468c6c2bd397f00e468aa05052f9000e4688d11248e4600e4686fe6b9afd400e468528562489e00e46834ecbb663800e468171c616e5e00e467f913f01ded00e467dad30287d900e467bc5933142400e4679da61b7ed000e4677eb954d6d200e4675f92777d0200e46740311b230900e4672094d6ca5100e46700bd40c2ee00e466e0a9eeaa8b00e466c05a756b4f00e4669fce693ac700e4667f055d98c900e4665dfee54e5800e4663cba926c8600e4661b37f64b5500e465f976a1889400e465d7762406be00e465b5360cebd100e46592b5eaa02b00e4656ff54acd6100e4654cf3ba5d1200e46529b0c577bf00e465062bf7839b00e464e264db235b00e464be5afa350600e4649a0dddd0c200e464757d0e479e00e46450a813225b00e4642b8e73203400e464062fb435a500e463e08b5b8b2c00e463baa0ed7c0c00e463946fed950e00e4636df7de933c00e46347384262a000e46320309a1cfc00e462f8e066088500e462d14725969600e462a96457626600e4628137792fba00e46258c007e99600e4622ffd7fa0ea00e46206ef5b8b3e00e461dd9516015e00e461b3ee287e0200e46189fa0b9c7200e4615fb837172c00e461352821c68600e4610a49419f4d00e460df1b0bb16300e460b39cf4265c00e46087ce6e401400e4605baeec574b00e4602f3ddfda3700e460027ab94b1700e45fd564e83ec700e45fa7fbdb5b4a00e45f7a3f00565900e45f4c2dc3f3ee00e45f1dc79204ca00e45eef0bd564fb00e45ebff9f7fa6000e45e909162b32a00e45e60d17d845900e45e30b9af683c00e45e00495e5ce600e45dcf7fef62ab00e45d9e5cc67a9100e45d6cdf46a4c600e45d3b06d1df0d00e45d08d2c9233100e45cd6428c656b00e45ca3557a92d000e45c700af18fb500e45c3c624e361400e45c085aec53ed00e45bd3f426a9a700e45b9f2d56e86a00e45b6a05d5b07b00e45b347cfa8f9300e45afe921bff3300e45ac8448f62f900e45a9193a906ed00e45a5a7ebc1dce00e45a23051abf5d00e459eb2615e6a700e459b2e0fd704500e4597a352018a400e4594121cb7a3f00e45907a64c0be000e458cdc1ed1ed800e4589373f8dd3700e45858bbb847ff00e4581d9873355700e457e209704eb900e457a60df50f1f00e45769a545c12b00e4572ccea57d4c00e456ef895627e300e456b1d4986f6200e45673afabca6a00e4563519ce75e500e455f6123d731d00e455b6983485d000e45576aaee324100e4553649a3bb4600e454f5738d205500e454b427e11b8900e4547265d51fa800e454302c9d562400e453ed7b6c9d1b00e453aa5174855000e45366ade5502500e453228feded8e00e452ddf6bbfa0300e45298e17bbc6e00e452534f58241600e4520d3f7ac68800e451c6b10bdd7800e4517fa33244a400e45138151377b100e450f005d3900500e450a77495429c00e4505e6079dddd00e45014c8a1476800e44fcaac29f9e400e44f800a3102c400e44f34e1d2000e00e44ee932271e1e00e44e9cfa49155f00e44e50394f280800e44e02ee4f1fd300e44db5185d4bad00e44d66b68c7d6600e44d17c7ee075c00e44cc84b91ba2300e44c784085e22800e44c27a5d7454f00e44bd67a91209100e44b84bdbd259300e44b326e63783a00e44adf8b8aac3a00e44a8c1437c2a300e44a38076e276900e449e3642faee800e4498e297c936300e449385653728100e448e1e9b14ac400e4488ae29178fd00e448333fedb5b900e447db00be12b000e4478223f8f82900e44728a893225e00e446ce8d7f9ed800e44673d1afc9cd00e4461874134b7200e445bc7398154e00e4455fcf2a5f8600e4450285b4a62500e444a4961fa66100e44445ff525bd900e443e6c031fdd000e44386d7a1fc6300e443264483fdbc00e442c505b7db3e00e442631a1b9eaa00e44200808b7f4800e4419d37e1df0000e441393ef7477800e440d494a2672800e4406f37b80e6800e44009270b2c7d00e43fa2616ccc9f00e43f3ae5ac12fb00e43ed2b29639ad00e43e69c6f68dba00e43e0021966bff00e43d95c13d3e2100e43d2aa4b0777200e43cbecab391d600e43c5232080a9f00e43be4d96d5f6400e43b76bfa10ad700e43b07e35e818f00e43a98435f2ed100e43a27de5a715300e439b6b30597f900e43944c013de8c00e438d204366a6b00e4385e7e1c473a00e437ea2c72647d00e437750de3933700e436ff2118838100e4368864b7c22000e43610d765b61800e4359877c49e3d00e4351f44748ebe00e434a53c136eaf00e4342a5d3cf59200e433aea68aa8d800e433321693d96200e432b4abeda0ff00e43236652adfe700e431b740dc3a3100e431373d90154900e430b659d2955e00e43034942d9ad100e42fb1eb28bfa000e42f2e5d4954ce00e42ea9e9125fc500e42e248d0497b700e42d9e479e62fe00e42d17175bd47200e42c8efab6a8c400e42c05f02643cf00e42b7bf61fade800e42af10b15912d00e42a652d7836cc00e429d85bb5844a00e4294a9438f8c500e428bbd56baa3400e4282c1db442a300e4279b6b76fd6800e42709bd15a45c00e4267710ef8d0800e425e3656195d600e4254eb8c6233800e424b909751cd100e4242255c3ea9500e4238a9c0571ea00e422f1da8a12c300e422580f9fa4b800e421bd3991741a00e4212156a83f0200e42084652a325f00e41fe6635ae6ff00e41f474f7b5e9300e41ea727ca00b200e41e05ea8297d500e41d6395de4e5000e41cc02813ab4a00e41c1b9f568fac00e41b75f9d8331100e41acf35c720af00e41a27514f343e00e4197e4a9996d900e418d41fccbbdc00e41828cf0c5dbe00e4177c56797ae900e416ceb432528800e4161fe652615800e4156feaf25e6f00e414bec028380500e4140c6407103200e41358d49f39ac00e412a40ffe348100e411ee142eaaca00e41136df386d5d00e4107e6f20707700e40fc4c1e8c86500e40f09d590a62800e40e4da814541300e40d90376d326600e40cd18191b3e400e40c1184755a6400e40b503e08b35f00e40a8dac39547a00e409c9ccf1d80700e409049e19d98800e4083e1d95f22900e407764947b53400e406ad1f0dac8700e405e29cc354fd00e40516c0411ada00e40449875c562c00e4037aefe7472c00e402aaf7b1129600e401d99c85be0100e40106dc2e2c2d00e40032b470195100e3ff5d230e175f00e3fe8625c78a4800e3fdadba58a43800e3fcd3de7a61ce00e3fbf88fe2865000e3fb1bcc4397d700e3fa3d914cdb7900e3f95ddcaa516b00e3f87cac04b12200e3f799fd01656a00e3f6b5cd42887c00e3f5d01a66e00c00e3f4e8e209d95200e3f40021c3851000e3f315d728938e00e3f229ffca509800e3f13c99369f6f00e3f04da0f7f6b800e3ef5d14955c6700e3ee6af19261a200e3ed77356f1e9f00e3ec81dda82e7c00e3eb8ae7b6ab1500e3ea92511028cf00e3e9981726b26000e3e89c3768c49300e3e79eaf414a0300e3e69f7c1796d200e3e59e9b4f645a00e3e49c0a48ccd700e3e397c660470e00e3e291cceea1eb00e3e18a1b49001b00e3e080aec0d39f00e3df7584a3d95800e3de689a3c149100e3dd59eccfca7d00e3dc4979a17db500e3db373defe9aa00e3da2336f5fe1500e3d90d61eada6100e3d7f5bc01c90900e3d6dc426a3af700e3d5c0f24fc2d800e3d4a3c8da106b00e3d384c32cebcb00e3d263de6830ae00e3d14117a7c9a300e3d01c6c03ab4600e3cef5d88fcf6d00e3cdcd5a5c305200e3cca2ee74c3b300e3cb7691e175ea00e3ca4841a6250300e3c917fac29bc900e3c7e5ba328cc800e3c6b17ced8d5000e3c57b3fe7106900e3c443000e61c700e3c308ba4ea0b100e3c1cc6b8ebae600e3c08e10b1677700e3bf4da695219b00e3be0b2a14237e00e3bcc69804610400e3bb7fed37828a00e3ba37267adf9c00e3b8ec409779a400e3b79f3851f69200e3b6500a6a9b8000e3b4feb39d474600e3b3ab30a16d1000e3b2557e2a0ee500e3b0fd98e5b82a00e3afa37d7e781d00e3ae472899dc4600e3ace896d8eae200e3ab87c4d81d4900e3aa24af2f5a4300e3a8bf5271f06000e3a757ab2e904000e3a5edb5ef46d600e3a4816f3977a200e3a312d38dd6e400e3a1a1df6863c600e3a02e8f40627c00e39eb8df88565f00e39d40ccadfbfd00e39bc6531a432000e39a496f3148d000e398ca1d52514700e3974859d7c1e200e395c421171b0600e3943d6f60f1fb00e392b44100eac200e39128923db1de00e38f9a5f58f61900e38e09a48f623b00e38c765e1896b900e38ae08827235e00e389481ee880e700e387ad1e850a9900e3860f831ff7ca00e3846f48d7556300e382cc6bc3ff5800e38126e7f99a1900e37f7eb9868bf400e37dd3dc73f67100e37c264cc5afa500e37a76067a3b7700e378c3058ac4e200e3770d45eb172500e37554c38996f000e373997a4f3b8300e371db661f87c300e3701a82d8834700e36e56cc52b35800e36c903e6113eb00e36ac6d4d1108900e368fa8b6a7d3700e3672b5def8f4900e36559481cd63000e3638445a9343f00e361ac5245d75f00e35fd1699e31be00e35df38757f27100e35c12a712fe0900e35a2ec469672200e35847daef66df00e3565de633556400e35470e1bda23e00e35280c910ccc200e3508d97a95c6000e34e9748fdd8ea00e34c9dd87ec2d400e34aa141968b6000e348a17fa98cc400e3469e8e16024400e344986834003f00e3428f09556c2d00e340826cc5f49800e33e728dcb090000e33c5f67a3d1bb00e33a48f58927c400e3382f32ad8c7c00e336121a3d216400e333f1a75d9fc500e331cdd52e505000e32fa69ec802ac00e32d7bff3d04fb00e32b4df1991b5100e3291c70e1771e00e326e77814ae8900e324af022ab3c100e322730a14cc3e00e320338abd87f400e31df07f08b87d00e31ba9e1d3682f00e3195fadf3d12a00e31711de39545300e314c06d6c704600e3126b564eb83600e31012939acabf00e30db6200448af00e30b55f637cbb800e308f210dadd1c00e3068a6a8bec4500e3041efde2454f00e301afc56e078500e2ff3cbbb81bcf00e2fcc5db422b0f00e2fa4b1e86947100e2f7cc7ff863a900e2f549fa03472500e2f2c3870b862f00e2f039216df6fc00e2edaac37ff4ae00e2eb18678f554800e2e88207e25f8f00e2e5e79eb7c0da00e2e349264682d700e2e0a698be013a00e2ddfff045df5f00e2db5526fdfdda00e2d8a636fe6ff800e2d5f31a57712e00e2d33bcb115a7500e2d080432c979a00e2cdc07ca19c7900e2cafc7160da2600e2c8341b52b40a00e2c567745774e700e2c296764743d100e2bfc11af2191000e2bce75c1fb2f300e2ba09338f8a9100e2b7269af8c87600e2b43f8c0a393f00e2b154006a422300e2ae63f1b6d56a00e2ab6f598566d000e2a8763162dfd600e2a57872d3940000e2a276175334fd00e29f6f1854c6c200e29c636f42938b00e29953157e1fcb00e2963e04601e0800e29324353862a400e29005a14dd78f00e28ce241de6fe900e289ba101f1b8c00e2868d053bba8100e2835b1a57106400e28024488ab7b000e27ce888e714f500e279a7d47349fe00e27662242d28db00e27317710926da00e26fc7b3f24f6600e26c72e5ca36d600e26918ff68ed2100e265b9f99cf07c00e26255cd2b1fe600e25eec72cead9700e25b7de339115c00e2580a1711fadc00e2549106f743c500e25112ab7ce1e100e24d8efd2cd91400e24a05f4872d4300e246778a01d42100e242e3b608a6e800e23f4a70fd53f400e23babb337504a00e238077503c90300e2345daea594a200e230ae5855244b00e22cf96a4074e800e2293edc8b002f00e2257ea74dad8e00e221b8c296c30100e21ded2669d5cb00e21a1bcabfbb1700e21644a786787800e21267b4a1345800e20e84e9e8264400e20a9c3f28871f00e206adac24813c00e202b92893205700e1febeac20417900e1fabe2e6c82b900e1f6b7a70d32e400e1f2ab0d8c410a00e1ee9859682be900e1ea7f8213f13f00e1e6607ef6fcff00e1e23b476d186400e1de0fd2c658e900e1d9de18470f2500e1d5a60f27b58400e1d167ae94dee500e1cd22edaf251600e1c8d7c38b173200e1c486273127e400e1c02e0f9d9b8100e1bbcf73c0760a00e1b76a4a7d690a00e1b2fe8aabc15500e1ae8c2b1654a500e1aa132280e28000e1a59367a80d3900e1a10cf14152ee00e19c7fb5fb067b00e197ebac7c486200e19350cb64ffad00e18eaf094dd2c600e18a065cc8204600e18556bc5df7ba00e180a01e92126100e17be279dfcbe000e1771dc4bb1aec00e17251f59089ec00e16d7f02c52f8f00e168a4e2b6a75e00e163c38bbb0a3f00e15edaf420e6f000e159eb122f3a7d00e154f3dc2568a400e14ff5483b343800e14aef4ca0b77300e145e1df7e5c4400e140ccf6f4d48f00e13bb0891d126800e1368c8c08403c00e13160f5bfb8f800e12c2dbc45002300e126f2d591b9ec00e121b03797a33200e11c65d840897c00e11713ad6e42ed00e111b9acfaa62800e10c57ccb7822e00e106ee026e962e00e1017c43e1894d00e0fc0286c9e26200e0f680c0d8ffa900e0f0f6e7b80e6700e0eb64f108028800e0e5cad2618e3000e0e0288155194200e0da7df36ab8d800e0d4cb1e2226b700e0cf0ff6f2b8b000e0c94c734b57fc00e0c3808892788a00e0bdac2c26104100e0b7cf535b8e3700e0b1e9f37fd1de00e0abfc01d7222500e0a605739d248900e0a0063e04d42100e099fe5638789900e093edb1599d2500e08dd44481076400e087b204beae3a00e08186e719b09d00e07b52e0904c5400e07515e617d4ad00e06ecfec9ca92400e06880e9022c0000e06228d022b8e000e05bc796cf9b3d00e0555d31d104e200e04ee995e6045300e0486cb7c47b2a00e041e68c19146500e03b5707873aa900e034be1ea90e7500e02e1bc60f5c4e00e0276ff24192d400e020ba97bdb8d300e019fbaaf8634200e01333205cab3300e00c60ec4c23ba00e00585031ecfc200dffe9f592317d600dff7afe29dbfdf00dff0b693c9dccc00dfe9b360d8ca3600dfe2a63df21fec00dfdb8f1f33a77b00dfd46df8b1519c00dfcd42be752ba000dfc60d647f54c200dfbecddec5f37200dfb78421352a9000dfb0301faf0e9300dfa8d1ce0b9aaa00dfa1692018a5c400df99f60999d79200df92787e489d7400df8af071d41f5700df835dd7e1348600df7bc0a40a586c00df7418c9df9f4100df6c663ce6aaae00df64a8f09a9e5d00df5ce0d86c147900df550de7c1122000df4d3011f4fbc500df45474a58897e00df3d538431bb4500df3554b2bbcd2a00df2d4ac9272b6e00df2535ba99669400df1d157a2d275e00df14e9faf222b900df0cb32fed0d9700df04710c1790bc00defc2382603c7500def3ca85aa7c4000deeb6608ce8a6200dee2f5fe99636900deda7a59ccb9a300ded1f30d1ee87a00dec9600b3ae7c500dec0c146c03f0200deb816b242f88300deaf60404b948400dea69de356fc2f00de9dcf8dd6749100de94f5322f917600de8c0ec2bc283900de831c31ca427c00de7a1d719c10ce00de71127467dd3f00de67fb2c57fddf00de5ed78b8ac72900de55a784127e5f00de4c6b07f54bc900de4322092d2ce900de39cc79a7e69600de306a4b46f70400de26fb6fdf87b700de1d7fd93a5f6400de13f77913d3b700de0a62411bbb0c00de00c022f55e0e00ddf7111037694100dded54fa6bde7800dde38bd310063600ddd9b58b9460f900ddcfd2155c986d00ddc5e161bf708c00ddbbe36206b8a600ddb1d8076f3c5500dda7bf4328b45700dd9d990655b75400dd9365420baa8e00dd8923e752b27600dd7ed4e725a33100dd74783271f0fc00dd6a0dba17a08300dd5f956ee9371900dd550f41abaadb00dd4a7b231652b900dd3fd903d2d66d00dd3528d47d1e5200dd2a6a85a3432500dd1f9e07c57db200dd14c34b56166100dd09da40b954af00dcfee2d8456e8d00dcf3dd024277a300dce8c8aeea507d00dcdda5ce68959a00dcd27450da8e6800dcc734264f1c1d00dcbbe53ec6a87c00dcb0878a33147f00dca51af877a6e200dc999f7968fa9900dc8e14fccced2500dc827b725a8cd400dc76d2c9ba06de00dc6b1af284956e00dc5f53dc446d8800dc537d7674acd800dc4797b081476400dc3ba279c6f51d00dc2f9dc1931f5800dc23897723ce2b00dc176589a795a500dc0b31e83d82f100dbfeee81f5095800dbf29b45cdef2400dbe63822b83a6700dbd9c507941da000dbcd41e331e44800dbc0aea451df3900dbb40b39a450f900dba75791c959e800db9a939b50e44a00db8dbf44ba903400db80da7c759f5900db73e530e0e0b400db66df504a9c1700db59c8c8f07d9100db4ca188ff80bc00db3f697e93dbe100db322097b8eb0300db24c6c2691ac000db175bec8dd31500db09e003ff620000dafc52f684e5fb00daeeb4b1d4385900dae1052391d77c00dad3443950d0ea00dac571e092ab3d00dab78e06c74fee00daa998994cf50000da9b918570068000da8d78b86b0fe600da7f4e1f66a54c00da7111a7794c8300da62c33da7660200da5462cee315ab00da45f0480c2b6f00da376b95f00bc700da28d4a549980900da1a2b62c1169200da0b6fbaec1acc00d9fca19a4d6d0d00d9edc0ed54f24700d9decda05f939600d9cfc79fb725a200d9c0aed7924fda00d9b1833414738000d9a244a14d929300d992f30b3a368800d9838e5dc356db00d9741684be3f7500d9648b6bec76e500d954ecfefba47100d9453b298575f500d93575d70f859d00d9259cf30b3f6a00d915b068d5c69100d905b023b7daa800d8f59c0ee5bca500d8e574157f13b300d8d538228ed1d100d8c4e8210b184900d8b483fbd51bf400d8a40b9db9094f00d8937ef16de85c00d882dde195805900d8722858bc3b4000d8615e4159091900d8507f85cd431800d83f8c10648e8900d82e83cb54bf8900d81d66a0bdbb8c00d80c347aa95bb000d7faed430b4eda00d7e990e3c0fba000d7d81f469161fd00d7c698552cfcd000d7b4fbf92da32400d7a34a1c16694300d79182a753819200d77fa5843a1d3100d76db29c084c6c00d75ba9d7e4deeb00d7498b20df43ad00d737565fef68cb00d7250b7df59afd00d712aa63ba64e700d70032f9ee6e2e00d6eda5292a5a4a00d6db00d9eea72300d6c845f4a38b6f00d6b5746198d4d200d6a28c0905c5c100d68f8cd308f32900d67c76a7a821d300d669496ed0238c00d656051054b40e00d642a973f055a500d62f3681442d9600d61bac1fd7e04200d6080a37196d0900d5f450ae5d09eb00d5e07f6cdcfee200d5cc9659b980fa00d5b8955bf88d2700d5a47c5a85c2cf00d5904b3c323e1700d57c01e7b471e300d567a043a8018f00d55326368d9a6400d53e93a6caccc200d529e87aa9e50100d515249859c40900d50047e5edb79e00d4eb52495d526400d4d643a884439200d4c11be9222e5d00d4abdaf0da811300d49680a5344beb00d4810ceb9a178000d46b7fa959bb0500d455d8c3a4322200d440181f8d728200d42a3da20c411100d414492ffa06e500d3fe3aae12a5d300d3e81200f44cb300d3d1cf0d1f4b4f00d3bb71b6f5e5f600d3a4f9e2bc28c200d38e677497ba7d00d377ba508faf3500d360f25a8c5a7400d34a0f7657211c00d33311879a4aed00d31bf871e0d3aa00d304c418963be500d2ed745f06596c00d2d609285d275800d2be8257a695bc00d2a6dfcfce58f300d28f21739fb88f00d2774725c55de500d25f50c8c9223300d2473e3f13dc6500d22f0f6aed2e7500d216c42e7b526200d1fe5c6bc2e6c200d1e5d804a6baea00d1cd36dae79aaf00d1b478d02419bb00d19b9dc5d85e7600d182a59d5dec8400d1699037eb6ed500d1505d7694814500d1370d3a4979ce00d11d9f63d7314800d10413d3e6cbb500d0ea6a6afd801d00d0d0a3097c5ff500d0b6bd8fa01e0d00d09cb9dd80d50a00d08297d311cd6900d068575021430400d04df834582a1f00d0337a5f39f3fb00d018ddb02452e900cffe22064efddf00cfe34740cb738c00cfc84d3e84bced00cfad33de3f2f6000cf91fafe982e3000cf76a27e05eb9c00cf5b2a3ad7295900cf3f921332f88c00cf23d9e518793800cf08018e5e992300ceec08ecb3d22d00cecfeff49cc8fe00ceb3b69a95f52100ce975cd313984300ce7ae29281b56a00ce5e47cd44081c00ce418c77b5fb7a00ce24b0862aa14f00ce07b3ececa91200cdea96a03e56db00cdcd5894597a4a00cdaff9bd6f656200cd927a0fa8e35800cd74d97f262f5100cd5717fffeeb1600cd3935864215b800cd1b3205f6022b00ccfd0d73184dcd00ccdec7c19dd6e200ccc060e572b30500cca1d8d27a258600cc832f7c8e95be00cc6464d781855200cc4578d71b866900cc266b6f1c31d500cc073c933a1d2900cbe7ec3722d0c700cbc87a4e7abdd900cba8e6ccdd343f00cb8931a5dc586c00cb695acd01193800cb496235cb259c00cb2947d3b0e26500cb090b9a1f5fd500cae8ad7c7a4f3400cac82d6e1bf85300caa78b62552efe00ca86c74c6d485f00ca65e11fa2105200ca44d8cf27bea700ca23ae4e28ec5400ca02618fc6889700c9e0f28717ce0b00c9bf61272a37a600c99dad630175ad00c97bd72d97629100c959de79dbf7c100c937c33ab5426600c9158562ff581300c8f324e58c4b5f00c8d0a1b524206e00c8adfbc484c16e00c88b330661f2fb00c868476d65487600c84538ec2e184700c822077551701200c7feb2fb5a08d400c7db3b70c83aef00c7b7a0c811f22800c793e2f3a2a18c00c77001e5db374800c74bfd9112106800c727d5e792ec8b00c7038adb9ee17c00c6df1c5f6c4eba00c6ba8a6526d0f200c695d4deef355d00c670fbbedb6d0f00c64bfef6f6803300c626de7940812e00c6019a37ae7fb400c5dc32242a7bc300c5b6a63093589000c590f64ebccf5600c56b22706f621b00c5452a87684e5600c51f0e85597f8700c4f8ce5be981b600c4d269fcb373df00c4abe15946fa4500c48534632830b100c45e630bcf9c9d00c4376d44aa1f4500c41052ff18e7a500c3e9142c71645e00c3c1b0bdfd358400c39a28a4fa1e5900c3727bd299f6ee00c34aaa38029daa00c322b3c64de8c100c2fa986e89978c00c2d25821b743cd00c2a9f2d0cc52da00c281686cb1e6b100c258b8e644cef200c22fe42e5579c200c206ea35a7e49200c1ddcaecf38cd100c1b48644e3608500c18b1c2e15aec400c1618c991c181e00c137d7767b7ee400c10dfcb6abf75800c0e3fc4a18b7c500c0b9d62120087b00c08f8a2c1333af00c065185b36754300c03a809ec0ea7000c00fc2e6dc815600bfe4df23a5e87100bfb9d5452c7df300bf8ea53b723f0000bf634ef66bb6cd00bf37d265ffeda800bf0c2f7a0857dc00bee0662250c47e00beb4764e974c1900be885fee8c3f4100be5c22f1d2150300be2fbf47fd593a00be0334e0949ac800bdd683ab1059ab00bda9ab96daf4fa00bd7cac935098bd00bd4f868fbf2bab00bd22397b663cc600bcf4c54576f0d600bcc729dd13efc800bc9967315151e900bc6b7d31348d0300bc3d6bcbb4615900bc0f32efb8c67f00bbe0d28c1ad81600bbb24a8fa4c26200bb839ae911aec000bb54c3870daffa00bb25c45835ae7800baf69d4b17544e00bac74e4e30f92700ba97d74ff18e0e00ba68383eb8891200ba387108d5d0c700ba08819c89a7a000b9d869e804972b00b9a829d9675b1e00b977c15ec2cc4a00b947306617cb6000b91676dd572b9300b8e594b2619d1600b8b489d307977000b883562d0943ab00b851f9ae16665b00b8207443ce497e00b7eec5dbbfa63500b7bcee63688e5200b78aedc83655c100b758c3f7857bc600b72670dea1941000b6f3f46ac52fa600b6c14e8919c5a700b68e7f26b79be300b65b8630a5af4300b6286393d99c0e00b5f5173d3785fb00b5c1a11992001b00b58e0115a9f49700b55a371e2e8c3f00b526431fbd15ed00b4f22506e0edb900b4bddcc013640400b4896a37bba44c00b454cd5a2e9bda00b4200613aee03a00b3eb14506c958a00b3b5f7fc85549000b380b1040410a700b34b3f52e0fd7a00b315a2d501748900b2dfdb7637da8100b2a9e92243845f00b273cbc4d09c6000b23d83497806c000b2070f9bbf464200b1d070a718608800b199a656e1c23200b162b0966622c900b12b8f50dc687600b0f44271678b8000b0bcc9e316799600b0852590e3f8e000b04d5565b68ad800b015594c604eed00afdd312f9ee4ea00afa4dcfa1b4f2500af6c5c9669d47500af33afef09e1ec00aefad6ee65ec5700aec1d17ed3518100ae889f8a92393d00ae4f40fbcd762f00ae15b5bc9a665a00addbfdb6f8d37200ada218d4d2d2e900ad6806fffca5c600ad2dc82234983400acf35c2522e0d600acb8c2f2597fd600ac7dfc73541db700ac43089177e9e100ac07e7361378eb00abcc984a5ea2a300ab911bb77a5fce00ab55716670a7a900ab199940344d1f00aadd932da0dbbc00aaa15f177a745700aa64fce66da97600aa286c830f5b6800a9ebadd5dc941900a9aec0c73a629700a971a53f75b65100a9345b26c33a0b00a8f6e2653f2e8200a8b93ae2ed44c600a87b6487b8784500a83d5f3b72e88a00a7ff2ae5d5b2ab00a7c0c76e80ca6600a78234bcfad2f100a74372b8b0f77400a7048148f6c33300a6c5605505f96500a6860fc3fe6cb600a6468f7ce5d67400a606df66a7ad6700a5c6ff6814fc5100a586ef67e4381900a546af4cb1159900a5063efcfc5f1700a4c59e5f2bc96100a484cd5989c88f00a443cbd245646700a40299af720c6800a3c136d7076b7000a37fa32ee13b0a00a33dde9cbf165700a2fbe906444c9700a2b9c250f7b34f00a2776a6243781100a234e11f74f1d800a1f2266dbc720100a1af3a322d14e400a16c1c51bc91fa00a128ccb1430ba500a0e54b357ade8700a0a197c300707300a05db23e51feee00a0199a8bcf6d46009fd5508fba1238009f90d42e348527009f4c254b426ae6009f0743cac84209009ec22f908b2ec9009e7ce88030c66f009e376e7d3eda4d009df1c16b1b423d009dabe12d0ba6a9009d65cda6354a18009d1f86b99cd243009cd90c4a2610a9009c925e3a93caa9009c4b7c6d87811a009c0466c5813767009bbd1d24df3a22009b759f6ddde518009b2ded829768e1009ae60745038fe7009a9dec96f782e4009a559d5a258cd9009a0d19701cde7b0099c460ba49510e00997b7319f328b800993250703ed6410098e8f89e2cb83f00989f6b8498dbb3009855a9043abc1200980bb0fda502b20097c183514545a20097771fdf63c5e900972c8688232d270096e1b72b804a98009696b1a951cf7a00964b75e1480ad000960003b2eca4810095b45afda257d30095687ba0a4ad3f00951c657b07b39c0094d0186bb7b89d00948394517900a5009436d90ae77de90093e9e6767686e100939cbc72708c0a00934f5adcf6ccec009301c194010c6d0092b3f0755d4469009265e75eaf588c009217a62d70c8720091c92cbef0610000917a7af051ed0100912b909e8de4f80090dc6da6711e2e00908d11e49c78f300903d7d35848e16008fedaf75715b89008f9da8807df038008f4d6832981708008efcee67800101008eac3afac7ee9f008e5b4dc7d3d844008e0a26a9d915d0008db8c57bde0550008d672a18b9b0d0008d15545b137340008cc3441d629c71008c70f939ee1425008c1e738acbfc2b008bcbb2e9e1518f008b78b730e18ccc008b2580394e4109008ad20ddc76ba55008a7e5ff3779aea008a2a76573a77650089d650e07571fb008981ef67aad4a700892d51c528aa420088d877d108569400888361632e2d4a00882e0e534907d50087d87e78d1da30008782b1ab0b468300872ca7c1012fa50086d66091884a7600867fdbf33dae0f00862919bc8662c20085d219c38eefe700857adbde4ae8730085235fe27476550084cba5a58be48e008473acfcd7280e00841b75bd6167410083c2ffbbfa805400836a4acd368e2900831156c56d6bf30082b82378ba377a00825eb0bafad200008204fe5fcf5fc20081ab0c3a99c611008150da1e7d27fa0080f667de5d618300809bb54cde816a008040c23c644169007fe5cf2bea0168007f8adc1b6fc167007f2fe90af58166007ed4f5fa7b4165007e7a02ea010164007e1f0fd986c163007dc41cc90c8162007d6929b8924161007d0e36a8180160007cb343979dc15f007c58508723815e007bfd5d76a9415d007ba26a662f015c007b477755b4c15b007aec84453a815a007a919134c04159007a369e244601580079dbab13cbc157007980b803518156007925c4f2d741550078cad1e25d015400786fded1e2c153007814ebc16881520077b9f8b0ee415100775f05a0740150007704128ff9c14f0076a91f7f7f814e00764e2c6f05414d0075f3395e8b014c007598464e10c14b00753d533d96814a0074e2602d1c41490074876d1ca2014800742c7a0c27c1470073d186fbad814600737693eb33414500731ba0dab901440072c0adca3ec143007265bab9c4814200720ac7a94a41410071afd498d00140007154e18855c13f0070f9ee77db813e00709efb6761413d0070440856e7013c006fe915466cc13b006f8e2235f2813a006f332f25784139006ed83c14fe0138006e7d490483c137006e2255f4098136006dc762e38f4135006d6c6fd3150134006d117cc29ac133006cb689b2208132006c5b96a1a64131006c00a3912c0130006ba5b080b1c12f006b4abd7037812e006aefca5fbd412d006a94d74f43012c006a39e43ec8c12b0069def12e4e812a006983fe1dd441290069290b0d5a01280068ce17fcdfc12700687324ec65812600681831dbeb41250067bd3ecb7101240067624bbaf6c12300670758aa7c81220066ac659a02412100665172898801200065f67f790dc11f00659b8c6893811e006540995819411d0064e5a6479f011c00648ab33724c11b00642fc026aa811a0063d4cd16304119006379da05b6011800631ee6f53bc1170062c3f3e4c1811600626900d447411500620e0dc3cd01140061b31ab352c11300615827a2d881120060fd34925e41110060a24181e401100060474e7169c10f005fec5b60ef810e005f91685075410d005f36753ffb010c005edb822f80c10b005e808f1f06810a005e259c0e8c4109005dcaa8fe120108005d6fb5ed97c107005d14c2dd1d8106005cb9cfcca34105005c5edcbc290104005c03e9abaec103005ba8f69b348102005b4e038aba4101005af3107a400100005a981d69c5c0ff005a3d2a594b80fe0059e23748d140fd00598744385700fc00592c5127dcc0fb0058d15e176280fa0058766b06e840f900581b77f66e00f80057c084e5f3c0f700576591d57980f600570a9ec4ff40f50056afabb48500f4005654b8a40ac0f30055f9c5939080f200559ed2831640f1005543df729c00f00054e8ec6221c0ef00548df951a780ee00543306412d40ed0053d81330b300ec00537d202038c0eb0053222d0fbe80ea0052c739ff4440e900526c46eeca00e800521153de4fc0e70051b660cdd580e600515b6dbd5b40e50051007aace100e40050a5879c66c0e300504a948bec80e2004fefa17b7240e1004f94ae6af800e0004f39bb5a7dc0df004edec84a0380de004e83d5398940dd004e28e2290f00dc004dcdef1894c0db004d72fc081a80da004d1808f7a040d9004cbd15e72600d8004c6222d6abc0d7004c072fc63180d6004bac3cb5b740d5004b5149a53d00d4004af65694c2c0d3004a9b63844880d2004a407073ce40d10049e57d635400d000498a8a52d9c0cf00492f97425f80ce0048d4a431e540cd004879b1216b00cc00481ebe10f0c0cb0047c3cb007680ca004768d7effc40c900470de4df8200c80046b2f1cf07c0c7004657febe8d80c60045fd0bae1340c50045a2189d9900c4004547258d1ec0c30044ec327ca480c20044913f6c2a40c10044364c5bb000c00043db594b35c0bf004380663abb80be004325732a4140bd0042ca8019c700bc00426f8d094cc0bb00421499f8d280ba0041b9a6e85840b900415eb3d7de00b8004103c0c763c0b70040a8cdb6e980b600404ddaa66f40b5003ff2e795f500b4003f97f4857ac0b3003f3d01750080b2003ee20e648640b1003e871b540c00b0003e2c284391c0af003dd135331780ae003d7642229d40ad003d1b4f122300ac003cc05c01a8c0ab003c6568f12e80aa003c0a75e0b440a9003baf82d03a00a8003b548fbfbfc0a7003af99caf4580a6003a9ea99ecb40a5003a43b68e5100a40039e8c37dd6c0a300398dd06d5c80a2003932dd5ce240a10038d7ea4c6800a000387cf73bedc09f003822042b73809e0037c7111af9409d00376c1e0a7f009c0037112afa04c09b0036b637e98a809a00365b44d910409900360051c89600980035a55eb81bc09700354a6ba7a180960034ef78972740950034948586ad0094003439927632c0930033de9f65b88092003383ac553e4091003328b944c400900032cdc63449c08f003272d323cf808e003217e01355408d0031bced02db008c003161f9f260c08b00310706e1e6808a0030ac13d16c408900305120c0f20088002ff62db077c087002f9b3a9ffd8086002f40478f834085002ee5547f090084002e8a616e8ec083002e2f6e5e148082002dd47b4d9a4081002d79883d200080002d1e952ca5c07f002cc3a21c2b807e002c68af0bb1407d002c0dbbfb37007c002bb2c8eabcc07b002b57d5da42807a002afce2c9c84079002aa1efb94e0078002a46fca8d3c0770029ec09985980760029911687df407500293623776500740028db3066eac0730028803d567080720028254a45f640710027ca57357c007000276f642501c06f002714711487806e0026b97e040d406d00265e8af393006c00260397e318c06b0025a8a4d29e806a00254db1c22440690024f2beb1aa0068002497cba12fc06700243cd890b580660023e1e5803b4065002386f26fc1006400232bff5f46c0630022d10c4ecc8062002276193e52406100221b262dd800600021c0331d5dc05f002165400ce3805e00210a4cfc69405d0020af59ebef005c00205466db74c05b001ff973cafa805a001f9e80ba804059001f438daa060058001ee89a998bc057001e8da789118056001e32b478974055001dd7c1681d0054001d7cce57a2c053001d21db47288052001cc6e836ae4051001c6bf526340050001c110215b9c04f001bb60f053f804e001b5b1bf4c5404d001b0028e44b004c001aa535d3d0c04b001a4a42c356804a0019ef4fb2dc40490019945ca26200480019396991e7c0470018de76816d80460018838370f3404500182890607900440017cd9d4ffec043001772aa3f848042001717b72f0a40410016bcc41e900040001661d10e15c03f001606ddfd9b803e0015abeaed21403d001550f7dca7003c0014f604cc2cc03b00149b11bbb2803a0014401eab3840390013e52b9abe003800138a388a43c03700132f4579c980360012d452694f40350012795f58d5003400121e6c485ac0330011c37937e08032001168862766403100110d9316ec00300010b2a00671c02f001057acf5f7802e000ffcb9e57d402d000fa1c6d503002c000f46d3c488c02b000eebe0b40e802a000e90eda3944029000e35fa931a0028000ddb07829fc027000d801472258026000d252161ab4025000cca2e51310024000c6f3b40b6c023000c1448303c8022000bb9551fc24021000b5e620f480020000b036efecdc01f000aa87bee53801e000a4d88ddd9401d0009f295cd5f001c000997a2bce4c01b00093cafac6a801a0008e1bc9bf04019000886c98b76001800082bd67afbc0170007d0e36a818016000775f05a07401500071afd498d00140006c00a3912c013000665172898801200060a24181e40110005af3107a400100005543df729c00f0004f94ae6af800e00049e57d635400d00044364c5bb000c0003e871b540c00b00038d7ea4c6800a0003328b944c40090002d79883d2000800027ca57357c007000221b262dd80060001c6bf5263400500016bcc41e90004000110d9316ec0030000b5e620f4800200005af3107a40010000000000000000

def flowD (i : ℕ) := (streamD >>> (64*i)) % 18446744073709551616

set_option maxHeartbeats 5000000 in
theorem flowD_ok : testD flowD lengthD = true := by decide +kernel

end Breeze
end Engine
end Desk
end Scope
end Rosser

end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
