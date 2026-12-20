import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Interpolation

/- Integer bounds for the moment integrals, with one-sided interpolation errors. -/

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
open Columns.Grid
abbrev Schedule := List ℕ → ℕ → ℕ → ℝ

variable {u : UnitLen} {j X R n : ℕ} {ε w : ℝ} {P : Parts}
    {D : Support} {g : Schedule}

def fare (u : UnitLen) (j X : ℕ) (w : ℝ) (L : List ℕ) (i l : ℕ) (a : ℝ)
    (T : Parts) :=
  let A := tall X (grain u j) T
  let B := low X (grain u j) T
  if profileKey u X A = L ∧ Fits u w L i (size X A) ∧
      (l:ℝ)*w ≤ size X B ∧ size X B < ((l:ℝ)+1)*w then a else 0

def charge (u : UnitLen) (j R n : ℕ) (w : ℝ) (D : Support) (g : Schedule)
    (X : ℕ) (T : Parts) :=
  ∑ L ∈ D.toFinset, ∑ i ∈ range (width R L), ∑ l ∈ range n,
    fare u j X w L i l (g L i l) T

def dues (R n : ℕ) (D : Support) (g : Schedule) (B : List ℕ → ℕ → ℝ) (v : ℕ → ℝ) :=
  ∑ L ∈ D.toFinset, ∑ i ∈ range (width R L), ∑ l ∈ range n,
    g L i l * B L i * v l

def PriceNN (R n : ℕ) (D : Support) (g : Schedule) :=
  ∀ L ∈ D, ∀ i < width R L, ∀ l < n, 0 ≤ g L i l

lemma fare_nn {L : List ℕ} {i l : ℕ} {a : ℝ} (ha : 0 ≤ a) (T : Parts) :
    0 ≤ fare u j X w L i l a T ∧ fare u j X w L i l a T ≤ a := by
  unfold fare
  dsimp only
  split
  · exact ⟨ha,le_rfl⟩
  · exact ⟨le_rfl,ha⟩

theorem fare_mass {a : ℝ} (ha : 0 ≤ a) (L : List ℕ) (i l : ℕ) :
    expense X P (fare u j X w L i l a) ≤
    a * totalD (sliceAt u X (tall X (grain u j) P) w L i) *
        row X (low X (grain u j) P) w l := by
  let h := grain u j
  let f := fun A B => (if profileKey u X A = L ∧ Fits u w L i (size X A) ∧
      (l:ℝ)*w ≤ size X B ∧ size X B < ((l:ℝ)+1)*w then a else 0) *
      (mon dens A * mon dens B)
  calc
    _ ≤ ∑ T ∈ P.powerset, fare u j X w L i l a T * mon dens T :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun T _ _ =>
        mul_nonneg (fare_nn ha T).1 (mon_nn dens_nn T))
    _ = ∑ T ∈ P.powerset, f (tall X h T) (low X h T) := by
      apply sum_congr rfl
      intro T _
      dsimp only [f]
      rw [split_mon]
      rfl
    _ = _ := by
      rw [split_sum, row, line, sliceAt, tray, totalD,totalD]
      rw [sum_filter, sum_filter, sum_filter, mul_sum _ _ (a:=a), sum_mul]
      apply sum_congr rfl
      intro A _
      rw [mul_sum]
      apply sum_congr rfl
      intro B _
      dsimp only [f,h]
      by_cases h₁ : profileKey u X A = L <;> by_cases h₂ : Fits u w L i (size X A) <;>
        by_cases h₃ : (l:ℝ)*w ≤ size X B ∧ size X B < ((l:ℝ)+1)*w <;>
        simp [h₁,h₂,h₃,mul_assoc]

lemma expense_sum {α : Type} (S : Finset α) (F : α → MeasureFn) :
    expense X P (fun T => ∑ i ∈ S, F i T) = ∑ i ∈ S, expense X P (F i) := by
  simp only [expense, sum_mul]
  rw [sum_comm]

structure PriceBound (u : UnitLen) (j R n : ℕ) (w ε : ℝ)
    (D : Support) (g : Schedule) (B : List ℕ → ℕ → ℝ) (v : ℕ → ℝ) : Prop where
  precision : 0 < ε
  small : ε ≤ 1
  mesh : 0 < w
  steps : 0 < R
  scale : u.val = R*w
  span : (n:ℝ)*w ≤ 1
  nn : PriceNN R n D g
  high : ∀ L ∈ D, MacroBound u R w ε B L
  smalls : DickmanBound (j*R) n w ε v

variable {B : List ℕ → ℕ → ℝ} {v : ℕ → ℝ}

lemma PriceBound.expense_le (b : PriceBound u j R n w ε D g B v)
    (ha : adequate X P ε) (hn : Narrow X P ε) :
    expense X P (charge u j R n w D g X) ≤ dues R n D g B v * Z X P 1 := by
  unfold charge dues
  simp only [expense_sum, sum_mul]
  apply sum_le_sum
  intro L hL
  have hl := List.mem_toFinset.mp hL
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro l ht
  have h0 := b.nn L hl i (mem_range.mp hi) l (mem_range.mp ht)
  apply (fare_mass h0 L i l).trans
  have hm := wide_mass (hn.sub (show tall X (grain u j) P ⊆ P from filter_subset _ _))
    b.mesh b.precision.le b.scale b.steps (b.high L hl) i hi
  have hk : ∀ p ∈ low X (grain u j) P, score X p < (↑(j*R):ℝ)*w := by
    intro p hp
    have hs := (low_iff.mp hp).2
    rwa [grain,b.scale,mul_comm _ (j:ℝ),← mul_assoc,← Nat.cast_mul] at hs
  have hr := dickman ha hn b.precision (show low X (grain u j) P ⊆ P from filter_subset _ _)
    b.mesh hk b.span b.smalls (mem_range.mp ht)
  rw [mul_assoc _ (v l)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm h0) hr (row_nn _ _ _ _)
    (mul_nonneg h0 ((totalD_nn _).trans hm))

theorem PriceBound.majorant (b : PriceBound u j R n w ε D g B v) :
    ∃ C, Majorant ε C (dues R n D g B v) (charge u j R n w D g) := by
  refine ⟨∑ L ∈ D.toFinset, ∑ i ∈ range (width R L), ∑ l ∈ range n, g L i l,
    b.precision,b.small,?_,?_,?_⟩
  · intro X T
    exact sum_nonneg fun L hL => sum_nonneg fun i hi => sum_nonneg fun l hl =>
      (fare_nn (b.nn L (List.mem_toFinset.mp hL) i (mem_range.mp hi) l (mem_range.mp hl)) T).1
  · intro X T
    exact sum_le_sum fun L hL => sum_le_sum fun i hi => sum_le_sum fun l hl =>
      (fare_nn (b.nn L (List.mem_toFinset.mp hL) i (mem_range.mp hi) l (mem_range.mp hl)) T).2
  intro z τ ht ht' hs
  filter_upwards [adequate_stock z ht (ht'.trans b.small) b.precision b.small hs,
    narrow_stock z τ b.precision] with X ha hn
  exact b.expense_le ha hn

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

variable {u : UnitLen} {j X R n m d h k : ℕ} {w ε a b : ℝ}
    {D Ls : Support} {P : ℕ → Bank} {g : Schedule} {T : Parts}

def start (R : ℕ) (L : List ℕ) (i l : ℕ) := L.sum*R+i+l
def finish (R : ℕ) (L : List ℕ) (i l : ℕ) := start R L i l + 2

def fee (R : ℕ) (w ε : ℝ) (L : List ℕ) (i l : ℕ) :=
  (level - (finish R L i l:ℝ) * w) / 2 - 2*ε

def Admits (n j R : ℕ) (L : List ℕ) (M : ℕ → Plane) (i l : ℕ) (f : ℝ) :=
  ∀ (u : UnitLen) (X : ℕ) (A : Parts) (z : ℝ),
    profileKey u X A = L →
    (i:ℝ) ≤ R * (∑ p ∈ A, fraction u X p) →
    (R:ℝ) * (∑ p ∈ A, fraction u X p) ≤ i+1 →
    (l:ℝ) ≤ (j*R:ℕ)*z → (↑(j*R):ℝ)*z ≤ l+1 →
    priceAt n M u X A z ≤ f

def Covers (n j R m : ℕ) (a b w ε : ℝ) (D Ls : Support) (P : ℕ → Bank) (g : Schedule) :=
  ∀ L ∈ Ls, ∀ i < width R L, ∀ l < m, a ≤ (finish R L i l:ℝ)*w →
    (start R L i l:ℝ)*w ≤ b →
    Admits n j R L (combined D P L) i l (fee R w ε L i l * g L i l)

lemma PriceNN.lower (hg : PriceNN R m Ls g)
    {L : List ℕ} {i l : ℕ} (hL : L ∈ Ls) (hi : i < width R L) (hl : l < m)
    (ht : profileKey u X (tall X (grain u j) T) = L)
    (hf : Fits u w L i (size X (tall X (grain u j) T)))
    (hc : (l:ℝ)*w ≤ size X (low X (grain u j) T))
    (hc' : size X (low X (grain u j) T) < ((l:ℝ)+1)*w) :
    g L i l ≤ charge u j R m w Ls g X T := by
  have hn : ∀ L ∈ Ls.toFinset, ∀ i ∈ range (width R L), ∀ l ∈ range m,
      0 ≤ fare u j X w L i l (g L i l) T :=
    fun L hL i hi l hl => (fare_nn (hg L (List.mem_toFinset.mp hL) i (mem_range.mp hi)
      l (mem_range.mp hl)) T).1
  have hL' := List.mem_toFinset.mpr hL
  have hi' := mem_range.mpr hi
  apply le_trans _ (single_le_sum (f := fun L => ∑ i ∈ range (width R L),
    ∑ l ∈ range m, fare u j X w L i l (g L i l) T)
      (fun L hL => sum_nonneg fun i hi => sum_nonneg (hn L hL i hi)) hL')
  apply le_trans _ (single_le_sum (f := fun i => ∑ l ∈ range m, fare u j X w L i l (g L i l) T)
    (fun i hi => sum_nonneg (hn L hL' i hi)) hi')
  apply le_trans _ (single_le_sum (hn L hL' i hi') (mem_range.mpr hl))
  rw [fare,ite_eq_left ⟨ht,hf,hc,hc'⟩]

lemma cells_of_lt (hu : u.val*d = level) (hk : h < (k+1)*j)
    (hb : b < ((h:ℝ)+1)*u.val) (hb' : b ≤ level) (ht : size X T ≤ b) :
    profileKey u X (tall X (grain u j) T) ∈ cells (d+1) k h j := by
  let A := tall X (grain u j) T
  let L := profileKey u X A
  have hs := (size_le (X := X) (show A ⊆ T from filter_subset _ _)).trans ht
  have hL : L.sum ≤ h := by
    have hf : (L.sum:ℝ) < (h:ℝ)+1 :=
      (profile_size u X A).trans_lt ((div_lt_iff₀ u.pos).mpr (hs.trans_lt hb))
    exact Nat.le_of_lt_succ (by exact_mod_cast hf)
  have hj : 0 < j := Nat.pos_of_ne_zero fun hj => by simp [hj] at hk
  have hk' : h+1 < (k+1+1)*j := by rw [Nat.add_mul]; omega
  have ht' := profile_cells u hu hk' A (fun p hp => ⟨(tall_iff.mp hp).2,
    by
      have hq := size_le (X := X) (singleton_subset_iff.mpr hp)
      rw [single_size] at hq
      exact hq.trans (hs.trans hb')⟩)
    (by push_cast; exact ((div_lt_iff₀ u.pos).mpr (hs.trans_lt hb)).le)
  obtain ⟨h₁,_,_,h₂⟩ := mem_cells.mp ht'
  refine mem_cells.mpr ⟨h₁,?_,hL,h₂⟩
  have hlen : L.length * j ≤ L.sum := by
    dsimp only [L,profileKey]
    rw [key_length,key_sum]
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s := A) (fun p hp => (high_label u X j p).mp (tall_iff.mp hp).2)
  by_contra! ht''
  exact (not_lt.mpr ((Nat.mul_le_mul_right j ht'').trans (hlen.trans hL))) hk

lemma fraction_fit {A : Parts} {L : List ℕ} {i : ℕ} (hw : 0 < w) (hu : u.val = R*w)
    (hA : profileKey u X A = L) (hf : Fits u w L i (size X A)) :
    (i:ℝ) ≤ R * (∑ p ∈ A, fraction u X p) ∧
    (R:ℝ) * (∑ p ∈ A, fraction u X p) ≤ i+1 := by
  have hp := u.pos
  have he : (R:ℝ) * (∑ p ∈ A, fraction u X p) * w = size X A - u.val*(L.sum:ℝ) := by
    rw [fraction_sum,hA,mul_right_comm,← hu]
    field_simp
  unfold Fits lowerEdge at hf
  exact ⟨(mul_le_mul_iff_left₀ hw).mp (by linarith only [hf.1,he]),
    (mul_le_mul_iff_left₀ hw).mp (by linarith only [hf.2,he])⟩

set_option maxHeartbeats 1200000 in
theorem Covers.bound (hg : PriceNN R m (cells (d+1) k h j) g)
    (cp : Covers n j R m a b w ε D (cells (d+1) k h j) P g)
    (hu : u.val*d = level) (hk : h < (k+1)*j)
    (hw : 0 < w) (hr : u.val = R*w)
    (hb : b < ((h:ℝ)+1)*u.val) (hb' : b ≤ level) (hm : b < (m:ℝ)*w)
    (ht : a ≤ size X T) (ht' : size X T ≤ b) :
    quote u j X n (menu u X D P) T ≤
      reward X ε (charge u j R m w (cells (d+1) k h j) g X) T := by
  let A := tall X (grain u j) T
  let B := low X (grain u j) T
  let L := profileKey u X A
  let l : ℕ := ⌊size X B / w⌋₊
  have hL : L ∈ cells (d+1) k h j := cells_of_lt hu hk hb hb' ht'
  obtain ⟨i,hi,hf⟩ := attain hw hr (show profileKey u X A = L from rfl)
  have hi' := mem_range.mp hi
  have hc : (l:ℝ)*w ≤ size X B :=
    (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (size_nn X B) hw.le))
  have hc' : size X B < ((l:ℝ)+1)*w := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  have hl : l < m := by
    have h' := size_le (X := X) (show B ⊆ T from filter_subset _ _)
    exact_mod_cast (mul_lt_mul_iff_left₀ hw).mp ((hc.trans (h'.trans ht')).trans_lt hm)
  have hf' := hf
  change u.val * (L.sum:ℝ) + i*w ≤ size X A ∧
    size X A < u.val * (L.sum:ℝ) + i*w + w at hf'
  rw [hr] at hf'
  have he : size X A + size X B = size X T := split_size X (grain u j) T
  have hU : size X T ≤ (finish R L i l:ℝ)*w := by
    unfold finish start
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hf'.2,hc',he]
  have hW : (start R L i l:ℝ)*w ≤ b := by
    unfold start
    simp only [Nat.cast_add,Nat.cast_mul]
    linarith only [hf'.1,hc,he,ht']
  have hj : 0 < j := Nat.pos_of_ne_zero fun hj => by simp [hj] at hk
  have ht₁ := cp L hL i hi' l hl (ht.trans hU) hW
  have ht₂ := hg.lower hL hi' hl (show profileKey u X A = L from rfl) hf hc hc'
  have hF := fraction_fit hw hr (show profileKey u X A = L from rfl) hf
  have hz : (↑(j*R):ℝ)*ratio u j X T * w = size X B := by
    have hg' := grain_pos u hj
    rw [ratio,mul_right_comm,show (↑(j*R):ℝ)*w = grain u j by
      rw [Nat.cast_mul,mul_assoc,←hr,mul_comm,grain]]
    exact mul_div_cancel₀ _ hg'.ne'
  rw [quote_invoice]
  refine le_trans (ht₁ u X A (ratio u j X T) rfl hF.1 hF.2
    ((mul_le_mul_iff_left₀ hw).mp (by rw [hz]; exact hc))
    ((mul_le_mul_iff_left₀ hw).mp (by rw [hz]; exact hc'.le))) ?_
  unfold Sift.reward
  exact mul_le_mul (le_max_of_le_right (by
    unfold fee Sift.price
    linarith only [hU])) ht₂ (hg L hL i hi' l hl) (le_max_left _ _)

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

def bow (R i : ℕ) (L : List ℕ) (a : ℤ) (b : ℕ → ℤ) : ℤ :=
  let t := pivot L (i/R) b
  (R:ℤ)*(a + (L.map fun k => max 0 (b k - t)).sum) + i*t + max 0 t

lemma bow_bound {R i : ℕ} {u : UnitLen} {X : ℕ} {A : Parts} {L : List ℕ}
    (hL : profileKey u X A = L)
    (hf : (i:ℝ) ≤ R * (∑ p ∈ A, fraction u X p))
    (hf' : (R:ℝ) * (∑ p ∈ A, fraction u X p) ≤ i+1) (a : ℤ) (b : ℕ → ℤ) :
    (R:ℝ)*((a:ℝ) + ∑ p ∈ A, (b (label u (score X p)):ℝ) * fraction u X p) ≤ bow R i L a b := by
  subst L
  let t := pivot (profileKey u X A) (i/R) b
  have hh : (t:ℝ) * ((R:ℝ) * ∑ p ∈ A, fraction u X p) ≤ i*t + max 0 (t:ℝ) := by
    rcases le_total 0 (t:ℝ) with ht|ht
    · rw [max_eq_right ht]
      linarith only [mul_le_mul_of_nonneg_left hf' ht]
    rw [max_eq_left ht]
    linarith only [mul_le_mul_of_nonpos_left hf ht]
  have hm : ∀ p : ℕ, (b (label u (score X p)):ℝ) * fraction u X p ≤
      max 0 ((b (label u (score X p)):ℝ) - t) + t * fraction u X p := by
    intro p
    have hz := fraction_range u X p
    rw [← sub_le_iff_le_add,← sub_mul]
    generalize (b (label u (score X p)):ℝ) - t = e
    exact (mul_le_mul_of_nonneg_right (le_max_right 0 e) hz.1).trans
      (mul_le_of_le_one_right (le_max_left _ _) hz.2)
  have hs := sum_le_sum (s := A) (fun p _ => hm p)
  rw [sum_add_distrib,←mul_sum] at hs
  change _ ≤ ((↑R * (a + ((profileKey u X A).map fun k => max 0 (b k - t)).sum) +
    ↑i * t + max 0 t : ℤ):ℝ)
  rw [profileKey,key_map]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sum,Int.cast_max,
    Int.cast_zero,Int.cast_sub]
  linarith only [hh,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) R)]

def tip (n R i : ℕ) (L : List ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) (k : ℕ) :=
  bow R i L (a k) (fun r => b r k) * (Nat.factorial k:ℤ) * Nat.factorial (n-k)

def capTips (n R i : ℕ) (L : List ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) :=
  ((List.range (n+1)).map (tip n R i L a b)).foldr max 0

lemma foldr_le (L : List ℤ) (x : ℤ) (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl|he
    · exact le_max_left _ _
    exact le_max_of_le_right (ih he)

lemma capTips_nn (n R i : ℕ) (L : List ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) :
    0 ≤ capTips n R i L a b := by
  unfold capTips
  generalize List.map _ _ = T
  induction T with
  | nil => exact le_rfl
  | cons a T ih => exact le_max_of_le_right ih

lemma tip_le {n R i k : ℕ} {L : List ℕ} {a : ℕ → ℤ} {b : ℕ → ℕ → ℤ} (hk : k ≤ n) :
    (Nat.factorial n:ℝ) * (bow R i L (a k) (fun r => b r k):ℝ) ≤
      (capTips n R i L a b:ℝ) * (n.choose k:ℝ) := by
  have h : tip n R i L a b k ≤ capTips n R i L a b :=
    foldr_le _ _ (List.mem_map.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩)
  have ht := (Int.cast_le (R := ℝ)).mpr h
  simp only [tip,Int.cast_mul,Int.cast_natCast] at ht
  have he := (Nat.cast_inj (R := ℝ)).mpr (Nat.choose_mul_factorial_mul_factorial hk)
  rw [Nat.cast_mul,Nat.cast_mul] at he
  rw [←he]
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) (n.choose k))]

set_option maxHeartbeats 800000 in
lemma arch_le (n : ℕ) {u : UnitLen} {X R i : ℕ} {L : List ℕ} {A : Parts}
    (hL : profileKey u X A = L)
    (hf : (i:ℝ) ≤ R * (∑ p ∈ A, fraction u X p))
    (hf' : (R:ℝ) * (∑ p ∈ A, fraction u X p) ≤ i+1)
    (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y=1) :
    (Nat.factorial n:ℝ) * (R:ℝ) *
      (homogeneous n a x y +
        ∑ p ∈ A, homogeneous n (b (label u (score X p))) x y * fraction u X p) ≤
      capTips n R i L a b := by
  have hsum : ∑ k ∈ range (n+1), (n.choose k:ℝ)*x^(n-k)*y^k = 1 := by
    have h := add_pow y x n
    rw [add_comm,hxy,one_pow] at h
    rw [h]
    exact sum_congr rfl fun _ _ => by ring
  calc
    _ ≤ ∑ k ∈ range (n+1), (capTips n R i L a b:ℝ) * ((n.choose k:ℝ)*x^(n-k)*y^k) := by
      unfold homogeneous
      simp only [sum_mul]
      rw [sum_comm (s := A),←sum_add_distrib,mul_sum]
      refine sum_le_sum fun k hk => ?_
      have h0 := bow_bound hL hf hf' (a k) (fun r => b r k)
      have h1 := (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (α := ℝ) n.factorial)).trans
        (tip_le (R := R) (i := i) (L := L) (a := a) (b := b)
          (Nat.lt_succ_iff.mp (mem_range.mp hk)))
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ x^(n-k)*y^k by positivity)
      rw [show (∑ p ∈ A, (b (label u (score X p)) k:ℝ) * x^(n-k) * y^k * fraction u X p) =
        (∑ p ∈ A, (b (label u (score X p)) k:ℝ)*fraction u X p) * (x^(n-k)*y^k) by
          rw [sum_mul]
          exact sum_congr rfl fun _ _ => by ring]
      linarith only [h2]
    _ = _ := by rw [←mul_sum,hsum,mul_one]

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

def arch (n j R : ℕ) (L : List ℕ) (M : ℕ → Plane) (i l : ℕ) :=
  let P : ℤ := ↑(j*R)
  capTips (n+1) R i L (project n P l (l+1) P P fun r => (M r).base)
    (fun o => along n P l (l+1) P P M o)

def scaleArch (n j R : ℕ) : ℕ := (n+1).factorial * R * (j*R)^(n+1)

lemma scaleArch_pos (n : ℕ) {j R : ℕ} (hj : 0 < j) (hr : 0 < R) :
    0 < scaleArch n j R := by
  have hf := Nat.factorial_pos (n+1)
  unfold scaleArch
  positivity

set_option maxHeartbeats 900000 in
theorem arch_admits {n j R i l : ℕ} {L : List ℕ} {M : ℕ → Plane} {f : ℝ}
    (hj : 0 < j) (hr : 0 < R)
    (hb : (arch n j R L M i l:ℝ) ≤ (scaleArch n j R:ℝ)*f) :
    Admits n j R L M i l f := by
  intro u X A z hL hi hi' hl hl'
  let P : ℤ := ↑(j*R)
  let x : ℝ := (l:ℝ)+1 - P*z
  let y : ℝ := (P:ℝ)*z - l
  have hp : (P:ℝ) = (↑(j*R):ℝ) := Int.cast_natCast _
  have hx : 0 ≤ x := sub_nonneg.mpr (by rw [hp]; exact hl')
  have hy : 0 ≤ y := sub_nonneg.mpr (by rw [hp]; exact hl)
  have hxy : x+y=1 := by unfold x y; ring
  have hz : ((l:ℤ):ℝ)*x + ((↑l+1:ℤ):ℝ)*y = P*z := by
    rw [Int.cast_add,Int.cast_one,Int.cast_natCast]
    unfold x y
    ring
  have h0 : (P:ℝ)*x+P*y=P*(1:ℝ) := by rw [←mul_add,hxy]
  have h := arch_le (n+1) hL hi hi'
    (project n P l (l+1) P P fun r => (M r).base)
    (fun o => along n P l (l+1) P P M o) hx hy hxy
  have hh := h.trans hb
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < scaleArch n j R by
    exact_mod_cast scaleArch_pos n hj hr)
  refine le_trans (le_of_eq ?_) hh
  simp only [along,homogeneous_project _ _ _ _ _ _ _ _ _ _ _ hz h0 hxy,
    scaleArch,Nat.cast_mul,Nat.cast_pow,mul_one,priceAt,intercept,rate]
  simp only [hp,Nat.cast_mul]
  rw [mul_assoc _ (_ ^ (n+1)), mul_add,mul_sum (s := A)]
  simp only [mul_assoc]

theorem arch_nn (n j R : ℕ) (L : List ℕ) (M : ℕ → Plane) (i l : ℕ) :
    0 ≤ arch n j R L M i l := capTips_nn ..

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

def radix : ℕ := 10^10
def pot : ℕ := 10^17
lemma radix_pos : 0 < radix := by decide +kernel
lemma pot_pos : 0 < pot := by decide +kernel
lemma radix_real : (0:ℝ) < radix := Nat.cast_pos.mpr radix_pos
lemma pot_real : (0:ℝ) < pot := Nat.cast_pos.mpr pot_pos

def purse (d R : ℕ) (L : List ℕ) (i l : ℕ) :=
  d*R*radix - finish R L i l*radix - 4

def stamp (d n j R : ℕ) (L : List ℕ) (M : ℕ → Plane) (i l : ℕ) :=
  (2*radix * (arch n j R L M i l).toNat) /
    (scaleArch n j R * purse d R L i l) + 1

def inBill (lo hi R : ℕ) (L : List ℕ) (i l : ℕ) :=
  lo ≤ finish R L i l ∧ start R L i l < hi

instance (lo hi R : ℕ) (L : List ℕ) (i l : ℕ) : Decidable (inBill lo hi R L i l) := by
  unfold inBill
  infer_instance

def sticker (d n j R lo hi : ℕ) (L : List ℕ) (M : ℕ → Plane) (i l : ℕ) :=
  if inBill lo hi R L i l then stamp d n j R L M i l else 0

def tariff (d n j R lo hi : ℕ) (w : ℝ) (D : Support) (P : ℕ → Bank) : Schedule :=
  fun L i l => (sticker d n j R lo hi L (combined D P L) i l:ℝ) / w

lemma tariff_nn (d n j R lo hi m : ℕ) {w : ℝ} (hw : 0 < w)
    (D Ls : Support) (P : ℕ → Bank) :
    PriceNN R m Ls (tariff d n j R lo hi w D P) :=
  fun _ _ _ _ _ _ => div_nonneg (Nat.cast_nonneg _) hw.le

variable {d n j R i l lo hi : ℕ} {M : ℕ → Plane} {L : List ℕ} {w a b : ℝ}

lemma purse_info (hs : finish R L i l < d*R) :
    0 < purse d R L i l ∧
      (purse d R L i l:ℝ) = ((↑(d*R):ℝ) - (finish R L i l:ℝ))*radix-4 := by
  have h₁ := Nat.mul_le_mul_right radix (show finish R L i l + 1 ≤ d*R from hs)
  rw [Nat.add_mul,one_mul] at h₁
  have hc : 4 < radix := by decide +kernel
  unfold purse
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  ring

lemma stamp_bound (hj : 0 < j) (hr : 0 < R) (hw : 0 < w) (he : (↑(d*R):ℝ)*w = level)
    (hs : finish R L i l < d*R) :
    (arch n j R L M i l:ℝ) ≤ (scaleArch n j R:ℝ) *
      (fee R w (w/radix) L i l * ((stamp d n j R L M i l:ℝ)/w)) := by
  have hp := (purse_info hs).1
  have hz := Nat.mul_pos (scaleArch_pos n hj hr) hp
  have ht : 2*radix * (arch n j R L M i l).toNat ≤
      stamp d n j R L M i l * (scaleArch n j R * purse d R L i l) :=
    le_of_lt ((Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self _))
  have h := (Nat.cast_le (α := ℝ)).mpr ht
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h
  rw [show ((arch n j R L M i l).toNat:ℝ) = (arch n j R L M i l:ℝ) by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (arch_nn ..)],(purse_info hs).2] at h
  have hc := radix_real
  rw [fee,← he]
  field_simp
  linarith only [h]

theorem tariff_covers (n : ℕ) (hj : 0 < j) (hr : 0 < R) (hw : 0 < w)
    (he : (↑(d*R):ℝ)*w = level) (ha : (lo:ℝ)*w ≤ a) (hb : b < (hi:ℝ)*w)
    (hs : hi+2 ≤ d*R) (D Ls : Support) (P : ℕ → Bank) :
    Covers n j R hi a b w (w/radix) D Ls P (tariff d n j R lo hi w D P) := by
  intro L _ i _ l _ hf ht
  have h₁ : lo ≤ finish R L i l := by
    exact_mod_cast (mul_le_mul_iff_left₀ hw).mp (ha.trans hf)
  have h₂ : start R L i l < hi := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hw).mp (ht.trans_lt hb)
  apply arch_admits hj hr
  rw [tariff,sticker,ite_eq_left (show inBill lo hi R L i l from ⟨h₁,h₂⟩)]
  exact stamp_bound hj hr hw he (by unfold finish; omega)

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

def leanAt (m r : ℕ) (L : List ℕ) (a : ℤ) (b : ℕ → ℤ) : ℤ :=
  let t := pivot L m b
  a + (L.map fun k => max 0 (b k - t)).sum + r*t

def leanTip (n m r : ℕ) (L : List ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) (k : ℕ) :=
  leanAt m r L (a k) (fun o => b o k) * (Nat.factorial k:ℤ) * Nat.factorial (n-k)

def ridge (n m r : ℕ) (L : List ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) :=
  let f := leanTip n m r L a b
  ((List.range (n+1)).map f).foldr max (f 0)

def betweenTips (R i : ℕ) (x y : ℤ) :=
  (R:ℤ)*x + (i % R:ℕ)*(y-x) + max 0 (y-x)

lemma ridge_ge {n k : ℕ} (hk : k ≤ n) (m r : ℕ) (L : List ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) :
    leanTip n m r L a b k ≤ ridge n m r L a b := by
  let f := leanTip n m r L a b
  have h : f k ∈ (List.range (n+1)).map f :=
    List.mem_map.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),rfl⟩
  change f k ≤ ((List.range (n+1)).map f).foldr max (f 0)
  generalize (List.range (n+1)).map f = T at *
  induction T with
  | nil => contradiction
  | cons x T ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with he|he
    · exact le_max_of_le_left he.le
    exact le_max_of_le_right (ih he)

lemma betweenTips_mono {R i : ℕ} (hr : 0 < R) {a b x y : ℤ} (ha : a ≤ x) (hb : b ≤ y) :
    betweenTips R i a b ≤ betweenTips R i x y := by
  have he : (↑(i % R):ℤ) < (R:ℤ) := by exact_mod_cast Nat.mod_lt i hr
  have h0 : 0 ≤ (↑(i % R):ℤ) := Int.natCast_nonneg _
  unfold betweenTips
  rw [add_max,add_max]
  apply max_le_max
  · linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ (R:ℤ) - (i % R:ℕ) by omega),
      mul_le_mul_of_nonneg_left hb h0]
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ (R:ℤ) - (i % R:ℕ)-1 by omega),
    mul_le_mul_of_nonneg_left hb (show 0 ≤ (↑(i % R):ℤ)+1 by omega)]

lemma tip_eq_blend (n R i : ℕ) (L : List ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) (k : ℕ) :
    tip n R i L a b k = betweenTips R i (leanTip n (i/R) (i/R) L a b k)
      (leanTip n (i/R) (i/R+1) L a b k) := by
  have hm : (i:ℤ) = (R:ℤ)*(i/R:ℕ) + (i % R:ℕ) := by
    exact_mod_cast (Nat.div_add_mod i R).symm
  let t := pivot L (i/R) (fun o => b o k)
  let c := a k + (L.map fun o => max 0 (b o k - t)).sum
  let d := (Nat.factorial k:ℤ) * (Nat.factorial (n-k):ℤ)
  have hd : 0 ≤ d := by unfold d; positivity
  unfold tip bow betweenTips leanTip leanAt
  dsimp only
  simp only [Nat.cast_add,Nat.cast_one,mul_assoc]
  change ((R:ℤ)*c + i*t + max 0 t)*d =
    R*((c+(↑(i/R):ℤ)*t)*d) + (↑(i % R):ℤ)*
      ((c+((↑(i/R):ℤ)+1)*t)*d - (c+(↑(i/R):ℤ)*t)*d) +
      max 0 ((c+((↑(i/R):ℤ)+1)*t)*d - (c+(↑(i/R):ℤ)*t)*d)
  rw [show (c+((↑(i/R):ℤ)+1)*t)*d - (c+(↑(i/R):ℤ)*t)*d = t*d by ring,
      show max 0 (t*d) = max 0 t*d by rw [max_mul_of_nonneg _ _ hd,zero_mul],hm]
  ring

def viewTips (n R i : ℕ) (L : List ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ → ℤ) :=
  natAt (fun m => max 0 (betweenTips R i (ridge n m m L a b)
    (ridge n m (m+1) L a b))) (i/R)

theorem view_ge (n : ℕ) {R : ℕ} (hr : 0 < R) (i : ℕ) (L : List ℕ) (a : ℕ → ℤ)
    (b : ℕ → ℕ → ℤ) :
    capTips n R i L a b ≤ viewTips n R i L a b := by
  unfold capTips viewTips
  rw [natAt_eq]
  have hh : ∀ t ∈ (List.range (n+1)).map (tip n R i L a b),
      t ≤ betweenTips R i (ridge n (i/R) (i/R) L a b)
        (ridge n (i/R) (i/R+1) L a b) := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    have hs := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
    rw [tip_eq_blend]
    exact betweenTips_mono hr (ridge_ge hs _ _ _ _ _) (ridge_ge hs _ _ _ _ _)
  generalize List.map _ _ = T at *
  induction T with
  | nil => exact le_max_left _ _
  | cons v T ih =>
    rw [List.foldr_cons]
    exact max_le (le_max_of_le_right (hh v (List.mem_cons_self ..)))
      (ih fun t ht => hh t (List.mem_cons_of_mem v ht))

def sketch (n j R : ℕ) (L : List ℕ) (M : ℕ → Plane) (i l : ℕ) :=
  let P : ℤ := ↑(j*R)
  viewTips (n+1) R i L (project n P l (l+1) P P fun r => (M r).base)
    (fun o => along n P l (l+1) P P M o)

def tag (d n j R : ℕ) (L : List ℕ) (M : ℕ → Plane) (i l : ℕ) :=
  (2*radix * (sketch n j R L M i l).toNat) /
    (scaleArch n j R * purse d R L i l) + 1

lemma stamp_le (d n j : ℕ) {R : ℕ} (hr : 0 < R) (L : List ℕ) (M : ℕ → Plane) (i l : ℕ) :
    stamp d n j R L M i l ≤ tag d n j R L M i l := by
  have h : arch n j R L M i l ≤ sketch n j R L M i l := view_ge _ hr _ _ _ _
  exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.mul_le_mul_left _ (Int.toNat_le_toNat h)))

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

def fromTape (T : List ℕ) (n : ℕ) : ℕ :=
  (T[n/32]?.getD 0 >>> (80*(n % 32))) % (2^80)

def changeAt (f : ℕ → ℕ) (n : ℕ) := f (n+1)-f n
def sand (w : ℝ) (f : ℕ → ℕ) (n : ℕ) := (changeAt f n:ℝ)*w/pot

def tapeOK (m n : ℕ) (f : ℕ → ℕ) :=
  (List.range n).all fun i => decide (f i ≤ f (i+1) ∧
    ((radix+4)*pot ≤ radix * changeAt f i ∨
      (m ≤ i ∧ radix+3 < i*radix ∧
        (radix+3) * (f (i+1) - f (i-m)) ≤ i*radix*changeAt f i)))

variable {m n : ℕ} {w : ℝ} {f : ℕ → ℕ}

lemma sand_sum (ht : tapeOK m n f) {i : ℕ} (hi : i ≤ n) (w : ℝ) :
    (∑ r ∈ range i, sand w f r) = ((f i:ℝ)-f 0)*w/pot := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh := (of_decide_eq_true (List.all_eq_true.mp ht i (List.mem_range.mpr hi))).1
    rw [sum_range_succ,ih (by omega),sand,changeAt,Nat.cast_sub hh]
    ring

lemma tapeOK.sound (ht : tapeOK m n f) (hw : 0 < w) :
    DickmanBound m n w (w/radix) (sand w f) := by
  have he := radix_real
  have hp := pot_real
  intro i hi
  obtain ⟨_,hc⟩ := of_decide_eq_true (List.all_eq_true.mp ht i (List.mem_range.mpr hi))
  rcases hc with h|⟨hm,hb,h⟩
  · left
    have ha := (Nat.cast_le (α := ℝ)).mpr h
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul] at ha
    rw [sand]
    field_simp
    linarith only [ha]
  right
  refine ⟨hm,?_,?_⟩
  · have ha := (Nat.cast_lt (α := ℝ)).mpr hb
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul] at ha
    field_simp
    linarith only [ha]
  have hh : ((radix:ℝ)+3)*((f (i+1):ℝ)-f (i-m)) ≤ (i:ℝ)*radix*changeAt f i := by
    have ha := (Nat.cast_le (α := ℝ)).mpr h
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul] at ha
    apply le_trans _ ha
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sub_le_iff_le_add.mpr
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  have hs : (∑ a ∈ Ico (i-m) i, sand w f a) + sand w f i =
      ((f (i+1):ℝ)-f (i-m))*w/pot := by
    rw [sum_Ico_eq_sub _ (Nat.sub_le i m),sub_add_eq_add_sub,←sum_range_succ,
      sand_sum ht hi,sand_sum ht (show i-m ≤ n by omega)]
    ring
  rw [hs,sand]
  field_simp
  linarith only [hh]

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

def lump (R k i l b : ℕ) : ℕ :=
  if l ≤ i ∧ i ≤ l+R then (radix+3)*b / (mesh R k i l * radix) + 1 else 0

def stepAt (R k : ℕ) (L : List ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  ((List.range (width R L)).map fun l => lump R k i l (f l)).sum / (L.count k + 1) + 1

def stack (R : ℕ) : List ℕ → ℕ → ℕ
  | [] => fun _ => pot
  | k::L => natAt (stepAt R k L (stack R L))

def highMass (R : ℕ) (L : List ℕ) (i : ℕ) : ℝ := (stack R L i:ℝ)/pot

lemma lump_ge {R k : ℕ} {w : ℝ} (hr : 0 < R) (hk : 0 < k) (hw : 0 < w)
    (i l b : ℕ) :
    toll R k w (w/radix) i l * ((b:ℝ)/pot) ≤ (lump R k i l b:ℝ)/pot := by
  unfold toll lump
  split
  · have he := radix_real
    have hp := pot_real
    have hm : 0 < mesh R k i l := Nat.add_pos_left (Nat.mul_pos hr hk) _
    have hm' : (0:ℝ) < mesh R k i l := by exact_mod_cast hm
    have hz := Nat.mul_pos hm radix_pos
    have ht : (radix+3)*b ≤ ((radix+3)*b/(mesh R k i l * radix)+1) *
        (mesh R k i l * radix) := le_of_lt ((Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self _))
    have h := (Nat.cast_le (α := ℝ)).mpr ht
    simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.cast_mul] at h ⊢
    field_simp
    linarith only [h]
  simp

lemma range_sum_nat (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,sum_range_succ]

lemma step_ge {R k : ℕ} {w : ℝ} (hr : 0 < R) (hk : 0 < k) (hw : 0 < w)
    (L : List ℕ) (i : ℕ) :
    (∑ l ∈ range (width R L), toll R k w (w/radix) i l * highMass R L l) ≤
      ((L.count k:ℝ)+1) * highMass R (k::L) i := by
  let m := fun l => lump R k i l (stack R L l)
  have ht : (∑ l ∈ range (width R L), m l) ≤ (L.count k+1) * stack R (k::L) i := by
    rw [stack,natAt_eq,stepAt,range_sum_nat,mul_comm]
    exact le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.succ_pos (L.count k))).mp (Nat.lt_succ_self _))
  have h := (Nat.cast_le (α := ℝ)).mpr ht
  rw [Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  refine le_trans (sum_le_sum (s := range (width R L))
    (fun l _ => lump_ge hr hk hw i l (stack R L l))) ?_
  rw [←sum_div, highMass,←mul_div_assoc]
  exact div_le_div_of_nonneg_right h pot_real.le

lemma highMass_bound {R d j : ℕ} {u : UnitLen} {w : ℝ} (hr : 0 < R) (hj : 0 < j)
    (hw : 0 < w) (hu : u.val*d = level) {L : List ℕ}
    (hk : ∀ k ∈ L, j ≤ k ∧ k < d) :
    MacroBound u R w (w/radix) (highMass R) L := by
  induction L with
  | nil =>
    rw [MacroBound,highMass,stack,div_self pot_real.ne']
  | cons k L ih =>
    obtain ⟨he,hk'⟩ := hk k List.mem_cons_self
    have h0 := hj.trans_le he
    refine ⟨h0,?_,ih fun t ht => hk t (List.mem_cons_of_mem _ ht),
      fun i _ => step_ge hr h0 hw L i⟩
    have hc : (k:ℝ)+1 ≤ d := by exact_mod_cast hk'
    exact (mul_le_mul_of_nonneg_left hc u.pos.le).trans
      (by rw [hu]; norm_num [level])

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

def scanSum (a b : ℕ) (f : ℕ → ℕ) :=
  ((List.range (b-a)).map fun t => f (a+t)).sum

lemma scanSum_eq (a b : ℕ) (f : ℕ → ℕ) :
    scanSum a b f = ∑ i ∈ Ico a b, f i := by
  rw [scanSum,range_sum_nat,Finset.sum_Ico_eq_sum_range]

def costLine (d n j R lo hi : ℕ) (L : List ℕ) (M : ℕ → Plane) (l : ℕ) :=
  scanSum (lo - (L.sum*R+l+2)) (min (width R L) (hi-(L.sum*R+l)))
    (fun i => tag d n j R L M i l * stack R L i)

def costRange (d n j R lo hi : ℕ) (f : ℕ → ℕ) (L : List ℕ) (M : ℕ → Plane)
    (a b : ℕ) :=
  scanSum a b fun l => costLine d n j R lo hi L M l * changeAt f l

def cost (d n j R lo hi : ℕ) (f : ℕ → ℕ) (D : Support) (P : ℕ → Bank) (L : List ℕ) :=
  costRange d n j R lo hi f L (combined D P L) 0 hi

def outlay (d n j R lo hi : ℕ) (f : ℕ → ℕ) (D : Support) (P : ℕ → Bank) (Ls : Support) :=
  (Ls.map (cost d n j R lo hi f D P)).sum

variable {d n j R lo hi : ℕ} {L : List ℕ} {M : ℕ → Plane} {w : ℝ}

lemma costLine_ge (hr : 0 < R) (l : ℕ) :
    ∑ i ∈ range (width R L), sticker d n j R lo hi L M i l * stack R L i ≤
      costLine d n j R lo hi L M l := by
  let f := fun i => sticker d n j R lo hi L M i l * stack R L i
  have he : (range (width R L)).filter (fun i => inBill lo hi R L i l) =
      Ico (lo - (L.sum*R+l+2)) (min (width R L) (hi - (L.sum*R+l))) := by
    ext i
    rw [mem_filter,mem_range,mem_Ico,lt_min_iff]
    unfold inBill finish start
    omega
  have hf : (∑ i ∈ range (width R L), f i) =
      ∑ i ∈ (range (width R L)).filter (fun i => inBill lo hi R L i l), f i := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    dsimp only [f]
    split
    · rfl
    next hh => simp only [sticker,ite_eq_right hh,zero_mul]
  rw [costLine,scanSum_eq,← he]
  apply le_trans hf.le
  apply sum_le_sum
  intro i ht
  dsimp only [f]
  rw [sticker,ite_eq_left (mem_filter.mp ht).2]
  exact Nat.mul_le_mul_right _ (stamp_le d n j hr L M i l)

lemma costRange_ge (hr : 0 < R) (f : ℕ → ℕ) :
    (∑ l ∈ range hi, ∑ i ∈ range (width R L),
      sticker d n j R lo hi L M i l * stack R L i * changeAt f l) ≤
      costRange d n j R lo hi f L M 0 hi := by
  rw [costRange,scanSum_eq,Nat.Ico_zero_eq_range]
  exact sum_le_sum fun l _ => by
    rw [←sum_mul]
    exact Nat.mul_le_mul_right _ (costLine_ge hr l)

lemma map_to_sum (Ls : Support) (F : List ℕ → ℕ) :
    (∑ L ∈ Ls.toFinset, F L) ≤ (Ls.map F).sum := by
  induction Ls with
  | nil => simp
  | cons L Ls ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h : L ∈ Ls.toFinset
    · rw [insert_eq_of_mem h]
      exact ih.trans (Nat.le_add_left _ _)
    rw [sum_insert h]
    exact Nat.add_le_add_left ih _

theorem dues_le (hr : 0 < R) (hw : 0 < w) (f : ℕ → ℕ) (D : Support) (P : ℕ → Bank)
    (Ls : Support) :
    dues R hi Ls (tariff d n j R lo hi w D P) (highMass R) (sand w f) ≤
      (outlay d n j R lo hi f D P Ls:ℝ) / (pot:ℝ)^2 := by
  have hp := pot_real
  refine le_trans ?_ (div_le_div_of_nonneg_right
    ((Nat.cast_le (α := ℝ)).mpr (map_to_sum Ls (cost d n j R lo hi f D P))) (sq_nonneg _))
  rw [dues,Nat.cast_sum,sum_div]
  refine sum_le_sum fun L _ => ?_
  rw [sum_comm]
  refine le_trans ?_ (div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr
    (costRange_ge (d := d) (n := n) (j := j) (lo := lo) (hi := hi) (L := L)
      (M := combined D P L) hr f)) (sq_nonneg _))
  simp only [Nat.cast_sum,Nat.cast_mul,sum_div]
  refine sum_le_sum fun l _ => sum_le_sum fun i _ => ?_
  unfold tariff highMass sand
  field_simp
  exact le_rfl

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

def sheet (d j m n : ℕ) (P : ℕ → Bank) (L : List ℕ) :=
  ((List.range (n+1)).map fun r => sEntry d j m r L (P r L)).sum

def proceeds (d j m n : ℕ) (D : Support) (P : ℕ → Bank) :=
  (D.map (sheet d j m n P)).sum

lemma proceeds_le (d : ℕ) {j : ℕ} (hj : 0 < j) (m n : ℕ) (D : Support) (P : ℕ → Bank) :
    (proceeds d j m n D P:ℝ) ≤ income d j m n D P := by
  have he : sheet d j m n P = Lift.tally d j m n P := by
    funext L
    simp only [sheet,sEntry_eq,Lift.tally]
  rw [proceeds,he]
  exact budget_le d hj m n D P

variable {d j m n J Q R lo hi a b e r s : ℕ} {w K : ℝ} {P : ℕ → Bank}
    {u : UnitLen} {f : ℕ → ℕ} {D Ls : Support}

theorem fund (hj : 0 < j) (hr : 0 < R) (hw : 0 < w)
    (hu : u.val*d = level) (hw' : u.val = R*w)
    (he : e < d) (hs : hi+2 ≤ d*R) (ft : tapeOK (j*R) hi f)
    (hf : (outlay d n j R lo hi f D P (cells (d+1) b e j):ℤ) <
      proceeds d j m n D P * (pot:ℤ)^2) :
    ∃ C v, Majorant (w/radix) C v (charge u j R hi w (cells (d+1) b e j)
      (tariff d n j R lo hi w D P)) ∧ v < income d j m n D P := by
  let Ls := cells (d+1) b e j
  have hw₁ : (↑(d*R):ℝ)*w = level := by rw [Nat.cast_mul,mul_assoc,←hw',mul_comm,hu]
  have hp : (hi:ℝ)*w ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show hi ≤ d*R by omega) :
      (hi:ℝ) ≤ ↑(d*R)) hw.le).trans (by rw [hw₁]; norm_num [level])
  have hw₂ : w ≤ 1 :=
    (le_mul_of_one_le_left hw.le (by exact_mod_cast (show 1 ≤ d*R by omega) :
      (1:ℝ) ≤ ↑(d*R))).trans (by rw [hw₁]; norm_num [level])
  have hu₁ : PriceBound u j R hi w (w/radix) Ls (tariff d n j R lo hi w D P)
      (highMass R) (sand w f) := by
    refine ⟨div_pos hw radix_real,?_,hw,hr,hw',hp,tariff_nn _ _ _ _ _ _ _ hw _ _ _,
      ?_,tapeOK.sound ft hw⟩
    · exact (div_le_self hw.le (by norm_num [radix] : (1:ℝ) ≤ radix)).trans hw₂
    intro L hL
    obtain ⟨_,_,hz,hk⟩ := mem_cells.mp hL
    exact highMass_bound hr hj hw hu fun k hk' => ⟨(hk k hk').1,
      ((List.single_le_sum (fun i _ => Nat.zero_le i) k hk').trans hz).trans_lt he⟩
  obtain ⟨C,hC⟩ := hu₁.majorant
  refine ⟨C,_,hC,lt_of_le_of_lt (dues_le hr hw f D P Ls)
    (lt_of_lt_of_le ?_ (proceeds_le d hj m n D P))⟩
  apply (div_lt_iff₀ (pow_pos pot_real 2)).mpr
  exact_mod_cast hf

theorem justify (hj : 0 < j) (hr : 0 < R) (hw : 0 < w)
    (hu : u.val*d = level) (hw' : u.val = R*w)
    (hJ : 0 < J) (hs : 0 < s)
    (ha : Q/(J:ℝ) ≤ a) (ha' : a < (r+1)*j) (hb : e < (b+1)*j)
    (hn : 7/4 < u.val*(Q/(J:ℝ))) (hn' : u.val*(Q/(J:ℝ)) ≤ 9/5)
    (he : u.val*(Q/(J:ℝ)) - level ≤ ((e:ℝ)+1)*u.val)
    (hlo : (lo:ℝ)*w < u.val*(Q/(J:ℝ))-K)
    (hhi : u.val*(Q/(J:ℝ))-level ≤ (hi:ℝ)*w)
    (hhi' : hi+2 ≤ d*R) (hg : guards d j n D P)
    (hv : visibility n j J s Q D P (cells (d+1) r a j)) :
    ∃ N κ : ℝ, 7/4 < N ∧ N < 9/5 ∧ 0 < κ ∧ κ ≤ N - 7/4 ∧
      Bounds u j n D P N K κ (w/radix)
        (charge u j R hi w (cells (d+1) b e j) (tariff d n j R lo hi w D P)) := by
  have hw₁ : (↑(d*R):ℝ)*w = level := by rw [Nat.cast_mul,mul_assoc,←hw',mul_comm,hu]
  obtain ⟨η,hη,hfull⟩ := near D P n hu hj (by positivity : (0:ℝ) ≤ Q/(J:ℝ)) ha ha'
    (visibility_sound hj hJ hs hv)
  let t := u.val * (Q/(J:ℝ))
  let κ := min η (min (t-7/4) (t-K-lo*w)) / 3
  have hκ : 0 < κ := div_pos (lt_min hη (lt_min (sub_pos.mpr hn) (sub_pos.mpr hlo))) (by norm_num)
  have hh : 3*κ ≤ η ∧ 3*κ ≤ t-7/4 ∧ 3*κ ≤ t-K-lo*w := by
    unfold κ
    rw [show ∀ x : ℝ, 3*(x/3)=x by intro; ring]
    exact ⟨min_le_left _ _,le_trans (min_le_right ..) (min_le_left ..),
      le_trans (min_le_right ..) (min_le_right ..)⟩
  change t ≤ 9/5 at hn'
  have ht : t-κ-level < (hi:ℝ)*w := by change t-level ≤ _ at hhi; linarith only [hhi,hκ]
  refine ⟨t-κ,κ,by linarith only [hh.2.1,hκ],by linarith only [hn',hκ],hκ,
    by linarith only [hh.2.1,hκ],fun X A _ ha => guards_long hu hg X A ha,?_,?_⟩
  · intro X U h₁ h₂
    exact hfull X U (by change t-η ≤ _; linarith only [hh.1,hκ,h₁])
      (by change _ ≤ t; linarith only [h₂,hκ])
  intro X T h₁ h₂
  have hc := tariff_covers (lo := lo) n hj hr hw hw₁ le_rfl ht hhi' D (cells (d+1) b e j) P
  exact hc.bound (tariff_nn _ _ _ _ _ _ _ hw _ _ _) hu hb hw hw'
    (by change t-level ≤ _ at he; linarith only [he,hκ])
    (by unfold level; linarith only [hn',hκ]) ht
    (by linarith only [hh.2.2,h₁]) h₂

theorem certify {i p Dlen : ℕ} (hu : u.val*d = level)
    (hj : 0 < j) (hr : 0 < R) (hw : 0 < w) (hw' : u.val = R*w)
    (hJ : 0 < J) (hs : 0 < s)
    (ha : Q/(J:ℝ) ≤ a) (ha' : a < (r+1)*j) (hb : e < (b+1)*j)
    (hn : 7/4 < u.val*(Q/(J:ℝ))) (hn' : u.val*(Q/(J:ℝ)) ≤ 9/5)
    (he : u.val*(Q/(J:ℝ))-level ≤ ((e:ℝ)+1)*u.val)
    (hlo : (lo:ℝ)*w < u.val*(Q/(J:ℝ))-K)
    (hhi : u.val*(Q/(J:ℝ))-level ≤ (hi:ℝ)*w)
    (hhi' : hi+2 ≤ d*R) (hed : e < d) (hK : 1 < K)
    (hp : 0 < p) (hi' : (i:ℝ) < K*p) (hm : Even m)
    (hs' : reduction j m Dlen ≤ 1/2)
    (hg : guards d j n (support d j Dlen) P)
    (hv : visibility n j J s Q (support d j Dlen) P (cells (d+1) r a j))
    (ft : tapeOK (j*R) hi f)
    (hf : (outlay d n j R lo hi f (support d j Dlen) P (cells (d+1) b e j):ℤ) <
      proceeds d j m n (support d j Dlen) P * (pot:ℤ)^2) : Shared.Common i p := by
  obtain ⟨N,κ,hN,hN',hk,hk',hb'⟩ := justify hj hr hw hu hw' hJ hs ha ha' hb hn hn'
    he hlo hhi hhi' hg hv
  obtain ⟨C,v,hc,hv'⟩ := fund hj hr hw hu hw' hed hhi' ft hf
  obtain ⟨A,hA,δ,hδ,ha⟩ := hb'.density hc hN hN' hk hk' hj hm hu (support_regular hs') hv'
  exact Shared.common_of_density A hA hK hp hi' hδ ha

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

lemma paint_zero (j H m r : ℕ) (L : List ℕ) (b : ℕ → ℤ) (h : ∀ i ∈ L, b i = 0) :
    sPaint j H m r L 0 b = fun _ _ => 0 := by
  induction L with
  | nil => simp [sPaint]
  | cons i L ih =>
    funext a n
    have hh := ih fun k hk => h k (List.mem_cons_of_mem i hk)
    simp [sPaint,direct_eq,hh,h i List.mem_cons_self,iAxis]

def safeEntry (d j m r : ℕ) (L : List ℕ) (p : Plane) : ℤ :=
  if p.base = 0 ∧ (L.all fun k => decide (p.slope k = 0)) = true then 0
  else sEntry d j m r L p

lemma safeEntry_eq (d j m r : ℕ) (L : List ℕ) (p : Plane) :
    safeEntry d j m r L p = sEntry d j m r L p := by
  unfold safeEntry
  split
  next h =>
    have hh : ∀ k ∈ L, p.slope k = 0 :=
      fun k hk => of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
    have hp : (L.map (fun k => max 0 (-p.slope k))) = L.map (fun _ => (0:ℤ)) := by
      exact List.map_congr_left fun k hk => by simp [hh k hk]
    have hz : reserve j m p L = 0 := by simp [reserve,h.1,intDebt,hp]
    have hv := paint_zero j (valueTop m r L) m r L (fun k => (den j:ℤ)^m * p.slope k)
      (fun k hk => by simp [hh k hk])
    rw [sEntry,hz,hv]
    simp
  rfl

def quickSheet (d j m n : ℕ) (P : ℕ → Bank) (L : List ℕ) :=
  ((List.range (n+1)).map fun r => safeEntry d j m r L (P r L)).sum

def quickBank (d j m n : ℕ) (D : Support) (P : ℕ → Bank) :=
  (D.map (quickSheet d j m n P)).sum

lemma quickBank_eq (d j m n : ℕ) (D : Support) (P : ℕ → Bank) :
    quickBank d j m n D P = proceeds d j m n D P := by
  have h : quickSheet d j m n P = sheet d j m n P := by
    funext L
    simp only [quickSheet,sheet,safeEntry_eq]
  rw [quickBank,h,proceeds]

lemma vis_append {n j J s Q : ℕ} {D L₁ L₂ : Support} {P : ℕ → Bank}
    (h₁ : visibility n j J s Q D P L₁) (h₂ : visibility n j J s Q D P L₂) :
    visibility n j J s Q D P (L₁ ++ L₂) := by
  simp only [visibility] at h₁ h₂ ⊢
  rw [List.all_append,h₁,h₂]
  rfl

lemma cost_join {d n j R lo hi : ℕ} {f : ℕ → ℕ} {L : List ℕ} {M : ℕ → Plane}
    {a b c x y : ℕ} (ha : a ≤ b) (hb : b ≤ c)
    (hx : costRange d n j R lo hi f L M a b = x)
    (hy : costRange d n j R lo hi f L M b c = y) :
    costRange d n j R lo hi f L M a c = x+y := by
  rw [←hx,←hy]
  simp only [costRange,scanSum_eq]
  exact (sum_Ico_consecutive _ ha hb).symm

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

lemma consecutive (k : ℕ) (L : List ℕ) (g : List ℕ → ℤ) (r : ℕ) :
    foldSubs (List.replicate r k ++ L) g =
      ∑ i ∈ range (r+1), (r.choose i:ℤ) *
        foldSubs L (fun T => g (List.replicate i k ++ T)) := by
  induction r generalizing g with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,foldSubs,ih,ih]
    rw [Finset.sum_range_succ' _ (r+1)]
    simp only [Nat.succ_eq_add_one, Nat.choose_succ_succ,Nat.cast_add,add_mul,
      Finset.sum_add_distrib, List.replicate_succ,List.cons_append]
    rw [Finset.sum_range_succ' _ r]
    rw [Finset.sum_range_succ (fun i => (r.choose (i+1) : ℤ) *
      foldSubs L (fun T => g (k :: (List.replicate i k ++ T)))) r]
    simp [List.replicate_succ]
    abel

def gather (k r : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(k,r)]
  | i::L => if k=i then gather k (r+1) L else (k,r) :: gather i 1 L

def spread : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (k,r)::cs => List.replicate r k ++ spread cs

theorem spread_gather (L : List ℕ) (k r : ℕ) :
    spread (gather k r L) = List.replicate r k ++ L := by
  induction L generalizing k r with
  | nil => simp [gather,spread]
  | cons i L ih =>
    rw [gather]
    split
    next h =>
      rw [ih,List.replicate_add,List.append_assoc]
      simp [h]
    rw [spread,ih]
    simp

def runs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | k::L => gather k 1 L

lemma spread_runs (L : List ℕ) : spread (runs L) = L := by
  cases L <;> simp [runs,spread,spread_gather]

def tallyRuns : List (ℕ × ℕ) → (List ℕ → ℤ) → ℤ
  | [],g => g []
  | (k,r)::cs,g =>
    if r = 1 then tallyRuns cs g + tallyRuns cs (fun T => g (k::T))
    else ((List.range (r+1)).map (fun i =>
        (r.choose i:ℤ)*tallyRuns cs (fun T => g (List.replicate i k ++ T)))).sum

lemma tallyRuns_eq (A : List (ℕ × ℕ)) (g : List ℕ → ℤ) :
    tallyRuns A g = foldSubs (spread A) g := by
  induction A generalizing g with
  | nil => rfl
  | cons p A ih =>
    obtain ⟨k,r⟩ := p
    rw [tallyRuns,spread]
    split
    next h => subst r; rw [ih,ih]; simp [foldSubs]
    rw [map_sum_eq,consecutive]
    simp_rw [ih]

def quickCombine (P : Bank) (L : List ℕ) : Plane where
  base := tallyRuns (runs L) (fun T => (P T).base)
  slope i := tallyRuns (runs (L.erase i)) (fun T => (P (bump i T)).slope i)

lemma quickCombine_eq (P : Bank) (L : List ℕ) :
    quickCombine P L = combine P L := by
  simp only [quickCombine,combine,tallyRuns_eq,spread_runs]

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

def dash (n j J s Q : ℕ) (D : Support) (P : ℕ → Bank) (Ls : Support) :=
  Ls.all fun L => faces n j J 1 Q L (combined D P L) ||
      faces n j J s Q L (combined D P L)

theorem dash_sound {n j J s Q : ℕ} (hj : 0 < j) (hJ : 0 < J) (hs : 0 < s)
    {D Ls : Support} {P : ℕ → Bank} (h : dash n j J s Q D P Ls) :
    ∀ L ∈ Ls, Strict n j (Q/(J:ℝ)) L (combined D P L) := by
  intro L hL
  have ht := List.all_eq_true.mp h L hL
  simp only [Bool.or_eq_true] at ht
  rcases ht with h₁|h₂
  · exact faces_sound hj hJ (by decide : 0 < 1) h₁
  exact faces_sound hj hJ hs h₂

lemma dash_append {n j J s Q : ℕ} {D L₁ L₂ : Support} {P : ℕ → Bank}
    (h₁ : dash n j J s Q D P L₁) (h₂ : dash n j J s Q D P L₂) :
    dash n j J s Q D P (L₁ ++ L₂) := by
  simp only [dash] at h₁ h₂ ⊢
  rw [List.all_append,h₁,h₂]
  rfl

variable {d j m n J Q R lo hi a b e r s : ℕ} {w K : ℝ} {P : ℕ → Bank}
    {u : UnitLen} {f : ℕ → ℕ} {D Ls : Support}
theorem dash_justify (hj : 0 < j) (hr : 0 < R) (hw : 0 < w)
    (hu : u.val*d = level) (hw' : u.val = R*w)
    (hJ : 0 < J) (hs : 0 < s)
    (ha : Q/(J:ℝ) ≤ a) (ha' : a < (r+1)*j) (hb : e < (b+1)*j)
    (hn : 7/4 < u.val*(Q/(J:ℝ))) (hn' : u.val*(Q/(J:ℝ)) ≤ 9/5)
    (he : u.val*(Q/(J:ℝ)) - level ≤ ((e:ℝ)+1)*u.val)
    (hlo : (lo:ℝ)*w < u.val*(Q/(J:ℝ))-K)
    (hhi : u.val*(Q/(J:ℝ))-level ≤ (hi:ℝ)*w)
    (hhi' : hi+2 ≤ d*R) (hg : guards d j n D P)
    (hv : dash n j J s Q D P (cells (d+1) r a j)) :
    ∃ N κ : ℝ, 7/4 < N ∧ N < 9/5 ∧ 0 < κ ∧ κ ≤ N - 7/4 ∧
      Bounds u j n D P N K κ (w/radix)
        (charge u j R hi w (cells (d+1) b e j) (tariff d n j R lo hi w D P)) := by
  have hw₁ : (↑(d*R):ℝ)*w = level := by rw [Nat.cast_mul,mul_assoc,←hw',mul_comm,hu]
  obtain ⟨η,hη,hfull⟩ := near D P n hu hj (by positivity : (0:ℝ) ≤ Q/(J:ℝ)) ha ha'
    (dash_sound hj hJ hs hv)
  let t := u.val * (Q/(J:ℝ))
  let κ := min η (min (t-7/4) (t-K-lo*w)) / 3
  have hκ : 0 < κ := div_pos (lt_min hη (lt_min (sub_pos.mpr hn) (sub_pos.mpr hlo))) (by norm_num)
  have hh : 3*κ ≤ η ∧ 3*κ ≤ t-7/4 ∧ 3*κ ≤ t-K-lo*w := by
    unfold κ
    rw [show ∀ x : ℝ, 3*(x/3)=x by intro; ring]
    exact ⟨min_le_left _ _,le_trans (min_le_right ..) (min_le_left ..),
      le_trans (min_le_right ..) (min_le_right ..)⟩
  change t ≤ 9/5 at hn'
  have ht : t-κ-level < (hi:ℝ)*w := by change t-level ≤ _ at hhi; linarith only [hhi,hκ]
  refine ⟨t-κ,κ,by linarith only [hh.2.1,hκ],by linarith only [hn',hκ],hκ,
    by linarith only [hh.2.1,hκ],fun X A _ ha => guards_long hu hg X A ha,?_,?_⟩
  · intro X U h₁ h₂
    exact hfull X U (by change t-η ≤ _; linarith only [hh.1,hκ,h₁])
      (by change _ ≤ t; linarith only [h₂,hκ])
  intro X T h₁ h₂
  have hc := tariff_covers (lo := lo) n hj hr hw hw₁ le_rfl ht hhi' D (cells (d+1) b e j) P
  exact hc.bound (tariff_nn _ _ _ _ _ _ _ hw _ _ _) hu hb hw hw'
    (by change t-level ≤ _ at he; linarith only [he,hκ])
    (by unfold level; linarith only [hn',hκ]) ht
    (by linarith only [hh.2.2,h₁]) h₂

theorem dash_certify {i p Dlen : ℕ} (hu : u.val*d = level)
    (hj : 0 < j) (hr : 0 < R) (hw : 0 < w) (hw' : u.val = R*w)
    (hJ : 0 < J) (hs : 0 < s)
    (ha : Q/(J:ℝ) ≤ a) (ha' : a < (r+1)*j) (hb : e < (b+1)*j)
    (hn : 7/4 < u.val*(Q/(J:ℝ))) (hn' : u.val*(Q/(J:ℝ)) ≤ 9/5)
    (he : u.val*(Q/(J:ℝ))-level ≤ ((e:ℝ)+1)*u.val)
    (hlo : (lo:ℝ)*w < u.val*(Q/(J:ℝ))-K)
    (hhi : u.val*(Q/(J:ℝ))-level ≤ (hi:ℝ)*w)
    (hhi' : hi+2 ≤ d*R) (hed : e < d) (hK : 1 < K)
    (hp : 0 < p) (hi' : (i:ℝ) < K*p) (hm : Even m)
    (hs' : reduction j m Dlen ≤ 1/2)
    (hg : guards d j n (support d j Dlen) P)
    (hv : dash n j J s Q (support d j Dlen) P (cells (d+1) r a j))
    (ft : tapeOK (j*R) hi f)
    (hf : (outlay d n j R lo hi f (support d j Dlen) P (cells (d+1) b e j):ℤ) <
      proceeds d j m n (support d j Dlen) P * (pot:ℤ)^2) : Shared.Common i p := by
  obtain ⟨N,κ,hN,hN',hk,hk',hb'⟩ := dash_justify hj hr hw hu hw' hJ hs ha ha' hb hn hn'
    he hlo hhi hhi' hg hv
  obtain ⟨C,v,hc,hv'⟩ := fund hj hr hw hu hw' hed hhi' ft hf
  obtain ⟨A,hA,δ,hδ,ha⟩ := hb'.density hc hN hN' hk hk' hj hm hu (support_regular hs') hv'
  exact Shared.common_of_density A hA hK hp hi' hδ ha


end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

def premium (step w A B D : ℕ) :=
  (A-B)*w*step / (4*D) + 1

lemma premium_ge {D : ℕ} (hD : 0 < D) (step w A B : ℕ) :
    (A-B)*w*step ≤ 4*D * premium step w A B D :=
  by
    rw [premium,Nat.mul_comm (4*D)]
    exact le_of_lt ((Nat.div_lt_iff_lt_mul (by omega : 0 < 4*D)).mp (Nat.lt_succ_self _))

lemma divided_chord {w u v step D A B t : ℕ}
    (hw' : w = u+v) (hD : 0 < D)
    (h : w*t ≤ v*(A*(D+v*step+u*step)) + u*(B*D)) :
    w*(t/(D+v*step)+1) ≤ v*A + u*B + w*(premium step w A B D + 1) := by
  let E := premium step w A B D
  let d := D+v*step
  have hd : 0 < d := Nat.add_pos_left hD _
  have ha : A ≤ B+(A-B) := by omega
  have h₁ : 4*u*v ≤ w*w := by
    rw [hw']
    rcases le_total u v with h|h <;> nlinarith [Nat.mul_le_mul h h]
  have h₂ : u*v*step*(A-B) ≤ w*E*d := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    calc
      _ = (4*u*v)*(step*(A-B)) := by ring
      _ ≤ w*w*(step*(A-B)) := Nat.mul_le_mul_right _ h₁
      _ = w*((A-B)*w*step) := by ring
      _ ≤ w*(4*D*E) := Nat.mul_le_mul_left _ (premium_ge hD _ _ _ _)
      _ = 4*(w*E*D) := by ring
      _ ≤ _ := by unfold d; gcongr; omega
  have h₃ : w*t ≤ (v*A + u*B + w*E)*d := by
    apply le_trans h
    have h₄ := Nat.mul_le_mul_left (u*v*step) ha
    unfold d at h₂ ⊢
    nlinarith only [h₂,h₄]
  have h₅ : w*(t/d) ≤ v*A + u*B + w*E :=
    Nat.le_of_mul_le_mul_right
      (by rw [mul_assoc]; exact le_trans (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) h₃) hd
  simpa only [d,E,Nat.mul_add,Nat.mul_one,← Nat.add_assoc] using Nat.add_le_add_right h₅ w

lemma between_affine {R i a b : ℕ} (x y : ℤ) (hai : a ≤ i) (hib : i ≤ b)
    (he : a/R = b/R) :
    ((b-a : ℕ):ℤ) * betweenTips R i x y =
      ((b-i : ℕ):ℤ) * betweenTips R a x y +
      ((i-a : ℕ):ℤ) * betweenTips R b x y := by
  have hi : i/R = b/R := le_antisymm (Nat.div_le_div_right hib)
    (by rw [← he]; exact Nat.div_le_div_right hai)
  unfold betweenTips
  have hl (k : ℕ) (e : k/R=b/R) : ((k % R : ℕ):ℤ) = (k:ℤ) - R*(b/R : ℕ) := by
    have h1 := Nat.mod_add_div k R
    rw [e] at h1
    exact eq_sub_of_add_eq (by exact_mod_cast h1)
  rw [hl i hi, hl a he, hl b rfl, Nat.cast_sub (hai.trans hib),
    Nat.cast_sub hib,Nat.cast_sub hai]
  ring

lemma sketch_chord {n j R i a b l : ℕ} (L : List ℕ) (M : ℕ → Plane)
    (hai : a ≤ i) (hib : i ≤ b) (he : a/R = b/R) :
    (b-a) * (sketch n j R L M i l).toNat ≤
      (b-i) * (sketch n j R L M a l).toNat +
      (i-a) * (sketch n j R L M b l).toNat := by
  have hi : i/R = b/R := le_antisymm (Nat.div_le_div_right hib)
    (by rw [← he]; exact Nat.div_le_div_right hai)
  unfold sketch viewTips
  simp only [natAt_eq,he,hi]
  have hc (x y : ℤ) :
      (b-a) * (max 0 (betweenTips R i x y)).toNat ≤
      (b-i) * (max 0 (betweenTips R a x y)).toNat +
      (i-a) * (max 0 (betweenTips R b x y)).toNat := by
    by_cases h : betweenTips R i x y ≤ 0
    · simp [max_eq_left h]
    rw [max_eq_right (by omega : 0 ≤ betweenTips R i x y)]
    apply (Nat.cast_le (α := ℤ)).mp
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      Int.toNat_of_nonneg (by omega : 0 ≤ betweenTips R i x y), between_affine x y hai hib he]
    exact add_le_add (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _))
      (mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _))
  exact hc _ _

lemma purse_slide {d R i b l : ℕ} (L : List ℕ) (hib : i ≤ b)
    (hd : 0 < purse d R L b l) :
    purse d R L i l = purse d R L b l + (b-i)*radix := by
  unfold purse finish start at hd ⊢
  unfold radix at hd ⊢
  omega

def surcharge (d n j R : ℕ) (L : List ℕ) (M : ℕ → Plane) (a b l : ℕ) :=
  premium (scaleArch n j R * radix) (b-a) (tag d n j R L M a l) (tag d n j R L M b l)
    (scaleArch n j R * purse d R L b l) + 1

theorem tag_chord {d n j R i a b l : ℕ} (L : List ℕ) (M : ℕ → Plane)
    (hai : a ≤ i) (hib : i ≤ b) (he : a/R = b/R)
    (hd : 0 < scaleArch n j R * purse d R L b l) :
    (b-a)*tag d n j R L M i l ≤
      (b-i)*tag d n j R L M a l + (i-a)*tag d n j R L M b l +
      (b-a)*surcharge d n j R L M a b l := by
  let C := fun t => 2*radix * (sketch n j R L M t l).toNat
  let S := scaleArch n j R
  let D := S * purse d R L b l
  let E := S * radix
  let T := fun t => tag d n j R L M t l
  have hh : 0 < purse d R L b l := Nat.pos_of_mul_pos_left hd
  have he' : S * purse d R L i l = D + (b-i)*E := by
    rw [purse_slide L hib hh]; dsimp [D,E]; ring
  have hc : (b-a)*C i ≤ (b-i)*C a + (i-a)*C b := by
    have h₀ := Nat.mul_le_mul_left (2*radix) (sketch_chord (n := n) (j := j) (l := l) L M hai hib he)
    dsimp only [C]
    linarith only [h₀]
  have hs : C b ≤ T b * D := le_of_lt ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _))
  have ht : C a ≤ T a * (D+(b-i)*E+(i-a)*E) := by
    rw [← he']
    have hv : S*purse d R L a l = S*purse d R L i l + (i-a)*E := by
      have hu := Nat.pos_of_mul_pos_left (show 0 < S*purse d R L i l from
        by rw [he']; exact Nat.add_pos_left hd _)
      rw [purse_slide L hai hu]; dsimp [E]; ring
    rw [← hv]
    have hp : 0 < S*purse d R L a l := by rw [hv,he']; exact Nat.add_pos_left (Nat.add_pos_left hd _) _
    exact le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _))
  have hfinal := divided_chord (t := C i) (by omega : b-a = i-a+(b-i)) hd
      (hc.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ht) (Nat.mul_le_mul_left _ hs)))
  rw [← he'] at hfinal
  exact hfinal

end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

def preMass (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => preMass w t + w t

lemma preMass_eq (w : ℕ → ℕ) (i : ℕ) :
    preMass w i = ∑ k ∈ range i, w k := by
  induction i with
  | zero => simp [preMass]
  | succ i ih => rw [preMass, ih,sum_range_succ]

def chunk (w : ℕ → ℕ) (a b : ℕ) :=
  natAt (preMass w) (b+1) - natAt (preMass w) a

lemma chunk_eq (w : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    chunk w a b = ∑ t ∈ Ico a (b+1), w t := by
  have h := Finset.sum_range_add_sum_Ico w (show a ≤ b+1 by omega)
  rw [chunk,natAt_eq,natAt_eq,preMass_eq,preMass_eq,← h,Nat.add_sub_cancel_left]

def batch (w t : ℕ → ℕ) (a b e : ℕ) :=
  let m := chunk w a b
  let p := chunk (fun i => i * w i) a b
  ((b*m-p)*t a + (p-a*m)*t b)/(b-a) + m*e

lemma batch_ge (w t : ℕ → ℕ) {a b e : ℕ} (hab : a < b)
    (h : ∀ i, a ≤ i → i ≤ b → (b-a)*t i ≤ (b-i)*t a + (i-a)*t b + (b-a)*e) :
    (∑ i ∈ Ico a (b+1), t i * w i) ≤ batch w t a b e := by
  let I := Ico a (b+1)
  let m := ∑ i ∈ I, w i
  let p := ∑ i ∈ I, i*w i
  have hu : (∑ i ∈ I, (b-i)*w i) = b*m-p := by
    have hu₁ : (∑ i ∈ I, (b-i)*w i) + p = b*m := by
      unfold p m
      rw [← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun i hi => by
        rw [← add_mul,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_Ico.mp hi).2)]
    omega
  have hv : (∑ i ∈ I, (i-a)*w i) = p-a*m := by
    have hv₁ : (∑ i ∈ I, (i-a)*w i) + a*m = p := by
      unfold p m
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i hi => by
        rw [← add_mul,Nat.sub_add_cancel (mem_Ico.mp hi).1]
    omega
  have h₁ : (b-a)*(∑ i ∈ I, t i * w i) ≤
      (b*m-p)*t a + (p-a*m)*t b + (b-a)*(m*e) := by
    rw [← hu, ← hv, ← mul_assoc (b-a) m e]
    unfold m
    simp only [mul_sum,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hl := Nat.mul_le_mul_right (w i) (h i (mem_Ico.mp hi).1 (Nat.le_of_lt_succ (mem_Ico.mp hi).2))
    nlinarith only [hl]
  rw [batch,chunk_eq w hab.le,chunk_eq _ hab.le]
  let r := ∑ i ∈ I, t i * w i
  change r ≤ ((b*m-p)*t a+(p-a*m)*t b)/(b-a)+m*e
  let c := (b*m-p)*t a+(p-a*m)*t b
  have h₂ : (b-a)*(r-m*e) ≤ c := by
    rw [Nat.mul_sub]
    exact Nat.sub_le_iff_le_add.mpr h₁
  have h₃ := (Nat.le_div_iff_mul_le (by omega : 0 < b-a)).mpr
    (show (r-m*e)*(b-a) ≤ c by rw [Nat.mul_comm]; exact h₂)
  exact Nat.sub_le_iff_le_add.mp h₃

def hop (R q a b : ℕ) :=
  min b (min (a+q) ((a/R+1)*R))

def stride (w t : ℕ → ℕ) (fee : ℕ → ℕ → ℕ) (R q b : ℕ) : ℕ → ℕ → ℕ
  | 0,a => scanSum a b (fun i => t i * w i)
  | x+1,a =>
    if a < b then
      let c := hop R q a b
      if a+1 < c ∧ a/R = (c-1)/R then
        batch w t a (c-1) (fee a (c-1)) + stride w t fee R q b x c
      else t a * w a + stride w t fee R q b x (a+1)
    else 0

theorem stride_ge (w t : ℕ → ℕ) (fee : ℕ → ℕ → ℕ) (R q b : ℕ)
    (ht : ∀ i a c : ℕ, a ≤ i → i ≤ c → a/R = c/R → c < b →
      (c-a)*t i ≤ (c-i)*t a + (i-a)*t c + (c-a)*fee a c)
    (fuel a : ℕ) :
    scanSum a b (fun i => t i * w i) ≤ stride w t fee R q b fuel a := by
  simp only [scanSum_eq]
  induction fuel generalizing a with
  | zero => rw [stride,scanSum_eq]
  | succ x ih =>
    rw [stride]
    split
    next h =>
      dsimp only
      split
      next h1 =>
        let c := hop R q a b
        have hc : c ≤ b := min_le_left _ _
        have he : a+1 < c := h1.1
        have h0 := batch_ge w t (show a < c-1 by omega)
          (fun i hL hR => ht i a (c-1) hL hR h1.2 (by omega))
        rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at h0
        rw [← sum_Ico_consecutive (fun i => t i * w i) (show a ≤ c by omega) hc]
        exact Nat.add_le_add h0 (ih c)
      rw [Finset.sum_eq_sum_Ico_succ_bot h]
      exact Nat.add_le_add_left (ih (a+1)) _
    next h => rw [Finset.Ico_eq_empty (by omega),sum_empty]


end Lift
end Profile

namespace Profile
namespace Lift
open Columns Sift
open Columns.Grid

def nimbleLine (d n j R lo hi q : ℕ) (L : List ℕ) (M : ℕ → Plane) (l : ℕ) :=
  let b := min (width R L) (hi-(L.sum*R+l))
  stride (stack R L) (fun i => tag d n j R L M i l) (fun a c => surcharge d n j R L M a c l)
    R q b (width R L) (lo - (L.sum*R+l+2))

def nimbleRange (d n j R lo hi q : ℕ) (f : ℕ → ℕ) (L : List ℕ) (M : ℕ → Plane)
    (a b : ℕ) :=
  scanSum a b fun l => nimbleLine d n j R lo hi q L M l * changeAt f l

def nimble (d n j R lo hi q : ℕ) (f : ℕ → ℕ) (D : Support) (P : ℕ → Bank) (L : List ℕ) :=
  nimbleRange d n j R lo hi q f L (combined D P L) 0 hi

def debit (d n j R lo hi q : ℕ) (f : ℕ → ℕ) (D : Support) (P : ℕ → Bank) (Ls : Support) :=
  (Ls.map (nimble d n j R lo hi q f D P)).sum

variable {d n j R lo hi q : ℕ} {f : ℕ → ℕ} {L : List ℕ} {M : ℕ → Plane}

theorem coverLine (hj : 0 < j) (hr : 0 < R) (h : hi+2 ≤ d*R) (l : ℕ) :
    costLine d n j R lo hi L M l ≤ nimbleLine d n j R lo hi q L M l := by
  unfold costLine nimbleLine
  apply stride_ge
  intro i a c ha hc he ht
  apply tag_chord L M ha hc he
  apply Nat.mul_pos (scaleArch_pos _ hj hr)
  have ht' := (lt_min_iff.mp ht).2
  unfold purse finish start radix
  omega

lemma coverExpense (hj : 0 < j) (hr : 0 < R) (h : hi+2 ≤ d*R)
    (D : Support) (P : ℕ → Bank) (Ls : Support) :
    outlay d n j R lo hi f D P Ls ≤ debit d n j R lo hi q f D P Ls := by
  induction Ls with
  | nil => exact le_rfl
  | cons i Ls ih =>
    change cost d n j R lo hi f D P i + outlay d n j R lo hi f D P Ls ≤
      nimble d n j R lo hi q f D P i + debit d n j R lo hi q f D P Ls
    apply Nat.add_le_add _ ih
    rw [cost,nimble,costRange,nimbleRange,scanSum_eq,scanSum_eq]
    exact sum_le_sum fun l _ => Nat.mul_le_mul_right _ (coverLine hj hr h l)

lemma debit_join {a b c x y : ℕ} (ha : a ≤ b) (hb : b ≤ c)
    (hx : nimbleRange d n j R lo hi q f L M a b = x)
    (hy : nimbleRange d n j R lo hi q f L M b c = y) :
    nimbleRange d n j R lo hi q f L M a c = x+y := by
  rw [←hx,←hy]
  simp only [nimbleRange,scanSum_eq]
  exact (sum_Ico_consecutive _ ha hb).symm

lemma debit_append {D U V : Support} {P : ℕ → Bank} {x y : ℕ}
    (hu : debit d n j R lo hi q f D P U = x)
    (hv : debit d n j R lo hi q f D P V = y) :
    debit d n j R lo hi q f D P (U ++ V) = x+y := by
  rw [←hu,←hv,debit,List.map_append,List.sum_append]
  rfl

lemma debit_solo {D : Support} {P : ℕ → Bank} {x : ℕ}
    (hx : nimble d n j R lo hi q f D P L = x) :
    debit d n j R lo hi q f D P [L] = x := by
  simp only [debit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,hx]
end Lift
end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
