import Conjectures.Goldbach.DswStepPerturbedSawinSum.Combinatorics
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Spectral
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Cancellation
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Charges
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Theta
import Conjectures.Goldbach.DswStepPerturbedSawinSum.SingleRow
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Coordinates
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Cartier
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Traces

/- RankBudget -/
section
open Finset
noncomputable section
namespace Fruit.Rank

variable {n r m d L : ℕ}

def positiveRank (m : ℕ) (H : ℕ → ℕ → ℕ) (h : ℕ) : ℕ :=
  ∑ i ∈ range m, H h (i+1)

def totalRank (m : ℕ) (H : ℕ → ℕ → ℕ) (h : ℕ) : ℕ :=
  ∑ i ∈ range (m+1), H h i

def RankData (r m d L : ℕ) (H D : ℕ → ℕ → ℕ) : Prop :=
  ∀ h ≤ L, D h 0 = 0 ∧ D h (m+1) = 0 ∧
    ∀ i ≤ m, chainRank r m d h i = H h i + D h i + D h (i+1)

lemma boundaries_cancel (D : ℕ → ℕ) (m : ℕ) :
    (∑ i ∈ range (m+1), (-1 : ℤ)^i * ((D i : ℤ) + D (i+1))) =
      D 0 + (-1 : ℤ)^m * D (m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

lemma RankData.euler_eq {H D : ℕ → ℕ → ℕ} (hC : RankData r m d L H D)
    (hd : d < m-1) {h : ℕ} (hh : h ≤ L) :
    euler r m d h = ∑ i ∈ range (m+1), (-1 : ℤ)^i * H h i := by
  obtain ⟨h0, h1, hsum⟩ := hC h hh
  have he := boundaries_cancel (D h) m
  rw [h0, h1, Nat.cast_zero, mul_zero, add_zero] at he
  rw [euler_chain hd]
  conv_rhs => rw [← add_zero (∑ i ∈ range (m+1), (-1 : ℤ)^i * H h i), ← he]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [hsum i (Nat.le_of_lt_succ (mem_range.mp hi))]
  push_cast
  ring

lemma top_le (H : ℕ → ℕ → ℕ) (m h : ℕ) (x : ℤ)
    (he : x = ∑ i ∈ range (m+1), (-1 : ℤ)^i * H h i) :
    H h 0 ≤ x.natAbs + positiveRank m H h := by
  rw [sum_range_succ', pow_zero, one_mul] at he
  have ht : (∑ i ∈ range m, (-1 : ℤ)^(i+1) * H h (i+1)).natAbs ≤
      positiveRank m H h := by
    have hh := Finset.abs_sum_le_sum_abs
      (fun i => (-1 : ℤ)^(i+1) * H h (i+1)) (range m)
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      Nat.abs_cast] at hh
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs, positiveRank, Nat.cast_sum]
    exact hh
  omega

theorem RankData.total_le {H D : ℕ → ℕ → ℕ} (hC : RankData r m d L H D)
    (hd : d < m-1) {h : ℕ} (hh : h ≤ L) :
    totalRank m H h ≤ (euler r m d h).natAbs + 2 * positiveRank m H h := by
  have ht := top_le H m h _ (hC.euler_eq hd hh)
  rw [totalRank, sum_range_succ']
  unfold positiveRank at *
  omega

theorem rank_le {B E : ℕ → ℕ} (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1)
    (hb : ∀ h ≤ L, B h ≤ (euler r m d h).natAbs + 2 * E h) :
    (∑ h ∈ range (L+1), B h) ≤ weight r m d + 2 * ∑ h ∈ range (L+1), E h := by
  calc
    _ ≤ ∑ h ∈ range (L+1), ((euler r m d h).natAbs + 2 * E h) :=
      sum_le_sum fun h hh => hb h (Nat.le_of_lt_succ (mem_range.mp hh))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact Nat.add_le_add_right (euler_weight hm hr hd _) _

theorem mass_cutoff {c R : ℕ} (B : ℕ → ℕ) (hc : R ≤ c * (L+1)) :
    Nuclear.mass c R B ≤ R * ∑ h ∈ range (L+1), B h := by
  let f (h : ℕ) := B h * (R - c * h)
  have hs : (∑ h ∈ range (R+L+1), f h) = ∑ h ∈ range (L+1), f h := by
    symm
    apply sum_subset (range_mono (by omega))
    intro i _ hi
    rw [mem_range] at hi
    have hle := hc.trans (Nat.mul_le_mul_left c (by omega : L+1 ≤ i))
    simp [f, Nat.sub_eq_zero_of_le hle]
  calc
    Nuclear.mass c R B ≤ ∑ h ∈ range (R+L+1), f h :=
      sum_le_sum_of_subset (range_mono (by omega : R ≤ R+L+1))
    _ ≤ _ := by
      rw [hs, mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_comm R]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem euler_slope (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1) (c R : ℕ) :
    Nuclear.mass c R (fun h => (euler r m d h).natAbs) ≤ R * weight r m d := by
  rw [Nuclear.mass]
  calc
    _ ≤ ∑ h ∈ range R, R * (euler r m d h).natAbs := by
      apply sum_le_sum
      intro h _
      rw [mul_comm R]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (euler_weight hm hr hd R)

def heightLimit (s : ℕ) : ℕ := (s+1)/2+2

lemma height_spec (s : ℕ) :
    s+3 ≤ 2 * heightLimit s ∧ heightLimit s ≤ s+3 := by
  unfold heightLimit
  omega

theorem mass_bounds {B : ℕ → ℕ} {s K : ℕ}
    (hb : (∑ h ∈ range (heightLimit s + 1), B h) ≤ K) :
    Nuclear.mass 2 (s+3) B ≤ (s+3) * K ∧
      2 * Nuclear.mass 1 (heightLimit s) B ≤ (s+3) * (2*K) := by
  have hs := height_spec s
  constructor
  · exact (mass_cutoff B (by omega : s+3 ≤ 2 * (heightLimit s + 1))).trans
      (Nat.mul_le_mul_left _ hb)
  · have h := mass_cutoff B (by omega : heightLimit s ≤ 1 * (heightLimit s + 1))
    rw [mul_left_comm (s+3) 2 K]
    exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul hs.2 hb))

theorem polynomial_budget {C P : ℕ} {B E : ℕ → ℕ}
    (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1) (hn : 2*(1+2*C) ≤ n+1)
    (hb : ∀ h ≤ heightLimit (r-m), B h ≤ (euler r m d h).natAbs + 2 * E h)
    (hp : (∑ h ∈ range (heightLimit (r-m)+1), E h) ≤
      C * (n+1)^P * weight r m d) :
    2 * (∑ h ∈ range (heightLimit (r-m)+1), B h) ≤
      (n+1)^(P+1) * weight r m d := by
  have hw : weight r m d ≤ (n+1)^P * weight r m d :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos n))
  have h := rank_le hm hr hd hb
  calc
    _ ≤ 2 * ((n+1)^P * weight r m d + 2 * (C * (n+1)^P * weight r m d)) :=
      Nat.mul_le_mul_left _ (h.trans (Nat.add_le_add hw (Nat.mul_le_mul_left _ hp)))
    _ = 2 * (1+2*C) * ((n+1)^P * weight r m d) := by ring
    _ ≤ (n+1) * ((n+1)^P * weight r m d) := Nat.mul_le_mul_right _ hn
    _ = _ := by rw [pow_succ]; ring

theorem RankData.slope_budget {H D : ℕ → ℕ → ℕ} {B : ℕ → ℕ} {C P : ℕ}
    (hC : RankData r m d (heightLimit (r-m)) H D)
    (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1) (hn : 2*(1+2*C) ≤ n+1)
    (hb : ∀ h ≤ heightLimit (r-m), B h ≤ totalRank m H h)
    (hp : (∑ h ∈ range (heightLimit (r-m)+1), positiveRank m H h) ≤
      C * (n+1)^P * weight r m d) :
    Nuclear.mass 2 (r-m+3) B ≤ (r-m+3) * ((n+1)^(P+1) * weight r m d) ∧
      2 * Nuclear.mass 1 (heightLimit (r-m)) B ≤
        (r-m+3) * ((n+1)^(P+1) * weight r m d) := by
  have hsum := polynomial_budget hm hr hd hn
    (fun h hh => (hb h hh).trans (hC.total_le hd hh)) hp
  have h := mass_bounds (B := B) (s := r-m) le_rfl
  exact ⟨h.1.trans (Nat.mul_le_mul_left _ (by omega)), h.2.trans (Nat.mul_le_mul_left _ hsum)⟩

lemma window_short {q : ℝ} (hw : window q n r d m) (hn : 1000 ≤ n) : d < m-1 := by
  obtain ⟨_, _, _, u, v, ⟨_, huv, _, hcut, _⟩, _, hdu, hmv⟩ := hw
  rw [abs_le] at hdu hmv
  have hh : 7 * (u+v) ≤ 6 := by linarith
  have h := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) n)
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hdm : d+1 < m := by
    exact_mod_cast (show (d : ℝ)+1 < m by linarith)
  omega

theorem RankData.euler_sum {H D : ℕ → ℕ → ℕ} (hC : RankData r m d L H D)
    (hm : 2 ≤ m) (hr : m ≤ r) (hd : d < m-1) :
    (∑ h ∈ range (L+1), (∑ i ∈ range (m+1), (-1 : ℤ)^i * H h i).natAbs) ≤
      weight r m d := by
  apply le_trans _ (euler_weight hm hr hd (L+1))
  apply sum_le_sum
  intro h hh
  rw [hC.euler_eq hd (Nat.le_of_lt_succ (mem_range.mp hh))]

theorem RankData.window_slope {q : ℝ} {H D : ℕ → ℕ → ℕ} {B : ℕ → ℕ}
    (hC : RankData r m d (heightLimit (r-m)) H D)
    (hw : window q n r d m) (hn : 1000 ≤ n)
    (hb : ∀ h ≤ heightLimit (r-m), B h ≤ totalRank m H h)
    (hp : (∑ h ∈ range (heightLimit (r-m)+1), positiveRank m H h) ≤
      16 * (n+1)^3 * weight r m d) :
    Nuclear.mass 2 (r-m+3) B ≤ (r-m+3) * ((n+1)^4 * weight r m d) ∧
      2 * Nuclear.mass 1 (heightLimit (r-m)) B ≤
        (r-m+3) * ((n+1)^4 * weight r m d) :=
  hC.slope_budget (C := 16) (P := 3) hw.1 hw.2.1 (window_short hw hn)
    (by omega) hb hp

open PowerSeries

/- The signed rank within a column layer counts one shared parameter
monomial. The sign of the column direction itself is kept separate. -/
def layerTerm (r b d a h t : ℕ) : ℤ :=
  coeff h ((b.choose t : PowerSeries ℤ) *
    (wedgeCount (b+1) (t+a) d (X : PowerSeries ℤ) *
      symCount (b+1) (t+a) (r-d) (X : PowerSeries ℤ)) *
    geom 1 ^ (b+1))

lemma ordered_alternating (r b d a h : ℕ) :
    orderedEuler r b d a h =
      ∑ t ∈ range (b+1), (-1 : ℤ)^t * layerTerm r b d a h t := by
  rw [orderedEuler, cutHilbert_expand, sum_mul, map_sum]
  apply sum_congr rfl
  intro t _
  have hs : (-1 : PowerSeries ℤ)^t = C ((-1 : ℤ)^t) := by
    rw [map_pow, map_neg, map_one]
  rw [hs, mul_assoc (C _) _ (_ * _), mul_assoc (C _), coeff_C_mul, layerTerm]

def layerCell (b a h t : ℕ) (u v : ℕ × ℕ) : ℕ :=
  if u.2 + v.2 ≤ h then
    b.choose t * (wedgeMultiplicity (b+1) (t+a) u.1 u.2 *
      symMultiplicity (b+1) (t+a) v.1 v.2) *
        Nat.multichoose (b+1) (h-(u.2+v.2))
  else 0

private lemma wedge_piece (m t : ℕ) (u : ℕ × ℕ) :
    (((m-t).choose u.1 : PowerSeries ℤ) *
        (if t = 0 then (-X) ^ u.2 else X ^ u.2 * ((t-1).choose u.2 : PowerSeries ℤ))) =
      (wedgeMultiplicity m t u.1 u.2 : PowerSeries ℤ) *
        (if t = 0 then (-1) ^ u.2 else 1) * X ^ u.2 := by
  unfold wedgeMultiplicity
  have hs : (-X : PowerSeries ℤ) ^ u.2 = (-1)^u.2 * X ^ u.2 := by
    rw [← mul_pow, neg_one_mul]
  rw [hs]
  split <;> push_cast <;> ring

private lemma sym_piece (m t : ℕ) (v : ℕ × ℕ) :
    ((Nat.multichoose (m-t) v.1 : PowerSeries ℤ) *
        (if t = 0 then (-X)^v.2 * (Nat.choose 1 v.2 : PowerSeries ℤ)
         else X^v.2 * (Nat.multichoose (t-1) v.2 : PowerSeries ℤ))) =
      (symMultiplicity m t v.1 v.2 : PowerSeries ℤ) *
        (if t = 0 then (-1) ^ v.2 else 1) * X ^ v.2 := by
  unfold symMultiplicity
  have hs : (-X : PowerSeries ℤ) ^ v.2 = (-1)^v.2 * X ^ v.2 := by
    rw [← mul_pow, neg_one_mul]
  rw [hs]
  split <;> push_cast <;> ring

lemma layerTerm_cells (r b d a h t : ℕ) :
    layerTerm r b d a h t =
      ∑ u ∈ antidiagonal d, ∑ v ∈ antidiagonal (r-d),
        (if t+a = 0 then (-1 : ℤ)^(u.2+v.2) else 1) * layerCell b a h t u v := by
  rw [layerTerm, wedgeCount, symCount, sum_mul, mul_sum, sum_mul, map_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_sum, mul_sum, sum_mul, map_sum]
  apply sum_congr rfl
  intro v _
  rw [wedge_piece, sym_piece]
  let w := wedgeMultiplicity (b+1) (t+a) u.1 u.2
  let y := symMultiplicity (b+1) (t+a) v.1 v.2
  have he :
      (b.choose t : PowerSeries ℤ) * ((w : PowerSeries ℤ) *
        (if t+a = 0 then (-1)^u.2 else 1) * X^u.2 *
        ((y : PowerSeries ℤ) * (if t+a = 0 then (-1)^v.2 else 1) * X^v.2)) =
      C (if t+a = 0 then (-1 : ℤ)^(u.2+v.2) else 1) *
        (((b.choose t * (w*y) : ℕ) : PowerSeries ℤ) * X^(u.2+v.2)) := by
    split
    · rw [map_pow, map_neg, map_one]
      simp only [Nat.cast_mul, pow_add]
      ring
    · rw [map_one]
      simp only [Nat.cast_mul, pow_add]
      ring
  rw [he, mul_assoc, mul_assoc, coeff_C_mul, coeff_natCast_mul, coeff_X_pow_mul',
    coeff_geom_pow, one_pow, one_mul, layerCell]
  split_ifs <;> simp [w, y]

lemma layerTerm_nonneg (r b d a h t : ℕ) (ht : 0 < t+a) :
    0 ≤ layerTerm r b d a h t := by
  rw [layerTerm_cells]
  apply sum_nonneg
  intro u _
  apply sum_nonneg
  intro v _
  rw [ite_eq_right ht.ne', one_mul]
  exact Int.natCast_nonneg _

/- At a fixed height let D t be the rank of the outgoing boundary.
An exact positive part leaves only the ordinary quotient in degree zero. -/
def ExactCut (r b d a h n : ℕ) (D : ℕ → ℕ) : Prop :=
  D 0 = 0 ∧ D (b+1) = 0 ∧ ∀ t ≤ b,
    layerTerm r b d a h t = ((D t : ℤ) + D (t+1)) + (if t = 0 then (n : ℤ) else 0)

theorem ExactCut.rank_eq {r b d a h n : ℕ} {D : ℕ → ℕ} (he : ExactCut r b d a h n D) :
    orderedEuler r b d a h = n := by
  obtain ⟨h0,h1,hd⟩ := he
  have hc : (∑ i ∈ range (b+1), (-1 : ℤ)^i * ((D i : ℤ) + D (i+1))) = 0 := by
    rw [boundaries_cancel, h0, h1, Nat.cast_zero, mul_zero, add_zero]
  rw [ordered_alternating]
  calc
    _ = ∑ t ∈ range (b+1), ((-1 : ℤ)^t * ((D t : ℤ) + D (t+1)) +
          (if t = 0 then (n : ℤ) else 0)) := by
      apply sum_congr rfl
      intro t ht
      rw [hd t (Nat.le_of_lt_succ (mem_range.mp ht)), mul_add]
      by_cases hz : t = 0 <;> simp [hz]
    _ = _ := by rw [sum_add_distrib, hc]; simp

theorem ExactCut.rank_le {r b d a h n : ℕ} {D : ℕ → ℕ}
    (he : ExactCut r b d a h n D) (hr : b < r) (hd : d < b) (ha : a ≤ 1) :
    n ≤ columnBound r b d := by
  apply Int.ofNat_le.mp
  rw [← he.rank_eq]
  interval_cases a
  · exact (left_bounds hr hd h).2
  · exact (right_bounds hr.le hd.le h).2

section

open Module
variable {F : Type*} [Field F] {V : ℕ → Type*}
  [∀ t, AddCommGroup (V t)] [∀ t, Module F (V t)] [∀ t, FiniteDimensional F (V t)]

theorem exactCut_of_maps {b a h : ℕ} (f : ∀ t, V (t+1) →ₗ[F] V t)
    (htop : f b = 0)
    (hex : ∀ t < b, LinearMap.ker (f t) = LinearMap.range (f (t+1)))
    (hdim : ∀ t ≤ b, layerTerm r b d a h t = (finrank F (V t) : ℤ)) :
    ∃ D, ExactCut r b d a h (finrank F (V 0 ⧸ LinearMap.range (f 0))) D := by
  let D : ℕ → ℕ := fun t => if t = 0 then 0 else finrank F (LinearMap.range (f (t-1)))
  have ds (t : ℕ) : D (t+1) = finrank F (LinearMap.range (f t)) := by
    simp [D]
  have h0 : D 0 = 0 := by simp [D]
  refine ⟨D, h0, ?_, ?_⟩
  · rw [ds, htop]
    simp
  · intro t ht
    rw [hdim t ht, ds]
    cases t with
    | zero =>
      have hz := (LinearMap.range (f 0)).finrank_quotient_add_finrank
      rw [h0, ite_eq_left rfl]
      omega
    | succ t =>
      have hx := (f t).finrank_range_add_finrank_ker
      rw [hex t (by omega)] at hx
      rw [ds, ite_eq_right (Nat.succ_ne_zero t)]
      omega

theorem ordered_homology_bound {b a h : ℕ} (hr : b < r) (hd : d < b) (ha : a ≤ 1)
    (f : ∀ t, V (t+1) →ₗ[F] V t)
    (htop : f b = 0)
    (hex : ∀ t < b, LinearMap.ker (f t) = LinearMap.range (f (t+1)))
    (hdim : ∀ t ≤ b, layerTerm r b d a h t = (finrank F (V t) : ℤ)) :
    finrank F (V 0 ⧸ LinearMap.range (f 0)) ≤ columnBound r b d := by
  obtain ⟨D,hD⟩ := exactCut_of_maps f htop hex hdim
  exact hD.rank_le hr hd ha

end

/- The flag enumeration also gives the same constant. A zero occupancy
has zero contribution, so the sum can include all weak compositions. -/
lemma slot_coeff (n : ℕ) :
    coeff n (X * geom (1 : ℤ) ^ 2) = (n : ℤ) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_geom_pow, one_pow, one_mul, Nat.multichoose_two]

theorem all_slots {r b : ℕ} (hr : b ≤ r) :
    (∑ u ∈ finsuppAntidiag (range b) r, ∏ i ∈ range b, u i) =
      Nat.multichoose (b+b) (r-b) := by
  have hc := PowerSeries.coeff_pow b r (X * geom (1 : ℤ) ^ 2)
  rw [mul_pow, ← pow_mul, two_mul, coeff_X_pow_mul', ite_eq_left hr, coeff_geom_pow,
    one_pow, one_mul] at hc
  simp only [slot_coeff] at hc
  exact_mod_cast hc.symm

theorem marked_slots {r b : ℕ} (hr : b ≤ r) (d : ℕ) :
    (∑ _mark ∈ (range b).powersetCard d,
      ∑ u ∈ finsuppAntidiag (range b) r, ∏ i ∈ range b, u i) = columnBound r b d := by
  rw [sum_const, card_powersetCard, card_range, smul_eq_mul, all_slots hr, columnBound]

def endpoint (r m d : ℕ) : ℕ :=
  m * (r-m+2) * columnBound r (m-1) d

theorem cut_sum_le {r m d a : ℕ} (hr : m ≤ r) (hd : d < m-1) (ha : a ≤ 1)
    (N : Fin m → ℕ → ℕ)
    (he : ∀ j h, h ≤ r-m+1 → ∃ D, ExactCut r (m-1) d a h (N j h) D) :
    (∑ j, ∑ h ∈ range (r-m+2), N j h) ≤ endpoint r m d := by
  calc
    _ ≤ ∑ _j : Fin m, ∑ _h ∈ range (r-m+2), columnBound r (m-1) d := by
      apply sum_le_sum
      intro j _
      apply sum_le_sum
      intro h hh
      rw [mem_range] at hh
      obtain ⟨D,hD⟩ := he j h (by omega)
      exact hD.rank_le (by omega) hd ha
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, card_range, card_univ, Fintype.card_fin,
        endpoint, mul_assoc, Nat.cast_id]

theorem endpoint_budget {q : ℝ} {n r m d : ℕ}
    (hw : window q n r d m) (hn : 7 ≤ n) :
    2 * endpoint r m d ≤ (n+1)^3 * weight r m d := by
  have hr : r ≤ 2*n := by
    obtain ⟨_, _, _, _, _, _, hh, _⟩ := hw
    rw [abs_le] at hh
    exact_mod_cast (show (r : ℝ) ≤ 2 * n by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hm := hw.2.1
  have hc := columnBound_le_weight hw.1 hm d
  rw [endpoint, ← mul_assoc]
  apply Nat.mul_le_mul _ hc
  calc
    _ ≤ 2*(2*(n+1)*(2*(n+1))) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul (by omega) (by omega)
    _ = 8*(n+1)^2 := by ring
    _ ≤ (n+1)*(n+1)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem ordered_budget {q : ℝ} {n r m d : ℕ}
    (hw : window q n r d m) (hn : 1000 ≤ n)
    (N : ℕ → Fin m → ℕ → ℕ)
    (he : ∀ a ≤ 1, ∀ j h, h ≤ r-m+1 → ∃ D, ExactCut r (m-1) d a h (N a j h) D) :
    (∑ a ∈ range 2, ∑ j, ∑ h ∈ range (r-m+2), N a j h) ≤
      (n+1)^3 * weight r m d := by
  apply le_trans _ (endpoint_budget hw (by omega))
  have h := window_short hw hn
  calc
    _ ≤ ∑ _a ∈ range 2, endpoint r m d := by
      apply sum_le_sum
      intro a ha
      rw [mem_range] at ha
      exact cut_sum_le hw.2.1 h (by omega : a ≤ 1) (N a) (he a (by omega))
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

theorem ordered_disc {p : ℕ} [Fact p.Prime] {S q : ℝ} {n r m d : ℕ} {T : ℕ → ℤ}
    (hw : window q n r d m) (hn : 7 ≤ n) (hs : 1 ≤ S)
    (ht : Decimation.Disc p S (r-m) (2 * endpoint r m d) T) :
    Decimation.Disc p S (r-m) ((n+1)^3 * weight r m d) T := by
  intro j hj
  have h : 1 ≤ (S^j)^(r-m+3) := one_le_pow₀ (one_le_pow₀ hs)
  exact Nuclear.relax (ht j hj) (zero_le_one.trans h) le_rfl
    (pow_le_pow_right₀ h (endpoint_budget hw hn))

end Fruit.Rank
end
end

/- NuclearStages -/
section
open Module Dwork Finset
open scoped Classical
noncomputable section
namespace Fruit.Nuclear

section FilteredRank

variable {K X : Type} [Field K] [AddCommGroup X] [Module K X]

def Within (U : Submodule K X) (n : ℕ) : Prop :=
  FiniteDimensional K U ∧ finrank K U ≤ n

theorem Within.zero : Within (⊥ : Submodule K X) 0 := ⟨inferInstance,by simp⟩

theorem Within.sub {U V : Submodule K X} {n : ℕ} (h : Within V n)
    (hu : U ≤ V) : Within U n := by
  have hf := h.1
  exact ⟨FiniteDimensional.of_injective (Submodule.inclusion hu)
    (Submodule.inclusion_injective _),(Submodule.finrank_mono hu).trans h.2⟩

theorem Within.sup {U V : Submodule K X} {m n : ℕ}
    (hu : Within U m) (hv : Within V n) : Within (U ⊔ V) (m+n) := by
  obtain ⟨hf,hm⟩ := hu
  obtain ⟨hg,hn⟩ := hv
  refine ⟨inferInstance,?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

theorem Within.sum {I : Type} (s : Finset I) (U : I → Submodule K X)
    (n : I → ℕ) (h : ∀ i, Within (U i) (n i)) : Within (s.sup U) (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Within.zero (K := K) (X := X))
  | @insert i s hi ih =>
    rw [Finset.sup_insert,Finset.sum_insert hi]
    exact (h i).sup ih

/- A symbolic boundary need only land in the previous height.
   The number of additional dimensions is then bounded by the
   homogeneous degree zero homology. -/
theorem Within.layer {Y Z : Type} [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] [FiniteDimensional K Y]
    {U V : Submodule K X} {m n : ℕ} (hu : Within U m)
    (D : Z →ₗ[K] Y) (F : Y →ₗ[K] X)
    (he : ∀ z, F (D z) ∈ U) (hc : V ≤ U ⊔ F.range)
    (hr : finrank K (Y ⧸ D.range) ≤ n) : Within V (m+n) := by
  let g := U.mkQ.comp F
  have hd : D.range ≤ g.ker := by
    rintro _ ⟨z,rfl⟩
    change U.mkQ (F (D z)) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact he z
  have hker := Submodule.finrank_mono hd
  have hD := D.range.finrank_quotient_add_finrank
  have hg := g.finrank_range_add_finrank_ker
  have heq : F.range.map U.mkQ = g.range := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨F y,⟨y,rfl⟩,rfl⟩
  have hdim := quotient_dimension F.range U
  rw [heq,inf_comm] at hdim
  obtain ⟨hf,hU⟩ := hu
  refine Within.sub (V := U ⊔ F.range) ⟨inferInstance,?_⟩ hc
  have h := Submodule.finrank_sup_add_finrank_inf_eq U F.range
  omega

def LayerCost (U V : Submodule K X) (c : ℕ) : Prop :=
  ∀ n, Within U n → Within V (n+c)

theorem ordered_layer {r m d a h : ℕ} (hr : m ≤ r) (hd : d < m-1) (ha : a ≤ 1)
    {Y : ℕ → Type} [∀ t, AddCommGroup (Y t)] [∀ t, Module K (Y t)]
    [∀ t, FiniteDimensional K (Y t)] {U V : Submodule K X}
    (D : ∀ t, Y (t+1) →ₗ[K] Y t) (F : Y 0 →ₗ[K] X)
    (he : ∀ z, F (D 0 z) ∈ U) (hc : V ≤ U ⊔ F.range)
    (htop : D (m-1) = 0)
    (hex : ∀ t < m-1, (D t).ker = (D (t+1)).range)
    (hdim : ∀ t ≤ m-1, Rank.layerTerm r (m-1) d a h t = (finrank K (Y t) : ℤ)) :
    LayerCost U V (Rank.columnBound r (m-1) d) := by
  intro n hn
  exact hn.layer (D 0) F he hc
    (Rank.ordered_homology_bound (r := r) (by omega) hd ha D htop hex hdim)

def lowSum {m : ℕ} (U : Fin m → ℕ → Submodule K X) (h : ℕ) :=
  Finset.univ.sup (fun i => U i h)

theorem ordered_low {r m d : ℕ} (U : Fin m → ℕ → Submodule K X)
    (hzero : ∀ i, U i 0 = ⊥)
    (hstep : ∀ i h, h ≤ r-m+1 → LayerCost (U i h) (U i (h+1)) (Rank.columnBound r (m-1) d)) :
    Within (lowSum U (r-m+2)) (Rank.endpoint r m d) := by
  let c := Rank.columnBound r (m-1) d
  have hi (i : Fin m) (n : ℕ) (hn : n ≤ r-m+2) : Within (U i n) (n*c) := by
    induction n with
    | zero =>
      rw [hzero,zero_mul]
      exact Within.zero
    | succ n ih =>
      rw [Nat.succ_mul]
      exact hstep i n (by omega) _ (ih (by omega))
  have hx := Within.sum univ (fun i => U i (r-m+2)) (fun _ => (r-m+2)*c)
    (fun i => hi i _ le_rfl)
  simpa only [lowSum,Rank.endpoint,c,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_assoc] using hx

end FilteredRank

section Phases

variable {p : ℕ} [Fact p.Prime] {r : ℂ_[p]} {b d e : ℕ}
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ_[p] X]
variable [AddCommGroup Y] [Module ℂ_[p] Y] [AddCommGroup Z] [Module ℂ_[p] Z]

/- A path may change the ambient type, the closed relation space and
   the set of low coordinates at every step. -/
def PathBound (D : Disk ℂ_[p] X) (E : Disk ℂ_[p] Y) (T : X →ₗ[ℂ_[p]] Y)
    (r : ℂ_[p]) (b d : ℕ) : Prop :=
  ∀ n (j : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] X),
    (D.preimage j).travel (E.preimage (T.comp j)) r b d

variable {D : Disk ℂ_[p] X} {E : Disk ℂ_[p] Y} {F : Disk ℂ_[p] Z}
variable {T : X →ₗ[ℂ_[p]] Y} {S : Y →ₗ[ℂ_[p]] Z}

theorem PathBound.start (D : Disk ℂ_[p] X) (r : ℂ_[p]) (b : ℕ) :
    PathBound D D LinearMap.id r b 0 := fun _ j => Disk.stationary (D.preimage j) r b

theorem PathBound.single (h : Passage D (E.preimage T) r b) :
    PathBound D E T r b 1 := by
  intro n j M hm
  rw [pow_one]
  exact h n j M hm

theorem PathBound.comp (g : PathBound E F S r b e) (f : PathBound D E T r b d) :
    PathBound D F (S.comp T) r b (d+e) := by
  intro n j A ha
  obtain ⟨B,hB,h₁⟩ := f n j A ha
  obtain ⟨C,hC,h₂⟩ := g n (T.comp j) B hB
  refine ⟨C,hC,?_⟩
  rw [pow_add,mul_pow,mul_pow]
  calc
    _ = ‖A.det‖ * (‖r‖^d)^(Fintype.card (Fin n)) * (‖r‖^e)^(Fintype.card (Fin n)) := by ring
    _ ≤ ‖B.det‖ * (‖r‖^d)^b * (‖r‖^e)^(Fintype.card (Fin n)) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = ‖B.det‖ * (‖r‖^e)^(Fintype.card (Fin n)) * (‖r‖^d)^b := by ring
    _ ≤ ‖C.det‖ * (‖r‖^e)^b * (‖r‖^d)^b :=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by ring

theorem PathBound.finish {I : Type} {w : I → PosReal}
    {W : Submodule ℂ_[p] (WeightedC0 p I w)} [IsClosed (W : Set (WeightedC0 p I w))]
    {A : Module.End ℂ_[p] (WeightedC0 p I w ⧸ W)}
    (h : PathBound (quotientDisk W) (quotientDisk W) A r b d) :
    HasBudget A (‖r‖^d) b := by
  intro n j hj U hu
  have hd : ((quotientDisk W).preimage j).regular :=
    regular_of_norm _ j hj (fun x => quotientDisk_mem W (j x))
  have he := (h n j).det hd U (fun x hx => by
    change (quotientDisk W).mem (j (U.mulVec x))
    rw [← hu]
    exact hx)
  simpa only [Fintype.card_fin] using he

end Phases

section Quotients

variable {p : ℕ} [Fact p.Prime] {I J : Type} {w : I → PosReal} {v : J → PosReal}
variable {X Y : Type} [AddCommGroup X] [Module ℂ_[p] X]
variable [AddCommGroup Y] [Module ℂ_[p] Y]
variable {F : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v}
variable {U : Submodule ℂ_[p] (WeightedC0 p I w)} {V : Submodule ℂ_[p] (WeightedC0 p J v)}

theorem respects_closure (h : ∀ x ∈ U, F x ∈ V) :
    U.topologicalClosure ≤ V.topologicalClosure.comap F.toLinearMap := by
  have hsub : (U : Set (WeightedC0 p I w)) ⊆ F ⁻¹' closure (V : Set (WeightedC0 p J v)) :=
    fun x hx => subset_closure (h x hx)
  exact fun _ hx => closure_minimal hsub (isClosed_closure.preimage F.continuous) hx

theorem respects_relations
    (D : X →ₗ[ℂ_[p]] WeightedC0 p I w) (E : Y →ₗ[ℂ_[p]] WeightedC0 p J v)
    (hd : ∀ x, ∃ y, F (D x) = E y) (hg : ∀ x ∈ U, F x ∈ V) :
    (D.range ⊔ U).topologicalClosure ≤
      (E.range ⊔ V).topologicalClosure.comap F.toLinearMap := by
  apply respects_closure
  intro x hx
  obtain ⟨_,⟨a,rfl⟩,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y,hy⟩ := hd a
  rw [map_add,hy]
  exact Submodule.mem_sup.mpr ⟨_,⟨y,rfl⟩,_,hg _ hb,rfl⟩

theorem quotient_path_step {r : ℂ_[p]} {b : ℕ}
    (s : Finset J) (hr : 1 ≤ ‖r‖) (hc : ∀ j, rowSup F j ≤ 1)
    (ht : ∀ j ∉ s, rowSup F j * ‖r‖ ≤ 1)
    (hf : U ≤ V.comap F.toLinearMap)
    (L : Submodule ℂ_[p] (WeightedC0 p J v ⧸ V))
    (hl : Within L b) (he : ∀ y, V.mkQ (truncProj s y) ∈ L) :
    PathBound (quotientDisk U) (quotientDisk V) (U.mapQ V F.toLinearMap hf) r b 1 := by
  have := hl.1
  apply PathBound.single
  exact weighted_passage (W := U) (V := V) (F := F)
    LinearMap.id (U.mapQ V F.toLinearMap hf) s hr hc ht
    (fun x y hy => by
      change U.mkQ y = x at hy
      rw [← hy]
      rfl) L hl.2 he

theorem ordered_path_step {r : ℂ_[p]} {n m d : ℕ}
    (s : Finset J) (hr : 1 ≤ ‖r‖) (hc : ∀ j, rowSup F j ≤ 1)
    (ht : ∀ j ∉ s, rowSup F j * ‖r‖ ≤ 1)
    (hf : U ≤ V.comap F.toLinearMap)
    (L : Fin m → ℕ → Submodule ℂ_[p] (WeightedC0 p J v ⧸ V))
    (hz : ∀ i, L i 0 = ⊥)
    (hs : ∀ i h, h ≤ n-m+1 → LayerCost (L i h) (L i (h+1)) (Rank.columnBound n (m-1) d))
    (he : ∀ y, V.mkQ (truncProj s y) ∈ lowSum L (n-m+2)) :
    PathBound (quotientDisk U) (quotientDisk V) (U.mapQ V F.toLinearMap hf)
      r (Rank.endpoint n m d) 1 :=
  quotient_path_step s hr hc ht hf _ (ordered_low L hz hs) he

theorem mapQ_comp {K : Type} {u : K → PosReal}
    {G : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p K u}
    {W : Submodule ℂ_[p] (WeightedC0 p K u)}
    (hf : U ≤ V.comap F.toLinearMap) (hg : V ≤ W.comap G.toLinearMap)
    (h : U ≤ W.comap (G.comp F).toLinearMap) :
    (V.mapQ W G.toLinearMap hg).comp (U.mapQ V F.toLinearMap hf) =
      U.mapQ W (G.comp F).toLinearMap h := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := U.mkQ_surjective x
  rfl

end Quotients

section Rows

open Filter TgfqtShortProof TgfqtShortProof.Toric

variable {p : ℕ} [Fact p.Prime] {I J : Type} {w : I → PosReal} {v : J → PosReal}
variable {s : ℕ}

structure RowCut (F : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v)
    (low : Finset J) (R : ℝ) : Prop where
  nuclear : IsNuclear F
  whole : ∀ j, rowSup F j ≤ 1
  high : ∀ j ∉ low, rowSup F j * R ≤ 1

lemma rate_gap (p : ℕ) [Fact p.Prime] (hs : 8 ≤ s) {h : ℕ} (hh : s+2 ≤ h) :
    Raw.rate p ^ h * (Real.sqrt p)^(s+3) ≤ 1 := by
  have hp := prime_base p
  have hp' := zero_lt_one.trans hp
  rw [Raw.rate,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp'.le,
    ← Real.rpow_mul_natCast hp'.le,← Real.rpow_add hp']
  apply Real.rpow_le_one_of_one_le_of_nonpos hp.le
  have hs' : (8:ℝ) ≤ s := by exact_mod_cast hs
  have hh' : (s:ℝ)+2 ≤ h := by exact_mod_cast hh
  push_cast
  linarith

theorem cut_of_rows {F : Raw.Space p I →L[ℂ_[p]] Raw.Space p J}
    (low : Finset J) (hs : 8 ≤ s) (hn : IsNuclear F)
    (hc : ∀ j i, ‖matrixEntry F j i‖ ≤ 1)
    (ht : ∀ j ∉ low, ∀ i, ‖matrixEntry F j i‖ ≤ Raw.rate p ^ (s+2)) :
    RowCut F low ((Real.sqrt p)^(s+3)) := by
  refine ⟨hn,?_,?_⟩
  · intro j
    apply (rowSup_le_iff zero_le_one).mpr
    intro i
    simpa only [PosReal.one_val,div_one,mul_one] using hc j i
  · intro j hj
    have hj' : rowSup F j ≤ Raw.rate p ^ (s+2) := by
      apply (rowSup_le_iff (pow_nonneg (Raw.rate_pos p).le _)).mpr
      intro i
      simpa only [PosReal.one_val,div_one,mul_one] using ht j hj i
    exact (mul_le_mul_of_nonneg_right hj' (by positivity)).trans (rate_gap p hs le_rfl)

theorem cut_of_height {F : Raw.Space p I →L[ℂ_[p]] Raw.Space p J}
    (ht : J → ℕ) (hfinite : Tendsto ht cofinite atTop)
    (low : Finset J) (hs : 8 ≤ s) (hl : ∀ j ∉ low, s+2 ≤ ht j)
    (h : ∀ i j, ‖matrixEntry F j i‖ ≤ Raw.rate p ^ ht j) :
    RowCut F low ((Real.sqrt p)^(s+3)) := by
  have hp := Raw.rate_pos p
  have hu := Raw.rate_lt_one p
  have hn : IsNuclear F := by
    refine IsNuclear.of_tendsto_row_bound (b := fun j => Raw.rate p ^ ht j)
      (fun j => pow_nonneg hp.le _) (fun j i => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hu).comp hfinite)
    simpa only [PosReal.one_val,div_one,mul_one] using h i j
  exact cut_of_rows low hs hn (fun j i => (h i j).trans (pow_le_one₀ hp.le hu.le))
    (fun j hj i => (h i j).trans (pow_le_pow_of_le_one hp.le hu.le (hl j hj)))

variable {B : Type} [Fintype B] [Fintype J]

/- Invalid rows disappear even when infinitely many raw indices have
   the same multiplier degree. -/
def rawLow (t : ℕ) (M : Finset B) (J : Type) [Fintype J] (s : ℕ) :
    Finset (Raw.Index B J) :=
  (Raw.valid_finite (J := J) t M (s+2)).toFinset

theorem raw_cut (hp : 5 ≤ p) (hs : 8 ≤ s)
    (c : B → Option J → Bar p) (t : ℕ) (M : Finset B) (a : J → ℕ)
    {F : Raw.Space p (Raw.Index B J) →L[ℂ_[p]] Raw.Space p (Raw.Index B J)}
    (h : ∀ y x, matrixEntry F y x = Raw.entry c t M a y x) :
    RowCut F (rawLow t M J s) ((Real.sqrt p)^(s+3)) := by
  have hn : IsNuclear F := IsNuclear.of_tendsto_row_bound (Raw.bound_nonneg p t M)
    (fun y x => by
      rw [h,PosReal.one_val,div_one,mul_one]
      exact Raw.bound_entry hp c t M a y x) (Raw.bound_zero p t M)
  apply cut_of_rows _ hs hn
  · intro y x
    rw [h]
    exact Raw.entry_le_one hp c t M a y x
  · intro y hy x
    rw [h]
    by_cases hv : Raw.valid t M y
    · have hl : s+2 ≤ Raw.height M y := by
        by_contra! hh
        exact hy ((Raw.valid_finite (J := J) t M (s+2)).mem_toFinset.mpr ⟨hv,hh⟩)
      exact (Raw.entry_bound hp c t M a y x).trans
        (pow_le_pow_of_le_one (Raw.rate_pos p).le (Raw.rate_lt_one p).le hl)
    rw [Raw.entry,ite_eq_right (fun h' => hv h'.1),norm_zero]
    exact pow_nonneg (Raw.rate_pos p).le _

theorem raw_step (hp : 5 ≤ p) (hs : 8 ≤ s)
    (c : B → Option J → Bar p) (t : ℕ) (M : Finset B) (a : J → ℕ) :
    ∃ F : Raw.Space p (Raw.Index B J) →L[ℂ_[p]] Raw.Space p (Raw.Index B J),
      (∀ y x, matrixEntry F y x = Raw.entry c t M a y x) ∧
      RowCut F (rawLow t M J s) ((Real.sqrt p)^(s+3)) := by
  obtain ⟨F,_,_,hf⟩ := Raw.transfer hp c t M a
  exact ⟨F,hf,raw_cut hp hs c t M a hf⟩

end Rows


section CompletedRows

open Filter Rank
variable {p : ℕ} [Fact p.Prime] {I J E : Type} {s : ℕ}

/- The integral basis used in completed presentations is the same
   normalized column as the one used by the operator norm. -/
theorem travel_cut {F : Tate.Ball p I →L[ℂ_[p]] Tate.Ball p J}
    {h : J → ℕ} (hf : Tate.Travel (Raw.rate p) h F)
    (hp : Tendsto h cofinite atTop) (hs : 8 ≤ s) (low : Finset J)
    (hl : ∀ j ∉ low, s+2 ≤ h j) : RowCut F low ((Real.sqrt p)^(s+3)) :=
  cut_of_height h hp low hs hl hf

theorem finite_height {h : J → ℕ} (hp : ∀ n, {x | h x < n}.Finite) :
    Tendsto h cofinite atTop := by
  refine tendsto_atTop.2 fun n => ?_
  rw [eventually_cofinite]
  exact (hp n).subset fun _ hx => lt_of_not_ge hx

theorem word_finite [Fintype E] [Fintype J] (w : E → ℕ) (n : ℕ) :
    {z : E × (J →₀ ℕ) | Tate.wordWeight w z < n}.Finite := by
  apply (Set.finite_univ.prod (Finsupp.finite_of_degree_lt (σ := J) n)).subset
  intro z hz
  exact ⟨Set.mem_univ _,(Nat.le_add_left _ _).trans_lt hz⟩

def wordLow [Fintype E] [Fintype J] (w : E → ℕ) (s : ℕ) : Finset (E × (J →₀ ℕ)) :=
  (word_finite (J := J) w (s+2)).toFinset

theorem word_cut [Fintype E] [Fintype J] {w : E → ℕ}
    {F : Tate.Ball p I →L[ℂ_[p]] Tate.Ball p (E × (J →₀ ℕ))}
    (hf : Tate.Travel (Raw.rate p) (Tate.wordWeight w) F) (hs : 8 ≤ s) :
    RowCut F (wordLow w s) ((Real.sqrt p)^(s+3)) :=
  travel_cut hf (finite_height (word_finite w)) hs _
    (fun _ hx => le_of_not_gt fun h => hx ((word_finite (J := J) w (s+2)).mem_toFinset.mpr h))

variable {B : Type} [Fintype B]

def lineHeight (t s : ℕ) (z : Line.Index B) : ℕ :=
  if Line.usable t z then Line.indexWeight z else s+2+z.1.degree+z.2

theorem line_finite (t s n : ℕ) : {z : Line.Index B | lineHeight t s z < n}.Finite := by
  apply ((Finsupp.finite_of_degree_lt (σ := B) n).prod
    (range (n+Fintype.card B)).finite_toSet).subset
  intro z hz
  change lineHeight t s z < n at hz
  refine ⟨?_,mem_range.mpr ?_⟩
  · change z.1.degree < n
    unfold lineHeight Line.indexWeight at hz
    split at hz <;> omega
  · unfold lineHeight Line.indexWeight at hz
    split at hz
    · rename_i hi
      unfold Line.usable at hi
      omega
    · omega

def lineLow (B : Type) [Fintype B] (t s : ℕ) : Finset (Line.Index B) :=
  (line_finite (B := B) t s (s+2)).toFinset

theorem line_low_iff {z : Line.Index B} {t : ℕ} :
    z ∈ lineLow B t s ↔ Line.usable t z ∧ Line.indexWeight z ≤ s+1 := by
  rw [lineLow,Set.Finite.mem_toFinset]
  change lineHeight t s z < s+2 ↔ _
  unfold lineHeight
  by_cases hi : Line.usable t z
  · rw [ite_eq_left hi,and_iff_right hi]
    omega
  · rw [ite_eq_right hi]
    constructor
    · intro h
      omega
    · exact fun h => (hi h.1).elim

theorem line_cut {t : ℕ} {F : Tate.Ball p I →L[ℂ_[p]] Tate.Ball p (Line.Index B)}
    (hf : Tate.Travel (Raw.rate p) Line.indexWeight F)
    (hv : ∀ i j, ¬ Line.usable t j → F (Tate.basis p i) j = 0) (hs : 8 ≤ s) :
    RowCut F (lineLow B t s) ((Real.sqrt p)^(s+3)) := by
  refine travel_cut (h := lineHeight t s) ?_ (finite_height (line_finite t s)) hs _
    (fun _ hx => le_of_not_gt fun h => hx ((line_finite (B := B) t s (s+2)).mem_toFinset.mpr h))
  intro i j
  unfold lineHeight
  split
  · exact hf i j
  · rename_i hj
    rw [hv _ _ hj,norm_zero]
    exact pow_nonneg (Raw.rate_pos p).le _

end CompletedRows

end Fruit.Nuclear
end
end

/- NuclearDirect -/
section
open Dwork Module Finset
open scoped Classical
noncomputable section
namespace Fruit.Nuclear

variable {p : ℕ} [Fact p.Prime] {r : ℂ_[p]} {b d n : ℕ} {R : ℝ}

section Transport

variable {I J K : Type} {w : I → PosReal} {v : J → PosReal} {u : K → PosReal}
variable {U : Submodule ℂ_[p] (WeightedC0 p I w)} {V : Submodule ℂ_[p] (WeightedC0 p J v)}
variable {W : Submodule ℂ_[p] (WeightedC0 p K u)}
variable {F : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v}
variable {G : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p K u}

def Carries (U : Submodule ℂ_[p] (WeightedC0 p I w))
    (V : Submodule ℂ_[p] (WeightedC0 p J v))
    (F : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v) (r : ℂ_[p]) (b n : ℕ) : Prop :=
  ∃ h : U ≤ V.comap F.toLinearMap,
    PathBound (quotientDisk U) (quotientDisk V) (U.mapQ V F.toLinearMap h) r b n

theorem Carries.start (U : Submodule ℂ_[p] (WeightedC0 p I w)) (r : ℂ_[p]) (b : ℕ) :
    Carries U U 1 r b 0 := by
  have h : U ≤ U.comap (1 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w).toLinearMap :=
    fun _ hx => hx
  refine ⟨h,?_⟩
  have he : U.mapQ U (1 : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w).toLinearMap h =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := U.mkQ_surjective x
    rfl
  rw [he]
  exact PathBound.start _ _ _

theorem Carries.comp (hg : Carries V W G r b d) (hf : Carries U V F r b n) :
    Carries U W (G.comp F) r b (n+d) := by
  obtain ⟨hG,hg⟩ := hg
  obtain ⟨hF,hf⟩ := hf
  have h : U ≤ W.comap (G.comp F).toLinearMap := fun _ hx => hG (hF hx)
  refine ⟨h,?_⟩
  rw [← mapQ_comp hF hG h]
  exact hg.comp hf

theorem RowCut.carries {s : Finset J} (h : RowCut F s ‖r‖)
    (hr : 1 ≤ ‖r‖) (hf : U ≤ V.comap F.toLinearMap)
    (L : Submodule ℂ_[p] (WeightedC0 p J v ⧸ V))
    (hb : Within L b) (he : ∀ y, V.mkQ (truncProj s y) ∈ L) :
    Carries U V F r b 1 :=
  ⟨hf,quotient_path_step s hr h.whole h.high hf L hb he⟩

theorem RowCut.ordered {s : Finset J} (h : RowCut F s ‖r‖)
    (hr : 1 ≤ ‖r‖) (hf : U ≤ V.comap F.toLinearMap)
    {m t : ℕ} (L : Fin m → ℕ → Submodule ℂ_[p] (WeightedC0 p J v ⧸ V))
    (hz : ∀ i, L i 0 = ⊥)
    (hs : ∀ i h, h ≤ n-m+1 → LayerCost (L i h) (L i (h+1)) (Rank.columnBound n (m-1) t))
    (he : ∀ y, V.mkQ (truncProj s y) ∈ lowSum L (n-m+2)) :
    Carries U V F r (Rank.endpoint n m t) 1 :=
  h.carries hr hf _ (ordered_low L hz hs) he


def columnSpan (V : Submodule ℂ_[p] (WeightedC0 p J v))
    (s : Finset J) {m : ℕ} (tag : J → Fin m) (height : J → ℕ) (i : Fin m) (h : ℕ) :=
  Submodule.span ℂ_[p]
    {x | ∃ j ∈ s, tag j = i ∧ height j < h ∧ x = V.mkQ (WeightedC0.single j 1)}

variable {s : Finset J} {m : ℕ} {tag : J → Fin m} {height : J → ℕ}

lemma columnSpan_zero (i : Fin m) : columnSpan V s tag height i 0 = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨_,_,_,hj,_⟩
  exact (Nat.not_lt_zero _ hj).elim

lemma trunc_columns (s : Finset J) (y : WeightedC0 p J v) :
    truncProj s y = ∑ j ∈ s, y j • WeightedC0.single (w := v) j 1 := by
  apply WeightedC0.ext
  intro j
  rw [truncProj_apply,WeightedC0.sum_apply]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj,sum_eq_single_of_mem j hj]
    · rw [WeightedC0.smul_apply,WeightedC0.single_apply_same,mul_one]
    · intro i _ hi
      rw [WeightedC0.smul_apply,WeightedC0.single_apply_ne hi.symm,mul_zero]
  · rw [ite_eq_right hj]
    symm
    apply sum_eq_zero
    intro i hi
    have hne : j ≠ i := fun hji => hj (hji.symm ▸ hi)
    rw [WeightedC0.smul_apply,WeightedC0.single_apply_ne hne,mul_zero]

lemma columnSpan_expansion {H : ℕ} (hh : ∀ j ∈ s, height j < H) (y : WeightedC0 p J v) :
    V.mkQ (truncProj s y) ∈ lowSum (columnSpan V s tag height) H := by
  have he := trunc_columns s y
  rw [he,map_sum]
  apply Submodule.sum_mem
  intro j hj
  rw [map_smul]
  apply Submodule.smul_mem
  have hi : columnSpan V s tag height (tag j) H ≤ lowSum (columnSpan V s tag height) H :=
    Finset.le_sup (f := fun i => columnSpan V s tag height i H) (mem_univ _)
  exact hi (Submodule.subset_span ⟨j,hj,rfl,hh j hj,rfl⟩)

theorem columnSpan_step {i : Fin m} {h c : ℕ}
    {Y Z : Type} [AddCommGroup Y] [Module ℂ_[p] Y] [FiniteDimensional ℂ_[p] Y]
    [AddCommGroup Z] [Module ℂ_[p] Z]
    (D : Z →ₗ[ℂ_[p]] Y) (g : Y →ₗ[ℂ_[p]] (WeightedC0 p J v ⧸ V))
    (he : ∀ z, g (D z) ∈ columnSpan V s tag height i h)
    (hl : ∀ j ∈ s, tag j = i → height j = h → ∃ x,
      V.mkQ (WeightedC0.single j 1) - g x ∈ columnSpan V s tag height i h)
    (hb : finrank ℂ_[p] (Y ⧸ D.range) ≤ c) :
    LayerCost (columnSpan V s tag height i h) (columnSpan V s tag height i (h+1)) c := by
  intro k hk
  refine hk.layer D g he ?_ hb
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,hij,hh,rfl⟩
  by_cases hlt : height j < h
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j,hj,hij,hlt,rfl⟩)
  obtain ⟨x,hx⟩ := hl j hj hij (by omega)
  exact Submodule.mem_sup.mpr ⟨_,hx,_,⟨x,rfl⟩,sub_add_cancel _ _⟩


def Below (s : Finset J) (tag : J → Fin m) (height : J → ℕ) (i : Fin m)
    (h : ℕ) (x : WeightedC0 p J v) : Prop :=
  ∀ j, x j ≠ 0 → j ∈ s ∧ tag j = i ∧ height j < h

theorem Below.in_span {i : Fin m} {h : ℕ} {x : WeightedC0 p J v}
    (hx : Below s tag height i h x) (V : Submodule ℂ_[p] (WeightedC0 p J v)) :
    V.mkQ x ∈ columnSpan V s tag height i h := by
  let a := s.filter (fun j => tag j = i ∧ height j < h)
  have ha : truncProj a x = x := by
    apply WeightedC0.ext
    intro j
    rw [truncProj_apply]
    split
    · rfl
    · rename_i hj
      symm
      by_contra hne
      exact hj (mem_filter.mpr (hx j hne))
  have he : x = ∑ j ∈ a, x j • WeightedC0.single (w := v) j 1 :=
    ha.symm.trans (trunc_columns a x)
  rw [he,map_sum]
  apply Submodule.sum_mem
  intro j hj
  obtain ⟨hj,hij,hh⟩ := mem_filter.mp hj
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,hij,hh,rfl⟩)

section Projection

variable {X : Type} [AddCommGroup X] [Module ℂ_[p] X]

def coinvariants (D : X →ₗ[ℂ_[p]] WeightedC0 p J v)
    (P : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p J v) :=
  (D.range ⊔ P.ker).topologicalClosure

variable (D : X →ₗ[ℂ_[p]] WeightedC0 p J v)
    (P : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p J v)

lemma coinvariant_zero (x : X) : (coinvariants D P).mkQ (D x) = 0 := by
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact subset_closure (show D x ∈ D.range ⊔ P.ker from Submodule.mem_sup_left ⟨x,rfl⟩)

lemma coinvariant_project (hp : ∀ x, P (P x) = P x) (x : WeightedC0 p J v) :
    (coinvariants D P).mkQ (P x) = (coinvariants D P).mkQ x := by
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  have h : P x - x ∈ P.ker := by
    change P (P x - x) = 0
    rw [map_sub,hp,sub_self]
  exact subset_closure (show P x - x ∈ D.range ⊔ P.ker from Submodule.mem_sup_right h)

/- The two tests are on coordinates before forming the separated quotient.
   The homogeneous maps can use any basis of the character part. -/
theorem projected_column_step {i : Fin m} {h t a : ℕ}
    (hp : ∀ x, P (P x) = P x) (hn : m ≤ n) (ht : t < m-1) (ha : a ≤ 1)
    {Y : ℕ → Type} [∀ k, AddCommGroup (Y k)] [∀ k, Module ℂ_[p] (Y k)]
    [∀ k, FiniteDimensional ℂ_[p] (Y k)]
    (f : ∀ k, Y (k+1) →ₗ[ℂ_[p]] Y k) (g : Y 0 →ₗ[ℂ_[p]] WeightedC0 p J v)
    (he : ∀ z, ∃ u, Below s tag height i h (g (f 0 z) - D u))
    (hl : ∀ j ∈ s, tag j = i → height j = h → ∃ y,
      Below s tag height i h (P (WeightedC0.single j 1) - g y))
    (htop : f (m-1) = 0)
    (hex : ∀ k < m-1, (f k).ker = (f (k+1)).range)
    (hdim : ∀ k ≤ m-1, Rank.layerTerm n (m-1) t a h k = (finrank ℂ_[p] (Y k) : ℤ)) :
    LayerCost (columnSpan (coinvariants D P) s tag height i h)
      (columnSpan (coinvariants D P) s tag height i (h+1)) (Rank.columnBound n (m-1) t) := by
  refine columnSpan_step (f 0) ((coinvariants D P).mkQ.comp g) ?_ ?_
    (Rank.ordered_homology_bound (r := n) (by omega) ht ha f htop hex hdim)
  · intro z
    obtain ⟨u,hu⟩ := he z
    have hq := hu.in_span (coinvariants D P)
    rw [map_sub,coinvariant_zero,sub_zero] at hq
    exact hq
  · intro j hj hj' hh
    obtain ⟨y,hy⟩ := hl j hj hj' hh
    have hq := hy.in_span (coinvariants D P)
    rw [map_sub,coinvariant_project D P hp] at hq
    exact ⟨y,hq⟩

theorem carries_coinvariants {Z : Type} [AddCommGroup Z] [Module ℂ_[p] Z]
    (D' : Z →ₗ[ℂ_[p]] WeightedC0 p I w)
    (P' : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
    (hd : ∀ z, ∃ x, F (D' z) = D x)
    (hc : ∀ x, P (F x) = F (P' x)) :
    coinvariants D' P' ≤ (coinvariants D P).comap F.toLinearMap := by
  refine respects_relations D' D hd ?_
  intro x hx
  change P (F x) = 0
  rw [hc,show P' x = 0 from hx,map_zero]

end Projection

theorem RowCut.graded {t : ℕ} (h : RowCut F s ‖r‖)
    (hr : 1 ≤ ‖r‖) (hf : U ≤ V.comap F.toLinearMap)
    (hh : ∀ j ∈ s, height j < n-m+2)
    (hs : ∀ i h, h ≤ n-m+1 →
      LayerCost (columnSpan V s tag height i h) (columnSpan V s tag height i (h+1))
        (Rank.columnBound n (m-1) t)) :
    Carries U V F r (Rank.endpoint n m t) 1 :=
  h.ordered hr hf _ columnSpan_zero hs (columnSpan_expansion hh)

end Transport


section Realization

variable {X Y : Type} [AddCommGroup X] [Module ℂ_[p] X]
    [AddCommGroup Y] [Module ℂ_[p] Y]
    {T : Module.End ℂ_[p] X} {S : Module.End ℂ_[p] Y}

theorem HasBudget.restrict (h : HasBudget T R b) (g : Y →ₗ[ℂ_[p]] X)
    (hi : Function.Injective g) (he : ∀ y, g (S y) = T (g y)) :
    HasBudget S R b := by
  intro n e he' M hm
  refine h n (g.comp e) (hi.comp he') M ?_
  intro x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← he,hm]

variable {I J : Type} {w : I → PosReal} {v : J → PosReal}
    {A : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}
    {V : Submodule ℂ_[p] (WeightedC0 p I w)}

/- A compressed cohomology space need not carry the quotient norm.
   The comparison uses only an injective algebraic intertwiner. -/
theorem Carries.realize [IsClosed (V : Set (WeightedC0 p I w))]
    (h : Carries V V A r b d) (g : Y →ₗ[ℂ_[p]] (WeightedC0 p I w ⧸ V))
    (hi : Function.Injective g)
    (he : ∀ y x, g y = V.mkQ x → g (S y) = V.mkQ (A x)) :
    HasBudget S (‖r‖^d) b := by
  obtain ⟨ha,hf⟩ := h
  refine hf.finish.restrict g hi fun y => ?_
  obtain ⟨x,hx⟩ := V.mkQ_surjective (g y)
  exact (he y x hx.symm).trans (congrArg (V.mapQ V A.toLinearMap ha) hx)

theorem Carries.corner (q : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J v)
    (s : WeightedC0 p J v →L[ℂ_[p]] WeightedC0 p I w)
    (h : Carries q.ker q.ker A r b d) (hs : ∀ y, q (s y) = y) :
    HasBudget (q.comp (A.comp s)).toLinearMap (‖r‖^d) b := by
  let g := q.ker.mkQ.comp s.toLinearMap
  have hf : IsClosed (q.ker : Set (WeightedC0 p I w)) := q.isClosed_ker
  have he (x) : g (q x) = q.ker.mkQ x := by
    change q.ker.mkQ (s (q x)) = q.ker.mkQ x
    rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
    change q (s (q x) - x) = 0
    rw [map_sub,hs,sub_self]
  have hi : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro y hy
    change q.ker.mkQ (s y) = 0 at hy
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hy
    change q (s y) = 0 at hy
    rw [hs] at hy
    exact hy
  obtain ⟨_,hA⟩ := h
  exact hA.finish.restrict g hi fun y => he (A (s y))

end Realization

section RealRows

open TgfqtShortProof TgfqtShortProof.Toric

variable {I J K : Type} {h : J → ℕ}

theorem branch_sum (s : Finset K) (a : K → ℂ_[p])
    (T : K → Rank.Tate.Ball p I →L[ℂ_[p]] Rank.Tate.Ball p J)
    (ha : ∀ k ∈ s, ‖a k‖ ≤ 1)
    (ht : ∀ k ∈ s, Rank.Tate.Travel (Raw.rate p) h (T k)) :
    Rank.Tate.Travel (Raw.rate p) h (∑ k ∈ s, a k • T k) := by
  induction s using Finset.induction_on with
  | empty =>
    intro i j
    rw [sum_empty,zero_apply,WeightedC0.zero_apply,norm_zero]
    exact pow_nonneg (Raw.rate_pos p).le _
  | @insert k s hk ih =>
    have hg := ih (fun j hj => ha _ (mem_insert_of_mem hj)) (fun j hj => ht _ (mem_insert_of_mem hj))
    intro i j
    rw [sum_insert hk,add_apply,WeightedC0.add_apply,
      smul_apply,WeightedC0.smul_apply]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) (ha k (mem_insert_self _ _))).trans
      (ht k (mem_insert_self _ _) i j)) (hg i j)

variable {B : Type} [Fintype B] [Fintype J]
    (hp : 5 ≤ p) (π : Equiv.Perm J) (c : B → Option J → Bar p)
    (t : ℕ) (f : ℕ → J → ℕ) (M : Finset B)

lemma walk_norm (n : ℕ) : ‖Raw.walk hp c t f n M‖ ≤ 1 := by
  induction n with
  | zero => exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [Raw.walk_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (Raw.norm_operator _ _ _ _ _)).trans ih)

theorem cycle_travel (hn : 0 < n) :
    Rank.Tate.Travel (Raw.rate p) (Raw.height M) (Raw.cycle hp π c t f n M) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro x y
  rw [Raw.cycle,ContinuousLinearMap.comp_apply,Raw.close_val,Raw.walk_succ,
    ContinuousLinearMap.comp_apply]
  have hx : ‖Raw.walk hp c t f n M (Rank.Tate.basis p x)‖ ≤ 1 := by
    refine ((Raw.walk hp c t f n M).le_opNorm _).trans ?_
    rw [Rank.Tate.basis_norm,mul_one]
    exact walk_norm hp c t f M n
  refine (Raw.op_bounds _ _ _ _ _ _ _).trans
    ((mul_le_of_le_one_right (Raw.bound_nonneg _ _ _ _) hx).trans ?_)
  rw [Raw.bound]
  split
  · exact le_rfl
  · exact pow_nonneg (Raw.rate_pos p).le _

theorem cycle_cut {s : ℕ} (hn : 0 < n) (hs : 8 ≤ s) :
    RowCut (Raw.cycle hp π c t f n M) (rawLow t M J s) ((Real.sqrt p)^(s+3)) := by
  have h := Raw.walk_active hp c f t hn
  have he := cycle_travel hp π c t f M hn
  refine cut_of_rows _ hs ((h.nuclear M).comp_left _) ?_ ?_
  · intro y x
    exact (he x y).trans (pow_le_one₀ (Raw.rate_pos p).le (Raw.rate_lt_one p).le)
  intro y hy x
  by_cases hv : Raw.valid t M y
  · have hl : s+2 ≤ Raw.height M y := by
      by_contra! hh
      exact hy ((Raw.valid_finite (J := J) t M (s+2)).mem_toFinset.mpr ⟨hv,hh⟩)
    exact (he x y).trans (pow_le_pow_of_le_one (Raw.rate_pos p).le (Raw.rate_lt_one p).le hl)
  change ‖Raw.close p π (Raw.walk hp c t f n M (Raw.basis p x)) y‖ ≤ _
  rw [Raw.close_val,h.range M _ (Raw.roll π y) (fun hy' => hv ((Raw.roll_valid π y).mp hy')),
    norm_zero]
  exact pow_nonneg (Raw.rate_pos p).le _

end RealRows


/- Phase n is allowed to have different bases, weights and relation
   spaces from phase zero.  The final arrow includes the permutation. -/
structure Fibre where
  index : Type
  weight : index → PosReal

abbrev Fibre.space (A : Fibre) (p : ℕ) [Fact p.Prime] := WeightedC0 p A.index A.weight

namespace Fibre

variable {A B : ℕ → Fibre}
variable (T : ∀ i, (A i).space p →L[ℂ_[p]] (A (i+1)).space p)
variable (S : ∀ i, (B i).space p →L[ℂ_[p]] (B (i+1)).space p)

def run : ∀ i, (A 0).space p →L[ℂ_[p]] (A i).space p
  | 0 => 1
  | i+1 => (T i).comp (run i)

def cycle (n : ℕ) (last : (A n).space p →L[ℂ_[p]] (A 0).space p) :=
  last.comp (run T n)

lemma cycle_nuclear {last : (A n).space p →L[ℂ_[p]] (A 0).space p}
    (hlast : IsNuclear last) : IsNuclear (cycle T n last) :=
  hlast.comp_right _

def block {last : (A n).space p →L[ℂ_[p]] (A 0).space p} (hlast : IsNuclear last) :
    Block p := ⟨_,_,cycle T n last,cycle_nuclear T hlast⟩

theorem carries_run (U : ∀ i, Submodule ℂ_[p] ((A i).space p))
    (h : ∀ i < n, Carries (U i) (U (i+1)) (T i) r b 1) :
    Carries (U 0) (U n) (run T n) r b n := by
  induction n with
  | zero => exact Carries.start _ _ _
  | succ n ih =>
    exact (h n (Nat.lt_succ_self _)).comp (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem carries_cycle (U : ∀ i, Submodule ℂ_[p] ((A i).space p))
    {last : (A n).space p →L[ℂ_[p]] (A 0).space p}
    (h : ∀ i < n, Carries (U i) (U (i+1)) (T i) r b 1)
    (hlast : Carries (U n) (U 0) last r b 1) :
    Carries (U 0) (U 0) (cycle T n last) r b (n+1) :=
  hlast.comp (carries_run T U h)

theorem shrink_run (D : ∀ i, (B i).space p →ₗ[ℂ_[p]] (A i).space p)
    (Z : ∀ i, Submodule ℂ_[p] ((A i).space p)) (hz : ∀ y, D 0 y ∈ Z 0)
    (h : ∀ i < n, Shrink (D i) (D (i+1)) (Z i) (Z (i+1)) (T i) (S i) (1/R)) :
    Shrink (D 0) (D n) (Z 0) (Z n) (run T n) (run S n) (1/R^n) := by
  induction n with
  | zero =>
    rw [pow_zero,div_one]
    refine ⟨zero_le_one,fun _ => rfl,fun _ hx => hx,hz,?_⟩
    intro x _
    exact ⟨0,by rw [run,one_apply_eq_self,map_zero,sub_zero,one_mul]⟩
  | succ n ih =>
    have he : 1/R^(n+1) = 1/R * (1/R^n) := by rw [pow_succ',one_div,one_div,one_div,mul_inv]
    rw [he]
    exact (h n (Nat.lt_succ_self _)).comp (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem shrink_cycle (D : ∀ i, (B i).space p →ₗ[ℂ_[p]] (A i).space p)
    (Z : ∀ i, Submodule ℂ_[p] ((A i).space p))
    {last : (A n).space p →L[ℂ_[p]] (A 0).space p}
    {upper : (B n).space p →L[ℂ_[p]] (B 0).space p}
    (h : ∀ i < n, Shrink (D i) (D (i+1)) (Z i) (Z (i+1)) (T i) (S i) (1/R))
    (hlast : Shrink (D n) (D 0) (Z n) (Z 0) last upper (1/R)) :
    Shrink (D 0) (D 0) (Z 0) (Z 0) (cycle T n last) (cycle S n upper) (1/R^(n+1)) := by
  have he : 1/R^(n+1) = 1/R * (1/R^n) := by rw [pow_succ',one_div,one_div,one_div,mul_inv]
  rw [he]
  exact hlast.comp (shrink_run T S D Z hlast.boundaries h)

end Fibre

namespace PeriodComplex

variable {P M L Q : PeriodComplex p}

theorem Piece.of_shrink (A : Piece P) (hr : 0 < R)
    (h : Shrink A.D A.D A.Z A.Z A.cur.op A.prev.op (1/R)) :
    P.Killed R A.part := by
  refine A.killed fun z hz ht u hu hx => ?_
  rw [norm_inv,← div_eq_inv_mul] at ht
  have hc : ‖z‖ * (1/R) < 1 := by
    rw [mul_one_div,div_lt_one hr]
    exact (one_lt_div (norm_pos_iff.mpr hz)).mp ht
  obtain ⟨y,_,hy⟩ := h.exact_at hc (resolved_nuclear A.cur.nuc hz)
    (resolved_nuclear A.prev.nuc hz) hu hx
  exact ⟨y,hy⟩

/- At the endpoint only the raw period on degree zero, the closed
   relations, and positive cycle representatives enter the input. -/
structure Controlled (P : PeriodComplex p) (r : ℂ_[p]) (b d : ℕ) where
  base : Bottom P
  cost : Carries base.kernel base.kernel base.zero.op r b d
  odd : P.shift.Killed (‖r‖^d) id
  rest : P.Killed (‖r‖^d) base.positive

theorem Deletion.charges (D : Deletion P M L Q)
    (A : Controlled L r b d) (C : Controlled Q.shift r b d) :
    RootBound P.even.op P.odd.op (‖r‖^d) ((‖r‖^d)^b) ∧
    RootBound P.odd.op P.even.op (‖r‖^d) ((‖r‖^d)^b) := by
  have h₁ : IsClosed (A.base.kernel : Set A.base.zero.space) := isClosed_closure
  have h₂ : IsClosed (C.base.kernel : Set C.base.zero.space) := isClosed_closure
  obtain ⟨ha,hA⟩ := A.cost
  obtain ⟨hc,hC⟩ := C.cost
  exact D.root_bounds A.base C.base
    (A.base.kernel.mapQ A.base.kernel A.base.zero.op.toLinearMap ha)
    (C.base.kernel.mapQ C.base.kernel C.base.zero.op.toLinearMap hc)
    (fun _ => rfl) (fun _ => rfl) A.odd C.odd A.rest C.rest
    (by positivity) hA.finish hC.finish

theorem Deletion.raw_charges (D : Deletion P M L Q)
    (A : Controlled L r b d) (C : Controlled Q.shift r b d)
    {U V : Block p} (he : Block.SameTrace U V P.even P.odd) :
    RootBound U.op V.op (‖r‖^d) ((‖r‖^d)^b) ∧
    RootBound V.op U.op (‖r‖^d) ((‖r‖^d)^b) :=
  he.both (D.charges A C)

theorem Deletion.model (D : Deletion P M L Q)
    (A : Controlled L r b d) (C : Controlled Q.shift r b d)
    {U V : Block p} (he : Block.SameTrace U V P.even P.odd)
    {T : ℕ → ℤ} (ht : ∀ k, 1 ≤ k → (T k : ℂ_[p]) = U.trace k - V.trace k) :
    Spectrum.Model p (‖r‖^d) ((‖r‖^d)^b) T :=
  he.model ht (D.charges A C)

theorem Deletion.ordered_charges (D : Deletion P M L Q)
    {m k : ℕ} (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (A : Controlled L r (Rank.endpoint n m k) d)
    (C : Controlled Q.shift r (Rank.endpoint n m k) d)
    {U V : Block p} (he : Block.SameTrace U V P.even P.odd) :
    let R := (Real.sqrt p ^ d)^(n-m+3)
    let B := R^(2*m*(n-m+2)*Rank.columnBound n (m-1) k)
    Spectrum.Charge R B U.op V.op ∧ Spectrum.Charge R B V.op U.op := by
  dsimp only
  have hR : ‖r‖^d = (Real.sqrt p ^ d)^(n-m+3) := by
    rw [hr,← pow_mul,← pow_mul,Nat.mul_comm]
  have hr' : 1 ≤ ‖r‖^d := by
    rw [hr]
    exact one_le_pow₀ (one_le_pow₀ (sqrt_base p))
  obtain ⟨hu,hv⟩ := D.raw_charges A C he
  unfold Rank.endpoint at hu hv
  rw [← hR]
  exact ⟨hu.ordered hr',hv.ordered hr'⟩

theorem Deletion.ordered_model (D : Deletion P M L Q)
    {m k : ℕ} (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (A : Controlled L r (Rank.endpoint n m k) d)
    (C : Controlled Q.shift r (Rank.endpoint n m k) d)
    {U V : Block p} (he : Block.SameTrace U V P.even P.odd)
    {T : ℕ → ℤ} (ht : ∀ j, 1 ≤ j → (T j : ℂ_[p]) = U.trace j - V.trace j) :
    Spectrum.Model p ((Real.sqrt p ^ d)^(n-m+3))
      (((Real.sqrt p ^ d)^(n-m+3))^(2*m*(n-m+2)*Rank.columnBound n (m-1) k)) T := by
  have hb := D.ordered_charges hr A C he
  exact Block.model U V ht hb.1 hb.2

theorem Deletion.family_model (D : Deletion P M L Q)
    {m k : ℕ} (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (A : Controlled L r (Rank.endpoint n m k) d)
    (C : Controlled Q.shift r (Rank.endpoint n m k) d)
    {I J : Type} [Fintype I] [Fintype J] (U : I → Block p) (V : J → Block p)
    (he : ∀ j, 1 ≤ j →
      (∑ i, (U i).trace j) - (∑ i, (V i).trace j) = P.even.trace j - P.odd.trace j)
    {T : ℕ → ℤ} (ht : ∀ j, 1 ≤ j →
      (T j : ℂ_[p]) = (∑ i, (U i).trace j) - ∑ i, (V i).trace j) :
    Spectrum.Model p ((Real.sqrt p ^ d)^(n-m+3))
      (((Real.sqrt p ^ d)^(n-m+3))^(2*m*(n-m+2)*Rank.columnBound n (m-1) k)) T := by
  refine D.ordered_model hr A C (U := Block.pack U) (V := Block.pack V) ?_ ?_
  · intro j hj
    rw [Block.trace_pack U hj,Block.trace_pack V hj]
    exact he j hj
  · intro j hj
    rw [Block.trace_pack U hj,Block.trace_pack V hj]
    exact ht j hj

end PeriodComplex


namespace Block

variable {ι : Type} [Fintype ι] (A B : ι → Block p)
variable (σ : Equiv.Perm ι)
variable (D : ∀ i, (A i).space →ₗ[ℂ_[p]] (B (σ i)).space)

def assemble : total A →ₗ[ℂ_[p]] total B :=
  ∑ i, (push B (σ i)).toLinearMap.comp ((D i).comp (pull A i).toLinearMap)

lemma assemble_apply (x : total A) :
    assemble A B σ D x = ∑ i, push B (σ i) (D i (pull A i x)) := by
  rw [assemble,LinearMap.sum_apply]
  rfl

lemma assemble_push (i : ι) (x : (A i).space) :
    assemble A B σ D (push A i x) = push B (σ i) (D i x) := by
  rw [assemble_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [pull_push]
  · intro j _ hj
    rw [pull_push_other A hj.symm,map_zero,map_zero]

lemma pull_assemble (i : ι) (x : total A) :
    pull B (σ i) (assemble A B σ D x) = D i (pull A i x) := by
  rw [assemble_apply,map_sum,sum_eq_single_of_mem i (mem_univ _)]
  · exact pull_push _ _ _
  · intro j _ hj
    exact pull_push_other B (σ.injective.ne hj) _

lemma assemble_commute (h : ∀ i x, D i ((A i).op x) = (B (σ i)).op (D i x))
    (x : total A) : assemble A B σ D ((pack A).op x) = (pack B).op (assemble A B σ D x) := by
  rw [assemble_apply,assemble_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pull_op,h,op_push]

lemma assemble_zero (C : ι → Block p) (τ : Equiv.Perm ι)
    (E : ∀ j, (B j).space →ₗ[ℂ_[p]] (C (τ j)).space)
    (hz : ∀ i x, E (σ i) (D i x) = 0) (x : total A) :
    assemble B C τ E (assemble A B σ D x) = 0 := by
  rw [assemble_apply A,map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [assemble_push,hz,map_zero]

end Block


section CharacterTrace

variable {G J : Type} [Fintype G] [Fintype J]
    {I : Type} {w : I → PosReal}
    {T : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}

theorem average_trace (g : G → WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
    (h : IsNuclear T) :
    nuclearTrace ((average g).comp T) =
      (Fintype.card G : ℂ_[p])⁻¹ * ∑ i, nuclearTrace ((g i).comp T) := by
  have he : (average g).comp T =
      (Fintype.card G : ℂ_[p])⁻¹ • ∑ i, (g i).comp T := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply,average_apply,smul_apply,sum_apply]
  rw [he,nuclearTrace_smul,trace_sum _ _ (fun _ => h.comp_left _)]

namespace Block

variable (F : J → Block p) (τ : Equiv.Perm J)
    (A : ∀ j, (F j).space →L[ℂ_[p]] (F (τ j)).space) (hn : ∀ j, IsNuclear (A j))

/- A row permutation or its average preserves the individual column
   spaces. Only fixed columns of the full power can enter its trace. -/
theorem fixed_trace (P : total F →L[ℂ_[p]] total F)
    (hp : ∀ j x, ∃ y, P (push F j x) = push F j y)
    {k : ℕ} (hk : 1 ≤ k) :
    nuclearTrace (P.comp ((transport F τ A hn).op ^ k)) =
      ∑ j ∈ univ.filter (fun j => τ^[k] j = j),
        nuclearTrace (((pull F j).comp (P.comp ((transport F τ A hn).op ^ k))).comp
          (push F j)) := by
  let B := transport F τ A hn
  rw [trace_components F _ ((B.nuc.pow hk).comp_left P)]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro j hj hj'
  have hne : τ^[k] j ≠ j := fun he => hj' (mem_filter.mpr ⟨hj,he⟩)
  have he : ((pull F j).comp (P.comp (B.op^k))).comp (push F j) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change pull F j (P (((transport F τ A hn).op^k) (push F j x))) = 0
    obtain ⟨y,hy⟩ := transport_pow F τ A hn k j x
    obtain ⟨z,hz⟩ := hp _ y
    rw [hy,hz,pull_push_other F hne]
  rw [he,nuclearTrace_zero]

end Block
end CharacterTrace

/- A degree is kept on the original ordered space. Its trace uses the
   projected map while the estimates use the original one. -/
structure Projected (p : ℕ) [Fact p.Prime] where
  raw : Block p
  proj : raw.space →L[ℂ_[p]] raw.space
  idem : ∀ x, proj (proj x) = proj x
  comm : ∀ x, proj (raw.op x) = raw.op (proj x)

namespace Projected

abbrev space (A : Projected p) := A.raw.space

abbrev part (A : Projected p) : Block p :=
  ⟨_,_,A.proj.comp A.raw.op,A.raw.nuc.comp_left _⟩

def ofAction {G : Type} [Fintype G] [Group G] (A : Block p)
    (g : G → A.space →L[ℂ_[p]] A.space) (hg : ∀ i j x, g i (g j x) = g (i*j) x)
    (hc : ∀ i x, g i (A.op x) = A.op (g i x)) : Projected p :=
  ⟨A,average g,average_projector hg,average_commute g g A.op.toLinearMap hc⟩

lemma ofAction_ker {G : Type} [Fintype G] [Group G] (A : Block p)
    (g : G → A.space →L[ℂ_[p]] A.space) (hg : ∀ i j x, g i (g j x) = g (i*j) x)
    (hc : ∀ i x, g i (A.op x) = A.op (g i x)) :
    (ofAction A g hg hc).proj.ker = relations g := average_ker hg

lemma intertwine {A B : Projected p} (D : A.space →ₗ[ℂ_[p]] B.space)
    (hD : ∀ x, D (A.raw.op x) = B.raw.op (D x))
    (he : ∀ x, B.proj (D x) = D (A.proj x)) (x : A.space) :
    D (A.part.op x) = B.part.op (D x) := by
  change D (A.proj (A.raw.op x)) = B.proj (B.raw.op (D x))
  rw [← he,hD]

lemma pow {A : Projected p} {k : ℕ} (hk : 1 ≤ k) :
    A.part.op ^ k = A.proj.comp (A.raw.op ^ k) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction n with
  | zero => rw [pow_one,pow_one]
  | succ n ih =>
    rw [pow_succ' A.part.op,pow_succ' A.raw.op (n+1),ih]
    apply ContinuousLinearMap.ext
    intro x
    change A.proj (A.raw.op (A.proj _)) = A.proj (A.raw.op _)
    rw [← A.comm,A.idem]

end Projected

/- The indices are pairs of consecutive degrees. For indices 0 to N,
   take σ i = i-1 cyclically and put the outgoing map at zero equal to
   zero. Thus the wraparound has no extra chain group or homology. -/
structure Graded (p : ℕ) [Fact p.Prime] (ι : Type) where
  even : ι → Projected p
  odd : ι → Projected p
  σ : Equiv.Perm ι
  d : ∀ i, (even i).space →ₗ[ℂ_[p]] (odd (σ i)).space
  e : ∀ i, (odd i).space →ₗ[ℂ_[p]] (even i).space
  de : ∀ i y, d i (e i y) = 0
  ed : ∀ i x, e (σ i) (d i x) = 0
  d_op : ∀ i x, d i ((even i).raw.op x) = (odd (σ i)).raw.op (d i x)
  e_op : ∀ i y, e i ((odd i).raw.op y) = (even i).raw.op (e i y)
  d_proj : ∀ i x, (odd (σ i)).proj (d i x) = d i ((even i).proj x)
  e_proj : ∀ i y, (even i).proj (e i y) = e i ((odd i).proj y)

namespace Graded

open Block PeriodComplex
variable {ι : Type} [Fintype ι] (C : Graded p ι)

abbrev E (i : ι) := (C.even i).part
abbrev O (i : ι) := (C.odd i).part
abbrev down := assemble C.E C.O C.σ C.d
abbrev up := assemble C.O C.E (Equiv.refl ι) C.e

abbrev folded : PeriodComplex p where
  even := pack C.E
  odd := pack C.O
  chain := ⟨C.down,C.up,
    assemble_zero C.O C.E (Equiv.refl ι) C.e C.O C.σ C.d C.de,
    assemble_zero C.E C.O C.σ C.d C.E (Equiv.refl ι) C.e C.ed⟩
  even_map := assemble_commute C.E C.O C.σ C.d
    (fun i => Projected.intertwine (A := C.even i) (B := C.odd (C.σ i))
      (C.d i) (C.d_op i) (C.d_proj i))
  odd_map := assemble_commute C.O C.E (Equiv.refl ι) C.e
    (fun i => Projected.intertwine (A := C.odd i) (B := C.even i)
      (C.e i) (C.e_op i) (C.e_proj i))

abbrev evenPiece (i : ι) : Piece C.folded where
  cur := (C.even i).raw
  prev := (C.odd i).raw
  D := C.e i
  Z := (C.d i).ker
  proj := (C.even i).proj
  fixed := (C.even i).idem
  commute := (C.even i).comm
  get := (pull C.E i).toLinearMap
  put := (push C.E i).toLinearMap
  compatible := pull_op C.E i
  cycle x hx := by
    have h := pull_assemble C.E C.O C.σ C.d i x
    change assemble C.E C.O C.σ C.d x = 0 at hx
    rw [hx,map_zero] at h
    exact h.symm
  boundary y := ⟨push C.O i y,assemble_push C.O C.E (Equiv.refl ι) C.e i y⟩

abbrev oddPiece (i : ι) : Piece C.folded.shift where
  cur := (C.odd (C.σ i)).raw
  prev := (C.even i).raw
  D := C.d i
  Z := (C.e (C.σ i)).ker
  proj := (C.odd (C.σ i)).proj
  fixed := (C.odd (C.σ i)).idem
  commute := (C.odd (C.σ i)).comm
  get := (pull C.O (C.σ i)).toLinearMap
  put := (push C.O (C.σ i)).toLinearMap
  compatible := pull_op C.O (C.σ i)
  cycle y hy := by
    have h := pull_assemble C.O C.E (Equiv.refl ι) C.e (C.σ i) y
    change assemble C.O C.E (Equiv.refl ι) C.e y = 0 at hy
    rw [hy,map_zero] at h
    exact h.symm
  boundary x := ⟨push C.E i x,assemble_push C.E C.O C.σ C.d i x⟩

abbrev bottom (o : ι) : Bottom C.folded where
  zero := (C.even o).raw
  one := (C.odd o).raw
  D := C.e o
  chain := C.e_op o
  projector := (C.even o).proj
  above := (C.odd o).proj.toLinearMap
  idempotent := (C.even o).idem
  equivariant := (C.even o).comm
  lift_projector := C.e_proj o
  W := (C.even o).proj.ker
  kill _ hx := hx
  inc := (push C.E o).toLinearMap
  drop := (pull C.E o).toLinearMap
  inc_eq x := (op_push C.E o x).symm
  drop_eq := pull_op C.E o
  boundary := (C.evenPiece o).boundary

def OddShrink (R : ℝ) : Prop :=
  ∀ i, Shrink (C.d i) (C.d i) (C.e (C.σ i)).ker (C.e (C.σ i)).ker
    (C.odd (C.σ i)).raw.op (C.even i).raw.op (1/R)

def EvenShrink (o : ι) (R : ℝ) : Prop :=
  ∀ i, i ≠ o → Shrink (C.e i) (C.e i) (C.d i).ker (C.d i).ker
    (C.even i).raw.op (C.odd i).raw.op (1/R)

theorem odd_killed (hr : 0 < R) (h : C.OddShrink R) : C.folded.shift.Killed R id := by
  refine killed_components C.oddPiece id ?_ fun i => (C.oddPiece i).of_shrink hr (h i)
  intro x
  exact (Equiv.sum_comp C.σ (fun i => push C.O i (pull C.O i x))).trans (expand C.O x)

theorem even_killed (o : ι) (hr : 0 < R) (h : C.EvenShrink o R) :
    C.folded.Killed R (C.bottom o).positive := by
  intro z hz ht x hx hd
  have hi (i : ι) : ∃ y, C.up y =
      if i = o then 0 else push C.E i (pull C.E i x) := by
    by_cases he : i = o
    · exact ⟨0,by rw [ite_eq_left he,map_zero]⟩
    rw [ite_eq_right he]
    exact (C.evenPiece i).of_shrink hr (h i he) z hz ht x hx hd
  choose y hy using hi
  refine ⟨∑ i, y i,?_⟩
  change C.up (∑ i, y i) = x - push C.E o (pull C.E o x)
  rw [map_sum]
  apply eq_sub_iff_add_eq.mpr
  calc
    _ = ∑ i, (C.up (y i) + if i = o then push C.E o (pull C.E o x) else 0) := by
      rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
    _ = ∑ i, push C.E i (pull C.E i x) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases he : i = o
      · subst i
        rw [hy,ite_eq_left rfl,ite_eq_left rfl,zero_add]
      · rw [hy,ite_eq_right he,ite_eq_right he,add_zero]
    _ = x := expand C.E _

def controlled (o : ι) (hr : 0 < ‖r‖^d)
    (hc : Carries (C.bottom o).kernel (C.bottom o).kernel (C.even o).raw.op r b d)
    (ho : C.OddShrink (‖r‖^d)) (he : C.EvenShrink o (‖r‖^d)) :
    Controlled C.folded r b d :=
  ⟨C.bottom o,hc,C.odd_killed hr ho,C.even_killed o hr he⟩


def supertrace (j : ℕ) :=
  (∑ i, nuclearTrace ((C.even i).proj.comp ((C.even i).raw.op ^ j))) -
    ∑ i, nuclearTrace ((C.odd i).proj.comp ((C.odd i).raw.op ^ j))

theorem trace_eq {j : ℕ} (hj : 1 ≤ j) :
    C.folded.even.trace j - C.folded.odd.trace j = C.supertrace j := by
  change (pack C.E).trace j - (pack C.O).trace j = _
  rw [trace_pack _ hj,trace_pack _ hj]
  unfold supertrace
  apply congrArg₂ (· - ·)
  · refine sum_congr rfl fun i _ => ?_
    exact congrArg nuclearTrace (Projected.pow (A := C.even i) hj)
  · refine sum_congr rfl fun i _ => ?_
    exact congrArg nuclearTrace (Projected.pow (A := C.odd i) hj)

variable {ι₁ ι₂ J : Type} [Fintype ι₁] [Fintype ι₂] [Fintype J]
    {L : Graded p ι₁} {H : Graded p ι₂} {τ : Equiv.Perm J}
    {U V : Block p}

theorem raw_charges (j : J) (D : Partition τ C.folded L.folded H.folded.shift)
    (a : Controlled L.folded r b d) (c : Controlled H.folded r b d)
    (he : ∀ k, 1 ≤ k → U.trace k - V.trace k = C.supertrace k) :
    RootBound U.op V.op (‖r‖^d) ((‖r‖^d)^b) ∧
    RootBound V.op U.op (‖r‖^d) ((‖r‖^d)^b) :=
  (D.deletion j).raw_charges a c fun k hk => (he k hk).trans (C.trace_eq hk).symm

theorem ordered_model (j : J) (D : Partition τ C.folded L.folded H.folded.shift)
    {m t : ℕ} (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (a : Controlled L.folded r (Rank.endpoint n m t) d)
    (c : Controlled H.folded r (Rank.endpoint n m t) d)
    {T : ℕ → ℤ} (he : ∀ k, 1 ≤ k → (T k : ℂ_[p]) = C.supertrace k) :
    Spectrum.Model p ((Real.sqrt p ^ d)^(n-m+3))
      (((Real.sqrt p ^ d)^(n-m+3))^(2*m*(n-m+2)*Rank.columnBound n (m-1) t)) T :=
  (D.deletion j).ordered_model hr a c (U := C.folded.even) (V := C.folded.odd)
    (fun _ _ => rfl) fun k hk => (he k hk).trans (C.trace_eq hk).symm


open TgfqtShortProof in
theorem initial_cap (j : J) (D : Partition τ C.folded L.folded H.folded.shift)
    {m t : ℕ} (hr : ‖r‖ = (Real.sqrt p)^(n-m+3))
    (a : Controlled L.folded r (Rank.endpoint n m t) d)
    (c : Controlled H.folded r (Rank.endpoint n m t) d)
    {T : ℕ → ℤ} (he : ∀ k, 1 ≤ k → (T k : ℂ_[p]) = C.supertrace k)
    {S : ℝ} {u : ℕ} (hS : 0 ≤ S) (hg : Decimation.Growth S u T) (hi : IntegralTrace T) :
    capped (fun i => (T i : ℂ_[p])) ((Real.sqrt p ^ d)^(n-m+3))
      (((Real.sqrt p ^ d)^(n-m+3))^(2 * Rank.endpoint n m t)) := by
  have hR : 0 < (Real.sqrt p ^ d)^(n-m+3) :=
    zero_lt_one.trans_le (one_le_pow₀ (one_le_pow₀ (sqrt_base p)))
  rw [show 2 * Rank.endpoint n m t = 2*m*(n-m+2)*Rank.columnBound n (m-1) t by
    simp only [Rank.endpoint,Nat.mul_assoc]]
  exact Spectrum.model_cap hS hR hg hi (C.ordered_model j D hr a c he)

end Graded

namespace Block

variable {A : Type} [Fintype A]

abbrev positive (F : A → Block p) (w : A → ℕ) :=
  pack (fun i : {i // Even (w i)} => F i.val)

abbrev negative (F : A → Block p) (w : A → ℕ) :=
  pack (fun i : {i // ¬Even (w i)} => F i.val)

theorem signed_trace (F : A → Block p) (w : A → ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (positive F w).trace j - (negative F w).trace j =
      ∑ i, (-1:ℂ_[p])^(w i) * (F i).trace j := by
  unfold positive negative
  rw [trace_pack _ hj,trace_pack _ hj]
  let f (i : A) := (-1:ℂ_[p])^(w i) * (F i).trace j
  have he := Fintype.sum_subtype_add_sum_subtype (fun i => Even (w i)) f
  change _ - _ = ∑ i, f i
  rw [← he,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [f,i.property.neg_one_pow,one_mul]
  · refine sum_congr rfl fun i _ => ?_
    have ho : Odd (w i.val) := Nat.not_even_iff_odd.mp i.property
    simp only [f,ho.neg_one_pow,neg_one_mul]

theorem SameTrace.pack_family {U V E O : A → Block p}
    (h : ∀ i, SameTrace (U i) (V i) (E i) (O i)) :
    SameTrace (pack U) (pack V) (pack E) (pack O) := by
  intro j hj
  rw [trace_pack _ hj,trace_pack _ hj,trace_pack _ hj,trace_pack _ hj,
    ← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => h i j hj

end Block


end Fruit.Nuclear
end
end

/- Scale -/
section
open Dwork Equiv Finset TgfqtShortProof
open scoped Classical
noncomputable section
namespace Fruit.Spectrum

variable {p : ℕ} [Fact p.Prime] {R C : ℝ}
variable {I J : Type} {w : I → PosReal} {v : J → PosReal}
variable {U : Operator p w} {V : Operator p v}

lemma mult_smul (U : Operator p w) (c z : ℂ_[p]) :
    mult (c • U) z = mult U (z*c) := by
  have he : Nuclear.roots (c • U) z = Nuclear.roots U (z*c) := by
    ext x
    change Nuclear.Root (c • U) z x ↔ Nuclear.Root U (z*c) x
    rw [Nuclear.Root,Nuclear.Root,smul_smul]
  rw [mult,mult,he]

lemma Charge.smul (h : Charge R C U V) {c : ℂ_[p]} (hc : ‖c‖ = 1) :
    Charge R C (c • U) (c • V) := by
  intro s hs
  have hne : c ≠ 0 := fun e => zero_ne_one (α:=ℝ) (by simpa [e] using hc)
  let f : ℂ_[p] ↪ ℂ_[p] := ⟨fun z => z*c,fun _ _ he => mul_right_cancel₀ hne he⟩
  have hf (z) : ‖(f z)⁻¹‖ = ‖z⁻¹‖ := by
    change ‖(z*c)⁻¹‖ = _
    rw [norm_inv,norm_mul,hc,mul_one,norm_inv]
  have hm : ∀ z ∈ s.map f, z ≠ 0 ∧ 1 < ‖z⁻¹‖ * R := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    rw [hf]
    exact ⟨mul_ne_zero (hs a ha).1 hne,(hs a ha).2⟩
  have he := h (s.map f) hm
  rw [prod_map] at he
  simp only [hf] at he
  simp only [mult_smul]
  exact he

def Echo (p : ℕ) [Fact p.Prime] (R C : ℝ) (T : ℕ → ℂ_[p]) : Prop :=
  ∃ U V : Nuclear.Block p, (∀ j : ℕ, 1 ≤ j → T j = U.trace j - V.trace j) ∧
    Charge R C U.op V.op ∧ Charge R C V.op U.op

variable {T : ℕ → ℂ_[p]}

theorem Echo.negative (h : Echo p R C T) :
    Echo p R C (fun i => -T i) := by
  obtain ⟨U,V,he,hu,hv⟩ := h
  exact ⟨V,U,fun j hj => by simp only [he j hj,neg_sub],hv,hu⟩

theorem Echo.sign (h : Echo p R C T) (b : ℕ) :
    Echo p R C (fun i => (-1:ℂ_[p])^b * T i) := by
  induction b with
  | zero => simpa using h
  | succ b ih =>
    have he : (fun i => (-1:ℂ_[p])^(b+1) * T i) = (fun i => -((-1:ℂ_[p])^b * T i)) := by
      funext i
      rw [pow_succ,mul_neg_one,neg_mul]
    rw [he]
    exact ih.negative

theorem Echo.scale (h : Echo p R C T) {c : ℂ_[p]} (hc : ‖c‖ = 1) :
    Echo p R C (fun i => c^i * T i) := by
  obtain ⟨U,V,he,hu,hv⟩ := h
  refine ⟨⟨_,_,c • U.op,IsNuclear.smul _ U.nuc⟩,⟨_,_,c • V.op,IsNuclear.smul _ V.nuc⟩,
    ?_,hu.smul hc,hv.smul hc⟩
  intro i hi
  change c^i * T i = nuclearTrace ((c • U.op)^i) - nuclearTrace ((c • V.op)^i)
  rw [he i hi,smul_pow,smul_pow,nuclearTrace_smul,nuclearTrace_smul,mul_sub]
  rfl

theorem Echo.weaken (h : Echo p R C T) {D : ℝ} (hc : C ≤ D) :
    Echo p R D T := by
  obtain ⟨U,V,he,hu,hv⟩ := h
  exact ⟨U,V,he,fun s hs => (hu s hs).trans hc,fun s hs => (hv s hs).trans hc⟩

theorem Echo.congr (h : Echo p R C T) {T' : ℕ → ℂ_[p]} (e : ∀ j, 1 ≤ j → T j = T' j) :
    Echo p R C T' := by
  obtain ⟨U,V,he,hu,hv⟩ := h
  exact ⟨U,V,fun j hj => (e _ hj).symm.trans (he j hj),hu,hv⟩

end Fruit.Spectrum

namespace Fruit.Marked
open Spectrum TgfqtShortProof.Toric

variable {p b m r d : ℕ} [Fact p.Prime] [NeZero b]

lemma twist_unit (p : ℕ) [Fact p.Prime] (τ : Perm (Fin (m+1))) (r : ℕ) :
    ‖twist τ r ℂ_[p]‖ = 1 := by
  rcases Int.units_eq_one_or (Perm.sign τ) with he|he <;> simp [twist,he,norm_pow]

def unsignedEcho : Prop :=
  ∀ (p b : ℕ) [Fact p.Prime] [NeZero b], 5 ≤ p →
    ∀ (r a d : ℕ), 1 ≤ a → 8 < r-(a+1) → 0 < d → d < a →
    ∀ (τ : Perm (Fin (a+1))) (α β : Fin (a+1) → Bar p), Based τ α β b →
    let R := radius p b r (a+1)
    ∃ T : ℕ → ℂ_[p], Echo p R (R^Rank.endpoint r (a+1) d) T ∧
      ∀ j : ℕ, ∀ [NeZero j], T j = projected (b*j) r d (τ^j) α β

lemma radius_eq (p b r m : ℕ) : radius p b r m = ((Real.sqrt p)^(r-m+3))^b := by
  have hs : Real.sqrt ((p:ℝ)^b) = (Real.sqrt p)^b := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by positivity)]
  rw [radius,Nat.cast_pow,hs,← pow_mul,← pow_mul,mul_comm b]

lemma radius_ge_one (p b r m : ℕ) [Fact p.Prime] : 1 ≤ radius p b r m := by
  rw [radius_eq]
  exact one_le_pow₀ (one_le_pow₀ (Nuclear.sqrt_base p))

lemma operators_of_echo (h : unsignedEcho) : operatorFamily := by
  intro p b _ _ hp r a d ha hr hd hd' τ α β hb
  obtain ⟨T,he,ht⟩ := h p b hp r a d ha hr hd hd' τ α β hb
  have hx : Rank.endpoint r (a+1) d ≤ expense r (a+1) d := by
    rw [expense,Rank.endpoint,mul_assoc 2, mul_assoc 2]
    omega
  have hy := ((he.weaken (pow_le_pow_right₀ (radius_ge_one p b r (a+1)) hx)).scale
    (twist_unit p τ r)).sign (parity a r d)
  obtain ⟨U,V,huv,hu,hv⟩ := hy
  refine ⟨_,_,_,_,U.op,V.op,U.nuc,V.nuc,?_,hu,hv⟩
  intro j hj
  rw [mul_assoc,← ht j]
  exact huv j (NeZero.pos j)

theorem three_of_echo (h : unsignedEcho) :
    LargeResidualBox ∧ SpecialResidualBox ∧ PerturbedSawinSum :=
  three_of_operators (operators_of_echo h)

end Fruit.Marked
end
end
