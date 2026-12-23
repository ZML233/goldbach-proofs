import Conjectures.TriangleLogSaving.Pf17.Setup
import Conjectures.TriangleLogSaving.Pf17.Masks

-- FTParseval
noncomputable section
namespace PF
open scoped Classical

/-- Orthogonality on the full residue system, indexed by natural numbers. -/
theorem ft_orth (X r s : ℕ) (hr : r < 4*X+1) (hs : s < 4*X+1) :
    (∑ k : ZMod (4*X+1), ZMod.stdAddChar (k * (r : ZMod (4*X+1))) *
      star (ZMod.stdAddChar (k * (s : ZMod (4*X+1))))) =
    if r = s then (4*(X:ℂ)+1) else 0 := by
  have hR : 0 < ringChar (ZMod (4*X+1)) := by rw [ringChar.eq (ZMod (4*X+1)) (4*X+1)]; omega
  have hstar (j : ZMod (4*X+1)) : star (ZMod.stdAddChar j) = ZMod.stdAddChar (-j) :=
    AddChar.starComp_apply (φ := ZMod.stdAddChar) hR j
  simp_rw [hstar, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _), ZMod.card]
  simp only [sub_eq_zero, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr,
    Nat.mod_eq_of_lt hs]
  split <;> push_cast <;> rfl

private theorem ft_square (X : ℕ) (f : ℕ → ℝ) (k : ZMod (4*X+1)) :
    (‖FT X f k‖ : ℂ)^2 =
      ∑ x ∈ window X, ∑ y ∈ window X,
        ((f x : ℂ) * (f y : ℂ)) * (ZMod.stdAddChar (k * (x : ZMod (4*X+1))) * star (ZMod.stdAddChar (k * (y : ZMod (4*X+1))))) := by
  have h (z : ℂ) : (‖z‖ : ℂ)^2 = z * star z := (Complex.mul_conj' z).symm
  have hc (r : ℝ) : star (r:ℂ) = (r:ℂ) := Complex.conj_ofReal r
  rw [h, FT, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [star_mul, hc]
  ring

/-- Parseval for the unnormalised transform of the zero extension of a real row. -/
theorem ft_parseval (X : ℕ) (f : ℕ → ℝ) :
    (∑ k : ZMod (4*X+1), ‖FT X f k‖^2) =
    (4*(X:ℝ)+1) * ∑ x ∈ window X, (f x)^2 := by
  have hlt (x : ℕ) (hx : x ∈ window X) : x < 4*X+1 := by
    have h : x < 2*X := Finset.mem_range.mp hx
    omega
  apply Complex.ofReal_injective
  push_cast
  simp_rw [ft_square X f]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ y ∈ window X,
        ((f x : ℂ) * (f y : ℂ)) * (if x = y then (4*(X:ℂ)+1) else 0) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.mul_sum, ft_orth X x y (hlt x hx) (hlt y hy)]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem x hx]
      · simp only [ite_true]
        ring
      · intro y _ hy
        rw [ite_eq_right (Ne.symm hy), mul_zero]

end PF
end

-- FTIdentity
noncomputable section
namespace PF

private theorem ft_select {X n q x : ℕ} (hn : n < 2*X) (hq : q < 2*X) (hx : x < 2*X)
    (u v : ℂ) :
    (∑ k : ZMod (4*X+1),
      (u * ZMod.stdAddChar (k * (q : ZMod (4*X+1)))) *
      (v * ZMod.stdAddChar (k * (x : ZMod (4*X+1)))) *
      star (ZMod.stdAddChar (k * (n : ZMod (4*X+1))))) =
      if q+x = n then (4*(X:ℂ)+1) * (u*v) else 0 := by
  have he := ft_orth X (q+x) n (by omega) (by omega)
  calc
    _ = u*v * ∑ k : ZMod (4*X+1),
        ZMod.stdAddChar (k * ((q+x : ℕ) : ZMod (4*X+1))) *
        star (ZMod.stdAddChar (k * (n : ZMod (4*X+1)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_add, mul_add, AddChar.map_add_eq_mul]
      ring
    _ = _ := by rw [he]; split <;> ring

private theorem ft_inverse {X n : ℕ} (hn : n ∈ window X) (a b : ℕ → ℝ) :
    (∑ k : ZMod (4*X+1), FT X a k * FT X b k *
      star (ZMod.stdAddChar (k * (n : ZMod (4*X+1))))) =
    (4*(X:ℂ)+1) * (conv X n a b : ℂ) := by
  have hn' : n < 2*X := Finset.mem_range.mp hn
  simp only [FT, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, conv, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' : q < 2*X := Finset.mem_range.mp hq
  rw [Finset.sum_comm]
  have hsel (x : ℕ) (hx : x ∈ window X) :=
    ft_select hn' hq' (Finset.mem_range.mp hx) (a q) (b x)
  rw [Finset.sum_congr rfl hsel]
  by_cases h : q ≤ n
  · have hmem : n-q ∈ window X := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem (n-q) hmem, ite_eq_left (Nat.add_sub_of_le h), ite_eq_left h,
      Complex.ofReal_mul]
    intro x _ hx
    exact ite_eq_right (by omega)
  · rw [ite_eq_right h, Complex.ofReal_zero, mul_zero]
    exact Finset.sum_eq_zero fun x _ => ite_eq_right (by omega)

/-- The modulus is larger than every sum of two indices from the window.
The Fourier orthogonality relation therefore selects the ordinary convolution. -/
theorem ft_identity (X : ℕ) (a b c : ℕ → ℝ) :
    ((4*(X:ℂ)+1) * (∑ n ∈ window X, (c n : ℂ) * (conv X n a b : ℂ))) =
      ∑ k : ZMod (4*X+1), FT X a k * FT X b k * star (FT X c k) := by
  have hc (k : ZMod (4*X+1)) : star (FT X c k) =
      ∑ n ∈ window X, star (ZMod.stdAddChar (k * (n : ZMod (4*X+1)))) * (c n : ℂ) := by
    simp only [FT, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
  simp only [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ft_inverse hn a b]
  ring

end PF
end

-- FTFreeze
noncomputable section
namespace PF
open scoped Classical
open Filter

private lemma freeze_tw {X n : ℕ} (hn : n ∈ E X) (U : Finset ℕ) :
    tw X n U = conv X n (fixedVec U) (slice X n) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
  unfold tw ip conv
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ≤ n
  · rw [ite_eq_left hq, fixedVec, vec, mul_assoc]
    have hi : interval n q ↔ n ≤ 4*(n-q) ∧ 2*(n-q) < n := by
      unfold interval
      omega
    by_cases h : interval n q
    · obtain ⟨h₁,h₂⟩ := hi.mp h
      have hx : X ≤ 4*(n-q) := hl.trans h₁
      have hx' : n-q ≤ X := by omega
      simp [residual, h, slice, h₁, h₂, f0, hx, hx', y]
    · rw [slice, ite_eq_right (mt hi.mpr h)]
      simp [residual, h]
  · have hi : ¬ interval n q := fun h => hq h.1.le
    simp [hq, vec, residual, hi]

private def freeze_edge (X n m c : ℕ) :=
  (window X).filter fun q => q ≤ n ∧ m ≤ c*(n-q) ∧ c*(n-q) < n

private lemma freeze_edge_card {X n m c : ℕ} (hc : 0 < c) :
    (freeze_edge X n m c).card ≤ n - m := by
  rw [← Nat.card_Ico m n]
  apply Finset.card_le_card_of_injOn (fun q => c*(n-q))
  · intro q hq
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hq).2.2
  · intro q hq r hr hqr
    have h₁ := (Finset.mem_filter.mp hq).2.1
    have h₂ := (Finset.mem_filter.mp hr).2.1
    have h₃ := Nat.eq_of_mul_eq_mul_left hc hqr
    omega

private def freeze_term (X n m : ℕ) (U : Finset ℕ) (q : ℕ) : ℝ :=
  if q ≤ n then fixedVec U q * slice X m (n-q) else 0

private lemma freeze_term_le {X : ℕ} (hx : ∀ x : ℕ, |f0 X x| ≤ 1) (n m : ℕ)
    (U : Finset ℕ) (q : ℕ) : |freeze_term X n m U q| ≤ 1 := by
  unfold freeze_term fixedVec primes slice
  split_ifs <;> simp [chi, abs_mul, abs_pow, hx]

private lemma freeze_eq {X n m q : ℕ} (hm : m ≤ n) (U : Finset ℕ) (hq : q ∈ window X)
    (h : q ∉ freeze_edge X n m 2 ∪ freeze_edge X n m 4) :
    freeze_term X n n U q = freeze_term X n m U q := by
  unfold freeze_term
  by_cases hqn : q ≤ n
  · simp only [Finset.mem_union, freeze_edge, Finset.mem_filter, hq, hqn, true_and] at h
    have he : (n ≤ 4*(n-q) ∧ 2*(n-q) < n) ↔ (m ≤ 4*(n-q) ∧ 2*(n-q) < m) := by
      omega
    simp only [slice, he]
  · simp [hqn]

theorem freeze_error : ∀ᶠ X : ℕ in atTop, ∀ n ∈ E X, ∀ m H : ℕ,
    m ≤ n → n < m+H → ∀ U : Finset ℕ,
    |tw X n U - conv X n (fixedVec U) (slice X m)| ≤ 4 * (H:ℝ) := by
  filter_upwards [f0_abs] with X hx
  intro n hn m H hm hH U
  rw [freeze_tw hn]
  let B := freeze_edge X n m 2 ∪ freeze_edge X n m 4
  have hB : B ⊆ window X := Finset.union_subset
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc : B.card ≤ 2*H := by
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add (freeze_edge_card (by decide)) (freeze_edge_card (by decide))).trans ?_
    omega
  let f := fun q => freeze_term X n n U q - freeze_term X n m U q
  have hs : ∑ q ∈ B, f q = ∑ q ∈ window X, f q := by
    refine Finset.sum_subset hB fun q hq h => ?_
    exact sub_eq_zero.mpr (freeze_eq hm U hq h)
  rw [conv, conv, ← Finset.sum_sub_distrib]
  change |∑ q ∈ window X, f q| ≤ _
  rw [← hs]
  refine (Finset.abs_sum_le_sum_abs f B).trans ?_
  calc
    _ ≤ ∑ _q ∈ B, (2:ℝ) := by
      apply Finset.sum_le_sum
      intro q _
      have h₁ := abs_le.mp (freeze_term_le hx n n U q)
      have h₂ := abs_le.mp (freeze_term_le hx n m U q)
      unfold f
      rw [abs_le]
      constructor <;> linarith only [h₁,h₂]
    _ = (B.card:ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (H:ℝ) := by
      have : (B.card:ℝ) ≤ 2 * H := by exact_mod_cast hc
      linarith only [this]

end PF
end

-- FixedFourier
noncomputable section
namespace PF
open scoped Classical
open Filter

private theorem fixed_energy {X : ℕ} (a : ℕ → ℝ)
    (ha : ∀ x, |a x| ≤ 1) :
    (∑ k : ZMod (4*X+1), ‖FT X a k‖^2) ≤ (4*(X:ℝ)+1) * (2*X) := by
  rw [ft_parseval]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ _x ∈ window X, (1:ℝ) :=
      Finset.sum_le_sum fun x _ => (sq_le_one_iff_abs_le_one _).mpr (ha x)
    _ = _ := by simp [window]

private theorem fixed_term {R : ℝ} (a b c : ℂ) (hb : ‖b‖ ≤ R) :
    ‖a * b * star c‖ ≤ R * ((‖a‖^2 + ‖c‖^2) / 2) := by
  rw [norm_mul, norm_mul, norm_star]
  have hR := (norm_nonneg b).trans hb
  calc
    _ = ‖b‖ * (‖a‖ * ‖c‖) := by ring
    _ ≤ R * ((‖a‖^2 + ‖c‖^2) / 2) :=
      mul_le_mul hb (by nlinarith only [sq_nonneg (‖a‖ - ‖c‖)]) (by positivity) hR

private theorem fixed_corr {X : ℕ} {R : ℝ} (a b c : ℕ → ℝ)
    (ha : ∀ x, |a x| ≤ 1) (hb : ∀ k, ‖FT X b k‖ ≤ R) (hc : ∀ x, |c x| ≤ 1) :
    |∑ n ∈ window X, c n * conv X n a b| ≤ 2 * X * R := by
  have hR := (norm_nonneg _).trans (hb 0)
  have hcast : ((↑((4*(X:ℝ)+1)*(∑ n ∈ window X, c n * conv X n a b)) : ℂ)) =
      ∑ k : ZMod (4*X+1), FT X a k * FT X b k * star (FT X c k) := by
    push_cast
    exact ft_identity X a b c
  have hnorm := congrArg norm hcast
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4*(X:ℝ)+1)]
    at hnorm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*(X:ℝ)+1)
  rw [hnorm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k : ZMod (4*X+1), R * ((‖FT X a k‖^2 + ‖FT X c k‖^2) / 2) :=
      Finset.sum_le_sum fun k _ => fixed_term _ _ _ (hb k)
    _ = R * (((∑ k : ZMod (4*X+1), ‖FT X a k‖^2) +
      (∑ k : ZMod (4*X+1), ‖FT X c k‖^2)) / 2) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ R * (((4*(X:ℝ)+1) * (2*X) + (4*(X:ℝ)+1) * (2*X)) / 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (add_le_add (fixed_energy (X := X) a ha) (fixed_energy (X := X) c hc)) (by norm_num)) hR
    _ = _ := by ring

private theorem fixed_l1 {X : ℕ} {R : ℝ} (U : Finset ℕ) (b : ℕ → ℝ)
    (hb : ∀ k, ‖FT X b k‖ ≤ R) :
    (∑ n ∈ window X, |conv X n (fixedVec U) b|) ≤ 2 * X * R := by
  let c := fun n => if 0 ≤ conv X n (fixedVec U) b then (1:ℝ) else -1
  have ha : ∀ x, |fixedVec U x| ≤ 1 := by
    intro x
    simp [fixedVec, primes, chi]
    split <;> norm_num
  have hc : ∀ x, |c x| ≤ 1 := fun x => by unfold c; split <;> norm_num
  have he : ∀ n, |conv X n (fixedVec U) b| = c n * conv X n (fixedVec U) b := by
    intro n
    unfold c
    split
    next h => rw [abs_of_nonneg h, one_mul]
    next h => rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]
  simp_rw [he]
  exact (le_abs_self _).trans (fixed_corr _ _ c ha hb hc)

private theorem fixed_slice {X : ℕ} {R : ℝ}
    (hf : ∀ a b : ℕ, ∀ k : ZMod (4*X+1),
      ‖FT X (fun x => if x ∈ Finset.Ico a b then f0 X x else 0) k‖ ≤ R)
    (m : ℕ) (k : ZMod (4*X+1)) : ‖FT X (slice X m) k‖ ≤ R := by
  have he : slice X m = fun x =>
      if x ∈ Finset.Ico ((m+3)/4) ((m+1)/2) then f0 X x else 0 := by
    funext x
    unfold slice
    simp only [Finset.mem_Ico]
    split <;> split <;> first | rfl | omega
  rw [he]
  exact hf _ _ _

private theorem fixed_blocks {X H M : ℕ} {B : ℝ} (hH : 0 < H) (hM : 2*X ≤ M*H)
    (U : Finset ℕ)
    (herr : ∀ n ∈ E X, ∀ m H : ℕ, m ≤ n → n < m+H → ∀ U : Finset ℕ,
      |tw X n U - conv X n (fixedVec U) (slice X m)| ≤ 4 * (H:ℝ))
    (hf : ∀ m, (∑ n ∈ window X, |conv X n (fixedVec U) (slice X m)|) ≤ B) :
    (∑ n ∈ E X, |tw X n U|) ≤ M * B + (2 * (X:ℝ)) * (4 * H) := by
  have hs : E X ⊆ window X := fun _ h =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2
  let F := fun n j => |conv X n (fixedVec U) (slice X (j*H))|
  have hrow : ∀ n ∈ E X, |tw X n U| ≤ (∑ j ∈ Finset.range M, F n j) + 4 * H := by
    intro n hn
    have hj : n/H ∈ Finset.range M :=
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hH).mpr ((Finset.mem_range.mp (hs hn)).trans_le hM))
    have h₁ := Nat.div_mul_le_self n H
    have h₂ : n < n/H*H + H := by
      simpa [Nat.add_mul] using (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self (n/H))
    have h := herr n hn (n/H*H) H h₁ h₂ U
    have hmain : F n (n/H) ≤ ∑ j ∈ Finset.range M, F n j :=
      Finset.single_le_sum (fun _ _ => abs_nonneg _) hj
    refine le_trans ?_ (add_le_add hmain h)
    unfold F
    simpa [add_sub_cancel] using abs_add_le (conv X n (fixedVec U) (slice X (n/H*H)))
      (tw X n U - conv X n (fixedVec U) (slice X (n/H*H)))
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _j ∈ Finset.range M, B := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)).trans
          (hf (j*H))
      _ = _ := by simp
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hcard := Finset.card_le_card hs
    rw [window, Finset.card_range] at hcard
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private theorem fixed_cover {X : ℕ} {Y : ℝ} (hY : 1 ≤ Y) (hX : Y ≤ (X:ℝ)) :
    ∃ M H : ℕ, 0 < H ∧ 2*X ≤ M*H ∧ (M:ℝ) ≤ 4*Y ∧ (H:ℝ) ≤ 2*(X/Y) := by
  have hY' : 0 < Y := by linarith
  have hx : 1 ≤ (X:ℝ)/Y := (one_le_div hY').mpr hX
  refine ⟨⌈2*Y⌉₊, ⌈(X:ℝ)/Y⌉₊, Nat.ceil_pos.mpr (by linarith), ?_, ?_, ?_⟩
  · have hc : 2*(X:ℝ) ≤ (⌈2*Y⌉₊:ℝ) * ⌈(X:ℝ)/Y⌉₊ := by
      calc
        _ = (2*Y)*((X:ℝ)/Y) := by field_simp
        _ ≤ _ := mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
    exact_mod_cast hc
  · refine (Nat.ceil_le_two_mul (a := 2*Y) (by linarith)).trans_eq ?_
    ring
  · exact Nat.ceil_le_two_mul (by linarith)

private theorem fixed_cost {x y z l M H : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (hl : 24 ≤ l)
    (hy : y = z*l) (hM : M ≤ 4*y) (hH : H ≤ 2*(x/y)) :
    M * (2*x*(x/y^2)) + 2*x*(4*H) ≤ x^2/z := by
  have hl' : 0 < l := by linarith
  have hy' : 0 < y := hy.symm ▸ mul_pos hz hl'
  calc
    _ ≤ 4*y * (2*x*(x/y^2)) + 2*x*(4*(2*(x/y))) := add_le_add
        (mul_le_mul_of_nonneg_right hM (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity))
    _ = 24 * (x^2/y) := by field_simp; ring
    _ ≤ l * (x^2/y) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = x^2/z := by rw [hy]; field_simp

theorem fixed_of_fourier_any (h : FourierBound) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ U : Finset ℕ,
      (∑ n ∈ E X, |tw X n U|) ≤ (X:ℝ)^2 / (Real.log X)^A := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop ((A+1:ℕ):ℝ)
    (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h ((A+1)*2), freeze_error,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 24),
    tendsto_natCast_atTop_atTop.eventually hsmall] with X hf he hl hs U
  have hlog : 24 ≤ Real.log X := hl
  have hpos : 0 < Real.log X := by linarith
  have hY := one_le_pow₀ (show 1 ≤ Real.log X by linarith) (n := A+1)
  have hX : (Real.log X)^(A+1) ≤ (X:ℝ) := by
    simpa only [Real.rpow_one, Real.rpow_natCast, Real.norm_of_nonneg (Nat.cast_nonneg X),
      Real.norm_of_nonneg (pow_nonneg hpos.le (A+1)), one_mul] using hs
  obtain ⟨M,H,hH,hm,hM',hH'⟩ := fixed_cover hY hX
  rw [pow_mul] at hf
  refine (fixed_blocks hH hm U he (fun m => fixed_l1 U (slice X m) (fixed_slice hf m))).trans ?_
  exact fixed_cost (by positivity) (by positivity) hlog (pow_succ (Real.log X) A) hM' hH'

theorem fixed_of_fourier (h : FourierBound) : FixedMasks :=
  fixed_of_fourier_any h (25*(2200+5))

end PF
end
