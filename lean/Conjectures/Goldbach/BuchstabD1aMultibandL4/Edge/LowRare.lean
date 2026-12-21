import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.LowDiff

/- A large square p² dividing n leaves at most L^0.446 choices for
   the cofactor. This estimate needs no asymptotic for primes. -/
noncomputable section
namespace L4Edge.Low
open Finset
open scoped Classical
variable {H L M n p q : ℕ} {m : ℝ}

def bad (L : ℕ) (m : ℝ) (M n : ℕ) : Prop :=
  ¬ (1-delta ≤ expo L n ∧ expo L n*M + 3 ≤ M ∧ Clean L n m)
def source (L : ℕ) := (Ico 1 L).filter Odd
def lost (L : ℕ) (m : ℝ) (M : ℕ) := (source L).filter (bad L m M)
def initial (H : ℕ) := Icc 1 ⌊(H:ℝ)^(1-delta)⌋₊
def top (H L M : ℕ) :=
  (Icc 1 ⌊3*(H:ℝ)*Real.log H/M⌋₊).image (fun j => L-j)
def squares (H : ℕ) :=
  (Icc 1 ⌊(H:ℝ)^(0.5:ℝ)⌋₊).biUnion fun p =>
    (Icc 1 ⌊(H:ℝ)^(0.446:ℝ)⌋₊).image fun t => p^2*t

theorem small_tail (h : 1 < L) (hu : L ≤ H) (hn : 0 < n)
    (he : expo L n < 1-delta) : n ∈ initial H := by
  have hl : (n:ℝ) < (L:ℝ)^(1-delta) := lt_of_not_ge
    (fun hb => he.not_ge ((expo_rpow h hn _).mpr hb))
  exact mem_Icc.mpr ⟨hn,Nat.le_floor (hl.le.trans
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hu) (by norm_num [delta])))⟩

theorem upper_tail (h : 1 < L) (hu : L ≤ H) (hM : 0 < M) (hn : 0 < n)
    (hn' : n < L) (he : (M:ℝ) < expo L n*M + 3) : n ∈ top H L M := by
  have hL : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hlog := Real.log_pos (by exact_mod_cast h : (1:ℝ) < L)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.log_le_sub_one_of_pos (div_pos hn₀ hL)
  rw [Real.log_div hn₀.ne' hL.ne',le_sub_iff_add_le,le_div_iff₀ hL] at hs
  unfold expo at he
  have hl : ((L:ℝ)-n)*M ≤ 3*L*Real.log L := by
    rw [← sub_lt_iff_lt_add,div_mul_eq_mul_div,lt_div_iff₀ hlog] at he
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg M),
      mul_lt_mul_of_pos_right he hL]
  have hH : (L:ℝ) ≤ H := by exact_mod_cast hu
  have htop : ((L-n:ℕ):ℝ) ≤ 3*(H:ℝ)*Real.log H/M := by
    rw [Nat.cast_sub hn'.le,le_div_iff₀ (by positivity : 0 < (M:ℝ))]
    exact hl.trans (mul_le_mul (by linarith) (Real.log_le_log hL hH) hlog.le (by positivity))
  exact mem_image.mpr ⟨L-n,mem_Icc.mpr ⟨by omega,Nat.le_floor htop⟩,by omega⟩

theorem square_tail (h : Level L m) (hu : L ≤ H) (hn : 0 < n)
    (hn' : n < L) (he : ¬ Clean L n m) : n ∈ squares H := by
  unfold Clean at he
  push Not at he
  obtain ⟨p,hp,hpn⟩ := he
  have hp₀ := expo_pos (by linarith [floor_gt h] : 0 < floorExp m) hp
  have hp' : 0 < p := by omega
  have hp₂ : (p:ℝ)^2 ≤ H := by exact_mod_cast (Nat.le_of_dvd hn hpn).trans (hn'.le.trans hu)
  have hpH : (p:ℝ) ≤ (H:ℝ)^(0.5:ℝ) := by
    rw [show (0.5:ℝ)=1/2 by norm_num,← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr hp₂
  obtain ⟨q,rfl⟩ := hpn
  have hq : 0 < q := Nat.pos_of_ne_zero (by intro h0;rw [h0,mul_zero] at hn;omega)
  have hex : expo L q ≤ 0.446 := by
    have h₀ := (expo_mono L hn hn'.le).trans_eq (expo_N h.size)
    rw [sq,expo_mul L (Nat.mul_pos hp' hp') hq,expo_mul L hp' hp'] at h₀
    linarith [floor_gt h]
  have hL : 0 < (L:ℝ) := by exact_mod_cast (by have := h.size; omega : 0 < L)
  have hqH : (q:ℝ) ≤ (H:ℝ)^(0.446:ℝ) := by
    apply le_trans _ (Real.rpow_le_rpow hL.le (Nat.cast_le.mpr hu) (by norm_num))
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow hL]
    exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast h.size : (1:ℝ) < L))).mp hex
  exact mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨hp',Nat.le_floor hpH⟩,
    mem_image.mpr ⟨q,mem_Icc.mpr ⟨hq,Nat.le_floor hqH⟩,rfl⟩⟩

theorem lost_card (h : Level L m) (hu : L ≤ H) (hM : 0 < M) :
    ((lost L m M).card:ℝ) ≤
      (H:ℝ)^(1-delta) + 3*(H:ℝ)*Real.log H/M + (H:ℝ)^(0.5:ℝ)*(H:ℝ)^(0.446:ℝ) := by
  have hb : lost L m M ⊆ initial H ∪ top H L M ∪ squares H := by
    intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    obtain ⟨hn,hn'⟩ := mem_Ico.mp (mem_filter.mp hn).1
    by_cases ha : 1-delta ≤ expo L n
    · by_cases hc : expo L n*M+3 ≤ M
      · exact mem_union_right _ (square_tail h hu hn hn' fun hs => hb ⟨ha,hc,hs⟩)
      exact mem_union_left _ (mem_union_right _ (upper_tail h.size hu hM hn hn' (not_le.mp hc)))
    exact mem_union_left _ (mem_union_left _ (small_tail h.size hu hn (not_le.mp ha)))
  have base {x : ℝ} (hx : 0 ≤ x) : ((Icc 1 ⌊x⌋₊).card:ℝ) ≤ x := by
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le hx
  have h₁ : ((top H L M).card:ℝ) ≤ 3*(H:ℝ)*Real.log H/M := by
    exact le_trans (Nat.cast_le.mpr card_image_le) (base
      (div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg H)) (by positivity)))
  have h₂ : ((squares H).card:ℝ) ≤ (H:ℝ)^(0.5:ℝ)*(H:ℝ)^(0.446:ℝ) := by
    have hs : (squares H).card ≤ (Icc 1 ⌊(H:ℝ)^(0.5:ℝ)⌋₊).card *
        (Icc 1 ⌊(H:ℝ)^(0.446:ℝ)⌋₊).card := by
      unfold squares
      apply card_biUnion_le.trans
      exact (sum_le_sum (g:=fun _ => (Icc 1 ⌊(H:ℝ)^(0.446:ℝ)⌋₊).card)
        fun _ _ => card_image_le).trans_eq (by simp)
    apply (Nat.cast_le (α:=ℝ) |>.mpr hs).trans
    rw [Nat.cast_mul]
    exact mul_le_mul (base (by positivity)) (base (by positivity)) (by positivity) (by positivity)
  have h₃ := (card_le_card hb).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  apply (Nat.cast_le (α:=ℝ) |>.mpr h₃).trans
  rw [Nat.cast_add,Nat.cast_add]
  exact add_le_add (add_le_add (base (by positivity)) h₁) h₂

end L4Edge.Low
end
