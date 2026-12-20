import Conjectures.TriangleLogSaving.B05bV2.Spectrum

/-! Uniform counting, including where a straight grid meets a transition. -/

noncomputable section
namespace TLSJoin
open Finset Real

theorem positive_gap {x y : ℝ} {m n : ℕ} (hx : x ∈ positive m) (hy : y ∈ positive n)
    (hxy : x < y) :
    ∃ l : ℕ, initial ≤ l ∧ exp (L l / 5) ≤ y ∧ x + mesh (L l) ≤ y := by
  obtain ⟨hm,hl,ht⟩ := positive_data hx
  obtain ⟨hn,hr,hu⟩ := positive_data hy
  have hmn : m ≤ n := le_of_not_gt fun h => by
    linarith [A_mono (hn.trans (Nat.le_succ _)) h]
  have hM := good hm
  rcases (mem_positive.mp hx).2 with hg|hb
  · refine ⟨m,hm,hM.A_lo.trans (hl.trans hxy.le),?_⟩
    have hc := (straight_data hM hg).2
    rcases hmn.eq_or_lt with he|he
    · subst n
      rcases (mem_positive.mp hy).2 with hy'|hy'
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hg
        obtain ⟨j,_,rfl⟩ := mem_image.mp hy'
        exact yg_gap m ((yg_mono m).lt_iff_lt.mp hxy)
      · exact hc.trans (bend_data hy').1
    · exact hc.trans ((D_lt_A m).le.trans
        ((A_mono (hm.trans (Nat.le_succ _)) he).trans hr))
  · obtain ⟨hD,hA⟩ := bend_data hb
    refine ⟨m+1,hm.trans (Nat.le_succ _),hM.D_lo.trans (hD.trans hxy.le),?_⟩
    rcases hmn.eq_or_lt with he|he
    · subst n
      rcases (mem_positive.mp hy).2 with hy'|hy'
      · linarith [(straight_data hM hy').2,mesh_pos (L_pos m)]
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy'
      exact yb_gap m (lt_of_not_ge (fun h =>
        hxy.not_ge (yb_mono _ h (mem_range.mp hi).le))) (mem_range.mp hj).le
    · exact hA.trans ((A_mono (hm.trans (Nat.le_succ _)) he).trans hr)

def window (t : ℝ) : Finset ℝ :=
  (prefixSet ⌈5*(|t|+1)⌉₊).filter (fun y => |y-t| ≤ 1)

def trunc (t : ℝ) : Finset ℝ :=
  (prefixSet ⌈5*t⌉₊).filter (fun y => |y| ≤ t)

theorem window_mem {y t : ℝ} :
    y ∈ window t ↔ |y-t| ≤ 1 ∧ present y := by
  rw [window,mem_filter]
  constructor
  · rintro ⟨hp,hy⟩
    obtain ⟨n,_,hn⟩ := prefix_mem.mp hp
    exact ⟨hy,n,hn⟩
  · rintro ⟨hy,hp⟩
    refine ⟨present_prefix hp (le_trans ?_ (Nat.le_ceil _)),hy⟩
    linarith [abs_sub_abs_le_abs_sub y t]

theorem trunc_mem {y t : ℝ} :
    y ∈ trunc t ↔ |y| ≤ t ∧ present y := by
  rw [trunc,mem_filter]
  constructor
  · rintro ⟨hp,hy⟩
    obtain ⟨n,_,hn⟩ := prefix_mem.mp hp
    exact ⟨hy,n,hn⟩
  · rintro ⟨hy,hp⟩
    exact ⟨present_prefix hp ((mul_le_mul_of_nonneg_left hy (by norm_num)).trans
      (Nat.le_ceil _)),hy⟩

theorem window_size_lower {y t : ℝ} (hy : y ∈ window t) :
    20 ≤ |y| ∧ 20 ≤ log (|t|+2) := by
  obtain ⟨ht,n,hn⟩ := window_mem.mp hy
  have hl := (good (block_data hn).1).large
  have hx := block_height hn
  constructor
  · linarith [add_one_le_exp (L n/5)]
  · rw [Real.le_log_iff_exp_le (by positivity)]
    exact (Real.exp_le_exp.mpr (show 20 ≤ L n/5 by linarith)).trans
      (by linarith [abs_sub_abs_le_abs_sub y t])

private theorem window_gap_aux {x y t : ℝ} (hx : x ∈ window t)
    (hy : y ∈ window t) (hxy : |x| < |y|) :
    6 ≤ 5*log (|t|+2)*(|y|-|x|) := by
  obtain ⟨_,m,hm⟩ := window_mem.mp hx
  obtain ⟨ht,n,hn⟩ := window_mem.mp hy
  obtain ⟨l,_,hl,h⟩ := positive_gap (mem_block_abs.mp hm) (mem_block_abs.mp hn) hxy
  have hu : L l/5 ≤ log (|t|+2) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [abs_sub_abs_le_abs_sub y t])
  have hlow : 6 ≤ L l * mesh (L l) := by
    rw [mul_comm,mesh_mul (L_pos l)]
    linarith [Real.pi_gt_three]
  have hm' := mesh_pos (L_pos l)
  have hp := L_pos l
  exact hlow.trans (mul_le_mul (by linarith) (by linarith) hm'.le (by linarith))

theorem window_gap {x y t : ℝ} (hx : x ∈ window t) (hy : y ∈ window t) (h : x < y) :
    6 ≤ 5*log (|t|+2)*(y-x) := by
  have hl := (window_size_lower hx).2
  rcases lt_trichotomy |x| |y| with hxy|hxy|hxy
  · refine (window_gap_aux hx hy hxy).trans ?_
    exact mul_le_mul_of_nonneg_left (by
      simpa [abs_of_pos (sub_pos.mpr h)] using abs_sub_abs_le_abs_sub y x) (by linarith)
  · rcases abs_eq_abs.mp hxy with he|he
    · exact (h.ne he).elim
    have hlarge := (window_size_lower hy).1
    rw [abs_of_pos (by linarith : 0 < y)] at hlarge
    linarith [(abs_le.mp (window_mem.mp hx).1).1,(abs_le.mp (window_mem.mp hy).1).2]
  · refine (window_gap_aux hy hx hxy).trans ?_
    exact mul_le_mul_of_nonneg_left (by
      simpa [abs_of_neg (sub_neg.mpr h)] using abs_sub_abs_le_abs_sub x y) (by linarith)

theorem window_card (t : ℝ) :
    ((window t).card:ℝ) ≤ 2*log (|t|+2) := by
  rcases (window t).eq_empty_or_nonempty with he|hne
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (log_nonneg (by linarith [abs_nonneg t]))
  have ht := (window_size_lower (min'_mem (window t) hne)).2
  let c := 5 * log (|t|+2) / 6
  let f := fun x : ℝ => ⌊c*(x-t+1)⌋₊
  have hc : 0 ≤ c := by unfold c; linarith
  have hind {x y : ℝ} (hx : x ∈ window t) (hy : y ∈ window t) (hl : x < y) :
      f x < f y := by
    have ha : c*(x-t+1)+1 ≤ c*(y-t+1) := by unfold c; linarith [window_gap hx hy hl]
    have hb : (f x:ℝ) ≤ c*(x-t+1) := Nat.floor_le (mul_nonneg hc
      (by linarith [(abs_le.mp (window_mem.mp hx).1).1]))
    have hw : c*(y-t+1) < (f y:ℝ)+1 := Nat.lt_floor_add_one _
    exact Nat.cast_lt (α := ℝ) |>.mp (by linarith)
  have hb : (window t).card ≤ (range (⌊2*c⌋₊+1)).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      refine mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (window_mem.mp hx).1).2]) hc
    · intro x hx y hy he
      exact le_antisymm (not_lt.mp (fun h => (hind hy hx h).ne he.symm))
        (not_lt.mp (fun h => (hind hx hy h).ne he))
  rw [card_range] at hb
  have hb' := Nat.cast_le (α := ℝ) |>.mpr hb
  rw [Nat.cast_add,Nat.cast_one] at hb'
  have hu := Nat.floor_le (show 0 ≤ 2*c by positivity)
  unfold c at *
  linarith

end TLSJoin
