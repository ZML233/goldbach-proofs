import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

private theorem midChord : (by classical exact ∀ {a x y z : ℚ} {f : ℚ → ℝ} (h : ∀ ⦃u t : ℚ⦄, a ≤ u → 0 < t → f (u + t) + f (u + t) ≤ f u + f (u + t + t)) (hx : a ≤ x) (hxy : x ≤ y) (hyz : y ≤ z), (z - (x : ℝ)) * (f y - f x) ≤ (y - (x : ℝ)) * (f z - f x)) := by
  classical
  intro a x y z f h hx hxy hyz
  rcases hyz.eq_or_lt with rfl|hzy
  · exact le_rfl
  let r := (y-x)/(z-y)
  let n := r.den
  let m := r.num.toNat
  let t := (z-y)/(n:ℚ)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz)
  have hn : 0 < (n:ℚ) := by exact_mod_cast r.den_pos
  have ht : 0 < t := div_pos (sub_pos.mpr hzy) hn
  have hnz : (n:ℚ)*t = z-y := mul_div_cancel₀ _ hn.ne'
  have hmx : (m:ℚ)*t = y-x := by
    have hq : (m:ℚ) = (r.num:ℚ) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)]
    rw [hq]
    unfold t n
    rw [mul_div_left_comm, r.num_div_den]
    exact mul_div_cancel₀ _ (sub_pos.mpr hzy).ne'
  let G := fun u => f (u+t) - f u
  have inc (u) (hu : a ≤ u) : G u ≤ G (u+t) := by
    unfold G
    linarith only [h hu ht]
  have hh (k : ℕ) : (k:ℝ)*G y ≤ f (y+k*t) - f y ∧ G y ≤ G (y+k*t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,Nat.cast_succ,add_mul (k:ℚ),one_mul,← add_assoc]
      refine ⟨?_,ih.2.trans (inc _ (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) k) ht.le]))⟩
      unfold G at *
      linarith only [ih.1,ih.2]
  have hl (k : ℕ) (hk : a ≤ y-k*t) :
      f y - f (y-k*t) ≤ (k:ℝ)*G y ∧ G (y-k*t) ≤ G y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul] at hk
      specialize ih (by linarith)
      have hi := inc _ hk
      rw [show y-(k*t+t)+t = y-k*t by ring] at hi
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul]
      have he := hi.trans ih.2
      refine ⟨?_,he⟩
      unfold G at he
      rw [show y-(k*t+t)+t = y-k*t by ring] at he
      linarith only [ih.1,he]
  have hu := (hh n).1
  have hd := (hl m (by linarith)).1
  rw [hnz,add_sub_cancel] at hu
  rw [hmx,sub_sub_cancel] at hd
  have hz : (z:ℝ) - y = n*(t:ℝ) := by exact_mod_cast hnz.symm
  have hy : (y:ℝ) - x = m*(t:ℝ) := by exact_mod_cast hmx.symm
  have hd' := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)
  have hu' := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) m)
  have hmn : (n:ℝ)*(f y-f x) ≤ (m:ℝ)*(f z-f y) := by linarith only [hd',hu']
  have ht' : (0:ℝ) ≤ t := by exact_mod_cast ht.le
  have step := mul_le_mul_of_nonneg_right hmn ht'
  rw [show (z:ℝ) - x = (z-y:ℝ) + (y-x:ℝ) by ring,hz,hy]
  linarith only [step]


theorem Conjectures.Bsd.ClosureMidconvexLeftDeriv : (by classical exact ∀ {a x : ℚ} {f : ℚ → ℝ} (h : ∀ ⦃u t : ℚ⦄, a ≤ u → 0 < t → f (u + t) + f (u + t) ≤ f u + f (u + t + t)) (hx : a < x), ∃ d : ℝ, Filter.Tendsto (fun t : ℚ => (f x - f (x - t)) / (t : ℝ)) (nhdsWithin (0 : ℚ) (Set.Ioi 0)) (nhds d)) := by
  intro a x f h hx
  let D (t : ℚ) := (f x - f (x-t))/(t:ℝ)
  let S := D '' Set.Ioc 0 (x-a)
  have hs : S.Nonempty := ⟨D (x-a), x-a, ⟨sub_pos.mpr hx, le_rfl⟩, rfl⟩
  have hb : BddAbove S := by
    refine ⟨f (x+1) - f x,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨ht0,ht1⟩ := ht
    have H := midChord (a := a) (x := x-t) (y := x) (z := x+1) h
      (by linarith) (by linarith) (by linarith)
    push_cast at H
    apply (div_le_iff₀ (by exact_mod_cast ht0 : 0 < (t:ℝ))).mpr
    linarith only [H]
  have hmono (s t : ℚ) (h0 : 0 < s) (hst : s ≤ t) (ht : t ≤ x-a) : D t ≤ D s := by
    have H := midChord (a := a) (x := x-t) (y := x-s) (z := x) h
      (by linarith) (by linarith) (by linarith)
    push_cast at H
    apply (div_le_div_iff₀ (by exact_mod_cast h0.trans_le hst : 0 < (t:ℝ))
      (by exact_mod_cast h0 : 0 < (s:ℝ))).mpr
    linarith only [H]
  refine ⟨sSup S,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb'
    obtain ⟨_,⟨t,ht,rfl⟩,hbt⟩ := exists_lt_of_lt_csSup hs hb'
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs'
    exact hbt.trans_le (hmono _ _ hs'.1 hs'.2.le ht.2)
  · intro b hb'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx)] with t ht
    exact lt_of_le_of_lt (le_csSup hb ⟨t,⟨ht.1,ht.2.le⟩,rfl⟩) hb'
