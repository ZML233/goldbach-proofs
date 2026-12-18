import QuarterProgression12
namespace QuarterFifth.Dyadic11
open Finset DirichletCharacter
open scoped Classical
noncomputable section

def bands12 (R t : ℕ) := (range t).image (fun j => 2^j * R)

theorem bands_cover12 {R Q : ℕ} (hr : 0 < R) {r : ℕ} (hl : R ≤ r) (hu : r ≤ Q) :
    ∃ D ∈ bands12 R (Nat.log 2 (Q/R) + 1), r ∈ Ico D (2*D) := by
  let j := Nat.log 2 (r/R)
  refine ⟨2^j * R, mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le
    (Nat.log_mono_right (Nat.div_le_div_right hu))), rfl⟩, mem_Ico.mpr ⟨?_,?_⟩⟩
  · exact (Nat.le_div_iff_mul_le hr).mp (Nat.pow_log_le_self 2 (Nat.div_pos hl hr).ne')
  · have h := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r/R))
    rw [pow_succ', mul_assoc] at h
    exact h

def kernel12 (x y d : ℝ) := 1/d * (x+2*d) * (y+2*d)

theorem geometric12 (x y R : ℝ) (hr : 0 < R) (t : ℕ) :
    (∑ j ∈ range t, kernel12 x y (2^j * R)) =
    2*x*y/R - 2*x*y/(2^t*R) + 2*t*(x+y) + 4*(2^t*R-R) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, pow_succ]
    push_cast
    unfold kernel12
    field_simp
    ring

def cost12 (Q J l k D : ℕ) : ℝ :=
  (1 + Real.log ↑(Q/D : ℕ))^2 *
    (J * (kernel12 (Real.sqrt l) (Real.sqrt k) D *
      (Real.sqrt l * Real.sqrt ((k : ℝ) * 22050))))

def total12 (Q R J l k : ℕ) : ℝ :=
  (1 + Real.log ↑(Q/R : ℕ))^2 * J * (Real.sqrt l * Real.sqrt ((k : ℝ) * 22050)) *
    (2*Real.sqrt l*Real.sqrt k/R +
      2*((Nat.log 2 (Q/R) : ℝ)+1)*(Real.sqrt l+Real.sqrt k) + 8*Q)

theorem scales12 (Q R J l k : ℕ) (hr : 0 < R) (hq : R ≤ Q) :
    (∑ D ∈ bands12 R (Nat.log 2 (Q/R)+1), cost12 Q J l k D) ≤ total12 Q R J l k := by
  let t := Nat.log 2 (Q/R)+1
  let A := (1 + Real.log ↑(Q/R : ℕ))^2 * J * (Real.sqrt l * Real.sqrt ((k : ℝ) * 22050))
  have ha : 0 ≤ A := by unfold A; positivity
  unfold bands12
  refine (sum_image_le_of_nonneg (by intros; unfold cost12 kernel12; positivity)).trans ?_
  refine le_trans (b := A * ∑ j ∈ range t, kernel12 (Real.sqrt l) (Real.sqrt k) (2^j*R)) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have h1 : R ≤ 2^j*R := Nat.le_mul_of_pos_left _ (by positivity)
    have h2 : 2^j*R ≤ Q := (Nat.le_div_iff_mul_le hr).mp
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ (mem_range.mp hj))).trans
        (Nat.pow_log_le_self 2 (Nat.div_pos hq hr).ne'))
    have h3 : (1:ℝ) ≤ ↑(Q/(2^j*R) : ℕ) := by exact_mod_cast Nat.div_pos h2 (hr.trans_le h1)
    have h4 := Real.log_le_log (zero_lt_one.trans_le h3)
      (show ((Q/(2^j*R) : ℕ) : ℝ) ≤ ↑(Q/R : ℕ) by exact_mod_cast Nat.div_le_div_left h1 hr)
    unfold cost12 A
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg h3))
        (add_le_add_right h4 1) 2) (by unfold kernel12; positivity)) ?_
    exact le_of_eq (by ring)
  · rw [geometric12 _ _ _ (by positivity)]
    unfold total12
    refine mul_le_mul_of_nonneg_left ?_ ha
    have he : (2:ℝ)^t*R ≤ 2*Q := by
      have hh := (Nat.le_div_iff_mul_le hr).mp (Nat.pow_log_le_self 2 (Nat.div_pos hq hr).ne')
      unfold t
      rw [pow_succ', mul_assoc]
      exact_mod_cast Nat.mul_le_mul_left 2 hh
    have hn : 0 ≤ 2*Real.sqrt l*Real.sqrt k/(2^t*R) := by positivity
    have ht : (t : ℝ) = (Nat.log 2 (Q/R) : ℝ)+1 := by simp [t]
    rw [ht]
    linarith [show (0:ℝ) ≤ R by positivity]

theorem budget12 (Q R J l k N : ℕ) (hr : 0 < R)
    (hl : (R:ℝ) ≤ Real.sqrt l) (hk : (R:ℝ) ≤ Real.sqrt k)
    (hq : (Q:ℝ)*R ≤ Real.sqrt l * Real.sqrt k) (hn : l*k ≤ N) :
    total12 Q R J l k ≤ (1 + Real.log ↑(Q/R : ℕ))^2 * J * 149 *
      (10 + 4*((Nat.log 2 (Q/R) : ℝ)+1)) * N / R := by
  let x := Real.sqrt l
  let y := Real.sqrt k
  let t := (Nat.log 2 (Q/R) : ℝ)+1
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have ht : 0 ≤ t := by unfold t; positivity
  have hr' : (0:ℝ) < R := by positivity
  have hb : 2*x*y/R + 2*t*(x+y) + 8*Q ≤ (10+4*t)*(x*y)/R := by
    apply (le_div_iff₀ hr').mpr
    rw [add_mul, add_mul, div_mul_cancel₀ _ hr'.ne']
    have hs : (x+y)*R ≤ 2*(x*y) := by
      linarith [mul_le_mul_of_nonneg_left hk hx, mul_le_mul_of_nonneg_right hl hy]
    linarith [mul_le_mul_of_nonneg_left hs ht]
  have hf : x * Real.sqrt ((k:ℝ)*22050) ≤ x*y*149 := by
    rw [Real.sqrt_mul (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by rw [Real.sqrt_le_iff]; norm_num : Real.sqrt 22050 ≤ 149) hy) hx
  have hp : x*y*(x*y) ≤ (N:ℝ) := by
    rw [← sq, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ l),
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ k)]
    exact_mod_cast hn
  let A := (1 + Real.log ↑(Q/R : ℕ))^2 * J
  have ha : 0 ≤ A := by unfold A; positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hf ha) hb (by positivity)
    (by positivity)).trans ?_
  calc
    _ = A * 149 * (10 + 4*t) * (x*y*(x*y)) / R := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) hr'.le

theorem progression_budget12 (m l k B N J X Q R : ℕ)
    (a : (n : ℕ) → ZMod n) (ha : ∀ n ∈ Icc 1 Q, IsUnit (a n))
    (hr : 0 < R) (hQ : R ≤ Q)
    (hl : (R:ℝ) ≤ Real.sqrt l) (hk : (R:ℝ) ≤ Real.sqrt k)
    (hq : (Q:ℝ)*R ≤ Real.sqrt l * Real.sqrt k) (hs : l*k ≤ N)
    (hb : N^3 ≤ B^50) (hn : 0 < N)
    (hv : ∃ s : ℕ, k*s < N ∧ N^3 ≤ s^50) (hh : m+l < 2^J) :
    (∑ n ∈ Icc 1 Q, ‖deviation12 (Ico m (m+l)) (Ico 1 (1+k)) (triples N X B) (a n)‖) ≤
    (∑ n ∈ Icc 1 Q, invPhi n *
      ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ n)).erase 1).filter
        (fun χ => χ.conductor < R), norm12 m l k B N X n χ) +
    (1 + Real.log ↑(Q/R : ℕ))^2 * J * 149 *
      (10 + 4*((Nat.log 2 (Q/R) : ℝ)+1)) * N / R := by
  refine (progression_strip12 m l k B N J X Q R (bands12 R (Nat.log 2 (Q/R)+1))
    a ha ?_ (fun _ => bands_cover12 hr) hb hn hv hh).trans
    (add_le_add le_rfl ((scales12 Q R J l k hr hQ).trans (budget12 Q R J l k N hr hl hk hq hs)))
  intro D hD
  obtain ⟨j,_,rfl⟩ := mem_image.mp hD
  positivity
#print axioms geometric12
#print axioms scales12
#print axioms progression_budget12
end
end QuarterFifth.Dyadic11
