import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Scale

namespace Winding
open Real Finset Filter
noncomputable section

/- A representative in [-π,π). We only smooth the jumps at odd multiples
of π. The phase is left unchanged up to whole turns everywhere else. -/
def wall (i : ℤ) : ℝ := 2*π*i - π
def lab (t : ℝ) : ℤ := ⌊(t+π)/(2*π)⌋
def rep (t : ℝ) := t - 2*π*lab t
def turns (ω : ℝ) : Finset ℤ := Icc (-⌈ω⌉) ⌈ω⌉
def Clear (d t : ℝ) := ∀ i : ℤ, d < |t - wall i|

variable {X L ω r t u d : ℝ}

lemma turns_card (hw : 1000 ≤ ω) : ((turns ω).card : ℝ) ≤ 3*ω := by
  have hi : 0 ≤ ⌈ω⌉ := by exact_mod_cast (show (0:ℝ) ≤ ⌈ω⌉ by linarith [Int.le_ceil ω])
  have he : ((turns ω).card : ℤ) = ⌈ω⌉ + 1 - -⌈ω⌉ := by
    rw [turns,Int.card_Icc]
    omega
  have he' : ((turns ω).card : ℝ) = (⌈ω⌉:ℝ) + 1 - -⌈ω⌉ := by exact_mod_cast he
  linarith [Int.ceil_lt_add_one ω]

lemma wall_mem (hw : 1000 ≤ ω) (i : ℤ)
    (h : -ω-10 ≤ wall i ∧ wall i ≤ ω+10) : i ∈ turns ω := by
  have hp := Real.pi_gt_three
  have hq := Real.pi_lt_four
  have hc := Int.le_ceil ω
  have he : 3*ω ≤ π*⌈ω⌉ :=
    mul_le_mul hp.le hc (by linarith) Real.pi_pos.le
  unfold wall at h
  rw [turns, mem_Icc]
  constructor
  · suffices -((⌈ω⌉:ℤ):ℝ) ≤ (i:ℝ) by exact_mod_cast this
    apply le_of_mul_le_mul_left _ Real.pi_pos
    linarith [h.1]
  · suffices (i:ℝ) ≤ (⌈ω⌉:ℝ) by exact_mod_cast this
    apply le_of_mul_le_mul_left _ Real.pi_pos
    linarith [h.2]

lemma angle_bound (hw : 0 < ω) (ht : t ∈ Set.Icc (1/2:ℝ) 2) :
    -ω ≤ ω * log t ∧ ω * log t ≤ ω := by
  have tp : 0 < t := by linarith [ht.1]
  have ht' := Real.one_sub_inv_le_log_of_pos tp
  have hu : t⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ tp]; linarith [ht.1]
  have hl : -1 ≤ log t := by linarith
  have hr : log t ≤ 1 := by linarith [Real.log_le_sub_one_of_pos tp,ht.2]
  constructor
  · simpa using mul_le_mul_of_nonneg_left hl hw.le
  · simpa using mul_le_mul_of_nonneg_left hr hw.le

lemma lab_le (i : ℤ) : i ≤ lab t ↔ wall i ≤ t := by
  rw [lab, Int.le_floor, le_div_iff₀ (by positivity : 0 < 2*π)]
  unfold wall
  constructor <;> intro h <;> linarith

lemma lab_bounds (t : ℝ) : wall (lab t) ≤ t ∧ t < wall (lab t + 1) := by
  exact ⟨(lab_le _).mp le_rfl,lt_of_not_ge fun h => by
    have := (lab_le _).mpr h
    omega⟩

lemma lab_mem (hw : 1000 ≤ ω) (ht : -ω ≤ t ∧ t ≤ ω) : lab t ∈ turns ω := by
  apply wall_mem hw
  obtain ⟨hl,hu⟩ := lab_bounds t
  unfold wall at *
  push_cast at hu
  constructor <;> linarith [ht.1,ht.2,Real.pi_lt_four]

lemma rep_safe (hc : Clear d t) : -π+d < rep t ∧ rep t < π-d := by
  have hl := hc (lab t)
  have hu := hc (lab t + 1)
  obtain ⟨hl',hu'⟩ := lab_bounds t
  rw [abs_of_nonneg (sub_nonneg.mpr hl')] at hl
  rw [abs_of_neg (sub_neg.mpr hu')] at hu
  unfold wall at hl hu
  push_cast at hu
  unfold rep
  constructor <;> linarith

lemma Clear.mono (h : Clear d t) {e : ℝ} (he : e ≤ d) : Clear e t :=
  fun i => he.trans_lt (h i)

lemma rep_pair (hc : Clear r t) (hc' : Clear r u) (hr : 0 < r)
    (h : ∃ n : ℤ, |u - t - 2*π*n| ≤ r) : |rep u - rep t| ≤ r := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨ht₁,ht₂⟩ := rep_safe hc
  obtain ⟨hu₁,hu₂⟩ := rep_safe hc'
  unfold rep at *
  have he : lab u - lab t = n := by
    rcases lt_trichotomy (lab u - lab t) n with hlt|he|hgt
    · have a : ((lab u:ℝ) - lab t) + 1 ≤ n := by exact_mod_cast (show lab u-lab t+1 ≤ n by omega)
      linarith [mul_le_mul_of_nonneg_left a Real.pi_pos.le, (abs_le.mp hn).1]
    · exact he
    · have a : (n:ℝ) + 1 ≤ (lab u:ℝ) - lab t := by exact_mod_cast (show n+1 ≤ lab u-lab t by omega)
      linarith [mul_le_mul_of_nonneg_left a Real.pi_pos.le, (abs_le.mp hn).2]
  rw [← he, Int.cast_sub] at hn
  convert hn using 2
  ring

lemma clear_near (h : ∃ n : ℤ, |t-2*π*n| ≤ 2*r) (hr : r ≤ 1/100) : Clear r t := by
  obtain ⟨n,hn⟩ := h
  intro i
  unfold wall
  rcases le_or_gt i n with hi|hi
  · have a : (i:ℝ) ≤ n := by exact_mod_cast hi
    exact lt_of_lt_of_le (by linarith [mul_le_mul_of_nonneg_left a Real.pi_pos.le,
      Real.pi_gt_three,(abs_le.mp hn).1]) (le_abs_self _)
  · have a : (n:ℝ) + 1 ≤ i := by exact_mod_cast (show n+1 ≤ i by omega)
    exact lt_of_lt_of_le (by linarith [mul_le_mul_of_nonneg_left a Real.pi_pos.le,
      Real.pi_gt_three,(abs_le.mp hn).2]) (neg_le_abs _)

lemma Size.endpoint (s : Size X L ω r) (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 11) :
    Clear r (ω * log ((i:ℝ)/8)) := by
  apply clear_near _ s.rs
  obtain ⟨n,hn⟩ := s.ends i hi hi'
  obtain ⟨m,hm⟩ := s.ends 8 (by decide) (by decide)
  norm_num at hm
  refine ⟨n-m,?_⟩
  rw [Real.log_div (by positivity) (by norm_num),Int.cast_sub,
    show ω*(log i - log 8) - 2*π*((n:ℝ)-m) =
      ω*log i - 2*π*n - (ω*log 8 - 2*π*m) by ring]
  apply (abs_sub _ _).trans
  linarith

end
end Winding
