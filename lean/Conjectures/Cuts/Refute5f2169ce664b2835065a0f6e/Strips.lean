import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Turns

/- A strip of angular width 2d cuts out at most 1 + 4dX/ω integers.
The estimate is used both with d = 1/L and with d = r. -/
namespace Winding
open Real Finset
noncomputable section

def stripe (X ω d : ℝ) (i : ℤ) :=
  (Icc 1 ⌊2*X⌋₊).filter fun k : ℕ => X/2 ≤ k ∧ |ω*log (k/X) - wall i| ≤ d

def strips (X ω d : ℝ) := (turns ω).biUnion (stripe X ω d)

variable {X L ω r d : ℝ}

lemma in_box (xp : 0 < X) {k : ℕ} (hl : X/2 ≤ (k:ℝ)) (hu : (k:ℝ) ≤ 2*X) :
    (k:ℝ)/X ∈ Set.Icc (1/2:ℝ) 2 :=
  ⟨(le_div_iff₀ xp).mpr (by linarith), (div_le_iff₀ xp).mpr hu⟩

lemma clear_of_out (s : Size X L ω r) (hd : d ≤ 1) {k : ℕ}
    (hl : X/2 ≤ (k:ℝ)) (hu : (k:ℝ) ≤ 2*X) (hk : k ∉ strips X ω d) :
    Clear d (ω*log (k/X)) := by
  intro i
  by_contra! h
  obtain ⟨ha,hb⟩ := angle_bound s.wp (in_box s.xp hl hu)
  have hi := wall_mem s.wl i (by constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2])
  have hk1 : 1 ≤ k := by exact_mod_cast (show 1 ≤ (k:ℝ) by linarith [s.xl])
  exact hk (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1,Nat.le_floor hu⟩,hl,h⟩⟩)

lemma stripe_span (s : Size X L ω r) (hd : 0 < d) {i : ℤ} {k m : ℕ}
    (hk : k ∈ stripe X ω d i) (hm : m ∈ stripe X ω d i) :
    ω*((k:ℝ)-m) ≤ 4*d*X := by
  obtain ⟨hk₁,hk₂,hk₃⟩ := mem_filter.mp hk
  obtain ⟨_,hm₂,hm₃⟩ := mem_filter.mp hm
  have xp := s.xp
  have kp : 0 < (k:ℝ) := by linarith
  have mp : 0 < (m:ℝ) := by linarith
  have ku : (k:ℝ) ≤ 2*X :=
    (Nat.cast_le.mpr (mem_Icc.mp hk₁).2).trans (Nat.floor_le (by positivity))
  have h := Real.one_sub_inv_le_log_of_pos (div_pos kp mp)
  rw [inv_div,Real.log_div kp.ne' mp.ne'] at h
  rw [Real.log_div kp.ne' xp.ne'] at hk₃
  rw [Real.log_div mp.ne' xp.ne'] at hm₃
  have hi : ω*(1-(m:ℝ)/k) ≤ 2*d := by
    linarith only [mul_le_mul_of_nonneg_left h s.wp.le,(abs_le.mp hk₃).2,(abs_le.mp hm₃).1]
  calc
    ω*((k:ℝ)-m) = ω*(1-(m:ℝ)/k)*k := by field_simp
    _ ≤ 2*d*(2*X) := mul_le_mul hi ku kp.le (by positivity)
    _ = 4*d*X := by ring

lemma stripe_card (s : Size X L ω r) (hd : 1/L ≤ d) (i : ℤ) :
    ((stripe X ω d i).card:ℝ) ≤ 5*d*X/ω := by
  have lp := s.lp
  have xp := s.xp
  have wp := s.wp
  have dp : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hw : ω ≤ d*X := calc
    ω ≤ L := s.wu
    _ = (1/L)*L^2 := by field_simp
    _ ≤ d*X := mul_le_mul hd (s.low (by decide)) (by positivity) dp.le
  let S := stripe X ω d i
  rcases S.eq_empty_or_nonempty with h|h
  · rw [show stripe X ω d i = ∅ from h, card_empty,Nat.cast_zero]
    positivity
  let a := S.min' h
  let b := S.max' h
  have ha : a ∈ S := min'_mem _ _
  have hb : b ∈ S := max'_mem _ _
  have hle : a ≤ b := min'_le _ _ hb
  have hsub : S ⊆ Icc a b := fun k hk => mem_Icc.mpr ⟨min'_le _ _ hk, le_max' _ _ hk⟩
  have hc : (S.card:ℝ) ≤ ((Icc a b).card:ℝ) := Nat.cast_le.mpr (card_le_card hsub)
  rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hc
  apply hc.trans
  rw [le_div_iff₀ wp]
  linarith only [stripe_span s dp hb ha,hw]

lemma strips_card (s : Size X L ω r) (hd : 1/L ≤ d) :
    ((strips X ω d).card:ℝ) ≤ 15*d*X := by
  have lp := s.lp
  have xp := s.xp
  have wp := s.wp
  have dp : 0 < d := lt_of_lt_of_le (by positivity) hd
  calc
    _ ≤ ((∑ i ∈ turns ω, (stripe X ω d i).card : ℕ):ℝ) :=
      Nat.cast_le.mpr card_biUnion_le
    _ = ∑ i ∈ turns ω, ((stripe X ω d i).card:ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _i ∈ turns ω, 5*d*X/ω := sum_le_sum (fun i _ => stripe_card s hd i)
    _ = ((turns ω).card : ℝ) * (5*d*X/ω) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 3*ω * (5*d*X/ω) := mul_le_mul_of_nonneg_right (turns_card s.wl) (by positivity)
    _ = 15*d*X := by field_simp; ring

end
end Winding
