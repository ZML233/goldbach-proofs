import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Geometry
import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Circle

namespace Winding
open Real Finset
noncomputable section

variable {X L ω r : ℝ} {k : ℕ}

lemma theta_exact (s : Size X L ω r) (hs : Slow X L ω)
    (hk : (k:ℝ) ∈ scan X) (hc : Clear (1/L) (ω * log (k/X))) :
    theta X L ω k =
      2*π*k + ω*log k + π/4 + 1/L - 2*π*((lab (ω*log (k/X)):ℝ) + 1 + ⌈ω⌉) := by
  obtain ⟨hl,hu⟩ := scan_box s.xp hk
  have xp := s.xp
  have kp : 0 < (k:ℝ) := by linarith
  have ht := in_box xp hl hu
  have hp : 1 ≤ 2*π*((k:ℝ)/X) := by nlinarith [ht.1,Real.pi_gt_three]
  unfold theta
  rw [inv_exact s hs hk hc,B,form,loc_atT xp,(stairs_flat s ht hc).1,
    baseWave,liftPos_eq hp,mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0)]
  unfold atT
  rw [Real.log_div kp.ne' xp.ne']
  field_simp
  ring

lemma theta_exp (s : Size X L ω r) (hs : Slow X L ω)
    (hk : (k:ℝ) ∈ scan X) (hc : Clear (1/L) (ω * log (k/X))) :
    e (theta X L ω k - π/4) = e (ω*log k + 1/L) := by
  let n : ℤ := k - (lab (ω*log (k/X)) + 1 + ⌈ω⌉)
  rw [theta_exact s hs hk hc]
  apply Eq.trans _ (e_turn _ n)
  congr 1
  unfold n
  push_cast
  ring

lemma theta_real (s : Size X L ω r) (hs : Slow X L ω)
    (hk : (k:ℝ) ∈ scan X) (hc : Clear r (ω * log (k/X))) :
    theta X L ω k - 2*π*k =
      rep (ω*log (k/X)) + (ω*log X + π/4 + 1/L - 2*π*(1+⌈ω⌉)) := by
  have xp := s.xp
  have kp : 0 < (k:ℝ) := by linarith [(scan_box s.xp hk).1]
  rw [theta_exact s hs hk (hc.mono s.margin),rep,Real.log_div kp.ne' xp.ne']
  ring

lemma core_clear (s : Size X L ω r) {d : ℝ} (hd : d ≤ 1)
    (hk : k ∈ core X) (ho : k ∉ strips X ω d) : Clear d (ω*log (k/X)) := by
  obtain ⟨hl,hu⟩ := scan_box s.xp (core_scan s.xp hk)
  exact clear_of_out s hd hl hu ho

lemma pair_ratio (s : Size X L ω r) (j m : ℕ) (hj : j ∈ Icc 8 (8+⌈log X⌉₊))
    (hk : j*m ∈ core X) :
    ∃ i : ℤ, |ω*log (↑((j+1)*m)/X) - ω*log (↑(j*m)/X) - 2*π*i| ≤ r := by
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have xp := s.xp
  have hp := xp.trans_le (core_bounds xp hk).1
  rw [Nat.cast_mul] at hp
  have mp : 0 < (m:ℝ) := pos_of_mul_pos_right hp hjp.le
  obtain ⟨i,hi⟩ := s.ratios j (by omega) hj₂
  refine ⟨i,?_⟩
  have he : 1 + 1/(j:ℝ) = ((j:ℝ)+1)/j := by rw [add_div,div_self hjp.ne']
  rw [he,Real.log_div (by positivity) hjp.ne'] at hi
  push_cast
  rw [Real.log_div (by positivity) xp.ne',Real.log_div (by positivity) xp.ne',
    Real.log_mul (by positivity) mp.ne',Real.log_mul hjp.ne' mp.ne']
  convert hi using 2
  ring

/- This holds on all undeleted pairs. No extra hypothesis on their
complex approximation errors is needed. -/
lemma increments (s : Size X L ω r) (hs : Slow X L ω)
    (j m : ℕ) (hj : j ∈ Icc 8 (8+⌈log X⌉₊))
    (ha : j*m ∈ core X) (ha' : j*m ∉ strips X ω r)
    (hb : (j+1)*m ∈ core X) (hb' : (j+1)*m ∉ strips X ω r) :
    |(theta X L ω ((j+1)*m) - 2*π*↑((j+1)*m)) -
      (theta X L ω (j*m) - 2*π*↑(j*m))| ≤ r := by
  have hr : r ≤ 1 := by linarith [s.rs]
  have h₁ := core_clear s hr ha ha'
  have h₂ := core_clear s hr hb hb'
  rw [theta_real s hs (core_scan s.xp hb) h₂,theta_real s hs (core_scan s.xp ha) h₁]
  rw [add_sub_add_right_eq_sub]
  exact rep_pair h₁ h₂ s.rp (pair_ratio s j m hj ha)

end
end Winding
