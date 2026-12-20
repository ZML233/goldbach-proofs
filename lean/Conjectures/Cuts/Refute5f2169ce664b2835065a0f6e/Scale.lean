import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Resonance

/- At stage n the auxiliary scale L dominates the logarithm by a large
factor. Its power n+20 still fits below X. The two requirements are
compatible because n is fixed when choosing the sample size. -/
namespace Winding
open Real Filter Finset
noncomputable section

structure Size (X L ω r : ℝ) : Prop where
  rp : 0 < r
  rs : r ≤ 1/100
  wl : 1000 ≤ ω
  wu : ω ≤ L
  xl : 100 ≤ X
  cap : L^20 ≤ X
  margin : 1/L ≤ r
  large : 100000000 * (4 + log X) ≤ L * r^3
  ratios : ∀ j : ℕ, 1 ≤ j → j ≤ 8+⌈log X⌉₊ →
    ∃ n : ℤ, |ω*log (1+1/(j:ℝ)) - 2*π*n| ≤ r
  ends : ∀ i : ℕ, 1 ≤ i → i ≤ 11 → ∃ n : ℤ, |ω*log i - 2*π*n| ≤ r

variable {X L ω r : ℝ}

lemma Size.xp (s : Size X L ω r) : 0 < X := by linarith [s.xl]
lemma Size.wp (s : Size X L ω r) : 0 < ω := by linarith [s.wl]
lemma Size.ll (s : Size X L ω r) : 1000 ≤ L := s.wl.trans s.wu
lemma Size.lp (s : Size X L ω r) : 0 < L := by linarith [s.ll]
lemma Size.l1 (s : Size X L ω r) : 1 ≤ L := by linarith [s.ll]
lemma Size.x1 (s : Size X L ω r) : 1 ≤ X := by linarith [s.xl]
lemma Size.low (s : Size X L ω r) {j : ℕ} (hj : j ≤ 20) : L^j ≤ X :=
  (pow_le_pow_right₀ s.l1 hj).trans s.cap
lemma Size.lx (s : Size X L ω r) : L ≤ X := by simpa using s.low (j := 1) (by decide)
lemma Size.wx (s : Size X L ω r) : 100 * ω ≤ X := calc
  _ ≤ L * L := mul_le_mul (by linarith [s.ll]) s.wu s.wp.le s.lp.le
  _ ≤ X := by rw [← sq]; exact s.low (by decide)

lemma make_size (n : ℕ) :
    ∃ (N : ℕ) (L ω r : ℝ), Size N L ω r ∧ L^(n+20) ≤ N ∧
      (n:ℝ) ≤ L ∧ r*((n:ℝ)+100) = 1 := by
  let r : ℝ := 1/((n:ℝ)+100)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/100 := by
    unfold r
    exact one_div_le_one_div_of_le (by norm_num) (by simp)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hp := (tendsto_rpow_atTop hr).comp ht
  have ha := (isLittleO_log_rpow_atTop hr).bound (show 0 < r^3/200000000 by positivity)
  have he : ∀ᶠ N : ℕ in atTop, ∃ (L ω : ℝ), Size N L ω r ∧ L^(n+20) ≤ N ∧ (n:ℝ) ≤ L := by
    filter_upwards [WrapOsc.resonance r hr, ht.eventually (eventually_ge_atTop 100),
      hp.eventually (eventually_ge_atTop (n:ℝ)), hp.eventually (eventually_ge_atTop (1/r)),
      ht.eventually ha, (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 4)]
      with N hN hx hn hmargin hm hlog
    let X : ℝ := N
    let L : ℝ := X^r
    change 100 ≤ X at hx
    change 4 ≤ log X at hlog
    change 1/r ≤ L at hmargin
    change (n:ℝ) ≤ L at hn
    obtain ⟨ω,hw,hu,h₁,h₂⟩ := hN
    have xp : 0 < X := by linarith
    have lp : 0 < L := by unfold L; positivity
    have large : 100000000 * (4 + log X) ≤ L * r^3 := by
      change ‖log X‖ ≤ r^3/200000000 * ‖L‖ at hm
      rw [Real.norm_of_nonneg (by linarith : 0 ≤ log X),Real.norm_of_nonneg lp.le] at hm
      linarith
    have cap : L^(n+100) = X := by
      unfold L r
      rw [← Real.rpow_natCast, ← Real.rpow_mul xp.le, Nat.cast_add, Nat.cast_ofNat,
        one_div_mul_cancel (by positivity), Real.rpow_one]
    have low (j : ℕ) (hj : j ≤ n + 100) : L^j ≤ X := by
      apply le_trans _ cap.le
      apply pow_le_pow_right₀ _ hj
      change ω ≤ L at hu
      linarith
    have mar : 1/L ≤ r := by
      rw [div_le_iff₀ lp, mul_comm r L]
      exact (div_le_iff₀ hr).mp hmargin
    exact ⟨L,ω,⟨hr,hr',hw,hu,hx,low 20 (by omega),mar,large,h₁,h₂⟩,low _ (by omega),hn⟩
  obtain ⟨N,L,ω,h,h',h''⟩ := he.exists
  exact ⟨N,L,ω,r,h,h',h'',one_div_mul_cancel (by positivity)⟩

end
end Winding
