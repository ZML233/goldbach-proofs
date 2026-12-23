import Conjectures.TriangleLogSaving.Pf16.Setup

-- CoverScalar
namespace Six
open Filter Real

private theorem cover_log_margin : ∀ᶠ L : ℝ in atTop, 1000*(log L)^2 ≤ L := by
  have h := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1)).def (by norm_num : (0:ℝ) < 1/1000)
  filter_upwards [eventually_gt_atTop 0, h] with L hL ho
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hL.le] at ho
  linarith only [ho]

private theorem cover_budget {X : ℕ}
    (hL : 0 < log X) (hj : 1 ≤ log (log X)) (hm : 1000*(log (log X))^2 ≤ log X) :
    10 ≤ eta X * log X ∧
    16 * (log X)^130 * big X ≤ exp (eta X * log X / 5) := by
  have hjp := zero_lt_one.trans_le hj
  have he : 1 / log (log X) ≤ eta X := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hj (by norm_num)
  have hu : log X / log (log X) ≤ eta X * log X := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using mul_le_mul_of_nonneg_right he hL.le
  have hd : 1000*log (log X) ≤ log X / log (log X) := by
    apply (le_div_iff₀ hjp).mpr
    linarith only [hm]
  refine ⟨by linarith only [hu,hd,hj], ?_⟩
  unfold big
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_exp, log_exp, log_pow, mul_comm (1000:ℝ), ← div_div]
  push_cast
  linarith only [hu,hd,hj, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]

private theorem cover_floor_top {X : ℕ} {T : Finset ℕ} (ht : size X T)
    (he : 0 < eta X) (he' : eta X ≤ 1/2) (hL : 10 ≤ eta X * log X)
    {b : ℕ} (hb : (b:ℝ) ≤ (1/2-eta X)*T.card) :
    (b:ℝ) ≤ (1-eta X)*log X / (2*log 2) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hk : (T.card:ℝ) * log 2 ≤ log X + 2 * log 2 := by
    have h := mul_le_mul_of_nonneg_right ht.2 h2.le
    rw [add_mul, div_mul_cancel₀ _ h2.ne'] at h
    exact h
  apply (le_div_iff₀ (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ 1/2 - eta X by linarith only [he'])
  linarith only [h, mul_le_mul_of_nonneg_right hb h2.le, hL, log_two_lt_d9, mul_pos he h2]

private theorem cover_power {X : ℕ} {T : Finset ℕ} (hX : 0 < X) (ht : size X T) :
    (2:ℝ)^T.card ≤ 4*(X:ℝ) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hk := mul_le_mul_of_nonneg_right ht.2 h2.le
  rw [add_mul, div_mul_cancel₀ _ h2.ne'] at hk
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_mul (by norm_num) (by positivity), show (4:ℝ) = 2^2 by norm_num,
    log_pow, Nat.cast_ofNat]
  linarith only [hk]

private theorem cover_floor_gap {X : ℕ} {T : Finset ℕ} (ht : size X T)
    (he : 0 < eta X) (hL : 10 ≤ eta X * log X)
    {b : ℕ} (hb : (1/2-eta X)*T.card < (b:ℝ)+1)
    (d : ℕ) (hd : (d:ℝ) ≤ (1/2-2*eta X)*T.card) :
    d ≤ b ∧ exp (eta X * log X / 5) ≤ (2:ℝ)^(b-d) := by
  have hm := mul_le_mul_of_nonneg_left ht.1 he.le
  have hdb : d ≤ b := by
    exact_mod_cast (show (d:ℝ) ≤ b by linarith only [hd,hb,hL,hm])
  refine ⟨hdb, ?_⟩
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_exp,log_pow,Nat.cast_sub hdb]
  have hl : (1/2:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
  have hh := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (Nat.cast_le.mpr hdb))
  linarith only [hh, hd, hb, hL, hm]

theorem cover_scalar : ∀ᶠ X : ℕ in Filter.atTop, ∀ T : Finset ℕ, size X T →
    ∃ b : ℕ, b ≤ T.card ∧ (b:ℝ) ≤ (1-eta X)*Real.log X / (2*Real.log 2) ∧
      (2:ℝ)^T.card ≤ 4*(X:ℝ) ∧
      (∀ d : ℕ, (d:ℝ) ≤ (1/2-2*eta X)*T.card → d ≤ b ∧
        Real.exp (eta X * Real.log X / 5) ≤ (2:ℝ)^(b-d)) ∧
      16 * (Real.log X)^130 * big X ≤ Real.exp (eta X * Real.log X / 5) := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hj : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp ht
  have he := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).comp hj
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 0),
    hj.eventually (eventually_ge_atTop 1), ht.eventually cover_log_margin,
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with X hX hL hj' hm he'
  intro T hT
  change eta X < 1/2 at he'
  have he0 : 0 < eta X := Real.rpow_pos_of_pos (zero_lt_one.trans_le hj') _
  obtain ⟨hs,hbudget⟩ := cover_budget hL hj' hm
  let b := ⌊(1/2-eta X)*T.card⌋₊
  have hb : (b:ℝ) ≤ (1/2-eta X)*T.card := Nat.floor_le
    (mul_nonneg (sub_nonneg.mpr he'.le) (Nat.cast_nonneg _))
  have ht' : (b:ℝ) ≤ T.card := hb.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (by linarith only [he0]))
  exact ⟨b, Nat.cast_le.mp ht', cover_floor_top hT he0 he'.le hs hb, cover_power hX hT,
    cover_floor_gap hT he0 hs (Nat.lt_floor_add_one _), hbudget⟩

end Six

-- CoverSize
noncomputable section
namespace Six
open scoped Classical symmDiff

/-- Sort the pair and charge both orientations to the same exceptional set. -/
theorem cover_fixed {X : ℕ} {T A : Finset ℕ} {γ : ℕ → ℝ}
    (h : ∀ d : ℕ, ((exceptional X T A γ d).card : ℝ) ≤ (Real.log X)^130) :
    (((middle X T γ).filter (fun yz => diff T yz.1 yz.2 ⊆ A)).card : ℝ) ≤
      4 * (X : ℝ) * (Real.log X)^130 := by
  let D := (middle X T γ).filter (fun yz => diff T yz.1 yz.2 ⊆ A)
  let U := exceptional X T A γ
  let P := fun d : ℕ => (U d).image (fun y => (y, y+d)) ∪
    (U d).image (fun y => (y+d, y))
  have cover : D ⊆ (PF.window X).biUnion P := by
    rintro ⟨y, z⟩ hpair
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hpair
    obtain ⟨hw, hmin⟩ := Finset.mem_filter.mp hm
    obtain ⟨hp, hh⟩ := Finset.mem_filter.mp hw
    obtain ⟨hy, hz⟩ := Finset.mem_product.mp hp
    have hg := hh.2
    change y ∈ PF.window X at hy
    change z ∈ PF.window X at hz
    change diff T y z ⊆ A at ha
    change minSize X ≤ (diff T y z).card at hmin
    change (X:ℝ)/(Real.log X)^60 ≤ |gram X T γ y z| at hg
    rcases le_total y z with hyz | hzy
    · have hd : z-y ∈ PF.window X :=
        Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (Finset.mem_range.mp hz))
      have hu : y ∈ U (z-y) := by
        apply Finset.mem_filter.mpr
        rw [Nat.add_sub_of_le hyz]
        exact ⟨hy, hz, ha, hmin, hg⟩
      exact Finset.mem_biUnion.mpr ⟨z-y, hd, Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨y, hu, by rw [Nat.add_sub_of_le hyz]⟩))⟩
    · have hd : y-z ∈ PF.window X :=
        Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (Finset.mem_range.mp hy))
      have hdif : diff T z y = diff T y z := symmDiff_comm _ _
      have hgram : gram X T γ z y = gram X T γ y z := by
        unfold gram PF.ip
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hu : z ∈ U (y-z) := by
        apply Finset.mem_filter.mpr
        rw [Nat.add_sub_of_le hzy, hdif, hgram]
        exact ⟨hz, hy, ha, hmin, hg⟩
      exact Finset.mem_biUnion.mpr ⟨y-z, hd, Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨z, hu, by rw [Nat.add_sub_of_le hzy]⟩))⟩
  have charge (d : ℕ) : (P d).card ≤ (U d).card + (U d).card := by
    refine (Finset.card_union_le _ _).trans ?_
    exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
  have total : D.card ≤ ∑ d ∈ PF.window X, ((U d).card + (U d).card) :=
    (Finset.card_le_card cover).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d _ => charge d))
  calc
    (D.card : ℝ) ≤ ∑ d ∈ PF.window X, (((U d).card : ℝ) + (U d).card) := by
      exact_mod_cast total
    _ ≤ ∑ _d ∈ PF.window X, ((Real.log X)^130 + (Real.log X)^130) :=
      Finset.sum_le_sum fun d _ => add_le_add (h d) (h d)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, PF.window, Finset.card_range]
      push_cast
      ring

end Six
end

-- Cover16
namespace Six
open Filter Real
open scoped Classical

/-- Extend D to a single set C of size b. Every set between D and C is a
distinct cover, so we do not need a binomial-coefficient estimate. -/
private theorem cover_count {T D : Finset ℕ} {b : ℕ}
    (hd : D ⊆ T) (hdb : D.card ≤ b) (hbt : b ≤ T.card) :
    2^(b-D.card) ≤ ((ball T b).filter fun A => D ⊆ A).card := by
  obtain ⟨C,hDC,hCT,hC⟩ := Finset.exists_subsuperset_card_eq hd hdb hbt
  have hsub : Finset.Icc D C ⊆ ((ball T b).filter fun A => D ⊆ A) := by
    intro A hA
    obtain ⟨hDA,hAC⟩ := Finset.mem_Icc.mp hA
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,?_⟩,hDA⟩
    · exact Finset.mem_powerset.mpr (Finset.Subset.trans hAC hCT)
    · exact (Finset.card_le_card hAC).trans_eq hC
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_Icc_finset hDC,hC] at hc

private theorem cover_diff (T : Finset ℕ) (y z : ℕ) : diff T y z ⊆ T := by
  intro p hp
  rcases Finset.mem_symmDiff.mp hp with h | h
  · exact (Finset.mem_filter.mp h.1).1
  · exact (Finset.mem_filter.mp h.1).1

private theorem cover_double {s : Finset (ℕ × ℕ)} {t : Finset (Finset ℕ)} {R M : ℝ}
    (D : ℕ × ℕ → Finset ℕ)
    (hl : ∀ z ∈ s, R ≤ ((t.filter fun A => D z ⊆ A).card:ℝ))
    (hu : ∀ A ∈ t, ((s.filter fun z => D z ⊆ A).card:ℝ) ≤ M) :
    (s.card:ℝ) * R ≤ (t.card:ℝ) * M := by
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_card_nsmul (s := s) (t := t) (m := R) (n := M)
    (fun z A => D z ⊆ A) hl hu

private theorem cover_incidence {X b : ℕ} {T : Finset ℕ} {γ : ℕ → ℝ} {R M : ℝ}
    (hbt : b ≤ T.card)
    (hlo : ∀ d : ℕ, (d:ℝ) ≤ (1/2-2*eta X)*T.card → d ≤ b ∧ R ≤ (2:ℝ)^(b-d))
    (hhi : ∀ A ∈ ball T b, (((middle X T γ).filter
      (fun yz => diff T yz.1 yz.2 ⊆ A)).card:ℝ) ≤ M) :
    ((middle X T γ).card:ℝ) * R ≤ ((ball T b).card:ℝ) * M := by
  refine cover_double (s := middle X T γ) (t := ball T b) (fun yz => diff T yz.1 yz.2) ?_ hhi
  intro yz hy
  have hhit : hit X T γ yz.1 yz.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
  obtain ⟨hd,hR⟩ := hlo _ hhit.1
  refine hR.trans ?_
  exact_mod_cast cover_count (cover_diff T yz.1 yz.2) hd hbt

private theorem cover_combine {X : ℕ} {R M : ℝ} (hr : 0 < R)
    (hu : M*R ≤ 4*(X:ℝ)*(4*X*(log X)^130))
    (hs : 16*(log X)^130*big X ≤ R) : M ≤ (X:ℝ)^2 / big X := by
  have hbig : 0 < big X := Real.exp_pos _
  rw [le_div_iff₀ hbig]
  apply le_of_mul_le_mul_right _ hr
  calc
    _ = M*R*big X := by ring
    _ ≤ 4*(X:ℝ)*(4*X*(log X)^130)*big X := mul_le_mul_of_nonneg_right hu hbig.le
    _ = (X:ℝ)^2 * (16*(log X)^130*big X) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (sq_nonneg _)

/-- Count incidences between pairs in the middle range and all admissible
covers. A pair is counted many times, but a fixed cover admits few pairs. -/
theorem middle_bound (hf : FarBound) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ T : Finset ℕ, primes X T → size X T →
      ∀ γ : ℕ → ℝ, (∀ n, |γ n| ≤ 1) → (∀ n, 2*X ≤ n → γ n = 0) →
      ((middle X T γ).card:ℝ) ≤ (X:ℝ)^2 / big X := by
  unfold FarBound at hf
  filter_upwards [hf, cover_scalar] with X hX hs
  intro T hp ht γ hγ hγ'
  obtain ⟨b,hbt,hb,hpower,hlo,hbudget⟩ := hs T ht
  have hu (A : Finset ℕ) (hA : A ∈ ball T b) :
      (((middle X T γ).filter (fun yz => diff T yz.1 yz.2 ⊆ A)).card:ℝ) ≤
        4*(X:ℝ)*(Real.log X)^130 := by
    obtain ⟨hmem,hcard⟩ := Finset.mem_filter.mp hA
    exact cover_fixed (hX T hp ht γ hγ hγ' A (Finset.mem_powerset.mp hmem)
      ((Nat.cast_le.mpr hcard).trans hb))
  have hball : ((ball T b).card:ℝ) ≤ 4*(X:ℝ) := by
    have h := Finset.card_filter_le T.powerset (fun A => A.card ≤ b)
    rw [Finset.card_powerset] at h
    exact le_trans (by exact_mod_cast h) hpower
  refine cover_combine (exp_pos _) ?_ hbudget
  exact (cover_incidence (γ := γ) hbt hlo hu).trans
    (mul_le_mul_of_nonneg_right hball (by positivity))

end Six
