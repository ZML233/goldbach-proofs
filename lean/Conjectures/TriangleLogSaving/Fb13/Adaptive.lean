import Conjectures.TriangleLogSaving.Fb13.FBArc

noncomputable section
namespace FB
open scoped Classical
open Finset Filter
open Real (log)

private theorem same_bin {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 < w) (he : ⌊a / w⌋₊ = ⌊b / w⌋₊) : |a-b| ≤ w := by
  have ha₁ := Nat.floor_le (div_nonneg ha hw.le)
  have ha₂ := Nat.lt_floor_add_one (a/w)
  have hb₁ := Nat.floor_le (div_nonneg hb hw.le)
  have hb₂ := Nat.lt_floor_add_one (b/w)
  rw [he] at ha₁ ha₂
  have h₁ : a / w - b / w ≤ 1 := by linarith
  have h₂ : b / w - a / w ≤ 1 := by linarith
  rw [← sub_div, div_le_iff₀ hw, one_mul] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨h₁, h₂⟩

-- Select one fixed window per occupied interval of mass width w.
private theorem bucket_bound {s : Finset ℕ} (M : ℕ → ℝ) (A : ℕ → ℕ → ℝ)
    {B w R : ℝ} (hB : 0 ≤ B) (hw : 0 < w) (hR : 0 ≤ R)
    (hm : ∀ n ∈ s, 0 ≤ M n ∧ M n ≤ B*w)
    (hv : ∀ n ∈ s, ∀ m ∈ s, |A n n - A n m| ≤ |M n - M m|)
    (hh : ∀ m ∈ s, (∑ n ∈ s, |A n m|) ≤ R) :
    (∑ n ∈ s, |A n n|) ≤ (B+1)*R + s.card*w := by
  let f : ℕ → ℕ := fun n => ⌊M n / w⌋₊
  let S := s.image f
  have hS : S ⊆ range (⌊B⌋₊+1) := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor ((div_le_iff₀ hw).mpr (hm n hn).2)))
  have hcard : (S.card:ℝ) ≤ B+1 := by
    have hc := card_le_card hS
    rw [card_range] at hc
    exact (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_add, Nat.cast_one]; gcongr; exact Nat.floor_le hB)
  have hrep : ∀ j, ∃ m, j ∈ S → m ∈ s ∧ f m = j := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨m, hm', he⟩ := mem_image.mp hj
      exact ⟨m, fun _ => ⟨hm', he⟩⟩
    exact ⟨0, fun he => (hj he).elim⟩
  choose r hr using hrep
  calc
    _ ≤ ∑ n ∈ s, ((∑ j ∈ S, |A n (r j)|) + w) := by
      refine sum_le_sum fun n hn => ?_
      have hj : f n ∈ S := mem_image_of_mem _ hn
      obtain ⟨hm', he⟩ := hr (f n) hj
      have he' := (hv n hn _ hm').trans (same_bin (hm n hn).1 (hm _ hm').1 hw he.symm)
      have hd : |A n (r (f n))| ≤ ∑ j ∈ S, |A n (r j)| :=
        single_le_sum (f := fun j => |A n (r j)|) (fun _ _ => abs_nonneg _) hj
      linarith only [hd, he', abs_sub_abs_le_abs_sub (A n n) (A n (r (f n)))]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul]
      refine add_le_add_left ?_ _
      have ht := sum_le_card_nsmul S (fun j => ∑ n ∈ s, |A n (r j)|) R
        (fun j hj => hh _ (hr j hj).1)
      rw [nsmul_eq_mul] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right hcard hR)

-- Both nonnegative weights start at L, take their own values in the window,
-- then vanish. Their difference vanishes outside, and each decreases with n.
private def plateau (n x : ℕ) (L a : ℝ) : ℝ :=
  if lo n < x then if x ≤ hi n then a else L else 0

private theorem plateau_bounds {n x : ℕ} {L a : ℝ} (ha : 0 ≤ a) (hL : a ≤ L) :
    0 ≤ plateau n x L a ∧ plateau n x L a ≤ L := by
  unfold plateau
  split
  · split
    · exact ⟨ha,hL⟩
    exact ⟨ha.trans hL,le_rfl⟩
  exact ⟨le_rfl,ha.trans hL⟩

private theorem plateau_anti {n m x : ℕ} {L a b : ℝ} (hnm : n ≤ m)
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ L) :
    plateau m x L b ≤ plateau n x L a := by
  have hl : lo n ≤ lo m := by unfold lo; omega
  have hu : hi n ≤ hi m := by unfold hi; omega
  unfold plateau
  split_ifs <;> first | omega | linarith

private theorem plateau_diff (n x : ℕ) (L a b : ℝ) :
    plateau n x L a - plateau n x L b = if x ∈ window n then a-b else 0 := by
  simp only [plateau, window, mem_Ioc]
  split_ifs <;> first | omega | simp

private def price (C x : ℕ) : ℝ := (1 + coeff C x) * primeInd x

private theorem price_nonneg (C x : ℕ) : 0 ≤ price C x := by
  have h : 0 ≤ coeff C x := sum_nonneg fun _ _ => by positivity
  unfold price primeInd
  split <;> positivity

-- The harmonic comparison follows PF.coeff_bound from our PF17 work.
private theorem price_le {X x : ℕ} (hx : x ≤ X) (hX : 2 ≤ log X) (C : ℕ) :
    price C x ≤ 2 * log X := by
  have hs : ((Icc C (x/C)).filter Nat.Prime) ⊆ Icc 1 X := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hp'.pos, (mem_Icc.mp h).2.trans ((Nat.div_le_self _ _).trans hx)⟩
  have hc : coeff C x ≤ 1 + log X := by
    unfold coeff
    simp only [one_div]
    calc
      _ ≤ ∑ p ∈ Icc 1 X, (p:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hs fun p _ _ => by positivity
      _ = (harmonic X : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ _ := harmonic_le_one_add_log X
  unfold price primeInd
  split <;> linarith

private theorem price_anti {C D : ℕ} (hC : 0 < C) (hCD : C ≤ D) (x : ℕ) :
    price D x ≤ price C x := by
  have hs : ((Icc D (x/D)).filter Nat.Prime) ⊆ ((Icc C (x/C)).filter Nat.Prime) := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hCD.trans h₁,h₂.trans (Nat.div_le_div_left hCD hC)⟩,hp'⟩
  have hc : coeff D x ≤ coeff C x := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
  unfold price primeInd
  split <;> linarith

private theorem coarse_bounds {X : ℕ} (hX : 2 ≤ log X) (C x : ℕ) :
    0 ≤ roughInd C x ∧ roughInd C x ≤ 2 * log X := by
  unfold roughInd
  split <;> constructor <;> linarith

private theorem coarse_anti {C D : ℕ} (h : C ≤ D) (x : ℕ) : roughInd D x ≤ roughInd C x := by
  unfold roughInd
  split_ifs <;> first | omega | norm_num

private def full (X : ℕ) (c : ℕ → ℕ) (n x : ℕ) :=
  plateau n x (2 * log X) (roughInd (c n) x)

private def approx (X : ℕ) (c : ℕ → ℕ) (n x : ℕ) :=
  plateau n x (2 * log X) (price (c n) x)

private def mass (X : ℕ) (c : ℕ → ℕ) (n : ℕ) :=
  ∑ x ∈ Ioc 0 X, (full X c n x + approx X c n x)

private def frozen (c : ℕ → ℕ) (k n : ℕ) :=
  residual k (c n) (lo n) (hi n)

private theorem frozen_diag (c : ℕ → ℕ) (n : ℕ) :
    count n (c n) - model n (c n) = frozen c n n := by
  unfold count model pairs frozen residual
  rw [← sum_boole, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hp : x.Prime <;> by_cases hq : (n-x).Prime <;> by_cases h : c n ≤ x.minFac <;>
    simp [FB.rem, roughInd, primeInd, hp, hq, h]

private theorem frozen_sum {X n : ℕ} (hn : n ∈ ev X) (c : ℕ → ℕ) (k : ℕ) :
    frozen c k n = ∑ x ∈ Ioc 0 X, (full X c n x - approx X c n x) * primeInd (k-x) := by
  have hn' := (mem_Ico.mp (mem_filter.mp hn).1).2
  have hs : window n ⊆ Ioc 0 X := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    unfold hi at hu
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  simp only [full, approx, plateau_diff, ite_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr hs]
  rfl

private theorem mass_bounds {X : ℕ} (hX : 2 ≤ log X) (c : ℕ → ℕ) (n : ℕ) :
    0 ≤ mass X c n ∧ mass X c n ≤ (X:ℝ) * (4 * log X) := by
  have he : ∀ x ∈ Ioc 0 X, 0 ≤ full X c n x + approx X c n x ∧
      full X c n x + approx X c n x ≤ 4 * log X := by
    intro x hx
    have h₁ : 0 ≤ full X c n x ∧ full X c n x ≤ 2 * log X :=
      plateau_bounds (coarse_bounds hX _ _).1 (coarse_bounds hX _ _).2
    have h₂ : 0 ≤ approx X c n x ∧ approx X c n x ≤ 2 * log X :=
      plateau_bounds (price_nonneg _ _) (price_le (mem_Ioc.mp hx).2 hX _)
    exact ⟨add_nonneg h₁.1 h₂.1, by linarith only [h₁.2, h₂.2]⟩
  refine ⟨sum_nonneg fun x hx => (he x hx).1, ?_⟩
  have hu := sum_le_card_nsmul (Ioc 0 X) _ _ fun x hx => (he x hx).2
  rw [nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at hu
  exact hu

private theorem term_diff {u v a b : ℝ} (ha : a ≤ u) (hb : b ≤ v) (k : ℕ) :
    |(u-v) * primeInd k - (a-b) * primeInd k| ≤ (u+v) - (a+b) := by
  unfold primeInd
  split <;> rw [abs_sub_le_iff] <;> constructor <;> linarith

private theorem frozen_diff {X n m : ℕ} {c : ℕ → ℕ} (hX : 2 ≤ log X)
    (hn : n ∈ ev X) (hm : m ∈ ev X) (hnm : n ≤ m)
    (hp : 0 < c n) (hc : c n ≤ c m) (k : ℕ) :
    |frozen c k n - frozen c k m| ≤ |mass X c n - mass X c m| := by
  rw [frozen_sum hn, frozen_sum hm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (le_abs_self _))
  unfold mass
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x hx => term_diff ?_ ?_ _
  · exact plateau_anti hnm (coarse_bounds hX _ _).1 (coarse_anti hc x) (coarse_bounds hX _ _).2
  exact plateau_anti hnm (price_nonneg _ _) (price_anti hp hc x) (price_le (mem_Ioc.mp hx).2 hX _)

private theorem adapt_estimate {X L N : ℝ} (hx : 0 < X) (hl : 6 ≤ L) (hn : N ≤ X) :
    (4*L^7 + 1)*(X^2/L^13) + N*(X/L^6) ≤ X^2/L^5 := by
  have hL : 0 < L := by linarith
  calc
    _ ≤ (5*L^7)*(X^2/L^13) + X*(X/L^6) := by
      have hp : 1 ≤ L^7 := one_le_pow₀ (by linarith)
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity))
        (mul_le_mul_of_nonneg_right hn (by positivity))
    _ = 6 * X^2 / L^6 := by field_simp; ring
    _ ≤ L * X^2 / L^6 := by gcongr
    _ = X^2 / L^5 := by field_simp

private theorem adapt_usable {X n C : ℕ} (hn : n ∈ ev X)
    (hc : small n ≤ C ∧ 4*C^2 ≤ n) : usable X C ∧ PF.span X (lo n) (hi n) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hs : Nat.nthRoot 3 X ≤ Nat.nthRoot 3 n := by
    apply (Nat.le_nthRoot_iff (by decide)).mpr
    exact le_trans (Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))) hl
  unfold usable PF.span PF.cut lo hi
  unfold small at hc
  omega

-- At most 4 log^7 X + 1 buckets suffice at width X / log^6 X.
theorem adapt (h : FixedResidue) {c : ℕ → ℕ} (hc : Admissible c) :
    InMean (fun n => count n (c n) - model n (c n)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc.2
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h 13, eventually_ge_atTop N, eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop 6)] with X hfix hx hx' hL
  have hx₀ : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl : 2 ≤ log X := by linarith
  have hl₀ : 0 < log X := by linarith
  have hcard : ((ev X).card:ℝ) ≤ X := by
    have he := card_filter_le (Ico X (2*X)) Even
    rw [Nat.card_Ico] at he
    exact Nat.cast_le.mpr (he.trans (by omega))
  have hmin : ∀ n ∈ ev X, X ≤ n := fun _ hn => (mem_Ico.mp (mem_filter.mp hn).1).1
  have hgood : ∀ n ∈ ev X, usable X (c n) ∧ PF.span X (lo n) (hi n) :=
    fun n hn => adapt_usable hn (hN n (hx.trans (hmin n hn)))
  have hpos : ∀ n ∈ ev X, 0 < c n :=
    fun n hn => (PF.cut_pos X).trans_le (hgood n hn).1.1
  have hmono : ∀ n ∈ ev X, ∀ m ∈ ev X, n ≤ m → c n ≤ c m :=
    fun n hn m hm => hc.1 (hx'.trans (hmin n hn)) (hx'.trans (hmin m hm))
  simp only [frozen_diag]
  refine le_trans (bucket_bound (mass X c) (frozen c) ?_ ?_ ?_ ?_ ?_ ?_)
    (adapt_estimate hx₀ hL hcard)
  · positivity
  · positivity
  · positivity
  · intro n _
    refine ⟨(mass_bounds hl c n).1, (mass_bounds hl c n).2.trans ?_⟩
    exact le_of_eq (by field_simp)
  · intro n hn m hm
    rcases le_total n m with hnm | hmn
    · exact frozen_diff hl hn hm hnm (hpos n hn) (hmono n hn m hm hnm) n
    rw [abs_sub_comm, abs_sub_comm (mass X c n)]
    exact frozen_diff hl hm hn hmn (hpos m hm) (hmono m hm n hn hmn) n
  · intro m hm
    exact hfix _ _ _ (hgood m hm).1 (hgood m hm).2

end FB
end
