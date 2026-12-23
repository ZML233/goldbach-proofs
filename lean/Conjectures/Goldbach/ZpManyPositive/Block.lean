import Mathlib

noncomputable section
namespace ZpMass

open Finset Filter
open scoped Topology

def pool (X : ℕ) := (Ioc (X/2) X).filter Nat.Prime

def raw (X n : ℕ) : ℝ :=
  ∑ p ∈ (pool X).filter (fun p => n-p ∈ pool X ∧ p ≠ n-p),
    Real.log (p:ℝ) * Real.log ((n-p:ℕ):ℝ)

-- The Chebyshev interval argument is adapted from
-- Conjectures.Goldbach.CentralFirstMoment. Here the window is (X/2, X].
private lemma interval_mass (X : ℕ) :
    ∑ p ∈ pool X, Real.log (p:ℝ) =
      Chebyshev.theta X - Chebyshev.theta (↑(X/2 : ℕ) : ℝ) := by
  have hs := Finset.sum_union (f := fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0)
    (Finset.Ioc_disjoint_Ioc_of_le (a := 0) (b := X/2) (c := X/2) (d := X) le_rfl)
  rw [Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (by omega)] at hs
  simp only [pool, Chebyshev.theta, Nat.floor_natCast, sum_filter]
  rw [hs]
  abel

private lemma pnt_bounds : ∀ᶠ n : ℕ in atTop,
    (49/50:ℝ)*n ≤ Chebyshev.theta n ∧ Chebyshev.theta n ≤ (51/50:ℝ)*n := by
  have h : Tendsto (fun n : ℕ => Chebyshev.theta n / (n : ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_const_lt (show (49/50:ℝ) < 1 by norm_num),
    h.eventually_lt_const (show (1:ℝ) < 51/50 by norm_num),
    eventually_gt_atTop (0:ℕ)] with n hl hu hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  exact ⟨((lt_div_iff₀ hn').mp hl).le, ((div_lt_iff₀ hn').mp hu).le⟩

private lemma mass_lower : ∀ᶠ X : ℕ in atTop,
    (47/100:ℝ)*X ≤ ∑ p ∈ pool X, Real.log (p:ℝ) := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp pnt_bounds
  filter_upwards [eventually_ge_atTop (2*A)] with X hX
  rw [interval_mass]
  have hh : (2:ℝ) * (↑(X/2 : ℕ) : ℝ) ≤ X := by
    exact_mod_cast (show 2*(X/2) ≤ X by omega)
  linarith only [hh, (hA X (by omega)).1, (hA (X/2) (by omega)).2]

private lemma log_bound : ∀ᶠ X : ℕ in atTop, Real.log (X:ℝ) ≤ (1/50:ℝ)*X := by
  have h : Tendsto (fun n : ℕ => Real.log (n:ℝ) / (n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually_lt_const (show (0:ℝ) < 1/50 by norm_num),
    eventually_gt_atTop (0:ℕ)] with X hX hp
  exact ((div_lt_iff₀ (show (0:ℝ) < X by exact_mod_cast hp)).mp hX).le

-- Fixing the first prime p identifies each q ≠ p with the even sum p + q.
private lemma regroup (X : ℕ) (hX : 4 ≤ X) :
    ∑ n ∈ (Ioc X (2*X)).filter Even, raw X n =
    ∑ p ∈ pool X, Real.log (p:ℝ) * ∑ q ∈ (pool X).erase p, Real.log (q:ℝ) := by
  have bounds {p : ℕ} (hp : p ∈ pool X) : X/2 < p ∧ p ≤ X :=
    mem_Ioc.mp (mem_filter.mp hp).1
  have oddP {p : ℕ} (hp : p ∈ pool X) : Odd p :=
    (mem_filter.mp hp).2.odd_of_ne_two (by have := bounds hp; omega)
  let E := (Ioc X (2*X)).filter Even
  change (∑ n ∈ E, raw X n) = _
  simp only [raw, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_filter, mul_sum]
  symm
  apply sum_bij (fun q _ => p+q)
  · intro q hq
    obtain ⟨hne,hmem⟩ := mem_erase.mp hq
    have hp' := bounds hp
    have hq' := bounds hmem
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩,
      (oddP hp).add_odd (oddP hmem)⟩, ?_⟩
    simpa only [Nat.add_sub_cancel_left] using And.intro hmem hne.symm
  · intro q _ r _ he
    exact Nat.add_left_cancel he
  · intro n hn
    obtain ⟨hn', hmem, hne⟩ := mem_filter.mp hn
    have hnX := (mem_Ioc.mp (mem_filter.mp hn').1).1
    have hpX := (bounds hp).2
    exact ⟨n-p, mem_erase.mpr ⟨hne.symm, hmem⟩, by omega⟩
  · intro q _
    simp

theorem raw_bound : ∀ᶠ X : ℕ in atTop,
    (1/5:ℝ) * (X:ℝ)^2 ≤ ∑ n ∈ (Ioc X (2*X)).filter Even, raw X n := by
  filter_upwards [mass_lower, log_bound, eventually_ge_atTop (4:ℕ)] with X hm hl hX
  rw [regroup X hX]
  calc
    _ ≤ (47/100 * (X:ℝ)) * (45/100 * X) := by nlinarith [sq_nonneg (X:ℝ)]
    _ ≤ (∑ p ∈ pool X, Real.log (p:ℝ)) * (45/100 * X) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro p hp
      have hp' := (mem_filter.mp hp).2
      have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp'.one_le
      have hpX : (p:ℝ) ≤ X := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg h1)
      have hd := Finset.sum_erase_add _ (fun q : ℕ => Real.log (q:ℝ)) hp
      have hlog := Real.log_le_log (by linarith : (0:ℝ) < p) hpX
      linarith

end ZpMass
end
