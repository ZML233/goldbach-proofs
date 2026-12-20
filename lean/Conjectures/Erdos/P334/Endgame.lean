import Conjectures.Erdos.P334.Arcs
import Conjectures.Erdos.P334.Coeffs
import Conjectures.Erdos.P334.Comparison
import Conjectures.Erdos.P334.CondM
import Conjectures.Erdos.P334.Lower
import Conjectures.Erdos.P334.Marks
import Conjectures.Erdos.P334.Sizes

/- Choose all fixed constants before taking the common threshold in N.
   The two arc estimates are the statements of KcTargetThm26BilinearV2.
   The harmonic mass of the divisor pool is supplied separately. -/
open Finset Filter KcThm26 KcSieveParameters
open scoped Classical

namespace PD334

lemma choose_height {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℕ, 2 ≤ h ∧ 2 / (h : ℝ) < ε := by
  obtain ⟨h, hh⟩ := exists_nat_gt (max 2 (2 / ε))
  have h₂ : (2 : ℝ) < h := (le_max_left _ _).trans_lt hh
  have hp : (0 : ℝ) < h := by linarith
  have ha : 2 / ε < h := (le_max_right _ _).trans_lt hh
  exact ⟨h, by exact_mod_cast h₂.le, (div_lt_iff₀ hp).mpr
    (by linarith only [(div_lt_iff₀ hε).mp ha])⟩

private lemma long_bound {N M B y : ℕ} {δ T upper W H A₀ : ℝ} {A : Finset ℕ}
    (s : Sizes N M B y δ T upper W H A₀)
    (ha : ∀ a ∈ A, (a : ℝ) ≤ (N : ℝ) ^ δ) :
    ∀ a ∈ A, ∀ d ∈ pool N y T upper,
      (a : ℝ) * d * (N : ℝ) ^ (δ / 2) ≤ (M : ℝ) * W / 4 := by
  intro a ha' d hd
  refine le_trans ?_ s.m_error
  have hu : (d : ℝ) ≤ upper := (mem_filter.mp hd).2.2.1
  have ha₁ := ha a ha'
  gcongr

private lemma mass_compare {M B : ℕ} {W V R : ℝ} {A D : Finset ℕ}
    (hR : 0 ≤ R) (ha : V ≤ mass A) (hd : R ≤ mass D) :
    (M : ℝ) * B * W ^ 2 * V * R ^ 2 / 4 ≤
      (M : ℝ) * B * W ^ 2 * mass A * (mass D) ^ 2 / 4 := by
  have ha₀ := mass_nonneg A
  gcongr

set_option maxHeartbeats 4000000 in
theorem smooth_decomposition (h33 : Prop33Stmt) (h34 : Prop34Stmt)
    {h : ℕ} {ε : ℝ} (hh : 2 ≤ h) (hε : 2 / (h : ℝ) < ε)
    (hmass : ∀ᶠ N : ℕ in atTop,
      ((8 * Real.log (N : ℝ)) ^ (h - 1))⁻¹ ≤
        mass (pool N ⌊(N : ℝ) ^ ε⌋₊ ((N : ℝ) ^ (1 / (h : ℝ)))
          ((N : ℝ) ^ (1 - 9 * (1 / (10 * (h : ℝ))))))) :
    ∀ᶠ N : ℕ in atTop, ∃ a b : ℕ, N = a + b ∧
      smooth a ⌊(N : ℝ) ^ ε⌋₊ ∧ smooth b ⌊(N : ℝ) ^ ε⌋₊ := by
  let δ : ℝ := 1 / (10 * (h : ℝ))
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hhpos : 0 < (h : ℝ) := by linarith
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 / 10 := by
    unfold δ
    gcongr
    linarith
  have hν : 0 < δ / 2 := by positivity
  obtain ⟨A₀, A₁, hA₀, hA₁, k, hk, B₀, hB₀, C₀, _, hbound⟩ :=
    arcsum_bound h33 h34 (2 * (h : ℝ) + 21) (δ / 2) (by positivity) hν (by linarith)
  have he := eventually_estimates (ζ := 3 / 4) (by norm_num) (by norm_num) hν (2 * A₁ + 12)
  filter_upwards [hbound, he, eventually_sizes ε h A₀ A₁ hh hε hA₀ hA₁,
    eventually_marks hk hB₀ hd, hmass, eventually_cond_bound hd hd' A₀ hA₁,
    eventually_arc_bound hh k C₀] with N hboundN E s hmarks hD hsize harc
  let M : ℕ := ⌊(N : ℝ) ^ (1 - δ) / 16⌋₊
  let B : ℕ := ⌊(N : ℝ) ^ δ⌋₊
  let y : ℕ := ⌊(N : ℝ) ^ ε⌋₊
  let T : ℝ := (N : ℝ) ^ (1 / (h : ℝ))
  let upper : ℝ := (N : ℝ) ^ (1 - 9 * δ)
  let W : ℝ := Real.log (N : ℝ) ^ (-9 : ℝ)
  change Sizes N M B y δ T upper W (2 * A₁ + 12) A₀ at s
  obtain ⟨lam, hfam, ha, hA⟩ := hmarks
  let A := (Icc 1 N).filter (InA N k lam)
  have hden : ∀ P ⊆ sieveSet (3 / 4) N, W ≤ density P := by
    intro P hp
    exact s.w_le.trans (density_lower E.large P (fun p hP => sieve_primes E p (hp hP)))
  have hco := coeffs_of_boxes y T upper s.b_pos s.product_lt s.log_two
  have hcond := condM_of_pool (A₀ := A₀) (A₁ := A₁) (upper := upper) y E s.m_three
    s.z_lt.le (s.log_lt.trans s.z_lt).le (by unfold upper; positivity) (hsize M s.m_lower)
  have hsum := hboundN lam hfam M B s.ranges _ _ hco hcond
    (fun x => (kernel N (pool N y T upper) x : ℂ)) (kernel_bound N y T upper)
  have ht := hsum.trans_lt (harc M B s.ranges.2.2.1)
  have hlong := long_bound (A := A) s (fun a hmem => (ha a hmem).2.2.2)
  refine smooth_of_arcsum_lt (A := A) (upper := upper) E s.w_pos hden s.b_pos
    (lt_of_lt_of_le (by decide : 0 < 3) s.m_three) ?_ ⟨s.t_pos, s.t_le⟩ s.z_lt
    s.b_lt s.product_lt s.relative s.b_error hlong (ht.trans_le ?_)
  · exact fun a hmem => ⟨(ha a hmem).1, (ha a hmem).2.1, (ha a hmem).2.2.1⟩
  · have hl : 0 < Real.log (N : ℝ) := by linarith [s.log_two]
    exact mass_compare (by positivity) hA hD

end PD334
