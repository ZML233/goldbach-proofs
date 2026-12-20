import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Unfold
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Requested

/- At the low level both distributions are available. Subtract them
   after the products have been evaluated, so different auxiliary
   cutoffs in the two estimates do not require a change-of-level lemma. -/
noncomputable section
namespace L2cCurve
open Finset Filter WangSieve L2cAlt Goldbach.Dyadic2k.HighModulus
open L2c07.Ordered (T P)
open scoped Classical
variable {l : Box} {z θ g : ℝ} {u : Bool}

theorem low_dists (hgrh : DirichletGRH)
    (ha : Admissible l) (hz : z ≤ 7/100) (hc : amount l θ ≤ 0.4949) :
    Dist primeInputs (T l) (P l) 1 z θ u ∧ Dist BB.Count.pool (T l) (corePrice l) 1 z θ u := by
  constructor
  · apply full_dist (D:=fun N => ⌊(N:ℝ)^(0.4949:ℝ)⌋₊) ha hz
    · intro N hN
      exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hc)
    intro η hη hη' e he
    filter_upwards [low_full hgrh he,eventually_gt_atTop 1] with N h hN hev L ht hd a hs
    apply h hev _ (whole_bound hN hev ha ht hd hs (lt_min_iff.mp hη').1.le hz _ _)
      (whole_coprime ht hs _ _ _)
    intro n hn
    obtain ⟨ho,hu⟩ := whole_support hN ht hs z θ u n hn
    exact ⟨ho,hu.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hc)⟩
  apply core_dist ha hz (by linarith only [hc])
  intro η hη hη' e he
  filter_upwards [low_core hgrh he,eventually_gt_atTop 1] with N h hN hev L ht hd a hs
  have hw := whole_bound hN hev ha ht hd hs (lt_min_iff.mp hη').1.le hz θ u
  apply h hev _ (whole_coprime ht hs z θ u) (small_of_bounded hw)
  intro n hn
  have hu := (whole_support hN ht hs z θ u n hn).2
  refine ⟨by positivity,?_⟩
  exact (hu.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le)
    (show amount l θ ≤ 0.49501 by linarith only [hc]))).trans
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (FIGold.upper_clog_bounds hN).2)
      (by norm_num))

def rimPrice (l : Box) (N : ℕ) := P l N - corePrice l N

theorem rim_dist (hd : Dist primeInputs (T l) (P l) 1 z θ u ∧
    Dist BB.Count.pool (T l) (corePrice l) 1 z θ u) :
    Dist remainder (T l) (rimPrice l) 1 z θ u := by
  intro η hη hη' e he
  have he' : 0 < e/2 := by positivity
  filter_upwards [hd.1 η hη hη' _ he',hd.2 η hη hη' _ he'] with N h₁ h₂ hev a hs
  let b := tail N η z θ u
  have hw : weighted remainder (T l) N a b =
      weighted primeInputs (T l) N a b - weighted BB.Count.pool (T l) N a b := by
    unfold weighted remainder
    rw [sum_sdiff_eq_sub (BB.Count.pool_subset N)]
  have hm : mainValue (rimPrice l) 1 N θ a b =
      mainValue (P l) 1 N θ a b - mainValue (corePrice l) 1 N θ a b := by
    unfold mainValue rimPrice
    ring
  change |weighted remainder (T l) N a b - mainValue (rimPrice l) 1 N θ a b| ≤ _
  rw [hw,hm,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (h₁ hev a hs) (h₂ hev a hs)).trans_eq (by ring))

theorem main_dist (hgrh : DirichletGRH) (h : Leaf l g u false) :
    Dist primeInputs (T l) (P l) 1 (cutR g) (g+0.000002) u := by
  have hz : cutR g ≤ 7/100 := min_le_left _ _
  have hs := (upper_total h.adm h.fine).2
  have hr : g + center l = 0.49478 ∨ HighRoute l g u := by
    cases h.mode with
    | low he => exact Or.inl he
    | good H he hl hu hg => exact Or.inr ⟨H,he,hl,Or.inl ⟨hu,hg⟩⟩
    | zone H he hl hu hz' => exact Or.inr ⟨H,he,hl,Or.inr ⟨h.single hz'.1,hu,hz'⟩⟩
  rcases hr with he|hr
  · exact (low_dists hgrh h.adm hz (by unfold amount; linarith only [he,hs])).1
  apply full_dist (D:=fun N => WangS7.hbMax (Nat.clog 2 N)) h.adm hz
  · intro N hN
    have hc : amount l (g+0.000002) ≤ WangS7.limit := by
      unfold amount WangS7.limit
      obtain ⟨H,he,_,⟨hu,_⟩|⟨_,hu,_⟩⟩ := hr <;> linarith only [he,hu,hs]
    apply Nat.floor_mono
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) hc).trans
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (FIGold.upper_clog_bounds hN).2)
        (by norm_num [WangS7.limit]))
  exact fun _ hη hη' _ he => hybrid_mark hgrh h hr hη hη' he

theorem mixed_dist (expand : ExpandBB) (hgrh : DirichletGRH) (h : Leaf l g u true) :
    Dist BB.Count.pool (T l) (corePrice l) 1 (cutR g) (g+0.000002) u := by
  apply core_dist h.adm (min_le_left _ _) (by unfold amount; linarith only [upper_mass h])
  exact fun _ hη hη' _ he => bb_mark expand hgrh h hη hη' he

end L2cCurve
end
