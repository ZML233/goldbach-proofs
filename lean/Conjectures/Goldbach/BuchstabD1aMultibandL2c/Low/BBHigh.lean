import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.BBWeights
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.CoreDist

noncomputable section
namespace L2cCurve
open Finset Filter WangSieve L2cAlt Goldbach.Dyadic2k.HighModulus
open BB.Count (revenue volume Price)
open scoped Classical
variable {N k : ℕ} {l : Box} {g η e : ℝ} {a : Weight} {u : Bool}

theorem mixed_mode (h : Leaf l g u true) :
    ∃ H, g + center l = H-0.00012 ∧ H ≤ 0.59495 ∧ BBFit l H := by
  cases h.mode with
  | bb H he _ hu hb => exact ⟨H,he,hu,hb⟩

theorem upper_mass (h : Leaf l g u true) :
    (l.map Prod.snd).sum + 1/100000 + (g+0.000002) ≤ 0.595 := by
  obtain ⟨_,he,hu,_⟩ := mixed_mode h
  linarith only [he,hu,(upper_total h.adm h.fine).2]

theorem bb_mark (expand : ExpandBB) (hgrh : DirichletGRH)
    (h : Leaf l g u true) (hη : 0 < η) (hη' : η < min (cutR g) (1/10^10)) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ L : List (Finset ℕ),
      MarkFit N L l → L.Pairwise Disjoint → ∀ a : Weight, Seed η N a →
        let w := lineW N η g u L a
        |revenue N w - volume N * Price (Nat.clog 2 N) w| ≤ e * base N := by
  obtain ⟨H,heq,_,hfit⟩ := mixed_mode h
  obtain ⟨J,_,hJ⟩ := expand η hη
  have hd : 0 < g+0.000002 := by linarith only [h.pos]
  have hz := (lt_min_iff.mp hη').1
  have hz' : cutR g ≤ 7/100 := min_le_left _ _
  filter_upwards [eventually_gt_atTop 1,(floor_power_tendsto hd).eventually_ge_atTop 2,
    FIGold.upper_clog_tendsto.eventually hJ,FIGold.upper_clog_tendsto.eventually_gt_atTop 0,
    high_core J hgrh he] with N hN hD hExp hk hc hev L ht hdis a hs
  obtain ⟨hl,hu⟩ := FIGold.upper_clog_bounds hN
  let k := Nat.clog 2 N
  let D := ⌊(N:ℝ)^(g+0.000002)⌋₊
  let b := tail N η (cutR g) (g+0.000002) u
  let w (big : Bool) := a * ((L.map BB.Mark.tags).prod * selectBB big k l b)
  have hD' : D ≤ 2^k := by
    refine le_trans ?_ hu
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le : (1:ℝ) ≤ N)
      (by linarith only [h.cap] : g + 0.000002 ≤ 1)).trans_eq (Real.rpow_one _)
  have hbase := selected_basic hN hev h.adm ht hdis hs hz.le hz' k
  obtain ⟨hu₁,hs₁⟩ := hbase true u (g+0.000002)
  obtain ⟨hu₂,hs₂⟩ := hbase false u (g+0.000002)
  have hh : BB.Pack.Ready k N J (w true) := by
    refine ⟨hu₁,hs₁,selected_high_cap hN hu h.adm h.fine ht hs hd.le (upper_mass h) _ _ _,?_⟩
    intro ν hν hν'
    exact hExp hN hev hl hu hD hD' hz.le hz' h.adm h.fine ht hdis hs ν hν hν'
      (bb_geometry hu h.pos h.adm h.fine hfit heq hν hν')
  have hp := hc hev (w true) (w false) hh hu₂ hs₂ (selected_low_cap hN hk hu
    h.adm h.fine ht hs (hη.trans hz).le hz' (g+0.000002) u)
  have hw : w true + w false = lineW N η g u L a := by
    dsimp only [w]
    rw [← mul_add,← mul_add,select_join]
    rfl
  rw [hw] at hp
  exact hp

end L2cCurve
end
