import Conjectures.BrownianBuriedPoints.FiniteArms.Many

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, Intersection, FrozenTargets, Excursions, Splice and Avoidance.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

def horiz (C : Set ℂ) := IsCompact C ∧ IsPreconnected C ∧
  (∀ z ∈ C, 0 < z.im ∧ z.im < 1/20) ∧ (∃ x ∈ C, x.re < 7/10 ∧ 0 < x.re) ∧
  ∃ y ∈ C, 16/10 < y.re

def vert (C : Set ℂ) := IsPreconnected C ∧
  (∀ z ∈ C, 7/10 < z.re ∧ z.re < 8/10) ∧ (∃ x ∈ C, x.im < 0) ∧
  ∃ y ∈ C, 1/10 < y.im

def rect (a b c d : ℝ) : Set ℂ :=
  {z | a < z.re ∧ z.re < b} ∩ {z | c < z.im ∧ z.im < d}

lemma rect_open (a b c d : ℝ) : IsOpen (rect a b c d) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

lemma rect_conn (a b c d : ℝ) : IsPreconnected (rect a b c d) :=
  (((convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)).inter
    ((convex_halfSpace_im_gt c).inter (convex_halfSpace_im_lt d))).isPreconnected

lemma rect_band {a b c d : ℝ} (ha : 1/2 ≤ a) (hb : b ≤ 9/5)
    (hc : -(1/5) ≤ c) (hd : d ≤ 1/5) : rect a b c d ⊆ band := by
  rintro z ⟨⟨ha',hb'⟩,hc',hd'⟩
  have hz : 1/2 < z.re := ha.trans_lt ha'
  refine ⟨hz.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)),?_⟩
  have hi : |z.im| < 1/5 := abs_lt.mpr ⟨hc.trans_lt hc',hd'.trans_le hd⟩
  have hm := complex_norm_le_abs_re_add_abs_im z
  rw [abs_of_pos (by linarith : 0 < z.re)] at hm
  linarith

variable {P : Measure F} [IsProbabilityMeasure P]

lemma many_horiz (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (m : ℕ) :
    Can (P.prod P) (survives m horiz) := by
  apply can_survive horiz Complex.im (show (0:ℝ) < 1/20 by norm_num) _ m
  intro t ht ht'
  apply can_piece hB (U := rect (3/5) (9/5) (t/2) t)
    (A := {z | z.re < 7/10}) (B := {z | 16/10 < z.re})
    (rect_band (by norm_num) le_rfl (by linarith) (by linarith)) (rect_open _ _ _ _)
    (rect_conn _ _ _ _) (isOpen_lt Complex.continuous_re continuous_const)
    (isOpen_lt continuous_const Complex.continuous_re)
  · exact ⟨⟨13/20,3*t/4⟩,⟨⟨by norm_num,by norm_num⟩,by dsimp; linarith,by dsimp; linarith⟩,
      by change (13:ℝ)/20 < 7/10; norm_num⟩
  · exact ⟨⟨17/10,3*t/4⟩,⟨⟨by norm_num,by norm_num⟩,by dsimp; linarith,by dsimp; linarith⟩,
      by change (16:ℝ)/10 < 17/10; norm_num⟩
  rintro C hs hk hp ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  refine ⟨⟨hk,hp,?_,⟨x,hx,hx',lt_trans (by norm_num) (hs hx).1.1⟩,y,hy,hy'⟩,
    fun _ hz => (hs hz).2⟩
  exact fun z hz => ⟨(half_pos ht).trans (hs hz).2.1,(hs hz).2.2.trans_le ht'⟩

lemma many_vert (hB : IsPreBrownianReal (fun t (x : F) => x t) P) (m : ℕ) :
    Can (P.prod P) (survives m vert) := by
  apply can_survive vert (fun z => z.re-7/10) (show (0:ℝ) < 1/10 by norm_num) _ m
  intro t ht ht'
  apply can_piece hB (U := rect (7/10+t/2) (7/10+t) (-1/5) (1/5))
    (A := {z | z.im < 0}) (B := {z | 1/10 < z.im})
    (rect_band (by linarith) (by linarith) (by norm_num) le_rfl) (rect_open _ _ _ _)
    (rect_conn _ _ _ _) (isOpen_lt Complex.continuous_im continuous_const)
    (isOpen_lt continuous_const Complex.continuous_im)
  · exact ⟨⟨7/10+3*t/4,-1/10⟩,⟨⟨by dsimp; linarith,by dsimp; linarith⟩,
      by norm_num,by norm_num⟩,by change (-1:ℝ)/10 < 0; norm_num⟩
  · exact ⟨⟨7/10+3*t/4,3/20⟩,⟨⟨by dsimp; linarith,by dsimp; linarith⟩,
      by norm_num,by norm_num⟩,by change (1:ℝ)/10 < 3/20; norm_num⟩
  rintro C hs _ hp ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
  refine ⟨⟨hp,?_,⟨x,hx,hx'⟩,y,hy,hy'⟩,?_⟩
  all_goals
    intro z hz
    obtain ⟨h1,h2⟩ := (hs hz).1
    constructor <;> linarith

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
