import Conjectures.BrownianBuriedPoints.InfiniteArms.Cross

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community BrownianBuriedPoints modules, in particular
FiniteContact, FrozenTargets, Excursions and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.InfiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceAnnulusExit
noncomputable section

def run (z : ℂ) (R : ℝ) (f : Ω) := trace z f (first (rim R) z f)
def test (z : ℂ) (R : ℝ) (Q : Set ℂ → Prop) : Set Ω := {f | Q (run z R f)}
def goal (z : ℂ) (R a : ℝ) (n : ℕ) := test z R (cross a (R/2) n)
def allArms (r : ℝ) := {f | ∀ n : ℕ, f ∈ arms r n}

variable {R a r b : ℝ} {z : ℂ} {f g : Ω} {t : ℝ≥0} {n : ℕ}

lemma first_stop (f : Ω) : (first (rim 1) 0 f : ℝ) = stop f := by
  by_cases h : f ∈ hits (rim 1) 0
  · have h0 : 0 ≤ sInf (times (rim 1) 0 f) := le_csInf h (fun _ h' => h'.1)
    rw [first,Real.coe_toNNReal _ h0]
    simp [times,rim,stop]
  have he : times (rim 1) 0 f = ∅ := not_nonempty_iff_eq_empty.mp h
  have he' : {u : ℝ | 0 ≤ u ∧ ‖X f u‖ = 1} = ∅ := by simpa [times,rim] using he
  simp [first,he,stop,he',Real.sInf_empty]

lemma run_unit (f : Ω) : run 0 1 f = T f (stop f) := by
  simp [run,first_stop,trace,T]

lemma goal_unit (r : ℝ) (n : ℕ) : goal 0 1 r n = arms r n := by
  ext f
  change cross r _ _ (run 0 1 f) ↔ _
  rw [run_unit]
  rfl

lemma arms_mono (hab : a ≤ b) (hb : b < 1/2) : arms a n ⊆ arms b n := by
  intro f hf
  exact cross.clip (S := T f (stop f)) (b := 1/2) hf hab hb le_rfl (fun _ hx _ _ => hx)

lemma arms_anti (r : ℝ) : Antitone (arms r) := by
  intro m n h f hf
  exact cross.less (S := T f (stop f)) (a := r) (b := 1/2) hf h

lemma split_run (hpre : ∀ u ∈ Ico (0:ℝ) t, ‖z + X f u‖ < R)
    (hg : X g 0 = 0) (hh : g ∈ hits (rim R) (z + X f t)) :
    run z R (paste t f g) = trace z f t ∪ run (z + X f t) R g := by
  let w := z + X f t
  let v := first (rim R) w g
  have hhit : ‖w + X g v‖ = R := (first_mem (rim_closed R) hh).2
  have eq (s : ℝ) (hs : 0 ≤ s) :
      z + X (paste t f g) (t+s) = w + X g s := by
    rw [X_paste_after hs f g hg,← add_assoc]
  have hm : (t:ℝ)+v ∈ times (rim R) z (paste t f g) :=
    ⟨add_nonneg t.2 v.2,(congrArg norm (eq v v.2)).trans hhit⟩
  have ht := first_mem (rim_closed R)
    (show paste t f g ∈ hits (rim R) z from ⟨_,hm⟩)
  let s : ℝ := first (rim R) z (paste t f g)
  have ht' : s ∈ times (rim R) z (paste t f g) := ht
  have hge : (t:ℝ) ≤ s := by
    by_contra! h
    have h1 : ‖z + X (paste t f g) s‖ = R := ht'.2
    rw [X_paste_before h.le] at h1
    exact (hpre _ ⟨ht'.1,h⟩).ne h1
  have hv : s-t ∈ times (rim R) w g := by
    refine ⟨sub_nonneg.mpr hge,?_⟩
    rw [← eq _ (sub_nonneg.mpr hge),add_sub_cancel]
    exact ht'.2
  have hle : (v:ℝ) ≤ s-t := first_le hv
  have he : (first (rim R) z (paste t f g) : ℝ) = t+v :=
    le_antisymm (first_le hm) (show (t:ℝ)+v ≤ s by linarith)
  unfold run
  rw [he]
  refine Subset.antisymm ?_ (union_subset (prefix_trace (le_add_of_nonneg_right v.2))
    (suffix_trace hg))
  rintro _ ⟨u,hu,rfl⟩
  rcases le_total u (t:ℝ) with h|h
  · exact .inl ⟨u,⟨hu.1,h⟩,by dsimp only; rw [X_paste_before h]⟩
  exact .inr ⟨u-t,⟨sub_nonneg.mpr h,by linarith [hu.2]⟩,by
    dsimp only
    rw [← eq _ (sub_nonneg.mpr h),add_sub_cancel]⟩

lemma early (hf : X f 0 = 0) (hz : ‖z‖ < a) (hh : f ∈ hits (rim a) z) :
    ∀ u ∈ Icc (0:ℝ) (first (rim a) z f), ‖z + X f u‖ ≤ a := by
  intro u hu
  rcases hu.2.eq_or_lt with h|h
  · rw [h]; exact le_of_eq (first_mem (rim_closed a) hh).2
  exact (before_rim hf hz _ ⟨hu.1,h⟩).le

lemma trace_away (h : g ∈ AnnulusHitOuter a R z) :
    ∀ x ∈ run z R g, a < ‖x‖ := by
  obtain ⟨u,hu,hh,he⟩ := h
  have hv : (first (rim R) z g : ℝ) ≤ u :=
    first_le (show u ∈ times (rim R) z g from ⟨hu.le,he⟩)
  rintro _ ⟨s,hs,rfl⟩
  rcases (hs.2.trans hv).eq_or_lt with h'|h'
  · rw [h',he]
    exact (hh 0 ⟨le_rfl,hu⟩).1.trans (hh 0 ⟨le_rfl,hu⟩).2
  exact (hh s ⟨hs.1,h'⟩).1

lemma outer_part (hf : X f 0 = 0) (hz : ‖z‖ < a) (_hh : f ∈ hits (rim a) z)
    (hab : a < R/2) (hg : X g 0 = 0)
    (hh' : g ∈ hits (rim R) (z + X f (first (rim a) z f)))
    (hr : r ≤ a)
    (h : paste (first (rim a) z f) f g ∈ goal z R r n) :
    g ∈ goal (z + X f (first (rim a) z f)) R a n := by
  have ha := (norm_nonneg z).trans_lt hz
  change cross r (R/2) n (run _ _ _) at h
  rw [split_run (fun s hs => (before_rim hf hz s hs).trans (by linarith)) hg hh'] at h
  refine h.clip hr hab le_rfl ?_
  rintro x (⟨s,hs,rfl⟩ | hx) h1 _
  · rcases hs.2.eq_or_lt with he|he
    · rw [he]
      exact ⟨0,⟨le_rfl,NNReal.coe_nonneg _⟩,by dsimp only; rw [hg,add_zero]⟩
    exact ((before_rim hf hz s ⟨hs.1,he⟩).not_ge h1).elim
  exact hx

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
