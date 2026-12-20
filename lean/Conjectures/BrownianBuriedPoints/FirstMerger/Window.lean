import Conjectures.BrownianBuriedPoints.FirstMerger.Typical

/-
SPDX-License-Identifier: Apache-2.0
Uses the community BrownianBuriedPoints modules under Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FirstMergerAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux DoubleApproachAux
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {f g : Ω} {s t a b u v w q d m r h : ℝ}

lemma ordered_apart {q : ℚ} (hs : regular f s) (ht : regular f t)
    (hst : s ≤ t) (hq : t < (q:ℝ)) (hn : HClass f q s ≠ HClass f q t) :
    ∃ l d : ℝ, t < l ∧ l ≤ q ∧ 0 < d ∧ apart f l d s t := by
  have hq' := ht.1.trans hq
  have hx : X f t ∉ HClass f q s :=
    fun h => hn (k_rule hq'.le (hs.buried (hst.trans_lt hq)) (ht.buried hq) h)
  have hc : IsClosed (HClass f q s) := (isCompact_RClass (continuous_X f) hq'.le _).isClosed
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hx
  obtain ⟨v,hv,hsub⟩ := thin_tip ht.1.le ht.2.1 (half_pos hε)
  refine ⟨min v q,ε/2,lt_min hv hq,min_le_right _ _,half_pos hε,?_⟩
  intro x h₁ y h₂
  have hx' : ε ≤ dist x (X f t) := le_of_not_gt fun he' =>
    he (mem_ball.mpr he') (related_mono h₁ (sub_trace (min_le_right _ _)))
  have hy := mem_ball.mp (hsub (related_mono h₂ (sub_trace (min_le_left _ _))))
  linarith [dist_triangle x y (X f t)]

lemma initial_apart {q : ℚ} (hs : regular f s) (ht : regular f t)
    (hq : max s t < (q:ℝ)) (hn : HClass f q s ≠ HClass f q t) :
    ∃ l d : ℝ, max s t < l ∧ l ≤ q ∧ 0 < d ∧ apart f l d s t := by
  rcases le_total s t with h | h
  · rw [max_eq_right h] at hq ⊢
    exact ordered_apart hs ht h hq hn
  rw [max_eq_left h] at hq ⊢
  obtain ⟨l,d,h₁,h₂,hd,ha⟩ := ordered_apart ht hs h hq (Ne.symm hn)
  exact ⟨l,d,h₁,h₂,hd,fun x hx y hy => (ha _ hy _ hx).trans_eq (dist_comm _ _)⟩

lemma choose_scales {x l A : ℝ} (hx : 0 < x) (hl : x < l) (hlq : l ≤ q)
    (hq : q < A) (ha : 1 < A) (hb : A < 2) :
    ∃ a b v w : ℚ, 1 < (a:ℝ) ∧ (a:ℝ) < A ∧ A < (b:ℝ) ∧ (b:ℝ) < 2 ∧
      0 < (v:ℝ) ∧ (v:ℝ) < w ∧ (w:ℝ) < 1 ∧ x < (a:ℝ)*v ∧ (b:ℝ)*v < l ∧ q < (a:ℝ)*w := by
  have hp := zero_lt_one.trans ha
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn (div_lt_div_of_pos_right hl hp)
  obtain ⟨w,hw,hw'⟩ := exists_rat_btwn ((div_lt_one hp).mpr hq)
  have hv₀ := (div_pos hx hp).trans hv
  have hvw := hv'.trans ((div_le_div_of_nonneg_right hlq hp.le).trans_lt hw)
  have hw₀ := hv₀.trans hvw
  have h₁ : x/(v:ℝ) < A := (div_lt_iff₀ hv₀).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hp).mp hv)
  have h₂ : q/(w:ℝ) < A := (div_lt_iff₀ hw₀).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hp).mp hw)
  have h₃ : A < l/(v:ℝ) := (lt_div_iff₀ hv₀).mpr (by
    rw [mul_comm]; exact (lt_div_iff₀ hp).mp hv')
  obtain ⟨a,ha',ha''⟩ := exists_rat_btwn (max_lt ha (max_lt h₁ h₂))
  obtain ⟨b,hb',hb''⟩ := exists_rat_btwn (lt_min hb h₃)
  obtain ⟨h₄,h₅,h₆⟩ := (max_lt_iff.mp ha').imp_right max_lt_iff.mp
  exact ⟨a,b,v,w,h₄,ha'',hb',(lt_min_iff.mp hb'').1,hv₀,hvw,hw',
    (div_lt_iff₀ hv₀).mp h₅,(lt_div_iff₀ hv₀).mp (lt_min_iff.mp hb'').2,
    (div_lt_iff₀ hw₀).mp h₆⟩

def phase (a b v w d m : ℝ) : Set Ω := {f | ∃ s t A : ℝ,
  a < A ∧ A < b ∧
  (∀ u ∈ Icc a b, activeMark f (u*v) d m s ∧ activeMark f (u*v) d m t ∧ apart f (u*v) d s t) ∧
  (∀ u ∈ Ico a A, HClass f u s ≠ HClass f u t ∧ cold f u (u*w) s) ∧
  ∀ y > A, ∃ x, A ≤ x ∧ x < y ∧ HClass f x s = HClass f x t}

abbrev Parameters := ℚ × ℚ × ℚ × ℚ × ℚ × ℚ

def selected (p : Parameters) : Set Ω :=
  let (a,b,v,w,d,m) := p
  {f | 1 < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ) < 2 ∧ 0 < (v:ℝ) ∧ (v:ℝ) < w ∧ (w:ℝ) < 1 ∧
    0 < (d:ℝ) ∧ 0 < (m:ℝ) ∧ f ∈ phase a b v w d m}

lemma choose_phase {q : ℚ} (hs : regular f s) (ht : regular f t)
    (hn : (mergeTimes f s t).Nonempty)
    (ha : 1 < sInf (mergeTimes f s t)) (hb : sInf (mergeTimes f s t) < 2)
    (hq : max s t < (q:ℝ)) (hq' : (q:ℝ) < sInf (mergeTimes f s t))
    (hc : Disjoint (HClass f q s) (X f '' Ico (q:ℝ) (sInf (mergeTimes f s t)))) :
    ∃ p, f ∈ selected p := by
  let A := sInf (mergeTimes f s t)
  have hp := hs.1.trans_le (le_max_left s t)
  have hq₀ := hp.trans hq
  have hs' := hs.buried (lt_of_le_of_lt (le_max_left _ _) hq)
  have ht' := ht.buried (lt_of_le_of_lt (le_max_right _ _) hq)
  obtain ⟨l,D,hl,hlq,hD,hdist⟩ := initial_apart hs ht hq (earlier hq₀.le hq' hq hs' ht')
  obtain ⟨a,b,v,w,ha₀,ha₁,hb₁,hb₂,hv,hvw,hw,hi,ho,hq₂⟩ := choose_scales hp hl hlq hq' ha hb
  have hi' : max s t < (↑(a*v) : ℝ) := by rwa [Rat.cast_mul]
  obtain ⟨d₁,m₁,hd₁,hm₁,h₁⟩ := hs.2.2 (a*v) ((le_max_left _ _).trans_lt hi')
  obtain ⟨d₂,m₂,hd₂,hm₂,h₂⟩ := ht.2.2 (a*v) ((le_max_right _ _).trans_lt hi')
  rw [Rat.cast_mul] at h₁ h₂
  obtain ⟨d,hd,hd'⟩ := exists_rat_btwn (lt_min hD (lt_min hd₁ hd₂))
  obtain ⟨m,hm,hm'⟩ := exists_rat_btwn (lt_min hm₁ hm₂)
  obtain ⟨hdD,hd₁',hd₂'⟩ := (lt_min_iff.mp hd').imp_right lt_min_iff.mp
  obtain ⟨hm₁',hm₂'⟩ := lt_min_iff.mp hm'
  have hab := ha₁.trans hb₁
  have hqa : (q:ℝ) < a := hq₂.trans (mul_lt_of_lt_one_right (zero_lt_one.trans ha₀) hw)
  refine ⟨(a,b,v,w,d,m),ha₀,hab,hb₂,hv,hvw,hw,hd,hm,s,t,A,ha₁,hb₁,?_,?_,?_⟩
  · intro u hu
    have hle := mul_le_mul_of_nonneg_right hu.1 hv.le
    have hle' := (mul_le_mul_of_nonneg_right hu.2 hv.le).trans ho.le
    refine ⟨(h₁.lower hd₁'.le hm₁'.le).later hle,(h₂.lower hd₂'.le hm₂'.le).later hle,?_⟩
    exact fun _ hx _ hy => hdD.le.trans (hdist _ (related_mono hx (sub_trace hle')) _
      (related_mono hy (sub_trace hle')))
  · intro u hu
    have hqu := hqa.le.trans hu.1
    have hk := SpliceAux.K_mono (sub_trace (f := f) hqu)
    have hu₀ := hq₀.le.trans hqu
    refine ⟨earlier hu₀ hu.2 (hq.trans_le hqu) (hk hs') (hk ht'),?_⟩
    exact cold_later hq₀.le (hq₂.le.trans
      (mul_le_mul_of_nonneg_right hu.1 (hv.trans hvw).le))
      (mul_le_of_le_one_right hu₀ hw.le) ⟨hs.1.le,((le_max_left _ _).trans_lt hq).le⟩
      (hc.mono_right (image_mono (Icc_subset_Ico_right hu.2)))
  intro y hy
  obtain ⟨x,hx,hxy⟩ := exists_lt_of_csInf_lt hn hy
  exact ⟨x,csInf_le (merge_lower _ _ _) hx,hxy,hx.2.2⟩

lemma merge_swap (f : Ω) (s t : ℝ) : mergeTimes f t s = mergeTimes f s t := by
  ext x
  simp only [mergeTimes,mem_ofPred_eq,max_comm t s,eq_comm (a := HClass f x t)]

lemma choose_record (hs : regular f s) (ht : regular f t) (h : (f,s,t) ∈ recordEvent) :
    ∃ p, f ∈ selected p := by
  obtain ⟨hn,ha,hb,q,hq,hq',i,hi,_,hc⟩ := h
  rcases hi with h' | h'
  · subst i; exact choose_phase hs ht hn ha hb hq hq' hc
  rw [mem_singleton_iff] at h'
  subst i
  refine choose_phase (q := q) ht hs ?_ ?_ ?_ (by rw [max_comm];exact hq) ?_ ?_ <;> rw [merge_swap] <;> assumption

lemma choose_positive (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : (P.prod P) sourceEvent = 1) (hr : 0 < ((P.prod P).prod sample) recordEvent) :
    ∃ p, 0 < (P.prod P) (selected p) := by
  by_contra! hn
  have hz := measure_iUnion_null (μ := P.prod P) fun p => nonpos_iff_eq_zero.mp (hn p)
  apply hr.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [typical hB he,
    Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.mp hz)] with z hz' hno hr'
  exact hno (mem_iUnion.mpr (choose_record hz'.1 hz'.2 hr'))

end
end Conjectures.BrownianBuriedPoints.FirstMergerAux
