import Conjectures.BrownianBuriedPoints.FiniteArms.LocalCut

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules BrownianBuriedPoints.InfiniteArms,
FiniteContact, Excursions, FrozenTargets and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

namespace Cuts
variable {ι : Type} (p : ι → ℂ →L[ℝ] ℝ)
  {c ε : ℝ} {f : Ω} {z : ℝ}

def spans (c ε : ℝ) (f : Ω) (z : ℝ) : Prop :=
  ∀ x ∈ Icc 0 z, ∀ y ∈ Icc z 1,
    (∀ i, 1 ≤ p i (X f y - X f 0) ∧ 1 ≤ p i (X f 1 - X f x)) ∧
    (ε < y-x → ∃ i, c * (y-x) ≤ p i (X f y - X f x))

def near (c ε : ℝ) := {f : Ω | ∃ z ∈ I_unit, spans p c ε f z}

lemma spans_closed [Fintype ι] (c ε : ℝ) :
    IsClosed {a : Ω × I_unit | spans p c ε a.1 a.2} := by
  let x (u : ℝ) (a : Ω × I_unit) := min u (a.2:ℝ)
  let y (v : ℝ) (a : Ω × I_unit) := max v (a.2:ℝ)
  have hx (u) : Continuous (x u) := continuous_const.min (continuous_subtype_val.comp continuous_snd)
  have hy (v) : Continuous (y v) := continuous_const.max (continuous_subtype_val.comp continuous_snd)
  let H (u v : ℝ) (a : Ω × I_unit) :=
    (∀ i, 1 ≤ p i (X a.1 (y v a) - X a.1 0) ∧ 1 ≤ p i (X a.1 1 - X a.1 (x u a))) ∧
    (y v a-x u a ≤ ε ∨ ∃ i, c * (y v a-x u a) ≤ p i (X a.1 (y v a) - X a.1 (x u a)))
  have eq : {a : Ω × I_unit | spans p c ε a.1 a.2} =
      ⋂ u ∈ I_unit, ⋂ v ∈ I_unit, {a | H u v a} := by
    ext a
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h u hu v hv
      have ha := h (x u a) ⟨le_min hu.1 a.2.property.1,min_le_right _ _⟩
        (y v a) ⟨le_max_right _ _,max_le hv.2 a.2.property.2⟩
      exact ⟨ha.1,or_iff_not_imp_left.mpr fun h' => ha.2 (lt_of_not_ge h')⟩
    intro h u hu v hv
    have ha := h u ⟨hu.1,hu.2.trans a.2.property.2⟩ v ⟨a.2.property.1.trans hv.1,hv.2⟩
    simp only [H,x,y,min_eq_left hu.2,max_eq_left hv.1] at ha
    exact ⟨ha.1,fun h' => ha.2.resolve_left h'.not_ge⟩
  rw [eq]
  refine isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_iInter fun v => isClosed_iInter fun _ => ?_
  have hc (w : Ω × I_unit → ℝ) (h : Continuous w) :
      Continuous (fun a => X a.1 (w a)) := continuous_X_uncurry.comp (continuous_fst.prodMk h)
  have hu := hc _ (hx u)
  have hv := hc _ (hy v)
  have hd := (hy v).sub (hx u)
  simp only [H,ofPred_and,ofPred_forall,ofPred_or,ofPred_exists]
  refine IsClosed.inter (isClosed_iInter fun i => IsClosed.inter ?_ ?_)
    (IsClosed.union (isClosed_le hd continuous_const) (isClosed_iUnion_of_finite fun i => ?_))
  · exact isClosed_le continuous_const ((p i).continuous.comp (hv.sub (hc _ continuous_const)))
  · exact isClosed_le continuous_const ((p i).continuous.comp ((hc _ continuous_const).sub hu))
  exact isClosed_le (continuous_const.mul hd) ((p i).continuous.comp (hv.sub hu))

lemma near_meas [Fintype ι] (c ε : ℝ) : MeasurableSet (near p c ε) := by
  let _ : CompactSpace I_unit := isCompact_iff_compactSpace.mp isCompact_Icc
  have eq : near p c ε = Prod.fst '' {a : Ω × I_unit | spans p c ε a.1 a.2} := by
    ext f
    constructor
    · rintro ⟨z,hz,h⟩; exact ⟨(f,⟨z,hz⟩),h,rfl⟩
    rintro ⟨⟨f,z⟩,h,rfl⟩
    exact ⟨z,z.property,h⟩
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace _ (spans_closed p c ε)).measurableSet

lemma spans_mono {δ : ℝ} (h : ε ≤ δ) (hf : spans p c ε f z) : spans p c δ f z :=
  fun x hx y hy => ⟨(hf x hx y hy).1,fun he => (hf x hx y hy).2 (h.trans_lt he)⟩

lemma near_mono (c : ℝ) : Monotone (near p c) := by
  rintro ε δ h f ⟨z,hz,hf⟩
  exact ⟨z,hz,spans_mono p h hf⟩

lemma intersection [Fintype ι] [Nonempty ι] (hc : 0 < c) (h : f ∈ ⋂ n : ℕ, near p c (ρ n)) : LocalCut f := by
  let S (n : ℕ) := {z : I_unit | spans p c (ρ n) f z}
  have hclosed (n : ℕ) : IsClosed (S n) :=
    (spans_closed p c _).preimage (continuous_const.prodMk continuous_id)
  let _ : CompactSpace I_unit := isCompact_iff_compactSpace.mp isCompact_Icc
  have hn (n : ℕ) : (S n).Nonempty := by
    obtain ⟨z,hz,h'⟩ := mem_iInter.mp h n
    exact ⟨⟨z,hz⟩,h'⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun i _ h' => spans_mono p (rho_anti.antitone (Nat.le_succ i)) h')
    hn (hclosed 0).isCompact hclosed
  have ha (n) : spans p c (ρ n) f z := mem_iInter.mp hz n
  have hp := (ha 0 z ⟨z.property.1,le_rfl⟩ z ⟨le_rfl,z.property.2⟩).1
    (Classical.arbitrary ι)
  refine ⟨0,z,1,le_rfl,z.property.1.lt_of_ne ?_,z.property.2.lt_of_ne ?_,?_⟩
  · intro he; simpa only [← he,sub_self,map_zero,not_le_of_gt zero_lt_one] using hp.1
  · intro he; simpa only [he,sub_self,map_zero,not_le_of_gt zero_lt_one] using hp.2
  intro x hx y hy he
  by_cases hxy : x < y
  · obtain ⟨k,hk⟩ := exists_rho (sub_pos.mpr hxy)
    obtain ⟨i,hi⟩ := (ha k x hx y hy).2 hk
    rw [he,sub_self,map_zero] at hi
    exact ((mul_pos hc (sub_pos.mpr hxy)).not_ge hi).elim
  exact ⟨le_antisymm hx.2 (hy.1.trans (not_lt.mp hxy)),
    le_antisymm ((not_lt.mp hxy).trans hx.2) hy.1⟩
end Cuts

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
