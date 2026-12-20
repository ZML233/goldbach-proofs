import Conjectures.BrownianBuriedPoints.FiniteContact.Move

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community Excursions, Avoidance and Intersection modules, Apache-2.0.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {μ : Measure Ω}
  {s : ℝ} {x : ℂ} {R : Set ℂ → Prop}

lemma Tile.inside (A : Tile μ) (hs : s ∈ Icc (1:ℝ) 2) (hx : x ∈ A.W)
    {z : ℂ} (hz : z ∈ closedBall 0 A.N) : (s:ℂ)*(x + A.b*z) ∈ band := by
  have h := A.safe x hx z hz
  have hs0 : 0 < s := zero_lt_one.trans_le hs.1
  change 1/2 < ‖(s:ℂ)*(x + A.b*z)‖ ∧ ‖(s:ℂ)*(x + A.b*z)‖ < 2
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hs0.le]
  constructor
  · linarith [mul_lt_mul_of_pos_left h.1 hs0,hs.1]
  · exact (mul_lt_of_lt_one_right hs0 h.2).trans_le hs.2

lemma Tile.place (A : Tile μ) (hs : s ∈ Icc (1:ℝ) 2) (hx : x ∈ A.W)
    {f : Ω} (hf : f ∈ runs A.N A.Q) {S : Set ℂ}
    (h : MapsTo (fun z => (s:ℂ)*(x+A.b*z)) (T f 1) S) : present (A.piece s) S := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs.1
  have hi : Function.Injective (fun z => (s:ℂ)*(x+A.b*z)) := by
    intro u v he
    exact mul_left_cancel₀ A.hb (add_left_cancel
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs0.ne') he))
  intro F
  obtain ⟨E,hE⟩ := pull_finite F hi
  obtain ⟨C,hc,_,hk,hq⟩ := hf.2 E
  refine ⟨_,?_,x,hx,C,hq,hk,(hc.trans sdiff_subset).trans hf.1,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨h (hc hz).1,fun h' => (hc hz).2 (hE z h')⟩

def followed (Q R : Set ℂ → Prop) (S : Set ℂ) :=
  (∀ U, S ⊆ U → Q U) ∧ R S

lemma followed_mono (Q : Set ℂ → Prop) (hm : Monotone R) :
    Monotone (followed Q R) := by
  intro S S' hs h
  exact ⟨fun U hu => h.1 U (hs.trans hu),hm hs h.2⟩

set_option maxHeartbeats 500000 in
lemma Tile.run (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (A : Tile (P.prod P)) (hs : s ∈ Icc (1:ℝ) 2)
    (hm : Monotone R) (hf : Feasible (P.prod P) R) :
    Feasible (P.prod P) (followed (present (A.piece s)) R) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs.1
  have hsc := Complex.ofReal_ne_zero.mpr hs0.ne'
  obtain ⟨ε,he,hε⟩ := Metric.nhds_basis_closedBall.mem_iff.mp A.hw
  let g (p : ℂ × ℂ) := (s:ℂ)*(p.1 + A.b*p.2)
  let D := closedBall A.a ε ×ˢ closedBall (0:ℂ) A.N
  have hk : IsCompact (g '' D) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image (by unfold g; fun_prop)
  have hd : g '' D ⊆ band := by
    rintro _ ⟨⟨x,z⟩,⟨hx,hz⟩,rfl⟩
    exact A.inside hs (hε hx) hz
  obtain ⟨p,hp,hp'⟩ := uniform_compact hf hk hd
  have hstart : (s:ℂ)*A.a ∈ band := by
    simpa using A.inside hs (mem_of_mem_nhds A.hw) (mem_closedBall_self A.hN.le)
  apply propagate hB (followed_mono _ hm) hstart
  obtain ⟨τ,ht,φ,hφ,hx⟩ := zoom hB (mul_ne_zero hsc A.hb)
  have ha : 0 < (P.prod P).real (runs A.N A.Q) :=
    ENNReal.toReal_pos A.pos.ne' (measure_ne_top _ _)
  refine ⟨_,mul_pos ha hp,?_⟩
  have hdiv : Tendsto (fun z : ℂ => z / (s:ℂ)) (𝓝 ((s:ℂ)*A.a)) (𝓝 A.a) := by
    simpa only [ContinuousAt,id_eq,mul_div_cancel_left₀ _ hsc] using
      (continuousAt_id (x := (s:ℂ)*A.a)).div_const (s:ℂ)
  filter_upwards [hdiv (closedBall_mem_nhds A.a he)] with w hw
  let x := w/(s:ℂ)
  have hxw : x ∈ closedBall A.a ε := hw
  have hxe : (s:ℂ)*x = w := mul_div_cancel₀ w hsc
  refine prefix_lower hB hm τ hφ hp.le ?_
  intro f hrun
  have heq (t : ℝ) (ht0 : 0 ≤ t) :
      w + X (φ f) (τ*t) = g (x, X f t) := by
    rw [hx f t ht0]
    unfold g
    dsimp only
    rw [mul_add,hxe,mul_assoc]
  have hin (t : ℝ) (hst : t ∈ Icc (0:ℝ) τ) : w + X (φ f) t ∈ g '' D := by
    have h0 := div_nonneg hst.1 ht.le
    have h1 : t/τ ≤ 1 := (div_le_iff₀ ht).mpr (by simpa using hst.2)
    have he' := heq (t/τ) h0
    rw [mul_div_cancel₀ _ ht.ne'] at he'
    exact ⟨(x,X f (t/τ)),⟨hxw,hrun.1 ⟨_,⟨h0,h1⟩,rfl⟩⟩,he'.symm⟩
  refine ⟨fun t hst => hd (hin t hst),?_,hp' _ (hin τ ⟨ht.le,le_rfl⟩)⟩
  intro S hS hR
  refine ⟨fun U hu => A.place hs (hε hxw) hrun ?_,hR⟩
  rintro _ ⟨t,hst,rfl⟩
  exact hu (hS ⟨τ*t,⟨mul_nonneg ht.le hst.1,mul_le_of_le_one_right ht.le hst.2⟩,heq t hst.1⟩)

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
