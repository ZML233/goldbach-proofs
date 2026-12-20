import Conjectures.BrownianBuriedPoints.Clock.Exterior

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

abbrev Curve := C(ℝ,ℂ)
abbrev Crew := (ℕ × ℕ × ℕ) → Curve
def eps (k : ℕ) : ℝ := 1/(k+1:ℝ)
lemma eps_pos (k : ℕ) : 0 < eps k := by unfold eps; positivity

def packet (S : Set ℂ) (x y : ℂ) (k n : ℕ) (g : Fin n → Curve) : Prop :=
  (∀ i, InjOn (g i) I_unit ∧ MapsTo (g i) I_unit S ∧
    g i 0 ∈ ball x (eps k) ∧ g i 1 ∈ ball y (eps k)) ∧
    ∀ i j, i ≠ j → Disjoint (g i '' I_unit) (g j '' I_unit)

def proofOf (S : Set ℂ) (x y : ℂ) (G : Crew) : Prop :=
  x ∈ S ∧ y ∈ S ∧ (x = y ∨ ∀ k n : ℕ, packet S x y k n (fun i => G (k,n,i.val)))

variable {S : Set ℂ} {x y : ℂ} {k n : ℕ}

lemma get_packet (h : arc S (ball x (eps k)) (ball y (eps k)) n) :
    ∃ g : Fin n → Curve, packet S x y k n g := by
  obtain ⟨γ,hγ,hd⟩ := h
  let φ (s : ℝ) := max 0 (min 1 s)
  have hc : Continuous φ := by unfold φ; fun_prop
  have hm (s) : φ s ∈ I_unit := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  let g (i : Fin n) : Curve := ⟨γ i ∘ φ,(hγ i).1.comp_continuous hc hm⟩
  have he (i : Fin n) : EqOn (g i) (γ i) I_unit := by
    intro s hs
    change γ i (max 0 (min 1 s)) = γ i s
    rw [min_eq_right hs.2,max_eq_right hs.1]
  refine ⟨g,fun i => ⟨?_,fun s hs => (he i hs).symm ▸ (hγ i).2.2.1 hs,
    (he i zero_mem_I_unit).symm ▸ (hγ i).2.2.2.1,
    (he i one_mem_I_unit).symm ▸ (hγ i).2.2.2.2⟩,?_⟩
  · intro s hs t ht hst
    exact (hγ i).2.1 hs ht (((he i hs).symm.trans hst).trans (he i ht))
  intro i j hij
  rw [(he i).image_eq,(he j).image_eq]
  exact hd i j hij

lemma related_code : y ∈ RClass S x ↔ ∃ G, proofOf S x y G := by
  classical
  constructor
  · rintro ⟨hx,hy,h|h⟩
    · exact ⟨fun _ => 0,hx,hy,.inl h⟩
    choose g hg using fun k n => get_packet (h _ (eps_pos k) n)
    let G : Crew := fun p => if hi : p.2.2 < p.2.1 then g p.1 p.2.1 ⟨p.2.2,hi⟩ else 0
    refine ⟨G,hx,hy,.inr fun k n => ?_⟩
    have he : (fun i : Fin n => G (k,n,i.val)) = g k n := by
      funext i; simp [G,i.isLt]
    rw [he]; exact hg _ _
  rintro ⟨G,hx,hy,h|h⟩
  · exact ⟨hx,hy,.inl h⟩
  refine ⟨hx,hy,.inr fun r hr n => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hr
  have hi := (h k n).1
  exact ⟨fun i => G (k,n,i.val),fun i => ⟨(G _).continuous.continuousOn,
    (hi i).1,(hi i).2.1,ball_subset_ball hk.le (hi i).2.2.1,
    ball_subset_ball hk.le (hi i).2.2.2⟩,(h k n).2⟩

end
end Conjectures.BrownianBuriedPoints.ClockAux
