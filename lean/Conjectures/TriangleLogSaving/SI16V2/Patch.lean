import Conjectures.TriangleLogSaving.SI16V2.Twist

namespace Sixteen
open Filter Finset
open scoped Topology
noncomputable section

def patch (p : ℝ → ℝ) (Q : ℕ) (f : ℕ → ℝ → ℝ) (t : ℝ) :=
  ∑ j ∈ range Q, p (slot Q j t) * f j t

def blend (p : ℝ → ℝ) (X δ u H : ℝ) (B : ℝ → ℝ) (a : ℕ → ℂ) (Q P : ℕ) :=
  patch p Q (fun j => piece X δ u H B a (mulAt X δ Q P j) P)

def Tame (φ : ℝ → ℝ) (P : ℕ) : Prop :=
  Differentiable ℝ φ ∧ |deriv φ 0| ≤ P ∧
    ∀ x y, |deriv φ x-deriv φ y| ≤ (P:ℝ) * |x-y|

variable {p q : ℝ → ℝ} {h M X δ u H r A t : ℝ} {D : ℕ → ℝ} {B : ℝ → ℝ}
    {Q P j : ℕ} {f g : ℕ → ℝ → ℝ}

lemma Cut.patch_eq (hc : Cut p q h M) (hj : j ∈ range Q)
    (ht : h ≤ slot Q j t) (ht' : slot Q j t ≤ 1-h) (f : ℕ → ℝ → ℝ) :
    patch p Q f t = f j t := by
  unfold patch
  rw [sum_eq_single_of_mem j hj, hc.eq _ ht ht',one_mul]
  intro i _ hij
  have hne : slot Q i t ∉ Set.Ioo (0:ℝ) 1 := by
    rintro ⟨hl,hu⟩
    unfold slot at hl hu ht ht'
    rcases lt_or_gt_of_ne hij with h'|h'
    · have hv : (i:ℝ)+1 ≤ j := by exact_mod_cast h'
      linarith [hc.pos]
    · have hv : (j:ℝ)+1 ≤ i := by exact_mod_cast h'
      linarith [hc.pos]
  rw [(hc.vanish _ hne).self_of_nhds.1,zero_mul]

lemma Cut.patched_jet (hc : Cut p q h M) (hQ : 1 ≤ Q) (ha : 0 < A)
    {f g : ℝ → ℝ} (j : ℕ) (hf : ∀ t, slot Q j t ∈ Set.Icc (0:ℝ) 1 → Jet f g t A)
    (t : ℝ) :
    Jet (fun x => p (slot Q j x)*f x)
      (fun x => q (slot Q j x)*Q*f x + p (slot Q j x)*g x) t
      (4*(M*(Q:ℝ)^2)*A) := by
  by_cases ht : slot Q j t ∈ Set.Ioo (0:ℝ) 1
  · exact (Jet.affine Q j t (hc.jets _) hQ).mul (hf t (Set.Ioo_subset_Icc_self ht))
  have hp : 0 < M := zero_lt_one.trans_le hc.size
  have hs : Continuous (slot Q j) := by unfold slot; fun_prop
  have hv := hs.continuousAt.eventually (hc.vanish _ ht)
  apply Jet.zero (by positivity)
  · filter_upwards [hv] with x hx
    rw [hx.1,zero_mul]
  · filter_upwards [hv] with x hx
    rw [hx.1,hx.2,zero_mul,zero_mul,zero_mul,add_zero]

lemma Cut.patch_tame (hc : Cut p q h M) (hQ : 1 ≤ Q) (ha : 0 < A)
    (hf : ∀ j ∈ range Q, ∀ t, slot Q j t ∈ Set.Icc (0:ℝ) 1 → Jet (f j) (g j) t A)
    (hbd : (Q:ℝ)*(4*(M*(Q:ℝ)^2)*A) ≤ P) :
    Tame (patch p Q f) P := by
  let R := 4*(M*(Q:ℝ)^2)*A
  let U := fun j x => p (slot Q j x)*f j x
  let V := fun j x => q (slot Q j x)*Q*f j x + p (slot Q j x)*g j x
  have hh (j) (hj : j ∈ range Q) (x) : Jet (U j) (V j) x R :=
    hc.patched_jet hQ ha j (hf j hj) x
  have hd (x) : HasDerivAt (patch p Q f) (∑ j ∈ range Q, V j x) x :=
    HasDerivAt.fun_sum (A := U) (fun j hj => (hh j hj x).first)
  refine ⟨fun x => (hd x).differentiableAt,?_,?_⟩
  · rw [(hd 0).deriv]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun j hj => (hh j hj 0).slope)).trans
    rw [sum_const,card_range,nsmul_eq_mul]
    exact hbd
  · intro x y
    rw [(hd x).deriv,(hd y).deriv,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun j hj => Jet.lip (hh j hj) y x)).trans
    rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

lemma Sweep.blend_tame (hsw : Sweep D X δ u H B) (sc : Scale X δ Q P)
    (hc : Cut p q h M) (hr : 0 < r) (hlarge : 1 ≤ r*X) (hsmall : 256*M*(Q:ℝ)^4*r ≤ 1)
    (hs : ∀ y ∈ J u H, |speed B y-1| ≤ r) (a : ℕ → ℂ) :
    Tame (blend p X δ u H B a Q P) P := by
  have hx := sc.xp
  refine hc.patch_tame (g := fun j => pieceD X u H B (mulAt X δ Q P j) P)
    (by have := sc.qp; omega : 1 ≤ Q) (by positivity : 0 < 32*r*X) ?_ ?_
  · exact fun _ hj _ ht => hsw.piece_jet (sc.covers hj ht) hr hlarge hs a
  · have hm := zero_lt_one.trans_le hc.size
    linarith only [mul_le_mul_of_nonneg_left sc.hi (show 0 ≤ 128*M*(Q:ℝ)^3*r by positivity),
      mul_le_mul_of_nonneg_right hsmall sc.p.le]

end
end Sixteen
