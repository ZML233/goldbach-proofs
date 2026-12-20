import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Contraction
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Difference
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RegularReal
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Robinson

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- NewtonLinear.lean
section
noncomputable section
namespace TarskiLift
open MvPolynomial ArchimedeanClass
variable {n l : ℕ} {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]

def FinVal (x : K) (a : ℝ) : Prop := 0 ≤ mk x ∧ stdPart x = a

namespace FinVal
variable {x y : K} {a b : ℝ}

theorem add (hx : FinVal x a) (hy : FinVal y b) : FinVal (x+y) (a+b) :=
  ⟨(le_min hx.1 hy.1).trans (min_le_mk_add _ _), by rw [stdPart_add hx.1 hy.1, hx.2, hy.2]⟩

theorem sub (hx : FinVal x a) (hy : FinVal y b) : FinVal (x-y) (a-b) :=
  ⟨(le_min hx.1 hy.1).trans (min_le_mk_sub _ _), by rw [stdPart_sub hx.1 hy.1, hx.2, hy.2]⟩

theorem mul (hx : FinVal x a) (hy : FinVal y b) : FinVal (x*y) (a*b) :=
  ⟨add_nonneg hx.1 hy.1, by rw [stdPart_mul hx.1 hy.1, hx.2, hy.2]⟩

theorem absolute (hx : FinVal x a) : FinVal |x| |a| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h, abs_of_nonneg (hx.2 ▸ stdPart_nonneg h)]
    exact hx
  · rw [abs_of_nonpos h, abs_of_nonpos (hx.2 ▸ stdPart_nonpos h)]
    exact ⟨by rw [mk_neg]; exact hx.1, by rw [stdPart_neg,hx.2]⟩

theorem sum {ι : Type} (s : Finset ι) {x : ι → K} {a : ι → ℝ}
    (hx : ∀ i, FinVal (x i) (a i)) : FinVal (∑ i ∈ s, x i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FinVal]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hx i).add ih

theorem exp {e : K → K} (hx : FinVal x a) (hE : TarskiDC.ExpLaws e) :
    FinVal (e x) (Real.exp a) := ⟨hE.finite hx.1, by rw [hE.standard hx.1, hx.2]⟩

theorem half_bound (hx : FinVal x 0) : |x| ≤ 1/2 := by
  by_contra! h
  have hh : FinVal (1/2 : K) (1/2) := by
    simp [FinVal]
  have hle := stdPart_monotoneOn hh.1 hx.absolute.1 h.le
  rw [hh.2, hx.absolute.2, abs_zero] at hle
  norm_num at hle

theorem squeeze {r : K} (hr : FinVal r 0) (h : |x| ≤ r) : FinVal x 0 := by
  have hx : 0 ≤ mk x :=
    (le_min (show 0 ≤ mk (-r) by rw [mk_neg]; exact hr.1) hr.1).trans
      (min_le_mk_of_le_of_le (abs_le.mp h).1 (abs_le.mp h).2)
  have hx' : FinVal x (stdPart x) := ⟨hx,rfl⟩
  have hs := stdPart_monotoneOn hx'.absolute.1 hr.1 h
  rw [hx'.absolute.2,hr.2] at hs
  exact ⟨hx,abs_nonpos_iff.mp hs⟩

theorem eval {ι : Type} {z : ι → K} {a : ι → ℝ} (hz : ∀ i, FinVal (z i) (a i))
    (p : MvPolynomial ι ℚ) : FinVal (aeval z p) (aeval a p) := by
  let w : ι → boundedAlgebra K := fun i ↦ ⟨z i,(hz i).1⟩
  have he : (boundedAlgebra K).val (aeval w p) = aeval z p :=
    comp_aeval_apply w (boundedAlgebra K).val p
  exact ⟨by rw [← he]; exact (aeval w p).property, by
    rw [stdPart_aeval z (fun i ↦ (hz i).1), show stdPart ∘ z = a from funext fun i ↦ (hz i).2]⟩

end FinVal

namespace Newton

variable {e : K → K} {g : Fin l → Fin n} {a : Coordinates n l → ℝ}

theorem graph_val (hE : TarskiDC.ExpLaws e)
    (hexp : ∀ i, a (.inr i) = Real.exp (a (.inl (g i)))) {x : Fin n → K}
    (hx : ∀ j, FinVal (x j) (a (.inl j))) : ∀ i, FinVal (graph e g x i) (a i) := by
  rintro (j|i)
  · exact hx j
  · rw [hexp]
    exact (hx (g i)).exp hE

theorem graph_change (hE : TarskiDC.ExpLaws e)
    {x y : Fin n → K} {d : K} (hd : 0 < d) (hxy : ∀ j, |x j - y j| ≤ d)
    (hx : ∀ i, FinVal (graph e g x i) (a i))
    (hy : ∀ i, FinVal (graph e g y i) (a i)) :
    ∀ i, 0 ≤ mk ((graph e g x i - graph e g y i) / d) := by
  have hf (j) : 0 ≤ mk ((x j - y j) / d) := by
    have hb : |(x j - y j) / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd, div_le_one hd]
      exact hxy j
    exact (le_min (show 0 ≤ mk (-1:K) by simp) (show 0 ≤ mk (1:K) by simp)).trans
      (min_le_mk_of_le_of_le (abs_le.mp hb).1 (abs_le.mp hb).2)
  rintro (j|i)
  · exact hf j
  · let u := x (g i)
    let v := y (g i)
    have h₁ : e v * ((u-v)/d) ≤ (e u - e v)/d := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (exp_lower hE _ _) hd.le
    have h₂ : (e u - e v)/d ≤ e u * ((u-v)/d) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [exp_lower hE v u]) hd.le
    have hl : 0 ≤ mk (e v * ((u-v)/d)) := add_nonneg (hy (.inr i)).1 (hf (g i))
    have hu : 0 ≤ mk (e u * ((u-v)/d)) := add_nonneg (hx (.inr i)).1 (hf (g i))
    exact (le_min hl hu).trans (min_le_mk_of_le_of_le h₁ h₂)

theorem system_change (hE : TarskiDC.ExpLaws e)
    (P : Equations n l) (hexp : ∀ i, a (.inr i) = Real.exp (a (.inl (g i))))
    {x y : Fin n → K} {d : K} (hd : 0 < d) (hxy : ∀ j, |x j - y j| ≤ d)
    (hx : ∀ j, FinVal (x j) (a (.inl j))) (hy : ∀ j, FinVal (y j) (a (.inl j)))
    (k : Fin n) :
    FinVal ((system e g P x k - system e g P y k) / d)
      ((expJac g P a).mulVec (fun j ↦ stdPart ((x j - y j)/d)) k) := by
  let z := graph e g x
  let w := graph e g y
  have hz := graph_val hE hexp hx
  have hw := graph_val hE hexp hy
  have hst : stdPart ∘ z = a := funext fun i ↦ (hz i).2
  have he : stdPart ∘ w = stdPart ∘ z := (funext fun i ↦ (hw i).2).trans hst.symm
  have hf := graph_change hE hd hxy hz hw
  have hh := fd_poly z w d (fun i ↦ (hz i).1) (fun i ↦ (hw i).1) he hf (P k)
  refine ⟨hh.1, hh.2.trans ?_⟩
  have he' (i : Fin l) : stdPart ((z (.inr i) - w (.inr i))/d) =
      a (.inr i) * stdPart ((x (g i) - y (g i))/d) := by
    rw [← (hz (.inr i)).2]
    exact fd_exp hE hd (hz (.inr i)).1 (hw (.inr i)).1 (congrFun he (.inr i))
      (hf (.inl (g i))) (hf (.inr i))
  rw [hst, Fintype.sum_sum_type]
  simp only [he', Matrix.mulVec, dotProduct, expJac, Matrix.of_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp [z, w, graph, ite_mul, mul_assoc]

end Newton
end TarskiLift
end
end

-- NewtonLift.lean
section
noncomputable section
namespace TarskiLift
open MvPolynomial ArchimedeanClass TarskiContract
variable {n l : ℕ} {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]

def newtonMap (e : K → K) (g : Fin l → Fin n) (P : Equations n l)
    (B : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : Fin n → K :=
  x - B.mulVec (system e g P x)

def NewtonFixedPoint (e : K → K) (g : Fin l → Fin n) (P : Equations n l) : Prop :=
  ∀ (B : Matrix (Fin n) (Fin n) K) (c : Fin n → K) (r : K),
    let T := newtonMap e g P B
    0 ≤ r →
    (∀ x ∈ cube c r, T x ∈ cube c r) →
    (∀ x ∈ cube c r, ∀ y ∈ cube c r, ∀ d : K, 0 ≤ d →
      (∀ i, |x i - y i| ≤ d) → ∀ i, |T x i - T y i| ≤ d / 2) →
    ∃ x ∈ cube c r, T x = x

namespace Newton
variable {e : K → K} {g : Fin l → Fin n} {a : Coordinates n l → ℝ}

theorem inverse_lift (full : TarskiDC.FullResidue K) (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J.det ≠ 0) :
    ∃ B : Matrix (Fin n) (Fin n) K, (∀ i j, FinVal (B i j) (J⁻¹ i j)) ∧ B.det ≠ 0 := by
  choose b hb hst using fun i j ↦ full (J⁻¹ i j)
  let B := Matrix.of b
  let W : Matrix (Fin n) (Fin n) (boundedAlgebra K) :=
    Matrix.of fun i j ↦ ⟨b i j,hb i j⟩
  refine ⟨B,fun i j ↦ ⟨hb i j,hst i j⟩,?_⟩
  have hW : (residue K).mapMatrix W = J⁻¹ := by
    ext i j
    exact hst i j
  have hv : (boundedAlgebra K).val.mapMatrix W = B := rfl
  intro h
  have hw : W.det = 0 := by
    apply (show Function.Injective (boundedAlgebra K).val from Subtype.val_injective)
    rw [AlgHom.map_det, hv, h, map_zero]
  have h₀ := (residue K).map_det W
  rw [hw,map_zero,hW] at h₀
  have h₁ := J.det_nonsing_inv_mul_det (isUnit_iff_ne_zero.mpr hJ)
  rw [← h₀,zero_mul] at h₁
  exact zero_ne_one h₁

theorem mulVec_val {B : Matrix (Fin n) (Fin n) K} {M : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, FinVal (B i j) (M i j)) {u : Fin n → K} {v : Fin n → ℝ}
    (hv : ∀ j, FinVal (u j) (v j)) (i : Fin n) :
    FinVal (B.mulVec u i) (M.mulVec v i) :=
  FinVal.sum Finset.univ (fun j ↦ (hB i j).mul (hv j))

theorem mulVec_change {B : Matrix (Fin n) (Fin n) K} {M : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, FinVal (B i j) (M i j)) {u v : Fin n → K} {d : K} {w : Fin n → ℝ}
    (hw : ∀ j, FinVal ((u j - v j)/d) (w j)) (i : Fin n) :
    FinVal ((B.mulVec u i - B.mulVec v i)/d) (M.mulVec w i) := by
  have heq : (B.mulVec u i - B.mulVec v i)/d =
      B.mulVec (fun j ↦ (u j - v j)/d) i := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ ↦ by ring)
  rw [heq]
  exact mulVec_val hB hw i

theorem half (hE : TarskiDC.ExpLaws e) (P : Equations n l)
    (hreg : (expJac g P a).det ≠ 0)
    (hexp : ∀ i, a (.inr i) = Real.exp (a (.inl (g i))))
    {B : Matrix (Fin n) (Fin n) K} (hB : ∀ i j, FinVal (B i j) ((expJac g P a)⁻¹ i j))
    {x y : Fin n → K} (hx : ∀ j, FinVal (x j) (a (.inl j)))
    (hy : ∀ j, FinVal (y j) (a (.inl j)))
    {d : K} (hd : 0 ≤ d) (hxy : ∀ j, |x j - y j| ≤ d) (i : Fin n) :
    |newtonMap e g P B x i - newtonMap e g P B y i| ≤ d/2 := by
  rcases hd.eq_or_lt with h|hd
  · subst d
    have he : x = y := funext fun j ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hxy j))
    simp [he]
  let J := expJac g P a
  let v := fun j ↦ stdPart ((x j - y j)/d)
  have hi : J⁻¹.mulVec (J.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hreg),
      Matrix.one_mulVec]
  have hs := mulVec_change hB (system_change hE P hexp hd hxy hx hy) i
  rw [hi] at hs
  have hfin := graph_change hE hd hxy (graph_val hE hexp hx) (graph_val hE hexp hy)
  have hv : FinVal ((x i - y i)/d) (v i) := ⟨hfin (.inl i),rfl⟩
  have hstep : FinVal ((newtonMap e g P B x i - newtonMap e g P B y i) / d) 0 := by
    simp only [newtonMap, Pi.sub_apply]
    rw [sub_sub_sub_comm (x i) _ (y i), sub_div]
    simpa only [sub_self] using hv.sub hs
  have hb := hstep.half_bound
  rw [abs_div, abs_of_pos hd, div_le_iff₀ hd] at hb
  linarith

theorem radius {u : Fin n → K} (hu : ∀ i, FinVal (u i) 0) :
    ∃ r : K, 0 ≤ r ∧ FinVal r 0 ∧ ∀ i, |u i| ≤ r/2 := by
  let s := ∑ i, |u i|
  have hs : 0 ≤ s := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hfs : FinVal s 0 := by
    simpa only [abs_zero, Finset.sum_const_zero] using
      FinVal.sum Finset.univ (fun i ↦ (hu i).absolute)
  refine ⟨s+s,add_nonneg hs hs,by simpa using hfs.add hfs,?_⟩
  intro i
  rw [add_self_div_two]
  exact Finset.single_le_sum (f := fun i ↦ |u i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

theorem fixed_implies_zero (e : K → K) (g : Fin l → Fin n) (P : Equations n l)
    {B : Matrix (Fin n) (Fin n) K} (hdet : B.det ≠ 0) {x : Fin n → K}
    (hx : newtonMap e g P B x = x) : system e g P x = 0 := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet))
  rw [Matrix.mulVec_zero]
  exact sub_eq_self.mp hx

end Newton

theorem newton (e : K → K) (g : Fin l → Fin n) (P : Equations n l) (a : Coordinates n l → ℝ)
    (hE : TarskiDC.ExpLaws e) (full : TarskiDC.FullResidue K) (hfix : NewtonFixedPoint e g P)
    (ha : ∀ k, aeval a (P k) = 0) (hreg : (expJac g P a).det ≠ 0)
    (hexp : ∀ i, a (.inr i) = Real.exp (a (.inl (g i)))) :
    ∃ z : Coordinates n l → K, (∀ i, z (.inr i) = e (z (.inl (g i)))) ∧
      stdPart ∘ z = a ∧ (∀ i, 0 ≤ mk (z i)) ∧ ∀ k, aeval z (P k) = 0 := by
  choose c hfc hsc using fun i : Fin n ↦ full (a (.inl i))
  have hc : ∀ j, FinVal (c j) (a (.inl j)) := fun j ↦ ⟨hfc j,hsc j⟩
  obtain ⟨B,hB,hdet⟩ := Newton.inverse_lift full (expJac g P a) hreg
  have hzero (k) : FinVal (system e g P c k) 0 := by
    have h := FinVal.eval (Newton.graph_val hE hexp hc) (P k)
    rw [ha] at h
    exact h
  have hu (i) : FinVal (B.mulVec (system e g P c) i) 0 := by
    simpa using Newton.mulVec_val hB (v := 0) hzero i
  obtain ⟨r,hr,hfr,hrb⟩ := Newton.radius hu
  have hbox (x) (hx : x ∈ cube c r) (i) : FinVal (x i) (a (.inl i)) := by
    simpa only [sub_add_cancel, zero_add] using (hfr.squeeze (hx i)).add (hc i)
  have hmap : ∀ x ∈ cube c r, newtonMap e g P B x ∈ cube c r := by
    intro x hx i
    have hstep := Newton.half hE P hreg hexp hB (hbox x hx) hc hr hx i
    have hcenter : |newtonMap e g P B c i - c i| ≤ r/2 := by
      simpa [newtonMap] using hrb i
    exact (abs_sub_le _ (newtonMap e g P B c i) _).trans (by linarith)
  obtain ⟨x,hx,hfixed⟩ := hfix B c r hr hmap (fun x hx y hy _ hd hxy ↦
    Newton.half hE P hreg hexp hB (hbox x hx) (hbox y hy) hd hxy)
  have hz := Newton.graph_val hE hexp (hbox x hx)
  have heq := Newton.fixed_implies_zero e g P hdet hfixed
  exact ⟨graph e g x, fun _ ↦ rfl, funext (fun i ↦ (hz i).2),
    fun i ↦ (hz i).1, fun i ↦ congrFun heq i⟩

end TarskiLift
end
end
