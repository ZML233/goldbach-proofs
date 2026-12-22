import Mathlib

noncomputable section
open MeasureTheory
namespace ConeRepresentation

variable {X : Type*} [TopologicalSpace X]

-- Use an extra real coordinate for the asserted value. The graph relations
-- impose both signs of a linear equality in the cone. Compact support
-- gives a majorant by positive rays and hence cofinality for Riesz extension.
abbrev Space (X : Type*) [TopologicalSpace X] := CompactlySupportedContinuousMap X ℝ
abbrev Pair (X : Type*) [TopologicalSpace X] := Space X × ℝ

def Ray (S : Set (Pair X)) (y : Pair X) :=
  ∀ w ∈ S, ∀ r : ℝ, 0 < r → w + r • y ∈ S

variable {S : Set (Pair X)} {x p q : Pair X}

lemma ray0 : Ray S 0 := by
  intro w hw r hr
  simpa using hw

lemma Ray.add (hp : Ray S p) (hq : Ray S q) : Ray S (p+q) := by
  intro w hw r hr
  rw [smul_add r p q, ← add_assoc]
  exact hq _ (hp _ hw r hr) r hr

lemma Ray.scale (hp : Ray S p) {r : ℝ} (hr : 0 ≤ r) : Ray S (r • p) := by
  obtain rfl|hr := hr.eq_or_lt
  · simpa using (ray0 (S := S))
  intro w hw t ht
  rw [smul_smul]
  exact hp _ hw _ (mul_pos ht hr)

lemma Ray.shift (hp : Ray S p) (hx : x ∈ S) : x+p ∈ S := by
  simpa using hp x hx 1 one_pos

lemma Ray.mem (hp : Ray S p) (h0 : (0 : Pair X) ∈ S) : p ∈ S := by
  simpa using hp.shift h0

lemma major (hc : ∀ z : X, ∃ p, Ray S p ∧ (∀ w, 0 ≤ p.1 w) ∧ 0 < p.1 z)
    (f : Space X) : ∃ p, Ray S p ∧ ∀ z, f z ≤ p.1 z := by
  let Good (K : Set X) := ∃ p, Ray S p ∧ (∀ w, 0 ≤ p.1 w) ∧ ∀ w ∈ K, f w ≤ p.1 w
  have ok : Good (tsupport f) := by
    apply IsCompact.induction_on (p := Good) f.hasCompactSupport
    · exact ⟨0,ray0,fun _ => le_rfl,fun _ h => h.elim⟩
    · rintro s t h ⟨p,hp,hp0,hpt⟩
      exact ⟨p,hp,hp0,fun w hw => hpt w (h hw)⟩
    · rintro s t ⟨p,hp,hp0,hps⟩ ⟨q,hq,hq0,hqt⟩
      refine ⟨p+q,hp.add hq,fun w => add_nonneg (hp0 w) (hq0 w),?_⟩
      intro w hw
      change f w ≤ p.1 w + q.1 w
      rcases hw with hw|hw
      · exact le_add_of_le_of_nonneg (hps w hw) (hq0 w)
      · exact le_add_of_nonneg_of_le (hp0 w) (hqt w hw)
    · intro z _
      obtain ⟨p,hp,hp0,hpz⟩ := hc z
      let r := (|f z|+1)/p.1 z
      have hr : 0 < r := by unfold r; positivity
      have hz : f z < (r • p).1 z := by
        change f z < r * p.1 z
        unfold r
        rw [div_mul_cancel₀ _ hpz.ne']
        linarith [le_abs_self (f z)]
      refine ⟨{w | f w < (r • p).1 w},
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt f.continuous (r • p).1.continuous).mem_nhds hz), r • p,
        hp.scale hr.le, fun w => mul_nonneg hr.le (hp0 w), fun w hw => le_of_lt hw⟩
  obtain ⟨p,hp,hp0,hpj⟩ := ok
  refine ⟨p,hp,fun w => ?_⟩
  by_cases hw : w ∈ tsupport f
  · exact hpj w hw
  rw [image_eq_zero_of_notMem_tsupport hw]
  exact hp0 w

lemma compare (h0 : (0 : Pair X) ∈ S) (hx : x ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, (a.1 : X → ℝ) ≤ (b.1 : X → ℝ) → a.2 ≤ b.2)
    {t : ℝ} (hp : Ray S p) (hq : Ray S q)
    (hle : ∀ w, 0 ≤ t*x.1 w + p.1 w - q.1 w) : 0 ≤ t*x.2 + p.2 - q.2 := by
  rcases lt_trichotomy 0 t with ht|rfl|ht
  · have h := hm _ ((hq.scale (inv_pos.mpr ht).le).mem h0)
        _ ((hp.scale (inv_pos.mpr ht).le).shift hx) (by
          intro w
          change t⁻¹ * q.1 w ≤ x.1 w + t⁻¹ * p.1 w
          apply (mul_le_mul_iff_right₀ ht).mp
          rw [mul_add, mul_inv_cancel_left₀ ht.ne', mul_inv_cancel_left₀ ht.ne']
          linarith [hle w])
    change t⁻¹ * q.2 ≤ x.2 + t⁻¹ * p.2 at h
    replace h := mul_le_mul_of_nonneg_left h ht.le
    rw [mul_add, mul_inv_cancel_left₀ ht.ne', mul_inv_cancel_left₀ ht.ne'] at h
    linarith
  · have h := hm _ (hq.mem h0) _ (hp.mem h0) (fun w => by
      change q.1 w ≤ p.1 w
      linarith [hle w])
    linarith
  · have hn := neg_pos.mpr ht
    have h := hm _ ((hq.scale (inv_pos.mpr hn).le).shift hx)
        _ ((hp.scale (inv_pos.mpr hn).le).mem h0) (by
          intro w
          change x.1 w + (-t)⁻¹ * q.1 w ≤ (-t)⁻¹ * p.1 w
          apply (mul_le_mul_iff_right₀ hn).mp
          rw [mul_add, mul_inv_cancel_left₀ hn.ne', mul_inv_cancel_left₀ hn.ne']
          linarith [hle w])
    change x.2 + (-t)⁻¹ * q.2 ≤ (-t)⁻¹ * p.2 at h
    replace h := mul_le_mul_of_nonneg_left h hn.le
    rw [mul_add, mul_inv_cancel_left₀ hn.ne', mul_inv_cancel_left₀ hn.ne'] at h
    linarith

def feasible (S : Set (Pair X)) (x w : Pair X) :=
  ∃ (t : ℝ) (p q : Pair X), Ray S p ∧ Ray S q ∧ w.2 = t*x.2 + p.2 - q.2 ∧
    ∀ z, 0 ≤ w.1 z + (t*x.1 z + p.1 z - q.1 z)

def cone (S : Set (Pair X)) (x : Pair X) : PointedCone ℝ (Pair X) := by
  refine ⟨⟨⟨{w | feasible S x w},?_⟩,?_⟩,?_⟩
  · rintro u v ⟨s,p,q,hp,hq,hu,hu'⟩ ⟨t,a,b,ha,hb,hv,hv'⟩
    refine ⟨s+t,p+a,q+b,hp.add ha,hq.add hb,?_,?_⟩
    · change u.2 + v.2 = (s+t)*x.2 + (p.2+a.2) - (q.2+b.2)
      rw [hu,hv]
      ring
    · intro z
      change 0 ≤ u.1 z + v.1 z + ((s+t)*x.1 z + (p.1 z + a.1 z) - (q.1 z + b.1 z))
      linarith [hu' z,hv' z]
  · exact ⟨0,0,0,ray0,ray0,by simp,fun z => by simp⟩
  · rintro ⟨r,hr⟩ u ⟨t,p,q,hp,hq,hu,hu'⟩
    refine ⟨r*t,r • p,r • q,hp.scale hr,hq.scale hr,?_,?_⟩
    · change r*u.2 = r*t*x.2 + r*p.2 - r*q.2
      rw [hu]
      ring
    · intro z
      change 0 ≤ r*u.1 z + (r*t*x.1 z + r*p.1 z - r*q.1 z)
      linarith [mul_nonneg hr (hu' z)]

lemma represent (h0 : (0 : Pair X) ∈ S) (hx : x ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, (a.1 : X → ℝ) ≤ (b.1 : X → ℝ) → a.2 ≤ b.2)
    (hc : ∀ z : X, ∃ p, Ray S p ∧ (∀ w, 0 ≤ p.1 w) ∧ 0 < p.1 z) :
    ∃ l : Space X →ₚ[ℝ] ℝ, l x.1 = x.2 ∧ ∀ p, Ray S p → l p.1 = p.2 := by
  let f := (LinearMap.snd ℝ (Space X) ℝ).toPMap (LinearMap.ker (LinearMap.fst ℝ (Space X) ℝ))
  have hnonneg (v : f.domain) (hv : v.val ∈ cone S x) : 0 ≤ f v := by
    have he : v.val.1 = 0 := v.property
    obtain ⟨t,p,q,hp,hq,ht,h⟩ := hv
    change 0 ≤ v.val.2
    rw [ht]
    apply compare h0 hx hm hp hq
    intro z
    specialize h z
    rwa [he, CompactlySupportedContinuousMap.zero_apply, zero_add] at h
  have hd (v : Pair X) : ∃ w : f.domain, w.val + v ∈ cone S x := by
    obtain ⟨p,hp,h⟩ := major hc (-v.1)
    refine ⟨⟨(0,p.2-v.2),show (0 : Space X) = 0 from rfl⟩,
      0,p,0,hp,ray0,?_,?_⟩
    · change p.2-v.2+v.2 = 0*x.2+p.2-0
      ring
    · intro z
      change 0 ≤ 0 + v.1 z + (0*x.1 z + p.1 z - 0)
      have hz : -v.1 z ≤ p.1 z := h z
      linarith
  obtain ⟨g,hg,hpos⟩ := riesz_extension (cone S x) f hnonneg hd
  have vert (r : ℝ) : g (0,r) = r := hg ⟨(0,r),show (0 : Space X) = 0 from rfl⟩
  let l := g.comp (LinearMap.inl ℝ (Space X) ℝ)
  have pos (u : Space X) (hu : 0 ≤ u) : 0 ≤ l u := by
    refine hpos (u,0) ⟨0,0,0,ray0,ray0,by simp,?_⟩
    intro z
    change 0 ≤ u z + (0*x.1 z + 0 - 0)
    simpa using (show 0 ≤ u z from hu z)
  have val (u : Space X) (r : ℝ) (hv : (u,-r) ∈ cone S x) (hw : (-u,r) ∈ cone S x) :
      l u = r := by
    have hg' (w : Space X) (s : ℝ) : g (w,s) = l w + s := by
      change g (w,s) = g (w,0) + s
      rw [← vert s, ← map_add]
      simp [vert]
    have ha := hpos _ hv
    have hb := hpos _ hw
    rw [hg'] at ha
    rw [hg',map_neg] at hb
    linarith
  refine ⟨PositiveLinearMap.mk₀ l pos,val _ _ ?_ ?_,fun p hp => val _ _ ?_ ?_⟩
  · exact ⟨-1,0,0,ray0,ray0,by simp,fun z => by simp⟩
  · exact ⟨1,0,0,ray0,ray0,by simp,fun z => by simp⟩
  · exact ⟨0,0,p,ray0,hp,by simp,fun z => by simp⟩
  · exact ⟨0,p,0,hp,ray0,by simp,fun z => by simp⟩

end ConeRepresentation
end

open MeasureTheory
theorem Conjectures.Bsd.ClosureLinearizeRepresenting : (by classical exact ∀ (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] (S : Set ((CompactlySupportedContinuousMap X ℝ) × ℝ)) (x : (CompactlySupportedContinuousMap X ℝ) × ℝ), (0 : (CompactlySupportedContinuousMap X ℝ) × ℝ) ∈ S → x ∈ S → (∀ (a : (CompactlySupportedContinuousMap X ℝ) × ℝ), a ∈ S → ∀ (b : (CompactlySupportedContinuousMap X ℝ) × ℝ), b ∈ S → (a.1 : X → ℝ) ≤ (b.1 : X → ℝ) → a.2 ≤ b.2) → (∀ z : X, ∃ y : (CompactlySupportedContinuousMap X ℝ) × ℝ, (∀ (w : (CompactlySupportedContinuousMap X ℝ) × ℝ), w ∈ S → ∀ r : ℝ, 0 < r → w + r • y ∈ S) ∧ (∀ w : X, 0 ≤ y.1 w) ∧ 0 < y.1 z) → ∃ μ : MeasureTheory.Measure X, MeasureTheory.IsLocallyFiniteMeasure μ ∧ (∫ z : X, x.1 z ∂μ) = x.2 ∧ ∀ (y : (CompactlySupportedContinuousMap X ℝ) × ℝ), (∀ (w : (CompactlySupportedContinuousMap X ℝ) × ℝ), w ∈ S → ∀ r : ℝ, 0 < r → w + r • y ∈ S) → (∫ z : X, y.1 z ∂μ) = y.2) := by
  intro X _ _ _ _ _ S x h0 hx hm hc
  obtain ⟨l,hl,hl'⟩ := ConeRepresentation.represent h0 hx hm hc
  refine ⟨RealRMK.rieszMeasure l,inferInstance,?_,?_⟩
  · exact (RealRMK.integral_rieszMeasure l x.1).trans hl
  · intro y hy
    exact (RealRMK.integral_rieszMeasure l y.1).trans (hl' y hy)
