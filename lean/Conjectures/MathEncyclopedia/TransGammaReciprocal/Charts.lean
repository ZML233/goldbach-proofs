import Conjectures.MathEncyclopedia.TransGammaReciprocal.Curve

-- SPDX-License-Identifier: Apache-2.0
/-!
# Sheets above the two regions

In a chart the free coordinate ranges over a punctured star-shaped open set.
The other coordinate is the chosen root multiplied by a locally constant tag.
-/

noncomputable section
namespace GammaReciprocal
open Complex Set Filter Topology
open OAI.NumberTheory.Transcendence Curves

variable {n : ℕ}

def punct (n : ℕ) := {x : ℂ | x ∈ region n ∧ x ≠ 0}

private theorem to_circle {x : ℂ} (hx : x ∈ punct n) {r : ℝ}
    (hr : 0 < r) (hrx : r ≤ ‖x‖) :
    ∃ y ∈ Metric.sphere (0:ℂ) r, JoinedIn (punct n) x y := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
  have hq := div_pos hr hp
  have hu := (div_le_one hp).mpr hrx
  refine ⟨(r/‖x‖) • x, ?_, JoinedIn.ofLine
    (f := fun t => (1-t+t*(r/‖x‖)) • x) (by fun_prop) (by simp) (by simp) ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hq,
      div_mul_cancel₀ _ hp.ne']
  rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
  have hlo : 0 < 1-t+t*(r/‖x‖) := by
    rcases ht.eq_or_lt with rfl|h
    · simp
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht') (mul_pos h hq)
  have hhi : 1-t+t*(r/‖x‖) ≤ 1 := by linarith [mul_le_of_le_one_right ht hu]
  exact ⟨(starConvex_zero_iff.mp (region_star n)) hx.1 hlo.le hhi,
    smul_ne_zero hlo.ne' hx.2⟩

theorem join_punct (hn : 0 < n) {x y : ℂ} (hx : x ∈ punct n) (hy : y ∈ punct n) :
    JoinedIn (punct n) x y := by
  let r := min (min ‖x‖ ‖y‖) (1/2)
  have hr : 0 < r :=
    lt_min (lt_min (norm_pos_iff.mpr hx.2) (norm_pos_iff.mpr hy.2)) (by norm_num)
  obtain ⟨u,hu,hxu⟩ := to_circle hx hr ((min_le_left ..).trans (min_le_left ..))
  obtain ⟨v,hv,hyv⟩ := to_circle hy hr ((min_le_left ..).trans (min_le_right ..))
  have hdim : 1 < Module.rank ℝ ℂ := by rw [rank_real_complex]; norm_num
  refine (hxu.trans (((isPathConnected_sphere hdim 0 hr.le).joinedIn u hu v hv).mono
    ?_)).trans hyv.symm
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right] at hz
  have hr1 : r < 1 := (min_le_right ..).trans_lt (by norm_num)
  refine ⟨(re_le_norm (z^n)).trans_lt ?_, norm_pos_iff.mp (hz.symm ▸ hr)⟩
  rw [norm_pow, hz]
  exact pow_lt_one₀ hr.le hr1 hn.ne'

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra k ℂ]

namespace Model
variable (m : Model n k A)

def tag (p : Points k A) := p m.y / root n (p m.y ^ n)

lemma tag_pow (hn : 0 < n) (p : Points k A) : m.tag p ^ n = 1 := by
  rw [tag, div_pow, root_pow hn, div_self (pow_ne_zero n (m.ny p))]

lemma tag_mul (hn : 0 < n) (p : Points k A) :
    m.tag p * root n (p m.y ^ n) = p m.y :=
  div_mul_cancel₀ _ (root_ne hn (pow_ne_zero n (m.ny p)))

def patch (u : ℂ) := {p : Points k A | p m.x ∈ region n ∧ m.tag p = u}

lemma region_iff (p : Points k A) : p m.x ∈ region n ↔ 0 < (p m.y ^ n).re := by
  rw [← m.sub, sub_re, one_re, sub_pos]
  rfl

lemma tag_cont (hn : 0 < n) {p : Points k A} (hp : p m.x ∈ region n) :
    ContinuousAt m.tag p := by
  have h : ContinuousAt (fun q : Points k A => q m.y) p :=
    (Sol.continuous_apply _).continuousAt
  exact h.div ((root_cont hn ((m.region_iff p).mp hp).le).comp (f := fun q : Points k A => q m.y ^ n) (h.fun_pow n))
    (root_ne hn (pow_ne_zero n (m.ny p)))

lemma patch_open (hn : 0 < n) (u : ℂ) : IsOpen (m.patch u) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨hp,rfl⟩
  let s : Set ℂ := ↑(Polynomial.nthRootsFinset n (1:ℂ))
  have hs (q : Points k A) : m.tag q ∈ s :=
    (Polynomial.mem_nthRootsFinset hn 1).mpr (m.tag_pow hn q)
  have ht : Tendsto m.tag (𝓝 p) (𝓝[s] (m.tag p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨m.tag_cont hn hp, .of_forall hs⟩
  rw [(Finset.finite_toSet _).isDiscrete.nhdsWithin _ (hs p)] at ht
  have h : ∀ᶠ q in 𝓝 p, q m.x ∈ region n :=
    (Sol.continuous_apply m.x).continuousAt.eventually ((region_open n).eventually_mem hp)
  exact h.and (tendsto_pure.mp ht)

lemma cover (p : Points k A) :
    p ∈ m.patch (m.tag p) ∨ p ∈ m.swap.patch (m.swap.tag p) := by
  by_cases h : p m.x ∈ region n
  · exact .inl ⟨h,rfl⟩
  right
  refine ⟨(m.swap.region_iff p).mpr ?_,rfl⟩
  exact lt_of_lt_of_le zero_lt_one (not_lt.mp h)

lemma join_patch (hn : 0 < n) {p q : Points k A} {u : ℂ}
    (hp : p ∈ m.patch u) (hq : q ∈ m.patch u) : JoinedIn (m.patch u) p q := by
  have hu : u ^ n = 1 := hp.2 ▸ m.tag_pow hn p
  have hu0 : u ≠ 0 := fun h => by rw [h, zero_pow hn.ne'] at hu; exact zero_ne_one hu
  obtain ⟨γ,hγ⟩ := join_punct hn (x := p m.x) (y := q m.x) ⟨hp.1,m.nx _⟩ ⟨hq.1,m.nx _⟩
  let Y := fun z => u * root n (1-z^n)
  have lift (t : unitInterval) :
      ∃ h : Points k A, h m.x = γ t ∧ h m.y = Y (γ t) := by
    apply m.lift _ _ _ (hγ t).2 (mul_ne_zero hu0 (root_ne hn (region_nz (hγ t).1)))
    rw [mul_pow, hu, one_mul, root_pow hn]
    ring
  choose f hx hy using lift
  have hc : Continuous f := by
    apply m.cont
    · exact γ.continuous.congr (fun t => (hx t).symm)
    apply continuous_iff_continuousAt.mpr
    intro t
    simp_rw [hy]
    have hl : ContinuousAt (fun s => 1 - γ s ^ n) t := by fun_prop
    exact continuousAt_const.mul ((root_cont hn (region_pos (hγ t).1).le).comp
      (f := fun s => 1 - γ s ^ n) hl)
  have val {z : Points k A} (hz : z ∈ m.patch u) : Y (z m.x) = z m.y := by
    unfold Y
    rw [m.sub, ← hz.2, tag_mul _ hn]
  have h0 : f 0 = p := m.ext ((hx 0).trans γ.source) ((hy 0).trans (by rw [γ.source, val hp]))
  have h1 : f 1 = q := m.ext ((hx 1).trans γ.target) ((hy 1).trans (by rw [γ.target, val hq]))
  refine ⟨⟨⟨f,hc⟩,h0,h1⟩,fun t => ?_⟩
  change f t ∈ m.patch u
  constructor
  · rw [hx]; exact (hγ t).1
  · rw [tag, ← m.sub, hx, hy]
    unfold Y
    rw [mul_div_cancel_right₀ _ (root_ne hn (region_nz (hγ t).1))]


lemma corner (hn : 0 < n) {u v : ℂ} (hu : u^n = 1) (hv : v^n = 1) :
    ∃ p : Points k A, p ∈ m.patch v ∧ p ∈ m.swap.patch u := by
  let t := root n (1/2)
  have ht : t^n = 1/2 := root_pow hn _
  have htn := root_ne hn (by norm_num : (1:ℂ)/2 ≠ 0)
  have aux (z : ℂ) (hz : z^n = 1) : (z*t)^n = 1/2 := by rw [mul_pow, hz, one_mul, ht]
  have aux' (z : ℂ) (hz : z^n = 1) : z*t ≠ 0 :=
    fun h => by have e := aux z hz; rw [h, zero_pow hn.ne'] at e; norm_num at e
  obtain ⟨p,hx,hy⟩ := m.lift (algebraMap k ℂ) _ _ (aux' _ hu) (aux' _ hv)
    (by rw [aux _ hu, aux _ hv]; norm_num)
  have hx' : p m.x ^ n = 1/2 := by rw [hx, aux _ hu]
  have hy' : p m.y ^ n = 1/2 := by rw [hy, aux _ hv]
  refine ⟨p,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · change (p m.x ^ n).re < 1
    rw [hx']; norm_num
  · rw [tag, hy', hy]; exact mul_div_cancel_right₀ _ htn
  · change (p m.y ^ n).re < 1
    rw [hy']; norm_num
  · change p m.x / root n (p m.x ^ n) = u
    rw [hx', hx]; exact mul_div_cancel_right₀ _ htn

include m in
lemma connected (hn : 0 < n) : ConnectedSpace (Points k A) := by
  obtain ⟨o,ho,ho'⟩ := m.corner hn (one_pow _) (one_pow _)
  have joins (p : Points k A) : Joined p o := by
    rcases m.cover p with hp|hp
    · obtain ⟨q,hq,hq'⟩ := m.corner hn (one_pow _) (m.tag_pow hn p)
      exact (m.join_patch hn hp hq).joined.trans (m.swap.join_patch hn hq' ho').joined
    obtain ⟨q,hq,hq'⟩ := m.corner hn (m.swap.tag_pow hn p) (one_pow _)
    exact (m.swap.join_patch hn hp hq').joined.trans (m.join_patch hn hq ho).joined
  have : PathConnectedSpace (Points k A) := ⟨⟨o⟩, fun p q => (joins p).trans (joins q).symm⟩
  infer_instance

end Model
end GammaReciprocal
