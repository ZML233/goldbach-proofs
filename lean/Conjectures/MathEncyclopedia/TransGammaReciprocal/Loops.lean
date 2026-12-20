import Conjectures.MathEncyclopedia.TransGammaReciprocal.Forms

-- SPDX-License-Identifier: Apache-2.0
/-!
# Complementary periods on one curve

For a loop γ let I(a,b) be the integral of the beta differential.
The normalized integrals I(a,b)/B(a/n,b/n) and I(n-a,n-b)/B(1-a/n,1-b/n)
are conjugates. In fact, after conjugating one side, their difference
has a single-valued primitive obtained by gluing the chart primitives.
-/

noncomputable section
namespace GammaReciprocal
open Complex Set Filter Topology
open OAI.NumberTheory.Transcendence Analytic Curves
open scoped ComplexConjugate

variable {n a b : ℕ} {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra k ℂ]

lemma conj_power {u : ℂ} (hn : 0 < n) (hu : u^n = 1) (ha : a ≤ n) :
    conj (u ^ a) = u ^ (n-a) := by
  have h := norm_eq_one_of_pow_eq_one hu hn.ne'
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  apply mul_left_cancel₀ (pow_ne_zero a hu0)
  rw [mul_conj', norm_pow, h, one_pow, ofReal_one, one_pow, ← pow_add, Nat.add_sub_of_le ha, hu]

def factor (z : ℂ) (a b : ℕ) : ℂ := (z^a-1)*(1-z^b)

lemma conj_factor {z : ℂ} (hn : 0 < n) (hz : z^n = 1) (ha : a ≤ n) (hb : b ≤ n) :
    conj (factor z a b) = factor z (n-a) (n-b) := by
  rw [factor, factor, map_mul, map_sub, map_sub, map_one, conj_power hn hz ha, conj_power hn hz hb]

namespace Model
variable (m : Model n k A)

lemma transition (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    {p : Points k A} {u v : ℂ} (hx : p ∈ m.patch v) (hy : p ∈ m.swap.patch u) :
    m.first a b p + m.swap.first b a p = u^a * v^b * beta n a b := by
  have hs : p m.x ^ n ∈ strip := ⟨(m.swap.region_iff p).mp hy.1, hx.1⟩
  have hu : u ^ n = 1 := hy.2 ▸ m.swap.tag_pow hn p
  have hv : v ^ n = 1 := hx.2 ▸ m.tag_pow hn p
  have ex : u * root n (p m.x ^ n) = p m.x := by rw [← hy.2]; exact m.swap.tag_mul hn p
  have ey : v * root n (p m.y ^ n) = p m.y := by rw [← hx.2]; exact m.tag_mul hn p
  have dx : prim n a b (p m.x) = u^a * seg n a b (p m.x ^ n) := by
    have h : root n (p m.x ^ n) ∈ region n := by
      rw [region, mem_ofPred_eq, root_pow hn]; exact hx.1
    exact (congrArg (prim n a b) ex.symm).trans (prim_rotate hn ha b hu h)
  have dy : prim n b a (p m.y) = v^b * seg n b a (p m.y ^ n) := by
    have h : root n (p m.y ^ n) ∈ region n := by
      rw [region, mem_ofPred_eq, root_pow hn]; exact hy.1
    exact (congrArg (prim n b a) ey.symm).trans (prim_rotate hn hb a hv h)
  rw [first, first, hx.2, hy.2]
  change v^b * prim n a b (p m.x) + u^a * prim n b a (p m.y) = _
  rw [dx, dy, ← seg_sum hn ha hb hs, m.sub]
  ring

private def chartA (a b : ℕ) (p : Points k A) : ℂ :=
  conj (m.first a b p / beta n a b) -
    m.first (n-a) (n-b) p / beta n (n-a) (n-b)

private def chartB (a b : ℕ) (p : Points k A) : ℂ :=
  -(conj (m.swap.first b a p / beta n a b) -
    m.swap.first (n-b) (n-a) p / beta n (n-a) (n-b))

private theorem overlap (ha : 0 < a) (han : a < n) (hb : 0 < b) (hbn : b < n)
    {p : Points k A} {u v : ℂ} (hx : p ∈ m.patch v) (hy : p ∈ m.swap.patch u) :
    m.chartA a b p = m.chartB a b p := by
  have hn := ha.trans han
  have ha' := Nat.sub_pos_of_lt han
  have hb' := Nat.sub_pos_of_lt hbn
  have hu : u ^ n = 1 := hy.2 ▸ m.swap.tag_pow hn p
  have hv : v ^ n = 1 := hx.2 ▸ m.tag_pow hn p
  have h : conj ((m.first a b p + m.swap.first b a p) / beta n a b) =
      (m.first (n-a) (n-b) p + m.swap.first (n-b) (n-a) p) / beta n (n-a) (n-b) := by
    rw [m.transition hn ha hb hx hy, m.transition hn ha' hb' hx hy,
      mul_div_cancel_right₀ _ (beta_ne hn ha hb), mul_div_cancel_right₀ _ (beta_ne hn ha' hb'),
      map_mul, conj_power hn hu han.le, conj_power hn hv hbn.le]
  rw [add_div, add_div, map_add] at h
  unfold chartA chartB
  linear_combination h

variable [IsAnalyticCurve (Points k A)]

theorem complementary (ha : 0 < a) (han : a < n) (hb : 0 < b) (hbn : b < n)
    {p : Points k A} (γ : πpath p p) :
    conj (regularWord γ [m.form a b] / beta n a b) =
      regularWord γ [m.form (n-a) (n-b)] / beta n (n-a) (n-b) := by
  classical
  have hn := ha.trans han
  let H (x : Points k A) := if x m.x ∈ region n then m.chartA a b x else m.chartB a b x
  have hA {x : Points k A} {v : ℂ} (hx : x ∈ m.patch v) : H x = m.chartA a b x :=
    ite_eq_left hx.1
  have hB {x : Points k A} {u : ℂ} (hx : x ∈ m.swap.patch u) : H x = m.chartB a b x := by
    dsimp [H]
    split
    next h => exact m.overlap ha han hb hbn (v := m.tag x) ⟨h,rfl⟩ hx
    rfl
  let P : ∀ {x y : Points k A}, πpath x y → Prop := fun {x y} δ =>
    conj (regularWord δ [m.form a b] / beta n a b) -
      regularWord δ [m.form (n-a) (n-b)] / beta n (n-a) (n-b) = H y - H x
  have small (x : Points k A) : ∃ U ∈ 𝓝 x, ∀ ⦃y z : Points k A⦄ (δ : Path y z),
      (∀ t, δ t ∈ U) → P (.mk δ) := by
    rcases m.cover x with h|h
    · refine ⟨_,(m.patch_open hn _).mem_nhds h,?_⟩
      intro y z δ hδ
      have hy : y ∈ m.patch (m.tag x) := by simpa using hδ 0
      have hz : z ∈ m.patch (m.tag x) := by simpa using hδ 1
      unfold P
      rw [hA hy, hA hz, m.on_patch hn ha b δ hδ, m.on_patch hn (Nat.sub_pos_of_lt han) _ δ hδ,
        sub_div, sub_div, map_sub]
      unfold chartA
      ring
    refine ⟨_,(m.swap.patch_open hn _).mem_nhds h,?_⟩
    intro y z δ hδ
    have hy : y ∈ m.swap.patch (m.swap.tag x) := by simpa using hδ 0
    have hz : z ∈ m.swap.patch (m.swap.tag x) := by simpa using hδ 1
    unfold P
    rw [hB hy, hB hz, m.on_other hn a hb δ hδ, m.on_other hn _ (Nat.sub_pos_of_lt hbn) δ hδ,
      neg_div, neg_div, sub_div, sub_div, map_neg, map_sub]
    unfold chartB
    ring
  have trans : ∀ ⦃x y z : Points k A⦄ (δ : πpath x y) (η : πpath y z),
      P δ → P η → P (δ.trans η) := by
    intro x y z δ η hδ hη
    unfold P at *
    rw [regularWord.single_trans, regularWord.single_trans, add_div, add_div, map_add]
    linear_combination hδ + hη
  have h := path_class_induction (P := P) small trans γ
  unfold P at h
  rw [sub_self] at h
  exact sub_eq_zero.mp h

end Model
end GammaReciprocal
