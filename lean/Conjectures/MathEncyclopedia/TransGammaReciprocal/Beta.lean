import Conjectures.MathEncyclopedia.TransGammaReciprocal.Primitive

-- SPDX-License-Identifier: Apache-2.0
/-!
# The transition constant

On the overlap of the two charts, the sum of the two primitives on
principal branches is constant. Its value is Euler's beta integral.
-/

noncomputable section
namespace GammaReciprocal
open Complex Set Filter Topology

variable {n a b : ℕ}

def beta (n a b : ℕ) : ℂ := betaIntegral ((a:ℂ)/n) ((b:ℂ)/n)

lemma beta_ne (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) : beta n a b ≠ 0 := by
  have h := mul_ne_zero (Gamma_ne_zero_of_re_pos (frac_pos hn ha))
    (Gamma_ne_zero_of_re_pos (frac_pos hn hb))
  rw [Gamma_mul_Gamma_eq_betaIntegral (frac_pos hn ha) (frac_pos hn hb)] at h
  exact right_ne_zero_of_mul h

def weight (n a b : ℕ) (z : ℂ) : ℂ := z ^ ((a:ℂ)/n-1) * (1-z) ^ ((b:ℂ)/n-1)

def seg (n a b : ℕ) (z : ℂ) := prim n a b (root n z)

def strip : Set ℂ := {z | 0 < z.re ∧ z.re < 1}

lemma strip_open : IsOpen strip :=
  isOpen_Ioo.preimage continuous_re

lemma strip_conn : IsPreconnected strip :=
  ((convex_halfSpace_gt reLm.isLinear 0).inter (convex_halfSpace_lt reLm.isLinear 1)).isPreconnected

lemma strip_flip {z : ℂ} (hz : z ∈ strip) : 1-z ∈ strip := by
  rw [strip, mem_ofPred_eq, sub_re, one_re]
  exact ⟨sub_pos.mpr hz.2, sub_lt_self _ hz.1⟩

lemma strip_real {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : (x:ℂ) ∈ strip := hx

lemma pow_div (n a : ℕ) {z : ℂ} (hz : z ≠ 0) :
    z ^ ((a:ℂ)/n-1) = root n z ^ a / z := by
  rw [cpow_sub _ _ hz, cpow_one, root, ← cpow_nat_mul, mul_one_div]

lemma seg_deriv (hn : 0 < n) (ha : 0 < a) (b : ℕ) {z : ℂ} (hz : z ∈ strip) :
    HasDerivAt (seg n a b) (weight n a b z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (.inl hz.1)
  have hz1 : 1-z ≠ 0 := slitPlane_ne_zero (.inl (strip_flip hz).1)
  have hr : root n z ∈ region n := by
    rw [region, mem_ofPred_eq, root_pow hn]; exact hz.2
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd := (prim_deriv hn a b hr).comp z (root_deriv hz.1 n)
  change HasDerivAt (prim n a b ∘ root n) _ _
  convert hd using 1
  rw [diff, root_pow hn, weight, pow_div _ _ hz0, pow_div _ _ hz1,
    show root n z ^ a = root n z ^ (a-1) * root n z by rw [← pow_succ, Nat.sub_add_cancel ha]]
  field_simp

lemma seg_const (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    {z w : ℂ} (hz : z ∈ strip) (hw : w ∈ strip) :
    seg n a b z + seg n b a (1-z) = seg n a b w + seg n b a (1-w) := by
  let f := fun x => seg n a b x + seg n b a (1-x)
  have hd (x : ℂ) (hx : x ∈ strip) : HasDerivAt f 0 x := by
    have h := (seg_deriv hn ha b hx).add
      ((seg_deriv hn hb a (strip_flip hx)).comp x ((hasDerivAt_id' x).const_sub 1))
    change HasDerivAt (fun z => seg n a b z + (seg n b a ∘ (fun z => 1-z)) z) 0 x
    convert h using 1
    simp only [weight, sub_sub_cancel]
    ring
  exact strip_open.is_const_of_deriv_eq_zero strip_conn
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hz hw

lemma seg_at_zero (hn : 0 < n) (a b : ℕ) : Tendsto (seg n a b) (𝓝 0) (𝓝 0) := by
  have h := (root_cont hn (z := 0) le_rfl).tendsto
  rw [root_zero hn] at h
  have g := (prim_deriv hn a b (region_zero hn)).continuousAt.tendsto
  rw [prim_zero hn] at g
  exact g.comp h

lemma seg_sum (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : z ∈ strip) :
    seg n a b z + seg n b a (1-z) = beta n a b := by
  let c := seg n a b z + seg n b a (1-z)
  let f := fun x : ℝ => seg n a b x
  have hf (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt f (weight n a b x) x := by
    simpa only [f, Function.comp_def, ofRealCLM_apply, mul_one, ofReal_one] using
      (seg_deriv hn ha b (strip_real hx)).comp_ofReal
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 0) :=
    (seg_at_zero hn a b).comp (by simpa using
      (continuous_ofReal.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto)
  have h1 : Tendsto f (𝓝[<] 1) (𝓝 c) := by
    have ht : Tendsto (fun t : ℝ => 1 - (t:ℂ)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Pi.sub_def] using ((continuous_const (y := (1:ℂ))).sub continuous_ofReal).continuousWithinAt
        (s := Iio 1) (x := 1) |>.tendsto
    have h := tendsto_const_nhds (x := c) |>.sub ((seg_at_zero hn b a).comp ht)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht'
    exact sub_eq_of_eq_add (seg_const hn ha hb hz (strip_real ht'))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    zero_lt_one hf (betaIntegral_convergent (frac_pos hn ha) (frac_pos hn hb)) h0 h1
  rw [sub_zero] at h
  exact h.symm

end GammaReciprocal
