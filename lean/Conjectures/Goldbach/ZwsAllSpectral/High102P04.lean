import Conjectures.Goldbach.ZwsAllSpectral.High102P03

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace ChenTent
namespace TAux
section
open Real Finset Filter
def hTerm (k j : ℕ) : ℝ :=
  let u := 2*(j:ℝ)+(k:ℝ)/2
  (exp (-u*a)-1+u*a)/(a*u^2)
def hFee (_ : ℕ) : ℝ := -0.7
private lemma trap {x : ℝ} (hx : 0 < x) :
    log (x+1) - log x ≤ 1/(2*x) + 1/(2*(x+1)) := by
  have hp : 0 < x+1 := by linarith
  have h := Real.self_le_sinh_iff.mpr (sub_nonneg.mpr (log_le_log hx
    (by linarith only [hx] : x ≤ x+1)))
  rw [Real.sinh_eq,exp_neg,exp_sub,exp_log hp,exp_log hx] at h
  apply h.trans_eq
  field_simp
  ring
def feeTail (x : ℝ) : ℝ := log x - 1/(2*x) + 1/(2*a*(x-1/2))
lemma feeTail_ge {x : ℝ} (hx : 1 ≤ x) : log x ≤ feeTail x := by
  have hv : 0 < x-1/2 := by linarith
  have ha := a_pos
  have h : 1/(2*x) ≤ 1/(2*a*(x-1/2)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right a_lt.le hv.le]
  unfold feeTail
  linarith only [h]
set_option maxHeartbeats 5000000 in
lemma feeTail_succ {x : ℝ} (hx : 1 ≤ x) :
    feeTail (x+1)-feeTail x ≤ 1/x - 1/(2*a*x^2) := by
  have h : 0 < x := by linarith only [hx]
  have hm : 0 < x-1/2 := by linarith only [hx]
  have ha := a_pos
  have hm' : 0 < 2*x-1 := by linarith only [hx]
  have hh : 1/(2*a*x^2) ≤ 1/(2*a*(x-1/2)) - 1/(2*a*(x+1-1/2)) := by
    rw [show x+1-1/2 = x+1/2 by ring,
      show 1/(2*a*(x-1/2)) - 1/(2*a*(x+1/2)) = 1/(2*a*((x-1/2)*(x+1/2))) by
        field_simp [hm'.ne']; ring]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
  have ht : 1/x = 1/(2*x) + 1/(2*x) := by ring
  unfold feeTail
  linarith only [trap h,hh,ht]
lemma fee_step (k n : ℕ) (hn : 1 ≤ n) :
    feeTail ((↑(n+1):ℝ)+k/4) - feeTail ((n:ℝ)+k/4) ≤ 2*hTerm k n := by
  have ha := a_pos
  have hx : 1 ≤ (n:ℝ)+k/4 := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h,Nat.cast_nonneg (α:=ℝ) k]
  rw [Nat.cast_add,Nat.cast_one,add_right_comm (n:ℝ)]
  apply (feeTail_succ hx).trans
  unfold hTerm
  dsimp only
  rw [show 2*(n:ℝ)+(k:ℝ)/2 = 2*((n:ℝ)+k/4) by ring]
  generalize (n:ℝ)+k/4 = u at *
  have hu : 0 < u := by linarith
  field_simp
  linarith only [exp_pos (-(u*2*a))]
set_option maxHeartbeats 5000000 in
theorem harmonic_of (k : ℕ) (h : feeTail (1+(k:ℝ)/4) - log π + hFee k ≤
    2 * ∑ j ∈ range 1, hTerm k j) :
    ∀ᶠ n : ℕ in atTop, log ((n:ℝ)/π) + hFee k ≤ 2 * ∑ j ∈ range n, hTerm k j := by
  have hh (n : ℕ) (hn : 1 ≤ n) :
      feeTail ((n:ℝ)+k/4) - log π + hFee k ≤ 2 * ∑ j ∈ range n, hTerm k j := by
    induction n, hn using Nat.le_induction with
    | base => simpa using h
    | succ n hn ih =>
      rw [sum_range_succ]
      linarith only [fee_step k n hn,ih]
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp' : 0 < (n:ℝ) := by linarith only [hp]
  have he : (n:ℝ) ≤ (n:ℝ)+k/4 := le_add_of_nonneg_right (by positivity)
  have hl := (log_le_log hp' he).trans (feeTail_ge (by linarith only [hp,he]))
  rw [log_div hp'.ne' pi_pos.ne']
  linarith only [hl,hh n hn]
set_option maxHeartbeats 5000000 in
lemma harmonic (k : ℕ) (hk : k=1 ∨ k=3 ∨ k=5) :
    ∀ᶠ n : ℕ in atTop, log ((n:ℝ)/π) + hFee k ≤ 2 * ∑ j ∈ range n, hTerm k j := by
  apply harmonic_of
  have h₀ : 0 ≤ hTerm k 0 := by
    have ha := a_pos
    let u := 2*((0:ℕ):ℝ)+(k:ℝ)/2
    exact div_nonneg (by linarith only [Real.add_one_le_exp (-u*a)] :
      0 ≤ exp (-u*a)-1+u*a) (by positivity)
  apply le_trans _ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (show 0 ≤ ∑ j ∈ range 1, hTerm k j by
    simpa only [sum_range_one] using h₀))
  let x := 1+(k:ℝ)/4
  have hx : 1 ≤ x := by unfold x; linarith only [Nat.cast_nonneg (α:=ℝ) k]
  have hp : 0 < x := by linarith only [hx]
  have hl : log x - log π ≤ x/3-1 := by
    rw [←Real.log_div hp.ne' Real.pi_pos.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_sub
      (div_le_div_of_nonneg_left hp.le (by norm_num) Real.pi_gt_three.le) le_rfl)
  have hu : 1/(2*a*(x-1/2)) ≤ 1/(2*0.4*(x-1/2)) :=
    one_div_le_one_div_of_le (by have := sub_pos.mpr (show 1/2 < x by linarith); positivity)
      (mul_le_mul_of_nonneg_right (by linarith only [a_bounds.1]) (by linarith only [hx]))
  have he : x/3-1 - 1/(2*x) + 1/(2*0.4*(x-1/2)) - 0.7 ≤ 0 := by
    rcases hk with rfl|rfl|rfl <;> norm_num [x]
  change log x - 1/(2*x) + 1/(2*a*(x-1/2)) - log π + (-0.7) ≤ 0
  linarith only [hl,hu,he]
end
section
open Real Filter Finset
open scoped Topology
variable {q : ℕ} {k : ℕ}
def index (χ : DirichletCharacter ℂ q) : ℕ := by
  classical
  exact if q = 1 then 5 else if χ.Even then 1 else 3
lemma index_cases (χ : DirichletCharacter ℂ q) :
    index χ = 1 ∨ index χ = 3 ∨ index χ = 5 := by
  classical
  unfold index
  split_ifs <;> simp
lemma index_pos (χ : DirichletCharacter ℂ q) : 0 < index χ := by
  rcases index_cases χ with h|h|h <;> omega
lemma zero_index (χ : DirichletCharacter ℂ q) (j : ℕ) :
    GoldbachR581.dirichletTrivialZero χ j - 1/2 =
      Complex.ofReal (-(2*(j:ℝ)+(index χ:ℝ)/2)) := by
  classical
  unfold GoldbachR581.dirichletTrivialZero index
  split_ifs <;> push_cast <;> ring
lemma side_hTerm (hk : 0 < k) (j : ℕ) :
    side (Complex.ofReal (-(2*(j:ℝ)+(k:ℝ)/2))) = Complex.ofReal (hTerm k j) := by
  rw [side_real (by exact neg_ne_zero.mpr (by positivity)), hTerm]
  simp only [neg_sq,neg_mul,sub_neg_eq_add]
lemma triv_exact (χ : DirichletCharacter ℂ q) (n j : ℕ) :
    (triv χ (2*n) j).re = hTerm (index χ) j - hTerm (index χ) (n+j) := by
  rw [triv,onLine,zero_index,diff,side_hTerm (index_pos χ),
    show Complex.ofReal (-(2*(j:ℝ)+(index χ:ℝ)/2)) - Complex.ofReal (2*n) =
      Complex.ofReal (-(2*((n+j:ℕ):ℝ)+(index χ:ℝ)/2)) by push_cast; ring,
    side_hTerm (index_pos χ)]
  simp
set_option maxHeartbeats 5000000 in
lemma hTerm_limit (hk : 0 < k) : Tendsto (hTerm k) atTop (𝓝 0) := by
  have ha := a_pos
  have ht : Tendsto (fun j : ℕ => 2*(j:ℝ)+(k:ℝ)/2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  apply squeeze_zero (fun j => ?_) (fun j => ?_) (tendsto_inv_atTop_zero.comp ht)
  · have hm := Real.add_one_le_exp (-(2*(j:ℝ)+(k:ℝ)/2)*a)
    exact div_nonneg (by linarith only [hm]) (by positivity)
  · let u := 2*(j:ℝ)+(k:ℝ)/2
    have hu : 0 < u := by unfold u; positivity
    change (exp (-u*a)-1+u*a)/(a*u^2) ≤ u⁻¹
    rw [div_le_iff₀ (by positivity)]
    have he := Real.exp_le_one_iff.mpr (show -u*a ≤ 0 by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
    rw [sq,mul_left_comm u⁻¹, inv_mul_cancel_left₀ hu.ne']
    linarith
set_option maxHeartbeats 5000000 in
lemma telescopic {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (n : ℕ)
    (hs : Summable (fun j => f j - f (n+j))) :
    (∑' j, (f j-f (n+j))) = ∑ j ∈ range n, f j := by
  have hp : Tendsto (fun m : ℕ => ∑ j ∈ range n, f (m+j)) atTop (𝓝 0) := by
    have h (j : ℕ) (_ : j ∈ range n) : Tendsto (fun m : ℕ => f (m+j)) atTop (𝓝 0) :=
      hf.comp (tendsto_add_atTop_nat j)
    simpa using tendsto_finsetSum (range n) h
  refine tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ?_
  simpa only [sub_zero] using ((tendsto_const_nhds (x:=∑ j ∈ range n, f j)).sub hp).congr
    (f₂:=fun m => ∑ j ∈ range m, (f j-f (n+j))) (fun m => by
      rw [sum_sub_distrib]
      have h₁ := sum_range_add f n m
      have h₂ := sum_range_add f m n
      rw [Nat.add_comm m n] at h₂
      linarith)
lemma triv_total (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 0 < n) :
    (∑' j, triv χ (2*n) j).re = ∑ j ∈ range n, hTerm (index χ) j := by
  have hs := (summable_triv χ (show (0:ℝ)<2*n by positivity)).of_norm
  rw [Complex.re_tsum hs]
  simp_rw [triv_exact]
  exact telescopic (hTerm_limit (index_pos χ)) n
    ((Complex.reCLM.summable hs).congr (triv_exact χ n))
end
section
open Real SmoothingLimit Filter
open scoped Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {R : ℝ}
def mWeight (χ : DirichletCharacter ℂ q) (z : poissonlimit_zeros χ) : ℝ :=
  (analyticOrderNatAt χ.LFunction z.val : ℝ) * (side (z.val-1/2)).re
def mass (χ : DirichletCharacter ℂ q) : ℝ := 2*∑' z, mWeight χ z
lemma on_axis (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (z : poissonlimit_zeros χ) :
    (z.val-1/2).re = 0 := by simp [smoothlimit_gm_line grh hp z.property]
lemma weight_nonnegative (grh : smoothlimit_grh) (hp : χ.IsPrimitive)
    (z : poissonlimit_zeros χ) : 0 ≤ mWeight χ z :=
  mul_nonneg (Nat.cast_nonneg _) (side_nonneg (on_axis grh hp z))
set_option maxHeartbeats 5000000 in
lemma weight_majorant (grh : smoothlimit_grh) (hp : χ.IsPrimitive)
    (hR : 0 < R) (z : poissonlimit_zeros χ) :
    mWeight χ z ≤ (zTerm χ (onLine R) z).re +
      (1+2/(a*R))*((analyticOrderNatAt χ.LFunction z.val : ℝ)*(R/(R^2+z.val.im^2))) := by
  have h := side_line_re_le (on_axis grh hp z) hR
  simp only [Complex.sub_im,Complex.div_ofNat_im,Complex.one_im,zero_div,sub_zero] at h
  simp only [mWeight,zTerm,onLine,diff,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero,Complex.sub_re]
  linarith only [mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (α:=ℝ) (analyticOrderNatAt χ.LFunction z.val))]
set_option maxHeartbeats 5000000 in
lemma one_mass (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (hR : 0 < R) :
    Summable (mWeight χ) ∧ mass χ ≤
      2*(pole q R - ∑' j, triv χ R j).re + 2*(1+2/(a*R))*poissonlimit_sum χ R := by
  have hs := ((cTransfer χ _).1.mpr (summable_diff grh hp hR)).of_norm
  have hh : Summable (fun z => (zTerm χ (onLine R) z).re) := Complex.reCLM.summable hs
  have ht := (poissonlimit_summable χ hp hR).mul_left (1+2/(a*R))
  have hu := hh.add ht
  have hm := hu.of_nonneg_of_le (weight_nonnegative grh hp) (weight_majorant grh hp hR)
  refine ⟨hm, ?_⟩
  have h := hm.tsum_le_tsum (weight_majorant grh hp hR) hu
  rw [hh.tsum_add ht, ←Complex.re_tsum hs, aux_limit grh hp hR, tsum_mul_left] at h
  unfold mass poissonlimit_sum
  linarith only [h]
lemma summable_mass (grh : smoothlimit_grh) (hp : χ.IsPrimitive) : Summable (mWeight χ) :=
  (one_mass grh hp (show (0:ℝ)<1 by norm_num)).1
lemma mass_before_limit (hq : q ≠ 1) (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ∀ᶠ n : ℕ in atTop, mass χ ≤
      2*(1+2/(a*(2*n)))*poissonlimit_sum χ (2*n) -
      log ((n:ℝ)/π) - hFee (index χ) + (if q=1 then 0.604 else 0) := by
  filter_upwards [harmonic (index χ) (index_cases χ),eventually_gt_atTop (0:ℕ)] with n hm hn
  have h := (one_mass grh hp (show (0:ℝ)<2*n by positivity)).2
  rw [Complex.sub_re,triv_total χ hn] at h
  simp only [pole,ite_eq_right hq,Complex.zero_re] at h ⊢
  linarith only [h,hm]
end
section
open SmoothingLimit Real Filter
open scoped Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
set_option maxHeartbeats 5000000 in
lemma charge_limit (hp : χ.IsPrimitive) :
    Tendsto (fun n : ℕ =>
      2*(1+2/(a*(2*n)))*poissonlimit_sum χ (2*n)-log ((n:ℝ)/π)) atTop (𝓝 (log q)) := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have ha := a_pos
  have hu : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hp₀ := (poissonlimit_tendsto χ hp).comp hu
  have hs : Tendsto (fun n : ℕ => 2/(a*(2*n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hu.const_mul_atTop ha)
  have ht : Tendsto (fun n : ℕ => log (n:ℝ) / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h := (((hs.const_add 1).const_mul 2).mul hp₀).add
    ((ht.div_const a).add ((hs.mul_const (log q-log π)).add_const (log q)))
  simp only [Function.comp_apply,mul_zero,zero_div,zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [show (q:ℝ)*(2*n)/(2*π) = q*((n:ℝ)/π) by ring,
    Real.log_mul hq.ne' (by positivity), Real.log_div hnp.ne' Real.pi_pos.ne']
  field_simp
  ring
lemma mass_upper (hq : q ≠ 1) (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    mass χ ≤ log q - hFee (index χ) + (if q=1 then 0.604 else 0) :=
  le_of_tendsto_of_tendsto tendsto_const_nhds
    (((charge_limit hp).sub_const (hFee (index χ))).add_const _) (mass_before_limit hq grh hp)
theorem budget (hq : q ≠ 1) (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    mass χ ≤ log q + 0.7 := by
  have ht := mass_upper hq grh hp
  rw [ite_eq_right hq,hFee] at ht
  linarith only [ht]
end
section
open Real
section
def numerator (u : ℝ) : ℝ := u^2+8.25*u+15
def denom (u : ℝ) : ℝ := numerator u / (u+4)
lemma denominator {s : ℂ} (hs : s.re = 1/2) :
    denom (s.im^2) ≤ ‖(s+1)*(s+2)‖ := by
  have hu := sq_nonneg s.im
  rw [denom,div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_mul,mul_pow,Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply]
  norm_num [hs,numerator]
  linarith only [hu]
set_option maxHeartbeats 5000000 in
lemma discriminant {u : ℝ} (hu : 0.8 ≤ u) :
    0 ≤ 4*(3.1*numerator u)*(143.15*u)*
      (13.64*numerator u - (u+4)*(u+9.61)) -
      4*18.4*(3.1*numerator u)^2*(u+9.61) -
      (143.15*u)^2*(u+4)^2*(u+9.61) := by
  unfold numerator
  rcases le_or_gt u 3 with h|h
  · have ha : 0 ≤ u-0.8 := by linarith only [hu]
    have hb : 0 ≤ 3-u := by linarith only [h]
    linarith only [ha,sq_nonneg (u-0.8),pow_nonneg ha 5,
      mul_nonneg hb (pow_nonneg ha 2),mul_nonneg hb (pow_nonneg ha 3)]
  rcases le_or_gt u 8 with h'|h'
  · have ha : 0 ≤ u-3 := by linarith only [h]
    have hb : 0 ≤ 8-u := by linarith only [h']
    linarith only [ha,sq_nonneg (u-3),pow_nonneg ha 5,
      mul_nonneg hb ha,mul_nonneg hb (pow_nonneg ha 2),mul_nonneg hb (pow_nonneg ha 3)]
  have ha : 0 ≤ u-8 := by linarith only [h']
  linarith only [ha,sq_nonneg (u-8),pow_nonneg ha 3,pow_nonneg ha 4,pow_nonneg ha 5]
set_option maxHeartbeats 5000000 in
lemma envelope {u y w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (h : y^2 ≤ 18.4 + 143.15*u*w) :
    1+y ≤ (4.4*(3.1/(3.1^2+u)) + 3.1*w)*denom u := by
  have hp : 0 < numerator u := by unfold numerator; positivity
  rw [denom,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have he : 4.4*(3.1/(3.1^2+u)) + 3.1*w = (13.64 + 3.1*w*(u+9.61))/(u+9.61) := by
    field_simp
    ring
  rw [he,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rcases le_or_gt 0.8 u with ht|ht
  · apply le_of_mul_le_mul_left _
      (show 0 < 4*(3.1*numerator u)*(143.15*u) from by
        have : 0 < u := by linarith only [ht]
        positivity)
    linarith only [discriminant ht,mul_nonneg
      (sq_nonneg (2*(3.1*numerator u)*y - (143.15*u)*(u+4))) (show 0 ≤ u+9.61 by positivity),
      mul_le_mul_of_nonneg_left h (show 0 ≤ 4*(3.1*numerator u)^2*(u+9.61) by positivity)]
  have hc : 1+y ≤ 5.3 + (143.15/8.6)*u*w := by
    linarith only [h,sq_nonneg (y-4.3)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ u+4 by positivity)) (show 0 ≤ u+9.61 by positivity)).trans
  have hd : 5.3*(u+4)*(u+9.61) ≤ 13.64*numerator u := by
    unfold numerator
    linarith only [hu,sq_nonneg u]
  have hv : (143.15/8.6)*u*(u+4) ≤ 3.1*numerator u := by
    unfold numerator
    linarith only [ht,hu,mul_nonneg hu (sub_nonneg.mpr ht.le)]
  linarith only [hd,mul_le_mul_of_nonneg_right hv (show 0 ≤ w*(u+9.61) by positivity)]
end
section
open SmoothingLimit DirichletPoisson BetaKernel PrimitiveQuadraticBound
open EulerFactorBounds DigammaBounds PoissonMassBound
open scoped Classical
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
private lemma dgamma (t : ℝ) (ht : 0 < t) (hu : t ≤ 3) :
    (Complex.digamma (t : ℂ)).re - log π ≤ 0 := by
  have hπ : t ≤ π := hu.trans (by linarith only [Real.pi_gt_three])
  have hl := (digamma_bounds ht).2
  exact sub_nonpos.mpr ((hl.trans (sub_le_self _ (by positivity))).trans (log_le_log ht hπ))
set_option maxHeartbeats 5000000 in
lemma mass_31 (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive) :
    poisson_mass χ 3.1 ≤ log (q:ℝ)/2 + 0.325 := by
  have ident := poisson_identity hq hp grh (σ := 3.6) (by norm_num)
  rw [show (3.6:ℝ)-1/2 = 3.1 by norm_num,
    eulerprice_logDeriv_completed χ (by norm_num),Complex.add_re] at ident
  have he := (Complex.re_le_norm _).trans
    (eulersharp_norm_logDeriv_le_of_re_ge χ (z:=((3.6:ℝ):ℂ)) (by norm_num))
  have hg : (logDeriv χ.gammaFactor ((3.6:ℝ):ℂ)).re ≤ 0 := by
    have h := GoldbachR581.logDeriv_gammaFactor_eq_digamma (χ:=χ) (z:=((3.6:ℝ):ℂ))
      (GoldbachR581.gammaFactor_ne_zero_of_re_pos χ (by norm_num))
    rw [h,Complex.div_ofNat_re,Complex.add_re,Complex.neg_re,Complex.log_re,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    by_cases hc : χ.Even
    · have ht := dgamma 1.8 (by norm_num) (by norm_num)
      rw [ite_eq_left hc,show (((3.6:ℝ):ℂ)+0)/2 = ((1.8:ℝ):ℂ) by norm_num]
      linarith only [ht]
    · have ht := dgamma 2.3 (by norm_num) (by norm_num)
      rw [ite_eq_right hc,show (((3.6:ℝ):ℂ)+1)/2 = ((2.3:ℝ):ℂ) by norm_num]
      linarith only [ht]
  linarith only [ident,he,hg]
set_option maxHeartbeats 5000000 in
lemma side_cos {z : ℂ} (h : z.re = 0) :
    a * z.im^2 * (side z).re = 1 - cos (a * z.im) := by
  by_cases hz : z = 0
  · simp [hz]
  have hi : z.im ≠ 0 := fun e => hz (Complex.ext (by simp [h]) (by simp [e]))
  have hsq : z^2 = -((z.im:ℂ)^2) := by
    apply Complex.ext <;> simp [sq,Complex.mul_re,Complex.mul_im,h]
  rw [side_split hz,Complex.sub_re,Complex.inv_re,h,zero_div,sub_zero,rest,hsq,
    mul_neg,div_neg_eq_neg_div,Complex.neg_re,← Complex.ofReal_pow,
    ←Complex.ofReal_mul,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re,
    Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,h,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,zero_add,Real.exp_zero,one_mul]
  rw [mul_comm z.im]
  have ha := a_pos
  field_simp
  ring
set_option maxHeartbeats 5000000 in
lemma phase_cap {s : ℂ} (hs : s.re = 1/2) :
    (Spectral.phase s)^2 ≤ 18.4 + 143.15*s.im^2*(side (s-1/2)).re := by
  have hl : 352.6 ≤ 288*√(3/2) := by
    have h : 1.2245 ≤ √(3/2) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [h]
  have hu : 288*√(3/2) ≤ 353 := by
    have h : √(3/2) ≤ 1.225 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [h]
  have ha : (s-1/2).re = 0 := by simp [hs]
  have hc := side_cos ha
  have hi : (s-1/2).im = s.im := by simp
  rw [hi] at hc
  have h₁ := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (cos_le_one (a*s.im)))
  have h₂ := mul_le_mul_of_nonneg_right (show 353*a ≤ 143.15 by linarith only [a_bounds.2])
    (mul_nonneg (sq_nonneg s.im) (side_nonneg ha))
  have he := Spectral.phase_sq hs
  change _ = 371 - 288*√(3/2)*cos (a*s.im) at he
  linarith only [hl,hc,h₁,h₂,he]
set_option maxHeartbeats 5000000 in
lemma transform_price {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s.re = 1/2) :
    ‖smoothlimit_laplace (W x) s - 8*smoothlimit_laplace (W (2*x)) s +
      9*smoothlimit_laplace (W (3*x)) s‖ ≤
      √x * (4.4*(3.1/(3.1^2+s.im^2)) + 3.1*(side (s-1/2)).re) := by
  have hd := denominator hs
  have hd' : 0 < ‖(s+1)*(s+2)‖ :=
    lt_of_lt_of_le (by unfold denom numerator; positivity) hd
  have hw := side_nonneg (show (s-1/2).re = 0 by simp [hs])
  have hh := (Spectral.phase_norm hs).trans (envelope (sq_nonneg _) hw (phase_cap hs))
  rw [Spectral.tent_laplace x s hx hs,norm_div,norm_mul,Spectral.power_norm hs hx,
    div_le_iff₀ hd',mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left hd (by positivity))) (sqrt_nonneg _)
end
end
section
open Spectral (crit combo trv individual)
open Real
open SmoothingLimit DirichletPoisson BetaKernel PrimitiveQuadraticBound
open EulerFactorBounds DigammaBounds PoissonMassBound
open scoped Classical
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
open Set MeasureTheory
set_option maxHeartbeats 5000000 in
lemma priced (grh : smoothlimit_grh) (hp : χ.IsPrimitive) {X : ℝ} (hx : 2 ≤ X) :
    Summable (fun z : ℂ => ‖combo χ X z‖) ∧
      (∑' z : ℂ, ‖combo χ X z‖) ≤ √X*(4.4*poisson_mass χ 3.1 + 3.1*(∑' z, mWeight χ z)) := by
  have hpX : 0<X := by linarith only [hx]
  let S := {s : ℂ | 0<s.re ∧ s.re<1 ∧ χ.LFunction s = 0}
  let G := fun z : ℂ => √X * (4.4 * ((analyticOrderNatAt χ.LFunction z : ℝ)*
      (3.1/(3.1^2+z.im^2))) + 3.1*((analyticOrderNatAt χ.LFunction z : ℝ)*(side (z-1/2)).re))
  let F := combo χ X
  have hu := (((poissonlimit_summable χ hp (by norm_num : (0:ℝ)<3.1)).hasSum.mul_left 4.4).add
      ((summable_mass grh hp).hasSum.mul_left 3.1)).mul_left (√X)
  have hg : Summable (S.indicator G) :=
    (summable_subtype_iff_indicator (s := S)).mp hu.summable
  have hle (z : ℂ) : ‖F z‖ ≤ S.indicator G z := by
    unfold F combo crit
    rw [←smoothlimit_gm_term_eq,←smoothlimit_gm_term_eq,←smoothlimit_gm_term_eq]
    rw [show smoothlimit_gm_multiplicity χ z * smoothlimit_laplace (W X) z -
        8 * (smoothlimit_gm_multiplicity χ z * smoothlimit_laplace (W (2*X)) z) +
        9 * (smoothlimit_gm_multiplicity χ z * smoothlimit_laplace (W (3*X)) z) =
        smoothlimit_gm_multiplicity χ z * (smoothlimit_laplace (W X) z -
        8 * smoothlimit_laplace (W (2*X)) z + 9 * smoothlimit_laplace (W (3*X)) z) by ring]
    by_cases h : z ∈ S
    · have hz : 0<z.re ∧ z.re<1 ∧ χ.LFunction z=0 := h
      rw [indicator_of_mem h, smoothlimit_gm_multiplicity, ite_eq_left hz, norm_mul,Complex.norm_natCast]
      apply (mul_le_mul_of_nonneg_left (transform_price hpX (smoothlimit_gm_line grh hp hz))
        (Nat.cast_nonneg (α:=ℝ) (analyticOrderNatAt χ.LFunction z))).trans_eq
      unfold G
      ring
    · have hz : ¬(0<z.re ∧ z.re<1 ∧ χ.LFunction z=0) := h
      simp [indicator_of_notMem h,smoothlimit_gm_multiplicity,hz]
  have hf : Summable (fun z : ℂ => ‖F z‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg
  refine ⟨hf, (hf.tsum_le_tsum hle hg).trans_eq ?_⟩
  rw [←tsum_subtype S G]
  exact hu.tsum_eq
set_option maxHeartbeats 5000000 in
theorem tent_psi (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive) {x : ℝ} (hx : 2 ≤ x) :
    ‖psiReal χ x - 8*psiReal χ (2*x) + 9*psiReal χ (3*x)‖ ≤
      36 + √x*(3.75*log q + 2.515) := by
  obtain ⟨h₁,s₁,t₁⟩ := individual grh hq hp hx
  obtain ⟨h₂,s₂,t₂⟩ := individual grh hq hp (by linarith only [hx] : 2 ≤ 2*x)
  obtain ⟨h₃,s₃,t₃⟩ := individual grh hq hp (by linarith only [hx] : 2 ≤ 3*x)
  have hsum : (∑' z, combo χ x z) =
      (∑' z, crit χ x z) - 8*(∑' z, crit χ (2*x) z) + 9*(∑' z, crit χ (3*x) z) := by
    unfold combo
    rw [(s₁.sub (s₂.mul_left 8)).tsum_add (s₃.mul_left 9),s₁.tsum_sub (s₂.mul_left 8),
      tsum_mul_left,tsum_mul_left]
  have he : psiReal χ x - 8*psiReal χ (2*x) + 9*psiReal χ (3*x) =
      (-trv χ x + 8*trv χ (2*x) - 9*trv χ (3*x)) - (∑' z, combo χ x z) := by
    rw [hsum,h₁,h₂,h₃]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_add_le _ _) le_rfl).trans
    rw [norm_neg,norm_mul,norm_mul]
    norm_num
    linarith only [t₁,t₂,t₃]
  · have hh := priced grh hp hx
    apply ((norm_tsum_le_tsum_norm hh.1).trans hh.2).trans
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    have h := budget hq grh hp
    unfold mass at h
    linarith only [h,mass_31 grh hq hp]
end
end TAux
namespace Late.Moment2
section
open MeasureTheory Real SpectralChen.Intervals.Rows.Ordered.Cell
section
open scoped ComplexConjugate
variable {a b x : ℝ}
def wave (a t : ℝ) := mellin (fun x => (H a x : ℂ)) (line t)
def ph (t x : ℝ) := Complex.exp ((Real.log x:ℂ) * (-line t))
def normC : ℂ := (↑(1/(2*π):ℝ):ℂ)
lemma wave_int (ha : Band a) : Integrable (wave a) := (envelope_H ha).decay.vertical
lemma ph_eq (t : ℝ) (hx : 0 < x) : ph t x = (x:ℂ) ^ (-line t) := by
  rw [ph,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),Complex.ofReal_log hx.le]
lemma ph_norm (t : ℝ) (hx : 0 < x) : ‖ph t x‖ = x^(-(1/2:ℝ)) := by
  rw [ph_eq t hx,Complex.norm_cpow_eq_rpow_re_of_pos hx]
  norm_num [line]
lemma inv_point (ha : Band a) (hx : 0 < x) :
    normC * (∫ t, wave a t * ph t x) = (H a x:ℂ) := by
  have hd : MellinConvergent (fun x => (H a x:ℂ)) ((1/2:ℝ):ℂ) := by
    simpa [line] using (envelope_H ha).decay.direct 0
  have hv : Complex.VerticalIntegrable (mellin (fun x => (H a x:ℂ))) (1/2) :=
    (envelope_H ha).decay.vertical
  have he := mellinInv_mellin_eq (1/2) _ hx hd hv (Complex.continuous_ofReal.comp
    (H_continuous a)).continuousAt
  simp only [normC, wave, ph_eq _ hx,mul_comm (mellin _ _),line]
  simpa [mellinInv,smul_eq_mul] using he
lemma integrable_point (ha : Band a) (hx : 0 < x) :
    Integrable (fun t => wave a t * ph t x) := by
  exact (wave_int ha).mul_bdd (c:=x^(-(1/2:ℝ))) (by unfold ph line; fun_prop)
    (Filter.Eventually.of_forall fun t => (ph_norm t hx).le)
lemma ph_mono (t : ℝ) (j : ℕ) (hx : 0 < x) :
    ph t x * (x:ℂ)^j = (x:ℂ)^(-line t + (j:ℂ)) := by
  rw [ph_eq t hx,Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),Complex.cpow_natCast]
lemma ph_integrable (t : ℝ) (j : ℕ) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => ph t x * (x:ℂ)^j) (Set.Ioc 0 b) := by
  have hp : -1 < (-line t + (j:ℂ)).re := by
    simp [line]
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp
    (intervalIntegral.intervalIntegrable_cpow' hp)).congr_fun ?_ measurableSet_Ioc
  exact fun x hx => (ph_mono t j hx.1).symm
set_option maxHeartbeats 5000000 in
lemma ph_integral (t : ℝ) (j : ℕ) (hb : 0 < b) :
    (∫ x in Set.Ioc 0 b, ph t x * (x:ℂ)^j) =
      ph t b * (b:ℂ)^(j+1) / (line (-t)+j) := by
  have hp : -1 < (-line t + (j:ℂ)).re := by
    simp [line]
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  have nz : -line t + (j:ℂ) + 1 ≠ 0 := by
    intro h
    have hi := congrArg Complex.re h
    rw [Complex.add_re,Complex.one_re,Complex.zero_re] at hi
    linarith
  have he : -line t + (j:ℂ) + 1 = line (-t)+j := by unfold line; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioc (fun x h => ph_mono t j h.1),
    ←intervalIntegral.integral_of_le hb.le,integral_cpow (Or.inl hp),Complex.ofReal_zero,
    Complex.zero_cpow nz,sub_zero]
  have hh := ph_mono t (j+1) hb
  rw [Nat.cast_add,Nat.cast_one,←add_assoc] at hh
  rw [hh,he]
end
section
variable {a b : ℝ} {f g : ℝ → ℂ} {v w : ℂ}
structure Paired (a : ℝ) (f : ℝ → ℂ) (v : ℂ) : Prop where
  int : Integrable (fun t => wave a t * f t)
  value : normC * (∫ t, wave a t * f t) = v
lemma Paired.add (hf : Paired a f v) (hg : Paired a g w) :
    Paired a (fun t => f t + g t) (v+w) := by
  constructor
  · simp only [mul_add]
    exact hf.int.add hg.int
  · simp only [mul_add]
    rw [integral_add hf.int hg.int,mul_add,hf.value,hg.value]
lemma Paired.sub (hf : Paired a f v) (hg : Paired a g w) :
    Paired a (fun t => f t - g t) (v-w) := by
  constructor
  · simp only [mul_sub]
    exact hf.int.sub hg.int
  · simp only [mul_sub]
    rw [integral_sub hf.int hg.int,mul_sub,hf.value,hg.value]
lemma Paired.times (hf : Paired a f v) (c : ℂ) :
    Paired a (fun t => c * f t) (c*v) := by
  constructor
  · simp only [mul_left_comm (wave a _) c]
    exact hf.int.const_mul _
  · simp only [mul_left_comm (wave a _) c]
    rw [integral_const_mul,mul_left_comm normC c,hf.value]
lemma pp (ha : Band a) (hb : 0 < b) :
    Paired a (fun t => ph t b) (H a b) :=
  ⟨integrable_point ha hb,inv_point ha hb⟩
def mon (j : ℕ) (b t : ℝ) := ph t b * (b:ℂ)^(j+1) / (line (-t)+j)
def productWave (a : ℝ) (j : ℕ) (t x : ℝ) := wave a t * (ph t x * (x:ℂ)^j)
set_option maxHeartbeats 5000000 in
theorem swappable (ha : Band a) (hb : 0 < b) (j : ℕ) :
    Integrable (Function.uncurry (productWave a j)) (volume.prod (volume.restrict (Set.Ioc 0 b))) := by
  have hi := (ph_integrable 0 j hb).norm
  have hw := (wave_int ha).norm
  have hm : Measurable (fun u : ℝ × ℝ => ph u.1 u.2 * (u.2:ℂ)^j) := by
    unfold ph line
    fun_prop
  refine (hw.mul_prod hi).mono' ((wave_int ha).aestronglyMeasurable.comp_fst.mul
    hm.aestronglyMeasurable) ?_
  have he : ∀ᵐ u : ℝ × ℝ ∂volume.prod (volume.restrict (Set.Ioc 0 b)), u.2 ∈ Set.Ioc 0 b :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [he] with u hu
  simp only [Function.uncurry,productWave,norm_mul,ph_norm _ hu.1,le_refl]
set_option maxHeartbeats 5000000 in
lemma paired_mon (ha : Band a) (hb : 0 < b) (j : ℕ) :
    Paired a (mon j b) (↑(∫ x in Set.Ioc 0 b, H a x * x^j : ℝ)) := by
  have hs := swappable ha hb j
  have h₁ (t : ℝ) : wave a t * mon j b t = ∫ x in Set.Ioc 0 b, productWave a j t x := by
    rw [mon,←ph_integral t j hb]
    exact (integral_const_mul _ _).symm
  have h₂ (x : ℝ) (hx : x ∈ Set.Ioc 0 b) :
      normC * (∫ t, productWave a j t x) = ((H a x * x^j:ℝ):ℂ) := by
    simp only [productWave,←mul_assoc]
    rw [integral_mul_const,←mul_assoc,inv_point ha hx.1,Complex.ofReal_mul,Complex.ofReal_pow]
  constructor
  · simp_rw [h₁]
    exact hs.integral_prod_left
  · simp_rw [h₁]
    rw [integral_integral_swap hs,←integral_const_mul,
      setIntegral_congr_fun measurableSet_Ioc h₂]
    exact integral_complex_ofReal
end
end
section
open MeasureTheory Real SpectralChen.Intervals.Rows.Ordered.Cell Sharp
open scoped ComplexConjugate
variable {a b : ℝ}
def mom (t : ℝ) := t^2+49/4
def capWave (b t : ℝ) := (mom t:ℂ) * mellin (fun x => (cap b x:ℂ)) (line (-t))
lemma power_phase (hb : 0 < b) (t : ℝ) : power b (-t) = (b:ℂ)^2 * ph t b := by
  rw [power,Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg hb.le,←Complex.cpow_neg,neg_neg,
    ph_eq t hb,show line (-t)=1 + -line t by unfold line; push_cast; ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hb.ne'),Complex.cpow_one]
  ring
lemma phase_conj (a t : ℝ) : conj (wave a t) = wave a (-t) := by
  rw [wave,wave,mellin,mellin,← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro x hx
  have h : (x:ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg (show 0 ≤ x from (show 0 < x from hx).le)]
    exact pi_ne_zero.symm
  dsimp only
  rw [smul_eq_mul,smul_eq_mul,map_mul,Complex.conj_ofReal,
    show line (-t) - 1 = conj (line t - 1) by apply Complex.ext <;> simp [line],Complex.cpow_conj _ _ h,Complex.conj_ofReal]
lemma mom_eq (t : ℝ) : (mom t:ℂ) = 12 + line (-t) - (line (-t))^2 := by
  unfold mom line
  push_cast
  linear_combination (t:ℂ)^2 * Complex.I_sq
lemma cap_fraction (s b z : ℂ) (h : s ≠ 0) (h1 : s+1 ≠ 0) (h2 : s+2 ≠ 0) :
    (12+s-s^2) * (b^2*z*((1-b)*s+2) * ((s+1)*(s+2))⁻¹ / s) =
      b*(b^2-b)*z + 12*b*(z*b/s) - 10*(1+b)*(z*b^2/(s+1)) + 6*(z*b^3/(s+2)) := by
  field_simp
  ring
lemma cap_expand (hb : 0 < b) (t : ℝ) :
    capWave b t = (b:ℂ)*((b:ℂ)^2-b)*ph t b + 12*b*mon 0 b t - 10*(1+(b:ℂ))*mon 1 b t +
      6*mon 2 b t := by
  have hs : line (-t) ≠ 0 := line_ne _
  have h1 : line (-t) + 1 ≠ 0 := by simpa [shift] using shift_ne 1 (-t)
  have h2 : line (-t) + 2 ≠ 0 := by simpa [shift] using shift_ne 2 (-t)
  rw [capWave,mom_eq,cap_exact hb,Sharp.piece,power_phase hb]
  norm_num only [factor,mon,rational,denom,shift,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat, add_zero,zero_add,one_add_one_eq_two,pow_one]
  exact cap_fraction _ _ _ hs h1 h2
end
section
open MeasureTheory Real SpectralChen.Intervals.Rows.Ordered.Cell
variable {a b : ℝ}
def phi (b x : ℝ) := 12*b - 10*(1+b)*x + 6*x^2
def smooth (a b x : ℝ) := H a x * phi b x
def point (a b : ℝ) := b*(b^2-b)*H a b + ∫ x in (0:ℝ)..b, smooth a b x
lemma smooth_cont (a b : ℝ) : Continuous (smooth a b) := by
  have h := H_continuous a
  unfold smooth phi
  fun_prop
lemma cov (a b : ℝ) (j : ℕ) :
    IntegrableOn (fun x => H a x * x^j) (Set.Ioc 0 b) :=
  ((H_continuous a).mul (continuous_id.pow j)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
set_option maxHeartbeats 5000000 in
lemma poly_integral (a : ℝ) (hb : 0 < b) :
    (∫ x in (0:ℝ)..b, smooth a b x) =
    12*b*(∫ x in Set.Ioc 0 b, H a x * x^0)
    -10*(1+b)*(∫ x in Set.Ioc 0 b, H a x * x^1)
    +6*(∫ x in Set.Ioc 0 b, H a x * x^2) := by
  rw [intervalIntegral.integral_of_le hb.le,←integral_const_mul,←integral_const_mul,
    ←integral_const_mul,←integral_sub ((cov a b 0).const_mul (12*b))
      ((cov a b 1).const_mul (10*(1+b))),
    ←integral_add (f:=fun x : ℝ => 12*b*(H a x*x^0)-10*(1+b)*(H a x*x^1)) (((cov a b 0).const_mul (12*b)).sub ((cov a b 1).const_mul (10*(1+b))))
      ((cov a b 2).const_mul 6)]
  exact setIntegral_congr_fun measurableSet_Ioc (fun x _ => by unfold smooth phi; ring)
lemma cap_pair (ha : Band a) (hb : 0 < b) :
    Paired a (capWave b) (point a b) := by
  have h₀ := (pp ha hb).times ((b:ℂ)*((b:ℂ)^2-b))
  have h₁ := (paired_mon ha hb 0).times (12*(b:ℂ))
  have h₂ := (paired_mon ha hb 1).times (10*(1+(b:ℂ)))
  have h₃ := (paired_mon ha hb 2).times 6
  have he := ((h₀.add h₁).sub h₂).add h₃
  rw [show capWave b = _ from funext (cap_expand hb),point,poly_integral a hb]
  push_cast
  convert he using 1
  ring
end
section
open MeasureTheory Real SpectralChen.Intervals.Rows.Ordered.Cell Sharp
open scoped ComplexConjugate
variable {a : ℝ}
def totalEnergy (a : ℝ) := (point a (1-a) - (2*point a (1-2*a)-point a (1-3*a))) / (3*a^2)
lemma combine_wave (ha : Band a) (t : ℝ) :
    (mom t:ℂ)*wave a (-t) =
      (((3*a^2)⁻¹:ℝ):ℂ) * (capWave (1-a) t - (2*capWave (1-2*a) t - capWave (1-3*a) t)) := by
  have h₁ : 0 < 1-a := by linarith only [ha.hi]
  have h₂ : 0 < 1-2*a := by linarith only [ha.hi]
  have h₃ : 0 < 1-3*a := by linarith only [ha.hi]
  rw [wave,exact_H ha,capWave,capWave,capWave,cap_exact h₁,cap_exact h₂,cap_exact h₃,total]
  ring
lemma combined (ha : Band a) :
    Paired a (fun t => (mom t:ℂ)*wave a (-t)) (totalEnergy a) := by
  have h₁ := cap_pair ha (by linarith only [ha.hi] : 0 < 1-a)
  have h₂ := cap_pair ha (by linarith only [ha.hi] : 0 < 1-2*a)
  have h₃ := cap_pair ha (by linarith only [ha.hi] : 0 < 1-3*a)
  have he := (h₁.sub ((h₂.times 2).sub h₃)).times (((3*a^2)⁻¹:ℝ):ℂ)
  simp_rw [combine_wave ha]
  rw [totalEnergy,div_eq_inv_mul]
  push_cast at he ⊢
  exact he
lemma square_wave (a t : ℝ) :
    wave a t * ((mom t:ℂ)*wave a (-t)) = ((mom t * ‖wave a t‖^2:ℝ):ℂ) := by
  rw [←phase_conj,mul_left_comm,Complex.mul_conj,Complex.sq_norm,Complex.ofReal_mul]
theorem parseval (ha : Band a) :
    Integrable (fun t => mom t * ‖wave a t‖^2) ∧
    (1/(2*π))*(∫ t, mom t * ‖wave a t‖^2) = totalEnergy a := by
  obtain ⟨hi,he⟩ := combined ha
  simp_rw [square_wave] at hi he
  rw [integral_complex_ofReal,normC,←Complex.ofReal_mul,Complex.ofReal_inj] at he
  exact ⟨by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hi.re,he⟩
end
section
open Real MeasureTheory
variable {a x b : ℝ}
def slope (b x : ℝ) := (b-x)*(1-x)*phi b x
def primitive (b x : ℝ) :=
  12*b^2*x - 11*b*(1+b)*x^2 + ((18*b+10*(1+b)^2)/3)*x^3 -
    4*(1+b)*x^4 + 6/5*x^5
lemma deriv (b x : ℝ) : HasDerivAt (primitive b) (slope b x) x := by
  have h := hasDerivAt_id' x
  have h₁ := h.const_mul (12*b^2)
  have h₂ := (h.pow 2).const_mul (11*b*(1+b))
  have h₃ := (h.pow 3).const_mul ((18*b+10*(1+b)^2)/3)
  have h₄ := (h.pow 4).const_mul (4*(1+b))
  have h₅ := (h.pow 5).const_mul (6/5)
  convert ((((h₁.sub h₂).add h₃).sub h₄).add h₅) using 1
  · rfl
  · unfold slope phi
    norm_num
    ring
lemma poly_interval (b c d : ℝ) :
    (∫ x in c..d, slope b x /(3*a^2)) =
      (primitive b d - primitive b c)/(3*a^2) := by
  rw [intervalIntegral.integral_div]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => deriv b x) ((by unfold slope phi;fun_prop : Continuous (slope b)).intervalIntegrable _ _)]
lemma h_left (ha : Band a) (hl : 1-3*a ≤ x) (hu : x ≤ 1-2*a) :
    H a x = (x-(1-3*a))*(1-x)/(3*a^2) := by
  have hp := ha.pos
  rw [H,shape_right ((le_div_iff₀ hp).mpr (by linarith)) ((div_le_iff₀ hp).mpr (by linarith))]
  field_simp
  ring
lemma h_right (ha : Band a) (hl : 1-2*a ≤ x) (hu : x ≤ 1-a) :
    H a x = (1-a-x)*(1-x)/(3*a^2) := by
  have hp := ha.pos
  rw [H,shape_left ((le_div_iff₀ hp).mpr (by linarith)) ((div_le_iff₀ hp).mpr (by linarith))]
  field_simp
  ring
lemma first_interval (ha : Band a) (b : ℝ) :
    (∫ x in (0:ℝ)..(1-3*a), smooth a b x) = 0 := by
  have hp : 0 ≤ 1-3*a := by linarith only [ha.hi]
  have hv : ∀ x ∈ Set.uIcc 0 (1-3*a), smooth a b x = 0 := by
    rw [Set.uIcc_of_le hp]
    intro x hx
    have hw : H a x = 0 := by
      exact of_not_not fun h => (H_supp ha h).1.not_ge hx.2
    rw [smooth,hw,zero_mul]
  rw [intervalIntegral.integral_congr hv]
  simp
lemma left_interval (ha : Band a) :
    (∫ x in (1-3*a)..(1-2*a), smooth a (1-a) x) -
    2*(∫ x in (1-3*a)..(1-2*a), smooth a (1-2*a) x) =
      (primitive (1-3*a) (1-2*a) - primitive (1-3*a) (1-3*a))/(3*a^2) := by
  rw [←poly_interval,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub ((smooth_cont a _).intervalIntegrable _ _)
      (((smooth_cont a _).intervalIntegrable _ _).const_mul 2)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by linarith only [ha.pos] : 1-3*a ≤ 1-2*a)]
  intro x hx
  simp only [smooth,h_left ha hx.1 hx.2,slope,phi]
  ring
lemma right_interval (ha : Band a) :
    (∫ x in (1-2*a)..(1-a), smooth a (1-a) x) =
      (primitive (1-a) (1-a) - primitive (1-a) (1-2*a))/(3*a^2) := by
  rw [←poly_interval]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by linarith only [ha.pos] : 1-2*a ≤ 1-a)]
  intro x hx
  simp only [smooth,h_right ha hx.1 hx.2,slope]
  ring
end
section
open MeasureTheory Real
variable {a : ℝ}
lemma cancel (ha : Band a) (b : ℝ) :
    (∫ x in (0:ℝ)..(1-2*a), smooth a b x) = ∫ x in (1-3*a)..(1-2*a), smooth a b x := by
  have h := smooth_cont a b
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 (1-3*a)) (h.intervalIntegrable (1-3*a) (1-2*a)),first_interval ha,zero_add]
lemma ends (ha : Band a) :
    H a (1-a) = 0 ∧ H a (1-2*a) = 2/3 ∧ H a (1-3*a) = 0 := by
  have h := ha.pos
  refine ⟨?_,?_,?_⟩
  · rw [h_right ha (by linarith) le_rfl,sub_self,zero_mul,zero_div]
  · rw [h_right ha le_rfl (by linarith)]
    field_simp
    ring
  · rw [h_left ha le_rfl (by linarith),sub_self,zero_mul,zero_div]
set_option maxHeartbeats 5000000 in
lemma total_exact (ha : Band a) :
    totalEnergy a = (26/3 - 112/3*a + 1136/15*a^2)/(9*a) := by
  have hp := ha.pos
  have hc := smooth_cont a (1-a)
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (1-2*a)) (hc.intervalIntegrable (1-2*a) (1-a))
  have he := ends ha
  rw [totalEnergy,point,point,point,he.1,he.2.1,he.2.2,first_interval ha,←h₁,
    cancel ha,cancel ha,right_interval ha]
  have h₂ := left_interval ha
  have ht : (∫ x in (1-3*a)..(1-2*a), smooth a (1-a) x) =
      (primitive (1-3*a) (1-2*a) - primitive (1-3*a) (1-3*a))/(3*a^2) +
      2*(∫ x in (1-3*a)..(1-2*a), smooth a (1-2*a) x) := by linarith only [h₂]
  rw [ht]
  unfold primitive
  field_simp
  ring
theorem total_upper (ha : Band a) : totalEnergy a ≤ 1.808 := by
  have hp := ha.pos
  rw [total_exact ha,div_le_iff₀ (by positivity)]
  nlinarith only [ha.lo,ha.hi,mul_le_mul_of_nonneg_left ha.hi hp.le]
theorem wave_energy (ha : Band a) :
    Integrable (fun t => mom t * ‖wave a t‖^2) ∧
    (1/(2*π))*(∫ t, mom t * ‖wave a t‖^2) ≤ 1.808 :=
  ⟨(parseval ha).1,(parseval ha).2.trans_le (total_upper ha)⟩
end
section
open MeasureTheory Filter Real Set
open scoped Topology
def remainder (a b c d x : ℝ) :=
    (a*log (x/3)+b*log (x/3)^2+c*log (x/3)^3+d*log (x/3)^4)/x^2
def anti (a b c d x : ℝ) :=
  -(a*(log (x/3)+1)+b*(log (x/3)^2+2*log (x/3)+2)+
    c*(log (x/3)^3+3*log (x/3)^2+6*log (x/3)+6)+
    d*(log (x/3)^4+4*log (x/3)^3+12*log (x/3)^2+24*log (x/3)+24)) / x
set_option maxHeartbeats 5000000 in
lemma anti_deriv (a b c d x : ℝ) (hx : x ∈ Ici (3:ℝ)) :
    HasDerivAt (anti a b c d) (remainder a b c d x) x := by
  have h : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) hx
  have hl := ((hasDerivAt_id' x).div_const (3:ℝ)).log (by positivity)
  have h₁ := (hl.add_const 1).const_mul a
  have h₂ := (((hl.pow 2).add (hl.const_mul 2)).add_const 2).const_mul b
  have h₃ := ((((hl.pow 3).add ((hl.pow 2).const_mul 3)).add (hl.const_mul 6)).add_const 6).const_mul c
  have h₄ := (((((hl.pow 4).add ((hl.pow 3).const_mul 4)).add ((hl.pow 2).const_mul 12)).add
    (hl.const_mul 24)).add_const 24).const_mul d
  unfold anti
  convert (((h₁.add h₂).add h₃).add h₄).neg.div (hasDerivAt_id' x) h.ne' using 1
  unfold remainder
  simp only [Pi.add_apply,Pi.neg_apply,Pi.pow_apply]
  field_simp
  ring
set_option maxHeartbeats 5000000 in
lemma anti_limit (a b c d : ℝ) : Tendsto (anti a b c d) atTop (𝓝 0) := by
  have h (n : ℕ) : Tendsto (fun x => log (x/3)^n / x) atTop (𝓝 0) := by
    have hl := (tendsto_pow_log_div_mul_add_atTop 3 0 n (by norm_num)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 3))
    simpa [Function.comp_def,show ∀ x : ℝ, 3 * (x/3) = x from fun x => by ring] using hl
  have h₁ := ((h 1).add (h 0)).const_mul a
  have h₂ := (((h 2).add ((h 1).const_mul 2)).add ((h 0).const_mul 2)).const_mul b
  have h₃ := ((((h 3).add ((h 2).const_mul 3)).add ((h 1).const_mul 6)).add
    ((h 0).const_mul 6)).const_mul c
  have h₄ := (((((h 4).add ((h 3).const_mul 4)).add ((h 2).const_mul 12)).add
    ((h 1).const_mul 24)).add ((h 0).const_mul 24)).const_mul d
  convert (((h₁.add h₂).add h₃).add h₄).neg using 1
  · funext x
    unfold anti
    ring
  simp
def excess (a b c d : ℝ) := (Ioi (3:ℝ)).indicator (remainder a b c d)
set_option maxHeartbeats 5000000 in
theorem excess_integral {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Integrable (excess a b c d) ∧ (∫ x, excess a b c d x) = (a + 2*b + 6*c + 24*d)/3 := by
  have hi := integrableOn_Ioi_deriv_of_nonneg' (anti_deriv a b c d) (fun x hx => by
    have hl : 0 ≤ log (x/3) := log_nonneg ((one_le_div (by norm_num)).mpr (le_of_lt hx))
    unfold remainder
    positivity) (anti_limit a b c d)
  refine ⟨hi.integrable_indicator measurableSet_Ioi,?_⟩
  rw [excess,integral_indicator measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (anti_deriv a b c d) hi (anti_limit a b c d)]
  norm_num [anti]
  ring
def core (x : ℝ) := (x^2 + 49/4)⁻¹
lemma core_integral : Integrable core ∧ (∫ x, core x) / (2*π) = 1/7 := by
  have he : core = fun x => (4/49) * (1 + (2/7*x)^2)⁻¹ := by
    funext x
    rw [core]
    field_simp
    ring
  rw [he,integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (by norm_num : (0:ℝ)<2/7)]
  refine ⟨(integrable_inv_one_add_mul_sq (by norm_num : (2:ℝ)/7 ≠ 0)).const_mul _,?_⟩
  have hp := pi_pos
  field_simp
  ring
end
section
open Real MeasureTheory SpectralChen.Intervals.Rows.Ordered
variable {C J : ℝ}
set_option maxHeartbeats 5000000 in
theorem upper (hC : 0 ≤ C) (hJ : 0 ≤ J) (x : ℝ) :
    Moment.major C J x ^ 4 * core x ≤ (C+2*J)^4 * core x +
        excess (4*(C+2*J)^3*J) (6*(C+2*J)^2*J^2) (4*(C+2*J)*J^3) (J^4) x + excess (4*(C+2*J)^3*J) (6*(C+2*J)^2*J^2) (4*(C+2*J)*J^3) (J^4) (-x) := by
  have h7 : log 7 ≤ 2 := by
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 7)).mpr
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_d9]
  have hc : 0 ≤ core x := by unfold core; positivity
  by_cases hx : |x| ≤ 3
  · have hp : Moment.major C J x ≤ C+2*J := by
      unfold Moment.major
      rw [mul_comm 2]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((log_le_log (by positivity : 0 < 4+|x|) (by linarith : 4+|x| ≤ 7)).trans h7) hJ)
    have h₁ := (abs_le.mp hx).2
    have h₂ : -x ≤ 3 := by linarith [(abs_le.mp hx).1]
    simp only [excess,Set.indicator_of_notMem (show x ∉ Set.Ioi (3:ℝ) from h₁.not_gt),
      Set.indicator_of_notMem (show -x ∉ Set.Ioi (3:ℝ) from h₂.not_gt),add_zero]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Moment.major_pos hC hJ x) hp 4) hc
  have hx' := not_le.mp hx
  have he : ∀ a b c d, excess a b c d x + excess a b c d (-x) = remainder a b c d |x| := by
    intro a b c d
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h] at hx' ⊢
      rw [excess,Set.indicator_of_mem (show x ∈ Set.Ioi (3:ℝ) from hx'),
        Set.indicator_of_notMem (show -x ∉ Set.Ioi (3:ℝ) by simp; linarith),add_zero]
    rw [abs_of_nonpos h] at hx' ⊢
    rw [excess,Set.indicator_of_notMem (show x ∉ Set.Ioi (3:ℝ) by simp; linarith),
      Set.indicator_of_mem (show -x ∈ Set.Ioi (3:ℝ) from hx'),zero_add]
  rw [add_assoc,he]
  have hl : log (4+|x|) ≤ 2+log (|x|/3) := by
    have hh := log_le_log (by positivity : 0 < 4+|x|) (by linarith : 4+|x| ≤ 7*(|x|/3))
    rw [log_mul (by norm_num) (by positivity)] at hh
    exact hh.trans (add_le_add h7 le_rfl)
  have hp : Moment.major C J x ≤ C + J * (2 + log (|x|/3)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hJ)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Moment.major_pos hC hJ x) hp 4) hc).trans ?_
  have hh : core x ≤ (|x|^2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [sq_abs]
    linarith
  have hx0 : 0 ≤ log (|x|/3) := log_nonneg ((one_le_div (by norm_num)).mpr hx'.le)
  have hm := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 4*(C+2*J)^3*J*log (|x|/3) + 6*(C+2*J)^2*J^2*log (|x|/3)^2 +
      4*(C+2*J)*J^3*log (|x|/3)^3 + J^4*log (|x|/3)^4)
  rw [remainder,div_eq_mul_inv _ (|x|^2)]
  linarith only [hm]
def fourth (C J : ℝ) := (C+2*J)^4/7+
  (4*(C+2*J)^3*J+12*(C+2*J)^2*J^2+24*(C+2*J)*J^3+24*J^4)/9
set_option maxHeartbeats 5000000 in
theorem integral_fourth (hC : 0 ≤ C) (hJ : 0 ≤ J) :
    Integrable (fun τ => Moment.major C J τ ^ 4 * core τ) ∧
    (1/(2*π)) * (∫ τ, Moment.major C J τ ^ 4 * core τ) ≤ fourth C J := by
  let a := 4*(C+2*J)^3*J
  let b := 6*(C+2*J)^2*J^2
  let c := 4*(C+2*J)*J^3
  let d := J^4
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  obtain ⟨hi,he⟩ := excess_integral ha hb hc hd
  obtain ⟨hr,hr'⟩ := Moment.reflect_integral hi
  have hf := core_integral.1.const_mul ((C+2*J)^4)
  have hu := (hf.add hi).add hr
  have hm : Continuous (fun τ => Moment.major C J τ ^ 4 * core τ) := by
    have hm := Moment.major_continuous C J
    unfold core
    fun_prop (disch := intro x; positivity)
  have hs := hu.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall
    (fun τ => by
      rw [Real.norm_of_nonneg (by unfold core; positivity)]
      exact upper hC hJ τ))
  refine ⟨hs,?_⟩
  have h := integral_mono hs hu (upper hC hJ)
  rw [integral_add' (hf.add hi) hr,integral_add' hf hi,integral_const_mul,hr',he] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(2*π))).trans ?_
  have h₁ := congrArg (fun x : ℝ => (C+2*J)^4*x) core_integral.2
  have h₂ : (a+2*b+6*c+24*d)/π ≤ (a+2*b+6*c+24*d)/3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) Real.pi_gt_three.le
  unfold fourth
  unfold a b c d at *
  simp only [div_eq_mul_inv,mul_inv_rev] at h₁ h₂ ⊢
  norm_num only [show (2:ℝ)⁻¹ = 1/2 by norm_num,show (3:ℝ)⁻¹ = 1/3 by norm_num,show (7:ℝ)⁻¹ = 1/7 by norm_num,show (9:ℝ)⁻¹ = 1/9 by norm_num] at h₁ h₂ ⊢
  linarith only [h₁,h₂]
theorem fourth_price (hJ : 0 ≤ J) (hC : 30*J ≤ C) :
    1.808*fourth C J ≤ (2*Moment.price C J)^2 := by
  let u := C-30*J
  have hu : 0 ≤ u := sub_nonneg.mpr hC
  rw [show C = u + 30*J by unfold u; ring]
  unfold fourth Moment.price
  linarith only [show 0 ≤ u^4 by positivity, show 0 ≤ u^3*J by positivity,
    show 0 ≤ u^2*J^2 by positivity,show 0 ≤ u*J^3 by positivity,show 0 ≤ J^4 by positivity]
end
section
open MeasureTheory Real SpectralChen.Intervals.Rows.Ordered
variable {a C J : ℝ}
lemma mixed_int (ha : Band a) (hc : 0 ≤ C) (hj : 0 ≤ J) :
    Integrable (fun t => Moment.major C J t ^ 2 * ‖wave a t‖) := by
  have hm := Moment.major_continuous C J
  refine ((Moment.T8 hc hj).1.const_mul (4:ℝ)).mono'
    ((hm.pow 2).aestronglyMeasurable.mul (wave_int ha).norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity),mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((Sharp.envelope4 ha).bound t) (sq_nonneg _)
lemma young (v w p t : ℝ) :
    2*1.808*p * (v^2*w) ≤ p^2*(mom t*w^2) + 1.808^2*(v^4*core t) := by
  have ht : 0 < mom t := by unfold mom; positivity
  have he : core t = (mom t)⁻¹ := rfl
  rw [he]
  field_simp
  nlinarith only [sq_nonneg (p*w*mom t-1.808*v^2)]
def average (a C J : ℝ) := (1/(2*π)) * ∫ t, Moment.major C J t ^ 2 * ‖wave a t‖
set_option maxHeartbeats 5000000 in
lemma dual (ha : Band a) (hc : 0 ≤ C) (hj : 0 ≤ J) (p : ℝ) :
    2*1.808*p * average a C J ≤ p^2*1.808 + 1.808^2*fourth C J := by
  obtain ⟨hm,hn⟩ := wave_energy ha
  obtain ⟨hv,hw⟩ := integral_fourth hc hj
  have hu := integral_mono
    ((mixed_int ha hc hj).const_mul (2*1.808*p))
    ((hm.const_mul (p^2)).add (hv.const_mul (1.808^2))) (fun t => young _ _ _ t)
  rw [integral_add' (hm.const_mul (p^2)) (hv.const_mul (1.808^2)),
    integral_const_mul,integral_const_mul,integral_const_mul] at hu
  have ht := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 1/(2*π) by positivity)
  unfold average
  linarith only [ht,mul_le_mul_of_nonneg_left hn (sq_nonneg p),
    mul_le_mul_of_nonneg_left hw (sq_nonneg (1.808:ℝ))]
theorem two (ha : Band a) (hj : 0 ≤ J) (hl : 30*J ≤ C) :
    average a C J ≤ 2*Moment.price C J := by
  have hc : 0 ≤ C := le_trans (by positivity) hl
  rcases eq_or_lt_of_le hc with hc'|hc'
  · have h₁ : J = 0 := by linarith
    simp [average,Moment.major,Moment.price,←hc',h₁]
  let p := 2*Moment.price C J
  have hp : 0 < p := by unfold p Moment.price; positivity
  have hh : 1.808*fourth C J ≤ p^2 := fourth_price hj hl
  refine le_of_mul_le_mul_left ?_ (show 0 < 2*1.808*p by positivity)
  change 2*1.808*p * average a C J ≤ 2*1.808*p*p
  linarith only [dual ha hc hj p,hh]
end
end Late.Moment2
end ChenTent
namespace SpectralChen
namespace Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory ChenTent.Late SpectralChen.Intervals.Fourier
variable {N d : ℕ} {C J : ℝ}
lemma tTransform_abs (hn : 0 < N) (t : ℝ) :
    ‖tTransform N t‖ = √N * ‖Moment2.wave (alpha N) t‖ := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  let f := fun x => (H (alpha N) x:ℂ)
  have he : tScaled N = fun x => f ((N:ℝ)⁻¹*x) := by
    funext x
    rw [tScaled,div_eq_inv_mul]
  rw [tTransform,he,mellin_comp_mul_left f _ (inv_pos.mpr hp),smul_eq_mul,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr hp)]
  rw [show (-line t).re = -(1/2:ℝ) by simp [line],Real.inv_rpow hp.le,
    Real.rpow_neg hp.le,inv_inv,Real.sqrt_eq_rpow]
  rfl
set_option maxHeartbeats 5000000 in
lemma tKernel_energy_two (ha : Band (alpha N)) (hn : 0 < N)
    (hj : 0 ≤ J) (hl : 30*J ≤ C) :
    Integrable (fun t => Moment.major C J t ^ 2 * ‖tTransform N t‖) ∧
    tEnergy N (Moment.major C J) ≤ (√(N:ℝ)*2) * Moment.price C J := by
  have hc : 0 ≤ C := le_trans (by positivity) hl
  have he (t : ℝ) : Moment.major C J t ^ 2 * ‖tTransform N t‖ =
      √N * (Moment.major C J t ^ 2 * ‖Moment2.wave (alpha N) t‖) := by
    rw [tTransform_abs hn,mul_left_comm]
  constructor
  · simp_rw [he]
    exact (Moment2.mixed_int ha hc hj).const_mul _
  · unfold tEnergy
    simp_rw [he]
    rw [integral_const_mul,mul_left_comm, mul_assoc (√(N:ℝ)) 2]
    exact mul_le_mul_of_nonneg_left (Moment2.two ha hj hl) (sqrt_nonneg _)
set_option maxHeartbeats 5000000 in
theorem tT8_T9_two (c : Cell) {D J B₁ C : ℝ} (ha : Band (alpha N)) (hn : 0 < N)
    (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : N.Coprime d) (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 d J B₁)
    (hL : 30*J ≤ C) (hC : B₁+J*log d ≤ C) :
    |c.tL N (residue N d) - c.tL N (reference d)| ≤
      c.b / 4 * c.cost N d * ((√(N:ℝ)*2) * Moment.price C J) := by
  have hp : 0 ≤ C := le_trans (add_nonneg hb (mul_nonneg hj (log_natCast_nonneg d))) hC
  have he := tKernel_energy_two ha hn hj hL
  have hl : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ Moment.major C J τ := by
    intro τ f hf χ hχ
    have hfd := Finset.mem_erase.mp hf
    have hd0 := (Nat.mem_divisors.mp hfd.2).2
    have hf0 : 0 < (f:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hfd.2
    have hfd' := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_divisors hfd.2)
    have hlog := log_le_log hf0 (by exact_mod_cast hfd' : (f:ℝ) ≤ d)
    refine (ht τ f hf χ hχ).trans ?_
    rw [log_mul hf0.ne' (by positivity),Moment.major]
    linarith only [hC,mul_le_mul_of_nonneg_left hlog hj]
  refine (c.tIntegrated ha hn hz hD hY hd hc (Moment.major_pos hp hj) hl he.1).trans ?_
  have := c.bpos
  exact mul_le_mul_of_nonneg_left he.2 (by unfold cost; positivity)
end Intervals.Rows.Ordered.Cell
namespace Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
section
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset
variable {c : Cell} {N d : ℕ} {H S G m y M t ratio : ℝ}
def adjustKernel (ratio : ℝ) (c : Cell) (N : ℕ) (H S : ℝ) (d : ℕ) := ratio * kernel c N H S d
theorem adjust_kernel_cost (hp : 0 ≤ ratio) (c : Cell) (N : ℕ) (S : ℝ) (hH : 0 ≤ H) :
    ModulusCost (adjustKernel ratio c N H S) := by
  have h := kernel_cost c N S hH
  refine ⟨fun d => mul_nonneg hp (h.pos d),
    fun p d hpd => mul_le_mul_of_nonneg_left (h.down p d hpd) hp, ?_⟩
  intro p d hpd
  unfold adjustKernel
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.up p d hpd) hp
theorem adjust_payment (hp : 0 < ratio) (hn : 0 < N) (hd : 0 < d) (hH : 0 ≤ H)
    (ht : t ≤ log N/2) (hm : 0 < m) (hM : ratio*m ≤ M)
    (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d) :
    1.00001 * (d * adjustKernel ratio c N H S d / M) ≤ debit H S G m y := by
  have hx := kernel_payment (S:=S) hn hd hH ht hm
    (show m ≤ M/ratio by rw [le_div_iff₀ hp,mul_comm]; exact hM) hg hk
  refine le_trans (le_of_eq ?_) hx
  have hm' : 0 < M := (mul_pos hp hm).trans_le hM
  unfold adjustKernel
  field_simp
open SpectralChen.Intervals SmoothingLimit
structure Rate (c : Cell) (H ratio : ℝ) : Prop where
  pos : 0 < ratio
  cap : ∀ d : ℕ, log d ≤ H/2 → ∃ J B₁ C : ℝ, 0 ≤ J ∧ 0 ≤ B₁ ∧ c.T5 d J B₁ ∧
    30*J ≤ C ∧ B₁+J*log d ≤ C ∧ 2 * Moment.price C J ≤ ratio * moment H
set_option maxHeartbeats 5000000 in
theorem Rate.control (hr : Rate c H ratio) (hL : 180 ≤ log N) (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : N.Coprime d)
    (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ H/2) :
    |c.tL N (Cell.residue N d) - c.tL N (Cell.reference d)| / ((N:ℝ)/6) ≤
      adjustKernel ratio c N H S d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  obtain ⟨J,B₁,C,hj,hb₁,ht,hLJ,hC,hprice⟩ := hr.cap d hd'
  have hm := c.tT8_T9_two (ChenTent.Late.band (ChenTent.Late.Near.large_nat hL)) hn hz hD hY hd hc hj hb₁ ht hLJ hC
  have hcost : c.cost N d ≤ √S + √(2*exp (c.b-2*c.Y)/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right (c.spacing_finite N)
      (by positivity : (0:ℝ) ≤ d))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * √S * √(2*exp (c.b-2*c.Y)/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * (2*Moment.price C J) * c.cost N d
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₂ : 0 ≤ 2 * Moment.price C J := by
    have : 0 ≤ C := le_trans (by positivity) hLJ
    unfold Moment.price
    positivity
  have h₃ := moment_nonneg hH'.le
  have h₄ := hr.pos
  refine le_trans (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) hprice h₂ (by positivity))
    hcost h₁ (by positivity)) ?_
  exact le_of_eq (by unfold adjustKernel kernel; ring)
end
section
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {ξ t H S G m M w C key ratio m₀ : ℝ}
namespace MidInput
variable (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G m₀ M)
include h r
set_option maxHeartbeats 5000000 in
theorem adjust_product_cost (hL : 180 ≤ log N) (haR : Rate c H ratio) (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ t) :
    ProductBound N (tReflection c N - tReflectedRef c N P) (A ++ I) (adjustKernel ratio c N H S) := by
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hp : ∀ p ∈ A ++ I, Nat.Prime p := fun p hm => (h.primes p (hs.subset hm)).1
  intro L hd hl ha'
  have hsub := List.Subset.trans hl hs.subset
  have hpr := fun p hm => hp p (hl hm)
  have hprod : L.prod ∣ (A ++ I).prod := by
    obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hd hl)
    rw [← hk.prod_eq]
    exact hj.prod_dvd_prod
  have hb : log L.prod ≤ H/2 := by
    have hle := Nat.le_of_dvd (list_primes_pos hp) hprod
    have hlp := list_primes_pos hpr
    have h₁ := list_primes_pos (J:=A) fun p hm => hp p (by simp [hm])
    have h₂ := list_primes_pos (J:=I) fun p hm => hp p (by simp [hm])
    have hl' := log_le_log (Nat.cast_pos.mpr hlp) (Nat.cast_le.mpr hle)
    rw [List.prod_append,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl'
    linarith only [hl',ht,r.time,r.height,r.within]
  have hdiv : L.prod ∣ Cell.P (exp ξ) := by
    have e : L.prod = ∏ p ∈ L.toFinset, p := by
      clear * - hd
      induction L with
      | nil => simp
      | cons p L ih =>
        obtain ⟨h,hn⟩ := List.nodup_cons.mp hd
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using h),ih hn]
    rw [e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hsub (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  have hc : N.Coprime L.prod := list_coprime fun p hm =>
    ((hpr p hm).coprime_iff_not_dvd.mpr (ha' p hm)).symm
  rw [tReflected_trace h.nodup hd hsub hpr ha',abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  exact haR.control hL h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc r.short r.height hb
set_option maxHeartbeats 5000000 in
theorem adjust_update (hL : 180 ≤ log N) (haR : Rate c H ratio) (hm : 0 < m) (hM : ratio*m ≤ M) {U : Bounds} (he : P ++ seven = J ++ I)
    (hc : Covers (tReflectedSample c N P key C) (M/0.2814) t w J I U) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t w J I (reprice w H S G m I U) := by
  let V : Bounds := fun k =>
    let x := 2^I.length / v I * debit H S G m (k*w)
    (x,x)
  have hH := c.bpos.le.trans r.height
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hp : ∀ (d : ℕ), 0 < d → ∀ k : ℕ, log I.prod ≤ k*w → k*w ≤ t - log d →
      1.00001 * 2 ^ I.length / v I * (d * adjustKernel ratio c N H S d / M) ≤
        Min.min (V k).1 (V k).2 := by
    intro d hd k _ hk
    simp only [V,min_self]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (adjust_payment (S:=S) haR.pos h.positive hd hH r.time hm hM r.gap hk)
      (by positivity : 0 ≤ 2^I.length / v I))
    exact le_of_eq (by ring)
  have hh := h.price (B:=V) (key:=key) r.length (fun _ => h.adjust_product_cost r hL haR he)
    (adjust_kernel_cost haR.pos.le _ _ _ hH) he hp
  intro A ha ha' k hk
  have hu := hc A ha ha' k hk
  unfold reprice
  split
  · rename_i hle
    have hx := hh A ha k hle hk
    exact ⟨le_min hu.1 hx.1,le_min hu.2 hx.2⟩
  · exact hu
end MidInput
variable {U : Bounds}
set_option maxHeartbeats 5000000 in
theorem adjust_reflected_head {c : Cell} {N : ℕ} {P : List ℕ} {ξ S G m M C key : ℝ}
    (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G m₀ M)
    (hL : 180 ≤ log N) (haR : Rate c H ratio) (hm : 0 < m) (hM : ratio*m ≤ M)
    (he : P ++ seven = J ++ I)
    (hh : Head 1.007 w H (13*H) (productPrice w H S G m) I U) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t w J I U := by
  have hcap := h.finite_product_cap (key:=key)
  exact hh.covers hcap.coeff (r.time.trans (by linarith only [r.within,r.height]))
    he hcap.odd hcap.cap_bound (h.product_seed r.height) (fun he hc => h.adjust_update r hL haR hm hM he hc)
end
end Resolvent.Finite
end SpectralChen
namespace ChenTent.TAux
open Finset Real ArithmeticFunction DirichletCharacter
open SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
open scoped Classical
variable {N X n d f : ℕ}
set_option maxHeartbeats 5000000 in
private lemma error_at (hx : 0 < X) (hd : 0 < d) (hdx : d ≤ X)
    (χ : DirichletCharacter ℂ d) (N t : ℕ) (heq : X = N/4) :
    ‖(clean N X t : ℂ) * χ t - (raw X t : ℂ) * χ.primitiveCharacter t‖ ≤
      (if ⌊(N:ℝ)/4⌋₊ < t ∧ t ≤ ⌊3*(N:ℝ)/4⌋₊ ∧ ¬t.Prime then 2*vonMangoldt t else 0) +
      (if t ∣ N then 2*vonMangoldt t else 0) := by
  have hpos : 0 ≤ 2 * vonMangoldt t := mul_nonneg (by norm_num) vonMangoldt_nonneg
  have hlo : 0 ≤ (if ⌊(N:ℝ)/4⌋₊ < t ∧ t ≤ ⌊3*(N:ℝ)/4⌋₊ ∧ ¬t.Prime then 2*vonMangoldt t else 0) :=
    ite_nonneg hpos le_rfl
  have hhi : 0 ≤ (if t ∣ N then 2*vonMangoldt t else 0) := ite_nonneg hpos le_rfl
  by_cases ht : tent X t = 0
  · simpa only [clean,raw,ht,mul_zero,ite_self,Complex.ofReal_zero,zero_mul,sub_self,norm_zero]
      using add_nonneg hlo hhi
  obtain ⟨hlt,hu⟩ := tent_support hx ht
  by_cases hc : t.Prime ∧ t.Coprime N
  · have hcd : t.Coprime d := hc.1.coprime_iff_not_dvd.mpr (fun h =>
      hlt.not_ge ((Nat.le_of_dvd hd h).trans hdx))
    have heq : χ.primitiveCharacter t = χ t := by
      simpa using χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hcd)
    rw [clean,ite_eq_left hc,heq,sub_self,norm_zero]
    exact add_nonneg hlo hhi
  have hw : 0 ≤ raw X t := mul_nonneg vonMangoldt_nonneg (tent_bounds hx t).1
  rw [clean,ite_eq_right hc,Complex.ofReal_zero,zero_mul,zero_sub,norm_neg,norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  refine (mul_le_of_le_one_right hw (χ.primitiveCharacter.norm_le_one _)).trans ?_
  have he : raw X t ≤ 2 * vonMangoldt t := by
    rw [raw,mul_comm]
    exact mul_le_mul_of_nonneg_right (tent_bounds hx t).2 vonMangoldt_nonneg
  by_cases hp : t.Prime
  · have hdiv : t ∣ N := by
      by_contra h
      exact hc ⟨hp,hp.coprime_iff_not_dvd.mpr h⟩
    rw [ite_eq_left hdiv]
    exact he.trans (le_add_of_nonneg_left hlo)
  · have hpos : ⌊(N:ℝ)/4⌋₊ < t := by
      have hf : (↑⌊(N:ℝ)/4⌋₊:ℝ) ≤ (N:ℝ)/4 := Nat.floor_le (by positivity)
      have ha : (N:ℝ) < 4*t := by exact_mod_cast (show N < 4*t by omega)
      exact_mod_cast (show (↑⌊(N:ℝ)/4⌋₊:ℝ) < (t:ℝ) by linarith only [hf,ha])
    have hb : 4*(t:ℝ) ≤ 3*N := by exact_mod_cast (show 4*t ≤ 3*N by omega)
    have hle : t ≤ ⌊3*(N:ℝ)/4⌋₊ := Nat.le_floor (by linarith only [hb])
    rw [ite_eq_left (And.intro hpos (And.intro hle hp))]
    exact he.trans (le_add_of_nonneg_right hhi)
set_option maxHeartbeats 5000000 in
theorem clean_cost (hL : 106 ≤ Real.log N) (hn : 0 < N) (hx : 0 < X) (hd : 0 < d) (hdx : d ≤ X)
    (χ : DirichletCharacter ℂ d) (heq : X = N/4) :
    ‖transform N (clean N X) χ - transform N (raw X) χ.primitiveCharacter‖ ≤
      1.426 * √N + 2 * Real.log N := by
  have hpow := ChenLoghat.Correction.clipped_power_cost hn (by linarith only [hL])
  have hdiv : ∑ t ∈ (range N).filter (fun t => t ∣ N), vonMangoldt t ≤ Real.log N := by
    rw [← vonMangoldt_sum]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro t ht
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ht).2,hn.ne'⟩
  rw [transform,transform,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ => error_at hx hd hdx χ N t heq)).trans ?_)
  rw [sum_add_distrib,← sum_filter,← sum_filter,← mul_sum,← mul_sum]
  linarith only [hpow,hdiv]
end ChenTent.TAux
namespace SignedReflection
namespace Packets.HalfLine.TFinite
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
section
open SpectralChen.Intervals.Rows.Quadratic.Local
variable {N d q b : ℕ} {H z : ℝ} {P I K J : List ℕ}
def weight (N n : ℕ) : ℝ := ChenTent.clean N (N/4) n / 3
set_option maxHeartbeats 5000000 in
lemma support [NeZero d] (hL : 106 ≤ log N) (hd : (d:ℝ) ≤ √N) :
    Support N d (weight N) := by
  have hn := ChenTent.Middle.size hL
  have hdx : d ≤ N/4 := by
    have hs : √N ≤ ((N/4:ℕ):ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hu : (N:ℝ) ≤ 4*((N/4:ℕ):ℝ)+3 := by exact_mod_cast (show N ≤ 4*(N/4)+3 by omega)
      have hl : (10:ℝ) ≤ ((N/4:ℕ):ℝ) := by exact_mod_cast (show 10 ≤ N/4 by omega)
      nlinarith only [hu,hl]
    exact_mod_cast hd.trans hs
  intro n _ he
  have hc : ChenTent.clean N (N/4) n ≠ 0 := by
    intro h
    exact he (by simp [weight,h])
  obtain ⟨hp,_,_,_,_⟩ := ChenTent.clean_support (by omega) hc
  have ht : ChenTent.tent (N/4) n ≠ 0 := fun h => hc (by simp [ChenTent.clean,ChenTent.raw,h])
  have hx := (ChenTent.tent_support (by omega : 0 < N/4) ht).1
  exact hp.coprime_iff_not_dvd.mpr fun hv => hx.not_ge
    ((Nat.le_of_dvd (NeZero.pos d) hv).trans hdx)
set_option maxHeartbeats 5000000 in
theorem observe (hc : q.Coprime J.prod) (hJ : J.Nodup)
    (hp : ∀ p ∈ J, Nat.Prime p) (ha : ∀ p ∈ J, ¬p ∣ N) :
    average N q (joint N I J) =
      ap N (q*J.prod) (masked N I (weight N)) / ((N:ℝ)/6) := by
  unfold average ap
  rw [sum_div]
  change (∑ n ∈ range N, (if q ∣ N-n then weight N n /
    ((N:ℝ)/6) else 0) * joint N I J (SpectralChen.Resolvent.residue N n)) = _
  refine sum_congr rfl fun n hn => ?_
  rw [joint,bits,hit_prod (mem_range.mp hn) hJ hp ha]
  have hm : q * J.prod ∣ N-n ↔ q ∣ N-n ∧ J.prod ∣ N-n :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hq : q ∣ N-n
  · by_cases hj : J.prod ∣ N-n <;> simp [hm,hq,hj,masked,div_mul_eq_mul_div]
  · simp [hm,hq]
end
section
variable {N q k : ℕ} {P : List ℕ} {z t w : ℝ} {U : Bounds}
set_option maxHeartbeats 5000000 in
lemma tMask {n : ℕ} (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (he : Even N) (hn : n < N) (hc : n.Coprime N) :
    (∀ p ∈ P ++ seven, p ∣ N ∨ ¬ p ∣ N-n) ↔ rough z (N-n) := by
  constructor
  · intro h p hm
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have hno := tNoCommon hn hc hp hd
    have hne : p ≠ 2 := by rintro rfl; exact hno (even_iff_two_dvd.mp he)
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    exact lt_of_not_ge fun hz =>
      ((h p ((hcover p).mpr ⟨hp,h3,hz⟩)).resolve_left hno) hd
  · intro h p hm
    obtain ⟨hp,_,hz⟩ := (hcover p).mp hm
    exact Or.inr fun hd => (h p (hp.mem_primeFactors hd (by omega))).not_ge hz
set_option maxHeartbeats 5000000 in
theorem tPrime_root (hL : 106 ≤ log N)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) (he : Even N) :
    average N q (prefixMask N (P ++ seven)) =
      tS N z q / ((N:ℝ)/6) := by
  have hn : 100000 ≤ N := (Early.above (by linarith only [hL] : 21 < log N)).le
  unfold average tS
  rw [rows,sum_div,sum_filter]
  change (∑ n ∈ range N, (if q ∣ N-n then (ChenTent.clean N (N/4) n / 3) / ((N:ℝ)/6)
    else 0) * prefixMask N (P ++ seven) (residue N n)) = _
  refine sum_congr rfl fun n hm => ?_
  have hn' := mem_range.mp hm
  rw [mask_value _ hn',ChenTent.clean]
  by_cases hp : n.Prime
  · by_cases hc : n.Coprime N
    · by_cases ht : ChenTent.tent (N/4) n = 0
      · simp [ht,ChenTent.raw,Cell.tWeight]
      obtain ⟨hl,hu⟩ := ChenTent.tent_support (by omega : 0 < N/4) ht
      have ha : 53 < n := by omega
      have hb : 1 < N-n := by omega
      have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [ite_eq_left (show n.Prime ∧ n.Coprime N from ⟨hp,hc⟩)]
      by_cases hr : rough z (N-n)
      · have hh := (tMask hcover he hn' hc).mpr hr
        have hs : n.Prime ∧ n.Coprime N ∧ (Window.first = Window.first → 53 < n) ∧
            (Window.first ≠ Window.tail → 1 < N-n) ∧ (∀ p ∈ (N-n).primeFactors, z < (p:ℝ)) :=
          ⟨hp,hc,fun _ => ha,fun _ => hb,hr⟩
        rw [ite_eq_left hh,mul_one,ite_eq_left hs]
        by_cases hd : q ∣ N-n
        · simp only [ite_eq_left hd,ChenTent.raw,Cell.tWeight,
            ArithmeticFunction.vonMangoldt_apply_prime hp]
          rw [←mul_div_assoc]
        · simp only [ite_eq_right hd,zero_div]
      · have hh := mt (tMask hcover he hn' hc).mp hr
        rw [ite_eq_right hh,mul_zero,ite_eq_right (fun h => hr h.2.2.2.2)]
    · simp [hc]
  · simp [hp]
set_option maxHeartbeats 5000000 in
theorem prime_identity (hn : 4 ≤ N) (hL : 106 ≤ log N) (he : Even N) (hq : 0 < q)
    (hP : (P++seven).Nodup)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    tS N z q * (q.totient : ℝ) = B .first N z *
      (1 + value (data N q z P) 1 (P++seven) []) := by
  have hv := v_pos (I:=P) fun p hp => ((hcover p).mp (by simp [hp])).2.1
  have hV := V_pos N z
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hfac : (data N q z P).factor [] =
      q.totient / ((V N z / v (P ++ seven)) * (1:ℝ)) * 1 := rfl
  simp only [value,E,SpectralChen.SignedStep.measure,hfac]
  simp only [data,mul_one,LinearMap.sub_apply,packet,B]
  rw [tPrime_root hL hcover he,reference_value hP hcover]
  field_simp
  ring
set_option maxHeartbeats 5000000 in
theorem prime_reading (hn : 4 ≤ N) (hL : 106 ≤ log N) (he : Even N) (hq : 0 < q)
    (hP : (P++seven).Nodup)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hc : Covers (data N q z P) 1 t w [] (P++seven) U)
    (hk : k*w ≤ t - log q) :
    B .first N z * (1 - (U k).2) / q.totient ≤ tS N z q ∧
    tS N z q ≤ B .first N z * (1 + (U k).1) / q.totient := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_iff₀ hφ,le_div_iff₀ hφ,prime_identity hn hL he hq hP hcover]
  obtain ⟨hu,hd⟩ := hc [] (by simp) (by simp) k (by
    simpa [Fits,Sample.logProduct,data] using hk)
  have h := (B_pos hn .first z).le
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hd]) h,
    mul_le_mul_of_nonneg_left (by linarith only [hu]) h⟩
end
end Packets.HalfLine.TFinite
namespace Reciprocal.S09.Middle
namespace Restart310
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Packets.HalfLine.TFinite
def setup : OpeningGroup := ⟨310,400,16,3201,318854853617829,6305039478318696,11904,256,5328730941332315,509299⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP3 setup).verified false = true := by decide +kernel
def p := job (zP3 setup) false
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p352:CPX p:=by
 have h:=prep p320 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p384:CPX p:=by
 have h:=prep p352 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p416:CPX p:=by
 have h:=prep p384 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p448:CPX p:=by
 have h:=prep p416 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p480:CPX p:=by
 have h:=prep p448 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p494:CPX p:=by
 have h:=prep p480 14
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q512:CPX q:=by
 have h:=prep q448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q512 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q576 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q672:CPX q:=by
 have h:=prep q640 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q704:CPX q:=by
 have h:=prep q672 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q736:CPX q:=by
 have h:=prep q704 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q768:CPX q:=by
 have h:=prep q736 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q800:CPX q:=by
 have h:=prep q768 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q832:CPX q:=by
 have h:=prep q800 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q864:CPX q:=by
 have h:=prep q832 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q896:CPX q:=by
 have h:=prep q864 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q900:CPX q:=by
 have h:=prep q896 4
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 1 39680 0x904ae9
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 570 976 true block0 :=
  restart p352.ok q640.ok (by decide +kernel)
def block1:=openRows 7 39824 0xd04b030c042ff0c042fb0b002f70b00af40b00af00b002ec
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 570 976 true block1 :=
  restart p352.ok q672.ok (by decide +kernel)
def block2:=openRows 1 41120 0xe00307
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b2 : RowsOK setup 570 976 true block2 :=
  restart p384.ok q672.ok (by decide +kernel)
def block3:=openRows 7 41344 0x1100b2b1100b2611003201000b1b0f003160f043110f0030c
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b3 : RowsOK setup 570 976 true block3 :=
  restart p384.ok q704.ok (by decide +kernel)
def block4:=openRows 3 43136 0x150433e14003371204b31
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b4 : RowsOK setup 570 976 true block4 :=
  restart p384.ok q736.ok (by decide +kernel)
def block5:=openRows 1 44080 0x1504345
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b5 : RowsOK setup 570 976 true block5 :=
  restart p416.ok q736.ok (by decide +kernel)
def block6:=openRows 5 44416 0x1a0436b1900b62180435a17043531604b4c
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b6 : RowsOK setup 570 976 true block6 :=
  restart p416.ok q768.ok (by decide +kernel)
def block7:=openRows 1 46336 0x1b04373
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b7 : RowsOK setup 570 976 true block7 :=
  restart p416.ok q800.ok (by decide +kernel)
def block8:=openRows 2 46768 0x1d043861c04b7c
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b8 : RowsOK setup 570 976 true block8 :=
  restart p448.ok q800.ok (by decide +kernel)
def block9:=openRows 3 47680 0x20003a41f04b991e0038f
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b9 : RowsOK setup 570 976 true block9 :=
  restart p448.ok q832.ok (by decide +kernel)
def block10:=openRows 1 49168 0x21003ae
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b10 : RowsOK setup 570 976 true block10 :=
  restart p448.ok q864.ok (by decide +kernel)
def block11:=openRows 2 49696 0x2404bc42200bb9
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b11 : RowsOK setup 570 976 true block11 :=
  restart p480.ok q864.ok (by decide +kernel)
def block12:=openRows 1 50816 0x1800bd0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b12 : RowsOK setup 570 976 true block12 :=
  restart p480.ok q896.ok (by decide +kernel)
def table := (((block0 ++ (block1 ++ block2)) ++ (block3 ++ (block4 ++ block5))) ++ ((block6 ++ (block7 ++ block8)) ++ ((block9 ++ block10) ++ (block11 ++ block12))))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 570 976 true table = true :=
  (((b0.join (b1.join b2)).join (b3.join (b4.join b5))).join ((b6.join (b7.join b8)).join ((b9.join b10).join (b11.join b12)))).entire p494.ok q900.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end Restart310
namespace Restart600
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Packets.HalfLine.TFinite
def setup : OpeningGroup := ⟨600,1200,4,2401,318854853617829,6305039478318696,23040,256,5328730941332315,4⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP3 setup).verified false = true := by decide +kernel
def p := job (zP3 setup) false
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p224:CPX p:=by
 have h:=prep p192 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p224 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p288:CPX p:=by
 have h:=prep p256 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p288 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p352:CPX p:=by
 have h:=prep p320 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p384:CPX p:=by
 have h:=prep p352 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p409:CPX p:=by
 have h:=prep p384 25
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q352:CPX q:=by
 have h:=prep q320 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q352 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q416:CPX q:=by
 have h:=prep q384 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q416 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q480:CPX q:=by
 have h:=prep q448 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q512:CPX q:=by
 have h:=prep q480 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q544:CPX q:=by
 have h:=prep q512 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q544 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q608:CPX q:=by
 have h:=prep q576 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q608 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q672:CPX q:=by
 have h:=prep q640 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q704:CPX q:=by
 have h:=prep q672 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q734:CPX q:=by
 have h:=prep q704 30
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 12 76800 0x2c11192280e98f280918c2803988241a985240e982240297f201697d200397a200d1771c1e9751c05173
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 428 753 true block0 :=
  restart p192.ok q352.ok (by decide +kernel)
def block1:=openRows 4 83584 0x301d1a2300119e300919a300d196
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 428 753 true block1 :=
  restart p192.ok q384.ok (by decide +kernel)
def block2:=openRows 3 86656 0x341a9af38051aa34169a6
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b2 : RowsOK setup 428 753 true block2 :=
  restart p224.ok q384.ok (by decide +kernel)
def block3:=openRows 7 89216 0x44029d244079cd40051c740039c23c1a9bd3c129b83c069b3
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b3 : RowsOK setup 428 753 true block3 :=
  restart p224.ok q416.ok (by decide +kernel)
def block4:=openRows 1 96320 0x481e9d8
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b4 : RowsOK setup 428 753 true block4 :=
  restart p224.ok q448.ok (by decide +kernel)
def block5:=openRows 4 97472 0x540e9f254069eb4c1e9e550091de
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b5 : RowsOK setup 428 753 true block5 :=
  restart p256.ok q448.ok (by decide +kernel)
def block6:=openRows 4 102656 0x640ea10601920860012005c0d1f9
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b6 : RowsOK setup 428 753 true block6 :=
  restart p256.ok q480.ok (by decide +kernel)
def block7:=openRows 3 108800 0x6c0522a6c1d2216819219
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b7 : RowsOK setup 428 753 true block7 :=
  restart p288.ok q512.ok (by decide +kernel)
def block8:=openRows 3 113920 0x8005246781aa3c7006a33
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b8 : RowsOK setup 428 753 true block8 :=
  restart p288.ok q544.ok (by decide +kernel)
def block9:=openRows 1 119680 0x8409251
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b9 : RowsOK setup 428 753 true block9 :=
  restart p320.ok q544.ok (by decide +kernel)
def block10:=openRows 2 121792 0x8c1d2678806a5c
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b10 : RowsOK setup 428 753 true block10 :=
  restart p320.ok q576.ok (by decide +kernel)
def block11:=openRows 2 126208 0x941ea7f9011273
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b11 : RowsOK setup 428 753 true block11 :=
  restart p320.ok q608.ok (by decide +kernel)
def block12:=openRows 1 130880 0x9c02a8b
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b12 : RowsOK setup 428 753 true block12 :=
  restart p352.ok q608.ok (by decide +kernel)
def block13:=openRows 2 133376 0xa8092a6a419298
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b13 : RowsOK setup 428 753 true block13 :=
  restart p352.ok q640.ok (by decide +kernel)
def block14:=openRows 2 138688 0xb412ac2ac12ab4
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b14 : RowsOK setup 428 753 true block14 :=
  restart p352.ok q672.ok (by decide +kernel)
def block15:=openRows 1 144320 0xc002ad1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b15 : RowsOK setup 428 753 true block15 :=
  restart p384.ok q672.ok (by decide +kernel)
def block16:=openRows 2 147392 0xbc1baf1c8052e1
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b16 : RowsOK setup 428 753 true block16 :=
  restart p384.ok q704.ok (by decide +kernel)
def table := ((((block0 ++ block1) ++ (block2 ++ block3)) ++ ((block4 ++ block5) ++ (block6 ++ block7))) ++ (((block8 ++ block9) ++ (block10 ++ block11)) ++ ((block12 ++ block13) ++ (block14 ++ (block15 ++ block16)))))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 428 753 true table = true :=
  ((((b0.join b1).join (b2.join b3)).join ((b4.join b5).join (b6.join b7))).join (((b8.join b9).join (b10.join b11)).join ((b12.join b13).join (b14.join (b15.join b16))))).entire p409.ok q734.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end Restart600
end Reciprocal.S09.Middle
end SignedReflection
end
