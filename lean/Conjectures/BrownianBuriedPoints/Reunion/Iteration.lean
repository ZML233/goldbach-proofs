import Conjectures.BrownianBuriedPoints.Reunion.MeanGain
import Conjectures.BrownianBuriedPoints.Reunion.Pressure

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open OrderedVisitsKoebe
noncomputable section
namespace Atlas

def join (O A : Atlas) : Atlas where
  U := O.U ∩ O.inn ⁻¹' A.U
  op := O.dIn.continuousOn.isOpen_inter_preimage O.op A.op
  sub := inter_subset_left.trans O.sub
  out := O.out ∘ A.out
  inn := A.inn ∘ O.inn
  dOut := O.dOut.comp A.dOut (fun _ h => A.sub (A.outTo h))
  dIn := A.dIn.comp (O.dIn.mono inter_subset_left) (fun _ h => h.2)
  outTo := by
    intro z hz
    have h := A.sub (A.outTo hz)
    exact ⟨O.outTo h,show O.inn (O.out (A.out z)) ∈ A.U by rw [O.left _ h];exact A.outTo hz⟩
  inTo := fun _ h => A.inTo h.2
  left := by
    intro z hz
    simp only [Function.comp_apply,O.left _ (A.sub (A.outTo hz)),A.left _ hz]
  right := by
    intro z hz
    simp only [Function.comp_apply,A.right _ (show O.inn z ∈ A.U from hz.2),O.right _ hz.1]

def unit : Atlas where
  U := disk
  op := open_disk
  sub := Subset.rfl
  out := id
  inn := id
  dOut := differentiableOn_id
  dIn := differentiableOn_id
  outTo := fun _ h => h
  inTo := fun _ h => h
  left := fun _ _ => rfl
  right := fun _ _ => rfl

def rotate {x : ℂ} (hx : x ∈ circ) := unit.twist one_circ hx
lemma rotate_center {x : ℂ} (hx : x ∈ circ) : (rotate hx).out 0 = 0 := by
  simp [rotate,unit,twist]

def rad (O : Atlas) := ‖deriv O.out 0‖
lemma rad_pos (O : Atlas) : 0 < O.rad := by
  have h := O.deriv_inv (O.outTo zero_disk)
  rw [O.left _ zero_disk] at h
  exact norm_pos_iff.mpr fun he => by simp [he] at h

lemma quarter (O : Atlas) : ball (O.out 0) (O.rad/4) ⊆ O.U := by
  have h := koebe_quarter_ball_subset O.dOut O.out_inj zero_disk
  rw [← O.image_disk]
  simpa only [disk,rad,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one,
    one_div,div_eq_inv_mul] using h

lemma rad_lower {O : Atlas} {r : ℝ} (hr : 0 < r) (h : ball (O.out 0) r ⊆ O.U) : r ≤ O.rad := by
  rw [← O.image_disk] at h
  simpa only [rad,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,one_mul] using
    (schwarz_ball_bounds O.dOut O.out_inj zero_disk hr h).1

lemma rotate_rad {x : ℂ} (hx : x ∈ circ) : (rotate hx).rad = 1 := by
  rw [rad,rotate,unit.twist_deriv]
  simp [unit]

lemma shrink (O : Atlas) (hc : O.out 0 = 0) {z : ℂ} (h : 8*‖z‖ ≤ O.rad) :
    z ∈ O.U ∧ ‖O.inn z‖ ≤ 1/2 := by
  have hr : 0 < O.rad/4 := by have := O.rad_pos; positivity
  have hz : z ∈ ball (O.out 0) (O.rad/4) := by
    rw [hc,mem_ball,dist_zero_right]; linarith
  have hu := O.quarter hz
  refine ⟨hu,?_⟩
  have hq := O.quarter
  rw [← O.image_disk] at hq
  have hh := (schwarz_ball_bounds O.dOut O.out_inj zero_disk hr hq).2 z hz
  have hi : Function.invFunOn O.out disk z = O.inn z := by
    have he := O.out_inj.leftInvOn_invFunOn (O.inTo hu)
    rw [O.right _ hu] at he
    exact he
  change ‖diskMobius (-0) (Function.invFunOn O.out disk z)‖ ≤ _ at hh
  rw [hi,hc] at hh
  simp only [neg_zero,diskMobius,add_zero,map_zero,zero_mul,div_one,sub_zero] at hh
  exact hh.trans ((div_le_iff₀ hr).mpr (by linarith))

lemma join_step (O : Atlas) (s : Height) (k : ℝ) :
    (O.join (s.stepMap k)).out 0 = O.out 0 ∧
    (O.join (s.stepMap k)).rad = O.rad*(1-s.d^2) := by
  change O.out ((s.stepMap k).out 0) = _ ∧
    ‖deriv (O.out ∘ (s.stepMap k).out) 0‖ = _
  rw [deriv_comp 0 (O.out_diff ((s.stepMap k).sub ((s.stepMap k).outTo zero_disk)))
    ((s.stepMap k).out_diff zero_disk),s.step_zero,norm_mul,s.step_deriv]
  exact ⟨rfl,rfl⟩

end Atlas

structure Resident (O : Atlas) (L : Lane) (V : Set ℂ) (y : ℂ) : Prop where
  center : O.out (L.A.out 0) = y
  inside : ∀ z ∈ disk, z ∈ L.A.U ↔ O.out z ∈ V

namespace Resident
variable {O : Atlas} {L M : Lane} {V : Set ℂ} {y : ℂ} {s : Height} {k t : ℝ}

lemma coord (h : Resident O L V y) : O.inn y = L.A.out 0 := by
  rw [← h.center,O.left _ (L.A.sub (L.A.outTo zero_disk))]

lemma next (h : Resident O L V y) (hl : Link L.A M.A s k t) :
    Resident (O.join (s.stepMap k)) M V y ∧
    (O.join (s.stepMap k)).U ⊇ O.U \ V ∧
    ((O.join (s.stepMap k)).join M.A).rad = (O.join L.A).rad*t := by
  obtain ⟨f,hf,h0,hd,he,h1,h2,h3⟩ := hl
  let S := s.stepMap k
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change O.out ((s.stepMap k).out (M.A.out 0)) = y
    rw [h1 _ zero_disk,h0,h.center]
  · intro z hz
    change z ∈ M.A.U ↔ O.out (S.out z) ∈ V
    rw [← h.inside _ (S.sub (S.outTo hz))]
    refine ⟨fun ha => ?_,h2 _ hz⟩
    rw [← M.A.right z ha]
    exact (h1 _ (M.A.inTo ha)).symm ▸ L.A.outTo (hf (M.A.inTo ha))
  · intro z hz
    refine ⟨hz.1,h3 _ (O.inTo hz.1) (fun ha => hz.2 ?_)⟩
    simpa only [O.right _ hz.1] using (h.inside _ (O.inTo hz.1)).mp ha
  · have hh : ((O.join S).join M.A).out =ᶠ[𝓝 (0:ℂ)] (O.join L.A).out ∘ f := by
      filter_upwards [open_disk.mem_nhds zero_disk] with z hz using congrArg O.out (h1 _ hz)
    have hh' : DifferentiableAt ℂ (O.join L.A).out (f 0) := by
      rw [h0]; exact (O.join L.A).out_diff zero_disk
    change ((O.join S).join M.A).rad = _
    rw [Atlas.rad,hh.deriv_eq,deriv_comp _ hh' hd,norm_mul,h0,he]
    rfl

lemma protects (h : Resident O L V y) (ho : O.out 0 = 0) {b : ℝ} (hb : 0 < b)
    (h₁ : ball y b ⊆ V) (h₂ : b ≤ ‖y‖) (h₃ : 8*‖y‖ ≤ O.rad) :
    b ≤ (O.join L.A).rad ∧ ‖L.A.out 0‖ ≤ 1/2 := by
  refine ⟨Atlas.rad_lower hb ?_,by rw [← h.coord]; exact (O.shrink ho h₃).2⟩
  change ball (O.out (L.A.out 0)) b ⊆ _
  rw [h.center]
  intro z hz
  have hu : z ∈ O.U := by
    apply O.quarter
    rw [ho,mem_ball,dist_zero_right]
    linarith [mem_ball.mp hz,dist_triangle z y 0,dist_zero_right z,dist_zero_right y]
  exact ⟨hu,(h.inside _ (O.inTo hu)).mpr (by rw [O.right _ hu];exact h₁ hz)⟩
end Resident
end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

lemma charge_bounds (x : ℝ) : 1 ≤ charge x ∧ |x| ≤ charge x ∧ |x| *|x| ≤ charge x := by
  unfold charge
  have he : |x|^2 = x^2 := sq_abs x
  exact ⟨by nlinarith,by nlinarith [sq_nonneg (|x|-1)],by nlinarith⟩

lemma charge_strength {c d z : ℝ} (h : 0 < c+d) (hz : 1 ≤ z) :
    strength c d z ^ 3 * (charge c * charge d * z^2) = c+d ∧
      1 ≤ charge c * charge d * z^2 ∧ strength c d z ≤ 2 := by
  have hc := charge_bounds c
  have hd := charge_bounds d
  have h1 : 1 ≤ charge c*charge d := one_le_mul_of_one_le_of_one_le hc.1 hd.1
  have h2 : charge c*charge d ≤ charge c * charge d*z^2 :=
    le_mul_of_one_le_right (by linarith) (one_le_pow₀ hz)
  have h3 := h1.trans h2
  have h4 : strength c d z ^ 3 * (charge c * charge d * z^2) = c+d := by
    rw [strength_cube h.le,div_mul_cancel₀ _ (by linarith)]
  refine ⟨h4,h3,?_⟩
  have h5 : c ≤ charge c*charge d :=
    ((le_abs_self _).trans hc.2.1).trans (le_mul_of_one_le_right (charge_pos _).le hd.1)
  have h6 : d ≤ charge c*charge d :=
    ((le_abs_self _).trans hd.2.1).trans (le_mul_of_one_le_left (charge_pos _).le hc.1)
  by_contra! h7
  have h8 := pow_lt_pow_left₀ h7 (by norm_num) (by decide : 3 ≠ 0)
  nlinarith only [h2,h3,h4,h5,h6,mul_lt_mul_of_pos_right h8 (show 0 < charge c*charge d*z^2 by linarith)]

lemma active_bound {c d z θ : ℝ} (h : 0 < c+d) (hz : 1 ≤ z) (ht : 0 < θ)
    (hf : θ ≤ strength c d z) :
    |c| ≤ 2/θ^3 ∧ |d| ≤ 2/θ^3 ∧ θ^3 ≤ c+d := by
  obtain ⟨he,h1,_⟩ := charge_strength h hz
  have ha := (pow_le_pow_left₀ ht.le hf 3)
  have hl : θ^3 * (charge c*charge d*z^2) ≤ c+d :=
    (mul_le_mul_of_nonneg_right ha (by linarith)).trans_eq he
  have hc := charge_bounds c
  have hd := charge_bounds d
  have h2 := le_mul_of_one_le_right (mul_pos (charge_pos c) (charge_pos d)).le
    (one_le_pow₀ hz (n := 2))
  have hm := (mul_le_mul_of_nonneg_left h2 (pow_nonneg ht.le 3)).trans hl
  have h3 : θ^3 ≤ c+d := (le_mul_of_one_le_right (by positivity) h1).trans hl
  have he' (x y : ℝ) (hp : θ^3 * (charge x*charge y) ≤ x+y) : |x| ≤ 2/θ^3 := by
    have hx := charge_bounds x
    have hy := charge_bounds y
    have hxy : |x| *|y| ≤ charge x*charge y :=
      mul_le_mul hx.2.1 hy.2.1 (abs_nonneg _) (charge_pos _).le
    have hxx := hx.2.2.trans (le_mul_of_one_le_right (charge_pos _).le hy.1)
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (mul_pos (charge_pos x) (charge_pos y))
    have h4 := mul_le_mul_of_nonneg_left hp (abs_nonneg x)
    have h5 := mul_le_mul_of_nonneg_left
      (add_le_add (le_abs_self x) (le_abs_self y)) (abs_nonneg x)
    linarith only [h4,h5,hxx,hxy]
  exact ⟨he' _ _ hm,he' _ _ (by rw [mul_comm (charge d),add_comm d];exact hm),h3⟩

structure Parameters (a ε δ θ b : ℝ) (s : Height) : Prop where
  angular : Angular a ε s
  advance : ∀ L : Lane, L.A.Omits b → ‖L.A.out 0‖ ≤ 1/2 →
    ∀ z ≥ (1:ℝ), θ ≤ strength L.c L.d z → Advance L s δ

lemma active_step {a ε δ θ b : ℝ} (hd : 0 < δ) (ht : 0 < θ) (hb : 0 < b)
    (ha : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (0:ℝ) 1,
      (jac u x)^((3:ℝ)/2) * (weight ε (step u x (speed u x)) +
        weight ε (step u x (-speed u x))) ≤ 2 * (1-u)^a * weight ε x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s : Height, s.d = t → Parameters a ε δ θ b s := by
  have hu : Tendsto (fun t : ℝ => t^2) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_pow (by decide : 2 ≠ 0)] using h0.pow 2
    filter_upwards [self_mem_nhdsWithin] with t ht' using (sq_pos_of_pos (show 0 < t from ht') : 0 < t^2)
  filter_upwards [hu.eventually ha,
    step_uniform hd (pow_pos ht 3) (by positivity : 0 < 2/θ^3) hb] with t h₁ h₂
  rintro s rfl
  refine ⟨h₁,fun L hn hp z hz hf => ?_⟩
  obtain ⟨hc,hd',hs⟩ := active_bound L.pos hz ht hf
  exact h₂ s rfl L hn hp hc hd' hs

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ComplexConjugate ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube
noncomputable section

def three (μ : Measure Ω) := μ.prod (μ.prod μ)
instance three_prob (μ : Measure Ω) [IsProbabilityMeasure μ] : IsProbabilityMeasure (three μ) := by
  unfold three; infer_instance

def pass (U : Set ℂ) (c y : ℂ) (f : Ω) : Prop :=
  ∃ t : ℝ, 0 < t ∧ 1 ≤ ‖LandingAux.Y y f t/c‖ ∧
    ∀ s ∈ Ico 0 t, LandingAux.Y y f s/c ∈ U

def travels (U : Set ℂ) (c o : ℂ) (f : Trio) :=
  pass U c 0 f.1 ∧ pass U c 0 f.2.1 ∧ pass U c o f.2.2

lemma travels_mono {U V : Set ℂ} {c o : ℂ} {f : Trio} (h : travels U c o f) (hs : U ⊆ V) :
    travels V c o f := by
  have hm {y : ℂ} {g : Ω} (h : pass U c y g) : pass V c y g := by
    obtain ⟨t,ht,hh,h'⟩ := h
    exact ⟨t,ht,hh,fun s hs' => hs (h' s hs')⟩
  exact ⟨hm h.1,hm h.2.1,hm h.2.2⟩

variable {P : Measure F} [IsProbabilityMeasure P]

lemma triple_budget (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {O : Atlas} (ho : O.out 0 = 0) {c o : ℂ} (hc : c ≠ 0)
    (hs : 8*‖o/c‖ ≤ O.rad) {ε m : ℝ} (he : 0 < ε) (hp : Price ε O.out m) :
    ∃ g : Trio → ℝ, Integrable g (three (P.prod P)) ∧ (∀ f, 0 ≤ g f) ∧
      (∫ f, g f ∂(three (P.prod P))) ≤ 2 * (costFactor ε * m)^3 ∧
      ∀ f, travels O.U c o f → 2 ≤ g f := by
  let μ := P.prod P
  let ν := three μ
  let S := O.survive c 0 ×ˢ O.survive c 0 ×ˢ O.survive c o
  let T := toMeasurable ν S
  have hm : MeasurableSet T := measurableSet_toMeasurable _ _
  refine ⟨T.indicator (fun _ => (2:ℝ)),(integrable_const _).indicator hm,?_,?_,?_⟩
  · intro f
    exact indicator_nonneg (fun _ _ => by norm_num) _
  · have h1 := O.shrink ho (z := (0:ℂ)/c) (by simpa using O.rad_pos.le)
    have h2 := O.shrink ho hs
    have h3 := Atlas.price_bound hB hc h1.1 h1.2 he hp
    have h4 := Atlas.price_bound hB hc h2.1 h2.2 he hp
    rw [integral_indicator_const _ hm,smul_eq_mul]
    change (ν (toMeasurable ν S)).toReal * 2 ≤ _
    rw [measure_toMeasurable]
    change (μ.prod (μ.prod μ)).real S * 2 ≤ _
    rw [show S = _ from rfl,measureReal_prod_prod,measureReal_prod_prod,mul_comm _ 2,
      pow_succ',pow_two]
    have hi : 0 ≤ costFactor ε*m := measureReal_nonneg.trans h3
    exact mul_le_mul_of_nonneg_left (mul_le_mul h3
      (mul_le_mul h3 h4 measureReal_nonneg hi) (mul_nonneg measureReal_nonneg measureReal_nonneg)
      hi) (by norm_num)
  intro f hf
  exact le_of_eq (indicator_of_mem (show f ∈ T from subset_toMeasurable ν S hf)
    (fun _ => (2:ℝ))).symm

def pay (O : Atlas) (L : Lane) (r : ℝ) :=
  strength L.c L.d ((O.join L.A).rad/r)

structure Eligible (O : Atlas) (L : Lane) (V : Set ℂ) (y : ℂ) (b R r : ℝ) : Prop where
  atPole : Resident O L V y
  omits : L.A.Omits b
  center : ‖y‖ ≤ R
  pos : 0 < r
  small : r ≤ ‖y‖
  safe : ball y r ⊆ V

lemma Eligible.next {O : Atlas} {L M : Lane} {V : Set ℂ} {y : ℂ} {b R r : ℝ}
    {c o : ℂ} {f : Trio} {s : Height} {k t : ℝ}
    (h : Eligible O L V y b R r) (hf : travels (O.U \ V) c o f)
    (hl : Link L.A M.A s k t) :
    Eligible (O.join (s.stepMap k)) M V y b R r ∧
    travels ((O.join (s.stepMap k)).U \ V) c o f ∧
    pay (O.join (s.stepMap k)) M r =
      strength M.c M.d ((O.join L.A).rad/r*t) := by
  obtain ⟨hc,hi,hd⟩ := h.atPole.next hl
  refine ⟨⟨hc,link_omits hl h.omits,h.center,h.pos,h.small,h.safe⟩,
    travels_mono hf (fun _ hz => ⟨hi hz,hz.2⟩),?_⟩
  rw [pay,hd,div_mul_eq_mul_div]

lemma Eligible.good {O : Atlas} {L : Lane} {V : Set ℂ} {y : ℂ} {b R r : ℝ}
    (h : Eligible O L V y b R r) (ho : O.out 0 = 0) (hR : 8*R ≤ O.rad) :
    1 ≤ (O.join L.A).rad/r ∧ ‖L.A.out 0‖ ≤ 1/2 := by
  obtain ⟨h1,h2⟩ := h.atPole.protects ho h.pos h.safe h.small (by linarith [h.center])
  exact ⟨(one_le_div h.pos).mpr h1,h2⟩

def Fee (μ : Measure Ω) (c o : ℂ) (O : Atlas) (b R θ D M : ℝ) :=
  ∃ g : Trio → ℝ, Integrable g (three μ) ∧ (∀ f, 0 ≤ g f) ∧
    (∫ f, g f ∂(three μ)) ≤ M ∧
    ∀ f L V y r, Eligible O L V y b R r → travels (O.U \ V) c o f →
      D * pay O L r ≤ g f + θ

set_option maxHeartbeats 1200000 in
lemma iterate (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {c o : ℂ} (hc : c ≠ 0) {R : ℝ} (hs : ‖o/c‖ ≤ R)
    {a ε δ θ b D q : ℝ} {s : Height} (h : Parameters a ε δ θ b s)
    (he : 0 < ε) (ht : 0 < θ) (hD : 0 < D) (hD₁ : D ≤ 1) (hD₂ : D ≤ 1-δ*s.d^2)
    (hq : (1-s.d^2)^a < q)
    (n : ℕ) {O : Atlas} (ho : O.out 0 = 0) {m : ℝ} (hp : Price ε O.out m)
    (hr : 8*R ≤ O.rad*(1-s.d^2)^n) :
    Fee (P.prod P) c o O b R θ (D^n) (2*(costFactor ε*m)^3*q^n) := by
  have h0 : 0 < 1-s.d^2 := sub_pos.mpr s.sq_lt
  have h1 : 1-s.d^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hq0 := (Real.rpow_pos_of_pos h0 a).trans hq
  induction n generalizing O m with
  | zero =>
    rw [pow_zero,mul_one] at hr
    obtain ⟨g,hg,hg0,hgi,hgf⟩ := triple_budget hB ho hc (by linarith : 8*‖o/c‖ ≤ O.rad) he hp
    rw [pow_zero,pow_zero,mul_one]
    refine ⟨g,hg,hg0,hgi,?_⟩
    intro f L V y r hh hf
    rw [one_mul]
    exact (charge_strength L.pos (hh.good ho hr).1).2.2.trans
      ((hgf f (travels_mono hf sdiff_subset)).trans (le_add_of_nonneg_right ht.le))
  | succ n ih =>
    have hr' := hr.trans (mul_le_of_le_one_right O.rad_pos.le (pow_le_one₀ h0.le h1))
    have hi : ∀ k : ℝ, (O.join (s.stepMap k)).out 0 = 0 ∧
        8*R ≤ (O.join (s.stepMap k)).rad*(1-s.d^2)^n := by
      intro k
      rw [(O.join_step s k).1,(O.join_step s k).2,ho,mul_assoc,← pow_succ']
      exact ⟨rfl,hr⟩
    obtain ⟨u,v,hu,hv,huv⟩ := s.price_next he h.angular (show 2*(1-s.d^2)^a < 2*q by linarith) hp
    obtain ⟨g,hg,hg0,hgi,hgf⟩ := ih (hi variance).1 hu (hi variance).2
    obtain ⟨j,hj,hj0,hji,hjf⟩ := ih (hi (-variance)).1 hv (hi (-variance)).2
    refine ⟨fun f => (1/2)*(g f+j f),(hg.add hj).const_mul _,
      fun f => mul_nonneg (by norm_num) (add_nonneg (hg0 _) (hj0 _)),?_,?_⟩
    · rw [integral_const_mul,integral_add hg hj,pow_succ q n]
      have hw := mul_le_mul_of_nonneg_left huv (show 0 ≤ costFactor ε^3*q^n by
        unfold costFactor; positivity)
      linarith only [hgi,hji,hw]
    intro f L V y r hh hf
    obtain ⟨hz,hy⟩ := hh.good ho hr'
    rcases lt_or_ge (pay O L r) θ with hl|hl
    · have hd := mul_le_of_le_one_left (strength_nonneg (z := (O.join L.A).rad/r) L.pos.le)
        (pow_le_one₀ hD.le hD₁ (n := n+1))
      exact (hd.trans hl.le).trans (le_add_of_nonneg_left
        (mul_nonneg (by norm_num) (add_nonneg (hg0 _) (hj0 _))))
    obtain ⟨U,W,t,_,hU,hW,hUW⟩ := h.advance L hh.omits hy _ hz hl
    obtain ⟨hU₁,hU₂,hU₃⟩ := hh.next hf hU
    obtain ⟨hW₁,hW₂,hW₃⟩ := hh.next hf hW
    have h2 := add_le_add (hgf f _ _ _ _ hU₁ hU₂) (hjf f _ _ _ _ hW₁ hW₂)
    rw [hU₃,hW₃,← mul_add] at h2
    have h3 := (mul_le_mul_of_nonneg_left
      (hUW _ (zero_lt_one.trans_le hz)) (pow_nonneg hD.le n)).trans h2
    have h4 : 2*D*pay O L r ≤ 2*(1-δ*s.d^2)*pay O L r :=
      mul_le_mul_of_nonneg_right (by linarith) (strength_nonneg L.pos.le)
    have h5 := (mul_le_mul_of_nonneg_left h4 (pow_nonneg hD.le n)).trans h3
    rw [pow_succ]
    linarith only [h5]

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

-- SPDX-License-Identifier: Apache-2.0

open Set Metric Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ComplexConjugate ENNReal NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open ExcursionsBrownianBase AvoidanceRotationalTube
noncomputable section

lemma discount_step {a e ε δ θ b : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (ht : 0 < θ)
    (hb : 0 < b) (hea : e+δ < a)
    (ha : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ x ∈ Icc (0:ℝ) 1,
      (jac u x)^((3:ℝ)/2) * (weight ε (step u x (speed u x)) +
        weight ε (step u x (-speed u x))) ≤ 2 * (1-u)^a * weight ε x) :
    ∃ s : Height, Parameters a ε δ θ b s ∧ 1/2 < 1-s.d^2 ∧
      (1-s.d^2)^δ ≤ 1-δ*s.d^2 ∧ (1-s.d^2)^a < (1-s.d^2)^(e+δ) := by
  obtain ⟨t,hs,ht₁,ht₂⟩ := ((active_step hd ht hb ha).and
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))))).exists
  change t < 1/2 at ht₂
  let s : Height := ⟨t,ht₁,by linarith⟩
  have h1 : 1/2 < 1-t^2 := by nlinarith
  have h2 : 1-t^2 < 1 := sub_lt_self _ (sq_pos_of_pos ht₁)
  have h3 := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ -(t^2)) hd.le hd'
  rw [← sub_eq_add_neg,mul_neg,← sub_eq_add_neg] at h3
  exact ⟨s,hs s rfl,h1,h3,Real.rpow_lt_rpow_of_exponent_gt (by linarith : 0 < 1-t^2) h2 hea⟩

def Award (μ : Measure Ω) (c o : ℂ) (b R M : ℝ) :=
  ∃ g : Trio → ℝ, Integrable g (three μ) ∧ (∀ f, 0 ≤ g f) ∧
    (∫ f, g f ∂(three μ)) ≤ M ∧
    ∀ f (L : Lane), L.A.Omits b → ‖L.A.out 0‖ ≤ R →
      travels (disk \ L.A.U) c o f → strength L.c L.d 4 ≤ g f

lemma unit_pay {L : Lane} {b R : ℝ}
    (hb : 0 < b) (hn : L.A.Omits b) (hy : ‖L.A.out 0‖ ≤ R) :
    Eligible Atlas.unit L L.A.U (L.A.out 0) b R (L.A.rad/4) ∧
    pay Atlas.unit L (L.A.rad/4) = strength L.c L.d 4 := by
  have hr := L.A.rad_pos
  refine ⟨⟨⟨rfl,fun _ _ => Iff.rfl⟩,hn,hy,by positivity,?_,L.A.quarter⟩,?_⟩
  · by_contra! h
    have h₀ := L.A.quarter (show (0:ℂ) ∈ ball (L.A.out 0) (L.A.rad/4) by simpa using h)
    have h' := hn _ (L.A.inTo h₀)
    rw [L.A.right _ h₀,norm_zero] at h'
    linarith
  change strength _ _ (L.A.rad / (L.A.rad/4)) = _
  rw [show L.A.rad / (L.A.rad/4) = 4 by field_simp]

lemma fee_award {μ : Measure Ω} [IsProbabilityMeasure μ] {c o : ℂ}
    {b R θ D M : ℝ} (hb : 0 < b) (ht : 0 < θ) (hd : 0 < D)
    (hf : Fee μ c o Atlas.unit b R θ D M) :
    Award μ c o b R ((M+θ)/D) := by
  obtain ⟨g,hg,hg0,hi,h⟩ := hf
  refine ⟨fun f => (g f+θ)/D,(hg.add (integrable_const _)).div_const _,
    fun _ => div_nonneg (add_nonneg (hg0 _) ht.le) hd.le,?_,?_⟩
  · rw [integral_div,integral_add hg (integrable_const _),integral_const,
      probReal_univ,one_smul]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  intro f L hn hy htr
  obtain ⟨he,hp⟩ := unit_pay (L := L) hb hn hy
  rw [← hp,le_div_iff₀ hd,mul_comm]
  exact h f _ _ _ _ he htr

lemma Award.weaken {μ : Measure Ω} {c o : ℂ} {b R M M' : ℝ}
    (h : Award μ c o b R M) (hle : M ≤ M') : Award μ c o b R M' := by
  obtain ⟨g,hg,hg0,hi,hp⟩ := h
  exact ⟨g,hg,hg0,hi.trans hle,hp⟩

lemma decay_budget {e δ ρ R C : ℝ} {n : ℕ}
    (he : 0 < e) (hd : 0 < δ) (hr : 1/2 < ρ) (hp : 0 < R)
    (hc : 0 ≤ C) (hn : ρ^(n+1) < 8*R) (hn' : 8*R ≤ ρ^n) :
    (C*(ρ^(e+δ))^n+(8*R)^(e+δ))/(ρ^δ)^n ≤ ((C+1)*16^e)*R^e := by
  have h0 : 0 < ρ := by linarith
  have h₁ : ρ^n ≤ 16*R := by
    rw [pow_succ] at hn
    nlinarith [pow_pos h0 n]
  have h₂ := Real.rpow_le_rpow (by positivity) hn' (add_pos he hd).le
  have h₃ := Real.rpow_le_rpow (pow_pos h0 n).le h₁ he.le
  have hrp (a : ℝ) : (ρ^a)^n = (ρ^n)^a := by
    rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_natCast_mul h0.le,mul_comm]
  rw [hrp,hrp,div_le_iff₀ (by positivity)]
  rw [Real.rpow_add (pow_pos h0 n)] at h₂ ⊢
  rw [Real.mul_rpow (by norm_num) hp.le] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (C+1)*(ρ^n)^δ by positivity)
  linarith only [h₂,h₄]

variable {P : Measure F} [IsProbabilityMeasure P]
theorem award_bound (hB : IsBrownianReal (fun t (x : F) => x t) P)
    {e : ℝ} (he : 0 < e) (he' : e < xi) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c o : ℂ} {b R : ℝ}, c ≠ 0 → 0 < b → 0 < R → 8*R ≤ 1 →
      ‖o/c‖ ≤ R → Award (P.prod P) c o b R (C*R^e) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt xi_bounds.1 he')
  obtain ⟨h1,h2⟩ := max_lt_iff.mp ha
  obtain ⟨δ,hd,hd'⟩ := exists_between (lt_min zero_lt_one (sub_pos.mpr h2))
  obtain ⟨hd1,hd2⟩ := lt_min_iff.mp hd'
  obtain ⟨ε,hε,h⟩ := angular_estimate h1.le ha'
  let M := 2*(costFactor ε*baseCost ε)^3
  have hM : 0 < M := by unfold M costFactor baseCost; positivity
  refine ⟨(M+1)*16^e,by positivity,?_⟩
  intro c o b R hc hb hR hR' hs
  have ht : 0 < (8*R)^(e+δ) := by positivity
  obtain ⟨s,hp,hr,hD,hq⟩ := discount_step hd hd1.le ht hb (by linarith : e+δ < a) h
  have h0 := sub_pos.mpr s.sq_lt
  have hρ : 1-s.d^2 < 1 := sub_lt_self _ (sq_pos_of_pos s.pos)
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one (by positivity) hR' h0 hρ
  have h1' : (1-s.d^2)^δ ≤ 1 := Real.rpow_le_one h0.le hρ.le hd.le
  have hi : Price ε Atlas.unit.out (baseCost ε) := initial_price hε (fun _ _ => rfl)
  have hrad : Atlas.unit.rad = 1 := by simp [Atlas.rad,Atlas.unit]
  have hf := iterate hB hc hs hp hε ht (Real.rpow_pos_of_pos h0 δ) h1' hD hq n rfl hi
    (by rwa [hrad,one_mul])
  exact (fee_award hb ht (pow_pos (Real.rpow_pos_of_pos h0 δ) _) hf).weaken
    (decay_budget he hd hr hR hM.le hn hn')

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end
