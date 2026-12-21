import Conjectures.Bsd.LfunctionRational.Part100
import Conjectures.Bsd.LfunctionRational.Part101
import Conjectures.Bsd.LfunctionRational.Part102
import Conjectures.Bsd.LfunctionRational.Part103
import Conjectures.Bsd.LfunctionRational.Part104
import Conjectures.Bsd.LfunctionRational.Part105
import Conjectures.Bsd.LfunctionRational.Part80
import Conjectures.Bsd.LfunctionRational.Part91
import Conjectures.Bsd.LfunctionRational.Part92
import Conjectures.Bsd.LfunctionRational.Part93
import Conjectures.Bsd.LfunctionRational.Part94
import Conjectures.Bsd.LfunctionRational.Part96
import Conjectures.Bsd.LfunctionRational.Part97
import Conjectures.Bsd.LfunctionRational.Part98

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.LT.Arch.Pin -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Pin




lemma no_return {f : ℝ → ℝ} (fc : Continuous f) (ft : Tendsto f atTop (𝓝 0))
    (peak : ∀ x, 0 ≤ f x → (∀ᶠ y in 𝓝 x, f y ≤ f x) → ∀ᶠ y in 𝓝 x, f y = f x)
    {a b : ℝ} (hab : a ≤ b) (hb : 0 ≤ f b) : f b ≤ f a := by
  obtain ⟨x,hx,m⟩ : ∃ x ∈ Ici a, IsMaxOn f (Ici a) x := by
    by_cases h : ∃ t, a ≤ t ∧ 0 < f t
    · obtain ⟨t,ht,tp⟩ := h
      obtain ⟨u,hu⟩ := eventually_atTop.mp (ft.eventually (eventually_lt_nhds tp))
      have tu : t < u := lt_of_not_ge fun h ↦ (hu t h).false
      obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMaxOn (s := Icc a u)
        ⟨t,ht,tu.le⟩ fc.continuousOn
      refine ⟨x,hx.1, fun y hy ↦ ?_⟩
      rcases le_total y u with h | h
      · exact m ⟨hy,h⟩
      · exact (hu y h).le.trans (m ⟨ht,tu.le⟩)
    · push Not at h
      exact ⟨b,hab, fun y hy ↦ (h y hy).trans hb⟩
  obtain ⟨y,⟨⟨hy,yx⟩,e⟩,l⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq fc continuous_const)).exists_isMinOn
      (s := Icc a x ∩ {y | f y = f x}) ⟨x,⟨hx,le_rfl⟩,rfl⟩ continuousOn_id
  change f y = f x at e
  have bnd : f b ≤ f y := e.symm ▸ m hab
  rcases hy.eq_or_lt with h|h
  · rwa [h]
  · have p := peak y (hb.trans bnd) ((eventually_gt_nhds h).mono fun z hz ↦
      (m hz.le).trans (le_of_eq e.symm))
    obtain ⟨z,⟨fz,hz⟩,zy⟩ := (show ∀ᶠ z in 𝓝[<] y, (f z = f y ∧ a < z) ∧ z < y from
      (eventually_nhdsWithin_of_eventually_nhds (p.and (eventually_gt_nhds h))).and
        self_mem_nhdsWithin).exists
    exact False.elim <| zy.not_ge (l ⟨⟨hz.le,zy.le.trans yx⟩,fz.trans e⟩)

def d (x : ℝ) : GL2 ℂ := tri 0 x 0

lemma continuous_d : Continuous d :=
  continuous_def.mpr fun U hU =>
    (show Continuous (fun x : ℝ => (((0 : ℝ), x), (0 : ℂ))) from
      (continuous_const.prodMk continuous_id).prodMk continuous_const).isOpen_preimage _
      (tri_continuous.isOpen_preimage U hU)

def flip : GL2 ℂ := diagA (-1)

lemma flip_mem : flip ∈ orth ℂ := orth_diagA _ (by simp)

lemma flip_tri (z t : ℝ) (u) :
    flip * tri z t u = tri z t (-u) * flip := by
  apply GL2.ext <;> simp [flip,tri_a,tri_b,tri_c,tri_d]

lemma d_tri (x z t : ℝ) (u) : d x * tri z t u = tri z (x+t) u := by simp [d,tri_mul]

lemma globe_d (x : ℝ) : globe (d x) = Real.exp (x/2) := by
  simpa [d] using globe_tri 0 x (0:ℂ) (one_mem _)

structure Good (ψ : AddChar ℂ ℂ) (W : GL2 ℂ → ℂ) : Prop where
  psi : Continuous ψ
  norm (x) : ‖ψ x‖ = 1
  cont : Continuous W
  bound : ∃ C, ∀ g, ‖W g‖ ≤ C
  uni (u g) : W (upper u * g) = ψ u * W g
  center (z g) : W (scalar (ray ℂ z) * g) = W g
  fixed (h : Knob) : h.complex.act W = W

variable {ψ : AddChar ℂ ℂ} {W : GL2 ℂ → ℂ}

def ratio (W : GL2 ℂ → ℂ) (c : ℂ) (x : ℝ) : ℝ :=
  (c * W (d x)).re / Real.exp (x/2)

namespace Good
variable (h : Good ψ W)
include h

lemma rotate (g : GL2 ℂ) {k : GL2 ℂ} (hk : k ∈ orth ℂ) : W (g*k) = W g := by
  obtain ⟨b⟩ := knobs_exist
  rw [← h.fixed b, b.complex_act_rotate h.cont _ hk]

lemma triangular (z t : ℝ) (u) :
    W (tri z t u) = ψ ((ray ℂ t : ℂ) * u) * W (d t) := by
  have e : tri z t u = upper ((ray ℂ t : ℂ) * u) * (scalar (ray ℂ z) * d t) := by
    simp [d, scalar_mul_tri, upper_mul_tri, ray_neg]
  rw [e, h.uni, h.center]

lemma ratio_cont (c) : Continuous (ratio W c) :=
  (Complex.continuous_re.comp (continuous_const.mul (h.cont.comp continuous_d))).div
    (by fun_prop) (fun _ ↦ Real.exp_ne_zero _)

lemma ratio_top (c) : Tendsto (ratio W c) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.bound
  have t : Tendsto (fun x : ℝ ↦ Real.exp (x/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  refine squeeze_zero_norm' (.of_forall fun x ↦ ?_) (t.const_div_atTop (‖c‖*C))
  rw [Real.norm_eq_abs, ratio, abs_div, abs_of_pos (Real.exp_pos _)]
  refine div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans ?_) (Real.exp_pos _).le
  rw [norm_mul]
  gcongr; exact hC _

lemma peak (c : ℂ) (x : ℝ) (hx : 0 ≤ ratio W c x)
    (hp : ∀ᶠ y in 𝓝 x, ratio W c y ≤ ratio W c x) :
    ∀ᶠ y in 𝓝 x, ratio W c y = ratio W c x := by
  let F := fun g ↦ (ratio W c x : ℂ) * globe (d x * g) -
    (c/2) * (W (d x * g) + W (d x * flip * g))
  have gw := continuous_globe
  have cw := h.cont
  have hg : Continuous (fun g => globe (d x * g)) := gw.comp (continuous_const.mul continuous_id)
  have h1 : Continuous (fun g => (ratio W c x : ℂ) * globe (d x * g)) := continuous_const.mul hg
  have h2a : Continuous (fun g => W (d x * g)) := cw.comp (continuous_const.mul continuous_id)
  have h2b : Continuous (fun g => W (d x * flip * g)) := cw.comp (continuous_const.mul continuous_id)
  have h2s : Continuous (fun g => W (d x * g) + W (d x * flip * g)) := h2a.add h2b
  have h2 : Continuous (fun g => (c / 2) * (W (d x * g) + W (d x * flip * g))) := continuous_const.mul h2s
  have fc : Continuous F := h1.sub h2
  have form (z t : ℝ) (u) (k) (hk : k ∈ orth ℂ) :
      (F (tri z t u * k)).re = (ratio W c x -
        (ψ ((ray ℂ (x+t) : ℂ) * u)).re * ratio W c (x+t)) * Real.exp ((x+t)/2) := by
    unfold F
    rw [← mul_assoc (d x), d_tri, globe_tri _ _ _ hk, h.rotate _ hk,
      ← mul_assoc, h.rotate _ hk, mul_assoc, flip_tri, ← mul_assoc,
      d_tri, h.rotate _ flip_mem, h.triangular, h.triangular, mul_neg,
      ψ.map_neg_eq_inv, Complex.inv_eq_conj (h.norm _), ← add_mul, Complex.add_conj]
    have e (r : ℝ) (z : ℂ) : (c/2) * (((2*r : ℝ):ℂ) * z) = (r:ℂ) * (c*z) := by
      push_cast; ring
    rw [e, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re,
      sub_mul, mul_assoc _ (ratio W c (x+t))]
    unfold ratio
    rw [div_mul_cancel₀ _ (Real.exp_ne_zero _)]
  have axis (t : ℝ) :
      (F (d t)).re = (ratio W c x - ratio W c (x+t)) * Real.exp ((x+t)/2) := by
    simpa [d] using form 0 t 0 1 (one_mem _)
  have zero (b : Knob) : (sphere.out b F).re = 0 := by
    have : sphere.out b F = F 1 := by
      change b.complex F = _
      unfold F
      rw [Amp.eval_sub _ h1 h2,
        Amp.eval_left _ _ hg,
        Amp.eval_left _ _ h2s,
        Amp.eval_add _ h2a h2b, ← Amp.act_eq, ← Amp.act_eq,
        ← Amp.act_eq, b.globe_fixed, h.fixed]
      simp only [mul_one]
    rw [this, ← show d 0 = 1 from tri_zero, axis, add_zero, sub_self, zero_mul]
  let cosine := fun p : ℝ × ℂ ↦ (ψ ((ray ℂ (x+p.1) : ℂ) * p.2)).re
  have local_le : ∀ᶠ p : ℝ × ℂ in 𝓝 (0,0), cosine p * ratio W c (x+p.1) ≤ ratio W c x := by
    have cs : Continuous cosine :=
      Complex.continuous_re.comp (h.psi.comp
        ((Units.continuous_val.comp (ray_continuous.comp (continuous_const.add continuous_fst))).mul
          continuous_snd))
    have tx : Tendsto (fun p : ℝ × ℂ ↦ x+p.1) (𝓝 (0,0)) (𝓝 x) := by
      simpa using! ((continuous_const (y := x)).add continuous_fst).tendsto (0,(0:ℂ))
    filter_upwards [cs.continuousAt.eventually
      (eventually_gt_nhds (show 0 < cosine (0,0) by simp [cosine])), tx.eventually hp]
      with p cp hy
    have le : cosine p ≤ 1 := (Complex.re_le_norm _).trans_eq (h.norm _)
    exact (mul_le_mul_of_nonneg_left hy cp.le).trans (mul_le_of_le_one_left hx le)
  have tube := tri_tube _ local_le
  have b : ∀ᶠ v in 𝓝 (2:ℝ), ∀ g ∈ pos ℂ, radial g = v → 0 ≤ (sphere.α g * F g).re := by
    filter_upwards [tube] with v hv g hg e
    obtain ⟨z,t,u,k,hk,rfl⟩ := exists_tri_rots hg
    rw [radial_mul_orth _ hk.1] at e
    rw [show sphere.α _ = 1 from rfl, one_mul, form _ _ _ _ hk.1]
    exact mul_nonneg (sub_nonneg.mpr (hv _ _ _ e)) (Real.exp_pos _).le
  have p := sphere_rich.probe F fc zero 2 le_rfl b
  have t : Tendsto (fun y ↦ radial (d (y-x))) (𝓝 x) (𝓝 2) := by
    have t : Continuous (fun y ↦ radial (d (y-x))) := radial_continuous.comp (continuous_d.comp (continuous_id.sub continuous_const))
    simpa [d,tri_zero,radial_one] using t.tendsto x
  filter_upwards [t.eventually p] with y py
  have r := py (d (y-x)) (depth_tri ..) rfl
  change (1 * F _).re = 0 at r
  rw [one_mul, axis, add_sub_cancel] at r
  exact (sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_right (Real.exp_ne_zero _))).symm

lemma zero_axis (h0 : W 1 = 0) (x : ℝ) : W (d x) = 0 := by
  by_contra hx
  let c := (Real.exp (x/2) : ℂ) / W (d x)
  have eq : ratio W c x = 1 := by
    unfold ratio c
    rw [div_mul_cancel₀ _ hx, Complex.ofReal_re, div_self (Real.exp_ne_zero _)]
  have eq0 (c) : ratio W c 0 = 0 := by simp [ratio, d, tri_zero, h0]
  rcases le_total 0 x with l|l
  · have b := no_return (h.ratio_cont c) (h.ratio_top c) (h.peak c) l (eq.symm ▸ zero_le_one)
    rw [eq, eq0] at b
    norm_num at b
  · have b := no_return (h.ratio_cont (-c)) (h.ratio_top (-c)) (h.peak (-c)) l (eq0 _).ge
    have : ratio W (-c) x = -1 := by simp only [← eq, ratio, neg_mul, Complex.neg_re, neg_div]
    rw [eq0, this] at b
    linarith

lemma zero (h0 : W 1 = 0) : W = 0 := by
  funext g
  obtain ⟨z,t,u,k,hk,rfl⟩ := exists_tri_rots (mem_pos_complex g)
  rw [h.rotate _ hk.1, h.triangular, h.zero_axis h0, mul_zero]
  rfl

end Good
end Pin



theorem pin {ψ : AddChar ℂ ℂ} {W : GL2 ℂ → ℂ}
    (hc : Continuous ψ) (hn : ∀ x, ‖ψ x‖ = 1)
    (hw : Continuous W) (hb : ∃ C, ∀ g, ‖W g‖ ≤ C)
    (hu : ∀ u g, W (upper u * g) = ψ u * W g)
    (hz : ∀ z g, W (scalar (ray ℂ z) * g) = W g)
    (hk : ∀ h : Knob, h.complex.act W = W)
    (h0 : W 1 = 0) : W = 0 :=
  Pin.Good.zero (ψ := ψ) ⟨hc,hn,hw,hb,hu,hz,hk⟩ h0

end Arch
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Signal -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

lemma post_commutes {v : Place K} {y} (hy : v.readG y = 1) (x) :
    Commute (v.postG x) y := by
  refine Rooted.ext ?_
  change ∀ w : Place K, w.readG _ = w.readG _
  intro w
  rw [map_mul, map_mul]
  obtain rfl|ne := eq_or_ne w v
  · rw [hy, mul_one, one_mul]
  · rw [Place.readG_postG_of_ne ne, one_mul, mul_one]

namespace Singer

lemma vv_complex (hf : Singer S 1 t f) (ac : AllComplex K)
    (v : Spot K none) {x} (hx : v.place.readG x = 1) (hz : voice f x = 0)
    (y) : voice f (v.place.postG y * x) = 0 := by
  let e := (v.cplxG (ac v)).symm
  let p := v.place
  let c := (v.cplx (ac v)).symm
  let ψ := Ade.ψ.compAddMonoidHom (p.send.toAddMonoidHom.comp c.toAddMonoidHom)
  let W (g) := voice f (p.postG (e g) * x)
  suffices W = 0 by
    obtain ⟨g, rfl⟩ := e.surjective y; exact congrFun this g
  have cv := continuous_voice hf.continuous
  have cc : Continuous c := by
    refine Isometry.continuous (fun z w => ?_)
    rw [← v.cplx_isometry (ac v) (c z) (c w)]; simp only [c, RingEquiv.apply_symm_apply]
  have ce : Continuous e := map_continuous _
  refine Arch.pin (ψ := ψ) ((Ade.continuous_ψ).comp (p.continuous_send.comp cc))
    (fun x => Ade.norm_ψ _) (cv.comp ((p.continuous_postG.comp ce).mul continuous_const)) ?_ ?_ ?_ ?_ (by simpa [W])
  · obtain ⟨b, h⟩ := voice_bound hf.continuous hf.bounded
    exact ⟨b, fun g => h _⟩
  · intro z g
    have hu : e (upper z) = upper (c z) := map_upper c.toRingHom z
    unfold W; rw [map_mul, map_mul, hu, Place.postG_upper, mul_assoc, hf.vv_upper]
    rfl
  · intro z g
    have hu (z) : e (scalar z) = scalar (Units.map c.toRingHom z) := map_scalar c.toRingHom z
    unfold W
    rw [map_mul, map_mul, hu, Place.postG_scalar, mul_assoc, (scalar_commute ..).eq, hf.vv_center,
      MonoidHom.one_apply, one_mul]
  · intro h; funext g
    have H := congrFun (hf.vv_fixed (hf.knob v h)) (p.postG (e g)*x)
    rw [h.ade_complex _ (ac v), Amp.act, Amp.push_apply _ (by exact p.continuous_postG.comp ce)
      (by exact cv.comp (continuous_const.mul continuous_id))] at H
    unfold W Amp.act
    rw [← H]
    refine congrArg h.complex (funext fun z => ?_)
    dsimp only
    rw [map_mul, map_mul, mul_assoc, (post_commutes hx _).eq, ← mul_assoc]

lemma vv_local {W : Amp (GL2 (Ade K))} (hf : Singer S ω t f)
    (h : W.Local (badPlaces K S))
    {x} (hx : Rooted (badPlaces K S)ᶜ x) (g) :
    W.act (fun y => voice f (y*x)) g = voice (W.act f) (g*x) := by
  rw [voice_act _ hf.continuous]
  have C := continuous_voice hf.continuous
  refine h.within (by exact C.comp (by fun_prop)) (by exact C.comp (by fun_prop)) ?_
  intro y hy
  dsimp only
  rw [mul_assoc, (hx.commute hy disjoint_compl_left).eq.symm, ← mul_assoc]

lemma vv_pin {W : Amp (GL2 (Ade K))} (hf : Singer S ω t f)
    (pad : Pad S W) (wf : W.act f = f)
    {x} (hx : Rooted (badPlaces K S)ᶜ x)
    {u} (hu : Rooted (badPlaces K S) (diagA u))
    (ne : voice f (diagA u * x) ≠ 0) :
    Amp.point (diagA u) * W = W := by
  refine (pad.pin (f := fun y => voice f (y*x))
    ((continuous_voice hf.continuous).comp (by fun_prop)) (fun y g => by rw [mul_assoc, hf.vv_upper])
    hu).resolve_left ?_
  rwa [hf.vv_local pad.rooted hx, wf]

lemma after_pad {W : Amp (GL2 (Ade K))} (hf : Singer S ω t f)
    (wf : W.act f = f) {g} (pg : Amp.point g * W = W) :
    (Amp.point g).act f = f := by
  rw [← wf, ← Amp.mul_act _ _ hf.continuous, pg]

lemma vv_slide {W : Amp (GL2 (Ade K))} (hf : Singer S ω t f)
    (pad : Pad S W) (wf : W.act f = f)
    {x} (hx : Rooted (badPlaces K S)ᶜ x)
    {u} (hu : Rooted (badPlaces K S) (diagA u))
    (ne : voice f (diagA u * x) ≠ 0) :
    voice f (diagA u * x) = voice f x := by
  rw [(hu.commute hx disjoint_compl_right).eq,
    ← Amp.point_act _ (continuous_voice hf.continuous),
    hf.vv_fixed (hf.after_pad wf (hf.vv_pin pad wf hx hu ne))]

lemma launch {W : ℕ → Amp (GL2 (Ade K))} (hf : Singer S ω t f)
    (pads : Pads S W)
    {x} (hx : Rooted (badPlaces K S)ᶜ x) (ne : voice f x ≠ 0) :
    ∀ᶠ n in atTop, Attuned S ω t (W n) := by
  have H : Tendsto (fun n => voice ((W n).act f) x) atTop (𝓝 (voice f x)) := by
    have := pads.limit (f := fun y => voice f (y*x))
      ((continuous_voice hf.continuous).comp (by fun_prop)) (fun y g => by rw [mul_assoc, hf.vv_upper])
    rw [one_mul] at this
    refine this.congr (fun n => ?_)
    simpa [Amp.act] using hf.vv_local (pads.pad n).rooted hx 1
  filter_upwards [H.eventually_ne ne] with n hn
  refine ⟨_, hf.act (pads.pad n).rooted, fun h => hn ?_, ?_⟩
  · rw [h, voice_zero]; rfl
  · rw [← Amp.mul_act _ _ hf.continuous, (pads.pad n).idem]
end Singer
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Echo -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

variable {p : Primes}

lemma upper_echo {v : Place K} {g} {u} (e : v.readG g = diagA u) (x) :
    g * v.postG (upper x) = upper (v.send (u.val*x)) * g := by
  rw [← v.postG_upper]
  refine Ade.ext_readG ?_
  intro w
  rw [map_mul, map_mul]
  obtain rfl|ne := eq_or_ne w v
  · rw [Place.readG_postG, Place.readG_postG, e]
    apply GL2.ext <;> simp
  · rw [Place.readG_postG_of_ne ne, Place.readG_postG_of_ne ne, mul_one, one_mul]

namespace Singer
variable (hf : Singer S ω t f) (hp : p ∈ S) (good : Good K p) (v : Spot K (some p))
include hf hp good

lemma vv_integral {x u} (e : v.place.readG x = diagA u)
    (ne : voice f x ≠ 0) : ‖u.val‖ ≤ 1 := by
  refine (good.conductor v _).mp ?_
  intro y hy
  have h := hf.vv_ball hp v x (upper y) (Spot.upper_mem_ballG.mpr hy)
  rw [upper_echo e, hf.vv_upper, Place.ψ_send] at h
  exact mul_left_eq_self₀.mp h |>.resolve_right ne

lemma vv_recur {x u} (e : v.place.readG x = diagA u)
    (hu : ‖u.val‖ ≤ 1) :
    v.rootQ * (t p v * voice f x) =
      v.size * voice f (x * diagA v.P) + ω v.P * voice f (x * (diagA v.P)⁻¹) := by
  have h := v.T_act good (continuous_voice hf.continuous)
    (hf.vv_fixed (hf.sph p hp v)) x
  have sum (y) (hy : y ∈ v.reps) :
      voice f (x * v.place.postG (upper y) * diagA v.P) = voice f (x * diagA v.P) := by
    rw [upper_echo e, mul_assoc, hf.vv_upper, Place.ψ_send]
    have : v.place.ψ (u.val*y) = 1 := (good.conductor v _).mpr hu _ (v.reps_norm hy)
    rw [this, one_mul]
  rw [Finset.sum_congr rfl sum, Finset.sum_const, nsmul_eq_mul, v.card_reps good, hf.vv_tone p hp,
    Pi.smul_apply, smul_eq_mul] at h
  rw [h, mul_inv_cancel_left₀ v.rootQ_ne_zero,
    ← hf.vv_center, mul_assoc, ← diagA_mul_diagD, inv_mul_cancel_left]

lemma vv_good {x} (hx : v.place.readG x = 1) (hz : voice f x = 0) (z : v.Fˣ) :
    voice f (x * v.place.postG (diagA z)) = 0 := by
  let y (a : v.Fˣ) := x * v.place.postG (diagA a)
  have e (a) : v.place.readG (y a) = diagA a := by
    unfold y; rw [map_mul, hx, one_mul, Place.readG_postG]
  have small (a) (ha : 1 ≤ ‖a.val‖) : voice f (y a) = 0 := by
    by_contra ne
    exact ne ((hf.vv_ball hp v x (diagA a) (Spot.diagA_mem_ballG.mpr
      ((hf.vv_integral hp good v (e a) ne).antisymm ha))).trans hz)
  have pos : 0 < ‖v.pi.val‖ := norm_pos_iff.mpr v.pi.ne_zero
  have lt : ‖v.pi.val‖ < 1 := by simpa using v.norm_p_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr z.ne_zero) lt
  suffices ∀ a : v.Fˣ, ‖v.pi.val‖ ^ n ≤ ‖a.val‖ → voice f (y a) = 0 from this z hn.le
  clear hn
  induction n with
  | zero => simpa using small
  | succ n ih =>
    intro a ha
    obtain high|lo := le_or_gt 1 ‖a.val‖
    · exact small _ high
    let b := a / v.pi
    have hb : ‖v.pi.val‖ ^ n ≤ ‖b.val‖ := by
      rw [Units.val_div_eq_div_val, norm_div, le_div_iff₀ pos]
      exact ha
    have shift (c) : y c * diagA v.P = y (c * v.pi) := by
      unfold y; rw [Spot.P, ← Place.postG_diagA, mul_assoc, ← map_mul, ← map_mul]
    have down : y b * (diagA v.P)⁻¹ = y (b/v.pi) := by
      rw [mul_inv_eq_iff_eq_mul, shift, div_mul_cancel]
    have up : y b * diagA v.P = y a := by rw [shift, show b*v.pi = a from div_mul_cancel ..]
    have hb' : ‖b.val‖ ≤ 1 := by
      rw [Units.val_div_eq_div_val, norm_div, div_le_one pos, Spot.coe_pi]
      exact (good.bound v).mp lo
    have high : ‖v.pi.val‖ ^ n ≤ ‖(b / v.pi).val‖ := by
      rw [Units.val_div_eq_div_val, norm_div]
      exact hb.trans (le_div_self (norm_nonneg _) pos lt.le)
    have r := hf.vv_recur hp good v (e b) hb'
    rw [up, down, ih _ hb, ih _ high, mul_zero, mul_zero, mul_zero, add_zero] at r
    have : (v.size : ℂ) ≠ 0 := by rw [← v.rootQ_sq]; exact pow_ne_zero _ v.rootQ_ne_zero
    exact (mul_eq_zero.mp r.symm).resolve_left this
end Singer
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Royal -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

namespace Verse

def Regal (z : (Ade ℚ)ˣ) : Prop :=
  zen.place.readU z = 1 ∧
    ∀ (p) (v : Spot ℚ (some p)), ‖(v.place.readU z).val‖ = 1


structure Royal (S : Set Primes) (ω : (Ade ℚ)ˣ →* ℂ) (t : Primes → ℂ)
    (f : GL2 (Ade ℚ) → ℂ) extends Singer S ω (fun p _ => t p) f where
  audible : ∃ g, voice f (crown g) ≠ 0
  unit (z) (hz : Regal z) (x) : f (x * diagA z) = f x
  low (p) (hp : p ∉ S) (v : Spot ℚ (some p)) :
    ∀ᶠ z in 𝓝 0, ∀ x, f (x * v.place.postG (lower z)) = f x
  trim (p) (hp : p ∉ S) (v : Spot ℚ (some p)) (z g)
    (ne : voice f (diagA z * crown g) ≠ 0) :
    ‖(v.place.readU z).val‖ = 1

lemma clean (p : Primes) : Good ℚ p where
  large := by simpa using p.prop.one_lt
  fixed := by intros; apply XL.Seed.Emb.ext; intro y; simp

lemma read_note {p} (v : Spot ℚ (some p)) (z g) :
    v.place.readG (diagA z * crown g) = diagA (v.place.readU z) := by
  rw [map_mul, show v.place.readG (crown g)=1 from crown_root g _ (by simp [sky]), mul_one]
  exact map_diagA ..

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

namespace Royal
variable (h : Royal S ω t f)
include h

lemma up (p) (hp : p ∉ S) (v : Spot ℚ (some p)) (u) (hu : ‖u‖ ≤ 1) (x) :
    f (x * v.place.postG (upper u)) = f x := by
  let y := v.place.postG (upper u)
  let f' (x) := f (x*y)
  have hy : Rooted (badPlaces ℚ S) y := by
    intro w hw
    exact Place.readG_postG_of_ne (show w ≠ v.place by rintro rfl; exact hw ⟨p, hp, rfl⟩) _
  have j := h.toSinger.shift hy
  have k := j.sub h.toSinger
  suffices f' - f = 0 by exact congrFun (sub_eq_zero.mp this) _
  refine voice_detect k.continuous k.root k.cusp ?_
  intro z a ha
  obtain ⟨g, rfl⟩ := crown_full ha
  rw [voice_sub j.continuous h.continuous, Pi.sub_apply, voice_shift]
  unfold y
  rw [upper_echo (read_note ..), h.toSinger.vv_upper, Place.ψ_send]
  rcases eq_or_ne (voice f (diagA z * crown g)) 0 with e|ne
  · rw [e, mul_zero, sub_zero]
  have one := ((clean p).conductor v _).mpr (h.trim p hp v _ _ ne).le u hu
  change v.place.ψ _ = 1 at one
  rw [one, one_mul, sub_self]

lemma vv_unit (x) (z z') (e : Regal (z/z')) :
    voice f (x * diagA z) = voice f (x * diagA z') := by
  have : voice f (x * diagA z' * diagA (z/z')) = voice f (x * diagA z') := by
    rw [← voice_shift, funext (h.unit _ e)]
  simpa only [mul_assoc, ← map_mul, mul_div_cancel] using this

lemma note_sign (a : ℚˣ) (g) : note f (-a) g = note f a g := by
  rw [note, note, (staff_crown ..).eq, (staff_crown a _).eq]
  apply h.vv_unit
  rw [← map_div, neg_div, div_self']
  exact ⟨staff_zen _, by intros; rw [staff_fin]; simp⟩

lemma note_integral {p} (hp : p ∈ S) (v : Spot ℚ (some p)) (a) (g)
    (ne : note f a g ≠ 0) : ‖(a.val : v.F)‖ ≤ 1 := by
  rw [← staff_fin]
  exact h.toSinger.vv_integral hp (clean p) v (read_note v _ g) ne

lemma note_bad {p} (hp : p ∉ S) (v : Spot ℚ (some p)) (a) (g)
    (lo : ‖((a : ℚˣ).val : v.F)‖ < 1) : note f a g = 0 := by
  by_contra ne
  exact lo.ne (by rw [← staff_fin]; exact h.trim p hp v _ _ ne)

end Royal

def pulse (p : Primes) : ℚˣ := Units.mk0 p.val (Nat.cast_ne_zero.mpr p.prop.ne_zero)

@[simp] lemma val_pulse (p) : (pulse p).val = p.val := rfl

variable {p : Primes}

lemma norm_nat_one (v : Spot ℚ (some p)) (n : ℕ) :
    ‖(n : v.F)‖ = 1 ↔ ¬ p.val ∣ n := by
  rw [← v.norm_ground v.deg_rat, map_natCast]
  let : Fact (Nat.Prime p.val) := ⟨p.prop⟩
  exact Padic.norm_natCast_eq_one_iff.trans p.prop.coprime_iff_not_dvd

lemma pulse_other (v : Spot ℚ (some p)) {q : Primes} (ne : p ≠ q) :
    ‖((pulse q).val : v.F)‖ = 1 := by
  rw [val_pulse, Rat.cast_natCast, norm_nat_one, Nat.prime_dvd_prime_iff_eq p.prop q.prop]
  exact (ne <| Subtype.ext ·)

lemma readU_skip {v w : Place ℚ} (ne : v ≠ w) (u) : v.readU (w.postU u) = 1 :=
  Units.ext (Place.read_post_of_ne ne _)

lemma readU_hit (v : Place ℚ) (u) : v.readU (v.postU u) = u :=
  Units.ext (v.read_post _)

lemma pulse_ratio (v : Spot ℚ (some p)) : Regal (v.P / staff (pulse p)) := by
  refine ⟨by rw [map_div, Spot.P, readU_skip (not_zen v).symm, staff_zen, div_self'], ?_⟩
  intro q w
  rw [map_div, Spot.P, Units.val_div_eq_div_val, norm_div, staff_fin]
  obtain rfl|ne := eq_or_ne q p
  · rw [Subsingleton.elim w v, readU_hit, Spot.coe_pi, val_pulse, Rat.cast_natCast,
        div_self v.norm_p_pos.ne']
  · have : w.place ≠ v.place := fun e => ne (Option.some.inj (congrArg Place.row e))
    rw [readU_skip this, pulse_other w ne]; simp

lemma Regal.inv {z} (h : Regal z) : Regal z⁻¹ :=
  ⟨by rw [map_inv, h.1, inv_one], fun p v => by
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, h.2, inv_one]⟩

lemma Royal.recur (h : Royal S ω t f)
    (hp : p ∈ S) (v : Spot ℚ (some p)) (a : ℚˣ) (ha : ‖(a.val : v.F)‖ ≤ 1) (g) :
    (Real.sqrt (p:ℝ) : ℂ) * (t p * note f a g) =
      p * note f (a * pulse p) g + ω v.P * note f (a / pulse p) g := by
  let x := diagA (staff a)*crown g
  have r := h.toSinger.vv_recur hp (clean p) v (read_note v (staff a) g) (by rwa [staff_fin])
  have z (b : ℚˣ) : note f (a*b) g = voice f (x * diagA (staff b)) := by
    rw [note, map_mul, map_mul, mul_assoc, (staff_crown b _).eq, ← mul_assoc]
  rw [z, div_eq_mul_inv, z, map_inv]
  rw [h.vv_unit _ _ _ (pulse_ratio v), ← map_inv,
    h.vv_unit _ v.P⁻¹ (staff (pulse p))⁻¹ (by simpa only [inv_div_inv, inv_div] using (pulse_ratio v).inv)] at r
  simpa [Spot.rootQ, Spot.size, v.deg_rat] using! r
end Verse
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Drum -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse.Royal
open Finset

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

private def drum (s : Finset Primes) : ℚˣ := ∏ p ∈ s, pulse p

private lemma drum_cast {R : Type} [DivisionRing R] [CharZero R] (s) :
    ((drum s).val : R) = ((∏ p ∈ s, p.val : ℕ) : R) := by
  have : (drum s).val = (∏ p ∈ s, p.val : ℕ) := by simp [drum]
  rw [this, Rat.cast_natCast]

private lemma drum_inj : Function.Injective (fun s => (drum s).val) := by
  intro s t e; dsimp only at e
  apply Outer.prod_injective
  apply Nat.cast_injective (R := ℝ)
  rw [← drum_cast, ← drum_cast, e]

private lemma drum_other {p} {s} (h : p ∉ s) (v : Spot ℚ (some p)) :
    ‖((drum s).val : v.F)‖ = 1 := by
  rw [drum_cast, norm_nat_one, p.prop.prime.dvd_finsetProd_iff]
  rintro ⟨q, hq, d⟩
  have : p = q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.prop q.prop).mp d)
  exact h (this.symm ▸ hq)

variable (h : Royal S ω t f)
include h

lemma note_div_quiet {p} (hp : p ∈ S) (v : Spot ℚ (some p)) (a : ℚˣ)
    (ha : ‖(a.val : v.F)‖ = 1) (g) :
    note f (a / pulse p) g = 0 := by
  by_contra ne
  have := h.note_integral hp v _ _ ne
  rw [Units.val_div_eq_div_val, Rat.cast_div, val_pulse, Rat.cast_natCast,
    norm_div, div_le_one v.norm_p_pos, ha] at this
  exact v.norm_p_lt_one.not_ge this

private lemma volume (s) (hs : ∀ p ∈ s, p ∈ S) (g) :
    ‖note f (drum s) g‖^2 = (∏ p ∈ s, ‖t p‖^2/(p:ℝ)) * ‖voice f (crown g)‖^2 := by
  induction s using Finset.induction_on with
  | empty => simp [drum, note_one]
  | @insert p s fresh ih =>
    let v : Spot ℚ (some p) := default
    simp only [forall_mem_insert] at hs
    obtain ⟨hp, hs⟩ := hs
    have e := drum_other fresh v
    have recu := h.recur hp v (drum s) e.le g
    rw [h.note_div_quiet hp v _ e, mul_zero, add_zero] at recu
    have pos : 0 < (p:ℝ) := Nat.cast_pos.mpr p.prop.pos
    have vol := congrArg (fun z => ‖z‖^2) recu
    simp only [norm_mul, Complex.norm_natCast, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt pos.le] at vol
    rw [sq (p : ℝ), mul_assoc] at vol
    have d : drum (insert p s) = drum s * pulse p := by rw [drum, prod_insert fresh, mul_comm]; rfl
    rw [d, prod_insert fresh, mul_assoc, ← ih hs, div_mul_eq_mul_div, eq_div_iff pos.ne', mul_comm]
    exact (mul_left_cancel₀ pos.ne' vol).symm

lemma band : Outer.Band t S := by
  obtain ⟨g, hg⟩ := h.audible
  obtain ⟨b, b0, hb⟩ := exists_between (pow_pos (norm_pos_iff.mpr hg) 2)
  have ct : Continuous (fun u => ‖voice f (crown (diagA u * g))‖^2) :=
    ((continuous_voice h.continuous).comp (continuous_crown.comp (GL2.continuous_diagA.mul continuous_const))).norm.pow 2
  have loud : ∀ᶠ u in 𝓝 1, b < ‖voice f (crown (diagA u * g))‖^2 :=
    (ct.tendsto _).eventually (eventually_gt_nhds (by simpa))
  rw [Units.isOpenEmbedding_val.isInducing.nhds_eq_comap] at loud
  obtain ⟨U, hU, hV⟩ := loud
  obtain ⟨⟨a, c⟩, ⟨ha, hc⟩, sub⟩ := nhds_basis_Ioo .. |>.mem_iff.mp hU
  obtain ⟨C, B⟩ := h.bounded
  refine ⟨c, hc, C^2/b, ?_⟩
  intro x hx V hV'
  let u := Units.mk0 x hx.ne'
  let y := diagA u⁻¹ * g
  rw [le_div_iff₀ b0, sum_mul]
  refine le_trans ?_ (VoiceScale.bessel (f := fun z => f (upper z * crown y))
    (h.continuous.comp (GL2.continuous_upper.mul continuous_const)) C (fun _ => B _) drum_inj V)
  refine sum_le_sum (fun s hs => ?_)
  obtain ⟨ss, lo, hi⟩ := hV' s hs
  rw [← note_coeff h.continuous h.toSinger.root, h.volume _ ss]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _ => by positivity))
  dsimp only [y]
  rw [← mul_assoc, ← map_mul, ← div_eq_mul_inv]
  apply le_of_lt
  apply hV
  apply sub
  rw [Units.val_div_eq_div_val]
  change ((drum s).val : ℝ)/x ∈ Set.Ioo a c
  rw [drum_cast, Nat.cast_prod]
  exact ⟨ha.trans_le ((one_le_div hx).mpr lo), (div_lt_iff₀ hx).mpr hi⟩
end Verse.Royal
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Bloom -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

lemma Bank.bloom {G : Type} [Group G] [TopologicalSpace G]
    {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
    (b : Bank G X) (B : Set ι) (x : G) (P : G → Prop)
    (p : P (b.clip B x))
    (grow : ∀ i ∉ B, ∀ y, b.get i y = 1 → P y → P (b.send i (b.get i x) * y))
    (closed : IsClosed {y | P y}) : P x := by
  classical
  let f (s : Finset ι) := b.clip (↑s ∪ B) x
  have t : Tendsto f atTop (𝓝 x) := by
    conv_rhs => rw [← b.clip_univ x]
    refine b.tendsto_clip ?_ tendsto_const_nhds
    exact fun i => (eventually_finset_mem_atTop i).mono fun _ h => iff_of_true (.inl h) trivial
  refine closed.mem_of_tendsto t (Eventually.of_forall (fun s => ?_))
  change P (b.clip _ x)
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s h ih =>
    rw [Finset.coe_insert, Set.insert_union]
    by_cases e : i ∈ (s : Set ι) ∪ B
    · rwa [Set.insert_eq_of_mem e]
    rw [← Set.singleton_union, b.clip_union (Set.disjoint_singleton_left.mpr e), b.clip_singleton]
    exact grow i (fun h => e (.inr h)) _ (b.get_clip_of_notMem e x) ih

lemma bloom_roots {x} (R : Set (Place K)) (h : x ∈ (Ade.placeU K).zone R) :
    Rooted R (diagA x) := by
  intro v hv
  rw [map_diagA]
  change diagA ((Ade.placeU K).get v x) = _
  rw [h v hv, map_one]

namespace Singer

lemma heard (hf : Singer S ω t f) (good : ∀ p ∈ S, Good K p) (nf : f ≠ 0) :
    ∃ u a, Rooted (badPlaces K S) (diagA u) ∧ Rooted (sky K) a ∧ voice f (diagA u * a) ≠ 0 := by
  by_contra! h
  apply nf
  refine voice_detect hf.continuous hf.root hf.cusp (fun z => ?_)
  let b := Ade.placeU K
  refine b.bloom (badPlaces K S) z
    (fun y => ∀ a, Rooted (sky K) a → voice f (diagA y * a) = 0)
    (fun a => h _ _ (bloom_roots _ (b.clip_mem _ _))) ?_ ?_
  · intro v hv y hy p a ha
    change voice f (diagA (v.postU (v.readU z) * y)*a) = 0
    by_cases sk : v ∈ sky K
    · rw [mul_comm _ y, map_mul, mul_assoc, ← Place.postG_diagA]
      apply p
      apply Rooted.mul _ ha
      exact fun w hw => Place.readG_postG_of_ne (show w ≠ v by rintro rfl; exact hw sk) _
    have hx : v.readG (diagA y*a) = 1 := by
      rw [map_mul, show v.readG a = 1 from ha v sk, mul_one]
      change GL2.map _ _ = _
      rw [map_diagA]
      change diagA (b.get v y) = _
      rw [hy, map_one]
    rw [map_mul, mul_assoc, ← Place.postG_diagA, (post_commutes hx _).eq]
    rcases v with ⟨_|q, w⟩
    · exact (sk rfl).elim
    have hq : q ∈ S := Classical.byContradiction (fun n => hv ⟨q, n, rfl⟩)
    exact hf.vv_good hq (good q hq) w hx (p a ha) _
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun a => isClosed_iInter (fun _ => isClosed_eq
      ((continuous_voice hf.continuous).comp (GL2.continuous_diagA.mul continuous_const)) continuous_const))

lemma tune_up (hf : Singer S ω t f) (good : ∀ p ∈ S, Good K p) (nf : f ≠ 0)
    {W : ℕ → Amp (GL2 (Ade K))} (pads : Pads S W) :
    ∀ᶠ n in atTop, Attuned S ω t (W n) := by
  obtain ⟨u, a, hu, ha, ne⟩ := hf.heard good nf
  refine (hf.shift hu).launch pads (ha.mono (sky_bad ..).subset_compl_right) ?_
  rwa [voice_shift, (ha.commute hu (sky_bad ..)).eq]

variable {W : Amp (GL2 (Ade K))}

lemma sounded (hf : Singer S ω t f) (good : ∀ p ∈ S, Good K p) (nf : f ≠ 0)
    (pad : Pad S W) (wf : W.act f = f) :
    ∃ a, Rooted (sky K) a ∧ voice f a ≠ 0 := by
  obtain ⟨u, a, hu, ha, ne⟩ := hf.heard good nf
  rw [hf.vv_slide pad wf (ha.mono (sky_bad ..).subset_compl_right) hu ne] at ne
  exact ⟨a, ha, ne⟩

lemma taut (hf : Singer S 1 t f) (good : ∀ p ∈ S, Good K p) (ac : AllComplex K)
    (pad : Pad S W) (wf : W.act f = f) (silent : voice f 1 = 0) : f = 0 := by
  by_contra nf
  obtain ⟨a, ha, ne⟩ := hf.sounded good nf pad wf
  apply ne
  let b := Ade.placeG K
  have hz : b.clip (sky K)ᶜ a = 1 := b.clip_of_disjoint disjoint_compl_left ha
  refine b.bloom (sky K)ᶜ a (voice f · = 0) (by rwa [hz]) ?_
    (isClosed_eq (continuous_voice hf.continuous) continuous_const)
  rintro ⟨_|q, w⟩ hw y e z
  · exact hf.vv_complex ac w e z _
  · exfalso; apply hw; exact fun e => by cases e
end Singer
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Finite.Rail -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Amp

section
open scoped Pointwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T4Space G]

lemma left_stab_compact_bound {A : Amp G} (h : A ≠ 0) :
    ∃ s : Set G, IsCompact s ∧ ∀ x, point x * A = A → x ∈ s := by
  obtain ⟨k,hk,u⟩ := A.exists_within
  refine ⟨k * k⁻¹, hk.mul hk.inv, fun x hx => ?_⟩
  have v : A.Within (({x} : Set G) * k) := hx ▸ (within_point _).mul u
  have uv := u.inter v hk.isClosed (isCompact_singleton.mul hk).isClosed
  have ex : (k ∩ (({x} : Set G) * k)).Nonempty := by
    by_contra hn
    apply h
    apply Amp.ext; intro f hf
    rw [zero_apply, ← A.eval_zero]
    exact uv hf continuous_const fun y hy => (hn ⟨y,hy⟩).elim
  obtain ⟨_,hz,_,rfl,y,hy,rfl⟩ := ex
  exact ⟨_,hz,y⁻¹,by simpa,mul_inv_cancel_right ..⟩

lemma left_stab_unit {A : Amp G} (h : A ≠ 0) (f : G → ℝ) (hc : Continuous f)
    (mul : ∀ x y, f (x*y) = f x * f y) (one : f 1 = 1) (pos : ∀ x, 0 ≤ f x)
    {x} (hx : point x * A = A) : f x = 1 := by
  obtain ⟨k,hk,u⟩ := left_stab_compact_bound h
  obtain ⟨b,hb⟩ := (hk.image hc).bddAbove
  have bound (y : G) (hy : point y * A = A) : f y ≤ 1 := by
    by_contra! ey
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b ey
    have step (i : ℕ) : point (y^i) * A = A ∧ f (y^i) = f y^i := by
      induction i with
      | zero => rw [pow_zero, pow_zero, point_one, one_mul, one]; exact ⟨rfl,rfl⟩
      | succ i ih =>
        rw [pow_succ, point_mul, mul, pow_succ, ih.2, mul_assoc, hy, ih.1]
        exact ⟨rfl,rfl⟩
    exact hn.not_ge (hb ⟨_, u _ (step n).1, (step n).2⟩)
  refine (bound x hx).antisymm ?_
  rw [← one, ← mul_inv_cancel x, mul]
  refine mul_le_of_le_one_right (pos _) (bound _ ?_)
  have := congrArg (point x⁻¹ * ·) hx
  rwa [← mul_assoc, ← point_mul, inv_mul_cancel, point_one, one_mul, eq_comm] at this

end
open GL2

lemma diagA_stab_unit {K : Type} [Field K] [NumberField K] {W : Amp (GL2 (Ade K))}
    (h : W ≠ 0) {t : (Ade K)ˣ} (ht : point (diagA t) * W = W) (v : Place K) :
    ‖v.read (t : Ade K)‖ = 1 := by
  have := left_stab_unit h (fun g => ‖v.read (det g)‖) ((v.continuous_read.comp (Units.continuous_val.comp GL2.continuous_det)).norm)
    (by intros; simp) (by simp) (fun _ => norm_nonneg _) ht
  simpa using this

end Amp

end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Crowning -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse
open Amp

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

variable {W : Amp (GL2 (Ade ℚ))}

abbrev leaves := Ade.placeU ℚ

lemma regal_std {z} :
    Regal z ↔ ∀ v, leaves.get v z ∈ leaves.std v := by
  constructor
  · rintro h ⟨_|p, v⟩
    · rw [Subsingleton.elim v zen]
      change zen.place.readU z ∈ zen.ballU
      simpa using h.1
    · change v.place.readU z ∈ v.ballU
      simpa [Spot.ballU_some] using h.2 p v
  intro h
  refine ⟨?_, ?_⟩
  · have h : zen.place.readU z ∈ zen.ballU := h zen.place
    simpa using h
  intro p v
  have h : v.place.readU z ∈ v.ballU := h v.place
  simpa [Spot.ballU_some] using h

abbrev thicket (S : Set Primes) : Subgroup (Ade ℚ)ˣ := leaves.patch (badPlaces ℚ S)

private lemma unit_all (hf : Singer S ω (fun p _ => t p) f)
    (h : ∀ z ∈ thicket S, ∀ x, f (x * diagA z) = f x)
    (z) (hz : Regal z) : ∀ x, f (x * diagA z) = f x := by
  refine leaves.bloom (badPlaces ℚ S) z (fun y => ∀ x, f (x * diagA y) = f x) (h _ ?_) ?_ ?_
  · refine ⟨leaves.clip_mem _ _, fun v => ?_⟩
    rw [leaves.get_clip]; split
    · exact regal_std.mp hz _
    exact one_mem _
  · rintro ⟨_|p, v⟩ good y _ hy x
    · rw [Subsingleton.elim v zen]
      change f (x * diagA (zen.place.postU (zen.place.readU z) * y)) = f x
      rw [hz.1, map_one, one_mul, hy]
    · have hp : p ∈ S := Classical.byContradiction (fun n => good ⟨p, n, rfl⟩)
      change f (x * diagA (v.place.postU (v.place.readU z) * y)) = f x
      rw [map_mul, ← mul_assoc, hy, ← Place.postG_diagA]
      exact (v.eK_act_fixed hf.continuous).mp (hf.sph p hp v) _ _
        (Spot.diagA_mem_ballG.mpr (hz.2 p v))
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (hf.continuous.comp (continuous_const.mul GL2.continuous_diagA)) continuous_const

private lemma trapped (hf : Singer S ω (fun p _ => t p) f)
    (pad : Pad S W) (wf : W.act f = f) (p) (hp : p ∉ S) (v : Spot ℚ (some p))
    (z g) (ne : voice f (diagA z * crown g) ≠ 0) :
    ‖(v.place.readU z).val‖ = 1 := by
  let B := badPlaces ℚ S
  have nz : W ≠ 0 := by
    rintro rfl
    rw [zero_act] at wf
    exact ne (by rw [← wf, voice_zero]; rfl)
  rw [← leaves.clip_mul_compl B z, map_mul, mul_assoc] at ne
  have hx := (crown_root g).mono (Singer.sky_bad ℚ S).subset_compl_right
  have pk := hf.vv_pin pad wf ((bloom_roots _ (leaves.clip_mem _ _)).mul hx)
    (bloom_roots _ (leaves.clip_mem _ _)) ne
  have vb : v.place ∈ B := ⟨p, hp, rfl⟩
  rw [show v.place.readU z = leaves.get v.place (leaves.clip B z)
      from (leaves.get_clip_of_mem vb z).symm]
  exact diagA_stab_unit nz pk v.place

private lemma bud_low (hf : Singer S ω (fun p _ => t p) f)
    (pad : Pad S W) (wf : W.act f = f) (p) (hp : p ∉ S) (v : Spot ℚ (some p)) :
    ∀ᶠ z in 𝓝 0, ∀ x, ∀ y ∈ thicket S,
      f (x * v.place.postG (lower z) * diagA y) = f (x * diagA y) := by
  let k (s : (Ade ℚ)ˣ × v.F) := (diagA s.1)⁻¹ * v.place.postG (lower s.2) * diagA s.1
  have root (s) : Rooted (badPlaces ℚ S) (k s) :=
    whit_conj_root (fun w hw => Place.readG_postG_of_ne (fun e => hw (e ▸ ⟨p, hp, rfl⟩)) _) _
  have unif : ∀ᶠ s in 𝓝ˢ (thicket S : Set _) ×ˢ 𝓝 0, point (k s)*W=W := by
    refine (leaves.compact_patch _).mem_nhdsSet_prod_of_forall (fun y _ => ?_)
    rw [← nhds_prod_eq]
    have ct : Continuous k :=
      (((GL2.continuous_diagA.comp continuous_fst).inv).mul
        (v.place.continuous_postG.comp (GL2.continuous_lower.comp continuous_snd))).mul
        (GL2.continuous_diagA.comp continuous_fst)
    have t := ct.tendsto (y, 0)
    simp only [k, lower_zero, map_one, mul_one, inv_mul_cancel] at t
    exact (t.eventually pad.level).mono fun s e => e (root s)
  obtain ⟨_, hv, _, hu, h⟩ := mem_prod_iff.mp unif
  filter_upwards [hu] with z hz x y hy
  have s := hf.after_pad wf (h (a := (y, z)) ⟨subset_of_mem_nhdsSet hv hy, hz⟩)
  have := congrFun s (x * diagA y)
  rw [point_act _ hf.continuous] at this
  simpa only [k, mul_assoc, mul_inv_cancel_left] using this

lemma crown_exists (occ : Occurs S ω (fun p _ => t p)) {P} (pads : Pads (K := ℚ) S P) :
    ∃ f, Royal S ω t f := by
  have good : ∀ p ∈ S, Good ℚ p := fun p _ => clean p
  obtain ⟨i, f, hf, nf, wf⟩ : ∃ i, Attuned S ω (fun p _ => t p) (P i) := by
    obtain ⟨_, h, n⟩ := occ; exact (h.tune_up good n pads).exists
  have pd := pads.pad i
  let X := thicket S
  have : CompactSpace X := isCompact_iff_compactSpace.mp (leaves.compact_patch _)
  obtain ⟨A, h⟩ := exists_halo (X := X) (P := fun _ => True) Set.univ isCompact_univ
    (fun x => ⟨x, trivial, fun _ _ _ => rfl⟩)
  let m (x : X) := diagA x.val
  have cm : Continuous m := GL2.continuous_diagA.comp continuous_subtype_val
  have mr (x : X) : Rooted (badPlaces ℚ S) (m x) := bloom_roots _ x.property.1
  let F := (A.push m).act f
  have sn : Singer S ω (fun p _ => t p) F := hf.act
    ((A.within_univ.push m).mono (by rintro _ ⟨x, _, rfl⟩; exact mr x))
  have cf := hf.continuous
  have cv := continuous_voice cf
  have ap (x) : F x = A (fun y => f (x*m y)) :=
    push_apply _ cm (cf.comp (continuous_const.mul continuous_id))
  have d := Singer.sky_bad ℚ S
  have vp (x) : voice F x = A (fun y => voice f (x*m y)) := by
    unfold F; rw [voice_act _ cf]
    exact push_apply _ cm (cv.comp (continuous_const.mul continuous_id))
  refine ⟨F, sn, ?_, unit_all sn ?_, ?_, ?_⟩
  · obtain ⟨x, hx, n⟩ := hf.sounded good nf pd wf
    obtain ⟨g, hg⟩ := crown_full hx
    refine ⟨g, ?_⟩
    rw [hg, vp]
    let c := (voice f x)⁻¹
    have nonneg (y : X) : 0 ≤ (c * voice f (x*m y)).re := by
      rw [(hx.commute (mr y) d).eq]
      obtain e|e := eq_or_ne (voice f (m y*x)) 0
      · simp [e]
      rw [hf.vv_slide pd wf (hx.mono d.subset_compl_right) (mr y) e]
      simp [c, n]
    have pos := h.pos (f := fun y => c * voice f (x*m y))
      (continuous_const.mul (cv.comp (continuous_const.mul cm))) trivial nonneg ⟨1, by simp [c, m, n]⟩
    intro e
    rw [eval_left _ _ (show Continuous (fun y => voice f (x * m y)) from cv.comp (continuous_const.mul cm)), e, mul_zero] at pos
    exact (lt_irrefl (0:ℝ)) pos
  · intro z hz x
    rw [ap, ap]
    convert h.shift (f := fun y => f (x*m y)) (cf.comp (continuous_const.mul cm)) trivial ⟨z, hz⟩ using 2
    funext y; simp [m, mul_assoc]
  · intro p hp v
    filter_upwards [bud_low hf pd wf p hp v] with z hz x
    rw [ap, ap]; refine congrArg A (funext fun y => hz x _ y.property)
  · intro p hp v z g ne
    by_contra e
    apply ne
    rw [vp, ← A.eval_zero]
    refine congrArg A (funext fun y => ?_)
    rw [mul_assoc, ((crown_root g).commute (mr y) d).eq, ← mul_assoc]
    unfold m
    rw [← map_mul]
    by_contra ny
    have := trapped hf pd wf p hp v _ _ ny
    rw [map_mul, Units.val_mul, norm_mul, (regal_std.mpr y.property.2).2 p v, mul_one] at this
    exact e this
end Verse
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Mark -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse
open Outer


structure Stamp (S : Set Primes) (ω : (Ade ℚ)ˣ →* ℂ) : Prop where
  principal (z) : ω (Ade.diagU z) = 1
  square : ω ^ 2 = 1
  odd : ω (zen.place.postU (-1)) = -1
  values (p) (hp : p ∈ S) (v : Spot ℚ (some p)) : ω v.P = tri p

namespace Stamp
variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable (h : Stamp S ω)
include h

lemma crest_pos (u : ℝˣ) (hu : 0 < u.val) : ω (crest u) = 1 := by
  let v := Units.mk0 _ (Real.sqrt_pos.mpr hu).ne'
  rw [show u = v^2 from Units.ext (Real.sq_sqrt hu.le).symm, map_pow, map_pow,
    ← MonoidHom.pow_apply, h.square, MonoidHom.one_apply]

lemma zen_pos (z : zen.Fˣ) (hz : 0 < zen.real zen.deg_rat z) : ω (zen.place.postU z) = 1 := by
  let x := Units.mk0 _ hz.ne'
  convert h.crest_pos x hz using 2
  rw [crest, MonoidHom.comp_apply]
  exact congrArg _ (Units.ext (alg_real _).symm)

private def Mark (S : Set Primes) (ω : (Ade ℚ)ˣ →* ℂ) (d : ℤ) : Prop :=
  ∃ z, Regal z ∧ ω z * tri d = 1 ∧
    ∀ p ∉ S, ∀ v : Spot ℚ (some p), (v.place.readU z).val = d

omit h in
private lemma Mark.mul {a b} : Mark S ω a → Mark S ω b → Mark S ω (a*b) := by
  rintro ⟨x, r, s, k⟩ ⟨y, r', s', k'⟩
  refine ⟨x*y, regal_std.mpr ?_, ?_, ?_⟩
  · intro v; rw [map_mul]
    exact mul_mem (regal_std.mp r v) (regal_std.mp r' v)
  · rw [map_mul, Int.cast_mul, map_mul, mul_mul_mul_comm, s, s', one_mul]
  · intro p hp v
    rw [map_mul, Units.val_mul, k _ hp, k' _ hp, Int.cast_mul]

private lemma mark_neg : Mark S ω (-1) := by
  refine ⟨staff (-1), ⟨staff_zen _, by intros; rw [staff_fin]; simp⟩, ?_, ?_⟩
  · have := h.principal (-1)
    have e : crest (liftU (-1)) = zen.place.postU (-1) := by
      rw [crest, MonoidHom.comp_apply]; apply congrArg zen.place.postU; apply Units.ext; simp [liftU]
    rw [Int.cast_neg, Int.cast_one, tri_neg_one]
    rwa [split, map_mul, e, h.odd] at this
  · intro p hp v; rw [staff_fin]; simp

private lemma mark_prime (p : Primes) (hp : p ∈ S) : Mark S ω p := by
  let v : Spot ℚ (some p) := default
  refine ⟨_, (pulse_ratio v).inv, ?_, ?_⟩
  · have := h.principal (pulse p)
    have pos : 0 < (liftU (pulse p)).val := by simpa [liftU] using p.prop.pos
    rw [split, map_mul, h.crest_pos _ pos, mul_one] at this
    rw [Int.cast_natCast, ← h.values p hp v, ← map_mul, inv_div, div_mul_cancel, this]
  · intro q hq w
    have ne : w.place ≠ v.place := fun e => hq
      ((Option.some.inj (congrArg Place.row e)).symm ▸ hp)
    rw [inv_div, map_div, Spot.P, readU_skip ne, div_one, staff_fin, val_pulse,
      Rat.cast_natCast, Int.cast_natCast]

private lemma mark_nat (n : ℕ) (ne : n ≠ 0)
    (good : ∀ p : Primes, p.val ∣ n → p ∈ S) : Mark S ω n := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => simpa using h.mark_neg.mul h.mark_neg
  | prime p hp => exact h.mark_prime ⟨p, hp⟩ (good _ dvd_rfl)
  | mul a b ha hb =>
    obtain ⟨na, nb⟩ := mul_ne_zero_iff.mp ne
    rw [Nat.cast_mul]
    exact (ha na (fun p d => good p (dvd_mul_of_dvd_left d _))).mul
      (hb nb (fun p d => good p (dvd_mul_of_dvd_right d _)))

lemma marker (d : ℤ) (ne : d ≠ 0)
    (good : ∀ p : Primes, (p.val : ℤ) ∣ d → p ∈ S) :
    ∃ z, Regal z ∧ ω z * tri d = 1 ∧
    ∀ p ∉ S, ∀ v : Spot ℚ (some p), (v.place.readU z).val = d := by
  have nat := h.mark_nat d.natAbs (by simpa) (fun p hp => good p (by
    rw [← dvd_abs]
    simpa using (Int.ofNat_dvd.mpr hp)))
  rw [Int.natCast_natAbs] at nat
  change Mark _ _ _
  rcases le_total 0 d with dn|dn
  · rwa [abs_of_nonneg dn] at nat
  · simpa [abs_of_nonpos dn] using h.mark_neg.mul nat
end Stamp
end Verse
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Diamond -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse.Royal
open Outer

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

variable {p : Primes}

lemma regal_post (v : Spot ℚ (some p)) (z : v.Fˣ) (hz : ‖z.val‖ = 1) :
    Regal (v.place.postU z) := by
  refine ⟨readU_skip (not_zen v).symm _, ?_⟩
  intro q w
  obtain rfl|ne := eq_or_ne q p
  · rwa [Subsingleton.elim w v, readU_hit]
  rw [readU_skip (fun e => ne (Option.some.inj (congrArg Place.row e)))]
  simp

lemma factor {R : Type} [CommRing R] (g : GL2 R) (d : g.d = 1) :
    g = upper g.b * diagA (det g) * lower g.c := by
  apply GL2.ext <;> simp [d, val_det]

variable (h : Royal S ω t f)
include h

lemma tolerance (hp : p ∉ S) :
    ∃ n : ℕ, 0 < n ∧ p.val ∣ n ∧
      ∀ (v : Spot ℚ (some p)) (g), g ∈ v.ballG → g.d = 1 → ‖g.c‖ ≤ ‖(n : v.F)‖ →
        ∀ x, f (x * v.place.postG g) = f x := by
  let v : Spot ℚ (some p) := default
  obtain ⟨ε, pos, lo⟩ := Metric.eventually_nhds_iff.mp (h.low p hp v)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos v.norm_p_lt_one
  refine ⟨p.val^n*p.val, mul_pos (pow_pos p.prop.pos _) p.prop.pos, dvd_mul_left _ _, ?_⟩
  intro w
  rw [Subsingleton.elim w v]
  intro g hg d c x
  have close : dist g.c 0 < ε := by
    rw [dist_zero_right]
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow] at c
    exact (c.trans (mul_le_of_le_one_right (by positivity) v.norm_p_lt_one.le)).trans_lt hn
  obtain ⟨_, hb, _, _, unit⟩ := Spot.mem_ballG.mp hg
  rw [factor g d, map_mul, map_mul, ← mul_assoc, lo close,
    ← mul_assoc, Place.postG_diagA, h.unit _ (regal_post v _ unit), h.up p hp v _ hb]

omit h in
private lemma map_ball (v : Spot ℚ (some p)) (G : GL2 ℤ) (hd : det G = 1) :
    GL2.map (Int.castRingHom v.F) G ∈ v.ballG := by
  simp [Spot.mem_ballG, hd, IsUltrametricDist.norm_intCast_le_one]

omit h in
private lemma bound (v : Spot ℚ (some p)) (n : ℕ) (z : ℤ) (d : (n:ℤ) ∣ z) :
    ‖(z : v.F)‖ ≤ ‖(n : v.F)‖ := by
  obtain ⟨k, rfl⟩ := d
  rw [Int.cast_mul, Int.cast_natCast, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one ..)

private lemma fieldwise (y) (arch : zen.place.readG y = 1)
    (finite : ∀ (p) (v : Spot ℚ (some p)) x, f (x * v.place.postG (v.place.readG y)) = f x) :
    ∀ x, f (x*y) = f x := by
  refine (Ade.placeG ℚ).bloom ∅ y (fun y => ∀ x, f (x*y) = f x) (by simp) ?_ ?_
  · intro v _ z _ hz x
    rw [← mul_assoc, hz]
    rcases v with ⟨_|p, v⟩
    · rw [Subsingleton.elim v zen]
      change f (x * zen.place.postG (zen.place.readG y)) = _
      rw [arch, map_one, mul_one]
    exact finite p v x
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_eq (h.continuous.comp (by fun_prop)) continuous_const)

omit h in
private lemma not_dvd (G : GL2 ℤ) (hd : det G = 1) (p : Primes)
    (c : (p.val:ℤ) ∣ G.c) : ¬ (p.val:ℤ) ∣ G.d := by
  intro d
  have u := dvd_sub (dvd_mul_of_dvd_right d G.a) (dvd_mul_of_dvd_right c G.b)
  rw [← val_det, hd] at u
  exact p.prop.not_dvd_one (Int.ofNat_dvd.mp u)

lemma diamond (stamp : Stamp S ω) (hs : S ∈ cofinite) :
    ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧
      ∀ G : GL2 ℤ, det G = 1 → (M:ℤ) ∣ G.c →
        ∀ g, f (crown (GL2.map (Int.castRingHom ℝ) G * g)) = tri G.d * f (crown g) := by
  have : Fintype (↥(Sᶜ)) := Set.Finite.fintype hs
  choose n pos mult tol using fun p : ↥(Sᶜ) => h.tolerance p.property
  let M := 3 * ∏ p, n p
  refine ⟨M, mul_pos (by decide) (Finset.prod_pos (fun _ _ => pos _)), dvd_mul_right _ _, ?_⟩
  intro G hd c g
  have close (p) : (n p : ℤ) ∣ G.c :=
    (Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem n (Finset.mem_univ p)) _)).trans c
  have d0 : G.d ≠ 0 := fun e =>
    not_dvd G hd triPrime ((Int.ofNat_dvd.mpr (dvd_mul_right 3 _)).trans c) (by rw [e]; simp)
  have dk (p : Primes) (d : (p.val:ℤ) ∣ G.d) : p ∈ S := by
    by_contra hp
    exact not_dvd G hd p ((Int.ofNat_dvd.mpr (mult ⟨p, hp⟩)).trans (close ⟨p, hp⟩)) d
  obtain ⟨z, reg, mark, rz⟩ := stamp.marker G.d d0 dk
  let a := crown (GL2.map (Int.castRingHom ℝ) G * g)
  let q := GL2.map Ade.diag (GL2.map (Int.castRingHom ℚ) G)
  let y := a⁻¹ * (q * crown g) * (scalar z)⁻¹
  suffices f (a*y) = f a by
    rw [← this]
    have e : a*y*scalar z = q*crown g := by simp [y, mul_assoc]
    rw [← h.rational (GL2.map (Int.castRingHom ℚ) G) (crown g)]
    change _ = _ * f (q * _)
    rw [← e, h.center, ← mul_assoc _ (ω z), mul_comm _ (ω z), mark, one_mul]
  have qr (v : Place ℚ) : v.readG q = GL2.map (Int.castRingHom v.F) G := by
    apply GL2.ext <;> simp [Place.readG, q]
  have sr (v : Place ℚ) : v.readG (scalar z) = scalar (v.readU z) := map_scalar _ _
  apply h.fieldwise
  · have same : zen.place.readG a =
        GL2.map (Int.castRingHom zen.F) G * zen.place.readG (crown g) := by
      unfold a
      rw [map_mul, map_mul]
      simp only [crown, MonoidHom.comp_apply, Place.readG_postG]
      exact congrArg (· * _) (by apply GL2.ext <;> simp)
    unfold y
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, same, qr, sr, reg.1]
    simp
  · intro p v x
    have trivial (g) : v.place.readG (crown g) = 1 := crown_root _ _ (by simp [sky])
    have ya :
        v.place.readG y = GL2.map (Int.castRingHom v.F) G * scalar (v.place.readU z)⁻¹ := by
      unfold y a
      rw [map_mul, map_mul, map_mul _ q, map_inv, map_inv, trivial, trivial, qr, sr, map_inv, inv_one,
        one_mul, mul_one]
    have unit : ‖((v.place.readU z)⁻¹).val‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, reg.2, inv_one]
    have ball : v.place.readG y ∈ v.ballG :=
      ya.symm ▸ mul_mem (map_ball v _ hd) (Spot.scalar_mem_ballG.mpr unit)
    by_cases hp : p ∈ S
    · exact (v.eK_act_fixed h.continuous).mp (h.sph p hp v) x _ ball
    refine tol ⟨p, hp⟩ v _ ball ?_ ?_ x
    · rw [ya, mul_d, scalar_b, mul_zero, zero_add, scalar_d, map_d, Int.coe_castRingHom]
      dsimp only
      rw [← rz p hp v, Units.mul_inv]
    · rw [ya, mul_c, scalar_c, mul_zero, add_zero, scalar_a, map_c, norm_mul, unit, mul_one]
      exact bound v _ _ (close _)
end Verse.Royal
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Cleave -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse
open Outer UpperHalfPlane CongruenceSubgroup
open scoped ModularForm Manifold Matrix

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

abbrev hue (g : GL2 ℝ) : ℍ := toGL g • UpperHalfPlane.I

def shade (g : GL2 ℝ) :=
  (Real.sqrt (det g:ℝ) : ℂ) / denom (toGL g) UpperHalfPlane.I

def Shine (f : GL2 (Ade ℚ) → ℂ) (F : ℍ → ℂ) : Prop :=
  ∀ g : GL2 ℝ, 0 < (det g:ℝ) → f (crown g) = shade g * F (hue g)

private abbrev pane (z : ℍ) : GL2 ℝ := upper z.re * diagA (Units.mk0 _ z.im_pos.ne')

private lemma hue_pane (z) : hue (pane z) = z := by
  apply UpperHalfPlane.ext
  rw [hue, coe_smul_of_det_pos (by simp [pane, z.im_pos])]
  change ((pane z).a * Complex.I + (pane z).b)/((pane z).c * Complex.I + (pane z).d) = _
  simp [pane]
  rw [add_comm]
  exact Complex.re_add_im z

private abbrev repaint (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  GL2.map (Int.castRingHom ℝ) (ofSL γ)

private lemma Shine.framed {F} (h : Shine f F) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℍ) :
    f (crown (repaint γ * pane z)) =
      (Real.sqrt z.im : ℂ) * (F ∣[(1:ℤ)] γ) z := by
  have d : (det (repaint γ * pane z) : ℝ) = z.im := by simp [repaint, pane]
  have u : denom (toGL (pane z)) UpperHalfPlane.I = 1 := by
    change (pane z).c * Complex.I + (pane z).d = _
    simp [pane]
  have e : toGL (pane z) • UpperHalfPlane.I = z := hue_pane z
  rw [h _ (by rw [d]; exact z.im_pos), shade, d, hue, map_mul, mul_smul, e,
    ModularForm.SL_slash_apply, denom_cocycle_σ, e, u, mul_one, σ,
    ite_eq_left (by simp [pane, z.im_pos])]
  have : toGL (repaint γ) = (γ : GL (Fin 2) ℝ) := by
    apply toGL.symm.injective
    rw [MulEquiv.symm_apply_apply]
    rfl
  rw [this, zpow_neg, zpow_one, div_eq_mul_inv, mul_assoc, mul_comm _ (F _)]
  rfl

def Gleam (M : ℕ) (F : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Gamma0 M, F ∣[(1:ℤ)] γ = tri (γ 1 1) • F

lemma Gleam.fixed {M F} (h : Gleam M F) (hd : 3 ∣ M) :
    ∀ γ ∈ (Gamma1 M : Subgroup (GL (Fin 2) ℝ)), F ∣[(1:ℤ)] γ = F := by
  rintro _ ⟨γ, hm, rfl⟩
  have d := ((Gamma1_mem ..).mp hm).2.1
  have one : (γ 1 1 : ZMod 3) = 1 := by
    simpa only [map_intCast, map_one] using congrArg (ZMod.castHom hd (ZMod 3)) d
  change F ∣[(1:ℤ)] γ = F
  rw [h γ (Gamma1_in_Gamma0 _ hm), one, map_one, one_smul]

private lemma Shine.zero {M F} (h : Shine f F) (bd : ∃ C, ∀ g, ‖f g‖ ≤ C)
    {c} (hc : IsCusp c (Gamma1 M)) : c.IsZeroAt F 1 := by
  obtain ⟨C, bd⟩ := bd
  rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono ?_)]
  · intro γ _
    refine squeeze_zero_norm (a := fun z => C / Real.sqrt z.im) ?_ ?_
    · intro z
      have p := Real.sqrt_pos.mpr z.im_pos
      rw [le_div_iff₀' p]
      simpa only [h.framed, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p] using bd (crown (repaint γ * pane z))
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_comap)
  · rintro _ ⟨γ, _, rfl⟩; exact ⟨γ, rfl⟩

lemma Royal.shines [Arch.Zenith] (h : Royal S ω t f) (stamp : Stamp S ω) (hs : S ∈ cofinite) :
    ∃ (M : ℕ) (F : CuspForm (Gamma1 M) 1), 0 < M ∧ 3 ∣ M ∧ Gleam M F ∧ Shine f F := by
  obtain ⟨M, pos, d, a⟩ := h.diamond stamp hs
  obtain ⟨F, hol, e⟩ := Arch.Zenith.rise zen f h.continuous h.bounded h.rational
    (by intro; rw [h.center, stamp.odd, neg_one_mul])
    (by intro z hz g; rw [h.center, stamp.zen_pos z hz, one_mul])
    (h.knob _) 1
  simp only [one_mul] at e
  have s : Shine f F := e
  have gl : Gleam M F := by
    intro γ hg
    funext z
    have c := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (Gamma0_mem.mp hg)
    have plain : f (crown (pane z)) = (Real.sqrt z.im : ℂ) * F z := by
      simpa only [repaint, map_one, one_mul, SlashAction.slash_one] using s.framed 1 z
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr z.im_pos).ne')
    rw [← s.framed, repaint, a _ (det_ofSL _) c, plain, mul_left_comm]
    rfl
  exact ⟨M, ⟨⟨F, gl.fixed d⟩, hol, s.zero h.bounded⟩, pos, d, gl, s⟩
end Verse
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Notes -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse
open Outer UpperHalfPlane CongruenceSubgroup
open scoped ModularForm Manifold Matrix

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

private lemma hue_upper (x : ℝ) (g) :
    (hue (upper x * g) : ℂ) = hue g + (x : ℂ) := by
  rw [hue, map_mul, mul_smul, coe_smul_of_det_pos (by simp)]
  change ((upper x).a * (hue g : ℂ) + (upper x).b) / ((upper x).c * (hue g : ℂ) + (upper x).d) = _
  simp

private lemma shade_upper (x : ℝ) (g) : shade (upper x * g) = shade g := by
  have val (g : GL2 ℝ) : denom (toGL g) UpperHalfPlane.I = g.c * Complex.I + g.d := rfl
  rw [shade, shade, val, val]
  simp

def gleam (z : ℂ) := Complex.exp (2*Real.pi*Complex.I*z)

def key (F : ℍ → ℂ) (n : ℕ) := (qExpansion 1 F).coeff n

lemma strictPeriod (M : ℕ) : 1 ∈ Subgroup.strictPeriods (Gamma1 M : Subgroup (GL (Fin 2) ℝ)) := by
  simp only [strictPeriods_Gamma1]
  exact AddSubgroup.mem_zmultiples _

variable {M : ℕ} {F : CuspForm (Gamma1 M) 1}

private lemma played (F : CuspForm (Gamma1 M) 1) (z : ℍ) :
    HasSum (fun n => key F n * gleam (n * (z : ℂ))) (F z) := by
  have : Fact (IsCusp OnePoint.infty (Gamma1 M)) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods zero_lt_one (strictPeriod M)⟩
  convert hasSum_qExpansion zero_lt_one
    (SlashInvariantFormClass.periodic_comp_ofComplex F (strictPeriod M))
    F.holo' (ModularFormClass.bdd_at_infty F) z using 1
  funext n
  rw [smul_eq_mul, gleam, Function.Periodic.qParam, ← Complex.exp_nat_mul, key]
  push_cast
  ring_nf

namespace Royal
variable (h : Royal S ω t f) (s : Shine f F)
include h s

lemma record (a : ℚˣ) (g) (hg : 0 < (det g:ℝ)) :
    note f a (diagA (liftU a) * g) =
      ∑' n : ℕ, if a.val = n then shade g * (key F n * gleam (n * (hue g : ℂ))) else 0 := by
  rw [note_coeff h.continuous h.toSinger.root]
  rw [VoiceScale.series (show Continuous (fun y => f (upper y * crown g)) from h.continuous.comp (GL2.continuous_upper.mul continuous_const)) (h.toSinger.root.periodic (crown g))
    Nat.cast (fun n => shade g * (key F n * gleam (n * (hue g : ℂ)))) ?_]
  · exact tsum_congr fun n => by split_ifs <;> rfl
  intro y
  obtain ⟨x, e⟩ := chime_full y
  rw [e, ← crown_upper, ← map_mul, s _ (by simpa), shade_upper]
  convert! (played F _).mul_left (shade g) using 1
  funext n
  rw [mode_chime, hue_upper, mul_assoc, mul_assoc, gleam, gleam, ← Complex.exp_add]
  ring_nf

lemma single (a : ℚˣ) (n : ℕ) (en : a.val = n) (g) (hg : 0 < (det g:ℝ)) :
    note f a (diagA (liftU a) * g) =
      shade g * (key F n * gleam (n * (hue g : ℂ))) := by
  rw [h.record s a g hg, en]
  simp

lemma first : key F 1 ≠ 0 := by
  obtain ⟨g, ne⟩ := h.audible
  rcases lt_or_gt_of_ne (det g).ne_zero with ng|pg
  · exfalso
    let y := (diagA (liftU (-1)))⁻¹ * g
    have p : 0 < (det y:ℝ) := by simpa [y, liftU]
    have z := h.record s (-1) y p
    rw [h.note_sign, mul_inv_cancel_left, note_one] at z
    apply ne
    rw [z]
    have no (n : ℕ) : (-1:ℚ) ≠ n := ((by norm_num : (-1:ℚ) < 0).trans_le (by positivity)).ne
    simp [no]
  have z := h.single s 1 1 (by simp) g pg
  intro e
  exact ne (by simpa [e, note_one] using z)

lemma solo (a : ℚˣ) (n : ℕ) (en : a.val = n) :
    (Real.sqrt (a.val : ℝ) : ℂ) * note f a 1 = key F n * gleam Complex.I := by
  have p : 0 < (a.val : ℝ) := by
    exact_mod_cast show (0 : ℚ) < a.val from lt_of_le_of_ne (by rw [en]; positivity) a.ne_zero.symm
  let g := diagA (liftU a)⁻¹
  have d : (det g:ℝ) = (a.val:ℝ)⁻¹ := by simp [g, liftU]
  have gp : 0 < (det g:ℝ) := by rw [d]; exact inv_pos.mpr p
  have w : (n:ℂ) * (hue g : ℂ) = Complex.I := by
    rw [hue, coe_smul_of_det_pos (by rw [det_toGL]; exact gp)]
    change (n:ℂ) * ((g.a*Complex.I+g.b)/(g.c*Complex.I+g.d)) = _
    rw [← Rat.cast_natCast, ← en]
    simp [g, liftU, -map_inv]
  have gl : denom (toGL g) UpperHalfPlane.I = 1 := by
    change g.c*Complex.I + g.d = _
    simp [g, -map_inv]
  rw [show 1 = diagA (liftU a) * g by simp [g], h.single s a n en g gp, w,
    shade, gl, d, div_one, Real.sqrt_inv, Complex.ofReal_inv, mul_inv_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr p).ne'
end Royal
end Verse
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Scale -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

namespace Verse
open Outer UpperHalfPlane CongruenceSubgroup
open scoped ModularForm Manifold Matrix

variable {S : Set Primes} {ω : (Ade ℚ)ˣ →* ℂ}
variable {t : Primes → ℂ} {f : GL2 (Ade ℚ) → ℂ}

private def high (a : ℚˣ) : ℂ := Real.sqrt (a.val : ℝ)

private def loud (f : GL2 (Ade ℚ) → ℂ) (a : ℚˣ) :=
  high a * note f a 1

namespace Royal
variable (h : Royal S ω t f)
include h

private lemma loud_recur (st : Stamp S ω) {p} (hp : p ∈ S)
    (a : ℚˣ) (n : ℕ) (en : a.val = n) :
    loud f (a * pulse p) + tri p * loud f (a / pulse p) = t p * loud f a := by
  let v : Spot ℚ (some p) := default
  have pp : 0 < (p:ℝ) := by exact_mod_cast p.prop.pos
  have sn : (Real.sqrt (p:ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pp).ne'
  have ha : ‖(a.val:v.F)‖ ≤ 1 := by rw [en, Rat.cast_natCast]; exact IsUltrametricDist.norm_natCast_le_one ..
  have r := h.recur hp v a ha 1
  have plus : high (a * pulse p) = high a * (Real.sqrt (p:ℝ) : ℂ) := by
    simp [high, Real.sqrt_mul' _ pp.le]
  have minus : high (a / pulse p) = high a / (Real.sqrt (p:ℝ) : ℂ) := by
    simp [high, Real.sqrt_div' _ pp.le]
  have sq : (p:ℂ) = (Real.sqrt (p:ℝ) : ℂ)^2 := by
    exact_mod_cast (Real.sq_sqrt pp.le).symm
  rw [sq] at r
  unfold loud
  rw [plus, minus, ← st.values p hp v]
  field_simp
  linear_combination -high a * r

private lemma depleted (st : Stamp S ω) (b : ℕ → ℂ) (one : b 1 = 1) (c : ℂ)
    (scale : ∀ (a : ℚˣ) (n : ℕ), a.val = n → b n = c * loud f a) :
    Depleted t S b := by
  refine ⟨one, ?_, ?_⟩
  · intro p hp n hn
    let a := Units.mk0 (n:ℚ) (by positivity)
    have en : a.val = n := rfl
    rw [scale (a * pulse p) _ (by simp [en, mul_comm]), scale a n en, mul_left_comm (t p),
      ← h.loud_recur st hp a n en, mul_add]
    congr 1
    rw [mul_left_comm c (tri p)]
    split
    next d =>
      rw [scale (a / pulse p) _ (by simp [Nat.cast_div d (Nat.cast_ne_zero.mpr p.prop.ne_zero), en])]
    next d =>
      let v : Spot ℚ (some p) := default
      have z : note f (a / pulse p) 1 = 0 := by
        by_contra ne
        have r := h.note_integral hp v _ _ ne
        rw [Units.val_div_eq_div_val, en, val_pulse, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
          norm_div, div_le_one v.norm_p_pos, (norm_nat_one v n).mpr d] at r
        exact v.norm_p_lt_one.not_ge r
      simp [loud, z]
  · intro p hp n hn
    let v : Spot ℚ (some p) := default
    let a := Units.mk0 ((p.val*n : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (mul_pos p.prop.pos hn).ne')
    rw [scale a _ rfl, loud, h.note_bad hp v, mul_zero, mul_zero]
    rw [Units.val_mk0, Rat.cast_natCast]
    exact lt_of_le_of_ne (IsUltrametricDist.norm_natCast_le_one ..) (fun e => (norm_nat_one ..).mp e (dvd_mul_right ..))

lemma goodOne [Arch.Zenith] (st : Stamp S ω) (hs : S ∈ cofinite) : GoodOne t S := by
  obtain ⟨M, F, pos, d, g, s⟩ := h.shines st hs
  let c := (key F 1)⁻¹
  refine ⟨M, c • F, pos, d, ?_, ?_⟩
  · intro γ hm
    change (c • ⇑F) ∣[(1:ℤ)] γ = _ • c • ⇑F
    rw [ModularForm.SL_smul_slash, g γ hm, smul_comm]
  · change Depleted _ _ (fun n => (qExpansion 1 (c • ⇑F)).coeff n)
    simp only [ModularForm.qExpansion_smul zero_lt_one (strictPeriod M), PowerSeries.coeff_smul, smul_eq_mul]
    refine h.depleted st (fun n => c * key F n) (inv_mul_cancel₀ (h.first s)) (c / gleam Complex.I) ?_
    intro a n en
    rw [loud, high, h.solo s a n en, mul_comm _ (gleam _), ← mul_assoc, gleam, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]

end Royal
end Verse

theorem whistle [Arch.Zenith] : Whistle where
  band _ occ pads := by
    obtain ⟨_, h⟩ := Verse.crown_exists occ pads
    exact h.band
  goodOne hs occ pads sq od vals := by
    obtain ⟨_, h⟩ := Verse.crown_exists occ pads
    exact h.goodOne ⟨occ.principal, sq, od _, vals⟩ hs
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Turn -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

open Amp
namespace Singer

lemma knob_auto (h : Knob) {v w : Spot K none} (σ : K →+* K) (e : w.under σ = v) :
    (h.ade v).push (Ade.mapG σ) = h.ade w := by
  rw [Knob.ade, push_push _ v.place.continuous_postG (Ade.continuous_mapG _),
    Knob.ade, ← h.push_loc v w (Spot.continuous_map σ e) (Spot.deg_endo σ e),
    push_push _ (Spot.continuous_mapG _ _) w.place.continuous_postG]
  simp only [Spot.mapG_post_endo σ e]

lemma turn_act (cf : Continuous f) (σ : K →+* K) (A : Amp (GL2 (Ade K))) :
    A.act (f ∘ Ade.mapG σ) = ((A.push (Ade.mapG σ)).act f) ∘ Ade.mapG σ := by
  funext x
  simp only [Amp.act, Function.comp_apply, map_mul]
  rw [push_apply _ (Ade.continuous_mapG _) (show Continuous (fun y => f (Ade.mapG σ x * y)) from cf.comp (continuous_const.mul continuous_id))]

lemma promote (σ : K →+* K) : ∃ e : K ≃+* K, e.toRingHom = σ := by
  have : Function.Surjective σ := (LinearMap.injective_iff_surjective
    (f := ((σ.toRatAlgHom).toLinearMap))).mp σ.injective
  exact ⟨RingEquiv.ofBijective _ ⟨σ.injective, this⟩, rfl⟩

lemma turn (hf : Singer S 1 t f) (σ : K →+* K) (t' : Tones K)
    (eq : ∀ p ∈ S, ∀ w, t p w = t' p (w.under σ)) :
    Singer S 1 t' (f ∘ Ade.mapG σ) where
  continuous := hf.continuous.comp (Ade.continuous_mapG σ)
  bounded := hf.bounded.imp (fun _ h x => h _)
  rational g x := by
    change f (Ade.mapG σ (Ade.diagG g * x)) = _
    rw [map_mul, Ade.mapG_diagG]
    exact hf.rational ..
  center z x := by
    change f (GL2.map _ _) = _
    rw [map_mul, map_scalar, hf.center]; rfl
  knob v h := by
    obtain ⟨w, e⟩ := Spot.under_surjective σ v
    rw [turn_act hf.continuous, knob_auto h σ e, hf.knob]
  sph p hp v := by
    obtain ⟨w, e⟩ := Spot.under_surjective σ v
    rw [turn_act hf.continuous, Spot.eK_auto σ e, hf.sph p hp]
  tone p hp v := by
    obtain ⟨w, e⟩ := Spot.under_surjective σ v
    rw [turn_act hf.continuous, Spot.T_auto σ e, hf.tone p hp, eq p hp, e]; rfl
  cusp := by
    obtain ⟨e, rfl⟩ := promote σ
    intro g
    let x := Ade.mapG e.toRingHom g
    convert! (holoMean_map (hf.continuous.comp (GL2.continuous_upper.mul continuous_const)) (hf.root.periodic x) e).trans (hf.cusp x)
      using 2
    funext y
    change f (GL2.map _ _) = _
    rw [map_mul, map_upper]
    rfl

lemma turn_voice (hf : Singer S ω t f) (σ : K →+* K) :
    voice (f ∘ Ade.mapG σ) 1 = voice f 1 := by
  obtain ⟨e, rfl⟩ := promote σ
  have := hf.continuous
  unfold voice
  rw [← holoMean_map (show Continuous (fun x => Ade.ψ (-x) * f (upper x * 1)) from (Ade.continuous_ψ.comp continuous_neg).mul (hf.continuous.comp (GL2.continuous_upper.mul continuous_const))) (hf.root.wrap 1) e]
  refine congrArg (holoMean K) (funext fun x => ?_)
  change Ade.ψ _ * f (GL2.map _ _) = _
  rw [mul_one, map_upper, mul_one, ← map_neg, Ade.ψ_iso]

lemma conjugate (occ : Occurs S 1 t) (σ : K →+* K) :
    Occurs S 1 (fun p v => t p (v.under σ)) := by
  obtain ⟨e, rfl⟩ := promote σ
  obtain ⟨f, hf, n⟩ := occ
  refine ⟨_, hf.turn e.symm.toRingHom _ (fun p _ w => ?_), ?_⟩
  · rw [← Spot.under_comp, show e.symm.toRingHom.comp e.toRingHom = RingHom.id K by ext; simp, Spot.under_id]
  · intro h
    apply n; funext x
    have inv (a) : Ade.map e.symm.toRingHom (Ade.map e.toRingHom a) = a := by
      apply Ade.ext; intro r; apply B.ext; intro b; simp; apply congrArg (a r); apply XL.Seed.Emb.ext; intro y; simp
    have : Ade.mapG e.symm.toRingHom (Ade.mapG e.toRingHom x) = x := by
      apply GL2.ext <;> exact inv _
    simpa only [Function.comp_apply, this, Pi.zero_apply] using congrFun h (Ade.mapG e.toRingHom x)
end Singer
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Twist -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

variable (χ : (Ade K)ˣ →* ℂ)
open Amp

private lemma bend (cf : Continuous f) (cc : Continuous χ)
    {A : Amp (GL2 (Ade K))} {c : ℂ} (h : A.Within {y | χ (det y) = c}) (x) :
    A.act (fun y => χ (det y) * f y) x = χ (det x) * c * A.act f x := by
  unfold act
  have h1 : Continuous (fun y => f (x * y)) := cf.comp (continuous_const.mul continuous_id)
  have h2 : Continuous (fun y => χ (det (x * y)) * f (x * y)) :=
    (cc.comp (GL2.continuous_det.comp (continuous_const.mul continuous_id))).mul h1
  have h3 : Continuous (fun y => χ (det x) * c * f (x * y)) := continuous_const.mul h1
  rw [← eval_left _ _ h1]
  exact h h2 h3 (fun y (hy : χ (det y) = _) => by
    simp only [map_mul, hy])

private lemma withinBall {p} (v : Spot K (some p))
    (h : ∀ z : v.Fˣ, ‖z.val‖ = 1 → χ (v.place.postU z) = 1) :
    v.eK.Within {y | χ (det y) = 1} :=
  v.eK_avg.within.mono (by
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_ofPred_eq, Place.det_postG]
    exact h _ (Spot.mem_ballG.mp hx).2.2.2.2)

private lemma withinT {p} (v : Spot K (some p))
    (h : ∀ z : v.Fˣ, ‖z.val‖ = 1 → χ (v.place.postU z) = 1) :
    v.T.Within {y | χ (det y) = χ v.P} :=
  ((((withinBall χ v h).mul (within_point _)).mul (withinBall χ v h)).smul _).mono (by
    rintro _ ⟨_, ⟨x, hx, _, rfl, rfl⟩, y, hy, rfl⟩
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy])

lemma bend_occurs (occ : Occurs S ω t)
    (cc : Continuous χ)
    (d : ℕ) (pos : 0 < d) (power : χ ^ d = 1)
    (principal : ∀ a, χ (Ade.diagU a) = 1)
    (unit : ∀ p ∈ S, ∀ v : Spot K (some p), ∀ z : v.Fˣ, ‖z.val‖ = 1 →
      χ (v.place.postU z) = 1) :
    Occurs S (ω * χ ^ 2) (fun p (v : Spot K (some p)) => χ v.P * t p v) := by
  obtain ⟨f, hf, nf⟩ := occ
  have cf := hf.continuous
  have modulus (z) : ‖χ z‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one pos.ne').mp
    rw [← norm_pow, ← MonoidHom.pow_apply, power, MonoidHom.one_apply, norm_one, one_pow]
  refine ⟨fun y => χ (det y) * f y, ?_, ?_⟩
  case refine_2 =>
    obtain ⟨x, hx⟩ := Function.ne_iff.mp nf
    exact Function.ne_iff.mpr ⟨x, mul_ne_zero (Group.isUnit _ |>.map χ).ne_zero hx⟩
  refine ⟨(cc.comp GL2.continuous_det).mul cf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [norm_mul, modulus] using hf.bounded
  · intro g x; rw [map_mul, det_map, map_mul, hf.rational]
    exact congrArg (· * f x) ((congrArg (· * _) (principal (det g))).trans (one_mul _))
  · intro z x
    rw [map_mul, det_scalar, map_mul, map_pow, hf.center, MonoidHom.mul_apply, MonoidHom.pow_apply]
    ac_rfl
  · intro v h; funext x
    rw [bend χ cf cc (c:=1), mul_one, hf.knob]
    refine (h.within_power_ade v d pos.ne').mono ?_
    rintro y ⟨z, e⟩
    simp only [Set.mem_ofPred_eq, ← e, map_pow, ← MonoidHom.pow_apply, power, MonoidHom.one_apply]
  · intro p hp v; funext x
    rw [bend χ cf cc (withinBall _ _ (unit p hp _)), mul_one, hf.sph p hp]
  · intro p hp v; funext x
    rw [bend χ cf cc (withinT _ _ (unit p hp _)), hf.tone p hp]
    simp only [Pi.smul_apply, smul_eq_mul]
    ac_rfl
  · intro g
    simp only [map_mul, det_upper, one_mul]
    rw [eval_left _ _ (show Continuous (fun x => f (upper x * g)) from cf.comp (GL2.continuous_upper.mul continuous_const)), hf.cusp, mul_zero]
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Whit.Sent -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K]

variable {S : Set Primes} {ω : (Ade K)ˣ →* ℂ} {t : Tones K}
variable {f g : GL2 (Ade K) → ℂ}

private lemma uniq {W : Amp (GL2 (Ade K))} (good : ∀ p ∈ S, Good K p) (ac : AllComplex K)
    (pad : Pad S W) (hf : Singer S 1 t f) (wf : W.act f = f)
    (hg : Singer S 1 t g) (wg : W.act g = g) (eq : voice f 1 = voice g 1) :
    f = g := by
  refine sub_eq_zero.mp ((hf.sub hg).taut good ac pad
    (by rw [Amp.act_sub _ hf.continuous hg.continuous, wf, wg]) ?_)
  rw [voice_sub hf.continuous hg.continuous, Pi.sub_apply, eq, sub_self]

theorem lyric : Lyric where
  attune good occ pads := by
    obtain ⟨_, hf, nf⟩ := occ
    exact hf.tune_up good nf pads
  thin := by
    intro K _ _ S t W f g good ac pad hf wf hg wg ng
    have ne : voice g 1 ≠ 0 := fun e => ng (hg.taut good ac pad wg e)
    refine ⟨voice f 1 / voice g 1, uniq good ac pad hf wf (hg.smul _)
      (by rw [Amp.act_smul _ _ hg.continuous, wg]) ?_⟩
    rw [voice_smul _ hg.continuous, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ ne]
  fixed := by
    intro K _ _ S t W f good ac pad hf wf σ stable push
    change W.push (Ade.mapG σ) = W at push
    have H := uniq good ac pad (hf.turn σ t (fun p hp v => (stable p hp v).symm))
      (by rw [Singer.turn_act hf.continuous, push, wf]) hf wf (hf.turn_voice σ)
    exact congrFun H
  conjugate := Singer.conjugate
  twist occ χ := bend_occurs χ occ
end OAI.NumberTheory.RankCircuits.LT
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Might -/
section
section
namespace OAI.NumberTheory.RankCircuits.LT

open scoped XL.Assembly in
theorem might [XL.Seed.Cottage] : XL.Seed.Might := by
  have : Kernel.GroundFloor := Kernel.groundFloor
  have : CFT.Post := CFT.donePost
  have : CFT.Global := CFT.doneGlobal
  have : Dihedral := Theta.dihedral
  have : Geo.Law := Geo.law
  have : FiniteLaw := finiteLaw
  have : PadLaw := padLaw
  have : Arch.Law := Arch.law
  have : Arch.Zenith := Arch.zenith
  have : Lyric := lyric
  have : Whistle := whistle
  have : Kernel.Playback := Kernel.playback
  have : Descent := Match.descent
  exact Outer.doneMight

end OAI.NumberTheory.RankCircuits.LT
end
end

/- @MOD OAI.NumberTheory.RankCircuits.LT.Coda -/
section
section
namespace OAI.NumberTheory.RankCircuits.LT

open scoped XL.Assembly in
theorem modularity : XL.Modularity :=
  XL.Assembly.modularity_of_might might

end OAI.NumberTheory.RankCircuits.LT
end
end

