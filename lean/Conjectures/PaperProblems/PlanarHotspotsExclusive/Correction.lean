import Conjectures.PaperProblems.PlanarHotspotsExclusive.Mode
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Projection

/- SPDX-License-Identifier: Apache-2.0
The weighted inhomogeneous equation at a putative critical point.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof

structure Critical (D : Domain) (F : ℂ → ℂ) : Prop where
  sm : ContDiffOn ℝ ∞ F D.U
  zero : F D.p = 0
  lp : MemLp F 2 D.m
  ne : ¬ F =ᵐ[D.m] 0
  der : MemLp (dz F) 2 D.m
  pde : ∀ x ∈ D.U, dz (db F) x = (-(D.mu:ℂ) / 4) * F x
  energy : 4 * sq D.m (dz F) = D.mu * sq D.m F

lemma Mode.critical {D : Domain} {u : ℂ → ℝ} (h : Mode D u) (hz : gradient u D.p = 0) :
    Critical D (gradient u) :=
  ⟨h.grad_sm,hz,h.gr,h.grad_ne,h.grad_dz_lp,fun _ hx => h.grad_second hx,h.grad_eq_energy⟩

namespace Chart
variable {D : Domain} (c : Chart D) {F : ℂ → ℂ} {x : ℂ}

def T (F : ℂ → ℂ) (x : ℂ) := F x / conj (c.w x)
def coeff (F : ℂ → ℂ) := db F D.p / conj (deriv c.w D.p)
def remainder (F : ℂ → ℂ) (x : ℂ) := db F x - c.coeff F * conj (deriv c.w x)
def A (F : ℂ → ℂ) (x : ℂ) := c.remainder F x / conj (c.w x)

lemma T_lp (h : Critical D F) : MemLp (c.T F) 2 D.m :=
  c.quot_bar_lp h.sm h.zero h.lp

lemma T_pos (h : Critical D F) : 0 < sq D.m (c.W (c.T F)) := by
  apply sq_pos (c.W_lp (c.T_lp h))
  intro he
  apply h.ne
  filter_upwards [D.vae,he] with x hx heq
  change c.e x * (F x / conj (c.w x)) = 0 at heq
  exact (div_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left (c.e_ne hx.1))).resolve_right
    (c.cw_ne_v hx)

lemma remainder_zero (F : ℂ → ℂ) : c.remainder F D.p = 0 := by
  have hp : conj (deriv c.w D.p) ≠ 0 := by simpa using c.w_deriv_ne D.mem
  rw [remainder,coeff,div_mul_cancel₀ _ hp,sub_self]

lemma remainder_sm (h : Critical D F) :
    ContDiffOn ℝ ∞ (c.remainder F) D.U :=
  (smooth_db D.op h.sm).sub (contDiffOn_const.mul (sm_conj c.wp_sm))

lemma remainder_dz (h : Critical D F) (hx : x ∈ D.U) :
    dz (c.remainder F) x = (-(D.mu:ℂ) / 4) * F x := by
  have hd := diff_at D.op (smooth_db D.op h.sm) hx
  have hw := c.wp_diff.differentiableAt (D.nhds hx)
  have hc := diff_conj (hw.restrictScalars ℝ)
  have hh : DifferentiableAt ℝ (fun y => c.coeff F * conj (deriv c.w y)) x := hc.const_mul _
  unfold remainder
  rw [dz_sub hd hh,h.pde _ hx,dz_const_mul _ hc,dz_conj (hw.restrictScalars ℝ),
    db_holo hw.hasDerivAt,map_zero,mul_zero,sub_zero]

lemma M_critical (h : Critical D F) : MemLp (c.M F) 2 D.m :=
  c.M_of_L (h.sm.mono D.vu) h.lp (D.near h.sm.continuousOn) (c.L_lp h.lp h.der)

lemma W_remainder_lp (h : Critical D F) : MemLp (c.W (c.remainder F)) 2 D.m := by
  have hr : MemLp (fun x => c.coeff F * conj (deriv c.w x)) 2 D.m := by
    let := D.fin
    exact (lp_conj (c.wp_top.mono_exponent (by simp))).const_mul _
  have he : c.W (c.remainder F) =
      c.M F - c.W (fun x => c.coeff F * conj (deriv c.w x)) := by
    funext x
    simp only [W,M,remainder,Pi.sub_apply,mul_sub]
  rw [he]
  exact (c.M_critical h).sub (c.W_lp hr)

lemma A_sm (h : Critical D F) : ContDiffOn ℝ ∞ (c.A F) D.V :=
  c.quot_bar_sm (c.remainder_sm h)

lemma A_near (h : Critical D F) : BoundedNear D.p (c.A F) :=
  c.quot_bar_near (c.remainder_sm h) (c.remainder_zero F)

lemma W_A_lp (h : Critical D F) : MemLp (c.W (c.A F)) 2 D.m := by
  refine c.ratio_lp (c.W_remainder_lp h) (c.W_sm (c.A_sm h)).continuousOn
    (c.W_near (c.A_near h)) ?_
  intro x hx
  rw [W,W,norm_mul,norm_mul,mul_left_comm _ ‖c.e x‖,A,c.ratio_cw _ hx]

lemma A_dz (h : Critical D F) (hx : x ∈ D.V) :
    dz (c.A F) x = (-(D.mu:ℂ) / 4) * c.T F x := by
  have he : (fun y => c.A F y * conj (c.w y)) =ᶠ[𝓝 x] c.remainder F := by
    filter_upwards [D.vo.mem_nhds hx] with y hy
    rw [A,div_mul_cancel₀ _ (c.cw_ne_v hy)]
  have hh := dz_eq he
  have hw := c.w_real hx.1
  rw [dz_mul (diff_at D.vo (c.A_sm h) hx) (diff_conj hw),dz_conj hw,db_holo (c.at_w hx.1),
    map_zero,mul_zero,add_zero,c.remainder_dz h hx.1] at hh
  rw [T,← mul_div_assoc,← hh,mul_div_cancel_right₀ _ (c.cw_ne_v hx)]

theorem estimate (h : Critical D F) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D.U ∧ ContinuousOn g (closure D.U) ∧
      sq D.m (c.W (fun x => c.A F x - conj (g x))) < D.mu / 8 * sq D.m (c.W (c.T F)) :=
  c.approximate (c.A_sm h) (c.W_A_lp h) (c.A_near h) (c.W_lp (c.T_lp h)) (c.T_pos h)
    fun _ hx => c.A_dz h hx

end Chart
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
An antiholomorphic correction with prescribed derivative at the center.
-/
noncomputable section
open MeasureTheory Complex Set Filter Metric
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof.Chart

variable {D : Domain} (c : Chart D) {F H g : ℂ → ℂ} {x : ℂ}

def P (F H : ℂ → ℂ) (x : ℂ) := (F x - H x) / c.w x
def Q (H : ℂ → ℂ) (x : ℂ) := H x / conj (c.w x)

structure Primitive (c : Chart D) (F H g : ℂ → ℂ) : Prop where
  sm : ContDiffOn ℝ ∞ H D.U
  zero : H D.p = 0
  lp : MemLp H 2 D.m
  anti : ∀ x ∈ D.U, dz H x = 0
  db_eq : ∀ x ∈ D.U, db H x = c.coeff F * conj (deriv c.w x) + conj (c.w x) * conj (g x)

lemma primitive_correct (F : ℂ → ℂ) (hg : DifferentiableOn ℂ g D.U)
    (hc : ContinuousOn g (closure D.U)) :
    ∃ H, Primitive c F H g := by
  let b (x : ℂ) := conj (c.coeff F) * deriv c.w x + c.w x * g x
  have hb : DifferentiableOn ℂ b D.U :=
    (c.wp_diff.const_mul (conj (c.coeff F))).add (c.w_diff.mul hg)
  obtain ⟨v,hv,hv'⟩ := c.primitive b hb
  have hd : DifferentiableOn ℂ v D.U :=
    fun z hz => (hv' z hz).differentiableAt.differentiableWithinAt
  refine ⟨fun x => conj (v x),sm_conj ((hd.contDiffOn D.op).restrict_scalars ℝ),
    by rw [hv,map_zero],?_,?_,?_⟩
  · obtain ⟨C,hC,hb'⟩ := c.deriv_bound
    obtain ⟨B,hB⟩ := D.compact.exists_bound_of_continuousOn hc
    let K := ‖c.coeff F‖ * C + B
    have hK : ∀ x ∈ D.U, ‖deriv v x‖ ≤ K := by
      intro x hx
      rw [(hv' x hx).deriv]
      unfold b
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_conj]
      exact add_le_add (mul_le_mul_of_nonneg_left (hb' x hx) (norm_nonneg _))
        ((mul_le_of_le_one_left (norm_nonneg _) (c.norm_lt hx).le).trans (hB x (subset_closure hx)))
    have hk0 : 0 ≤ K := (norm_nonneg _).trans (hK D.p D.mem)
    let := D.fin
    apply MemLp.of_bound ((conjCLE.continuous.comp_continuousOn hd.continuousOn).aestronglyMeasurable
      D.ms) (K * diam D.U)
    filter_upwards [D.ae] with x hx
    have h := D.cv.norm_image_sub_le_of_norm_deriv_le
      (fun z hz => (hv' z hz).differentiableAt) hK D.mem hx
    rw [hv,sub_zero,← dist_eq_norm] at h
    rw [Function.comp_apply,conjCLE_apply,norm_conj]
    exact h.trans (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem D.bd hx D.mem) hk0)
  · intro x hx
    have he := hv' x hx
    rw [dz_conj (he.differentiableAt.restrictScalars ℝ),db_holo he,map_zero]
  · intro x hx
    have he := hv' x hx
    rw [db_conj (he.differentiableAt.restrictScalars ℝ),dz_holo he]
    simp only [b,map_add,map_mul,starRingEnd_self_apply]

lemma wP (F H : ℂ → ℂ) (hx : x ∈ D.V) :
    c.w x * c.P F H x = F x - H x := mul_div_cancel₀ _ (c.w_ne_v hx)

lemma wQ (H : ℂ → ℂ) (hx : x ∈ D.V) :
    conj (c.w x) * c.Q H x = H x := mul_div_cancel₀ _ (c.cw_ne_v hx)

lemma P_sm (hf : ContDiffOn ℝ ∞ F D.U) (hh : ContDiffOn ℝ ∞ H D.U) :
    ContDiffOn ℝ ∞ (c.P F H) D.V := c.quot_sm (hf.sub hh)

lemma Q_sm (hh : ContDiffOn ℝ ∞ H D.U) :
    ContDiffOn ℝ ∞ (c.Q H) D.V := c.quot_bar_sm hh

lemma P_db (h : Critical D F) (hp : Primitive c F H g) (hx : x ∈ D.V) :
    c.w x * db (c.P F H) x = conj (c.w x) * (c.A F x - conj (g x)) := by
  have he : (fun y => c.w y * c.P F H y) =ᶠ[𝓝 x] fun y => F y - H y :=
    mem_of_superset (D.vo.mem_nhds hx) fun _ hy => c.wP F H hy
  have hh := PlanarHotspotsExclusiveProof.db_eq he
  rw [db_mul (c.w_real hx.1) (diff_at D.vo (c.P_sm h.sm hp.sm) hx),db_holo (c.at_w hx.1),
    zero_mul,zero_add,db_sub (diff_at D.op h.sm hx.1) (diff_at D.op hp.sm hx.1),hp.db_eq _ hx.1] at hh
  rw [hh,mul_sub,A,mul_div_cancel₀ _ (c.cw_ne_v hx),remainder]
  ring

lemma P_norm (h : Critical D F) (hp : Primitive c F H g) (hx : x ∈ D.V) :
    ‖c.M (c.P F H) x‖ = ‖c.W (fun y => c.A F y - conj (g y)) x‖ := by
  have he := congrArg norm (c.P_db h hp hx)
  rw [norm_mul,norm_mul,norm_conj] at he
  rw [M,W,norm_mul,norm_mul,mul_left_cancel₀ (norm_ne_zero_iff.mpr (c.w_ne_v hx)) he]

end PlanarHotspotsExclusiveProof.Chart
end

/- SPDX-License-Identifier: Apache-2.0
The corrected decomposition F = wP + conj(w)Q.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof.Chart

variable {D : Domain} (c : Chart D) {F H : ℂ → ℂ} {x : ℂ}

structure Correction (c : Chart D) (F H : ℂ → ℂ) : Prop where
  sm : ContDiffOn ℝ ∞ H D.U
  zero : H D.p = 0
  lp : MemLp H 2 D.m
  anti : ∀ x ∈ D.U, dz H x = 0
  der : MemLp (c.M (c.P F H)) 2 D.m
  gain : sq D.m (c.M (c.P F H)) < D.mu / 8 * sq D.m (c.W (c.T F))

theorem exists_correction (h : Critical D F) : ∃ H, Correction c F H := by
  obtain ⟨g,hg,hc,he⟩ := c.estimate h
  obtain ⟨H,hp⟩ := c.primitive_correct F hg hc
  have hi : MemLp (c.W (fun x => c.A F x - conj (g x))) 2 D.m := by
    have he' : c.W (fun x => c.A F x - conj (g x)) = c.W (c.A F) - c.W (fun x => conj (g x)) := by
      funext x
      simp only [Pi.sub_apply,W,mul_sub]
    rw [he']
    exact (c.W_A_lp h).sub (c.W_lp (lp_conj (D.lp hc)))
  refine ⟨H,hp.sm,hp.zero,hp.lp,hp.anti,?_,?_⟩
  · apply hi.mono (D.vmeas (c.M_sm D.vo D.vu (c.P_sm h.sm hp.sm)).continuousOn)
    exact D.vae.mono fun _ hx => (c.P_norm h hp hx).le
  · refine lt_of_eq_of_lt ?_ he
    apply integral_congr_ae
    filter_upwards [D.vae] with x hx using by rw [c.P_norm h hp hx]

namespace Correction
variable {c : Chart D} (k : Correction c F H)
include k

lemma P_smooth (h : Critical D F) : ContDiffOn ℝ ∞ (c.P F H) D.V := c.P_sm h.sm k.sm
lemma Q_smooth : ContDiffOn ℝ ∞ (c.Q H) D.V := c.Q_sm k.sm

lemma P_lp (h : Critical D F) : MemLp (c.P F H) 2 D.m :=
  c.quot_lp (h.sm.sub k.sm) (by rw [h.zero,k.zero,sub_zero]) (h.lp.sub k.lp)

lemma P_near (h : Critical D F) : BoundedNear D.p (c.P F H) :=
  c.quot_near (h.sm.sub k.sm) (by rw [h.zero,k.zero,sub_zero])

lemma Q_lp : MemLp (c.Q H) 2 D.m := c.quot_bar_lp k.sm k.zero k.lp
lemma Q_near : BoundedNear D.p (c.Q H) := c.quot_bar_near k.sm k.zero

lemma P_at (h : Critical D F) (hx : x ∈ D.V) : DifferentiableAt ℝ (c.P F H) x :=
  diff_at D.vo (k.P_smooth h) hx

lemma Q_at (hx : x ∈ D.V) : DifferentiableAt ℝ (c.Q H) x :=
  diff_at D.vo k.Q_smooth hx

lemma Q_dz (hx : x ∈ D.V) : dz (c.Q H) x = 0 := by
  have he : (fun y => conj (c.w y) * c.Q H y) =ᶠ[𝓝 x] H :=
    mem_of_superset (D.vo.mem_nhds hx) fun _ hy => c.wQ H hy
  have hh := dz_eq he
  have hw := c.w_real hx.1
  rw [dz_mul (diff_conj hw) (k.Q_at hx),dz_conj hw,db_holo (c.at_w hx.1),map_zero,
    zero_mul,zero_add,k.anti _ hx.1] at hh
  exact (mul_eq_zero.mp hh).resolve_left (c.cw_ne_v hx)

lemma field_dz (h : Critical D F) (hx : x ∈ D.V) :
    dz F x = deriv c.w x * c.P F H x + c.w x * dz (c.P F H) x := by
  have he : (fun y => c.w y * c.P F H y) =ᶠ[𝓝 x] fun y => F y - H y :=
    mem_of_superset (D.vo.mem_nhds hx) fun _ hy => c.wP F H hy
  have hh := dz_eq he
  rw [dz_mul (c.w_real hx.1) (k.P_at h hx),dz_holo (c.at_w hx.1),
    dz_sub (diff_at D.op h.sm hx.1) (diff_at D.op k.sm hx.1),k.anti _ hx.1,sub_zero] at hh
  exact hh.symm

lemma L_bound (h : Critical D F) :
    MemLp (c.L (c.P F H)) 2 D.m ∧
      sq D.m (c.L (c.P F H)) ≤ sq D.m (c.M (c.P F H)) + 2 * sq D.m (c.J (c.P F H)) :=
  c.weighted (k.P_smooth h) (k.P_lp h) (k.P_near h) k.der

lemma P_dz_lp (h : Critical D F) : MemLp (dz (c.P F H)) 2 D.m := by
  have hw : MemLp (fun x => conj (c.w x)) ⊤ D.m :=
    conjCLE.toContinuousLinearMap.comp_memLp' c.w_top
  refine (((k.L_bound h).1.add (hw.fun_mul h.der (r:=2))).add
    (c.s_top.fun_mul (k.P_lp h) (r:=2))).ae_eq ?_
  filter_upwards [D.vae] with x hx
  simp only [Pi.add_apply,k.field_dz h hx,L,s,c.e_eq]
  ring

end Correction

lemma decompose (F H : ℂ → ℂ) (hx : x ∈ D.V) :
    F x = c.w x * c.P F H x + conj (c.w x) * c.Q H x := by
  rw [c.wP F H hx,c.wQ H hx,sub_add_cancel]

end PlanarHotspotsExclusiveProof.Chart
end

/- SPDX-License-Identifier: Apache-2.0
Two disk multipliers and their derivatives on the punctured domain.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof.Chart

variable {D : Domain} (c : Chart D) {F H : ℂ → ℂ} {x : ℂ}

def plus (F H : ℂ → ℂ) (x : ℂ) :=
  c.w x * c.w x * c.P F H x + c.Q H x
def minus (F H : ℂ → ℂ) (x : ℂ) :=
  c.P F H x + conj (c.w x) * conj (c.w x) * c.Q H x

lemma plus_eq (F H : ℂ → ℂ) (hx : x ∈ D.V) :
    c.plus F H x = c.w x * F x + c.e x * c.Q H x := by
  rw [plus,c.decompose F H hx,c.e_eq]
  ring

lemma minus_eq (F H : ℂ → ℂ) (hx : x ∈ D.V) :
    c.minus F H x = conj (c.w x) * F x + c.e x * c.P F H x := by
  rw [minus,c.decompose F H hx,c.e_eq]
  ring

namespace Correction
variable {c : Chart D} (k : Correction c F H) (h : Critical D F)
include k h

lemma plus_smooth : ContDiffOn ℝ ∞ (c.plus F H) D.V :=
  (((c.w_smooth.mul c.w_smooth).mono D.vu).mul (k.P_smooth h)).add k.Q_smooth

lemma minus_smooth : ContDiffOn ℝ ∞ (c.minus F H) D.V := by
  have hw := (sm_conj c.w_smooth).mono D.vu
  exact (k.P_smooth h).add ((hw.mul hw).mul k.Q_smooth)

lemma plus_lp : MemLp (c.plus F H) 2 D.m :=
  ((c.w_top.fun_mul c.w_top (r:=⊤)).fun_mul (k.P_lp h)).add k.Q_lp

lemma minus_lp : MemLp (c.minus F H) 2 D.m := by
  have hw : MemLp (fun x => conj (c.w x)) ⊤ D.m :=
    conjCLE.toContinuousLinearMap.comp_memLp' c.w_top
  exact (k.P_lp h).add ((hw.fun_mul hw (r:=⊤)).fun_mul k.Q_lp)

lemma plus_dz (hx : x ∈ D.V) :
    dz (c.plus F H) x = 2 * c.w x * deriv c.w x * c.P F H x +
      c.w x * c.w x * dz (c.P F H) x := by
  have hw := c.w_real hx.1
  have hw' : DifferentiableAt ℝ (fun y => c.w y * c.w y) x := hw.mul hw
  have hp := k.P_at h hx
  have ht : DifferentiableAt ℝ (fun y => c.w y * c.w y * c.P F H y) x := hw'.mul hp
  unfold plus
  rw [dz_add ht (k.Q_at hx),dz_mul hw' hp,dz_mul hw hw,k.Q_dz hx,dz_holo (c.at_w hx.1)]
  ring

omit h in
lemma minus_dz (hp : DifferentiableAt ℝ (c.P F H) x) (hx : x ∈ D.V) :
    dz (c.minus F H) x = dz (c.P F H) x := by
  have hw := diff_conj (c.w_real hx.1)
  have hw' : DifferentiableAt ℝ (fun y => conj (c.w y) * conj (c.w y)) x := hw.mul hw
  have hq := k.Q_at hx
  have ht : DifferentiableAt ℝ (fun y => conj (c.w y) * conj (c.w y) * c.Q H y) x :=
    hw'.mul hq
  unfold minus
  rw [dz_add hp ht,dz_mul hw' hq,dz_mul hw hw,k.Q_dz hx,dz_conj (c.w_real hx.1),
    db_holo (c.at_w hx.1),map_zero]
  ring

lemma plus_der : MemLp (dz (c.plus F H)) 2 D.m := by
  have ha : MemLp (fun x => 2 * c.w x * deriv c.w x * c.P F H x) 2 D.m :=
    ((c.w_top.const_mul 2).fun_mul c.wp_top (r:=⊤)).fun_mul (k.P_lp h)
  have hb : MemLp (fun x => c.w x * c.w x * dz (c.P F H) x) 2 D.m :=
    (c.w_top.fun_mul c.w_top (r:=⊤)).fun_mul (k.P_dz_lp h)
  exact (ha.add hb).ae_eq (D.vae.mono fun _ hx => (k.plus_dz h hx).symm)

lemma minus_der : MemLp (dz (c.minus F H)) 2 D.m :=
  (k.P_dz_lp h).ae_eq (D.vae.mono fun _ hx => (k.minus_dz (k.P_at h hx) hx).symm)

end Correction
end PlanarHotspotsExclusiveProof.Chart
end

/- SPDX-License-Identifier: Apache-2.0
The total energy of the two multipliers is strictly smaller than the spectral bound.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof.Chart

variable {D : Domain} (c : Chart D) {F H : ℂ → ℂ} {x : ℂ}

lemma T_norm (F H : ℂ → ℂ) (hx : x ∈ D.V) :
    ‖c.W (c.T F) x‖ ≤ ‖c.e x * c.P F H x‖ + ‖c.e x * c.Q H x‖ := by
  rw [W,norm_mul,norm_mul,norm_mul,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (c.w_ne_v hx))
  rw [T,c.ratio_cw F hx,c.decompose F H hx,mul_add,← norm_mul,
    ← norm_conj (c.w x),← norm_mul]
  exact norm_add_le _ _

lemma mass_lower (F H : ℂ → ℂ) (hx : x ∈ D.V) :
    ‖c.W (c.T F) x‖^2/2 ≤ ‖c.plus F H x‖^2 + ‖c.minus F H x‖^2 - 2*‖F x‖^2 := by
  have h := mass_identity (c.w x) (c.P F H x) (c.Q H x)
  rw [← c.decompose F H hx,← c.e_eq] at h
  rw [plus,minus,h]
  have he := pow_le_pow_left₀ (norm_nonneg _) (c.T_norm F H hx) 2
  nlinarith only [he,sq_nonneg (‖c.e x * c.P F H x‖ - ‖c.e x * c.Q H x‖)]

namespace Correction
variable {c : Chart D} (k : Correction c F H) (h : Critical D F)
include k h

lemma mass_bound : sq D.m (c.W (c.T F))/2 ≤
    sq D.m (c.plus F H) + sq D.m (c.minus F H) - 2 * sq D.m F := by
  have he := integral_mono_ae ((int_sq (c.W_lp (c.T_lp h))).div_const 2)
    (((int_sq (k.plus_lp h)).add (int_sq (k.minus_lp h))).sub ((int_sq h.lp).const_mul 2))
    (D.vae.mono fun _ hx => c.mass_lower F H hx)
  simp only [Pi.sub_apply,Pi.add_apply,integral_div,integral_sub
    ((int_sq (k.plus_lp h)).fun_add (int_sq (k.minus_lp h))) ((int_sq h.lp).const_mul 2),
    integral_add (int_sq (k.plus_lp h)) (int_sq (k.minus_lp h)),integral_const_mul] at he
  exact he

lemma energy_eq (hx : x ∈ D.V) :
    ‖dz (c.plus F H) x‖^2 + ‖dz (c.minus F H) x‖^2 - 2 * ‖dz F x‖^2 =
    ‖c.L (c.P F H) x‖^2 - 2 * ‖c.J (c.P F H) x‖^2 := by
  rw [k.plus_dz h hx,k.minus_dz (k.P_at h hx) hx,k.field_dz h hx,L,J,s,c.e_eq]
  exact energy_identity _ _ _ _

lemma energy_bound :
    sq D.m (dz (c.plus F H)) + sq D.m (dz (c.minus F H)) - 2 * sq D.m (dz F) ≤
    sq D.m (c.M (c.P F H)) := by
  obtain ⟨hm,hl⟩ := k.L_bound h
  have he : sq D.m (dz (c.plus F H)) + sq D.m (dz (c.minus F H)) - 2 * sq D.m (dz F) =
      sq D.m (c.L (c.P F H)) - 2 * sq D.m (c.J (c.P F H)) := by
    have ha := int_sq (k.plus_der h)
    have hb := int_sq (k.minus_der h)
    unfold sq
    rw [← integral_add ha hb,← integral_const_mul,← integral_const_mul,
      ← integral_sub (ha.fun_add hb) ((int_sq h.der).const_mul 2),
      ← integral_sub (int_sq hm) ((int_sq (c.J_lp (k.P_lp h))).const_mul 2)]
    exact integral_congr_ae (D.vae.mono fun _ hx => k.energy_eq h hx)
  rw [he]
  exact sub_le_iff_le_add.mpr hl

theorem comparison :
    4 * (sq D.m (dz (c.plus F H)) + sq D.m (dz (c.minus F H))) <
    D.mu * (sq D.m (c.plus F H) + sq D.m (c.minus F H)) := by
  have hlo := mul_le_mul_of_nonneg_left (k.mass_bound h) D.mu_pos.le
  linarith only [hlo,h.energy,k.energy_bound h,k.gain]

end Correction
end PlanarHotspotsExclusiveProof.Chart
end
