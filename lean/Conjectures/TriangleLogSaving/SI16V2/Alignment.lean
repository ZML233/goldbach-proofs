import Conjectures.TriangleLogSaving.SI16V2.Projection
import Conjectures.TriangleLogSaving.SI16V2.Sample

namespace Sixteen
open MeasureTheory Real Finset
open scoped ComplexConjugate
noncomputable section

def theta (u H : ℝ) (B : ℝ → ℝ) (x : ℝ) :=
  B (invY u H B x) + invY u H B x * log x - π/4

def loss (u H : ℝ) (B : ℝ → ℝ) (a : ℕ → ℂ) (k : ℕ) :=
  ‖a k - E (theta u H B k)‖^2

def totalLoss (w : ℝ → ℝ) (u H : ℝ) (B : ℝ → ℝ) (K : ℕ) (a : ℕ → ℂ) :=
  ∑ k ∈ band u H B K, wt w u H B k * loss u H B a k

lemma loss_nn (u H : ℝ) (B : ℝ → ℝ) (a : ℕ → ℂ) (k : ℕ) : 0 ≤ loss u H B a k :=
  sq_nonneg _

lemma totalLoss_nn {w : ℝ → ℝ} (hw : Window w) (u H : ℝ) (B : ℝ → ℝ) (K : ℕ) (a : ℕ → ℂ) :
    0 ≤ totalLoss w u H B K a :=
  sum_nonneg fun _ _ => mul_nonneg (hw.nn _ _ _) (loss_nn _ _ _ _ _)

lemma defect_id (a z : ℂ) (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) :
    ‖a-z‖^2 = 2 - 2*(conj a*z).re := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,ha,hz,← Complex.conj_re (conj a*z),map_mul,starRingEnd_self_apply]
  ring

lemma comparison {a z I : ℂ} {v k m ε : ℝ} (ha : ‖a‖ = 1) (hz : ‖z‖ = 1)
    (hlo : 2*v ≤ m) (hk : 0 < k)
    (he : ‖I - ((m*k:ℝ):ℂ) * z‖ ≤ ε*k) :
    (conj a * I / (k:ℂ)).re + v * ‖a-z‖^2 ≤ m + ε := by
  have hh := Complex.re_le_norm (conj a * (I-((m*k:ℝ):ℂ)*z))
  rw [norm_mul,RCLike.norm_conj,ha,one_mul] at hh
  rw [mul_sub,Complex.sub_re,mul_left_comm (conj a) ((m*k:ℝ):ℂ),Complex.re_ofReal_mul] at hh
  have h' := hh.trans he
  rw [Complex.div_ofReal_re]
  have hb : (conj a * I).re/k ≤ m*(conj a*z).re + ε := by
    rw [div_le_iff₀ hk]
    linarith
  have hp := mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖a-z‖)
  linarith only [hb,hp,congrArg (fun r : ℝ => m*r) (defect_id a z ha hz)]

variable {w B : ℝ → ℝ} {D : ℕ → ℝ} {X u H d L : ℝ} {a : ℕ → ℂ} {k : ℕ}

lemma Slice.amplitude (h : Slice D X u H B) {y : ℝ} (hy : y ∈ J u H) (he : Y B y = k) :
    √(2*π/|iteratedDeriv 2 B y|) = 2*π/√(speed B y)*√k := by
  have hs : 0 < speed B y := lt_of_lt_of_le (by norm_num) (h.bounds _ hy).1
  have hp : 0 < (k:ℝ) := he ▸ (show 0 < Y B y from exp_pos _)
  have hs' : speed B y = 2*π*(-iteratedDeriv 2 B y * k) := by
    unfold speed
    rw [(dY h.smooth y).deriv,he]
  have hb : 0 < -iteratedDeriv 2 B y := by
    rw [hs'] at hs
    exact pos_of_mul_pos_left (pos_of_mul_pos_right hs (by positivity)) hp.le
  rw [abs_of_neg (by linarith : iteratedDeriv 2 B y < 0)]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [sq_sqrt (by positivity),mul_pow,div_pow,sq_sqrt hs.le,sq_sqrt hp.le,hs']
  field_simp

lemma Slice.align (h : Slice D X u H B) (hw : Window w) (ha : UnitCM a)
    (hk : 1 ≤ k) (hb : (k:ℝ) ∈ spanY u H B) (hl : 1/2 ≤ L)
    (hs : ∀ y ∈ J u H, L ≤ speed B y) {ε : ℝ}
    (he : let y := invY u H B k
          let M := W w u H y * √(2*π/|iteratedDeriv 2 B y|)
          ‖oscillation (W w u H) B k - (M:ℂ)*E (theta u H B k)‖ ≤ ε*√k) :
    proj (W w u H) B a k + wt w u H B k * loss u H B a k ≤
      2*π*wt w u H B k / √L + ε := by
  let y := invY u H B k
  obtain ⟨hy,hy'⟩ := h.inverse hb
  have hlo : 0 < L := by linarith
  have hsp := hlo.trans_le (hs y hy)
  have hn := hw.nn u H y
  let m := W w u H y * (2*π/√(speed B y))
  have hm : 2*W w u H y ≤ m := by
    have hsq : √(speed B y) ≤ 2 := (sqrt_le_iff.mpr ⟨by norm_num,by linarith [(h.bounds y hy).2]⟩)
    have hpi : 2 ≤ 2*π/√(speed B y) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [pi_gt_three]
    simpa only [m,mul_comm 2 (W w u H y)] using mul_le_mul_of_nonneg_left hpi hn
  have ht : m ≤ 2*π*wt w u H B k / √L := by
    unfold m
    rw [← mul_div_assoc,mul_comm (W w u H y)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (sqrt_le_sqrt (hs y hy))
  dsimp only at he
  rw [h.amplitude hy hy',← mul_assoc] at he
  exact (comparison (ha.unit k hk) (en _) hm (by positivity : 0 < √(k:ℝ)) he).trans
    (add_le_add_left ht _)

lemma outside (v B : ℝ → ℝ) (ha : UnitCM a) (hk : 1 ≤ k) :
    proj v B a k ≤ ‖oscillation v B k‖ := by
  unfold proj
  apply (Complex.re_le_norm _).trans
  rw [norm_div,norm_mul,RCLike.norm_conj,ha.unit k hk,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_self (norm_nonneg _) (one_le_sqrt.mpr (by exact_mod_cast hk))

end
end Sixteen
