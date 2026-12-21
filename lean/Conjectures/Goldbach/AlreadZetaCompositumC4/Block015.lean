import Conjectures.Goldbach.AlreadZetaCompositumC4.Block012
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block014

section FileArchDensity
/-!
CYCLOTOMIC §3. Endpoint densities in the reciprocal variable for 2AΓ.
Use directly the primitive of the real logarithm, including at zero.
The value chosen for a density at a jump never enters the interval proof.
-/
noncomputable section
open Real (log)
open MeasureTheory (volume)
open Set intervalIntegral
open Goldbach.Arithmetic.Mesh (ent)
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Density

def selfEnd (Γ y s : ℝ) :=
  if s ≤ y then -Γ + (log s - log (y-s))/2 else (log (s-y) - log s)/2

def otherEnd (y s : ℝ) := (log s - log (s+y))/2

theorem self_left (Γ : ℝ) {s y : ℝ} (hs : 0 < s) (hy : s < y) :
    selfEnd Γ y s = -Γ - log |1-y/s| / 2 := by
  have he : 1-y/s = -((y-s)/s) := by field_simp; ring
  rw [selfEnd,ite_eq_left hy.le,Real.log_abs,he,Real.log_neg_eq_log,
    Real.log_div (sub_pos.mpr hy).ne' hs.ne']
  ring

theorem self_right (Γ : ℝ) {s y : ℝ} (hs : 0 < s) (hy : y < s) :
    selfEnd Γ y s = log |1-y/s| / 2 := by
  have he : 1-y/s = (s-y)/s := by field_simp
  rw [selfEnd,ite_eq_right hy.not_ge,Real.log_abs,he,
    Real.log_div (sub_pos.mpr hy).ne' hs.ne']

theorem other_eq {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) :
    otherEnd y s = -log (1+y/s) / 2 := by
  have he : 1+y/s = (s+y)/s := by field_simp
  rw [otherEnd,he,Real.log_div (add_pos_of_pos_of_nonneg hs hy).ne' hs.ne']
  ring

variable {a b y : ℝ}

private theorem sub_left (y a b : ℝ) :
    IntervalIntegrable (fun s => log (y-s)) volume a b := by
  simpa only [sub_sub_cancel] using
    (intervalIntegrable_log' (a := y-a) (b := y-b)).comp_sub_left y

private theorem sub_right (y a b : ℝ) :
    IntervalIntegrable (fun s => log (s-y)) volume a b := by
  simpa only [sub_add_cancel] using
    (intervalIntegrable_log' (a := a-y) (b := b-y)).comp_sub_right y

private theorem add_right (y a b : ℝ) :
    IntervalIntegrable (fun s => log (s+y)) volume a b := by
  simpa only [add_sub_cancel_right] using
    (intervalIntegrable_log' (a := a+y) (b := b+y)).comp_add_right y

private theorem inside (Γ : ℝ) (hab : a ≤ b) (hb : b ≤ y) :
    IntervalIntegrable (selfEnd Γ y) volume a b ∧
    (∫ s in a..b, selfEnd Γ y s) = same Γ b y - same Γ a y := by
  have e : EqOn (selfEnd Γ y) (fun s => -Γ + (log s - log (y-s))/2) (Ioo a b) := by
    intro s hs
    exact ite_eq_left (hs.2.le.trans hb)
  have h₁ : IntervalIntegrable (fun _ => -Γ) volume a b := intervalIntegrable_const
  have h₂ := intervalIntegrable_log'.sub (sub_left y a b)
  constructor
  · exact (h₁.add (h₂.div_const 2)).congr_uIoo (by rw [uIoo_of_le hab]; exact e.symm)
  rw [integral_congr_Ioo_of_le hab e,integral_add h₁ (h₂.div_const 2),
    integral_const,smul_eq_mul,integral_div,integral_sub intervalIntegrable_log' (sub_left y a b),
    integral_comp_sub_left,integral_log,integral_log]
  rw [same,same,min_eq_left hb,min_eq_left (hab.trans hb),abs_sub_comm b y,
    abs_sub_comm a y,abs_of_nonneg (sub_nonneg.mpr hb),
    abs_of_nonneg (sub_nonneg.mpr (hab.trans hb))]
  unfold ent
  ring

private theorem outside (Γ : ℝ) (hab : a ≤ b) (ha : y ≤ a) :
    IntervalIntegrable (selfEnd Γ y) volume a b ∧
    (∫ s in a..b, selfEnd Γ y s) = same Γ b y - same Γ a y := by
  have e : EqOn (selfEnd Γ y) (fun s => (log (s-y) - log s)/2) (Ioo a b) := by
    intro s hs
    exact ite_eq_right (ha.trans_lt hs.1).not_ge
  constructor
  · exact (((sub_right y a b).sub intervalIntegrable_log').div_const 2).congr_uIoo
      (by rw [uIoo_of_le hab]; exact e.symm)
  rw [integral_congr_Ioo_of_le hab e,integral_div,
    integral_sub (sub_right y a b) intervalIntegrable_log',integral_comp_sub_right,
    integral_log,integral_log]
  simp only [same,min_eq_right ha,min_eq_right (ha.trans hab),
    abs_of_nonneg (sub_nonneg.mpr ha),abs_of_nonneg (sub_nonneg.mpr (ha.trans hab)),ent]
  ring

/-- Integration through the self singularity, also when a = b or y is an endpoint. -/
theorem integral_self (Γ y : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (selfEnd Γ y) volume a b ∧
    (∫ s in a..b, selfEnd Γ y s) = same Γ b y - same Γ a y := by
  rcases le_total b y with h|h
  · exact inside Γ hab h
  rcases le_total y a with k|k
  · exact outside Γ hab k
  obtain ⟨hl,el⟩ := inside Γ k le_rfl
  obtain ⟨hr,er⟩ := outside Γ h le_rfl
  refine ⟨hl.trans hr,?_⟩
  rw [← integral_add_adjacent_intervals hl hr,el,er]
  ring

theorem integral_other (y a b : ℝ) :
    IntervalIntegrable (otherEnd y) volume a b ∧
    (∫ s in a..b, otherEnd y s) = dual b y - dual a y := by
  refine ⟨(intervalIntegrable_log'.sub (add_right y a b)).div_const 2,?_⟩
  unfold otherEnd
  rw [integral_div,integral_sub intervalIntegrable_log' (add_right y a b),
    integral_comp_add_right,integral_log,integral_log]
  unfold dual ent
  ring

variable {G : Type*} [Group G] (c : G) (hc : c*c = 1) (Γ : ℝ)

def endpoint (g h : G) (y : ℝ) : ℝ → ℝ :=
  if g = h then selfEnd Γ y else if g = c*h then otherEnd y else fun _ => 0

theorem integral_endpoint (g h : G) (y : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (endpoint c Γ g h y) volume a b ∧
    (∫ s in a..b, endpoint c Γ g h y s) =
      (arch c hc Γ).val g h b y - (arch c hc Γ).val g h a y := by
  by_cases he : g = h
  · simpa only [endpoint,arch,ite_eq_left he] using integral_self Γ y hab
  by_cases hd : g = c*h
  · simpa only [endpoint,arch,ite_eq_right he,ite_eq_left hd] using integral_other y a b
  simp [endpoint,arch,he,hd]

/-- Density of a source band evaluated on the test label g. -/
def source (g : G) (v : Band G) (s : ℝ) :=
  v.amp * (endpoint c Γ g v.tag (1/v.lo) s - endpoint c Γ g v.tag (1/v.hi) s)

theorem integral_source (g : G) (v : Band G) (hab : a ≤ b) :
    IntervalIntegrable (source c Γ g v) volume a b ∧
    (∫ s in a..b, source c Γ g v s) =
      v.amp * rect ((arch c hc Γ).val g v.tag) a b (1/v.hi) (1/v.lo) := by
  obtain ⟨hl,el⟩ := integral_endpoint c hc Γ g v.tag (1/v.lo) hab
  obtain ⟨hr,er⟩ := integral_endpoint c hc Γ g v.tag (1/v.hi) hab
  refine ⟨(hl.sub hr).const_mul v.amp,?_⟩
  unfold source
  rw [integral_const_mul,integral_sub hl hr,el,er]
  unfold rect
  ring

theorem pair (u v : Band G) :
    (arch c hc Γ).pair (cell u) (cell v) =
      u.amp * ∫ s in (1/u.hi)..(1/u.lo), source c Γ u.tag v s := by
  have h : 1/u.hi ≤ 1/u.lo := cell_order u
  rw [(integral_source c hc Γ u.tag v h).2]
  simp only [Form.pair,cell,mul_assoc]

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchDensity

section FileArchProduct
/-!
Finite logarithmic products of CYCLOTOMIC §3 before passing to a limit.
At s = 1/u the jump at (k+r)/ℓ contributes the actual endpoint with
reciprocal length ℓ/(k+r). The two columns use the same finite length H.
-/
noncomputable section
open Real (log)
open Finset

namespace Goldbach.Cubic.Period.Arch.Density

def logs (H : ℕ) (r : ℝ) := ∑ k ∈ range H, log ((k:ℝ)+r)

theorem logs_add (n m : ℕ) (r : ℝ) :
    logs (n+m) r = logs n r + logs m ((n:ℝ)+r) := by
  unfold logs
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_add,add_comm (n:ℝ),add_assoc]

theorem logs_shift (n : ℕ) (r : ℝ) :
    logs n (1+r) = logs n r + log ((n:ℝ)+r) - log r := by
  have h := logs_add 1 n r
  rw [add_comm 1 n,Nat.cast_one,show logs 1 r = log r by simp [logs],
    show logs (n+1) r = logs n r + log ((n:ℝ)+r) by simp [logs,sum_range_succ]] at h
  linarith only [h]

theorem logs_one (n : ℕ) : logs n 1 = log (n.factorial:ℝ) := by
  induction n with
  | zero => simp [logs]
  | succ n ih =>
    have hp : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul (by positivity) hp.ne',
      ← ih,add_comm (log _) (logs n 1)]
    simp only [logs,sum_range_succ]

variable {ℓ u r w v : ℝ} {n H : ℕ} (Γ : ℝ)

private theorem ratio (ℓ t u : ℝ) : ℓ/t/(1/u) = ℓ*u/t := by
  simp only [div_eq_mul_inv,one_mul,inv_inv]
  ring

theorem earlier (_hl : 0 < ℓ) (hu : 0 < u) {t : ℝ} (ht : 0 < t) (h : t < ℓ*u) :
    selfEnd Γ (ℓ/t) (1/u) = -Γ + (log t - log (ℓ*u-t))/2 := by
  have he : 1/u < ℓ/t := (div_lt_div_iff₀ hu ht).mpr (by simpa using h)
  have eq : 1-ℓ*u/t = -((ℓ*u-t)/t) := by field_simp; ring
  rw [self_left Γ (by positivity) he,Real.log_abs,ratio,eq,Real.log_neg_eq_log,
    Real.log_div (sub_pos.mpr h).ne' ht.ne']
  ring

theorem later (_hl : 0 < ℓ) (hu : 0 < u) {t : ℝ} (ht : 0 < t) (h : ℓ*u < t) :
    selfEnd Γ (ℓ/t) (1/u) = (log (t-ℓ*u) - log t)/2 := by
  have he : ℓ/t < 1/u := (div_lt_div_iff₀ ht hu).mpr (by simpa using h)
  have eq : 1-ℓ*u/t = (t-ℓ*u)/t := by field_simp
  rw [self_right Γ (by positivity) he,Real.log_abs,ratio,eq,
    Real.log_div (sub_pos.mpr h).ne' ht.ne']

theorem conjugate_column (hl : 0 < ℓ) (hu : 0 < u) (hw : 0 < w) (H : ℕ) :
    (∑ k ∈ range H, otherEnd (ℓ/((k:ℝ)+w)) (1/u)) =
      (logs H w - logs H (w+ℓ*u))/2 := by
  unfold logs
  rw [← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun k _ => ?_
  have hk : 0 < (k:ℝ)+w := by positivity
  have e : 1+ℓ*u/((k:ℝ)+w) = ((k:ℝ)+(w+ℓ*u))/((k:ℝ)+w) := by field_simp; ring
  rw [other_eq (by positivity) (by positivity),ratio,e,Real.log_div (by positivity) hk.ne']
  ring

/-- Reflecting the first n factors is what produces the fractional column v. -/
private theorem initial (hl : 0 < ℓ) (hu : 0 < u) (hr : 0 < r) (hv : 0 < v)
    (ha : ℓ*u = (n:ℝ)-1+r+v) :
    (∑ k ∈ range n, selfEnd Γ (ℓ/((k:ℝ)+r)) (1/u)) =
      -(Γ*(n:ℝ)) + (logs n r - logs n v)/2 := by
  have href : logs n v = ∑ k ∈ range n, log (((n-1-k:ℕ):ℝ)+v) :=
    (sum_range_reflect (fun k => log ((k:ℝ)+v)) n).symm
  rw [href,logs,← sum_sub_distrib,sum_div,show -(Γ*(n:ℝ)) = ∑ _k ∈ range n, -Γ by
    rw [sum_const,card_range,nsmul_eq_mul]; ring,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hkn := mem_range.mp hk
  have hcast : (k:ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n from hkn)
  have ht : (k:ℝ)+r < ℓ*u := by linarith only [ha,hv,hcast]
  have he : ℓ*u-((k:ℝ)+r) = ((n-1-k:ℕ):ℝ)+v := by
    rw [Nat.cast_sub (by omega : k ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,ha]
    ring
  rw [earlier Γ hl hu (by positivity) ht,he]

private theorem final_part (hl : 0 < ℓ) (hu : 0 < u) (hr : 0 < r) (hv : v < 1)
    (ha : ℓ*u = (n:ℝ)-1+r+v) (m : ℕ) :
    (∑ k ∈ range m, selfEnd Γ (ℓ/(((n+k:ℕ):ℝ)+r)) (1/u)) =
      (logs m (1-v) - logs m ((n:ℝ)+r))/2 := by
  unfold logs
  rw [← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_add]
  have ht : ℓ*u < (n:ℝ)+k+r := by linarith only [ha,hv,Nat.cast_nonneg (α := ℝ) k]
  rw [later Γ hl hu (by positivity) ht,
    show (n:ℝ)+k+r-ℓ*u = k+(1-v) by rw [ha]; ring]
  rw [add_comm (n:ℝ) (k:ℝ),add_assoc]

theorem self_column (hl : 0 < ℓ) (hu : 0 < u) (hr : 0 < r) (hv : 0 < v) (hv' : v < 1)
    (ha : ℓ*u = (n:ℝ)-1+r+v) (hn : n ≤ H) :
    (∑ k ∈ range H, selfEnd Γ (ℓ/((k:ℝ)+r)) (1/u)) =
      -(Γ*(n:ℝ)) + logs n r + (logs (H-n) (1-v) - logs n v - logs H r)/2 := by
  have e := logs_add n (H-n) r
  rw [Nat.add_sub_of_le hn] at e
  conv_lhs => rw [← Nat.add_sub_of_le hn,sum_range_add]
  rw [initial Γ hl hu hr hv ha,final_part Γ hl hu hr hv' ha,e]
  ring

/-- Two uncut ascending jump columns, with separate residues. -/
def columns (Γ ℓ u r w : ℝ) (H : ℕ) :=
  ∑ k ∈ range H, (selfEnd Γ (ℓ/((k:ℝ)+r)) (1/u) + otherEnd (ℓ/((k:ℝ)+w)) (1/u))

theorem shifted (hl : 0 < ℓ) (hu : 0 < u) (hr : 0 < r) (hr' : r < 1)
    (hv : 0 < v) (hv' : v < 1) (ha : ℓ*u = (n:ℝ)-1+r+v) (hn : n ≤ H) :
    columns Γ ℓ u r (1-r) H =
      -(Γ*(n:ℝ)) + logs n r + (logs H (1-r) - logs H r)/2 +
      (logs (H-n) (1-v) - logs (H+n) v)/2 := by
  rw [columns,sum_add_distrib,self_column Γ hl hu hr hv hv' ha hn,
    conjugate_column hl hu (sub_pos.mpr hr') H,
    show 1-r+ℓ*u = (n:ℝ)+v by rw [ha]; ring,add_comm H n,logs_add n H]
  ring

theorem unshifted (hl : 0 < ℓ) (hu : 0 < u)
    (hv : 0 < v) (hv' : v < 1) (ha : ℓ*u = (n:ℝ)+v) (hn : n ≤ H) :
    columns Γ ℓ u 1 1 H =
      -(Γ*(n:ℝ)) + log (n.factorial:ℝ) + (logs (H-n) (1-v) - logs (H+n) v)/2 +
      (log (ℓ*u) - log ((H:ℝ)+ℓ*u))/2 := by
  have he : ℓ*u = (n:ℝ)-1+1+v := by linarith only [ha]
  rw [columns,sum_add_distrib,self_column Γ hl hu zero_lt_one hv hv' he hn,
    conjugate_column hl hu zero_lt_one H,logs_shift,logs_one n]
  rw [add_comm H n,logs_add n H,ha]
  ring

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchProduct

section FileArchSheet
/-!
CYCLOTOMIC §3, finite logarithmic sheets. The error estimate includes
t = 0, 1 with the real logarithm's convention at zero. The first sheet
contains both endpoint singularities. Its removal leaves a continuous
remainder on the closed interval.
-/
noncomputable section
open Real (log)
open Filter Set intervalIntegral
open MeasureTheory (volume)
open scoped Topology Classical

namespace Goldbach.Cubic.Period.Arch.Density

def sheet (N : ℕ) (t : ℝ) :=
  (logs N (1-t) - logs N t) / 2 - (1/2-t) * log N

theorem sheet_symm (N : ℕ) (t : ℝ) : sheet N (1-t) = -sheet N t := by
  rw [sheet,sheet,sub_sub_cancel]
  ring

theorem sheet_one (t : ℝ) : sheet 1 t = (log (1-t) - log t)/2 := by
  simp [sheet,logs]

theorem sheet_step (N : ℕ) (t : ℝ) :
    sheet (N+1) t - sheet N t =
      (log ((N:ℝ)+(1-t)) - log ((N:ℝ)+t) -
        (1-2*t)*(log ((N:ℝ)+1)-log N))/2 := by
  simp only [sheet,logs,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
  ring

private theorem upper_chord {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ (x-y)/y := by
  rw [← Real.log_div hx.ne' hy.ne',sub_div,div_self hy.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hx hy)

theorem chord {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (b-a)*(1/(x+1)) ≤ log (x+b) - log (x+a) ∧
    log (x+b) - log (x+a) ≤ (b-a)*(1/x) := by
  have h₁ := add_pos_of_pos_of_nonneg hx ha
  have h₂ := add_pos_of_pos_of_nonneg hx (ha.trans hab)
  have hp := sub_nonneg.mpr hab
  rw [mul_one_div,mul_one_div]
  constructor
  · refine (div_le_div_of_nonneg_left hp h₂ (by linarith only [hb])).trans ?_
    have h := upper_chord h₁ h₂
    rw [show x+a-(x+b) = -(b-a) by ring,neg_div] at h
    linarith only [h]
  · refine (upper_chord h₂ h₁).trans ?_
    rw [show x+b-(x+a) = b-a by ring]
    exact div_le_div_of_nonneg_left hp hx (by linarith only [ha])

private theorem step_left {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (hl : 0 ≤ t) (hr : t ≤ 1-t) :
    |sheet (N+1) t - sheet N t| ≤ 1/(N:ℝ) - 1/((N:ℝ)+1) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  obtain ⟨h₁,h₂⟩ := chord hn hl hr (sub_le_self 1 hl)
  have h := chord hn (a := 0) le_rfl zero_le_one le_rfl
  simp only [sub_zero,one_mul,add_zero] at h
  have hd : 0 ≤ 1-2*t := by linarith only [hr]
  have hd' : 1-2*t ≤ 1 := by linarith only [hl]
  have hp : 0 ≤ 1/(N:ℝ) - 1/((N:ℝ)+1) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hn (by linarith))
  have e := mul_le_mul_of_nonneg_right hd' hp
  have el := mul_le_mul_of_nonneg_left h.1 hd
  have er := mul_le_mul_of_nonneg_left h.2 hd
  rw [sheet_step,abs_le]
  constructor <;> linarith only [h₁,h₂,hp,e,el,er]

theorem sheet_increment {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |sheet (N+1) t - sheet N t| ≤ 1/(N:ℝ) - 1/((N:ℝ)+1) := by
  rcases le_total t (1-t) with h|h
  · exact step_left hN ht.1 h
  have he := step_left hN (sub_nonneg.mpr ht.2) (by linarith only [h])
  rwa [sheet_symm,sheet_symm,neg_sub_neg,abs_sub_comm] at he

theorem sheet_tail {N K : ℕ} (hN : 1 ≤ N) (hK : N ≤ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |sheet K t - sheet N t| ≤ 1/(N:ℝ) - 1/(K:ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    have he := sheet_increment (hN.trans h) ht
    rw [Nat.cast_succ]
    exact (abs_sub_le (sheet (k+1) t) (sheet k t) (sheet N t)).trans
      (by linarith only [ih,he])

private theorem sheet_exists {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ x : ℝ, Tendsto (fun N => sheet N t) atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N,hN,he⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))).exists
  refine ⟨N,fun K hK => ?_⟩
  rw [Real.dist_eq]
  exact ((sheet_tail hN hK ht).trans (sub_le_self _ (by positivity))).trans_lt he

/-- Outside [0,1] we use zero. The periodic applications pass fractional parts. -/
def F (t : ℝ) := if ht : t ∈ Icc (0:ℝ) 1 then (sheet_exists ht).choose else 0

theorem tendsto_sheet {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Tendsto (fun N => sheet N t) atTop (𝓝 (F t)) := by
  rw [F,dite_eq_left ht]
  exact (sheet_exists ht).choose_spec

theorem F_symm (t : ℝ) : F (1-t) = -F t := by
  by_cases h : t ∈ Icc (0:ℝ) 1
  · have hh : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
    exact tendsto_nhds_unique (tendsto_sheet hh)
      (by simpa only [sheet_symm] using (tendsto_sheet h).neg)
  have hh : 1-t ∉ Icc (0:ℝ) 1 := fun he =>
    h ⟨by linarith only [he.2],by linarith only [he.1]⟩
  simp [F,h,hh]

theorem sheet_error {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |sheet N t - F t| ≤ 1/(N:ℝ) := by
  rw [abs_sub_comm]
  refine le_of_tendsto ((tendsto_sheet ht).sub_const (sheet N t)).abs ?_
  filter_upwards [eventually_ge_atTop N] with K hK
  exact (sheet_tail hN hK ht).trans (sub_le_self _ (by positivity))

theorem uniform_sheet : TendstoUniformlyOn sheet F atTop (Icc (0:ℝ) 1) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop (1:ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with N hn he t ht
  rw [Real.dist_eq,abs_sub_comm]
  exact (sheet_error hn ht).trans_lt he

private theorem continuous_step {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun t => sheet (N+1) t - sheet N t) (Icc (0:ℝ) 1) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  have h₁ : ContinuousOn (fun t => log ((N:ℝ)+(1-t))) (Icc (0:ℝ) 1) :=
    (continuousOn_const.add (continuousOn_const.sub continuousOn_id)).log
      (fun t ht => (add_pos_of_pos_of_nonneg hn (sub_nonneg.mpr ht.2)).ne')
  have h₂ : ContinuousOn (fun t => log ((N:ℝ)+t)) (Icc (0:ℝ) 1) :=
    (continuousOn_const.add continuousOn_id).log
      (fun t ht => (add_pos_of_pos_of_nonneg hn ht.1).ne')
  simp_rw [sheet_step]
  exact ((h₁.sub h₂).sub
    ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul
      continuousOn_const)).div_const _

theorem continuous_sheet_rest {N : ℕ} (hn : 1 ≤ N) :
    ContinuousOn (fun t => sheet N t - sheet 1 t) (Icc (0:ℝ) 1) := by
  induction N, hn using Nat.le_induction with
  | base =>
    simp only [sub_self]
    exact continuousOn_const
  | succ k hk ih =>
    apply ((continuous_step hk).add ih).congr
    intro t _
    simp only [Pi.add_apply,sub_add_sub_cancel]

theorem continuous_rest :
    ContinuousOn (fun t => F t - sheet 1 t) (Icc (0:ℝ) 1) := by
  have h : TendstoUniformlyOn (fun N t => sheet N t - sheet 1 t)
      (fun t => F t - sheet 1 t) atTop (Icc (0:ℝ) 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform_sheet ε hε] with N hn t ht
    rw [Real.dist_eq,show F t - sheet 1 t - (sheet N t - sheet 1 t) = F t - sheet N t by ring,← Real.dist_eq]
    exact hn t ht
  exact h.continuousOn ((eventually_ge_atTop (1:ℕ)).mono
    (fun _ hn => continuous_sheet_rest hn)).frequently

theorem F_continuousOn : ContinuousOn F (Ioo (0:ℝ) 1) := by
  have h : ContinuousOn (sheet 1) (Ioo (0:ℝ) 1) := by
    simp_rw [show sheet 1 = fun t => (log (1-t) - log t)/2 from funext sheet_one]
    have h₁ : ContinuousOn (fun t : ℝ => 1-t) (Ioo (0:ℝ) 1) :=
      continuousOn_const.sub continuousOn_id
    have h₂ : ContinuousOn (fun t : ℝ => t) (Ioo (0:ℝ) 1) := continuousOn_id
    exact ((h₁.log (fun _ ht => (sub_pos.mpr ht.2).ne')).sub
      (h₂.log fun _ ht => ht.1.ne')).div_const _
  apply ((continuous_rest.mono Ioo_subset_Icc_self).add h).congr
  intro t _
  simp only [Pi.add_apply,sub_add_cancel]

theorem F_integrable : IntervalIntegrable F volume 0 1 := by
  have hl : IntervalIntegrable (fun t : ℝ => log (1-t)) volume 0 1 := by
    simpa only [sub_zero,sub_self] using
      (intervalIntegrable_log' (a := 1) (b := 0)).comp_sub_left 1
  have h : IntervalIntegrable (sheet 1) volume 0 1 := by
    rw [show sheet 1 = fun t => (log (1-t) - log t)/2 from funext sheet_one]
    exact (hl.sub intervalIntegrable_log').div_const 2
  have he := (continuous_rest.intervalIntegrable_of_Icc (μ := volume) zero_le_one).add h
  simpa only [sub_add_cancel] using he

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchSheet

section FileArchShift
/-!
CYCLOTOMIC §3, formulas (3) and (4) for the equal-length columns.
The asymmetric endpoint pair H−n, H+n is handled by induction on the
fixed integer n. The correction for the integer column is kept separate.
-/
noncomputable section
open Filter Set
open Real (log)
open scoped Topology

namespace Goldbach.Cubic.Period.Arch.Density

def offset (n : ℕ) (v : ℝ) (H : ℕ) :=
  (logs (H-n) (1-v) - logs (H+n) v)/2 - (1/2-v-(n:ℝ)) * log H

theorem logs_succ (n : ℕ) (v : ℝ) : logs (n+1) v = logs n v + log ((n:ℝ)+v) := by
  simp only [logs,Finset.sum_range_succ]

theorem offset_succ (v : ℝ) {n H : ℕ} (h : n+1 ≤ H) :
    offset (n+1) v H = offset n v H -
      ((log ((H:ℝ)+(-((n:ℝ)+v))) - log H) + (log ((H:ℝ)+((n:ℝ)+v)) - log H))/2 := by
  have e : logs (H-n) (1-v) =
      logs (H-(n+1)) (1-v) + log ((H:ℝ)+(-((n:ℝ)+v))) := by
    conv_lhs => rw [show H-n = H-(n+1)+1 by omega,logs_succ]
    rw [Nat.cast_sub h,Nat.cast_add,Nat.cast_one]
    congr 2
    ring
  have d : logs (H+(n+1)) v =
      logs (H+n) v + log ((H:ℝ)+((n:ℝ)+v)) := by
    rw [← Nat.add_assoc,logs_succ,Nat.cast_add,add_assoc]
  unfold offset
  rw [e,d,Nat.cast_add,Nat.cast_one]
  ring

theorem log_shift (a : ℝ) :
    Tendsto (fun H : ℕ => log ((H:ℝ)+a) - log H) atTop (𝓝 0) :=
  (Real.tendsto_log_comp_add_sub_log a).comp tendsto_natCast_atTop_atTop

theorem tendsto_offset (n : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    Tendsto (offset n v) atTop (𝓝 (F v)) := by
  induction n with
  | zero =>
    change Tendsto (fun H => offset 0 v H) atTop (𝓝 (F v))
    simpa only [offset,Nat.sub_zero,Nat.add_zero,Nat.cast_zero,sub_zero,sheet] using
      tendsto_sheet hv
  | succ n ih =>
    have h := ih.sub (((log_shift (-((n:ℝ)+v))).add (log_shift ((n:ℝ)+v))).div_const 2)
    rw [zero_add,zero_div,sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (n+1)] with H hH
    exact (offset_succ v hH).symm

variable {ℓ u r v : ℝ} {n : ℕ} (Γ : ℝ)

theorem shifted_limit (hl : 0 < ℓ) (hu : 0 < u) (hr : 0 < r) (hr' : r < 1)
    (hv : 0 < v) (hv' : v < 1) (ha : ℓ*u = (n:ℝ)-1+r+v) :
    Tendsto (fun H : ℕ => columns Γ ℓ u r (1-r) H + ℓ*u*log H) atTop
      (𝓝 (-(Γ*(n:ℝ)) + logs n r + F r + F v)) := by
  have he := ((tendsto_const_nhds (x := -(Γ*(n:ℝ)) + logs n r)).add
    (tendsto_sheet (t := r) ⟨hr.le,hr'.le⟩)).add
      (tendsto_offset n (v := v) ⟨hv.le,hv'.le⟩)
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop n] with H hH
  simp only [shifted Γ hl hu hr hr' hv hv' ha hH,sheet,offset]
  rw [ha]
  ring

theorem unshifted_limit (hl : 0 < ℓ) (hu : 0 < u)
    (hv : 0 < v) (hv' : v < 1) (ha : ℓ*u = (n:ℝ)+v) :
    Tendsto (fun H : ℕ => columns Γ ℓ u 1 1 H + ℓ*u*log H) atTop
      (𝓝 (-(Γ*(n:ℝ)) + log (n.factorial:ℝ) + log (ℓ*u)/2 + F v)) := by
  have he := ((tendsto_const_nhds (x :=
      -(Γ*(n:ℝ)) + log (n.factorial:ℝ) + log (ℓ*u)/2)).add
    (tendsto_offset n (v := v) ⟨hv.le,hv'.le⟩)).sub ((log_shift (ℓ*u)).div_const 2)
  rw [zero_div,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop n] with H hH
  simp only [unshifted Γ hl hu hv hv' ha hH,offset]
  rw [ha]
  ring

/-- A single template removes the rounding log and the scale log. -/
theorem floor_log_ratio (hl : 0 < ℓ) :
    Tendsto (fun X : ℝ => log (⌊ℓ*X⌋₊:ℝ) - log X) atTop (𝓝 (log ℓ)) := by
  have h₁ : Tendsto (fun X : ℝ => ℓ*X) atTop atTop := tendsto_id.const_mul_atTop hl
  have h₂ := tendsto_nat_floor_atTop.comp h₁
  have h := (Real.continuousAt_log hl.ne').tendsto.comp (tendsto_nat_floor_mul_div_atTop hl.le)
  refine h.congr' ?_
  filter_upwards [h₂.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℝ)] with X hX hpos
  have hn : 0 < (⌊ℓ*X⌋₊:ℝ) := Nat.cast_pos.mpr hX
  exact Real.log_div hn.ne' hpos.ne'

theorem floor_scale {f : ℕ → ℝ} {a C : ℝ} (hl : 0 < ℓ)
    (hf : Tendsto (fun H : ℕ => f H + a*log H) atTop (𝓝 C)) :
    Tendsto (fun X : ℝ => f ⌊ℓ*X⌋₊ + a*log X) atTop (𝓝 (C - a*log ℓ)) := by
  have h₁ : Tendsto (fun X : ℝ => ℓ*X) atTop atTop := tendsto_id.const_mul_atTop hl
  have h₂ := tendsto_nat_floor_atTop.comp h₁
  refine ((hf.comp h₂).sub ((floor_log_ratio hl).const_mul a)).congr' ?_
  filter_upwards with X
  simp only [Function.comp_apply]
  ring

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchShift

section FileArchPolar
/-!
Polarization of the original archimedean form on arbitrary finite band
families. The source is averaged over complex conjugations. The test
is integrated in the original frequency with the weight du/u².
-/
noncomputable section
open MeasureTheory (volume)
open Set intervalIntegral
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Density

variable {G ι κ τ : Type*} [Group G] [Fintype ι] [Fintype κ]

private theorem finite_integrable {f : κ → ℝ → ℝ} {a b : ℝ}
    (h : ∀ j, IntervalIntegrable (f j) volume a b) :
    IntervalIntegrable (fun s => ∑ j, f j s) volume a b := by
  have e : (fun s => ∑ j, f j s) = ∑ j, f j := by
    funext s
    rw [Finset.sum_apply]
  rw [e]
  exact IntervalIntegrable.sum Finset.univ (f := f) (fun j _ => h j)

/-- Inversion is antitone, so the reversed endpoints cancel its minus sign.
No continuity of the integrand is needed. -/
theorem reciprocal (f : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume (1/b) (1/a)) :
    IntervalIntegrable (fun x => f (1/x) / x^2) volume a b ∧
    (∫ x in a..b, f (1/x) / x^2) = ∫ s in (1/b)..(1/a), f s := by
  have cont : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_id.inv₀ fun x hx => (ha.trans_le hx.1).ne'
  have hd : ∀ x ∈ Ioo (min a b) (max a b),
      HasDerivAt (fun t : ℝ => t⁻¹) (-(x^2)⁻¹) x := by
    rw [min_eq_left hab,max_eq_right hab]
    exact fun x hx => hasDerivAt_inv (ha.trans hx.1).ne'
  have hn : ∀ x ∈ Ioo (min a b) (max a b), -(x^2)⁻¹ ≤ 0 :=
    fun x _ => neg_nonpos.mpr (by positivity)
  simp only [one_div] at hf ⊢
  have hi := (integrable_comp_mul_deriv_iff_of_deriv_nonpos (g := f) cont hd hn).mpr hf.symm
  have he := integral_comp_mul_deriv_of_deriv_nonpos (g := f) cont hd hn
  constructor
  · have h : IntervalIntegrable (fun x => -(f x⁻¹ * (-(x^2)⁻¹))) volume a b := hi.neg
    simpa only [mul_neg,neg_neg,div_eq_mul_inv] using h
  simp only [Function.comp_apply,mul_neg,integral_neg] at he
  rw [integral_symm a⁻¹ b⁻¹,← he,neg_neg]
  simp only [div_eq_mul_inv]

def kernel (c : G) (Γ : ℝ) (v : κ → Band G) (g : G) (s : ℝ) :=
  ∑ j, source c Γ g (v j) s

theorem kernel_integrable (c : G) (hc : c*c = 1) (Γ : ℝ) (v : κ → Band G)
    (g : G) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (kernel c Γ v g) volume a b :=
  finite_integrable (f := fun j => source c Γ g (v j))
    (fun j => (integral_source c hc Γ g (v j) hab).1)

theorem mixed (c : G) (hc : c*c = 1) (Γ : ℝ) (u : ι → Band G) (v : κ → Band G) :
    (arch c hc Γ).mixed u v =
      ∑ i, (u i).amp * ∫ s in (1/(u i).hi)..(1/(u i).lo), kernel c Γ v (u i).tag s := by
  unfold Form.mixed Form.cross
  refine Finset.sum_congr rfl fun i _ => ?_
  have hab : 1/(u i).hi ≤ 1/(u i).lo := cell_order _
  unfold kernel
  rw [integral_finsetSum (f := fun j => source c Γ (u i).tag (v j))
    (fun j _ => (integral_source c hc Γ _ (v j) hab).1),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => pair c hc Γ (u i) (v j)

variable [Fintype τ] (c : τ → G) (hc : ∀ i, c i * c i = 1)

def average (v : κ → Band G) (g : G) (s : ℝ) :=
  (∑ t, kernel (c t) gamma0 v g s) / Fintype.card τ

def density (v : κ → Band G) (g : G) (x : ℝ) := average c v g (1/x)

include hc in
theorem invert_band (v : κ → Band G) (u : Band G) :
    IntervalIntegrable (fun x => density c v u.tag x / x^2) volume u.lo u.hi ∧
    (∫ x in u.lo..u.hi, density c v u.tag x / x^2) =
      ∫ s in (1/u.hi)..(1/u.lo), average c v u.tag s := by
  refine reciprocal (average c v u.tag) u.pos u.ordered ?_
  exact (finite_integrable (f := fun t => kernel (c t) gamma0 v u.tag)
    (fun t => kernel_integrable (c t) (hc t) gamma0 v _ (cell_order u))).div_const _

/-- The integral of the density against the test family. -/
def eval (u : ι → Band G) (v : κ → Band G) :=
  ∑ i, (u i).amp * ∫ x in (u i).lo..(u i).hi, density c v (u i).tag x / x^2

theorem eval_eq (u : ι → Band G) (v : κ → Band G) :
    eval c u v =
      (∑ t, (arch (c t) (hc t) gamma0).mixed u v) / Fintype.card τ := by
  simp only [eval,mixed,(invert_band c hc v _).2]
  rw [Finset.sum_comm (s := Finset.univ (α := τ)),Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hab : 1/(u i).hi ≤ 1/(u i).lo := cell_order _
  unfold average
  rw [integral_div,integral_finsetSum (f := fun t => kernel (c t) gamma0 v (u i).tag)
    (fun t _ => kernel_integrable (c t) (hc t) gamma0 v _ hab),← Finset.mul_sum,mul_div_assoc]

theorem twice (u : ι → Band G) : eval c u u = 2 * archGamma c hc u := by
  rw [eval_eq c hc]
  simp only [archGamma,Form.onBands,Form.mixed,Form.total,div_eq_mul_inv,mul_inv]
  ring

/-- Exactly twice the real polarization of AΓ, with the same orientation
and the same normalization as archGamma. -/
theorem polarization (u : ι → Band G) (v : κ → Band G) :
    archGamma c hc (Sum.elim u v) - archGamma c hc u - archGamma c hc v =
      eval c u v := by
  have he : (fun k => cell (Sum.elim u v k)) =
      Sum.elim (fun i => cell (u i)) (fun j => cell (v j)) := by
    funext k
    cases k <;> rfl
  rw [eval_eq c hc]
  simp only [archGamma,Form.onBands,he,Form.total_sum,Form.mixed,Finset.sum_add_distrib,
    ← Finset.mul_sum,div_eq_mul_inv,mul_inv]
  ring

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchPolar

section FileArchPack
/-!
A length bound per label for the distant carry pieces of CYCLOTOMIC §8.
We work with reciprocal intervals (1/hi,1/lo]. Empty pieces and pieces of
zero amplitude are never inserted in the packing. No count of pieces occurs.
-/
noncomputable section
open Finset
open scoped Classical
open Goldbach.Arithmetic.Mesh (box_estimates)

namespace Goldbach.Cubic.Period.Arch.Far

variable {G ι : Type*}

theorem pack (l h : ι → ℝ) (s : Finset ι) (R : ℝ)
    (hR : 0 ≤ R) (ha : ∀ i ∈ s, 0 ≤ l i)
    (hw : ∀ i ∈ s, l i < h i) (hb : ∀ i ∈ s, h i ≤ R)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → h i ≤ l j ∨ h j ≤ l i) :
    ∑ i ∈ s, (h i - l i) ≤ R := by
  induction s using Finset.strongInductionOn generalizing R with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hs
    · simpa only [he,sum_empty] using hR
    obtain ⟨j,hj,hm⟩ := s.exists_max_image h hs
    have hn {i} (hi : i ∈ s.erase j) : i ∈ s := (mem_erase.mp hi).2
    have hl : ∀ i ∈ s.erase j, h i ≤ l j := by
      intro i hi
      rcases hd i (hn hi) j hj (mem_erase.mp hi).1 with e|e
      · exact e
      · exact False.elim ((hw i (hn hi)).not_ge ((hm i (hn hi)).trans e))
    have ht := ih (s.erase j) (erase_ssubset hj) (l j) (ha j hj)
      (fun i hi => ha i (hn hi)) (fun i hi => hw i (hn hi)) hl
      (fun i hi k hk => hd i (hn hi) k (hn hk))
    rw [← insert_erase hj,sum_insert (notMem_erase _ _)]
    linarith only [ht,hb j hj]

def Active (u : Band G) := 0 < u.amp ∧ u.lo < u.hi

structure Thin (v : ι → Band G) : Prop where
  size : ∀ i, 0 ≤ (v i).amp ∧ (v i).amp ≤ 1
  apart : ∀ i j, Active (v i) → Active (v j) → i ≠ j → (v i).tag = (v j).tag →
    (v i).hi ≤ (v j).lo ∨ (v j).hi ≤ (v i).lo

theorem thin_of_disjoint {v : ι → Band G}
    (ha : ∀ i, 0 ≤ (v i).amp ∧ (v i).amp ≤ 1) (hd : DisjointTags v) : Thin v :=
  ⟨ha,fun i j _ _ => hd i j⟩

def cutoff (M : ℝ) (S : Band G) := (M-1) * S.lo

structure Small (M : ℝ) (S : Band G) : Prop where
  large : 7 ≤ M
  unit : S.amp = 1
  short : S.hi ≤ 2*S.lo

/-- No lower bound is imposed on a label unrelated to the single piece. -/
def Beyond (M : ℝ) (S : Band G) (v : ι → Band G) (g : G) :=
  ∀ i, (v i).tag = g → Active (v i) → S.lo < S.hi → cutoff M S ≤ (v i).lo

def span (u : Band G) := (cell u).hi - (cell u).lo

def lengthAt (g : G) (u : Band G) :=
  if u.tag = g ∧ Active u then span u else 0

theorem span_nonneg (u : Band G) : 0 ≤ span u := sub_nonneg.mpr (cell_order u)

theorem length_nonneg (g : G) (u : Band G) : 0 ≤ lengthAt g u := by
  unfold lengthAt
  split
  · exact span_nonneg u
  · exact le_rfl

theorem active_order {u : Band G} (hu : Active u) : (cell u).lo < (cell u).hi :=
  one_div_lt_one_div_of_lt u.pos hu.2

variable {S : Band G} {M : ℝ} {v : ι → Band G}

theorem Small.positive (hs : Small M S) : 0 < cutoff M S :=
  mul_pos (by linarith [hs.large]) S.pos

theorem Small.short_inv (hs : Small M S) : span S ≤ (cell S).lo := by
  have hp := lt_of_lt_of_le S.pos S.ordered
  change 1/S.lo - 1/S.hi ≤ 1/S.hi
  rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ S.pos hp]
  linarith [hs.short]

theorem Small.gap (hs : Small M S) {u : Band G} (hf : cutoff M S ≤ u.lo) :
    3 * (cell u).hi ≤ (cell S).lo := by
  have hp := lt_of_lt_of_le S.pos S.ordered
  change 3 * (1/u.lo) ≤ 1/S.hi
  rw [mul_one_div,div_le_div_iff₀ u.pos hp]
  unfold cutoff at hf
  linarith only [hf,hs.short,mul_le_mul_of_nonneg_right hs.large S.pos.le]

theorem length_sum [Fintype ι] (hs : Small M S) (hv : Thin v)
    (g : G) (hf : Beyond M S v g) (hS : S.lo < S.hi) :
    ∑ i, lengthAt g (v i) ≤ 1 / cutoff M S := by
  let s := univ.filter fun i => (v i).tag = g ∧ Active (v i)
  have hm {i} (hi : i ∈ s) : (v i).tag = g ∧ Active (v i) := (mem_filter.mp hi).2
  simp only [lengthAt, ← Finset.sum_filter]
  refine pack (fun i => (cell (v i)).lo) (fun i => (cell (v i)).hi) s _
    (one_div_pos.mpr hs.positive).le (fun i _ => (cell_pos _).le)
    (fun i hi => active_order (hm hi).2) ?_ ?_
  · exact fun i hi => one_div_le_one_div_of_le hs.positive (hf i (hm hi).1 (hm hi).2 hS)
  · intro i hi j hj hij
    rcases hv.apart i j (hm hi).2 (hm hj).2 hij ((hm hi).1.trans (hm hj).1.symm) with h|h
    · exact Or.inr (one_div_le_one_div_of_le ((v i).pos.trans_le (v i).ordered) h)
    · exact Or.inl (one_div_le_one_div_of_le ((v j).pos.trans_le (v j).ordered) h)

/-- GBKernel's elementary estimate, including zero lengths. -/
theorem gap_box {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    s * Goldbach.Arithmetic.Mesh.box s a b ≤ 2*a*b := by
  rcases ha.eq_or_lt with he|he
  · rw [← he,show Goldbach.Arithmetic.Mesh.box s 0 b = 0 by unfold Goldbach.Arithmetic.Mesh.box; rw [add_zero]; ring]
    simp
  rcases hb.eq_or_lt with he'|he'
  · rw [← he',show Goldbach.Arithmetic.Mesh.box s a 0 = 0 by unfold Goldbach.Arithmetic.Mesh.box; simp only [add_zero]; ring]
    simp
  exact (box_estimates hs he he').2.2

/-- In either order the difference kernel costs at most 3/2 times the far length.
This is the single ordered entry for 2AΓ, hence the cross term for AΓ. -/
theorem same_estimate (hs : Small M S) {u : Band G} (hf : cutoff M S ≤ u.lo) :
    Goldbach.Arithmetic.Mesh.box ((cell S).lo - (cell u).hi) (span u) (span S) / 2 ≤ 3/2 * span u := by
  let s := (cell S).lo - (cell u).hi
  have h : 0 < s := by
    unfold s
    linarith only [hs.gap hf,cell_pos S]
  have h₁ : 2*span S ≤ 3*s := by
    unfold s
    linarith only [hs.gap hf,hs.short_inv]
  apply le_of_mul_le_mul_left _ h
  have hb := gap_box h.le (span_nonneg u) (span_nonneg S)
  change s * (Goldbach.Arithmetic.Mesh.box s (span u) (span S) / 2) ≤ _
  linarith only [hb,mul_le_mul_of_nonneg_left h₁ (span_nonneg u)]

theorem dual_estimate (hs : Small M S) (u : Band G) :
    Goldbach.Arithmetic.Mesh.box ((cell u).lo + (cell S).lo) (span u) (span S) / 2 ≤ span u := by
  have h := add_pos (cell_pos u) (cell_pos S)
  have he : span S ≤ (cell u).lo + (cell S).lo :=
    hs.short_inv.trans (le_add_of_nonneg_left (cell_pos u).le)
  apply le_of_mul_le_mul_left _ h
  linarith only [gap_box h.le (span_nonneg u) (span_nonneg S),
    mul_le_mul_of_nonneg_left he (span_nonneg u)]

end Goldbach.Cubic.Period.Arch.Far
end
end FileArchPack

section FileArchFar
/-!
The signed distant cross term in Liu pp. 12–14, with the reciprocal
normalization of OAI (5.2). A fixed embedding sees just the identical
label and its left conjugate. Each has a separate length budget.
-/
noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Far

variable {G ι τ : Type*} {M : ℝ} {S u : Band G} {v : ι → Band G}

def single (S : Band G) : Unit → Band G := fun _ => S

theorem inactive_pair (F : Form G) (h : 0 ≤ u.amp) (he : ¬Active u) (S : Band G) :
    F.pair (cell u) (cell S) = 0 := by
  rcases h.eq_or_lt with e|e
  · simp [Form.pair,cell,← e]
  have hw : u.lo = u.hi := u.ordered.eq_or_lt.resolve_right fun hl => he ⟨e,hl⟩
  simp only [Form.pair,cell,rect,hw]
  ring

theorem Small.separated (hs : Small M S) (hf : cutoff M S ≤ u.lo) :
    (cell u).hi ≤ (cell S).lo := by
  linarith only [cell_pos S,hs.gap hf]

theorem square_zero (hs : Small M S) (hv : Thin v) (hf : Beyond M S v S.tag) (i : ι) :
    (square G).pair (cell (v i)) (cell S) = 0 := by
  by_cases hu : Active (v i)
  · by_cases hS : S.lo < S.hi
    · rw [square_pair _ _ (cell_order _) (cell_order _)]
      split
      next he =>
        have h := hs.separated (hf i he hu hS)
        have hx := (min_le_left (cell (v i)).hi (cell S).hi).trans
          (h.trans (le_max_right (cell (v i)).lo (cell S).lo))
        rw [max_eq_left (sub_nonpos.mpr hx),mul_zero]
      next => rfl
    · rw [Form.pair_symm]
      exact inactive_pair _ (by rw [hs.unit]; norm_num) (fun h => hS h.2) _
  · exact inactive_pair _ (hv.size i).1 hu _

theorem mixed_square_zero [Fintype ι] (hs : Small M S) (hv : Thin v)
    (hf : Beyond M S v S.tag) : (square G).mixed v (single S) = 0 := by
  unfold Form.mixed Form.cross
  exact sum_eq_zero fun i _ => sum_eq_zero fun _ _ => square_zero hs hv hf i

variable [Group G] (c : G) (hc : c*c = 1)

private theorem neg_charge {b w t : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hb : 0 ≤ b) (ht : b/2 ≤ t) :
    0 ≤ -(w*1*(-b/2)) ∧ -(w*1*(-b/2)) ≤ t := by
  rw [show -(w*1*(-b/2)) = w*(b/2) by ring]
  exact ⟨by positivity,(mul_le_of_le_one_left (by positivity) hw').trans ht⟩

/-- The minus sign turns a negative mixed entry into a nonnegative cost.
Γ is arbitrary, because the diagonal length contribution vanishes. -/
theorem entry_bounds (Γ : ℝ) (hs : Small M S) (hv : Thin v)
    (hf : Beyond M S v S.tag) (i : ι) :
    0 ≤ -(arch c hc Γ).pair (cell (v i)) (cell S) ∧
    -(arch c hc Γ).pair (cell (v i)) (cell S) ≤
      3/2 * lengthAt S.tag (v i) + lengthAt (c*S.tag) (v i) := by
  have h₁ := mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) (length_nonneg S.tag (v i))
  have h₂ := length_nonneg (c*S.tag) (v i)
  have hz : (arch c hc Γ).pair (cell (v i)) (cell S) = 0 →
      0 ≤ -(arch c hc Γ).pair (cell (v i)) (cell S) ∧
      -(arch c hc Γ).pair (cell (v i)) (cell S) ≤
        3/2 * lengthAt S.tag (v i) + lengthAt (c*S.tag) (v i) := by
    intro he
    rw [he,neg_zero]
    exact ⟨le_rfl,add_nonneg h₁ h₂⟩
  by_cases hu : Active (v i)
  case neg => exact hz (inactive_pair _ (hv.size i).1 hu _)
  by_cases hS : S.lo < S.hi
  case neg =>
    apply hz
    rw [Form.pair_symm]
    exact inactive_pair _ (by rw [hs.unit]; norm_num) (fun h => hS h.2) _
  have ha := hv.size i
  by_cases he : (v i).tag = S.tag
  · have h := hf i he hu hS
    have hg := hs.separated h
    have hq := neg_charge ha.1 ha.2
      (box_nonneg (sub_nonneg.mpr hg) (span_nonneg (v i)) (span_nonneg S)) (same_estimate hs h)
    rw [show lengthAt S.tag (v i) = span (v i) by simp [lengthAt,he,hu]]
    have he' : (cell (v i)).tag = (cell S).tag := he
    simp only [Form.pair,arch,ite_eq_left he',rect_same Γ (cell_order _) hg (cell_order _)]
    rw [show (cell S).amp = 1 from hs.unit]
    exact ⟨hq.1,hq.2.trans (le_add_of_nonneg_right h₂)⟩
  have he' : (cell (v i)).tag ≠ (cell S).tag := he
  by_cases e : (v i).tag = c*S.tag
  · have hq := neg_charge ha.1 ha.2
      (box_nonneg (add_nonneg (cell_pos (v i)).le (cell_pos S).le)
        (span_nonneg (v i)) (span_nonneg S)) (dual_estimate hs (v i))
    rw [show lengthAt (c*S.tag) (v i) = span (v i) by simp [lengthAt,e,hu]]
    have e' : (cell (v i)).tag = c*(cell S).tag := e
    simp only [Form.pair,arch,ite_eq_right he',ite_eq_left e',rect_dual]
    rw [show (cell S).amp = 1 from hs.unit]
    exact ⟨hq.1,hq.2.trans (le_add_of_nonneg_left h₁)⟩
  · apply hz
    have e' : (cell (v i)).tag ≠ c*(cell S).tag := e
    simp [Form.pair,arch,he',e',rect]

variable [Fintype ι]

theorem mixed_bounds (Γ : ℝ) (hs : Small M S) (hv : Thin v)
    (hf : Beyond M S v S.tag) (hd : Beyond M S v (c*S.tag)) :
    0 ≤ -(arch c hc Γ).mixed v (single S) ∧
    -(arch c hc Γ).mixed v (single S) ≤ (5/2) / cutoff M S := by
  by_cases hS : S.lo < S.hi
  case neg =>
    have he : (arch c hc Γ).mixed v (single S) = 0 := by
      unfold Form.mixed Form.cross
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      rw [Form.pair_symm]
      exact inactive_pair _ (u := S) (by rw [hs.unit]; norm_num) (fun h => hS h.2) _
    rw [he,neg_zero]
    exact ⟨le_rfl,div_nonneg (by norm_num) hs.positive.le⟩
  simp only [Form.mixed,Form.cross,single,Fintype.sum_unique,← Finset.sum_neg_distrib]
  refine ⟨sum_nonneg fun i _ => (entry_bounds c hc Γ hs hv hf i).1,?_⟩
  refine (sum_le_sum (fun i _ => (entry_bounds c hc Γ hs hv hf i).2)).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum]
  rw [← mul_one_div (5/2:ℝ) (cutoff M S)]
  linarith only [length_sum hs hv S.tag hf hS,length_sum hs hv (c*S.tag) hd hS]

end Goldbach.Cubic.Period.Arch.Far
end
end FileArchFar

section FileArchCompare
/-!
Actual ordered endpoint sums for the adjacent comparison in CYCLOTOMIC §8.
Write V for the family D_X - S. The profiles below have a distinguished
S coordinate and all other pieces V. No form on a formal vector space
is postulated. The quadratic identities follow from Form.total_sum.
-/
noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Far

variable {G ι κ τ : Type*}

/-- Change amplitude only, without dilation of the frequency interval. -/
def weight (b : ℝ) (u : Band G) : Band G := {u with amp := b*u.amp}

def times (b : ℝ) (v : ι → Band G) : ι → Band G := fun i => weight b (v i)

/-- b S + a V. In particular the input a D_X has b = a. -/
def node (S : Band G) (v : ι → Band G) (b a : ℝ) : Unit ⊕ ι → Band G :=
  Sum.elim (times b (single S)) (times a v)

@[simp] theorem weight_one (u : Band G) : weight 1 u = u := by simp [weight]
@[simp] theorem times_one (v : ι → Band G) : times 1 v = v := by funext i; simp [times]

variable [Fintype ι] [Fintype κ]

theorem mixed_times (F : Form G) (u : ι → Band G) (v : κ → Band G) (x y : ℝ) :
    F.mixed (times x u) (times y v) = (x*y) * F.mixed u v := by
  simp only [Form.mixed,Form.cross,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Form.pair,cell,times,weight]
  ring

theorem on_times (F : Form G) (v : ι → Band G) (x : ℝ) :
    F.onBands (times x v) = x^2 * F.onBands v := by
  rw [pow_two]
  exact mixed_times F v v x x

theorem on_node (F : Form G) (S : Band G) (v : ι → Band G) (b a : ℝ) :
    F.onBands (node S v b a) =
      b^2 * F.onBands (single S) + a^2 * F.onBands v +
      2 * (a*b) * F.mixed v (single S) := by
  have he : (fun i => cell (node S v b a i)) =
      Sum.elim (fun i => cell (times b (single S) i)) (fun j => cell (times a v j)) := by
    funext i
    cases i <;> rfl
  unfold Form.onBands
  rw [he,F.total_sum,F.cross_symm (fun i => cell (times b (single S) i))]
  change F.onBands (times b (single S)) + F.onBands (times a v) +
    2 * F.mixed (times a v) (times b (single S)) = _
  rw [on_times,on_times,mixed_times,mul_assoc 2]
  rfl

variable {S : Band G} {v : ι → Band G} {M : ℝ}

theorem square_node (hs : Small M S) (hv : Thin v) (hf : Beyond M S v S.tag)
    (b a : ℝ) :
    sqMass (node S v b a) = b^2 * sqMass (single S) + a^2 * sqMass v := by
  unfold sqMass
  rw [on_node,mixed_square_zero hs hv hf,mul_zero,add_zero]

theorem square_cancel (hs : Small M S) (hv : Thin v) (hf : Beyond M S v S.tag)
    (b a : ℝ) :
    sqMass (times b (single S)) + sqMass (node S v a a) =
    sqMass (times a (single S)) + sqMass (node S v b a) := by
  rw [square_node hs hv hf,square_node hs hv hf]
  unfold sqMass
  rw [on_times,on_times]
  ring

variable [Group G] [Fintype τ] (c : τ → G) (hc : ∀ i, c i*c i = 1)

/-- Only the two indicated fibers at each embedding are constrained. -/
structure Remote (M : ℝ) (S : Band G) (v : ι → Band G) : Prop where
  small : Small M S
  thin : Thin v
  same : Beyond M S v S.tag
  conjugate : ∀ i, Beyond M S v (c i * S.tag)

/-- The negative of twice the polar pairing for AΓ. -/
def charge (S : Band G) (v : ι → Band G) :=
  (∑ i, -(arch (c i) (hc i) gamma0).mixed v (single S)) / (Fintype.card τ:ℝ)

theorem charge_bounds [Nonempty τ] (hr : Remote c M S v) :
    0 ≤ charge c hc S v ∧ charge c hc S v ≤ (5/2) / cutoff M S := by
  have h (i : τ) := mixed_bounds (c i) (hc i) gamma0 hr.small hr.thin hr.same (hr.conjugate i)
  have hp : 0 < (Fintype.card τ:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold charge
  refine ⟨div_nonneg (sum_nonneg fun i _ => (h i).1) hp.le,?_⟩
  rw [div_le_iff₀ hp]
  refine (sum_le_sum (s := univ) (fun i _ => (h i).2)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem arch_times (v : ι → Band G) (x : ℝ) :
    archGamma c hc (times x v) = x^2 * archGamma c hc v := by
  unfold archGamma
  simp only [on_times,← Finset.mul_sum,mul_div_assoc]

theorem arch_node (S : Band G) (v : ι → Band G) (b a : ℝ) :
    archGamma c hc (node S v b a) =
      b^2 * archGamma c hc (single S) + a^2 * archGamma c hc v - a*b*charge c hc S v := by
  unfold archGamma charge
  simp only [on_node,sum_add_distrib,← Finset.mul_sum,Finset.sum_neg_distrib,div_eq_mul_inv,mul_inv]
  ring

theorem contribution_times (D : ℝ) (v : ι → Band G) (x : ℝ) :
    contribution c hc D (times x v) = x^2 * contribution c hc D v := by
  unfold contribution sqMass
  rw [arch_times,on_times]
  ring

theorem contribution_node (hr : Remote c M S v) (D b a : ℝ) :
    contribution c hc D (node S v b a) =
      b^2 * contribution c hc D (single S) + a^2 * contribution c hc D v -
      a*b*charge c hc S v := by
  unfold contribution
  rw [arch_node,square_node hr.small hr.thin hr.same]
  ring

theorem cross_signed [Nonempty τ] (hr : Remote c M S v) (D : ℝ) :
    let x := contribution c hc D (node S v 1 1) -
      contribution c hc D (single S) - contribution c hc D v
    (-(5/2) / cutoff M S ≤ x) ∧ x ≤ 0 := by
  dsimp only
  rw [contribution_node c hc hr,neg_div]
  constructor <;> linarith only [(charge_bounds c hc hr).1,(charge_bounds c hc hr).2]

/-- The minimum retains a S. The maximum has b on S and a on V. -/
def loss (D : ℝ) (S : Band G) (v : ι → Band G) (b a : ℝ) :=
  contribution c hc D (times b (single S)) + contribution c hc D (node S v a a) -
  contribution c hc D (times a (single S)) - contribution c hc D (node S v b a)

theorem loss_eq (hr : Remote c M S v) (D b a : ℝ) :
    loss c hc D S v b a = a * (b-a) * charge c hc S v := by
  unfold loss
  rw [contribution_times,contribution_times,contribution_node c hc hr,contribution_node c hc hr]
  ring

theorem loss_bounds [Nonempty τ] (hr : Remote c M S v) (D : ℝ) {b a : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ loss c hc D S v b a ∧
      loss c hc D S v b a ≤ a * (b-a) * ((5/2) / cutoff M S) := by
  rw [loss_eq c hc hr]
  have h := mul_nonneg ha (sub_nonneg.mpr hab)
  exact ⟨mul_nonneg h (charge_bounds c hc hr).1,
    mul_le_mul_of_nonneg_left (charge_bounds c hc hr).2 h⟩

end Goldbach.Cubic.Period.Arch.Far
end
end FileArchCompare

section FileArchMerge
/-!
The actual profiles in the adjacent minimum and maximum operation of Liu p.13.
Intervals have their original [lo,hi) orientations. Overlap tests include
the left endpoint and exclude the right endpoint throughout.
-/
noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Far

variable {G ι : Type*} {M : ℝ} {S u : Band G} {v : ι → Band G}

def covers (u : Band G) (g : G) (x : ℝ) := u.tag = g ∧ u.lo ≤ x ∧ x < u.hi

def readBand (u : Band G) (g : G) (x : ℝ) := if covers u g x then u.amp else 0

theorem read_weight (b : ℝ) (u : Band G) (g : G) (x : ℝ) :
    readBand (weight b u) g x = b * readBand u g x := by
  by_cases h : covers u g x
  · have hw : covers (weight b u) g x := h
    rw [readBand,ite_eq_left hw,readBand,ite_eq_left h]
    rfl
  · have hw : ¬covers (weight b u) g x := h
    rw [readBand,ite_eq_right hw,readBand,ite_eq_right h,mul_zero]

theorem read_nonneg (hu : 0 ≤ u.amp) (g : G) (x : ℝ) :
    0 ≤ readBand u g x := by
  unfold readBand
  split <;> first | exact hu | exact le_rfl

theorem read_support (hu : 0 ≤ u.amp) {g : G} {x : ℝ} (he : readBand u g x ≠ 0) :
    Active u ∧ covers u g x := by
  have h : covers u g x := by
    by_contra hn
    exact he (ite_eq_right hn)
  rw [readBand,ite_eq_left h] at he
  exact ⟨⟨hu.lt_of_ne he.symm,h.2.1.trans_lt h.2.2⟩,h⟩

variable [Fintype ι]

def profile (v : ι → Band G) (g : G) (x : ℝ) := ∑ i, readBand (v i) g x

@[simp] theorem profile_single (S : Band G) (g : G) (x : ℝ) :
    profile (single S) g x = readBand S g x := by
  simp only [profile,single,Fintype.sum_unique]

theorem profile_times (b : ℝ) (v : ι → Band G) (g : G) (x : ℝ) :
    profile (times b v) g x = b * profile v g x := by
  simp only [profile,times,read_weight,Finset.mul_sum]

theorem profile_node (S : Band G) (v : ι → Band G) (b a : ℝ) (g : G) (x : ℝ) :
    profile (node S v b a) g x = b * readBand S g x + a * profile v g x := by
  simp only [profile,node,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    times,single,read_weight,Fintype.sum_unique,Finset.mul_sum]

theorem Thin.value (hv : Thin v) (g : G) (x : ℝ) :
    profile v g x = 0 ∨ ∃ i, profile v g x = (v i).amp := by
  by_cases hz : ∀ i, readBand (v i) g x = 0
  · exact Or.inl (sum_eq_zero fun i _ => hz i)
  obtain ⟨i,hi⟩ := not_forall.mp hz
  obtain ⟨ha,he⟩ := read_support (hv.size i).1 hi
  refine Or.inr ⟨i,?_⟩
  unfold profile
  rw [sum_eq_single i]
  · exact ite_eq_left he
  · intro j _ hne
    by_contra hj
    obtain ⟨hb,hf⟩ := read_support (hv.size j).1 hj
    rcases hv.apart j i hb ha hne (hf.1.trans he.1.symm) with h|h
    · exact hf.2.2.not_ge (h.trans he.2.1)
    · exact he.2.2.not_ge (h.trans hf.2.1)
  · simp

theorem Thin.bounds (hv : Thin v) (g : G) (x : ℝ) :
    0 ≤ profile v g x ∧ profile v g x ≤ 1 := by
  rcases hv.value g x with h|⟨i,h⟩
  · simp [h]
  · rw [h]
    exact hv.size i

theorem disjoint_profiles (hs : Small M S) (hv : Thin v) (hf : Beyond M S v S.tag)
    {g : G} {x : ℝ} (he : covers S g x) : profile v g x = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_contra hi
  obtain ⟨ha,hb⟩ := read_support (hv.size i).1 hi
  have hd := hf i (hb.1.trans he.1.symm) ha (he.2.1.trans_lt he.2.2)
  unfold cutoff at hd
  linarith only [hd,hs.short,mul_le_mul_of_nonneg_right hs.large S.pos.le,
    S.pos,he.2.2,hb.2.1]

theorem carry_binary (hs : Small M S) (hv : Thin v) (hf : Beyond M S v S.tag)
    (hbin : ∀ i, (v i).amp = 0 ∨ (v i).amp = 1) (g : G) (x : ℝ) :
    profile (node S v 1 1) g x = 0 ∨ profile (node S v 1 1) g x = 1 := by
  rw [profile_node,one_mul,one_mul,readBand]
  by_cases h : covers S g x
  · rw [ite_eq_left h,hs.unit,disjoint_profiles hs hv hf h,add_zero]
    exact Or.inr rfl
  rw [ite_eq_right h,zero_add]
  rcases hv.value g x with e|⟨i,e⟩
  · exact Or.inl e
  rw [e]
  exact hbin i

/-- Compare b S and a D_X. Select a S and set aside a D_X + (b-a) S. -/
theorem adjacent (hs : Small M S) (hv : Thin v) (hf : Beyond M S v S.tag)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (g : G) (x : ℝ) :
    let U := profile (times b (single S)) g x
    let V := profile (node S v a a) g x
    min U V = profile (times a (single S)) g x ∧
      max U V = profile (node S v b a) g x ∧
      profile (node S v b a) g x = V + (b-a)*readBand S g x := by
  simp only [profile_times,profile_single,profile_node]
  refine ⟨?_,?_,by ring⟩
  · by_cases h : covers S g x
    · rw [disjoint_profiles hs hv hf h,readBand,ite_eq_left h,hs.unit]
      simpa using min_eq_right hab
    · rw [readBand,ite_eq_right h,mul_zero,mul_zero,zero_add]
      exact min_eq_left (mul_nonneg ha (hv.bounds g x).1)
  · by_cases h : covers S g x
    · rw [disjoint_profiles hs hv hf h,readBand,ite_eq_left h,hs.unit]
      simpa using max_eq_left hab
    · rw [readBand,ite_eq_right h,mul_zero,mul_zero,zero_add]
      exact max_eq_right (mul_nonneg ha (hv.bounds g x).1)

end Goldbach.Cubic.Period.Arch.Far
end
end FileArchMerge

section FileArchJumps
/-!
Recover finite endpoint sums from the values of a half-open step profile.
Eliminate the least endpoint by a single ray. No distinctness, ordering
or sign assumption on the original list of bands is required.
-/
noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Density
open Far (readBand covers profile)

def ray (u x : ℝ) : ℝ := if x ≤ u then 1 else 0

structure FiniteJump (L : (ℝ → ℝ) → ℝ) : Prop where
  support : ∃ s : Finset ℝ, ∀ f : ℝ → ℝ, (∀ x ∈ s, f x = 0) → L f = 0
  linear : ∀ (f g : ℝ → ℝ) (d : ℝ), L (fun x => f x - d * g x) = L f - d * L g

namespace FiniteJump
variable {L K : (ℝ → ℝ) → ℝ}

theorem point (t : ℝ) : FiniteJump (fun f => f t) := by
  exact ⟨⟨{t},fun _ h => h t (mem_singleton_self _)⟩,fun _ _ _ => rfl⟩

theorem sub (h : FiniteJump L) (k : FiniteJump K) :
    FiniteJump (fun f => L f - K f) := by
  obtain ⟨s,hs⟩ := h.support
  obtain ⟨t,ht⟩ := k.support
  constructor
  · refine ⟨s ∪ t,fun f hf => ?_⟩
    rw [hs f (fun x hx => hf x (mem_union_left _ hx)),ht f (fun x hx => hf x (mem_union_right _ hx))]
    exact sub_self _
  · intro f g d
    rw [h.linear,k.linear]
    ring

theorem scale (h : FiniteJump L) (a : ℝ) : FiniteJump (fun f => a * L f) := by
  obtain ⟨s,hs⟩ := h.support
  constructor
  · exact ⟨s,fun f hf => by rw [hs f hf,mul_zero]⟩
  · intro f g d
    rw [h.linear]
    ring

theorem sum {ι : Type*} (s : Finset ι) {F : ι → (ℝ → ℝ) → ℝ}
    (h : ∀ i, FiniteJump (F i)) : FiniteJump (fun f => ∑ i ∈ s, F i f) := by
  let t := fun i => (h i).support.choose
  have ht (i : ι) : ∀ f : ℝ → ℝ, (∀ x ∈ t i, f x = 0) → F i f = 0 :=
    (h i).support.choose_spec
  constructor
  · refine ⟨s.biUnion t,fun f hf => sum_eq_zero fun i hi => ht i f ?_⟩
    exact fun x hx => hf x (mem_biUnion.mpr ⟨i,hi,hx⟩)
  · intro f g d
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (h i).linear f g d

theorem vanish (h : FiniteJump L) (hr : ∀ u, L (ray u) = 0) (f : ℝ → ℝ) : L f = 0 := by
  obtain ⟨s,hs⟩ := h.support
  induction s using Finset.induction_on_min with
  | empty => exact hs f (by simp)
  | insert a s ha ih =>
    apply ih
    intro g hg
    have hz : L (fun x => g x - g a * ray a x) = 0 := by
      apply hs
      intro x hx
      rcases mem_insert.mp hx with e|e
      · subst x
        simp [ray]
      · rw [hg x e,ray,ite_eq_right (ha x e).not_ge,mul_zero,sub_zero]
    rwa [h.linear,hr,mul_zero,sub_zero] at hz

theorem agree (h : FiniteJump L) (k : FiniteJump K) (hr : ∀ u, L (ray u) = K (ray u))
    (f : ℝ → ℝ) : L f = K f :=
  sub_eq_zero.mp ((h.sub k).vanish (fun u => sub_eq_zero.mpr (hr u)) f)

end FiniteJump

variable {G ι κ : Type*} [Fintype ι] [Fintype κ]

def response (v : ι → Band G) (g : G) (f : ℝ → ℝ) :=
  ∑ i, (if g = (v i).tag then (v i).amp else 0) * (f (v i).lo - f (v i).hi)

theorem finite_response (v : ι → Band G) (g : G) : FiniteJump (response v g) :=
  FiniteJump.sum univ (F := fun i f =>
    (if g = (v i).tag then (v i).amp else 0) * (f (v i).lo - f (v i).hi))
    (fun i => ((FiniteJump.point (v i).lo).sub (FiniteJump.point (v i).hi)).scale _)

theorem response_ray (v : ι → Band G) (g : G) (u : ℝ) :
    response v g (ray u) = profile v g u := by
  unfold response profile
  refine sum_congr rfl fun i _ => ?_
  by_cases ht : g = (v i).tag
  · by_cases hh : (v i).hi ≤ u
    · simp [ray,readBand,covers,ht,hh,(v i).ordered.trans hh,hh.not_gt]
    · by_cases hl : (v i).lo ≤ u <;> simp [ray,readBand,covers,ht,hh,not_le.mp hh,hl]
  · simp [ht,readBand,covers,Ne.symm ht]

theorem response_eq {v : ι → Band G} {w : κ → Band G} {g : G}
    (h : ∀ u, profile v g u = profile w g u) (f : ℝ → ℝ) :
    response v g f = response w g f := by
  apply (finite_response v g).agree (finite_response w g)
  intro u
  rw [response_ray,response_ray,h]

def selfTest (Γ s x : ℝ) := selfEnd Γ (1/x) s
def otherTest (s x : ℝ) := otherEnd (1/x) s

variable [Group G]

/-- The conjugate source is at c*g, since c is an involution acting on the left. -/
theorem kernel_response (c : G) (hc : c*c = 1) (Γ : ℝ) (v : ι → Band G)
    (g : G) (hne : c*g ≠ g) (s : ℝ) :
    kernel c Γ v g s =
      response v g (selfTest Γ s) + response v (c*g) (otherTest s) := by
  unfold kernel response
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : g = c*(v i).tag ↔ c*g = (v i).tag := by
    constructor
    · intro he
      rw [he,← mul_assoc,hc,one_mul]
    · intro he
      rw [← he,← mul_assoc,hc,one_mul]
  by_cases h : g = (v i).tag
  · have hd : c*g ≠ (v i).tag := fun q => hne (q.trans h.symm)
    simp only [source,endpoint,ite_eq_left h,ite_eq_right hd,zero_mul,add_zero,selfTest]
  by_cases hd : c*g = (v i).tag
  · simp only [source,endpoint,ite_eq_right h,ite_eq_left hd,ite_eq_left (e.mpr hd),
      zero_mul,zero_add,otherTest]
  simp only [source,endpoint,ite_eq_right h,ite_eq_right hd,ite_eq_right (mt e.mp hd),
    sub_self,mul_zero,zero_mul,add_zero]

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchJumps

section FileArchDigit
/-!
Exact half-open cells of the truncated carry of CYCLOTOMIC §1.
Write b = floor(βu+1-r), h = floor((α-β)u). At a carry the lower bound
αu ≥ b+h+r, together with the two strict upper bounds, forces both
lower floor inequalities. Thus each pair (b,h) gives at most one cell.
-/
noncomputable section
open Goldbach.Carry.Cyc (r N D r_pos r_lt D_values N_one N_first)

namespace Goldbach.Cubic.Period.Arch.Carry

variable {M : ℕ} [Fact M.Prime] (j : (ZMod M)ˣ)
variable {α β u X : ℝ} {b h : ℕ}

def clipped (α β X u : ℝ) := if u < X then D j α β u else 0

theorem digit_nonpos (hb : 0 ≤ β) (ha : β ≤ α) (hu : u ≤ 0) : D j α β u = 0 := by
  have h₁ := (mul_nonpos_of_nonneg_of_nonpos (hb.trans ha) hu).trans_lt (r_pos j)
  have h₂ := (mul_nonpos_of_nonneg_of_nonpos hb hu).trans_lt (r_pos j)
  have h₃ : (α-β)*u < 1 := (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) hu).trans_lt
    zero_lt_one
  rw [D,N_first h₁,N_first h₂,N_first h₃,sub_zero,sub_zero]

theorem binary (hb : 0 ≤ β) (ha : β ≤ α) (X u : ℝ) :
    clipped j α β X u = 0 ∨ clipped j α β X u = 1 := by
  unfold clipped
  split
  · rcases le_total 0 u with hu|hu
    · exact D_values j hb ha hu
    · exact Or.inl (digit_nonpos j hb ha hu)
  exact Or.inl rfl

theorem flat (α X u : ℝ) : clipped j α α X u = 0 := by
  simp [clipped,D,N_one]

def slow (β u : ℝ) : ℕ := ⌊β*u+1-r j⌋₊
def rest (α β u : ℝ) : ℕ := ⌊(α-β)*u⌋₊

def rise (α : ℝ) (b h : ℕ) : ℝ := ((b:ℝ)+h+r j) / α
def fall (α β X : ℝ) (b h : ℕ) : ℝ :=
  min X (min (((b:ℝ)+r j)/β) (((h:ℝ)+1)/(α-β)))

theorem rise_pos (ha : 0 < α) (b h : ℕ) : 0 < rise j α b h :=
  div_pos (add_pos_of_nonneg_of_pos (by positivity) (r_pos j)) ha

/-- For α = β the third endpoint is zero and no positive cell survives. -/
theorem tile_iff (hb : 0 < β) (ha : β ≤ α) :
    u ∈ Set.Ico (rise j α b h) (fall j α β X b h) ↔
      clipped j α β X u = 1 ∧ slow j β u = b ∧ rest α β u = h := by
  have hp := hb.trans_le ha
  constructor
  · rintro ⟨hl,hr⟩
    have hu := (rise_pos j hp b h).trans_le hl
    rw [fall,lt_min_iff,lt_min_iff] at hr
    obtain ⟨hx,hβ,hη⟩ := hr
    have hd : 0 < α-β := by
      rcases ha.eq_or_lt with e|e
      · rw [e,sub_self,div_zero] at hη
        exact (hu.not_ge hη.le).elim
      exact sub_pos.mpr e
    rw [rise,div_le_iff₀ hp] at hl
    rw [lt_div_iff₀ hb] at hβ
    rw [lt_div_iff₀ hd] at hη
    have hz : (b:ℝ) ≤ β*u+1-r j := by linarith only [hl,hη]
    have hy : (h:ℝ) ≤ (α-β)*u := by linarith only [hl,hβ]
    have he : slow j β u = b := (Nat.floor_eq_iff ((Nat.cast_nonneg b).trans hz)).mpr
      ⟨hz,by linarith only [hβ]⟩
    have hf : rest α β u = h := (Nat.floor_eq_iff ((Nat.cast_nonneg h).trans hy)).mpr
      ⟨hy,by linarith only [hη]⟩
    have hw : ((b+h+1:ℕ) : ℝ) ≤ α*u+1-r j := by push_cast; linarith only [hl]
    have hm : ⌊α*u+1-r j⌋₊ = b+h+1 := by
      refine (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hw)).mpr ⟨hw,?_⟩
      push_cast
      linarith only [hβ,hη]
    refine ⟨?_,he,hf⟩
    unfold slow at he
    unfold rest at hf
    rw [clipped,ite_eq_left hx,D,N_one,N,N,hm,he,hf]
    push_cast
    ring
  · rintro ⟨hc,rfl,rfl⟩
    have hx : u < X := by
      by_contra e
      rw [clipped,ite_eq_right e] at hc
      exact zero_ne_one hc
    have hu : 0 < u := by
      by_contra! e
      rw [clipped,ite_eq_left hx,digit_nonpos j hb.le ha e] at hc
      exact zero_ne_one hc
    have hd : 0 < α-β := by
      rcases ha.eq_or_lt with e|e
      · rw [e,flat] at hc
        exact (zero_ne_one hc).elim
      exact sub_pos.mpr e
    rw [Set.mem_Ico,rise,fall,div_le_iff₀ hp,lt_min_iff,lt_min_iff,
      lt_div_iff₀ hb,lt_div_iff₀ hd]
    unfold slow rest
    rw [clipped,ite_eq_left hx,D,N_one,N,N] at hc
    have he := Nat.floor_le (show 0 ≤ α*u+1-r j by linarith [mul_pos hp hu,r_lt j])
    exact ⟨by linarith only [he,hc],hx,by linarith only [Nat.lt_floor_add_one (β*u+1-r j)],
      by linarith only [Nat.lt_floor_add_one ((α-β)*u)]⟩

def cap (α X : ℝ) : ℕ := ⌊α*X+1⌋₊

theorem tile_indices (hb : 0 < β) (ha : β ≤ α)
    (hu : u ∈ Set.Ico (rise j α b h) (fall j α β X b h)) :
    b ≤ cap α X ∧ h ≤ cap α X := by
  obtain ⟨_,he,hf⟩ := (tile_iff j hb ha).mp hu
  have hp := hb.trans_le ha
  have hx : u < X := hu.2.trans_le (min_le_left _ _)
  have hpos := (rise_pos j hp b h).trans_le hu.1
  have htop := mul_le_mul_of_nonneg_left hx.le hp.le
  rw [← he,← hf,slow,rest,cap]
  exact ⟨Nat.floor_mono (by linarith only [htop,mul_le_mul_of_nonneg_right ha hpos.le,r_pos j]),
    Nat.floor_mono (by linarith only [htop,mul_pos hb hpos])⟩

end Goldbach.Cubic.Period.Arch.Carry
end
end FileArchDigit

section FileArchCarry
/-!
First carry and conjugate exclusion for CYCLOTOMIC §8. The modulus only
needs to separate this individual band from its next possible contact.
No upper bound on the rest of the test occurs in the hypotheses.
-/
noncomputable section
open Goldbach.Carry.Cyc (r N D mod_pos mod_gt_one rep_pos r_neg r_pos N_step N_first D_small)

namespace Goldbach.Cubic.Period.Arch.Carry

def rate (M : ℕ) (A : ℝ) := 1 / ((M:ℝ)*A)

structure Setup (M : ℕ) (A B X : ℝ) : Prop where
  large : 7 ≤ M
  pos : 0 < A
  ordered : A ≤ B
  short : B ≤ 2*A
  cut : B ≤ X

variable {M : ℕ} [Fact M.Prime] {A B X u : ℝ}

theorem rate_pos (M : ℕ) [Fact M.Prime] (ha : 0 < A) : 0 < rate M A :=
  one_div_pos.mpr (mul_pos (mod_pos M) ha)

theorem rate_anti (M : ℕ) [Fact M.Prime] (ha : 0 < A) (hab : A ≤ B) :
    rate M B ≤ rate M A :=
  one_div_le_one_div_of_le (mul_pos (mod_pos M) ha)
    (mul_le_mul_of_nonneg_left hab (mod_pos M).le)

theorem r_one (M : ℕ) [Fact M.Prime] : r (1 : (ZMod M)ˣ) = 1/(M:ℝ) := by
  have h : 1 < M := (Fact.out : M.Prime).one_lt
  unfold r
  rw [Units.val_one,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt h,Nat.cast_one]

theorem r_min (j : (ZMod M)ˣ) : r (1 : (ZMod M)ˣ) ≤ r j := by
  rw [r_one,r]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast (show 1 ≤ j.val.val from rep_pos j)) (mod_pos M).le

theorem rate_first (M : ℕ) [Fact M.Prime] (ha : 0 < A) :
    rate M A * A = r (1 : (ZMod M)ˣ) := by
  have h := mod_pos M
  rw [rate,r_one]
  field_simp

theorem rate_boundary (M : ℕ) [Fact M.Prime] (ha : 0 < A) :
    rate M A * (((M:ℝ)-1)*A) = r (-1 : (ZMod M)ˣ) := by
  have h := mod_pos M
  rw [rate,r_neg,r_one]
  field_simp
  <;> ring

omit [Fact M.Prime] in
theorem Setup.top_pos (h : Setup M A B X) : 0 < B := h.pos.trans_le h.ordered

omit [Fact M.Prime] in
theorem Setup.gap (h : Setup M A B X) : B < ((M:ℝ)-1)*A := by
  have hm : (7:ℝ) ≤ M := by exact_mod_cast h.large
  linarith only [h.short,h.pos,mul_le_mul_of_nonneg_right hm h.pos.le]

private theorem count_first (M : ℕ) [Fact M.Prime] (ha : 0 < A)
    (hu : u < ((M:ℝ)-1)*A) :
    N (r (1 : (ZMod M)ˣ)) (rate M A*u) = if A ≤ u then 1 else 0 := by
  have hp := rate_pos M ha
  by_cases e : A ≤ u
  · rw [ite_eq_left e]
    refine N_step ?_ ?_
    · exact (rate_first M ha).ge.trans (mul_le_mul_of_nonneg_left e hp.le)
    · have ht := (mul_lt_mul_of_pos_left hu hp).trans_eq (rate_boundary M ha)
      rw [r_neg] at ht
      linarith [r_pos (1 : (ZMod M)ˣ)]
  · rw [ite_eq_right e]
    exact N_first ((mul_lt_mul_of_pos_left (not_le.mp e) hp).trans_eq (rate_first M ha))

private theorem small_rest (h : Setup M A B X) (hu : u < ((M:ℝ)-1)*A) :
    (rate M A-rate M B)*u < 1 := by
  rcases le_total 0 u with hp | hp
  · have ht := (mul_lt_mul_of_pos_left hu (rate_pos M h.pos)).trans_eq (rate_boundary M h.pos)
    rw [r_neg] at ht
    linarith only [ht,r_pos (1 : (ZMod M)ˣ),mul_nonneg (rate_pos M h.top_pos).le hp]
  exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (rate_anti M h.pos h.ordered))
    hp).trans_lt zero_lt_one

/-- The exact untruncated first step, including both endpoints. -/
theorem first_digit (h : Setup M A B X) (hu : u < ((M:ℝ)-1)*A) :
    D (1 : (ZMod M)ˣ) (rate M A) (rate M B) u =
      if A ≤ u ∧ u < B then 1 else 0 := by
  have hu' := hu.trans_le (mul_le_mul_of_nonneg_left h.ordered
    (sub_nonneg.mpr (mod_gt_one M).le))
  rw [D,count_first M h.pos hu,count_first M h.top_pos hu',N_first (small_rest h hu)]
  by_cases e₁ : A ≤ u
  · by_cases e₂ : B ≤ u
    · simp [e₁,e₂,not_lt.mpr e₂]
    · simp [e₁,e₂,not_le.mp e₂]
  · have e₂ : ¬ B ≤ u := fun q => e₁ (h.ordered.trans q)
    simp [e₁,e₂]

theorem first_clipped (h : Setup M A B X) (hu : u < ((M:ℝ)-1)*A) :
    clipped (1 : (ZMod M)ˣ) (rate M A) (rate M B) X u =
      if A ≤ u ∧ u < B then 1 else 0 := by
  by_cases e : u < X
  · rw [clipped,ite_eq_left e,first_digit h hu]
  · have hn : ¬(A ≤ u ∧ u < B) := fun hh => e (hh.2.trans_le h.cut)
    rw [clipped,ite_eq_right e,ite_eq_right hn]

theorem conjugate_digit (h : Setup M A B X) (hu : u < ((M:ℝ)-1)*A) :
    D (-1 : (ZMod M)ˣ) (rate M A) (rate M B) u = 0 := by
  have hp := (rate_pos M h.top_pos).le
  have ha := rate_anti M h.pos h.ordered
  rcases le_total 0 u with hv|hv
  · exact D_small _ hp ha hv
      ((mul_lt_mul_of_pos_left hu (rate_pos M h.pos)).trans_eq (rate_boundary M h.pos))
  exact digit_nonpos _ hp ha hv

theorem conjugate_clipped (h : Setup M A B X) (hu : u < ((M:ℝ)-1)*A) :
    clipped (-1 : (ZMod M)ˣ) (rate M A) (rate M B) X u = 0 := by
  simp [clipped,conjugate_digit h hu]

theorem before (j : (ZMod M)ˣ) (h : Setup M A B X) (hu : u < A) :
    clipped j (rate M A) (rate M B) X u = 0 := by
  have hp := (rate_pos M h.top_pos).le
  have ha := rate_anti M h.pos h.ordered
  rw [clipped,ite_eq_left (hu.trans_le (h.ordered.trans h.cut))]
  rcases le_total 0 u with hv|hv
  · exact D_small _ hp ha hv (((mul_lt_mul_of_pos_left hu (rate_pos M h.pos)).trans_eq
      (rate_first M h.pos)).trans_le (r_min j))
  exact digit_nonpos _ hp ha hv

/-- On the whole band the two floor indices are zero. This identifies the
unique cell to remove when the first step is singled out. -/
theorem first_indices (h : Setup M A B X) (hl : A ≤ u) (hh : u < B) :
    clipped (1 : (ZMod M)ˣ) (rate M A) (rate M B) X u = 1 ∧
    slow (1 : (ZMod M)ˣ) (rate M B) u = 0 ∧ rest (rate M A) (rate M B) u = 0 := by
  have hu := hh.trans h.gap
  have e := (mul_lt_mul_of_pos_left hh (rate_pos M h.top_pos)).trans_eq (rate_first M h.top_pos)
  rw [first_clipped h hu,ite_eq_left (And.intro hl hh),slow,rest]
  exact ⟨rfl,Nat.floor_eq_zero.mpr (by linarith only [e]),Nat.floor_eq_zero.mpr (small_rest h hu)⟩

end Goldbach.Cubic.Period.Arch.Carry
end
end FileArchCarry

section FileArchPieces
/-!
Finite labelled realization of a carry. Filter the compact rectangle
of possible floor indices before forming the subtype of actual bands.
We may keep any subfamily, in particular all cells except one.
-/
noncomputable section
open Finset
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Carry
open Far (covers readBand profile Thin thin_of_disjoint)

structure Table (G : Type*) (M : ℕ) where
  j : G → (ZMod M)ˣ
  α : ℝ
  β : ℝ
  X : ℝ
  pos : 0 < β
  le : β ≤ α
  keepCell : G → ℕ → ℕ → Prop

namespace Table
variable {G : Type*} {M : ℕ} (T : Table G M)

variable [Fact M.Prime]

def left (q : G × ℕ × ℕ) := rise (T.j q.1) T.α q.2.1 q.2.2

def right (q : G × ℕ × ℕ) := fall (T.j q.1) T.α T.β T.X q.2.1 q.2.2

variable [Fintype G]

def pool : Finset (G × ℕ × ℕ) :=
  (univ ×ˢ (Iic (cap T.α T.X) ×ˢ Iic (cap T.α T.X))).filter
    (fun q => T.keepCell q.1 q.2.1 q.2.2 ∧ T.left q < T.right q)

abbrev Index := ↥T.pool

theorem info (i : T.Index) :
    T.keepCell i.val.1 i.val.2.1 i.val.2.2 ∧ T.left i.val < T.right i.val :=
  (mem_filter.mp i.property).2

def band (i : T.Index) : Band G :=
  ⟨i.val.1,1,T.left i.val,T.right i.val,
    rise_pos _ (T.pos.trans_le T.le) _ _,(T.info i).2.le⟩

theorem amp (i : T.Index) : (T.band i).amp = 1 := rfl

theorem span (i : T.Index) :
    (T.band i).lo < (T.band i).hi ∧ (T.band i).hi ≤ T.X :=
  ⟨(T.info i).2,min_le_left _ _⟩

variable {g : G} {u : ℝ}

theorem facts (i : T.Index) (hi : covers (T.band i) g u) :
    clipped (T.j g) T.α T.β T.X u = 1 ∧
    slow (T.j g) T.β u = i.val.2.1 ∧ rest T.α T.β u = i.val.2.2 := by
  have e : i.val.1 = g := hi.1
  subst g
  exact (tile_iff _ T.pos T.le).mp ⟨hi.2.1,hi.2.2⟩

theorem unique_cell {i k : T.Index} (hi : covers (T.band i) g u)
    (hk : covers (T.band k) g u) : i = k := by
  have e := (T.facts i hi).2
  have f := (T.facts k hk).2
  exact Subtype.ext (Prod.ext (hi.1.trans hk.1.symm)
    (Prod.ext (e.1.symm.trans f.1) (e.2.symm.trans f.2)))

theorem disjoint : DisjointTags T.band := by
  intro i k hne ht
  by_contra! h
  let u := max (T.band i).lo (T.band k).lo
  have hi : covers (T.band i) (T.band i).tag u :=
    ⟨rfl,le_max_left _ _,max_lt (T.span i).1 h.1⟩
  have hk : covers (T.band k) (T.band i).tag u :=
    ⟨ht.symm,le_max_right _ _,max_lt h.2 (T.span k).1⟩
  exact hne (T.unique_cell hi hk)

theorem thin : Thin T.band :=
  thin_of_disjoint (fun i => by rw [T.amp]; exact ⟨zero_le_one,le_rfl⟩) T.disjoint

theorem exists_cell (hd : clipped (T.j g) T.α T.β T.X u = 1)
    (hk : T.keepCell g (slow (T.j g) T.β u) (rest T.α T.β u)) :
    ∃ i : T.Index, covers (T.band i) g u := by
  let q := (g,slow (T.j g) T.β u,rest T.α T.β u)
  have hu : u ∈ Set.Ico (T.left q) (T.right q) :=
    (tile_iff (T.j g) T.pos T.le).mpr ⟨hd,rfl,rfl⟩
  have hb := tile_indices (T.j g) T.pos T.le (b := q.2.1) (h := q.2.2)
    (X := T.X) (u := u) hu
  have hm : q ∈ T.pool := by
    unfold pool
    rw [mem_filter,mem_product,mem_product,mem_Iic,mem_Iic]
    exact ⟨⟨mem_univ _,hb⟩,hk,hu.1.trans_lt hu.2⟩
  exact ⟨⟨q,hm⟩,rfl,hu.1,hu.2⟩

theorem live {i : T.Index} (hi : covers (T.band i) g u) :
    profile T.band g u = 1 := by
  unfold profile
  rw [sum_eq_single i]
  · rw [readBand,ite_eq_left hi,T.amp]
  · intro k _ hn
    exact ite_eq_right (fun hk => hn (T.unique_cell hk hi))
  · exact fun h => False.elim (h (mem_univ i))

theorem at_left (i : T.Index) :
    profile T.band (T.band i).tag (T.band i).lo = 1 :=
  T.live (i := i) ⟨rfl,le_rfl,(T.span i).1⟩

theorem profile_formula (g : G) (u : ℝ) :
    profile T.band g u =
      if T.keepCell g (slow (T.j g) T.β u) (rest T.α T.β u)
      then clipped (T.j g) T.α T.β T.X u else 0 := by
  by_cases he : ∃ i, covers (T.band i) g u
  · obtain ⟨i,hi⟩ := he
    obtain ⟨hd,hb,hh⟩ := T.facts i hi
    have htag : i.val.1 = g := hi.1
    have hk : T.keepCell g (slow (T.j g) T.β u) (rest T.α T.β u) := by
      rw [hb,hh,← htag]
      exact (T.info i).1
    rw [T.live hi,ite_eq_left hk,hd]
  · have hz : profile T.band g u = 0 :=
      sum_eq_zero (fun i _ => ite_eq_right (fun hi => he ⟨i,hi⟩))
    rw [hz]
    split
    · rename_i hk
      rcases binary (T.j g) T.pos.le T.le T.X u with e|e
      · exact e.symm
      · exact (he (T.exists_cell e hk)).elim
    · rfl

end Table
end Goldbach.Cubic.Period.Arch.Carry
end
end FileArchPieces

section FileArchSupport
/-!
Actual truncated carries in the archimedean comparison.
The full labelled family may have repeated cyclotomic residues. Only
one cell on one group label is removed. The two fibres used by Remote
are controlled by evaluating at included left endpoints, also when X=B.
-/
noncomputable section
open scoped Classical

namespace Goldbach.Cubic.Period.Arch.Carry
open Far (readBand covers profile node profile_node cutoff Beyond Remote Small read_nonneg)

structure Input (G : Type*) (M : ℕ) where
  S : Band G
  j : G → (ZMod M)ˣ
  X : ℝ
  setup : Setup M S.lo S.hi X
  unit : S.amp = 1
  principal : j S.tag = 1

namespace Input
variable {G : Type*} {M : ℕ} (P : Input G M)

variable [Fact M.Prime]

def digit (g : G) (u : ℝ) :=
  clipped (P.j g) (rate M P.S.lo) (rate M P.S.hi) P.X u

omit [Fact M.Prime] in
theorem small : Small (M:ℝ) P.S :=
  ⟨by exact_mod_cast P.setup.large,P.unit,P.setup.short⟩

def table : Table G M where
  j := P.j
  α := rate M P.S.lo
  β := rate M P.S.hi
  X := P.X
  pos := rate_pos M P.setup.top_pos
  le := rate_anti M P.S.pos P.S.ordered
  keepCell g b k := ¬(g = P.S.tag ∧ b = 0 ∧ k = 0)

theorem values (g : G) (u : ℝ) : P.digit g u = 0 ∨ P.digit g u = 1 :=
  binary (P.j g) P.table.pos.le P.table.le _ _

theorem below (g : G) {u : ℝ} (hu : u < P.S.lo) : P.digit g u = 0 :=
  before (P.j g) P.setup hu

theorem near {u : ℝ} (hu : u < cutoff (M:ℝ) P.S) :
    P.digit P.S.tag u = readBand P.S P.S.tag u := by
  rw [digit,P.principal,first_clipped P.setup hu]
  simp [readBand,covers,P.unit]

theorem opposite {g : G} (hg : P.j g = -1) {u : ℝ} (hu : u < cutoff (M:ℝ) P.S) :
    P.digit g u = 0 := by
  rw [digit,hg,conjugate_clipped P.setup hu]

theorem degenerate (he : P.S.lo = P.S.hi) (g : G) (u : ℝ) :
    P.digit g u = 0 := by
  rw [digit,he,flat]

private theorem first_end {u : ℝ}
    (hz : slow (P.j P.S.tag) (rate M P.S.hi) u = 0) : u < P.S.hi := by
  rw [P.principal,slow,Nat.floor_eq_zero] at hz
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left hn (rate_pos M P.setup.top_pos).le
  rw [rate_first M P.setup.top_pos] at hh
  linarith only [hh,hz]

variable [Fintype G]

/-- The residual support uses the same tag, not the residue, as the deletion key. -/
theorem decompose (g : G) (u : ℝ) :
    P.digit g u = readBand P.S g u + profile P.table.band g u := by
  rw [P.table.profile_formula]
  split
  · rename_i hn
    change ¬(g = P.S.tag ∧ slow (P.j g) (rate M P.S.hi) u = 0 ∧
      rest (rate M P.S.lo) (rate M P.S.hi) u = 0) at hn
    have hmiss : ¬covers P.S g u := by
      rintro ⟨ht,hl,hh⟩
      subst g
      have hf := first_indices P.setup hl hh
      exact hn ⟨rfl,by rw [P.principal]; exact hf.2.1,hf.2.2⟩
    rw [readBand,ite_eq_right hmiss]
    exact (zero_add _).symm
  · rename_i hn
    change ¬¬(g = P.S.tag ∧ slow (P.j g) (rate M P.S.hi) u = 0 ∧
      rest (rate M P.S.lo) (rate M P.S.hi) u = 0) at hn
    obtain ⟨ht,hz,_⟩ := not_not.mp hn
    subst g
    rw [add_zero]
    exact P.near ((P.first_end hz).trans P.setup.gap)

theorem read_le (g : G) (u : ℝ) : readBand P.S g u ≤ P.digit g u := by
  rw [P.decompose]
  exact le_add_of_nonneg_right (P.table.thin.bounds g u).1

theorem node_profile (b a : ℝ) (g : G) (u : ℝ) :
    profile (node P.S P.table.band b a) g u =
      (b-a) * readBand P.S g u + a * P.digit g u := by
  rw [profile_node,P.decompose]
  ring

theorem full (g : G) (u : ℝ) :
    profile (node P.S P.table.band 1 1) g u = P.digit g u := by
  rw [profile_node,one_mul,one_mul,← P.decompose]

theorem at_left (i : P.table.Index) :
    P.digit (P.table.band i).tag (P.table.band i).lo = 1 := by
  rw [P.decompose,P.table.at_left]
  have h := P.values (P.table.band i).tag (P.table.band i).lo
  rw [P.decompose,P.table.at_left] at h
  exact h.resolve_left (ne_of_gt (add_pos_of_nonneg_of_pos
    (read_nonneg (zero_le_one.trans_eq P.unit.symm) _ _) zero_lt_one))

theorem range (i : P.table.Index) :
    P.S.lo ≤ (P.table.band i).lo ∧ (P.table.band i).hi ≤ P.X := by
  refine ⟨?_,(P.table.span i).2⟩
  by_contra! hn
  exact zero_ne_one ((P.below _ hn).symm.trans (P.at_left i))

theorem empty (he : P.S.lo = P.S.hi) : IsEmpty P.table.Index := by
  refine ⟨fun i => ?_⟩
  have h := P.at_left i
  rw [P.degenerate he] at h
  exact zero_ne_one h

theorem same_start (i : P.table.Index) (ht : (P.table.band i).tag = P.S.tag) :
    cutoff (M:ℝ) P.S ≤ (P.table.band i).lo := by
  by_contra! hn
  have h := P.decompose P.S.tag (P.table.band i).lo
  have eq := P.table.at_left i
  rw [ht] at eq
  rw [P.near hn,eq] at h
  linarith only [h]

theorem opposite_start (i : P.table.Index) (ht : P.j (P.table.band i).tag = -1) :
    cutoff (M:ℝ) P.S ≤ (P.table.band i).lo := by
  by_contra! hn
  exact zero_ne_one ((P.opposite ht hn).symm.trans (P.at_left i))

theorem same : Beyond (M:ℝ) P.S P.table.band P.S.tag :=
  fun i ht _ _ => P.same_start i ht

theorem remote [Group G] {τ : Type*} (c : τ → G)
    (hc : ∀ i, P.j (c i * P.S.tag) = -1) :
    Remote c (M:ℝ) P.S P.table.band := by
  refine ⟨P.small,P.table.thin,P.same,?_⟩
  intro k i ht _ _
  exact P.opposite_start i (by rw [ht,hc])

end Input
end Goldbach.Cubic.Period.Arch.Carry
end
end FileArchSupport

section FileArchLadder
/-!
Truncated counting functions and their true endpoint measures. The finite
list includes a jump at X when a threshold equals X. Such an entry has
identical endpoints and cancels exactly against its own cutoff.
-/
noncomputable section
open Finset
open scoped Classical
open Goldbach.Carry.Cyc (r D N r_neg)

namespace Goldbach.Cubic.Period.Arch.Density
open Far (profile)
open Goldbach.Cubic.Period.Arch.Carry (clipped)

def stops (a ℓ X : ℝ) := ⌊ℓ*X+1-a⌋₊

def ladder (a ℓ X : ℝ) (f : ℝ → ℝ) :=
  ∑ k ∈ range (stops a ℓ X), (f (((k:ℝ)+a)/ℓ) - f X)

def ascending (a ℓ X : ℝ) (f : ℝ → ℝ) :=
  ∑ k ∈ range (stops a ℓ X), f (((k:ℝ)+a)/ℓ)

theorem finite_ladder (a ℓ X : ℝ) : FiniteJump (ladder a ℓ X) :=
  FiniteJump.sum (range (stops a ℓ X)) (F := fun k f => f (((k:ℝ)+a)/ℓ) - f X)
    (fun _ => (FiniteJump.point _).sub (FiniteJump.point X))

theorem ladder_eq (a ℓ X : ℝ) (f : ℝ → ℝ) :
    ladder a ℓ X f = ascending a ℓ X f - N a (ℓ*X) * f X := by
  rw [ladder,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  rfl

theorem stop_iff (a : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (x : ℝ) (k : ℕ) :
    ((k:ℝ)+a)/ℓ ≤ x ↔ k < stops a ℓ x := by
  rw [div_le_iff₀ hl,stops,← Nat.succ_le_iff,Nat.le_floor_iff' (Nat.succ_ne_zero k),
    Nat.cast_succ]
  constructor <;> intro h <;> linarith only [h]

theorem ladder_ray (a : ℝ) {ℓ : ℝ} (hl : 0 < ℓ) (X u : ℝ) :
    ladder a ℓ X (ray u) = if u < X then N a (ℓ*u) else 0 := by
  unfold ladder
  by_cases h : u < X
  · have hn : stops a ℓ u ≤ stops a ℓ X := by
      unfold stops
      exact Nat.floor_mono (by linarith only [mul_le_mul_of_nonneg_left h.le hl.le])
    have e : (range (stops a ℓ X)).filter (fun k : ℕ => ((k:ℝ)+a)/ℓ ≤ u) =
        range (stops a ℓ u) := by
      ext k
      rw [mem_filter,mem_range,mem_range,stop_iff a hl]
      exact ⟨And.right,fun hk => ⟨hk.trans_le hn,hk⟩⟩
    simp only [ite_eq_left h,ray,ite_eq_right h.not_ge,sub_zero]
    rw [← sum_filter,e,sum_const,card_range,nsmul_eq_mul,mul_one]
    rfl
  · rw [ite_eq_right h]
    refine sum_eq_zero fun k hk => ?_
    have he := ((stop_iff a hl X k).mpr (mem_range.mp hk)).trans (not_lt.mp h)
    rw [ray,ray,ite_eq_left he,ite_eq_left (not_lt.mp h),sub_self]

theorem integer_ray {ℓ : ℝ} (hl : 0 ≤ ℓ) (X u : ℝ) :
    ladder 1 ℓ X (ray u) = if u < X then N 1 (ℓ*u) else 0 := by
  rcases hl.eq_or_lt with h|h
  · subst ℓ
    simp [ladder,stops,N]
  exact ladder_ray 1 h X u

def triple (a α β X : ℝ) (f : ℝ → ℝ) :=
  ladder a α X f - ladder a β X f - ladder 1 (α-β) X f

theorem finite_triple (a α β X : ℝ) : FiniteJump (triple a α β X) :=
  ((finite_ladder a α X).sub (finite_ladder a β X)).sub (finite_ladder 1 (α-β) X)

variable {M : ℕ} [Fact M.Prime] {α β : ℝ}

theorem triple_ray (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β ≤ α) (X u : ℝ) :
    triple (r j) α β X (ray u) = clipped j α β X u := by
  rw [triple,ladder_ray _ (hb.trans_le ha),ladder_ray _ hb,integer_ray (sub_nonneg.mpr ha),
    clipped,D]
  split <;> simp

theorem triple_eq (j : (ZMod M)ˣ) (α β X : ℝ) (f : ℝ → ℝ) :
    triple (r j) α β X f =
      ascending (r j) α X f - ascending (r j) β X f - ascending 1 (α-β) X f -
        D j α β X * f X := by
  simp only [triple,ladder_eq,D]
  ring

variable {G ι : Type*} [Fintype ι]

theorem response_carry {X : ℝ} {j : (ZMod M)ˣ} (hb : 0 < β) (ha : β ≤ α)
    {v : ι → Band G} {g : G} (h : ∀ u, profile v g u = clipped j α β X u)
    (f : ℝ → ℝ) :
    response v g f = triple (r j) α β X f := by
  refine (finite_response v g).agree (finite_triple _ _ _ _) (fun u => ?_) f
  rw [response_ray,h,triple_ray j hb ha]

/-- Complete two-label endpoint density, in the reciprocal coordinate s. -/
def truncated (Γ a α β X s : ℝ) :=
  triple a α β X (selfTest Γ s) + triple (1-a) α β X (otherTest s)

theorem kernel_carry [Group G] {X : ℝ} {j : (ZMod M)ˣ} (hb : 0 < β) (ha : β ≤ α)
    {v : ι → Band G} {c g : G} (hc : c*c = 1) (hne : c*g ≠ g)
    (h : ∀ u, profile v g u = clipped j α β X u)
    (h' : ∀ u, profile v (c*g) u = clipped (-j) α β X u) (Γ s : ℝ) :
    kernel c Γ v g s = truncated Γ (r j) α β X s := by
  rw [kernel_response c hc Γ v g hne,response_carry hb ha h,response_carry hb ha h',r_neg]
  rfl

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchLadder

section FileArchTruncated
/-!
Actual density of D_X in CYCLOTOMIC §3. Each side of a pair has
floor(ℓX) terms plus at most one extra term. There are two separately
signed cutoff contributions, evaluated at the two actual residues.
-/
noncomputable section
open Finset
open scoped Classical
open Goldbach.Carry.Cyc (r D r_neg r_pos r_lt mod_pos N_rho rho)

namespace Goldbach.Cubic.Period.Arch.Density

variable {a w : ℝ}

theorem stops_bounds (ha : 0 < a) (ha' : a ≤ 1) (ℓ X : ℝ) :
    ⌊ℓ*X⌋₊ ≤ stops a ℓ X ∧ stops a ℓ X ≤ ⌊ℓ*X⌋₊ + 1 := by
  unfold stops
  constructor
  · exact Nat.floor_mono (by linarith only [ha'])
  rw [← Nat.lt_succ_iff,Nat.floor_lt' (Nat.succ_ne_zero _),Nat.cast_succ,Nat.cast_add,
    Nat.cast_one]
  linarith only [Nat.lt_floor_add_one (ℓ*X),ha]

def fringe (a ℓ X : ℝ) (f : ℝ → ℝ) :=
  if ⌊ℓ*X⌋₊ < stops a ℓ X then f (((⌊ℓ*X⌋₊:ℝ)+a)/ℓ) else 0

theorem ascending_eq (ha : 0 < a) (ha' : a ≤ 1) (ℓ X : ℝ) (f : ℝ → ℝ) :
    ascending a ℓ X f =
      (∑ k ∈ range ⌊ℓ*X⌋₊, f (((k:ℝ)+a)/ℓ)) + fringe a ℓ X f := by
  obtain ⟨h₁,h₂⟩ := stops_bounds ha ha' ℓ X
  unfold ascending fringe
  split
  · rw [show stops a ℓ X = ⌊ℓ*X⌋₊+1 by omega,sum_range_succ]
  · rw [show stops a ℓ X = ⌊ℓ*X⌋₊ by omega,add_zero]

def pairedRise (Γ a w ℓ X s : ℝ) :=
  ascending a ℓ X (selfTest Γ s) + ascending w ℓ X (otherTest s)

theorem pairedRise_eq (Γ : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (hw : 0 < w) (hw' : w ≤ 1) (ℓ X u : ℝ) :
    pairedRise Γ a w ℓ X (1/u) =
      columns Γ ℓ u a w ⌊ℓ*X⌋₊ +
      fringe a ℓ X (selfTest Γ (1/u)) + fringe w ℓ X (otherTest (1/u)) := by
  rw [pairedRise,ascending_eq ha ha',ascending_eq hw hw',columns,sum_add_distrib]
  simp only [selfTest,otherTest,one_div,inv_div]
  ring

variable {M : ℕ} [Fact M.Prime]

theorem cutoff_terms (j : (ZMod M)ˣ) (Γ α β X s : ℝ) :
    truncated Γ (r j) α β X s =
      pairedRise Γ (r j) (1-r j) α X s - pairedRise Γ (r j) (1-r j) β X s -
      pairedRise Γ 1 1 (α-β) X s -
      D j α β X * selfTest Γ s X - D (-j) α β X * otherTest s X := by
  have e := triple_eq (-j) α β X (otherTest s)
  rw [r_neg] at e
  rw [truncated,triple_eq j,e]
  unfold pairedRise
  ring

theorem paired_shifted (Γ : ℝ) (j : (ZMod M)ˣ) (ℓ X u : ℝ) :
    pairedRise Γ (r j) (1-r j) ℓ X (1/u) =
      columns Γ ℓ u (r j) (1-r j) ⌊ℓ*X⌋₊ +
      fringe (r j) ℓ X (selfTest Γ (1/u)) + fringe (1-r j) ℓ X (otherTest (1/u)) :=
  pairedRise_eq Γ (r_pos j) (r_lt j).le (sub_pos.mpr (r_lt j))
    (sub_le_self _ (r_pos j).le) ℓ X u

omit [Fact M.Prime] in
theorem paired_integer (Γ ℓ X u : ℝ) :
    pairedRise Γ 1 1 ℓ X (1/u) = columns Γ ℓ u 1 1 ⌊ℓ*X⌋₊ := by
  have hz : stops 1 ℓ X = ⌊ℓ*X⌋₊ := by simp [stops]
  rw [pairedRise_eq Γ zero_lt_one le_rfl zero_lt_one le_rfl]
  simp [fringe,hz]

private theorem coordinate {ℓ u : ℝ} (ha : a ≤ 1) (hl : 0 < ℓ) (hu : 0 < u) :
    ℓ*u = (stops a ℓ u:ℝ)-1+a+Int.fract (ℓ*u-a) := by
  have h := N_rho ha (mul_pos hl hu).le
  change (stops a ℓ u:ℝ) = _ at h
  unfold rho at h
  linarith only [h]

theorem shifted_actual (Γ : ℝ) (j : (ZMod M)ˣ) {ℓ X u : ℝ}
    (hl : 0 < ℓ) (hu : 0 < u) (hx : ℓ*u+1 ≤ ℓ*X)
    (hv : 0 < Int.fract (ℓ*u-r j)) :
    let n := stops (r j) ℓ u
    let H := ⌊ℓ*X⌋₊
    let v := Int.fract (ℓ*u-r j)
    pairedRise Γ (r j) (1-r j) ℓ X (1/u) =
      -(Γ*(n:ℝ)) + logs n (r j) + (logs H (1-r j) - logs H (r j))/2 +
      (logs (H-n) (1-v) - logs (H+n) v)/2 +
      fringe (r j) ℓ X (selfTest Γ (1/u)) + fringe (1-r j) ℓ X (otherTest (1/u)) := by
  have hn : stops (r j) ℓ u ≤ ⌊ℓ*X⌋₊ := Nat.floor_mono
    ((sub_le_self _ (r_pos j).le).trans hx)
  dsimp only
  rw [paired_shifted,shifted Γ hl hu (r_pos j) (r_lt j) hv (Int.fract_lt_one _)
    (coordinate (r_lt j).le hl hu) hn]

theorem integer_actual (Γ : ℝ) {ℓ X u : ℝ}
    (hl : 0 < ℓ) (hu : 0 < u) (hx : ℓ*u+1 ≤ ℓ*X) (hv : 0 < Int.fract (ℓ*u)) :
    let n := ⌊ℓ*u⌋₊
    let H := ⌊ℓ*X⌋₊
    let v := Int.fract (ℓ*u)
    pairedRise Γ 1 1 ℓ X (1/u) =
      -(Γ*(n:ℝ)) + Real.log (n.factorial:ℝ) +
      (logs (H-n) (1-v) - logs (H+n) v)/2 +
      (Real.log (ℓ*u) - Real.log ((H:ℝ)+ℓ*u))/2 := by
  have hn : ⌊ℓ*u⌋₊ ≤ ⌊ℓ*X⌋₊ := Nat.floor_mono (by linarith only [hx])
  have he := coordinate (a := 1) le_rfl hl hu
  rw [Int.fract_sub_one,sub_add_cancel,stops,add_sub_cancel_right] at he
  dsimp only
  rw [paired_integer,unshifted Γ hl hu hv (Int.fract_lt_one _) he hn]

end Goldbach.Cubic.Period.Arch.Density

namespace Goldbach.Cubic.Period.Arch.Carry.Input
open Density Far intervalIntegral

variable {G τ ι : Type*} {M : ℕ} [Fact M.Prime] [Group G] (P : Input G M)

theorem free {c : G} (hneg : P.j (c*P.S.tag) = -1) (g : G) : c*g ≠ g := by
  intro he
  have hc : c = 1 := mul_right_cancel (he.trans (one_mul g).symm)
  rw [hc,one_mul,P.principal] at hneg
  have e := congrArg r hneg
  rw [r_neg,r_one] at e
  have hp := mod_pos M
  have hm : (7:ℝ) ≤ M := by exact_mod_cast P.setup.large
  field_simp at e
  linarith only [e,hm]

variable [Fintype G]

def bands := node P.S P.table.band 1 1

theorem kernel_exact {c : G} (hc : c*c = 1) (hneg : P.j (c*P.S.tag) = -1)
    (g : G) (hopp : P.j (c*g) = -P.j g) (Γ s : ℝ) :
    Density.kernel c Γ P.bands g s =
      truncated Γ (r (P.j g)) (rate M P.S.lo) (rate M P.S.hi) P.X s := by
  unfold bands
  refine kernel_carry (j := P.j g) (X := P.X) (rate_pos M P.setup.top_pos) (rate_anti M P.S.pos P.S.ordered)
    hc (P.free hneg g) (P.full g) ?_ Γ s
  intro u
  rw [P.full,digit,hopp]

variable [Fintype τ] [Nonempty τ] (c : τ → G) (hc : ∀ i, c i * c i = 1)

include hc in
theorem density_exact (hneg : ∀ i, P.j (c i*P.S.tag) = -1)
    (g : G) (hopp : ∀ i, P.j (c i*g) = -P.j g) (x : ℝ) :
    density c P.bands g x =
      truncated gamma0 (r (P.j g)) (rate M P.S.lo) (rate M P.S.hi) P.X (1/x) := by
  have h (i : τ) := P.kernel_exact (hc i) (hneg i) g (hopp i) gamma0 (1/x)
  have hp : 0 < (Fintype.card τ:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold density average
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul]
  field_simp

include hc in
/-- At the principal label the two given label conditions suffice. -/
theorem density_principal (hneg : ∀ i, P.j (c i*P.S.tag) = -1) (x : ℝ) :
    density c P.bands P.S.tag x =
      truncated gamma0 (1/(M:ℝ)) (rate M P.S.lo) (rate M P.S.hi) P.X (1/x) := by
  have e (i : τ) : P.j (c i*P.S.tag) = -P.j P.S.tag := by rw [P.principal,hneg]
  rw [P.density_exact c hc hneg _ e,P.principal,r_one]

include hc in
theorem integrable_exact (hopp : ∀ i g, P.j (c i*g) = -P.j g) (w : Band G) :
    IntervalIntegrable (fun x =>
      truncated gamma0 (r (P.j w.tag)) (rate M P.S.lo) (rate M P.S.hi) P.X (1/x) / x^2)
      MeasureTheory.volume w.lo w.hi := by
  have hneg (i : τ) : P.j (c i*P.S.tag) = -1 := by rw [hopp,P.principal]
  have e := P.density_exact c hc hneg w.tag (fun i => hopp i w.tag)
  have h := (invert_band c hc P.bands w).1
  simp_rw [e] at h
  exact h

/-- The exact finite-cutoff archimedean integral. The test family can be
the same carry, a single band, or any finite signed family. -/
theorem integral_exact [Fintype ι] (hopp : ∀ i g, P.j (c i*g) = -P.j g)
    (w : ι → Band G) :
    archGamma c hc (Sum.elim w P.bands) - archGamma c hc w - archGamma c hc P.bands =
      ∑ i, (w i).amp * ∫ x in (w i).lo..(w i).hi,
        truncated gamma0 (r (P.j (w i).tag)) (rate M P.S.lo) (rate M P.S.hi) P.X (1/x) / x^2 := by
  have hneg (i : τ) : P.j (c i*P.S.tag) = -1 := by rw [hopp,P.principal]
  have e (g : G) := P.density_exact c hc hneg g (fun i => hopp i g)
  rw [polarization c hc,eval]
  simp_rw [e]

theorem integral_self (hopp : ∀ i g, P.j (c i*g) = -P.j g) :
    2 * archGamma c hc P.bands =
      ∑ i, (P.bands i).amp * ∫ x in (P.bands i).lo..(P.bands i).hi,
        truncated gamma0 (r (P.j (P.bands i).tag)) (rate M P.S.lo)
          (rate M P.S.hi) P.X (1/x) / x^2 := by
  rw [← P.integral_exact c hc hopp P.bands,polarization c hc,twice c hc]

end Goldbach.Cubic.Period.Arch.Carry.Input
end
end FileArchTruncated

section FileArchFringe
/-!
A uniform finite estimate for the two cutoff jumps and the possible
additional terms in the shifted columns of CYCLOTOMIC §3. There is
no condition on the small difference α-β other than nonnegativity.
-/
noncomputable section
open Goldbach.Carry.Cyc (r D r_pos r_lt D_values)

namespace Goldbach.Cubic.Period.Arch.Density

variable {u X t ℓ a α β : ℝ}

private theorem logs_small {z : ℝ} (hz : 0 ≤ z) (hh : z ≤ 1/2) :
    (-2*z ≤ Real.log (1-z) ∧ Real.log (1-z) ≤ 0) ∧
    (0 ≤ Real.log (1+z) ∧ Real.log (1+z) ≤ z) := by
  have hp : 0 < 1-z := by linarith
  have e : (1-z)⁻¹ ≤ 1+2*z := by
    rw [← one_div,div_le_iff₀ hp]
    nlinarith only [mul_nonneg hz (sub_nonneg.mpr hh)]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [Real.one_sub_inv_le_log_of_pos hp,e]
  · linarith only [Real.log_le_sub_one_of_pos hp,hz]
  · exact Real.log_nonneg (by linarith)
  · linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+z by positivity)]

theorem test_bounds (Γ : ℝ) (hu : 0 < u) (hx : 4*u ≤ X) (ht : X/2 ≤ t) :
    (-(2*(u/X)) ≤ selfTest Γ (1/u) t ∧ selfTest Γ (1/u) t ≤ 0) ∧
    (-(u/X) ≤ otherTest (1/u) t ∧ otherTest (1/u) t ≤ 0) := by
  have hp : 0 < X := by linarith
  have hu' : u < t := by linarith
  have ht' := hu.trans hu'
  have h₁ : u/t ≤ 1/2 := (div_le_iff₀ ht').mpr (by linarith)
  have h₂ : u/t ≤ 2*(u/X) := by
    rw [← mul_div_assoc,div_le_div_iff₀ ht' hp]
    linarith only [mul_le_mul_of_nonneg_left ht hu.le]
  have eq : (1/t)/(1/u) = u/t := by field_simp
  have hself := self_right Γ (one_div_pos.mpr hu) (one_div_lt_one_div_of_lt hu hu')
  have hother := other_eq (one_div_pos.mpr hu) (one_div_pos.mpr ht').le
  rw [eq,Real.log_abs] at hself
  rw [eq] at hother
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := logs_small (div_nonneg hu.le ht'.le) h₁
  unfold selfTest otherTest
  rw [hself,hother]
  constructor <;> constructor <;> linarith only [ha,hb,hc,hd,h₂]

theorem fringe_location (ha : 0 ≤ a) (hl : 0 < ℓ) (hx : 2 ≤ ℓ*X) :
    X/2 ≤ ((⌊ℓ*X⌋₊:ℝ)+a)/ℓ := by
  rw [le_div_iff₀ hl]
  linarith only [hx,ha,Nat.lt_floor_add_one (ℓ*X)]

variable {M : ℕ} [Fact M.Prime]

theorem rise_error (Γ : ℝ) (j : (ZMod M)ˣ) (hu : 0 < u) (hx : 4*u ≤ X)
    (hl : 0 < ℓ) (hℓ : 2 ≤ ℓ*X) :
    let d := pairedRise Γ (r j) (1-r j) ℓ X (1/u) - columns Γ ℓ u (r j) (1-r j) ⌊ℓ*X⌋₊;
    (-(3*(u/X)) ≤ d ∧ d ≤ 0) := by
  have hp : 0 ≤ u/X := div_nonneg hu.le (by linarith)
  have h₁ := (test_bounds Γ hu hx (fringe_location (r_pos j).le hl hℓ)).1
  have h₂ := (test_bounds Γ hu hx (fringe_location (sub_nonneg.mpr (r_lt j).le) hl hℓ)).2
  have hself : -(2*(u/X)) ≤ fringe (r j) ℓ X (selfTest Γ (1/u)) ∧
      fringe (r j) ℓ X (selfTest Γ (1/u)) ≤ 0 := by
    unfold fringe
    split
    · exact h₁
    · exact ⟨neg_nonpos.mpr (by positivity),le_rfl⟩
  have hother : -(u/X) ≤ fringe (1-r j) ℓ X (otherTest (1/u)) ∧
      fringe (1-r j) ℓ X (otherTest (1/u)) ≤ 0 := by
    unfold fringe
    split
    · exact h₂
    · exact ⟨neg_nonpos.mpr hp,le_rfl⟩
  dsimp only
  rw [paired_shifted]
  constructor <;> linarith only [hself.1,hself.2,hother.1,hother.2]

def balanced (Γ a α β X u : ℝ) :=
  columns Γ α u a (1-a) ⌊α*X⌋₊ - columns Γ β u a (1-a) ⌊β*X⌋₊ -
    columns Γ (α-β) u 1 1 ⌊(α-β)*X⌋₊

/-- Uniform pointwise comparison with the three equal-length column pairs.
The test point may itself be an earlier jump. -/
theorem finite_error (Γ : ℝ) (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β ≤ α)
    (hu : 0 < u) (hx : 4*u ≤ X) (hβ : 2 ≤ β*X) :
    |truncated Γ (r j) α β X (1/u) - balanced Γ (r j) α β X u| ≤ 6*(u/X) := by
  have hp : 0 < X := by linarith
  have hn : 0 ≤ u/X := div_nonneg hu.le hp.le
  have hα := hβ.trans (mul_le_mul_of_nonneg_right ha hp.le)
  obtain ⟨ha₁,ha₂⟩ := rise_error Γ j hu hx (hb.trans_le ha) hα
  obtain ⟨hb₁,hb₂⟩ := rise_error Γ j hu hx hb hβ
  obtain ⟨hs,ho⟩ := test_bounds Γ hu hx (show X/2 ≤ X by linarith)
  have mul_bound (k : (ZMod M)ˣ) {b y : ℝ} (h : -b ≤ y ∧ y ≤ 0) :
      -b ≤ D k α β X * y ∧ D k α β X * y ≤ 0 := by
    rcases D_values k hb.le ha hp.le with e|e
    · rw [e,zero_mul]
      exact ⟨h.1.trans h.2,le_rfl⟩
    rwa [e,one_mul]
  obtain ⟨hs₁,hs₂⟩ := mul_bound j hs
  obtain ⟨ho₁,ho₂⟩ := mul_bound (-j) ho
  rw [cutoff_terms,paired_integer,balanced,abs_le]
  constructor <;> linarith only [ha₁,ha₂,hb₁,hb₂,hs₁,hs₂,ho₁,ho₂,hn]

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchFringe

section FileArchLimit
/-!
CYCLOTOMIC §3, formulas (3)–(5). The finite cutoff density is the
two-label kernel already used by Input.integral_exact. In particular,
the two jumps at X have their own coefficients D_j(X) and D_{-j}(X).
-/
noncomputable section
open Real (log)
open Filter Set
open scoped Topology
open Goldbach.Carry.Cyc (r N D G r_pos r_lt N_one N_rho rho)

namespace Goldbach.Cubic.Period.Arch.Density

variable {M : ℕ} [Fact M.Prime] {ℓ u α β : ℝ}

def scaleCost (α β : ℝ) := α*log α - β*log β - (α-β)*log (α-β)

def phases (j : (ZMod M)ˣ) (α β u : ℝ) (f : ℝ → ℝ) :=
  f (Int.fract (α*u-r j)) - f (Int.fract (β*u-r j)) - f (Int.fract ((α-β)*u))

/-- Right side of (5), with the same arithmetic counts as CYFinite.archForm. -/
def archForm (f : ℝ → ℝ) (j : (ZMod M)ˣ) (α β u : ℝ) :=
  -gamma0 * D j α β u - u*scaleCost α β + G (r j) (α*u) - G (r j) (β*u) -
    log (Nat.factorial ⌊(α-β)*u⌋₊) - (1/2)*log ((α-β)*u) + phases j α β u f

def actual (j : (ZMod M)ˣ) (α β X u : ℝ) :=
  truncated gamma0 (r j) α β X (1/u)

def Regular (j : (ZMod M)ˣ) (α β u : ℝ) : Prop :=
  0 < Int.fract (α*u-r j) ∧ 0 < Int.fract (β*u-r j) ∧ 0 < Int.fract ((α-β)*u)

private theorem parts {a : ℝ} (ha : a ≤ 1) (hl : 0 < ℓ) (hu : 0 < u) :
    ℓ*u = (stops a ℓ u:ℝ)-1+a+Int.fract (ℓ*u-a) := by
  have h := N_rho ha (mul_pos hl hu).le
  change (stops a ℓ u:ℝ) = _ at h
  unfold rho at h
  linarith only [h]

theorem shifted_column (Γ : ℝ) (j : (ZMod M)ˣ) (hl : 0 < ℓ) (hu : 0 < u)
    (hv : 0 < Int.fract (ℓ*u-r j)) :
    Tendsto (fun X : ℝ =>
      columns Γ ℓ u (r j) (1-r j) ⌊ℓ*X⌋₊ + ℓ*u*log X) atTop
      (𝓝 (-(Γ*N (r j) (ℓ*u)) + G (r j) (ℓ*u) + F (r j) + F (Int.fract (ℓ*u-r j)) -
        ℓ*u*log ℓ)) :=
  floor_scale (f := columns Γ ℓ u (r j) (1-r j)) (a := ℓ*u) hl
    (shifted_limit Γ hl hu (r_pos j) (r_lt j) hv (Int.fract_lt_one _)
      (parts (r_lt j).le hl hu))

theorem integer_column (Γ : ℝ) (hl : 0 < ℓ) (hu : 0 < u) (hv : 0 < Int.fract (ℓ*u)) :
    Tendsto (fun X : ℝ => columns Γ ℓ u 1 1 ⌊ℓ*X⌋₊ + ℓ*u*log X) atTop
      (𝓝 (-(Γ*N 1 (ℓ*u)) + log (Nat.factorial ⌊ℓ*u⌋₊) +
        log (ℓ*u)/2 + F (Int.fract (ℓ*u)) - ℓ*u*log ℓ)) := by
  have h := parts (a := 1) le_rfl hl hu
  rw [Int.fract_sub_one,sub_add_cancel,stops,add_sub_cancel_right] at h
  rw [N_one]
  exact floor_scale (f := columns Γ ℓ u 1 1) (a := ℓ*u) hl
    (unshifted_limit Γ hl hu hv (Int.fract_lt_one _) h)

private theorem small_difference {f g : ℝ → ℝ} {C d : ℝ}
    (h : ∀ᶠ X in atTop, |f X - g X| ≤ C*(u/X))
    (hg : Tendsto g atTop (𝓝 d)) : Tendsto f atTop (𝓝 d) := by
  have hz : Tendsto (fun X : ℝ => C*(u/X)) atTop (𝓝 0) := by
    have hi : Tendsto (fun X : ℝ => X) atTop atTop := tendsto_id
    simpa only [mul_zero] using ((tendsto_const_nhds (x := u)).div_atTop hi).const_mul C
  have he : Tendsto (fun X => f X - g X) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h,hz.eventually (gt_mem_nhds hε)] with X hX hεX
    rw [Real.dist_eq,sub_zero]
    exact hX.trans_lt hεX
  simpa only [sub_add_cancel,zero_add] using he.add hg

/-- The actual two ascending columns before the cutoff jumps, formula (3). -/
theorem shifted_rise_limit (Γ : ℝ) (j : (ZMod M)ˣ) (hl : 0 < ℓ) (hu : 0 < u)
    (hv : 0 < Int.fract (ℓ*u-r j)) :
    Tendsto (fun X : ℝ =>
      pairedRise Γ (r j) (1-r j) ℓ X (1/u) + ℓ*u*log (ℓ*X)) atTop
      (𝓝 (-(Γ*N (r j) (ℓ*u)) + G (r j) (ℓ*u) + F (r j) + F (Int.fract (ℓ*u-r j)))) := by
  have h := (shifted_column Γ j hl hu hv).add_const (ℓ*u*log ℓ)
  rw [sub_add_cancel] at h
  refine small_difference (u := u) (C := 3) ?_ h
  have hex : Tendsto (fun X : ℝ => ℓ*X) atTop atTop := tendsto_id.const_mul_atTop hl
  filter_upwards [eventually_ge_atTop (4*u),hex.eventually (eventually_ge_atTop 2)]
    with X hx ht
  obtain ⟨h₁,h₂⟩ := rise_error Γ j hu hx hl ht
  have hX : 0 < X := by linarith
  rw [Real.log_mul hl.ne' hX.ne',abs_le]
  constructor <;> linarith only [h₁,h₂,div_nonneg hu.le hX.le]

/-- The integer pair before its cutoff jumps, formula (4). -/
theorem integer_rise_limit (Γ : ℝ) (hl : 0 < ℓ) (hu : 0 < u) (hv : 0 < Int.fract (ℓ*u)) :
    Tendsto (fun X : ℝ => pairedRise Γ 1 1 ℓ X (1/u) + ℓ*u*log (ℓ*X)) atTop
      (𝓝 (-(Γ*N 1 (ℓ*u)) + log (Nat.factorial ⌊ℓ*u⌋₊) +
        log (ℓ*u)/2 + F (Int.fract (ℓ*u)))) := by
  have h := (integer_column Γ hl hu hv).add_const (ℓ*u*log ℓ)
  rw [sub_add_cancel] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  rw [paired_integer,Real.log_mul hl.ne' hX.ne']
  ring

theorem balanced_limit (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hu : 0 < u) (hr : Regular j α β u) :
    Tendsto (fun X : ℝ => balanced gamma0 (r j) α β X u) atTop
      (𝓝 (archForm F j α β u)) := by
  have h := ((shifted_column gamma0 j (hb.trans ha) hu hr.1).sub
    (shifted_column gamma0 j hb hu hr.2.1)).sub
      (integer_column gamma0 (sub_pos.mpr ha) hu hr.2.2)
  have e (X : ℝ) :
      columns gamma0 α u (r j) (1-r j) ⌊α*X⌋₊ + α*u*log X -
        (columns gamma0 β u (r j) (1-r j) ⌊β*X⌋₊ + β*u*log X) -
        (columns gamma0 (α-β) u 1 1 ⌊(α-β)*X⌋₊ + (α-β)*u*log X) =
      balanced gamma0 (r j) α β X u := by unfold balanced; ring
  simp_rw [e] at h
  convert h using 2
  unfold archForm D phases scaleCost
  ring

theorem actual_limit (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hu : 0 < u) (hr : Regular j α β u) :
    Tendsto (fun X : ℝ => actual j α β X u) atTop (𝓝 (archForm F j α β u)) := by
  refine small_difference (u := u) (C := 6) ?_ (balanced_limit j hb ha hu hr)
  have hex : Tendsto (fun X : ℝ => β*X) atTop atTop := tendsto_id.const_mul_atTop hb
  filter_upwards [eventually_ge_atTop (4*u),hex.eventually (eventually_ge_atTop 2)]
    with X hx ht
  exact finite_error gamma0 j hb ha.le hu hx ht

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchLimit

section FileArchTail
/-!
Summation by parts for finite endpoint functionals. A step profile
taking values in [0,1] and vanishing below X tests any increasing nonpositive
endpoint kernel between its value at X and zero. This yields the exact
two-logarithm tail estimate of CYCLOTOMIC §3 without passing a limit
through the moving cutoff.
-/
noncomputable section
open Real (log)
open Finset
open scoped Classical
open Goldbach.Carry.Cyc (r r_neg D_values)
open Goldbach.Cubic.Period.Arch.Carry (clipped binary)

namespace Goldbach.Cubic.Period.Arch.Density

namespace FiniteJump

variable {L : (ℝ → ℝ) → ℝ} {X : ℝ}

private theorem interpolate (h : FiniteJump L) (hz : ∀ x < X, L (ray x) = 0)
    (hb : ∀ x, 0 ≤ L (ray x) ∧ L (ray x) ≤ 1)
    (s : Finset ℝ) (f : ℝ → ℝ) (B : ℝ) (hB : B ≤ 0)
    (hf : ∀ x ∈ s, X ≤ x → B ≤ f x ∧ f x ≤ 0)
    (hm : ∀ x ∈ s, ∀ y ∈ s, X ≤ x → x ≤ y → f x ≤ f y) :
    ∃ g : ℝ → ℝ, (∀ x ∈ s, g x = f x) ∧ (∀ x, (∀ y ∈ s, y < x) → g x = 0) ∧
      B ≤ L g ∧ L g ≤ 0 := by
  induction s using Finset.induction_on_max generalizing B f with
  | empty =>
    obtain ⟨t,ht⟩ := h.support
    refine ⟨fun _ => 0,by simp,fun _ _ => rfl,?_⟩
    rw [ht _ (fun _ _ => rfl)]
    exact ⟨hB,le_rfl⟩
  | insert a s ha ih =>
    have he : B ≤ f a * L (ray a) ∧ f a * L (ray a) ≤ 0 := by
      rcases lt_or_ge a X with e|e
      · rw [hz a e,mul_zero]
        exact ⟨hB,le_rfl⟩
      obtain ⟨h₁,h₂⟩ := hf a (mem_insert_self _ _) e
      refine ⟨h₁.trans ?_,mul_nonpos_of_nonpos_of_nonneg h₂ (hb a).1⟩
      simpa only [mul_one] using mul_le_mul_of_nonpos_left (hb a).2 h₂
    have hf' (x : ℝ) (hx : x ∈ s) (hl : X ≤ x) :
        B - f a * L (ray a) ≤ f x - f a ∧ f x - f a ≤ 0 := by
      have hx' : x ∈ insert a s := mem_insert_of_mem hx
      have hax := (ha x hx).le
      have h₁ := (hf x hx' hl).1
      have h₂ := (hf a (mem_insert_self _ _) (hl.trans hax)).2
      have ht : f a ≤ f a * L (ray a) := by
        simpa only [mul_one] using mul_le_mul_of_nonpos_left (hb a).2 h₂
      exact ⟨sub_le_sub h₁ ht,sub_nonpos.mpr (hm x hx' a (mem_insert_self _ _) hl hax)⟩
    obtain ⟨g,hg,hs,hlo,hhi⟩ := ih (fun x => f x - f a) (B - f a * L (ray a))
      (sub_nonpos.mpr he.1) hf' (fun x hx y hy hl hxy =>
        sub_le_sub (hm x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hl hxy) le_rfl)
    refine ⟨fun x => g x - (-f a) * ray a x,?_,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · simp [hs _ ha,ray]
      · change g x - (-f a) * ray a x = f x
        rw [hg x hx,ray,ite_eq_left (ha x hx).le]
        ring
    · intro x hx
      change g x - (-f a) * ray a x = 0
      rw [hs x (fun y hy => hx y (mem_insert_of_mem hy)),ray,
        ite_eq_right (hx a (mem_insert_self _ _)).not_ge,mul_zero,sub_zero]
    · rw [h.linear]
      constructor <;> linarith only [hlo,hhi,he.2]

theorem monotone_bounds (h : FiniteJump L) (hz : ∀ x < X, L (ray x) = 0)
    (hb : ∀ x, 0 ≤ L (ray x) ∧ L (ray x) ≤ 1)
    {f : ℝ → ℝ} (hm : MonotoneOn f (Set.Ici X)) (hn : ∀ x, X ≤ x → f x ≤ 0) :
    f X ≤ L f ∧ L f ≤ 0 := by
  obtain ⟨s,hs⟩ := h.support
  obtain ⟨g,hg,_,he⟩ := interpolate h hz hb s f (f X) (hn X le_rfl)
    (fun x _ hx => ⟨hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx,hn x hx⟩)
    (fun _ _ _ _ hl hxy => hm (Set.mem_Ici.mpr hl) (Set.mem_Ici.mpr (hl.trans hxy)) hxy)
  have eq := hs (fun x => f x - 1*g x) (by
    intro x hx
    change f x - 1*g x = 0
    rw [hg x hx,one_mul,sub_self])
  rw [h.linear,one_mul,sub_eq_zero] at eq
  rwa [eq]

end FiniteJump

variable {u X Y α β : ℝ} {M : ℕ} [Fact M.Prime]

theorem triple_bounds (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β ≤ α) (hXY : X ≤ Y)
    {f : ℝ → ℝ} (hm : MonotoneOn f (Set.Ici X)) (hn : ∀ x, X ≤ x → f x ≤ 0) :
    f X ≤ triple (r j) α β Y f - triple (r j) α β X f ∧
    triple (r j) α β Y f - triple (r j) α β X f ≤ 0 := by
  refine ((finite_triple (r j) α β Y).sub (finite_triple (r j) α β X)).monotone_bounds
    ?_ ?_ hm hn
  · intro x hx
    rw [triple_ray j hb ha,triple_ray j hb ha]
    simp [clipped,hx,hx.trans_le hXY]
  · intro x
    rw [triple_ray j hb ha,triple_ray j hb ha]
    by_cases hx : x < X
    · simp [clipped,hx,hx.trans_le hXY]
    · rw [show clipped j α β X x = 0 from ite_eq_right hx,sub_zero]
      rcases binary j hb.le ha Y x with e|e <;> simp [e]

theorem self_far (Γ : ℝ) (hu : 0 < u) (hx : u < X) :
    selfTest Γ (1/u) X = log (1-u/X) / 2 := by
  have hp := hu.trans hx
  have eq : (1/X)/(1/u) = u/X := by field_simp
  rw [selfTest,self_right Γ (one_div_pos.mpr hu) (one_div_lt_one_div_of_lt hu hx),
    Real.log_abs,eq]

theorem other_far (hu : 0 < u) (hx : u < X) :
    otherTest (1/u) X = -log (1+u/X) / 2 := by
  have hp := hu.trans hx
  have eq : (1/X)/(1/u) = u/X := by field_simp
  rw [otherTest,other_eq (one_div_pos.mpr hu) (one_div_pos.mpr hp).le,eq]

private theorem self_mono (Γ : ℝ) (hu : 0 < u) (hx : u < X) :
    MonotoneOn (selfTest Γ (1/u)) (Set.Ici X) ∧
    ∀ x, X ≤ x → selfTest Γ (1/u) x ≤ 0 := by
  constructor
  · intro x hx' y hy e
    have h := hx.trans_le hx'
    have hp := hu.trans h
    rw [self_far Γ hu h,self_far Γ hu (hx.trans_le hy)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Real.log_le_log (sub_pos.mpr ((div_lt_one hp).mpr h))
      (sub_le_sub le_rfl (div_le_div_of_nonneg_left hu.le hp e))
  · intro x hx'
    have h := hx.trans_le hx'
    have hp := hu.trans h
    rw [self_far Γ hu h]
    exact div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (sub_nonneg.mpr ((div_lt_one hp).mpr h).le)
        (sub_le_self _ (div_nonneg hu.le hp.le))) (by norm_num)

private theorem other_mono (hu : 0 < u) (hx : u < X) :
    MonotoneOn (otherTest (1/u)) (Set.Ici X) ∧
    ∀ x, X ≤ x → otherTest (1/u) x ≤ 0 := by
  constructor
  · intro x hx' y hy e
    have hp := hu.trans (hx.trans_le hx')
    have hq := hp.trans_le e
    rw [other_far hu (hx.trans_le hx'),other_far hu (hx.trans_le hy)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact neg_le_neg (Real.log_le_log (by positivity)
      (by linarith only [div_le_div_of_nonneg_left hu.le hp e]))
  · intro x hx'
    have h := hx.trans_le hx'
    have hp := hu.trans h
    rw [other_far hu h]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Real.log_nonneg (by linarith only [div_nonneg hu.le hp.le]))) (by norm_num)

def tailLog (X u : ℝ) := (-log (1-u/X) + log (1+u/X))/2

theorem truncated_diff (Γ : ℝ) (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β ≤ α)
    (hu : 0 < u) (hx : u < X) (hXY : X ≤ Y) :
    0 ≤ truncated Γ (r j) α β X (1/u) - truncated Γ (r j) α β Y (1/u) ∧
    truncated Γ (r j) α β X (1/u) - truncated Γ (r j) α β Y (1/u) ≤ tailLog X u := by
  have hs := self_mono Γ hu hx
  have ho := other_mono hu hx
  obtain ⟨s₁,s₂⟩ := triple_bounds j hb ha hXY hs.1 hs.2
  obtain ⟨o₁,o₂⟩ := triple_bounds (-j) hb ha hXY ho.1 ho.2
  rw [r_neg] at o₁ o₂
  rw [other_far hu hx] at o₁
  rw [self_far Γ hu hx] at s₁
  unfold truncated tailLog
  constructor <;> linarith only [s₁,s₂,o₁,o₂]

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchTail

section FileArchSmooth
/-!
An integrable error envelope for the moving archimedean cutoff.
On the lower half use the linear logarithm bound. On the upper half
keep the integrable logarithmic singularity at X. The resulting
majorant works for both of the two endpoint tests simultaneously.
-/
noncomputable section
open Real (log)
open Filter Set intervalIntegral
open MeasureTheory (volume)
open scoped Topology

namespace Goldbach.Cubic.Period.Arch.Density

variable {A B X u : ℝ}

def major (X u : ℝ) :=
  (2/X) * (1/u) + (4/X^2) * (log X - log (X-u))

def cost (A X : ℝ) := (2/X) * log (X/A) + 4/X

private theorem both_logs {z : ℝ} (hz : 0 < z) (hz' : z < 1) :
    (-log (1-z) + log (1+z))/2 ≤ -log (1-z) := by
  have hp : 0 < 1-z := sub_pos.mpr hz'
  have hq : 0 < 1+z := by positivity
  have h := Real.log_nonpos (mul_pos hp hq).le
    (show (1-z)*(1+z) ≤ 1 by nlinarith [sq_nonneg z])
  rw [Real.log_mul hp.ne' hq.ne'] at h
  linarith only [h]

private theorem linear_log {z : ℝ} (hz : 0 < z) (hh : z ≤ 1/2) :
    -log (1-z) ≤ 2*z := by
  have hp : 0 < 1-z := by linarith
  have e : (1-z)⁻¹ ≤ 1+2*z := by
    rw [← one_div,div_le_iff₀ hp]
    nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hh)]
  linarith only [Real.one_sub_inv_le_log_of_pos hp,e]

theorem major_nonneg (hu : 0 < u) (hx : u < X) : 0 ≤ major X u := by
  have hp := hu.trans hx
  have h : 0 ≤ log X - log (X-u) :=
    sub_nonneg.mpr (Real.log_le_log (sub_pos.mpr hx) (sub_le_self _ hu.le))
  unfold major
  positivity

theorem major_bound (hu : 0 < u) (hx : u < X) :
    ((-log (1-u/X) + log (1+u/X))/2) / u^2 ≤ major X u := by
  have hp := hu.trans hx
  have hz := div_pos hu hp
  have hz' := (div_lt_one hp).mpr hx
  have he : -log (1-u/X) = log X - log (X-u) := by
    rw [show 1-u/X = (X-u)/X by field_simp,Real.log_div (sub_pos.mpr hx).ne' hp.ne']
    ring
  have hn : 0 ≤ log X - log (X-u) :=
    sub_nonneg.mpr (Real.log_le_log (sub_pos.mpr hx) (sub_le_self _ hu.le))
  refine (div_le_div_of_nonneg_right (both_logs hz hz') (sq_nonneg u)).trans ?_
  unfold major
  rcases le_total (u/X) (1/2) with h|h
  · refine (div_le_div_of_nonneg_right (linear_log hz h) (sq_nonneg u)).trans ?_
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact le_of_eq (by field_simp)
  · rw [he,div_eq_mul_inv,mul_comm]
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ hn)
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have h' := (le_div_iff₀ hp).mp h
    nlinarith only [mul_nonneg (show 0 ≤ 2*u-X by linarith) (show 0 ≤ 2*u+X by positivity)]

private theorem first_int (ha : 0 < A) (hx : A ≤ X) :
    IntervalIntegrable (fun u : ℝ => 1/u) volume A X := by
  refine intervalIntegrable_one_div (f := fun u : ℝ => u) ?_ continuousOn_id
  rw [uIcc_of_le hx]
  exact fun _ hu => (ha.trans_le hu.1).ne'

private theorem last_int (A X : ℝ) :
    IntervalIntegrable (fun u : ℝ => log (X-u)) volume A X := by
  simpa only [sub_sub_cancel] using
    (intervalIntegrable_log' (a := X-A) (b := X-X)).comp_sub_left X

theorem major_integrable (ha : 0 < A) (hx : A ≤ X) :
    IntervalIntegrable (major X) volume A X :=
  ((first_int ha hx).const_mul (2/X)).add
    ((intervalIntegrable_const.sub (last_int A X)).const_mul (4/X^2))

theorem major_integral (ha : 0 < A) (hx : A < X) :
    (∫ u in A..X, major X u) ≤ cost A X := by
  have hp := ha.trans hx
  have hs : IntervalIntegrable (fun _ => log X) volume A X := intervalIntegrable_const
  have h := last_int A X
  unfold major cost
  rw [integral_add ((first_int ha hx.le).const_mul _) ((hs.sub h).const_mul _),
    integral_const_mul,integral_const_mul,integral_one_div_of_pos ha hp,
    integral_sub hs h,integral_const,smul_eq_mul,integral_comp_sub_left,integral_log,
    sub_self,zero_mul,sub_zero,add_zero]
  have he : (X-A)*log X - ((X-A)*log (X-A) - (X-A)) ≤ X := by
    have hd := sub_pos.mpr hx
    have hlog : log X - log (X-A) ≤ A/(X-A) := by
      rw [← Real.log_div hp.ne' hd.ne',
        show A/(X-A) = X/(X-A)-1 by field_simp; ring]
      exact Real.log_le_sub_one_of_pos (div_pos hp hd)
    have ht := (le_div_iff₀ hd).mp hlog
    linarith only [ht]
  have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ 4/X^2 by positivity)
  rw [show 4/X^2 * X = 4/X by field_simp] at he'
  linarith only [he']

theorem cost_limit (ha : 0 < A) : Tendsto (cost A) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x) atTop atTop := tendsto_id
  have hlog : Tendsto (fun X : ℝ => log X / X) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h := ((hlog.sub ((tendsto_const_nhds (x := log A)).div_atTop hi)).const_mul 2).add
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop hi)
  rw [sub_zero,mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  rw [cost,Real.log_div hx.ne' ha.ne']
  ring

/-- Each finite ladder is integrable even when a jump belongs to the test interval. -/
private theorem ladder_integrable (a ℓ X : ℝ) {k : ℝ → ℝ → ℝ}
    (hk : ∀ t, IntervalIntegrable (fun s => k s t) volume A B) :
    IntervalIntegrable (fun s => ladder a ℓ X (k s)) volume A B := by
  let f : ℕ → ℝ → ℝ := fun i s => k s (((i:ℝ)+a)/ℓ) - k s X
  have he : (fun s => ladder a ℓ X (k s)) = ∑ i ∈ Finset.range (stops a ℓ X), f i := by
    funext s
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact IntervalIntegrable.sum _ (fun i _ => (hk _).sub (hk _))

private theorem triple_integrable (a α β X : ℝ) {k : ℝ → ℝ → ℝ}
    (hk : ∀ t, IntervalIntegrable (fun s => k s t) volume A B) :
    IntervalIntegrable (fun s => triple a α β X (k s)) volume A B :=
  ((ladder_integrable a α X hk).sub (ladder_integrable a β X hk)).sub
    (ladder_integrable 1 (α-β) X hk)

theorem truncated_integrable (Γ a α β X : ℝ) (ha : 0 < A) (hab : A ≤ B) :
    IntervalIntegrable (fun u => truncated Γ a α β X (1/u) / u^2) volume A B := by
  have h := one_div_le_one_div_of_le ha hab
  have hs (t : ℝ) : IntervalIntegrable (fun s => selfTest Γ s t) volume (1/B) (1/A) :=
    (integral_self Γ (1/t) h).1
  have ho (t : ℝ) : IntervalIntegrable (fun s => otherTest s t) volume (1/B) (1/A) :=
    (integral_other (1/t) _ _).1
  refine (reciprocal (truncated Γ a α β X) ha hab ?_).1
  exact (triple_integrable a α β X (k := selfTest Γ) hs).add
    (triple_integrable (1-a) α β X (k := otherTest) ho)

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchSmooth
