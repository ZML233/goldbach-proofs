import Conjectures.TriangleLogSaving.B05bV2.Kernel
import Conjectures.TriangleLogSaving.B05bV2.Scale

/-! Endpoints, widths and sizes of the spectral blocks. -/

noncomputable section
namespace TLSJoin
open Real Finset Filter

def groups (n : ℕ) : ℕ := ⌈T n / (3 * pn n)⌉₊
def H (n : ℕ) : ℕ := pn n * groups n
def K : ℕ → ℕ
  | 0 => 0
  | n+1 => pn (n+1) * (groups n + (pn n + pn (n+1)) * (n+1)^2)
def M (n : ℕ) := H n - K n
def J (n : ℕ) := 2 * pn n * pn (n+1) * (n+1)^2
def Q (n : ℕ) := pn n ^ 4

def A (n : ℕ) : ℝ := mesh (L n) * (K n + 1/8 : ℝ)
def D (n : ℕ) : ℝ := mesh (L n) * (H n + 1/8 : ℝ)
def yg (n : ℕ) := grid (A n) (mesh (L n))
def yb (n : ℕ) := ramp (D n) (mesh (L n)) (mesh (L (n+1))) (J n)

theorem J_ge (n : ℕ) : 8 ≤ J n := by
  unfold J
  calc
    8 ≤ 2*3*3*(1:ℕ)^2 := by decide
    _ ≤ _ := by gcongr <;> first | exact pn_ge _ | omega

theorem J_pos (n : ℕ) : 0 < J n := by have := J_ge n; omega

theorem J_lo (n : ℕ) : L n^2 * (n+1:ℝ)^2 ≤ 9*J n := by
  rw [J]
  push_cast
  have hp : (pn n:ℝ) ≤ pn (n+1) := Nat.cast_le.mpr (pn_mono.monotone (Nat.le_succ _))
  have hl := L_pos n
  calc
    _ ≤ (3*(pn n:ℝ))^2 * (n+1:ℝ)^2 := by gcongr; exact (L_bounds n).2
    _ ≤ 9*(2*(pn n:ℝ)*pn n*(n+1:ℝ)^2) := by
      nlinarith [sq_nonneg ((pn n:ℝ)*(n+1:ℝ))]
    _ ≤ _ := by gcongr

theorem J_hi (n : ℕ) : (J n:ℝ) ≤ 2*L n^2*(n+1:ℝ)^2 := by
  rw [J]
  push_cast
  have hx := (L_bounds n).1
  have hu := (pn_grow n).2
  have hl := L_pos n
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (pn n))]

theorem J_poly (n : ℕ) : (J n:ℝ) ≤ 2*L n^4 := by
  have hl := L_pos n
  refine (J_hi n).trans ?_
  calc
    _ ≤ 2 * L n^2 * L n^2 := by gcongr; exact L_ge_n n
    _ = _ := by ring

theorem Q_pos (n : ℕ) : 0 < Q n := pow_pos (pn_pos _) _

theorem Q_hi (n : ℕ) : (Q n:ℝ) ≤ L n^4 := by
  rw [Q,Nat.cast_pow]
  gcongr
  linarith [(L_bounds n).1]

theorem Q_lo (n : ℕ) : L n^4 ≤ 81*(Q n:ℝ) := by
  rw [Q,Nat.cast_pow]
  have hl := L_pos n
  calc
    _ ≤ (3*(pn n:ℝ))^4 := by gcongr; exact (L_bounds n).2
    _ = _ := by ring

theorem H_bounds (n : ℕ) : T n / 3 ≤ H n ∧ (H n:ℝ) ≤ T n/3 + pn n := by
  have hp : 0 < (pn n:ℝ) := by exact_mod_cast pn_pos n
  have ht := T_pos n
  have hlo := Nat.le_ceil (T n/(3*pn n))
  have hhi := Nat.ceil_lt_add_one (by positivity : 0 ≤ T n/(3*pn n))
  have h₁ := mul_le_mul_of_nonneg_left hlo hp.le
  have h₂ := mul_le_mul_of_nonneg_left hhi.le hp.le
  rw [show (pn n:ℝ) * (T n / (3*pn n)) = T n / 3 by field_simp] at h₁
  rw [mul_add, mul_one, show (pn n:ℝ) * (T n / (3*pn n)) = T n / 3 by field_simp] at h₂
  rw [H,Nat.cast_mul,groups]
  exact ⟨h₁,h₂⟩

theorem H_event : ∀ᶠ n in atTop, (H n:ℝ) ≤ 7*T n/20 := by
  filter_upwards [exp_dominates 60 1 (by norm_num : (0:ℝ)<2)] with n hn
  rw [pow_one] at hn
  change 60 * L n ≤ T n at hn
  linarith [(H_bounds n).2,(L_bounds n).1]

theorem K_bounds (n : ℕ) :
    R (n+1) / 4 ≤ K (n+1) ∧ (K (n+1):ℝ) ≤ 5*(H n:ℝ)/2 + 4*L n^4 := by
  have hl := L_pos n
  have hg := (pn_grow n).1
  have hu : (pn (n+1):ℝ) ≤ 5*(pn n:ℝ)/2 := by
    rw [pn_succ]
    push_cast
    linarith [pn_real n]
  have ha := mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) (groups n))
  have hb := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (groups n))
  have h₁ : (pn (n+1):ℝ) ≤ 2*L n := by linarith [(L_bounds n).1]
  have h₂ : (pn n:ℝ) + pn (n+1) ≤ 2*L n := by linarith [(L_bounds n).1]
  have h₃ : (pn (n+1):ℝ)*((pn n:ℝ)+pn (n+1))*(n+1:ℝ)^2 ≤ 4*L n^4 := by
    calc
      _ ≤ (2*L n)*(2*L n)*L n^2 := by gcongr; exact L_ge_n n
      _ = _ := by ring
  have h₄ := (H_bounds n).1
  rw [H,Nat.cast_mul] at h₄
  rw [K,H,R_succ]
  push_cast
  rw [mul_add]
  constructor
  · linarith [T_pos n,show 0 ≤ (pn (n+1):ℝ) * (((pn n:ℝ)+pn (n+1))*(n+1:ℝ)^2) by positivity]
  · linarith

theorem K_event : ∀ᶠ n in atTop, R n / 4 ≤ K n ∧ (K n:ℝ) ≤ R n / 2 := by
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [exp_dominates 32 4 (by norm_num : (0:ℝ)<2), H_event] with n hn he
  change 32 * L n^4 ≤ T n at hn
  exact ⟨(K_bounds n).1,by rw [R_succ]; linarith [(K_bounds n).2]⟩

structure Good (n : ℕ) : Prop where
  large : 100 ≤ L n
  space : 100 * L n ≤ exp (L n / 20)
  far : 100 * L n * R n ≤ T n
  first : R n / 4 ≤ K n
  last : (K n:ℝ) ≤ R n / 2
  count : (H n:ℝ) ≤ 7*T n / 20

theorem good_event : ∀ᶠ n in atTop, Good n := by
  filter_upwards [L_top.eventually (eventually_ge_atTop 100),
    exp_dominates 100 1 (by norm_num : (0:ℝ)<20), exp_dominates 100 1 (by norm_num : (0:ℝ)<4),
    K_event,H_event] with n hl hs hf hk hh
  rw [pow_one] at hs hf
  refine ⟨hl,hs,?_,hk.1,hk.2,hh⟩
  rw [← R_sq,sq]
  exact mul_le_mul_of_nonneg_right hf (R_pos n).le

theorem Good.before {n : ℕ} (h : Good n) : K n < H n := by
  have hr := R_pos n
  have ht := (H_bounds n).1
  rw [← Nat.cast_lt (α := ℝ)]
  linarith [h.last,h.far, mul_le_mul_of_nonneg_right h.large hr.le]

theorem Good.M_eq {n : ℕ} (h : Good n) : K n + M n = H n :=
  Nat.add_sub_of_le h.before.le

theorem Good.M_pos {n : ℕ} (h : Good n) : 0 < M n := Nat.sub_pos_of_lt h.before

theorem Good.M_hi {n : ℕ} (h : Good n) : (M n:ℝ) ≤ 7*T n/20 :=
  le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) h.count

theorem Good.A_lo {n : ℕ} (h : Good n) : exp (L n/5) ≤ A n := by
  have hl := L_pos n
  have hr := R_pos n
  have ha : exp (L n/5) * L n ≤ R n := by
    unfold R
    conv => rhs; rw [show L n/4 = L n/5 + L n/20 by ring, exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [h.space]) (exp_pos _).le
  refine le_of_mul_le_mul_right ?_ hl
  unfold A
  rw [mul_right_comm, mesh_mul hl]
  have hk := h.first
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Nat.cast_nonneg (α := ℝ) (K n)),
    Real.pi_gt_three]

theorem Good.D_lo {n : ℕ} (h : Good n) : exp (L (n+1)/5) ≤ D n := by
  have hl := L_pos n
  have ht := T_pos n
  have ha : exp (L (n+1)/5) * L n ≤ T n := by
    calc
      _ ≤ exp (L (n+1)/5) * exp (L n/20) :=
        mul_le_mul_of_nonneg_left (by linarith [h.space]) (exp_pos _).le
      _ ≤ T n := by
        rw [← exp_add,T, Real.exp_le_exp,L_succ]
        linarith [unitL_bounds.2,h.large]
  refine le_of_mul_le_mul_right ?_ hl
  rw [D, mul_right_comm, mesh_mul hl]
  nlinarith [(H_bounds n).1,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Nat.cast_nonneg (α := ℝ) (H n)),
    Real.pi_gt_three]

theorem A_pos (n : ℕ) : 0 < A n :=
  mul_pos (mesh_pos (L_pos n)) (by positivity)

theorem D_pos (n : ℕ) : 0 < D n :=
  mul_pos (mesh_pos (L_pos n)) (by positivity)

theorem yg_eq (n k : ℕ) : yg n k = mesh (L n) * (K n + (k:ℝ) + 1/8) := by
  unfold yg grid A
  ring

theorem Good.yg_end {n : ℕ} (h : Good n) : yg n (M n) = D n := by
  rw [yg_eq,D, ← Nat.cast_add, h.M_eq]

theorem yb_start (n : ℕ) : yb n 0 = D n := ramp_zero _ _ _ _

theorem yb_end (n : ℕ) : yb n (J n) = A (n+1) := by
  rw [yb,ramp_end _ _ _ (J_pos n),A,D, H,K,J]
  push_cast
  have hp : 0 < (pn n:ℝ) := by exact_mod_cast pn_pos n
  have hq : 0 < (pn (n+1):ℝ) := by exact_mod_cast pn_pos (n+1)
  have hb := unitL_pos
  simp only [mesh,L]
  field_simp
  ring

end TLSJoin
