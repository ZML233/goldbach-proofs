import Conjectures.TriangleLogSaving.B05bV2.Spectrum

/-! Required grid inclusion and off-resonance of earlier grids. -/

noncomputable section
namespace TLSJoin
open Filter Real Finset

def chosen (n : ℕ) := initial ≤ n ∧ Nat.Prime (n+2)

theorem subsequence : ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ j, chosen (v j) := by
  have h (n : ℕ) : ∃ m, n < m ∧ chosen m := by
    obtain ⟨p,hp,h'⟩ := Nat.exists_infinite_primes (n+initial+3)
    refine ⟨p-2,by omega,by omega,?_⟩
    rwa [Nat.sub_add_cancel (by omega)]
  choose next hn hc using h
  let v (j : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) (next 0) (fun _ m => next m) j
  refine ⟨v,strictMono_nat_of_lt_succ (fun j => hn (v j)),?_⟩
  intro j
  cases j with
  | zero => exact hc 0
  | succ j => exact hc (v j)

theorem no_resonance {n m : ℕ} (hn : chosen n) (hm : m < n) :
    ∃ k : ℕ, (k:ℝ)*L m + 2 ≤ L n ∧ L n ≤ ((k:ℝ)+1)*L m - 2 := by
  have hnd : ¬ pn m ∣ pn n := by
    intro h
    have hd := (Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < 2)).mp
      (show 2^(m+2)-1 ∣ 2^(n+2)-1 from h)
    rcases hn.2.eq_one_or_self_of_dvd _ hd with he|he <;> omega
  let k := pn n / pn m
  have h₁ : pn n % pn m ≠ 0 := fun e => hnd (Nat.dvd_of_mod_eq_zero e)
  have h₂ : pn n % pn m < pn m := Nat.mod_lt _ (pn_pos m)
  have h₃ : pn n % pn m + pn m * k = pn n := Nat.mod_add_div _ _
  have h₄ : (pn m:ℝ)*k + 1 ≤ pn n := by exact_mod_cast (show pn m*k+1 ≤ pn n by omega)
  have h₅ : (pn n:ℝ) + 1 ≤ pn m*k + (pn m:ℝ) := by
    exact_mod_cast (show pn n + 1 ≤ pn m*k+pn m by omega)
  refine ⟨k,?_⟩
  unfold L
  constructor <;> linarith [mul_le_mul_of_nonneg_right h₄ unitL_pos.le,
    mul_le_mul_of_nonneg_right h₅ unitL_pos.le,unitL_bounds.1]

theorem earlier_chord {n m : ℕ} (hn : chosen n) (hm : m < n)
    {u : ℝ} (h₁ : L n - 1 ≤ u) (h₂ : u ≤ L n + 1) :
    1 ≤ L m * ‖1-wave (mesh (L m)*u)‖ := by
  obtain ⟨k,hk,hk'⟩ := no_resonance hn hm
  simpa using chord_period (u := u) k (L_pos m) (by norm_num : (0:ℝ)<1)
    (by linarith) (by linarith)

theorem X_quarter (n : ℕ) : R n ≤ (X n:ℝ)^(1/4:ℝ) ∧
    (X n:ℝ)^(1/4:ℝ) ≤ 2*R n := by
  have hx : 0 < (X n:ℝ) := by rw [X_eq]; exact mul_pos (by norm_num) (halfX_pos n)
  rw [Real.rpow_def_of_pos hx,X_log,R]
  have hl := Real.log_two_gt_d9
  constructor
  · rw [Real.exp_le_exp]; linarith
  · calc
      _ ≤ exp (log 2 + L n/4) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [exp_add,exp_log (by norm_num)]

theorem X_half (n : ℕ) : (X n:ℝ)/2 = halfX n := by rw [X_eq]; ring

theorem X_mesh (n : ℕ) : 2*π / log ((X n:ℝ)/2) = mesh (L n) := by
  rw [X_half,halfX,log_exp,mesh]

theorem X_width (n : ℕ) :
    (⌊√((X n:ℝ)/2)/(2*√(exp 1))⌋₊:ℝ) ≤ 31*T n/100 := by
  have ht := T_pos n
  have he : 41/25 ≤ √(exp 1) :=
    le_sqrt_of_sq_le (by linarith [Real.exp_one_gt_d9])
  rw [X_half,halfX,← exp_half]
  change (⌊T n/(2*√(exp 1))⌋₊:ℝ) ≤ _
  refine (Nat.floor_le (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < 2*√(exp 1))]
  linarith [mul_le_mul_of_nonneg_left he ht.le]

def offset (n : ℕ) : ℤ := ⌈(X n:ℝ)^(1/4:ℝ)/mesh (L n) - 1/8⌉

theorem offset_bounds {n : ℕ} (h : Good n) :
    (K n:ℝ) ≤ offset n ∧ (offset n:ℝ) ≤ T n/100 := by
  have hm := mesh_pos (L_pos n)
  have hr : 1 ≤ R n := Real.one_le_exp_iff.mpr (by linarith [L_pos n])
  have hx := X_quarter n
  have hL := h.large
  have hl := L_pos n
  have hlr := mul_le_mul_of_nonneg_right hL (show 0 ≤ R n by linarith)
  have hsmall : mesh (L n) ≤ 1 := (mesh_bounds hl).2.trans
    ((div_le_iff₀ hl).mpr (by linarith))
  have hlow : R n ≤ (X n:ℝ)^(1/4:ℝ)/mesh (L n) :=
    hx.1.trans (le_div_iff₀ hm |>.mpr (mul_le_of_le_one_right (by positivity) hsmall))
  have hhigh : (X n:ℝ)^(1/4:ℝ)/mesh (L n) ≤ L n * R n/2 := by
    rw [div_le_iff₀ hm]
    have hprod := mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (show 0 ≤ R n by linarith)
    have he := congrArg (fun a : ℝ => a*R n) (mesh_mul hl)
    linarith [hx.2]
  unfold offset
  constructor
  · linarith [h.last, Int.le_ceil ((X n:ℝ)^(1/4:ℝ)/mesh (L n) - 1/8)]
  · linarith [h.far,Int.ceil_lt_add_one ((X n:ℝ)^(1/4:ℝ)/mesh (L n) - 1/8)]

theorem grid_present {n : ℕ} (hn : initial ≤ n) :
    let x := (X n:ℝ)
    let δ := 2*Real.pi/Real.log (x/2)
    let k₀ := ⌈x^(1/4:ℝ)/δ-1/8⌉
    let m := ⌊Real.sqrt (x/2)/(2*Real.sqrt (Real.exp 1))⌋₊
    ∀ k : ℕ, k < m → present (δ*((k₀:ℝ)+(k:ℝ)+1/8)) := by
  dsimp only
  rw [X_mesh]
  intro k hk
  have h := good hn
  obtain ⟨hl,hu⟩ := offset_bounds h
  have hki : (K n:ℤ) ≤ offset n := Int.cast_le (R := ℝ) |>.mp (by
    rw [Int.cast_natCast]; exact hl)
  have ho : (offset n).toNat + k < H n := by
    have hcast : ((offset n).toNat:ℝ) = (offset n:ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans hki)]
    rw [← Nat.cast_lt (α := ℝ),Nat.cast_add,hcast]
    linarith [X_width n,(H_bounds n).1,Nat.cast_lt (α := ℝ) |>.mpr hk,T_pos n]
  let l := (offset n).toNat + k - K n
  have hK : K n ≤ (offset n).toNat := by omega
  have hl' : l < M n := by unfold l M; omega
  refine ⟨n,mem_block.mpr (Or.inl (mem_positive.mpr ⟨hn, Or.inl ?_⟩))⟩
  refine mem_image.mpr ⟨l,mem_range.mpr hl',?_⟩
  change yg n l = mesh (L n) * ((offset n:ℝ)+(k:ℝ)+1/8)
  unfold l
  rw [yg_eq,Nat.cast_sub (by omega : K n ≤ (offset n).toNat + k),Nat.cast_add,
    ← Int.cast_natCast (offset n).toNat, Int.toNat_of_nonneg (by omega)]
  ring

end TLSJoin
