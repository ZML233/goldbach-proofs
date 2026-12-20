import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.AnchorSites
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.SizeBudget

/-! Explicit error budgets at the dyadic scale K.
Use prime bound K², model bound 2^160, and error N / K^132.
The loss to the graph comparison has exponent 32. -/

namespace GN06.ColumnGraph.Rates

open GN06.Segments GN06.ReuseRows GN06.GridStep GN06.Intersections Finset

noncomputable section
variable {s k N n P t W : ℕ} {δ : ℝ}

set_option maxRecDepth 8192 in
def error (k : ℕ) : ℝ := ((k:ℝ)^100)⁻¹
set_option maxRecDepth 8192 in
def top (k : ℕ) : ℝ := (k:ℝ)^2
set_option maxRecDepth 8192 in
def budget (k N : ℕ) : ℝ := N / (k:ℝ)^132
set_option maxRecDepth 8192 in
def height (s : ℕ) : ℕ := 2*(all s).card + 1
set_option maxRecDepth 8192 in
def slack (s : ℕ) : ℕ := 2 + 200*(2^s)*bits s * (2*(2^s+3))

set_option maxRecDepth 8192 in
theorem slack_ge (s : ℕ) : 2 ≤ slack s := Nat.le_add_right ..

set_option maxRecDepth 8192 in
theorem error_pos (hk : 0 < k) : 0 < error k := by unfold error; positivity

set_option maxRecDepth 8192 in
theorem budget_ok (hk : 0 < k) : budget k N * (k:ℝ)^132 = N :=
  div_mul_cancel₀ _ (by positivity)

set_option maxRecDepth 8192 in
theorem after_eight (hk : 0 < k) (hd : δ * (k:ℝ)^132 ≤ N) :
    δ * (top k ^ 8 * top k ^ 8) ≤ error k * N := by
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos.mpr hk : 0 < (k:ℝ)) 100)
  unfold error top
  rw [mul_right_comm _ (N:ℝ),inv_mul_cancel₀ (by positivity),one_mul]
  calc
    _ = δ * (k:ℝ)^132 := by ring
    _ ≤ _ := hd

set_option maxRecDepth 8192 in
theorem pair (hk : 0 < k) (N : ℕ) :
    budget k N ^ 2 * (top k ^ 8) ^ 4 ≤ (error k)^2 * N * N := by
  have hh := after_eight (N := N) hk (budget_ok hk).le
  have hn : 0 ≤ budget k N * (top k ^ 8 * top k ^ 8) := by
    unfold budget top
    positivity
  have h := mul_le_mul hh hh hn (hn.trans hh)
  calc
    _ = (budget k N * (top k ^ 8 * top k ^ 8)) *
        (budget k N * (top k ^ 8 * top k ^ 8)) := by ring
    _ ≤ _ := h
    _ = _ := by ring

set_option maxRecDepth 8192 in
theorem sparse (hk : 0 < k) (hy : n * k^132 ≤ N) :
    (n:ℝ) * (top k ^ 8 * top k ^ 8) ≤ error k * N :=
  after_eight hk (by exact_mod_cast hy)

set_option maxRecDepth 8192 in
theorem error_small (hk : 0 < k) (ht : 2*t ≤ k) :
    (t:ℝ) * error k ≤ 1/2 := by
  have hh : (2:ℝ)*t ≤ (k:ℝ)^100 := by
    exact_mod_cast ht.trans (Nat.le_self_pow (by decide : 100 ≠ 0) _)
  unfold error
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith

set_option maxRecDepth 8192 in
theorem total_small (hk : 0 < k) (hc : 4*P*t*W^t ≤ k) :
    4 * (P:ℝ) * t * error k * (W:ℝ)^t ≤ 1 := by
  have hh : 4*(P:ℝ)*t*(W:ℝ)^t ≤ (k:ℝ)^100 := by
    exact_mod_cast hc.trans (Nat.le_self_pow (by decide : 100 ≠ 0) _)
  unfold error
  rw [mul_right_comm _ _ ((W:ℝ)^t),← div_eq_mul_inv, div_le_iff₀ (by positivity),one_mul]
  exact hh

set_option maxRecDepth 8192 in
theorem power_ok (h : 2*P ≤ k) :
    2 * (P:ℝ) * top k ^ t ≤ ↑(k^(2*t+1)) := by
  have hh : 2*(P:ℝ) ≤ k := by exact_mod_cast h
  rw [Nat.cast_pow,pow_succ',pow_mul,top]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

set_option maxRecDepth 8192 in
theorem terminal_ok (hk : 0 < k) (hw : 4*1568*W ≤ k) (hn : k^3 ≤ N) :
    (W:ℝ) * (1568 * top k + budget k N) < N := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr ((Nat.pow_pos hk).trans_le hn)
  have h₁ : (4:ℝ)*1568*W * top k ≤ N := by
    have hh : 4*1568*(W:ℝ) ≤ k := by exact_mod_cast hw
    have h₀ : (k:ℝ)^3 ≤ N := by exact_mod_cast hn
    apply (mul_le_mul_of_nonneg_right hh (show 0 ≤ top k by unfold top; positivity)).trans
    rwa [top,← pow_succ']
  have h₂ : 4*(W:ℝ) * budget k N ≤ N := by
    have hh : 4*(W:ℝ) ≤ (k:ℝ)^132 := by
      exact_mod_cast (show 4*W ≤ k by omega).trans (Nat.le_self_pow (by decide : 132 ≠ 0) _)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hh (by unfold budget; positivity)).trans_eq (budget_ok hk)
  linarith only [h₁,h₂,hN]

set_option maxRecDepth 8192 in
def cutoff (s : ℕ) : ℕ :=
  239*2^s + 10 + 2^160 + 2*(all s).card + 2*loss s +
    4*loss s*(all s).card * (2^160)^(all s).card + 4*1568*2^1450 +
    slack s + GridScale.start (GridScale.degree (bits s) (height s))

set_option maxRecDepth 8192 in
structure Large (s k : ℕ) : Prop where
  min : 10 ≤ k
  model : 2^160 ≤ k
  count : 2*(all s).card ≤ k
  price : 2*loss s ≤ k
  errors : 4*loss s*(all s).card * (2^160)^(all s).card ≤ k
  leaf : 4*1568*2^1450 ≤ k
  gap : slack s ≤ k
  growth : GridScale.start (GridScale.degree (bits s) (height s)) ≤ k

set_option maxRecDepth 8192 in
theorem start {j : ℕ} (hj : cutoff s ≤ j) :
    239*2^s ≤ j ∧ Large s (advance j) := by
  unfold cutoff at hj
  have ht := advance_ge (show 4 ≤ j by omega)
  exact ⟨by omega, by constructor <;> omega⟩

set_option maxRecDepth 8192 in
theorem Large.pos (h : Large s k) : 0 < k := lt_of_lt_of_le (by decide) h.min

set_option maxRecDepth 8192 in
theorem Large.loss_ok (h : Large s k) :
    Loss s (loss s) (k ^ height s) (top k) ((2:ℝ)^160) (error k) := by
  refine ⟨by unfold loss; positivity,?_,power_ok h.price⟩
  have he := total_small h.pos h.errors
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  exact he

set_option maxRecDepth 8192 in
theorem Large.terminal (h : Large s k) (hN : 2^(3*k) ≤ N) :
    (2:ℝ)^1450 * (1568 * top k + budget k N) < N := by
  have hn : k^3 ≤ N := by
    apply le_trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le 3)
    rwa [← Nat.pow_mul, Nat.mul_comm k]
  rw [← Nat.cast_ofNat (n := 2) (R := ℝ), ← Nat.cast_pow]
  exact terminal_ok (W := 2^1450) h.pos h.leaf hn

end
end GN06.ColumnGraph.Rates
