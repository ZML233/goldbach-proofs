import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Interface
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- A uniform bound for the remaining prime in a short factorization.
   The scale used here is N/log N with no local correction factors. -/
noncomputable section
namespace L4Edge.Mass
open Filter Finset
open scoped Topology

def scale (N : ℕ) := (N:ℝ) / Real.log N
def last (N d : ℕ) := Nat.primesLE ⌊(N:ℝ) / (d:ℝ)⌋₊

theorem mem_last {N d p : ℕ} (hd : 0 < d) (hp : p.Prime) (h : d*p < N) :
    p ∈ last N d := by
  refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_,hp⟩
  apply (le_div_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)).mpr
  rw [mul_comm]
  exact_mod_cast h.le

theorem log_pos {N : ℕ} (hN : 1 < N) : 0 < Real.log N :=
  Real.log_pos (by exact_mod_cast hN)

theorem scale_pos {N : ℕ} (hN : 1 < N) : 0 < scale N :=
  div_pos (by exact_mod_cast (show 0 < N by omega)) (log_pos hN)

theorem expo_mul (N : ℕ) {q r : ℕ} (hq : 0 < q) (hr : 0 < r) :
    expo N (q*r) = expo N q + expo N r := by
  rw [expo,expo,expo,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]

theorem expo_low {N q : ℕ} {a : ℝ} (hN : 1 < N) (hq : 0 < q) (h : a ≤ expo N q) :
    (N:ℝ)^a ≤ (q:ℝ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow hn]
  exact (le_div_iff₀ (log_pos hN)).mp h

theorem mono {N q r : ℕ} (hN : 1 < N) (hq : 0 < q) (h : q ≤ r) :
    expo N q ≤ expo N r :=
  div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast h)) (log_pos hN).le

private theorem pi_upper {e : ℝ} (he : 0 < e) :
    ∀ᶠ X : ℝ in atTop, (Nat.primeCounting ⌊X⌋₊ : ℝ) ≤ (1+e) * (X / Real.log X) := by
  have ht := Nat.isEquivalent_primeCounting
  rw [Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact (div_pos (by linarith : 0 < x) (Real.log_pos hx)).ne')] at ht
  filter_upwards [ht.eventually_le_const (lt_add_of_pos_right _ he),eventually_gt_atTop (1:ℝ)]
    with x h hx
  exact (div_le_iff₀ (div_pos (by linarith : 0 < x) (Real.log_pos hx))).mp h

theorem uniform {e u : ℝ} (he : 0 < e) (hu : u < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → expo N d ≤ u →
      ((last N d).card : ℝ) ≤ (1+e)/(1-u) * scale N * (1/(d:ℝ)) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (pi_upper he)
  have hc := sub_pos.mpr hu
  have ht := (tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop X,eventually_gt_atTop 1] with N hn hN d hd hs
  have hL := log_pos hN
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : (0:ℝ) < d := by exact_mod_cast hd
  have h : (1-u)*Real.log N ≤ Real.log ((N:ℝ)/d) := by
    rw [Real.log_div hp.ne' hq.ne',sub_mul,one_mul]
    exact sub_le_sub_left ((div_le_iff₀ hL).mp hs) _
  have hx : X ≤ (N:ℝ)/d := by
    refine hn.trans ?_
    change (N:ℝ)^(1-u) ≤ _
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rwa [Real.log_rpow hp]
  rw [last,Nat.primesLE_card_eq_primeCounting]
  refine (hX _ hx).trans ?_
  calc
    _ ≤ (1+e) * (((N:ℝ)/d) / ((1-u)*Real.log N)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) h)
        (by positivity)
    _ = _ := by unfold scale; field_simp

end L4Edge.Mass
end
