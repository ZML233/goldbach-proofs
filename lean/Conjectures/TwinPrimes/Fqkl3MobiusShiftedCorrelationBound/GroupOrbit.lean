import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.GroupEquation

/- The first d factors are grouped on the common disk. Evaluation at shifts
   of the parameter then recovers each subsequent block of d factors. -/
open Dwork
noncomputable section
namespace Kl3Mill.Group
variable {p d : ℕ} [Fact p.Prime] {R S : PosReal}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma norm_step {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) (q : ℕ) : ‖z^q‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hz

def track (hS : 1 < S.1) (A : ℕ → Matrix ι ι (TateDisk p S))
    (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) : ℕ → Matrix ι ι ℂ_[p]
  | 0 => 1
  | i+1 => (A i).map (TateDisk.eval (z^(p^i)) ((norm_step hz _).trans hS.le)) *
      track hS A z hz i

lemma eval_steps (hR : 1 < R.1) (hrad : R.pow (p^d) = S.pow p)
    (hS : 1 < S.1) (A : ℕ → Matrix ι ι (TateDisk p S))
    (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (n : ℕ) (hn : n ≤ d) :
    (pathProd hR hrad A n hn).map (TateDisk.eval z (hz.trans hR.le)) = track hS A z hz n := by
  induction n with
  | zero =>
    rw [pathProd,track]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  | succ n ih =>
    rw [pathProd, track, Matrix.map_mul, ih (Nat.le_of_succ_le hn)]
    refine congrArg (fun M => M * track hS A z hz n) ?_
    ext i j
    exact eval_pull (Nat.pow_pos (Fact.out : p.Prime).pos) (hstep hR hrad hn) z
      (hz.trans hR.le) ((norm_step hz _).trans hS.le) (A n i j)

omit [Fintype ι] [DecidableEq ι] in
lemma periodic {A : ℕ → Matrix ι ι (TateDisk p S)}
    (h : ∀ i, A (i+d) = A i) (m n : ℕ) : A (d*m+n) = A n := by
  induction m with
  | zero => rw [mul_zero,zero_add]
  | succ m ih => rw [Nat.mul_succ, add_right_comm, h, ih]

lemma track_join (hS : 1 < S.1) {A : ℕ → Matrix ι ι (TateDisk p S)}
    (h : ∀ i, A (i+d) = A i) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (m n : ℕ) :
    track hS A z hz (d*m+n) =
      track hS A (z^((p^d)^m)) (norm_step hz _) n * track hS A z hz (d*m) := by
  induction n with
  | zero => rw [Nat.add_zero,track, Matrix.one_mul]
  | succ n ih =>
    rw [← Nat.add_assoc,track,track,ih, Matrix.mul_assoc,periodic h m n]
    refine congrArg (fun M => M * (track hS A (z^((p^d)^m)) (norm_step hz _) n *
      track hS A z hz (d*m))) ?_
    have he : z^(p^(d*m+n)) = (z^((p^d)^m))^(p^n) := by
      rw [pow_add,pow_mul p d,pow_mul]
    ext i j
    simp only [Matrix.map_apply]
    congr 2

lemma eval_next (hR : 1 < R.1) (hrad : R.pow (p^d) = S.pow p)
    (hS : 1 < S.1) {A : ℕ → Matrix ι ι (TateDisk p S)}
    (h : ∀ i, A (i+d) = A i) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (m : ℕ) :
    track hS A z hz (d*(m+1)) =
      (pathProd hR hrad A d le_rfl).map
        (TateDisk.eval (z^((p^d)^m)) ((norm_step hz _).trans hR.le)) *
        track hS A z hz (d*m) := by
  rw [Nat.mul_succ, track_join hS h z hz m d, eval_steps hR hrad hS A _ (norm_step hz _)]

end Kl3Mill.Group
end
