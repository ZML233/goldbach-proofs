import Conjectures.LonelyRunner.TopHalfBlockGapAndFullPeriodGcd.Budget
import Conjectures.LonelyRunner.TopHalfBlockGapAndFullPeriodGcd.TopEnds

open LRTop

theorem Conjectures.LonelyRunner.TopHalfBlockGapAndFullPeriodGcd : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  let PrimIntLRC : ℕ → Prop := fun M =>
    ∀ w : Fin (M - 1) → ℕ, StrictMono w → (∀ k : Fin (M - 1), 0 < w k) →
      Finset.univ.gcd w = 1 →
      ∃ t : ℝ, 0 < t ∧ ∀ k : Fin (M - 1), 1 / (M : ℝ) ≤ ρ ((w k : ℝ) * t)
  exact
    ∀ (n : ℕ), 2 ≤ n →
    let N : ℕ := n + 1
    (∀ M : ℕ, 2 ≤ M → M ≤ n → PrimIntLRC M) →
    ∀ w : Fin n → ℕ, StrictMono w → (∀ j : Fin n, 0 < w j) →
      (∀ (prev last : Fin n), prev.val + 1 = last.val → (∀ j : Fin n, j ≤ last) →
        n * w prev ≤ w last →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) ∧
      (∀ (k : ℕ) (k_prev : Fin n), 1 ≤ k → k < n → n ≤ 2 * k → k_prev.val + 1 = k →
        (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => k ≤ j.val),
          (1 : ℝ) / (w j : ℝ)) <
        (((n : ℝ) - (k : ℝ)) * (2 * (k : ℝ) - (n : ℝ) + 1)) /
          (((k : ℝ) + 1) * (N : ℝ) * (w k_prev : ℝ)) →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t)) ∧
      (∀ (k : ℕ) (k_prev : Fin n), 1 ≤ k → k < n → k_prev.val + 1 = k →
        (k + 1) * N * w k_prev ≤
          2 * (n - k) *
            ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n => k ≤ j.val)).gcd w →
        ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, 1 / (N : ℝ) ≤ ρ ((w j : ℝ) * t))) := by
  classical
  dsimp only
  intro n hn IH w hw hp
  let N := n+1
  change (∀ M, 2 ≤ M → M ≤ n → Prim M) at IH
  have finish (t : ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / ((n:ℝ)+1) ≤ rho ((w i:ℝ)*t)) :
      ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (N:ℝ) ≤ rho ((w i:ℝ)*t) := by simpa [N] using t
  refine ⟨?_, ?_, ?_⟩
  · intro prev last hstep hlast gap
    obtain ⟨a,b,ha,hlen,low⟩ := bottomInterval (by omega : 0<last.val) last.isLt IH w hw hp prev hstep
    exact finish (end_one hn w hp prev last hstep hlast gap a b ha hlen low)
  · intro k kp hk kn h2 hkp cut
    obtain ⟨a,b,ha,hlen,low⟩ := bottomInterval hk kn IH w hw hp kp hkp
    have bound : (∑i : Fin (n-k), (1:ℝ)/w (top kn.le i)) <
        (((n:ℝ)-k)*(2*(k:ℝ)-n+1))/(((k:ℝ)+1)*((n:ℝ)+1)*(w kp:ℝ)) := by
      rw [topSum]; simpa [N] using cut
    by_cases hm : 2 ≤ n-k
    · exact finish (budgetSafe hk kn h2 hm w hp kp a b ha hlen low bound)
    · have nk : k+1=n := by omega
      let l : Fin n := ⟨k,kn⟩
      have last (i : Fin n) : i ≤ l := by change i.val ≤ k; omega
      have eq : (Finset.univ : Finset (Fin n)).filter (fun j : Fin n => k ≤ j.val) = {l} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact Fin.ext (by change i.val = k; omega)
        · rintro rfl; exact le_rfl
      rw [eq,Finset.sum_singleton] at cut
      have ek : (k:ℝ)+1=n := by exact_mod_cast nk
      have wpos : 0<(w kp:ℝ) := by exact_mod_cast hp kp
      have lpos : 0<(w l:ℝ) := by exact_mod_cast hp l
      have den : 0<((k:ℝ)+1)*((n:ℝ)+1)*(w kp:ℝ) := by positivity
      have cut' : 1/(w l:ℝ) < (k:ℝ)/(((k:ℝ)+1)*((n:ℝ)+1)*(w kp:ℝ)) := by
        simpa only [N,Nat.cast_add,Nat.cast_one,show (n:ℝ)-k=1 by linarith,
          show 2*(k:ℝ)-n+1=k by linarith,one_mul] using cut
      have raw := (div_lt_div_iff₀ lpos den).mp cut'
      have gr : (n:ℝ)*w kp ≤ w l := by
        by_contra! bad
        have h := mul_le_mul_of_nonneg_left bad.le (show (0:ℝ)≤k by positivity)
        rw [ek] at raw
        nlinarith [mul_pos (show 0<(n:ℝ) by positivity) wpos,
          mul_nonneg (show 0 ≤ (n:ℝ)*w kp by positivity) (show 0 ≤ (n:ℝ)-k by linarith)]
      exact finish (end_one hn w hp kp l hkp last (by exact_mod_cast gr) a b ha hlen low)
  · intro k kp hk kn hkp gap
    obtain ⟨a,b,ha,hlen,low⟩ := bottomInterval hk kn IH w hw hp kp hkp
    exact finish (end_three w hw hp (fun _ hd dn v vi vp => unitSafe hd dn IH v vi vp)
      k kp hk kn gap a b ha hlen low)
