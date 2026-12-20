import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range

private lemma hpz44m_radix_aux (H : ℕ) :
    ∀ n x : ℕ,
      let W := fun y : ℕ => 2 * min y H - min y (2 * H)
      (∑ j ∈ Finset.range n, (n - j) * W (x - j * H)) +
        min x ((n + 1) * H) = (n + 1) * min x H := by
  intro n
  induction n with
  | zero =>
    intro x
    simp
  | succ n ih =>
    intro x
    dsimp only
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ k ∈ Finset.range n,
            (n + 1 - (k + 1)) * (2 * min (x - (k + 1) * H) H - min (x - (k + 1) * H) (2 * H)) =
        ∑ k ∈ Finset.range n,
            (n - k) * (2 * min (x - H - k * H) H - min (x - H - k * H) (2 * H)) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      have h1 : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
      have h2 : x - (k + 1) * H = x - H - k * H := by
        rw [Nat.sub_sub, Nat.add_mul, Nat.one_mul, Nat.add_comm H]
      rw [h1, h2]
    rw [hshift]
    have hih := ih (x - H)
    dsimp only at hih
    have hW :
        (2 * min x H - min x (2 * H)) + min (x - H) H = min x H := by
      omega
    have hW' :
        (n + 1) * (2 * min x H - min x (2 * H)) + (n + 1) * min (x - H) H =
          (n + 1) * min x H := by
      rw [← Nat.mul_add, hW]
    have hmin :
        min (x - H) ((n + 1) * H) + min x H = min x ((n + 1 + 1) * H) := by
      have hle : (n + 1) * H + H = (n + 1 + 1) * H := (Nat.succ_mul (n + 1) H).symm
      omega
    have hstep : (n + 1) * min x H + min x H = (n + 1 + 1) * min x H :=
      (Nat.succ_mul (n + 1) (min x H)).symm
    simp only [Nat.zero_mul, Nat.sub_zero]
    omega

theorem Conjectures.Goldbach.Hpz44mRadix : (by
  classical
  exact
    ∀ (x H m : ℕ), 0 < H → 2 ≤ m →
      let W := fun y : ℕ => 2 * min y H - min y (2*H)
      (∑ j ∈ Finset.range (m-1), (m-1-j)*W (x-j*H)) +
        min x (m*H) = m * min x H) := by
  intro x H m _ hm
  have hm' : m - 1 + 1 = m := by omega
  have h := hpz44m_radix_aux H (m - 1) x
  simpa [hm'] using h
