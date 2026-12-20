import Mathlib


theorem Conjectures.Goldbach.Hpz39vExcess : (by
  classical
  exact
    ∀ (P Q M S : Finset ℕ) (w U : ℕ → ℕ) (t b c : ℕ),
      0 < b → (∀ m ∈ M, 0 < m ∧ b ∣ m) →
      (∀ x ∈ P, ∀ y ∈ Q, x + y ∈ S) →
      let F := fun s : ℕ => ((P ×ˢ Q).filter (fun z => z.1 + z.2 = s)).card
      let H := fun m : ℕ => ((P ×ˢ Q).filter (fun z => (z.1 + z.2) % m = t % m)).card
      let V := fun s : ℕ => ∑ m ∈ M, if s % m = t % m then w m else 0
      (∀ s ∈ S, s ≠ t → F s ≤ U s) → c ≤ V t →
      (∑ m ∈ M, w m * H m) ≤ c * H b +
        (∑ s ∈ S.erase t, U s * (V s - c)) + (V t - c) * F t) := by
  classical
  intro P Q M S w U t b c hb hm hS F H V hU hc
  let W := P ×ˢ Q
  let val (z : ℕ × ℕ) := z.1 + z.2
  let mark (s : ℕ) := if s % b = t % b then 1 else 0
  have hfiber (g : ℕ → ℕ) : (∑ z ∈ W, g (val z)) = ∑ s ∈ S, F s * g s := by
    have hv (z : ℕ × ℕ) (hz : z ∈ W) : val z ∈ S := by
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp hz
      exact hS z.1 hp z.2 hq
    calc
      _ = ∑ s ∈ S, ∑ z ∈ W.filter (fun z => val z = s), g s :=
        (Finset.sum_fiberwise_of_maps_to' hv g).symm
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, F, W, val]
  have hmass : (∑ m ∈ M, w m * H m) = ∑ s ∈ S, F s * V s := by
    calc
      _ = ∑ m ∈ M, ∑ z ∈ W, (if val z % m = t % m then w m else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_filter (s := W) (fun z => val z % m = t % m) (fun _ => w m)]
        simp [H, W, val, Nat.mul_comm]
      _ = ∑ z ∈ W, V (val z) := Finset.sum_comm
      _ = _ := hfiber V
  have hH : H b = ∑ s ∈ S, F s * mark s := by
    calc
      _ = ∑ z ∈ W, mark (val z) := by
        change H b = ∑ z ∈ W, (if val z % b = t % b then 1 else 0)
        rw [← Finset.sum_filter (s := W) (fun z => val z % b = t % b) (fun _ => (1 : ℕ))]
        simp [H, W, val]
      _ = _ := hfiber mark
  have hbound (s : ℕ) : V s ≤ c * mark s + (V s - c) := by
    by_cases he : s % b = t % b
    · simp [mark, he]
      omega
    · have hz : V s = 0 := by
        unfold V
        apply Finset.sum_eq_zero
        intro m hm'
        have hn : s % m ≠ t % m := by
          intro h
          have h' : s ≡ t [MOD m] := h
          exact he (h'.of_dvd (hm m hm').2)
        simp [hn]
      simp [hz, mark, he]
  have hsum :
      (∑ m ∈ M, w m * H m) ≤ c * H b + ∑ s ∈ S, F s * (V s - c) := by
    rw [hmass]
    calc
      _ ≤ ∑ s ∈ S, F s * (c * mark s + (V s - c)) :=
        Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (hbound s)
      _ = ∑ s ∈ S, (c * (F s * mark s) + F s * (V s - c)) := by
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hH]
  have hOff :
      (∑ s ∈ S.erase t, F s * (V s - c)) ≤ ∑ s ∈ S.erase t, U s * (V s - c) := by
    apply Finset.sum_le_sum
    intro s hs
    have hs' := Finset.mem_erase.mp hs
    exact Nat.mul_le_mul_right _ (hU s hs'.2 hs'.1)
  apply hsum.trans
  by_cases ht : t ∈ S
  · rw [← Finset.sum_erase_add S (fun s => F s * (V s - c)) ht, ← Nat.add_assoc,
      Nat.mul_comm (F t) (V t - c)]
    exact Nat.add_le_add_right (Nat.add_le_add_left hOff _) _
  · rw [Finset.erase_eq_of_notMem ht] at hOff ⊢
    exact (Nat.add_le_add_left hOff _).trans (Nat.le_add_right _ _)

