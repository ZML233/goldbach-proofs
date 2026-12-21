import Mathlib


theorem Conjectures.Goldbach.RoughSignedExcessReturn : (by
  classical
  exact ∀ (Y E : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (a b c δ : ℝ),
    let I := fun N : ℕ => (Finset.Ico 2 N).filter (fun n => (N - n).Prime)
    let hit := fun N n : ℕ =>
      ¬ n.Prime ∧ n.minFac ^ 3 < N ∧ N ≤ n.minFac ^ 4
    let G := fun N : ℕ => (((I N).filter Nat.Prime).card : ℝ)
    let H := fun N : ℕ => (((I N).filter (hit N)).card : ℝ)
    let W := fun N : ℕ => ∑ n ∈ I N, w N n
    let B := fun N : ℕ => ∑ n ∈ I N,
      max (0 : ℝ) (w N n - (if n.Prime then 1 else 0) - (if hit N n then 1 else 0))
    let ev := fun P : ℕ → Prop => ∃ M : ℕ, ∀ N : ℕ, M ≤ N → Even N → P N
    let low := fun (f : ℕ → ℝ) (x : ℝ) =>
      ∀ ε : ℝ, 0 < ε → ev (fun N => (x - ε) * Y N ≤ f N)
    let up := fun (f : ℕ → ℝ) (x : ℝ) =>
      ∀ ε : ℝ, 0 < ε → ev (fun N => f N ≤ (x + ε) * Y N)
    0 < δ → δ ≤ a - b - c →
    ev (fun N => 0 < Y N) →
    low (fun N => W N - E N) a →
    up B 0 →
    up (fun N => -(E N)) b →
    up H c →
    low G δ ∧ ev (fun N => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N)) := by
  classical
  intro Y E w a b c δ I hit G H W B ev low up hδ hd hY hw hb he hh
  obtain ⟨M, hM⟩ := hY
  have balance (N : ℕ) : W N ≤ G N + H N + B N := by
    have key (P : ℕ → Prop) [DecidablePred P] :
        (((I N).filter P).card : ℝ) = ∑ n ∈ I N, if P n then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    dsimp only [W, G, H, B]
    rw [key Nat.Prime, key (hit N), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro n _
    linarith [le_max_right (0 : ℝ)
      (w N n - (if n.Prime then 1 else 0) - (if hit N n then 1 else 0))]
  have main : low G δ := by
    intro ε hε
    have hp : 0 < ε / 4 := by positivity
    obtain ⟨i, hi⟩ := hw _ hp
    obtain ⟨j, hj⟩ := hb _ hp
    obtain ⟨k, hk⟩ := he _ hp
    obtain ⟨l, hl⟩ := hh _ hp
    refine ⟨M+i+j+k+l, ?_⟩
    intro N hN hn
    have hpos := hM N (by omega) hn
    linarith [mul_le_mul_of_nonneg_right hd hpos.le, balance N,
      hi N (by omega) hn, hj N (by omega) hn, hk N (by omega) hn, hl N (by omega) hn]
  refine ⟨main, ?_⟩
  obtain ⟨i, hi⟩ := main (δ/2) (by positivity)
  refine ⟨M+i, ?_⟩
  intro N hN hn
  have pos : 0 < G N := lt_of_lt_of_le
    (mul_pos (by linarith : 0 < δ-δ/2) (hM N (by omega) hn)) (hi N (by omega) hn)
  have cnt : 0 < ((I N).filter Nat.Prime).card := by
    dsimp only [G] at pos
    exact_mod_cast pos
  obtain ⟨p,hp⟩ := Finset.card_pos.mp cnt
  rcases Finset.mem_filter.mp hp with ⟨h, hprime⟩
  rcases Finset.mem_filter.mp h with ⟨hr,hq⟩
  exact ⟨p,N-p,hprime,hq, Nat.add_sub_of_le (Finset.mem_Ico.mp hr).2.le⟩
