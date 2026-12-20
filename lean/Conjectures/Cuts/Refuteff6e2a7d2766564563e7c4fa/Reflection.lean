import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Core

namespace GN06

variable {n x i b : ℕ} {inc : Bool}

theorem Valid.le_n (hx : Valid n x) : x ≤ n := by
  unfold Valid at hx
  omega

theorem Valid.reflect (hx : Valid n x) (he : Even n) : Valid n (n - x) := by
  rw [Nat.even_iff] at he
  unfold Valid at *
  omega

theorem Good.reflect (hg : Good n x) (hx : Valid n x) : Good n (n - x) := by
  exact ⟨hg.2, by rw [Nat.sub_sub_self hx.le_n]; exact hg.1⟩

theorem Valid.jump (hx : Valid n x) (i : ℕ) : Valid n (GN06.jump n x i) := by
  have guard (y z : ℕ) :
      Valid n (if z.Prime ∨ ¬ Valid n y then x else y) := by
    split
    · exact hx
    · rename_i h
      exact of_not_not (fun hy => h (.inr hy))
  exact guard _ _

/-- Swap the chosen side and direction, keeping the choice of offset. -/
def reflectCmd (i : ℕ) : ℕ :=
  if i < 4 then (if i % 4 < 2 then i + 6 else i + 2)
  else (if i % 4 < 2 then i - 2 else i - 6)

theorem reflectCmd_spec (hi : i < 8) :
    reflectCmd i < 8 ∧ (reflectCmd i < 4 ↔ ¬ i < 4) ∧
    (reflectCmd i % 4 < 2 ↔ ¬ i % 4 < 2) ∧ reflectCmd i % 2 = i % 2 := by
  unfold reflectCmd
  split_ifs <;> omega

theorem jump_reflect (he : Even n) (hx : Valid n x) (hi : i < 8) :
    jump n (n - x) (reflectCmd i) = n - jump n x i := by
  obtain ⟨_, side, dir, parity⟩ := reflectCmd_spec hi
  have guard (y y' z : ℕ) (h : Valid n y ∨ Valid n y' → y + y' = n) :
      (if z.Prime ∨ ¬ Valid n y' then n - x else y') =
      n - (if z.Prime ∨ ¬ Valid n y then x else y) := by
    have hv : Valid n y' ↔ Valid n y := by
      constructor
      · intro hy'
        have hsum := h (.inr hy')
        rw [show y = n - y' by omega]
        exact hy'.reflect he
      · intro hy
        have hsum := h (.inl hy)
        rw [show y' = n - y by omega]
        exact hy.reflect he
    simp only [hv]
    split
    · rfl
    · rename_i h'
      have hsum := h (.inl (of_not_not (fun hy => h' (.inr hy))))
      omega
  simp only [jump, side, dir, parity, Nat.sub_sub_self hx.le_n, ite_not]
  apply guard
  unfold Valid at *
  by_cases h : i % 4 < 2
  · rw [ite_eq_left h, ite_eq_left h]
    omega
  · rw [ite_eq_right h, ite_eq_right h]
    omega

theorem Can.reflect (hc : Can n inc b x) (he : Even n) (hx : Valid n x) :
    Can n (!inc) b (n - x) := by
  induction b generalizing x with
  | zero => exact Good.reflect hc hx
  | succ b ih =>
    rw [Can] at hc ⊢
    rcases hc with hg | ⟨i, hi, ht, hc⟩
    · exact .inl (hg.reflect hx)
    refine .inr ⟨reflectCmd i, (reflectCmd_spec hi).1, ?_⟩
    rw [jump_reflect he hx hi]
    refine ⟨?_, ih hc (hx.jump i)⟩
    have := hx.le_n
    have := (hx.jump i).le_n
    cases inc <;> simp [Toward] at ht ⊢ <;> omega

theorem can_reflect_iff (he : Even n) (hx : Valid n x) :
    Can n inc b x ↔ Can n (!inc) b (n - x) := by
  constructor
  · exact fun hc => hc.reflect he hx
  · intro hc
    simpa only [Bool.not_not, Nat.sub_sub_self hx.le_n] using hc.reflect he (hx.reflect he)

theorem works_half_iff (he : Even n) :
    Works n b ↔ ∀ x, Valid n x → 2 * x ≤ n →
      Can n false b x ∨ Can n false b (n - x) := by
  constructor
  · intro hw x hx _
    rcases hw x hx with hc | hc
    · exact .inr (hc.reflect he hx)
    · exact .inl hc
  · intro hw x hx
    rw [can_reflect_iff he hx (inc := true)]
    by_cases hl : 2 * x ≤ n
    · exact (hw x hx hl).symm
    · have h := hw (n - x) (hx.reflect he) (by omega)
      rwa [Nat.sub_sub_self hx.le_n] at h

/-- A nontrivial step uses a composite side, whose least prime factor
is no larger than the square root of that side. -/
theorem jump_local_bound (hx : Valid n x) (i : ℕ) :
    jump n x i ≤ x + ((max x (n - x)).sqrt + 1) ∧
    x ≤ jump n x i + ((max x (n - x)).sqrt + 1) := by
  let z := if i < 4 then x else n - x
  let h := if i % 2 = 0 then z.minFac - 1 else z.minFac + 1
  let y := if i % 4 < 2 then x - h else x + h
  change (if z.Prime ∨ ¬ Valid n y then x else y) ≤ _ ∧
    x ≤ (if z.Prime ∨ ¬ Valid n y then x else y) + _
  split
  · omega
  · rename_i hg
    have hz : 0 < z ∧ z ≤ max x (n - x) := by
      unfold Valid at hx
      unfold z
      split <;> omega
    have hd : z.minFac ≤ (max x (n - x)).sqrt := by
      apply Nat.le_sqrt.mpr
      rw [← pow_two]
      exact (Nat.minFac_sq_le_self hz.1 (fun hp => hg (.inl hp))).trans hz.2
    unfold y h
    split_ifs <;> omega

theorem jump_displacement (hx : Valid n x) (i : ℕ) :
    jump n x i ≤ x + (n.sqrt + 1) ∧ x ≤ jump n x i + (n.sqrt + 1) := by
  have hb := jump_local_bound hx i
  have hm := Nat.sqrt_le_sqrt (max_le hx.le_n (Nat.sub_le n x))
  omega

/-- Applies also to paths with stalls or reversals. -/
theorem path_displacement {f : ℕ → ℕ} (h0 : Valid n (f 0))
    (hf : ∀ j < b, ∃ i < 8, f (j + 1) = jump n (f j) i) :
    Valid n (f b) ∧ f b ≤ f 0 + b * (n.sqrt + 1) ∧ f 0 ≤ f b + b * (n.sqrt + 1) := by
  induction b with
  | zero => exact ⟨h0, by simp⟩
  | succ b ih =>
    obtain ⟨hv, hu, hl⟩ := ih (fun j hj => hf j (by omega))
    obtain ⟨i, _, hi⟩ := hf b (by omega)
    rw [hi, Nat.succ_mul]
    have := jump_displacement hv i
    exact ⟨hv.jump i, by omega⟩

theorem Can.endpoint (hc : Can n inc b x) (hx : Valid n x) :
    ∃ p, Valid n p ∧ Good n p ∧ (if inc then x ≤ p else p ≤ x) ∧
      p ≤ x + b * (n.sqrt + 1) ∧ x ≤ p + b * (n.sqrt + 1) := by
  induction b generalizing x with
  | zero => exact ⟨x, hx, hc, by simp⟩
  | succ b ih =>
    rw [Can] at hc
    rcases hc with hg | ⟨i, _, ht, hc⟩
    · exact ⟨x, hx, hg, by simp⟩
    obtain ⟨p, hp, hg, hm, hu, hl⟩ := ih hc (hx.jump i)
    have hd := jump_displacement hx i
    refine ⟨p, hp, hg, ?_, ?_⟩
    · cases inc <;> simp [Toward] at ht hm ⊢ <;> omega
    · rw [Nat.succ_mul]
      omega

theorem Works.nearby (hw : Works n b) (hx : Valid n x) :
    ∃ p, Valid n p ∧ Good n p ∧
      p ≤ x + b * (n.sqrt + 1) ∧ x ≤ p + b * (n.sqrt + 1) := by
  rcases hw x hx with hc | hc <;>
    obtain ⟨p, hp, hg, _, hd⟩ := hc.endpoint hx <;> exact ⟨p, hp, hg, hd⟩

theorem Works.small_summand (hw : Works n b) (hn : 6 ≤ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ p ≤ 3 + b * (n.sqrt + 1) := by
  obtain ⟨p, hp, hg, hu, _⟩ := hw.nearby (x := 3) (by unfold Valid; omega)
  exact ⟨p, n - p, hg.1, hg.2, Nat.add_sub_of_le hp.le_n, hu⟩

theorem Works.balanced (hw : Works n b) (hn : 6 ≤ n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧
      p ≤ q ∧ q - p ≤ 2 + 2 * (b * (n.sqrt + 1)) := by
  let c := 1 + 2 * (n / 4)
  have hv : Valid n c := by unfold c Valid; omega
  obtain ⟨p, hp, hg, hu, hl⟩ := hw.nearby hv
  have hpn := hp.le_n
  unfold c at hu hl
  by_cases h : 2 * p ≤ n
  · exact ⟨p, n - p, hg.1, hg.2, by omega⟩
  · exact ⟨n - p, p, hg.2, hg.1, by omega⟩

/-- Valid ordered prime partitions of n, indexed by the first summand. -/
def primeSplitStarts (n : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (n - 3)).filter (fun p => p % 2 = 1 ∧ Good n p)

theorem mem_primeSplitStarts {p : ℕ} :
    p ∈ primeSplitStarts n ↔ Valid n p ∧ Good n p := by
  rw [primeSplitStarts, Finset.mem_filter, Finset.mem_Icc, Valid]
  exact ⟨fun ⟨⟨hl, hu⟩, ho, hg⟩ => ⟨⟨hl, hu, ho⟩, hg⟩,
         fun ⟨⟨hl, hu, ho⟩, hg⟩ => ⟨⟨hl, hu⟩, ho, hg⟩⟩

/-- Every consecutive block of r+1 odd starts can contribute at most
one start from our sample. Distinct sampled starts have disjoint windows. -/
theorem card_of_nearby {r : ℕ}
    (h : ∀ x, Valid n x → ∃ p, Valid n p ∧ Good n p ∧ p ≤ x + r ∧ x ≤ p + r) :
    ((n - 4) / 2 + r) / (r + 1) ≤ (primeSplitStarts n).card := by
  let m := ((n - 4) / 2 + r) / (r + 1)
  let a (j : ℕ) := 3 + 2 * (j * (r + 1))
  have hv (j : ℕ) (hj : j < m) : Valid n (a j) := by
    have ht := (Nat.mul_le_mul_right (r + 1) hj).trans
      (Nat.div_mul_le_self ((n - 4) / 2 + r) (r + 1))
    rw [Nat.succ_mul] at ht
    unfold Valid a
    omega
  have sample : ∀ j, ∃ p, j < m →
      p ∈ primeSplitStarts n ∧ p ≤ a j + r ∧ a j ≤ p + r := by
    intro j
    by_cases hj : j < m
    · obtain ⟨p, hp, hg, hd⟩ := h (a j) (hv j hj)
      exact ⟨p, fun _ => ⟨mem_primeSplitStarts.mpr ⟨hp, hg⟩, hd⟩⟩
    · exact ⟨0, fun he => (hj he).elim⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp sample
  have hlt {j k : ℕ} (hj : j < m) (hk : k < m) (hjk : j < k) : f j < f k := by
    have hu := (hf j hj).2.1
    have hl := (hf k hk).2.2
    have hs := Nat.mul_le_mul_right (r + 1) hjk
    rw [Nat.succ_mul] at hs
    unfold a at hu hl
    omega
  change m ≤ _
  rw [← Finset.card_range m]
  apply Finset.card_le_card_of_injOn f
  · exact fun j hj => (hf j (Finset.mem_range.mp hj)).1
  · intro j hj k hk hfk
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    rcases lt_trichotomy j k with hjk | hjk | hkj
    · exact ((hlt hj' hk' hjk).ne hfk).elim
    · exact hjk
    · exact ((hlt hk' hj' hkj).ne hfk.symm).elim

/-- The ceiling of (number of valid starts) / (radius + 1). -/
theorem Works.card_primeSplitStarts (hw : Works n b) :
    ((n - 4) / 2 + b * (n.sqrt + 1)) / (b * (n.sqrt + 1) + 1) ≤
    (primeSplitStarts n).card :=
  card_of_nearby (fun _ hx => hw.nearby hx)

end GN06
