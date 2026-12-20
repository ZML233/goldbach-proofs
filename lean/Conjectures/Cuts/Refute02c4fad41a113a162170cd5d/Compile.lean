import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Registers

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

theorem fill {k m : ℕ} {fs : Fin m → Store → ℕ}
    (hc : ∀ i, Calculates (k + i.val) (fs i))
    (he : ∀ i s t, Agree k s t → fs i t = fs i s) :
    ∃ c, ∀ s, ∃ t, Run c s t ∧ Agree k s t ∧ ∀ i : Fin m, t (k + i.val) = fs i s := by
  induction m with
  | zero => exact ⟨.skip, fun s => ⟨s, .skip s, fun _ _ => rfl, fun i => Fin.elim0 i⟩⟩
  | succ m ih =>
    obtain ⟨c, c_run⟩ := ih (fs:=fun i => fs i.castSucc)
      (fun i => hc i.castSucc) (fun i => he i.castSucc)
    obtain ⟨d, d_run⟩ := hc (Fin.last m)
    refine ⟨.seq c d, fun s => ?_⟩
    obtain ⟨t, ht, at₁, eq₁⟩ := c_run s
    obtain ⟨u, hu, au, eq₂⟩ := d_run t
    change Agree (k + m) t u at au
    refine ⟨u, .seq ht hu, fun l hl => (au l (by omega)).trans (at₁ l hl), ?_⟩
    intro i
    refine Fin.lastCases (motive:=fun i => u (k + i.val) = fs i s)
      (eq₂.trans (he _ s t at₁)) (fun r => ?_) i
    exact (au (k+r.val) (by omega)).trans (eq₁ r)

theorem compose {k m : ℕ} {fs : Fin m → Store → ℕ} (f : List.Vector ℕ m → ℕ)
    (hc : ∀ i, Calculates (k + i.val) (fs i))
    (he : ∀ i s t, Agree k s t → fs i t = fs i s)
    (hf : Calculates (k+m) (fun s => f (.ofFn fun i => s (k + i.val)))) :
    Calculates k (fun s => f (.ofFn fun i => fs i s)) := by
  obtain ⟨c, c_run⟩ := fill hc he
  obtain ⟨d, d_run⟩ := hf
  by_cases hm : m = 0
  · subst m
    refine ⟨d, fun s => ?_⟩
    obtain ⟨t, ht, at₁, eq₁⟩ := d_run s
    exact ⟨t, ht, at₁, eq₁.trans (congrArg f (congrArg List.Vector.ofFn (funext fun i => Fin.elim0 i)))⟩
  refine ⟨.seq c (.seq d (copy (k+m) k (k+m+1))), fun s => ?_⟩
  obtain ⟨t, ht, at₁, eq₁⟩ := c_run s
  obtain ⟨u, hu, au, eq₂⟩ := d_run t
  obtain ⟨v, hv, vk, vr⟩ := run_copy (i:=k+m) (j:=k) (b:=k+m+1)
    (by omega) (by omega) (by omega) u
  refine ⟨v, .seq ht (.seq hu hv), ?_, ?_⟩
  · intro l hl
    exact (vr l (by omega) (by omega)).trans ((au l (by omega)).trans (at₁ l hl))
  · exact vk.trans (eq₂.trans (congrArg f (congrArg List.Vector.ofFn (funext eq₁))))

theorem iterate {k j : ℕ} (hj : j < k)
    {base : Store → ℕ} {step : Store → ℕ → ℕ → ℕ}
    (hb : Calculates k base)
    (hs : Calculates (k+3) (fun s => step s (s (k+1)) (s k)))
    (he : ∀ s t, Agree k s t → step t = step s) :
    Calculates k (fun s => Nat.rec (base s) (step s) (s j)) := by
  obtain ⟨b, b_run⟩ := hb
  obtain ⟨c, c_run⟩ := hs
  let body := Cmd.seq c (.seq (copy (k+3) k (k+4)) (.seq (.inc (k+1)) (.dec (k+2))))
  let loop := Cmd.loop (k+2) body
  have iterate_loop (s : Store) (n : ℕ) (m : ℕ) (t : Store)
      (ha : Agree k s t) (hc : t (k+2) = n) (hi : t (k+1) = m)
      (hv : t k = Nat.rec (base s) (step s) m) :
      ∃ u, Run loop t u ∧ Agree k s u ∧ u k = Nat.rec (base s) (step s) (m+n) := by
    induction n generalizing m t with
    | zero => exact ⟨t, .stop hc, ha, hv⟩
    | succ n ih =>
      obtain ⟨u, hu, au, uk⟩ := c_run t
      obtain ⟨v, hv', vk, vr⟩ := run_copy (i:=k+3) (j:=k) (b:=k+4)
        (by omega) (by omega) (by omega) u
      let w := down (up v (k+1)) (k+2)
      have hw : Run body t w := .seq hu (.seq hv' (.seq (.inc _ _) (.dec _ _)))
      have aw : Agree k s w := by
        intro i h
        simpa [w, up, down, put, show i ≠ k+1 by omega, show i ≠ k+2 by omega]
          using (vr i (by omega) (by omega)).trans ((au i (by omega)).trans (ha i h))
      have wc : w (k+2) = n := by
        simp [w, up, down, put, vr (k+2) (by omega) (by omega), au (k+2) (by omega), hc]
      have wi : w (k+1) = m+1 := by
        simp [w, up, down, put, vr (k+1) (by omega) (by omega), au (k+1) (by omega), hi]
      have wv : w k = Nat.rec (base s) (step s) (m+1) := by
        simp [w, up, down, put, vk, uk, he s t ha, hi, hv]
      obtain ⟨z, hz, az, zk⟩ := ih (m+1) w aw wc wi wv
      rw [show m+1+n = m+(n+1) by omega] at zk
      exact ⟨z, .more (by omega) hw hz, az, zk⟩
  refine ⟨.seq b (.seq (clear (k+1)) (.seq (copy j (k+2) (k+3)) loop)), fun s => ?_⟩
  obtain ⟨t, ht, at₁, tk⟩ := b_run s
  obtain ⟨u, hu, uc, ur⟩ := run_copy (i:=j) (j:=k+2) (b:=k+3)
    (by omega) (by omega) (by omega) (put t (k+1) 0)
  have au : Agree k s u := by
    intro l hl
    rw [ur l (by omega) (by omega)]
    simp [put, show l ≠ k+1 by omega, at₁ l hl]
  have ui : u (k+1) = 0 := by rw [ur (k+1) (by omega) (by omega)]; simp [put]
  have uk : u k = base s := by rw [ur k (by omega) (by omega)]; simp [put, tk]
  have uc' : u (k+2) = s j := by rw [uc]; simp [put, show j ≠ k+1 by omega, at₁ j hj]
  obtain ⟨v, hv, av, vk⟩ := iterate_loop s (s j) 0 u au uc' ui uk
  rw [Nat.zero_add] at vk
  exact ⟨v, .seq ht (.seq (run_clear _ _) (.seq hu hv)), av, vk⟩

end ThreePCP
