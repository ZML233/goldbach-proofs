import Mathlib

theorem Conjectures.CenterManuscripts.EpsShiftBijection : (by
  classical
  exact ∀ (N : ℕ) (w : ℕ → ℕ), Set.BijOn (fun p : ℕ × ℕ => (p.1,p.2-p.1)) {p | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ N ∧ p.1+w p.1=p.2+w p.2} {q | 1 ≤ q.1 ∧ 0 < q.2 ∧ q.1+q.2 ≤ N ∧ w q.1=q.2+w (q.1+q.2)}) := by
  intro N w
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ hp
    change 1 ≤ a ∧ a < b ∧ b ≤ N ∧ a + w a = b + w b at hp
    obtain ⟨ha, hab, hb, hw⟩ := hp
    change 1 ≤ a ∧ 0 < b-a ∧ a+(b-a) ≤ N ∧ w a = b-a + w (a+(b-a))
    rw [Nat.add_sub_of_le hab.le]
    exact ⟨ha, by omega, hb, by omega⟩
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
    have hab : a < b := hp.2.1
    have hcd : c < d := hq.2.1
    change (a, b-a) = (c, d-c) at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (by change b = d; omega)
  · rintro ⟨a, h⟩ hq
    change 1 ≤ a ∧ 0 < h ∧ a+h ≤ N ∧ w a = h + w (a+h) at hq
    obtain ⟨ha, hh, hn, hw⟩ := hq
    refine ⟨(a, a+h), ⟨ha, by change a < a+h; omega, hn, ?_⟩, ?_⟩
    · change a + w a = a+h + w (a+h)
      omega
    · change (a, a+h-a) = (a, h)
      simp
