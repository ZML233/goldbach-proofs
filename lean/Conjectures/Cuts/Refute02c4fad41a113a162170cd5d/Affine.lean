import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Dispatch

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP.Search

variable (S : Search)

theorem found (hK : S.last+3 < S.K) (n : ℕ) (s : Store)
    (h : trial (s 0) (s 1 + n) = 0) : S.sys.Stops (S.enc 0 s) := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    obtain ⟨t, path, h0, h1, h2⟩ := S.round s
    apply (S.pass path).1
    have ha := S.check
    have ht := S.dispatchTest (by omega) S.test t
    apply (Affine.Pass.one (S.live (by omega) t) ht).1
    by_cases e : t 2 = 0
    · rw [ite_eq_left e]
      apply (Affine.Pass.one (S.live (by omega) t) (S.halt (by omega) S.stop t)).1
      exact ⟨0, .stop (Nat.zero_mod _)⟩
    · rw [ite_eq_right e]
      apply (Affine.Pass.one (S.live (by omega) t) (S.inc ha S.next t)).1
      cases n with
      | zero => exact False.elim (e (h2.trans h))
      | succ m =>
        apply ih m (by omega)
        simpa [up, put, h0, h1, Nat.add_assoc, Nat.add_comm 1] using h

theorem needed (n : ℕ) (s : Store) (h : S.sys.Hit (S.enc 0 s) n) :
    ∃ d, trial (s 0) d = 0 := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    obtain ⟨t, path, h0, _, h2⟩ := S.round s
    obtain ⟨m, hm, hh⟩ := (S.pass path).2 n h
    by_cases e : t 2 = 0
    · exact ⟨s 1, h2.symm.trans e⟩
    have ha := S.check
    obtain ⟨l, hl, h'⟩ := hh.tail (S.live (by omega) _)
    rw [S.dispatchTest (by omega) S.test, ite_eq_right e] at h'
    obtain ⟨j, hj, hj'⟩ := h'.tail (S.live ha _)
    rw [S.inc ha S.next] at hj'
    obtain ⟨d, hd⟩ := ih j (by omega) (up t 1) hj'
    exact ⟨d, by simpa [up, put, h0] using hd⟩

theorem halting (hK : S.last+3 < S.K) (x : ℕ) :
    S.sys.Stops (S.K * 2^x + 1) ↔ ∃ d, trial x d = 0 := by
  have e : S.enc 0 (init x) = S.K * 2^x + 1 := by
    rw [enc, pack_init (N:=S.bound) (by unfold bound; omega)]
  rw [← e]
  constructor
  · rintro ⟨n, h⟩
    exact S.needed n (init x) h
  · rintro ⟨d, h⟩
    exact S.found hK d (init x) (by simpa [init] using h)

theorem universal : ∃ (A : Affine) (K : ℕ), ∀ x : ℕ,
    A.Stops (K * 2^x + 1) ↔ ∃ d, trial x d = 0 := by
  obtain ⟨S, hS⟩ := search_exists
  exact ⟨S.sys, S.K, S.halting hS⟩

end ThreePCP.Search
