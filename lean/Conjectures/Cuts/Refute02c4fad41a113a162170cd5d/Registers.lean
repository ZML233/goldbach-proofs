import Mathlib.Computability.Primrec.List

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

abbrev Store := ℕ → ℕ

inductive Cmd
  | skip
  | inc (i : ℕ)
  | dec (i : ℕ)
  | seq (p q : Cmd)
  | loop (i : ℕ) (p : Cmd)

def put (s : Store) (i x : ℕ) : Store := fun j => if j = i then x else s j
def up (s : Store) (i : ℕ) := put s i (s i + 1)
def down (s : Store) (i : ℕ) := put s i (s i - 1)

inductive Run : Cmd → Store → Store → Prop
  | skip (s : Store) : Run .skip s s
  | inc (s : Store) (i : ℕ) : Run (.inc i) s (up s i)
  | dec (s : Store) (i : ℕ) : Run (.dec i) s (down s i)
  | seq {s t u : Store} {p q : Cmd} : Run p s t → Run q t u → Run (.seq p q) s u
  | stop {s : Store} {i : ℕ} {p : Cmd} : s i = 0 → Run (.loop i p) s s
  | more {s t u : Store} {i : ℕ} {p : Cmd} :
      s i ≠ 0 → Run p s t → Run (.loop i p) t u → Run (.loop i p) s u

def clear (i : ℕ) := Cmd.loop i (.dec i)

theorem run_clear (i : ℕ) (s : Store) : Run (clear i) s (put s i 0) := by
  generalize e : s i = n
  induction n generalizing s with
  | zero =>
    have h : put s i 0 = s := by
      funext j
      by_cases hj : j = i <;> simp [put, hj, e]
    rw [h]
    exact .stop e
  | succ n ih =>
    have h := ih (down s i) (by simp [down, put, e])
    have he : put (down s i) i 0 = put s i 0 := by
      funext j
      by_cases hj : j = i <;> simp [put, down, hj]
    rw [he] at h
    exact .more (by omega) (.dec s i) h

def send (i j b : ℕ) := Cmd.loop i (.seq (.dec i) (.seq (.inc j) (.inc b)))

theorem run_send {i j b : ℕ} (hij : i ≠ j) (hib : i ≠ b) (hjb : j ≠ b)
    (s : Store) : ∃ t, Run (send i j b) s t ∧ t i = 0 ∧
      t j = s j + s i ∧ t b = s b + s i ∧
      ∀ l, l ≠ i → l ≠ j → l ≠ b → t l = s l := by
  generalize e : s i = n
  induction n generalizing s with
  | zero => exact ⟨s, .stop e, e, rfl, rfl, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let u := up (up (down s i) j) b
    obtain ⟨t, ht, hi, hj, hb, hr⟩ := ih u (by simp [u, up, down, put, hib, hij, e])
    refine ⟨t, .more (by omega) (.seq (.dec s i) (.seq (.inc _ j) (.inc _ b))) ht, hi, ?_, ?_, ?_⟩
    · rw [hj]
      simp [u, up, down, put, hjb, Ne.symm hij, Nat.add_assoc, Nat.add_comm 1]
    · rw [hb]
      simp [u, up, down, put, Ne.symm hib, Ne.symm hjb, Nat.add_assoc, Nat.add_comm 1]
    · intro l h₁ h₂ h₃
      rw [hr l h₁ h₂ h₃]
      simp [u, up, down, put, h₁, h₂, h₃]

def copy (i j b : ℕ) : Cmd :=
  .seq (clear j) (.seq (clear b) (.seq (send i j b) (send b i (b+1))))

theorem run_copy {i j b : ℕ} (hij : i ≠ j) (hib : i < b) (hjb : j < b)
    (s : Store) : ∃ t, Run (copy i j b) s t ∧ t j = s i ∧
      ∀ l < b, l ≠ j → t l = s l := by
  obtain ⟨u, hu, ui, uj, ub, ur⟩ :=
    run_send hij (ne_of_lt hib) (ne_of_lt hjb) (put (put s j 0) b 0)
  obtain ⟨t, ht, _, ti, _, tr⟩ :=
    run_send (i:=b) (j:=i) (b:=b+1) (by omega) (by omega) (by omega) u
  refine ⟨t, .seq (run_clear j s) (.seq (run_clear b _) (.seq hu ht)), ?_, ?_⟩
  · rw [tr j (by omega) (by omega) (by omega), uj]
    simp [put, hij, ne_of_lt hib, ne_of_lt hjb]
  · intro l hl hlj
    by_cases hli : l = i
    · subst l
      rw [ti, ui, ub]
      simp [put, hij, ne_of_lt hib]
    · rw [tr l (by omega) hli (by omega), ur l hli hlj (by omega)]
      simp [put, hlj, ne_of_lt hl]

def Agree (k : ℕ) (s t : Store) := ∀ i < k, t i = s i

def Calculates (k : ℕ) (f : Store → ℕ) :=
  ∃ c, ∀ s, ∃ t, Run c s t ∧ Agree k s t ∧ t k = f s

theorem Calculates.copy {k i : ℕ} (hi : i < k) : Calculates k (fun s => s i) := by
  refine ⟨ThreePCP.copy i k (k + 1), fun s => ?_⟩
  obtain ⟨t, ht, htk, hr⟩ := run_copy (i:=i) (j:=k) (b:=k+1) (by omega) (by omega) (by omega) s
  exact ⟨t, ht, fun l hl => hr l (by omega) (by omega), htk⟩

theorem Calculates.succ {k : ℕ} {f : Store → ℕ} (hf : Calculates k f) :
    Calculates k (fun s => (f s).succ) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨.seq c (.inc k), fun s => ?_⟩
  obtain ⟨t, ht, hr, hk⟩ := hc s
  refine ⟨_, .seq ht (.inc _ k), fun l hl => ?_, ?_⟩
  · simp [up, put, ne_of_lt hl, hr l hl]
  · simp [up, put, hk]

end ThreePCP
