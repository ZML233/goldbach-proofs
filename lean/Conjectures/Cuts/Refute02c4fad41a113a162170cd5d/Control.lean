import Conjectures.Cuts.Refute02c4fad41a113a162170cd5d.Search

/-
SPDX-License-Identifier: Apache-2.0
Mathematical construction adapted and formalized from Xu Cao and Wenxuan Xiao,
The Post Correspondence Problem Is Undecidable with Three Pairs (16 Dec 2026),
https://doi.org/10.5281/zenodo.25297734 (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/).
-/

namespace ThreePCP

inductive Op
  | inc (i next : ℕ)
  | dec (i next : ℕ)
  | test (i onZero pos : ℕ)
  | halt

def Op.reg : Op → ℕ
  | .inc i _ | .dec i _ | .test i _ _ => i
  | .halt => 0

def width : Cmd → ℕ
  | .seq p q => width p + width q
  | .loop _ p => 1 + width p
  | _ => 1

abbrev Program := ℕ → Op

def code : Cmd → ℕ → ℕ → Program
  | .skip, _, b => fun _ => .test 0 b b
  | .inc i, _, b => fun _ => .inc i b
  | .dec i, _, b => fun _ => .dec i b
  | .seq p q, a, b => fun j =>
      if j < a + width p then code p a (a + width p) j else code q (a + width p) b j
  | .loop i p, a, b => fun j =>
      if j = a then .test i b (a+1) else code p (a+1) a j

def Fits (f : Program) (p : Cmd) (a b : ℕ) :=
  ∀ i, a ≤ i → i < a + width p → f i = code p a b i

/-- A finite path certifies that every nonterminal address lies in range. -/
inductive Path (f : Program) (K : ℕ) : ℕ → Store → ℕ → Store → Prop
  | nil (a s) : Path f K a s a s
  | inc {a b i s} : a+1 < K → f a = .inc i b → Path f K a s b (up s i)
  | dec {a b i s} : a+1 < K → f a = .dec i b → Path f K a s b (down s i)
  | test {a b c i s} : a+1 < K → f a = .test i b c →
      Path f K a s (if s i = 0 then b else c) s
  | join {a b c s t u} : Path f K a s b t → Path f K b t c u → Path f K a s c u

theorem Run.path {p : Cmd} {s t : Store} (hr : Run p s t)
    (f : Program) (K a b : ℕ) (hk : a + width p < K) (hf : Fits f p a b) :
    Path f K a s b t := by
  induction hr generalizing a b with
  | skip s =>
    simp only [width] at hk hf
    have h : f a = Op.test 0 b b := hf a (le_refl _) (by simp [width])
    simpa using Path.test (s:=s) hk h
  | inc s i => exact .inc hk (hf a (le_refl _) (by simp [width]))
  | dec s i => exact .dec hk (hf a (le_refl _) (by simp [width]))
  | @seq s t u p q _ _ ih₁ ih₂ =>
    simp only [width] at hk
    refine .join (ih₁ a (a + width p) (by omega) ?_)
      (ih₂ (a + width p) b (by omega) ?_)
    · intro i lo hi
      rw [hf i lo (by simp only [width]; omega)]
      simp [code, hi]
    · intro i lo hi
      rw [hf i (by omega) (by simp only [width]; omega)]
      simp [code, not_lt.mpr lo]
  | @stop s i p h =>
    simp only [width] at hk
    have h₁ : f a = .test i b (a+1) := by
      rw [hf a (le_refl _) (by simp only [width]; omega)]
      simp [code]
    simpa [h] using Path.test (s:=s) (K:=K) (by omega) h₁
  | @more s t u i p h _ _ ih₁ ih₂ =>
    have h₀ := ih₂ a b hk hf
    simp only [width] at hk
    have h₁ : f a = .test i b (a+1) := by
      rw [hf a (le_refl _) (by simp only [width]; omega)]
      simp [code]
    have h₂ : Path f K a s (a+1) s := by
      simpa [h] using Path.test (s:=s) (K:=K) (by omega) h₁
    refine .join h₂ (.join (ih₁ (a+1) a (by omega) ?_) h₀)
    intro j lo hi
    rw [hf j (by omega) (by simp only [width]; omega)]
    simp [code, show j ≠ a by omega]

structure Search where
  f : Program
  K : ℕ
  hk : 2 ≤ K
  last : ℕ
  check : last+2 < K
  test : f last = .test 2 (last+2) (last+1)
  next : f (last+1) = .inc 1 0
  stop : f (last+2) = .halt
  round : ∀ s, ∃ t, Path f K 0 s last t ∧ t 0 = s 0 ∧ t 1 = s 1 ∧ t 2 = trial (s 0) (s 1)

theorem search_exists : ∃ M : Search, M.last + 3 < M.K := by
  obtain ⟨p, hp⟩ := search_program
  let w := width p
  let f (i : ℕ) := if i < w then code p 0 w i else if i = w then Op.test 2 (w+2) (w+1)
    else if i = w+1 then Op.inc 1 0 else Op.halt
  refine ⟨⟨f, w+4, by omega, w, by omega, by simp [f], by simp [f], by simp [f], ?_⟩,
    show w+3 < w+4 by omega⟩
  intro s
  obtain ⟨t, ht, ha, he⟩ := hp s
  refine ⟨t, ht.path f (w+4) 0 w (by simp [w]) ?_, ha 0 (by decide), ha 1 (by decide), he⟩
  intro i _ hi
  simp only [Nat.zero_add] at hi
  simp [f, w, hi]

end ThreePCP
