import Mathlib.Data.Int.Basic
import Mathlib.Order.Monotone.Basic

namespace Seven

def ext (p : ℤ) (n : ℕ) (i : ℤ) : ℤ := if p < i then n else 0
def stretch (A B C : ℤ) (a b c : ℕ) (i : ℤ) :=
  i + ext A a i + ext B b i + ext C c i

lemma mono (A B C : ℤ) (a b c : ℕ) : StrictMono (stretch A B C a b c) := by
  intro i j hij
  have hh (p : ℤ) (v : ℕ) : ext p v i ≤ ext p v j := by
    unfold ext
    split_ifs <;> omega
  have := hh A a
  have hb := hh B b
  have hc := hh C c
  unfold stretch
  omega

lemma diff (A B C : ℤ) (a b c : ℕ) (i : ℤ) :
    stretch A B C a b c (i+1) - stretch A B C a b c i =
      1 + (if i=A then (a:ℤ) else 0) + (if i=B then (b:ℤ) else 0) +
        (if i=C then (c:ℤ) else 0) := by
  have h (p : ℤ) (v : ℕ) : ext p v (i+1) - ext p v i =
      (if i=p then (v:ℤ) else 0) := by unfold ext; split_ifs <;> omega
  have ha := h A a
  have hb := h B b
  have hc := h C c
  unfold stretch
  omega

lemma edge (φ : ℤ → ℤ) (hm : StrictMono φ) (i v : ℤ) (hl : φ i ≤ v)
    (hu : v < φ (i+1)) (d e : ℤ) (he : φ d = e) : (i < d ↔ v < e) := by
  subst e
  constructor
  · intro h
    exact lt_of_lt_of_le hu (hm.monotone (by omega))
  · intro h
    exact lt_of_not_ge (fun he => (hm.monotone he).trans hl |>.not_gt h)

lemma colors (A B : Prop) [Decidable A] [Decidable B] :
    decide A = decide B ↔ (A ↔ B) := by simp

end Seven
