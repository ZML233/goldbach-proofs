import Mathlib

open Finset
namespace TriadBound

abbrev Mark := ℕ × ℕ

structure Word where
  l : ℕ
  m : ℕ
  r : ℕ
  i : ℕ
  j : ℕ
  k : ℕ

def step (a b : ℕ) : Prop := b % 7 = (a+1) % 7

def Word.fits (w : Word) : Prop :=
  w.l < 28 ∧ w.m < 28 ∧ w.r < 28 ∧ step w.l w.m ∧ step w.m w.r

def Word.has (w : Word) (a : ℕ) : Prop := a = w.l ∨ a = w.m ∨ a = w.r

def Word.tags (w : Word) : Finset Mark := {(w.l,w.i),(w.m,w.j),(w.r,w.k)}

def Word.sees (w : Word) (s : Mark) : Prop :=
  (s.1 = w.l ∧ (s.2 = 0 ∨ s.2 = w.i)) ∨
  (s.1 = w.m ∧ (s.2 = 0 ∨ s.2 = w.j)) ∨
  (s.1 = w.r ∧ (s.2 = 0 ∨ s.2 = w.k))

def allowedColor (g c : ℕ) := 3 ≤ c ∧ c ≤ 6 ∧ (c = 6 → g % 4 = 0)

def Word.tail (w : Word) := w.fits ∧ allowedColor w.l w.i ∧
  allowedColor w.m w.j ∧ allowedColor w.r w.k

lemma Word.parent {w : Word} {u : ℕ} (h : w.has u) : w.sees (u,0) := by
  simpa [Word.sees,Word.has] using h

lemma Word.proj {w : Word} {s : Mark} (h : w.sees s) : w.has s.1 := by
  unfold Word.sees at h
  unfold Word.has
  tauto

lemma Word.noOther {w : Word} (fit : w.fits) {a b : ℕ}
    (h : w.has a) (eq : b % 7 = a % 7) (ne : b ≠ a) : ¬ w.has b := by
  unfold Word.fits step at fit
  unfold Word.has at *
  omega

lemma Word.link {w : Word} (fit : w.fits) {a b : ℕ} (ab : step a b)
    (ha : w.has a) (hb : w.has b) :
    (a = w.l ∧ b = w.m) ∨ (a = w.m ∧ b = w.r) := by
  unfold Word.fits step at fit
  unfold step at ab
  unfold Word.has at ha hb
  omega

lemma Word.only_left {w : Word} (fit : w.fits) {a b c : ℕ} (ab : step a b)
    (ha : w.has a) (hb : w.has b) (hc : w.has c) :
    c = a ∨ c = b ∨ step c a ∨ step b c := by
  have z := Word.link fit ab ha hb
  unfold Word.fits step at fit
  unfold step at *
  unfold Word.has at hc
  omega

-- If all marks in the first column except possibly e are covered by the other
-- two, and every common mark of the latter lies in the first, separation fails.
def Separated (x y z : Word) : Prop :=
  ∀ e : Mark, (∀ s, x.sees s → y.sees s ∨ z.sees s ∨ s = e) →
    (∀ s, y.sees s → z.sees s → x.sees s) → False

def perm28 (f : ℕ → ℕ) := (range 28).image f = range 28

lemma perm28.exists_val {f : ℕ → ℕ} (hf : perm28 f) {g : ℕ} (hg : g < 28) :
    ∃ t < 28, f t = g := by
  have h := mem_range.mpr hg
  rw [← show (range 28).image f = range 28 from hf] at h
  simpa only [mem_image,mem_range] using h

lemma perm28.lt {f : ℕ → ℕ} (hf : perm28 f) {t : ℕ} (ht : t < 28) : f t < 28 := by
  apply mem_range.mp
  rw [← show (range 28).image f = range 28 from hf]
  exact mem_image_of_mem _ (mem_range.mpr ht)

lemma perm28.inj {f : ℕ → ℕ} (hf : perm28 f) {t u : ℕ} (ht : t < 28) (hu : u < 28)
    (eq : f t = f u) : t = u :=
  (card_image_iff.mp (congrArg Finset.card hf)) (mem_range.mpr ht) (mem_range.mpr hu) eq

structure Arrangement where
  a : ℕ → ℕ
  b : ℕ → ℕ
  c : ℕ → ℕ
  d : ℕ → ℕ
  e : ℕ → ℕ
  v : ℕ → Word
  pa : perm28 a
  pb : perm28 b
  pc : perm28 c
  pd : perm28 d
  pe : perm28 e
  res : ∀ t < 28, a t % 7 = (t+1) % 7 ∧ b t % 7 = (t+6) % 7 ∧
    c t % 7 = t % 7 ∧ c t ≠ t ∧ d t % 7 = (t+2) % 7 ∧ e t % 7 = (t+5) % 7
  first : ∀ t < 28, v t = ⟨b t, t, a t, 2, 0, 1⟩
  second : ∀ t < 28, v (28+t) = ⟨c t, a t, d t, 3, 1, 4⟩
  third : ∀ t < 28, v (56+t) = ⟨e t, b t, c t, 3, 2, 4⟩
  tail : ∀ x : ℕ, 84 ≤ x → x < 171 → (v x).tail
  sep : ∀ x y z : ℕ, x < 171 → y < 171 → z < 171 → x ≠ y → x ≠ z → y ≠ z →
    Separated (v x) (v y) (v z)

namespace Arrangement
variable (s : Arrangement)

lemma fits {x : ℕ} (hx : x < 171) : (s.v x).fits := by
  by_cases h : x < 28
  · rw [s.first x h]
    have := s.res x h
    exact ⟨s.pb.lt h,h,s.pa.lt h, by unfold step; dsimp; omega, this.1⟩
  by_cases h' : x < 56
  · obtain ⟨t, ht, rfl⟩ : ∃ t < 28, x = 28+t := ⟨x-28, by omega, by omega⟩
    rw [s.second t ht]
    have := s.res t ht
    exact ⟨s.pc.lt ht,s.pa.lt ht,s.pd.lt ht,by unfold step; dsimp; omega,
      by unfold step; dsimp; omega⟩
  by_cases h'' : x < 84
  · obtain ⟨t, ht, rfl⟩ : ∃ t < 28, x = 56+t := ⟨x-56, by omega, by omega⟩
    rw [s.third t ht]
    have := s.res t ht
    exact ⟨s.pe.lt ht,s.pb.lt ht,s.pc.lt ht,by unfold step; dsimp; omega,
      by unfold step; dsimp; omega⟩
  exact (s.tail x (by omega) hx).1

end Arrangement
end TriadBound
