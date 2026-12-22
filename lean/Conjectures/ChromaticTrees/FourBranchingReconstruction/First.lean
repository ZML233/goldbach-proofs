import Conjectures.ChromaticTrees.FourBranchingReconstruction.Leading

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

/-- The coefficient after extracting a specified power, possibly negative. -/
def First (z : F) (j : ℤ) (a : ℚ) := AtZero (z / u0^j) a

namespace First

variable {z w : F} {a b : ℚ} {i j : ℤ}

lemma atZero : First z 0 a ↔ AtZero z a := by simp [First]

lemma unit (k : ℤ) : First (u0^k) k 1 := by
  unfold First
  rw [div_self (zpow_ne_zero k u0_ne)]
  exact AtZero.one

lemma monomial (k : ℕ) : First (u0^k) k 1 := by
  simpa using unit (k:ℤ)

lemma empty (j : ℤ) : First 0 j 0 := by simpa [First] using AtZero.zero

lemma unique (h : First z i a) (k : First z i b) : a = b := AtZero.unique h k

lemma ne (h : First z i a) (ha : a ≠ 0) : z ≠ 0 := by
  intro r
  subst z
  exact ha (h.unique (empty i))

lemma add (h : First z i a) (k : First w i b) : First (z+w) i (a+b) := by
  unfold First
  rw [add_div]
  exact AtZero.add h k

lemma neg (h : First z i a) : First (-z) i (-a) := by
  unfold First
  rw [neg_div]
  exact AtZero.neg h

lemma sub (h : First z i a) (k : First w i b) : First (z-w) i (a-b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma mul (h : First z i a) (k : First w j b) : First (z*w) (i+j) (a*b) := by
  unfold First
  rw [zpow_add₀ u0_ne,← div_mul_div_comm]
  exact AtZero.mul h k

lemma left (h : AtZero z a) (k : First w j b) : First (z*w) j (a*b) := by
  simpa using (atZero.mpr h).mul k

lemma right (h : First z i a) (k : AtZero w b) : First (z*w) i (a*b) := by
  simpa using h.mul (atZero.mpr k)

lemma div (h : First z i a) (k : First w j b) (hb : b ≠ 0) :
    First (z/w) (i-j) (a/b) := by
  unfold First
  rw [zpow_sub₀ u0_ne,← div_div_div_comm]
  exact AtZero.div h k hb

lemma smaller (h : First z i a) (l : j < i) : First z j 0 := by
  let m := (i-j).toNat
  have pm : 0 < m := by omega
  have e : u0^i = u0^j * u0^m := by
    nth_rw 1 [show i = j + (m:ℤ) by omega]
    rw [zpow_add₀ u0_ne,zpow_natCast]
  have eq : z/u0^j = z/u0^i * u0^m := by
    rw [e]
    have q := pow_ne_zero m u0_ne
    have r := zpow_ne_zero j u0_ne
    field_simp
  unfold First
  rw [eq]
  simpa using AtZero.mul h (AtZero.power pm)

lemma eq_of_ne (h : First z i a) (k : First z j b) (ha : a ≠ 0) (hb : b ≠ 0) :
    i = j ∧ a = b := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact (ha (h.unique (k.smaller lt))).elim
  · exact ⟨rfl,h.unique k⟩
  · exact (hb (k.unique (h.smaller gt))).elim

lemma sum_left (h : First z i a) (k : First w j b) (l : i < j) : First (z+w) i a := by
  simpa using h.add (k.smaller l)

end First
end FourHub
