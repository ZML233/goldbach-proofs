import Conjectures.ChromaticTrees.FourBranchingReconstruction.CutTables
noncomputable section
namespace Cross
open Finset SimpleGraph ForestSignature TwigTree FourBoughs FourHub FourCuts

def dot (z i : ℕ) := atom z i 1
def span (z i j i' j' : ℕ) : ℤ := dot z i + dot z j - dot z i' - dot z j'
def tilt (z p q p' q' u w : ℕ) : ℤ := span z p q p' q' - dot z u + dot z w
def refl (m z i j i' j' : ℕ) : ℤ := span z (m-i) (m-j) (m-i') (m-j')

lemma scale (z i : ℕ) (a : ℤ) : atom z i a = a * dot z i := by
  unfold dot atom; split <;> simp

lemma cut_read (m z i j i' j' p q p' q' u w v : ℕ)
    (h : m = v+w+1) (l : u ≤ w) (r : ℕ) (e : r = m-u)
    (a : pair1 m z i p 2 + pair1 m z j q 2 + pair1 m z v r 4 =
         pair1 m z i' p' 2 + pair1 m z j' q' 2 + pair1 m z w (w+1) 3)
    (b : pair2 m 7 z i p 2 + pair2 m 7 z j q 2 + pair2 m 7 z v r 4 =
         pair2 m 7 z i' p' 2 + pair2 m 7 z j' q' 2 + pair2 m 7 z w (w+1) 3) :
    2 * tilt z p q p' q' u w = 3 * span z i j i' j' + refl m z i j i' j' := by
  have hu : m-r = u := by omega
  have hv : m-v = w+1 := by omega
  have hw : m-(w+1) = v := by omega
  simp only [pair1,pair2,entry1,entry2,hu,hv,hw,scale] at a b
  rw [e] at a b
  unfold tilt refl span
  linear_combination b - 5*a

lemma balanced (m i j i' j' : ℕ) (t : ℕ → ℤ)
    (a : i+j = i'+j') (b : i+j < m)
    (e : ∀ z, 2*t z = 3*span z i j i' j' + refl m z i j i' j') :
    ∀ z, t z = 0 := by
  let z := min (min i j) (min i' j')
  have s := e z
  have p : z ≤ i := by unfold z; omega
  have q : z ≤ j := by unfold z; omega
  have p' : z ≤ i' := by unfold z; omega
  have q' : z ≤ j' := by unfold z; omega
  have y : refl m z i j i' j' = 0 := by
    simp only [refl,span,dot,atom, if_neg (show z ≠ m-i by omega),
      if_neg (show z ≠ m-j by omega), if_neg (show z ≠ m-i' by omega),
      if_neg (show z ≠ m-j' by omega)]; norm_num
  rw [y] at s
  unfold span dot atom at s
  have mn : min i j = min i' j' := by
    have minz : z = i ∨ z = j ∨ z = i' ∨ z = j' := by unfold z; omega
    split_ifs at s <;> omega
  have d : i = i' ∧ j = j' ∨ i = j' ∧ j = i' := by omega
  intro x
  have r := e x
  unfold refl span at r
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem cut_impossible (m i j i' j' p q p' q' u w : ℕ)
    (a : i+j = i'+j') (b : i+j < m) (c : p < u) (d : q < u) (f : u < w)
    (e : ∀ z, 2*tilt z p q p' q' u w = 3*span z i j i' j' + refl m z i j i' j') :
    False := by
  have x := balanced m i j i' j' (fun z => tilt z p q p' q' u w) a b e u
  simp only [tilt,span,dot,atom,if_neg c.ne',if_neg d.ne',if_neg f.ne,if_true] at x
  split_ifs at x <;> omega

end Cross
