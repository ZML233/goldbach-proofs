import Conjectures.TriangleLogSaving.Jz10.Rows

open Finset Puncture
namespace TwoHoles

open scoped Classical

def balanced (m : ℕ → ℝ) (i : ℕ) := 2 * (∑ x ∈ row i, m x) = ∑ x ∈ D, m x
def noFour := ¬ ∃ W ∈ H.powerset, W.card = 4 ∧ ∃ m : ℕ → ℝ, (∀ x ∈ D, 0 < m x) ∧
    ∀ U ∈ W, 2 * (∑ x ∈ U, m x) = ∑ x ∈ D, m x

lemma labels_of_subset {W : Finset (Finset ℕ)} (h : W ⊆ H) :
    ∃ A ⊆ I, A.card = W.card ∧ A.image row = W := by
  let A := I.filter (fun i => row i ∈ W)
  have ai : A ⊆ I := filter_subset ..
  have eq : A.image row = W := by
    ext U
    constructor
    · intro hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hi).2
    · intro hu
      obtain ⟨i,hi,rfl⟩ := exists_erasure (h hu)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hu⟩)
  refine ⟨A,ai,?_,eq⟩
  rw [← eq, card_image_of_injOn]
  exact fun _ hx _ hy e => inject (ai hx) (ai hy) e

lemma strict_mass {m : ℕ → ℝ} (pos : ∀ x ∈ D, 0 < m x)
    {A B : Finset ℕ} (bd : B ⊆ D) (ab : A ⊆ B) (ne : A ≠ B) :
    (∑ x ∈ A, m x) < ∑ x ∈ B, m x := by
  have e : (B \ A).Nonempty := by
    obtain ⟨x,hx,n⟩ := not_subset.mp (show ¬B ⊆ A from fun k => ne (Subset.antisymm ab k))
    exact ⟨x,mem_sdiff.mpr ⟨hx,n⟩⟩
  have hp := sum_pos (s := B \ A) (f := m)
    (fun x h => pos x (bd (mem_sdiff.mp h).1)) e
  linarith only [hp,sum_sdiff (f := m) ab]

-- Positive mass excludes proper containment. Two disjoint balanced rows
-- would exhaust D, although each row has only fifteen points or fewer.
set_option maxRecDepth 8192 in
lemma compatible {m : ℕ → ℝ} (pos : ∀ x ∈ D, 0 < m x)
    {A : Finset ℕ} (ai : A ⊆ I) (b : ∀ i ∈ A, balanced m i) :
    Family A := by
  have eq {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (s : row i ⊆ row j) : i = j := by
    apply inject (ai hi) (ai hj)
    by_contra ne
    have h := strict_mass pos (row_sub j) s ne
    have a := b i hi
    have c := b j hj
    unfold balanced at a c
    linarith only [h,a,c]
  have touchAll (i) (hi : i ∈ A) (j) (hj : j ∈ A) : touch i j := by
    intro dj
    have dj' := dj.mono (raw_sub i) (raw_sub j)
    have ne : row i ∪ row j ≠ D := by
      intro e
      have h := card_union_le (row i) (row j)
      rw [e,dcard] at h
      have p := small_row (ai hi)
      have q := small_row (ai hj)
      omega
    have h := strict_mass (A := row i ∪ row j) (B := D) pos (Subset.rfl) (union_subset (row_sub i) (row_sub j)) ne
    rw [sum_union dj'] at h
    have a := b i hi
    have c := b j hj
    unfold balanced at a c
    linarith only [h,a,c]
  refine ⟨ai,touchAll,?_⟩
  intro i hi j hj lab
  have li : i < 35 → row j ⊆ row i := by
    intro lt x hx
    have e : j % 35 = i := lab.symm.trans (Nat.mod_eq_of_lt lt)
    exact mem_inter.mpr ⟨e ▸ par (raw_sub _ hx),row_sub _ hx⟩
  by_cases h : i < 35
  · exact (eq hj hi (li h)).symm
  by_cases k : j < 35
  · apply eq hi hj
    intro x hx
    have e : i % 35 = j := lab.trans (Nat.mod_eq_of_lt k)
    exact mem_inter.mpr ⟨e ▸ par (raw_sub _ hx),row_sub _ hx⟩
  exact sibling (ai hi) (ai hj) (touchAll i hi j hj) lab (by omega) (by omega)

theorem forbidden : noFour := by
  rintro ⟨W,hw,w,m,hm,hs⟩
  obtain ⟨A,ai,ac,rfl⟩ := labels_of_subset (mem_powerset.mp hw)
  have f := compatible hm ai (fun i h => hs _ (mem_image_of_mem row h))
  have := f.bound
  omega

end TwoHoles
