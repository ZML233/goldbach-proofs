import Conjectures.TriangleLogSaving.Jz10.Balance
import Conjectures.TriangleLogSaving.Jz10.Certificates

open Finset Puncture
namespace TwoHoles


def Drops (d : ℕ → ℝ) := ∀ l : Fin 4, d (gap l) = 0
def Supported (d : ℕ → ℝ) (A : Finset ℕ) :=
  ∀ i ∈ I, i ∉ A → score d i = 0

lemma zero_gap (l : Fin 4) : gap l ∈ deleted := by fin_cases l <;> decide
lemma gap_mem (l : Fin 4) : gap l ∈ I := by fin_cases l <;> decide
lemma drops (d : ℕ → ℝ) : Drops (liftD d) := by
  intro l
  exact lift_drop (fun h => (mem_sdiff.mp h).2 (zero_gap l)) d

-- The four omitted coordinates are precisely four homogeneous equations
-- for the signed readings, by the inverse identity on the full design.
lemma equations {d : ℕ → ℝ} (hd : Drops d)
    {A : Finset ℕ} (ha : A ⊆ I) (s : Supported d A) (l : Fin 4) :
    (∑ i ∈ A, (v i l : ℝ) * score d i) = 0 := by
  rw [sum_subset ha (fun i hi h => by rw [s i hi h,mul_zero])]
  unfold v
  rw [invert d (gap_mem l),hd l,mul_zero]

lemma from_support {d : ℕ → ℝ} {A : Finset ℕ} (s : Supported d A)
    (h : ∀ i ∈ A, score d i = 0) : ∀ x ∈ I, d x = 0 := by
  apply from_zero
  intro i hi
  exact (em (i ∈ A)).elim (h i) (s i hi)

lemma three_ordered {d : ℕ → ℝ} (hd : Drops d) {i j k : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (ij : i < j) (ik : i ≠ k) (jk : j ≠ k)
    (s : Supported d {i,j,k}) : ∀ x ∈ I, d x = 0 := by
  have ai : ({i,j,k} : Finset ℕ) ⊆ I := by simp [insert_subset_iff,hi,hj,hk]
  have eq : equation (v i) (v j) basis (v k) (score d i) (score d j) 0 (score d k) := by
    intro l
    have h := equations hd ai s l
    rw [sum_insert (by simp [ij.ne,ik]),sum_pair jk] at h
    rw [mul_zero,add_zero,add_assoc]
    exact h
  obtain ⟨a,b,_,c⟩ := independent (volume3 hi hj hk ij ik jk) eq
  exact from_support s (by simp [a,b,c])

theorem three {d : ℕ → ℝ} (hd : Drops d) {A : Finset ℕ}
    (ha : A ⊆ I) (n : A.card ≤ 3) (s : Supported d A) : ∀ x ∈ I, d x = 0 := by
  obtain ⟨T,at',ti,ct⟩ := exists_subsuperset_card_eq ha n (by simp [I])
  have st : Supported d T := fun i h b => s i h (fun r => b (at' r))
  obtain ⟨i,j,k,ij,ik,jk,rfl⟩ := card_eq_three.mp ct
  simp only [insert_subset_iff,singleton_subset_iff] at ti
  rcases lt_or_gt_of_ne ij with h|h
  · exact three_ordered hd ti.1 ti.2.1 ti.2.2 h ik jk st
  · rw [insert_comm] at st
    exact three_ordered hd ti.2.1 ti.1 ti.2.2 h jk ik st

lemma four {d : ℕ → ℝ} (hd : Drops d) {e : ℕ} (he : e ∈ I) (a : e ≠ 77) (b : e ≠ 174)
    {T : Finset ℕ} (ht : Family T) (ne : e ∉ T) (size : T.card = 3)
    (s : Supported d (insert e T)) : ∀ x ∈ I, d x = 0 := by
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,eq⟩ := ht.triangle size
  have ik := ij.trans jk
  have hdet := volume4 (ht.rows hi) (ht.rows hj) (ht.rows hk) he ij jk
    (ht.hits i hi j hj) (ht.hits i hi k hk) (ht.hits j hj k hk) (eq ▸ ne) a b
  have cut : equation (v i) (v j) (v k) (v e) (score d i) (score d j) (score d k)
      (score d e) := by
    intro l
    have h := equations hd (insert_subset_iff.mpr ⟨he,ht.rows⟩) s l
    have i1 : i ≠ j := fun p => ij.ne (congrArg label p)
    have i2 : i ≠ k := fun p => ik.ne (congrArg label p)
    have j2 : j ≠ k := fun p => jk.ne (congrArg label p)
    rw [sum_insert ne,eq,sum_insert (by simp [i1,i2]),sum_pair j2] at h
    rw [add_comm,add_assoc]; exact h
  obtain ⟨f,g,h,t⟩ := independent hdet cut
  apply from_support s
  rw [eq]
  simp [f,g,h,t]

def fullRank (G : Finset (Finset ℕ)) := ∀ d : ℕ → ℝ,
  (∀ U ∈ G, reading U d = 0) → ∀ i ∈ D, d i = 0

theorem rank3 : ∀ F ∈ H.powersetCard 3, fullRank (H \ F) := by
  intro F hf d hz x hx
  obtain ⟨f,c⟩ := mem_powersetCard.mp hf
  obtain ⟨A,s,n,rfl⟩ := labels_of_subset f
  have support : Supported (liftD d) A := by
    intro i hi no
    rw [score_eq]
    apply hz
    refine mem_sdiff.mpr ⟨mem_image_of_mem row hi,?_⟩
    intro m
    obtain ⟨j,hj,eq⟩ := mem_image.mp m
    exact no (inject (s hj) hi eq ▸ hj)
  simpa only [lift_kept hx] using three (drops d) s (by omega) support x (subD hx)

end TwoHoles
