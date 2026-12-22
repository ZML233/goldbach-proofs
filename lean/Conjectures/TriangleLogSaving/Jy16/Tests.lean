import Conjectures.TriangleLogSaving.Jy16.Design

open Finset
namespace PositiveCollision

variable {D : Cut} {F H : Rows}

def isolates (F : Rows) (x : ℕ) (T : Cut) :=
  F.filter fun U => x ∈ U ∧ Disjoint U T

-- Among the four rows through x, each other point can spoil at most one.
theorem isolation (h : Design D F) {x : ℕ} (hx : x ∈ D) (T : Cut) (hn : x ∉ T) :
    4 ≤ (isolates F x T).card + T.card := by
  let G := F.filter fun U => x ∈ U
  let bad := fun y => G.filter fun U => y ∈ U
  have one (y : ℕ) (hy : y ∈ T) : (bad y).card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    obtain ⟨ha₁,ha₂⟩ := mem_filter.mp ha
    obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
    obtain ⟨fa,xa⟩ := mem_filter.mp ha₁
    obtain ⟨fb,xb⟩ := mem_filter.mp hb₁
    by_contra ne
    have xy := card_le_one.mp (h.linear A fa B fb ne) x (mem_inter.mpr ⟨xa,xb⟩)
      y (mem_inter.mpr ⟨ha₂,hb₂⟩)
    exact hn (xy.symm ▸ hy)
  have cover : G ⊆ isolates F x T ∪ T.biUnion bad := by
    intro U hu
    by_cases ht : Disjoint U T
    · exact mem_union_left _ (mem_filter.mpr
        ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2, ht⟩)
    obtain ⟨y,hy,hy'⟩ := not_disjoint_iff.mp ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy',mem_filter.mpr ⟨hu,hy⟩⟩)
  have bound : (T.biUnion bad).card ≤ T.card := by
    refine card_biUnion_le.trans ?_
    simpa using sum_le_sum one
  rw [← h.deg x hx]
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left bound _))

theorem triple (h : Design D F) (sub : F ⊆ H)
    (x : ℕ) (hx : x ∈ D) (y z : ℕ) (xy : x ≠ y) (xz : x ≠ z) :
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card := by
  have lower := isolation h hx {y,z} (by simp [xy,xz])
  have two : ({y,z} : Cut).card ≤ 2 := by
    by_cases yz : y = z <;> simp [yz]
  refine (show 2 ≤ (isolates F x {y,z}).card by omega).trans (card_le_card ?_)
  intro U hu
  obtain ⟨fu,xu,dis⟩ := mem_filter.mp hu
  have yu : y ∉ U := fun q => disjoint_left.mp dis q (by simp)
  have zu : z ∉ U := fun q => disjoint_left.mp dis q (by simp)
  exact mem_filter.mpr ⟨sub fu, by simp [xu,yu,zu]⟩

theorem quadruple (h : Design D F) (sub : F ⊆ H)
    (W : Cut) (hw : W ⊆ D) (size : W.card = 4) (E : Cut) :
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E, W ∩ U = {x} ∨ W \ U = {x}).card := by
  classical
  let good := W.filter fun x => ∃ U ∈ H.erase E, W ∩ U = {x} ∨ W \ U = {x}
  have only (x : ℕ) (hx : x ∈ W \ good) : W ∩ E = {x} := by
    obtain ⟨xw,xg⟩ := mem_sdiff.mp hx
    have h₁ := isolation h (hw xw) (W.erase x) (notMem_erase x W)
    rw [card_erase_of_mem xw,size] at h₁
    obtain ⟨U,hU⟩ := card_pos.mp (show 0 < (isolates F x (W.erase x)).card by omega)
    obtain ⟨fu,xu,dis⟩ := mem_filter.mp hU
    have heq : W ∩ U = {x} := by
      ext y
      rw [mem_inter,mem_singleton]
      exact ⟨fun hy => Classical.byContradiction fun ne =>
        disjoint_left.mp dis hy.2 (mem_erase.mpr ⟨ne,hy.1⟩), fun he => he.symm ▸ ⟨xw,xu⟩⟩
    by_cases eq : U = E
    · exact eq ▸ heq
    exact (xg (mem_filter.mpr ⟨xw,U,mem_erase.mpr ⟨eq,sub fu⟩,Or.inl heq⟩)).elim
  have lost : (W \ good).card ≤ 1 := by
    exact card_le_one.mpr fun x hx y hy => singleton_inj.mp ((only x hx).symm.trans (only y hy))
  rw [card_sdiff_of_subset (show good ⊆ W from filter_subset _ _),size] at lost
  change 3 ≤ good.card
  omega

def lin (D U : Cut) (d : ℕ → ℝ) := ∑ x ∈ D, if x ∈ U then -d x else d x

lemma lin_eq {U : Cut} (hu : U ⊆ D) (d : ℕ → ℝ) :
    lin D U d = (∑ x ∈ D, d x) - 2 * (∑ x ∈ U, d x) := by
  have he : (∑ x ∈ D, if x ∈ U then d x else 0) = ∑ x ∈ U, d x := by
    rw [sum_ite_mem,inter_eq_right.mpr hu]
  rw [← he, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by split <;> ring

theorem total (h : Design D F) (d : ℕ → ℝ) :
    (∑ U ∈ F, ∑ x ∈ U, d x) = 4 * ∑ x ∈ D, d x := by
  calc
    _ = ∑ U ∈ F, ∑ x ∈ D, if x ∈ U then d x else 0 := by
      refine sum_congr rfl fun U hu => ?_
      rw [sum_ite_mem,inter_eq_right.mpr (h.data U hu).1]
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter,sum_const,h.deg _ hx,nsmul_eq_mul]
      norm_num

-- One of the two constant sign rows survives. The total then restores any lost row.
theorem afterErase (h : Design D F) (sub : F ⊆ H) (empty : ∅ ∈ H) (all : D ∈ H)
    (hne : D ≠ ∅) (E : Cut) (d : ℕ → ℝ) (hd : ∀ U ∈ H.erase E, lin D U d = 0) :
    ∀ x ∈ D, d x = 0 := by
  have htot : ∑ x ∈ D, d x = 0 := by
    by_cases e : E = ∅
    · have hz := hd D (mem_erase.mpr ⟨by rw [e]; exact hne, all⟩)
      rw [lin_eq (Subset.rfl)] at hz
      linarith
    · simpa [lin] using hd ∅ (mem_erase.mpr ⟨Ne.symm e,empty⟩)
  have part (U : Cut) (hu : U ∈ F) (ne : U ≠ E) : ∑ x ∈ U, d x = 0 := by
    have hz := hd U (mem_erase.mpr ⟨ne,sub hu⟩)
    rw [lin_eq (h.data U hu).1,htot] at hz
    linarith
  apply h.faithful d
  intro U hu
  by_cases e : U = E
  · subst E
    have eq := total h d
    rw [htot,mul_zero,sum_eq_single_of_mem U hu (fun V hv ne => part V hv ne)] at eq
    exact eq
  · exact part U hu e

end PositiveCollision
