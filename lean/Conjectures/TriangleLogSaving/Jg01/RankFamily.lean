import Conjectures.TriangleLogSaving.Jg01.FullMinor
import Conjectures.TriangleLogSaving.Jg01.RankTools
import Conjectures.TriangleLogSaving.Jg01.Coordinates

namespace Conjectures.TriangleLogSaving.Jg01Data
open Matrix Finset
open scoped Matrix BigOperators
theorem row_mem_G (r : Fin 179) : row r ∈ G := Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩
private theorem row_exists {U : Finset ℕ} (hu : U∈G) : ∃r, row r=U := by
  obtain ⟨r,_,h⟩ := Finset.mem_image.mp hu; exact ⟨r,h⟩
noncomputable def readIndex {K : Finset (Finset ℕ)} (inc : K⊆G) (U : ↥K) : Fin 179 :=
  Classical.choose (row_exists (inc U.property))
private theorem row_read {K : Finset (Finset ℕ)} (inc : K⊆G) (U : ↥K) :
    row (readIndex inc U)=U.val := Classical.choose_spec (row_exists (inc U.property))
noncomputable def restricted {K : Finset (Finset ℕ)} (inc : K⊆G) : Matrix (↥K) (Fin 168) ℝ :=
  fun U => coords (readIndex inc U)
noncomputable def actualMatrix (K : Finset (Finset ℕ)) : Matrix (↥K) (↥D) ℝ :=
  fun U x => if x.val∈U.val then -1 else 1
private theorem sign_physical (r : Fin 179) (x : ↥D) : signA r x = if x.val∈row r then -1 else 1 := by
  simp only [signA,sign,mem_row,x.property,true_and]
  split <;> norm_num
theorem restricted_rank {K : Finset (Finset ℕ)} (inc : K⊆G) : (actualMatrix K).rank=(restricted inc).rank := by
  have eq : actualMatrix K = restricted inc * basisM := by
    ext U x
    calc
      actualMatrix K U x = signA (readIndex inc U) x := by
        rw [sign_physical,row_read]; rfl
      _ = _ := row_expand _ x
  rw [eq,rank_product_full _ _ basis_rank]
private theorem available {K : Finset (Finset ℕ)} (inc : K⊆G) {r : Fin 179}
    (hr : row r∈K) : ∃u, (restricted inc) u = coords r := by
  let u : ↥K := ⟨row r,hr⟩
  have h : readIndex inc u=r := row_inj (row_read inc u)
  exact ⟨u,congrArg coords h⟩
theorem rank_G : (actualMatrix G).rank=168 := by
  rw [restricted_rank (Finset.Subset.refl G)]
  apply rank_all_units
  intro p
  simpa only [coords_pivot] using available (Finset.Subset.refl G) (row_mem_G (pRow p))
private theorem coords_extra_ne {d : Fin 11} {p : Fin 168} (hd : num d p≠0) :
    coords (depRow d) p≠0 := by
  rw [coords_extra]
  exact div_ne_zero (by exact_mod_cast hd) (by exact_mod_cast den_ne d)
theorem rank_delete (r : Fin 179) :
    (actualMatrix (G.erase (row r))).rank = if redundant r then 168 else 167 := by
  classical
  apply row_cases (P := fun r => (actualMatrix (G.erase (row r))).rank = if redundant r then 168 else 167) _ _ r
  · intro p
    let K := G.erase (row (pRow p))
    have inc : K⊆G := erase_subset _ _
    have units (j : Fin 168) (hj : j≠p) : ∃ u, restricted inc u=Pi.single j 1 := by
      have ne : row (pRow j)≠row (pRow p) := by
        intro eq; have := congrArg kind (row_inj eq)
        exact hj (by simpa only [pivot_kind,RowKind.pivot.injEq] using this)
      simpa only [coords_pivot] using (available inc (mem_erase.mpr ⟨ne,row_mem_G _⟩))
    rw [restricted_rank inc]
    cases state : redundant (pRow p)
    · simp only [Bool.false_eq_true,ite_false]
      have all0 (d : Fin 11) : num d p=0 := by
        by_contra hn
        have := (red_pivot p).mpr ⟨d,hn⟩; simp [state] at this
      apply rank_missing (restricted inc) p units
      intro u
      let r' := readIndex inc u
      have ne : row r' ≠ row (pRow p) := by
        simpa only [r',row_read] using (mem_erase.mp u.property).1
      change coords r' p=0
      apply row_cases (P := fun a=>row a≠row (pRow p)→coords a p=0) _ _ r' ne
      · intro j hj
        have jp : j≠p := by intro h; subst j; exact hj rfl
        rw [coords_pivot]; simp [Pi.single_apply,jp,Ne.symm jp]
      · intro d _
        rw [coords_extra,all0]; simp
    · simp only [ite_true]
      obtain ⟨d,hd⟩ := (red_pivot p).mp state
      have ne : row (depRow d) ≠row (pRow p) := by
        intro eq; have := congrArg kind (row_inj eq); simp [extra_kind,pivot_kind] at this
      obtain ⟨u,hu⟩ := available inc (mem_erase.mpr ⟨ne,row_mem_G _⟩)
      exact rank_all_but _ p units ⟨u,by rw [hu]; exact coords_extra_ne hd⟩
  · intro d
    rw [red_extra]
    let inc := Finset.erase_subset (row (depRow d)) G
    rw [restricted_rank inc]
    apply rank_all_units
    intro p
    have ne : row (pRow p) ≠row (depRow d) := by
      intro eq; have := congrArg kind (row_inj eq); simp [extra_kind,pivot_kind] at this
    simpa only [coords_pivot] using available inc (mem_erase.mpr ⟨ne,row_mem_G _⟩)
theorem count_rank167 : (G.filter fun U => (actualMatrix (G.erase U)).rank=167).card=100 := by
  classical
  change (((univ.image row).filter fun U => (actualMatrix (G.erase U)).rank=167).card)=100
  rw [Finset.filter_image,Finset.card_image_of_injective _ row_inj]
  refine Eq.trans (congrArg Finset.card (Finset.filter_congr ?_)) card_not_red
  intro r _
  rw [rank_delete]; cases redundant r <;> decide
theorem count_rank168 : (G.filter fun U => (actualMatrix (G.erase U)).rank=168).card=79 := by
  classical
  change (((univ.image row).filter fun U => (actualMatrix (G.erase U)).rank=168).card)=79
  rw [Finset.filter_image,Finset.card_image_of_injective _ row_inj]
  refine Eq.trans (congrArg Finset.card (Finset.filter_congr ?_)) card_red
  intro r _
  rw [rank_delete]; cases redundant r <;> decide
end Conjectures.TriangleLogSaving.Jg01Data
