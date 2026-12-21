import Conjectures.AntimagicGraphs.RegularGraphsComplete.OrderedBlocks
import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenPairBounds

namespace AntimagicResearch.RegularEven
open Finset AntimagicResearch.Regular

theorem free_first {E : Type*} [Fintype E] (free : E → Prop) [DecidablePred free] :
    ∃ r : E ≃ Fin (Fintype.card E),
      (∀ e, free e → (r e).val < (univ.filter free).card) ∧
      (∀ e, ¬free e → (univ.filter free).card ≤ (r e).val) := by
  classical
  let score (e : E) : ℕ := if free e then 0 else 1
  obtain ⟨r,hrs⟩ := sortedRank score
  let F := univ.filter free
  let S := F.map r.toEmbedding
  have hCard : S.card = F.card := Finset.card_map _
  refine ⟨r,?_ ,?_⟩
  · intro e he
    have hsub : Iic (r e) ⊆ S := by
      intro j hj
      have hj' := mem_Iic.mp hj
      let u := r.symm j
      have hu : r u=j := r.apply_symm_apply j
      have hf : free u := by
        by_contra H
        by_cases h : j=r e
        · have heq : u=e := r.injective (hu.trans h)
          exact H (heq ▸ he)
        · have Ho : r u < r e := hu.symm ▸ lt_of_le_of_ne hj' h
          have X := hrs u e Ho
          simp [score,H,he] at X
      exact mem_map.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hf⟩,hu⟩
    have B := Finset.card_le_card hsub
    rw [Fin.card_Iic,hCard] at B
    change (r e).val < F.card
    omega
  · intro e he
    have hsub : S ⊆ Iio (r e) := by
      intro j hj
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hj
      have hw' : free w := (mem_filter.mp hw).2
      rw [mem_Iio]
      change r w < r e
      rcases lt_trichotomy (r w) (r e) with H|H|H
      · exact H
      · exact False.elim (he ((r.injective H) ▸ hw'))
      · have J := hrs e w H
        simp [score,he,hw'] at J
    have B := Finset.card_le_card hsub
    rwa [hCard,Fin.card_Iio] at B

def mirror {m : ℕ} (i : Fin m) (b : Bool) : Fin (2*m) :=
  if b then ⟨2*m-1-i.val,by have H := i.isLt; omega⟩
  else ⟨i.val,by have H := i.isLt; omega⟩

theorem mirror_low {m : ℕ} (i : Fin m) : (mirror i false).val = i.val := rfl

theorem mirror_high {m : ℕ} (i : Fin m) : (mirror i true).val = 2*m-1-i.val := rfl

def mirrorInv {m : ℕ} (i : Fin (2*m)) : Fin m × Bool :=
  if h : i.val < m then (⟨i.val,h⟩,false)
  else (⟨2*m-1-i.val,by have H := i.isLt; omega⟩,true)

def mirrorEquiv (m : ℕ) : Fin m × Bool ≃ Fin (2*m) where
  toFun x := mirror x.1 x.2
  invFun := mirrorInv
  left_inv := by
    rintro ⟨i,b⟩
    change mirrorInv (mirror i b) = (i,b)
    cases b
    · simp [mirrorInv,mirror_low,show i.val < m from i.isLt]
    · have H : ¬ (mirror i true).val < m := by
        rw [mirror_high]; have hi := i.isLt; omega
      rw [mirrorInv,dif_neg H]
      apply Prod.ext
      · apply Fin.ext
        change 2*m-1-(mirror i true).val=i.val
        rw [mirror_high]
        have hm := i.isLt
        omega
      · rfl
  right_inv := by
    intro i
    change mirror (mirrorInv i).1 (mirrorInv i).2 = i
    unfold mirrorInv
    split
    · exact Fin.ext rfl
    · apply Fin.ext
      rw [mirror_high]
      change 2*m-1-(2*m-1-i.val)=i.val
      have H := i.isLt
      omega

theorem link_pair_sum {m : ℕ} (s : ℕ) (i : Fin m) :
    (s+(mirror i false).val)+(s+(mirror i true).val)=2*s+2*m-1 := by
  rw [mirror_low,mirror_high]
  have H := i.isLt
  omega

theorem bad_link_label {m : ℕ} (s k : ℕ) (i : Fin m) (b : Bool)
    (hk : k ≤ m) (h : b=true → k ≤ i.val) :
    s+(mirror i b).val+k ≤ s+2*m-1 := by
  cases b
  · rw [mirror_low]
    have H := i.isLt
    omega
  · rw [mirror_high]
    have H := h rfl
    have H' := i.isLt
    omega

end AntimagicResearch.RegularEven
