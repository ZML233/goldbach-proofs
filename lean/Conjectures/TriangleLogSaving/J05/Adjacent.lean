import Conjectures.TriangleLogSaving.J05.Private
import Conjectures.TriangleLogSaving.J05.AdjVerified
import Conjectures.TriangleLogSaving.J05.CliqueVerified

namespace JFive
open Finset

def meet (n i j : ℕ) := ∃ x < n, i ∈ col x ∧ j ∈ col x

lemma meet_flip {n i j} (a : meet n i j) : meet n j i := by
  obtain ⟨x,hx,hi,hj⟩ := a
  exact ⟨x,hx,hj,hi⟩

lemma par_adv (i d : ℕ) : par (advance (20*d) i) = par i := by
  rw [←par_kind,kind_adv,par_kind]

lemma connect {x i j} (hi : i ∈ col x) (hj : j ∈ col x) (ne : par i ≠ par j) :
    (edges (kind i)).testBit (kind j) = true := by
  have localE (y k l : ℕ) (hy : y < 916) (hk : k ∈ col y) (hl : l ∈ col y)
      (hn : par k ≠ par l) : (edges (kind k)).testBit (kind l) = true := by
    have e := adj_checked hy
    simp only [connectB,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at e
    exact (e k hk l hl).resolve_left hn
  by_cases e : x < 916
  · exact localE _ _ _ e hi hj ne
  obtain ⟨y,d,hy,hy',rfl⟩ := reduce_at (by omega : 896 ≤ x)
  rw [col_shift _ _ hy,List.mem_map] at hi hj
  obtain ⟨a,ha,rfl⟩ := hi
  obtain ⟨b,hb,rfl⟩ := hj
  rw [par_adv,par_adv] at ne
  rw [kind_adv,kind_adv]
  exact localE _ _ _ hy' ha hb ne

lemma edge_meet {n i j} (h : meet n i j) (ne : par i ≠ par j) :
    (edges (kind i)).testBit (kind j) = true := by
  obtain ⟨_,_,hi,hj⟩ := h
  exact connect hi hj ne

lemma par_edge {n i j} (h : meet n i j) (ne : par i ≠ par j) :
    (edges (par i)).testBit (par j) = true := by
  obtain ⟨x,_,hi,hj⟩ := h
  have e := connect (mk_top (top_of_hit hi)) (mk_top (top_of_hit hj))
    (by rwa [par_top (par_lt _),par_top (par_lt _)])
  rwa [kind_top (par_lt _),kind_top (par_lt _)] at e

lemma at_most_three {n} (S : Finset ℕ)
    (adj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → meet n i j)
    (inj : Set.InjOn par (S : Set ℕ)) : S.card ≤ 3 := by
  by_contra! gt
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  obtain ⟨i,j,k,l,n1,n2,n3,n4,n5,n6,rfl⟩ := card_eq_four.mp tc
  simp only [insert_subset_iff,singleton_subset_iff] at ts
  obtain ⟨hi,hj,hk,hl⟩ := ts
  have e (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :=
    par_edge (adj x hx y hy hxy) (fun eq => hxy (inj hx hy eq))
  exact cliqueCheck (no_four (par_lt i)) (par_lt j) (par_lt k) (par_lt l)
    (e _ _ hi hj n1) (e _ _ hi hk n2) (e _ _ hi hl n3)
    (e _ _ hj hk n4) (e _ _ hj hl n5) (e _ _ hk hl n6)

lemma is_parent {x p : ℕ} (hp : p ∈ tops x) : par p = p := par_top (top_bound hp)

lemma tops_card (x : ℕ) : (tops x).toFinset.card = 3 := by
  rw [List.toFinset_card_of_nodup (tnodup x)]
  rfl

lemma make_three {n} (hn : 951 ≤ n) (S : Finset ℕ)
    (bound : ∀ i ∈ S, i < n+4)
    (adj : ∀ i ∈ S, ∀ j ∈ S, meet n i j)
    (inj : Set.InjOn par (S : Set ℕ)) :
    ∃ R : Finset ℕ, S ⊆ R ∧ R.card = 3 ∧
      (∀ i ∈ R, i < n+4) ∧ (∀ i ∈ R, ∀ j ∈ R, meet n i j) ∧
      Set.InjOn par (R : Set ℕ) := by
  have card := at_most_three S (fun i hi j hj _ => adj i hi j hj) inj
  by_cases h3 : S.card = 3
  · exact ⟨S,Subset.rfl,h3,bound,adj,inj⟩
  obtain ⟨x,hx,all⟩ : ∃ x < n, ∀ i ∈ S, i ∈ col x := by
    have c : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases c with h|h|h
    · rw [card_eq_zero.mp h]
      exact ⟨0,by omega,by simp⟩
    · obtain ⟨a,rfl⟩ := card_eq_one.mp h
      obtain ⟨x,hx,hu,_⟩ := adj a (by simp) a (by simp)
      exact ⟨x,hx,by simpa using hu⟩
    · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp h
      obtain ⟨x,hx,hu,hv⟩ := adj a (by simp) b (by simp)
      exact ⟨x,hx,by simp [hu,hv]⟩
  let U := (tops x).toFinset
  let R := S ∪ (U \ S.image par)
  have lab (p : ℕ) (h : p ∈ U) : par p = p := is_parent (List.mem_toFinset.mp h)
  have full : R.image par = U := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      rcases mem_union.mp hi with hu|hu
      · exact List.mem_toFinset.mpr (top_of_hit (all _ hu))
      · have u := (mem_sdiff.mp hu).1
        rwa [lab _ u]
    · intro h
      by_cases hs : y ∈ S.image par
      · exact image_mono par (subset_union_left : S ⊆ R) hs
      · exact mem_image.mpr ⟨y,mem_union_right _ (mem_sdiff.mpr ⟨h,hs⟩),lab _ h⟩
  have RI : Set.InjOn par (R : Set ℕ) := by
    intro i hi j hj h
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · exact inj a b h
    · rw [lab _ (mem_sdiff.mp b).1] at h
      exact ((mem_sdiff.mp b).2 (mem_image.mpr ⟨i,a,h⟩)).elim
    · rw [lab _ (mem_sdiff.mp a).1] at h
      exact ((mem_sdiff.mp a).2 (mem_image.mpr ⟨j,b,h.symm⟩)).elim
    · rwa [lab _ (mem_sdiff.mp a).1,lab _ (mem_sdiff.mp b).1] at h
  have rmem (i) (hi : i ∈ R) : i ∈ col x := by
    rcases mem_union.mp hi with h|h
    · exact all i h
    exact mk_top (List.mem_toFinset.mp (mem_sdiff.mp h).1)
  refine ⟨R,subset_union_left,?_,fun i hi => bounded (by omega) hx (rmem i hi),
    fun i hi j hj => ⟨x,hx,rmem i hi,rmem j hj⟩,RI⟩
  rw [← card_image_of_injOn RI,full]
  exact tops_card x
end JFive
