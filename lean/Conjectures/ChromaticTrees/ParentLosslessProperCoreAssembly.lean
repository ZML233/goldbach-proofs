import Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction
import Conjectures.ChromaticTrees.CsfSubforestInvariantsEngine
/- Using the published tree invariants, uniform pendant reduction, and the
two-branch reconstruction. The bounds, inverse decomposition, and assembly
below follow the reduction requested in the task. -/
namespace BranchAssembly
open SimpleGraph Finset UniformPendant ForestSignature
open scoped Classical
variable {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
noncomputable def bc (G : SimpleGraph (Fin n)) := (univ.filter fun x => 3 ≤ G.degree x).card
theorem farther (ht : G.IsTree) (x y : Fin n) (dx : 2 ≤ G.degree x) :
    ∃ z, G.dist x y < G.dist z y := by
  obtain ⟨p,hp,l⟩ := ht.connected.exists_path_of_dist x y
  obtain ⟨z,hz,ne⟩ := exists_mem_ne (s := G.neighborFinset x) (by rw [card_neighborFinset_eq_degree];omega) p.snd
  have e := (G.mem_neighborFinset x z).mp hz
  have hq := (Walk.cons_isPath_iff e.symm p).mpr ⟨hp,fun h => ne (ht.isAcyclic.eq_snd_of_adj_start hp e h)⟩
  obtain ⟨r,hr,t⟩ := ht.connected.exists_path_of_dist z y
  have h : p.cons e.symm = r := congrArg Subtype.val
    ((ht.isAcyclic.subsingleton_path z y).elim ⟨_,hq⟩ ⟨r,hr⟩)
  exact ⟨z,by rw [← t,← h,Walk.length_cons,l];omega⟩

theorem big (ht : G.IsTree) (h : 3 ≤ bc G) : 8 ≤ n ∧ 4 ≤ G.diam := by
  unfold bc at h
  have hn : 3 ≤ n := h.trans (by simpa using card_le_univ (univ.filter (fun x => 3 ≤ G.degree x)))
  constructor
  · have e := ht.card_edgeFinset
    rw [Fintype.card_fin] at e
    have u : ∑ x, (1 + if 3 ≤ G.degree x then 2 else 0) ≤ ∑ x, G.degree x := by
      apply sum_le_sum
      intro x _
      have := ForestSignature.degree_pos ht (by omega) x
      split <;> omega
    rw [sum_add_distrib,← sum_filter,G.sum_degrees_eq_twice_card_edges] at u
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at u
    omega
  · have claim (x y) (hx : 3 ≤ G.degree x) (hy : 3 ≤ G.degree y) (ne : x ≠ y)
        (d : G.diam < 4) : G.Adj x y := by
      obtain ⟨a,ha⟩ := farther ht x y (by omega)
      obtain ⟨b,hb⟩ := farther ht y a (by omega)
      rw [dist_comm (u := y)] at hb
      have := ht.connected.nonempty
      have H := dist_le_diam (connected_iff_ediam_ne_top.mp ht.connected) (u := b) (v := a)
      have := ht.connected.pos_dist_of_ne ne
      exact dist_eq_one_iff_adj.mp (by omega)
    by_contra! d
    obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp h
    replace hx := (mem_filter.mp hx).2
    replace hy := (mem_filter.mp hy).2
    replace hz := (mem_filter.mp hz).2
    exact ht.dist_ne_of_adj x (claim y z hy hz yz d)
      ((dist_eq_one_iff_adj.mpr (claim x y hx hy xy d)).trans (dist_eq_one_iff_adj.mpr (claim x z hx hz xz d)).symm)
end BranchAssembly
namespace BranchAssembly
open SimpleGraph Finset UniformPendant ForestSignature
open scoped Classical
variable {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
def two (G : SimpleGraph (Fin n)) := good G ∧ ∀ v, 2 ≤ G.degree v → (fans G v).card = 1
theorem decode (ht : G.IsTree) (hn : 3 ≤ n) (t : two G) :
    ∃ k, ∃ J : SimpleGraph (Fin k), J.IsTree ∧ Nonempty (star J 1 ≃g G) := by
  let S := coreV G
  let k := Fintype.card (↥S)
  let e : Fin k ≃ ↥S := (Fintype.equivFin ↥S).symm
  let a := fun i : Fin k => (e i).val
  have high (i) : 2 ≤ G.degree (a i) := core_in.mp (e i).property
  have ai : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  have onto (x) (h : x ∈ S) : ∃ i, a i = x := by
    obtain ⟨i,hi⟩ := e.surjective ⟨x,h⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  let J := G.comap a
  have jt : J.IsTree := by
    have fs : full G S := by
      have eq : S = univ \ leaves G univ := by
        ext x
        have := ForestSignature.degree_pos ht (by omega) x
        simp only [S,core_in,mem_sdiff,mem_univ,leaf_all,true_and]
        omega
      rw [eq]
      exact (full_all ht).prune ht.isAcyclic (by simpa) (Subset.refl _)
    let f : J ≃g G.induce (S : Set _) := ⟨e,by intros; rfl⟩
    exact f.isTree_iff.mpr (tree_of_full ht.isAcyclic fs)
  refine ⟨k,J,jt,?_⟩
  choose b hb using fun i => card_eq_one.mp (t.2 _ (high i))
  have fan (i) : G.Adj (a i) (b i) ∧ G.degree (b i) = 1 := fan_in.mp (by rw [hb];simp)
  have only (i) (x) : G.Adj (b i) x ↔ x = a i :=
    ⟨fun q => leaf_unique (fan i).2 q (fan i).1.symm,by rintro rfl; exact (fan i).1.symm⟩
  have ne (i j) : a i ≠ b j := by
    intro h
    have H := high i
    rw [h,(fan j).2] at H
    omega
  have bi : Function.Injective b := by
    intro i j h
    exact ai ((only j _).mp (by rw [← h];exact (fan i).1.symm))
  let F := fun x : Fin (k*(1+1)) => if (finProdFinEquiv.symm x : Fin k × Fin (1+1)).2.val = 0
    then a (base k 1 x) else b (base k 1 x)
  have fr (i) : F (root 1 i) = a i := by simp only [F,root,v,base,Equiv.symm_apply_apply];simp
  have fl (i) (r : Fin 1) : F (leaf i r) = b i := by simp only [F,leaf,v,base,Equiv.symm_apply_apply];simp
  have fi : Function.Injective F := by
    intro x y
    rcases casesV x with ⟨i,rfl⟩|⟨i,r,rfl⟩ <;> rcases casesV y with ⟨j,rfl⟩|⟨j,s,rfl⟩
    · simp [fr,ai.eq_iff]
    · simp [fr,fl,ne]
    · simp [fr,fl,Ne.symm (ne j i)]
    · simp [fl,bi.eq_iff,Subsingleton.elim r s]
  have fs : Function.Surjective F := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨i,rfl⟩ := onto x hx
      exact ⟨_,fr i⟩
    have d : G.degree x = 1 := by
      have := ForestSignature.degree_pos ht (by omega) x
      simp only [S,core_in] at hx
      omega
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by simp [d])
    have xu := (G.mem_neighborFinset x u).mp hu
    obtain ⟨i,rfl⟩ := onto u ((not_both ht hn xu).resolve_left hx)
    have h := fan_in.mpr (show G.Adj (a i) x ∧ G.degree x = 1 from ⟨xu.symm,d⟩)
    rw [hb,mem_singleton] at h
    exact ⟨leaf i (0:Fin 1),(fl i 0).trans h.symm⟩
  refine ⟨⟨Equiv.ofBijective F ⟨fi,fs⟩,?_⟩⟩
  intro x y
  change G.Adj (F x) (F y) ↔ (star J 1).Adj x y
  rcases casesV x with ⟨i,rfl⟩|⟨i,r,rfl⟩ <;> rcases casesV y with ⟨j,rfl⟩|⟨j,s,rfl⟩
  · rw [fr,fr,rrAdj];rfl
  · rw [fr,fl,adj_comm,only,rlAdj,ai.eq_iff]
  · rw [fr,fl,only,lrAdj,ai.eq_iff,eq_comm]
  · simp [fl,only,Ne.symm (ne i j)]
end BranchAssembly
namespace BranchAssembly
open SimpleGraph Finset UniformPendant ForestSignature
open scoped Classical
variable {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
theorem invariance (f : G ≃g H) : same G H := by
  intro l
  unfold χ
  let e := Equiv.arrowCongr f.toEquiv (Equiv.refl (Fin l))
  apply Fintype.sum_equiv e
  intro c
  have ce (x) : e c (f x) = c x := by change c (f.toEquiv.symm (f.toEquiv x)) = c x;rw [Equiv.symm_apply_apply]
  have pr : (∀ u v, G.Adj u v → c u ≠ c v) ↔ (∀ u v, H.Adj u v → e c u ≠ e c v) := by
    constructor
    · intro h x y
      obtain ⟨i,rfl⟩ := f.surjective x
      obtain ⟨j,rfl⟩ := f.surjective y
      rw [ce,ce,f.map_adj_iff]
      exact h i j
    · intro h x y g
      simpa only [ce] using h (f x) (f y) (f.map_adj_iff.mpr g)
  simp only [← pr]
  congr 1
  apply Fintype.prod_equiv f.toEquiv
  intro x
  rw [show f.toEquiv x = f x from rfl,ce]
theorem enough (ht : G.IsTree) (d : G.diam = 9) : 3 ≤ n := by
  have := ht.connected.nonempty
  obtain ⟨x,y,e⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp,l⟩ := ht.connected.exists_path_of_dist x y
  have := walk_size hp
  have hh := p.support.toFinset.card_le_univ
  rw [Fintype.card_fin] at hh
  omega
end BranchAssembly

open SimpleGraph Finset UniformPendant ForestSignature BranchAssembly
set_option maxHeartbeats 1000000 in

theorem Conjectures.ChromaticTrees.ParentLosslessProperCoreAssembly : (by
  classical
  let chromSymPoly {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : MvPolynomial (Fin k) ℤ :=
    ∑ c : (Fin n → Fin k),
      if (∀ u v : Fin n, T.Adj u v → c u ≠ c v) then ∏ v : Fin n, MvPolynomial.X (c v) else 0
  let OrdinaryCSFEq {n m : ℕ} (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)) : Prop :=
    ∀ k : ℕ, chromSymPoly T k = chromSymPoly T' k
  let branchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n => 3 ≤ T.degree v).card
  let leafNeighborCount {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ T.degree u = 1).card
  let IsProperTree {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    ∀ v : Fin n, T.degree v = 1 ∨ ∃ u : Fin n, T.Adj v u ∧ T.degree u = 1
  let IsTwoWeightedProper {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
    IsProperTree T ∧ ∀ v : Fin n, (2 ≤ T.degree v → leafNeighborCount T v = 1)
  let coreBranchCount {n : ℕ} (T : SimpleGraph (Fin n)) : ℕ :=
    (Finset.univ.filter fun v : Fin n =>
      2 ≤ T.degree v ∧
      3 ≤ (Finset.univ.filter fun u : Fin n => T.Adj v u ∧ 2 ≤ T.degree u).card).card
  let ParentConjecture : Prop :=
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → OrdinaryCSFEq T T' → Nonempty (T ≃g T'))
  let ProperCoreConjecture : Prop :=
    (∀ (n m : ℕ) (P : SimpleGraph (Fin n)) (P' : SimpleGraph (Fin m)),
      P.IsTree → P'.IsTree → IsTwoWeightedProper P → IsTwoWeightedProper P' →
      3 ≤ coreBranchCount P → 3 ≤ coreBranchCount P' → 6 ≤ P.diam → 16 ≤ n →
      OrdinaryCSFEq P P' → Nonempty (P ≃g P'))
  let DiamSevenConjecture : Prop :=
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → T.diam = 7 → OrdinaryCSFEq T T' → Nonempty (T ≃g T'))
  let ThreeBranchConjecture : Prop :=
    (∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
      T.IsTree → T'.IsTree → branchCount T = 3 → OrdinaryCSFEq T T' → Nonempty (T ≃g T'))
  exact
    (ProperCoreConjecture ↔ ParentConjecture) ∧
    (DiamSevenConjecture →
      ∀ (n m : ℕ) (P : SimpleGraph (Fin n)) (P' : SimpleGraph (Fin m)),
        P.IsTree → P'.IsTree → IsTwoWeightedProper P → P.diam = 9 →
        OrdinaryCSFEq P P' → Nonempty (P ≃g P')) ∧
    (ThreeBranchConjecture →
      ∀ (n m : ℕ) (T : SimpleGraph (Fin n)) (T' : SimpleGraph (Fin m)),
        T.IsTree → T'.IsTree → branchCount T ≤ 3 →
        OrdinaryCSFEq T T' → Nonempty (T ≃g T'))) := by
  classical
  intro chromSymPoly OrdinaryCSFEq branchCount leafNeighborCount IsProperTree
    IsTwoWeightedProper coreBranchCount ParentConjecture ProperCoreConjecture
    DiamSevenConjecture ThreeBranchConjecture
  have small := Conjectures.ChromaticTrees.AtMostTwoBranchingReconstruction
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro h n m T U ht hu eq
    by_cases b : branchCount T ≤ 2
    · exact small n m T U ht hu b eq
    have s : same T U := eq
    have e := same_order s
    subst m
    have bt : 3 ≤ bc T := Nat.lt_of_not_ge b
    have bu : 3 ≤ bc U := by
      have d := (stats ht hu (recover ht hu s)).degrees (3 ≤ ·)
      exact bt.trans_eq d
    obtain ⟨hn,hd⟩ := big ht bt
    have iso := h _ _ (star T 1) (star U 1) (treeStar T ht _) (treeStar U hu _)
      (properStar T (by decide)) (properStar U (by decide))
      (bt.trans_eq (branches T ht (by decide : 1 ≤ 1) (by omega)).symm)
      (bu.trans_eq (branches U hu (by decide : 1 ≤ 1) (by omega)).symm)
      (by rw [diamStar T ht (by decide) (by omega)];omega) (by omega)
      ((same_star_iff T U (by decide : 1 ≤ 1)).mp s)
    exact (iso_iff T U ht (by decide : 1 ≤ 1)).mpr iso
  · intro h n m P Q hp hq _ _ _ _ _ _ eq
    exact h n m P Q hp hq eq
  · intro h n m P Q hp hq p d eq
    have s : same P Q := eq
    have e := same_order s
    subst m
    have w : two P := p
    have q : two Q := by
      obtain ⟨g,t⟩ := transport_good hp hq s w.1
      refine ⟨g,?_⟩
      intro v hv
      have z : 1+(fans Q v).card ∈ weights Q :=
        Multiset.mem_map.mpr ⟨v,core_in.mpr hv,rfl⟩
      rw [← t] at z
      obtain ⟨x,hx,hxv⟩ := Multiset.mem_map.mp z
      have f := w.2 x (core_in.mp hx)
      change 1+(fans P x).card = 1+(fans Q v).card at hxv
      omega
    have hn := enough hp d
    obtain ⟨k,A,ha,⟨a⟩⟩ := decode hp hn w
    obtain ⟨l,B,hb,⟨b⟩⟩ := decode hq hn q
    have ax : same (star A 1) (star B 1) := fun i =>
      (invariance a i).trans ((s i).trans (invariance b i).symm)
    have ab := (same_star_iff A B (by decide : 1 ≤ 1)).mpr ax
    have da : A.diam = 7 := by
      have ca := a.card_eq
      rw [Fintype.card_fin,Fintype.card_fin] at ca
      have hk : 2 ≤ k := by omega
      have sd := invariance a
      have ds : (star A 1).diam = P.diam :=
        ((Conjectures.ChromaticTrees.CsfSubforestInvariantsEngine _ _ _ _ (treeStar A ha 1) hp).2 sd).2.2.2.2.2.1
      rw [diamStar A ha (by decide) hk,d] at ds
      omega
    obtain ⟨g⟩ := (iso_iff A B ha (by decide : 1 ≤ 1)).mp (h k l A B ha hb da ab)
    exact ⟨(a.symm.trans g).trans b⟩
  · intro h n m T U ht hu b eq
    rcases b.eq_or_lt with e|l
    · exact h n m T U ht hu e eq
    exact small n m T U ht hu (show branchCount T ≤ 2 by omega) eq
