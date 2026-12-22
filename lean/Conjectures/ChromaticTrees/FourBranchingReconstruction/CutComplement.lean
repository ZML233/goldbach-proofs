import Conjectures.ChromaticTrees.FourBranchingReconstruction.Layout

noncomputable section
namespace FourCuts
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}

/- Orient the two surviving components by a hub. The excluded vertex,
when there is one, cannot be a hub. -/

variable {V : Finset (Fin n)} {v : Fin n}

theorem full_cut (ht : G.IsTree) (ha : full G A) :
    cut G univ A = 1 ↔ full G (univ \ A) := by
  have h := full_all ht
  have a := separated G (subset_univ A)
  unfold full at *
  rw [card_sdiff_of_subset (subset_univ A)]
  unfold cut
  omega

theorem full_mark (ht : G.IsTree) (ha : full G A) (hv : v ∉ A) :
    cut G univ A + (near G (univ \ A) v).card = 2 ↔ full G ((univ \ {v}) \ A) := by
  have h := full_all ht
  have a := separated G (subset_univ A)
  have b : v ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _,hv⟩
  have c := internal_erase G b
  have d : (univ \ {v}) \ A = (univ \ A).erase v := by
    ext i
    simp only [mem_sdiff,mem_singleton,mem_erase]
    tauto
  unfold full at *
  rw [d,card_erase_of_mem b,card_sdiff_of_subset (subset_univ A)]
  unfold cut
  omega

private theorem low (ht : G.IsTree) (ha : full G A) (hv : v ∉ A) :
    (near G A v).card ≤ 1 := by
  by_cases e : 0 < (near G A v).card
  · exact (ha.extend ht.2 (out_in.mpr ⟨hv,e⟩)).2.le
  omega

theorem keeps_hub (ht : G.IsTree) (hx : x ∈ hubs G)
    (ha : A ⊆ univ \ {v}) (hA : full G A) (hB : full G ((univ \ {v}) \ A)) :
    x ∈ univ \ ({v} : Finset (Fin n)) := by
  apply mem_sdiff.mpr
  refine ⟨mem_univ _,?_⟩
  intro h
  obtain rfl := mem_singleton.mp h
  have a := low ht hA (v := x) (fun b => (mem_sdiff.mp (ha b)).2 (mem_singleton_self x))
  have b := low ht hB (v := x) (fun c =>
    (mem_sdiff.mp (mem_sdiff.mp c).1).2 (mem_singleton_self x))
  have d : near G (univ \ {x}) x = near G univ x := by
    ext i
    simp only [mem_near,mem_sdiff,mem_singleton]
    exact ⟨fun q => ⟨q.1.1,q.2⟩,fun q => ⟨⟨q.1,q.2.ne.symm⟩,q.2⟩⟩
  have c := card_union_le (near G A x) (near G ((univ \ {x}) \ A) x)
  rw [← near_union,union_sdiff_of_subset ha,d,near_all_size] at c
  rw [is_hub] at hx
  omega

def sides (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (f : Finset (Fin n) → Prop) : Uni :=
  ∑ A : Finset (Fin n), if A ⊆ V ∧ full G A ∧ full G (V \ A) ∧ f A then u^A.card else 0

private theorem sides_expand (G : SimpleGraph (Fin n)) (V : Finset (Fin n))
    (f : Finset (Fin n) → Prop) (k : ℕ) :
    (sides G V f).coeff k =
      ∑ A ∈ V.powerset, if full G A ∧ full G (V \ A) ∧ f A ∧ k = A.card
        then (1:ℂ) else 0 := by
  have e : V.powerset = univ.filter fun C => C ⊆ V := by ext; simp
  rw [sides,finsetSum_coeff,e,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  simp only [apply_ite (fun p : Uni => p.coeff k),u,coeff_X_pow,coeff_zero]
  split_ifs <;> first | rfl | tauto

set_option maxHeartbeats 500000 in
theorem sides_split (safe : ∀ A ⊆ V, full G A → full G (V \ A) → x ∈ V) (hk : k ≤ V.card) :
    (sides G V (fun _ => True)).coeff k =
      (sides G V (fun A => x ∈ A)).coeff k +
      (sides G V (fun A => x ∈ A)).coeff (V.card-k) := by
  let f : Finset (Fin n) → ℂ := fun A =>
    if full G A ∧ full G (V \ A) ∧ x ∈ A ∧ V.card-k = A.card then 1 else 0
  have invol (A) (ha : A ∈ V.powerset) : V \ (V \ A) = A := by
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha)
  have e : (∑ A ∈ V.powerset, f (V \ A)) = ∑ A ∈ V.powerset, f A := by
    apply sum_bij (fun A _ => V \ A)
    · exact fun _ _ => mem_powerset.mpr sdiff_subset
    · intro A ha B hb h
      rw [← invol A ha,h,invol B hb]
    · intro A ha
      exact ⟨V \ A,mem_powerset.mpr sdiff_subset,invol A ha⟩
    · exact fun _ _ => rfl
  rw [sides_expand,sides_expand,sides_expand]
  refine Eq.trans (b := _ + ∑ A ∈ V.powerset, f (V \ A)) ?_ (congrArg₂ (· + ·) rfl ?_)
  swap
  ·
    rw [e]
    refine sum_congr rfl fun A _ => ?_
    unfold f
    split_ifs <;> rfl
  rw [← sum_add_distrib]
  refine sum_congr rfl fun A ha => ?_
  have c := card_le_card (mem_powerset.mp ha)
  have z : V.card-k = V.card-A.card ↔ k = A.card := by omega
  simp only [f,invol A ha,card_sdiff_of_subset (mem_powerset.mp ha),z,mem_sdiff]
  by_cases h : full G A ∧ full G (V \ A) ∧ k = A.card
  · have hx := safe A (mem_powerset.mp ha) h.1 h.2.1
    by_cases hy : x ∈ A <;> simp [h.1,h.2.1,h.2.2,hx,hy]
  by_cases hA : full G A
  · by_cases hB : full G (V \ A)
    · have hn : k ≠ A.card := fun q => h ⟨hA,hB,q⟩
      simp [hn]
    simp [hB]
  simp [hA]

def plain (G : SimpleGraph (Fin n)) (f : Finset (Fin n) → Prop) :=
  ∑ A : Finset (Fin n), if full G A ∧ f A then Xv^A.card * Yv^cut G univ A else 0

def flagged (G : SimpleGraph (Fin n)) (f : Finset (Fin n) → Prop) :=
  ∑ A : Finset (Fin n), (if full G A ∧ f A then Xv^A.card * Yv^cut G univ A else 0) *
    mass G (univ \ A)

private theorem xy (i j k : ℕ) :
    (Xv^i * Yv^j).coeff k = if j = k then u^i else 0 := by
  rw [Xv,← map_pow,coeff_C_mul,Yv,coeff_X_pow]
  split_ifs <;> simp_all

theorem plain_eq (ht : G.IsTree) (f : Finset (Fin n) → Prop) :
    (plain G f).coeff 1 = sides G univ f := by
  rw [plain,finsetSum_coeff,sides]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : full G A ∧ f A
  · rw [ite_eq_left h,xy]
    simp [h.1,h.2,full_cut ht h.1]
  simp only [ite_eq_right h,coeff_zero]
  rw [ite_eq_right (by tauto)]

theorem flagged_eq (ht : G.IsTree) (f : Finset (Fin n) → Prop) :
    (flagged G f).coeff 2 = ∑ v, sides G (univ \ {v}) f := by
  unfold flagged sides
  rw [finsetSum_coeff,sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [mass,mul_sum,finsetSum_coeff]
  have e : univ \ A = univ.filter (fun v => v ∉ A) := by ext; simp
  rw [e,sum_filter,← e]
  refine sum_congr rfl fun v _ => ?_
  have a : A ⊆ univ \ {v} ↔ v ∉ A := by
    constructor
    · exact fun h g => (mem_sdiff.mp (h g)).2 (mem_singleton_self _)
    intro h i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun b => h ((mem_singleton.mp b) ▸ hi)⟩
  by_cases hv : v ∉ A
  · rw [ite_eq_left hv]
    by_cases h : full G A ∧ f A
    · rw [ite_eq_left h,mul_assoc,← pow_add,xy]
      simp [a,hv,h.1,h.2,full_mark ht h.1 hv]
    rw [ite_eq_right h,zero_mul,coeff_zero,ite_eq_right (by tauto)]
  simp [hv,a]

theorem orient_one (ht : G.IsTree) (x : Fin n) (hk : k ≤ n) :
    ((gen Xv Yv G univ).coeff 1).coeff k =
      ((st Xv Yv G univ x).coeff 1).coeff k +
      ((st Xv Yv G univ x).coeff 1).coeff (n-k) := by
  have a : gen Xv Yv G univ = plain G (fun _ => True) := by simp [gen,plain]
  have b : st Xv Yv G univ x = plain G (fun A => x ∈ A) := by
    simp [st,plain,front]
    refine sum_congr rfl fun A _ => ?_
    split_ifs <;> rfl
  rw [a,b,plain_eq ht,plain_eq ht]
  have e := sides_split (G := G) (V := univ) (x := x) (k := k)
    (fun _ _ _ _ => mem_univ _) (by simpa using hk)
  simpa only [card_univ,Fintype.card_fin] using e

theorem orient_two (ht : G.IsTree) (hx : x ∈ hubs G) (hk : k ≤ n-1) :
    ((marked G).coeff 2).coeff k =
      ((rootedMark G univ x).coeff 2).coeff k +
      ((rootedMark G univ x).coeff 2).coeff (n-1-k) := by
  have a : marked G = flagged G (fun _ => True) := by simp [marked,flagged,ite_mul]
  have b : rootedMark G univ x = flagged G (fun A => x ∈ A) := by
    simp [rootedMark,flagged,front]
  rw [a,b,flagged_eq ht,flagged_eq ht,finsetSum_coeff,finsetSum_coeff,
    finsetSum_coeff,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  have e : ((univ : Finset (Fin n)) \ {v}).card = n-1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card_singleton]
  have r := sides_split (G := G) (V := univ \ {v}) (x := x) (k := k)
    (fun _ => keeps_hub ht hx) (e.symm ▸ hk)
  rw [e] at r
  exact r

end FourCuts
end
