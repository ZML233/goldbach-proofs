import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


open Finset
open scoped BigOperators

namespace BucketHall

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem fiber_card {T : Type*} [Fintype T] [DecidableEq T]
    (r : T → ℕ) (t : T) :
    ((univ : Finset (Σ i : T, Fin (r i))).filter (fun x => x.1 = t)).card = r t := by
  classical
  have he : (univ : Finset (Σ i : T, Fin (r i))).filter (fun x => x.1 = t) =
      ({t} : Finset T).sigma (fun i => (univ : Finset (Fin (r i)))) := by
    ext x
    simp
  rw [he,Finset.card_sigma]
  simp

theorem exists_weight (r : A → ℕ) (c : B → ℕ) (E : A → B → Prop) [DecidableRel E]
    (htotal : (∑ i : A, r i) = ∑ j : B, c j)
    (hHall : ∀ U : Finset A,
      (∑ i ∈ U, r i) ≤ ∑ j ∈ (univ : Finset B).filter (fun j => ∃ i ∈ U, E i j), c j) :
    ∃ w : A → B → ℕ,
      (∀ i, ∑ j : B, w i j = r i) ∧
      (∀ j, ∑ i : A, w i j = c j) ∧
      ∀ i j, w i j ≠ 0 → E i j := by
  classical
  let L := Σ i : A, Fin (r i)
  let R := Σ j : B, Fin (c j)
  let t : L → Finset R := fun x => (univ : Finset R).filter (fun y => E x.1 y.1)
  have hS : ∀ S : Finset L, S.card ≤ (S.biUnion t).card := by
    intro S
    let U : Finset A := S.image Sigma.fst
    let V := (univ : Finset B).filter (fun j => ∃ i ∈ U, E i j)
    have hleft : S.card ≤ ∑ i ∈ U, r i := by
      have hh : S ⊆ U.sigma (fun i => (univ : Finset (Fin (r i)))) := by
        intro x hx
        exact mem_sigma.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
      have hb := card_le_card hh
      rw [Finset.card_sigma] at hb
      simpa using hb
    have hright : (S.biUnion t).card = ∑ j ∈ V, c j := by
      have he : S.biUnion t = V.sigma (fun j => (univ : Finset (Fin (c j)))) := by
        ext y
        constructor
        · intro hy
          obtain ⟨x,hx,hxy⟩ := mem_biUnion.mp hy
          have hE : E x.1 y.1 := (mem_filter.mp hxy).2
          exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,x.1,mem_image_of_mem _ hx,hE⟩,mem_univ _⟩
        · intro hy
          obtain ⟨hyV,_⟩ := mem_sigma.mp hy
          obtain ⟨i,hi,hE⟩ := (mem_filter.mp hyV).2
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
          exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hE⟩⟩
      rw [he,Finset.card_sigma]
      simp
    rw [hright]
    exact hleft.trans (hHall U)
  obtain ⟨f,hf,hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hS
  have hcard : Fintype.card L = Fintype.card R := by
    simpa [L,R] using htotal
  have hsurj : Function.Surjective f := by
    by_contra h
    exact (Fintype.card_lt_of_injective_not_surjective f hf h).ne hcard
  let w : A → B → ℕ := fun i j => ((univ : Finset L).filter
    (fun x => x.1 = i ∧ (f x).1 = j)).card
  refine ⟨w,?_,?_,?_⟩
  · intro i
    let U : Finset L := univ.filter (fun x => x.1 = i)
    have hpart : U.card = ∑ j : B, (U.filter (fun x => (f x).1 = j)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun x => (f x).1) (fun _ _ => mem_univ _)
    have hu : U.card = r i := fiber_card r i
    calc
      ∑ j : B, w i j = ∑ j : B, (U.filter (fun x => (f x).1 = j)).card := by
        apply sum_congr rfl
        intro j hj
        simp [w,U,filter_filter]
      _ = U.card := hpart.symm
      _ = r i := hu
  · intro j
    let U : Finset L := univ.filter (fun x => (f x).1 = j)
    let V : Finset R := univ.filter (fun x => x.1 = j)
    have hpart : U.card = ∑ i : A, (U.filter (fun x => x.1 = i)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (fun _ _ => mem_univ _)
    have hUV : U.card = V.card := by
      have he : U.image f = V := by
        ext y
        simp only [U,V,mem_image,mem_filter,mem_univ,true_and]
        constructor
        · rintro ⟨x,hx,rfl⟩; exact hx
        · intro hy
          obtain ⟨x,rfl⟩ := hsurj y
          exact ⟨x,hy,rfl⟩
      rw [← he,card_image_of_injective _ hf]
    calc
      ∑ i : A, w i j = ∑ i : A, (U.filter (fun x => x.1 = i)).card := by
        apply sum_congr rfl
        intro i hi
        simp [w,U,filter_filter,and_comm]
      _ = U.card := hpart.symm
      _ = V.card := hUV
      _ = c j := fiber_card c j
  · intro i j hij
    have hnon : ((univ : Finset L).filter
      (fun x => x.1 = i ∧ (f x).1 = j)).Nonempty := card_pos.mp (Nat.pos_of_ne_zero hij)
    obtain ⟨x,hx⟩ := hnon
    have hh := (mem_filter.mp hx).2
    have hE := (mem_filter.mp (hft x)).2
    exact hh.1 ▸ hh.2 ▸ hE

end BucketHall


open Finset
open scoped BigOperators
open SimpleGraph

namespace BucketCycle

private theorem list_zero {D : Type*} (f : D → ℤ) (ds : List D)
    (h : ∀ d ∈ ds, f d = 0) : (ds.map f).sum = 0 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons,h d (by simp),ih (fun x hx => h x (by simp [hx])),zero_add]

private theorem rare_sum {D E : Type*} (code : D → E) (f : D → ℤ) (e : E)
    (bound : ∀ d, -1 ≤ f d ∧ f d ≤ 1)
    (support : ∀ d, f d ≠ 0 → code d = e) (ds : List D)
    (nodup : (ds.map code).Nodup) :
    -1 ≤ (ds.map f).sum ∧ (ds.map f).sum ≤ 1 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at nodup
    simp only [List.map_cons, List.sum_cons]
    by_cases hz : f d = 0
    · rw [hz, zero_add]
      exact ih nodup.2
    · have he := support d hz
      have htail : (ds.map f).sum = 0 := list_zero f ds (fun u hu => by
        by_contra hne
        exact nodup.1 (List.mem_map.mpr ⟨u,hu,(support u hne).trans he.symm⟩))
      simpa [htail] using bound d

private theorem rare_sum_eq_of_mem {D E : Type*} (code : D → E) (f : D → ℤ) (e : E)
    (support : ∀ d, f d ≠ 0 → code d = e) (ds : List D)
    (nodup : (ds.map code).Nodup) (d : D) (hd : d ∈ ds) (hf : f d ≠ 0) :
    (ds.map f).sum = f d := by
  induction ds with
  | nil => simp at hd
  | cons u us ih =>
    simp only [List.map_cons, List.nodup_cons] at nodup
    simp only [List.mem_cons] at hd
    simp only [List.map_cons, List.sum_cons]
    rcases hd with rfl | hd
    · have he := support d hf
      have hsum : (us.map f).sum = 0 := list_zero f us (fun v hv => by
        by_contra hn
        exact nodup.1 (List.mem_map.mpr ⟨v,hv,(support v hn).trans he.symm⟩))
      rw [hsum,add_zero]
    · have hu : f u = 0 := by
        by_contra hne
        exact nodup.1 (List.mem_map.mpr ⟨d,hd,(support d hf).trans (support u hne).symm⟩)
      rw [hu,zero_add,ih nodup.2 hd]

private theorem walk_balance {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (f : V → ℤ) :
    (p.darts.map (fun d => f d.fst - f d.snd)).sum = f u - f v := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    simp [SimpleGraph.Walk.darts, ih]

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable {G : SimpleGraph (A ⊕ B)}

private def dartSign (d : G.Dart) (i : A) (j : B) : ℤ :=
  if d.fst = Sum.inl i ∧ d.snd = Sum.inr j then 1
  else if d.fst = Sum.inr j ∧ d.snd = Sum.inl i then -1 else 0

private theorem sign_bound (d : G.Dart) (i : A) (j : B) :
    -1 ≤ dartSign d i j ∧ dartSign d i j ≤ 1 := by
  unfold dartSign
  split_ifs <;> norm_num

private theorem sign_edge (d : G.Dart) (i : A) (j : B)
    (h : dartSign d i j ≠ 0) :
    d.edge = s(Sum.inl i, Sum.inr j) := by
  unfold dartSign at h
  split_ifs at h with h1 h2
  · change s(d.fst,d.snd) = _
    rw [h1.1,h1.2]
  · change s(d.fst,d.snd) = _
    rw [h2.1,h2.2,Sym2.eq_swap]
  · simp at h

private theorem row_sign (hcross : ∀ d : G.Dart,
      (∃ i j, d.fst = Sum.inl i ∧ d.snd = Sum.inr j) ∨
      (∃ i j, d.fst = Sum.inr j ∧ d.snd = Sum.inl i))
    (d : G.Dart) (i : A) :
    ∑ j : B, dartSign d i j =
      (if d.fst = Sum.inl i then 1 else 0) - (if d.snd = Sum.inl i then 1 else 0) := by
  rcases hcross d with ⟨i',j',h1,h2⟩ | ⟨i',j',h1,h2⟩
  · by_cases hi : i'=i
    · subst i'
      simp [dartSign,h1,h2]
    · simp [dartSign,h1,h2,hi]
  · by_cases hi : i'=i
    · subst i'
      simp [dartSign,h1,h2]
    · simp [dartSign,h1,h2,hi]

private theorem col_sign (hcross : ∀ d : G.Dart,
      (∃ i j, d.fst = Sum.inl i ∧ d.snd = Sum.inr j) ∨
      (∃ i j, d.fst = Sum.inr j ∧ d.snd = Sum.inl i))
    (d : G.Dart) (j : B) :
    ∑ i : A, dartSign d i j =
      (if d.snd = Sum.inr j then 1 else 0) - (if d.fst = Sum.inr j then 1 else 0) := by
  rcases hcross d with ⟨i',j',h1,h2⟩ | ⟨i',j',h1,h2⟩
  · by_cases hj : j'=j
    · subst j'
      simp [dartSign,h1,h2]
    · simp [dartSign,h1,h2,hj]
  · by_cases hj : j'=j
    · subst j'
      simp [dartSign,h1,h2]
    · simp [dartSign,h1,h2,hj]

private theorem sum_list_comm {D I : Type*} [Fintype I]
    (l : List D) (f : D → I → ℤ) :
    (∑ i : I, (l.map (fun d => f d i)).sum) =
      (l.map (fun d => ∑ i : I, f d i)).sum := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [Finset.sum_add_distrib, ih]

/-- A circuit in a bipartite graph supports a nonzero integral circulation
with every entry in {-1,0,1}. -/
theorem direction (hcross : ∀ d : G.Dart,
      (∃ i j, d.fst = Sum.inl i ∧ d.snd = Sum.inr j) ∨
      (∃ i j, d.fst = Sum.inr j ∧ d.snd = Sum.inl i))
    {u : A ⊕ B} (p : G.Walk u u) (hp : p.IsCircuit) :
    ∃ v : A → B → ℤ,
      (∀ i j, -1 ≤ v i j ∧ v i j ≤ 1) ∧
      (∀ i j, v i j ≠ 0 → G.Adj (Sum.inl i) (Sum.inr j)) ∧
      (∀ i, ∑ j : B, v i j = 0) ∧
      (∀ j, ∑ i : A, v i j = 0) ∧
      ∃ i j, v i j ≠ 0 := by
  classical
  let f : A → B → ℤ := fun i j => (p.darts.map (fun d => dartSign d i j)).sum
  have hn : (p.darts.map Dart.edge).Nodup := hp.isTrail.edges_nodup
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact rare_sum Dart.edge (fun d => dartSign d i j) _ (fun d => sign_bound d i j)
      (fun d h => sign_edge d i j h) p.darts hn
  · intro i j hv
    by_contra hadj
    apply hv
    apply list_zero
    intro d hd
    unfold dartSign
    split_ifs with h1 h2
    · exact (hadj (h1.1 ▸ h1.2 ▸ d.adj)).elim
    · exact (hadj (h2.2 ▸ h2.1 ▸ d.adj.symm)).elim
    · rfl
  · intro i
    change (∑ j : B, (p.darts.map (fun d => dartSign d i j)).sum) = 0
    rw [sum_list_comm]
    simp only [row_sign hcross]
    simpa using walk_balance p (fun x => if x = Sum.inl i then 1 else 0)
  · intro j
    change (∑ i : A, (p.darts.map (fun d => dartSign d i j)).sum) = 0
    rw [sum_list_comm]
    simp only [col_sign hcross]
    have he (ds : List G.Dart) :
        (ds.map (fun d => (if d.snd = Sum.inr j then (1:ℤ) else 0) -
          (if d.fst = Sum.inr j then 1 else 0))).sum =
        -(ds.map (fun d => (if d.fst = Sum.inr j then (1:ℤ) else 0) -
          (if d.snd = Sum.inr j then 1 else 0))).sum := by
      induction ds with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons,List.sum_cons]
        rw [ih]
        ring
    rw [he]
    simpa using congrArg Neg.neg (walk_balance p (fun x => if x = Sum.inr j then 1 else 0))
  · have hne : p.darts ≠ [] := by
      intro h
      apply hp.ne_nil
      cases p with
      | nil => rfl
      | cons h' p' => simp [Walk.darts] at h
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil p.darts hne
    rcases hcross d with ⟨i,j,h1,h2⟩ | ⟨i,j,h1,h2⟩
    · have hs : dartSign d i j = 1 := by simp [dartSign,h1,h2]
      have hh := rare_sum_eq_of_mem Dart.edge (fun d => dartSign d i j)
        _ (fun d h => sign_edge d i j h) p.darts hn d hd (by rw [hs]; norm_num)
      exact ⟨i,j,by change (p.darts.map (fun d => dartSign d i j)).sum ≠ 0; rw [hh,hs]; norm_num⟩
    · have hs : dartSign d i j = -1 := by simp [dartSign,h1,h2]
      have hh := rare_sum_eq_of_mem Dart.edge (fun d => dartSign d i j)
        _ (fun d h => sign_edge d i j h) p.darts hn d hd (by rw [hs]; norm_num)
      exact ⟨i,j,by change (p.darts.map (fun d => dartSign d i j)).sum ≠ 0; rw [hh,hs]; norm_num⟩

end BucketCycle



open Finset
open scoped BigOperators

namespace BucketPerturb

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem decrease_negative (w : A → B → ℕ) (v : A → B → ℤ)
    (hbound : ∀ i j, -1 ≤ v i j ∧ v i j ≤ 1)
    (hsupp : ∀ i j, v i j ≠ 0 → 0 < w i j)
    (hrow : ∀ i, ∑ j : B, v i j = 0)
    (hcol : ∀ j, ∑ i : A, v i j = 0)
    (hneg : ∃ i j, v i j < 0) :
    ∃ q : A → B → ℕ,
      (∀ i, ∑ j : B, q i j = ∑ j : B, w i j) ∧
      (∀ j, ∑ i : A, q i j = ∑ i : A, w i j) ∧
      (∀ i j, q i j ≠ 0 → w i j ≠ 0) ∧
      ((univ : Finset (A × B)).filter (fun p => q p.1 p.2 ≠ 0)).card <
        ((univ : Finset (A × B)).filter (fun p => w p.1 p.2 ≠ 0)).card := by
  classical
  let N := (univ : Finset (A × B)).filter (fun p => v p.1 p.2 < 0)
  let W := N.image (fun p => w p.1 p.2)
  obtain ⟨i,j,hij⟩ := hneg
  have hn : N.Nonempty := ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩⟩
  have hW : W.Nonempty := hn.image _
  let m := W.min' hW
  have hm : m ∈ W := min'_mem _ _
  obtain ⟨p,hp,hpm⟩ := mem_image.mp hm
  have hpn : v p.1 p.2 < 0 := (mem_filter.mp hp).2
  have hmpos : 0 < m := hpm ▸ hsupp p.1 p.2 (ne_of_lt hpn)
  let q : A → B → ℕ := fun i j => Int.toNat ((w i j : ℤ) + (m:ℤ)*v i j)
  have hnon : ∀ i j, 0 ≤ (w i j : ℤ) + (m:ℤ)*v i j := by
    intro i j
    by_cases hneg : v i j < 0
    · have hv : v i j = -1 := by have hb := (hbound i j).1; omega
      have hle : m ≤ w i j := min'_le _ _ (mem_image.mpr
        ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hneg⟩,rfl⟩)
      rw [hv]
      have hle' : (m:ℤ) ≤ w i j := by exact_mod_cast hle
      linarith
    · have hh : 0 ≤ (m:ℤ)*v i j := mul_nonneg (by positivity) (le_of_not_gt hneg)
      linarith [Int.natCast_nonneg (w i j)]
  have hq : ∀ i j, (q i j : ℤ) = (w i j : ℤ) + (m:ℤ)*v i j :=
    fun i j => Int.toNat_of_nonneg (hnon i j)
  refine ⟨q,?_,?_,?_,?_⟩
  · intro i
    have h : (∑ j : B, (q i j : ℤ)) = ∑ j : B, (w i j : ℤ) := by
      simp only [hq, sum_add_distrib, ← mul_sum, hrow, mul_zero, add_zero]
    exact_mod_cast h
  · intro j
    have h : (∑ i : A, (q i j : ℤ)) = ∑ i : A, (w i j : ℤ) := by
      simp only [hq, sum_add_distrib, ← mul_sum, hcol, mul_zero, add_zero]
    exact_mod_cast h
  · intro i j hq0 hw0
    have hv : v i j = 0 := by
      by_contra hv
      exact (Nat.ne_of_gt (hsupp i j hv)) hw0
    exact hq0 (by simp [q,hw0,hv])
  · apply card_lt_card
    apply ssubset_iff_subset_ne.mpr
    constructor
    · intro r hr
      obtain ⟨_,hrq⟩ := mem_filter.mp hr
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      intro hw
      have hv : v r.1 r.2 = 0 := by
        by_contra hv
        exact (Nat.ne_of_gt (hsupp r.1 r.2 hv)) hw
      exact hrq (by simp [q,hw,hv])
    · intro h
      have hvp : v p.1 p.2 = -1 := by have hb := (hbound p.1 p.2).1; omega
      have hw : p ∈ (univ : Finset (A × B)).filter (fun p => w p.1 p.2 ≠ 0) :=
        mem_filter.mpr ⟨mem_univ _,Nat.ne_of_gt (hsupp p.1 p.2 (ne_of_lt hpn))⟩
      rw [← h] at hw
      exact (mem_filter.mp hw).2 (by simp [q,hpm,hvp])

theorem decrease (w : A → B → ℕ) (v : A → B → ℤ)
    (hbound : ∀ i j, -1 ≤ v i j ∧ v i j ≤ 1)
    (hsupp : ∀ i j, v i j ≠ 0 → 0 < w i j)
    (hrow : ∀ i, ∑ j : B, v i j = 0)
    (hcol : ∀ j, ∑ i : A, v i j = 0)
    (hne : ∃ i j, v i j ≠ 0) :
    ∃ q : A → B → ℕ,
      (∀ i, ∑ j : B, q i j = ∑ j : B, w i j) ∧
      (∀ j, ∑ i : A, q i j = ∑ i : A, w i j) ∧
      (∀ i j, q i j ≠ 0 → w i j ≠ 0) ∧
      ((univ : Finset (A × B)).filter (fun p => q p.1 p.2 ≠ 0)).card <
        ((univ : Finset (A × B)).filter (fun p => w p.1 p.2 ≠ 0)).card := by
  by_cases h : ∃ i j, v i j < 0
  · exact decrease_negative w v hbound hsupp hrow hcol h
  · obtain ⟨i,j,hij⟩ := hne
    apply decrease_negative w (fun i j => -v i j)
    · intro i j
      have hb := hbound i j
      constructor <;> linarith
    · intro i j hv
      exact hsupp i j (by simpa using hv)
    · intro i
      rw [sum_neg_distrib,hrow]; simp
    · intro j
      rw [sum_neg_distrib,hcol]; simp
    · have hpos : 0 < v i j := by
        have hge : ¬ v i j < 0 := fun h' => h ⟨i,j,h'⟩
        omega
      exact ⟨i,j,neg_lt_zero.mpr hpos⟩

end BucketPerturb



open Finset SimpleGraph
open scoped BigOperators

namespace BucketSparse

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private def supportGraph (w : A → B → ℕ) : SimpleGraph (A ⊕ B) where
  Adj x y := match x,y with
    | Sum.inl i, Sum.inr j => w i j ≠ 0
    | Sum.inr j, Sum.inl i => w i j ≠ 0
    | _,_ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

private theorem cross (w : A → B → ℕ) (d : (supportGraph w).Dart) :
    (∃ i j, d.fst = Sum.inl i ∧ d.snd = Sum.inr j) ∨
    (∃ i j, d.fst = Sum.inr j ∧ d.snd = Sum.inl i) := by
  rcases d with ⟨⟨x,y⟩,h⟩
  cases x with
  | inl i =>
    cases y with
    | inl i' => exact (show False from h).elim
    | inr j => exact Or.inl ⟨i,j,rfl,rfl⟩
  | inr j =>
    cases y with
    | inl i => exact Or.inr ⟨i,j,rfl,rfl⟩
    | inr j' => exact (show False from h).elim

private theorem acyclic_min (w : A → B → ℕ)
    (hmin : ∀ q : A → B → ℕ,
      (∀ i, ∑ j : B, q i j = ∑ j : B, w i j) →
      (∀ j, ∑ i : A, q i j = ∑ i : A, w i j) →
      (∀ i j, q i j ≠ 0 → w i j ≠ 0) →
      ((univ : Finset (A × B)).filter (fun p => w p.1 p.2 ≠ 0)).card ≤
        ((univ : Finset (A × B)).filter (fun p => q p.1 p.2 ≠ 0)).card) :
    (supportGraph w).IsAcyclic := by
  by_contra h
  obtain ⟨u,p,hp⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp h
  obtain ⟨v,hb,hs,hr,hc,hne⟩ := BucketCycle.direction (cross w) p hp.isCircuit
  obtain ⟨q,hqr,hqc,hqs,hlt⟩ :=
    BucketPerturb.decrease w v hb (fun i j hv => Nat.pos_of_ne_zero (hs i j hv)) hr hc hne
  exact hlt.not_ge (hmin q hqr hqc hqs)

private theorem support_bound (w : A → B → ℕ) (k : ℕ) (a : A → Fin k) (b : B → Fin k)
    (ha : Function.Surjective a) (hlabel : ∀ i j, w i j ≠ 0 → a i = b j)
    (hacyc : (supportGraph w).IsAcyclic) :
    ((univ : Finset (A × B)).filter (fun p => w p.1 p.2 ≠ 0)).card + k ≤
      Fintype.card A + Fintype.card B := by
  classical
  let G := supportGraph w
  let label : A ⊕ B → Fin k := Sum.elim a b
  have hstep : ∀ {x y}, G.Adj x y → label x = label y := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl i' => exact (show False from h).elim
      | inr j => exact hlabel i j h
    | inr j =>
      cases y with
      | inl i => exact (hlabel i j h).symm
      | inr j' => exact (show False from h).elim
  have hpath {x y : A ⊕ B} (p : G.Walk x y) : label x = label y := by
    induction p with
    | nil => rfl
    | cons h p ih => exact (hstep h).trans ih
  let f : G.ConnectedComponent → Fin k := SimpleGraph.ConnectedComponent.lift label (fun _ _ p _ => hpath p)
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨i,hi⟩ := ha z
    exact ⟨G.connectedComponentMk (Sum.inl i),hi⟩
  letI := Fintype.ofFinite G.ConnectedComponent
  have hcomp : k ≤ Nat.card G.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_surjective f hf
  letI := Classical.decEq (Sym2 (A ⊕ B))
  have hEdges : ((univ : Finset (A × B)).filter (fun p => w p.1 p.2 ≠ 0)).card ≤
      G.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    change _ ≤ G.edgeFinset.card
    apply Finset.card_le_card_of_injOn (fun p => s(Sum.inl p.1,Sum.inr p.2))
    · intro p hp
      apply SimpleGraph.mem_edgeFinset.mpr
      change w p.1 p.2 ≠ 0
      exact (Finset.mem_filter.mp hp).2
    · intro p hp q hq hpq
      have h := Sym2.eq_iff.mp hpq
      rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · cases h1
  have hc := hacyc.ncard_edgeSet_add_card_connectedComponent
  change G.edgeSet.ncard + Nat.card G.ConnectedComponent = Nat.card (A ⊕ B) at hc
  have hc' : Nat.card (A ⊕ B) = Fintype.card A + Fintype.card B := by simp [Nat.card_eq_fintype_card]
  omega

theorem sparse_weights (r : A → ℕ) (c : B → ℕ) (E : A → B → Prop)
    (k : ℕ) (a : A → Fin k) (b : B → Fin k) (ha : Function.Surjective a)
    (he : ∀ i j, E i j → a i = b j)
    (hw : ∃ w : A → B → ℕ,
      (∀ i, ∑ j : B, w i j = r i) ∧
      (∀ j, ∑ i : A, w i j = c j) ∧
      (∀ i j, w i j ≠ 0 → E i j)) :
    ∃ w : A → B → ℕ,
      (∀ i, ∑ j : B, w i j = r i) ∧
      (∀ j, ∑ i : A, w i j = c j) ∧
      (∀ i j, w i j ≠ 0 → E i j) ∧
      ((univ : Finset (A × B)).filter (fun p => w p.1 p.2 ≠ 0)).card + k ≤
        Fintype.card A + Fintype.card B := by
  classical
  let score (w : A → B → ℕ) :=
    ((univ : Finset (A × B)).filter (fun p => w p.1 p.2 ≠ 0)).card
  let ok (w : A → B → ℕ) :=
    (∀ i, ∑ j : B, w i j = r i) ∧ (∀ j, ∑ i : A, w i j = c j) ∧
      (∀ i j, w i j ≠ 0 → E i j)
  have h : ∃ n : ℕ, ∃ w, ok w ∧ score w = n := by
    obtain ⟨w,hw⟩ := hw
    exact ⟨score w,w,hw,rfl⟩
  obtain ⟨w,hw,hs⟩ := Nat.find_spec h
  refine ⟨w,hw.1,hw.2.1,hw.2.2,?_⟩
  apply support_bound w k a b ha (fun i j h => he i j (hw.2.2 i j h))
  apply acyclic_min w
  intro q hrow hcol hsupp
  change score w ≤ score q
  rw [hs]
  apply Nat.find_min'
  refine ⟨q,?_,rfl⟩
  exact ⟨fun i => (hrow i).trans (hw.1 i),
    fun j => (hcol j).trans (hw.2.1 j),fun i j h => hw.2.2 i j (hsupp i j h)⟩

end BucketSparse



open Finset
open scoped BigOperators

namespace BucketAssemble

private theorem sum_vals (A : Finset ℕ) (X : Finset A) (f : ℕ → ℕ) :
    (∑ i ∈ X.image Subtype.val, f i) = ∑ i ∈ X, f i.val := by
  classical
  exact Finset.sum_image (fun x hx y hy h => Subtype.ext h)

private theorem sum_univ_vals (A : Finset ℕ) (f : ℕ → ℕ) :
    (∑ i : A, f i.val) = ∑ i ∈ A, f i := by
  classical
  rw [Finset.univ_eq_attach,Finset.sum_attach]

theorem solution :
    ∀ (A B : Finset ℕ) (r c a b : ℕ → ℕ) (k : ℕ) (E : Finset (ℕ × ℕ)),
      (∀ i ∈ A, 0 < r i) → (∀ j ∈ B, 0 < c j) →
      A.image a = Finset.range k → B.image b = Finset.range k →
      (∑ i ∈ A, r i) = ∑ j ∈ B, c j →
      (∀ U ⊆ A, (∑ i ∈ U, r i) ≤ ∑ j ∈ B.filter (fun j =>
        ∃ i ∈ U, (i,j) ∈ E ∧ a i = b j), c j) →
      ∃ w : ℕ → ℕ → ℕ, (∀ i ∈ A, (∑ j ∈ B, w i j) = r i) ∧
        (∀ j ∈ B, (∑ i ∈ A, w i j) = c j) ∧
        (∀ i j, w i j ≠ 0 → i ∈ A ∧ j ∈ B ∧ (i,j) ∈ E ∧ a i = b j) ∧
        ((A ×ˢ B).filter (fun p => 0 < w p.1 p.2)).card + k ≤ A.card + B.card := by
  classical
  intro A B r c a b k E hr hc ha hb htotal hHall
  let ra : A → ℕ := fun i => r i.val
  let cb : B → ℕ := fun j => c j.val
  let aa : A → Fin k := fun i => ⟨a i.val,mem_range.mp (ha ▸ mem_image_of_mem a i.prop)⟩
  let bb : B → Fin k := fun j => ⟨b j.val,mem_range.mp (hb ▸ mem_image_of_mem b j.prop)⟩
  let P : A → B → Prop := fun i j => (i.val,j.val) ∈ E ∧ a i.val = b j.val
  have htotal' : (∑ i : A, ra i) = ∑ j : B, cb j := by
    simpa only [ra,cb,sum_univ_vals] using htotal
  have hHall' : ∀ U : Finset A,
      (∑ i ∈ U, ra i) ≤ ∑ j ∈ (univ : Finset B).filter (fun j => ∃ i ∈ U, P i j), cb j := by
    intro U
    let U' := U.image Subtype.val
    have hU : U' ⊆ A := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact x.prop
    let V := (univ : Finset B).filter (fun j => ∃ i ∈ U, P i j)
    let V' := B.filter (fun j => ∃ i ∈ U', (i,j) ∈ E ∧ a i = b j)
    have hV : V.image Subtype.val = V' := by
      ext j
      constructor
      · intro hj
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
        obtain ⟨i,hi,hP⟩ := (mem_filter.mp hy).2
        exact mem_filter.mpr ⟨y.prop,i.val,mem_image_of_mem _ hi,hP⟩
      · intro hj
        obtain ⟨hjB,i,hi,hP⟩ := mem_filter.mp hj
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        exact mem_image.mpr ⟨⟨j,hjB⟩,mem_filter.mpr ⟨mem_univ _,x,hx,hP⟩,rfl⟩
    change (∑ i ∈ U, r i.val) ≤ ∑ j ∈ V, c j.val
    rw [← sum_vals A U r, ← sum_vals B V c,hV]
    exact hHall U' hU
  obtain ⟨w,hw⟩ := BucketHall.exists_weight ra cb P htotal' hHall'
  have haa : Function.Surjective aa := by
    intro z
    have hz : z.val ∈ A.image a := ha.symm ▸ mem_range.mpr z.isLt
    obtain ⟨i,hi,he⟩ := mem_image.mp hz
    exact ⟨⟨i,hi⟩,Fin.ext he⟩
  obtain ⟨q,hqr,hqc,hqs,hcount⟩ := BucketSparse.sparse_weights ra cb P k aa bb haa
    (fun i j hp => Fin.ext hp.2) ⟨w,hw⟩
  let f : ℕ → ℕ → ℕ := fun i j =>
    if hi : i ∈ A then if hj : j ∈ B then q ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
  have hf (i : A) (j : B) : f i.val j.val = q i j := by simp [f,i.prop,j.prop]
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i hi
    rw [← sum_univ_vals B (f i)]
    simpa only [hf ⟨i,hi⟩] using hqr ⟨i,hi⟩
  · intro j hj
    rw [← sum_univ_vals A (fun i => f i j)]
    simpa only [fun i : A => hf i ⟨j,hj⟩] using hqc ⟨j,hj⟩
  · intro i j h
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ B
      · have hp : q ⟨i,hi⟩ ⟨j,hj⟩ ≠ 0 := by simpa [f,hi,hj] using h
        exact ⟨hi,hj,hqs _ _ hp⟩
      · simp [f,hi,hj] at h
    · simp [f,hi] at h
  ·
    have hcount' : ((A ×ˢ B).filter (fun p => 0 < f p.1 p.2)).card =
        ((univ : Finset (A × B)).filter (fun p => q p.1 p.2 ≠ 0)).card := by
      symm
      apply Finset.card_bij (fun p _ => (p.1.val,p.2.val))
      · intro p hp
        exact mem_filter.mpr ⟨mem_product.mpr ⟨p.1.prop,p.2.prop⟩,
          by simpa [hf p.1 p.2] using Nat.pos_of_ne_zero (mem_filter.mp hp).2⟩
      · intro p hp q hq he
        exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
      · intro p hp
        obtain ⟨hm,hp⟩ := mem_filter.mp hp
        obtain ⟨h1,h2⟩ := mem_product.mp hm
        exact ⟨(⟨p.1,h1⟩,⟨p.2,h2⟩),mem_filter.mpr ⟨mem_univ _,by
          simpa [← hf ⟨p.1,h1⟩ ⟨p.2,h2⟩] using Nat.ne_of_gt hp⟩,rfl⟩
    rw [hcount']
    simpa using hcount

end BucketAssemble

theorem Conjectures.Goldbach.Hpn18mBucketRealize : (by
  classical
  exact
    ∀ (A B : Finset ℕ) (r c a b : ℕ → ℕ) (k : ℕ) (E : Finset (ℕ × ℕ)),
      (∀ i ∈ A, 0 < r i) → (∀ j ∈ B, 0 < c j) →
      A.image a = Finset.range k → B.image b = Finset.range k →
      (∑ i ∈ A, r i) = ∑ j ∈ B, c j →
      (∀ U ⊆ A, (∑ i ∈ U, r i) ≤ ∑ j ∈ B.filter (fun j =>
        ∃ i ∈ U, (i,j) ∈ E ∧ a i = b j), c j) →
      ∃ w : ℕ → ℕ → ℕ, (∀ i ∈ A, (∑ j ∈ B, w i j) = r i) ∧
        (∀ j ∈ B, (∑ i ∈ A, w i j) = c j) ∧
        (∀ i j, w i j ≠ 0 → i ∈ A ∧ j ∈ B ∧ (i,j) ∈ E ∧ a i = b j) ∧
        ((A ×ˢ B).filter (fun p => 0 < w p.1 p.2)).card + k ≤ A.card + B.card) := by
  exact BucketAssemble.solution
