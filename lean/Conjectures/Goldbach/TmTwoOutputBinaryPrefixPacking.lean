import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Choose

namespace Pack30

variable {n L : ℕ} (Y : Fin n → Bool → ℕ → Bool)

def eqp (t : ℕ) (i j : Fin n) :=
  ∀ b : Bool, ∀ s : ℕ, s < t → Y i b s = Y j b s

def packed (L : ℕ) := ∃ X : Fin n → ℕ → Bool,
  ∀ t, t ≤ L → ∀ i j, (∀ s : ℕ, s < t → X i s = X j s) → eqp Y t i j

def weights (L : ℕ) := ∃ W : ℕ → Fin n → ℕ,
  (∀ i, W 0 i = 1) ∧
  (∀ t, t ≤ L → ∀ i, 0 < W t i) ∧
  (∀ t, t ≤ L → ∀ i j, eqp Y t i j → W t i = W t j) ∧
  (∀ t, t < L → ∀ i (xs : List (Fin n)),
    (∀ j ∈ xs, eqp Y t i j) →
    xs.Pairwise (fun j k => ¬ eqp Y (t+1) j k) →
    (xs.map (W (t+1))).sum ≤ 2 * W t i)

lemma refl (t : ℕ) (i : Fin n) : eqp Y t i i := fun _ _ _ => rfl

lemma symm {t : ℕ} {i j : Fin n} (h : eqp Y t i j) : eqp Y t j i :=
  fun b s hs => (h b s hs).symm

lemma trans {t : ℕ} {i j l : Fin n} (h : eqp Y t i j) (g : eqp Y t j l) :
    eqp Y t i l := fun b s hs => (h b s hs).trans (g b s hs)

open Finset

lemma slots (W : ℕ → Fin n → ℕ) (t : ℕ)
    (const : ∀ i j, eqp Y (t+1) i j → W (t+1) i = W (t+1) j)
    (hw : ∀ i (xs : List (Fin n)), (∀ j ∈ xs, eqp Y t i j) →
      xs.Pairwise (fun j k => ¬ eqp Y (t+1) j k) →
      (xs.map (W (t+1))).sum ≤ 2 * W t i)
    (a : Fin n → ℕ) (ha : ∀ i, a i < W (t+1) i) :
    ∃ b : Fin n → ℕ, (∀ i, b i < 2 * W t i) ∧
      ∀ i j, eqp Y t i j → b i = b j → eqp Y (t+1) i j ∧ a i = a j := by
  classical
  let R (i : Fin n) := (univ.filter (eqp Y (t+1) i))
  have hr (i) : (R i).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,refl Y _ _⟩⟩
  let p (i : Fin n) := (R i).min' (hr i)
  have e (i) : eqp Y (t+1) i (p i) := (mem_filter.mp (min'_mem (R i) (hr i))).2
  have same (i j) (h : eqp Y (t+1) i j) : p i = p j := by
    have h' : R i = R j := by
      ext x
      simp only [R,mem_filter,mem_univ,true_and]
      exact ⟨trans Y (symm Y h),trans Y h⟩
    unfold p
    exact (show ∀ (s u : Finset (Fin n)) (hs : s.Nonempty) (hu : u.Nonempty), s = u → s.min' hs = u.min' hu from by intros s u hs hu H; subst u; rfl) _ _ _ _ h'
  let C (i : Fin n) := univ.filter fun j => eqp Y t i j ∧ p j = j
  have mem (i) : p i ∈ C i :=
    mem_filter.mpr ⟨mem_univ _,fun b s hs => e i b s (by omega),(same _ _ (e i)).symm⟩
  have cc (i j) (h : eqp Y t i j) : C i = C j := by
    ext x
    simp only [C,mem_filter,mem_univ,true_and]
    exact ⟨fun g => ⟨trans Y (symm Y h) g.1,g.2⟩,fun g => ⟨trans Y h g.1,g.2⟩⟩
  have total (i) : ∑ j ∈ C i, W (t+1) j ≤ 2*W t i := by
    have hh := hw i (C i).toList
      (fun j hj => (mem_filter.mp (mem_toList.mp hj)).2.1)
      ((C i).nodup_toList.pairwise_of_forall_ne (by
        intro j hj k hk ne he
        apply ne
        have h := same _ _ he
        rw [(mem_filter.mp (mem_toList.mp hj)).2.2,(mem_filter.mp (mem_toList.mp hk)).2.2] at h
        exact h))
    rwa [← List.sum_toFinset _ (C i).nodup_toList, toList_toFinset] at hh
  let F (i) := (C i).filter fun x => x < p i
  let off (i) := ∑ j ∈ F i, W (t+1) j
  have le (i) (U : Finset (Fin n)) (hi : insert (p i) (F i) ⊆ U) :
      off i + a i < ∑ j ∈ U, W (t+1) j := by
    have q := sum_le_sum_of_subset (f := W (t+1)) hi
    rw [sum_insert (by simp [F]),← const _ _ (e i)] at q
    unfold off
    have := ha i
    omega
  refine ⟨fun i => off i + a i, fun i => lt_of_lt_of_le
    (le i (C i) (insert_subset (mem i) (filter_subset _ _))) (total i),?_⟩
  have lt (i j) (h : eqp Y t i j) (hij : p i < p j) : off i + a i < off j := by
    apply le
    unfold F
    rw [← cc i j h]
    refine insert_subset (mem_filter.mpr ⟨mem i,hij⟩) ?_
    exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_trans (mem_filter.mp hx).2 hij⟩
  intro i j h he
  change off i + a i = off j + a j at he
  have h1 : p i = p j := by
    rcases lt_trichotomy (p i) (p j) with l|l|l
    · have := lt i j h l; omega
    · exact l
    · have := lt j i (symm Y h) l; omega
  have h2 : off i = off j := by unfold off F; rw [cc i j h,h1]
  exact ⟨trans Y (e i) (by rw [h1]; exact symm Y (e j)),by omega⟩

lemma suff (h : weights Y L) : packed Y L := by
  obtain ⟨W,h0,hp,hc,hw⟩ := h
  have aux (t : ℕ) (ht : t ≤ L) : ∃ (X : Fin n → ℕ → Bool) (a : Fin n → ℕ),
      (∀ i, a i < W t i) ∧ ∀ u, t ≤ u → u ≤ L → ∀ i j,
      eqp Y t i j → a i = a j → (∀ s, t ≤ s → s < u → X i s = X j s) → eqp Y u i j := by
    induction ht using Nat.decreasingInduction with
    | self =>
      refine ⟨fun _ _ => false,fun _ => 0,hp L le_rfl,?_⟩
      intro u h1 h2 i j e _ _
      rwa [show u = L by omega]
    | of_succ t ht ih =>
      obtain ⟨X,a,ha,hx⟩ := ih
      obtain ⟨b,hb,he⟩ := slots Y W t (hc _ ht) (hw t ht) a ha
      refine ⟨fun i s => if s = t then decide (b i % 2 = 1) else X i s,
        fun i => b i / 2,fun i => by change b i / 2 < W t i; have := hb i; omega,?_⟩
      intro u l r i j h hij hh
      change b i / 2 = b j / 2 at hij
      by_cases e : u = t
      · rwa [e]
      have eq := hh t le_rfl (by omega)
      simp only [ite_true,decide_eq_decide] at eq
      obtain ⟨he1,he2⟩ := he i j h (by omega)
      apply hx u (by omega) r i j he1 he2
      intro s h1 h2
      simpa only [ite_eq_right (show s ≠ t by omega)] using hh s (by omega) h2
  obtain ⟨X,a,ha,hx⟩ := aux 0 (Nat.zero_le _)
  refine ⟨X,fun t ht i j he => hx t (Nat.zero_le _) ht i j (fun b s hs => by omega) ?_
    (fun s _ hs => he s hs)⟩
  have hi := ha i
  have hj := ha j
  rw [h0] at hi hj
  omega

lemma nec (h : packed Y L) : weights Y L := by
  classical
  obtain ⟨X,hX⟩ := h
  let pre (t : ℕ) (i : Fin n) := fun a : Fin t => X i a.val
  let F (t : ℕ) (i : Fin n) := (univ.filter (eqp Y t i)).image (pre t)
  have self (t i) : pre t i ∈ F t i :=
    mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,refl Y t i⟩,rfl⟩
  refine ⟨fun t i => (F t i).card,?_,fun t _ i => card_pos.mpr ⟨_,self t i⟩,?_,?_⟩
  · intro i
    apply card_eq_one.mpr
    refine ⟨pre 0 i,eq_singleton_iff_unique_mem.mpr ⟨self _ _,?_⟩⟩
    intro x _
    exact Subsingleton.elim _ _
  · intro t _ i j e
    have h : univ.filter (eqp Y t i) = univ.filter (eqp Y t j) := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨trans Y (symm Y e),trans Y e⟩
    simp only [F,h]
  intro t ht i xs hx hp
  have dis (j k : Fin n) (hjk : ¬ eqp Y (t+1) j k) : Disjoint (F (t+1) j) (F (t+1) k) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,e⟩ := mem_image.mp hy
    exact hjk (trans Y (mem_filter.mp ha).2 (trans Y
      (hX (t+1) ht a b (fun s hs => congrFun e.symm ⟨s,hs⟩)) (symm Y (mem_filter.mp hb).2)))
  have eq (l : List (Fin n)) (hl : l.Pairwise (fun j k => ¬ eqp Y (t+1) j k)) :
      (l.map (fun j => (F (t+1) j).card)).sum = (l.toFinset.biUnion (F (t+1))).card := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨ha,hp⟩ := List.pairwise_cons.mp hl
      have dh : Disjoint (F (t+1) a) (l.toFinset.biUnion (F (t+1))) := by
        apply disjoint_left.mpr
        intro x hx hy
        obtain ⟨j,hj,h⟩ := mem_biUnion.mp hy
        exact disjoint_left.mp (dis a j (ha j (List.mem_toFinset.mp hj))) hx h
      rw [List.map_cons,List.sum_cons,ih hp,List.toFinset_cons,biUnion_insert,card_union_of_disjoint dh]
  rw [eq xs hp]
  let ex (v : Fin t → Bool) (b : Bool) := fun s : Fin (t+1) =>
    if h : s.val < t then v ⟨s.val,h⟩ else b
  have sub : xs.toFinset.biUnion (F (t+1)) ⊆
      (univ ×ˢ F t i).image (fun p : Bool × (Fin t → Bool) => ex p.2 p.1) := by
    intro v hv
    obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    have e : eqp Y t i a := trans Y (hx j (List.mem_toFinset.mp hj))
      (fun b s hs => (mem_filter.mp ha).2 b s (by omega))
    refine mem_image.mpr ⟨(X a t,pre t a),mem_product.mpr ⟨mem_univ _,
      mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩⟩,?_⟩
    funext s
    unfold ex pre
    split
    · rfl
    · rw [show s.val = t by omega]
  exact (card_le_card sub).trans (card_image_le.trans (by simp [card_product]))
end Pack30




theorem Conjectures.Goldbach.TmTwoOutputBinaryPrefixPacking : (by
  exact
    ∀ (n L : ℕ) (Y : Fin n → Bool → ℕ → Bool), 0 < n →
      let eqp := fun (t : ℕ) (i j : Fin n) =>
        ∀ b : Bool, ∀ s : ℕ, s < t → Y i b s = Y j b s
      let packed := ∃ X : Fin n → ℕ → Bool,
        ∀ t, t ≤ L → ∀ i j, (∀ s : ℕ, s < t → X i s = X j s) → eqp t i j
      (packed ↔ (∃ W : ℕ → Fin n → ℕ,
        (∀ i, W 0 i = 1) ∧
        (∀ t, t ≤ L → ∀ i, 0 < W t i) ∧
        (∀ t, t ≤ L → ∀ i j, eqp t i j → W t i = W t j) ∧
        (∀ t, t < L → ∀ i (xs : List (Fin n)),
          (∀ j ∈ xs, eqp t i j) →
          xs.Pairwise (fun j k => ¬ eqp (t+1) j k) →
          (xs.map (W (t+1))).sum ≤ 2 * W t i)))) := by
  intro n L Y _
  exact ⟨Pack30.nec Y,Pack30.suff Y⟩
