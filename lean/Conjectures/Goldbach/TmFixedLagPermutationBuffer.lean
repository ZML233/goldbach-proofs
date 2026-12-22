import Mathlib

/- Store the unresolved bits using a time dependent finite embedding. -/

section
namespace PL
def read {n : ℕ} (x : Fin n → Bool) (t : ℕ) := if h : t < n then x ⟨t,h⟩ else false
def live {n : ℕ} (d : ℕ) (p : Fin n → Fin n) (t : ℕ) :=
  Finset.univ.filter fun i : Fin n => (p i).val < t ∧ t ≤ i.val+d
def works {n : ℕ} (d k : ℕ) (p : Fin n → Fin n) := ∃ (q : Fin k) (D : ℕ → Fin k → Bool → Fin k) (out : ℕ → Fin k → Bool → Bool),
        ∀ x : Fin n → Bool, ∃ z : ℕ → Fin k, z 0 = q ∧
          (∀ t, t < n+d → z (t+1) = D t (z t) (read x t)) ∧
          (∀ i : Fin n, out (i.val+d) (z (i.val+d)) (read x (i.val+d)) = x (p i))
end PL
end

section
namespace PL
open Function
theorem upper {n d k : ℕ} (p : Fin n → Fin n)
    (h : ∀ i : Fin n, (p i).val ≤ i.val+d) (hk : 2^d ≤ k)
    (hc : ∀ t, (live d p t).card ≤ d) : works d k p := by
  classical
  have he (t : ℕ) : Nonempty ((↥(live d p t) → Bool) ↪ Fin k) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin]
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (hc t)) hk
  let E := fun t => (he t).some
  let Z := fun (x : Fin n → Bool) t => E t (fun i => x (p i.val))
  let get := fun (t : ℕ) (s : Fin k) (b : Bool) (i : Fin n) =>
    if u : i ∈ live d p t then Function.invFun (E t) s ⟨i,u⟩ else b
  have aux (x : Fin n → Bool) (t : ℕ) (i : Fin n) (a : (p i).val ≤ t) (c : t ≤ i.val+d) :
      get t (Z x t) (read x t) i = x (p i) := by
    by_cases v : (p i).val < t
    · have u : i ∈ live d p t := by simp [live,v,c]
      dsimp only [get,Z]
      rw [dite_eq_left u, Function.leftInverse_invFun (E t).injective _]
    · have u : i ∉ live d p t := by simp [live,v]
      dsimp only [get]
      rw [dite_eq_right u, show t = (p i).val by omega]
      simp [read]
  refine ⟨E 0 (fun _ => false), fun t s b => E (t+1) (fun i => get t s b i.val),
    fun t s b => if u : t-d < n then get t s b ⟨t-d,u⟩ else false,
    fun x => ⟨Z x, ?_, ?_, ?_⟩⟩
  · apply congrArg (E 0)
    funext i
    have := i.property
    simp [live] at this
  · intro t _
    apply congrArg (E (t+1))
    funext i
    have := i.property
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact (aux x t i.val (by omega) (by omega)).symm
  · intro i
    simp only [Nat.add_sub_cancel, dite_eq_left i.isLt, Fin.eta]
    exact aux x _ i (h i) le_rfl
end PL
end

section
namespace PL
open Finset
theorem cap {n d : ℕ} (p : Fin n → Fin n) (hi : Function.Injective p)
    (h : ∀ i, (p i).val ≤ i.val+d) (t : ℕ) : (live d p t).card ≤ d := by
  by_cases htn : t-d ≤ n
  · let S := univ.filter (fun i : Fin n => i.val+d<t)
    have hS : t-d ≤ S.card := by
      have hsub : range (t-d) ⊆ S.image Fin.val := by
        intro j hj
        have hj' := mem_range.mp hj
        exact mem_image.mpr ⟨⟨j,by omega⟩,mem_filter.mpr ⟨mem_univ _,by simp; omega⟩,rfl⟩
      simpa using (card_le_card hsub).trans card_image_le
    have hd : Disjoint S (live d p t) := by
      refine disjoint_left.mpr fun i hi hj => ?_
      exact (not_lt_of_ge (mem_filter.mp hj).2.2) (mem_filter.mp hi).2
    have hu : (S ∪ live d p t).card ≤ t := by
      refine le_trans ?_ (card_range t).le
      refine card_le_card_of_injOn (fun i => (p i).val) ?_ ?_
      · intro i hi
        apply mem_range.mpr
        rcases mem_union.mp hi with h' | h'
        · exact lt_of_le_of_lt (h i) (mem_filter.mp h').2
        · exact (mem_filter.mp h').2.1
      · intro i _ j _ hij
        exact hi (Fin.ext hij)
    rw [card_union_of_disjoint hd] at hu
    omega
  · have he : live d p t = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      have := (mem_filter.mp hi).2.2
      omega
    simp [he]
end PL
end

section
namespace PL

theorem lower {n d k : ℕ} (p : Fin n → Fin n) (_hn : 1 ≤ n) (hd : d ≤ n)
    (_hi : Function.Injective p) (hs : Function.Surjective p) (h : works d k p) :
    (∀ i : Fin n, (p i).val ≤ i.val+d) ∧ 2^d ≤ k := by
  obtain ⟨q,D,out,hw⟩ := h
  choose z hz using hw
  have same (x y : Fin n → Bool) (u v : ℕ) (hu : u ≤ v) (hv : v ≤ n+d)
      (h0 : z x u = z y u) (hr : ∀ t, u ≤ t → t < v → read x t = read y t) :
      z x v = z y v := by
    induction v with
    | zero => simpa [show u = 0 by omega] using h0
    | succ v ih =>
      by_cases he : u = v+1
      · exact he ▸ h0
      have h1 := ih (by omega) (by omega) (fun t ht htv => hr t ht (by omega))
      rw [(hz x).2.1 v hv, (hz y).2.1 v hv, h1, hr v (by omega) (by omega)]
  constructor
  · intro i
    by_contra! hgt
    let x : Fin n → Bool := fun _ => false
    let y : Fin n → Bool := fun j => decide (j = p i)
    have hr : ∀ t, t ≤ i.val+d → read x t = read y t := by
      intro t ht
      unfold read
      split
      · rename_i htn
        have hne : (⟨t,htn⟩ : Fin n) ≠ p i := fun e => by
          have := congrArg Fin.val e
          simp only at this
          omega
        simp [x,y,hne]
      · rfl
    have h1 := same x y 0 (i.val+d) (by omega) (by omega)
      ((hz x).1.trans (hz y).1.symm) (fun t _ ht => hr t ht.le)
    have ho := (hz x).2.2 i
    rw [h1,hr _ le_rfl,(hz y).2.2 i] at ho
    simp [x,y] at ho
  · let extd := fun (w : Fin d → Bool) (j : Fin n) =>
      if h : j.val < d then w ⟨j.val,h⟩ else false
    let f := fun w => z (extd w) d
    have inj : Function.Injective f := by
      intro w w' he
      have hr : ∀ t, d ≤ t → read (extd w) t = read (extd w') t := by
        intro t ht
        unfold read
        split
        · simp [extd,not_lt.mpr ht]
        · rfl
      funext j
      obtain ⟨i,hi⟩ := hs ⟨j.val,lt_of_lt_of_le j.isLt hd⟩
      have h1 := same (extd w) (extd w') d (i.val+d) (by omega) (by omega) he
        (fun t ht _ => hr t ht)
      have ho := (hz (extd w)).2.2 i
      rw [h1,hr _ (by omega),(hz (extd w')).2.2 i,hi] at ho
      simpa [extd,j.isLt] using ho.symm
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

end PL
end

section
theorem Conjectures.Goldbach.TmFixedLagPermutationBuffer : (by
  exact
    ∀ (n d k : ℕ) (p : Fin n → Fin n), 1 ≤ n → d ≤ n → Function.Injective p → Function.Surjective p →
      let read := fun (x : Fin n → Bool) (t : ℕ) => if h : t < n then x ⟨t,h⟩ else false
      let works := ∃ (q : Fin k) (D : ℕ → Fin k → Bool → Fin k) (out : ℕ → Fin k → Bool → Bool),
        ∀ x : Fin n → Bool, ∃ z : ℕ → Fin k, z 0 = q ∧
          (∀ t, t < n+d → z (t+1) = D t (z t) (read x t)) ∧
          (∀ i : Fin n, out (i.val+d) (z (i.val+d)) (read x (i.val+d)) = x (p i))
      (works ↔ (∀ i : Fin n, (p i).val ≤ i.val+d) ∧ 2^d ≤ k)) := by
  intro n d k p hn hd hi hs
  exact ⟨PL.lower p hn hd hi hs, fun u => PL.upper p u.1 u.2 (PL.cap p hi u.1)⟩
end
