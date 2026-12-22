import Mathlib
namespace Missing
open Finset
variable {n : ℕ} (D : Fin n → Bool → Option (Fin n))
def run (w : List Bool) (q : Option (Fin n)) :=
  w.foldl (fun u b => u.bind (fun v => D v b)) q
@[simp] lemma dead (w : List Bool) : run D w none = none := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

lemma step (T : Finset (Fin n)) (w : List Bool) (q : Fin n)
    (hq : q ∉ T) (h : run D w (some q) = none) :
    ∃ r ∉ T, ∃ b, D r b = none ∨ ∃ a ∈ T, D r b = some a := by
  induction w generalizing q with
  | nil => contradiction
  | cons b w ih =>
    change run D w (D q b) = none at h
    cases e : D q b with
    | none => exact ⟨q,hq,b,Or.inl e⟩
    | some a =>
      by_cases ha : a ∈ T
      · exact ⟨q,hq,b,Or.inr ⟨a,ha,e⟩⟩
      rw [e] at h
      exact ih a ha h

lemma grow (w : List Bool) (hw : ∀ q, run D w (some q) = none) (k : ℕ) (hk : k ≤ n) :
    ∃ T : Finset (Fin n), T.card = k ∧ ∀ r ∈ T, ∃ v, run D v (some r) = none ∧ v.length ≤ k := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨T,ht,ts⟩ := ih (by omega)
    obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card
      (show T.card < (univ : Finset (Fin n)).card by simp [ht]; omega)
    obtain ⟨r,hr,b,hb⟩ := step D T w q hq (hw q)
    refine ⟨insert r T,by rw [card_insert_of_notMem hr,ht],?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · rcases hb with h|⟨p,hp,h⟩
      · refine ⟨[b],h,by simp⟩
      obtain ⟨v,ev,hv⟩ := ts p hp
      refine ⟨b::v,?_,by simpa using hv⟩
      change run D v (D a b) = none
      rwa [h]
    obtain ⟨v,e,l⟩ := ts a ha
    exact ⟨v,e,by omega⟩

lemma shrink (w : List Bool) (hw : ∀ q, run D w (some q) = none)
    (k : ℕ) (hk : k ≤ n) (S : Finset (Fin n)) (hs : S.card ≤ k) :
    ∃ v, (∀ r ∈ S, run D v (some r) = none) ∧ 2*v.length + k*k ≤ k*(2*n+1) := by
  induction k generalizing S with
  | zero =>
    have e : S = ∅ := card_eq_zero.mp (by omega)
    exact ⟨[],by simp [e],by simp⟩
  | succ k ih =>
    by_cases h : S.card ≤ k
    · obtain ⟨v,hv,l⟩ := ih (by omega) S h
      exact ⟨v,hv,by nlinarith⟩
    obtain ⟨T,ht,ts⟩ := grow D w hw (n-k) (by omega)
    have ex : ∃ r ∈ S, r ∈ T := by
      by_contra! z
      have hc := card_union_of_disjoint (disjoint_left.mpr z)
      have a := card_le_univ (S ∪ T)
      rw [Fintype.card_fin] at a
      omega
    obtain ⟨r,hr,rt⟩ := ex
    obtain ⟨u,hu,lu⟩ := ts r rt
    let f := fun p => (run D u (some p)).getD r
    have c : ((S.erase r).image f).card ≤ k := by
      apply card_image_le.trans
      rw [card_erase_of_mem hr]
      omega
    obtain ⟨v,hv,lv⟩ := ih (by omega) _ c
    refine ⟨u ++ v,?_,?_⟩
    · intro p hp
      unfold run
      rw [List.foldl_append]
      change run D v (run D u (some p)) = none
      cases e : run D u (some p) with
      | none => exact dead D v
      | some a =>
        have ne : p ≠ r := by rintro rfl; rw [hu] at e; contradiction
        exact hv a (mem_image.mpr ⟨p,mem_erase.mpr ⟨ne,hp⟩,by simp [f,e]⟩)
    · rw [List.length_append]
      have : u.length + k ≤ n := by omega
      nlinarith

def down (p : Fin n) (_ : Bool) : Option (Fin n) :=
  if h : 0 < p.val then some ⟨p.val-1,by omega⟩ else none
lemma downrun (w : List Bool) (p : Fin n) : run down w (some p) = none ↔ p.val < w.length := by
  induction w generalizing p with
  | nil => simp [run]
  | cons b w ih =>
    change run down w (down p b) = none ↔ _
    rw [List.length_cons]
    rw [down]
    split
    · rw [ih]; change p.val - 1 < w.length ↔ p.val < w.length + 1; omega
    · rw [dead]; simp; omega
end Missing
open Missing

theorem Conjectures.Goldbach.TmShortestMissingBinaryWord : (by
  exact
    ∀ n : ℕ, 0 < n →
      let absent := fun (D : Fin n → Bool → Option (Fin n)) (w : List Bool) =>
        ∀ q : Fin n, w.foldl (fun u b => u.bind (fun v => D v b)) (some q) = none
      (∀ D, (∃ w, absent D w) → ∃ w, absent D w ∧ 2*w.length ≤ n*(n+1)) ∧
      (∃ D, (∃ w, absent D w ∧ w.length = n) ∧ (∀ w, absent D w → n ≤ w.length))) := by
  intro n hn absent
  constructor
  · rintro D ⟨w,hw⟩
    obtain ⟨v,hv,l⟩ := shrink D w hw n le_rfl Finset.univ (by simp)
    exact ⟨v,fun p => hv p (Finset.mem_univ _),by nlinarith⟩
  · refine ⟨down,⟨List.replicate n true,?_,by simp⟩,?_⟩
    · intro p
      apply (downrun _ p).mpr
      simp
    · intro w hw
      let p : Fin n := ⟨n-1,by omega⟩
      have h := (downrun w p).mp (hw p)
      dsimp [p] at h
      omega
