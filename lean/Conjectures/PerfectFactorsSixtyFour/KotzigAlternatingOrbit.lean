import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

namespace KotzigOrbit
open Finset
variable {α : Type*} {a b : α → α}

lemma apart (ha : ∀ x, a (a x) = x ∧ a x ≠ x)
    (hb : ∀ x, b (b x) = x ∧ b x ≠ x) (u : ℕ → α)
    (step : ∀ i, u (i+1) = b (a (u i))) (i j : ℕ) :
    u i ≠ a (u j) := by
  have right : ∀ m k : ℕ, u (k+m) ≠ a (u k) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k he
      match m with
      | 0 => exact (ha _).2 he.symm
      | 1 => rw [step] at he; exact (hb _).2 he
      | m+2 =>
        apply ih m (by omega) (k+1)
        have h := congrArg b he
        rw [show k+(m+2) = (k+1+m)+1 by omega,step,(hb _).1,← step] at h
        rw [← h,(ha _).1]
  rcases le_total j i with h|h
  · simpa [Nat.add_sub_of_le h] using right (i-j) j
  · intro he
    apply right (j-i) i
    rw [Nat.add_sub_of_le h,he,(ha _).1]

lemma closed [Fintype α] [DecidableEq α]
    (ha : ∀ x, a (a x) = x ∧ a x ≠ x)
    (hb : ∀ x, b (b x) = x ∧ b x ≠ x)
    (hc : ∀ c : α → Bool, (∀ x, c (a x) = c x) → (∀ x, c (b x) = c x) → ∀ x y, c x = c y)
    (S : Finset α) (hne : S.Nonempty) (hs : ∀ x ∈ S, b (a x) ∈ S) :
    Fintype.card α ≤ 2 * S.card := by
  let T := S ∪ S.image a
  have hinj : Function.Injective (fun x => b (a x)) :=
    (Function.Involutive.injective (fun x => (hb x).1)).comp
      (Function.Involutive.injective (fun x => (ha x).1))
  have he : S.image (fun x => b (a x)) = S := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr hs
    · rw [card_image_of_injective _ hinj]
  have hA : ∀ x ∈ T, a x ∈ T := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_union.mpr (.inr (mem_image_of_mem _ h))
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      rw [(ha _).1]
      exact mem_union.mpr (.inl hy)
  have hB : ∀ x ∈ T, b x ∈ T := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · rw [← he] at h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      rw [(hb _).1]
      exact mem_union.mpr (.inr (mem_image_of_mem _ hy))
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_union.mpr (.inl (hs _ hy))
  let c := fun x => decide (x ∈ T)
  have heq (f : α → α) (hf : ∀ x, f (f x) = x ∧ f x ≠ x)
      (ht : ∀ x ∈ T, f x ∈ T) (x : α) : c (f x) = c x := by
    have hi : f x ∈ T ↔ x ∈ T := ⟨fun h => (hf x).1 ▸ ht _ h,ht x⟩
    simp [c,hi]
  obtain ⟨w,hw⟩ := hne
  have hu : T = univ := by
    apply eq_univ_of_forall
    intro y
    have h := hc c (heq a ha hA) (heq b hb hB) y w
    have hw' : w ∈ T := mem_union.mpr (.inl hw)
    simpa [c,hw'] using h
  have h := card_union_le S (S.image a)
  rw [show S ∪ S.image a = univ from hu,card_univ] at h
  have := card_image_le (s := S) (f := a)
  omega

end KotzigOrbit

theorem Conjectures.PerfectFactorsSixtyFour.KotzigAlternatingOrbit : (by
  classical
  exact (
  ∀ n : Nat, 2 ≤ n → ∀ a b : Fin (2*n) → Fin (2*n),
  (∀ x, a (a x) = x ∧ a x ≠ x) → (∀ x, b (b x) = x ∧ b x ≠ x) →
  ∀ v : Fin (2*n),
    ((∀ c : Fin (2*n) → Bool, (∀ x, c (a x) = c x) → (∀ x, c (b x) = c x) → ∀ x y, c x = c y) ↔
    (∀ i j : Fin n, Nat.repeat (fun x => b (a x)) i.val v = Nat.repeat (fun x => b (a x)) j.val v → i = j)))) := by
  classical
  intro n _ a b ha hb v
  let u := fun k => Nat.repeat (fun x => b (a x)) k v
  have step (k : ℕ) : u (k+1) = b (a (u k)) := by rfl
  constructor
  · intro hc i j he
    have bound (r s : ℕ) (hlt : r < s) (he : u r = u s) : n ≤ s := by
      let S := (Finset.range s).image u
      have hne : S.Nonempty := ⟨u r, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)⟩
      have hs : ∀ x ∈ S, b (a x) ∈ S := by
        intro x hx
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
        have hk' := Finset.mem_range.mp hk
        rw [← step]
        by_cases h : k+1=s
        · rw [h,← he]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      have h := KotzigOrbit.closed ha hb hc S hne hs
      rw [Fintype.card_fin] at h
      have hu : S.card ≤ s := Finset.card_image_le.trans_eq (Finset.card_range _)
      omega
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · have := bound _ _ h he; omega
    · exact h
    · have := bound _ _ h he.symm; omega
  · intro hi c ca cb x y
    let S := Finset.univ.image (fun i : Fin n => u i.val)
    have hs : S.card = n := by
      have hu : Function.Injective (fun i : Fin n => u i.val) := fun i j h => hi _ _ h
      rw [show S = _ from rfl,Finset.card_image_of_injective _ hu,Finset.card_univ,Fintype.card_fin]
    have hd : Disjoint S (S.image a) := by
      apply Finset.disjoint_left.mpr
      intro z hz hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact KotzigOrbit.apart ha hb u step _ _ he.symm
    have hu : S ∪ S.image a = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ (Function.Involutive.injective (fun x => (ha x).1)),hs]
      omega
    have eq (k : ℕ) : c (u k) = c v := by
      induction k with
      | zero => rfl
      | succ k ih => rw [step,cb,ca,ih]
    have all (z) : c z = c v := by
      have hz : z ∈ S ∪ S.image a := hu.symm ▸ Finset.mem_univ _
      rcases Finset.mem_union.mp hz with h|h
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact eq _
      · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
        rw [ca]; exact eq _
    exact (all x).trans (all y).symm
