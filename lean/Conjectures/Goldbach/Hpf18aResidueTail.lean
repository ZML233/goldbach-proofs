import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Basic

namespace Hpf18aResidueTailAux

private def rep (A : Finset ℤ) (d : ℤ) : ℕ :=
  ((A ×ˢ A).filter (fun z => z.1 - z.2 = d)).card

private def diffs (A : Finset ℤ) : Finset ℤ :=
  ((A ×ˢ A).image (fun z => z.1 - z.2)).erase 0

private theorem rep_zero (A : Finset ℤ) : rep A 0 = A.card := by
  let emb : ℤ ↪ ℤ × ℤ := ⟨fun a => (a,a), fun _ _ h => congrArg Prod.fst h⟩
  have heq : (A ×ˢ A).filter (fun z => z.1-z.2=0) = A.map emb := by
    ext z
    obtain ⟨a,b⟩ := z
    constructor
    · intro h
      obtain ⟨hab,h0⟩ := Finset.mem_filter.mp h
      have he : a = b := sub_eq_zero.mp h0
      subst b
      exact Finset.mem_map.mpr ⟨a,(Finset.mem_product.mp hab).1,rfl⟩
    · intro h
      obtain ⟨c,hc,hEq⟩ := Finset.mem_map.mp h
      change (c,c) = (a,b) at hEq
      cases hEq
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc,hc⟩, sub_self _⟩
  simp [rep,heq]

private theorem rep_zero_outside {A : Finset ℤ} {d : ℤ}
    (hn : d ≠ 0) (hd : d ∉ diffs A) : rep A d = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hz' := Finset.mem_filter.mp hz
  exact hd (Finset.mem_erase.mpr ⟨hn,Finset.mem_image.mpr ⟨z,hz'.1,hz'.2⟩⟩)

private theorem offDiagonal (A E : Finset ℤ) (q e : ℤ) (H L M : ℕ)
    (hE : ∀ i : ℤ, (E.filter (fun f => q ∣ i-f)).card ≤ H) (he : e ∈ E) :
    (∑ f ∈ E.erase e, rep A (e-f)) ≤
      (E.card-1)*L + (H-1)*M +
        ∑ d ∈ diffs A, (rep A d - (L + if q ∣ d then M else 0)) := by
  classical
  let F := E.erase e
  let P (d : ℤ) : ℕ := if q ∣ d then M else 0
  let X (d : ℤ) : ℕ := rep A d - (L + P d)
  let K := F.filter (fun f => q ∣ e-f)
  have hK : K = (E.filter (fun f => q ∣ e-f)).erase e := by
    ext f
    simp [K,F,and_left_comm,and_comm]
  have heK : e ∈ E.filter (fun f => q ∣ e-f) := by simp [he]
  have hCardK : K.card ≤ H-1 := by
    rw [hK,Finset.card_erase_of_mem heK]
    have := hE e
    omega
  have hP : (∑ f ∈ F, P (e-f)) = K.card*M := by
    dsimp only [P,K]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rfl
  have hF : F.card = E.card - 1 := Finset.card_erase_of_mem he
  let φ : ℤ ↪ ℤ := ⟨fun f => e-f, by
    intro a b h
    change e-a = e-b at h
    omega⟩
  let D := diffs A
  let U := F.map φ
  have hX : (∑ f ∈ F, X (e-f)) ≤ ∑ d ∈ D, X d := by
    have hMap : (∑ d ∈ U, X d) = ∑ f ∈ F, X (e-f) := by
      simp only [U,Finset.sum_map]
      rfl
    rw [← hMap]
    have hIS : (∑ d ∈ U ∩ D, X d) = ∑ d ∈ U, X d := by
      apply Finset.sum_subset Finset.inter_subset_left
      intro d hd hnot
      have hdD : d ∉ D := fun h => hnot (Finset.mem_inter.mpr ⟨hd,h⟩)
      obtain ⟨f,hf,heq⟩ := Finset.mem_map.mp hd
      have hne : e-f ≠ 0 := by
        have h := (Finset.mem_erase.mp hf).1
        omega
      have hnd : d ≠ 0 := by
        rw [← heq]
        exact hne
      simp [X,rep_zero_outside hnd hdD]
    rw [← hIS]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ => Nat.zero_le _)
  calc
    _ ≤ ∑ f ∈ F, (L + P (e-f) + X (e-f)) := by
      apply Finset.sum_le_sum
      intro f hf
      dsimp only [X]
      omega
    _ = F.card*L + K.card*M + ∑ f ∈ F, X (e-f) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hP,Finset.sum_const,nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      rw [hF]
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right M hCardK) _) hX

end Hpf18aResidueTailAux

open Hpf18aResidueTailAux in
theorem Conjectures.Goldbach.Hpf18aResidueTail : (by
  classical
  exact
    ∀ A E : Finset ℤ, ∀ q : ℤ, 0 < q → ∀ H L M : ℕ,
    (∀ i : ℤ, (E.filter (fun f => q ∣ i-f)).card ≤ H) →
    let r := fun d : ℤ => ((A ×ˢ A).filter (fun z => z.1 - z.2 = d)).card
    let D := ((A ×ˢ A).image (fun z => z.1-z.2)).erase 0
    let T := ∑ d ∈ D, (r d - (L + if q ∣ d then M else 0))
    (∑ e ∈ E, ∑ f ∈ E, r (e-f)) ≤ E.card * (A.card + (E.card-1)*L + (H-1)*M + T)) := by
  classical
  intro A E q _ H L M hE
  let T := ∑ d ∈ diffs A, (rep A d - (L + if q ∣ d then M else 0))
  change (∑ e ∈ E, ∑ f ∈ E, rep A (e-f)) ≤
    E.card * (A.card + (E.card-1)*L + (H-1)*M + T)
  have hRow (e : ℤ) (he : e ∈ E) :
      (∑ f ∈ E, rep A (e-f)) ≤ A.card + (E.card-1)*L + (H-1)*M + T := by
    have h := Finset.sum_erase_add E (fun f => rep A (e-f)) he
    rw [sub_self, rep_zero] at h
    have hOff := offDiagonal A E q e H L M hE he
    change (∑ f ∈ E.erase e, rep A (e-f)) ≤ (E.card-1)*L + (H-1)*M + T at hOff
    omega
  calc
    _ ≤ ∑ _e ∈ E, (A.card + (E.card-1)*L + (H-1)*M + T) :=
      Finset.sum_le_sum hRow
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      rfl

