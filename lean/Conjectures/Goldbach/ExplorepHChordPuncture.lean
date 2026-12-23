import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Tauto

theorem Conjectures.Goldbach.ExplorepHChordPuncture : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let R := (Finset.range N).filter (fun x => 3 < x ∧ x+3 < N ∧ x.Prime ∧ (N-x).Prime)
    ∀ a ∈ R, 2*a < N → ∀ d : ℕ, 0 < d →
    let S := (R.erase a).erase (N-a)
    let F := fun T : Finset ℕ => T.filter (fun x => x+d ∈ T)
    (F R).card = (F S).card + 2 * ((F R).filter (fun x => x = a ∨ x+d = a)).card -
      (if 2*a+d = N then 1 else 0)) := by
  classical
  intro N _hN _hEven R a ha hal d hd S F
  let b := N-a
  let E := F R
  let P := F S
  let U := E.filter (fun x => x = a ∨ x+d = a)
  let V := E.filter (fun x => x = b ∨ x+d = b)
  let f : ℕ → ℕ := fun x => N-(x+d)
  have refl_R {x : ℕ} (hx : x ∈ R) : N-x ∈ R := by
    obtain ⟨hr, hu, hv, hp, hq⟩ := Finset.mem_filter.mp hx
    have hxN : x < N := Finset.mem_range.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, hq,
      by simpa only [Nat.sub_sub_self hxN.le] using hp⟩
  have hb : b ∈ R := refl_R ha
  have f_bound {x : ℕ} (hx : x ∈ E) : x+d < N := by
    have hy : x+d ∈ R := (Finset.mem_filter.mp hx).2
    exact Finset.mem_range.mp (Finset.mem_filter.mp hy).1
  have map_E {x : ℕ} (hx : x ∈ E) : f x ∈ E := by
    obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
    have h := f_bound hx
    have hshift : f x+d = N-x := by dsimp [f]; omega
    exact Finset.mem_filter.mpr ⟨refl_R hx₂, by rw [hshift]; exact refl_R hx₁⟩
  have f_inv {x : ℕ} (hx : x ∈ E) : f (f x) = x := by
    have h := f_bound hx
    dsimp [f]
    omega
  have map_U {x : ℕ} (hx : x ∈ U) : f x ∈ V := by
    obtain ⟨hE, hi⟩ := Finset.mem_filter.mp hx
    have h := f_bound hE
    refine Finset.mem_filter.mpr ⟨map_E hE, ?_⟩
    rcases hi with hi | hi
    · right
      dsimp [f, b]
      omega
    · left
      dsimp [f, b]
      omega
  have map_V {x : ℕ} (hx : x ∈ V) : f x ∈ U := by
    obtain ⟨hE, hi⟩ := Finset.mem_filter.mp hx
    have h := f_bound hE
    refine Finset.mem_filter.mpr ⟨map_E hE, ?_⟩
    rcases hi with hi | hi
    · right
      dsimp [f]
      dsimp [b] at hi
      omega
    · left
      dsimp [f]
      dsimp [b] at hi
      omega
  have hImage : U.image f = V := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact map_U hy
    · intro hx
      exact Finset.mem_image.mpr ⟨f x, map_V hx, f_inv (Finset.mem_filter.mp hx).1⟩
  have hInj : Set.InjOn f (↑U : Set ℕ) := by
    intro x hx y hy hxy
    have hxE : x ∈ E := (Finset.mem_filter.mp (show x ∈ U from hx)).1
    have hyE : y ∈ E := (Finset.mem_filter.mp (show y ∈ U from hy)).1
    calc
      x = f (f x) := (f_inv hxE).symm
      _ = f (f y) := congrArg f hxy
      _ = y := f_inv hyE
  have hSame : V.card = U.card := by
    rw [← hImage, Finset.card_image_of_injOn hInj]
  have hP {x : ℕ} : x ∈ P ↔ x ∈ E ∧ ¬ (x=a ∨ x+d=a) ∧ ¬ (x=b ∨ x+d=b) := by
    simp only [P, E, F, S, b, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hWhole : E = P ∪ (U ∪ V) := by
    ext x
    rw [Finset.mem_union, hP, Finset.mem_union]
    simp only [U, V, Finset.mem_filter]
    tauto
  have hDis : Disjoint P (U ∪ V) := Finset.disjoint_left.mpr (by
    intro x hp hx
    obtain ⟨_,hpa,hpb⟩ := hP.mp hp
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hpa (Finset.mem_filter.mp hx).2
    · exact hpb (Finset.mem_filter.mp hx).2)
  have hIff {x : ℕ} : x ∈ U ∩ V ↔ x=a ∧ 2*a+d=N := by
    constructor
    · intro hx
      obtain ⟨hxU,hxV⟩ := Finset.mem_inter.mp hx
      have hU := (Finset.mem_filter.mp hxU).2
      have hV := (Finset.mem_filter.mp hxV).2
      dsimp [b] at hV
      omega
    · rintro ⟨hxa,h⟩
      subst x
      have hab : a+d = b := by dsimp [b]; omega
      have haE : a ∈ E := Finset.mem_filter.mpr ⟨ha, by rw [hab]; exact hb⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨haE,Or.inl rfl⟩,
        Finset.mem_filter.mpr ⟨haE,Or.inr hab⟩⟩
  have hCardI : (U ∩ V).card = if 2*a+d=N then 1 else 0 := by
    by_cases hh : 2*a+d=N
    · have hI : U ∩ V = {a} := by
        ext x
        simp [hIff, hh]
      rw [hI, Finset.card_singleton, ite_eq_left hh]
    · have hI : U ∩ V = ∅ := by
        ext x
        simp [hIff, hh]
      rw [hI, Finset.card_empty, ite_eq_right hh]
  have hUnion := Finset.card_union_add_card_inter U V
  rw [hSame, hCardI] at hUnion
  have hE : E.card = P.card + (U ∪ V).card := by
    rw [hWhole, Finset.card_union_of_disjoint hDis]
  change E.card = P.card + 2*U.card - (if 2*a+d=N then 1 else 0)
  omega
