import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.ExplorepHOddDifferenceFibres : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let R := (Finset.range N).filter (fun x => 3 < x ∧ x+3 < N ∧ x.Prime ∧ (N-x).Prime)
    ∀ d : ℕ, 0 < d →
    let F := R.filter (fun x => x+d ∈ R)
    (Odd F.card ↔ ∃ x ∈ F, 2*x+d = N)) := by
  classical
  intro N _hN _hE R d _hd F
  let f : ℕ → ℕ := fun x => N-(x+d)
  let L := F.filter (fun x => 2*x+d < N)
  let H := F.filter (fun x => N < 2*x+d)
  let M := F.filter (fun x => 2*x+d = N)
  have refl_R {x : ℕ} (hx : x ∈ R) : N-x ∈ R := by
    obtain ⟨hr, ha, hb, hp, hq⟩ := Finset.mem_filter.mp hx
    have hxN : x < N := Finset.mem_range.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, hq,
      by simpa only [Nat.sub_sub_self hxN.le] using hp⟩
  have f_bound {x : ℕ} (hx : x ∈ F) : x+d < N := by
    have hy : x+d ∈ R := (Finset.mem_filter.mp hx).2
    exact Finset.mem_range.mp (Finset.mem_filter.mp hy).1
  have map_F {x : ℕ} (hx : x ∈ F) : f x ∈ F := by
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
    have h := f_bound hx
    have hshift : f x+d = N-x := by dsimp [f]; omega
    exact Finset.mem_filter.mpr ⟨refl_R hb, by rw [hshift]; exact refl_R ha⟩
  have f_inv {x : ℕ} (hx : x ∈ F) : f (f x) = x := by
    have h := f_bound hx
    dsimp [f]
    omega
  have lower_upper {x : ℕ} (hx : x ∈ L) : f x ∈ H := by
    obtain ⟨hxF,hcut⟩ := Finset.mem_filter.mp hx
    have h := f_bound hxF
    exact Finset.mem_filter.mpr ⟨map_F hxF, by dsimp [f]; omega⟩
  have upper_lower {x : ℕ} (hx : x ∈ H) : f x ∈ L := by
    obtain ⟨hxF,hcut⟩ := Finset.mem_filter.mp hx
    have h := f_bound hxF
    exact Finset.mem_filter.mpr ⟨map_F hxF, by dsimp [f]; omega⟩
  have himage : L.image f = H := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact lower_upper hy
    · intro hx
      exact Finset.mem_image.mpr ⟨f x, upper_lower hx, f_inv (Finset.mem_filter.mp hx).1⟩
  have hinj : Set.InjOn f (↑L : Set ℕ) := by
    intro a ha b hb hab
    have haF : a ∈ F := (Finset.mem_filter.mp (show a ∈ L from ha)).1
    have hbF : b ∈ F := (Finset.mem_filter.mp (show b ∈ L from hb)).1
    calc
      a = f (f a) := (f_inv haF).symm
      _ = f (f b) := congrArg f hab
      _ = b := f_inv hbF
  have hsame : H.card = L.card := by
    rw [← himage, Finset.card_image_of_injOn hinj]
  have hdis : Disjoint L H := Finset.disjoint_left.mpr (by
    intro x hx hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    omega)
  have hdis' : Disjoint (L ∪ H) M := Finset.disjoint_left.mpr (by
    intro x hx hm
    have heq := (Finset.mem_filter.mp hm).2
    rcases Finset.mem_union.mp hx with hx | hx
    · have h := (Finset.mem_filter.mp hx).2
      omega
    · have h := (Finset.mem_filter.mp hx).2
      omega)
  have hsplit : F = (L ∪ H) ∪ M := by
    ext x
    by_cases hx : x ∈ F
    · simp only [hx, L, H, M, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    · simp [hx, L, H, M]
  have hcard : F.card = L.card + L.card + M.card := by
    rw [hsplit, Finset.card_union_of_disjoint hdis', Finset.card_union_of_disjoint hdis, hsame]
  have hM : M.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  have hparity : Odd F.card ↔ 0 < M.card := by
    rw [Nat.odd_iff, hcard]
    omega
  rw [hparity, Finset.card_pos]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  · rintro ⟨x,hx,heq⟩
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,heq⟩⟩
