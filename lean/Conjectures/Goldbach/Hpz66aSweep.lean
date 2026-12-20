import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz66aSweep : (by
  classical
  exact
    ∀ (n : ℕ) (a b : Fin n → Fin 3 → ℚ),
      let S := fun (t : ℚ) i j => 2*a i j - t*b i j
      let W := fun p : Fin n → Fin 3 => ∃ t : ℚ, 0 < t ∧
        ∀ i j, S t i j ≤ S t i (p i) ∧ (S t i j = S t i (p i) → p i ≤ j)
      (Finset.univ.filter W).card ≤ 2*n+1) := by
  classical
  intro n a b
  dsimp only
  let S : ℚ → Fin n → Fin 3 → ℚ := fun t i j => 2 * a i j - t * b i j
  let W : (Fin n → Fin 3) → Prop := fun p => ∃ t : ℚ, 0 < t ∧
    ∀ i j, S t i j ≤ S t i (p i) ∧ (S t i j = S t i (p i) → p i ≤ j)
  set U : Finset (Fin n → Fin 3) := (Finset.univ : Finset (Fin n → Fin 3)).filter W
  set M : ℕ := U.card
  by_cases hM0 : M = 0
  · omega
  have hM_pos : 0 < M := by omega
  have huniq : ∀ (t : ℚ) (p q : Fin n → Fin 3),
      (∀ i j, S t i j ≤ S t i (p i) ∧ (S t i j = S t i (p i) → p i ≤ j)) →
      (∀ i j, S t i j ≤ S t i (q i) ∧ (S t i j = S t i (q i) → q i ≤ j)) →
      p = q := by
    intro t p q hp hq
    funext i
    have h1 : S t i (q i) ≤ S t i (p i) := (hp i (q i)).1
    have h2 : S t i (p i) ≤ S t i (q i) := (hq i (p i)).1
    have heq : S t i (p i) = S t i (q i) := le_antisymm h2 h1
    exact le_antisymm ((hp i (q i)).2 heq.symm) ((hq i (p i)).2 heq)
  let tau : (Fin n → Fin 3) → ℚ := fun p =>
    if h : W p then Classical.choose h else 0
  have htau_spec : ∀ p ∈ U,
      0 < tau p ∧ ∀ i j, S (tau p) i j ≤ S (tau p) i (p i) ∧
        (S (tau p) i j = S (tau p) i (p i) → p i ≤ j) := by
    intro p hp
    have hWp : W p := (Finset.mem_filter.mp hp).2
    dsimp only [tau]
    simp only [hWp, ↓reduceDIte]
    exact Classical.choose_spec hWp
  have htau_inj : Set.InjOn tau (↑U : Set (Fin n → Fin 3)) := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (htau_spec p1 hp1).2
    have h2 := (htau_spec p2 hp2).2
    rw [heq] at h1
    exact huniq (tau p2) p1 p2 h1 h2
  let T : Finset ℚ := U.image tau
  have hT_card : T.card = M := Finset.card_image_of_injOn htau_inj
  let e : Fin M ↪o ℚ := T.orderEmbOfFin hT_card
  have he_mem : ∀ r : Fin M, e r ∈ T := fun r => Finset.orderEmbOfFin_mem T hT_card r
  have hP_ex : ∀ r : Fin M, ∃ p ∈ U, tau p = e r := fun r => Finset.mem_image.mp (he_mem r)
  let P : Fin M → (Fin n → Fin 3) := fun r => Classical.choose (hP_ex r)
  have hP_mem : ∀ r : Fin M, P r ∈ U := fun r => (Classical.choose_spec (hP_ex r)).1
  have hP_tau : ∀ r : Fin M, tau (P r) = e r := fun r => (Classical.choose_spec (hP_ex r)).2
  have hP_opt : ∀ (r : Fin M) (i : Fin n) (j : Fin 3),
      S (e r) i j ≤ S (e r) i (P r i) ∧ (S (e r) i j = S (e r) i (P r i) → P r i ≤ j) := by
    intro r
    have h := (htau_spec (P r) (hP_mem r)).2
    rw [hP_tau r] at h
    exact h
  have hP_inj : Function.Injective P := by
    intro r1 r2 heq
    have h1 : e r1 = e r2 := by rw [← hP_tau r1, ← hP_tau r2, heq]
    exact e.injective h1
  have hconv : ∀ (i : Fin n) (r1 r2 r3 : Fin M),
      r1 < r2 → r2 < r3 → P r1 i = P r3 i → P r2 i = P r1 i := by
    intro i r1 r2 r3 h12 h23 h13
    set j0 : Fin 3 := P r1 i
    have ht12 : e r1 < e r2 := e.strictMono h12
    have ht23 : e r2 < e r3 := e.strictMono h23
    set u : ℚ := e r3 - e r2
    set v : ℚ := e r2 - e r1
    have hu : 0 < u := by linarith
    have hv : 0 < v := by linarith
    have huv : 0 < u + v := by linarith
    have hlin : ∀ k : Fin 3,
        (u + v) * (S (e r2) i j0 - S (e r2) i k) =
        u * (S (e r1) i j0 - S (e r1) i k) + v * (S (e r3) i j0 - S (e r3) i k) := by
      intro k
      dsimp only [S, u, v]
      ring
    have hj0_opt : ∀ k : Fin 3,
        S (e r2) i k ≤ S (e r2) i j0 ∧ (S (e r2) i k = S (e r2) i j0 → j0 ≤ k) := by
      intro k
      have hd1 : 0 ≤ S (e r1) i j0 - S (e r1) i k := sub_nonneg.mpr (hP_opt r1 i k).1
      have hd3 : 0 ≤ S (e r3) i j0 - S (e r3) i k := by
        have h := (hP_opt r3 i k).1
        rw [← h13] at h
        exact sub_nonneg.mpr h
      have hcomb : 0 ≤ (u + v) * (S (e r2) i j0 - S (e r2) i k) := by
        rw [hlin k]
        nlinarith
      have hle : S (e r2) i k ≤ S (e r2) i j0 := by nlinarith
      refine ⟨hle, ?_⟩
      intro heq
      have hzero : u * (S (e r1) i j0 - S (e r1) i k) + v * (S (e r3) i j0 - S (e r3) i k) = 0 := by
        rw [← hlin k, heq, sub_self, mul_zero]
      have hd1_zero : S (e r1) i j0 - S (e r1) i k = 0 := by nlinarith
      have h1_eq : S (e r1) i k = S (e r1) i j0 := by linarith
      exact (hP_opt r1 i k).2 h1_eq
    have h1 := (hj0_opt (P r2 i)).1
    have h2 := (hP_opt r2 i j0).1
    have heq := le_antisymm h2 h1
    exact le_antisymm ((hP_opt r2 i j0).2 heq) ((hj0_opt (P r2 i)).2 heq.symm)
  let J : Fin n → Finset ℕ := fun i =>
    (Finset.range (M - 1)).filter (fun r =>
      if h : r + 1 < M then P ⟨r, by omega⟩ i ≠ P ⟨r + 1, h⟩ i else False)
  have hJ_le : ∀ i : Fin n, (J i).card ≤ 2 := by
    intro i
    let psi : ℕ → Fin 3 := fun r =>
      if h : r + 1 < M then P ⟨r + 1, h⟩ i else P ⟨0, hM_pos⟩ i
    let tgt : Finset (Fin 3) := (Finset.univ : Finset (Fin 3)).erase (P ⟨0, hM_pos⟩ i)
    have hpsi_maps : ∀ r ∈ J i, psi r ∈ tgt := by
      intro r hr
      have hr_lt : r < M - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hne_raw := (Finset.mem_filter.mp hr).2
      have hr1 : r + 1 < M := by omega
      simp only [hr1, ↓reduceDIte] at hne_raw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      dsimp only [psi]
      simp only [hr1, ↓reduceDIte]
      intro heq
      by_cases hr0 : r = 0
      · subst hr0
        exact hne_raw heq.symm
      · have h0r : (⟨0, hM_pos⟩ : Fin M) < ⟨r, by omega⟩ := by change 0 < r; omega
        have hr_s : (⟨r, by omega⟩ : Fin M) < ⟨r + 1, hr1⟩ := by change r < r + 1; omega
        have hmid := hconv i ⟨0, hM_pos⟩ ⟨r, by omega⟩ ⟨r + 1, hr1⟩ h0r hr_s heq.symm
        exact hne_raw (hmid.trans heq.symm)
    have hpsi_inj : Set.InjOn psi (↑(J i) : Set ℕ) := by
      intro r1 hr1 r2 hr2 heq
      have hr1_lt : r1 < M - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
      have hr2_lt : r2 < M - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1
      have hr1' : r1 + 1 < M := by omega
      have hr2' : r2 + 1 < M := by omega
      have hne1 := (Finset.mem_filter.mp hr1).2
      have hne2 := (Finset.mem_filter.mp hr2).2
      simp only [hr1', ↓reduceDIte] at hne1
      simp only [hr2', ↓reduceDIte] at hne2
      dsimp only [psi] at heq
      simp only [hr1', hr2', ↓reduceDIte] at heq
      by_contra hne_r
      rcases lt_or_gt_of_ne hne_r with hlt | hgt
      · by_cases hadj : r1 + 1 = r2
        · have hidx : (⟨r1 + 1, hr1'⟩ : Fin M) = ⟨r2, by omega⟩ := by ext; exact hadj
          rw [hidx] at heq
          exact hne2 heq
        · have h1 : (⟨r1 + 1, hr1'⟩ : Fin M) < ⟨r2, by omega⟩ := by change r1 + 1 < r2; omega
          have h2 : (⟨r2, by omega⟩ : Fin M) < ⟨r2 + 1, hr2'⟩ := by change r2 < r2 + 1; omega
          have hmid := hconv i ⟨r1 + 1, hr1'⟩ ⟨r2, by omega⟩ ⟨r2 + 1, hr2'⟩ h1 h2 heq
          exact hne2 (hmid.trans heq)
      · by_cases hadj : r2 + 1 = r1
        · have hidx : (⟨r2 + 1, hr2'⟩ : Fin M) = ⟨r1, by omega⟩ := by ext; exact hadj
          rw [hidx] at heq
          exact hne1 heq.symm
        · have h1 : (⟨r2 + 1, hr2'⟩ : Fin M) < ⟨r1, by omega⟩ := by change r2 + 1 < r1; omega
          have h2 : (⟨r1, by omega⟩ : Fin M) < ⟨r1 + 1, hr1'⟩ := by change r1 < r1 + 1; omega
          have hmid := hconv i ⟨r2 + 1, hr2'⟩ ⟨r1, by omega⟩ ⟨r1 + 1, hr1'⟩ h1 h2 heq.symm
          exact hne1 (hmid.trans heq.symm)
    have hcard_le : (J i).card ≤ tgt.card :=
      Finset.card_le_card_of_injOn psi hpsi_maps hpsi_inj
    have htgt_card : tgt.card = 2 := by
      dsimp only [tgt]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hcover : Finset.range (M - 1) ⊆ (Finset.univ : Finset (Fin n)).biUnion J := by
    intro r hr
    have hr_lt : r < M - 1 := Finset.mem_range.mp hr
    have hr1 : r + 1 < M := by omega
    have hneP : P ⟨r, by omega⟩ ≠ P ⟨r + 1, hr1⟩ := by
      intro heq
      have hidx := hP_inj heq
      have hval : r = r + 1 := congrArg Fin.val hidx
      omega
    have hex : ∃ i : Fin n, P ⟨r, by omega⟩ i ≠ P ⟨r + 1, hr1⟩ i := by
      by_contra hall
      apply hneP
      funext i
      by_contra hnei
      exact hall ⟨i, hnei⟩
    rcases hex with ⟨i, hi⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    refine Finset.mem_filter.mpr ⟨hr, ?_⟩
    simp only [hr1, ↓reduceDIte]
    exact hi
  have htotal : M - 1 ≤ 2 * n := by
    calc
      M - 1 = (Finset.range (M - 1)).card := (Finset.card_range (M - 1)).symm
      _ ≤ ((Finset.univ : Finset (Fin n)).biUnion J).card := Finset.card_le_card hcover
      _ ≤ ∑ i : Fin n, (J i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin n, 2 := Finset.sum_le_sum fun i _ => hJ_le i
      _ = 2 * n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
        omega
  omega
