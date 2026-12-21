import Mathlib
import Conjectures.AntimagicGraphs.TreesAtMostOneDegTwo
import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees.Common

namespace AntimagicCSE
open Finset Classical SimpleGraph AMLTree
noncomputable section

/-! ### Part 2: Trees Whose Even-Degree Vertices Induce a Path -/

lemma card_even_deg_parity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun v : V => G.degree v % 2 = 0).card % 2 = Fintype.card V % 2 := by
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hmod : (∑ v : V, G.degree v % 2) % 2 = 0 := by
    have h1 : (∑ v : V, G.degree v) % 2 = 0 := by rw [hhand]; omega
    have h2 : (∑ v : V, G.degree v) % 2 = (∑ v : V, G.degree v % 2) % 2 := by
      clear hhand h1
      induction (Finset.univ : Finset V) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih, ← Nat.add_mod]
        omega
    omega
  have hodd : ∑ v : V, G.degree v % 2 =
      (Finset.univ.filter fun v : V => G.degree v % 2 = 1).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := Nat.mod_lt (G.degree v) (by decide : 0 < 2)
    by_cases h : G.degree v % 2 = 1 <;> simp [h] <;> omega
  have hpart : (Finset.univ.filter fun v : V => G.degree v % 2 = 0).card +
      (Finset.univ.filter fun v : V => G.degree v % 2 = 1).card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
    rw [← Finset.card_univ]
    congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  omega

lemma even_forest_pair_labeling {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : Finset V) (r0 : V) (hr0 : r0 ∈ A)
    (p : V → V) (hp : AMLTree.Root G r0 p)
    (hclosed : ∀ x ∈ A.erase r0, p x ∈ A)
    (heven : ∀ v : V, ((Finset.univ \ A).filter fun x => p x = v).card % 2 = 0)
    (M a b : ℕ) (ha1 : 1 ≤ a) (habM : a + b = M) (hbm : b ≤ G.edgeFinset.card)
    (hsize : a + (Finset.univ \ A).card = b + 1)
    (L1 : V → ℕ)
    (hL1_inj : Set.InjOn L1 (A.erase r0))
    (hL1_range : ∀ x ∈ A.erase r0, 1 ≤ L1 x ∧ L1 x ≤ G.edgeFinset.card ∧ (L1 x < a ∨ b < L1 x))
    (scoreA : V → ℕ)
    (hscoreA : ∀ v ∈ A, scoreA v =
      (if v = r0 then 0 else L1 v) + ∑ x ∈ (A.erase r0).filter (fun x => p x = v), L1 x)
    (hdisj : ∀ v ∈ A, scoreA v % M < a ∨ b < scoreA v % M)
    (hA_inj : ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      scoreA u % M ≠ scoreA v % M ∨
      (((Finset.univ \ A).filter fun x => p x = u).card = 0 ∧ scoreA u < scoreA v) ∨
      (((Finset.univ \ A).filter fun x => p x = v).card = 0 ∧ scoreA v < scoreA u)) :
    IsAntimagicG G := by
  classical
  set m := G.edgeFinset.card
  set B := (Finset.univ : Finset V) \ A
  set kidsOut : V → Finset V := fun v => B.filter fun x => p x = v
  set kidsA : V → Finset V := fun v => (A.erase r0).filter fun x => p x = v
  set r := B.card / 2
  have hsum_out : ∑ v : V, (kidsOut v).card = B.card := by
    simpa [kidsOut] using (Finset.sum_fiberwise B p (fun _ => (1 : ℕ)))
  have hsum_half : ∑ v : V, (kidsOut v).card / 2 = r := by
    have h2 : 2 * ∑ v : V, (kidsOut v).card / 2 = B.card := by
      rw [Finset.mul_sum, ← hsum_out]
      refine Finset.sum_congr rfl fun v _ => ?_
      have : (kidsOut v).card % 2 = 0 := heven v; omega
    omega
  have h2r : 2 * r = B.card := by
    have h2 : 2 * ∑ v : V, (kidsOut v).card / 2 = B.card := by
      rw [Finset.mul_sum, ← hsum_out]
      refine Finset.sum_congr rfl fun v _ => ?_
      have : (kidsOut v).card % 2 = 0 := heven v; omega
    omega
  let pairAB : ℕ → Finset ℕ := fun i => {a + i, b - i}
  have hpair_ok : ∀ i < r, (pairAB i).card = 2 ∧ M ∣ ∑ x ∈ pairAB i, x := by
    intro i hi
    unfold pairAB
    constructor
    · rw [Finset.card_pair]; omega
    · rw [Finset.sum_pair (by omega : a + i ≠ b - i)]
      exact ⟨1, by omega⟩
  have hpair_disj : ∀ i < r, ∀ j < r, i ≠ j → Disjoint (pairAB i) (pairAB j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [pairAB, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    omega
  obtain ⟨U, hU, hU_disj, hU_mem⟩ :=
    AMLTree.bundle M 2 r (fun v => (kidsOut v).card / 2) hsum_half pairAB hpair_ok hpair_disj
  have hU_card : ∀ v : V, (U v).card = (kidsOut v).card := by
    intro v; have h1 := (hU v).1; have h2 : (kidsOut v).card % 2 = 0 := heven v; omega
  have hU_range : ∀ v : V, ∀ x ∈ U v, a ≤ x ∧ x ≤ b := by
    intro v x hx
    obtain ⟨i, hi, hxi⟩ := hU_mem v x hx
    simp only [pairAB, Finset.mem_insert, Finset.mem_singleton] at hxi
    omega
  let eqU : ∀ v : V, ↥(kidsOut v) ≃ ↥(U v) := fun v => Finset.equivOfCardEq (hU_card v).symm
  let Lout : V → ℕ := fun x =>
    if hx : x ∈ B then (eqU (p x) ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩).1 else 0
  have hLout_eq : ∀ (v : V) (x : ↥(kidsOut v)), Lout x.1 = (eqU v x).1 := by
    intro v ⟨x, hx⟩
    obtain ⟨hxB, hpx⟩ := Finset.mem_filter.mp hx
    subst v; simp [Lout, hxB]
  have hLout_mem : ∀ x ∈ B, Lout x ∈ U (p x) := by
    intro x hx; simp only [Lout, dite_eq_left hx]; exact (eqU (p x) _).2
  have hLout_range : ∀ x ∈ B, a ≤ Lout x ∧ Lout x ≤ b := fun x hx => hU_range _ _ (hLout_mem x hx)
  have hLout_inj : Set.InjOn Lout B := by
    intro x hx y hy hxy
    have hp_eq : p x = p y := by
      by_contra hne
      exact Finset.disjoint_left.mp (hU_disj _ _ hne) (hLout_mem x hx) (hxy.symm ▸ hLout_mem y hy)
    let ax : ↥(kidsOut (p x)) := ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    let ay : ↥(kidsOut (p x)) := ⟨y, Finset.mem_filter.mpr ⟨hy, hp_eq.symm⟩⟩
    have hval : (eqU (p x) ax).1 = (eqU (p x) ay).1 :=
      (hLout_eq _ ax).symm.trans (hxy.trans (hLout_eq _ ay))
    exact congrArg Subtype.val ((eqU (p x)).injective (Subtype.ext hval))
  have hLout_sum : ∀ v : V, ∑ x ∈ kidsOut v, Lout x = ∑ y ∈ U v, y := by
    intro v
    rw [← Finset.sum_attach (kidsOut v), ← Finset.sum_attach (U v)]
    exact Fintype.sum_equiv (eqU v) _ _ (hLout_eq v)
  let L : V → ℕ := fun x => if x ∈ A then L1 x else Lout x
  have hnr_split : ∀ v : V, AMLTree.kids p (AMLTree.nr r0) v = kidsA v ∪ kidsOut v := by
    intro v; ext x
    simp only [AMLTree.kids, AMLTree.mem_nr, kidsA, kidsOut, B, Finset.mem_union,
      Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx0, hpx⟩
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨⟨hx0, hxA⟩, hpx⟩
      · exact Or.inr ⟨hxA, hpx⟩
    · rintro (⟨⟨hx0, _⟩, hpx⟩ | ⟨hxA, hpx⟩)
      · exact ⟨hx0, hpx⟩
      · exact ⟨fun h => hxA (h ▸ hr0), hpx⟩
  have hkids_disj : ∀ v : V, Disjoint (kidsA v) (kidsOut v) := by
    intro v; rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2
      (Finset.mem_erase.mp (Finset.mem_filter.mp hx1).1).2
  have hnr_card : (AMLTree.nr r0).card = m := by
    change (AMLTree.nr r0).card = G.edgeFinset.card
    rw [← hp.onto, Finset.card_image_of_injective _ hp.inj]
  have hL_range : ∀ x ∈ AMLTree.nr r0, 1 ≤ L x ∧ L x ≤ m := by
    intro x hx
    have hx0 : x ≠ r0 := (AMLTree.mem_nr x).mp hx
    by_cases hxA : x ∈ A
    · simp only [L, ite_eq_left hxA]
      have h := hL1_range x (Finset.mem_erase.mpr ⟨hx0, hxA⟩)
      exact ⟨h.1, h.2.1⟩
    · simp only [L, ite_eq_right hxA]
      have h := hLout_range x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩)
      omega
  have hL_inj : Set.InjOn L (AMLTree.nr r0) := by
    intro x hx y hy hxy
    have hx0 : x ≠ r0 := (AMLTree.mem_nr x).mp hx
    have hy0 : y ≠ r0 := (AMLTree.mem_nr y).mp hy
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · simp only [L, ite_eq_left hxA, ite_eq_left hyA] at hxy
      exact hL1_inj (Finset.mem_erase.mpr ⟨hx0, hxA⟩) (Finset.mem_erase.mpr ⟨hy0, hyA⟩) hxy
    · simp only [L, ite_eq_left hxA, ite_eq_right hyA] at hxy
      have h1 := hL1_range x (Finset.mem_erase.mpr ⟨hx0, hxA⟩)
      have h2 := hLout_range y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyA⟩)
      omega
    · simp only [L, ite_eq_right hxA, ite_eq_left hyA] at hxy
      have h1 := hLout_range x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩)
      have h2 := hL1_range y (Finset.mem_erase.mpr ⟨hy0, hyA⟩)
      omega
    · simp only [L, ite_eq_right hxA, ite_eq_right hyA] at hxy
      exact hLout_inj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyA⟩) hxy
  let f : Sym2 V → ℕ := Function.extend (AMLTree.line p) L (fun _ => 0)
  have hf : ∀ x, f (AMLTree.line p x) = L x := hp.inj.extend_apply L _
  have hvsum_A : ∀ v ∈ A, vsum G f v = scoreA v + ∑ y ∈ U v, y := by
    intro v hvA
    unfold vsum
    rw [hp.eval f L hf v, AMLTree.score, hnr_split v, Finset.sum_union (hkids_disj v),
      hscoreA v hvA]
    have h1 : (if v = r0 then 0 else L v) = (if v = r0 then 0 else L1 v) := by
      by_cases h : v = r0 <;> simp [L, hvA, h]
    have h2 : ∑ x ∈ kidsA v, L x = ∑ x ∈ kidsA v, L1 x :=
      Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
    have h3 : ∑ x ∈ kidsOut v, L x = ∑ y ∈ U v, y := by
      rw [← hLout_sum v]
      exact Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
    rw [h1, h2, h3]; dsimp only [kidsA]; omega
  have hvsum_B : ∀ v ∈ B, vsum G f v = Lout v + ∑ y ∈ U v, y := by
    intro v hvB
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hvB).2
    have hv0 : v ≠ r0 := fun h => hvA (h ▸ hr0)
    have hkidsA_empty : kidsA v = ∅ := by
      ext x; simp only [kidsA, Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false]
      rintro ⟨hxer, hpx⟩
      exact hvA (hpx ▸ hclosed x (Finset.mem_erase.mpr hxer))
    unfold vsum
    rw [hp.eval f L hf v, AMLTree.score, hnr_split v, hkidsA_empty, Finset.empty_union,
      ite_eq_right hv0]
    have h1 : L v = Lout v := ite_eq_right hvA
    have h3 : ∑ x ∈ kidsOut v, L x = ∑ y ∈ U v, y := by
      rw [← hLout_sum v]
      exact Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
    rw [h1, h3]
  have hvsum_A_mod : ∀ v ∈ A, vsum G f v % M = scoreA v % M := by
    intro v hvA
    rw [hvsum_A v hvA, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hU v).2, Nat.add_zero, Nat.mod_mod]
  have hvsum_B_mod : ∀ v ∈ B, vsum G f v % M = Lout v := by
    intro v hvB
    have hlt : Lout v < M := by have := hLout_range v hvB; omega
    rw [hvsum_B v hvB, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hU v).2, Nat.add_zero,
      Nat.mod_mod, Nat.mod_eq_of_lt hlt]
  refine ⟨f, ?_, ?_⟩
  · have himg : (AMLTree.nr r0).image L = Finset.Icc 1 m := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_Icc.mpr (hL_range x hx)
      · rw [Nat.card_Icc, Finset.card_image_of_injOn hL_inj, hnr_card]; omega
    have himg' := congrArg (fun s : Finset ℕ => (s : Set ℕ)) himg
    rw [Finset.coe_image, Finset.coe_Icc] at himg'
    change Set.BijOn f G.edgeSet (Set.Icc 1 m)
    rw [← himg', ← SimpleGraph.coe_edgeFinset, ← hp.onto, Finset.coe_image]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx, (hf x).symm⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      rw [hf, hf] at hxy; exact congrArg _ (hL_inj hx hy hxy)
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, hf x⟩
  · intro u v huv
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · by_contra hne
      have hmod : scoreA u % M = scoreA v % M := by
        have := congrArg (· % M) huv
        rwa [hvsum_A_mod u huA, hvsum_A_mod v hvA] at this
      rcases hA_inj u huA v hvA hne with h1 | ⟨hu0, hlt⟩ | ⟨hv0, hlt⟩
      · exact h1 hmod
      · have hUu : U u = ∅ := Finset.card_eq_zero.mp ((hU_card u).trans hu0)
        have hu_eq : vsum G f u = scoreA u := by rw [hvsum_A u huA, hUu]; simp
        have hv_ge : scoreA v ≤ vsum G f v := by rw [hvsum_A v hvA]; omega
        omega
      · have hUv : U v = ∅ := Finset.card_eq_zero.mp ((hU_card v).trans hv0)
        have hv_eq : vsum G f v = scoreA v := by rw [hvsum_A v hvA, hUv]; simp
        have hu_ge : scoreA u ≤ vsum G f u := by rw [hvsum_A u huA]; omega
        omega
    · have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
      have hmod := congrArg (· % M) huv
      rw [hvsum_A_mod u huA, hvsum_B_mod v hvB] at hmod
      have h1 := hdisj u huA
      have h2 := hLout_range v hvB
      omega
    · have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩
      have hmod := congrArg (· % M) huv
      rw [hvsum_B_mod u huB, hvsum_A_mod v hvA] at hmod
      have h1 := hLout_range u huB
      have h2 := hdisj v hvA
      omega
    · have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩
      have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
      have hmod := congrArg (· % M) huv
      rw [hvsum_B_mod u huB, hvsum_B_mod v hvB] at hmod
      exact hLout_inj huB hvB hmod

lemma root_parent_along_path {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℕ}
    (v : Fin (L + 1) → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : ℕ, (hi : i < L) → G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩))
    (p : V → V) (hp : AMLTree.Root G (v ⟨0, Nat.succ_pos L⟩) p) :
    ∀ i : ℕ, (hi : i < L) → p (v ⟨i + 1, by omega⟩) = v ⟨i, by omega⟩ := by
  intro i
  induction i with
  | zero =>
    intro hi
    exact hp.near (v ⟨1, by omega⟩) (hv_adj 0 hi).symm
  | succ k ih =>
    intro hi
    have hpk : p (v ⟨k + 1, by omega⟩) = v ⟨k, by omega⟩ := ih (by omega)
    have hne : p (v ⟨k + 1, by omega⟩) ≠ v ⟨k + 2, by omega⟩ := by
      rw [hpk]; intro h
      have := congrArg Fin.val (hv_inj h); dsimp only at this; omega
    exact hp.back (v ⟨k + 1, by omega⟩) (v ⟨k + 2, by omega⟩) (hv_adj (k + 1) hi) hne

lemma extend_even_path {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (k : ℕ) (hk : 2 ≤ k)
    (π : Fin k → V) (hπ_inj : Function.Injective π)
    (hπ_even : ∀ i, G.degree (π i) % 2 = 0)
    (hπ_all : ∀ x : V, G.degree x % 2 = 0 → ∃ i, π i = x)
    (hπ_adj : ∀ i j : Fin k, G.Adj (π i) (π j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    ∃ v : Fin (k + 2) → V,
      Function.Injective v ∧
      (∀ i : ℕ, (hi : i < k + 1) → G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩)) ∧
      (∀ i : Fin k, v ⟨i.1 + 1, by omega⟩ = π i) ∧
      G.degree (v ⟨0, by omega⟩) % 2 = 1 ∧
      G.degree (v ⟨k + 1, by omega⟩) % 2 = 1 := by
  classical
  have hmin : ∀ x : V, 1 ≤ G.degree x := by
    intro x
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hy⟩ := exists_ne x
    obtain ⟨w⟩ := ht.connected x y
    cases w with
    | nil => exact (hy rfl).elim
    | @cons _ b _ hxb _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset _ _).mpr hxb⟩
  have hdeg0 : 2 ≤ G.degree (π ⟨0, by omega⟩) := by
    have := hmin (π ⟨0, by omega⟩); have := hπ_even ⟨0, by omega⟩; omega
  have hcard0 : 1 ≤ ((G.neighborFinset (π ⟨0, by omega⟩)).erase (π ⟨1, by omega⟩)).card := by
    have h1 : π ⟨1, by omega⟩ ∈ G.neighborFinset (π ⟨0, by omega⟩) :=
      (G.mem_neighborFinset _ _).mpr ((hπ_adj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl))
    rw [Finset.card_erase_of_mem h1, SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨v0, hv0_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (by assumption))
  obtain ⟨hv0_ne1, hv0_adj'⟩ := Finset.mem_erase.mp hv0_mem
  have hv0_adj : G.Adj (π ⟨0, by omega⟩) v0 := (G.mem_neighborFinset _ _).mp hv0_adj'
  have hv0_odd : G.degree v0 % 2 = 1 := by
    by_contra h
    obtain ⟨j, rfl⟩ := hπ_all v0 (by omega)
    have := (hπ_adj ⟨0, by omega⟩ j).mp hv0_adj; dsimp only at this
    have hj1 : j = ⟨1, by omega⟩ := Fin.ext (by (try dsimp only); omega)
    exact hv0_ne1 (congrArg π hj1)
  have hdegL : 2 ≤ G.degree (π ⟨k - 1, by omega⟩) := by
    have := hmin (π ⟨k - 1, by omega⟩); have := hπ_even ⟨k - 1, by omega⟩; omega
  have hcardL : 1 ≤ ((G.neighborFinset (π ⟨k - 1, by omega⟩)).erase (π ⟨k - 2, by omega⟩)).card := by
    have h1 : π ⟨k - 2, by omega⟩ ∈ G.neighborFinset (π ⟨k - 1, by omega⟩) :=
      (G.mem_neighborFinset _ _).mpr ((hπ_adj ⟨k - 1, by omega⟩ ⟨k - 2, by omega⟩).mpr (Or.inr (by dsimp only; omega)))
    rw [Finset.card_erase_of_mem h1, SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨vend, hvend_mem⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (by assumption))
  obtain ⟨hvend_ne, hvend_adj'⟩ := Finset.mem_erase.mp hvend_mem
  have hvend_adj : G.Adj (π ⟨k - 1, by omega⟩) vend := (G.mem_neighborFinset _ _).mp hvend_adj'
  have hvend_odd : G.degree vend % 2 = 1 := by
    by_contra h
    obtain ⟨j, rfl⟩ := hπ_all vend (by omega)
    have := (hπ_adj ⟨k - 1, by omega⟩ j).mp hvend_adj; dsimp only at this
    have hj : j = ⟨k - 2, by omega⟩ := Fin.ext (by (try dsimp only); omega)
    exact hvend_ne (congrArg π hj)
  have hv0_ne_vend : v0 ≠ vend := by
    intro hEq
    obtain ⟨p, hp⟩ := AMLTree.rooting ht v0
    let w : Fin (k + 1) → V := fun i =>
      if hi : i.1 = 0 then v0 else π ⟨i.1 - 1, by omega⟩
    have hw_inj : Function.Injective w := by
      intro i j h
      apply Fin.ext
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · omega
      · simp only [w, dite_eq_left hi, dite_eq_right hj] at h
        have := hπ_even ⟨j.1 - 1, by omega⟩; rw [← h] at this; omega
      · simp only [w, dite_eq_right hi, dite_eq_left hj] at h
        have := hπ_even ⟨i.1 - 1, by omega⟩; rw [h] at this; omega
      · simp only [w, dite_eq_right hi, dite_eq_right hj] at h
        have := congrArg Fin.val (hπ_inj h); dsimp only at this; omega
    have hw_adj : ∀ i : ℕ, (hi : i < k) → G.Adj (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩) := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp only [w, dite_eq_left rfl, dite_eq_right (by omega : 1 ≠ 0)]
        exact hv0_adj.symm
      · simp only [w, dite_eq_right hi0, dite_eq_right (by omega : i + 1 ≠ 0)]
        exact (hπ_adj ⟨i - 1, by omega⟩ ⟨i, by omega⟩).mpr (Or.inl (by dsimp only; omega))
    have hp_last := root_parent_along_path w hw_inj hw_adj p hp (k - 1) (by omega)
    have h1 : w ⟨k, by omega⟩ = π ⟨k - 1, by omega⟩ := by
      simp only [w, dite_eq_right (by omega : k ≠ 0)]
    have h2 : w ⟨k - 1, by omega⟩ = π ⟨k - 2, by omega⟩ := by
      simp only [w, dite_eq_right (by omega : k - 1 ≠ 0)]; rfl
    have h3 : p (π ⟨k - 1, by omega⟩) = v0 := hp.near _ (hEq ▸ hvend_adj)
    have h4 : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by (try dsimp only); omega)
    rw [h4, h1, h2, h3] at hp_last
    have := hπ_even ⟨k - 2, by omega⟩; rw [← hp_last] at this; omega
  let v : Fin (k + 2) → V := fun i =>
    if hi0 : i.1 = 0 then v0
    else if hik : i.1 = k + 1 then vend
    else π ⟨i.1 - 1, by omega⟩
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · omega
    · by_cases hjk : j.1 = k + 1
      · simp only [v, dite_eq_left hi0, dite_eq_right hj0, dite_eq_left hjk] at h
        exact (hv0_ne_vend h).elim
      · simp only [v, dite_eq_left hi0, dite_eq_right hj0, dite_eq_right hjk] at h
        have := hπ_even ⟨j.1 - 1, by omega⟩; rw [← h] at this; omega
    · by_cases hik : i.1 = k + 1
      · simp only [v, dite_eq_right hi0, dite_eq_left hik, dite_eq_left hj0] at h
        exact (hv0_ne_vend h.symm).elim
      · simp only [v, dite_eq_right hi0, dite_eq_right hik, dite_eq_left hj0] at h
        have := hπ_even ⟨i.1 - 1, by omega⟩; rw [h] at this; omega
    · by_cases hik : i.1 = k + 1 <;> by_cases hjk : j.1 = k + 1
      · omega
      · simp only [v, dite_eq_right hi0, dite_eq_left hik, dite_eq_right hj0, dite_eq_right hjk] at h
        have := hπ_even ⟨j.1 - 1, by omega⟩; rw [← h] at this; omega
      · simp only [v, dite_eq_right hi0, dite_eq_right hik, dite_eq_right hj0, dite_eq_left hjk] at h
        have := hπ_even ⟨i.1 - 1, by omega⟩; rw [h] at this; omega
      · simp only [v, dite_eq_right hi0, dite_eq_right hik, dite_eq_right hj0, dite_eq_right hjk] at h
        have := congrArg Fin.val (hπ_inj h); dsimp only at this; omega
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [v, dite_eq_left rfl, dite_eq_right (by omega : 1 ≠ 0), dite_eq_right (by omega : 1 ≠ k + 1)]
      exact hv0_adj.symm
    · by_cases hik : i = k
      · subst i
        simp only [v, dite_eq_right (by omega : k ≠ 0), dite_eq_right (by omega : k ≠ k + 1),
          dite_eq_right (by omega : k + 1 ≠ 0), dite_eq_left rfl]
        exact hvend_adj
      · simp only [v, dite_eq_right hi0, dite_eq_right (by omega : i ≠ k + 1),
          dite_eq_right (by omega : i + 1 ≠ 0), dite_eq_right (by omega : i + 1 ≠ k + 1)]
        exact (hπ_adj ⟨i - 1, by omega⟩ ⟨i, by omega⟩).mpr (Or.inl (by dsimp only; omega))
  · intro i
    simp only [v, dite_eq_right (by omega : i.1 + 1 ≠ 0), dite_eq_right (by omega : i.1 + 1 ≠ k + 1), Nat.add_sub_cancel]
  · simp only [v, dite_eq_left rfl]; exact hv0_odd
  · change G.degree (if hi0 : k + 1 = 0 then v0 else if hik : k + 1 = k + 1 then vend else π ⟨k + 1 - 1, by omega⟩) % 2 = 1
    rw [dite_eq_right (by omega : k + 1 ≠ 0), dite_eq_left rfl]; exact hvend_odd

lemma path_subtree_props {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : ℕ} (hL : 2 ≤ L)
    (v : Fin (L + 1) → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : ℕ, (hi : i < L) → G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩))
    (hv_deg_ends : G.degree (v ⟨0, by omega⟩) % 2 = 1 ∧ G.degree (v ⟨L, by omega⟩) % 2 = 1)
    (hv_deg_mid : ∀ i : ℕ, 0 < i → (hi : i < L) → G.degree (v ⟨i, by omega⟩) % 2 = 0)
    (hodd_out : ∀ x : V, x ∉ (Finset.univ : Finset (Fin (L + 1))).image v → G.degree x % 2 = 1)
    (p : V → V) (hp : AMLTree.Root G (v ⟨0, by omega⟩) p) :
    let A := (Finset.univ : Finset (Fin (L + 1))).image v
    let r0 := v ⟨0, by omega⟩
    (∀ x ∈ A.erase r0, p x ∈ A) ∧
    (∀ x : V, ((Finset.univ \ A).filter fun y => p y = x).card % 2 = 0) ∧
    (∀ i : Fin (L + 1), (A.erase r0).filter (fun y => p y = v i) =
      if hi : i.1 < L then {v ⟨i.1 + 1, by omega⟩} else ∅) ∧
    ((Finset.univ \ A).filter fun y => p y = r0).card + 1 = G.degree r0 := by
  classical
  let A := (Finset.univ : Finset (Fin (L + 1))).image v
  let r0 := v ⟨0, by omega⟩
  have hp_path := root_parent_along_path v hv_inj hv_adj p hp
  have hclosed : ∀ x ∈ A.erase r0, p x ∈ A := by
    intro x hx
    obtain ⟨hx0, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    have hi0 : i.1 ≠ 0 := fun h => hx0 (congrArg v (Fin.ext h))
    have hpi : p (v i) = v ⟨i.1 - 1, by omega⟩ := by
      have h1 := hp_path (i.1 - 1) (by omega)
      have hfin : (⟨i.1 - 1 + 1, by omega⟩ : Fin (L + 1)) = i := Fin.ext (by (try dsimp only); omega)
      rwa [hfin] at h1
    rw [hpi]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hkidsA : ∀ i : Fin (L + 1), (A.erase r0).filter (fun y => p y = v i) =
      if hi : i.1 < L then {v ⟨i.1 + 1, by omega⟩} else ∅ := by
    intro i
    by_cases hi : i.1 < L
    · rw [dite_eq_left hi]; ext y
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hy0, hyA⟩, hpy⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyA
        have hj0 : j.1 ≠ 0 := fun h => hy0 (congrArg v (Fin.ext h))
        have hpj : p (v j) = v ⟨j.1 - 1, by omega⟩ := by
          have h1 := hp_path (j.1 - 1) (by omega)
          have hfin : (⟨j.1 - 1 + 1, by omega⟩ : Fin (L + 1)) = j := Fin.ext (by (try dsimp only); omega)
          rwa [hfin] at h1
        rw [hpj] at hpy
        have hEq := congrArg Fin.val (hv_inj hpy); dsimp only at hEq
        exact congrArg v (Fin.ext (by (try dsimp only); omega))
      · rintro rfl
        refine ⟨⟨fun h => by have := congrArg Fin.val (hv_inj h); dsimp only at this; omega,
          Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩, hp_path i.1 hi⟩
    · rw [dite_eq_right hi]; ext y
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hy0, hyA⟩, hpy⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyA
      have hj0 : j.1 ≠ 0 := fun h => hy0 (congrArg v (Fin.ext h))
      have hpj : p (v j) = v ⟨j.1 - 1, by omega⟩ := by
        have h1 := hp_path (j.1 - 1) (by omega)
        have hfin : (⟨j.1 - 1 + 1, by omega⟩ : Fin (L + 1)) = j := Fin.ext (by (try dsimp only); omega)
        rwa [hfin] at h1
      rw [hpj] at hpy
      have hEq := congrArg Fin.val (hv_inj hpy); dsimp only at hEq; omega
  have hsplit_card : ∀ x : V,
      (if x = r0 then 0 else 1) + ((A.erase r0).filter fun y => p y = x).card +
        ((Finset.univ \ A).filter fun y => p y = x).card = G.degree x := by
    intro x
    have hc := hp.count x
    have hunion : AMLTree.kids p (AMLTree.nr r0) x =
        ((A.erase r0).filter fun y => p y = x) ∪ ((Finset.univ \ A).filter fun y => p y = x) := by
      ext y
      simp only [AMLTree.kids, AMLTree.mem_nr, Finset.mem_union, Finset.mem_filter,
        Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hy0, hpy⟩
        by_cases hyA : y ∈ A
        · exact Or.inl ⟨⟨hy0, hyA⟩, hpy⟩
        · exact Or.inr ⟨hyA, hpy⟩
      · rintro (⟨⟨hy0, _⟩, hpy⟩ | ⟨hyA, hpy⟩)
        · exact ⟨hy0, hpy⟩
        · exact ⟨fun h => hyA (h ▸ Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩), hpy⟩
    have hdisj : Disjoint ((A.erase r0).filter fun y => p y = x)
        ((Finset.univ \ A).filter fun y => p y = x) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
        (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).2
    rw [hunion, Finset.card_union_of_disjoint hdisj] at hc
    dsimp only [r0] at *; omega
  have hr0_deg : ((Finset.univ \ A).filter fun y => p y = r0).card + 1 = G.degree r0 := by
    have h1 := hsplit_card r0
    have h2 := hkidsA ⟨0, by omega⟩
    have hlt : 0 < L := by omega
    rw [dite_eq_left hlt] at h2
    change (A.erase r0).filter (fun y => p y = r0) = _ at h2
    rw [ite_eq_left rfl, h2, Finset.card_singleton] at h1; omega
  have heven : ∀ x : V, ((Finset.univ \ A).filter fun y => p y = x).card % 2 = 0 := by
    intro x
    have h1 := hsplit_card x
    by_cases hxA : x ∈ A
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
      have h2 := hkidsA i
      by_cases hi0 : i.1 = 0
      · have hvi : v i = r0 := congrArg v (Fin.ext hi0)
        rw [hvi]; have := hv_deg_ends.1; dsimp only [r0] at *; omega
      · have hne : v i ≠ r0 := fun h => hi0 (congrArg Fin.val (hv_inj h))
        by_cases hiL : i.1 < L
        · rw [ite_eq_right hne, h2, dite_eq_left hiL, Finset.card_singleton] at h1
          have hveq : v ⟨i.1, by omega⟩ = v i := congrArg v (Fin.ext rfl)
          have := hv_deg_mid i.1 (by omega) hiL; rw [hveq] at this; omega
        · rw [ite_eq_right hne, h2, dite_eq_right hiL, Finset.card_empty] at h1
          have hvi : v i = v ⟨L, by omega⟩ := congrArg v (Fin.ext (by (try dsimp only); omega))
          rw [hvi] at h1; have := hv_deg_ends.2; rw [hvi]; omega
    · have hne : x ≠ r0 := fun h => hxA (h ▸ Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
      have hemp : (A.erase r0).filter (fun y => p y = x) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false]
        rintro ⟨hy, hpy⟩; exact hxA (hpy ▸ hclosed y (Finset.mem_erase.mpr hy))
      rw [ite_eq_right hne, hemp, Finset.card_empty] at h1
      have := hodd_out x hxA; omega
  exact ⟨hclosed, heven, hkidsA, hr0_deg⟩

lemma evenDegPath_odd_antimagic {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (q : ℕ) (hq : 2 ≤ q)
    (π : Fin (2 * q - 1) → V) (hπ_inj : Function.Injective π)
    (hπ_even : ∀ i, G.degree (π i) % 2 = 0)
    (hπ_all : ∀ x : V, G.degree x % 2 = 0 → ∃ i, π i = x)
    (hπ_adj : ∀ i j : Fin (2 * q - 1), G.Adj (π i) (π j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    IsAntimagicG G := by
  classical
  have hm_eq : G.edgeFinset.card + 1 = Fintype.card V := ht.card_edgeFinset
  set m := G.edgeFinset.card
  obtain ⟨v', hv'_inj, hv'_adj, hv'_mid, hv'_end0, hv'_end1⟩ :=
    extend_even_path ht hn (2 * q - 1) (by omega) π hπ_inj hπ_even hπ_all hπ_adj
  let v : Fin (2 * q + 1) → V := fun i => v' ⟨i.1, by omega⟩
  have hv_inj : Function.Injective v := fun i j h => by
    have := congrArg Fin.val (hv'_inj h); dsimp only at this; exact Fin.ext this
  have hv_adj : ∀ i : ℕ, (hi : i < 2 * q) → G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩) :=
    fun i hi => hv'_adj i (by omega)
  have hv_mid : ∀ i : ℕ, 0 < i → (hi : i < 2 * q) → G.degree (v ⟨i, by omega⟩) % 2 = 0 := by
    intro i hi0 hi
    have h1 := hv'_mid ⟨i - 1, by omega⟩
    have hfin : (⟨i - 1 + 1, by omega⟩ : Fin (2 * q - 1 + 2)) = ⟨i, by omega⟩ := Fin.ext (by (try dsimp only); omega)
    change G.degree (v' ⟨i, by omega⟩) % 2 = 0
    rw [← hfin, h1]; exact hπ_even _
  have hv_ends : G.degree (v ⟨0, by omega⟩) % 2 = 1 ∧ G.degree (v ⟨2 * q, by omega⟩) % 2 = 1 := by
    refine ⟨hv'_end0, ?_⟩
    have hfin : (⟨2 * q, by omega⟩ : Fin (2 * q - 1 + 2)) = ⟨2 * q - 1 + 1, by omega⟩ := Fin.ext (by (try dsimp only); omega)
    change G.degree (v' ⟨2 * q, by omega⟩) % 2 = 1; rw [hfin]; exact hv'_end1
  let A : Finset V := (Finset.univ : Finset (Fin (2 * q + 1))).image v
  let r0 : V := v ⟨0, by omega⟩
  have hr0 : r0 ∈ A := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hA_card : A.card = 2 * q + 1 := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  have h2q_le_m : 2 * q ≤ m := by
    have : A.card ≤ Fintype.card V := Finset.card_le_univ A; omega
  have hodd_out : ∀ x : V, x ∉ A → G.degree x % 2 = 1 := by
    intro x hxA
    by_contra h
    obtain ⟨j, rfl⟩ := hπ_all x (by omega)
    apply hxA
    refine Finset.mem_image.mpr ⟨⟨j.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
    exact hv'_mid j
  obtain ⟨p, hp⟩ := AMLTree.rooting ht r0
  obtain ⟨hclosed, heven, hkidsA, _⟩ :=
    path_subtree_props (by omega : 2 ≤ 2 * q) v hv_inj hv_adj hv_ends hv_mid hodd_out p hp
  have hB_card : (Finset.univ \ A).card = m - 2 * q := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA_card]; omega
  let lbl : ℕ → ℕ := fun i => if i % 2 = 1 then m + 1 - q + i / 2 else i / 2
  let idx : V → ℕ := fun x => if hx : x ∈ A then (Classical.choose (Finset.mem_image.mp hx)).1 else 0
  have hidx : ∀ i : Fin (2 * q + 1), idx (v i) = i.1 := by
    intro i
    have hmem : v i ∈ A := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [idx, dite_eq_left hmem]
    exact congrArg Fin.val (hv_inj (Classical.choose_spec (Finset.mem_image.mp hmem)).2)
  let L1 : V → ℕ := fun x => lbl (idx x)
  let scoreA : V → ℕ := fun x =>
    if idx x = 0 then m + 1 - q
    else if idx x = 2 * q then q
    else m + 1 - q + idx x
  refine even_forest_pair_labeling A r0 hr0 p hp hclosed heven
    (m + 1) (q + 1) (m - q) (by omega) (by omega) (by omega) (by omega) L1 ?_ ?_ scoreA ?_ ?_ ?_
  · intro x hx y hy hxy
    obtain ⟨hx0, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨hy0, hyA⟩ := Finset.mem_erase.mp hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyA
    have hi0 : 0 < i.1 := by
      by_contra h; exact hx0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
    have hj0 : 0 < j.1 := by
      by_contra h; exact hy0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
    simp only [L1, hidx, lbl] at hxy
    split_ifs at hxy <;> exact congrArg v (Fin.ext (by (try dsimp only); omega))
  · intro x hx
    obtain ⟨hx0, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    have hi0 : 0 < i.1 := by
      by_contra h; exact hx0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
    simp only [L1, hidx, lbl]
    split_ifs <;> omega
  · intro x hxA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    rw [hkidsA i]
    by_cases hi0 : i.1 = 0
    · have hvi : v i = r0 := congrArg v (Fin.ext hi0)
      have hlt : i.1 < 2 * q := by omega
      rw [ite_eq_left hvi, dite_eq_left hlt, Finset.sum_singleton]
      simp only [scoreA, L1, hidx, Fin.val_mk, ite_true, ite_false, hi0, zero_add, lbl]; omega
    · have hne : v i ≠ r0 := fun h => hi0 (congrArg Fin.val (hv_inj h))
      rw [ite_eq_right hne]
      by_cases hiL : i.1 < 2 * q
      · rw [dite_eq_left hiL, Finset.sum_singleton]
        simp only [scoreA, L1, hidx, Fin.val_mk, ite_true, ite_false, hi0, lbl]
        split_ifs <;> omega
      · rw [dite_eq_right hiL, Finset.sum_empty, add_zero]
        have hi_eq : i.1 = 2 * q := by omega
        simp only [scoreA, L1, hidx, Fin.val_mk, ite_true, ite_false, hi0, hi_eq, lbl]
        split_ifs <;> omega
  · intro x hxA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    simp only [scoreA, hidx, Fin.val_mk]
    split_ifs
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases hlt : i.1 < q
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have : (m + 1 - q + i.1) % (m + 1) = i.1 - q := by
          have h1 : m + 1 - q + i.1 = (m + 1) + (i.1 - q) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [this]; omega
  · intro x hxA y hyA hxy
    left
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyA
    have hij : i.1 ≠ j.1 := fun h => hxy (congrArg v (Fin.ext h))
    have hmod_val : ∀ k : Fin (2 * q + 1), scoreA (v k) % (m + 1) =
        if k.1 < q then m + 1 - q + k.1 else k.1 - q := by
      intro k
      simp only [scoreA, hidx, Fin.val_mk]
      split_ifs with h0 hL hlt
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · omega
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]
      · have h1 : m + 1 - q + k.1 = (m + 1) + (k.1 - q) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_val i, hmod_val j]
    split_ifs <;> omega

lemma evenDegPath_even_subcaseA {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.IsTree) (p0 : ℕ) (hp0 : 1 ≤ p0)
    (v : Fin (2 * p0 + 2) → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : ℕ, (hi : i < 2 * p0 + 1) → G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩))
    (hv_ends : G.degree (v ⟨0, by omega⟩) % 2 = 1 ∧ G.degree (v ⟨2 * p0 + 1, by omega⟩) % 2 = 1)
    (hv_mid : ∀ i : ℕ, 0 < i → (hi : i < 2 * p0 + 1) → G.degree (v ⟨i, by omega⟩) % 2 = 0)
    (hodd_out : ∀ x : V, x ∉ (Finset.univ : Finset (Fin (2 * p0 + 2))).image v → G.degree x % 2 = 1)
    (hcase : p0 = 1 ∨ G.degree (v ⟨0, by omega⟩) = 1) :
    IsAntimagicG G := by
  classical
  have hm_eq : G.edgeFinset.card + 1 = Fintype.card V := ht.card_edgeFinset
  set m := G.edgeFinset.card
  let A : Finset V := (Finset.univ : Finset (Fin (2 * p0 + 2))).image v
  let r0 : V := v ⟨0, by omega⟩
  have hr0 : r0 ∈ A := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hA_card : A.card = 2 * p0 + 2 := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  have h2p_le_m : 2 * p0 + 1 ≤ m := by
    have : A.card ≤ Fintype.card V := Finset.card_le_univ A; omega
  obtain ⟨p, hp⟩ := AMLTree.rooting ht r0
  obtain ⟨hclosed, heven, hkidsA, hr0_deg⟩ :=
    path_subtree_props (by omega : 2 ≤ 2 * p0 + 1) v hv_inj hv_adj hv_ends hv_mid hodd_out p hp
  have hB_card : (Finset.univ \ A).card = m - (2 * p0 + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA_card]; omega
  let lbl : ℕ → ℕ := fun i => if i % 2 = 1 then i / 2 + 1 else m - p0 + i / 2
  let idx : V → ℕ := fun x => if hx : x ∈ A then (Classical.choose (Finset.mem_image.mp hx)).1 else 0
  have hidx : ∀ i : Fin (2 * p0 + 2), idx (v i) = i.1 := by
    intro i
    have hmem : v i ∈ A := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [idx, dite_eq_left hmem]
    exact congrArg Fin.val (hv_inj (Classical.choose_spec (Finset.mem_image.mp hmem)).2)
  let L1 : V → ℕ := fun x => lbl (idx x)
  let scoreA : V → ℕ := fun x =>
    if idx x = 0 then 1
    else if idx x = 2 * p0 + 1 then p0 + 1
    else m - p0 + idx x + 1
  refine even_forest_pair_labeling A r0 hr0 p hp hclosed heven
    (m + 2) (p0 + 2) (m - p0) (by omega) (by omega) (by omega) (by omega) L1 ?_ ?_ scoreA ?_ ?_ ?_
  · intro x hx y hy hxy
    obtain ⟨hx0, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨hy0, hyA⟩ := Finset.mem_erase.mp hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyA
    have hi0 : 0 < i.1 := by by_contra h; exact hx0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
    have hj0 : 0 < j.1 := by by_contra h; exact hy0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
    simp only [L1, hidx, lbl] at hxy
    split_ifs at hxy <;> exact congrArg v (Fin.ext (by (try dsimp only); omega))
  · intro x hx
    obtain ⟨hx0, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    have hi0 : 0 < i.1 := by by_contra h; exact hx0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
    simp only [L1, hidx, lbl]
    split_ifs <;> omega
  · intro x hxA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    rw [hkidsA i]
    by_cases hi0 : i.1 = 0
    · have hvi : v i = r0 := congrArg v (Fin.ext hi0)
      rw [ite_eq_left hvi, dite_eq_left (by omega : i.1 < 2 * p0 + 1), Finset.sum_singleton]
      simp only [scoreA, L1, hidx, Fin.val_mk, ite_true, ite_false, hi0, zero_add, lbl]; try (split_ifs <;> omega)
    · have hne : v i ≠ r0 := fun h => hi0 (congrArg Fin.val (hv_inj h))
      rw [ite_eq_right hne]
      by_cases hiL : i.1 < 2 * p0 + 1
      · rw [dite_eq_left hiL, Finset.sum_singleton]
        simp only [scoreA, L1, hidx, Fin.val_mk, ite_true, ite_false, hi0, lbl]
        split_ifs <;> omega
      · rw [dite_eq_right hiL, Finset.sum_empty, add_zero]
        have hi_eq : i.1 = 2 * p0 + 1 := by omega
        have hL : L1 (v i) = p0 + 1 := by
          simp only [L1, hidx, hi_eq, lbl, ite_eq_left (by omega : (2 * p0 + 1) % 2 = 1)]; omega
        have hS : scoreA (v i) = p0 + 1 := by
          simp only [scoreA, hidx, hi_eq, ite_eq_right (by omega : 2 * p0 + 1 ≠ 0), ite_true]
        rw [hS, hL]
  · intro x hxA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    have hmod_val : scoreA (v i) % (m + 2) =
        if i.1 = 0 then 1
        else if i.1 = 2 * p0 + 1 then p0 + 1
        else if i.1 ≤ p0 then m - p0 + i.1 + 1
        else i.1 - p0 - 1 := by
      simp only [scoreA, hidx, Fin.val_mk]
      split_ifs with h0 hL hle
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · have h1 : m - p0 + i.1 + 1 = (m + 2) + (i.1 - p0 - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_val]; split_ifs <;> omega
  · intro x hxA y hyA hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyA
    have hij : i.1 ≠ j.1 := fun h => hxy (congrArg v (Fin.ext h))
    have hmod_val : ∀ k : Fin (2 * p0 + 2), scoreA (v k) % (m + 2) =
        if k.1 = 0 then 1
        else if k.1 = 2 * p0 + 1 then p0 + 1
        else if k.1 ≤ p0 then m - p0 + k.1 + 1
        else k.1 - p0 - 1 := by
      intro k; simp only [scoreA, hidx, Fin.val_mk]
      split_ifs with h0 hL hle
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · have h1 : m - p0 + k.1 + 1 = (m + 2) + (k.1 - p0 - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    by_cases htie1 : i.1 = 0 ∧ j.1 = p0 + 2 ∧ 2 ≤ p0
    · rcases htie1 with ⟨hi0', hj', hp2⟩; right; left
      have hdeg0 : G.degree r0 = 1 := by dsimp only [r0]; rcases hcase with rfl | h <;> omega
      have hvi : v i = r0 := congrArg v (Fin.ext hi0')
      have hr0_deg' : ((Finset.univ \ A).filter fun y => p y = r0).card + 1 = G.degree r0 := hr0_deg
      refine ⟨by rw [hvi]; omega, ?_⟩
      have hSi : scoreA (v i) = 1 := by simp only [scoreA, hidx, hi0', ite_true]
      have hSj : scoreA (v j) = m - p0 + (p0 + 2) + 1 := by
        simp only [scoreA, hidx, hj', ite_eq_right (by omega : p0 + 2 ≠ 0),
          ite_eq_right (by omega : p0 + 2 ≠ 2 * p0 + 1)]
      rw [hSi, hSj]; omega
    · by_cases htie2 : j.1 = 0 ∧ i.1 = p0 + 2 ∧ 2 ≤ p0
      · rcases htie2 with ⟨hj0', hi', hp2⟩; right; right
        have hdeg0 : G.degree r0 = 1 := by dsimp only [r0]; rcases hcase with rfl | h <;> omega
        have hvj : v j = r0 := congrArg v (Fin.ext hj0')
        have hr0_deg' : ((Finset.univ \ A).filter fun y => p y = r0).card + 1 = G.degree r0 := hr0_deg
        refine ⟨by rw [hvj]; omega, ?_⟩
        have hSj : scoreA (v j) = 1 := by simp only [scoreA, hidx, hj0', ite_true]
        have hSi : scoreA (v i) = m - p0 + (p0 + 2) + 1 := by
          simp only [scoreA, hidx, hi', ite_eq_right (by omega : p0 + 2 ≠ 0),
            ite_eq_right (by omega : p0 + 2 ≠ 2 * p0 + 1)]
        rw [hSj, hSi]; omega
      · left
        rw [hmod_val i, hmod_val j]
        split_ifs <;> omega


private lemma subcaseB_mod_inj (m p0 i j : ℕ) (hp0 : 3 ≤ p0) (hp0_odd : p0 % 2 = 1)
    (hm : 2 * p0 + 1 ≤ m) (hi : i < 2 * p0 + 2) (hj : j < 2 * p0 + 2) (hij : i ≠ j) :
    (if i = 0 then m - p0 + 1
     else if i = p0 - 1 then p0
     else if i = p0 then m + 1
     else if i = 2 * p0 + 1 then p0 + 1
     else if i ≤ p0 - 2 then m - p0 + i + 1
     else i - p0 - 1) ≠
    (if j = 0 then m - p0 + 1
     else if j = p0 - 1 then p0
     else if j = p0 then m + 1
     else if j = 2 * p0 + 1 then p0 + 1
     else if j ≤ p0 - 2 then m - p0 + j + 1
     else j - p0 - 1) := by
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
private lemma subcaseC_mod_inj_PP (m p0 ell i j : ℕ) (hp0 : 2 ≤ p0) (hp0_even : p0 % 2 = 0)
    (hell : 1 ≤ ell) (hm : 2 * p0 + 2 * ell + 1 ≤ m)
    (hi : i < 2 * p0 + 2) (hj : j < 2 * p0 + 2) (hij : i ≠ j) :
    (if i = 0 then (if p0 = 2 then 1 else m - p0 + 1)
     else if i = p0 - 2 then p0 - 1
     else if i = p0 - 1 then m
     else if i = p0 then m + 1
     else if i = 2 * p0 then p0 + ell - 1
     else if i = 2 * p0 + 1 then p0 + ell
     else if i ≤ p0 - 3 then m - p0 + i + 1
     else i - p0 - 1) ≠
    (if j = 0 then (if p0 = 2 then 1 else m - p0 + 1)
     else if j = p0 - 2 then p0 - 1
     else if j = p0 - 1 then m
     else if j = p0 then m + 1
     else if j = 2 * p0 then p0 + ell - 1
     else if j = 2 * p0 + 1 then p0 + ell
     else if j ≤ p0 - 3 then m - p0 + j + 1
     else j - p0 - 1) := by
  split_ifs <;> omega

private lemma subcaseC_mod_inj_PX (m p0 ell i t : ℕ) (hp0 : 2 ≤ p0) (hp0_even : p0 % 2 = 0)
    (hell : 1 ≤ ell) (hm : 2 * p0 + 2 * ell + 1 ≤ m)
    (hi : i < 2 * p0 + 2) (ht : t < ell) (hntie : ¬ (i = 2 * p0 + 1 ∧ t + 1 = ell)) :
    (if i = 0 then (if p0 = 2 then 1 else m - p0 + 1)
     else if i = p0 - 2 then p0 - 1
     else if i = p0 - 1 then m
     else if i = p0 then m + 1
     else if i = 2 * p0 then p0 + ell - 1
     else if i = 2 * p0 + 1 then p0 + ell
     else if i ≤ p0 - 3 then m - p0 + i + 1
     else i - p0 - 1) ≠
    (if t + 1 = ell then p0 + ell else p0 + t) := by
  split_ifs <;> omega

private lemma subcaseC_mod_inj_PY (m p0 ell i t : ℕ) (hp0 : 2 ≤ p0) (hp0_even : p0 % 2 = 0)
    (hell : 1 ≤ ell) (hm : 2 * p0 + 2 * ell + 1 ≤ m)
    (hi : i < 2 * p0 + 2) (ht : t < ell) :
    (if i = 0 then (if p0 = 2 then 1 else m - p0 + 1)
     else if i = p0 - 2 then p0 - 1
     else if i = p0 - 1 then m
     else if i = p0 then m + 1
     else if i = 2 * p0 then p0 + ell - 1
     else if i = 2 * p0 + 1 then p0 + ell
     else if i ≤ p0 - 3 then m - p0 + i + 1
     else i - p0 - 1) ≠ m - p0 - t := by
  split_ifs <;> omega

private lemma subcaseC_scoreP_eq (m p0 ell i : ℕ) (hp0 : 2 ≤ p0) (hp0_even : p0 % 2 = 0)
    (hell : 1 ≤ ell) (hm : 2 * p0 + 2 * ell + 1 ≤ m) (hi0 : i ≠ 0) (hiL : i < 2 * p0 + 1) :
    (if i = 0 then (if p0 = 2 then 1 else m - p0 + 1)
     else if i = p0 - 2 then p0 - 1
     else if i = p0 - 1 then m
     else if i = p0 then m + 1
     else if i = 2 * p0 then m + p0 + ell + 1
     else if i = 2 * p0 + 1 then m + p0 + ell + 2
     else m - p0 + i + 1) =
    (if i = 2 * p0 + 1 then p0 + ell + 1
     else if i ≤ p0 - 2 then (if i % 2 = 1 then m - p0 + i / 2 + 1 else i / 2)
     else (if i % 2 = 1 then i / 2 + 1 else m - p0 + i / 2)) +
    (if i + 1 = 2 * p0 + 1 then p0 + ell + 1
     else if i + 1 ≤ p0 - 2 then (if (i + 1) % 2 = 1 then m - p0 + (i + 1) / 2 + 1 else (i + 1) / 2)
     else (if (i + 1) % 2 = 1 then (i + 1) / 2 + 1 else m - p0 + (i + 1) / 2)) := by
  split_ifs <;> omega

lemma evenDegPath_even_subcaseB {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.IsTree) (p0 : ℕ) (hp0 : 3 ≤ p0) (hp0_odd : p0 % 2 = 1)
    (v : Fin (2 * p0 + 2) → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : ℕ, (hi : i < 2 * p0 + 1) → G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩))
    (hv_ends : G.degree (v ⟨0, by omega⟩) % 2 = 1 ∧ G.degree (v ⟨2 * p0 + 1, by omega⟩) % 2 = 1)
    (hv_mid : ∀ i : ℕ, 0 < i → (hi : i < 2 * p0 + 1) → G.degree (v ⟨i, by omega⟩) % 2 = 0)
    (hodd_out : ∀ x : V, x ∉ (Finset.univ : Finset (Fin (2 * p0 + 2))).image v → G.degree x % 2 = 1) :
    IsAntimagicG G := by
  classical
  have hm_eq : G.edgeFinset.card + 1 = Fintype.card V := ht.card_edgeFinset
  set m := G.edgeFinset.card
  let A : Finset V := (Finset.univ : Finset (Fin (2 * p0 + 2))).image v
  let r0 : V := v ⟨0, by omega⟩
  have hr0 : r0 ∈ A := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hA_card : A.card = 2 * p0 + 2 := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  have h2p_le_m : 2 * p0 + 1 ≤ m := by
    have : A.card ≤ Fintype.card V := Finset.card_le_univ A; omega
  obtain ⟨p, hp⟩ := AMLTree.rooting ht r0
  obtain ⟨hclosed, heven, hkidsA, _⟩ :=
    path_subtree_props (by omega : 2 ≤ 2 * p0 + 1) v hv_inj hv_adj hv_ends hv_mid hodd_out p hp
  have hB_card : (Finset.univ \ A).card = m - (2 * p0 + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA_card]; omega
  let lbl : ℕ → ℕ := fun i =>
    if i ≤ p0 - 1 then
      if i % 2 = 1 then m - p0 + i / 2 + 1 else i / 2
    else
      if i % 2 = 1 then i / 2 + 1 else m - p0 + i / 2
  let idx : V → ℕ := fun x => if hx : x ∈ A then (Classical.choose (Finset.mem_image.mp hx)).1 else 0
  have hidx : ∀ i : Fin (2 * p0 + 2), idx (v i) = i.1 := by
    intro i
    have hmem : v i ∈ A := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [idx, dite_eq_left hmem]
    exact congrArg Fin.val (hv_inj (Classical.choose_spec (Finset.mem_image.mp hmem)).2)
  let L1 : V → ℕ := fun x => lbl (idx x)
  let scoreA : V → ℕ := fun x =>
    if idx x = 0 then m - p0 + 1
    else if idx x = p0 - 1 then p0
    else if idx x = p0 then m + 1
    else if idx x = 2 * p0 + 1 then p0 + 1
    else m - p0 + idx x + 1
  refine even_forest_pair_labeling A r0 hr0 p hp hclosed heven
    (m + 2) (p0 + 2) (m - p0) (by omega) (by omega) (by omega) (by omega) L1 ?_ ?_ scoreA ?_ ?_ ?_
  · intro x hx y hy hxy
    obtain ⟨hx0, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨hy0, hyA⟩ := Finset.mem_erase.mp hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyA
    have hi0 : 0 < i.1 := by by_contra h; exact hx0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
    have hj0 : 0 < j.1 := by by_contra h; exact hy0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
    simp only [L1, hidx, lbl] at hxy
    split_ifs at hxy <;> exact congrArg v (Fin.ext (by (try dsimp only); omega))
  · intro x hx
    obtain ⟨hx0, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    have hi0 : 0 < i.1 := by by_contra h; exact hx0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
    simp only [L1, hidx, lbl]
    split_ifs <;> omega
  · intro x hxA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    rw [hkidsA i]
    by_cases hi0 : i.1 = 0
    · have hvi : v i = r0 := congrArg v (Fin.ext hi0)
      rw [ite_eq_left hvi, dite_eq_left (by omega : i.1 < 2 * p0 + 1), Finset.sum_singleton]
      simp only [scoreA, L1, hidx, Fin.val_mk, ite_true, ite_false, hi0, zero_add, lbl]; try (split_ifs <;> omega)
    · have hne : v i ≠ r0 := fun h => hi0 (congrArg Fin.val (hv_inj h))
      rw [ite_eq_right hne]
      by_cases hiL : i.1 < 2 * p0 + 1
      · rw [dite_eq_left hiL, Finset.sum_singleton]
        simp only [scoreA, L1, hidx, Fin.val_mk, ite_true, ite_false, hi0, lbl]
        split_ifs <;> omega
      · rw [dite_eq_right hiL, Finset.sum_empty, add_zero]
        have hi_eq : i.1 = 2 * p0 + 1 := by omega
        have hL : L1 (v i) = p0 + 1 := by
          simp only [L1, hidx, hi_eq, lbl, ite_eq_right (by omega : ¬ 2 * p0 + 1 ≤ p0 - 1),
            ite_eq_left (by omega : (2 * p0 + 1) % 2 = 1)]; omega
        have hS : scoreA (v i) = p0 + 1 := by
          simp only [scoreA, hidx, hi_eq, ite_eq_right (by omega : 2 * p0 + 1 ≠ 0),
            ite_eq_right (by omega : 2 * p0 + 1 ≠ p0 - 1), ite_eq_right (by omega : 2 * p0 + 1 ≠ p0),
            ite_true]
        rw [hS, hL]
  · intro x hxA
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    have hmod_val : scoreA (v i) % (m + 2) =
        if i.1 = 0 then m - p0 + 1
        else if i.1 = p0 - 1 then p0
        else if i.1 = p0 then m + 1
        else if i.1 = 2 * p0 + 1 then p0 + 1
        else if i.1 ≤ p0 - 2 then m - p0 + i.1 + 1
        else i.1 - p0 - 1 := by
      simp only [scoreA, hidx, Fin.val_mk]
      split_ifs with h0 h1 h2 h3 h4
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · have heq : m - p0 + i.1 + 1 = (m + 2) + (i.1 - p0 - 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_val]; split_ifs <;> omega
  · intro x hxA y hyA hxy
    left
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyA
    have hij : i.1 ≠ j.1 := fun h => hxy (congrArg v (Fin.ext h))
    have hmod_val : ∀ k : Fin (2 * p0 + 2), scoreA (v k) % (m + 2) =
        if k.1 = 0 then m - p0 + 1
        else if k.1 = p0 - 1 then p0
        else if k.1 = p0 then m + 1
        else if k.1 = 2 * p0 + 1 then p0 + 1
        else if k.1 ≤ p0 - 2 then m - p0 + k.1 + 1
        else k.1 - p0 - 1 := by
      intro k; simp only [scoreA, hidx, Fin.val_mk]
      split_ifs with h0 h1 h2 h3 h4
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
      · have heq : m - p0 + k.1 + 1 = (m + 2) + (k.1 - p0 - 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_val i, hmod_val j]
    exact subcaseB_mod_inj m p0 i.1 j.1 hp0 hp0_odd h2p_le_m i.2 j.2 hij

set_option maxHeartbeats 400000 in
lemma evenDegPath_even_subcaseC {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.IsTree) (p0 : ℕ) (hp0 : 2 ≤ p0) (hp0_even : p0 % 2 = 0)
    (v : Fin (2 * p0 + 2) → V) (hv_inj : Function.Injective v)
    (hv_adj : ∀ i : ℕ, (hi : i < 2 * p0 + 1) → G.Adj (v ⟨i, by omega⟩) (v ⟨i + 1, by omega⟩))
    (hv_ends : G.degree (v ⟨0, by omega⟩) % 2 = 1 ∧ G.degree (v ⟨2 * p0 + 1, by omega⟩) % 2 = 1)
    (hv_mid : ∀ i : ℕ, 0 < i → (hi : i < 2 * p0 + 1) → G.degree (v ⟨i, by omega⟩) % 2 = 0)
    (hodd_out : ∀ x : V, x ∉ (Finset.univ : Finset (Fin (2 * p0 + 2))).image v → G.degree x % 2 = 1)
    (hdeg_end : 3 ≤ G.degree (v ⟨2 * p0 + 1, by omega⟩)) :
    IsAntimagicG G := by
  classical
  have hm_eq : G.edgeFinset.card + 1 = Fintype.card V := ht.card_edgeFinset
  set m := G.edgeFinset.card
  let Pset : Finset V := (Finset.univ : Finset (Fin (2 * p0 + 2))).image v
  let r0 : V := v ⟨0, by omega⟩
  obtain ⟨p, hp⟩ := AMLTree.rooting ht r0
  have hp_v := root_parent_along_path v hv_inj hv_adj p hp
  -- First show v (2p0+1) has a child outside Pset
  have hv_end_child : ∃ z : V, G.Adj (v ⟨2 * p0 + 1, by omega⟩) z ∧ p z = v ⟨2 * p0 + 1, by omega⟩ := by
    have hcard : 1 ≤ ((G.neighborFinset (v ⟨2 * p0 + 1, by omega⟩)).erase (v ⟨2 * p0, by omega⟩)).card := by
      have hmem : v ⟨2 * p0, by omega⟩ ∈ G.neighborFinset (v ⟨2 * p0 + 1, by omega⟩) :=
        (G.mem_neighborFinset _ _).mpr (hv_adj (2 * p0) (by omega)).symm
      rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (by assumption))
    obtain ⟨hzne, hzadj'⟩ := Finset.mem_erase.mp hz
    have hzadj : G.Adj (v ⟨2 * p0 + 1, by omega⟩) z := (G.mem_neighborFinset _ _).mp hzadj'
    have hpz : p z = v ⟨2 * p0 + 1, by omega⟩ :=
      hp.back _ _ hzadj (by rw [hp_v (2 * p0) (by omega)]; exact hzne.symm)
    exact ⟨z, hzadj, hpz⟩
  -- Take a maximal downward path x_0 = v(2p0+1), x_1, ..., x_ell with p(x_{t+1}) = x_t
  let goodLen : Finset (Fin (Fintype.card V + 1)) :=
    Finset.univ.filter fun l =>
      1 ≤ l.1 ∧ ∃ x : Fin (l.1 + 1) → V,
        x ⟨0, Nat.succ_pos _⟩ = v ⟨2 * p0 + 1, by omega⟩ ∧
        Function.Injective x ∧
        (∀ t : ℕ, (ht' : t < l.1) → G.Adj (x ⟨t, by omega⟩) (x ⟨t + 1, by omega⟩) ∧
          p (x ⟨t + 1, by omega⟩) = x ⟨t, by omega⟩)
  have hgood_ne : goodLen.Nonempty := by
    obtain ⟨z, hzadj, hpz⟩ := hv_end_child
    have h1lt : 1 < Fintype.card V + 1 := by
      have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨z⟩; omega
    refine ⟨⟨1, h1lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩⟩
    let x : Fin 2 → V := fun t => if t.1 = 0 then v ⟨2 * p0 + 1, by omega⟩ else z
    refine ⟨x, by simp [x], ?_, ?_⟩
    · intro a b hab
      have ha2 := a.2; have hb2 := b.2; dsimp only at ha2 hb2
      apply Fin.ext
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · omega
      · simp only [x, ite_eq_left ha, ite_eq_right hb] at hab; exact (hzadj.ne hab).elim
      · simp only [x, ite_eq_right ha, ite_eq_left hb] at hab; exact (hzadj.ne hab.symm).elim
      · omega
    · intro t ht'
      dsimp only at ht'
      have ht0 : t = 0 := by omega
      subst ht0; simp [x, hzadj, hpz]
  obtain ⟨lmax, hlmax, hmax⟩ := Finset.exists_max_image goodLen (fun l => l.1) hgood_ne
  set ell := lmax.1
  obtain ⟨hl1, x, hx0, hx_inj, hx_step⟩ := (Finset.mem_filter.mp hlmax).2
  -- Show x_t (t ≥ 1) is NOT in Pset
  have hx_not_P : ∀ t : ℕ, 0 < t → (ht' : t ≤ ell) → x ⟨t, by omega⟩ ∉ Pset := by
    intro t
    induction t with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hk hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hpk : p (x ⟨k + 1, by omega⟩) = x ⟨k, by omega⟩ := (hx_step k (by omega)).2
      by_cases hj0 : j.1 = 0
      · have hx_r0 : x ⟨k + 1, by omega⟩ = r0 := hj.symm.trans (congrArg v (Fin.ext hj0))
        have hadj_r0 : G.Adj (x ⟨k, by omega⟩) r0 := hx_r0 ▸ (hx_step k (by omega)).1
        have hp_xk : p (x ⟨k, by omega⟩) = r0 := hp.near _ hadj_r0
        by_cases hk0 : k = 0
        · subst hk0
          have hx0' : x ⟨0, by omega⟩ = v ⟨2 * p0 + 1, by omega⟩ := hx0
          rw [hx0', hp_v (2 * p0) (by omega)] at hp_xk
          have := congrArg Fin.val (hv_inj hp_xk); dsimp only at this; omega
        · have hpk' : p (x ⟨k, by omega⟩) = x ⟨k - 1, by omega⟩ := by
            have h := (hx_step (k - 1) (by omega)).2
            have hfin : (⟨k - 1 + 1, by omega⟩ : Fin (ell + 1)) = ⟨k, by omega⟩ := Fin.ext (by (try dsimp only); omega)
            rwa [hfin] at h
          rw [hpk'] at hp_xk
          have h1 : x ⟨k + 1, by omega⟩ = x ⟨k - 1, by omega⟩ := hx_r0.trans hp_xk.symm
          have := congrArg Fin.val (hx_inj h1); dsimp only at this; omega
      · have hpj : p (v j) = v ⟨j.1 - 1, by omega⟩ := by
          have h := hp_v (j.1 - 1) (by omega)
          have hfin : (⟨j.1 - 1 + 1, by omega⟩ : Fin (2 * p0 + 2)) = j := Fin.ext (by (try dsimp only); omega)
          rwa [hfin] at h
        rw [← hj, hpj] at hpk
        by_cases hk0 : k = 0
        · subst hk0
          rw [hx0] at hpk
          have := congrArg Fin.val (hv_inj hpk); dsimp only at this; omega
        · exact ih (by omega) (by omega) (Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, hpk⟩)
  -- Show x_ell has degree 1 (no child!)
  have hx_leaf : G.degree (x ⟨ell, by omega⟩) = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset (x ⟨ell, by omega⟩) = {x ⟨ell - 1, by omega⟩} := by
      ext z; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hadj
        by_contra hne
        have hp_last : p (x ⟨ell, by omega⟩) = x ⟨ell - 1, by omega⟩ := by
          have h := (hx_step (ell - 1) (by omega)).2
          have hfin : (⟨ell - 1 + 1, by omega⟩ : Fin (ell + 1)) = ⟨ell, by omega⟩ := Fin.ext (by (try dsimp only); omega)
          rwa [hfin] at h
        have hpz : p z = x ⟨ell, by omega⟩ := hp.back _ _ hadj (by rw [hp_last]; exact Ne.symm hne)
        have hz_not_x : ∀ t : Fin (ell + 1), x t ≠ z := by
          intro t htz
          by_cases ht0 : t.1 = 0
          · have : z = v ⟨2 * p0 + 1, by omega⟩ := htz.symm.trans (by
              have hfin : t = ⟨0, by omega⟩ := Fin.ext ht0; rw [hfin]; exact hx0)
            rw [this, hp_v (2 * p0) (by omega)] at hpz
            exact hx_not_P ell (by omega) le_rfl (Finset.mem_image.mpr ⟨⟨2 * p0, by omega⟩, Finset.mem_univ _, hpz⟩)
          · have hpt : p (x t) = x ⟨t.1 - 1, by omega⟩ := by
              have h := (hx_step (t.1 - 1) (by omega)).2
              have hfin : (⟨t.1 - 1 + 1, by omega⟩ : Fin (ell + 1)) = t := Fin.ext (by (try dsimp only); omega)
              rwa [hfin] at h
            rw [htz, hpz] at hpt
            have := congrArg Fin.val (hx_inj hpt); dsimp only at this; omega
        -- Extend x by z to length ell + 1
        let x' : Fin (ell + 2) → V := fun t => if ht' : t.1 ≤ ell then x ⟨t.1, by omega⟩ else z
        have hx'_inj : Function.Injective x' := by
          intro a b hab
          apply Fin.ext
          by_cases ha : a.1 ≤ ell <;> by_cases hb : b.1 ≤ ell
          · simp only [x', dite_eq_left ha, dite_eq_left hb] at hab
            have := congrArg Fin.val (hx_inj hab); dsimp only at this; omega
          · simp only [x', dite_eq_left ha, dite_eq_right hb] at hab
            exact (hz_not_x ⟨a.1, by omega⟩ hab).elim
          · simp only [x', dite_eq_right ha, dite_eq_left hb] at hab
            exact (hz_not_x ⟨b.1, by omega⟩ hab.symm).elim
          · omega
        have hlen_lt : ell + 1 < Fintype.card V + 1 := by
          have hcard := Fintype.card_le_of_injective x' hx'_inj
          rw [Fintype.card_fin] at hcard; omega
        have hmem' : (⟨ell + 1, hlen_lt⟩ : Fin (Fintype.card V + 1)) ∈ goodLen := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, x', ?_, hx'_inj, ?_⟩
          · simp only [x', dite_eq_left (Nat.zero_le ell)]; exact hx0
          · intro t ht'
            dsimp only at ht'
            by_cases htl : t < ell
            · simp only [x', dite_eq_left (by omega : t ≤ ell), dite_eq_left (by omega : t + 1 ≤ ell)]
              exact hx_step t htl
            · have hteq : t = ell := by omega
              subst hteq
              simp only [x', dite_eq_left (le_refl ell), dite_eq_right (by omega : ¬ ell + 1 ≤ ell)]
              exact ⟨hadj, hpz⟩
        have hle := hmax ⟨ell + 1, hlen_lt⟩ hmem'
        dsimp only at hle; omega
      · rintro rfl
        have h := (hx_step (ell - 1) (by omega)).1
        have hfin : (⟨ell - 1 + 1, by omega⟩ : Fin (ell + 1)) = ⟨ell, by omega⟩ := Fin.ext (by (try dsimp only); omega)
        rw [hfin] at h; exact h.symm
    rw [hsub, Finset.card_singleton]
  -- For each t : Fin ell, pick a child y t of x t distinct from x (t + 1)
  have hy_ex : ∀ t : Fin ell, ∃ w : V, G.Adj (x ⟨t.1, by omega⟩) w ∧
      p w = x ⟨t.1, by omega⟩ ∧ w ≠ x ⟨t.1 + 1, by omega⟩ := by
    intro t
    have hdeg3 : 3 ≤ G.degree (x ⟨t.1, by omega⟩) := by
      by_cases ht0 : t.1 = 0
      · have hfin : (⟨t.1, by omega⟩ : Fin (ell + 1)) = ⟨0, by omega⟩ := Fin.ext ht0
        rw [hfin, hx0]; exact hdeg_end
      · have hodd : G.degree (x ⟨t.1, by omega⟩) % 2 = 1 :=
          hodd_out _ (hx_not_P t.1 (by omega) (by omega))
        have h1 : x ⟨t.1 - 1, by omega⟩ ∈ G.neighborFinset (x ⟨t.1, by omega⟩) := by
          have h := (hx_step (t.1 - 1) (by omega)).1
          have hfin : (⟨t.1 - 1 + 1, by omega⟩ : Fin (ell + 1)) = ⟨t.1, by omega⟩ := Fin.ext (by (try dsimp only); omega)
          rw [hfin] at h; exact (G.mem_neighborFinset _ _).mpr h.symm
        have h2 : x ⟨t.1 + 1, by omega⟩ ∈ G.neighborFinset (x ⟨t.1, by omega⟩) :=
          (G.mem_neighborFinset _ _).mpr (hx_step t.1 t.2).1
        have hne12 : x ⟨t.1 - 1, by omega⟩ ≠ x ⟨t.1 + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val (hx_inj h); dsimp only at this; omega
        have hge2 : 2 ≤ G.degree (x ⟨t.1, by omega⟩) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          calc 2 = ({x ⟨t.1 - 1, by omega⟩, x ⟨t.1 + 1, by omega⟩} : Finset V).card :=
                (Finset.card_pair hne12).symm
            _ ≤ (G.neighborFinset (x ⟨t.1, by omega⟩)).card :=
                Finset.card_le_card (by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption)
        omega
    let par_t : V := p (x ⟨t.1, by omega⟩)
    let rem : Finset V := ((G.neighborFinset (x ⟨t.1, by omega⟩)).erase par_t).erase (x ⟨t.1 + 1, by omega⟩)
    have hrem : 0 < rem.card := by
      have h1 : (G.neighborFinset (x ⟨t.1, by omega⟩)).card - 1 ≤
          ((G.neighborFinset (x ⟨t.1, by omega⟩)).erase par_t).card := by
        by_cases hm : par_t ∈ G.neighborFinset (x ⟨t.1, by omega⟩)
        · rw [Finset.card_erase_of_mem hm]
        · rw [Finset.erase_eq_of_notMem hm]; omega
      have h2 : ((G.neighborFinset (x ⟨t.1, by omega⟩)).erase par_t).card - 1 ≤ rem.card := by
        dsimp only [rem]
        by_cases hm : x ⟨t.1 + 1, by omega⟩ ∈ (G.neighborFinset (x ⟨t.1, by omega⟩)).erase par_t
        · rw [Finset.card_erase_of_mem hm]
        · rw [Finset.erase_eq_of_notMem hm]; omega
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hrem
    obtain ⟨hw_ne1, hw'⟩ := Finset.mem_erase.mp hw
    obtain ⟨hw_ne_par, hw_nbr⟩ := Finset.mem_erase.mp hw'
    have hadj : G.Adj (x ⟨t.1, by omega⟩) w := (G.mem_neighborFinset _ _).mp hw_nbr
    exact ⟨w, hadj, hp.back _ _ hadj (Ne.symm hw_ne_par), hw_ne1⟩
  choose y hy_adj hy_par hy_ne using hy_ex
  -- Prove y is injective and disjoint from Pset and x
  have hy_inj : Function.Injective y := by
    intro a b hab
    have h1 : x ⟨a.1, by omega⟩ = x ⟨b.1, by omega⟩ := (hy_par a).symm.trans (hab ▸ hy_par b)
    exact Fin.ext (by have := congrArg Fin.val (hx_inj h1); dsimp only at this; omega)
  have hy_not_P : ∀ t : Fin ell, y t ∉ Pset := by
    intro t hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    by_cases hj0 : j.1 = 0
    · have hy_r0 : y t = r0 := hj.symm.trans (congrArg v (Fin.ext hj0))
      have hp_xt : p (x ⟨t.1, by omega⟩) = r0 := hp.near _ (hy_r0 ▸ hy_adj t)
      by_cases ht0 : t.1 = 0
      · have hfin : (⟨t.1, by omega⟩ : Fin (ell + 1)) = ⟨0, by omega⟩ := Fin.ext ht0
        rw [hfin, hx0, hp_v (2 * p0) (by omega)] at hp_xt
        have := congrArg Fin.val (hv_inj hp_xt); dsimp only at this; omega
      · have hpt : p (x ⟨t.1, by omega⟩) = x ⟨t.1 - 1, by omega⟩ := by
          have h := (hx_step (t.1 - 1) (by omega)).2
          have hfin : (⟨t.1 - 1 + 1, by omega⟩ : Fin (ell + 1)) = ⟨t.1, by omega⟩ := Fin.ext (by (try dsimp only); omega)
          rwa [hfin] at h
        rw [hpt] at hp_xt
        have : x ⟨t.1 - 1, by omega⟩ ∈ Pset :=
          hp_xt ▸ Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
        by_cases ht1 : t.1 = 1
        · have hfin : (⟨t.1 - 1, by omega⟩ : Fin (ell + 1)) = ⟨0, by omega⟩ := Fin.ext (by (try dsimp only); omega)
          rw [hfin, hx0] at hp_xt
          have := congrArg Fin.val (hv_inj hp_xt); dsimp only at this; omega
        · exact hx_not_P (t.1 - 1) (by omega) (by omega) this
    · have hpj : p (v j) = v ⟨j.1 - 1, by omega⟩ := by
        have h := hp_v (j.1 - 1) (by omega)
        have hfin : (⟨j.1 - 1 + 1, by omega⟩ : Fin (2 * p0 + 2)) = j := Fin.ext (by (try dsimp only); omega)
        rwa [hfin] at h
      have hEq : v ⟨j.1 - 1, by omega⟩ = x ⟨t.1, by omega⟩ := hpj.symm.trans (hj ▸ hy_par t)
      by_cases ht0 : t.1 = 0
      · have hfin : (⟨t.1, by omega⟩ : Fin (ell + 1)) = ⟨0, by omega⟩ := Fin.ext ht0
        rw [hfin, hx0] at hEq
        have := congrArg Fin.val (hv_inj hEq); dsimp only at this; omega
      · exact hx_not_P t.1 (by omega) (by omega)
          (Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, hEq⟩)
  have hy_not_x : ∀ (t : Fin ell) (s : Fin (ell + 1)), y t ≠ x s := by
    intro t s hEq
    by_cases hs0 : s.1 = 0
    · have : x s = v ⟨2 * p0 + 1, by omega⟩ := (congrArg x (Fin.ext hs0)).trans hx0
      exact hy_not_P t (hEq ▸ this ▸ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
    · have hps : p (x s) = x ⟨s.1 - 1, by omega⟩ := by
        have h := (hx_step (s.1 - 1) (by omega)).2
        have hfin : (⟨s.1 - 1 + 1, by omega⟩ : Fin (ell + 1)) = s := Fin.ext (by (try dsimp only); omega)
        rwa [hfin] at h
      have h1 : x ⟨t.1, by omega⟩ = x ⟨s.1 - 1, by omega⟩ := (hy_par t).symm.trans (hEq ▸ hps)
      have h2 := congrArg Fin.val (hx_inj h1); dsimp only at h2
      have hs_eq : s = ⟨t.1 + 1, by omega⟩ := Fin.ext (by (try dsimp only); omega)
      exact hy_ne t (hEq.trans (congrArg x hs_eq))
  -- Build A = Pset ∪ Xset ∪ Yset
  let Xset : Finset V := (Finset.univ : Finset (Fin ell)).image fun t => x ⟨t.1 + 1, by omega⟩
  let Yset : Finset V := (Finset.univ : Finset (Fin ell)).image y
  let A : Finset V := Pset ∪ Xset ∪ Yset
  have hPX_disj : Disjoint Pset Xset := by
    rw [Finset.disjoint_right]; intro u hu
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    exact hx_not_P (t.1 + 1) (by omega) (by omega)
  have hPY_disj : Disjoint Pset Yset := by
    rw [Finset.disjoint_right]; intro u hu
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    exact hy_not_P t
  have hXY_disj : Disjoint Xset Yset := by
    rw [Finset.disjoint_right]; intro u hu
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    intro hX; obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hX
    exact hy_not_x t ⟨s.1 + 1, by omega⟩ hs.symm
  have hA_card : A.card = 2 * p0 + 2 + 2 * ell := by
    have h1 : Disjoint (Pset ∪ Xset) Yset := Finset.disjoint_union_left.mpr ⟨hPY_disj, hXY_disj⟩
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hPX_disj]
    have cP : Pset.card = 2 * p0 + 2 := by
      rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
    have cX : Xset.card = ell := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
        have := congrArg Fin.val (hx_inj h); dsimp only at this; omega)),
        Finset.card_univ, Fintype.card_fin]
    have cY : Yset.card = ell := by
      rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
    omega
  have h2pl_le_m : 2 * p0 + 2 * ell + 1 ≤ m := by
    have : A.card ≤ Fintype.card V := Finset.card_le_univ A; omega
  have hr0 : r0 ∈ A :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩))
  have hB_card : (Finset.univ \ A).card = m - (2 * p0 + 2 * ell + 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA_card]; omega
  -- Helper mem lemmas
  have hv_in_A : ∀ i : Fin (2 * p0 + 2), v i ∈ A := fun i =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hx_in_A : ∀ t : Fin (ell + 1), x t ∈ A := fun t => by
    by_cases ht0 : t.1 = 0
    · rw [show t = ⟨0, by omega⟩ from Fin.ext ht0, hx0]; exact hv_in_A ⟨2 * p0 + 1, by omega⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨t.1 - 1, by omega⟩, Finset.mem_univ _, congrArg x (Fin.ext (by (try dsimp only); omega))⟩))
  have hy_in_A : ∀ t : Fin ell, y t ∈ A := fun t =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
  -- Closed under p
  have hclosed : ∀ u ∈ A.erase r0, p u ∈ A := by
    intro u hu
    obtain ⟨hu0, huA⟩ := Finset.mem_erase.mp hu
    rcases Finset.mem_union.mp huA with huPX | huY
    · rcases Finset.mem_union.mp huPX with huP | huX
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huP
        have hi0 : i.1 ≠ 0 := fun h => hu0 (congrArg v (Fin.ext h))
        have hpi : p (v i) = v ⟨i.1 - 1, by omega⟩ := by
          have h := hp_v (i.1 - 1) (by omega)
          have hfin : (⟨i.1 - 1 + 1, by omega⟩ : Fin (2 * p0 + 2)) = i := Fin.ext (by (try dsimp only); omega)
          rwa [hfin] at h
        rw [hpi]; exact hv_in_A _
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huX
        rw [(hx_step t.1 t.2).2]; exact hx_in_A _
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huY
      rw [hy_par t]; exact hx_in_A _
  -- Compute kidsA for every element of A
  have hkids_v : ∀ (i : Fin (2 * p0 + 2)) (hi : i.1 < 2 * p0 + 1),
      (A.erase r0).filter (fun u => p u = v i) = {v ⟨i.1 + 1, by omega⟩} := by
    intro i hi
    ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hu0, huA⟩, hpu⟩
      rcases Finset.mem_union.mp huA with huPX | huY
      · rcases Finset.mem_union.mp huPX with huP | huX
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huP
          have hj0 : j.1 ≠ 0 := fun h => hu0 (congrArg v (Fin.ext h))
          have hpj : p (v j) = v ⟨j.1 - 1, by omega⟩ := by
            have h := hp_v (j.1 - 1) (by omega)
            have hfin : (⟨j.1 - 1 + 1, by omega⟩ : Fin (2 * p0 + 2)) = j := Fin.ext (by (try dsimp only); omega)
            rwa [hfin] at h
          rw [hpj] at hpu
          have := congrArg Fin.val (hv_inj hpu); dsimp only at this
          exact congrArg v (Fin.ext (by (try dsimp only); omega))
        · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huX
          rw [(hx_step t.1 t.2).2] at hpu
          by_cases ht0 : t.1 = 0
          · have hfin : (⟨t.1, by omega⟩ : Fin (ell + 1)) = ⟨0, by omega⟩ := Fin.ext ht0
            rw [hfin, hx0] at hpu
            have := congrArg Fin.val (hv_inj hpu); dsimp only at this; omega
          · exact (hx_not_P t.1 (by omega) (by omega)
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hpu.symm⟩)).elim
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huY
        rw [hy_par t] at hpu
        by_cases ht0 : t.1 = 0
        · have hfin : (⟨t.1, by omega⟩ : Fin (ell + 1)) = ⟨0, by omega⟩ := Fin.ext ht0
          rw [hfin, hx0] at hpu
          have := congrArg Fin.val (hv_inj hpu); dsimp only at this; omega
        · exact (hx_not_P t.1 (by omega) (by omega)
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hpu.symm⟩)).elim
    · rintro rfl
      refine ⟨⟨fun h => by have := congrArg Fin.val (hv_inj h); dsimp only at this; omega,
        hv_in_A _⟩, hp_v i.1 hi⟩
  have hkids_x : ∀ t : Fin ell,
      (A.erase r0).filter (fun u => p u = x ⟨t.1, by omega⟩) = {x ⟨t.1 + 1, by omega⟩, y t} := by
    intro t; ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hu0, huA⟩, hpu⟩
      rcases Finset.mem_union.mp huA with huPX | huY
      · rcases Finset.mem_union.mp huPX with huP | huX
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huP
          have hj0 : j.1 ≠ 0 := fun h => hu0 (congrArg v (Fin.ext h))
          have hpj : p (v j) = v ⟨j.1 - 1, by omega⟩ := by
            have h := hp_v (j.1 - 1) (by omega)
            have hfin : (⟨j.1 - 1 + 1, by omega⟩ : Fin (2 * p0 + 2)) = j := Fin.ext (by (try dsimp only); omega)
            rwa [hfin] at h
          rw [hpj] at hpu
          by_cases ht0 : t.1 = 0
          · have hfin : (⟨t.1, by omega⟩ : Fin (ell + 1)) = ⟨0, by omega⟩ := Fin.ext ht0
            rw [hfin, hx0] at hpu
            have := congrArg Fin.val (hv_inj hpu); dsimp only at this; omega
          · exact (hx_not_P t.1 (by omega) (by omega)
              (Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, hpu⟩)).elim
        · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp huX
          rw [(hx_step s.1 s.2).2] at hpu
          have := congrArg Fin.val (hx_inj hpu); dsimp only at this
          left; exact congrArg x (Fin.ext (by (try dsimp only); omega))
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp huY
        rw [hy_par s] at hpu
        have := congrArg Fin.val (hx_inj hpu); dsimp only at this
        right; exact congrArg y (Fin.ext (by (try dsimp only); omega))
    · rintro (rfl | rfl)
      · refine ⟨⟨fun h => hx_not_P (t.1 + 1) (by omega) (by omega)
            (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩),
          hx_in_A ⟨t.1 + 1, by omega⟩⟩, (hx_step t.1 t.2).2⟩
      · refine ⟨⟨fun h => hy_not_P t (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩),
          hy_in_A t⟩, hy_par t⟩
  have hkids_xlast : (A.erase r0).filter (fun u => p u = x ⟨ell, by omega⟩) = ∅ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hu0, huA⟩, hpu⟩
    rcases Finset.mem_union.mp huA with huPX | huY
    · rcases Finset.mem_union.mp huPX with huP | huX
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huP
        have hj0 : j.1 ≠ 0 := fun h => hu0 (congrArg v (Fin.ext h))
        have hpj : p (v j) = v ⟨j.1 - 1, by omega⟩ := by
          have h := hp_v (j.1 - 1) (by omega)
          have hfin : (⟨j.1 - 1 + 1, by omega⟩ : Fin (2 * p0 + 2)) = j := Fin.ext (by (try dsimp only); omega)
          rwa [hfin] at h
        rw [hpj] at hpu
        exact hx_not_P ell (by omega) le_rfl (Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, hpu⟩)
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp huX
        rw [(hx_step s.1 s.2).2] at hpu
        have := congrArg Fin.val (hx_inj hpu); dsimp only at this; omega
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp huY
      rw [hy_par s] at hpu
      have := congrArg Fin.val (hx_inj hpu); dsimp only at this; omega
  have hkids_y : ∀ t : Fin ell, (A.erase r0).filter (fun u => p u = y t) = ∅ := by
    intro t; ext u; simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false]
    rintro ⟨⟨hu0, huA⟩, hpu⟩
    rcases Finset.mem_union.mp huA with huPX | huY
    · rcases Finset.mem_union.mp huPX with huP | huX
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huP
        have hj0 : j.1 ≠ 0 := fun h => hu0 (congrArg v (Fin.ext h))
        have hpj : p (v j) = v ⟨j.1 - 1, by omega⟩ := by
          have h := hp_v (j.1 - 1) (by omega)
          have hfin : (⟨j.1 - 1 + 1, by omega⟩ : Fin (2 * p0 + 2)) = j := Fin.ext (by (try dsimp only); omega)
          rwa [hfin] at h
        rw [hpj] at hpu
        exact hy_not_P t (Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, hpu⟩)
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp huX
        rw [(hx_step s.1 s.2).2] at hpu
        exact hy_not_x t ⟨s.1, by omega⟩ hpu.symm
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp huY
      rw [hy_par s] at hpu
      exact hy_not_x t ⟨s.1, by omega⟩ hpu.symm
  -- Split degree equation for parity and x_ell kidsOut = 0
  have hsplit_card : ∀ u : V,
      (if u = r0 then 0 else 1) + ((A.erase r0).filter fun w => p w = u).card +
        ((Finset.univ \ A).filter fun w => p w = u).card = G.degree u := by
    intro u
    have hc := hp.count u
    have hunion : AMLTree.kids p (AMLTree.nr r0) u =
        ((A.erase r0).filter fun w => p w = u) ∪ ((Finset.univ \ A).filter fun w => p w = u) := by
      ext w
      simp only [AMLTree.kids, AMLTree.mem_nr, Finset.mem_union, Finset.mem_filter,
        Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hw0, hpw⟩
        by_cases hwA : w ∈ A
        · exact Or.inl ⟨⟨hw0, hwA⟩, hpw⟩
        · exact Or.inr ⟨hwA, hpw⟩
      · rintro (⟨⟨hw0, _⟩, hpw⟩ | ⟨hwA, hpw⟩)
        · exact ⟨hw0, hpw⟩
        · exact ⟨fun h => hwA (h ▸ hr0), hpw⟩
    have hdisj : Disjoint ((A.erase r0).filter fun w => p w = u)
        ((Finset.univ \ A).filter fun w => p w = u) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
        (Finset.mem_erase.mp (Finset.mem_filter.mp h1).1).2
    rw [hunion, Finset.card_union_of_disjoint hdisj] at hc; omega
  have hxlast_out0 : ((Finset.univ \ A).filter fun w => p w = x ⟨ell, by omega⟩).card = 0 := by
    have h1 := hsplit_card (x ⟨ell, by omega⟩)
    have hne : x ⟨ell, by omega⟩ ≠ r0 := fun h =>
      hx_not_P ell (by omega) le_rfl (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩)
    rw [ite_eq_right hne, hkids_xlast, Finset.card_empty, hx_leaf] at h1; omega
  have heven : ∀ u : V, ((Finset.univ \ A).filter fun w => p w = u).card % 2 = 0 := by
    intro u
    have h1 := hsplit_card u
    by_cases huA : u ∈ A
    · rcases Finset.mem_union.mp huA with huPX | huY
      · rcases Finset.mem_union.mp huPX with huP | huX
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huP
          by_cases hi0 : i.1 = 0
          · have hvi : v i = r0 := congrArg v (Fin.ext hi0)
            rw [hvi, ite_eq_left rfl] at h1
            have h2 : (A.erase r0).filter (fun u => p u = r0) = {v ⟨1, by omega⟩} := hkids_v ⟨0, by omega⟩ (by dsimp only; omega)
            rw [h2, Finset.card_singleton] at h1
            have := hv_ends.1; rw [hvi]; dsimp only [r0] at *; omega
          · have hne : v i ≠ r0 := fun h => hi0 (congrArg Fin.val (hv_inj h))
            rw [ite_eq_right hne] at h1
            by_cases hiL : i.1 < 2 * p0 + 1
            · rw [hkids_v i hiL, Finset.card_singleton] at h1
              have hveq : v ⟨i.1, by omega⟩ = v i := congrArg v (Fin.ext rfl)
              have := hv_mid i.1 (by omega) hiL; rw [hveq] at this; omega
            · have hi_eq : i = ⟨2 * p0 + 1, by omega⟩ := Fin.ext (by (try dsimp only); omega)
              rw [hi_eq, ← hx0, hkids_x ⟨0, by omega⟩,
                Finset.card_pair (Ne.symm (hy_ne ⟨0, by omega⟩))] at h1
              rw [hx0] at h1; have := hv_ends.2; rw [hi_eq]; omega
        · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huX
          have hne : x ⟨t.1 + 1, by omega⟩ ≠ r0 := fun h =>
            hx_not_P (t.1 + 1) (by omega) (by omega)
              (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩)
          rw [ite_eq_right hne] at h1
          by_cases htl : t.1 + 1 < ell
          · rw [hkids_x ⟨t.1 + 1, htl⟩, Finset.card_pair (Ne.symm (hy_ne ⟨t.1 + 1, htl⟩))] at h1
            have := hodd_out _ (hx_not_P (t.1 + 1) (by omega) (by omega)); omega
          · have hfin : (⟨t.1 + 1, by omega⟩ : Fin (ell + 1)) = ⟨ell, by omega⟩ := Fin.ext (by (try dsimp only); omega)
            rw [hfin, hxlast_out0]
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huY
        have hne : y t ≠ r0 := fun h =>
          hy_not_P t (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩)
        rw [ite_eq_right hne, hkids_y t, Finset.card_empty] at h1
        have := hodd_out _ (hy_not_P t); omega
    · have hne : u ≠ r0 := fun h => huA (h ▸ hr0)
      have hemp : (A.erase r0).filter (fun w => p w = u) = ∅ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false]
        rintro ⟨hw, hpw⟩; exact huA (hpw ▸ hclosed w (Finset.mem_erase.mpr hw))
      rw [ite_eq_right hne, hemp, Finset.card_empty] at h1
      have := hodd_out u (fun hP => huA (Finset.mem_union_left _ (Finset.mem_union_left _ hP)))
      omega
  -- Define L1 on A.erase r0 via membership in Pset, Xset, Yset
  let lblP : ℕ → ℕ := fun i =>
    if i = 2 * p0 + 1 then p0 + ell + 1
    else if i ≤ p0 - 2 then
      if i % 2 = 1 then m - p0 + i / 2 + 1 else i / 2
    else
      if i % 2 = 1 then i / 2 + 1 else m - p0 + i / 2
  let idxP : V → ℕ := fun u =>
    if hu : u ∈ Pset then (Classical.choose (Finset.mem_image.mp hu)).1 else 0
  let idxX : V → ℕ := fun u =>
    if hu : u ∈ Xset then (Classical.choose (Finset.mem_image.mp hu)).1 else 0
  let idxY : V → ℕ := fun u =>
    if hu : u ∈ Yset then (Classical.choose (Finset.mem_image.mp hu)).1 else 0
  have hidxP : ∀ i : Fin (2 * p0 + 2), idxP (v i) = i.1 := by
    intro i; have h : v i ∈ Pset := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [idxP, dite_eq_left h]
    exact congrArg Fin.val (hv_inj (Classical.choose_spec (Finset.mem_image.mp h)).2)
  have hidxX : ∀ t : Fin ell, idxX (x ⟨t.1 + 1, by omega⟩) = t.1 := by
    intro t; have h : x ⟨t.1 + 1, by omega⟩ ∈ Xset := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    simp only [idxX, dite_eq_left h]
    have := congrArg Fin.val (hx_inj (Classical.choose_spec (Finset.mem_image.mp h)).2)
    dsimp only at this; omega
  have hidxY : ∀ t : Fin ell, idxY (y t) = t.1 := by
    intro t; have h : y t ∈ Yset := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    simp only [idxY, dite_eq_left h]
    exact congrArg Fin.val (hy_inj (Classical.choose_spec (Finset.mem_image.mp h)).2)
  let L1 : V → ℕ := fun u =>
    if u ∈ Pset then lblP (idxP u)
    else if u ∈ Xset then p0 + idxX u + 1
    else m - p0 - idxY u
  have hL1_v : ∀ i : Fin (2 * p0 + 2), L1 (v i) = lblP i.1 := by
    intro i; have hm : v i ∈ Pset := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [L1, ite_eq_left hm, hidxP]
  have hL1_x : ∀ t : Fin ell, L1 (x ⟨t.1 + 1, by omega⟩) = p0 + t.1 + 1 := by
    intro t
    have h1 : x ⟨t.1 + 1, by omega⟩ ∉ Pset := hx_not_P (t.1 + 1) (by omega) (by omega)
    have h2 : x ⟨t.1 + 1, by omega⟩ ∈ Xset := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    simp only [L1, ite_eq_right h1, ite_eq_left h2, hidxX]
  have hL1_y : ∀ t : Fin ell, L1 (y t) = m - p0 - t.1 := by
    intro t
    have h1 : y t ∉ Pset := hy_not_P t
    have h2 : y t ∉ Xset := fun hX => Finset.disjoint_right.mp hXY_disj
      (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩) hX
    simp only [L1, ite_eq_right h1, ite_eq_right h2, hidxY]
  let scoreP : ℕ → ℕ := fun i =>
    if i = 0 then (if p0 = 2 then 1 else m - p0 + 1)
    else if i = p0 - 2 then p0 - 1
    else if i = p0 - 1 then m
    else if i = p0 then m + 1
    else if i = 2 * p0 then m + p0 + ell + 1
    else if i = 2 * p0 + 1 then m + p0 + ell + 2
    else m - p0 + i + 1
  let scoreA : V → ℕ := fun u =>
    if u ∈ Pset then scoreP (idxP u)
    else if u ∈ Xset then (if idxX u + 1 = ell then p0 + ell else m + p0 + idxX u + 2)
    else m - p0 - idxY u
  have hsc_v : ∀ i : Fin (2 * p0 + 2), scoreA (v i) = scoreP i.1 := by
    intro i; have hm : v i ∈ Pset := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    simp only [scoreA, ite_eq_left hm, hidxP]
  have hsc_x : ∀ t : Fin ell, scoreA (x ⟨t.1 + 1, by omega⟩) =
      if t.1 + 1 = ell then p0 + ell else m + p0 + t.1 + 2 := by
    intro t
    have h1 : x ⟨t.1 + 1, by omega⟩ ∉ Pset := hx_not_P (t.1 + 1) (by omega) (by omega)
    have h2 : x ⟨t.1 + 1, by omega⟩ ∈ Xset := Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    simp only [scoreA, ite_eq_right h1, ite_eq_left h2, hidxX]
  have hsc_y : ∀ t : Fin ell, scoreA (y t) = m - p0 - t.1 := by
    intro t
    have h1 : y t ∉ Pset := hy_not_P t
    have h2 : y t ∉ Xset := fun hX => Finset.disjoint_right.mp hXY_disj
      (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩) hX
    simp only [scoreA, ite_eq_right h1, ite_eq_right h2, hidxY]
  have hmod_v : ∀ i : Fin (2 * p0 + 2), scoreA (v i) % (m + 2) =
      if i.1 = 0 then (if p0 = 2 then 1 else m - p0 + 1)
      else if i.1 = p0 - 2 then p0 - 1
      else if i.1 = p0 - 1 then m
      else if i.1 = p0 then m + 1
      else if i.1 = 2 * p0 then p0 + ell - 1
      else if i.1 = 2 * p0 + 1 then p0 + ell
      else if i.1 ≤ p0 - 3 then m - p0 + i.1 + 1
      else i.1 - p0 - 1 := by
    intro i; rw [hsc_v i]; simp only [scoreP]
    split_ifs with h0 hp2 h1 h2 h3 h4 h5 h6
    · rw [Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
    · have heq : m + p0 + ell + 1 = (m + 2) + (p0 + ell - 1) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have heq : m + p0 + ell + 2 = (m + 2) + (p0 + ell) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
    · have heq : m - p0 + i.1 + 1 = (m + 2) + (i.1 - p0 - 1) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmod_x : ∀ t : Fin ell, scoreA (x ⟨t.1 + 1, by omega⟩) % (m + 2) =
      if t.1 + 1 = ell then p0 + ell else p0 + t.1 := by
    intro t; rw [hsc_x t]
    split_ifs with hl
    · rw [Nat.mod_eq_of_lt (by omega)]
    · have heq : m + p0 + t.1 + 2 = (m + 2) + (p0 + t.1) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmod_y : ∀ t : Fin ell, scoreA (y t) % (m + 2) = m - p0 - t.1 := by
    intro t; rw [hsc_y t, Nat.mod_eq_of_lt (by omega)]
  refine even_forest_pair_labeling A r0 hr0 p hp hclosed heven
    (m + 2) (p0 + ell + 2) (m - p0 - ell) (by omega) (by omega) (by omega) (by omega)
    L1 ?_ ?_ scoreA ?_ ?_ ?_
  · -- InjOn L1 (A.erase r0)
    intro u hu w hw huw
    obtain ⟨hu0, huA⟩ := Finset.mem_erase.mp hu
    obtain ⟨hw0, hwA⟩ := Finset.mem_erase.mp hw
    rcases Finset.mem_union.mp huA with huPX | huY <;> rcases Finset.mem_union.mp hwA with hwPX | hwY
    · rcases Finset.mem_union.mp huPX with huP | huX <;> rcases Finset.mem_union.mp hwPX with hwP | hwX
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huP
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwP
        have hi0 : 0 < i.1 := by by_contra h; exact hu0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
        have hj0 : 0 < j.1 := by by_contra h; exact hw0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
        rw [hL1_v i, hL1_v j] at huw; simp only [lblP] at huw
        split_ifs at huw <;> exact congrArg v (Fin.ext (by (try dsimp only); omega))
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huP
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hwX
        have hi0 : 0 < i.1 := by by_contra h; exact hu0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
        rw [hL1_v i, hL1_x t] at huw; simp only [lblP] at huw; split_ifs at huw <;> omega
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huX
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwP
        have hj0 : 0 < j.1 := by by_contra h; exact hw0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
        rw [hL1_x t, hL1_v j] at huw; simp only [lblP] at huw; split_ifs at huw <;> omega
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huX
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hwX
        rw [hL1_x t, hL1_x s] at huw; exact congrArg x (Fin.ext (by (try dsimp only); omega))
    · rcases Finset.mem_union.mp huPX with huP | huX
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huP
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hwY
        have hi0 : 0 < i.1 := by by_contra h; exact hu0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
        rw [hL1_v i, hL1_y t] at huw; simp only [lblP] at huw; split_ifs at huw <;> omega
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huX
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hwY
        rw [hL1_x t, hL1_y s] at huw; omega
    · rcases Finset.mem_union.mp hwPX with hwP | hwX
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huY
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwP
        have hj0 : 0 < j.1 := by by_contra h; exact hw0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
        rw [hL1_y t, hL1_v j] at huw; simp only [lblP] at huw; split_ifs at huw <;> omega
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huY
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hwX
        rw [hL1_y t, hL1_x s] at huw; omega
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huY
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hwY
      rw [hL1_y t, hL1_y s] at huw; exact congrArg y (Fin.ext (by (try dsimp only); omega))
  · -- Range of L1
    intro u hu
    obtain ⟨hu0, huA⟩ := Finset.mem_erase.mp hu
    rcases Finset.mem_union.mp huA with huPX | huY
    · rcases Finset.mem_union.mp huPX with huP | huX
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huP
        have hi0 : 0 < i.1 := by by_contra h; exact hu0 (congrArg v (Fin.ext (by (try dsimp only); omega)))
        rw [hL1_v i]; simp only [lblP]; split_ifs <;> omega
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huX
        rw [hL1_x t]; omega
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huY
      rw [hL1_y t]; omega
  · -- hscoreA
    intro u huA
    rcases Finset.mem_union.mp huA with huPX | huY
    · rcases Finset.mem_union.mp huPX with huP | huX
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huP
        rw [hsc_v i]
        by_cases hi0 : i.1 = 0
        · have hvi : v i = r0 := congrArg v (Fin.ext hi0)
          rw [ite_eq_left hvi, hkids_v i (by omega), Finset.sum_singleton, zero_add, hL1_v]
          simp only [scoreP, lblP, Fin.val_mk, ite_true, ite_false, hi0]; split_ifs <;> omega
        · have hne : v i ≠ r0 := fun h => hi0 (congrArg Fin.val (hv_inj h))
          rw [ite_eq_right hne]
          by_cases hiL : i.1 < 2 * p0 + 1
          · rw [hkids_v i hiL, Finset.sum_singleton, hL1_v, hL1_v]
            exact subcaseC_scoreP_eq m p0 ell i.1 hp0 hp0_even hl1 h2pl_le_m hi0 hiL
          · have hi_eq : i = ⟨2 * p0 + 1, by omega⟩ := Fin.ext (by (try dsimp only); omega)
            rw [hi_eq, ← hx0, hkids_x ⟨0, by omega⟩,
              Finset.sum_pair (Ne.symm (hy_ne ⟨0, by omega⟩)), hx0, hL1_v,
              hL1_x ⟨0, by omega⟩, hL1_y ⟨0, by omega⟩]
            have hS : scoreP (2 * p0 + 1) = m + p0 + ell + 2 := by
              simp only [scoreP, ite_eq_right (by omega : 2 * p0 + 1 ≠ 0),
                ite_eq_right (by omega : 2 * p0 + 1 ≠ p0 - 2),
                ite_eq_right (by omega : 2 * p0 + 1 ≠ p0 - 1),
                ite_eq_right (by omega : 2 * p0 + 1 ≠ p0),
                ite_eq_right (by omega : 2 * p0 + 1 ≠ 2 * p0), ite_true]
            have hL : lblP (2 * p0 + 1) = p0 + ell + 1 := by simp only [lblP, ite_true]
            change scoreP (2 * p0 + 1) = lblP (2 * p0 + 1) + ((p0 + 0 + 1) + (m - p0 - 0))
            rw [hS, hL]; omega
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huX
        have hne : x ⟨t.1 + 1, by omega⟩ ≠ r0 := fun h =>
          hx_not_P (t.1 + 1) (by omega) (by omega)
            (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩)
        rw [hsc_x t, ite_eq_right hne, hL1_x t]
        by_cases htl : t.1 + 1 = ell
        · have hfin : (⟨t.1 + 1, by omega⟩ : Fin (ell + 1)) = ⟨ell, by omega⟩ := Fin.ext htl
          rw [ite_eq_left htl, hfin, hkids_xlast, Finset.sum_empty, add_zero]; omega
        · have hlt : t.1 + 1 < ell := by omega
          rw [ite_eq_right htl, hkids_x ⟨t.1 + 1, hlt⟩,
            Finset.sum_pair (Ne.symm (hy_ne ⟨t.1 + 1, hlt⟩)),
            hL1_x ⟨t.1 + 1, hlt⟩, hL1_y ⟨t.1 + 1, hlt⟩]
          omega
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huY
      have hne : y t ≠ r0 := fun h =>
        hy_not_P t (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, h.symm⟩)
      rw [hsc_y t, ite_eq_right hne, hkids_y t, Finset.sum_empty, add_zero, hL1_y t]
  · -- hdisj
    intro u huA
    rcases Finset.mem_union.mp huA with huPX | huY
    · rcases Finset.mem_union.mp huPX with huP | huX
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huP
        rw [hmod_v i]; split_ifs <;> omega
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huX
        rw [hmod_x t]; split_ifs <;> omega
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huY
      rw [hmod_y t]; omega
  · -- hA_inj
    intro u huA w hwA huw
    rcases Finset.mem_union.mp huA with huPX | huY <;> rcases Finset.mem_union.mp hwA with hwPX | hwY
    · rcases Finset.mem_union.mp huPX with huP | huX <;> rcases Finset.mem_union.mp hwPX with hwP | hwX
      · left
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huP
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwP
        have hij : i.1 ≠ j.1 := fun h => huw (congrArg v (Fin.ext h))
        rw [hmod_v i, hmod_v j]
        exact subcaseC_mod_inj_PP m p0 ell i.1 j.1 hp0 hp0_even hl1 h2pl_le_m i.2 j.2 hij
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huP
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hwX
        by_cases htie : i.1 = 2 * p0 + 1 ∧ t.1 + 1 = ell
        · rcases htie with ⟨hi', ht'⟩; right; right
          have hfin : (⟨t.1 + 1, by omega⟩ : Fin (ell + 1)) = ⟨ell, by omega⟩ := Fin.ext ht'
          refine ⟨by rw [hfin]; exact hxlast_out0, ?_⟩
          have hS : scoreP (2 * p0 + 1) = m + p0 + ell + 2 := by
            simp only [scoreP, ite_eq_right (by omega : 2 * p0 + 1 ≠ 0),
              ite_eq_right (by omega : 2 * p0 + 1 ≠ p0 - 2),
              ite_eq_right (by omega : 2 * p0 + 1 ≠ p0 - 1),
              ite_eq_right (by omega : 2 * p0 + 1 ≠ p0),
              ite_eq_right (by omega : 2 * p0 + 1 ≠ 2 * p0), ite_true]
          rw [hsc_x t, ite_eq_left ht', hsc_v i, hi', hS]; omega
        · left; rw [hmod_v i, hmod_x t]
          exact subcaseC_mod_inj_PX m p0 ell i.1 t.1 hp0 hp0_even hl1 h2pl_le_m i.2 t.2 htie
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huX
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwP
        by_cases htie : j.1 = 2 * p0 + 1 ∧ t.1 + 1 = ell
        · rcases htie with ⟨hj', ht'⟩; right; left
          have hfin : (⟨t.1 + 1, by omega⟩ : Fin (ell + 1)) = ⟨ell, by omega⟩ := Fin.ext ht'
          refine ⟨by rw [hfin]; exact hxlast_out0, ?_⟩
          have hS : scoreP (2 * p0 + 1) = m + p0 + ell + 2 := by
            simp only [scoreP, ite_eq_right (by omega : 2 * p0 + 1 ≠ 0),
              ite_eq_right (by omega : 2 * p0 + 1 ≠ p0 - 2),
              ite_eq_right (by omega : 2 * p0 + 1 ≠ p0 - 1),
              ite_eq_right (by omega : 2 * p0 + 1 ≠ p0),
              ite_eq_right (by omega : 2 * p0 + 1 ≠ 2 * p0), ite_true]
          rw [hsc_x t, ite_eq_left ht', hsc_v j, hj', hS]; omega
        · left; rw [hmod_x t, hmod_v j]
          exact (subcaseC_mod_inj_PX m p0 ell j.1 t.1 hp0 hp0_even hl1 h2pl_le_m j.2 t.2 htie).symm
      · left
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huX
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hwX
        have hts : t.1 ≠ s.1 := fun h => huw (congrArg x (Fin.ext (by (try dsimp only); omega)))
        rw [hmod_x t, hmod_x s]; split_ifs <;> omega
    · left
      rcases Finset.mem_union.mp huPX with huP | huX
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huP
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hwY
        rw [hmod_v i, hmod_y t]
        exact subcaseC_mod_inj_PY m p0 ell i.1 t.1 hp0 hp0_even hl1 h2pl_le_m i.2 t.2
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huX
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hwY
        rw [hmod_x t, hmod_y s]; split_ifs <;> omega
    · left
      rcases Finset.mem_union.mp hwPX with hwP | hwX
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huY
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwP
        rw [hmod_y t, hmod_v j]
        exact (subcaseC_mod_inj_PY m p0 ell j.1 t.1 hp0 hp0_even hl1 h2pl_le_m j.2 t.2).symm
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huY
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hwX
        rw [hmod_y t, hmod_x s]; split_ifs <;> omega
    · left
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp huY
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hwY
      have hts : t.1 ≠ s.1 := fun h => huw (congrArg y (Fin.ext h))
      rw [hmod_y t, hmod_y s]; omega

lemma evenDegPath_antimagic {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, G.degree v % 2 = 0 →
      (Finset.univ.filter fun u : V => G.Adj v u ∧ G.degree u % 2 = 0).card ≤ 2)
    (hsum : 2 * (Finset.univ.filter fun v : V => G.degree v % 2 = 0).card ≤
      (∑ v ∈ Finset.univ.filter fun v : V => G.degree v % 2 = 0,
        (Finset.univ.filter fun u : V => G.Adj v u ∧ G.degree u % 2 = 0).card) + 2) :
    IsAntimagicG G := by
  classical
  let E := Finset.univ.filter fun v : V => G.degree v % 2 = 0
  by_cases hE1 : E.card ≤ 1
  · have hdeg2 : (Finset.univ.filter fun v : V => G.degree v = 2).card ≤ 1 := by
      calc (Finset.univ.filter fun v : V => G.degree v = 2).card
          ≤ E.card := Finset.card_le_card (fun v hv => by
            simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; omega)
        _ ≤ 1 := hE1
    exact AMLTree.result ht hn hdeg2
  · have hE2 : 2 ≤ E.card := by omega
    have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
    have hdeg' : ∀ v ∈ E, (E.filter (G.Adj v)).card ≤ 2 := by
      intro v hv
      have heq : E.filter (G.Adj v) = Finset.univ.filter fun u : V => G.Adj v u ∧ G.degree u % 2 = 0 := by
        ext u; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [heq]; exact hdeg v (Finset.mem_filter.mp hv).2
    have hsum' : 2 * E.card ≤ (∑ v ∈ E, (E.filter (G.Adj v)).card) + 2 := by
      have heq : ∀ v ∈ E, (E.filter (G.Adj v)).card =
          (Finset.univ.filter fun u : V => G.Adj v u ∧ G.degree u % 2 = 0).card := by
        intro v _; congr 1; ext u; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [Finset.sum_congr rfl heq]; exact hsum
    obtain ⟨π, hπ_inj, hπ_mem, hπ_surj, hπ_adj⟩ :=
      path_enum_of_induced_tree ht.isAcyclic E hEne hdeg' hsum'
    have hπ_even : ∀ i, G.degree (π i) % 2 = 0 := fun i => (Finset.mem_filter.mp (hπ_mem i)).2
    have hπ_all : ∀ x : V, G.degree x % 2 = 0 → ∃ i, π i = x := fun x hx =>
      hπ_surj x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
    by_cases hpar : E.card % 2 = 1
    · let q := (E.card + 1) / 2
      have hq : 2 ≤ q := by omega
      have hEq : E.card = 2 * q - 1 := by omega
      let π' : Fin (2 * q - 1) → V := fun i => π ⟨i.1, by omega⟩
      exact evenDegPath_odd_antimagic ht hn q hq π'
        (fun i j h => by have := congrArg Fin.val (hπ_inj h); dsimp only at this; exact Fin.ext this)
        (fun i => hπ_even _)
        (fun x hx => let ⟨i, hi⟩ := hπ_all x hx; ⟨⟨i.1, by omega⟩, hi⟩)
        (fun i j => hπ_adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)
    · let p0 := E.card / 2
      have hp0 : 1 ≤ p0 := by omega
      have hEq : E.card = 2 * p0 := by omega
      let π' : Fin (2 * p0) → V := fun i => π ⟨i.1, by omega⟩
      have hπ'_inj : Function.Injective π' := fun i j h => by
        have := congrArg Fin.val (hπ_inj h); dsimp only at this; exact Fin.ext this
      have hπ'_even : ∀ i, G.degree (π' i) % 2 = 0 := fun i => hπ_even _
      have hπ'_all : ∀ x : V, G.degree x % 2 = 0 → ∃ i, π' i = x := fun x hx =>
        let ⟨i, hi⟩ := hπ_all x hx; ⟨⟨i.1, by omega⟩, hi⟩
      have hπ'_adj : ∀ i j : Fin (2 * p0), G.Adj (π' i) (π' j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 :=
        fun i j => hπ_adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      obtain ⟨v, hv_inj, hv_adj, hv_mid', hv_end0, hv_end1⟩ :=
        extend_even_path ht hn (2 * p0) (by omega) π' hπ'_inj hπ'_even hπ'_all hπ'_adj
      have hv_mid : ∀ i : ℕ, 0 < i → (hi : i < 2 * p0 + 1) → G.degree (v ⟨i, by omega⟩) % 2 = 0 := by
        intro i hi0 hi
        have h1 := hv_mid' ⟨i - 1, by omega⟩
        have hfin : (⟨i - 1 + 1, by omega⟩ : Fin (2 * p0 + 2)) = ⟨i, by omega⟩ := Fin.ext (by (try dsimp only); omega)
        rw [← hfin, h1]; exact hπ'_even _
      have hodd_out : ∀ x : V, x ∉ (Finset.univ : Finset (Fin (2 * p0 + 2))).image v →
          G.degree x % 2 = 1 := by
        intro x hxA
        by_contra h
        obtain ⟨j, rfl⟩ := hπ'_all x (by omega)
        exact hxA (Finset.mem_image.mpr ⟨⟨j.1 + 1, by omega⟩, Finset.mem_univ _, hv_mid' j⟩)
      by_cases hA1 : p0 = 1 ∨ G.degree (v ⟨0, by omega⟩) = 1
      · exact evenDegPath_even_subcaseA ht p0 hp0 v hv_inj hv_adj ⟨hv_end0, hv_end1⟩ hv_mid hodd_out hA1
      · by_cases hA2 : G.degree (v ⟨2 * p0 + 1, by omega⟩) = 1
        · -- Reverse v so that the leaf is at index 0
          let vr : Fin (2 * p0 + 2) → V := fun i => v ⟨2 * p0 + 1 - i.1, by omega⟩
          have hvr_inj : Function.Injective vr := fun i j h => Fin.ext (by
            have := congrArg Fin.val (hv_inj h); dsimp only at this; omega)
          have hvr_adj : ∀ i : ℕ, (hi : i < 2 * p0 + 1) → G.Adj (vr ⟨i, by omega⟩) (vr ⟨i + 1, by omega⟩) := by
            intro i hi
            have h := hv_adj (2 * p0 - i) (by omega)
            have h1 : (⟨2 * p0 - i + 1, by omega⟩ : Fin (2 * p0 + 2)) = ⟨2 * p0 + 1 - i, by omega⟩ :=
              Fin.ext (by (try dsimp only); omega)
            have h2 : (⟨2 * p0 - i, by omega⟩ : Fin (2 * p0 + 2)) = ⟨2 * p0 + 1 - (i + 1), by omega⟩ :=
              Fin.ext (by (try dsimp only); omega)
            rw [h1, h2] at h; exact h.symm
          have hvr_img : (Finset.univ : Finset (Fin (2 * p0 + 2))).image vr =
              (Finset.univ : Finset (Fin (2 * p0 + 2))).image v := by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
            · rintro ⟨i, rfl⟩; exact ⟨⟨2 * p0 + 1 - i.1, by omega⟩, congrArg v (Fin.ext (by (try dsimp only); omega))⟩
          exact evenDegPath_even_subcaseA ht p0 hp0 vr hvr_inj hvr_adj
            ⟨by have : vr ⟨0, by omega⟩ = v ⟨2 * p0 + 1, by omega⟩ := congrArg v (Fin.ext (by dsimp only; omega)); rw [this]; exact hv_end1,
             by have : vr ⟨2 * p0 + 1, by omega⟩ = v ⟨0, by omega⟩ := congrArg v (Fin.ext (by dsimp only; omega)); rw [this]; exact hv_end0⟩
            (fun i hi0 hi => hv_mid (2 * p0 + 1 - i) (by omega) (by omega))
            (fun x hx => hodd_out x (hvr_img ▸ hx))
            (Or.inr hA2)
        · by_cases hp0_odd : p0 % 2 = 1
          · exact evenDegPath_even_subcaseB ht p0 (by omega) hp0_odd v hv_inj hv_adj
              ⟨hv_end0, hv_end1⟩ hv_mid hodd_out
          · exact evenDegPath_even_subcaseC ht p0 (by omega) (by omega) v hv_inj hv_adj
              ⟨hv_end0, hv_end1⟩ hv_mid hodd_out (by omega)

end
end AntimagicCSE
