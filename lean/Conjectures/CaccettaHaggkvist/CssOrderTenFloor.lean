import Mathlib
import Conjectures.CaccettaHaggkvist.CssStrongConnAndDegreeFloor
import Conjectures.CaccettaHaggkvist.CssKostochkaNondegreeThree

namespace CssOrderTenAux

section Directed

open scoped Classical

variable {V : Type}

private def Walk (A : V → V → Prop) (m : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))

private def Cycle (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

private def Acyclic (B : V → V → Prop) : Prop :=
  ∀ v m, 0 < m → ¬ Walk B m v v

private lemma no_two_cycle {A : V → V → Prop} (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2)
    {x y : V} (hxy : A x y) : ¬ A y x := by
  intro hyx
  have hne : x ≠ y := fun h => hirr x (h ▸ hxy)
  apply h2
  refine ⟨fun i => if i.val = 0 then x else y, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simpa using (by first | exact hxy | exact hyx)

private lemma no_three_cycle {A : V → V → Prop} (hirr : ∀ i, ¬ A i i) (h3 : ¬ Cycle A 3)
    {x y z : V} (hxy : A x y) (hyz : A y z) : ¬ A z x := by
  intro hzx
  have hxy_ne : x ≠ y := fun h => hirr x (h ▸ hxy)
  have hyz_ne : y ≠ z := fun h => hirr y (h ▸ hyz)
  have hzx_ne : z ≠ x := fun h => hirr z (h ▸ hzx)
  apply h3
  refine ⟨fun i => if i.val = 0 then x else if i.val = 1 then y else z, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · intro i; fin_cases i <;> simpa using (by first | exact hxy | exact hyz | exact hzx)

private lemma walk_rank_mono {B : V → V → Prop} (rk : V → ℕ)
    (hmono : ∀ x y, B x y → rk x ≤ rk y) {m : ℕ} {f : ℕ → V}
    (hf : ∀ i < m, B (f i) (f (i + 1))) : ∀ i ≤ m, rk (f 0) ≤ rk (f i) := by
  intro i hi
  induction i with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (ih (Nat.le_of_succ_le hi)) (hmono _ _ (hf k hi))

private lemma walk_rank_const_of_closed {B : V → V → Prop} (rk : V → ℕ)
    (hmono : ∀ x y, B x y → rk x ≤ rk y) {m : ℕ} {f : ℕ → V}
    (hclosed : f m = f 0) (hf : ∀ i < m, B (f i) (f (i + 1))) :
    ∀ i ≤ m, rk (f i) = rk (f 0) := by
  intro i hi
  have h1 : rk (f 0) ≤ rk (f i) := walk_rank_mono rk hmono hf i hi
  have h2 : rk (f i) ≤ rk (f m) := by
    have hshift : ∀ j ≤ m - i, rk (f i) ≤ rk (f (i + j)) := by
      intro j hj
      induction j with
      | zero => exact le_rfl
      | succ k ih =>
        have hik : i + k < m := by omega
        exact le_trans (ih (Nat.le_of_succ_le hj)) (hmono _ _ (hf (i + k) hik))
    have := hshift (m - i) le_rfl
    rwa [Nat.add_sub_of_le hi] at this
  rw [hclosed] at h2
  exact le_antisymm h2 h1

-- Shortest closed walk gives a simple cycle of length ≤ S.card; hence any set of size ≤ 3 is acyclic!
private lemma acyclic_of_card_le_three [Fintype V] [DecidableEq V] {A : V → V → Prop}
    (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3)
    (S : Finset V) (hS : S.card ≤ 3) :
    Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v) := by
  classical
  intro v0 m0 hm0 hw0
  have hex : ∃ m, 0 < m ∧ ∃ u, Walk (fun x y => x ∈ S ∧ y ∈ S ∧ A x y) m u u := ⟨m0, hm0, v0, hw0⟩
  have hm_spec := Nat.find_spec hex
  have hmin : ∀ m' < Nat.find hex, 0 < m' → ∀ x, ¬ Walk (fun a b => a ∈ S ∧ b ∈ S ∧ A a b) m' x x := by
    intro m' hlt hpos x hw
    exact Nat.find_min hex hlt ⟨hpos, x, hw⟩
  generalize hm_def : Nat.find hex = m at hm_spec hmin
  have hm_pos : 0 < m := hm_spec.1
  rcases hm_spec.2 with ⟨u, f, hf0, hfm, hf⟩
  have hlt_imp : ∀ i j : Fin m, i.val < j.val → f i.val ≠ f j.val := by
    intro i j hlt hij
    have hlen_pos : 0 < j.val - i.val := by omega
    have hlen_lt : j.val - i.val < m := by omega
    apply hmin (j.val - i.val) hlen_lt hlen_pos (f i.val)
    refine ⟨fun t => f (i.val + t), by simp, ?_, ?_⟩
    · dsimp only; rw [Nat.add_sub_of_le (Nat.le_of_lt hlt)]; exact hij.symm
    · intro t ht
      have h1 : i.val + t < m := by omega
      have h2' := hf (i.val + t) h1
      rwa [Nat.add_assoc] at h2'
  have hinj : Function.Injective (fun i : Fin m => f i.val) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hlt_imp i j hlt hij
    · exact hlt_imp j i hgt hij.symm
  -- All f i (i : Fin m) lie in S, so m ≤ S.card ≤ 3
  have hfS : ∀ i : Fin m, f i.val ∈ S := fun i => (hf i.val i.isLt).1
  have hm_le : m ≤ 3 := by
    have hcard : m ≤ S.card := by
      have hsub : (Finset.univ.image (fun i : Fin m => f i.val)) ⊆ S := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hfS i
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at this
      exact this
    omega
  -- Check m = 1, 2, 3
  interval_cases m
  · have h0 := (hf 0 hm_pos).2.2; rw [hf0, hfm] at h0; exact hirr u h0
  · apply h2
    refine ⟨fun i => f i.val, hinj, fun i => ?_⟩
    fin_cases i
    · simpa using (hf 0 (by omega)).2.2
    · have h1 := (hf 1 (by omega)).2.2; rw [hfm, ← hf0] at h1; simpa using h1
  · apply h3
    refine ⟨fun i => f i.val, hinj, fun i => ?_⟩
    fin_cases i
    · simpa using (hf 0 (by omega)).2.2
    · simpa using (hf 1 (by omega)).2.2
    · have h2' := (hf 2 (by omega)).2.2; rw [hfm, ← hf0] at h2'; simpa using h2'

private lemma nonedges_even [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] :
    Even (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let NE := Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)
  let NE1 := NE.filter (fun p => (e p.1).val < (e p.2).val)
  let NE2 := NE.filter (fun p => (e p.2).val < (e p.1).val)
  have hdisj : Disjoint NE1 NE2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [NE1, NE2, Finset.mem_filter] at h1 h2; omega
  have hunion : NE1 ∪ NE2 = NE := by
    ext p; simp only [NE1, NE2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1
      have hene : (e p.1).val ≠ (e p.2).val := fun h => hne (e.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hene with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  have heq : NE2.card = NE1.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [NE1, NE2, NE, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.1.symm, hp.1.2.2, hp.1.2.1⟩, hp.2⟩
    · intro p1 _ p2 _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext h2 h1
    · intro q hq
      simp only [NE1, NE, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [NE2, NE, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hq.1.1.symm, hq.1.2.2, hq.1.2.1⟩, hq.2⟩
  refine ⟨NE1.card, ?_⟩
  change NE.card = NE1.card + NE1.card
  rw [← hunion, Finset.card_union_of_disjoint hdisj, heq]

private lemma nonedges_eq_sum_nondeg [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A] :
    (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card =
      ∑ v : V, (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card := by
  classical
  have hcard : (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card =
      (Finset.univ.sigma fun v : V => Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card := by
    apply Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢
      exact ⟨hp.1.symm, hp.2.1, hp.2.2⟩
    · intro p1 _ p2 _ h
      rcases Sigma.mk.inj_iff.mp h with ⟨h1, h2⟩
      exact Prod.ext h1 (eq_of_heq h2)
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact ⟨(s.1, s.2), by simp [hs.1.symm, hs.2.1, hs.2.2], rfl⟩
  rw [hcard, Finset.card_sigma]

private lemma part1_aux [Fintype V] [Nonempty V] (A : V → V → Prop)
    (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3)
    (hsub : ∀ S : Finset V, S ≠ Finset.univ →
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card)
    (hfail : ∀ F : Finset (V × V),
      (F ⊆ Finset.univ.filter (fun p : V × V => A p.1 p.2) ∧
       Acyclic (fun u v => A u v ∧ (u, v) ∉ F)) →
      (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card <
        4 * F.card) :
    10 ≤ Fintype.card V ∧
      30 ≤ (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
  classical
  have hstrong := Conjectures.CaccettaHaggkvist.CssStrongConnAndDegreeFloor V
  dsimp only at hstrong
  have hdeg : ∀ v : V,
      (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card < 2 * (Finset.univ.filter (A v)).card ∧
      (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card < 2 * (Finset.univ.filter (fun u => A u v)).card :=
    (hstrong A hirr h2 h3 hsub hfail).2.1
  have hkost_all := Conjectures.CaccettaHaggkvist.CssKostochkaNondegreeThree V
  dsimp only at hkost_all
  have hkost := (hkost_all A hirr h2 h3).1
  have hnd3 : ∀ v : V, 3 ≤ (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card := by
    intro v
    by_contra hlt
    have hle : (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card ≤ 2 := by omega
    rcases hkost hsub ⟨v, hle⟩ with ⟨F, hF_fb, hF_card⟩
    have := hfail F hF_fb
    omega
  have hpart_card : ∀ v : V,
      1 + (Finset.univ.filter (A v)).card + (Finset.univ.filter (fun u => A u v)).card +
        (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card = Fintype.card V := by
    intro v
    let S1 : Finset V := {v}
    let S2 : Finset V := Finset.univ.filter (A v)
    let S3 : Finset V := Finset.univ.filter (fun u => A u v)
    let S4 : Finset V := Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)
    have hd12 : Disjoint S1 S2 := by simp [S1, S2, hirr]
    have hd123 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]; intro x hx1 hx3
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx1 hx3
      rcases hx1 with rfl | hvx
      · exact hirr x hx3
      · exact no_two_cycle hirr h2 hvx hx3
    have hd1234 : Disjoint (S1 ∪ S2 ∪ S3) S4 := by
      rw [Finset.disjoint_left]; intro x hx1 hx4
      simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx1 hx4
      rcases hx1 with (rfl | hvx) | hxv
      · exact hx4.1 rfl
      · exact hx4.2.1 hvx
      · exact hx4.2.2 hxv
    have hunion : S1 ∪ S2 ∪ S3 ∪ S4 = Finset.univ := by
      ext x; simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      by_cases h1 : x = v
      · exact Or.inl (Or.inl (Or.inl h1))
      · by_cases h2' : A v x
        · exact Or.inl (Or.inl (Or.inr h2'))
        · by_cases h3' : A x v
          · exact Or.inl (Or.inr h3')
          · exact Or.inr ⟨h1, h2', h3'⟩
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
        Finset.card_union_of_disjoint hd12, Finset.card_singleton, Finset.card_univ] at hc
    exact hc
  have hcard_ge8 : 8 ≤ Fintype.card V := by
    rcases ‹Nonempty V› with ⟨v0⟩
    have h1 := hnd3 v0
    have h2' := hdeg v0
    have h3' := hpart_card v0
    omega
  have hcard_ge10 : 10 ≤ Fintype.card V := by
    by_contra hlt
    have h89 : Fintype.card V = 8 ∨ Fintype.card V = 9 := by omega
    have hnd_eq3 : ∀ v : V, (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card = 3 := by
      intro v
      have h1 := hnd3 v
      have h2' := hdeg v
      have h3' := hpart_card v
      omega
    rcases h89 with h8 | h9
    · -- Case |V| = 8: pick any pivot v0
      rcases ‹Nonempty V› with ⟨v0⟩
      let Nin := Finset.univ.filter (fun u => A u v0)
      let Nout := Finset.univ.filter (A v0)
      let U := Finset.univ.filter (fun w => w ≠ v0 ∧ ¬ A v0 w ∧ ¬ A w v0)
      have hU3' : (Finset.univ.filter (fun w => w ≠ v0 ∧ ¬ A v0 w ∧ ¬ A w v0)).card = 3 := hnd_eq3 v0
      have hU3 : U.card = 3 := hnd_eq3 v0
      have hdeg0 := hdeg v0
      have hpc0 := hpart_card v0
      have hNin2 : Nin.card = 2 := by change (Finset.univ.filter (fun u => A u v0)).card = 2; omega
      have hNout2 : Nout.card = 2 := by change (Finset.univ.filter (A v0)).card = 2; omega
      have hNE24 : (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card = 24 := by
        rw [nonedges_eq_sum_nondeg]
        calc ∑ v : V, (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card
            = ∑ _v : V, 3 := Finset.sum_congr rfl (fun v _ => hnd_eq3 v)
          _ = Fintype.card V * 3 := by simp
          _ = 24 := by omega
      -- B1 = {v0} ∪ Nin ∪ Nout (acyclic!), B2 = U (acyclic, card 3!)
      let B1 : Finset V := insert v0 (Nin ∪ Nout)
      have hv0_Nin : v0 ∉ Nin := by simp [Nin, hirr]
      have hB1_acyc : Acyclic (fun x y => x ∈ B1 ∧ y ∈ B1 ∧ A x y) := by
        let rk : V → ℕ := fun x => if x ∈ Nin then 0 else if x = v0 then 1 else 2
        have hmono : ∀ x y, (x ∈ B1 ∧ y ∈ B1 ∧ A x y) → rk x ≤ rk y := by
          intro x y ⟨hx, hy, hxy⟩
          by_cases hx1 : x ∈ Nin
          · simp [rk, hx1]
          · by_cases hx2 : x = v0
            · subst hx2
              have hy1 : y ∉ Nin := fun h => no_two_cycle hirr h2 (by simpa [Nin] using h) hxy
              simp [rk, hx1, hy1]
              by_cases hy2 : y = x
              · subst hy2; exact False.elim (hirr y hxy)
              · simp [hy2]
            · have hxNout : x ∈ Nout := by
                simp only [B1, Finset.mem_insert, Finset.mem_union] at hx
                rcases hx with rfl | h1 | h2'
                · exact False.elim (hx2 rfl)
                · exact False.elim (hx1 h1)
                · exact h2'
              have hy1 : y ∉ Nin := fun h =>
                no_three_cycle hirr h3 (by simpa [Nin] using h) (by simpa [Nout] using hxNout) hxy
              have hy2 : y ≠ v0 := fun h =>
                no_two_cycle hirr h2 (by simpa [Nout] using hxNout) (h ▸ hxy)
              simp [rk, hx1, hx2, hy1, hy2]
        intro u m hm ⟨f, hf0, hfm, hf⟩
        have hconst : ∀ i ≤ m, rk (f i) = rk u := by
          intro i hi
          have := walk_rank_const_of_closed rk hmono (hfm.trans hf0.symm) hf i hi
          rwa [hf0] at this
        have huB1 : u ∈ B1 := hf0 ▸ (hf 0 hm).1
        by_cases hu1 : u ∈ Nin
        · apply acyclic_of_card_le_three hirr h2 h3 Nin (by omega) u m hm
          refine ⟨f, hf0, hfm, fun i hi => ?_⟩
          have hi1 : f i ∈ Nin := by
            have h := hconst i (Nat.le_of_lt hi); simp only [rk, hu1, ↓reduceIte] at h
            by_contra hno; by_cases hv : f i = v0 <;> simp [hno, hv, hv0_Nin] at h
          have hi2 : f (i + 1) ∈ Nin := by
            have h := hconst (i + 1) hi; simp only [rk, hu1, ↓reduceIte] at h
            by_contra hno; by_cases hv : f (i + 1) = v0 <;> simp [hno, hv, hv0_Nin] at h
          exact ⟨hi1, hi2, (hf i hi).2.2⟩
        · by_cases hu2 : u = v0
          · subst hu2
            have h0 := hf 0 hm
            have h1 : f 1 = u := by
              have h := hconst 1 hm; simp only [rk, hu1, ↓reduceIte] at h
              by_contra hno; by_cases hnin : f 1 ∈ Nin <;> simp [hnin, hno] at h
            rw [hf0, h1] at h0; exact hirr u h0.2.2
          · apply acyclic_of_card_le_three hirr h2 h3 Nout (by omega) u m hm
            refine ⟨f, hf0, hfm, fun i hi => ?_⟩
            have hget : ∀ k ≤ m, f k ∈ Nout := by
              intro k hk
              have hkB1 : f k ∈ B1 := by
                by_cases hlt : k < m
                · exact (hf k hlt).1
                · have : k = m := by omega
                  rw [this, hfm]; exact huB1
              have h := hconst k hk; simp only [rk, hu1, hu2, ↓reduceIte] at h
              have hknin : f k ∉ Nin := fun hn => by simp [hn] at h
              have hkv : f k ≠ v0 := fun hv => by rw [hv] at h; simp [hv0_Nin] at h
              simp only [B1, Finset.mem_insert, Finset.mem_union] at hkB1
              rcases hkB1 with rfl | h' | h'
              · exact False.elim (hkv rfl)
              · exact False.elim (hknin h')
              · exact h'
            exact ⟨hget i (Nat.le_of_lt hi), hget (i + 1) hi, (hf i hi).2.2⟩
      have hB2_acyc : Acyclic (fun x y => x ∈ U ∧ y ∈ U ∧ A x y) :=
        acyclic_of_card_le_three hirr h2 h3 U (by omega)
      -- Count arcs between B1 and U: at most |Nin ∪ Nout| * |U| = 4 * 3 = 12
      let E12 : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.1 ∈ B1 ∧ p.2 ∈ U ∧ A p.1 p.2)
      let E21 : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.1 ∈ U ∧ p.2 ∈ B1 ∧ A p.1 p.2)
      have hE_sum : E12.card + E21.card ≤ 12 := by
        let E21_rev : Finset (V × V) := E21.image (fun p => (p.2, p.1))
        have hrev_card : E21_rev.card = E21.card := by
          apply Finset.card_image_of_injective
          intro a b h; rcases Prod.mk.inj h with ⟨h1, h2'⟩; exact Prod.ext h2' h1
        have hdisj : Disjoint E12 E21_rev := by
          rw [Finset.disjoint_left]; intro p hp1 hp2
          rcases Finset.mem_image.mp hp2 with ⟨q, hq, rfl⟩
          simp only [E12, E21, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hq
          exact no_two_cycle hirr h2 hp1.2.2 hq.2.2
        have hsub_prod : E12 ∪ E21_rev ⊆ (Nin ∪ Nout) ×ˢ U := by
          intro p hp
          rcases Finset.mem_union.mp hp with hp | hp
          · simp only [E12, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hp1_ne : p.1 ≠ v0 := fun h => by
              rw [h] at hp
              exact (Finset.mem_filter.mp hp.2.1).2.2.1 hp.2.2
            simp only [B1, Finset.mem_insert] at hp
            exact Finset.mem_product.mpr ⟨hp.1.resolve_left hp1_ne, hp.2.1⟩
          · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
            simp only [E21, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            have hq2_ne : q.2 ≠ v0 := fun h => by
              rw [h] at hq
              exact (Finset.mem_filter.mp hq.1).2.2.2 hq.2.2
            simp only [B1, Finset.mem_insert] at hq
            exact Finset.mem_product.mpr ⟨hq.2.1.resolve_left hq2_ne, hq.1⟩
        have hle := Finset.card_le_card hsub_prod
        rw [Finset.card_union_of_disjoint hdisj, hrev_card, Finset.card_product] at hle
        have hNinNout : (Nin ∪ Nout).card ≤ 4 := by
          have := Finset.card_union_le Nin Nout; omega
        nlinarith
      -- Either E21.card ≤ 6 or E12.card ≤ 6
      have hcovU : ∀ x : V, x ∈ B1 ∨ x ∈ U := by
        intro x
        by_cases hxv : x = v0
        · exact Or.inl (by simp [B1, hxv])
        · by_cases h1 : A x v0
          · exact Or.inl (by simp [B1, Nin, h1])
          · by_cases h2' : A v0 x
            · exact Or.inl (by simp [B1, Nout, h2'])
            · exact Or.inr (by simp [U, hxv, h1, h2'])
      have hB1U_disj : Disjoint B1 U := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [B1, Nin, Nout, U, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx1 hx2
        rcases hx1 with rfl | h1 | h2'
        · exact hx2.1 rfl
        · exact hx2.2.2 h1
        · exact hx2.2.1 h2'
      rcases le_or_gt E21.card 6 with hle6 | hgt6
      · have hlt := hfail E21 ⟨fun p hp => by
            simp only [E21, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2.2, ?_⟩
        · omega
        · let rk : V → ℕ := fun x => if x ∈ B1 then 0 else 1
          have hmono : ∀ x y, (A x y ∧ (x, y) ∉ E21) → rk x ≤ rk y := by
            intro x y ⟨hxy, hnot⟩
            by_cases hx : x ∈ B1
            · simp [rk, hx]
            · by_cases hy : y ∈ B1
              · exfalso; apply hnot
                have hxU : x ∈ U := (hcovU x).resolve_left hx
                simp [E21, hxU, hy, hxy]
              · simp [rk, hx, hy]
          intro u m hm ⟨f, hf0, hfm, hf⟩
          have hconst : ∀ i ≤ m, rk (f i) = rk u := by
            intro i hi
            have := walk_rank_const_of_closed rk hmono (hfm.trans hf0.symm) hf i hi
            rwa [hf0] at this
          by_cases hu : u ∈ B1
          · apply hB1_acyc u m hm
            refine ⟨f, hf0, hfm, fun i hi => ?_⟩
            have hi1 : f i ∈ B1 := by
              have h := hconst i (Nat.le_of_lt hi); simp only [rk, hu, ↓reduceIte] at h
              by_contra hno; simp [hno] at h
            have hi2 : f (i + 1) ∈ B1 := by
              have h := hconst (i + 1) hi; simp only [rk, hu, ↓reduceIte] at h
              by_contra hno; simp [hno] at h
            exact ⟨hi1, hi2, (hf i hi).1⟩
          · apply hB2_acyc u m hm
            refine ⟨f, hf0, hfm, fun i hi => ?_⟩
            have hi1 : f i ∈ U := by
              have h := hconst i (Nat.le_of_lt hi); simp only [rk, hu, ↓reduceIte] at h
              exact (hcovU (f i)).resolve_left (fun hmem => by simp [hmem] at h)
            have hi2 : f (i + 1) ∈ U := by
              have h := hconst (i + 1) hi; simp only [rk, hu, ↓reduceIte] at h
              exact (hcovU (f (i + 1))).resolve_left (fun hmem => by simp [hmem] at h)
            exact ⟨hi1, hi2, (hf i hi).1⟩
      · have hle6 : E12.card ≤ 6 := by omega
        have hlt := hfail E12 ⟨fun p hp => by
            simp only [E12, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2.2, ?_⟩
        · omega
        · let rk : V → ℕ := fun x => if x ∈ U then 0 else 1
          have hmono : ∀ x y, (A x y ∧ (x, y) ∉ E12) → rk x ≤ rk y := by
            intro x y ⟨hxy, hnot⟩
            by_cases hx : x ∈ U
            · simp [rk, hx]
            · by_cases hy : y ∈ U
              · exfalso; apply hnot
                have hxB : x ∈ B1 := (hcovU x).resolve_right hx
                simp [E12, hxB, hy, hxy]
              · simp [rk, hx, hy]
          intro u m hm ⟨f, hf0, hfm, hf⟩
          have hconst : ∀ i ≤ m, rk (f i) = rk u := by
            intro i hi
            have := walk_rank_const_of_closed rk hmono (hfm.trans hf0.symm) hf i hi
            rwa [hf0] at this
          by_cases hu : u ∈ U
          · apply hB2_acyc u m hm
            refine ⟨f, hf0, hfm, fun i hi => ?_⟩
            have hi1 : f i ∈ U := by
              have h := hconst i (Nat.le_of_lt hi); simp only [rk, hu, ↓reduceIte] at h
              by_contra hno; simp [hno] at h
            have hi2 : f (i + 1) ∈ U := by
              have h := hconst (i + 1) hi; simp only [rk, hu, ↓reduceIte] at h
              by_contra hno; simp [hno] at h
            exact ⟨hi1, hi2, (hf i hi).1⟩
          · apply hB1_acyc u m hm
            refine ⟨f, hf0, hfm, fun i hi => ?_⟩
            have hi1 : f i ∈ B1 := by
              have h := hconst i (Nat.le_of_lt hi); simp only [rk, hu, ↓reduceIte] at h
              exact (hcovU (f i)).resolve_right (fun hmem => by simp [hmem] at h)
            have hi2 : f (i + 1) ∈ B1 := by
              have h := hconst (i + 1) hi; simp only [rk, hu, ↓reduceIte] at h
              exact (hcovU (f (i + 1))).resolve_right (fun hmem => by simp [hmem] at h)
            exact ⟨hi1, hi2, (hf i hi).1⟩
    · -- Case |V| = 9: NonEdges A = 9 * 3 = 27, which is odd!
      have heven := nonedges_even A
      have h27 : (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card = 27 := by
        rw [nonedges_eq_sum_nondeg]
        calc ∑ v : V, (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card
            = ∑ _v : V, 3 := Finset.sum_congr rfl (fun v _ => hnd_eq3 v)
          _ = Fintype.card V * 3 := by simp
          _ = 27 := by omega
      rw [h27] at heven
      rcases heven with ⟨k, hk⟩
      omega
  refine ⟨hcard_ge10, ?_⟩
  rw [nonedges_eq_sum_nondeg]
  calc 30 ≤ Fintype.card V * 3 := by omega
    _ = ∑ _v : V, 3 := by simp
    _ ≤ ∑ v : V, (Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ¬ A w v)).card :=
        Finset.sum_le_sum (fun v _ => hnd3 v)

private lemma part2_sub [Fintype V] (A : V → V → Prop)
    (hirr : ∀ i, ¬ A i i) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3) :
    ∀ S : Finset V, S.card ≤ 9 →
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
  intro S hS9
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine ⟨∅, by simp, ?_, by simp⟩
      intro u m hm ⟨f, _, _, hf⟩
      exact Finset.notMem_empty (f 0) (hf 0 hm).1
    · let W := {x : V // x ∈ S}
      have : Nonempty W := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
      let A' : W → W → Prop := fun x y => A x.val y.val
      have hirr' : ∀ i : W, ¬ A' i i := fun i => hirr i.val
      have h2' : ¬ Cycle A' 2 := fun ⟨f, hinj, hf⟩ =>
        h2 ⟨fun i => (f i).val, fun i j h => hinj (Subtype.ext h), hf⟩
      have h3' : ¬ Cycle A' 3 := fun ⟨f, hinj, hf⟩ =>
        h3 ⟨fun i => (f i).val, fun i j h => hinj (Subtype.ext h), hf⟩
      have hsub' : ∀ T : Finset W, T ≠ Finset.univ →
          ∃ F : Finset (W × W),
            F ⊆ Finset.univ.filter (fun p : W × W => p.1 ∈ T ∧ p.2 ∈ T ∧ A' p.1 p.2) ∧
            Acyclic (fun u v => u ∈ T ∧ v ∈ T ∧ A' u v ∧ (u, v) ∉ F) ∧
            4 * F.card ≤ (Finset.univ.filter (fun p : W × W =>
              p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card := by
        intro T hTne
        let S' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
        have hS'_sub : S' ⊆ S := by
          intro x hx; rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property
        have hS'_card : S'.card < k := by
          rw [← hcard, Finset.card_map]
          have hTlt : T.card < (Finset.univ : Finset W).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hTne⟩)
          simpa [W, Finset.card_univ, Fintype.card_coe] using hTlt
        rcases ih S'.card hS'_card S' (by omega) rfl with ⟨F0, hF0_sub, hF0_acyc, hF0_card⟩
        let emb : W × W ↪ V × V := ⟨fun p => (p.1.val, p.2.val), fun p q h => by
          rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
        let F' : Finset (W × W) := Finset.univ.filter (fun p : W × W => emb p ∈ F0)
        have hF'_card : F'.card = F0.card := by
          apply Finset.card_bij (fun p _ => emb p)
          · intro p hp; exact (Finset.mem_filter.mp hp).2
          · intro p1 _ p2 _ h; exact emb.injective h
          · intro q hq
            have hq' := hF0_sub hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq'
            exact ⟨(⟨q.1, hS'_sub hq'.1⟩, ⟨q.2, hS'_sub hq'.2.1⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
        have hNE'_card :
            (Finset.univ.filter (fun p : W × W =>
              p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card =
            (Finset.univ.filter (fun p : V × V =>
              p.1 ∈ S' ∧ p.2 ∈ S' ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
          apply Finset.card_bij (fun p _ => emb p)
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨Finset.mem_map.mpr ⟨p.1, hp.1, rfl⟩, Finset.mem_map.mpr ⟨p.2, hp.2.1, rfl⟩,
              fun h => hp.2.2.1 (Subtype.ext h), hp.2.2.2.1, hp.2.2.2.2⟩
          · intro p1 _ p2 _ h; exact emb.injective h
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            rcases Finset.mem_map.mp hq.1 with ⟨x, hxT, hxq1⟩
            rcases Finset.mem_map.mp hq.2.1 with ⟨y, hyT, hyq2⟩
            refine ⟨(x, y), ?_, Prod.ext hxq1 hyq2⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, A']
            change x.val = q.1 at hxq1; change y.val = q.2 at hyq2
            refine ⟨hxT, hyT, fun h => hq.2.2.1 (by rw [← hxq1, ← hyq2, h]), ?_, ?_⟩
            · rw [hxq1, hyq2]; exact hq.2.2.2.1
            · rw [hxq1, hyq2]; exact hq.2.2.2.2
        refine ⟨F', ?_, ?_, ?_⟩
        · intro p hp
          have := hF0_sub (Finset.mem_filter.mp hp).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb, S', Finset.mem_map,
            Function.Embedding.coeFn_mk] at this ⊢
          rcases this.1 with ⟨x, hxT, hx⟩; rcases this.2.1 with ⟨y, hyT, hy⟩
          exact ⟨Subtype.ext hx ▸ hxT, Subtype.ext hy ▸ hyT, this.2.2⟩
        · intro u m hm ⟨f, hf0, hfm, hf⟩
          apply hF0_acyc u.val m hm
          refine ⟨fun i => (f i).val, congrArg Subtype.val hf0, congrArg Subtype.val hfm,
            fun i hi => ?_⟩
          have ⟨h1, h2'', hA, hnot⟩ := hf i hi
          exact ⟨Finset.mem_map.mpr ⟨f i, h1, rfl⟩, Finset.mem_map.mpr ⟨f (i + 1), h2'', rfl⟩,
            hA, fun hmem => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
        · rw [hF'_card, hNE'_card]; exact hF0_card
      have hexW : ∃ F' : Finset (W × W),
          (F' ⊆ Finset.univ.filter (fun p : W × W => A' p.1 p.2) ∧
           Acyclic (fun u v => A' u v ∧ (u, v) ∉ F')) ∧
          4 * F'.card ≤ (Finset.univ.filter (fun p : W × W =>
            p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card := by
        by_contra hnone
        have hfail' : ∀ F' : Finset (W × W),
            (F' ⊆ Finset.univ.filter (fun p : W × W => A' p.1 p.2) ∧
             Acyclic (fun u v => A' u v ∧ (u, v) ∉ F')) →
            (Finset.univ.filter (fun p : W × W =>
              p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card < 4 * F'.card := by
          intro F' hF'; by_contra hle; exact hnone ⟨F', hF', Nat.le_of_not_lt hle⟩
        have h10 : 10 ≤ Fintype.card W :=
          (part1_aux A' hirr' h2' h3' (by convert hsub') (by convert hfail')).1
        have hWcard : Fintype.card W = S.card := Fintype.card_coe S
        omega
      rcases hexW with ⟨F', ⟨hF'_sub, hF'_acyc⟩, hF'_card⟩
      let emb : W × W ↪ V × V := ⟨fun p => (p.1.val, p.2.val), fun p q h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
      let F : Finset (V × V) := F'.map emb
      have hNE_eq :
          (Finset.univ.filter (fun p : W × W =>
            p.1 ≠ p.2 ∧ ¬ A' p.1 p.2 ∧ ¬ A' p.2 p.1)).card =
          (Finset.univ.filter (fun p : V × V =>
            p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card := by
        apply Finset.card_bij (fun p _ => emb p)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A', emb] at hp ⊢
          exact ⟨p.1.property, p.2.property, fun h => hp.1 (Subtype.ext h), hp.2.1, hp.2.2⟩
        · intro p1 _ p2 _ h; exact emb.injective h
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(⟨q.1, hq.1⟩, ⟨q.2, hq.2.1⟩), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A']
          exact ⟨fun h => hq.2.2.1 (congrArg Subtype.val h), hq.2.2.2.1, hq.2.2.2.2⟩
      refine ⟨F, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_map.mp hp with ⟨q, hqF, rfl⟩
        have hq := hF'_sub hqF
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A', emb] at hq ⊢
        exact ⟨q.1.property, q.2.property, hq⟩
      · intro u m hm ⟨f, hf0, hfm, hf⟩
        have huS : u ∈ S := hf0 ▸ (hf 0 hm).1
        have hfS : ∀ i ≤ m, f i ∈ S := by
          intro i hi
          by_cases hlt : i < m
          · exact (hf i hlt).1
          · have heq : i = m := by omega
            rw [heq, hfm]; exact huS
        let g : ℕ → W := fun i => if h : i ≤ m then ⟨f i, hfS i h⟩ else ⟨u, huS⟩
        apply hF'_acyc ⟨u, huS⟩ m hm
        refine ⟨g, by simp [g, hf0], by simp [g, hfm], fun i hi => ?_⟩
        have hi1 : i + 1 ≤ m := hi; have hi0 : i ≤ m := Nat.le_of_lt hi
        have ⟨_, _, hA, hnot⟩ := hf i hi
        simp only [g, hi0, hi1, dite_true, A']
        exact ⟨hA, fun hmem => hnot (Finset.mem_map.mpr ⟨_, hmem, rfl⟩)⟩
      · rw [Finset.card_map, ← hNE_eq]; exact hF'_card

end Directed

end CssOrderTenAux

theorem Conjectures.CaccettaHaggkvist.CssOrderTenFloor : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v =>
      ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
    let NonEdges : Rel → ℕ := fun A =>
      (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
    let Acyclic : Rel → Prop := fun B => ∀ v m, 0 < m → ¬ Walk B m v v
    let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F =>
      F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
    let SubCss : Rel → Finset V → Prop := fun A S =>
      ∃ F : Finset (V × V),
        F ⊆ Finset.univ.filter (fun p : V × V => p.1 ∈ S ∧ p.2 ∈ S ∧ A p.1 p.2) ∧
        Acyclic (fun u v => u ∈ S ∧ v ∈ S ∧ A u v ∧ (u, v) ∉ F) ∧
        4 * F.card ≤ (Finset.univ.filter (fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ ¬ A p.1 p.2 ∧ ¬ A p.2 p.1)).card
    ∀ A, (∀ i, ¬ A i i) → ¬ Cycle A 2 → ¬ Cycle A 3 →
      (((∀ S : Finset V, S ≠ Finset.univ → SubCss A S) →
        (∀ F : Finset (V × V), FeedbackSet A F → NonEdges A < 4 * F.card) →
        10 ≤ Fintype.card V ∧ 30 ≤ NonEdges A) ∧
       (Fintype.card V ≤ 9 →
        ∃ F : Finset (V × V), FeedbackSet A F ∧ 4 * F.card ≤ NonEdges A))) := by
  classical
  intro V _ _
  dsimp only
  intro A hirr h2 h3
  constructor
  · intro hsub hfail
    exact CssOrderTenAux.part1_aux A hirr h2 h3 hsub hfail
  · intro h9
    rcases CssOrderTenAux.part2_sub A hirr h2 h3 Finset.univ (by simpa using h9) with
      ⟨F, hF_sub, hF_acyc, hF_card⟩
    refine ⟨F, ⟨?_, ?_⟩, ?_⟩
    · intro p hp; simpa using hF_sub hp
    · intro v m hm ⟨f, hf0, hfm, hf⟩
      exact hF_acyc v m hm ⟨f, hf0, hfm, fun i hi => ⟨Finset.mem_univ _, Finset.mem_univ _, hf i hi⟩⟩
    · simpa using hF_card
