import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
private lemma exists_pos_forall_lt {α : Type*} [DecidableEq α] (s : Finset α) {f : α → ℝ} {p : ℝ}
    (h : ∀ i ∈ s, p < f i) : ∃ ε > 0, ∀ i ∈ s, p + ε < f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, by norm_num, by simp⟩
  | insert a t ha ih =>
      have ha_gap : 0 < f a - p := by linarith [h a (by simp)]
      obtain ⟨ε, hεpos, hε⟩ := ih (by intro i hi; exact h i (by simp [hi]))
      let δ := min ε ((f a - p) / 2)
      have hδpos : 0 < δ := lt_min hεpos (by linarith)
      refine ⟨δ, hδpos, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · have hδle : δ ≤ (f i - p) / 2 := min_le_right _ _
        linarith
      · have hδle : δ ≤ ε := min_le_left _ _
        have := hε i his
        linarith

private noncomputable def downSets (X : Finset ℝ) : Finset (Finset ℝ) := by
  classical
  exact X.powerset.filter (fun S => ∀ x ∈ X, x ∉ S → ∀ y ∈ S, y < x)

private lemma card_downSets (X : Finset ℝ) : (downSets X).card = X.card + 1 := by
  classical
  induction X using Finset.induction_on_max with
  | empty =>
      simp [downSets]
  | insert a s hlt ih =>
      have ha_notmem : a ∉ s := by
        intro ha
        exact lt_irrefl a (hlt a ha)
      let Y := downSets (insert a s)
      let Y' := downSets s
      have hY : Y = insert (insert a s) Y' := by
        ext S
        constructor
        · intro hS
          have hSsub : S ⊆ insert a s :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          have hdown : ∀ x ∈ insert a s, x ∉ S → ∀ y ∈ S, y < x :=
            (Finset.mem_filter.mp hS).2
          by_cases has : a ∈ S
          · apply Finset.mem_insert.mpr
            left
            apply Finset.Subset.antisymm hSsub
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxs
            · exact has
            · by_contra hxS
              have := hdown x (Finset.mem_insert_of_mem hxs) hxS a has
              have hxlt : x < a := hlt x hxs
              linarith
          · apply Finset.mem_insert.mpr
            right
            have hSsub_s : S ⊆ s := by
              intro x hx
              have hxmem := hSsub hx
              rcases Finset.mem_insert.mp hxmem with rfl | hxs
              · exact False.elim (has hx)
              · exact hxs
            have hdown_s : ∀ x ∈ s, x ∉ S → ∀ y ∈ S, y < x := by
              intro x hx hxS y hy
              exact hdown x (Finset.mem_insert_of_mem hx) hxS y hy
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr hSsub_s, hdown_s⟩
        · intro hS
          rcases Finset.mem_insert.mp hS with rfl | hS'
          · apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_powerset.mpr (by intro x hx; exact hx), ?_⟩
            intro x hx hxS
            exact False.elim (hxS hx)
          · have hSsub_s : S ⊆ s :=
              Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1
            have hdown_s : ∀ x ∈ s, x ∉ S → ∀ y ∈ S, y < x :=
              (Finset.mem_filter.mp hS').2
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
            · intro x hx
              exact Finset.mem_insert_of_mem (hSsub_s hx)
            · intro x hx hxS y hy
              rcases Finset.mem_insert.mp hx with rfl | hxs
              · have hys : y ∈ s := hSsub_s hy
                exact hlt y hys
              · exact hdown_s x hxs hxS y hy
      have hnotmem : (insert a s) ∉ Y' := by
        intro h
        have hsub : insert a s ⊆ s :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
        exact ha_notmem (hsub (Finset.mem_insert_self a s))
      change Y.card = (insert a s).card + 1
      rw [hY, Finset.card_insert_of_notMem hnotmem, ih]
      rw [Finset.card_insert_of_notMem ha_notmem]

private lemma exists_point_of_lower {X S : Finset ℝ} (hSX : S ⊆ X)
    (hdown : ∀ x ∈ X, x ∉ S → ∀ y ∈ S, y < x) :
    ∃ t : ℝ, t ∉ X ∧ X.filter (fun x => x < t) = S := by
  classical
  by_cases hXempty : X = ∅
  · subst X
    have hS : S = ∅ := Finset.subset_empty.mp hSX
    subst S
    exact ⟨0, by simp, by simp⟩
  · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
    by_cases hSfull : S = X
    · subst S
      let t := X.max' hXne + 1
      refine ⟨t, ?_, ?_⟩
      · intro ht
        have hle : t ≤ X.max' hXne := Finset.le_max' X t ht
        dsimp only [t] at hle
        linarith
      · ext x
        constructor
        · intro hx
          exact (Finset.mem_filter.mp hx).1
        · intro hxX
          apply Finset.mem_filter.mpr
          refine ⟨hxX, ?_⟩
          have hle : x ≤ X.max' hXne := Finset.le_max' X x hxX
          dsimp only [t]
          linarith
    · by_cases hSempty : S = ∅
      · subst S
        let t := X.min' hXne - 1
        refine ⟨t, ?_, ?_⟩
        · intro ht
          have hle : X.min' hXne ≤ t := Finset.min'_le X t ht
          dsimp only [t] at hle
          linarith
        · ext x
          constructor
          · intro hx
            have hxX := (Finset.mem_filter.mp hx).1
            have hxlt := (Finset.mem_filter.mp hx).2
            have hle := Finset.min'_le X x hxX
            dsimp only [t] at hxlt
            linarith
          · intro hx
            simp at hx
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
        let B := X \ S
        have hBne : B.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          apply hSfull
          apply Finset.Subset.antisymm hSX
          intro x hxX
          by_contra hxS
          have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨hxX, hxS⟩
          rw [h] at hxB
          simp at hxB
        let s0 := S.max' hSne
        let x0 := B.min' hBne
        have hs0mem : s0 ∈ S := Finset.max'_mem S hSne
        have hx0mem : x0 ∈ B := Finset.min'_mem B hBne
        have hx0X : x0 ∈ X := (Finset.mem_sdiff.mp hx0mem).1
        have hx0notS : x0 ∉ S := (Finset.mem_sdiff.mp hx0mem).2
        have hs0lt : s0 < x0 := hdown x0 hx0X hx0notS s0 hs0mem
        let t := (s0 + x0) / 2
        have ht_gt_s0 : s0 < t := by dsimp only [t]; linarith
        have ht_lt_x0 : t < x0 := by dsimp only [t]; linarith
        refine ⟨t, ?_, ?_⟩
        · intro htX
          by_cases htS : t ∈ S
          · have hle : t ≤ s0 := Finset.le_max' S t htS
            linarith
          · have htB : t ∈ B := Finset.mem_sdiff.mpr ⟨htX, htS⟩
            have hle : x0 ≤ t := Finset.min'_le B t htB
            linarith
        · ext x
          constructor
          · intro hx
            have hxX := (Finset.mem_filter.mp hx).1
            have hxlt := (Finset.mem_filter.mp hx).2
            by_contra hxS
            have hxB : x ∈ B := Finset.mem_sdiff.mpr ⟨hxX, hxS⟩
            have hle : x0 ≤ x := Finset.min'_le B x hxB
            linarith
          · intro hxS
            have hxX := hSX hxS
            apply Finset.mem_filter.mpr
            refine ⟨hxX, ?_⟩
            have hle : x ≤ s0 := Finset.le_max' S x hxS
            linarith

theorem Conjectures.Goldbach.Hpz76mInsert : (by
  classical
  exact
    ∀ (I : Finset ℕ) (k : ℕ) (a b : ℕ → ℝ),
      k ∉ I → (∀ i ∈ I, a i ≠ a k ∨ b i ≠ b k) →
      let C := fun J : Finset ℕ => J.powerset.filter fun A =>
        ∃ t p : ℝ, A = J.filter fun i => p < a i + t*b i
      let X := (I.filter fun i => b i ≠ b k).image fun i => (a i-a k)/(b k-b i)
      (C (insert k I)).card = (C I).card + 1 + X.card) := by
  classical
  intro I k a b hkI hdist
  let C : Finset ℕ → Finset (Finset ℕ) := fun J =>
    J.powerset.filter fun A => ∃ t p : ℝ, A = J.filter fun i => p < a i + t * b i
  let X : Finset ℝ :=
    (I.filter fun i => b i ≠ b k).image fun i => (a i - a k) / (b k - b i)
  show (C (insert k I)).card = (C I).card + 1 + X.card
  let sc : ℝ → ℕ → ℝ := fun t i => a i + t * b i
  let At : ℝ → Finset ℕ := fun t => I.filter fun i => sc t k < sc t i
  have hmemX : ∀ x : ℝ, x ∈ X ↔
      ∃ i ∈ I, b i ≠ b k ∧ (a i - a k) / (b k - b i) = x := by
    intro x
    simp only [X]
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, hxi⟩
      have hi' := Finset.mem_filter.mp hi
      exact ⟨i, hi'.1, hi'.2, hxi⟩
    · intro hx
      rcases hx with ⟨i, hiI, hbi, hxi⟩
      apply Finset.mem_image.mpr
      exact ⟨i, Finset.mem_filter.mpr ⟨hiI, hbi⟩, hxi⟩
  have hscore_sub : ∀ (t : ℝ) {i : ℕ}, b i ≠ b k →
      sc t i - sc t k =
        (b i - b k) * (t - (a i - a k) / (b k - b i)) := by
    intro t i hbi
    have hden : b k - b i ≠ 0 := sub_ne_zero.mpr (Ne.symm hbi)
    dsimp only [sc]
    field_simp [hden]
    ring
  have hmem_At_of_b : ∀ {t i x : ℝ} {n : ℕ}, n ∈ I → b n ≠ b k →
      (a n - a k) / (b k - b n) = x →
      (n ∈ At t ↔ 0 < (b n - b k) * (t - x)) := by
    intro t i x n hnI hbn hx
    have hdiff := hscore_sub (i := n) t hbn
    rw [hx] at hdiff
    constructor
    · intro hn
      have hlt : sc t k < sc t n := (Finset.mem_filter.mp hn).2
      have hpos : 0 < sc t n - sc t k := by linarith
      rwa [hdiff] at hpos
    · intro hpos
      have hpos' : 0 < sc t n - sc t k := by rwa [hdiff]
      apply Finset.mem_filter.mpr
      exact ⟨hnI, by linarith⟩
  have hAt_ne_of_between : ∀ {t u x : ℝ}, x ∈ X → x < t → u < x → At t ≠ At u := by
    intro t u x hxX hxt hux
    rw [hmemX] at hxX
    rcases hxX with ⟨i, hiI, hbi, hxi⟩
    have hmemt := hmem_At_of_b (t := t) (i := i) (x := x) hiI hbi hxi
    have hmemu := hmem_At_of_b (t := u) (i := i) (x := x) hiI hbi hxi
    intro hAtEq
    have hmem_eq : i ∈ At t ↔ i ∈ At u := by rw [hAtEq]
    rw [hmemt, hmemu] at hmem_eq
    have hpos1 : 0 < t - x := by linarith
    have hneg2 : u - x < 0 := by linarith
    rcases lt_or_gt_of_ne hbi with hlt | hgt
    · have hleft_neg : (b i - b k) * (t - x) < 0 := by
        have : b i - b k < 0 := by linarith
        exact mul_neg_of_neg_of_pos this hpos1
      have hright_pos : 0 < (b i - b k) * (u - x) := by
        have : b i - b k < 0 := by linarith
        exact mul_pos_of_neg_of_neg this hneg2
      exact (not_lt_of_gt hleft_neg) (hmem_eq.mpr hright_pos)
    · have hleft_pos : 0 < (b i - b k) * (t - x) := by
        have : 0 < b i - b k := by linarith
        exact mul_pos this hpos1
      have hright_neg : (b i - b k) * (u - x) < 0 := by
        have : 0 < b i - b k := by linarith
        exact mul_neg_of_pos_of_neg this hneg2
      exact (not_lt_of_gt hright_neg) (hmem_eq.mp hleft_pos)
  have hback_all : ∀ {t u : ℝ}, t ∉ X → u ∉ X →
      X.filter (fun x => x < t) = X.filter (fun x => x < u) →
      ∀ i, i ∈ At t → i ∈ At u := by
    intro t u htX huX hfilt i hi
    have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
    by_cases hbi : b i = b k
    · have hscore_t : sc t i - sc t k = a i - a k := by
        dsimp only [sc]; rw [hbi]; ring
      have hscore_u : sc u i - sc u k = a i - a k := by
        dsimp only [sc]; rw [hbi]; ring
      have hmemt : sc t k < sc t i := (Finset.mem_filter.mp hi).2
      have hposa : 0 < a i - a k := by linarith
      apply Finset.mem_filter.mpr
      refine ⟨hiI, ?_⟩
      linarith
    · let xi := (a i - a k) / (b k - b i)
      have hxiX : xi ∈ X := by
        rw [hmemX]
        exact ⟨i, hiI, hbi, rfl⟩
      have hxi_iff : xi < t ↔ xi < u := by
        have hf := congrArg (fun s : Finset ℝ => xi ∈ s) hfilt
        simpa [Finset.mem_filter, hxiX] using hf
      have hti : t ≠ xi := by
        intro h
        apply htX
        rw [h]
        exact hxiX
      have hui : u ≠ xi := by
        intro h
        apply huX
        rw [h]
        exact hxiX
      rcases lt_or_gt_of_ne hbi with hcneg_raw | hcpos_raw
      · have hcneg : b i - b k < 0 := by linarith
        have hmem_neg : ∀ z : ℝ, i ∈ At z ↔ z < xi := by
          intro z
          rw [hmem_At_of_b (t := z) (i := i) (x := xi) (n := i) hiI hbi rfl]
          rw [mul_pos_iff]
          constructor
          · rintro (⟨hpos, _⟩ | ⟨hneg, hneg2⟩)
            · linarith
            · linarith
          · intro hz
            exact Or.inr ⟨hcneg, by linarith⟩
        have hltu : u < xi := by
          have htz : t < xi := (hmem_neg t).mp hi
          have hnot : ¬ xi < t := not_lt_of_gt htz
          have hnotu : ¬ xi < u := by
            intro hxu
            exact hnot (hxi_iff.mpr hxu)
          exact lt_of_le_of_ne (le_of_not_gt hnotu) hui
        exact (hmem_neg u).mpr hltu
      · have hcpos : 0 < b i - b k := by linarith
        have hmem_pos : ∀ z : ℝ, i ∈ At z ↔ xi < z := by
          intro z
          rw [hmem_At_of_b (t := z) (i := i) (x := xi) (n := i) hiI hbi rfl]
          rw [mul_pos_iff_of_pos_left hcpos]
          constructor <;> intro h <;> linarith
        have hxt : xi < t := (hmem_pos t).mp hi
        exact (hmem_pos u).mpr (hxi_iff.mp hxt)
  have hAt_eq_iff : ∀ {t u : ℝ}, t ∉ X → u ∉ X →
      (At t = At u ↔ X.filter (fun x => x < t) = X.filter (fun x => x < u)) := by
    intro t u htX huX
    constructor
    · intro hAt
      ext x
      constructor
      · intro hx
        have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
        have hxt : x < t := (Finset.mem_filter.mp hx).2
        apply Finset.mem_filter.mpr
        refine ⟨hxX, ?_⟩
        by_contra hnotlt
        have hux : u < x := by
          have huxle : u ≤ x := le_of_not_gt hnotlt
          have hune : u ≠ x := by
            intro h
            apply huX
            rw [h]
            exact hxX
          exact lt_of_le_of_ne huxle hune
        exact (hAt_ne_of_between hxX hxt hux) hAt
      · intro hx
        have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
        have hxu : x < u := (Finset.mem_filter.mp hx).2
        apply Finset.mem_filter.mpr
        refine ⟨hxX, ?_⟩
        by_contra hnotlt
        have htx : t < x := by
          have htxle : t ≤ x := le_of_not_gt hnotlt
          have htne : t ≠ x := by
            intro h
            apply htX
            rw [h]
            exact hxX
          exact lt_of_le_of_ne htxle htne
        exact (hAt_ne_of_between hxX hxu htx) hAt.symm
    · intro hfilt
      ext i
      constructor
      · exact hback_all htX huX hfilt i
      · intro hi
        exact hback_all huX htX hfilt.symm i hi
  have hmemC : ∀ {J B : Finset ℕ}, B ∈ C J ↔
      B ⊆ J ∧ ∃ t p : ℝ, B = J.filter fun i => p < sc t i := by
    intro J B
    dsimp only [C, sc]
    simp only [Finset.mem_filter, Finset.mem_powerset]
  have hgap : ∀ {J B : Finset ℕ} {t p : ℝ},
      B = J.filter (fun i => p < sc t i) →
      ∃ ε > 0,
        (∀ i ∈ B, p + ε < sc t i) ∧
        (∀ i ∈ J, i ∉ B → sc t i < p + ε) := by
    intro J B t p hB
    have hpos : ∀ i ∈ B, p < sc t i := by
      intro i hi
      have hi' : i ∈ J ∧ p < sc t i := by
        rw [hB] at hi
        exact Finset.mem_filter.mp hi
      exact hi'.2
    obtain ⟨ε, hεpos, hε⟩ := exists_pos_forall_lt B hpos
    refine ⟨ε, hεpos, hε, ?_⟩
    intro i hiJ hiB
    have hnot : ¬ p < sc t i := by
      intro hp
      have : i ∈ J.filter (fun i => p < sc t i) :=
        Finset.mem_filter.mpr ⟨hiJ, hp⟩
      rw [← hB] at this
      exact hiB this
    linarith
  let Good : ℝ → ℝ → Finset ℕ → Prop := fun t p A =>
    (∀ i ∈ A, p < sc t i) ∧ (∀ i ∈ I, i ∉ A → sc t i < p)
  have hgood_old : ∀ {A : Finset ℕ} {t p : ℝ},
      A ⊆ I → A = (insert k I).filter (fun i => p < sc t i) →
      ∃ p' : ℝ, Good t p' A ∧ sc t k < p' := by
    intro A t p hAI hA
    obtain ⟨ε, hεpos, hεA, hεJ⟩ := hgap (J := insert k I) (B := A) (t := t) (p := p) hA
    refine ⟨p + ε, ?_, ?_⟩
    · constructor
      · intro i hi
        exact hεA i hi
      · intro i hiI hiA
        exact hεJ i (Finset.mem_insert_of_mem hiI) hiA
    · have hkA : k ∉ A := by
        intro hk
        exact hkI (hAI hk)
      exact hεJ k (Finset.mem_insert_self k I) hkA
  have hgood_new : ∀ {A : Finset ℕ} {t p : ℝ},
      A ⊆ I → A ∪ {k} = (insert k I).filter (fun i => p < sc t i) →
      ∃ p' : ℝ, Good t p' A ∧ p' < sc t k := by
    intro A t p hAI hA
    let B := A ∪ {k}
    have hB : B = (insert k I).filter (fun i => p < sc t i) := hA
    obtain ⟨ε, hεpos, hεB, hεJ⟩ := hgap (J := insert k I) (B := B) (t := t) (p := p) hB
    refine ⟨p + ε, ?_, ?_⟩
    · constructor
      · intro i hi
        exact hεB i (Finset.mem_union_left _ hi)
      · intro i hiI hiA
        have hiB : i ∉ B := by
          intro h
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hiA h1
          · have : i = k := Finset.mem_singleton.mp h2
            exact hkI (this ▸ hiI)
        exact hεJ i (Finset.mem_insert_of_mem hiI) hiB
    · have hkB : k ∈ B := Finset.mem_union_right _ (Finset.mem_singleton_self k)
      exact hεB k hkB
  let CI := C I
  let CIk := C (insert k I)
  let S0 := CI.filter (fun A => A ∈ CIk)
  let S1 := CI.filter (fun A => A ∪ {k} ∈ CIk)
  let L := S0 ∩ S1
  have hL_char : ∀ A : Finset ℕ,
      A ∈ L ↔ A ∈ CI ∧ A ∈ CIk ∧ A ∪ {k} ∈ CIk := by
    intro A
    simp only [L, S0, S1, Finset.mem_inter, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1.1, h.1.2, h.2.2⟩
    · intro h
      exact ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩
  have hL_to_At : ∀ A : Finset ℕ, A ∈ L → ∃ t : ℝ, t ∉ X ∧ A = At t := by
    intro A hAL
    rcases (hL_char A).mp hAL with ⟨hACI, hACIk, hACIk'⟩
    have hAI : A ⊆ I := (hmemC.mp hACI).1
    obtain ⟨hAsub1, t1, p1, hAeq1⟩ := hmemC.mp hACIk
    obtain ⟨hAsub2, t2, p2, hAeq2⟩ := hmemC.mp hACIk'
    obtain ⟨p1', hgood1, hk1⟩ := hgood_old (A := A) (t := t1) (p := p1) hAI hAeq1
    obtain ⟨p2', hgood2, hk2⟩ := hgood_new (A := A) (t := t2) (p := p2) hAI hAeq2
    let h1 : ℝ := p1' - sc t1 k
    have h1h2 : p2' - sc t2 k < 0 := by linarith [hk2]
    let h2 : ℝ := p2' - sc t2 k
    have h1pos : 0 < h1 := by dsimp only [h1]; linarith [hk1]
    have h2neg : h2 < 0 := by dsimp only [h2]; exact h1h2
    let s : ℝ := h1 / (h1 - h2)
    have hden : 0 < h1 - h2 := by linarith
    have hs0 : 0 < s := by
      dsimp only [s]
      exact div_pos h1pos hden
    have hs1 : s < 1 := by
      dsimp only [s]
      rw [div_lt_one hden]
      linarith
    let t : ℝ := (1 - s) * t1 + s * t2
    let p : ℝ := (1 - s) * p1' + s * p2'
    have hsc_comb : ∀ i : ℕ, sc t i = (1 - s) * sc t1 i + s * sc t2 i := by
      intro i
      dsimp only [sc, t]
      ring
    have hzero : (1 - s) * h1 + s * h2 = 0 := by
      dsimp only [s]
      field_simp [hden.ne']
      ring
    have hp_sk : p = sc t k := by
      have hcomb : p - sc t k = (1 - s) * h1 + s * h2 := by
        dsimp only [p, h1, h2]
        rw [hsc_comb k]
        ring
      have hsub : p - sc t k = 0 := by rw [hcomb, hzero]
      exact sub_eq_zero.mp hsub
    have hGood_tp : Good t p A := by
      constructor
      · intro i hiA
        have h1i : p1' < sc t1 i := hgood1.1 i hiA
        have h2i : p2' < sc t2 i := hgood2.1 i hiA
        have hα : 0 < 1 - s := by linarith
        have hb1 := mul_lt_mul_of_pos_left h1i hα
        have hb2 := mul_lt_mul_of_pos_left h2i hs0
        have hcomb : p < (1 - s) * sc t1 i + s * sc t2 i := by
          dsimp only [p]
          linarith
        rw [hsc_comb i]
        exact hcomb
      · intro i hiI hiA
        have h1i : sc t1 i < p1' := hgood1.2 i hiI hiA
        have h2i : sc t2 i < p2' := hgood2.2 i hiI hiA
        have hα : 0 < 1 - s := by linarith
        have hb1 := mul_lt_mul_of_pos_left h1i hα
        have hb2 := mul_lt_mul_of_pos_left h2i hs0
        have hcomb : (1 - s) * sc t1 i + s * sc t2 i < p := by
          dsimp only [p]
          linarith
        rw [hsc_comb i]
        exact hcomb
    have htX : t ∉ X := by
      intro htXmem
      rw [hmemX] at htXmem
      rcases htXmem with ⟨i, hiI, hbi, hxi⟩
      have hdiff := hscore_sub (i := i) t hbi
      rw [hxi] at hdiff
      have hsub0 : t - t = 0 := by ring
      rw [hsub0, mul_zero] at hdiff
      have heq : sc t i = sc t k := by linarith
      by_cases hiA : i ∈ A
      · have hlt := hGood_tp.1 i hiA
        rw [heq, ← hp_sk] at hlt
        exact lt_irrefl p hlt
      · have hlt := hGood_tp.2 i hiI hiA
        rw [heq, ← hp_sk] at hlt
        exact lt_irrefl p hlt
    have hAAt : A = At t := by
      ext i
      constructor
      · intro hiA
        have hiI : i ∈ I := hAI hiA
        apply Finset.mem_filter.mpr
        refine ⟨hiI, ?_⟩
        have hlt := hGood_tp.1 i hiA
        rw [← hp_sk]
        exact hlt
      · intro hiAt
        have hiI : i ∈ I := (Finset.mem_filter.mp hiAt).1
        have hlt : sc t k < sc t i := (Finset.mem_filter.mp hiAt).2
        by_contra hiA
        have hgt := hGood_tp.2 i hiI hiA
        rw [← hp_sk] at hlt
        linarith
    exact ⟨t, htX, hAAt⟩
  have hAt_to_L : ∀ {A : Finset ℕ} {t : ℝ}, t ∉ X → A = At t → A ∈ L := by
    intro A t htX hA
    have hAt_sub_I : At t ⊆ I := by
      intro i hi
      exact (Finset.mem_filter.mp hi).1
    have hAI : A ⊆ I := by
      rw [hA]
      exact hAt_sub_I
    let p : ℝ := sc t k
    have hGood : Good t p A := by
      constructor
      · intro i hiA
        have hiAt : i ∈ At t := by rw [← hA]; exact hiA
        have hlt : sc t k < sc t i := (Finset.mem_filter.mp hiAt).2
        dsimp only [p]
        exact hlt
      · intro i hiI hiA
        have hnotAt : i ∉ At t := by rw [← hA]; exact hiA
        have hnotlt : ¬ sc t k < sc t i := by
          intro hlt
          exact hnotAt (Finset.mem_filter.mpr ⟨hiI, hlt⟩)
        have hne : sc t i ≠ sc t k := by
          intro heq
          by_cases hbi : b i = b k
          · have ha_ne : a i ≠ a k := by
              rcases hdist i hiI with h | h
              · exact h
              · exact False.elim (h hbi)
            have hdiff : sc t i - sc t k = a i - a k := by
              dsimp only [sc]; rw [hbi]; ring
            have hzero : a i - a k = 0 := by
              rw [← hdiff]
              linarith
            exact ha_ne (sub_eq_zero.mp hzero)
          · let xi := (a i - a k) / (b k - b i)
            have hxiX : xi ∈ X := by
              rw [hmemX]
              exact ⟨i, hiI, hbi, rfl⟩
            have hdiff := hscore_sub (i := i) t hbi
            have hzero : (b i - b k) * (t - xi) = 0 := by
              rw [← hdiff]
              linarith
            rcases mul_eq_zero.mp hzero with hb0 | ht0
            · exact hbi (sub_eq_zero.mp hb0)
            · have htx : t = xi := sub_eq_zero.mp ht0
              exact htX (htx ▸ hxiX)
        have hle : sc t i ≤ sc t k := le_of_not_gt hnotlt
        have hlt : sc t i < sc t k := by
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exact False.elim (hne h)
        dsimp only [p]
        exact hlt
    have hACI : A ∈ CI := by
      rw [hmemC]
      refine ⟨hAI, t, p, ?_⟩
      rw [hA]
    have hACIk : A ∈ CIk := by
      rw [hmemC]
      refine ⟨?_, t, p, ?_⟩
      · intro i hi
        exact Finset.mem_insert_of_mem (hAI hi)
      · rw [hA, Finset.filter_insert]
        have hnot : ¬ p < sc t k := by
          dsimp only [p]
          exact lt_irrefl _
        rw [ite_eq_right hnot]
    have hmargin : ∃ ε > 0, ∀ i ∈ I, i ∉ A → sc t i < p - ε := by
      let B := I \ A
      have hpos : ∀ i ∈ B, 0 < p - sc t i := by
        intro i hiB
        have hiI : i ∈ I := (Finset.mem_sdiff.mp hiB).1
        have hiA : i ∉ A := (Finset.mem_sdiff.mp hiB).2
        have := hGood.2 i hiI hiA
        linarith
      obtain ⟨ε, hεpos, hε⟩ := exists_pos_forall_lt B hpos
      refine ⟨ε, hεpos, ?_⟩
      intro i hiI hiA
      have hiB : i ∈ B := Finset.mem_sdiff.mpr ⟨hiI, hiA⟩
      have := hε i hiB
      linarith
    obtain ⟨ε, hεpos, hε⟩ := hmargin
    have hnew : A ∪ {k} ∈ CIk := by
      rw [hmemC]
      refine ⟨?_, t, p - ε / 2, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with hiA | hik
        · exact Finset.mem_insert_of_mem (hAI hiA)
        · have hik' : i = k := Finset.mem_singleton.mp hik
          rw [hik']
          exact Finset.mem_insert_self k I
      · ext i
        constructor
        · intro hi
          rcases Finset.mem_union.mp hi with hiA | hik
          · have hiI := hAI hiA
            have hlt : p - ε / 2 < sc t i := by
              have := hGood.1 i hiA
              linarith
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hiI, hlt⟩
          · have hik' : i = k := Finset.mem_singleton.mp hik
            subst i
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_insert_self k I, ?_⟩
            dsimp only [p]
            linarith
        · intro hi
          have hiIns : i ∈ insert k I := (Finset.mem_filter.mp hi).1
          have hlt : p - ε / 2 < sc t i := (Finset.mem_filter.mp hi).2
          rcases Finset.mem_insert.mp hiIns with hik | hiI
          · rw [hik]
            exact Finset.mem_union_right _ (Finset.mem_singleton_self k)
          · by_cases hiA : i ∈ A
            · exact Finset.mem_union_left _ hiA
            · have hlt2 := hε i hiI hiA
              have : sc t i < p - ε / 2 := by linarith
              linarith
    exact (hL_char A).mpr ⟨hACI, hACIk, hnew⟩
  have hL_count : L.card = X.card + 1 := by
    let tOf : (A : Finset ℕ) → A ∈ L → ℝ :=
      fun A hA => Classical.choose (hL_to_At A hA)
    have htOf : ∀ (A : Finset ℕ) (hA : A ∈ L),
        tOf A hA ∉ X ∧ A = At (tOf A hA) := by
      intro A hA
      exact Classical.choose_spec (hL_to_At A hA)
    have hbij : L.card = (downSets X).card := by
      refine Finset.card_bij
        (s := L) (t := downSets X)
        (fun (A : Finset ℕ) (hA : A ∈ L) =>
          X.filter (fun x => x < tOf A hA))
        ?hi ?hinj ?hsurj
      · intro A hA
        simp only [downSets]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · intro x hx
          exact (Finset.mem_filter.mp hx).1
        · intro x hxX hxnot y hy
          have hyt : y < tOf A hA := (Finset.mem_filter.mp hy).2
          have hxnotlt : ¬ x < tOf A hA := by
            intro hxlt
            exact hxnot (Finset.mem_filter.mpr ⟨hxX, hxlt⟩)
          have hle : tOf A hA ≤ x := le_of_not_gt hxnotlt
          linarith
      · intro A hA A' hA' hEq
        have ht := htOf A hA
        have ht' := htOf A' hA'
        have hAtEq : At (tOf A hA) = At (tOf A' hA') :=
          (hAt_eq_iff ht.1 ht'.1).mpr hEq
        exact ht.2.trans (hAtEq.trans ht'.2.symm)
      · intro S hS
        have hS' := Finset.mem_filter.mp hS
        have hSX : S ⊆ X := Finset.mem_powerset.mp hS'.1
        have hdown := hS'.2
        obtain ⟨t, htX, hfilter⟩ := exists_point_of_lower hSX hdown
        let A : Finset ℕ := At t
        have hA : A ∈ L := hAt_to_L (A := A) (t := t) htX rfl
        refine ⟨A, hA, ?_⟩
        have ht := htOf A hA
        have hAtEq : At (tOf A hA) = At t := by
          rw [← ht.2]
        have hfiltEq := (hAt_eq_iff ht.1 htX).mp hAtEq
        exact hfiltEq.trans hfilter
    rw [hbij, card_downSets]
  have hlift : ∀ A ∈ CI, A ∈ CIk ∨ A ∪ {k} ∈ CIk := by
    intro A hA
    obtain ⟨hAI, t, p, hAeq⟩ := hmemC.mp hA
    have hfilter_eq : (insert k I).filter (fun i => p < sc t i) =
        if p < sc t k then insert k A else A := by
      rw [Finset.filter_insert, hAeq]
    by_cases hpk : p < sc t k
    · right
      rw [hmemC]
      refine ⟨?_, t, p, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with hiA | hik
        · exact Finset.mem_insert_of_mem (hAI hiA)
        · have hik' : i = k := Finset.mem_singleton.mp hik
          rw [hik']
          exact Finset.mem_insert_self k I
      · rw [hfilter_eq, ite_eq_left hpk]
        exact Finset.union_singleton k A
    · left
      rw [hmemC]
      refine ⟨?_, t, p, ?_⟩
      · intro i hi
        exact Finset.mem_insert_of_mem (hAI hi)
      · rw [hfilter_eq, ite_eq_right hpk]
  have hS0S1_union : S0 ∪ S1 = CI := by
    apply Finset.Subset.antisymm
    · intro A hA
      rcases Finset.mem_union.mp hA with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro A hA
      rcases hlift A hA with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, h⟩)
  have hCIk_eq : CIk = S0 ∪ S1.image (fun A => A ∪ {k}) := by
    apply Finset.Subset.antisymm
    · intro B hB
      have hBsub : B ⊆ insert k I := (hmemC.mp hB).1
      obtain ⟨_, t, p, hBeq⟩ := hmemC.mp hB
      by_cases hkB : k ∈ B
      · let A := B.erase k
        have hA_CI : A ∈ CI := by
          rw [hmemC]
          refine ⟨?_, t, p, ?_⟩
          · intro i hi
            have hiB : i ∈ B := (Finset.mem_erase.mp hi).2
            have hik : i ≠ k := (Finset.mem_erase.mp hi).1
            have hiIns := hBsub hiB
            rcases Finset.mem_insert.mp hiIns with h | h
            · exact False.elim (hik h)
            · exact h
          · ext i
            constructor
            · intro hi
              have hiB : i ∈ B := (Finset.mem_erase.mp hi).2
              have hik : i ≠ k := (Finset.mem_erase.mp hi).1
              have hiIns := hBsub hiB
              rcases Finset.mem_insert.mp hiIns with h | hiI
              · exact False.elim (hik h)
              · have hiFilt : i ∈ (insert k I).filter (fun i => p < sc t i) := by
                  rw [← hBeq]
                  exact hiB
                exact Finset.mem_filter.mpr ⟨hiI, (Finset.mem_filter.mp hiFilt).2⟩
            · intro hi
              have hiI := (Finset.mem_filter.mp hi).1
              have hlt := (Finset.mem_filter.mp hi).2
              have hiIns : i ∈ insert k I := Finset.mem_insert_of_mem hiI
              have hiFilt : i ∈ (insert k I).filter (fun i => p < sc t i) :=
                Finset.mem_filter.mpr ⟨hiIns, hlt⟩
              have hiB : i ∈ B := by
                rw [hBeq]
                exact hiFilt
              have hik : i ≠ k := by
                intro h
                subst i
                exact hkI hiI
              exact Finset.mem_erase.mpr ⟨hik, hiB⟩
        have hAB : A ∪ {k} = B := by
          dsimp only [A]
          rw [Finset.union_singleton, Finset.insert_erase hkB]
        have hA_S1 : A ∈ S1 := by
          apply Finset.mem_filter.mpr
          refine ⟨hA_CI, ?_⟩
          rw [hAB]
          exact hB
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨A, hA_S1, hAB⟩
      · have hB_sub_I : B ⊆ I := by
          intro i hi
          have hiIns := hBsub hi
          rcases Finset.mem_insert.mp hiIns with h | h
          · exact False.elim (hkB (h ▸ hi))
          · exact h
        have hB_CI : B ∈ CI := by
          rw [hmemC]
          refine ⟨hB_sub_I, t, p, ?_⟩
          rw [hBeq, Finset.filter_insert]
          have hnot : ¬ p < sc t k := by
            intro hlt
            have hkFilt : k ∈ (insert k I).filter (fun i => p < sc t i) :=
              Finset.mem_filter.mpr ⟨Finset.mem_insert_self k I, hlt⟩
            have hkB' : k ∈ B := by
              rw [hBeq]
              exact hkFilt
            exact hkB hkB'
          rw [ite_eq_right hnot]
        apply Finset.mem_union_left
        exact Finset.mem_filter.mpr ⟨hB_CI, hB⟩
    · intro B hB
      rcases Finset.mem_union.mp hB with h0 | h1
      · exact (Finset.mem_filter.mp h0).2
      · rcases Finset.mem_image.mp h1 with ⟨A, hA1, hAB⟩
        have hAunion : A ∪ {k} ∈ CIk := (Finset.mem_filter.mp hA1).2
        rw [← hAB]
        exact hAunion
  have hdisj : Disjoint S0 (S1.image (fun A => A ∪ {k})) := by
    rw [Finset.disjoint_left]
    intro B hB0 hB1
    have hB_CI : B ∈ CI := (Finset.mem_filter.mp hB0).1
    have hBsubI : B ⊆ I := (hmemC.mp hB_CI).1
    have hknotB : k ∉ B := by
      intro hk
      exact hkI (hBsubI hk)
    rcases Finset.mem_image.mp hB1 with ⟨A, hA1, hAB⟩
    have hAk : k ∈ A ∪ {k} :=
      Finset.mem_union_right _ (Finset.mem_singleton_self k)
    have hkBeq : k ∈ B := hAB ▸ hAk
    exact hknotB hkBeq
  have hSk_card : (S1.image (fun A => A ∪ {k})).card = S1.card := by
    apply Finset.card_image_of_injOn
    intro A hA A' hA' hEq
    have hA_CI : A ∈ CI := (Finset.mem_filter.mp hA).1
    have hA'_CI : A' ∈ CI := (Finset.mem_filter.mp hA').1
    have hAsubI : A ⊆ I := (hmemC.mp hA_CI).1
    have hA'subI : A' ⊆ I := (hmemC.mp hA'_CI).1
    have hkA : k ∉ A := by
      intro hk
      exact hkI (hAsubI hk)
    have hkA' : k ∉ A' := by
      intro hk
      exact hkI (hA'subI hk)
    have hErase := congrArg (fun S : Finset ℕ => S.erase k) hEq
    simpa [Finset.union_singleton, Finset.erase_insert hkA,
      Finset.erase_insert hkA'] using hErase
  have hCIk_card : CIk.card = CI.card + L.card := by
    have hcard_union : CIk.card = S0.card + (S1.image (fun A => A ∪ {k})).card := by
      rw [hCIk_eq, Finset.card_union_of_disjoint hdisj]
    have hIE := Finset.card_union_add_card_inter S0 S1
    rw [hS0S1_union] at hIE
    have hL : L = S0 ∩ S1 := rfl
    calc
      CIk.card = S0.card + S1.card := by rw [hcard_union, hSk_card]
      _ = CI.card + L.card := by
        rw [hL]
        exact hIE.symm
  change CIk.card = CI.card + 1 + X.card
  rw [hCIk_card, hL_count]
  omega
