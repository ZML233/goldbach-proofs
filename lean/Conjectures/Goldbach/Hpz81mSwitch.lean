import Mathlib

namespace Hpz81mSwitchAux

private def adj (p q : ℤ) (x y : ℤ) : Prop :=
  x ≠ y ∧ (x + y = p ∨ x + y = q)

private lemma adj_symm (p q x y : ℤ) (h : adj p q x y) : adj p q y x :=
  ⟨h.1.symm, h.2.imp (fun h1 => by omega) (fun h2 => by omega)⟩

private def reach (p q : ℤ) (S : Finset ℤ) (x y : ℤ) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ adj p q u v) x y

private lemma reach_symm (p q : ℤ) (S : Finset ℤ) {x y : ℤ} (h : reach p q S x y) :
    reach p q S y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, adj_symm p q _ _ hstep.2.2⟩ ih

private noncomputable def comp (p q : ℤ) (S : Finset ℤ) (x : ℤ) : Finset ℤ := by
  classical exact S.filter fun y => reach p q S x y

private lemma mem_comp_self (p q : ℤ) (S : Finset ℤ) {x : ℤ} (hx : x ∈ S) :
    x ∈ comp p q S x := by
  classical
  exact Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩

private lemma comp_subset (p q : ℤ) (S : Finset ℤ) (x : ℤ) : comp p q S x ⊆ S := by
  classical
  exact Finset.filter_subset _ _

private lemma comp_eq_of_mem (p q : ℤ) (S : Finset ℤ) {x y : ℤ} (hy : y ∈ comp p q S x) :
    comp p q S y = comp p q S x := by
  classical
  have hxy : reach p q S x y := (Finset.mem_filter.mp hy).2
  ext z
  simp only [comp, Finset.mem_filter]
  constructor
  · rintro ⟨hz, hyz⟩
    exact ⟨hz, hxy.trans hyz⟩
  · rintro ⟨hz, hxz⟩
    exact ⟨hz, (reach_symm p q S hxy).trans hxz⟩

private lemma comp_closed (p q : ℤ) (S : Finset ℤ) {x u v : ℤ}
    (hu : u ∈ comp p q S x) (hv : v ∈ S) (huv : adj p q u v) : v ∈ comp p q S x := by
  classical
  rcases Finset.mem_filter.mp hu with ⟨huS, hxu⟩
  exact Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.tail hxu ⟨huS, hv, huv⟩⟩

private lemma comp_connected (p q : ℤ) (S : Finset ℤ) {x : ℤ} :
    let C := comp p q S x
    ∀ T ⊆ C, T.Nonempty → (C \ T).Nonempty →
      ∃ u ∈ T, ∃ v ∈ C \ T, adj p q u v := by
  classical
  intro C T hTC ⟨a, haT⟩ ⟨b, hbCT⟩
  have haC : a ∈ C := hTC haT
  have hbC : b ∈ C := (Finset.mem_sdiff.mp hbCT).1
  have hab : reach p q S a b :=
    (reach_symm p q S (Finset.mem_filter.mp haC).2).trans (Finset.mem_filter.mp hbC).2
  have hwalk : ∀ y, reach p q S a y → y ∈ C \ T → ∃ u ∈ T, ∃ v ∈ C \ T, adj p q u v := by
    intro y hray
    induction hray with
    | refl =>
      intro haCT
      exact False.elim ((Finset.mem_sdiff.mp haCT).2 haT)
    | @tail u v hrau hstep ih =>
      intro hvCT
      have huC : u ∈ C := by
        have hxu : reach p q S x u := (Finset.mem_filter.mp haC).2.trans hrau
        exact Finset.mem_filter.mpr ⟨hstep.1, hxu⟩
      by_cases huT : u ∈ T
      · exact ⟨u, huT, v, hvCT, hstep.2.2⟩
      · exact ih (Finset.mem_sdiff.mpr ⟨huC, huT⟩)
  exact hwalk b hab hbCT

private noncomputable def compMins (p q : ℤ) (S : Finset ℤ) : Finset ℤ := by
  classical exact S.filter fun m => ∀ y ∈ comp p q S m, m ≤ y

private lemma compMins_disjoint (p q : ℤ) (S : Finset ℤ) {m₁ m₂ : ℤ}
    (hm₁ : m₁ ∈ compMins p q S) (hm₂ : m₂ ∈ compMins p q S) (hne : m₁ ≠ m₂) :
    Disjoint (comp p q S m₁) (comp p q S m₂) := by
  classical
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  have heq1 : comp p q S z = comp p q S m₁ := comp_eq_of_mem p q S hz₁
  have heq2 : comp p q S z = comp p q S m₂ := comp_eq_of_mem p q S hz₂
  have h12 : comp p q S m₁ = comp p q S m₂ := heq1.symm.trans heq2
  have hm₁_mem : m₁ ∈ comp p q S m₂ := h12 ▸ mem_comp_self p q S (Finset.mem_filter.mp hm₁).1
  have hm₂_mem : m₂ ∈ comp p q S m₁ := h12.symm ▸ mem_comp_self p q S (Finset.mem_filter.mp hm₂).1
  have hle1 : m₁ ≤ m₂ := (Finset.mem_filter.mp hm₁).2 m₂ hm₂_mem
  have hle2 : m₂ ≤ m₁ := (Finset.mem_filter.mp hm₂).2 m₁ hm₁_mem
  exact hne (le_antisymm hle1 hle2)

private lemma biUnion_compMins (p q : ℤ) (S : Finset ℤ) :
    (compMins p q S).biUnion (comp p q S) = S := by
  classical
  ext z
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨m, _, hzm⟩
    exact comp_subset p q S m hzm
  · intro hzS
    have hne : (comp p q S z).Nonempty := ⟨z, mem_comp_self p q S hzS⟩
    let m : ℤ := (comp p q S z).min' hne
    have hm_in : m ∈ comp p q S z := Finset.min'_mem _ hne
    have hcm_eq : comp p q S m = comp p q S z := comp_eq_of_mem p q S hm_in
    refine ⟨m, ?_, hcm_eq.symm ▸ mem_comp_self p q S hzS⟩
    refine Finset.mem_filter.mpr ⟨comp_subset p q S z hm_in, fun y hy => ?_⟩
    rw [hcm_eq] at hy
    exact Finset.min'_le _ y hy

private noncomputable def compList (p q : ℤ) (S : Finset ℤ) : List (Finset ℤ) := by
  classical exact ((compMins p q S).sort (· ≤ ·)).map (comp p q S)

private lemma compList_get_mem (p q : ℤ) (S : Finset ℤ) (i : ℕ) (hi : i < (compList p q S).length) :
    ∃ m ∈ compMins p q S, (compList p q S)[i] = comp p q S m := by
  classical
  have hi' : i < ((compMins p q S).sort (· ≤ ·)).length := by
    simpa [compList] using hi
  let m := ((compMins p q S).sort (· ≤ ·))[i]
  have hm : m ∈ compMins p q S := by
    rw [← Finset.mem_sort (r := (· ≤ ·))]
    exact List.getElem_mem hi'
  exact ⟨m, hm, by simp [compList, m]⟩

private lemma compList_disjoint (p q : ℤ) (S : Finset ℤ) {i j : ℕ}
    (hi : i < (compList p q S).length) (hj : j < (compList p q S).length) (hne : i ≠ j) :
    Disjoint (compList p q S)[i] (compList p q S)[j] := by
  classical
  have hi' : i < ((compMins p q S).sort (· ≤ ·)).length := by simpa [compList] using hi
  have hj' : j < ((compMins p q S).sort (· ≤ ·)).length := by simpa [compList] using hj
  have hnodup : ((compMins p q S).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hm_ne : ((compMins p q S).sort (· ≤ ·))[i] ≠ ((compMins p q S).sort (· ≤ ·))[j] := by
    intro heq
    exact hne ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  have hm₁ : ((compMins p q S).sort (· ≤ ·))[i] ∈ compMins p q S := by
    rw [← Finset.mem_sort (r := (· ≤ ·))]; exact List.getElem_mem hi'
  have hm₂ : ((compMins p q S).sort (· ≤ ·))[j] ∈ compMins p q S := by
    rw [← Finset.mem_sort (r := (· ≤ ·))]; exact List.getElem_mem hj'
  simpa [compList] using compMins_disjoint p q S hm₁ hm₂ hm_ne

private lemma comp_balance (p q : ℤ) (A B : Finset ℤ) (hdisj : Disjoint A B)
    (hconn : ∀ T ⊆ A ∪ B, T.Nonempty → ((A ∪ B) \ T).Nonempty →
      ∃ u ∈ T, ∃ v ∈ (A ∪ B) \ T, adj p q u v)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ adj p q x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ adj p q x y)
    (hne : (A ∪ B).Nonempty) :
    ((B.card : ℤ) - (A.card : ℤ)) = -1 ∨
    ((B.card : ℤ) - (A.card : ℤ)) = 0 ∨
    ((B.card : ℤ) - (A.card : ℤ)) = 1 := by
  classical
  let C : Finset ℤ := A ∪ B
  let E : Finset (ℤ × ℤ) := (A ×ˢ B).filter fun e => adj p q e.1 e.2
  have hspan : ∀ n : ℕ, 1 ≤ n → n ≤ C.card →
      ∃ (T : Finset ℤ) (E' : Finset (ℤ × ℤ)),
        T ⊆ C ∧ T.card = n ∧ E' ⊆ E ∧
        (∀ e ∈ E', e.1 ∈ T ∧ e.2 ∈ T) ∧
        E'.card + 1 = n := by
    intro n
    induction n with
    | zero => intro h1; omega
    | succ n ih =>
      intro _ hle
      by_cases hn0 : n = 0
      · subst hn0
        rcases hne with ⟨v₀, hv₀⟩
        refine ⟨{v₀}, ∅, Finset.singleton_subset_iff.mpr hv₀, Finset.card_singleton v₀,
          Finset.empty_subset _, by simp, by simp⟩
      · have hn1 : 1 ≤ n := by omega
        rcases ih hn1 (by omega) with ⟨T, E', hTC, hTcard, hE'E, hE'T, hE'card⟩
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        have hCTne : (C \ T).Nonempty := by
          refine Finset.card_pos.mp ?_
          rw [Finset.card_sdiff_of_subset hTC]
          omega
        rcases hconn T hTC hTne hCTne with ⟨u, huT, v, hvCT, huv⟩
        have huC : u ∈ C := hTC huT
        have hvC : v ∈ C := (Finset.mem_sdiff.mp hvCT).1
        have hv_notT : v ∉ T := (Finset.mem_sdiff.mp hvCT).2
        have hcross : (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B) := by
          rcases Finset.mem_union.mp huC with huA | huB <;>
          rcases Finset.mem_union.mp hvC with hvA | hvB
          · exact False.elim (hA u huA v hvA huv)
          · exact Or.inl ⟨huA, hvB⟩
          · exact Or.inr ⟨hvA, huB⟩
          · exact False.elim (hB u huB v hvB huv)
        let e₀ : ℤ × ℤ := if u ∈ A ∧ v ∈ B then (u, v) else (v, u)
        have he₀_E : e₀ ∈ E := by
          rcases hcross with h1 | h2
          · dsimp only [e₀]
            simp only [h1.1, h1.2, and_self, ↓reduceIte]
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h1, huv⟩
          · have hnot : ¬ (u ∈ A ∧ v ∈ B) := fun h =>
              Finset.disjoint_left.mp hdisj h2.1 h.2
            dsimp only [e₀]
            simp only [hnot, ↓reduceIte]
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr h2, adj_symm p q u v huv⟩
        have he₀_notE' : e₀ ∉ E' := by
          intro hmem
          have hT := hE'T e₀ hmem
          rcases hcross with h1 | h2
          · dsimp only [e₀] at hT
            simp only [h1.1, h1.2, and_self, ↓reduceIte] at hT
            exact hv_notT hT.2
          · have hnot : ¬ (u ∈ A ∧ v ∈ B) := fun h =>
              Finset.disjoint_left.mp hdisj h2.1 h.2
            dsimp only [e₀] at hT
            simp only [hnot, ↓reduceIte] at hT
            exact hv_notT hT.1
        refine ⟨insert v T, insert e₀ E', Finset.insert_subset hvC hTC,
          by rw [Finset.card_insert_of_notMem hv_notT, hTcard],
          Finset.insert_subset he₀_E hE'E, ?_,
          by rw [Finset.card_insert_of_notMem he₀_notE']; omega⟩
        intro e he
        rcases Finset.mem_insert.mp he with rfl | he'
        · rcases hcross with h1 | h2
          · dsimp only [e₀]
            simp only [h1.1, h1.2, and_self, ↓reduceIte]
            exact ⟨Finset.mem_insert_of_mem huT, Finset.mem_insert_self v T⟩
          · have hnot : ¬ (u ∈ A ∧ v ∈ B) := fun h =>
              Finset.disjoint_left.mp hdisj h2.1 h.2
            dsimp only [e₀]
            simp only [hnot, ↓reduceIte]
            exact ⟨Finset.mem_insert_self v T, Finset.mem_insert_of_mem huT⟩
        · exact ⟨Finset.mem_insert_of_mem (hE'T e he').1, Finset.mem_insert_of_mem (hE'T e he').2⟩
  have hCpos : 1 ≤ C.card := Finset.card_pos.mpr hne
  rcases hspan C.card hCpos le_rfl with ⟨_, E', _, _, hE'E, _, hE'card⟩
  have hC_le_E : C.card ≤ E.card + 1 := by
    have := Finset.card_le_card hE'E
    omega
  have hE_le_A : E.card ≤ 2 * A.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := E) (t := A) (f := Prod.fst)
      (fun e he => (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1)
    rw [hfib]
    have hle : ∀ a ∈ A, (E.filter fun e => e.1 = a).card ≤ 2 := by
      intro a _
      have hsub : (E.filter fun e => e.1 = a) ⊆ {(a, p - a), (a, q - a)} := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, he1⟩
        have hadj := (Finset.mem_filter.mp heE).2.2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hadj with hp | hq
        · left; exact Prod.ext he1 (by omega)
        · right; exact Prod.ext he1 (by omega)
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    calc
      ∑ a ∈ A, (E.filter fun e => e.1 = a).card ≤ ∑ _a ∈ A, 2 := Finset.sum_le_sum hle
      _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hE_le_B : E.card ≤ 2 * B.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (s := E) (t := B) (f := Prod.snd)
      (fun e he => (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2)
    rw [hfib]
    have hle : ∀ b ∈ B, (E.filter fun e => e.2 = b).card ≤ 2 := by
      intro b _
      have hsub : (E.filter fun e => e.2 = b) ⊆ {(p - b, b), (q - b, b)} := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heE, he2⟩
        have hadj := (Finset.mem_filter.mp heE).2.2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hadj with hp | hq
        · left; exact Prod.ext (by omega) he2
        · right; exact Prod.ext (by omega) he2
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    calc
      ∑ b ∈ B, (E.filter fun e => e.2 = b).card ≤ ∑ _b ∈ B, 2 := Finset.sum_le_sum hle
      _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hCcard : C.card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  omega

private def pref (w : List ℤ) (j : ℕ) : ℤ :=
  (w.take j).sum

private lemma pref_succ (w : List ℤ) {j : ℕ} (hj : j < w.length) :
    pref w (j + 1) = pref w j + w[j] := by
  unfold pref
  rw [List.take_succ_eq_append_getElem hj, List.sum_append, List.sum_singleton]

private lemma pref_set_of_le (w : List ℤ) (i : ℕ) (v : ℤ) {j : ℕ} (hji : j ≤ i) :
    pref (w.set i v) j = pref w j := by
  simp only [pref]
  congr 1
  apply List.ext_getElem
  · simp
  · intro t ht1 ht2
    have hlt : t < i := by simp at ht1; omega
    simp [List.getElem_set_ne (Nat.ne_of_lt hlt).symm]

private lemma pref_set_of_gt (w : List ℤ) {i : ℕ} (hi : i < w.length) (v : ℤ)
    {j : ℕ} (hij : i < j) (hj : j ≤ w.length) :
    pref (w.set i v) j = pref w j + (v - w[i]) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hjeq : j = i
    · subst hjeq
      rw [pref_succ (w.set j v) (by simpa using hi), pref_succ w hi,
          pref_set_of_le w j v le_rfl, List.getElem_set_self]
      ring
    · have hij' : i < j := by omega
      have hj' : j < w.length := by omega
      rw [pref_succ (w.set i v) (by simpa using hj'), pref_succ w hj', ih hij' (le_of_lt hj')]
      have hne : i ≠ j := by omega
      simp [List.getElem_set_ne hne]
      ring

private noncomputable def minPref (w : List ℤ) : ℤ := by
  classical
  exact ((Finset.range (w.length + 1)).image (pref w)).min'
    ⟨pref w 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos _))⟩

private lemma minPref_le (w : List ℤ) {j : ℕ} (hj : j ≤ w.length) :
    minPref w ≤ pref w j := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

private lemma exists_minPref (w : List ℤ) :
    ∃ j ≤ w.length, pref w j = minPref w := by
  classical
  have hmem := Finset.min'_mem ((Finset.range (w.length + 1)).image (pref w))
    ⟨pref w 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos _))⟩
  rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), heq⟩

private noncomputable def fwdIdx (w : List ℤ) : ℕ := by
  classical
  have hne : ((Finset.range (w.length + 1)).filter fun j => pref w j = minPref w).Nonempty := by
    rcases exists_minPref w with ⟨j, hj, heq⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), heq⟩⟩
  exact ((Finset.range (w.length + 1)).filter fun j => pref w j = minPref w).max' hne

private noncomputable def bwdIdx (w : List ℤ) : ℕ := by
  classical
  have hne : ((Finset.range (w.length + 1)).filter fun j => pref w j = minPref w).Nonempty := by
    rcases exists_minPref w with ⟨j, hj, heq⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), heq⟩⟩
  exact (((Finset.range (w.length + 1)).filter fun j => pref w j = minPref w).min' hne) - 1

private lemma fwdIdx_spec (w : List ℤ)
    (hw : ∀ x ∈ w, x = -1 ∨ x = 0 ∨ x = 1) (hsum : w.sum = 1) :
    let i := fwdIdx w
    i < w.length ∧ w[i]! = 1 ∧ bwdIdx (w.set i (-1)) = i := by
  classical
  let S := (Finset.range (w.length + 1)).filter fun j => pref w j = minPref w
  have hne : S.Nonempty := by
    rcases exists_minPref w with ⟨j, hj, heq⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), heq⟩⟩
  set i := fwdIdx w
  have hi_mem : i ∈ S := Finset.max'_mem S hne
  have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
  have hi_val : pref w i = minPref w := (Finset.mem_filter.mp hi_mem).2
  have hM_le0 : minPref w ≤ 0 := by
    have := minPref_le w (Nat.zero_le _)
    simpa [pref] using this
  have hpref_end : pref w w.length = 1 := by simp [pref, hsum]
  have hi_lt : i < w.length := by
    by_contra hge
    have heq : i = w.length := by omega
    rw [heq, hpref_end] at hi_val
    omega
  have hgt_after : ∀ j, i < j → j ≤ w.length → minPref w + 1 ≤ pref w j := by
    intro j hij hj
    have hge := minPref_le w hj
    have hne_M : pref w j ≠ minPref w := by
      intro heq
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), heq⟩
      have hle := Finset.le_max' S j hj_mem
      change j ≤ i at hle
      omega
    omega
  have hwi : w[i] = 1 := by
    have hstep := pref_succ w hi_lt
    have h1 := hgt_after (i + 1) (Nat.lt_succ_self i) hi_lt
    have hmem : w[i] ∈ w := List.getElem_mem hi_lt
    rcases hw w[i] hmem with h | h | h <;> omega
  let w' := w.set i (-1)
  have hmin' : minPref w' = minPref w - 1 := by
    apply le_antisymm
    · have h1 := minPref_le w' (j := i + 1) (by simpa [w'] using hi_lt)
      change minPref w' ≤ pref (w.set i (-1)) (i + 1) at h1
      have h2 := pref_set_of_gt w hi_lt (-1) (Nat.lt_succ_self i) hi_lt
      have h3 := pref_succ w hi_lt
      linarith [h1, h2, h3, hi_val, hwi]
    · rcases exists_minPref w' with ⟨j, hj, hjeq⟩
      have hj' : j ≤ w.length := by simpa [w'] using hj
      rw [← hjeq]
      by_cases hji : j ≤ i
      · rw [pref_set_of_le w i (-1) hji]
        have := minPref_le w hj'
        omega
      · rw [pref_set_of_gt w hi_lt (-1) (by omega) hj']
        have := hgt_after j (by omega) hj'
        omega
  have hbwd_eq : bwdIdx w' = i := by
    let S' := (Finset.range (w'.length + 1)).filter fun j => pref w' j = minPref w'
    have hne' : S'.Nonempty := by
      rcases exists_minPref w' with ⟨j, hj, heq⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), heq⟩⟩
    have hi1_mem : i + 1 ∈ S' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [w']; omega), ?_⟩
      rw [hmin', pref_set_of_gt w hi_lt (-1) (Nat.lt_succ_self i) hi_lt, pref_succ w hi_lt]
      omega
    have hmin_ge : ∀ j ∈ S', i + 1 ≤ j := by
      intro j hj
      have hj_le : j ≤ w.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        simp [w'] at this
        omega
      have hj_val : pref w' j = minPref w - 1 := by
        rw [← hmin']
        exact (Finset.mem_filter.mp hj).2
      by_contra hlt
      have hji : j ≤ i := by omega
      rw [pref_set_of_le w i (-1) hji] at hj_val
      have := minPref_le w hj_le
      omega
    have hmin_eq : S'.min' hne' = i + 1 :=
      le_antisymm (Finset.min'_le S' (i + 1) hi1_mem) (Finset.le_min' S' hne' (i + 1) hmin_ge)
    change S'.min' hne' - 1 = i
    omega
  refine ⟨hi_lt, ?_, hbwd_eq⟩
  simp [hi_lt, hwi]

private lemma bwdIdx_spec (w : List ℤ)
    (hw : ∀ x ∈ w, x = -1 ∨ x = 0 ∨ x = 1) (hsum : w.sum = -1) :
    let i := bwdIdx w
    i < w.length ∧ w[i]! = -1 ∧ fwdIdx (w.set i 1) = i := by
  classical
  let S := (Finset.range (w.length + 1)).filter fun j => pref w j = minPref w
  have hne : S.Nonempty := by
    rcases exists_minPref w with ⟨j, hj, heq⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), heq⟩⟩
  set k := S.min' hne
  have hk_mem : k ∈ S := Finset.min'_mem S hne
  have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
  have hk_val : pref w k = minPref w := (Finset.mem_filter.mp hk_mem).2
  have hM_le_neg1 : minPref w ≤ -1 := by
    have := minPref_le w (le_refl w.length)
    simpa [pref, hsum] using this
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk_val
    simp [pref] at hk_val
    omega
  set i := bwdIdx w
  have hi_eq : i = k - 1 := rfl
  have hi_lt : i < w.length := by omega
  have hgt_before : ∀ j, j ≤ i → minPref w + 1 ≤ pref w j := by
    intro j hji
    have hge : minPref w ≤ pref w j := minPref_le w (by omega)
    have hne_M : pref w j ≠ minPref w := by
      intro heq
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
      have hle : k ≤ j := Finset.min'_le S j hj_mem
      omega
    exact Int.add_one_le_of_lt (lt_of_le_of_ne hge hne_M.symm)
  have hwi : w[i] = -1 := by
    have hstep := pref_succ w hi_lt
    have hi1 : i + 1 = k := by omega
    rw [hi1, hk_val] at hstep
    have h1 := hgt_before i le_rfl
    have hmem : w[i] ∈ w := List.getElem_mem hi_lt
    rcases hw w[i] hmem with h | h | h <;> omega
  let w' := w.set i 1
  have hmin' : minPref w' = minPref w + 1 := by
    apply le_antisymm
    · have h1 := minPref_le w' (j := i) (by simp [w']; omega)
      change minPref w' ≤ pref (w.set i 1) i at h1
      have h2 := pref_set_of_le w i 1 le_rfl
      have h3 := pref_succ w hi_lt
      have hi1 : i + 1 = k := by omega
      rw [hi1, hk_val, hwi] at h3
      omega
    · rcases exists_minPref w' with ⟨j, hj, hjeq⟩
      have hj' : j ≤ w.length := by simpa [w'] using hj
      rw [← hjeq]
      by_cases hji : j ≤ i
      · rw [pref_set_of_le w i 1 hji]
        exact hgt_before j hji
      · rw [pref_set_of_gt w hi_lt 1 (by omega) hj']
        have := minPref_le w hj'
        omega
  have hfwd_eq : fwdIdx w' = i := by
    let S' := (Finset.range (w'.length + 1)).filter fun j => pref w' j = minPref w'
    have hne' : S'.Nonempty := by
      rcases exists_minPref w' with ⟨j, hj, heq⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), heq⟩⟩
    have hi_mem' : i ∈ S' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [w']; omega), ?_⟩
      rw [hmin', pref_set_of_le w i 1 le_rfl]
      have h3 := pref_succ w hi_lt
      have hi1 : i + 1 = k := by omega
      rw [hi1, hk_val, hwi] at h3
      omega
    have hmax_le : ∀ j ∈ S', j ≤ i := by
      intro j hj
      have hj_le : j ≤ w.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        simp [w'] at this
        omega
      have hj_val : pref w' j = minPref w + 1 := by
        rw [← hmin']
        exact (Finset.mem_filter.mp hj).2
      by_contra hgt
      rw [pref_set_of_gt w hi_lt 1 (by omega) hj_le] at hj_val
      have := minPref_le w hj_le
      omega
    have hmax_eq : S'.max' hne' = i :=
      le_antisymm (Finset.max'_le S' hne' i hmax_le) (Finset.le_max' S' i hi_mem')
    exact hmax_eq
  refine ⟨hi_lt, ?_, hfwd_eq⟩
  simp [hi_lt, hwi]

end Hpz81mSwitchAux

theorem Conjectures.Goldbach.Hpz81mSwitch : (by
  classical
  exact
    ∀ (p q : ℤ) (U : Finset ℤ) (k : ℕ), p ≠ q →
      let L := fun j => (U.powersetCard j).filter fun S =>
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y ≠ p ∧ x+y ≠ q
      ∃ f : (↥(L k) × ↥(L (k+1))) ≃ (↥(L (k+1)) × ↥(L k)),
        ∀ a, let X := a.1.val
             let Y := a.2.val
             let P := (f a).1.val
             let Q := (f a).2.val
             let H := (X \ P) ∪ (P \ X)
             X ∪ Y = P ∪ Q ∧ X ∩ Y = P ∩ Q ∧
             ∀ T ⊆ H, T.Nonempty → (H \ T).Nonempty →
               ∃ x ∈ T, ∃ y ∈ H \ T, x+y = p ∨ x+y = q) := by
  classical
  intro p q U k _hpq L
  let symD : Finset ℤ → Finset ℤ → Finset ℤ := fun X Y => (X \ Y) ∪ (Y \ X)
  let flipPair : Finset ℤ → Finset ℤ → Finset ℤ → Finset ℤ × Finset ℤ := fun X Y C =>
    ((X \ C) ∪ (Y ∩ C), (Y \ C) ∪ (X ∩ C))
  let weights : Finset ℤ → Finset ℤ → List ℤ := fun X Y =>
    (Hpz81mSwitchAux.compList p q (symD X Y)).map fun C =>
      ((C ∩ Y).card : ℤ) - ((C ∩ X).card : ℤ)
  have hmem_L : ∀ {j : ℕ} {X : Finset ℤ}, X ∈ L j ↔
      (X ⊆ U ∧ X.card = j ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → x + y ≠ p ∧ x + y ≠ q) := by
    intro j X
    simp only [L, Finset.mem_filter, Finset.mem_powersetCard]
    tauto
  have hlegal_adj : ∀ {j : ℕ} {X : Finset ℤ}, X ∈ L j →
      ∀ x ∈ X, ∀ y ∈ X, ¬ Hpz81mSwitchAux.adj p q x y := by
    intro j X hX x hx y hy hadj
    have h := (hmem_L.mp hX).2.2 x hx y hy hadj.1
    rcases hadj.2 with h1 | h2
    · exact h.1 h1
    · exact h.2 h2
  have hweights_ok : ∀ {j₁ j₂ : ℕ} {X Y : Finset ℤ}, X ∈ L j₁ → Y ∈ L j₂ →
      (∀ w ∈ weights X Y, w = -1 ∨ w = 0 ∨ w = 1) ∧
      (weights X Y).sum = (j₂ : ℤ) - (j₁ : ℤ) := by
    intro j₁ j₂ X Y hX hY
    let S := symD X Y
    constructor
    · intro w hw
      rcases List.mem_map.mp hw with ⟨C, hC_mem, rfl⟩
      rcases List.mem_map.mp hC_mem with ⟨m, hm_sort, rfl⟩
      have hm : m ∈ Hpz81mSwitchAux.compMins p q S := (Finset.mem_sort (r := (· ≤ ·))).mp hm_sort
      have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
      let C := Hpz81mSwitchAux.comp p q S m
      have hCS : C ⊆ S := Hpz81mSwitchAux.comp_subset p q S m
      have hA_eq : C ∩ X = C ∩ (X \ Y) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hzC, hzX⟩
          have hzS := hCS hzC
          simp only [S, symD, Finset.mem_union, Finset.mem_sdiff] at hzS
          rcases hzS with ⟨_, hzY⟩ | ⟨_, hznotX⟩
          · exact ⟨hzC, hzX, hzY⟩
          · exact False.elim (hznotX hzX)
        · rintro ⟨hzC, hzX, _⟩; exact ⟨hzC, hzX⟩
      have hB_eq : C ∩ Y = C ∩ (Y \ X) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hzC, hzY⟩
          have hzS := hCS hzC
          simp only [S, symD, Finset.mem_union, Finset.mem_sdiff] at hzS
          rcases hzS with ⟨_, hznotY⟩ | ⟨_, hzX⟩
          · exact False.elim (hznotY hzY)
          · exact ⟨hzC, hzY, hzX⟩
        · rintro ⟨hzC, hzY, _⟩; exact ⟨hzC, hzY⟩
      have hdisj : Disjoint (C ∩ X) (C ∩ Y) := by
        rw [hA_eq, hB_eq, Finset.disjoint_left]
        intro z hz1 hz2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz1).2).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).1
      have hunion : (C ∩ X) ∪ (C ∩ Y) = C := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hzC
          have hzS := hCS hzC
          simp only [S, symD, Finset.mem_union, Finset.mem_sdiff] at hzS
          rcases hzS with ⟨hzX, _⟩ | ⟨hzY, _⟩
          · exact Or.inl ⟨hzC, hzX⟩
          · exact Or.inr ⟨hzC, hzY⟩
      have hconn : ∀ T ⊆ (C ∩ X) ∪ (C ∩ Y), T.Nonempty → (((C ∩ X) ∪ (C ∩ Y)) \ T).Nonempty →
          ∃ u ∈ T, ∃ v ∈ ((C ∩ X) ∪ (C ∩ Y)) \ T, Hpz81mSwitchAux.adj p q u v := by
        rw [hunion]
        exact Hpz81mSwitchAux.comp_connected p q S
      have hne : ((C ∩ X) ∪ (C ∩ Y)).Nonempty := by
        rw [hunion]
        exact ⟨m, Hpz81mSwitchAux.mem_comp_self p q S hmS⟩
      exact Hpz81mSwitchAux.comp_balance p q (C ∩ X) (C ∩ Y) hdisj hconn
        (fun x hx y hy => hlegal_adj hX x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2)
        (fun x hx y hy => hlegal_adj hY x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2)
        hne
    · dsimp only [weights, Hpz81mSwitchAux.compList]
      rw [List.map_map]
      have hsum_sort :
          (((Hpz81mSwitchAux.compMins p q S).sort (· ≤ ·)).map
            ((fun C => ((C ∩ Y).card : ℤ) - ((C ∩ X).card : ℤ)) ∘ Hpz81mSwitchAux.comp p q S)).sum =
          ∑ m ∈ Hpz81mSwitchAux.compMins p q S,
            (((Hpz81mSwitchAux.comp p q S m ∩ Y).card : ℤ) - ((Hpz81mSwitchAux.comp p q S m ∩ X).card : ℤ)) := by
        let g : ℤ → ℤ := fun m => ((Hpz81mSwitchAux.comp p q S m ∩ Y).card : ℤ) -
          ((Hpz81mSwitchAux.comp p q S m ∩ X).card : ℤ)
        change (Multiset.ofList (((Hpz81mSwitchAux.compMins p q S).sort (· ≤ ·)).map g)).sum =
          ∑ m ∈ Hpz81mSwitchAux.compMins p q S, g m
        rw [← Multiset.map_coe, Finset.sort_eq]
        rfl
      rw [hsum_sort, Finset.sum_sub_distrib]
      have hpw_Y : Set.PairwiseDisjoint (Hpz81mSwitchAux.compMins p q S : Set ℤ)
          (fun m => Hpz81mSwitchAux.comp p q S m ∩ Y) := by
        intro m₁ hm₁ m₂ hm₂ hne
        exact (Hpz81mSwitchAux.compMins_disjoint p q S hm₁ hm₂ hne).mono
          Finset.inter_subset_left Finset.inter_subset_left
      have hpw_X : Set.PairwiseDisjoint (Hpz81mSwitchAux.compMins p q S : Set ℤ)
          (fun m => Hpz81mSwitchAux.comp p q S m ∩ X) := by
        intro m₁ hm₁ m₂ hm₂ hne
        exact (Hpz81mSwitchAux.compMins_disjoint p q S hm₁ hm₂ hne).mono
          Finset.inter_subset_left Finset.inter_subset_left
      have hbiY : (Hpz81mSwitchAux.compMins p q S).biUnion (fun m => Hpz81mSwitchAux.comp p q S m ∩ Y) = Y \ X := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨m, _, hzm, hzY⟩
          have hzS := Hpz81mSwitchAux.comp_subset p q S m hzm
          simp only [S, symD, Finset.mem_union, Finset.mem_sdiff] at hzS
          rcases hzS with ⟨_, hznotY⟩ | ⟨_, hznotX⟩
          · exact False.elim (hznotY hzY)
          · exact ⟨hzY, hznotX⟩
        · rintro ⟨hzY, hznotX⟩
          have hzS : z ∈ S := Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hzY, hznotX⟩))
          rw [← Hpz81mSwitchAux.biUnion_compMins p q S] at hzS
          rcases Finset.mem_biUnion.mp hzS with ⟨m, hm, hzm⟩
          exact ⟨m, hm, hzm, hzY⟩
      have hbiX : (Hpz81mSwitchAux.compMins p q S).biUnion (fun m => Hpz81mSwitchAux.comp p q S m ∩ X) = X \ Y := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨m, _, hzm, hzX⟩
          have hzS := Hpz81mSwitchAux.comp_subset p q S m hzm
          simp only [S, symD, Finset.mem_union, Finset.mem_sdiff] at hzS
          rcases hzS with ⟨_, hznotY⟩ | ⟨_, hznotX⟩
          · exact ⟨hzX, hznotY⟩
          · exact False.elim (hznotX hzX)
        · rintro ⟨hzX, hznotY⟩
          have hzS : z ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hzX, hznotY⟩))
          rw [← Hpz81mSwitchAux.biUnion_compMins p q S] at hzS
          rcases Finset.mem_biUnion.mp hzS with ⟨m, hm, hzm⟩
          exact ⟨m, hm, hzm, hzX⟩
      have hsumY : (∑ m ∈ Hpz81mSwitchAux.compMins p q S, ((Hpz81mSwitchAux.comp p q S m ∩ Y).card : ℤ)) =
          ((Y \ X).card : ℤ) := by
        norm_cast
        rw [← Finset.card_biUnion hpw_Y, hbiY]
      have hsumX : (∑ m ∈ Hpz81mSwitchAux.compMins p q S, ((Hpz81mSwitchAux.comp p q S m ∩ X).card : ℤ)) =
          ((X \ Y).card : ℤ) := by
        norm_cast
        rw [← Finset.card_biUnion hpw_X, hbiX]
      rw [hsumY, hsumX]
      have hXcard : X.card = j₁ := (hmem_L.mp hX).2.1
      have hYcard : Y.card = j₂ := (hmem_L.mp hY).2.1
      have hXsplit : (X \ Y).card + (X ∩ Y).card = X.card := Finset.card_sdiff_add_card_inter X Y
      have hYsplit : (Y \ X).card + (X ∩ Y).card = Y.card := by
        rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter Y X
      omega
  have hflip_props : ∀ {j₁ j₂ : ℕ} {X Y : Finset ℤ}, X ∈ L j₁ → Y ∈ L j₂ →
      ∀ (i : ℕ) (hi : i < (Hpz81mSwitchAux.compList p q (symD X Y)).length),
        let C := (Hpz81mSwitchAux.compList p q (symD X Y))[i]
        let P := (flipPair X Y C).1
        let Q := (flipPair X Y C).2
        let d : ℤ := ((C ∩ Y).card : ℤ) - ((C ∩ X).card : ℤ)
        X ∪ Y = P ∪ Q ∧ X ∩ Y = P ∩ Q ∧
        symD P Q = symD X Y ∧
        symD X P = C ∧
        flipPair P Q C = (X, Y) ∧
        weights P Q = (weights X Y).set i (-d) ∧
        (∀ x ∈ P, ∀ y ∈ P, x ≠ y → x + y ≠ p ∧ x + y ≠ q) ∧
        (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → x + y ≠ p ∧ x + y ≠ q) ∧
        P ⊆ U ∧ Q ⊆ U ∧
        (P.card : ℤ) = (j₁ : ℤ) + d ∧
        (Q.card : ℤ) = (j₂ : ℤ) - d ∧
        (∀ T ⊆ C, T.Nonempty → (C \ T).Nonempty → ∃ x ∈ T, ∃ y ∈ C \ T, x + y = p ∨ x + y = q) := by
    intro j₁ j₂ X Y hX hY i hi
    let S := symD X Y
    rcases Hpz81mSwitchAux.compList_get_mem p q S i hi with ⟨m, hm, hCeq⟩
    set C := (Hpz81mSwitchAux.compList p q S)[i]
    have hCS : C ⊆ S := by rw [hCeq]; exact Hpz81mSwitchAux.comp_subset p q S m
    have hXU : X ⊆ U := (hmem_L.mp hX).1
    have hYU : Y ⊆ U := (hmem_L.mp hY).1
    have hXcard : X.card = j₁ := (hmem_L.mp hX).2.1
    have hYcard : Y.card = j₂ := (hmem_L.mp hY).2.1
    have hmem_in_C : ∀ z ∈ C, (z ∈ X ∧ z ∉ Y) ∨ (z ∈ Y ∧ z ∉ X) := by
      intro z hzC
      have hzS := hCS hzC
      simpa [S, symD] using hzS
    let P := (flipPair X Y C).1
    let Q := (flipPair X Y C).2
    have hUeq : X ∪ Y = P ∪ Q := by
      ext z
      simp only [P, Q, flipPair, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      by_cases hzC : z ∈ C
      · rcases hmem_in_C z hzC with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> simp [hzC, hx, hy]
      · simp [hzC]
    have hIeq : X ∩ Y = P ∩ Q := by
      ext z
      simp only [P, Q, flipPair, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      by_cases hzC : z ∈ C
      · rcases hmem_in_C z hzC with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> simp [hzC, hx, hy]
      · simp [hzC]
    have hsym_PQ : symD P Q = symD X Y := by
      ext z
      simp only [P, Q, flipPair, symD, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      by_cases hzC : z ∈ C
      · rcases hmem_in_C z hzC with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> simp [hzC, hx, hy]
      · simp [hzC]
    have hsym_XP : symD X P = C := by
      ext z
      simp only [P, flipPair, symD, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      by_cases hzC : z ∈ C
      · rcases hmem_in_C z hzC with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> simp [hzC, hx, hy]
      · simp [hzC]
    have hinv : flipPair P Q C = (X, Y) := by
      apply Prod.ext <;> ext z <;>
        simp only [P, Q, flipPair, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] <;>
        by_cases hzC : z ∈ C
      · rcases hmem_in_C z hzC with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> simp [hzC, hx, hy]
      · simp [hzC]
      · rcases hmem_in_C z hzC with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> simp [hzC, hx, hy]
      · simp [hzC]
    have hweights_eq : weights P Q = (weights X Y).set i (-(((C ∩ Y).card : ℤ) - ((C ∩ X).card : ℤ))) := by
      dsimp only [weights]
      rw [hsym_PQ]
      apply List.ext_getElem
      · simp
      · intro t ht1 ht2
        have ht : t < (Hpz81mSwitchAux.compList p q S).length := by simpa using ht1
        by_cases hti : t = i
        · subst hti
          rw [List.getElem_map, List.getElem_set_self]
          have hCQ : C ∩ Q = C ∩ X := by
            ext z
            simp only [Q, flipPair, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            by_cases hzC : z ∈ C <;> simp [hzC]
          have hCP : C ∩ P = C ∩ Y := by
            ext z
            simp only [P, flipPair, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            by_cases hzC : z ∈ C <;> simp [hzC]
          change ((C ∩ Q).card : ℤ) - ((C ∩ P).card : ℤ) = -(((C ∩ Y).card : ℤ) - ((C ∩ X).card : ℤ))
          rw [hCQ, hCP]
          ring
        · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hti)]
          have hdisj_t : Disjoint (Hpz81mSwitchAux.compList p q S)[t] C :=
            Hpz81mSwitchAux.compList_disjoint p q S ht hi hti
          have hQ_eq : (Hpz81mSwitchAux.compList p q S)[t] ∩ Q = (Hpz81mSwitchAux.compList p q S)[t] ∩ Y := by
            ext z
            simp only [Q, flipPair, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            by_cases hzt : z ∈ (Hpz81mSwitchAux.compList p q S)[t]
            · have hznotC : z ∉ C := Finset.disjoint_left.mp hdisj_t hzt
              simp [hzt, hznotC]
            · simp [hzt]
          have hP_eq : (Hpz81mSwitchAux.compList p q S)[t] ∩ P = (Hpz81mSwitchAux.compList p q S)[t] ∩ X := by
            ext z
            simp only [P, flipPair, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
            by_cases hzt : z ∈ (Hpz81mSwitchAux.compList p q S)[t]
            · have hznotC : z ∉ C := Finset.disjoint_left.mp hdisj_t hzt
              simp [hzt, hznotC]
            · simp [hzt]
          rw [hQ_eq, hP_eq]
    have hP_legal : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → x + y ≠ p ∧ x + y ≠ q := by
      intro x hx y hy hne
      suffices ¬ Hpz81mSwitchAux.adj p q x y by
        constructor <;> intro h <;> exact this ⟨hne, by tauto⟩
      intro hadj
      rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hlegal_adj hX x (Finset.mem_sdiff.mp hx1).1 y (Finset.mem_sdiff.mp hy1).1 hadj
      · have hxX : x ∈ X := (Finset.mem_sdiff.mp hx1).1
        have hxnotC : x ∉ C := (Finset.mem_sdiff.mp hx1).2
        have hyY : y ∈ Y := (Finset.mem_inter.mp hy2).1
        have hyC : y ∈ C := (Finset.mem_inter.mp hy2).2
        by_cases hxY : x ∈ Y
        · exact hlegal_adj hY x hxY y hyY hadj
        · have hxS : x ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxX, hxY⟩))
          rw [hCeq] at hyC hxnotC
          exact hxnotC (Hpz81mSwitchAux.comp_closed p q S hyC hxS (Hpz81mSwitchAux.adj_symm p q x y hadj))
      · have hyX : y ∈ X := (Finset.mem_sdiff.mp hy1).1
        have hynotC : y ∉ C := (Finset.mem_sdiff.mp hy1).2
        have hxY : x ∈ Y := (Finset.mem_inter.mp hx2).1
        have hxC : x ∈ C := (Finset.mem_inter.mp hx2).2
        by_cases hyY : y ∈ Y
        · exact hlegal_adj hY x hxY y hyY hadj
        · have hyS : y ∈ S := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hyX, hyY⟩))
          rw [hCeq] at hxC hynotC
          exact hynotC (Hpz81mSwitchAux.comp_closed p q S hxC hyS hadj)
      · exact hlegal_adj hY x (Finset.mem_inter.mp hx2).1 y (Finset.mem_inter.mp hy2).1 hadj
    have hQ_legal : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → x + y ≠ p ∧ x + y ≠ q := by
      intro x hx y hy hne
      suffices ¬ Hpz81mSwitchAux.adj p q x y by
        constructor <;> intro h <;> exact this ⟨hne, by tauto⟩
      intro hadj
      rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hlegal_adj hY x (Finset.mem_sdiff.mp hx1).1 y (Finset.mem_sdiff.mp hy1).1 hadj
      · have hxY : x ∈ Y := (Finset.mem_sdiff.mp hx1).1
        have hxnotC : x ∉ C := (Finset.mem_sdiff.mp hx1).2
        have hyX : y ∈ X := (Finset.mem_inter.mp hy2).1
        have hyC : y ∈ C := (Finset.mem_inter.mp hy2).2
        by_cases hxX : x ∈ X
        · exact hlegal_adj hX x hxX y hyX hadj
        · have hxS : x ∈ S := Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxY, hxX⟩))
          rw [hCeq] at hyC hxnotC
          exact hxnotC (Hpz81mSwitchAux.comp_closed p q S hyC hxS (Hpz81mSwitchAux.adj_symm p q x y hadj))
      · have hyY : y ∈ Y := (Finset.mem_sdiff.mp hy1).1
        have hynotC : y ∉ C := (Finset.mem_sdiff.mp hy1).2
        have hxX : x ∈ X := (Finset.mem_inter.mp hx2).1
        have hxC : x ∈ C := (Finset.mem_inter.mp hx2).2
        by_cases hyX : y ∈ X
        · exact hlegal_adj hX x hxX y hyX hadj
        · have hyS : y ∈ S := Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hyY, hyX⟩))
          rw [hCeq] at hxC hynotC
          exact hynotC (Hpz81mSwitchAux.comp_closed p q S hxC hyS hadj)
      · exact hlegal_adj hX x (Finset.mem_inter.mp hx2).1 y (Finset.mem_inter.mp hy2).1 hadj
    have hPU : P ⊆ U := Finset.union_subset (Finset.sdiff_subset.trans hXU) (Finset.inter_subset_left.trans hYU)
    have hQU : Q ⊆ U := Finset.union_subset (Finset.sdiff_subset.trans hYU) (Finset.inter_subset_left.trans hXU)
    have hPcard : (P.card : ℤ) = (j₁ : ℤ) + (((C ∩ Y).card : ℤ) - ((C ∩ X).card : ℤ)) := by
      have hdisjP : Disjoint (X \ C) (Y ∩ C) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_inter.mp hz2).2
      have h1 : P.card = (X \ C).card + (Y ∩ C).card := Finset.card_union_of_disjoint hdisjP
      have h2 : (X \ C).card + (X ∩ C).card = X.card := Finset.card_sdiff_add_card_inter X C
      rw [Finset.inter_comm C Y, Finset.inter_comm C X]
      omega
    have hQcard : (Q.card : ℤ) = (j₂ : ℤ) - (((C ∩ Y).card : ℤ) - ((C ∩ X).card : ℤ)) := by
      have hdisjQ : Disjoint (Y \ C) (X ∩ C) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_inter.mp hz2).2
      have h1 : Q.card = (Y \ C).card + (X ∩ C).card := Finset.card_union_of_disjoint hdisjQ
      have h2 : (Y \ C).card + (Y ∩ C).card = Y.card := Finset.card_sdiff_add_card_inter Y C
      rw [Finset.inter_comm C Y, Finset.inter_comm C X]
      omega
    have hconnC : ∀ T ⊆ C, T.Nonempty → (C \ T).Nonempty → ∃ x ∈ T, ∃ y ∈ C \ T, x + y = p ∨ x + y = q := by
      intro T hTC hT hCT
      rw [hCeq] at hTC hCT ⊢
      rcases Hpz81mSwitchAux.comp_connected p q S T hTC hT hCT with ⟨x, hx, y, hy, hadj⟩
      exact ⟨x, hx, y, hy, hadj.2⟩
    exact ⟨hUeq, hIeq, hsym_PQ, hsym_XP, hinv, hweights_eq, hP_legal, hQ_legal,
      hPU, hQU, hPcard, hQcard, hconnC⟩
  let toFun : (↥(L k) × ↥(L (k + 1))) → (↥(L (k + 1)) × ↥(L k)) := fun a =>
    let X := a.1.val
    let Y := a.2.val
    let w := weights X Y
    let i := Hpz81mSwitchAux.fwdIdx w
    have hw := hweights_ok a.1.property a.2.property
    have hwsum : w.sum = 1 := by dsimp only [w, X, Y]; rw [hw.2]; omega
    have hspec := Hpz81mSwitchAux.fwdIdx_spec w hw.1 hwsum
    have hi : i < (Hpz81mSwitchAux.compList p q (symD X Y)).length := by simpa [w, weights] using hspec.1
    let C := (Hpz81mSwitchAux.compList p q (symD X Y))[i]
    have hfp := hflip_props a.1.property a.2.property i hi
    have hwi : ((C ∩ Y).card : ℤ) - ((C ∩ X).card : ℤ) = 1 := by
      have h1 := hspec.2.1
      simp only [w, weights, i, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at h1
      exact h1
    let PQ := flipPair X Y C
    have hPcard : PQ.1.card = k + 1 := by
      have hc := hfp.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [PQ, C, X, Y] at hc hwi ⊢
      omega
    have hQcard : PQ.2.card = k := by
      have hc := hfp.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [PQ, C, X, Y] at hc hwi ⊢
      omega
    (⟨PQ.1, hmem_L.mpr ⟨hfp.2.2.2.2.2.2.2.2.1, hPcard, hfp.2.2.2.2.2.2.1⟩⟩,
     ⟨PQ.2, hmem_L.mpr ⟨hfp.2.2.2.2.2.2.2.2.2.1, hQcard, hfp.2.2.2.2.2.2.2.1⟩⟩)
  let invFun : (↥(L (k + 1)) × ↥(L k)) → (↥(L k) × ↥(L (k + 1))) := fun b =>
    let P := b.1.val
    let Q := b.2.val
    let w := weights P Q
    let i := Hpz81mSwitchAux.bwdIdx w
    have hw := hweights_ok b.1.property b.2.property
    have hwsum : w.sum = -1 := by dsimp only [w, P, Q]; rw [hw.2]; omega
    have hspec := Hpz81mSwitchAux.bwdIdx_spec w hw.1 hwsum
    have hi : i < (Hpz81mSwitchAux.compList p q (symD P Q)).length := by simpa [w, weights] using hspec.1
    let C := (Hpz81mSwitchAux.compList p q (symD P Q))[i]
    have hfp := hflip_props b.1.property b.2.property i hi
    have hwi : ((C ∩ Q).card : ℤ) - ((C ∩ P).card : ℤ) = -1 := by
      have h1 := hspec.2.1
      simp only [w, weights, i, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at h1
      exact h1
    let XY := flipPair P Q C
    have hXcard : XY.1.card = k := by
      have hc := hfp.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [XY, C, P, Q] at hc hwi ⊢
      omega
    have hYcard : XY.2.card = k + 1 := by
      have hc := hfp.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [XY, C, P, Q] at hc hwi ⊢
      omega
    (⟨XY.1, hmem_L.mpr ⟨hfp.2.2.2.2.2.2.2.2.1, hXcard, hfp.2.2.2.2.2.2.1⟩⟩,
     ⟨XY.2, hmem_L.mpr ⟨hfp.2.2.2.2.2.2.2.2.2.1, hYcard, hfp.2.2.2.2.2.2.2.1⟩⟩)
  have hleft_inv : Function.LeftInverse invFun toFun := by
    intro a
    let X := a.1.val
    let Y := a.2.val
    let w := weights X Y
    let i := Hpz81mSwitchAux.fwdIdx w
    have hw := hweights_ok a.1.property a.2.property
    have hwsum : w.sum = 1 := by dsimp only [w, X, Y]; rw [hw.2]; omega
    have hspec := Hpz81mSwitchAux.fwdIdx_spec w hw.1 hwsum
    have hi : i < (Hpz81mSwitchAux.compList p q (symD X Y)).length := by simpa [w, weights] using hspec.1
    let C := (Hpz81mSwitchAux.compList p q (symD X Y))[i]
    have hfp := hflip_props a.1.property a.2.property i hi
    have hwi : ((C ∩ Y).card : ℤ) - ((C ∩ X).card : ℤ) = 1 := by
      have h1 := hspec.2.1
      simp only [w, weights, i, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at h1
      exact h1
    let P := (flipPair X Y C).1
    let Q := (flipPair X Y C).2
    have hidx : Hpz81mSwitchAux.bwdIdx (weights P Q) = i := by
      rw [hfp.2.2.2.2.2.1, hwi]
      exact hspec.2.2
    have hsym_eq : symD P Q = symD X Y := hfp.2.2.1
    have hC_same : (Hpz81mSwitchAux.compList p q (symD P Q))[Hpz81mSwitchAux.bwdIdx (weights P Q)]'(by
        rw [hsym_eq, hidx]; exact hi) = C := by
      have hcongr : ∀ {l₁ l₂ : List (Finset ℤ)} {j₁ j₂ : ℕ} (h1 : j₁ < l₁.length) (h2 : j₂ < l₂.length),
          l₁ = l₂ → j₁ = j₂ → l₁[j₁] = l₂[j₂] := by
        rintro _ _ _ _ _ _ rfl rfl; rfl
      exact hcongr _ hi (congrArg (Hpz81mSwitchAux.compList p q) hsym_eq) hidx
    have hpair_eq : flipPair P Q C = (X, Y) := hfp.2.2.2.2.1
    apply Prod.ext <;> apply Subtype.ext
    · change (flipPair P Q ((Hpz81mSwitchAux.compList p q (symD P Q))[Hpz81mSwitchAux.bwdIdx (weights P Q)]'_)).1 = X
      rw [hC_same, hpair_eq]
    · change (flipPair P Q ((Hpz81mSwitchAux.compList p q (symD P Q))[Hpz81mSwitchAux.bwdIdx (weights P Q)]'_)).2 = Y
      rw [hC_same, hpair_eq]
  have hright_inv : Function.RightInverse invFun toFun := by
    intro b
    let P := b.1.val
    let Q := b.2.val
    let w := weights P Q
    let i := Hpz81mSwitchAux.bwdIdx w
    have hw := hweights_ok b.1.property b.2.property
    have hwsum : w.sum = -1 := by dsimp only [w, P, Q]; rw [hw.2]; omega
    have hspec := Hpz81mSwitchAux.bwdIdx_spec w hw.1 hwsum
    have hi : i < (Hpz81mSwitchAux.compList p q (symD P Q)).length := by simpa [w, weights] using hspec.1
    let C := (Hpz81mSwitchAux.compList p q (symD P Q))[i]
    have hfp := hflip_props b.1.property b.2.property i hi
    have hwi : ((C ∩ Q).card : ℤ) - ((C ∩ P).card : ℤ) = -1 := by
      have h1 := hspec.2.1
      simp only [w, weights, i, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some] at h1
      exact h1
    let X := (flipPair P Q C).1
    let Y := (flipPair P Q C).2
    have hidx : Hpz81mSwitchAux.fwdIdx (weights X Y) = i := by
      rw [hfp.2.2.2.2.2.1, hwi]
      simpa using hspec.2.2
    have hsym_eq : symD X Y = symD P Q := hfp.2.2.1
    have hC_same : (Hpz81mSwitchAux.compList p q (symD X Y))[Hpz81mSwitchAux.fwdIdx (weights X Y)]'(by
        rw [hsym_eq, hidx]; exact hi) = C := by
      have hcongr : ∀ {l₁ l₂ : List (Finset ℤ)} {j₁ j₂ : ℕ} (h1 : j₁ < l₁.length) (h2 : j₂ < l₂.length),
          l₁ = l₂ → j₁ = j₂ → l₁[j₁] = l₂[j₂] := by
        rintro _ _ _ _ _ _ rfl rfl; rfl
      exact hcongr _ hi (congrArg (Hpz81mSwitchAux.compList p q) hsym_eq) hidx
    have hpair_eq : flipPair X Y C = (P, Q) := hfp.2.2.2.2.1
    apply Prod.ext <;> apply Subtype.ext
    · change (flipPair X Y ((Hpz81mSwitchAux.compList p q (symD X Y))[Hpz81mSwitchAux.fwdIdx (weights X Y)]'_)).1 = P
      rw [hC_same, hpair_eq]
    · change (flipPair X Y ((Hpz81mSwitchAux.compList p q (symD X Y))[Hpz81mSwitchAux.fwdIdx (weights X Y)]'_)).2 = Q
      rw [hC_same, hpair_eq]
  refine ⟨⟨toFun, invFun, hleft_inv, hright_inv⟩, ?_⟩
  intro a
  let X := a.1.val
  let Y := a.2.val
  let w := weights X Y
  let i := Hpz81mSwitchAux.fwdIdx w
  have hw := hweights_ok a.1.property a.2.property
  have hwsum : w.sum = 1 := by dsimp only [w, X, Y]; rw [hw.2]; omega
  have hspec := Hpz81mSwitchAux.fwdIdx_spec w hw.1 hwsum
  have hi : i < (Hpz81mSwitchAux.compList p q (symD X Y)).length := by simpa [w, weights] using hspec.1
  let C := (Hpz81mSwitchAux.compList p q (symD X Y))[i]
  have hfp := hflip_props a.1.property a.2.property i hi
  refine ⟨hfp.1, hfp.2.1, ?_⟩
  change ∀ T ⊆ symD X (flipPair X Y C).1, T.Nonempty → (symD X (flipPair X Y C).1 \ T).Nonempty →
    ∃ x ∈ T, ∃ y ∈ symD X (flipPair X Y C).1 \ T, x + y = p ∨ x + y = q
  rw [hfp.2.2.2.1]
  exact hfp.2.2.2.2.2.2.2.2.2.2.2.2
