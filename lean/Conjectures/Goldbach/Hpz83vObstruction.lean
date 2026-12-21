import Mathlib

open Finset
namespace Circular83

variable {E : Type} [DecidableEq E] (u v : E → ℕ)

inductive Trail : Finset E → ℕ → Prop where
  | nil (a : ℕ) : Trail ∅ a
  | step {s : Finset E} (e : E) : e ∉ s → Trail s (u e) → Trail (insert e s) (v e)

def diff (p : ℕ → ℤ) (e : E) := p (v e) - p (u e)

lemma splitTrail {s : Finset E} {a : ℕ} (h : Trail u v s a) (e : E) (he : e ∈ s) :
    ∃ t ⊆ s, Trail u v t (v e) ∧ e ∈ t ∧
      ∀ p, (∑ i ∈ s, diff u v p i) - (∑ i ∈ t, diff u v p i) = p a - p (v e) := by
  induction h with
  | nil => simp at he
  | @step s j hj ht ih =>
    rcases mem_insert.mp he with h|h
    · subst j
      exact ⟨_, Subset.rfl, .step e hj ht, mem_insert_self .., fun p => by simp⟩
    obtain ⟨t,hts,ht',het,htp⟩ := ih h
    refine ⟨t,hts.trans (subset_insert ..),ht',het,fun p => ?_⟩
    rw [sum_insert hj]
    have := htp p
    unfold diff at *
    omega

lemma potential [Fintype E] (w : E → ℤ)
    (h : ∀ S : Finset E, ∃ p : ℕ → ℤ, ∑ e ∈ S, w e ≤ ∑ e ∈ S, diff u v p e) :
    ∃ p : ℕ → ℤ, ∀ e, w e ≤ diff u v p e := by
  classical
  have hex (a : ℕ) : ∃ s : Finset E, Trail u v s a ∧
      ∀ t : Finset E, Trail u v t a → (∑ i ∈ t, w i) ≤ ∑ i ∈ s, w i := by
    let P := univ.filter fun s => Trail u v s a
    obtain ⟨s,hs,hmax⟩ := exists_max_image P (fun s => ∑ i ∈ s, w i)
      ⟨∅,mem_filter.mpr ⟨mem_univ _,.nil _⟩⟩
    exact ⟨s,(mem_filter.mp hs).2,fun t ht => hmax t (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩
  choose S hs hm using hex
  refine ⟨fun a => ∑ i ∈ S a, w i, fun e => ?_⟩
  simp only [diff]
  by_cases he : e ∈ S (u e)
  · obtain ⟨t,ht,ht',het,hp⟩ := splitTrail u v (hs _) e he
    have hn : e ∉ S (u e) \ t := fun r => (mem_sdiff.mp r).2 het
    obtain ⟨p,hp'⟩ := h (insert e (S (u e) \ t))
    rw [sum_insert hn, sum_insert hn, sum_sdiff_eq_sub ht, sum_sdiff_eq_sub ht, hp p,
      diff] at hp'
    have := hm _ t ht'
    omega
  · have hh := hm _ _ (.step e he (hs _))
    rw [sum_insert he] at hh
    omega

variable {m n k : ℕ}

def score (A : Fin m → Finset ℕ) (J : Finset (Fin m)) (i : ℕ) :=
  (J.filter fun j => i ∈ A j).card

lemma swaps (A : Fin m → Finset ℕ) (J : Finset (Fin m)) (D : Finset ℕ) :
    (∑ i ∈ D, score A J i) = ∑ j ∈ J, (D ∩ A j).card := by
  unfold score
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he : D ∩ A j = D.filter (· ∈ A j) := by ext; simp
  rw [he, card_filter]

lemma weak (U D : Finset ℕ) (h : D ⊆ U) (f : ℕ → ℕ) (t : ℕ) :
    (∑ i ∈ D, f i) ≤ t*D.card + ∑ i ∈ U, (f i - t) := by
  calc
    _ ≤ ∑ i ∈ D, (t + (f i - t)) := sum_le_sum fun i _ => by omega
    _ = t*D.card + ∑ i ∈ D, (f i-t) := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset h) _

lemma threshold (U : Finset ℕ) (hk : k ≤ U.card) (f : ℕ → ℕ) (B : ℕ)
    (hB : ∀ i, f i ≤ B) :
    ∃ (D : Finset ℕ) (t : ℕ), D ⊆ U ∧ D.card = k ∧ t ≤ B ∧
      (∑ i ∈ D, f i) = t*k + ∑ i ∈ U, (f i - t) := by
  have hx : ∃ t : ℕ, (U.filter fun i => t < f i).card ≤ k := by
    refine ⟨B, ?_⟩
    simp [not_lt.mpr (hB _)]
  let t := Nat.find hx
  let L := U.filter fun i => t < f i
  let H := U.filter fun i => t ≤ f i
  have hL : L.card ≤ k := Nat.find_spec hx
  have hH : k ≤ H.card := by
    by_cases ht : t = 0
    · simpa [H, ht] using hk
    have he : H = U.filter fun i => t-1 < f i := by
      have hiff (x y : ℕ) (hy : y ≠ 0) : y ≤ x ↔ y-1 < x := by omega
      ext i
      simp only [H, mem_filter, hiff (f i) t ht]
    rw [he]
    exact le_of_not_ge (Nat.find_min hx (m := t-1) (by change t-1 < t; omega))
  have hLH : L ⊆ H := fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩
  obtain ⟨D,hLD,hDH,hD⟩ := exists_subsuperset_card_eq hLH hL hH
  have hDU := hDH.trans (filter_subset _ _)
  refine ⟨D,t,hDU,hD,Nat.find_min' hx ?_,?_⟩
  · simp [not_lt.mpr (hB _)]
  have he : (∑ i ∈ D, (f i - t)) = ∑ i ∈ U, (f i - t) := by
    refine sum_subset hDU fun i hi hnot => Nat.sub_eq_zero_of_le (le_of_not_gt fun hgt => ?_)
    exact hnot (hLD (mem_filter.mpr ⟨hi,hgt⟩))
  rw [← he, ← hD, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  exact sum_congr rfl fun i hi => (Nat.add_sub_of_le (mem_filter.mp (hDH hi)).2).symm

def aligned (D : Finset ℕ) (p : ℕ → ℤ) (n : ℕ) :=
  ∀ i ≤ n, ((D ∩ range i).card : ℤ) = p i - p 0

lemma arc_label {S : Finset ℕ}
    (ha : ∃ a b : ℕ, a ≤ b ∧ b ≤ n ∧ (S = Ico a b ∨ S = range n \ Ico a b))
    (k : ℕ) :
    S ⊆ range n ∧ ∃ (a b : ℕ) (z : ℤ), ∀ (D : Finset ℕ) (p : ℕ → ℤ),
      D ⊆ range n → D.card = k → aligned D p n →
        ((D ∩ S).card : ℤ) = p b - p a + z := by
  obtain ⟨a,b,hab,hb,hs⟩ := ha
  have hsub : Ico a b ⊆ range n := fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le hb)
  have hlen (D : Finset ℕ) (p : ℕ → ℤ) (hp : aligned D p n) :
      ((D ∩ Ico a b).card : ℤ) = p b - p a := by
    have he : D ∩ Ico a b = (D ∩ range b) \ (D ∩ range a) := by
      ext i
      simp only [mem_inter, mem_Ico, mem_sdiff, mem_range]
      grind
    rw [he]
    have hc := card_sdiff_add_card_eq_card
      (show D ∩ range a ⊆ D ∩ range b from inter_subset_inter (Subset.refl _) (range_mono hab))
    have := hp b hb
    have := hp a (hab.trans hb)
    omega
  rcases hs with rfl|rfl
  · exact ⟨hsub,a,b,0,fun D p _ _ hp => by simpa using hlen D p hp⟩
  · refine ⟨sdiff_subset, b,a,k,fun D p hD hk hp => ?_⟩
    have he : D ∩ (range n \ Ico a b) = D \ (D ∩ Ico a b) := by
      ext i
      have hi : i ∈ D → i ∈ range n := fun h => hD h
      simp only [mem_inter, mem_sdiff]
      tauto
    rw [he]
    have hc := card_sdiff_add_card_eq_card (show D ∩ Ico a b ⊆ D from inter_subset_left)
    have := hlen D p hp
    omega

def Good (p : ℕ → ℤ) (n k : ℕ) :=
  (∀ i < n, p i ≤ p (i+1) ∧ p (i+1) ≤ p i + 1) ∧ p n - p 0 = k

lemma slot (D : Finset ℕ) (i : ℕ) :
    (D ∩ range (i+1)).card = (D ∩ range i).card + if i ∈ D then 1 else 0 := by
  have he (b : ℕ) : D ∩ range b = (range b).filter (· ∈ D) := by ext; simp [and_comm]
  rw [he, he, card_filter, card_filter, sum_range_succ]

lemma prefix_of_set (D : Finset ℕ) (hD : D ⊆ range n) (hk : D.card = k) :
    ∃ p, Good p n k ∧ aligned D p n := by
  let p := fun i => ((D ∩ range i).card : ℤ)
  have hz : p 0 = 0 := by simp [p]
  refine ⟨p,⟨fun i _ => ?_,?_⟩,fun i _ => by rw [hz, sub_zero]⟩
  · unfold p
    rw [slot]
    split <;> omega
  · rw [hz, sub_zero]
    simp [p, inter_eq_left.mpr hD, hk]

lemma set_of_prefix (p : ℕ → ℤ) (h : Good p n k) :
    ∃ D : Finset ℕ, D ⊆ range n ∧ D.card = k ∧ aligned D p n := by
  let D := (range n).filter fun i => p i < p (i+1)
  have hD : D ⊆ range n := filter_subset _ _
  have hp : aligned D p n := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i < n := hi
      have := h.1 i hi'
      have := ih hi'.le
      rw [slot]
      simp only [D,mem_filter,mem_range,hi',true_and] at *
      split <;> omega
  have hc := hp n le_rfl
  rw [inter_eq_left.mpr hD,h.2] at hc
  exact ⟨D,hD,by omega,hp⟩

abbrev Edge (m n : ℕ) := Fin m ⊕ (Option (Fin n) × Bool)
def label (a b : Fin m → ℕ) (w : Fin m → ℤ) (k : ℕ) : Edge m n → ℕ × ℕ × ℤ
  | .inl j => (a j, b j, w j)
  | .inr (some i,false) => (i.val, i.val+1, 0)
  | .inr (some i,true) => (i.val+1, i.val, -1)
  | .inr (none,false) => (0, n, k)
  | .inr (none,true) => (n, 0, -(k : ℤ))

lemma assemble (a b : Fin m → ℕ) (w : Fin m → ℤ)
    (h : ∀ J : Finset (Fin m), ∃ p, Good p n k ∧ 0 ≤ ∑ j ∈ J, (p (b j) - p (a j) - w j)) :
    ∃ p, Good p n k ∧ ∀ j, w j ≤ p (b j) - p (a j) := by
  let L : Edge m n → ℕ × ℕ × ℤ := label a b w k
  let U := fun e => (L e).1
  let V := fun e => (L e).2.1
  let W := fun e => (L e).2.2
  let push : Fin m → Edge m n := Sum.inl
  have hpot : ∀ S : Finset (Edge m n), ∃ p : ℕ → ℤ, ∑ e ∈ S, W e ≤ ∑ e ∈ S, diff U V p e := by
    intro S
    let J := univ.filter fun i => push i ∈ S
    obtain ⟨p,hp,hs⟩ := h J
    have hJS : J.image push ⊆ S := by
      intro e he
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hj).2
    refine ⟨p, sub_nonneg.mp ?_⟩
    rw [← sum_sub_distrib]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hJS ?_)
    · rw [sum_image (show Set.InjOn push (↑J : Set (Fin m)) from fun _ _ _ _ h => Sum.inl.inj h)]
      exact hs
    · intro e he hn
      rcases e with j|⟨i,c⟩
      · exact False.elim (hn (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩))
      · have := hp.2
        cases i with
        | none => cases c <;> simp only [diff,U,V,W,L,label] <;> omega
        | some i =>
          have := hp.1 i i.isLt
          cases c <;> simp only [diff,U,V,W,L,label] <;> omega
  obtain ⟨p,hp⟩ := potential U V W hpot
  refine ⟨p,⟨fun i hi => ?_,?_⟩,fun j => hp (.inl j)⟩
  · have h₁ : 0 ≤ p (i+1) - p i := hp (.inr (some ⟨i,hi⟩, false))
    have h₂ : -1 ≤ p i - p (i+1) := hp (.inr (some ⟨i,hi⟩, true))
    omega
  · have h₁ : (k : ℤ) ≤ p n - p 0 := hp (.inr (none,false))
    have h₂ : -(k : ℤ) ≤ p 0 - p n := hp (.inr (none,true))
    omega
end Circular83

open Circular83



theorem Conjectures.Goldbach.Hpz83vObstruction : (by
  classical
  exact
    ∀ (n m k : ℕ) (A : Fin m → Finset ℕ) (d : Fin m → ℕ), k ≤ n →
    let U := Finset.range n
    let arc := fun S : Finset ℕ => ∃ a b : ℕ, a ≤ b ∧ b ≤ n ∧
      (S = Finset.Ico a b ∨ S = U \ Finset.Ico a b)
    (∀ j, arc (A j) ∧ d j ≤ (A j).card) →
    let ok := fun D : Finset ℕ => D ⊆ U ∧ D.card = k ∧ ∀ j, d j ≤ (D ∩ A j).card
    ((¬ ∃ D, ok D) ↔
      ∃ (J : Finset (Fin m)) (t : ℕ), 0 < t ∧ t ≤ J.card ∧
        t*k + (∑ i ∈ U, ((J.filter fun j => i ∈ A j).card - t)) < ∑ j ∈ J, d j)) := by
  intro n m k A d hk U arc ha ok
  constructor
  · intro hno
    by_contra hbad
    apply hno
    have hr := fun j => arc_label (n := n) (S := A j) (ha j).1 k
    choose a b z hrep using fun j => (hr j).2
    let w := fun j => (d j : ℤ) - z j
    have he (J : Finset (Fin m)) :
        ∃ p, Good p n k ∧ 0 ≤ ∑ j ∈ J, (p (b j) - p (a j) - w j) := by
      obtain ⟨D,t,hDU,hD,ht,hscore⟩ := threshold U (k := k)
        (by simpa [U] using hk) (score A J) J.card (fun i => card_filter_le _ _)
      have hsum : (∑ j ∈ J, d j) ≤ ∑ i ∈ D, score A J i := by
        rw [hscore]
        by_cases ht0 : t = 0
        · simp only [ht0,zero_mul,zero_add,Nat.sub_zero]
          rw [swaps]
          refine sum_le_sum fun j _ => ?_
          rw [inter_eq_right.mpr (hr j).1]
          exact (ha j).2
        · exact le_of_not_gt fun hlt => hbad ⟨J,t,by omega,ht,hlt⟩
      rw [swaps] at hsum
      obtain ⟨p,hp,hfit⟩ := prefix_of_set (n := n) D hDU hD
      refine ⟨p,hp,?_⟩
      have hcast : (∑ j ∈ J, (d j : ℤ)) ≤ ∑ j ∈ J, ((D ∩ A j).card : ℤ) := by
        exact_mod_cast hsum
      refine (sub_nonneg.mpr hcast).trans ?_
      rw [← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [hrep j D p hDU hD hfit]
      unfold w
      omega
    obtain ⟨p,hp,hgood⟩ := assemble a b w he
    obtain ⟨D,hDU,hD,hfit⟩ := set_of_prefix p hp
    refine ⟨D,hDU,hD,fun j => ?_⟩
    have hh := hrep j D p hDU hD hfit
    have hj := hgood j
    unfold w at hj
    omega
  · rintro ⟨J,t,_,_,hlt⟩ ⟨D,hDU,hD,hmeet⟩
    have hw := weak U D hDU (score A J) t
    rw [swaps,hD] at hw
    exact (not_lt_of_ge ((sum_le_sum fun j _ => hmeet j).trans hw)) hlt
