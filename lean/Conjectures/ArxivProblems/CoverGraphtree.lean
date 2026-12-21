import Mathlib
namespace GTree
open Finset
open scoped Classical
noncomputable section
variable {α : Type}
def av (s : Finset α) (p : α → ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ X ∈ s.powerset, (∏ i ∈ s, if i ∈ X then p i else 1 - p i) * f X
def fail (P : Finset α → Prop) (X : Finset α) : ℝ := if P X then 0 else 1
def gate (G : Finset (Finset ℕ)) (X : Finset ℕ) := ∃ E ∈ G, E ⊆ X
def rho (z : ℝ) := 1 - Real.exp (-z)
def pen (I : Finset ℕ) (P : Finset ℕ → Prop) (l a : ℕ → ℝ) (X : Finset ℕ) :=
  if P X then (0:ℝ) else Real.exp (-(∑ i ∈ I, if P (insert i X) then 2 * l i * a i else 0))
def deg (I : Finset ℕ) (R : ℕ → ℕ → Prop) (l a : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ I, if R i j then l j * a j else 0
end
end GTree

namespace GTree
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {V W : Finset (Fin n)} {P Q : Finset (Fin n) → Prop} {q a b : ℝ}
abbrev Fam (n : ℕ) := Finset (Finset (Fin n))
def cost (q : ℝ) (C : Fam n) := ∑ E ∈ C, q ^ E.card
def covers (V : Finset (Fin n)) (P : Finset (Fin n) → Prop) (C : Fam n) :=
  (∀ E ∈ C, E ⊆ V ∧ E.Nonempty) ∧ (∀ X, P X → ∃ E ∈ C, E ⊆ X)
def pay (V : Finset (Fin n)) (P : Finset (Fin n) → Prop) (q a : ℝ) :=
  ∃ C, covers V P C ∧ cost q C ≤ a

lemma pay_sub (h : pay V P q a) (hs : V ⊆ W) (hQ : ∀ X, Q X → P X) : pay W Q q a := by
  obtain ⟨C,⟨hl,hc⟩,ha⟩ := h
  exact ⟨C,⟨fun E he => ⟨(hl E he).1.trans hs,(hl E he).2⟩, fun X hx => hc X (hQ X hx)⟩,ha⟩

lemma pay_add (hq : 0 < q) (h : pay V P q a) (k : pay V Q q b) :
    pay V (fun X => P X ∨ Q X) q (a + b) := by
  obtain ⟨C,⟨hl,hc⟩,ha⟩ := h
  obtain ⟨D,⟨hm,hd⟩,hb⟩ := k
  refine ⟨C ∪ D,⟨?_,?_⟩,?_⟩
  · exact fun E he => (mem_union.mp he).elim (hl E) (hm E)
  · intro X hx
    rcases hx with hp|hp
    · obtain ⟨E,he,hs⟩ := hc X hp
      exact ⟨E,mem_union_left _ he,hs⟩
    · obtain ⟨E,he,hs⟩ := hd X hp
      exact ⟨E,mem_union_right _ he,hs⟩
  · have hi : 0 ≤ cost q (C ∩ D) := sum_nonneg fun _ _ => by positivity
    have ht : cost q (C ∪ D) + cost q (C ∩ D) = cost q C + cost q D :=
      sum_union_inter
    linarith

lemma pay_sum {ι : Type} (hq : 0 < q) (I : Finset ι) (F : ι → Finset (Fin n) → Prop)
    (w : ι → ℝ) (h : ∀ i ∈ I, pay V (F i) q (w i)) :
    pay V (fun X => ∃ i ∈ I, F i X) q (∑ i ∈ I, w i) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,by simp [covers],by simp [cost]⟩
  | @insert i I hi ih =>
    rw [sum_insert hi]
    have hs := pay_add hq (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))
    exact pay_sub hs Subset.rfl (by simp)

lemma pay_mul (hq : 0 < q) (h : pay V P q a) (k : pay W Q q b) (hd : Disjoint V W) :
    pay (V ∪ W) (fun X => P X ∧ Q X) q (a * b) := by
  obtain ⟨C,⟨hl,hc⟩,ha⟩ := h
  obtain ⟨D,⟨hm,he⟩,hb⟩ := k
  let f := fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2
  have hsub : ∀ p ∈ C ×ˢ D, p.1 ⊆ V ∧ p.2 ⊆ W :=
    fun p hp => ⟨(hl _ (mem_product.mp hp).1).1,(hm _ (mem_product.mp hp).2).1⟩
  refine ⟨(C ×ˢ D).image f,⟨?_,?_⟩,?_⟩
  · intro E hE
    obtain ⟨⟨A,B⟩,hp,rfl⟩ := mem_image.mp hE
    exact ⟨union_subset_union (hsub _ hp).1 (hsub _ hp).2,
      (hl _ (mem_product.mp hp).1).2.mono (subset_union_left)⟩
  · rintro X ⟨hp,hq⟩
    obtain ⟨A,hA,sA⟩ := hc X hp
    obtain ⟨B,hB,sB⟩ := he X hq
    exact ⟨A ∪ B,mem_image.mpr ⟨(A,B),mem_product.mpr ⟨hA,hB⟩,rfl⟩,union_subset sA sB⟩
  · have ha₀ : 0 ≤ cost q C := sum_nonneg fun _ _ => by positivity
    have hb₀ : 0 ≤ cost q D := sum_nonneg fun _ _ => by positivity
    apply le_trans _ (mul_le_mul ha hb hb₀ (ha₀.trans ha))
    unfold cost
    rw [sum_mul_sum,← sum_product']
    have hf : Set.InjOn f ↑(C ×ˢ D) := by
      intro p hp r hr eq
      obtain ⟨p₁,p₂⟩ := hsub p hp
      obtain ⟨r₁,r₂⟩ := hsub r hr
      have h₁ : p.1 = r.1 := by
        ext x
        have h := Finset.ext_iff.mp eq x
        simp only [f,mem_union] at h
        exact ⟨fun a => (h.mp (.inl a)).resolve_right (fun b => disjoint_left.mp hd (p₁ a) (r₂ b)),
          fun a => (h.mpr (.inl a)).resolve_right (fun b => disjoint_left.mp hd (r₁ a) (p₂ b))⟩
      apply Prod.ext h₁
      ext x
      have h := Finset.ext_iff.mp eq x
      simp only [f,mem_union] at h
      exact ⟨fun a => (h.mp (.inr a)).resolve_left (fun b => disjoint_left.mp hd (r₁ b) (p₂ a)),
        fun a => (h.mpr (.inr a)).resolve_left (fun b => disjoint_left.mp hd (p₁ b) (r₂ a))⟩
    rw [sum_image hf]
    refine le_of_eq (sum_congr rfl fun p hp => ?_)
    dsimp [f]
    rw [card_union_of_disjoint (hd.mono (hsub _ hp).1 (hsub _ hp).2), pow_add]
def above (G : Finset (Finset ℕ)) (F : ℕ → Finset (Fin n) → Prop)
    (X : Finset (Fin n)) := ∃ E ∈ G, ∀ i ∈ E, F i X
end
end GTree

namespace GTree
open Finset
open scoped Classical
def Node {n : ℕ} (q b : ℝ) (V : Finset (Fin n)) (P : Finset (Fin n) → Prop) :=
  (∀ X, P X ↔ P (X ∩ V)) ∧
  ∃ Y ⊆ V, Y.Nonempty ∧ P Y ∧ (∀ T ⊂ Y, ¬ P T) ∧
  ∃ a : ℝ, 0 ≤ a ∧ pay V P q a ∧
    av (univ : Finset (Fin n)) (fun _ => rho (b*q)) (fail P) ≤
      Real.exp (-(max 0 (b - 2 * Real.log Y.card)) * a)
end GTree


namespace GTree
open Finset
open scoped Classical
variable {α : Type} [DecidableEq α]

theorem indInsert {i : α} {s : Finset α} (hi : i ∉ s) (p : α → ℝ) (f : Finset α → ℝ) :
    av (insert i s) p f = (1 - p i) * av s p f + p i * av s p (fun X => f (insert i X)) := by
  unfold av
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun X hX => ?_
    rw [prod_insert hi, ite_eq_right (notMem_mono (mem_powerset.mp hX) hi), mul_assoc]
  · refine sum_congr rfl fun X hX => ?_
    rw [prod_insert hi, ite_eq_left (mem_insert_self _ _), mul_assoc]
    congr 2
    refine prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := by rintro rfl; exact hi hj
    simp [hji]

theorem indConst (s : Finset α) (p : α → ℝ) (c : ℝ) :
    av s p (fun _ => c) = c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [av]
  | @insert i s hi ih =>
    rw [indInsert hi, ih]
    ring

omit [DecidableEq α] in
theorem indCong {s : Finset α} {p : α → ℝ} {f g : Finset α → ℝ}
    (h : ∀ X ⊆ s, f X = g X) : av s p f = av s p g := by
  unfold av
  exact sum_congr rfl fun X hX => congrArg (_ * ·) (h X (mem_powerset.mp hX))

theorem indUnion {A C : Finset α} (hd : Disjoint A C) (p : α → ℝ) (f : Finset α → ℝ) :
    av (A ∪ C) p f = av A p (fun X => av C p (fun Y => f (X ∪ Y))) := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [av]
  | @insert i A hi ih =>
    obtain ⟨hic,hd'⟩ := disjoint_insert_left.mp hd
    rw [insert_union, indInsert (show i ∉ A ∪ C by simp [hi, hic]), indInsert hi,
      ih hd', ih hd']
    simp only [insert_union]

omit [DecidableEq α] in
theorem indLin (A : Finset α) (p : α → ℝ) (g h : Finset α → ℝ) (a b : ℝ) :
    av A p (fun X => a * g X + b * h X) = a * av A p g + b * av A p h := by
  unfold av
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  ring

theorem indCase (A : Finset α) (p : α → ℝ) (P : Finset α → Prop)
    [DecidablePred P] (g h : ℝ) :
    av A p (fun X => if P X then h else g) =
      av A p (fail P) * g + (1 - av A p (fail P)) * h := by
  calc
    _ = av A p (fun X => (g-h) * fail P X + h * 1) := by
      apply indCong
      intro X _
      by_cases hx : P X <;> simp [fail,hx]
    _ = _ := by
      rw [indLin A p (fail P) (fun _ => 1), indConst]
      ring

theorem av_mono_prob (I : Finset ℕ) (p q : ℕ → ℝ) (f : Finset ℕ → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hq : ∀ i ∈ I, q i ≤ 1) (hpq : ∀ i ∈ I, p i ≤ q i)
    (hf : ∀ X Y, X ⊆ Y → f Y ≤ f X) : av I q f ≤ av I p f := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp [av]
  | @insert i I hi ih =>
    have hpi := hp i (mem_insert_self _ _)
    have hqi := hq i (mem_insert_self _ _)
    have hpqi := hpq i (mem_insert_self _ _)
    simp only [forall_mem_insert] at hp hq hpq
    have ih0 := ih f hp.2 hq.2 hpq.2 hf
    have ih1 := ih (fun X => f (insert i X)) hp.2 hq.2 hpq.2
      (fun X Y h => hf _ _ (insert_subset_insert i h))
    have hle : av I p (fun X => f (insert i X)) ≤ av I p f := by
      unfold av
      refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hf _ _ (subset_insert _ _)) ?_
      refine prod_nonneg fun j hj => ?_
      split
      · exact hp.2 j hj
      · exact sub_nonneg.mpr ((hpq.2 j hj).trans (hq.2 j hj))
    rw [indInsert hi, indInsert hi]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left ih0 (sub_nonneg.mpr hqi))
      (mul_le_mul_of_nonneg_left ih1 (hpi.trans hpqi)))
    nlinarith [mul_nonneg (sub_nonneg.mpr hpqi) (sub_nonneg.mpr hle)]

theorem indFactor {A C : Finset α} (hd : Disjoint A C) (p : α → ℝ)
    (P : Finset α → Prop) (g h : Finset α → ℝ)
    (hp : ∀ X ⊆ A, ∀ Y ⊆ C, P (X ∪ Y) ↔ P X)
    (hg : ∀ X ⊆ A, ∀ Y ⊆ C, g (X ∪ Y) = g Y)
    (hh : ∀ X ⊆ A, ∀ Y ⊆ C, h (X ∪ Y) = h Y) :
    av (A ∪ C) p (fun X => if P X then h X else g X) =
    av (A ∪ C) p (fail P) * av (A ∪ C) p g +
    (1 - av (A ∪ C) p (fail P)) * av (A ∪ C) p h := by
  have hm (f : Finset α → ℝ) (hf : ∀ X ⊆ A, ∀ Y ⊆ C, f (X ∪ Y) = f Y) :
      av (A ∪ C) p f = av C p f := by
    rw [indUnion hd, ← indConst A p (av C p f)]
    exact indCong fun X hx => indCong fun Y hy => hf X hx Y hy
  have hf : av (A ∪ C) p (fail P) = av A p (fail P) := by
    rw [indUnion hd]
    refine indCong fun X hx => ?_
    rw [← indConst C p (fail P X)]
    exact indCong fun Y hy => by simp only [fail, hp X hx Y hy]
  rw [hm g hg, hm h hh, hf, ← indCase, indUnion hd]
  refine indCong fun X hx => ?_
  by_cases hX : P X
  · rw [ite_eq_left hX]
    exact indCong fun Y hy => by simp [hp X hx Y hy, hX, hh X hx Y hy]
  · rw [ite_eq_right hX]
    exact indCong fun Y hy => by simp [hp X hx Y hy, hX, hg X hx Y hy]

set_option maxHeartbeats 1000000 in
theorem indep {n : ℕ} (I : Finset ℕ) (B : ℕ → Finset (Fin n))
    (F : ℕ → Finset (Fin n) → Prop) (p : Fin n → ℝ) (f : Finset ℕ → ℝ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (hs : ∀ i ∈ I, ∀ X, F i X ↔ F i (X ∩ B i)) :
    av (univ : Finset (Fin n)) p (fun X => f (I.filter (fun i => F i X))) =
    av I (fun i => 1 - av (univ : Finset (Fin n)) p (fail (F i))) f := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp only [filter_empty, indConst]; simp [av]
  | @insert i I hi ih =>
    have hd' : ∀ j ∈ I, ∀ k ∈ I, j ≠ k → Disjoint (B j) (B k) :=
      fun j hj k hk => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)
    have hs' : ∀ j ∈ I, ∀ X, F j X ↔ F j (X ∩ B j) :=
      fun j hj => hs j (mem_insert_of_mem hj)
    let C := (univ : Finset (Fin n)) \ B i
    have hdis : Disjoint (B i) C := by simp [C, disjoint_left]
    have hun : B i ∪ C = univ := by ext; simp [C]
    let T := fun X => I.filter (fun j => F j X)
    have hP (X) (hx : X ⊆ B i) (Y) (hy : Y ⊆ C) : F i (X ∪ Y) ↔ F i X := by
      have he : (X ∪ Y) ∩ B i = X := by
        ext a
        simp only [mem_inter, mem_union]
        exact ⟨fun h => h.1.resolve_right (fun ha => disjoint_left.mp hdis h.2 (hy ha)),
          fun h => ⟨.inl h, hx h⟩⟩
      simpa only [he] using hs i (mem_insert_self _ _) (X ∪ Y)
    have hT (X) (hx : X ⊆ B i) (Y) : T (X ∪ Y) = T Y := by
      ext j
      simp only [T, mem_filter]
      refine and_congr_right fun hj => ?_
      have hji : i ≠ j := by rintro rfl; exact hi hj
      have hdij := hd i (mem_insert_self _ _) j (mem_insert_of_mem hj) hji
      have he : (X ∪ Y) ∩ B j = Y ∩ B j := by
        ext a
        simp only [mem_inter, mem_union]
        exact ⟨fun h => ⟨h.1.resolve_left (fun ha => disjoint_left.mp hdij (hx ha) h.2),h.2⟩,
          fun h => ⟨.inr h.1, h.2⟩⟩
      exact (hs' j hj _).trans (by rw [he]; exact (hs' j hj Y).symm)
    have hfac := indFactor hdis p (F i) (fun X => f (T X)) (fun X => f (insert i (T X)))
      hP (fun X hx Y _ => by rw [hT X hx Y]) (fun X hx Y _ => by rw [hT X hx Y])
    rw [hun] at hfac
    rw [indInsert hi, ← ih f hd' hs', ← ih (fun Z => f (insert i Z)) hd' hs', sub_sub_cancel]
    refine Eq.trans (indCong ?_) hfac
    intro X _
    by_cases h : F i X <;> simp [filter_insert, h, T]

end GTree

namespace GTree
open Finset
open scoped Classical

theorem node_leaf {n : ℕ} {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (v : Fin n) :
    Node q b {v} (fun X => v ∈ X) := by
  refine ⟨by simp, {v}, Subset.rfl, singleton_nonempty _, mem_singleton_self _, ?_,
    q, hq.le, ?_, ?_⟩
  · intro T hT hv
    exact hT.2 (singleton_subset_iff.mpr hv)
  · exact ⟨{{v}}, by simp [covers], by simp [cost]⟩
  · let S := (univ : Finset (Fin n)).erase v
    let p := fun _ : Fin n => rho (b*q)
    let P := fun X : Finset (Fin n) => v ∈ X
    have hs : v ∉ S := notMem_erase _ _
    have h₀ : av S p (fail P) = 1 := by
      refine Eq.trans (indCong ?_) (indConst S p 1)
      intro X hx
      simp [fail, P, notMem_mono hx hs]
    have h₁ : av S p (fun X => fail P (insert v X)) = 0 := by
      simp [fail, P, indConst]
    have hav := indInsert hs p (fail P)
    rw [show insert v S = univ from insert_erase (mem_univ _), h₀, h₁] at hav
    rw [hav]
    simp [p,rho,max_eq_right hb]

theorem fail_mem {n : ℕ} {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b)
    (P : Finset (Fin n) → Prop) :
    0 ≤ av (univ : Finset (Fin n)) (fun _ => rho (b*q)) (fail P) ∧
    av (univ : Finset (Fin n)) (fun _ => rho (b*q)) (fail P) ≤ 1 := by
  let p := fun _ : Fin n => rho (b*q)
  let U := (univ : Finset (Fin n))
  have hp : 0 ≤ rho (b*q) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb hq.le)))
  have hq' : 0 ≤ 1 - rho (b*q) := by simpa [rho] using (Real.exp_pos (-(b*q))).le
  have hm (f g : Finset (Fin n) → ℝ) (h : ∀ X, f X ≤ g X) : av U p f ≤ av U p g := by
    refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X) ?_
    refine prod_nonneg fun i _ => ?_
    split
    · exact hp
    · exact hq'
  have h₀ := hm (fun _ => 0) (fail P) (by intro X; unfold fail; split <;> norm_num)
  have h₁ := hm (fail P) (fun _ => 1) (by intro X; unfold fail; split <;> norm_num)
  rw [indConst] at h₀ h₁
  exact ⟨h₀,h₁⟩

theorem prune {n : ℕ} (I : Finset ℕ) (F : ℕ → Finset (Fin n) → Prop)
    (G : Finset (Finset ℕ)) (hne : G.Nonempty) (hz : ∅ ∉ G) (hg : G ⊆ I.powerset) :
    ∃ J ⊆ I, ∃ H ⊆ G, H.Nonempty ∧ H ⊆ J.powerset ∧
    (∀ E ∈ H, ∀ L ∈ H, L ⊆ E → E ⊆ L) ∧
    (∀ i ∈ J, ∃ E ∈ H, i ∈ E) ∧ above G F = above H F := by
  let H := G.filter (fun E => ∀ L ∈ G, L ⊆ E → E ⊆ L)
  let J := H.biUnion id
  have hHG : H ⊆ G := filter_subset _ _
  have hmin (E) (hE : E ∈ G) : ∃ L ∈ H, L ⊆ E := by
    let K := G.filter (· ⊆ E)
    have hK : K.Nonempty := ⟨E, mem_filter.mpr ⟨hE,Subset.rfl⟩⟩
    obtain ⟨L,hL,hcard⟩ := K.exists_min_image Finset.card hK
    obtain ⟨hl,hle⟩ := mem_filter.mp hL
    refine ⟨L,mem_filter.mpr ⟨hl,?_⟩,hle⟩
    intro M hm hml
    exact (eq_of_subset_of_card_le hml (hcard M (mem_filter.mpr ⟨hm,hml.trans hle⟩))).symm.subset
  obtain ⟨E,hE⟩ := hne
  obtain ⟨L,hL,_⟩ := hmin E hE
  have hLne : L ≠ ∅ := by rintro rfl; exact hz (hHG hL)
  refine ⟨J,?_,H,hHG,⟨L,hL⟩,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨A,ha,hia⟩ := mem_biUnion.mp hi
    exact mem_powerset.mp (hg (hHG ha)) hia
  · intro A ha
    exact mem_powerset.mpr fun _ hx => mem_biUnion.mpr ⟨A,ha,hx⟩
  · exact fun A ha B hb => (mem_filter.mp ha).2 B (hHG hb)
  · exact fun i hi => mem_biUnion.mp hi
  · funext X
    apply propext
    constructor
    · rintro ⟨A,ha,hF⟩
      obtain ⟨M,hm,hma⟩ := hmin A ha
      exact ⟨M,hm,fun i hi => hF i (hma hi)⟩
    · rintro ⟨A,ha,hF⟩
      exact ⟨A,hHG ha,hF⟩

end GTree

namespace GTree
open Finset
open scoped Classical
noncomputable section

private def phi (z : ℝ) : ℝ := if z = 0 then 1 else (1 - Real.exp (-z)) / z

private lemma phi_mul (z : ℝ) : phi z * z = 1 - Real.exp (-z) := by
  by_cases h : z = 0
  · simp [h]
  · simp [phi,h]

private lemma exp_low (z : ℝ) : 1 - Real.exp (-z) ≤ z := by
  linarith [Real.add_one_le_exp (-z)]

private lemma phi_upper {z : ℝ} (hz : 0 ≤ z) : phi z ≤ 1 := by
  rcases hz.eq_or_lt with h|h
  · simp [← h,phi]
  · apply le_of_mul_le_mul_right _ h
    rw [phi_mul,one_mul]
    exact exp_low z

private lemma phi_lower {z : ℝ} (hz : 0 ≤ z) : Real.exp (-z) ≤ phi z := by
  rcases hz.eq_or_lt with h|h
  · simp [← h,phi]
  · apply le_of_mul_le_mul_right _ h
    rw [phi_mul]
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (Real.exp_pos (-z)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at e
    linarith

private lemma phi_shift {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    phi s ≤ phi (s+t) * Real.exp t := by
  by_cases h : s+t = 0
  · have e : t = 0 := by linarith
    simp [e]
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (add_nonneg hs ht) (Ne.symm h))
  rw [mul_right_comm,phi_mul,sub_mul,← Real.exp_add,show -(s+t)+t = -s by ring,
    one_mul,mul_add,phi_mul]
  linarith [Real.add_one_le_exp t,mul_le_mul_of_nonneg_right (phi_upper hs) ht]

private lemma phi_cover {s u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : Real.exp (-u) + Real.exp (-v) ≤ 1) :
    1 ≤ v * phi s + u * Real.exp s := by
  have hu' : Real.exp (-v) ≤ u := by linarith [exp_low u]
  have he1 : 1 ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  rcases le_total s v with h|h
  · have hb := mul_le_mul_of_nonneg_left (exp_low (v-s)) (Real.exp_pos (-s)).le
    rw [mul_sub,mul_one,← Real.exp_add,show -s + -(v-s) = -v by ring] at hb
    have hc := mul_le_mul_of_nonneg_right (phi_lower hs) (sub_nonneg.mpr h)
    linarith only [hb,hc,phi_mul s,he,exp_low u,mul_le_mul_of_nonneg_left he1 hu]
  · have hh := mul_le_mul_of_nonneg_right hu' (Real.exp_pos s).le
    rw [← Real.exp_add] at hh
    have h1 : 1 ≤ Real.exp (-v+s) := by linarith [Real.add_one_le_exp (-v+s)]
    exact le_add_of_nonneg_of_le (mul_nonneg hv ((Real.exp_pos _).le.trans (phi_lower hs))) (h1.trans hh)

private lemma edge_aux {s t u v : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : Real.exp (-u) + Real.exp (-v) ≤ 1) :
    Real.exp (-(s+t)) * Real.exp (-t) ≤
      v * Real.exp (-(s+t)) * phi (s+t) + u * Real.exp (-t) * phi t := by
  have h2 : Real.exp s ≤ phi t * Real.exp (s+t) := by
    have h := mul_le_mul_of_nonneg_right (phi_lower ht) (Real.exp_pos (s+t)).le
    rwa [← Real.exp_add,show -t+(s+t) = s by ring] at h
  have h3 := (phi_cover hs hu hv he).trans
    (add_le_add (mul_le_mul_of_nonneg_left (phi_shift hs ht) hv)
      (mul_le_mul_of_nonneg_left h2 hu))
  have h4 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (Real.exp_pos (-(s+t))).le (Real.exp_pos (-t)).le)
  have h5 (z : ℝ) : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [mul_one] at h4
  apply h4.trans
  apply le_of_eq
  calc
    _ = v * Real.exp (-(s+t)) * phi (s+t) * (Real.exp (-t) * Real.exp t) +
        u * Real.exp (-t) * phi t * (Real.exp (-(s+t)) * Real.exp (s+t)) := by ring
    _ = _ := by rw [h5,h5,mul_one,mul_one]

private lemma edge_bound {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : Real.exp (-u) + Real.exp (-v) ≤ 1) :
    Real.exp (-x) * Real.exp (-y) ≤
      v * Real.exp (-x) * phi x + u * Real.exp (-y) * phi y := by
  rcases le_total y x with h|h
  · simpa only [sub_add_cancel] using edge_aux (sub_nonneg.mpr h) hy hu hv he
  · rw [mul_comm,add_comm]
    rw [add_comm] at he
    simpa only [sub_add_cancel] using edge_aux (sub_nonneg.mpr h) hx hv hu he

private def rcost (I : Finset ℕ) (R : ℕ → ℕ → Prop) (a x : ℕ → ℝ) :=
  (∑ i ∈ I, a i * (1 - x i)) +
    ∑ i ∈ I, ∑ j ∈ I, if i < j ∧ R i j then a i * a j * (x i * x j) else 0

private lemma rcost_upd (I : Finset ℕ) (R : ℕ → ℕ → Prop) (a x : ℕ → ℝ) (k : ℕ) :
    rcost I R a x =
      x k * rcost I R a (Function.update x k 1) +
      (1 - x k) * rcost I R a (Function.update x k 0) := by
  unfold rcost
  rw [mul_add,mul_add,add_add_add_comm]
  congr 1 <;> rw [mul_sum,mul_sum,← sum_add_distrib]
  · refine sum_congr rfl fun i _ => ?_
    by_cases h : i = k <;> simp [Function.update,h] <;> ring
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases he : i < j ∧ R i j
    · simp only [ite_eq_left he]
      by_cases hi : i = k
      · have hj : j ≠ k := by rw [← hi]; exact he.1.ne'
        simp [Function.update,hi,hj]
        <;> ring
      · by_cases hj : j = k <;> simp [Function.update,hi,hj] <;> ring
    · simp [he]

private lemma round_aux (I : Finset ℕ) (R : ℕ → ℕ → Prop) (a : ℕ → ℝ)
    (T : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ T, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ y : ℕ → ℝ, (∀ i ∈ T, y i = 0 ∨ y i = 1) ∧
      (∀ i ∉ T, y i = x i) ∧ rcost I R a y ≤ rcost I R a x := by
  induction T using Finset.induction_on generalizing x with
  | empty => exact ⟨x,by simp,by simp,le_rfl⟩
  | @insert k T hk ih =>
    obtain ⟨hl,hu⟩ := hx k (mem_insert_self _ _)
    have step : ∃ b : ℝ, (b = 0 ∨ b = 1) ∧ rcost I R a (Function.update x k b) ≤ rcost I R a x := by
      by_cases h : rcost I R a (Function.update x k 0) ≤ rcost I R a x
      · exact ⟨0,.inl rfl,h⟩
      refine ⟨1,.inr rfl,?_⟩
      by_contra! h1
      have l := mul_lt_mul_of_pos_left (lt_of_not_ge h) (show 0 < 1 - x k by
        by_contra! e
        have he : x k = 1 := by linarith
        have hc := rcost_upd I R a x k
        rw [he] at hc
        linarith)
      have r := mul_le_mul_of_nonneg_left h1.le hl
      linarith only [l,r,rcost_upd I R a x k]
    obtain ⟨b,hb,le⟩ := step
    have hbnd (i) (hi : i ∈ T) : 0 ≤ Function.update x k b i ∧ Function.update x k b i ≤ 1 := by
      rw [Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ hi))]
      exact hx i (mem_insert_of_mem hi)
    obtain ⟨y,hy,ho,hc⟩ := ih _ hbnd
    refine ⟨y,?_,?_,hc.trans le⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rw [ho _ hk,Function.update_self]
        exact hb
      · exact hy _ hi
    · intro i hi
      rw [mem_insert,not_or] at hi
      rw [ho _ hi.2, Function.update_of_ne hi.1]

private lemma round_set (I : Finset ℕ) (R : ℕ → ℕ → Prop) (a x : ℕ → ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ S ⊆ I, (∑ i ∈ S, a i) +
      (∑ i ∈ I \ S, ∑ j ∈ I \ S, if i < j ∧ R i j then a i * a j else 0) ≤ rcost I R a x := by
  obtain ⟨y,hy,_,hc⟩ := round_aux I R a I x hx
  let S := I.filter fun i => y i = 0
  have sub : I \ S = I.filter (fun i => y i = 1) := by
    ext i
    by_cases h : i ∈ I
    · rcases hy i h with h0|h0 <;> simp [S,h,h0]
    · simp [S,h]
  refine ⟨S,filter_subset _ _, le_trans (le_of_eq ?_) hc⟩
  rw [sub]
  unfold rcost S
  rw [sum_filter,sum_filter]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rcases hy i hi with h|h <;> simp [h]
  · refine sum_congr rfl fun i hi => ?_
    rcases hy i hi with h|h
    · simp [h]
    · rw [ite_eq_left h,sum_filter]
      refine sum_congr rfl fun j hj => ?_
      rcases hy j hj with h'|h' <;> simp [h,h']

private lemma rdouble (I : Finset ℕ) (q p : ℕ → ℕ → ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ I, q i j + q j i ≤ p i j + p j i) :
    (∑ i ∈ I, ∑ j ∈ I, q i j) ≤ ∑ i ∈ I, ∑ j ∈ I, p i j := by
  have e : (∑ i ∈ I, ∑ j ∈ I, (q i j + q j i)) ≤
      (∑ i ∈ I, ∑ j ∈ I, (p i j + p j i)) :=
    sum_le_sum fun i hi => sum_le_sum (h i hi)
  simp only [sum_add_distrib] at e
  have eq (f : ℕ → ℕ → ℝ) :
      (∑ i ∈ I, ∑ j ∈ I, f j i) = ∑ i ∈ I, ∑ j ∈ I, f i j := sum_comm
  rw [eq q,eq p] at e
  linarith

theorem rounding (I : Finset ℕ) (R : ℕ → ℕ → Prop) (l a : ℕ → ℝ)
    (hr : ∀ i ∈ I, ∀ j ∈ I, R i j →
      R j i ∧ i ≠ j ∧ Real.exp (-l i) + Real.exp (-l j) ≤ 1)
    (hl : ∀ i ∈ I, 0 ≤ l i) (ha : ∀ i ∈ I, 0 ≤ a i) :
    ∃ S ⊆ I, (∑ i ∈ S, a i) +
      (∑ i ∈ I \ S, ∑ j ∈ I \ S, if i < j ∧ R i j then a i * a j else 0)
      ≤ ∑ i ∈ I, a i * (1 - Real.exp (-(2 * deg I R l a i))) := by
  let d := deg I R l a
  let x := fun i => Real.exp (-d i)
  have hd (i : ℕ) : 0 ≤ d i := by
    refine sum_nonneg fun j hj => ?_
    split
    · exact mul_nonneg (hl _ hj) (ha _ hj)
    · exact le_rfl
  have hx (i : ℕ) (_ : i ∈ I) : 0 ≤ x i ∧ x i ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hd i))⟩
  obtain ⟨S,hS,hc⟩ := round_set I R a x hx
  refine ⟨S,hS,hc.trans ?_⟩
  let q := fun i j => if i < j ∧ R i j then a i * a j * (x i * x j) else 0
  let p := fun i j => a i * x i * phi (d i) * (if R i j then l j * a j else 0)
  have each (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) (h : i < j) :
      q i j + q j i ≤ p i j + p j i := by
    by_cases e : R i j
    · obtain ⟨e',_,hb⟩ := hr i hi j hj e
      simp only [q,p,e,e',h,not_lt.mpr h.le,and_true,ite_true,ite_false,add_zero]
      have hh := mul_le_mul_of_nonneg_left
        (edge_bound (hd i) (hd j) (hl i hi) (hl j hj) hb)
        (mul_nonneg (ha i hi) (ha j hj))
      exact hh.trans (le_of_eq (by unfold x; ring))
    · have e' : ¬R j i := fun hij => e (hr j hj i hi hij).1
      simp [q,p,e,e']
  have both (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) :
      q i j + q j i ≤ p i j + p j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact each i hi j hj h
    · have e : ¬R i i := fun hii => (hr i hi i hi hii).2.1 rfl
      simp [q,p,e]
    · rw [add_comm,add_comm (p i j)]
      exact each j hj i hi h
  have hq := rdouble I q p both
  refine (add_le_add le_rfl hq).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have ep : Real.exp (-(2 * d i)) = x i * x i := by
    rw [two_mul,neg_add,Real.exp_add]
  change a i * (1 - x i) + (∑ j ∈ I, a i * x i * phi (d i) *
    (if R i j then l j * a j else 0)) ≤ a i * (1 - Real.exp (-(2 * d i)))
  rw [← mul_sum, ep]
  change a i * (1 - x i) + a i * x i * phi (d i) * d i ≤ a i * (1 - x i * x i)
  rw [mul_assoc (a i * x i),phi_mul]
  unfold x
  exact le_of_eq (by ring)

end
end GTree

namespace GTree
open Finset
open scoped Classical

theorem step (I : Finset ℕ) (P : Finset ℕ → Prop) (l a : ℕ → ℝ) (c : ℝ)
    (hp : ∀ X Y, X ⊆ Y → P X → P Y)
    (hl : ∀ i ∈ I, 0 ≤ l i) (ha : ∀ i ∈ I, 0 ≤ a i)
    (hed : ∀ X ⊆ I, ¬ P X → ∀ i ∈ I, ∀ j ∈ I, ¬ P (insert i X) →
      ¬ P (insert j X) → P (insert j (insert i X)) →
      Real.exp (-l i) + Real.exp (-l j) ≤ 1)
    (hc : ∀ X ⊆ I, ¬ P X → let U := I.filter (fun i => ¬ P (insert i X))
      ∀ S ⊆ U, c ≤ (∑ i ∈ I \ U, a i) + ((∑ i ∈ S, a i) +
        (∑ i ∈ U \ S, ∑ j ∈ U \ S, if i < j ∧ P (insert j (insert i X)) then a i * a j else 0))) :
    ∀ X ⊆ I, c * pen I P l a X ≤
      ∑ i ∈ I, a i * (pen I P l a X - pen I P l a (insert i X)) := by
  intro X hX
  by_cases h : P X
  · have hi (i : ℕ) := hp X (insert i X) (subset_insert _ _) h
    simp [pen,h,hi]
  let U := I.filter (fun i => ¬ P (insert i X))
  let R := fun i j => P (insert j (insert i X))
  have sub : U ⊆ I := filter_subset _ _
  have bad (i : ℕ) (hi : i ∈ U) : ¬P (insert i X) := (mem_filter.mp hi).2
  have hr (i : ℕ) (hi : i ∈ U) (j : ℕ) (hj : j ∈ U) (he : R i j) :
      R j i ∧ i ≠ j ∧ Real.exp (-l i) + Real.exp (-l j) ≤ 1 := by
    refine ⟨?_,?_,hed X hX h i (sub hi) j (sub hj) (bad i hi) (bad j hj) he⟩
    · unfold R at he ⊢
      rwa [insert_comm]
    · rintro rfl
      apply bad i hi
      simpa only [R,insert_idem] using he
  obtain ⟨S,hS,hb⟩ := rounding U R l a hr (fun i hi => hl i (sub hi)) (fun i hi => ha i (sub hi))
  have bound : c ≤ (∑ i ∈ I \ U, a i) +
      ∑ i ∈ U, a i * (1 - Real.exp (-(2 * deg U R l a i))) :=
    (hc X hX h S hS).trans (add_le_add le_rfl hb)
  have diff (i : ℕ) (hi : i ∈ U) :
      pen I P l a (insert i X) = pen I P l a X * Real.exp (-(2 * deg U R l a i)) := by
    unfold pen
    rw [ite_eq_right (bad i hi),ite_eq_right h,← Real.exp_add,← neg_add]
    congr 2
    unfold deg U
    rw [sum_filter,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : P (insert j X)
    · have he := hp _ _ (insert_subset_insert j (subset_insert i X)) hj
      simp [hj,he]
    · simp only [hj,not_false_eq_true,ite_true,ite_false,zero_add,R]
      split <;> ring
  have hpen : 0 ≤ pen I P l a X := by
    rw [pen,ite_eq_right h]
    exact (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_right bound hpen).trans (le_of_eq ?_)
  rw [add_mul,sum_mul,sum_mul,← sum_sdiff sub (f := fun i =>
    a i * (pen I P l a X - pen I P l a (insert i X)))]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have hhit : P (insert i X) := by
      by_contra hh
      exact hn (mem_filter.mpr ⟨hi,hh⟩)
    simp [pen,hhit]
  · refine sum_congr rfl fun i hi => ?_
    rw [diff i hi]
    ring

end GTree

namespace GTree
open Finset
open scoped Classical
noncomputable section

private def dGen (I : Finset ℕ) (a : ℕ → ℝ) (f : Finset ℕ → ℝ) (X : Finset ℕ) :=
  ∑ i ∈ I, a i * (f (insert i X) - f X)

private lemma dAv_insert {I : Finset ℕ} {i : ℕ} (hi : i ∉ I) (p : ℕ → ℝ)
    (f : Finset ℕ → ℝ) :
    av (insert i I) p f =
    (1 - p i) * av I p f + p i * av I p (fun X => f (insert i X)) := by
  have no {X : Finset ℕ} (h : X ∈ I.powerset) : i ∉ X :=
    fun h' => hi (mem_powerset.mp h h')
  have inj : Set.InjOn (insert i) (I.powerset : Set (Finset ℕ)) :=
    insert_erase_invOn.2.injOn.mono (fun _ h => no h)
  have dis : Disjoint I.powerset (I.powerset.image (insert i)) := by
    refine disjoint_left.mpr fun X hX hY => ?_
    obtain ⟨Y, _, rfl⟩ := mem_image.mp hY
    exact no hX (mem_insert_self _ _)
  unfold av
  rw [powerset_insert, sum_union dis, sum_image inj, mul_sum, mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro X hX
    rw [prod_insert hi, ite_eq_right (no hX), mul_assoc]
  · apply sum_congr rfl
    intro X hX
    rw [prod_insert hi, ite_eq_left (mem_insert_self _ _), mul_assoc]
    congr 2
    apply prod_congr rfl
    intro j hj
    have hne : j ≠ i := fun he => hi (he ▸ hj)
    simp [hne]

private lemma dAv_gen {I : Finset ℕ} {i : ℕ} (hi : i ∉ I) (p a : ℕ → ℝ)
    (f : Finset ℕ → ℝ) :
    av (insert i I) p (dGen (insert i I) a f) =
      (1 - p i) * (a i * (av I p (fun X => f (insert i X)) - av I p f) + av I p (dGen I a f)) +
      p i * av I p (dGen I a (fun X => f (insert i X))) := by
  rw [dAv_insert hi]
  have he (X : Finset ℕ) : dGen (insert i I) a f (insert i X) =
      dGen I a (fun Y => f (insert i Y)) X := by
    unfold dGen
    rw [sum_insert hi, insert_idem, sub_self, mul_zero, zero_add]
    exact sum_congr rfl fun j _ => by rw [insert_comm j i]
  simp_rw [he]
  congr 2
  unfold av
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro X hX
  unfold dGen
  rw [sum_insert hi]
  ring

private lemma dAv_deriv (I : Finset ℕ) (a : ℕ → ℝ) (f : Finset ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun u => av I (fun i => rho (u * a i)) f)
      (av I (fun i => rho (t * a i)) (dGen I a f)) t := by
  induction I using Finset.induction_on generalizing f with
  | empty =>
    simpa [av, dGen] using hasDerivAt_const t (f ∅)
  | @insert i I hi ih =>
    have he : HasDerivAt (fun u => Real.exp (-(u * a i)))
        (Real.exp (-(t * a i)) * (-a i)) t := by
      simpa using (((hasDerivAt_id' t).mul_const (a i)).neg.exp)
    have hp : HasDerivAt (fun u => rho (u * a i)) ((1 - rho (t * a i)) * a i) t := by
      simpa [rho] using (he.const_sub 1)
    rw [dAv_gen hi]
    simp_rw [dAv_insert hi]
    convert ((hp.const_sub 1).mul (ih f)).add (hp.mul (ih (fun X => f (insert i X)))) using 1
    ring

private lemma dWeight {α : Type} (I : Finset α) (a : α → ℝ) (t : ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (ht : 0 ≤ t) (X : Finset α) :
    0 ≤ ∏ i ∈ I, if i ∈ X then rho (t * a i) else 1 - rho (t * a i) := by
  apply prod_nonneg
  intro i hi
  have hi' := mul_nonneg ht (ha i hi)
  split
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hi'))
  · simpa [rho] using (Real.exp_pos (-(t * a i))).le

private lemma dAv_zero (I : Finset ℕ) (a : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    av I (fun i => rho (0 * a i)) f = f ∅ := by
  induction I using Finset.induction_on with
  | empty => simp [av]
  | @insert i I hi ih =>
    rw [dAv_insert hi, ih]
    simp [rho]

private lemma dAv_bound (I : Finset ℕ) (a : ℕ → ℝ) (f : Finset ℕ → ℝ) (T c : ℝ)
    (ha : ∀ i ∈ I, 0 ≤ a i) (ht : 0 ≤ T) (h0 : f ∅ ≤ 1)
    (hs : ∀ X ⊆ I, c * f X ≤ ∑ i ∈ I, a i * (f X - f (insert i X))) :
    av I (fun i => rho (T * a i)) f ≤ Real.exp (-T * c) := by
  let F := fun t => Real.exp (t * c) * av I (fun i => rho (t * a i)) f
  let G := fun t => Real.exp (t * c) *
    (c * av I (fun i => rho (t * a i)) f + av I (fun i => rho (t * a i)) (dGen I a f))
  have hd (t : ℝ) : HasDerivAt F (G t) t := by
    unfold F G
    convert (((hasDerivAt_id' t).mul_const c).exp.mul (dAv_deriv I a f t)) using 1
    ring
  have hn (t : ℝ) (ht' : 0 ≤ t) : G t ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    unfold av
    rw [mul_sum, ← sum_add_distrib]
    apply sum_nonpos
    intro X hX
    rw [mul_left_comm c, ← mul_add]
    apply mul_nonpos_of_nonneg_of_nonpos (dWeight I a t ha ht' X)
    have heq : dGen I a f X = -(∑ i ∈ I, a i * (f X - f (insert i X))) := by
      unfold dGen
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [heq, ← sub_eq_add_neg, sub_nonpos]
    exact hs X (mem_powerset.mp hX)
  have hanti : AntitoneOn F (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := G) (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t h => hn t (interior_subset h))
  have he : Real.exp (T*c) * av I (fun i => rho (T * a i)) f ≤ 1 := by
    apply (hanti (Set.mem_Ici.mpr le_rfl) ht ht).trans
    unfold F
    rw [dAv_zero, zero_mul, Real.exp_zero, one_mul]
    exact h0
  rw [neg_mul, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact he

private lemma dAv_mono (I : Finset ℕ) (p : ℕ → ℝ) (f g : Finset ℕ → ℝ)
    (h : ∀ i ∈ I, 0 ≤ p i ∧ p i ≤ 1) (hfg : ∀ X, f X ≤ g X) :
    av I p f ≤ av I p g := by
  unfold av
  refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (hfg X) ?_
  apply prod_nonneg
  intro i hi
  split
  · exact (h i hi).1
  · exact sub_nonneg.mpr (h i hi).2

private lemma dAv_lin (I : Finset ℕ) (p : ℕ → ℝ) (c d : ℝ) (f g : Finset ℕ → ℝ) :
    av I p (fun X => c * f X + d * g X) = c * av I p f + d * av I p g := by
  unfold av
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private lemma dAv_union (I : Finset ℕ) (p q r : ℕ → ℝ)
    (hr : ∀ i, r i = p i + q i - p i * q i) (f : Finset ℕ → ℝ) :
    av I r f = av I p (fun X => av I q (fun Y => f (X ∪ Y))) := by
  induction I using Finset.induction_on generalizing f with
  | empty => simp [av]
  | @insert i I hi ih =>
    rw [dAv_insert hi, ih, ih, dAv_insert hi]
    simp_rw [dAv_insert hi q, union_insert, insert_union, insert_idem]
    rw [dAv_lin, dAv_lin, hr]
    ring

private lemma dRho (z : ℝ) (hz : 0 ≤ z) : 0 ≤ rho z ∧ rho z ≤ 1 := by
  unfold rho
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)),
    sub_le_self _ (Real.exp_pos _).le⟩

private lemma dAv_fail (I : Finset ℕ) (P : Finset ℕ → Prop) (l a : ℕ → ℝ)
    (hp : ∀ X Y, X ⊆ Y → P X → P Y) (hl : ∀ i ∈ I, 0 ≤ l i)
    (ha : ∀ i ∈ I, 0 ≤ a i) (X : Finset ℕ) :
    av I (fun i => rho (2 * l i * a i)) (fun Y => fail P (X ∪ Y)) ≤ pen I P l a X := by
  by_cases hX : P X
  · have hz (Y : Finset ℕ) : fail P (X ∪ Y) = 0 :=
      ite_eq_left (hp X _ subset_union_left hX)
    simp [av, hz, pen, hX]
  unfold pen
  rw [ite_eq_right hX]
  induction I using Finset.induction_on with
  | empty => simp [av, fail, hX]
  | @insert i I hi ih =>
    let q := fun j => rho (2 * l j * a j)
    have hq : ∀ j ∈ insert i I, 0 ≤ q j ∧ q j ≤ 1 := fun j hj =>
      dRho _ (mul_nonneg (mul_nonneg (by norm_num) (hl _ hj)) (ha _ hj))
    have hqi := hq i (mem_insert_self _ _)
    have b := ih (fun j hj => hl j (mem_insert_of_mem hj)) (fun j hj => ha j (mem_insert_of_mem hj))
    rw [dAv_insert hi, sum_insert hi, neg_add, Real.exp_add]
    by_cases h : P (insert i X)
    · have hz (Y : Finset ℕ) : fail P (X ∪ insert i Y) = 0 := by
        apply ite_eq_left
        apply hp _ _ _ h
        rw [union_insert]
        exact insert_subset_insert i subset_union_left
      rw [ite_eq_left h, show av I q (fun Y => fail P (X ∪ insert i Y)) = 0 by simp only [av, hz, mul_zero, sum_const_zero],
          mul_zero, add_zero, rho, sub_sub_cancel]
      exact mul_le_mul_of_nonneg_left b (Real.exp_pos _).le
    · have hle := dAv_mono I q (fun Y => fail P (X ∪ insert i Y)) (fun Y => fail P (X ∪ Y))
        (fun j hj => hq j (mem_insert_of_mem hj)) (by
          intro Y
          unfold fail
          split
          · split <;> norm_num
          · rename_i hno
            have hn : ¬ P (X ∪ Y) := fun hy =>
              hno (hp _ _ (union_subset_union (Subset.refl _) (subset_insert _ _)) hy)
            rw [ite_eq_right hn])
      rw [ite_eq_right h, neg_zero, Real.exp_zero, one_mul]
      refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hqi.1)) ?_
      convert b using 1
      unfold q
      ring

theorem dyn (I : Finset ℕ) (P : Finset ℕ → Prop) (l a : ℕ → ℝ) (T c : ℝ)
    (hp : ∀ X Y, X ⊆ Y → P X → P Y) (hl : ∀ i ∈ I, 0 ≤ l i)
    (ha : ∀ i ∈ I, 0 ≤ a i) (ht : 0 ≤ T)
    (hs : ∀ X ⊆ I, c * pen I P l a X ≤
      ∑ i ∈ I, a i * (pen I P l a X - pen I P l a (insert i X))) :
    av I (fun i => rho ((T + 2 * l i) * a i)) (fail P) ≤ Real.exp (-T * c) := by
  have h0 : pen I P l a ∅ ≤ 1 := by
    unfold pen
    split
    · norm_num
    · rw [Real.exp_le_one_iff]
      apply neg_nonpos.mpr
      apply sum_nonneg
      intro i hi
      split
      · exact mul_nonneg (mul_nonneg (by norm_num) (hl i hi)) (ha i hi)
      · exact le_rfl
  refine le_trans ?_ (dAv_bound I a _ T c ha ht h0 hs)
  let p := fun i => rho (T * a i)
  let q := fun i => rho (2 * l i * a i)
  have hr (i : ℕ) : rho ((T + 2 * l i) * a i) = p i + q i - p i * q i := by
    unfold p q rho
    rw [add_mul, neg_add, Real.exp_add]
    ring
  rw [dAv_union I p q _ hr]
  exact dAv_mono I p _ _ (fun i hi => dRho _ (mul_nonneg ht (ha i hi)))
    (dAv_fail I P l a hp hl ha)

end
end GTree

namespace GTree
open Finset
open scoped Classical
variable {n : ℕ} {V : Finset (Fin n)} {q : ℝ} {I : Finset ℕ}
  {G : Finset (Finset ℕ)} {B : ℕ → Finset (Fin n)}
  {F : ℕ → Finset (Fin n) → Prop} {w : ℕ → ℝ}

lemma pay_gate (hq : 0 < q) (hg : G ⊆ I.powerset) (hz : ∅ ∉ G)
    (hsize : ∀ E ∈ G, E.card ≤ 2) (hv : ∀ i ∈ I, B i ⊆ V)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (hw : ∀ i ∈ I, pay (B i) (F i) q (w i)) (X : Finset ℕ) :
    let U := I.filter (fun i => ¬ gate G (insert i X))
    ∀ S ⊆ U, pay V (above G F) q ((∑ i ∈ I \ U, w i) + ((∑ i ∈ S, w i) +
      (∑ i ∈ U \ S, ∑ j ∈ U \ S, if i < j ∧ gate G (insert j (insert i X))
        then w i * w j else 0))) := by
  intro U S hS
  let L := U \ S
  have hU : U ⊆ I := filter_subset _ _
  have hL : L ⊆ I := sdiff_subset.trans hU
  have single (A : Finset ℕ) (hA : A ⊆ I) :
      pay V (fun Y => ∃ i ∈ A, F i Y) q (∑ i ∈ A, w i) := by
    exact pay_sum hq A F w fun i hi =>
      pay_sub (hw i (hA hi)) (hv i (hA hi)) (fun _ h => h)
  let R := fun i j => i < j ∧ gate G (insert j (insert i X))
  let edge := fun i j => if i < j ∧ gate G (insert j (insert i X)) then w i * w j else 0
  have pair (i : ℕ) (hi : i ∈ L) (j : ℕ) (hj : j ∈ L) :
      pay V (fun Y => R i j ∧ F i Y ∧ F j Y) q (edge i j) := by
    unfold edge
    split
    · rename_i hij
      apply pay_sub (pay_mul hq (hw i (hL hi)) (hw j (hL hj))
        (hd i (hL hi) j (hL hj) hij.1.ne)) (union_subset (hv i (hL hi)) (hv j (hL hj)))
      exact fun _ h => h.2
    · rename_i hij
      exact ⟨∅, ⟨by simp, fun _ h => (hij h.1).elim⟩, by simp [cost]⟩
  have edges := pay_sum hq L
    (fun i Y => ∃ j ∈ L, R i j ∧ F i Y ∧ F j Y)
    (fun i => ∑ j ∈ L, edge i j)
    (fun i hi => pay_sum hq L (fun j Y => R i j ∧ F i Y ∧ F j Y) (edge i) (pair i hi))
  apply pay_sub (pay_add hq (single (I \ U) sdiff_subset)
    (pay_add hq (single S (hS.trans hU)) edges)) Subset.rfl
  rintro Y ⟨E, hE, hF⟩
  have hI := mem_powerset.mp (hg hE)
  by_cases h₁ : ∃ i ∈ I \ U, F i Y
  · exact Or.inl h₁
  right
  by_cases h₂ : ∃ i ∈ S, F i Y
  · exact Or.inl h₂
  right
  have hEL : E ⊆ L := by
    intro i hi
    have hUi : i ∈ U := by
      by_contra hn
      exact h₁ ⟨i, mem_sdiff.mpr ⟨hI hi, hn⟩, hF i hi⟩
    exact mem_sdiff.mpr ⟨hUi, fun h => h₂ ⟨i, h, hF i hi⟩⟩
  have h0 : E.card ≠ 0 := fun h => hz (card_eq_zero.mp h ▸ hE)
  have h1 : E.card ≠ 1 := by
    intro h
    obtain ⟨i, rfl⟩ := card_eq_one.mp h
    have hUi := (mem_sdiff.mp (hEL (mem_singleton_self i))).1
    exact (mem_filter.mp hUi).2 ⟨{i}, hE, singleton_subset_iff.mpr (mem_insert_self i X)⟩
  have h2 : E.card = 2 := by have := hsize E hE; omega
  obtain ⟨i, j, hij, he⟩ : ∃ i j, i < j ∧ E = {i, j} := by
    obtain ⟨u, v, huv, he⟩ := card_eq_two.mp h2
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, he⟩
    · exact ⟨v, u, h, he.trans (pair_comm _ _)⟩
  have hi : i ∈ E := by simp [he]
  have hj : j ∈ E := by simp [he]
  refine ⟨i, hEL hi, j, hEL hj, ⟨hij, E, hE, ?_⟩, hF i hi, hF j hj⟩
  rw [he]
  intro k hk
  rcases mem_insert.mp hk with rfl | hk
  · exact mem_insert_of_mem (mem_insert_self _ _)
  · rw [mem_singleton] at hk
    exact mem_insert.mpr (Or.inl hk)

end GTree

namespace GTree
open Finset
open scoped Classical

set_option maxHeartbeats 800000 in
theorem rank_join {n : ℕ} (I : Finset ℕ) (B : ℕ → Finset (Fin n))
    (F : ℕ → Finset (Fin n) → Prop) (G : Finset (Finset ℕ)) (Y : ℕ → Finset (Fin n))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (hs : ∀ i ∈ I, ∀ X, F i X ↔ F i (X ∩ B i))
    (hy : ∀ i ∈ I, Y i ⊆ B i ∧ (Y i).Nonempty ∧ F i (Y i) ∧ ∀ T ⊂ Y i, ¬ F i T)
    (hg : G ⊆ I.powerset) (hne : G.Nonempty) (hz : ∅ ∉ G)
    (hm : ∀ E ∈ G, ∀ H ∈ G, H ⊆ E → E ⊆ H) :
    ∃ Z ⊆ I.biUnion B, Z.Nonempty ∧ (∃ E ∈ G, ∀ i ∈ E, F i Z) ∧
      (∀ T ⊂ Z, ¬ ∃ E ∈ G, ∀ i ∈ E, F i T) ∧
      (∀ E ∈ G, (∑ i ∈ E, (Y i).card) ≤ Z.card) := by
  obtain ⟨E,hE,hmax⟩ := G.exists_max_image (fun H => ∑ i ∈ H, (Y i).card) hne
  have hei : E ⊆ I := mem_powerset.mp (hg hE)
  let Z := E.biUnion Y
  have hloc {i : ℕ} (hi : i ∈ I) {a : Fin n} (ha : a ∈ Z) (hb : a ∈ B i) :
      i ∈ E ∧ a ∈ Y i := by
    obtain ⟨j,hj,haj⟩ := mem_biUnion.mp ha
    have he : i = j := by
      by_contra h
      exact disjoint_left.mp (hd i hi j (hei hj) h) hb ((hy j (hei hj)).1 haj)
    exact he.symm ▸ And.intro hj haj
  refine ⟨Z, ?_, ?_, ⟨E,hE,?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨j,hj,haj⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨j,hei hj,(hy j (hei hj)).1 haj⟩
  · have en : E ≠ ∅ := by rintro rfl; exact hz hE
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr en
    obtain ⟨a,ha⟩ := (hy i (hei hi)).2.1
    exact ⟨a,mem_biUnion.mpr ⟨i,hi,ha⟩⟩
  · intro i hi
    have he : Z ∩ B i = Y i := by
      ext a
      rw [mem_inter]
      exact ⟨fun h => (hloc (hei hi) h.1 h.2).2,
        fun h => ⟨mem_biUnion.mpr ⟨i,hi,h⟩,(hy i (hei hi)).1 h⟩⟩
    rw [hs i (hei hi) Z, he]
    exact (hy i (hei hi)).2.2.1
  · rintro T ht ⟨H,hH,hF⟩
    have hiH : H ⊆ I := mem_powerset.mp (hg hH)
    have hreq (i) (hi : i ∈ H) : Y i ⊆ T ∩ B i := by
      by_contra h
      have hsub : T ∩ B i ⊆ Y i := by
        intro a ha
        obtain ⟨hat,hab⟩ := mem_inter.mp ha
        exact (hloc (hiH hi) (ht.1 hat) hab).2
      exact (hy i (hiH hi)).2.2.2 _ ⟨hsub,h⟩ ((hs i (hiH hi) T).mp (hF i hi))
    have hhe : H ⊆ E := by
      intro i hi
      obtain ⟨a,ha⟩ := (hy i (hiH hi)).2.1
      obtain ⟨hat,hab⟩ := mem_inter.mp (hreq i hi ha)
      exact (hloc (hiH hi) (ht.1 hat) hab).1
    apply ht.2
    intro a ha
    obtain ⟨i,hi,haj⟩ := mem_biUnion.mp ha
    exact (mem_inter.mp (hreq i (hm E hE H hH hhe hi) haj)).1
  · have hp : (E : Set ℕ).PairwiseDisjoint Y := by
      intro i hi j hj hij
      exact (hd i (hei hi) j (hei hj) hij).mono (hy i (hei hi)).1 (hy j (hei hj)).1
    unfold Z
    rw [card_biUnion hp]
    exact hmax

end GTree

namespace GTree
open Finset
open scoped Classical

set_option maxHeartbeats 600000 in
theorem bound_node {n : ℕ} {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b)
    (I : Finset ℕ) (B : ℕ → Finset (Fin n)) (F : ℕ → Finset (Fin n) → Prop)
    (G : Finset (Finset ℕ)) (l a : ℕ → ℝ) (T c : ℝ)
    (hg : G ⊆ I.powerset) (hz : ∅ ∉ G) (hsize : ∀ E ∈ G, E.card ≤ 2)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (hs : ∀ i ∈ I, ∀ X, F i X ↔ F i (X ∩ B i))
    (hl : ∀ i ∈ I, 0 ≤ l i) (ha : ∀ i ∈ I, 0 ≤ a i) (ht : 0 ≤ T)
    (hw : ∀ i ∈ I, pay (B i) (F i) q (a i))
    (hm : ∀ w, pay (I.biUnion B) (above G F) q w → c ≤ w)
    (hed : ∀ E ∈ G, ∀ i ∈ E, ∀ j ∈ E, i ≠ j → Real.exp (-l i) + Real.exp (-l j) ≤ 1)
    (hpr : ∀ i ∈ I, av (univ : Finset (Fin n)) (fun _ => rho (b*q)) (fail (F i))
      ≤ Real.exp (-(T + 2 * l i) * a i)) :
    av (univ : Finset (Fin n)) (fun _ => rho (b*q)) (fail (above G F)) ≤ Real.exp (-T * c) := by
  have hmono : ∀ X Y, X ⊆ Y → gate G X → gate G Y := by
    rintro X Y hXY ⟨E, hE, he⟩
    exact ⟨E, hE, he.trans hXY⟩
  have hfail : fail (above G F) = fun X => fail (gate G) (I.filter (fun i => F i X)) := by
    funext X
    have hiff : above G F X ↔ gate G (I.filter (fun i => F i X)) := by
      constructor
      · rintro ⟨E, hE, he⟩
        exact ⟨E, hE, fun i hi => mem_filter.mpr ⟨mem_powerset.mp (hg hE) hi, he i hi⟩⟩
      · rintro ⟨E, hE, he⟩
        exact ⟨E, hE, fun i hi => (mem_filter.mp (he hi)).2⟩
    simp only [fail, hiff]
  rw [hfail, indep I B F _ (fail (gate G)) hd hs]
  refine le_trans ?_ (dyn I (gate G) l a T c hmono hl ha ht ?_)
  · apply av_mono_prob
    · intro i hi
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg (add_nonneg ht (mul_nonneg (by norm_num) (hl i hi))) (ha i hi))))
    · intro i _
      exact sub_le_self _ (fail_mem hq hb (F i)).1
    · intro i hi
      rw [rho, ← neg_mul]
      exact sub_le_sub_left (hpr i hi) 1
    · intro X Y hXY
      by_cases hx : gate G X
      · simp [fail, hx, hmono X Y hXY hx]
      · simp [fail, hx]
        split <;> norm_num
  · apply step I (gate G) l a c hmono hl ha
    · rintro X _ _ i _ j _ hi hj ⟨E, hE, he⟩
      have hie : i ∈ E := by
        by_contra hn
        refine hj ⟨E, hE, fun k hk => ?_⟩
        rcases mem_insert.mp (he hk) with rfl | hk'
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem ((mem_insert.mp hk').resolve_left (fun h => hn (h ▸ hk)))
      have hje : j ∈ E := by
        by_contra hn
        exact hi ⟨E, hE, fun k hk =>
          (mem_insert.mp (he hk)).resolve_left (fun h => hn (h ▸ hk))⟩
      apply hed E hE i hie j hje
      intro h
      subst j
      rw [insert_idem] at he
      exact hi ⟨E, hE, he⟩
    · intro X _ _ U S hS
      have hv : ∀ i ∈ I, B i ⊆ I.biUnion B :=
        fun i hi _ hk => mem_biUnion.mpr ⟨i, hi, hk⟩
      exact hm _ (pay_gate hq hg hz hsize hv hd hw X S hS)

end GTree


namespace GTree
open Finset
open scoped Classical
variable {n : ℕ} {q b : ℝ}

lemma pay_min {V : Finset (Fin n)} {P : Finset (Fin n) → Prop} {a : ℝ}
    (hq : 0 < q) (h : pay V P q a) :
    ∃ c : ℝ, 0 ≤ c ∧ pay V P q c ∧ ∀ w, pay V P q w → c ≤ w := by
  obtain ⟨C,hC,_⟩ := h
  let S := (univ : Finset (Fam n)).filter (covers V P)
  obtain ⟨D,hD,hmin⟩ := exists_min_image S (cost q) ⟨C,mem_filter.mpr ⟨mem_univ _,hC⟩⟩
  refine ⟨cost q D,sum_nonneg (fun _ _ => by positivity),⟨D,(mem_filter.mp hD).2,le_rfl⟩,?_⟩
  rintro w ⟨A,hA,hw⟩
  exact (hmin A (mem_filter.mpr ⟨mem_univ _,hA⟩)).trans hw

lemma node_ext {V W : Finset (Fin n)} {P : Finset (Fin n) → Prop} (h : Node q b V P)
    (hv : V ⊆ W) : Node q b W P := by
  obtain ⟨hs,Y,hy,hn,hf,hm,a,ha,hp,he⟩ := h
  refine ⟨?_,Y,hy.trans hv,hn,hf,hm,a,ha,pay_sub hp hv (fun _ h => h),he⟩
  intro X
  rw [hs X,hs (X ∩ W),inter_assoc,inter_eq_right.mpr hv]

lemma above_local {I : Finset ℕ} {G : Finset (Finset ℕ)} {B : ℕ → Finset (Fin n)}
    {F : ℕ → Finset (Fin n) → Prop} (hg : G ⊆ I.powerset)
    (hs : ∀ i ∈ I, ∀ X, F i X ↔ F i (X ∩ B i)) :
    ∀ X, above G F X ↔ above G F (X ∩ I.biUnion B) := by
  intro X
  have eq (E : Finset ℕ) (hE : E ∈ G) (i : ℕ) (hi : i ∈ E) :
      F i X ↔ F i (X ∩ I.biUnion B) := by
    have h := mem_powerset.mp (hg hE) hi
    rw [hs i h X,hs i h (X ∩ I.biUnion B),inter_assoc,
      inter_eq_right.mpr (subset_biUnion_of_mem B h)]
  exact ⟨fun ⟨E,he,hf⟩ => ⟨E,he,fun i hi => (eq E he i hi).mp (hf i hi)⟩,
    fun ⟨E,he,hf⟩ => ⟨E,he,fun i hi => (eq E he i hi).mpr (hf i hi)⟩⟩



set_option maxHeartbeats 1600000 in
theorem node_core (hq : 0 < q) (hb : 0 ≤ b) (I : Finset ℕ) (B : ℕ → Finset (Fin n))
    (F : ℕ → Finset (Fin n) → Prop) (G : Finset (Finset ℕ)) (hne : G.Nonempty)
    (hz : ∅ ∉ G) (hg : G ⊆ I.powerset) (hsize : ∀ E ∈ G, E.card ≤ 2)
    (hn : ∀ i ∈ I, Node q b (B i) (F i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (hm : ∀ E ∈ G, ∀ H ∈ G, H ⊆ E → E ⊆ H) (huse : ∀ i ∈ I, ∃ E ∈ G, i ∈ E) :
    Node q b (I.biUnion B) (above G F) := by
  have hs := fun i hi => (hn i hi).1
  have ht := fun i hi => (hn i hi).2
  choose! Y hsub hneY hfy hmin hpay using ht
  choose! a ha hw hp using hpay
  have hy : ∀ i ∈ I, Y i ⊆ B i ∧ (Y i).Nonempty ∧ F i (Y i) ∧ ∀ T ⊂ Y i, ¬ F i T :=
    fun i hi => ⟨hsub i hi,hneY i hi,hfy i hi,hmin i hi⟩
  obtain ⟨Z,hzS,hzN,hzF,hzM,hZ⟩ := rank_join I B F G Y hd hs hy hg hne hz hm
  have htmp := pay_gate hq hg hz hsize (fun i hi => subset_biUnion_of_mem B hi)
    hd hw ∅ ∅ (empty_subset _)
  obtain ⟨c,hc,hcp,hcm⟩ := pay_min hq htmp
  refine ⟨above_local hg hs,Z,hzS,hzN,hzF,hzM,c,hc,hcp,?_⟩
  by_cases ht₀ : 0 ≤ b - 2 * Real.log Z.card
  swap
  · rw [max_eq_left (le_of_not_ge ht₀),neg_zero,zero_mul,Real.exp_zero]
    exact (fail_mem hq hb _).2
  rw [max_eq_right ht₀]
  have hzp : 0 < (Z.card : ℝ) := by exact_mod_cast hzN.card_pos
  have hyp (i) (hi : i ∈ I) : 0 < ((Y i).card : ℝ) := by exact_mod_cast (hneY i hi).card_pos
  let l := fun i => Real.log Z.card - Real.log (Y i).card
  have hl (i) (hi : i ∈ I) : 0 ≤ l i := by
    obtain ⟨E,he,hiE⟩ := huse i hi
    have le := (single_le_sum (f := fun j => (Y j).card)
      (fun _ _ => Nat.zero_le _) hiE).trans (hZ E he)
    exact sub_nonneg.mpr (Real.log_le_log (hyp i hi) (by exact_mod_cast le))
  have expl (i) (hi : i ∈ I) : Real.exp (-l i) = ((Y i).card : ℝ) / Z.card := by
    dsimp [l]
    rw [neg_sub, Real.exp_sub, Real.exp_log (hyp i hi), Real.exp_log hzp]



  refine bound_node hq hb I B F G l a _ c hg hz hsize hd hs hl ha ht₀ hw hcm ?_ ?_
  · intro E he i hi j hj hnij
    have hE := mem_powerset.mp (hg he)
    rw [expl i (hE hi),expl j (hE hj),← add_div,div_le_iff₀ hzp,one_mul]
    have hs' : ({i,j} : Finset ℕ) ⊆ E := by
      intro k hk
      rcases mem_insert.mp hk with h|h
      · exact h.symm ▸ hi
      · exact (mem_singleton.mp h).symm ▸ hj
    have le := (sum_le_sum_of_subset_of_nonneg (f := fun k => (Y k).card)
      hs' (fun _ _ _ => Nat.zero_le _)).trans (hZ E he)
    rw [sum_pair hnij] at le
    exact_mod_cast le
  · intro i hi
    have e : b - 2 * Real.log Z.card + 2 * l i = b - 2 * Real.log (Y i).card := by
      dsimp [l]
      ring
    rw [e]
    exact (hp i hi).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (le_max_right _ _)) (ha i hi)))


theorem node_gate (hq : 0 < q) (hb : 0 ≤ b) (I : Finset ℕ) (B : ℕ → Finset (Fin n))
    (F : ℕ → Finset (Fin n) → Prop) (G : Finset (Finset ℕ)) (hne : G.Nonempty)
    (hz : ∅ ∉ G) (hg : G ⊆ I.powerset) (hsize : ∀ E ∈ G, E.card ≤ 2)
    (hn : ∀ i ∈ I, Node q b (B i) (F i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) :
    Node q b (I.biUnion B) (above G F) := by
  obtain ⟨J,hJ,H,hH,ne,sub,hm,hu,he⟩ := prune I F G hne hz hg
  rw [he]
  apply node_ext (node_core hq hb J B F H ne (fun h => hz (hH h)) sub
    (fun E h => hsize E (hH h)) (fun i hi => hn i (hJ hi))
    (fun i hi j hj => hd i (hJ hi) j (hJ hj)) hm hu)
  exact biUnion_subset.mpr fun i hi => subset_biUnion_of_mem B (hJ hi)
end GTree



section

open Finset GTree

private lemma tree_prod {n : ℕ} (X : Finset (Fin n)) (p : ℝ)
    (d : ∀ i : Fin n, Decidable (i ∈ X)) :
    (∏ i : Fin n, @ite ℝ (i ∈ X) (d i) p (1 - p)) = p ^ X.card * (1-p) ^ (n-X.card) := by
  rw [prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, univ_inter,
    prod_const,prod_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]



theorem Conjectures.ArxivProblems.CoverGraphtree :
∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
let mass := fun (x : ℝ) (X : Finset (Fin n)) => x ^ X.card * (1-x) ^ (n-X.card)
let rho := fun z : ℝ => 1 - Real.exp (-z)
let tau := fun (q : ℝ) (H : Finset (Finset (Fin n))) =>
  sInf {w : ℝ | ∃ G ∈ S.powerset, ∅ ∉ G ∧ (∀ E ∈ H, hit G E) ∧ w = ∑ T ∈ G, q ^ T.card}
∀ (H : Finset (Finset (Fin n))) (r : ℕ) (q b : ℝ), ∅ ∉ H → 1 ≤ r → 0 < q → 0 ≤ b →
let tree := fun (V : Finset (Fin n)) (P : Finset (Fin n) → Prop) =>
  ∀ D : Finset (Fin n) → (Finset (Fin n) → Prop) → Prop,
  (∀ v : Fin n, D {v} (fun X => v ∈ X)) →
  (∀ (I : Finset ℕ) (B : ℕ → Finset (Fin n)) (F : ℕ → Finset (Fin n) → Prop)
    (G : Finset (Finset ℕ)), G.Nonempty → ∅ ∉ G → G ⊆ I.powerset →
    (∀ E ∈ G, E.card ≤ 2) →
    (∀ i ∈ I, D (B i) (F i)) → (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) →
    D (I.biUnion B) (fun X => ∃ E ∈ G, ∀ i ∈ E, F i X)) → D V P
(∃ V ⊆ U, tree V (hit H)) →
(∀ E ∈ H, (∀ T ⊂ E, T ∉ H) → E.card ≤ r) →
(∑ X ∈ S.filter (fun X => ¬ hit H X), mass (rho (b*q)) X) ≤
Real.exp (-(max 0 (b - 2 * Real.log r)) * tau q H) := by
  intro n U S hit mass rho tau H r q b _ _ hq hb tree htree hrank
  letI := Classical.propDecidable
  obtain ⟨V,_,hV⟩ := htree
  have hn : Node q b V (hit H) := by
    refine hV (Node q b) (node_leaf hq hb) ?_
    intro I B F G hg hz hs he hi hd
    have hil : (fun x y : Fin n => Classical.propDecidable (x = y)) =
        instDecidableEqFin n := Subsingleton.elim _ _
    rw [hil]
    exact node_gate hq hb I B F G hg hz hs he hi hd
  obtain ⟨_,Y,_,hy,hY,hmin,a,ha,⟨C,⟨hC,hcover⟩,hc⟩,hav⟩ := hn
  have hyH : Y ∈ H := by
    obtain ⟨E,hE,he⟩ := hY
    have e : E = Y := by
      apply Subset.antisymm he
      by_contra h
      exact hmin E ⟨he,h⟩ ⟨E,hE,Subset.rfl⟩
    exact e ▸ hE
  have hcY : Y.card ≤ r :=
    hrank Y hyH (fun T hT h => hmin T hT ⟨T,h,Subset.rfl⟩)
  have ht : tau q H ≤ a := by
    refine le_trans ?_ hc
    unfold tau
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro w ⟨D,_,_,_,rfl⟩
      exact sum_nonneg fun _ _ => by positivity
    · refine ⟨C, mem_powerset.mpr ?_, ?_, ?_, rfl⟩
      · exact fun T _ => mem_powerset.mpr (subset_univ T)
      · exact fun he => not_nonempty_empty (hC _ he).2
      · exact fun E he => hcover E ⟨E,he,Subset.rfl⟩
  have hm : (∑ X ∈ S.filter (fun X => ¬ hit H X), mass (rho (b*q)) X) =
      av U (fun _ => rho (b*q)) (fail (hit H)) := by
    rw [sum_filter,av]
    refine sum_congr rfl fun X _ => ?_
    by_cases h : hit H X
    · simp [h,fail]
    · simp [h,fail,mass,U]
      exact (tree_prod X _ _).symm
  rw [hm]
  refine hav.trans (Real.exp_le_exp.mpr ?_)
  have hp : 0 < (Y.card : ℝ) := by exact_mod_cast hy.card_pos
  have hl := Real.log_le_log hp (show (Y.card : ℝ) ≤ r by exact_mod_cast hcY)
  have he : max 0 (b - 2 * Real.log r) ≤ max 0 (b - 2 * Real.log Y.card) :=
    max_le_max le_rfl (by linarith)
  rw [neg_mul,neg_mul,neg_le_neg_iff]
  exact (mul_le_mul_of_nonneg_left ht (le_max_left _ _)).trans
    (mul_le_mul_of_nonneg_right he ha)

end
