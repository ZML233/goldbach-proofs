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
namespace Comp
open Finset GTree
open scoped Classical
noncomputable section
abbrev Fam (n : ℕ) := Finset (Finset (Fin n))
variable {n : ℕ}
def hit (H : Fam n) (X : Finset (Fin n)) := ∃ E ∈ H, E ⊆ X
def price (q : ℝ) (C : Fam n) := ∑ E ∈ C, q ^ E.card
def tau (q : ℝ) (H : Fam n) :=
  sInf {w : ℝ | ∃ C : Fam n, ∅ ∉ C ∧ (∀ E ∈ H, hit C E) ∧ w = price q C}
def cut (H : Fam n) (i : ℕ) := H.filter (fun E => E.card ≤ 2^i)
def res (H : Fam n) (X : Finset (Fin n)) := H.image (fun E => E \ X)
def supp (H : Fam n) := H.biUnion id
def val (q : ℝ) (H : Fam n) (k : ℕ) := ∑ i ∈ range k, tau q (cut H i)
def loss (q : ℝ) (H : Fam n) (k : ℕ) (X : Finset (Fin n)) :=
  max 0 (val q H (k+1) - val q (res H X) k)
def score (A q : ℝ) (H : Fam n) (k : ℕ) (X : Finset (Fin n)) :=
  if hit H X then 0 else Real.exp (A/2 * loss q H k X)
def win (H : Fam n) (X : Finset (Fin n)) : ℝ := if hit H X then 1 else 0
def avg (A q : ℝ) (f : Finset (Fin n) → ℝ) :=
  av univ (fun _ => rho (A*q)) f
def alpha (k : ℕ) : ℝ := 1/4 + (1/2 : ℝ)^(k+2)
def ok (A q : ℝ) (H : Fam n) (k : ℕ) :=
  avg A q (score A q H k) + alpha k * avg A q (win H) ≤ 1
def valid (H : Fam n) (k : ℕ) := ∅ ∉ H ∧ ∀ E ∈ H, E.card ≤ 2^k
def prog (C : ℕ) (q : ℝ) (H : Fam n) (k : ℕ) :=
  ∃ b : Finset (Fin n) → ℝ, ∀ X, ¬ hit H X →
    0 ≤ b X ∧ b X ≤ (C:ℝ)*2^k ∧
    (∀ Y, X ⊆ Y → ¬ hit H Y → b X ≤ b Y) ∧
    3*tau q H/(4*q) ≤ (((univ : Finset (Fin n)).filter
      (fun v => hit H (insert v X) ∨ b X + 1 ≤ b (insert v X))).card : ℝ)
end
end Comp

namespace Comp
open Finset GTree
open scoped Classical
variable {n i : ℕ} {G H : Fam n} {q : ℝ} {X : Finset (Fin n)}

private theorem pr_min (_hq : 0 < q) (hz : ∅ ∉ G) :
    ∃ C : Fam n, ∅ ∉ C ∧ (∀ E ∈ G, hit C E) ∧ tau q G = price q C ∧
      ∀ D : Fam n, ∅ ∉ D → (∀ E ∈ G, hit D E) → tau q G ≤ price q D := by
  let S := (univ : Finset (Fam n)).filter fun C => ∅ ∉ C ∧ ∀ E ∈ G, hit C E
  have hs : G ∈ S :=
    mem_filter.mpr ⟨mem_univ _,hz,fun E he => ⟨E,he,Subset.rfl⟩⟩
  obtain ⟨C,hC,hmin⟩ := S.exists_min_image (price q) ⟨G,hs⟩
  obtain ⟨hc,hcov⟩ := (mem_filter.mp hC).2
  have ht : tau q G = price q C := by
    apply IsLeast.csInf_eq
    refine ⟨⟨C,hc,hcov,rfl⟩,?_⟩
    rintro w ⟨D,hd,hD,rfl⟩
    exact hmin D (mem_filter.mpr ⟨mem_univ _,hd,hD⟩)
  refine ⟨C,hc,hcov,ht,fun D hd hD => ?_⟩
  rw [ht]
  exact hmin D (mem_filter.mpr ⟨mem_univ _,hd,hD⟩)

theorem tau_nn (hq : 0 < q) (hz : ∅ ∉ G) : 0 ≤ tau q G := by
  obtain ⟨C,_,_,ht,_⟩ := pr_min hq hz
  rw [ht]
  exact sum_nonneg fun _ _ => by positivity

theorem tau_cov (hq : 0 < q) (hz : ∅ ∉ G) (hk : ∅ ∉ H) (h : ∀ E ∈ G, hit H E) :
    tau q G ≤ tau q H := by
  obtain ⟨C,_,_,_,hmin⟩ := pr_min hq hz
  obtain ⟨D,hd,hcov,ht,_⟩ := pr_min hq hk
  rw [ht]
  apply hmin D hd
  intro E he
  obtain ⟨T,ht',hs⟩ := h E he
  obtain ⟨U,hu,hu'⟩ := hcov T ht'
  exact ⟨U,hu,hu'.trans hs⟩

theorem tau_union (hq : 0 < q) (hz : ∅ ∉ G) (hk : ∅ ∉ H) :
    tau q (G ∪ H) ≤ tau q G + tau q H := by
  obtain ⟨C,hc,hcov,hc',_⟩ := pr_min hq hz
  obtain ⟨D,hd,hdov,hd',_⟩ := pr_min hq hk
  obtain ⟨_,_,_,_,hmin⟩ := pr_min (G := G ∪ H) hq (by simp [hz,hk])
  refine (hmin (C ∪ D) (by simp [hc,hd]) ?_).trans ?_
  · intro E he
    rcases mem_union.mp he with he|he
    · obtain ⟨U,hu,hs⟩ := hcov E he
      exact ⟨U,mem_union_left _ hu,hs⟩
    · obtain ⟨U,hu,hs⟩ := hdov E he
      exact ⟨U,mem_union_right _ hu,hs⟩
  · rw [hc',hd']
    have h : price q (C ∪ D) + price q (C ∩ D) = price q C + price q D := sum_union_inter
    have hnn : 0 ≤ price q (C ∩ D) := sum_nonneg fun _ _ => by positivity
    linarith

theorem tau_price (hq : 0 < q) (hz : ∅ ∉ G) : tau q G ≤ price q G := by
  obtain ⟨_,_,_,_,hmin⟩ := pr_min hq hz
  exact hmin G hz (fun E he => ⟨E,he,Subset.rfl⟩)

theorem loss_le (hq : 0 < q) (hv : valid G i) (h : ¬ hit G X) :
    loss q G i X ≤ tau q G := by
  have hres : ∅ ∉ res G X := by
    intro he
    obtain ⟨E,hE,he⟩ := mem_image.mp he
    exact h ⟨E,hE,sdiff_eq_empty_iff_subset.mp he⟩
  have hval : val q G i ≤ val q (res G X) i := by
    refine sum_le_sum fun j _ => tau_cov hq (fun hs => hv.1 (mem_filter.mp hs).1)
      (fun hs => hres (mem_filter.mp hs).1) ?_
    intro E he
    obtain ⟨hE,hcard⟩ := mem_filter.mp he
    exact ⟨E \ X,mem_filter.mpr ⟨mem_image.mpr ⟨E,hE,rfl⟩,
      (card_le_card sdiff_subset).trans hcard⟩,sdiff_subset⟩
  have heq : cut G i = G := filter_eq_self.mpr hv.2
  apply max_le (tau_nn hq hv.1)
  unfold val at *
  rw [sum_range_succ,heq]
  linarith

theorem tau_disj (hq : 0 < q) (hz : ∅ ∉ G) (hk : ∅ ∉ H)
    (hd : Disjoint (supp G) (supp H)) : tau q (G ∪ H) = tau q G + tau q H := by
  apply le_antisymm (tau_union hq hz hk)
  obtain ⟨C,hc,hcov,ht,_⟩ := pr_min (G := G ∪ H) hq (by simp [hz,hk])
  let R := fun J : Fam n => C.filter (fun E => E ⊆ supp J)
  have hr (J : Fam n) (hj : ∅ ∉ J) (hs : J ⊆ G ∪ H) : tau q J ≤ price q (R J) := by
    obtain ⟨_,_,_,_,hmin⟩ := pr_min hq hj
    apply hmin _ (fun h => hc (mem_filter.mp h).1)
    intro E he
    obtain ⟨T,hT,hsub⟩ := hcov E (hs he)
    exact ⟨T,mem_filter.mpr ⟨hT,fun v hv => mem_biUnion.mpr ⟨E,he,hsub hv⟩⟩,hsub⟩
  have hrdis : Disjoint (R G) (R H) := by
    apply disjoint_left.mpr
    intro E he hf
    obtain ⟨hec,hs⟩ := mem_filter.mp he
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr (show E ≠ ∅ by rintro rfl; exact hc hec)
    exact disjoint_left.mp hd (hs hv) ((mem_filter.mp hf).2 hv)
  have hrsub : R G ∪ R H ⊆ C := union_subset (filter_subset _ _) (filter_subset _ _)
  rw [ht]
  apply (add_le_add (hr G hz subset_union_left) (hr H hk subset_union_right)).trans
  unfold price
  rw [← sum_union hrdis]
  exact sum_le_sum_of_subset_of_nonneg hrsub (fun _ _ _ => by positivity)

end Comp

namespace Comp
open Finset GTree
open scoped Classical
variable {n k : ℕ} {G H : Fam n} {A q : ℝ}

private theorem un_val (hq : 0 < q) (hz : ∅ ∉ G) (hk : ∅ ∉ H)
    (hd : Disjoint (supp G) (supp H)) (r : ℕ) :
    val q (G ∪ H) r = val q G r + val q H r := by
  have hsub (J : Fam n) (j : ℕ) : supp (cut J j) ⊆ supp J := by
    intro v hv
    obtain ⟨E,he,hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨E,(mem_filter.mp he).1,hv⟩
  unfold val
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold cut
  rw [filter_union]
  exact tau_disj hq (fun h => hz (mem_filter.mp h).1) (fun h => hk (mem_filter.mp h).1)
    (hd.mono (hsub G i) (hsub H i))

private theorem un_hit (G H : Fam n) (X) : hit (G ∪ H) X ↔ hit G X ∨ hit H X := by
  simp only [hit,mem_union]
  grind

private theorem un_score (ha : 0 < A) (hq : 0 < q) (hg : valid G k) (hh : valid H k)
    (hd : Disjoint (supp G) (supp H)) (X) :
    score A q (G ∪ H) k X ≤ score A q G k X * score A q H k X := by
  by_cases hg' : hit G X
  · simp [score, un_hit, hg']
  by_cases hh' : hit H X
  · simp [score, un_hit, hh']
  have hsub (J : Fam n) : supp (res J X) ⊆ supp J := by
    intro v hv
    obtain ⟨E,he,hv⟩ := mem_biUnion.mp hv
    obtain ⟨E,hE,rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨E,hE,(mem_sdiff.mp hv).1⟩
  have hz (J : Fam n) (h : ¬ hit J X) : ∅ ∉ res J X := by
    intro he
    obtain ⟨E,hE,hx⟩ := mem_image.mp he
    exact h ⟨E,hE,sdiff_eq_empty_iff_subset.mp hx⟩
  simp only [score,un_hit,hg',hh',or_self,↓reduceIte,← Real.exp_add,Real.exp_le_exp,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold loss
  rw [un_val hq hg.1 hh.1 hd, show res (G ∪ H) X = res G X ∪ res H X from image_union _ _,
    un_val hq (hz G hg') (hz H hh') (hd.mono (hsub G) (hsub H))]
  exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (by rw [add_sub_add_comm]; exact add_le_add (le_max_right _ _) (le_max_right _ _))

private theorem un_local (G : Fam n) (X Y : Finset (Fin n))
    (h : Disjoint (supp G) Y) :
    hit G (X ∪ Y) ↔ hit G X := by
  constructor
  · rintro ⟨E,he,hs⟩
    exact ⟨E,he,fun v hv => (mem_union.mp (hs hv)).resolve_right
      (disjoint_left.mp h (mem_biUnion.mpr ⟨E,he,hv⟩))⟩
  · rintro ⟨E,he,hs⟩
    exact ⟨E,he,hs.trans subset_union_left⟩

private theorem un_score_local (G : Fam n) (X Y : Finset (Fin n))
    (h : Disjoint (supp G) Y) :
    score A q G k (X ∪ Y) = score A q G k X := by
  have he : res G (X ∪ Y) = res G X := by
    refine image_congr fun E hE => ?_
    ext v
    simp only [mem_sdiff,mem_union]
    exact ⟨fun hh => ⟨hh.1,fun hx => hh.2 (.inl hx)⟩,fun hh =>
      ⟨hh.1,fun hh' => hh.2 (hh'.resolve_right
        (disjoint_left.mp h (mem_biUnion.mpr ⟨E,hE,hh.1⟩)))⟩⟩
  simp only [score,un_local G X Y h,loss,he]

private theorem un_ind (hd : Disjoint (supp G) (supp H))
    {f g : Finset (Fin n) → ℝ}
    (hf : ∀ X Y, Disjoint (supp G) Y → f (X ∪ Y) = f X)
    (hg : ∀ X Y, Disjoint (supp H) Y → g (X ∪ Y) = g X) :
    avg A q (fun X => f X * g X) = avg A q f * avg A q g := by
  let S := supp G
  let T := (univ : Finset (Fin n)) \ S
  let p := fun _ : Fin n => rho (A*q)
  have hst : Disjoint S T := by simp [T, disjoint_left]
  have hu : univ = S ∪ T := by ext; simp [T]
  have h1 : avg A q f = av S p f := by
    unfold avg
    rw [hu,indUnion hst]
    refine indCong fun X _ => ?_
    rw [← indConst T p (f X)]
    exact indCong fun Y hy => hf X Y (hst.mono_right hy)
  have h2 : avg A q g = av T p g := by
    unfold avg
    rw [hu,union_comm,indUnion hst.symm]
    refine indCong fun X _ => ?_
    rw [← indConst S p (g X)]
    exact indCong fun Y hy => hg X Y (hd.symm.mono_right hy)
  rw [h1,h2]
  unfold avg
  rw [hu,indUnion hst]
  change av S p _ = _
  unfold av
  rw [sum_mul]
  refine sum_congr rfl fun X hx => ?_
  rw [mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun Y hy => ?_
  dsimp only [p]
  rw [hf X Y (hst.mono_right (mem_powerset.mp hy)), union_comm X Y,
    hg Y X (hd.symm.mono_right (mem_powerset.mp hx))]
  ring

private theorem un_mono (ha : 0 < A) (hq : 0 < q)
    {f g : Finset (Fin n) → ℝ} (h : ∀ X, f X ≤ g X) : avg A q f ≤ avg A q g := by
  unfold avg av
  refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X) ?_
  refine prod_nonneg fun i _ => ?_
  split
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by exact neg_nonpos.mpr (mul_pos ha hq).le))
  · simp [rho]
    positivity

set_option maxHeartbeats 1000000 in
theorem ok_union {n k : ℕ} {A q : ℝ} {G H : Fam n} (ha : 0 < A) (hq : 0 < q)
    (hg : valid G k) (hh : valid H k) (hd : Disjoint (supp G) (supp H))
    (ig : ok A q G k) (ih : ok A q H k) : ok A q (G ∪ H) k := by
  have hscore := un_mono ha hq (un_score ha hq hg hh hd)
  rw [un_ind hd (un_score_local G) (un_score_local H)] at hscore
  have hwin : avg A q (win (G ∪ H)) =
      avg A q (win G) + avg A q (win H) - avg A q (win G) * avg A q (win H) := by
    have hw (J : Fam n) (X Y) (h : Disjoint (supp J) Y) : win J (X ∪ Y) = win J X := by
      simp only [win,un_local J X Y h]
    rw [← un_ind hd (hw G) (hw H)]
    unfold avg av
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun X _ => ?_
    by_cases h : hit G X <;> by_cases k' : hit H X <;> simp [win,un_hit,h,k']
  have nn (f : Finset (Fin n) → ℝ) (hf : ∀ X, 0 ≤ f X) : 0 ≤ avg A q f := by
    simpa only [avg,indConst] using un_mono (n := n) ha hq (f := fun _ => 0) (g := f) hf
  have ns (J : Fam n) : 0 ≤ avg A q (score A q J k) :=
    nn _ (by intro X; unfold score; split <;> positivity)
  have nw (J : Fam n) : 0 ≤ avg A q (win J) :=
    nn _ (by intro X; unfold win; split <;> norm_num)
  have ha0 : 0 ≤ alpha k := by unfold alpha; positivity
  have ha1 : alpha k ≤ 1 := by
    have h : (1/2 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold alpha
    rw [pow_add]
    linarith
  unfold ok at ig ih ⊢
  rw [hwin]
  have hprod := mul_le_mul (le_sub_iff_add_le.mpr ig) (le_sub_iff_add_le.mpr ih)
    (ns H) ((ns G).trans (le_sub_iff_add_le.mpr ig))
  have hrem := mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha1)) (mul_nonneg (nw G) (nw H))
  linarith only [hscore,hprod,hrem]

end Comp

namespace Comp
open Finset GTree
open scoped Classical
noncomputable section
variable {n : ℕ}

private def dGen (I : Finset (Fin n)) (a : Fin n → ℝ) (f : Finset (Fin n) → ℝ) (X : Finset (Fin n)) :=
  ∑ i ∈ I, a i * (f (insert i X) - f X)

private lemma dAv_gen {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I) (p a : Fin n → ℝ)
    (f : Finset (Fin n) → ℝ) :
    av (insert i I) p (dGen (insert i I) a f) =
      (1 - p i) * (a i * (av I p (fun X => f (insert i X)) - av I p f) + av I p (dGen I a f)) +
      p i * av I p (dGen I a (fun X => f (insert i X))) := by
  rw [indInsert hi]
  have he (X : Finset (Fin n)) : dGen (insert i I) a f (insert i X) =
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

private lemma dAv_deriv (I : Finset (Fin n)) (a : Fin n → ℝ) (f : Finset (Fin n) → ℝ) (t : ℝ) :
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
    simp_rw [indInsert hi]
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

private lemma dAv_zero (I : Finset (Fin n)) (a : Fin n → ℝ) (f : Finset (Fin n) → ℝ) :
    av I (fun i => rho (0 * a i)) f = f ∅ := by
  induction I using Finset.induction_on with
  | empty => simp [av]
  | @insert i I hi ih =>
    rw [indInsert hi, ih]
    simp [rho]

private lemma dAv_bound (I : Finset (Fin n)) (a : Fin n → ℝ) (f : Finset (Fin n) → ℝ) (T c : ℝ)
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


private lemma dAvg_le {A q u v : ℝ} {f g : Finset (Fin n) → ℝ}
    (ha : 0 < A) (hq : 0 < q)
    (h : ∀ X, f X ≤ u * g X + v) : avg A q f ≤ u * avg A q g + v := by
  unfold avg
  let p := fun _ : Fin n => rho (A*q)
  have hlin : av univ p (fun X => u * g X + v * 1) = u * av univ p g + v := by
    rw [indLin univ p g (fun _ => 1), indConst, mul_one]
  rw [← hlin]
  unfold av
  refine sum_le_sum fun X hX => mul_le_mul_of_nonneg_left (by simpa using h X) ?_
  exact dWeight univ (fun _ => q) A (fun _ _ => hq.le) ha.le X

private lemma dHit {G : Fam n} {X : Finset (Fin n)} (h : hit G X) (v : Fin n) :
    hit G (insert v X) := by
  obtain ⟨E, he, hsub⟩ := h
  exact ⟨E, he, hsub.trans (subset_insert _ _)⟩

private lemma dAlpha (k : ℕ) : alpha k ≤ 1/2 := by
  have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1) (n := k)
  unfold alpha
  rw [pow_add]
  linarith

private lemma dFailLe {A q : ℝ} {G : Fam n} {k : ℕ}
    (ha : 0 < A) (hq : 0 < q) (hv : valid G k) :
    avg A q (score A q G k) ≤ Real.exp (A/2 * tau q G) * avg A q (fail (hit G)) := by
  rw [← add_zero (Real.exp _ * _)]
  apply dAvg_le ha hq
  intro X
  by_cases h : hit G X
  · simp [score, fail, h]
  · simp only [score, fail, h, ite_false, mul_one, add_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (loss_le hq hv h) (by positivity))

private lemma dWin (A q : ℝ) (G : Fam n) :
    avg A q (win G) = 1 - avg A q (fail (hit G)) := by
  unfold avg win
  rw [indCase univ _ (hit G) 0 1, mul_zero, zero_add, mul_one]

theorem base_ok {n : ℕ} {A q : ℝ} {G : Fam n}
    (ha : 0 < A) (hq : 0 < q) (hv : valid G 0) : ok A q G 0 := by
  let S := univ.filter (fun i : Fin n => ({i} : Finset _) ∈ G)
  have he : G = S.image (fun i => {i}) := by
    ext E
    constructor
    · intro hE
      have h₀ : E.card ≠ 0 := fun he => hv.1 (card_eq_zero.mp he ▸ hE)
      have h₁ : E.card ≤ 1 := by simpa using hv.2 E hE
      obtain ⟨i,rfl⟩ := card_eq_one.mp (show E.card = 1 by omega)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hE⟩, rfl⟩
    · intro hE
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hE
      exact (mem_filter.mp hi).2
  have hprice : price q G = S.card * q := by
    unfold price
    rw [he, sum_image]
    · simp
    · intro i _ j _ h
      simpa using h
  have hbound : avg A q (fail (hit G)) ≤ Real.exp (-A * tau q G) := by
    refine dAv_bound univ (fun _ => q) _ A _ (fun _ _ => hq.le) ha.le ?_ ?_
    · unfold fail
      split <;> norm_num
    intro X _
    by_cases h : hit G X
    · simp [fail, h, dHit h]
    have h₁ (i) (hi : i ∈ S) : hit G (insert i X) :=
      ⟨{i},(mem_filter.mp hi).2,singleton_subset_iff.mpr (mem_insert_self _ _)⟩
    rw [show fail (hit G) X = 1 by simp [fail,h], mul_one]
    refine (tau_price hq hv.1).trans ?_
    rw [hprice]
    calc
      _ = ∑ i ∈ S, q * (1 - fail (hit G) (insert i X)) := by
        rw [sum_congr rfl (g := fun _ => q) (fun i hi => by simp [fail, h₁ i hi])]
        simp
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro i _ _
        unfold fail
        split <;> simp [hq.le]
  have ht := tau_nn hq hv.1
  let z := A/2 * tau q G
  have hz : 1 ≤ Real.exp z := Real.one_le_exp_iff.mpr (by unfold z; positivity)
  have hprod : (Real.exp z - 1/2) * Real.exp (-A * tau q G) ≤ 1/2 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [show A * tau q G = z + z by unfold z; ring, Real.exp_add]
    nlinarith [sq_nonneg (Real.exp z - 1)]
  have hb := (mul_le_mul_of_nonneg_left hbound (show 0 ≤ Real.exp z - 1/2 by linarith)).trans hprod
  have hs := dFailLe ha hq hv
  unfold ok
  rw [dWin, show alpha 0 = 1/2 by norm_num [alpha]]
  unfold z at hb
  linarith

set_option maxHeartbeats 600000 in
private lemma dExp2 : Real.exp (-2) ≤ 1/4 := by
  have he := Real.add_one_le_exp (1:ℝ)
  have h₂ : 4 ≤ Real.exp (2:ℝ) := by
    rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h₂

set_option maxHeartbeats 600000 in
private lemma dHeavyDecay {n C k : ℕ} {A q : ℝ} {G : Fam n}
    (ha : 0 < A) (hq : 0 < q) (hp : prog C q G k) :
    avg A q (fail (hit G)) ≤ Real.exp (2 * C * 2^k - A * (9/16 * tau q G)) := by
  obtain ⟨b,hb⟩ := hp
  let f := fun X => if hit G X then (0:ℝ) else Real.exp (-2 * b X)
  have hf : ∀ X, 0 ≤ f X := by intro X; unfold f; split <;> positivity
  have h₀ : f ∅ ≤ 1 := by
    unfold f
    split
    · norm_num
    · rename_i h
      exact Real.exp_le_one_iff.mpr (by linarith [(hb _ h).1])
  have hs : ∀ X ⊆ (univ : Finset (Fin n)), 9/16 * tau q G * f X ≤
      ∑ i : Fin n, q * (f X - f (insert i X)) := by
    intro X _
    by_cases hx : hit G X
    · simp [f, hx, dHit hx]
    obtain ⟨_, _, hm, hprog⟩ := hb X hx
    let S := univ.filter (fun v : Fin n => hit G (insert v X) ∨ b X + 1 ≤ b (insert v X))
    have hgt (i) (hi : i ∈ S) : f (insert i X) ≤ 1/4 * f X := by
      by_cases h : hit G (insert i X)
      · simp [f, h, hx, (Real.exp_pos _).le]
      have hi' := (mem_filter.mp hi).2.resolve_left h
      simp only [f, h, hx, ite_false]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right dExp2 (Real.exp_pos _).le)
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    have hmo (i : Fin n) : f (insert i X) ≤ f X := by
      by_cases h : hit G (insert i X)
      · simpa only [f, h, ite_true] using hf X
      simp only [f, h, hx, ite_false, Real.exp_le_exp]
      linarith [hm _ (subset_insert i X) h]
    calc
      _ = 3*tau q G/(4*q) * (q * (3/4 * f X)) := by field_simp; ring
      _ ≤ (S.card : ℝ) * (q * (3/4 * f X)) :=
        mul_le_mul_of_nonneg_right hprog (mul_nonneg hq.le (mul_nonneg (by norm_num) (hf _)))
      _ = ∑ _i ∈ S, q * (3/4 * f X) := by simp
      _ ≤ ∑ i ∈ S, q * (f X - f (insert i X)) := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ hq.le
        linarith [hgt i hi]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun i _ _ => mul_nonneg hq.le (sub_nonneg.mpr (hmo i)))
  have hder := dAv_bound univ (fun _ => q) f A (9/16 * tau q G) (fun _ _ => hq.le) ha.le h₀ hs
  rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hder (Real.exp_pos _).le)
  change _ ≤ _ * avg A q f
  rw [← add_zero (Real.exp _ * _)]
  apply dAvg_le ha hq
  intro X
  by_cases h : hit G X
  · simp [fail, h, f]
  simp only [fail, h, f, ite_false, add_zero, ← Real.exp_add, Real.one_le_exp_iff]
  linarith [(hb X h).2]

theorem heavy {n C k : ℕ} {A q : ℝ} {G : Fam n} (hc : 1 ≤ C)
    (ha : A = (2:ℝ)^(256*C+12)) (hq : 0 < q) (hsmall : A*q ≤ 1)
    (hv : valid G k) (hl : 128*(C:ℝ)*2^k < A*tau q G) (hp : prog C q G k) :
    ok A q G k := by
  have hA : 0 < A := by rw [ha]; positivity
  have hscore : avg A q (score A q G k) ≤ 1/2 := by
    refine (dFailLe hA hq hv).trans ?_
    refine (mul_le_mul_of_nonneg_left (dHeavyDecay hA hq hp) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply le_trans _ (show Real.exp (-2) ≤ 1/2 from dExp2.trans (by norm_num))
    rw [Real.exp_le_exp]
    have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
    have hck : (1:ℝ) ≤ (C:ℝ) * 2^k := one_le_mul_of_one_le_of_one_le hc'
      (one_le_pow₀ (by norm_num))
    linarith
  have hw : avg A q (win G) ≤ 1 := by
    have h : avg A q (win G) ≤ 0 * avg A q (win G) + 1 := by
      refine dAvg_le hA hq ?_
      intro X
      unfold win
      split <;> norm_num
    simpa using h
  have hα : 0 ≤ alpha k := by unfold alpha; positivity
  unfold ok
  have h := mul_le_mul_of_nonneg_left hw hα
  linarith [dAlpha k]

end
end Comp

namespace Comp

theorem light_const {C k : ℕ} {A : ℝ} (hc : 1 ≤ C) (ha : A = (2:ℝ)^(256*C+12)) :
    A/2 * Real.exp (64*(C:ℝ)*2^(k+1)) * ((1/A)^(2^k+1 : ℕ) * 2^(2^(k+1) : ℕ))
      ≤ alpha k - alpha (k+1) := by
  have hA : 0 < A := by rw [ha]; positivity
  have hal : alpha k - alpha (k+1) = 1/(2:ℝ)^(k+3) := by
    unfold alpha
    rw [← one_div_pow, show k+1+2 = (k+2)+1 by omega,
      show k+3 = (k+2)+1 by omega, pow_succ (1/2 : ℝ) (k+2)]
    ring
  let r := (2:ℕ)^(k+1)
  let d := 64*C*r
  have he : Real.exp (64*(C:ℝ)*2^(k+1)) ≤ (2:ℝ)^(2*d) := by
    have e : 64*(C:ℝ)*2^(k+1) = (d:ℝ)*1 := by norm_num [d,r]
    rw [e,Real.exp_nat_mul,pow_mul (2:ℝ) 2 d]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ (2:ℝ)^2 by linarith [Real.exp_one_lt_three]) d
  have hk : k < 2^k := Nat.lt_two_pow_self
  have hn : 2*d + r + (k+3) ≤ (256*C+12)*2^k := by
    unfold d r
    rw [pow_succ]
    nlinarith
  have hpow : (2:ℝ)^(2*d) * 2^r * 2^(k+3) ≤ A^(2^k : ℕ) := by
    rw [ha,← pow_add,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hn
  rw [hal]
  have hp := mul_le_mul_of_nonneg_right he (show 0 ≤ (2:ℝ)^r * 2^(k+3) by positivity)
  have hb : Real.exp (64*(C:ℝ)*2^(k+1)) * 2^r * 2^(k+3) ≤ A^(2^k : ℕ) := by
    rw [mul_assoc] at hpow ⊢
    exact hp.trans hpow
  change A/2 * Real.exp (64*(C:ℝ)*2^(k+1)) * ((1/A)^(2^k+1 : ℕ) * 2^r)
    ≤ 1/(2:ℝ)^(k+3)
  rw [one_div_pow,pow_succ A]
  field_simp
  linarith only [hb, show 0 ≤ A^(2^k : ℕ) by positivity]

end Comp

namespace Comp
open Finset GTree
open scoped Classical
noncomputable section
variable {n C k : ℕ} {G H : Fam n} {X E F : Finset (Fin n)} {A q : ℝ}

private def bigFrags (G : Fam n) (k : ℕ) (X : Finset (Fin n)) :=
  (res G X).filter fun F => 2^k < F.card ∧ ∀ T ∈ res G X, T ⊆ F → F ⊆ T

private lemma frag_cov (G : Fam n) (k : ℕ) (X : Finset (Fin n)) :
    ∀ E ∈ G, hit (cut (res G X) k ∪ bigFrags G k X) E := by
  intro E he
  let D := (res G X).filter fun T => T ⊆ E
  have d : D.Nonempty :=
    ⟨E \ X,mem_filter.mpr ⟨mem_image.mpr ⟨E,he,rfl⟩,sdiff_subset⟩⟩
  obtain ⟨F,hf,hmin⟩ := exists_min_image D card d
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hf
  refine ⟨F,mem_union.mpr ?_,h₂⟩
  rcases le_or_gt F.card (2^k) with h|h
  · exact .inl (mem_filter.mpr ⟨h₁,h⟩)
  · right
    refine mem_filter.mpr ⟨h₁,h,fun T ht hs => ?_⟩
    have hcard := hmin T (mem_filter.mpr ⟨ht,hs.trans h₂⟩)
    exact (eq_of_subset_of_card_le hs hcard).symm.subset

private lemma frag_dis (hf : F ∈ bigFrags G k X) : Disjoint X F := by
  obtain ⟨E,_,rfl⟩ := mem_image.mp (mem_filter.mp hf).1
  exact disjoint_left.mpr fun _ hx h => (mem_sdiff.mp h).2 hx

private lemma frag_hit (hf : F ∈ bigFrags G k X) : hit G (X ∪ F) := by
  obtain ⟨E,he,rfl⟩ := mem_image.mp (mem_filter.mp hf).1
  refine ⟨E,he,fun i hi => mem_union.mpr ?_⟩
  by_cases h : i ∈ X
  · exact .inl h
  · exact .inr (mem_sdiff.mpr ⟨hi,h⟩)

private def keyEdge (G : Fam n) (Z : Finset (Fin n)) :=
  if h : hit G Z then Classical.choose h else ∅

private lemma keyEdge_spec {Z : Finset (Fin n)} (h : hit G Z) :
    keyEdge G Z ∈ G ∧ keyEdge G Z ⊆ Z := by
  rw [keyEdge,dite_eq_left h]
  exact Classical.choose_spec h

private lemma frag_sub (hf : F ∈ bigFrags G k X) : F ⊆ keyEdge G (X ∪ F) := by
  obtain ⟨he,hs⟩ := keyEdge_spec (frag_hit hf)
  have h := (mem_filter.mp hf).2.2 _ (mem_image.mpr ⟨_,he,rfl⟩)
    (fun _ h => (mem_union.mp (hs (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2)
  exact h.trans sdiff_subset

private def lw (A q : ℝ) (X : Finset (Fin n)) :=
  ∏ i : Fin n, if i ∈ X then rho (A*q) else 1 - rho (A*q)

private lemma avg_lw (A q : ℝ) (f : Finset (Fin n) → ℝ) :
    avg A q f = ∑ X ∈ (univ : Finset (Fin n)).powerset, lw A q X * f X := by
  unfold avg av lw
  refine sum_congr rfl fun X _ => congrArg (· * f X) ?_
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ X <;> simp [h]

private lemma rho_bds (hA : 0 < A) (hq : 0 < q) :
    0 ≤ rho (A*q) ∧ 0 ≤ 1 - rho (A*q) ∧ (1 - rho (A*q))*q ≤ rho (A*q)*(1/A) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (A*q)) (Real.exp_pos (-(A*q))).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  unfold rho
  rw [sub_sub_cancel]
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)),(Real.exp_pos _).le,?_⟩
  apply le_of_mul_le_mul_right _ hA
  rw [mul_assoc _ (1/A),one_div,inv_mul_cancel₀ hA.ne',mul_one]
  linarith

private lemma lw_nn (hA : 0 < A) (hq : 0 < q) (X : Finset (Fin n)) : 0 ≤ lw A q X := by
  obtain ⟨h,h',_⟩ := rho_bds hA hq
  exact prod_nonneg fun _ _ => by split <;> assumption

private lemma lw_shift (hA : 1 ≤ A) (hq : 0 < q) (hf : F ∈ bigFrags G k X) :
    lw A q X * q ^ F.card ≤ lw A q (X ∪ F) * (1/A) ^ (2^k + 1 : ℕ) := by
  have hp : 0 < A := by linarith
  have aux (z : ℝ) : z ^ F.card = ∏ i : Fin n, if i ∈ F then z else 1 := by
    rw [prod_ite_mem_eq,prod_const]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (show 0 ≤ 1/A by positivity)
      (one_div_le_one_div_of_le (by norm_num) hA |>.trans (by norm_num))
      (show 2^k + 1 ≤ F.card from (mem_filter.mp hf).2.1))
    (lw_nn hp hq (X ∪ F)))
  unfold lw
  rw [aux q,aux (1/A),← prod_mul_distrib,← prod_mul_distrib]
  obtain ⟨h,h',h''⟩ := rho_bds hp hq
  apply prod_le_prod₀
  · intro i _
    exact mul_nonneg (by split <;> assumption) (by split <;> positivity)
  · intro i _
    by_cases e : i ∈ F
    · have ne : i ∉ X := fun hi => disjoint_left.mp (frag_dis hf) hi e
      simpa [e,ne] using h''
    · simp [e]

private abbrev Pair (n : ℕ) := Σ _ : Finset (Fin n), Finset (Fin n)
private def encodeF (p : Pair n) : Pair n := ⟨p.1 ∪ p.2,p.2⟩
private def decodeF (p : Pair n) : Pair n := ⟨p.1 \ p.2,p.2⟩

private lemma switch_lw (hA : 1 ≤ A) (hq : 0 < q) (hv : valid G (k+1)) :
    avg A q (fun X => price q (bigFrags G k X)) ≤
      ((1/A)^(2^k+1 : ℕ) * 2^(2^(k+1) : ℕ)) * avg A q (win G) := by
  let S := (univ : Finset (Fin n)).powerset
  let D := fun Z => (keyEdge G Z).powerset
  let b := (1/A)^(2^k+1 : ℕ)
  have hp : 0 < A := by linarith
  have hb : 0 ≤ b := by unfold b; positivity
  have inv (p : Pair n) (h : p ∈ S.sigma (bigFrags G k)) : decodeF (encodeF p) = p := by
    obtain ⟨X,F⟩ := p
    have hd := frag_dis (mem_sigma.mp h).2
    have e : (X ∪ F) \ F = X := by
      ext i
      rw [mem_sdiff,mem_union]
      exact ⟨fun ⟨hm,hn⟩ => hm.resolve_right hn,
        fun hi => ⟨.inl hi,fun hf => disjoint_left.mp hd hi hf⟩⟩
    simp only [decodeF,encodeF,e]
  have inj : Set.InjOn encodeF ↑(S.sigma (bigFrags G k)) :=
    fun p hp r hr e => (inv p hp).symm.trans ((congrArg decodeF e).trans (inv r hr))
  rw [avg_lw,avg_lw]
  calc
    _ = ∑ p ∈ S.sigma (bigFrags G k), lw A q p.1 * q ^ p.2.card := by
      rw [sum_sigma]
      exact sum_congr rfl fun X _ => by rw [price,mul_sum]
    _ ≤ ∑ p ∈ S.sigma D, lw A q p.1 * b * win G p.1 := by
      refine sum_le_sum_of_injOn encodeF inj ?_ ?_ ?_
      · intro p hp
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
        exact mem_sigma.mpr ⟨mem_powerset.mpr (subset_univ _),
          mem_powerset.mpr (frag_sub (mem_sigma.mp hr).2)⟩
      · intro r hr
        have hf := (mem_sigma.mp hr).2
        simp only [encodeF,win,frag_hit hf,ite_true,mul_one]
        exact lw_shift hA hq hf
      · intro p _ _
        exact mul_nonneg (mul_nonneg (lw_nn hp hq _) hb) (by unfold win; split <;> norm_num)
    _ ≤ _ := by
      rw [sum_sigma,mul_sum]
      refine sum_le_sum fun Z _ => ?_
      dsimp only
      rw [sum_const,nsmul_eq_mul]
      by_cases h : hit G Z
      · have e : ((D Z).card : ℝ) ≤ 2^(2^(k+1) : ℕ) := by
          rw [show D Z = (keyEdge G Z).powerset from rfl,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
          exact pow_le_pow_right₀ (by norm_num) (hv.2 _ (keyEdge_spec h).1)
        rw [win,ite_eq_left h,mul_one,mul_one]
        change ((D Z).card : ℝ) * (lw A q Z * b) ≤ b * 2^(2^(k+1) : ℕ) * lw A q Z
        exact (mul_le_mul_of_nonneg_right e (mul_nonneg (lw_nn hp hq _) hb)).trans
          (le_of_eq (by ring))
      · simp [win,h]



set_option maxHeartbeats 1000000 in
theorem light {n C k : ℕ} {A q : ℝ} {G : Fam n} (hc : 1 ≤ C)
    (ha : A = (2:ℝ)^(256*C+12)) (hq : 0 < q) (hsmall : A*q ≤ 1)
    (hv : valid G (k+1)) (hl : A*tau q G ≤ 128*(C:ℝ)*2^(k+1))
    (ih : ok A q (cut G k) k) : ok A q G (k+1) := by
  have light_loss {X : Finset (Fin n)} (hq : 0 < q) (hv : valid G (k+1)) (hx : ¬ hit G X) :
      loss q G (k+1) X ≤ loss q (cut G k) k X + price q (bigFrags G k X) := by
    have hz : ∅ ∉ res G X := by
      intro hh
      obtain ⟨E,he,hf⟩ := mem_image.mp hh
      exact hx ⟨E,he,sdiff_eq_empty_iff_subset.mp hf⟩
    have hz' (j) : ∅ ∉ cut (res G X) j := fun h => hz (mem_filter.mp h).1
    have hk : cut G k ⊆ G := filter_subset _ _
    have hs : res (cut G k) X ⊆ res G X := image_mono _ hk
    have hz'' : ∅ ∉ bigFrags G k X := fun h => hz (mem_filter.mp h).1
    have hτ : tau q G ≤ tau q (cut (res G X) k) + price q (bigFrags G k X) := by
      have hne : ∅ ∉ cut (res G X) k ∪ bigFrags G k X :=
        fun h => (mem_union.mp h).elim (hz' k) hz''
      exact (tau_cov hq hv.1 hne (frag_cov G k X)).trans
        ((tau_union hq (hz' k) hz'').trans (add_le_add le_rfl (tau_price hq hz'')))
    have hval : val q (res (cut G k) X) k ≤ val q (res G X) k := by
      apply sum_le_sum
      intro j _
      have sub : cut (res (cut G k) X) j ⊆ cut (res G X) j := filter_subset_filter _ hs
      exact tau_cov hq (fun h => hz' j (sub h)) (hz' j) (fun E he => ⟨E,sub he,Subset.rfl⟩)
    have e : val q G (k+1) = val q (cut G k) (k+1) := by
      apply sum_congr rfl
      intro j hj
      have hle : 2^j ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hj))
      have eq : cut (cut G k) j = cut G j := by
        ext E
        simp only [cut,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hle⟩,h.2⟩⟩
      rw [eq]
    have heq : cut G (k+1) = G := filter_true_of_mem hv.2
    have es : val q G (k+1+1) = val q (cut G k) (k+1) + tau q G := by
      rw [← e]
      unfold val
      rw [sum_range_succ,heq]
    have er : val q (res G X) (k+1) =
        val q (res G X) k + tau q (cut (res G X) k) := sum_range_succ _ _
    unfold loss
    rw [es,er]
    apply max_le
    · exact add_nonneg (le_max_left _ _) (sum_nonneg fun _ _ => by positivity)
    · exact le_trans (by linarith only [hτ,hval]) (add_le_add (le_max_right _ _) le_rfl)

  have light_pt (hA : 1 ≤ A) (hq : 0 < q) (hv : valid G (k+1))
      (hl : A*tau q G ≤ 128*(C:ℝ)*2^(k+1)) (X : Finset (Fin n)) :
      score A q G (k+1) X + alpha k * win G X ≤
        score A q (cut G k) k X + alpha k * win (cut G k) X +
        A/2 * Real.exp (64*(C:ℝ)*2^(k+1)) * price q (bigFrags G k X) := by
    have hp : 0 ≤ price q (bigFrags G k X) := sum_nonneg fun _ _ => by positivity
    have hA' : 0 < A := by linarith
    have ha : alpha k ≤ 1 := by
      unfold alpha
      have h : (1/2 : ℝ)^(k+2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [pow_add]
      linarith [show (1/2 : ℝ)^k ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)]
    by_cases h : hit G X
    · apply le_add_of_le_of_nonneg _ (by positivity)
      by_cases h' : hit (cut G k) X
      · simp [score,win,h,h']
      · simp only [score,win,h,h',ite_true,ite_false,mul_one,mul_zero,zero_add,add_zero]
        exact ha.trans (Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (le_max_left _ _)))
    have h' : ¬hit (cut G k) X := by
      rintro ⟨E,he,hs⟩
      exact h ⟨E,(mem_filter.mp he).1,hs⟩
    simp only [score,win,h,h',ite_false,mul_zero,add_zero]
    let x := A/2 * loss q G (k+1) X
    let y := A/2 * loss q (cut G k) k X
    have e₁ : x ≤ 64*(C:ℝ)*2^(k+1) := by
      unfold x
      linarith only [hl,mul_le_mul_of_nonneg_left (loss_le hq hv h) hA'.le]
    have e₂ : x - y ≤ A/2 * price q (bigFrags G k X) := by
      unfold x y
      linarith only [mul_le_mul_of_nonneg_left (light_loss hq hv h) hA'.le]
    have e₃ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,show x+(y-x) = y by ring] at e₃
    change Real.exp x ≤ Real.exp y + _
    have e₄ := mul_le_mul_of_nonneg_left e₂ (Real.exp_pos x).le
    have e₅ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr e₁)
      (show 0 ≤ A/2 * price q (bigFrags G k X) by positivity)
    linarith only [e₃,e₄,e₅]

  have hA : 1 ≤ A := by rw [ha]; exact one_le_pow₀ (by norm_num)
  have hp : 0 < A := by linarith
  let B := A/2 * Real.exp (64*(C:ℝ)*2^(k+1))
  have hb : 0 ≤ B := by unfold B; positivity
  let f := fun X => price q (bigFrags G k X)
  have step : avg A q (score A q G (k+1)) + alpha k * avg A q (win G) ≤
      avg A q (score A q (cut G k) k) + alpha k * avg A q (win (cut G k)) +
      B * avg A q f := by
    simp only [avg_lw,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    have h := mul_le_mul_of_nonneg_left (light_pt hA hq hv hl X) (lw_nn hp hq X)
    unfold B f
    linarith only [h]
  have hw : 0 ≤ avg A q (win G) := by
    rw [avg_lw]
    exact sum_nonneg fun X _ => mul_nonneg (lw_nn hp hq X) (by unfold win; split <;> norm_num)
  have cost : B * avg A q f ≤ (alpha k - alpha (k+1)) * avg A q (win G) := by
    refine (mul_le_mul_of_nonneg_left (switch_lw hA hq hv) hb).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (light_const hc ha) hw
  unfold ok at ih ⊢
  linarith only [step,cost,ih]

end
end Comp

namespace Comp
open Finset
open scoped Classical

private lemma iSupp {n : ℕ} {B G : Fam n} (h : B ⊆ G) : supp B ⊆ supp G := by
  intro x hx
  obtain ⟨E,he,hi⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨E,h he,hi⟩

private lemma iClosed {n : ℕ} {B G U : Fam n} (h : B ⊆ G)
    (hd : Disjoint (supp G) (supp (U \ G)))
    (hb : Disjoint (supp B) (supp (G \ B))) :
    Disjoint (supp B) (supp (U \ B)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨E, he, hi⟩ := mem_biUnion.mp hy
  obtain ⟨heU, heB⟩ := mem_sdiff.mp he
  by_cases heG : E ∈ G
  · exact disjoint_left.mp hb hx (mem_biUnion.mpr ⟨E, mem_sdiff.mpr ⟨heG,heB⟩, hi⟩)
  · exact disjoint_left.mp hd (iSupp h hx) (mem_biUnion.mpr ⟨E, mem_sdiff.mpr ⟨heU,heG⟩, hi⟩)

private lemma iCut {n k : ℕ} {G H : Fam n} (h : G ⊆ cut H (k+1))
    (hd : Disjoint (supp G) (supp (cut H (k+1) \ G))) :
    cut G k ⊆ cut H k ∧ Disjoint (supp (cut G k)) (supp (cut H k \ cut G k)) := by
  constructor
  · intro E he
    obtain ⟨heG,hsize⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_filter.mp (h heG)).1, hsize⟩
  · refine hd.mono (iSupp (filter_subset _ _)) (iSupp ?_)
    intro E he
    obtain ⟨heH,heG⟩ := mem_sdiff.mp he
    obtain ⟨heH',hsize⟩ := mem_filter.mp heH
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨heH',?_⟩, fun h' => heG (mem_filter.mpr ⟨h',hsize⟩)⟩
    rw [pow_succ]
    omega

set_option maxHeartbeats 600000 in
theorem ok_all {n C h : ℕ} {A q : ℝ} {H : Fam n} (hc : 1 ≤ C)
    (ha : A = (2:ℝ)^(256*C+12)) (hq : 0 < q) (hsmall : A*q ≤ 1)
    (hv : valid H h)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ h → ∀ G ⊆ cut H i, G.Nonempty →
      Disjoint (supp G) (supp (cut H i \ G)) →
      (∀ B ⊂ G, B.Nonempty → ¬ Disjoint (supp B) (supp (G \ B))) →
      128*(C:ℝ)*2^i < A*tau q G → prog C q G i) : ok A q H h := by
  have hA : 0 < A := by rw [ha]; positivity
  have v {i : ℕ} {G : Fam n} (hG : G ⊆ cut H i) : valid G i :=
    ⟨fun hz => hv.1 (mem_filter.mp (hG hz)).1, fun E he => (mem_filter.mp (hG he)).2⟩
  have all (i : ℕ) (hi : i ≤ h) (G : Fam n) (hG : G ⊆ cut H i)
      (hd : Disjoint (supp G) (supp (cut H i \ G))) : ok A q G i := by
    induction i generalizing G with
    | zero => exact base_ok hA hq (v hG)
    | succ k ih =>
      induction G using Finset.strongInductionOn with
      | _ G recu =>
        by_cases hs : ∃ B ⊂ G, B.Nonempty ∧ Disjoint (supp B) (supp (G \ B))
        · obtain ⟨B, hB, hne, hdis⟩ := hs
          have hD := sdiff_ssubset hB.1 hne
          have hdis' : Disjoint (supp (G \ B)) (supp (G \ (G \ B))) := by
            rw [Finset.sdiff_sdiff_eq_self hB.1]
            exact hdis.symm
          have iB := recu B hB (hB.1.trans hG) (iClosed hB.1 hd hdis)
          have iD := recu _ hD (hD.1.trans hG) (iClosed hD.1 hd hdis')
          have hU := ok_union hA hq (v (hB.1.trans hG)) (v (hD.1.trans hG)) hdis iB iD
          rwa [union_sdiff_of_subset hB.1] at hU
        have hconn : ∀ B ⊂ G, B.Nonempty → ¬ Disjoint (supp B) (supp (G \ B)) :=
          fun B hB hn hdis => hs ⟨B,hB,hn,hdis⟩
        rcases le_or_gt (A*tau q G) (128*(C:ℝ)*2^(k+1)) with hl | hl
        · obtain ⟨hk,hdk⟩ := iCut hG hd
          exact light hc ha hq hsmall (v hG) hl (ih (by omega) (cut G k) hk hdk)
        · have hn : G.Nonempty := by
            by_contra hn
            have hp₀ := tau_price hq (v hG).1
            rw [not_nonempty_iff_eq_empty.mp hn, price, sum_empty] at hp₀
            rw [not_nonempty_iff_eq_empty.mp hn] at hl
            exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hA.le hp₀))
              (lt_of_le_of_lt (by positivity) hl)
          exact heavy hc ha hq hsmall (v hG) hl (hp _ (by omega) hi G hG hn hd hconn hl)
  have he : cut H h = H := filter_true_of_mem hv.2
  exact all h le_rfl H he.ge (by simp [he, supp])

end Comp

section

open Finset GTree

private lemma tree_prod {n : ℕ} (X : Finset (Fin n)) (p : ℝ)
    (d : ∀ i : Fin n, Decidable (i ∈ X)) :
    (∏ i : Fin n, @ite ℝ (i ∈ X) (d i) p (1 - p)) = p ^ X.card * (1-p) ^ (n-X.card) := by
  rw [prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff, univ_inter,
    prod_const,prod_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]


open Comp
set_option maxHeartbeats 1800000 in
theorem Conjectures.ArxivProblems.CoverComponents :
∀ C : ℕ, 1 ≤ C →
let A := (2:ℝ)^(256*C+12)
∀ n : ℕ,
letI := Classical.propDecidable
let U := (Finset.univ : Finset (Fin n))
let S := U.powerset
let hit := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => ∃ E ∈ H, E ⊆ X
let mass := fun (x : ℝ) (X : Finset (Fin n)) => x ^ X.card * (1-x) ^ (n-X.card)
let rho := fun z : ℝ => 1 - Real.exp (-z)
let tau := fun (q : ℝ) (H : Finset (Finset (Fin n))) =>
  sInf {w : ℝ | ∃ G ∈ S.powerset, ∅ ∉ G ∧ (∀ E ∈ H, hit G E) ∧ w = ∑ T ∈ G, q ^ T.card}
let rankLE := fun (H : Finset (Finset (Fin n))) (r : ℕ) => ∀ E ∈ H, E.card ≤ r
let res := fun (H : Finset (Finset (Fin n))) (X : Finset (Fin n)) => H.image (fun E => E \ X)
∀ (H : Finset (Finset (Fin n))) (h : ℕ) (q : ℝ), ∅ ∉ H → 1 ≤ h → rankLE H (2^h) →
0 < q → 4*A*(h+1 : ℝ)*q ≤ 1 →
let cut := fun (G : Finset (Finset (Fin n))) (i : ℕ) => G.filter (fun E => E.card ≤ 2^i)
let V := fun (G : Finset (Finset (Fin n))) (l : ℕ) => ∑ i ∈ Finset.range (l+1), tau q (cut G i)
let supp := fun G : Finset (Finset (Fin n)) => G.biUnion id
(∀ i : ℕ, 1 ≤ i → i ≤ h → ∀ G ⊆ cut H i, G.Nonempty →
  Disjoint (supp G) (supp (cut H i \ G)) →
  (∀ B ⊂ G, B.Nonempty → ¬ Disjoint (supp B) (supp (G \ B))) →
  128*(C:ℝ)*2^i < A*tau q G →
  ∃ b : Finset (Fin n) → ℝ, ∀ X ∈ S, ¬ hit G X →
    0 ≤ b X ∧ b X ≤ (C:ℝ)*2^i ∧
    (∀ Y ∈ S, X ⊆ Y → ¬ hit G Y → b X ≤ b Y) ∧
    3*tau q G/(4*q) ≤ ((U.filter (fun v => hit G (insert v X) ∨ b X + 1 ≤ b (insert v X))).card : ℝ)) →
(∑ X ∈ S.filter (fun X => ¬ hit H X),
  mass (rho (A*q)) X * Real.exp (A/2 * (V H h - V (res H X) (h-1)))) ≤ 1 := by
  intro C hc A n U S hh mass rr tt rankLE rs H h q hz hh1 hr hq hsm ct V sp hp
  classical
  have hA : 0 < A := by unfold A; positivity
  have hsmall : A*q ≤ 1 := by
    refine le_trans ?_ hsm
    apply mul_le_mul_of_nonneg_right _ hq.le
    have ht : 1 ≤ 4 * ((h : ℝ) + 1) := by linarith [(show 0 ≤ (h : ℝ) by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ht hA.le]
  have hS (X : Finset (Fin n)) : X ∈ S := mem_powerset.mpr (subset_univ _)
  have ht (G : Fam n) : tt q G = tau q G := by
    unfold tt tau
    apply congrArg sInf
    ext w
    exact ⟨fun ⟨D,_,hd,hc',he⟩ => ⟨D,hd,hc',he⟩,
      fun ⟨D,hd,hc',he⟩ => ⟨D,mem_powerset.mpr (fun X _ => hS X),hd,hc',he⟩⟩
  have hil : (fun x y : Fin n => Classical.propDecidable (x = y)) =
      instDecidableEqFin n := Subsingleton.elim _ _
  have hif : (fun x y : Finset (Fin n) => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Finset (Fin n))) := Subsingleton.elim _ _
  have hcut : ct = @cut n := by
    funext G i
    ext E
    simp only [ct,cut,mem_filter]
  have hsp : sp = @supp n := by
    funext G
    ext x
    simp only [sp,supp,mem_biUnion]
  have hrs : rs = @res n := by
    funext G X
    unfold rs res
    rw [hil,hif]
  have hv (G : Fam n) (l : ℕ) : V G l = Comp.val q G (l+1) := by
    unfold V Comp.val
    rw [hcut]
    exact sum_congr rfl fun i _ => ht _
  have ho : ok A q H h := by
    refine ok_all hc rfl hq hsmall ⟨hz,hr⟩ ?_
    rw [hsp,hcut,hif] at hp
    intro i hi hih G hg hne hd hcon hbig
    obtain ⟨b,hb⟩ := hp i hi hih G hg hne hd hcon (by rw [ht]; exact hbig)
    refine ⟨b,fun X hx => ?_⟩
    obtain ⟨h0,h1,hm,he⟩ := hb X (hS X) hx
    refine ⟨h0,h1,fun Y hy => hm Y (hS Y) hy,?_⟩
    rw [ht] at he
    refine le_trans he (le_of_eq ?_)
    rw [hil]
    congr 3
  have hp0 : 0 ≤ rr (A*q) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hA.le hq.le)))
  have hp1 : 0 ≤ 1 - rr (A*q) := by unfold rr; rw [sub_sub_cancel]; positivity
  have hw : 0 ≤ avg A q (win H) := by
    unfold avg av
    apply sum_nonneg
    intro X _
    apply mul_nonneg
    · apply prod_nonneg
      intro i _
      split
      · exact hp0
      · exact hp1
    · unfold win
      split <;> norm_num
  have he : avg A q (score A q H h) ≤ 1 :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (show 0 ≤ alpha h by unfold alpha; positivity) hw)) ho
  refine le_trans ?_ he
  rw [sum_filter,avg,av]
  refine sum_le_sum fun X _ => ?_
  refine le_trans (b := mass (rr (A*q)) X * score A q H h X) ?_ (le_of_eq ?_)
  swap
  ·
    apply congrArg (fun z => z * score A q H h X)
    exact (tree_prod X (rho (A*q)) _).symm
  have hhit : hh = @hit n := rfl
  rw [hhit,score]
  by_cases hx : hit H X
  · simp [hx]
  rw [if_pos hx,if_neg hx,hv,hv,hrs,Nat.sub_add_cancel hh1]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
    (by unfold mass; exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hp1 _))

end
