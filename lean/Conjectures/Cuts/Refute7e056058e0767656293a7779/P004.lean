import Conjectures.Cuts.Refute7e056058e0767656293a7779.P003

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

variable {I V : Type} [DecidableEq I] {A B C S : Finset I} {E T : Finset (Finset I)}

theorem across_union (hc : ∀ e ∈ E, e.card = 2)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    across E (A ∪ B) C = across E A C ∪ across E B C ∧
    Disjoint (across E A C) (across E B C) := by
  have elim : ∀ e ∈ E, ¬ Disjoint e A → ¬ Disjoint e B → ¬ Disjoint e C → False :=
    fun e he => no_three (hc e he).le hab hac hbc
  constructor
  · ext e
    simp only [mem_across,mem_union]
    constructor
    · rintro ⟨he,hsub,h,hc'⟩
      rcases not_disjoint_iff.mp h with ⟨z,hz,hz'⟩
      rcases mem_union.mp hz' with hz'|hz'
      · have ha := not_disjoint_iff.mpr ⟨z,hz,hz'⟩
        have hb : Disjoint e B := not_not.mp fun h => elim _ he ha h hc'
        left; refine ⟨he,?_,ha,hc'⟩
        intro x hx
        have hn := disjoint_left.mp hb hx
        have hh := hsub hx
        simp only [mem_union] at hh ⊢
        tauto
      · have hb := not_disjoint_iff.mpr ⟨z,hz,hz'⟩
        have ha : Disjoint e A := not_not.mp fun h => elim _ he h hb hc'
        right; refine ⟨he,?_,hb,hc'⟩
        intro x hx
        have hn := disjoint_left.mp ha hx
        have hh := hsub hx
        simp only [mem_union] at hh ⊢
        tauto
    · rintro (⟨he,hs,ha,hc'⟩|⟨he,hs,hb,hc'⟩)
      · exact ⟨he,hs.trans (union_subset_union subset_union_left (Subset.refl _)),
          fun h => ha (Disjoint.mono_right subset_union_left h),hc'⟩
      · exact ⟨he,hs.trans (union_subset_union subset_union_right (Subset.refl _)),
          fun h => hb (Disjoint.mono_right subset_union_right h),hc'⟩
  · refine disjoint_left.mpr ?_
    intro e ha hb
    obtain ⟨he,_,ha,hc'⟩ := mem_across.mp ha
    exact elim e he ha (mem_across.mp hb).2.2.1 hc'

theorem plain_part (K : Fac I V) (h : ∀ e ∈ E, e.card = 2)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (a b : Bool) (x : I → V) :
    part K (inside E (A∪B∪C)) B C a b x =
      tag a b false false (graph K E A x) *
      tag a b true false (graph K E B x * mulF K (across E A B) x) *
      tag a b false true (graph K E C x * mulF K (across E A C) x) *
      tag a b true true (mulF K (across E B C) x) := by
  have hE : ∀ e ∈ E, 1 ≤ e.card := fun e he => by rw [h _ he]; decide
  have hA : ∀ e ∈ inside E A, hits B e = false ∧ hits C e = false := by
    intro e he
    obtain ⟨_,hs⟩ := mem_inside.mp he
    exact ⟨hits_neg.mpr (hab.mono_left hs),hits_neg.mpr (hac.mono_left hs)⟩
  have hB : ∀ e ∈ inside E B, hits B e = true ∧ hits C e = false := by
    intro e he
    obtain ⟨he,hs⟩ := mem_inside.mp he
    exact ⟨hits_pos.mpr (hits_of_in (hE _ he) hs),hits_neg.mpr (hbc.mono_left hs)⟩
  have hC : ∀ e ∈ inside E C, hits B e = false ∧ hits C e = true := by
    intro e he
    obtain ⟨he,hs⟩ := mem_inside.mp he
    exact ⟨hits_neg.mpr (hbc.symm.mono_left hs),hits_pos.mpr (hits_of_in (hE _ he) hs)⟩
  have hAB : ∀ e ∈ across E A B, hits B e = true ∧ hits C e = false := by
    intro e he
    obtain ⟨_,hs,_,hb⟩ := mem_across.mp he
    exact ⟨hits_pos.mpr hb,hits_neg.mpr ((disjoint_union_left.mpr ⟨hac,hbc⟩).mono_left hs)⟩
  have hAC : ∀ e ∈ across E A C, hits B e = false ∧ hits C e = true := by
    intro e he
    obtain ⟨_,hs,_,hc⟩ := mem_across.mp he
    exact ⟨hits_neg.mpr ((disjoint_union_left.mpr ⟨hab,hbc.symm⟩).mono_left hs),hits_pos.mpr hc⟩
  have hBC : ∀ e ∈ across E B C, hits B e = true ∧ hits C e = true := by
    intro e he
    obtain ⟨_,_,hb,hc⟩ := mem_across.mp he
    exact ⟨hits_pos.mpr hb,hits_pos.mpr hc⟩
  obtain ⟨ha,h₁,h₂⟩ := inside_union hE hab
  obtain ⟨hb,h₃,h₄⟩ := inside_union hE (disjoint_union_left.mpr ⟨hac,hbc⟩)
  obtain ⟨hc,h₅⟩ := across_union h hab hac hbc
  rw [hb,part_union _ _ _ _ _ _ h₄,part_union _ _ _ _ _ _ h₃,ha,
    part_union _ _ _ _ _ _ h₂,part_union _ _ _ _ _ _ h₁,hc,part_union _ _ _ _ _ _ h₅,
    part_unit _ _ _ _ _ _ _ _ _ hA,part_unit _ _ _ _ _ _ _ _ _ hB,
    part_unit _ _ _ _ _ _ _ _ _ hC,part_unit _ _ _ _ _ _ _ _ _ hAB,
    part_unit _ _ _ _ _ _ _ _ _ hAC,part_unit _ _ _ _ _ _ _ _ _ hBC,
    ← tag_prod, ← tag_prod]
  unfold graph
  ring

theorem graph_eq (K : Fac I V) (h : ∀ e ∈ E, e.card = 2)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) (x : I → V) :
    graph K E (A∪B∪C) x = graph K E A x * graph K E B x * graph K E C x *
      mulF K (across E A B) x * mulF K (across E B C) x * mulF K (across E A C) x := by
  have hc : ∀ e ∈ E, 1 ≤ e.card := fun e he => by rw [h _ he]; decide
  obtain ⟨ha,h₁,h₂⟩ := inside_union hc hab
  obtain ⟨hb,h₃,h₄⟩ := inside_union hc (disjoint_union_left.mpr ⟨hac,hbc⟩)
  obtain ⟨he,h₅⟩ := across_union h hab hac hbc
  unfold graph mulF
  rw [hb,prod_union h₄,prod_union h₃,ha,prod_union h₂,prod_union h₁,he,prod_union h₅]
  ring

variable [Fintype I] [Fintype V] [Nonempty V] {ν : I → Prob V} {K F : Fac I V}
  {P : Budget} {M : ℕ} {θ : ℝ}

def vertex (ν : I → Prob V) (K : Fac I V) (E : Finset (Finset I))
    (A : Finset I) (x : I → V) : ℝ :=
  (Prob.pi ν).w x * graph K E A x

omit [Nonempty V] in
theorem vertex_nn {L : ℝ} (hk : BoundedFac K E L) (ν : I → Prob V) (A : Finset I)
    (x : I → V) : 0 ≤ vertex ν K E A x :=
  mul_nonneg ((Prob.pi ν).nn _) (prod_nonneg fun _ he => ((hk _ (mem_inside.mp he).1).2 _).1)

omit [Fintype I] [Fintype V] [Nonempty V] in
theorem cord_nn {L : ℝ} (hk : BoundedFac K E L) (A B : Finset I)
    (x y : I → V) : 0 ≤ cord K E A B x y :=
  prod_nonneg fun _ he => ((hk _ (mem_across.mp he).1).2 _).1

omit [Fintype I] [Fintype V] [Nonempty V] in
theorem arms_nn {L D : ℝ} (hk : BoundedFac K E L) (hf : BoundedFac F T D)
    (i : I) (A : Finset I) (x : I → V) (w : V) : 0 ≤ arms K F E T i A x w :=
  mul_nonneg (prod_nonneg fun _ he => ((hk _ (mem_touching.mp he).1).2 _).1)
    (prod_nonneg fun _ he => ((hf _ (mem_touching.mp he).1).2 _).1)

def plain (ν : I → Prob V) (K : Fac I V) (E : Finset (Finset I)) (A B C : Finset I) :
    BoxLaw (I → V) (I → V) (I → V) :=
  ⟨Prob.pi ν,Prob.pi ν,Prob.pi ν,graph K E A,
    fun z x => graph K E B x * cord K E A B z x,fun z y => graph K E C y * cord K E A C z y,
    fun _ => cord K E B C⟩

omit [Nonempty V] in
theorem Legal.slide (h : Legal P ν K F S E T) (A : Finset I) :
    Legal P ν K F univ (inside E A) ∅ := by
  have he : inside E A ⊆ E := fun _ hh => (mem_inside.mp hh).1
  refine ⟨⟨fun _ hh => h.scope.1 _ (he hh),by simp⟩,?_,by simp,
    fun _ hh => h.capK _ (he hh),by simp [BoundedFac],fun _ hh => h.ku _ (he hh),by simp⟩
  intro e hh
  exact mem_powersetCard.mpr ⟨subset_univ _,h.scope.1 _ (he hh)⟩

def plainDiagram (h : Legal P ν K F S E T) (hab : Disjoint A B)
    (hac : Disjoint A C) (hbc : Disjoint B C) :
    Diagram P (plain ν K E A B C) I V where
  ν := ν
  K := K
  F := F
  S := univ
  E := inside E (A∪B∪C)
  T := ∅
  R := B
  C := C
  disj := hbc
  adm := h.slide _
  draw := merge B C
  independent := probe_merge ν B C
  rows := fun _ hi _ _ _ _ _ => (merge_row hi).trans (merge_row hi).symm
  cols := fun _ hi _ _ _ _ _ =>
    (merge_col (disjoint_left.mp hbc.symm hi) hi).trans
      (merge_col (disjoint_left.mp hbc.symm hi) hi).symm
  rest := fun _ h₁ h₂ _ _ _ _ _ => (merge_rest h₁ h₂).trans (merge_rest h₁ h₂).symm
  wt := by
    intro z x y a d
    let t := merge B C z x y
    have h₁ : ∀ j ∈ A, t j = z j :=
      fun j hj => merge_rest (disjoint_left.mp hab hj) (disjoint_left.mp hac hj)
    have h₂ : ∀ j ∈ B, t j = x j := fun j hj => merge_row hj
    have h₃ : ∀ j ∈ C, t j = y j := fun j hj => merge_col (disjoint_left.mp hbc.symm hj) hj
    rw [part_pair,part_nil,mul_one,plain_part K h.scope.1 hab hac hbc,
      dep_graph h.capK _ t z h₁,dep_graph h.capK _ t x h₂,dep_graph h.capK _ t y h₃,
      dep_cord h.capK h₁ h₂,dep_cord h.capK h₁ h₃,dep_cord h.capK h₂ h₃]
    cases a <;> cases d <;> simp [tag,BoxLaw.cost,plain]

theorem plain_estimate (h : Legal P ν K F S E T) (hab : Disjoint A B)
    (hac : Disjoint A C) (hbc : Disjoint B C) (hp : Strong P M θ)
    (hc : E.card+T.card ≤ M) :
    plainSize (vertex ν K E A) (vertex ν K E B) (vertex ν K E C)
      (cord K E A B) (cord K E B C) (cord K E A C) ≤ Real.exp (3*P.δ*M+θ) := by
  have ht := tav (plainDiagram h hab hac hbc) hp (by
    change (inside E (A∪B∪C)).card + (∅ : Finset (Finset I)).card ≤ M
    rw [card_empty,add_zero]
    exact (card_le_card (show inside E (A∪B∪C) ⊆ E from fun _ h => (mem_inside.mp h).1)).trans
      ((Nat.le_add_right _ _).trans hc))
  unfold BoxLaw.size BoxLaw.r BoxLaw.c at ht
  simpa only [BoxLaw.mu, plain, plainSize, size3,vertex,
    mul_assoc] using ht

end R3.Count

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)} {S : Finset I} {p : ℕ}


omit [Nonempty V] in
private theorem remove_one {i : I} {A : Finset I} (hi : i ∉ A)
    (h : Valid (budget p) ν K F (insert i A) E T) :
    (Prob.pi ν).avg (view K F E T A) - err ν K F E T i A ≤
      (Prob.pi ν).avg (vw K F E T) := by
  rw [err,← Prob.avg_sub,avg_star hi h]
  apply Prob.avg_mono
  intro x
  have h0 : 0 ≤ star ν K F E T i A x := by
    apply Prob.avg_nonneg
    intro v
    exact mul_nonneg
      (prod_nonneg fun _ he => ((h.capK _ (mem_touching.mp he).1).2 _).1)
      (prod_nonneg fun _ he => ((h.capF _ (mem_touching.mp he).1).2 _).1)
  have h1 : 1 - star ν K F E T i A x ≤ clipped (star ν K F E T i A x) :=
    le_min (by linarith only [h0]) (by rw [abs_sub_comm]; exact le_abs_self _)
  calc
    _ = view K F E T A x * (1 - clipped (star ν K F E T i A x)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h1]) (h.view_nn _ _)
theorem count_elim (hr : Ready p)
    (hstar : ∀ {i : I} {A : Finset I} {E' T' : Finset (Finset I)}, i ∉ A →
      (insert i A).card ≤ scN p 4 → Valid (budget p) ν K F (insert i A) E' T' →
      err ν K F E' T' i A ≤ tiny p * (10 * max (1:ℝ) A.card)^300)
    (hS : S.card ≤ scN p 4) (h : Valid (budget p) ν K F S E T) :
    |(Prob.pi ν).avg (vw K F E T) - 1| ≤ (sc p 20)⁻¹ := by
  have ht := hr.pos
  have hδ : tiny p ≤ (sc p 20)⁻¹ := by
    have hn : (1:ℝ) ≤ (10*(1:ℕ):ℝ)^300 := one_le_pow₀ (by norm_num)
    have hd := hr.total 1 (Params.scN_pos p 4)
    rw [Nat.cast_one] at hd hn
    calc
      tiny p ≤ 2 * 1 * (10*1:ℝ)^300 * tiny p :=
        le_mul_of_one_le_left ht.le ((one_le_mul_of_one_le_of_one_le (by norm_num) hn))
      _ ≤ _ := hd
  apply abs_sub_le_iff.mpr
  refine ⟨by linarith only [vw_bound hr hS h,hδ,ht],?_⟩
  let c := tiny p * (10 * max (1:ℝ) S.card)^300
  have hc : (S.card:ℝ) * c ≤ (sc p 20)⁻¹ := by
    by_cases hs : S.card = 0
    · rw [hs,Nat.cast_zero,zero_mul]
      exact ht.le.trans hδ
    have h1 : (1:ℝ) ≤ S.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs
    simp only [c,max_eq_right h1]
    have ht' : 0 ≤ (S.card:ℝ) * (10 * S.card)^300 * tiny p := by positivity
    apply le_trans _ (hr.total _ hS)
    rw [mul_comm (tiny p),←mul_assoc,mul_assoc 2,mul_assoc 2]
    exact le_mul_of_one_le_left ht' (by norm_num)
  have low (A : Finset I) (ha : A ⊆ S) (E' T' : Finset (Finset I))
      (hv : Valid (budget p) ν K F A E' T') :
      1 - (Prob.pi ν).avg (vw K F E' T') ≤ (A.card:ℝ) * c := by
    induction A using Finset.induction_on generalizing E' T' with
    | empty =>
      have he : E' = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        obtain ⟨h₀,h₁⟩ := mem_powersetCard.mp (hv.edges he)
        rw [subset_empty.mp h₀,card_empty] at h₁
        contradiction
      have hf : T' = ∅ := by
        apply eq_empty_of_forall_notMem
        intro f hf
        obtain ⟨h₀,h₁⟩ := mem_powersetCard.mp (hv.faces hf)
        rw [subset_empty.mp h₀,card_empty] at h₁
        contradiction
      rw [he,hf]
      unfold vw
      simp [mulF,Prob.avg_one]
    | @insert i A hi ih =>
      have ha' := (subset_insert i A).trans ha
      have hh : 1 - (Prob.pi ν).avg (view K F E' T' A) ≤ (A.card:ℝ) * c :=
        ih ha' _ _ (hv.restrict (subset_insert _ _))
      have hs := hstar hi ((card_le_card ha).trans hS) hv
      have h0 : (A.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card ha'
      have hu : err ν K F E' T' i A ≤ c := hs.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (max_le_max le_rfl h0) (by norm_num)) _) ht.le)
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      rw [add_mul,one_mul]
      exact le_trans (sub_le_iff_le_add.mpr (by
        rw [add_assoc,add_comm c]
        exact (sub_le_iff_le_add.mp hh).trans (add_le_add_right
          ((sub_le_iff_le_add.mp (remove_one hi hv)).trans (add_le_add le_rfl hu)) _))) le_rfl
  exact (low S (Subset.refl _) E T h).trans hc

end R3.Count

end

/- A marked edge is a product with a fresh copy of the centre at each
label. The common labels and the private labels are treated identically
before taking the sign coefficients. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

variable {I J V : Type} [DecidableEq I] [DecidableEq J]

def mask (D : Finset J) (j : J) : Bool := decide (j ∈ D)

def pairMix (K F : Fac I V) (E T : Finset (Finset I)) (i : I)
    (A B : Finset I) (x y : I → V) (w : V) :=
  arms K F E T i B y w * mix F T i A B x y w

variable [Fintype I] [Fintype J] [Fintype V] [Nonempty V]
  {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)} {i : I} {A B S : Finset I}
  {P : Budget}

def outerBox (ν : I → Prob V) (K F : Fac I V) (E T : Finset (Finset I)) (i : I)
    (A B : Finset I) (D : Finset J) :
    BoxLaw ((J → V) × (I → V)) (I → V) (I → V) :=
  ⟨centerLaw J (ν i) (Prob.pi ν),Prob.pi ν,Prob.pi ν,fun _ => 1,
    fun z x => graph K E A x * ∏ j, arms K F E T i A x (z.1 j),
    fun z y => graph K E B y * ∏ j, arms K F E T i B y (z.1 j),
    fun z x y => cord K E A B x y * ∏ j ∈ D, mix F T i A B x y (z.1 j)⟩

def innerBox (ν : I → Prob V) (K F : Fac I V) (E T : Finset (Finset I)) (i : I)
    (A B : Finset I) (D : Finset J) :
    BoxLaw (I → V) ((J → V) × (I → V)) (I → V) :=
  ⟨Prob.pi ν,centerLaw J (ν i) (Prob.pi ν),Prob.pi ν,graph K E A,
    fun z x => ∏ j, arms K F E T i A z (x.1 j),
    fun z y => graph K E B y * cord K E A B z y,
    fun z x y => ∏ j ∈ D, pairMix K F E T i A B z y (x.1 j)⟩

def copies (E T : Finset (Finset I)) (i : I) (A B : Finset I)
    (r : Bool) (D : Finset J) :=
  liftFam i (inside E (A∪B)) (fun j => batch i T A B r (mask D j))

def facCopies (T : Finset (Finset I)) (i : I) (A B : Finset I)
    (r : Bool) (D : Finset J) :=
  liftFam i ∅ (fun j => batch i T A B r (mask D j))

omit [DecidableEq J] [Nonempty V] in
private lemma mem_left (i : I) (j : I) (A : Finset I) :
    (Sum.inl j : I⊕J) ∈ liftPart i A ↔ j ∈ A := by rw [liftPart,mem_filter]; simp [liftIdx]

omit [DecidableEq J] [Nonempty V] in
private lemma mem_right (i : I) (j : J) (A : Finset I) :
    (Sum.inr j : I⊕J) ∈ liftPart i A ↔ i ∈ A := by rw [liftPart,mem_filter]; simp [liftIdx]

omit [DecidableEq J] [Nonempty V] in
private lemma lift_disjoint (i : I) (h : Disjoint A B) :
    Disjoint (liftPart (J:=J) i A) (liftPart i B) := by
  apply disjoint_left.mpr
  intro j hj hj'
  exact disjoint_left.mp h (mem_filter.mp hj).2 (mem_filter.mp hj').2

private lemma prod_mask (D : Finset J) (V : J → ℝ) :
    (∏ j, if j ∈ D then V j else 1) = ∏ j ∈ D, V j := by
  rw [← prod_filter]
  simp

private lemma copy_piece (h : Legal P ν K F S E T) (hi : i ∉ A∪B) (hd : Disjoint A B)
    (r : Bool) (D : Finset J) (z x y : I → V) (w : J → V)
    (hx : ∀ j ∈ A, z j = x j) (hy : ∀ j ∈ B, z j = y j) (a b : Bool) :
    piece (relabelFac (liftIdx i) K) (relabelFac (liftIdx i) F)
      (copies E E i A B r D) (facCopies T i A B r D)
      (liftPart i (role i A r)) (liftPart i B) a b (Sum.elim z w) =
    (tag a b (!r) false (graph K E A x) *
      tag a b false true (graph K E B y) * tag a b (!r) true (cord K E A B x y)) *
      ∏ j, (tag a b true false (arms K F E T i A x (w j)) *
        (if r && !mask D j then 1 else tag a b r true (arms K F E T i B y (w j))) *
        (if mask D j then tag a b true true (mix F T i A B x y (w j)) else 1)) := by
  have he : ∀ e ∈ E, 1 ≤ e.card := fun e he => by rw [h.scope.1 _ he];decide
  unfold copies facCopies
  rw [copy_factors h (batch_data h.scope hi hd r (mask D)),
    part_pair _ _ _ ∅,part_nil,mul_one,part_base K he hi hd,
    dep_graph h.capK _ z x hx,dep_graph h.capK _ z y hy,dep_cord h.capK hx hy]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [piece_batch K F h.scope hi hd,dep_arm h.capK h.capF hx,dep_arm h.capK h.capF hy,
    dep_mix h.capF hx hy]

def outerDiagram (h : Legal P ν K F S E T) (hi : i ∉ A∪B) (hd : Disjoint A B)
    (D : Finset J) : Diagram P (outerBox ν K F E T i A B D) (I⊕J) V where
  ν := ν ∘ liftIdx i
  K := relabelFac (liftIdx i) K
  F := relabelFac (liftIdx i) F
  S := univ
  E := copies E E i A B false D
  T := facCopies T i A B false D
  R := liftPart i A
  C := liftPart i B
  disj := lift_disjoint i hd
  adm := copy_scope h (batch_data h.scope hi hd false (mask D))
  draw := fun z x y => Sum.elim (merge A B z.2 x y) z.1
  independent := probe_out ν i A B
  rows := by
    rintro (j|j) hj z z' x y y'
    · exact (merge_row ((mem_left _ _ _).mp hj)).trans (merge_row ((mem_left _ _ _).mp hj)).symm
    · exact (hi (mem_union_left _ ((mem_right _ _ _).mp hj))).elim
  cols := by
    rintro (j|j) hj z z' x x' y
    · have hb := (mem_left _ _ _).mp hj
      exact (merge_col (disjoint_left.mp hd.symm hb) hb).trans
        (merge_col (disjoint_left.mp hd.symm hb) hb).symm
    · exact (hi (mem_union_right _ ((mem_right _ _ _).mp hj))).elim
  rest := by
    rintro (j|j) h₁ h₂ z x x' y y'
    · have ha := mt (mem_left _ _ _).mpr h₁
      have hb := mt (mem_left _ _ _).mpr h₂
      exact (merge_rest ha hb).trans (merge_rest ha hb).symm
    · rfl
  wt := by
    intro z x y a b
    have h₁ : ∀ j ∈ A, merge A B z.2 x y j = x j := fun _ hj => merge_row hj
    have h₂ : ∀ j ∈ B, merge A B z.2 x y j = y j :=
      fun _ hj => merge_col (disjoint_left.mp hd.symm hj) hj
    have hh := copy_piece h hi hd false D _ _ _ z.1 h₁ h₂ a b
    apply hh.trans
    cases a <;> cases b <;>
      simp [tag,BoxLaw.cost,outerBox,mask]

def innerDiagram (h : Legal P ν K F S E T) (hi : i ∉ A∪B) (hd : Disjoint A B)
    (D : Finset J) : Diagram P (innerBox ν K F E T i A B D) (I⊕J) V where
  ν := ν ∘ liftIdx i
  K := relabelFac (liftIdx i) K
  F := relabelFac (liftIdx i) F
  S := univ
  E := copies E E i A B true D
  T := facCopies T i A B true D
  R := liftPart i {i}
  C := liftPart i B
  disj := lift_disjoint i (by simpa using (not_or.mp (not_congr mem_union |>.mp hi)).2)
  adm := copy_scope h (batch_data h.scope hi hd true (mask D))
  draw := fun z x y => Sum.elim (merge {i} B z x.2 y) x.1
  independent := probe_row ν i {i} B
  rows := by
    rintro (j|j) hj z z' x y y'
    · exact (merge_row ((mem_left _ _ _).mp hj)).trans (merge_row ((mem_left _ _ _).mp hj)).symm
    · rfl
  cols := by
    rintro (j|j) hj z z' x x' y
    · have hb := (mem_left _ _ _).mp hj
      have hn : j ∉ ({i} : Finset I) := by
        rw [mem_singleton]
        rintro rfl
        exact hi (mem_union_right _ hb)
      exact (merge_col hn hb).trans (merge_col hn hb).symm
    · exact (hi (mem_union_right _ ((mem_right _ _ _).mp hj))).elim
  rest := by
    rintro (j|j) h₁ h₂ z x x' y y'
    · have ha := mt (mem_left _ _ _).mpr h₁
      have hb := mt (mem_left _ _ _).mpr h₂
      exact (merge_rest ha hb).trans (merge_rest ha hb).symm
    · exact (h₁ ((mem_right _ _ _).mpr (mem_singleton_self _))).elim
  wt := by
    intro z x y a b
    have hi' : i ∉ B := fun h => hi (mem_union_right A h)
    have h₁ : ∀ j ∈ A, merge {i} B z x.2 y j = z j := by
      intro j hj
      apply merge_rest _ (disjoint_left.mp hd hj)
      rw [mem_singleton]
      rintro rfl
      exact hi (mem_union_left _ hj)
    have h₂ : ∀ j ∈ B, merge {i} B z x.2 y j = y j := by
      intro j hj
      apply merge_col _ hj
      rw [mem_singleton]
      rintro rfl
      contradiction
    have hh := copy_piece h hi hd true D _ _ _ x.1 h₁ h₂ a b
    apply hh.trans
    cases a <;> cases b <;>
      simp [tag,BoxLaw.cost,innerBox,mask,pairMix]
    rw [← prod_mask D]
    apply prod_congr rfl
    intro j _
    by_cases hj : j ∈ D <;> simp [hj]

end R3.Count

end

/- Passing from the duplication inequality to the three-block formula. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count
variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  [Fintype J] [DecidableEq J] {ν : I → Prob V} {K F : Fac I V}
  {E T : Finset (Finset I)} {i : I} {A B C S : Finset I}
  {P : Budget} {M : ℕ} {θ : ℝ}

theorem out_estimate (h : Legal P ν K F S E T) (hi : i ∉ A∪B)
    (hd : Disjoint A B) (hp : Strong P M θ)
    (hc : (1+Fintype.card J)*(E.card+T.card) ≤ M) (D : Finset J) :
    outSize (ν i) (Prob.pi ν) (vertex ν K E A) (vertex ν K E B)
      (cord K E A B) (arms K F E T i A) (arms K F E T i B) (mix F T i A B) D ≤
        Real.exp (3*P.δ*M+θ) := by
  have hh := tav (outerDiagram h hi hd D) hp
    ((copy_count (batch_data h.scope hi hd false (mask D))).trans hc)
  unfold BoxLaw.size BoxLaw.mu BoxLaw.r BoxLaw.c at hh
  simpa only [outerBox,outSize,size3,vertex,mul_one,mul_assoc] using hh

theorem row_estimate (h : Legal P ν K F S E T) (hi : i ∉ A∪B)
    (hd : Disjoint A B) (hp : Strong P M θ)
    (hc : (1+Fintype.card J)*(E.card+T.card) ≤ M) (D : Finset J) :
    rowSize (ν i) (Prob.pi ν) (vertex ν K E A) (vertex ν K E B)
      (cord K E A B) (arms K F E T i A) (pairMix K F E T i A B) D ≤
        Real.exp (3*P.δ*M+θ) := by
  have hh := tav (innerDiagram h hi hd D) hp
    ((copy_count (batch_data h.scope hi hd true (mask D))).trans hc)
  unfold BoxLaw.size BoxLaw.mu BoxLaw.r BoxLaw.c at hh
  simpa only [innerBox,rowSize,size3,vertex,mul_assoc] using hh

omit [Nonempty V] in
theorem count_size {p : ℕ} (hr : Ready p) (h : Legal P ν K F S E T)
    (hs : S.card ≤ scN p 4) {m q : ℕ}
    (hq : q ≤ 3) (hm : 1 ≤ m) (hm' : m ≤ ⌈1/tiny p⌉₊) :
    (1+Fintype.card (index q (level p) m))*(E.card+T.card) ≤ limit p := by
  have he : E.card ≤ S.card^2 := by
    apply (card_le_card h.edges).trans
    rw [pairs,card_powersetCard]
    exact Nat.choose_le_pow _ _
  have ht : T.card ≤ S.card^3 := by
    apply (card_le_card h.faces).trans
    rw [triples,card_powersetCard]
    exact Nat.choose_le_pow _ _
  have hq' : Fintype.card (index q (level p) m) ≤ 3*level p*m := by
    simp only [index,Fintype.card_fin]
    have h1 : level p+q*(level p*(m-1)) ≤ level p+3*(level p*(m-1)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) _
    have h2 : level p*(m-1)+level p = level p*m := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    nlinarith only [h1,h2,Nat.zero_le (level p)]
  exact (Nat.mul_le_mul (Nat.add_le_add_left hq' 1) (Nat.add_le_add he ht)).trans
    (hr.size m hm hm' _ hs)

omit [Nonempty V] in
theorem integrate_three (h : Legal P ν K F S E T) (hab : Disjoint A B)
    (hac : Disjoint A C) (hbc : Disjoint B C)
    (f : (I → V) → ℝ) (g : (I → V) → (I → V) → (I → V) → ℝ)
    (he : ∀ t x y z : I → V, (∀ j ∈ A, t j = x j) → (∀ j ∈ B, t j = y j) →
      (∀ j ∈ C, t j = z j) → f t = g x y z) :
    (Prob.pi ν).avg (fun x => graph K E (A∪B∪C) x * f x) =
      ∑ x, ∑ y, ∑ z, vertex ν K E A x * vertex ν K E B y * vertex ν K E C z *
        cord K E A B x y * cord K E B C y z * cord K E A C x z * g x y z := by
  rw [←avg_merge ν B C]
  unfold Prob.avg
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  let t := merge B C x y z
  have h₁ : ∀ j ∈ A, t j = x j :=
    fun _ hj => merge_rest (disjoint_left.mp hab hj) (disjoint_left.mp hac hj)
  have h₂ : ∀ j ∈ B, t j = y j := fun _ hj => merge_row hj
  have h₃ : ∀ j ∈ C, t j = z j := fun _ hj => merge_col (disjoint_left.mp hbc.symm hj) hj
  rw [graph_eq K h.scope.1 hab hac hbc,
    dep_graph h.capK _ t x h₁,dep_graph h.capK _ t y h₂,dep_graph h.capK _ t z h₃,
    dep_cord h.capK h₁ h₂,dep_cord h.capK h₁ h₃,dep_cord h.capK h₂ h₃,
    he _ _ _ _ h₁ h₂ h₃]
  unfold vertex
  ring

end R3.Count

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)}
  {i : I} {A B C S : Finset I} {p : ℕ}

theorem weighted_two (hr : Ready p)
    (h : Valid (budget p) ν K F (insert i S) E T)
    (hs : (insert i S).card ≤ scN p 4)
    (hi : i ∉ S) (he : A ∪ B ∪ C = S)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ ⌈1/tiny p⌉₊) :
    (Prob.pi ν).avg (fun x => graph K E S x *
      pulse2 (ν i) (arms K F E T i A x)
        (fun w => arms K F E T i B x w * bridge F T i A B x w)
        (fun w => arms K F E T i C x w * bridge F T i A C x w)
        (level p) m) ≤ Real.exp (level p:ℝ) * (1/(m:ℝ))^(level p) := by
  subst S
  have h₁ : i ∉ A∪B := fun hi' => hi (mem_union_left _ hi')
  have h₂ : i ∉ A∪C := by
    simp only [mem_union] at hi ⊢
    tauto
  have hx := count_size hr h.toLegal hs (show 2 ≤ 3 by decide) hm hm'
  have hy : E.card+T.card ≤ limit p :=
    (Nat.le_mul_of_pos_left _ (by exact Nat.succ_pos _ :
      0 < Fintype.card (index 2 (level p) m) + 1)).trans (by rw [add_comm _ 1];exact hx)
  let c := Real.exp (3 * (budget p).δ * (limit p:ℝ) + tiny p)
  have h0 : 0 ≤ c := (Real.exp_pos _).le
  have ht := tri2 (ν i) (Prob.pi ν) (vertex ν K E A) (vertex ν K E B) (vertex ν K E C)
    (cord K E A B) (cord K E B C) (cord K E A C) (arms K F E T i A)
    (pairMix K F E T i A B) (pairMix K F E T i A C)
    (level p) m hm c h0 (vertex_nn h.capK _ _) (vertex_nn h.capK _ _)
    (vertex_nn h.capK _ _) (cord_nn h.capK _ _) (cord_nn h.capK _ _)
    (arms_nn h.capK h.capF _ _) (row_estimate h.toLegal h₁ hab hr.strong hx)
    (row_estimate h.toLegal h₂ hac hr.strong hx)
    (plain_estimate h.toLegal hab hac hbc hr.strong hy)
  have hle : c ≤ Real.exp (level p:ℝ) := Real.exp_le_exp.mpr hr.growth
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_right hle (by positivity)))
  apply le_of_eq
  refine integrate_three h.toLegal hab hac hbc _ (fun x y z =>
    pulse2 (ν i) (arms K F E T i A x)
      (pairMix K F E T i A B x y) (pairMix K F E T i A C x z)
        (level p) m) ?_
  intro t x y z hx hy hz
  have hA : arms K F E T i A t = arms K F E T i A x :=
    funext (dep_arm h.capK h.capF hx)
  have hB : arms K F E T i B t = arms K F E T i B y :=
    funext (dep_arm h.capK h.capF hy)
  have hC : arms K F E T i C t = arms K F E T i C z :=
    funext (dep_arm h.capK h.capF hz)
  have hAB : bridge F T i A B t = mix F T i A B x y := funext (dep_mix h.capF hx hy)
  have hAC : bridge F T i A C t = mix F T i A C x z := funext (dep_mix h.capF hx hz)
  rw [hA,hB,hC,hAB,hAC]
  rfl

theorem weighted_three (hr : Ready p)
    (h : Valid (budget p) ν K F (insert i S) E T)
    (hs : (insert i S).card ≤ scN p 4)
    (hi : i ∉ S) (he : A ∪ B ∪ C = S)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ ⌈1/tiny p⌉₊) :
    (Prob.pi ν).avg (fun x => graph K E S x *
      pulse3 (ν i) (arms K F E T i A x) (arms K F E T i B x) (arms K F E T i C x)
        (bridge F T i A B x) (bridge F T i B C x) (bridge F T i A C x)
        (level p) m) ≤ Real.exp (level p:ℝ) * (1/(m:ℝ))^(level p) := by
  subst S
  have h₁ : i ∉ A∪B := fun hi' => hi (mem_union_left _ hi')
  have h₂ : i ∉ A∪C := by
    simp only [mem_union] at hi ⊢
    tauto
  have h₃ : i ∉ B∪C := by
    simp only [mem_union] at hi ⊢
    tauto
  have hx := count_size hr h.toLegal hs (show 3 ≤ 3 by decide) hm hm'
  let c := Real.exp (3 * (budget p).δ * (limit p:ℝ) + tiny p)
  have h0 : 0 ≤ c := (Real.exp_pos _).le
  have ht := tri3_bound (ν i) (Prob.pi ν) (vertex ν K E A) (vertex ν K E B) (vertex ν K E C)
    (cord K E A B) (cord K E B C) (cord K E A C)
    (arms K F E T i A) (arms K F E T i B) (arms K F E T i C)
    (mix F T i A B) (mix F T i B C) (mix F T i A C)
    (level p) m hm c h0 (vertex_nn h.capK _ _) (vertex_nn h.capK _ _)
    (vertex_nn h.capK _ _) (arms_nn h.capK h.capF _ _) (arms_nn h.capK h.capF _ _)
    (arms_nn h.capK h.capF _ _) (out_estimate h.toLegal h₁ hab hr.strong hx)
    (out_estimate h.toLegal h₃ hbc hr.strong hx) (out_estimate h.toLegal h₂ hac hr.strong hx)
  have hle : c ≤ Real.exp (level p:ℝ) := Real.exp_le_exp.mpr hr.growth
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_right hle (by positivity)))
  apply le_of_eq
  refine integrate_three h.toLegal hab hac hbc _ (fun x y z =>
    pulse3 (ν i) (arms K F E T i A x) (arms K F E T i B y) (arms K F E T i C z)
      (mix F T i A B x y) (mix F T i B C y z) (mix F T i A C x z)
        (level p) m) ?_
  intro t x y z hx hy hz
  have hA : arms K F E T i A t = arms K F E T i A x :=
    funext (dep_arm h.capK h.capF hx)
  have hB : arms K F E T i B t = arms K F E T i B y :=
    funext (dep_arm h.capK h.capF hy)
  have hC : arms K F E T i C t = arms K F E T i C z :=
    funext (dep_arm h.capK h.capF hz)
  have hAB : bridge F T i A B t = mix F T i A B x y := funext (dep_mix h.capF hx hy)
  have hBC : bridge F T i B C t = mix F T i B C y z := funext (dep_mix h.capF hy hz)
  have hAC : bridge F T i A C t = mix F T i A C x z := funext (dep_mix h.capF hx hz)
  rw [hA,hB,hC,hAB,hBC,hAC]
end R3.Count

end

/-! The moment comparison in Hexagon 2612.02598v2, section 2.3.
The estimate for graph weights pays the extra cost for all leaf triples. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)}
  {i : I} {A B C S : Finset I} {p : ℕ}

private lemma triple_paid (hr : Ready p) (h : Valid (budget p) ν K F (insert i S) E T)
    (hs : (insert i S).card ≤ scN p 4) (x : I → V) :
    mulF F (inside T S) x ≤ Real.exp (level p) := by
  have hc : (inside T S).card ≤ (insert i S).card^3 := by
    calc
      _ ≤ T.card := card_le_card fun f hf => (mem_inside.mp hf).1
      _ ≤ (triples (insert i S)).card := card_le_card h.faces
      _ ≤ _ := by rw [triples,card_powersetCard]; exact Nat.choose_le_pow _ _
  have hk : ((inside T S).card:ℝ) ≤ ((insert i S).card:ℝ)^3 := by exact_mod_cast hc
  calc
    _ ≤ ∏ _f ∈ inside T S, Real.exp (budget p).D :=
      prod_le_prod₀ (fun _ hf => ((h.capF _ (mem_inside.mp hf).1).2 x).1)
        (fun _ hf => ((h.capF _ (mem_inside.mp hf).1).2 x).2)
    _ ≤ _ := by
      rw [prod_const,← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hk hr.strong.dnn).trans
        (hr.triple _ hs))

private lemma pay_leaf (hr : Ready p) (h : Valid (budget p) ν K F (insert i S) E T)
    (hs : (insert i S).card ≤ scN p 4) (m : ℕ) {φ : (I → V) → ℝ}
    (hφ : ∀ x, 0 ≤ φ x)
    (hb : (Prob.pi ν).avg (fun x => graph K E S x * φ x) ≤
      Real.exp (level p:ℝ) * (1/(m:ℝ))^(level p)) :
    (∑ x, leaf ν K F E T S x * φ x) ≤
      Real.exp (2*(level p:ℝ)) * (1/(m:ℝ))^(level p) := by
  calc
    _ ≤ Real.exp (level p) * (Prob.pi ν).avg (fun x => graph K E S x * φ x) := by
      rw [Prob.avg,mul_sum]
      apply sum_le_sum
      intro x _
      change (Prob.pi ν).w x * (graph K E S x * mulF F (inside T S) x) * φ x ≤ _
      have hn : 0 ≤ graph K E S x :=
        prod_nonneg fun _ he => ((h.capK _ (mem_inside.mp he).1).2 x).1
      calc
        _ = mulF F (inside T S) x * ((Prob.pi ν).w x * (graph K E S x * φ x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (triple_paid hr h hs x)
          (mul_nonneg ((Prob.pi ν).nn x) (mul_nonneg hn (hφ x)))
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_
      rw [← mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)

private lemma moment_via_graph {q : ℕ}
    (hr : Ready p) (h : Valid (budget p) ν K F (insert i S) E T)
    (hs : (insert i S).card ≤ scN p 4) (u : (I → V) → V → ℝ)
    (v : Fin q → (I → V) → V → ℝ) (φ : ℕ → (I → V) → ℝ)
    (hφ : ∀ m x, φ m x = (centered (ν i) u v x / 2^q)^(level p) *
      ∏ j, smoothed (ν i) u v j x ^ (level p*(m-1)))
    (hb : ∀ m : ℕ, 1 ≤ m → m ≤ ⌈1/tiny p⌉₊ →
      (Prob.pi ν).avg (fun x => graph K E S x * φ m x) ≤
        Real.exp (level p:ℝ) * (1/(m:ℝ))^(level p)) :
    Moment (ν i) (leaf ν K F E T S) u v (level p) (tiny p) := by
  intro m hm hm'
  simp_rw [← hφ m]
  refine pay_leaf hr h hs m ?_ (hb m hm hm')
  intro x
  rw [hφ]
  exact mul_nonneg (hr.even.pow_nonneg _) (prod_nonneg fun _ _ =>
    (hr.even.mul_right _).pow_nonneg _)

variable [Nonempty V]

theorem moment_two (hr : Ready p)
    (h : Valid (budget p) ν K F (insert i S) E T)
    (hs : (insert i S).card ≤ scN p 4)
    (hi : i ∉ S) (he : A ∪ B ∪ C = S)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    Moment (ν i) (leaf ν K F E T S) (arms K F E T i A)
      (two K F E T i A B C) (level p) (tiny p) := by
  let φ (m : ℕ) (x : I → V) := pulse2 (ν i) (arms K F E T i A x)
    (fun w => arms K F E T i B x w * bridge F T i A B x w)
    (fun w => arms K F E T i C x w * bridge F T i A C x w) (level p) m
  refine moment_via_graph hr h hs _ _ φ ?_ (weighted_two hr h hs hi he hab hac hbc)
  intro m x
  simp only [φ,pulse2,centered,smoothed,Fin.prod_univ_two]
  rfl

theorem moment_three (hr : Ready p)
    (h : Valid (budget p) ν K F (insert i S) E T)
    (hs : (insert i S).card ≤ scN p 4)
    (hi : i ∉ S) (he : A ∪ B ∪ C = S)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    Moment (ν i) (leaf ν K F E T S) (core K F E T i A B C)
      (three F T i A B C) (level p) (tiny p) := by
  let φ (m : ℕ) (x : I → V) := pulse3 (ν i) (arms K F E T i A x)
    (arms K F E T i B x) (arms K F E T i C x)
    (bridge F T i A B x) (bridge F T i B C x) (bridge F T i A C x) (level p) m
  refine moment_via_graph hr h hs _ _ φ ?_ (weighted_three hr h hs hi he hab hac hbc)
  intro m x
  simp only [φ,pulse3,centered,smoothed,Fin.prod_univ_three,core,mul_assoc]
  rfl
end R3.Count

end

/-! The two levels of the induction on the number of leaves in
Hexagon 2612.02598v2, section 2.3. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
  {ν : I → Prob V} {K F : Fac I V} {E T : Finset (Finset I)}
  {i : I} {A B C S : Finset I} {p : ℕ}

section
omit [Nonempty V]

private lemma star_error_sum (ν : I → Prob V) (K F : Fac I V) (E T : Finset (Finset I))
    (i : I) (S : Finset I) :
    err ν K F E T i S = ∑ x, leaf ν K F E T S x * clipped (star ν K F E T i S x) := by
  simp only [err,leaf,Prob.avg,mul_assoc]

private lemma leaf_nn (h : Valid (budget p) ν K F (insert i S) E T) (x : I → V) :
    0 ≤ leaf ν K F E T S x := by
  apply mul_nonneg ((Prob.pi ν).nn x)
  exact mul_nonneg (prod_nonneg fun e he => ((h.capK e (mem_inside.mp he).1).2 x).1)
    (prod_nonneg fun e he => ((h.capF e (mem_inside.mp he).1).2 x).1)

private lemma two_whole (hi : i ∉ S) (he : A ∪ B ∪ C = S)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (h : Valid (budget p) ν K F (insert i S) E T) (hn : crossing i T B C = ∅) :
    fragment (ν i) (arms K F E T i A) (two K F E T i A B C) univ = star ν K F E T i S := by
  funext x
  unfold fragment star
  congr 1
  funext w
  have hw : bridge F T i B C x w = 1 := by simp [bridge,hn,mulF]
  rw [arms_three K F h.scope hi he hab hac hbc, hw,Fin.prod_univ_two]
  simp [two,core]
  ring

private lemma two_child (hi : i ∉ S) (he : A ∪ B ∪ C = S)
    (hab : Disjoint A B) (hac : Disjoint A C)
    (h : Valid (budget p) ν K F (insert i S) E T)
    (J : Finset (Fin 2)) (hJ : J ≠ univ) :
    ∃ D, (D = A ∨ D = A ∪ B ∨ D = A ∪ C) ∧
      fragment (ν i) (arms K F E T i A) (two K F E T i A B C) J = star ν K F E T i D := by
  rw [← he] at hi
  simp only [mem_union,not_or] at hi
  have hj : J.card < 2 := by
    have hs : J ⊂ univ := ⟨subset_univ _, fun hz => hJ (Finset.Subset.antisymm (subset_univ _) hz)⟩
    simpa using card_lt_card hs
  rcases J.eq_empty_or_nonempty with h₀|hm
  · exact ⟨A,Or.inl rfl, by funext x; simp [h₀,fragment,star]⟩
  have hpos := hm.card_pos
  obtain ⟨l,rfl⟩ := card_eq_one.mp (show J.card=1 by omega)
  fin_cases l
  · refine ⟨A ∪ B, Or.inr (Or.inl rfl), ?_⟩
    have hs : i ∉ A ∪ B := by simp [hi.1.1,hi.1.2]
    funext x
    unfold fragment star
    congr 1
    funext w
    rw [arms_split K F h.scope hs hab,prod_singleton]
    simp [two,mul_assoc]
  · refine ⟨A ∪ C, Or.inr (Or.inr rfl), ?_⟩
    have hs : i ∉ A ∪ C := by simp [hi.1.1,hi.2]
    funext x
    unfold fragment star
    congr 1
    funext w
    rw [arms_split K F h.scope hs hac,prod_singleton]
    simp [two,mul_assoc]

end

private theorem two_reduce (hr : Ready p) (hi : i ∉ S) (hS : (insert i S).card ≤ scN p 4)
    (h : Valid (budget p) ν K F (insert i S) E T)
    (he : A ∪ B ∪ C = S) (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hn : crossing i T B C = ∅) {y : ℝ} (hy : tiny p ≤ y)
    (hl : ∀ D, D = A ∨ D = A ∪ B ∨ D = A ∪ C → err ν K F E T i D ≤ y) :
    err ν K F E T i S ≤ 10^10*y := by
  have ht : ∑ x, leaf ν K F E T S x ≤ 2 := mass_two_full hr hi hS h
  have hm := moment_two hr h hS hi he hab hac hbc
  rw [star_error_sum, ← two_whole hi he hab hac hbc h hn]
  refine (moment_step hr (Or.inl rfl) (leaf_nn h) ht
    (show tiny p ≤ 3*y by linarith [hr.pos]) hm ?_).trans (by linarith [hr.pos])
  intro J hJ
  obtain ⟨D,hD,heq⟩ := two_child hi he hab hac h J hJ
  rw [heq]
  have hs : D ⊆ S := by
    rw [← he]
    rcases hD with hD|hD|hD <;> rw [hD] <;> grind
  have hu := err_project hr hi hS h hs
  have hh := hl D hD
  refine le_trans ?_ (hu.trans (by linarith))
  simp only [Prob.avg,leaf,mul_assoc,le_refl]

section
omit [Nonempty V]

private lemma whole_three (hi : i ∉ S) (h : Valid (budget p) ν K F (insert i S) E T)
    (hh : SplitThree S A B C) :
    fragment (ν i) (core K F E T i A B C) (three F T i A B C) univ = star ν K F E T i S := by
  obtain ⟨he,hab,hac,hbc,_⟩ := hh
  funext x
  unfold fragment star
  congr 1
  funext w
  rw [arms_three K F h.scope hi he hab hac hbc,Fin.prod_univ_three]
  simp [three,mul_assoc]

private lemma proper_three (hi : i ∉ S) (h : Valid (budget p) ν K F (insert i S) E T)
    (hh : SplitThree S A B C) (J : Finset (Fin 3)) (hJ : J ≠ univ) :
    ∃ a b c : Bool, (a = false ∨ b = false ∨ c = false) ∧
      fragment (ν i) (core K F E T i A B C) (three F T i A B C) J =
        star ν K F E (subFaces i T A B C a b c) i S := by
  obtain ⟨he,hab,hac,hbc,_⟩ := hh
  refine ⟨decide (0 ∈ J),decide (1 ∈ J),decide (2 ∈ J),?_,?_⟩
  · by_contra! hn
    apply hJ
    have h₀ : 0 ∈ J := by simpa using hn.1
    have h₁ : 1 ∈ J := by simpa using hn.2.1
    have h₂ : 2 ∈ J := by simpa using hn.2.2
    ext j
    fin_cases j <;> simp [h₀,h₁,h₂]
  · funext x
    unfold fragment star
    congr 1
    funext w
    rw [arms_omit K F h.scope hi he hab hac hbc,
      ← Finset.prod_ite_mem_eq J (fun j => three F T i A B C j x w),Fin.prod_univ_three]
    simp [three,mul_assoc]

end

private def smaller (p : ℕ) (ν : I → Prob V) (K F : Fac I V) (i : I)
    (t : ℕ) (y : ℝ) := ∀ S E T, i ∉ S → (insert i S).card ≤ scN p 4 →
      Valid (budget p) ν K F (insert i S) E T → 5*S.card ≤ 4*t → S.card < t →
        err ν K F E T i S ≤ y

private lemma reduce_missing (hr : Ready p) (hi : i ∉ S) (hS : (insert i S).card ≤ scN p 4)
    (h : Valid (budget p) ν K F (insert i S) E T)
    (hh : SplitThree S A B C) (hn : crossing i T B C = ∅)
    (hs : 3 ≤ S.card) {y : ℝ} (hy : tiny p ≤ y) (hl : smaller p ν K F i S.card y) :
    err ν K F E T i S ≤ 10^10*y := by
  obtain ⟨he,hab,hac,hbc,hu,hv,_⟩ := hh
  apply two_reduce hr hi hS h he hab hac hbc hn hy
  intro D hD
  have hd : D ⊆ S := by
    rw [← he]
    rcases hD with hD|hD|hD <;> rw [hD] <;> grind
  have hsize : 5*D.card ≤ 4*S.card := by
    rcases hD with rfl|rfl|rfl
    · exact (Nat.mul_le_mul_left _ (card_le_card subset_union_left)).trans hu
    · exact hu
    · exact hv
  have hsub := Finset.insert_subset_insert i hd
  rw [← inside_err]
  exact hl _ _ _ (fun him => hi (hd him)) ((card_le_card hsub).trans hS)
    (h.restrict hsub) hsize (by omega)

private lemma three_reduce (hr : Ready p) (hi : i ∉ S) (hS : (insert i S).card ≤ scN p 4)
    (h : Valid (budget p) ν K F (insert i S) E T)
    (hh : SplitThree S A B C) (hs : 3 ≤ S.card)
    {y : ℝ} (hy : tiny p ≤ y) (hl : smaller p ν K F i S.card y) :
    err ν K F E T i S ≤ 10^9*(10^10*y) := by
  have ht : ∑ x, leaf ν K F E T S x ≤ 2 := mass_two_full hr hi hS h
  have hm := moment_three hr h hS hi hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1
  rw [star_error_sum, ← whole_three hi h hh]
  refine moment_step hr (Or.inr rfl) (leaf_nn h) ht (by linarith [hr.pos]) hm ?_
  intro J hJ
  obtain ⟨a,b,c,hmiss,heq⟩ := proper_three hi h hh J hJ
  rw [heq]
  have h' := h.omit i A B C a b c
  have hv : leaf ν K F E (subFaces i T A B C a b c) S = leaf ν K F E T S := by
    funext x
    rw [leaf,leaf,omit_view _ _ _ _ hi]
  rw [← hv, ← star_error_sum]
  obtain ⟨ha,hb,hc⟩ := omit_pair i T A B C a b c
  rcases hmiss with hz|hz|hz
  · exact reduce_missing hr hi hS h' hh.rot.rot (ha hz) hs hy hl
  · exact reduce_missing hr hi hS h' hh (hb hz) hs hy hl
  · exact reduce_missing hr hi hS h' hh.swap (hc hz) hs hy hl

private lemma base_reduce (hr : Ready p) (hi : i ∉ S) (hS : (insert i S).card ≤ scN p 4)
    (h : Valid (budget p) ν K F (insert i S) E T) (hs : S.card ≤ 2) :
    err ν K F E T i S ≤ 10^22 * tiny p := by
  by_cases he : S.card ≤ 1 ∨ (S.card = 2 ∧ insert i S ∈ T)
  · exact (err_small hr hi hS h he).trans (by linarith [hr.pos])
  have ht : S.card = 2 := by omega
  have hn : insert i S ∉ T := fun hz => he (Or.inr ⟨ht,hz⟩)
  obtain ⟨u,v,huv,huv'⟩ := card_eq_two.mp ht
  have hpart : (∅ : Finset I) ∪ {u} ∪ {v} = S := by simp [huv']
  have hmiss : crossing i T {u} {v} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro f hf
    have hm := (mem_crossing.mp hf).1
    have heq : f = insert i S := by
      apply eq_of_subset_of_card_le (mem_powersetCard.mp (h.faces hm)).1
      rw [card_insert_of_notMem hi,ht,(h.scope.2 _ hm).1]
    exact hn (heq ▸ hm)
  refine (two_reduce hr hi hS h hpart (by simp) (by simp) (by simp [huv]) hmiss
    (show tiny p ≤ 2 * tiny p by linarith [hr.pos]) ?_).trans (by linarith [hr.pos])
  intro D hD
  have hds : D ⊆ S := by
    rw [← hpart]
    rcases hD with hD|hD|hD <;> rw [hD] <;> grind
  have hd₁ : D.card ≤ 1 := by rcases hD with hD|hD|hD <;> simp [hD]
  have hsub := insert_subset_insert i hds
  rw [← inside_err]
  exact err_small hr (fun him => hi (hds him)) ((card_le_card hsub).trans hS)
    (h.restrict hsub) (Or.inl hd₁)

theorem star_err (hr : Ready p) (hi : i ∉ S) (hS : (insert i S).card ≤ scN p 4)
    (h : Valid (budget p) ν K F (insert i S) E T) :
    err ν K F E T i S ≤ tiny p * (10*max (1:ℝ) S.card)^300 := by
  let W : ℕ → ℝ → Prop := fun n x => ∃ D : Finset I, ∃ U R : Finset (Finset I),
    i ∉ D ∧ (insert i D).card ≤ scN p 4 ∧
    Valid (budget p) ν K F (insert i D) U R ∧ D.card = n ∧ err ν K F U R i D = x
  refine shrink_bound hr.pos.le W ?_ ⟨S,E,T,hi,hS,h,rfl,rfl⟩
  rintro t x _ ⟨D,U,R,hi',hD,h',rfl,rfl⟩
  by_cases hh : err ν K F U R i D ≤ 10^22 * tiny p
  · exact Or.inl hh
  have ht : 3 ≤ D.card := by
    by_contra! hsmall
    exact hh (base_reduce hr hi' hD h' (by omega))
  refine Or.inr ⟨ht,?_⟩
  by_contra hno
  let y := err ν K F U R i D / 10^22
  have hy : tiny p ≤ y := by unfold y; linarith
  have hl : smaller p ν K F i D.card y := by
    intro A E' T' hia ha hv hs hlt
    by_contra! hy'
    refine hno ⟨A.card,err ν K F E' T' i A,hs,hlt,⟨A,E',T',hia,ha,hv,rfl,rfl⟩,?_⟩
    have hu := hy'.trans_le (le_max_right (tiny p) _)
    unfold y at hu
    linarith
  obtain ⟨A,B,C,hsp⟩ := split_three D ht
  have hu := three_reduce hr hi' hD h' hsp ht hy hl
  unfold y at hu
  linarith [hr.pos]


end R3.Count

end

/- One-sided product estimate at the scales required by the splitting
argument. The organization follows Alweiss, Hexagon 2612.02598v2, §2.
The sign gain uses independent choices in equal-sized blocks. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

def ProductEstimate (p : ℕ) : Prop :=
  ∀ {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (ν : I → Prob V) (K F : Fac I V) (S : Finset I) (E T : Finset (Finset I)),
    (S.card : ℝ) ≤ sc p 4 → E ⊆ pairs S → T ⊆ triples S → SimpleScopes E T →
    BoundedFac K E (sc p 400) → BoundedFac F T (sc p 9) →
    (∀ e ∈ E, KU ν K e (1+(sc p 40)⁻¹) (sc p 500)) →
    (∀ f ∈ T, FU ν K F f (1+(sc p 40)⁻¹) (sc p 60) (sc p 500)) →
    (∀ e ∈ E, 1-(sc p 40)⁻¹ ≤ (Prob.pi ν).avg (K e)) →
    (∀ f ∈ T, 1-(sc p 40)⁻¹ ≤ (Prob.pi ν).avg (fun x => kg K f x * F f x)) →
    |(Prob.pi ν).avg (fun x => mulF K E x * mulF F T x) - 1| ≤ (sc p 20)⁻¹

theorem product_estimate : ∀ᶠ p : ℕ in atTop, ProductEstimate p := by
  filter_upwards [Count.ready] with p hp
  intro I V _ _ _ _ ν K F S E T hs he ht hu hk hf hku hfu hke hfe
  have hs' : S.card ≤ scN p 4 := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact hs
  have h : Count.Valid (Count.budget p) ν K F S E T :=
    ⟨⟨hu,he,ht,hk,hf,hku,hfu⟩,hke,hfe⟩
  exact Count.count_elim hp
    (fun {_ _ _ _} hi hs'' hc => Count.star_err hp hi hs'' hc) hs' h

end R3

end
