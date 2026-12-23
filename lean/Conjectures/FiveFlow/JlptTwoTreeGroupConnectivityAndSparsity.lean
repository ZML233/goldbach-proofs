import Mathlib
import Conjectures.FiveFlow.NashWilliamsTutteAndJaegerFourEcElimination

open Finset TwoTrees19
namespace ParallelForest
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V)

theorem nowhere [Nonempty V] {S T : Finset E} (d : Disjoint S T)
    (s : Tree t h S) (u : Tree t h T) (A : Type) [Fintype A] [AddCommGroup A]
    (large : 4 ≤ Fintype.card A) : GroupFlow t h A := by
  classical
  haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,ha⟩ := exists_ne (0 : A)
  have ex : ∃ b : A, b ∉ ({0,a,-a} : Finset A) := by
    by_contra! hh
    have g : (univ : Finset A) ⊆ {0,a,-a} := fun b _ => hh b
    have hl := card_le_card g
    have h1 := card_insert_le (0 : A) {a,-a}
    have h2 := card_insert_le a {-a}
    rw [card_univ] at hl
    rw [card_singleton] at h2
    omega
  obtain ⟨b,hb⟩ := ex
  simp only [mem_insert, mem_singleton, not_or] at hb
  intro β hz
  obtain ⟨f,hf,H⟩ := prescribe t h s b β hz
  let z : E → K := fun e => if f e = 0 then 1 else 0
  obtain ⟨g,hg,Hg⟩ := prescribe t h u (0 : K) (fun v => -bd t h z v)
    (by rw [sum_neg_distrib, total, neg_zero])
  obtain ⟨r,hr,hrz,Hr⟩ := orient t h (fun e => z e + g e)
    (by intro v; rw [bd_add,Hg,add_neg_cancel])
  refine ⟨fun e => f e + r e • a, ?_, ?_⟩
  · intro e
    change f e + r e • a ≠ 0
    have hh := abs_le.mp (hr e)
    have he : r e = 0 ∨ r e = 1 ∨ r e = -1 := by omega
    by_cases x : e ∈ T
    · rw [hf _ (fun y => disjoint_left.mp d y x)]
      rcases he with ha'|ha'|ha' <;> simp [ha',hb.1,add_eq_zero_iff_eq_neg,hb.2.2,sub_eq_add_neg,hb.2.1]
    · have hx := hrz e
      rw [hg e x,add_zero] at hx
      by_cases q : f e = 0
      · simp only [z,if_pos q] at hx
        rcases he with h'|h'|h' <;> simp [h',q,ha] at hx ⊢
      · simp only [z,if_neg q] at hx
        have : r e = 0 := he.resolve_right (by rintro (e1|e1) <;> simp [e1] at hx)
        simpa [this] using q
  · intro v
    rw [bd_add,H,add_eq_left]
    have he : bd t h (fun e => r e • a) v = (bd t h r v) • a := by
      simp only [bd, sum_smul, sub_smul, ite_smul, zero_smul]
    rw [he,Hr,zero_smul]
end ParallelForest

open Finset TwoTrees19
namespace ParallelForest
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V)
def split (t h : E → V) [Fintype E] := ∀ (p : ℕ) (π : V → Fin p), 2 ≤ p → Function.Surjective π →
      2 * (p - 1) ≤ ((univ : Finset E).filter (fun e : E => π (t e) ≠ π (h e))).card

theorem bound (hp : split t h) {I : Type} [DecidableEq I] (b : V → I)
    (R : Finset E) (closed : ∀ e ∈ R, b (t e) = b (h e)) :
    2 * ((univ.image b).card - 1) ≤ (univ \ R).card := by
  let F := Fintype.equivFin ↥(Set.range b)
  let π := F ∘ Set.rangeFactorization b
  have hc : Fintype.card ↥(Set.range b) = (univ.image b).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by simp [Set.mem_range]))
  rw [←hc]
  by_cases H : 2 ≤ Fintype.card ↥(Set.range b)
  · refine (hp _ π H (F.surjective.comp Set.rangeFactorization_surjective)).trans
      (card_le_card ?_)
    intro e he
    refine mem_sdiff.mpr ⟨mem_univ e, fun hR => (mem_filter.mp he).2 ?_⟩
    exact congrArg F (Subtype.ext (closed e hR))
  · omega

theorem cross {p : ℕ} (π : V → Fin p) (hs : Function.Surjective π)
    {S : Finset E} (s : Tree t h S) :
    p-1 ≤ (S.filter (fun e => π (t e) ≠ π (h e))).card := by
  let c := S.filter (fun e => π (t e) ≠ π (h e))
  have hx := lower (π ∘ t) (π ∘ h) (S := c) (fun _ => ()) (by
    intro f hf u v _
    obtain ⟨a,rfl⟩ := hs u
    obtain ⟨b,rfl⟩ := hs v
    have e := s.2 a b
    induction e with
    | refl => rfl
    | @tail x y _ e ih =>
      refine ih.trans ?_
      obtain ⟨i,hi,hxy⟩ := e
      have eq : f (π (t i)) = f (π (h i)) := by
        by_cases q : π (t i) = π (h i)
        · rw [q]
        exact sub_eq_zero.mp (hf i (mem_filter.mpr ⟨hi,q⟩))
      rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact eq
      · exact eq.symm)
  rw [Fintype.card_fin] at hx
  have hs' : (univ.image (fun _ : Fin p => ())).card ≤ 1 :=
    card_le_one.mpr (by intros; rfl)
  change p-1 ≤ c.card
  omega

theorem nec {S T : Finset E} (d : Disjoint S T)
    (s : Tree t h S) (u : Tree t h T) : split t h := by
  intro p π _ hs
  let f := fun e => π (t e) ≠ π (h e)
  calc
    _ ≤ (S.filter f).card + (T.filter f).card := by
      rw [two_mul]
      exact Nat.add_le_add (cross t h π hs s) (cross t h π hs u)
    _ = ((S ∪ T).filter f).card := by rw [filter_union,card_union_of_disjoint
        (d.mono (filter_subset _ _) (filter_subset _ _))]
    _ ≤ _ := card_le_card (filter_subset_filter _ (subset_univ _))
end ParallelForest

open Finset TwoTrees19
namespace ParallelForest
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V)
theorem suf [Nonempty V] (hp : split t h) :
    ∃ S T, Disjoint S T ∧ Tree t h S ∧ Tree t h T := by
  classical
  have hn : (univ.filter (Good t h)).Nonempty := by
    refine ⟨(∅,∅),mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simp [Good,Free]
  obtain ⟨P,hm,he⟩ := exists_max_image _ size hn
  have best : Best t h P :=
    ⟨(mem_filter.mp hm).2, fun Q hQ => he Q (mem_filter.mpr ⟨mem_univ _,hQ⟩)⟩
  let R := region t h P
  let b : V → ({p : V → K // ZeroOn t h R p} → K) := fun v f => f.val v
  have small := bound t h hp b R (by
    intro e he
    exact funext (fun f => sub_eq_zero.mp (f.property e he)))
  have big₁ : Fintype.card V ≤ (P.1 ∩ R).card + (univ.image b).card := by
    refine lower t h b ?_
    intro p hP v w eq
    have hz := (spread t h best p (fun _ => 0) hP (by intro e _;simp [grad])).1
    exact congrFun eq ⟨p,hz⟩
  have big₂ : Fintype.card V ≤ (P.2 ∩ R).card + (univ.image b).card := by
    refine lower t h b ?_
    intro p hP v w eq
    have hz := (spread t h best (fun _ => 0) p (by intro e _;simp [grad]) hP).2
    exact congrFun eq ⟨p,hz⟩
  have outside : univ \ R ⊆ (P.1 \ R) ∪ (P.2 \ R) := by
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    by_contra hf
    apply hn
    refine (regmem t h P i).mpr ⟨P,.refl,?_⟩
    exact ⟨fun x => hf (mem_union_left _ (mem_sdiff.mpr ⟨x,hn⟩)),
      fun x => hf (mem_union_right _ (mem_sdiff.mpr ⟨x,hn⟩))⟩
  have hcard := (card_le_card outside).trans (card_union_le _ _)
  have c1 := card_sdiff_add_card_inter P.1 R
  have c2 := card_sdiff_add_card_inter P.2 R
  have d1 := upper t h best.1.2.1
  have d2 := upper t h best.1.2.2
  have conn (S : Finset E) (s : Free t h S) (card : S.card + 1 = Fintype.card V) :
      Tree t h S := by
    refine ⟨card, reach t h ?_⟩
    intro f hf v w
    by_contra e
    have id : ∀ i, f (t i) = f (h i) := by
      intro i
      by_contra e'
      have step := upper t h (augment t h s hf (sub_ne_zero.mpr e'))
      have hn : i ∉ S := fun hS => e' (sub_eq_zero.mp (hf i hS))
      rw [card_insert_of_notMem hn] at step
      omega
    have u := bound t h hp f univ (fun i _ => id i)
    have sub : {f v,f w} ⊆ univ.image f := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl <;> exact mem_image_of_mem _ (mem_univ _)
    have l := card_le_card sub
    rw [card_pair e] at l
    have z : (univ \ (univ : Finset E)).card = 0 := by simp
    rw [z] at u
    omega
  exact ⟨_,_,best.1.1,conn _ best.1.2.1 (by omega),conn _ best.1.2.2 (by omega)⟩
end ParallelForest

open Finset TwoTrees19
namespace ParallelForest
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t h : E → V)
def inside (S : Finset V) := univ.filter (fun e => t e ∈ S ∧ h e ∈ S)

theorem dense (nl : ∀ e, t e ≠ h e) (S : Finset V) (hs : 2 ≤ S.card)
    (hd : 2*S.card ≤ (inside t h S).card + 2)
    (minim : ∀ U : Finset V, 2 ≤ U.card → U.card < S.card →
      (inside t h U).card + 2 ≤ 2*U.card) :
    split (fun e : ↥(inside t h S) => (⟨t e.val,(mem_filter.mp e.property).2.1⟩ : ↥S))
      (fun e : ↥(inside t h S) => (⟨h e.val,(mem_filter.mp e.property).2.2⟩ : ↥S)) := by
  classical
  let D := inside t h S
  let l : ↥D → ↥S := fun e => ⟨t e.val,(mem_filter.mp e.property).2.1⟩
  let r : ↥D → ↥S := fun e => ⟨h e.val,(mem_filter.mp e.property).2.2⟩
  intro p π hp onto
  let blocks (i : Fin p) := univ.filter (fun x : ↥S => π x = i)
  let R := univ.filter (fun e : ↥D => π (l e) = π (r e))
  have m (i : Fin p) : (R.filter (fun e => π (l e) = i)).card + 2 ≤ 2*(blocks i).card := by
    let U := (blocks i).image (fun x => x.val)
    have c : U.card = (blocks i).card := card_image_of_injective _ Subtype.val_injective
    have lt : U.card < S.card := by
      rw [c, ← Fintype.card_coe S, ← card_univ]
      haveI : Nontrivial (Fin p) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
      obtain ⟨j,hj⟩ := exists_ne i
      obtain ⟨v,hv⟩ := onto j
      exact card_lt_card ((ssubset_iff_of_subset (subset_univ _)).mpr
        ⟨v,mem_univ _, by simp [blocks,hv,hj]⟩)
    have pos : 1 ≤ U.card := by
      obtain ⟨v,hv⟩ := onto i
      rw [c]
      exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
    have cp : (inside t h U).card + 2 ≤ 2*U.card := by
      by_cases two : 2 ≤ U.card
      · exact minim U two lt
      have hh : inside t h U = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        obtain ⟨ht,hh⟩ := (mem_filter.mp he).2
        exact nl e (card_le_one.mp (by omega : U.card ≤ 1) _ ht _ hh)
      rw [hh,card_empty]
      omega
    have sub : (R.filter (fun e => π (l e) = i)).image Subtype.val ⊆ inside t h U := by
      intro e he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp he
      obtain ⟨hv,hi⟩ := mem_filter.mp hv
      have heq := (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨l v,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩,
        mem_image.mpr ⟨r v,mem_filter.mpr ⟨mem_univ _,heq.symm.trans hi⟩,rfl⟩⟩
    have z := card_le_card sub
    rw [card_image_of_injective _ Subtype.val_injective] at z
    omega
  have a := sum_le_sum (s := univ) (fun i _ => m i)
  have b : ∑ i, (blocks i).card = S.card := by
    simp [blocks,sum_card_fiberwise_eq_card_filter]
  rw [sum_add_distrib,← mul_sum,b,sum_card_fiberwise_eq_card_filter] at a
  simp at a
  have z := card_filter_add_card_filter_not (s := univ) (fun e : ↥D => π (l e) = π (r e))
  rw [card_univ,Fintype.card_coe] at z
  change R.card + (univ.filter (fun e : ↥D => π (l e) ≠ π (r e))).card = D.card at z
  change 2*(p-1) ≤ (univ.filter (fun e : ↥D => π (l e) ≠ π (r e))).card
  change 2*S.card ≤ D.card+2 at hd
  omega
end ParallelForest

open Finset TwoTrees19 ParallelForest
theorem Conjectures.FiveFlow.JlptTwoTreeGroupConnectivityAndSparsity : (by
  classical
  let BIA (A : Type) [AddCommGroup A] (V E : Type) [Fintype E] [DecidableEq V]
      (t h : E → V) (f : E → A) (x : V) : A :=
    ∑ e : E, ((if t e = x then f e else (0 : A)) - (if h e = x then f e else (0 : A)))
  let GConn (A : Type) [AddCommGroup A] (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
      (t h : E → V) : Prop :=
    ∀ β : V → A, (∑ v : V, β v) = (0 : A) →
      ∃ f : E → A, (∀ e : E, f e ≠ (0 : A)) ∧ ∀ v : V, BIA A V E t h f v = β v
  let Cut (V E : Type) [Fintype E] [DecidableEq V] (t h : E → V) (S : Finset V) : Finset E :=
    (Finset.univ : Finset E).filter (fun e : E => ¬ (t e ∈ S ↔ h e ∈ S))
  let FourEC (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (t h : E → V) : Prop :=
    ∀ S : Finset V, S.Nonempty → (Finset.univ \ S).Nonempty → 4 ≤ (Cut V E t h S).card
  let IsSpanningTree (V E : Type) [Fintype V] (t h : E → V) (T : Finset E) : Prop :=
    T.card + 1 = Fintype.card V ∧
    ∀ u v : V, Relation.ReflTransGen
      (fun x y => ∃ e ∈ T, (t e = x ∧ h e = y) ∨ (h e = x ∧ t e = y)) u v
  let PartCond (V E : Type) [Fintype E] (t h : E → V) : Prop :=
    ∀ (p : ℕ) (π : V → Fin p), 2 ≤ p → Function.Surjective π →
      2 * (p - 1) ≤ ((Finset.univ : Finset E).filter (fun e : E => π (t e) ≠ π (h e))).card
  exact
    (∀ (V E A : Type) [Fintype V] [Fintype E] [Fintype A] [DecidableEq V] [DecidableEq E]
      [Nonempty V] [AddCommGroup A] (t h : E → V),
      4 ≤ Fintype.card A →
      (∃ T₁ T₂ : Finset E, Disjoint T₁ T₂ ∧ IsSpanningTree V E t h T₁ ∧ IsSpanningTree V E t h T₂) →
      GConn A V E t h) ∧
    (∀ (V E A : Type) [Fintype V] [Fintype E] [Fintype A] [DecidableEq V] [DecidableEq E]
      [AddCommGroup A] (t h : E → V),
      4 ≤ Fintype.card A → FourEC V E t h → GConn A V E t h) ∧
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Nonempty V]
      (t h : E → V),
      ((∃ T₁ T₂ : Finset E, Disjoint T₁ T₂ ∧ IsSpanningTree V E t h T₁ ∧ IsSpanningTree V E t h T₂) ↔
        PartCond V E t h)) ∧
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
      (∀ e : E, t e ≠ h e) →
      (¬ ∃ (S : Finset V) (H : Finset E) (hH : ∀ e ∈ H, t e ∈ S ∧ h e ∈ S),
        2 ≤ S.card ∧
        ∃ T₁ T₂ : Finset {e : E // e ∈ H}, Disjoint T₁ T₂ ∧
          IsSpanningTree {v : V // v ∈ S} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) T₁ ∧
          IsSpanningTree {v : V // v ∈ S} {e : E // e ∈ H}
            (fun e => ⟨t e.1, (hH e.1 e.2).1⟩) (fun e => ⟨h e.1, (hH e.1 e.2).2⟩) T₂) →
      (∀ S : Finset V, 2 ≤ S.card →
        ((Finset.univ : Finset E).filter (fun e : E => t e ∈ S ∧ h e ∈ S)).card ≤ 2 * S.card - 3) ∧
      (2 ≤ Fintype.card V → ∃ v : V,
        ((Finset.univ : Finset E).filter (fun e : E => t e = v)).card +
        ((Finset.univ : Finset E).filter (fun e : E => h e = v)).card ≤ 3))) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro V E A _ _ _ _ _ _ _ t h card hh
    obtain ⟨S,T,d,s,u⟩ := hh
    exact nowhere t h d s u A card
  · intro V E A _ _ _ _ _ _ t h card hf
    cases isEmpty_or_nonempty V with
    | inr hn =>
      obtain ⟨S,T,d,s,u⟩ := pack t h hf
      exact nowhere t h d s u A card
    | inl hv =>
      haveI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨a,ha⟩ := exists_ne (0 : A)
      intro β _
      exact ⟨fun _ => a,fun _ => ha,fun v => isEmptyElim v⟩
  · intro V E _ _ _ _ _ t h
    constructor
    · rintro ⟨S,T,d,s,u⟩
      exact nec t h d s u
    · exact suf t h
  · intro V E _ _ _ _ t h nl ban
    have small : ∀ S : Finset V, 2 ≤ S.card →
        (inside t h S).card ≤ 2 * S.card - 3 := by
      intro S hs
      by_contra! hd
      let D := univ.filter (fun U : Finset V => 2 ≤ U.card ∧
        2 * U.card ≤ (inside t h U).card + 2)
      obtain ⟨U,hU,hu⟩ := exists_min_image D card ⟨S,mem_filter.mpr ⟨mem_univ _,hs,by omega⟩⟩
      obtain ⟨hu2,huD⟩ := (mem_filter.mp hU).2
      haveI : Nonempty ↥U := Finset.Nonempty.coe_sort (card_pos.mp (by omega))
      have part := dense t h nl U hu2 huD (by
        intro W hw hl
        by_contra! hbad
        exact hl.not_ge (hu W (mem_filter.mpr ⟨mem_univ _,hw,by omega⟩)))
      exact ban ⟨U,inside t h U,fun _ he => (mem_filter.mp he).2,hu2,suf _ _ part⟩
    refine ⟨small,?_⟩
    intro hv
    by_contra! hall
    have x := small univ (by simpa)
    simp [inside] at x
    have y := sum_le_sum (s := univ) (fun v _ => show 4 ≤
      (univ.filter (fun e => t e = v)).card + (univ.filter (fun e => h e = v)).card from hall v)
    rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter] at y
    simp at y
    omega
