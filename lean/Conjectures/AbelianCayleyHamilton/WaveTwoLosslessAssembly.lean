import Conjectures.AbelianCayleyHamilton.LosslessAssembly
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace Wave
open CayleyAssembly SimpleGraph Finset

private lemma geoPrime {A : Type} [AddCommGroup A] [DecidableEq A] [Fintype A]
    (hp : (Nat.card A).Prime) (ho : Odd (Nat.card A))
    (S : Finset A) (k : ℕ) (hs : OK S k) : HD (addCayley (S : Set A)) k := by
  letI : Fact (Nat.card A).Prime := ⟨hp⟩
  have gen (T : Finset A) (hz : 0 ∉ T) (ht : 0 < T.card) :
      AddSubgroup.closure (T : Set A) = ⊤ := by
    obtain ⟨x,hx⟩ := card_pos.mp ht
    refine (AddSubgroup.eq_bot_or_eq_top_of_prime_card _).resolve_left fun h => ?_
    have hmem : x ∈ AddSubgroup.closure (T : Set A) := AddSubgroup.subset_closure hx
    rw [h, AddSubgroup.mem_bot] at hmem
    exact hz (hmem ▸ hx)
  induction k generalizing S with
  | zero => exact (Nat.not_succ_le_zero 0 hs.1).elim
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      exact single hs
    obtain ⟨_,hz,hsym,hcard,_⟩ := hs
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have xne : x ≠ (0:A) := fun h => hz (h ▸ hx)
    have ne : x ≠ -x := by
      intro h
      have h2 : addOrderOf x ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr
        (by rw [two_nsmul]; exact (congrArg (fun y => y + x) h).trans (neg_add_cancel x))
      rw [addOrderOf_eq_card_of_zmultiples_eq_top (zmultiples_eq_top_of_prime_card rfl xne)] at h2
      have heq : Nat.card A = 2 := le_antisymm (Nat.le_of_dvd (by decide) h2) hp.two_le
      exact Nat.not_even_iff_odd.mpr ho (by rw [heq]; decide)
    let T : Finset A := {x, -x}
    have sub : T ⊆ S := by
      intro y hy
      simp only [T,mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact hx
      · exact hsym x hx
    have ts : ∀ y ∈ T, -y ∈ T := by
      intro y hy
      simp only [T,mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl <;> simp [T]
    have tz : 0 ∉ T := fun h => hz (sub h)
    have tc : T.card = 2 := card_pair ne
    have toK : OK T 1 := ⟨le_rfl,tz,ts,tc,gen T tz (by omega)⟩
    have rz : 0 ∉ S \ T := fun h => hz (mem_sdiff.mp h).1
    have rs : ∀ y ∈ S \ T, -y ∈ S \ T := by
      intro y hy
      obtain ⟨hys,hyt⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨hsym y hys,fun h => hyt (by simpa using ts (-y) h)⟩
    have rc : (S \ T).card = 2*k := by rw [card_sdiff_of_subset sub]; omega
    have roK : OK (S \ T) k := ⟨by omega,rz,rs,rc,gen _ rz (by omega)⟩
    have j := joinGen (S \ T) T k 1 disjoint_sdiff.symm rz tz rs ts (ih _ roK) (single toK)
    rw [sdiff_union_of_subset sub] at j
    exact j

lemma primeCase (p : ℕ) (hp : Nat.Prime p) (ho : Odd p) (S : Finset (Fin 1 → ZMod p))
    (k : ℕ) (hs : OK S k) : HD (addCayley (S : Set (Fin 1 → ZMod p))) k := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hc : Nat.card (Fin 1 → ZMod p) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one]
  exact geoPrime (by rwa [hc]) (by rwa [hc]) S k hs


lemma strong :
    (∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
      OK S 3 →
      (∀ s ∈ S, s + s ∉ AddSubgroup.closure ((S \ {s, -s} : Finset A) : Set A)) →
      (∀ s ∈ S, s + s ≠ 0) ∧
      ∃ a ∈ S, 4 * addOrderOf a ≤ Fintype.card A ∧
        ∀ s ∈ S, s ≠ a → s ≠ -a → s + s ∉ AddSubgroup.zmultiples a) := by
  intro A _ _ _ S h hst
  have hcard : S.card = 6 := h.2.2.2.1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  let H := AddSubgroup.zmultiples a
  let G := fun x : A => AddSubgroup.closure ((S \ {x,-x} : Finset A) : Set A)
  have hle (x : A) (hx : x ≠ a) (hx' : x ≠ -a) : H ≤ G x := by
    apply AddSubgroup.zmultiples_le.mpr
    apply AddSubgroup.subset_closure
    have hn : a ≠ -x := fun he => hx' (by rw [he,neg_neg])
    exact mem_sdiff.mpr ⟨ha,by simp [Ne.symm hx,hn]⟩
  refine ⟨?_,a,ha,?_,?_⟩
  · intro s hs hz
    apply hst s hs
    rw [hz]
    exact (G s).zero_mem
  · let B := S \ {a,-a}
    have hB : 4 ≤ B.card := by
      apply le_trans _ (le_card_sdiff {a,-a} S)
      have h2 : ({a,-a} : Finset A).card ≤ 2 :=
        (card_insert_le _ _).trans (by simp)
      omega
    let f : B × H → A := fun z => z.1.val + z.2.val
    have hinj : Function.Injective f := by
      rintro ⟨⟨x,hx⟩,⟨u,hu⟩⟩ ⟨⟨y,hy⟩,⟨v,hv⟩⟩ hxy
      change x + u = y + v at hxy
      obtain ⟨hxs,hxn⟩ := mem_sdiff.mp hx
      have hx1 : x ≠ a := fun hh => hxn (by simp [hh])
      have hx2 : x ≠ -a := fun hh => hxn (by simp [hh])
      have hsub : x-y ∈ G x := by
        apply hle x hx1 hx2
        rw [show x-y = v-u by rw [← add_sub_cancel_right x u,hxy]; abel]
        exact H.sub_mem hv hu
      have he : x=y := by
        by_contra hne
        apply hst x hxs
        by_cases hn : y = -x
        · simpa only [hn,sub_neg_eq_add] using hsub
        · have hym : y ∈ G x := AddSubgroup.subset_closure
            (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,by simp [Ne.symm hne,hn]⟩)
          have hxm : x ∈ G x := by simpa using (G x).add_mem hsub hym
          exact (G x).add_mem hxm hxm
      subst y
      have huv := add_left_cancel hxy
      subst v
      rfl
    have hc := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_prod,Fintype.card_coe] at hc
    change B.card * Fintype.card (AddSubgroup.zmultiples a) ≤ _ at hc
    rw [Fintype.card_zmultiples] at hc
    exact (Nat.mul_le_mul_right _ hB).trans hc
  · intro x hx hx1 hx2 hmem
    exact hst x hx (hle x hx1 hx2 hmem)


private lemma rankBound (p r : ℕ) (hp : Nat.Prime p) (ho : Odd p)
    (S : Finset (Fin r → ZMod p)) (hz : 0 ∉ S) (hn : ∀ s ∈ S, -s ∈ S)
    (hg : AddSubgroup.closure (S : Set (Fin r → ZMod p)) = ⊤) :
    2 * r ≤ S.card := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let f := Fintype.equivFin (Fin r → ZMod p)
  let T := S.filter (fun s => f s < f (-s))
  have hd : Disjoint T (T.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    have h1 := (mem_filter.mp hx).2
    rw [neg_neg] at h1
    exact (lt_asymm h1) (mem_filter.mp hy).2
  have hu : T ∪ (T.image Neg.neg) ⊆ S := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact hn _ (mem_filter.mp hy).1
  have hcard := Finset.card_le_card hu
  rw [card_union_of_disjoint hd, card_image_of_injective _ neg_injective] at hcard
  let L := Submodule.span (ZMod p) (T : Set (Fin r → ZMod p))
  have hs : AddSubgroup.closure (S : Set (Fin r → ZMod p)) ≤ L.toAddSubgroup := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    have hne : f x ≠ f (-x) := by
      intro e
      have hz' : x = 0 := by
        funext i
        exact (ZMod.add_self_eq_zero_iff_eq_zero ho).mp
          (eq_neg_iff_add_eq_zero.mp (congrFun (f.injective e) i))
      exact hz (hz' ▸ (show x ∈ S from hx))
    change x ∈ L
    rcases lt_or_gt_of_ne hne with h | h
    · exact Submodule.subset_span (show x ∈ T from mem_filter.mpr ⟨hx,h⟩)
    · have hx' : -x ∈ T := mem_filter.mpr ⟨hn x hx, by rw [neg_neg]; exact h⟩
      exact L.neg_mem_iff.mp (Submodule.subset_span hx')
  rw [hg] at hs
  have hL : L = ⊤ := top_unique (fun x _ => hs (show x ∈ (⊤ : AddSubgroup _) from trivial))
  have hf : Module.finrank (ZMod p) L ≤ T.card := finrank_span_finset_le_card T
  rw [hL, finrank_top, Module.finrank_pi, Fintype.card_fin] at hf
  omega

lemma dim :
    (∀ (p r : ℕ), Nat.Prime p → Odd p → ∀ (S : Finset (Fin r → ZMod p)) (k : ℕ),
      OK S k →
      r ≤ k ∧ (k = r → ∀ s ∈ S,
        AddSubgroup.closure ((S \ {s, -s} : Finset (Fin r → ZMod p)) : Set (Fin r → ZMod p)) ≠ ⊤)) := by
  intro p r hp ho S k h
  obtain ⟨_,hz,hn,hc,hg⟩ := h
  have hb := rankBound p r hp ho S hz hn hg
  refine ⟨by omega, ?_⟩
  intro he s hs hgen
  let T := S \ {s,-s}
  have hsub : T ⊂ S := by
    refine ⟨sdiff_subset, fun h => ?_⟩
    exact (mem_sdiff.mp (h hs)).2 (by simp)
  have hlt := Finset.card_lt_card hsub
  have ht : ∀ x ∈ T, -x ∈ T := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hn x hx, ?_⟩
    simpa only [mem_insert, mem_singleton, neg_eq_iff_eq_neg, neg_neg, or_comm] using hy
  have hb' := rankBound p r hp ho T (fun h => hz (hsub.1 h)) ht hgen
  omega

end Wave
end
open Wave CayleyAssembly
set_option maxHeartbeats 1000000 in
theorem Conjectures.AbelianCayleyHamilton.WaveTwoLosslessAssembly : (by
  let HasHamiltonDecomp : ∀ {V : Type} [DecidableEq V], (SimpleGraph V → ℕ → Prop) :=
    fun {V} _ G k =>
      ∃ (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, (i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges)) ∧
        (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)
  let IsValidCayleyGen : ∀ {A : Type} [AddCommGroup A], (Finset A → ℕ → Prop) :=
    fun {A} _ S k =>
      1 ≤ k ∧ (0 : A) ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = 2 * k ∧
      AddSubgroup.closure (S : Set A) = ⊤
  let P_W1A3 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      Odd (Fintype.card A) → IsValidCayleyGen S k →
      (∀ s ∈ S, AddSubgroup.closure ((S \ {s, -s} : Finset A) : Set A) ≠ ⊤) →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k
  let P_W2A1 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      Even (Fintype.card A) → IsValidCayleyGen S k →
      (∀ s ∈ S, s + s ∉ AddSubgroup.closure ((S \ {s, -s} : Finset A) : Set A)) →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k
  let P_W2A2 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
      Even (Fintype.card A) → IsValidCayleyGen S 3 →
      (∀ s ∈ S, s + s ≠ 0) →
      (∃ a ∈ S, 4 * addOrderOf a ≤ Fintype.card A ∧
        ∀ s ∈ S, s ≠ a → s ≠ -a → s + s ∉ AddSubgroup.zmultiples a) →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 3
  let P_W2A3 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      (∃ p : ℕ, Nat.Prime p ∧ Fintype.card A = p ^ 2) →
      IsValidCayleyGen S k →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k
  let P_W2A4 : Prop :=
    ∀ (p r : ℕ), Nat.Prime p → Odd p → 1 ≤ r →
      ∀ (S : Finset (Fin r → ZMod p)),
        IsValidCayleyGen S (r + 1) →
        HasHamiltonDecomp (SimpleGraph.addCayley (S : Set (Fin r → ZMod p))) (r + 1)
  let P_B1 : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
      Even (Fintype.card A) → IsValidCayleyGen S 3 →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 3
  let P_B1Core : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
      Even (Fintype.card A) → IsValidCayleyGen S 3 →
      ¬ ((∀ s ∈ S, s + s ≠ 0) ∧
        ∃ a ∈ S, 4 * addOrderOf a ≤ Fintype.card A ∧
          ∀ s ∈ S, s ≠ a → s ≠ -a → s + s ∉ AddSubgroup.zmultiples a) →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) 3
  let P_B2Core : Prop :=
    ∀ (p r k : ℕ), Nat.Prime p → Odd p → 3 ≤ r → r + 2 ≤ k →
      ∀ (S : Finset (Fin r → ZMod p)),
        IsValidCayleyGen S k →
        HasHamiltonDecomp (SimpleGraph.addCayley (S : Set (Fin r → ZMod p))) k
  let P_EvenCore : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      4 ≤ k → Even (Fintype.card A) → IsValidCayleyGen S k →
      (¬ ∃ (S₁ S₂ : Finset A) (k₁ k₂ : ℕ),
        Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧ IsValidCayleyGen S₁ k₁ ∧ IsValidCayleyGen S₂ k₂) →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k
  let P_EvenCoreTight : Prop :=
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A) (k : ℕ),
      4 ≤ k → Even (Fintype.card A) → IsValidCayleyGen S k →
      (¬ ∃ (S₁ S₂ : Finset A) (k₁ k₂ : ℕ),
        Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = S ∧ IsValidCayleyGen S₁ k₁ ∧ IsValidCayleyGen S₂ k₂) →
      (∃ s ∈ S, s + s ∈ AddSubgroup.closure ((S \ {s, -s} : Finset A) : Set A)) →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set A)) k
  exact
    (∀ (p : ℕ), Nat.Prime p → Odd p → ∀ (S : Finset (Fin 1 → ZMod p)) (k : ℕ),
      IsValidCayleyGen S k →
      HasHamiltonDecomp (SimpleGraph.addCayley (S : Set (Fin 1 → ZMod p))) k) ∧
    (∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
      IsValidCayleyGen S 3 →
      (∀ s ∈ S, s + s ∉ AddSubgroup.closure ((S \ {s, -s} : Finset A) : Set A)) →
      (∀ s ∈ S, s + s ≠ 0) ∧
      ∃ a ∈ S, 4 * addOrderOf a ≤ Fintype.card A ∧
        ∀ s ∈ S, s ≠ a → s ≠ -a → s + s ∉ AddSubgroup.zmultiples a) ∧
    (∀ (p r : ℕ), Nat.Prime p → Odd p → ∀ (S : Finset (Fin r → ZMod p)) (k : ℕ),
      IsValidCayleyGen S k →
      r ≤ k ∧ (k = r → ∀ s ∈ S,
        AddSubgroup.closure ((S \ {s, -s} : Finset (Fin r → ZMod p)) : Set (Fin r → ZMod p)) ≠ ⊤)) ∧
    (P_W2A2 → P_B1Core → P_B1) ∧
    (P_W1A3 → P_W2A3 → P_W2A4 → P_B2Core →
      ∀ (p r : ℕ), Nat.Prime p → Odd p → ∀ (S : Finset (Fin r → ZMod p)) (k : ℕ),
        IsValidCayleyGen S k →
        HasHamiltonDecomp (SimpleGraph.addCayley (S : Set (Fin r → ZMod p))) k) ∧
    (P_W2A1 → P_EvenCoreTight → P_EvenCore)) := by
  classical
  refine ⟨Wave.primeCase, Wave.strong, Wave.dim, ?_, ?_, ?_⟩
  · intro ha hb A _ _ _ S he hs
    by_cases h : (∀ s ∈ S, s + s ≠ 0) ∧
        ∃ a ∈ S, 4 * addOrderOf a ≤ Fintype.card A ∧
          ∀ s ∈ S, s ≠ a → s ≠ -a → s + s ∉ AddSubgroup.zmultiples a
    · exact ha A S he hs h.1 h.2
    · exact hb A S he hs h
  · intro hmin hsq hadd hc p r hp ho S k hs
    letI : Fact p.Prime := ⟨hp⟩
    have hcard : Fintype.card (Fin r → ZMod p) = p ^ r := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hr : r ≠ 0 := by
      intro h
      have hle := Finset.card_le_univ S
      rw [hs.2.2.2.1,hcard,h,pow_zero] at hle
      have := hs.1
      omega
    by_cases hr1 : r = 1
    · subst r
      exact Wave.primeCase p hp ho S k hs
    by_cases hr2 : r = 2
    · exact hsq _ S k ⟨p,hp,by rw [hcard,hr2]⟩ hs
    obtain ⟨hle,hminimal⟩ := Wave.dim p r hp ho S k hs
    by_cases hkr : k = r
    · exact hmin _ S k (by rw [hcard]; exact ho.pow) hs (hminimal hkr)
    by_cases hkr' : k = r+1
    · subst k
      exact hadd p r hp ho (by omega) S hs
    exact hc p r k hp ho (by omega) (by omega) S hs
  · intro ha hb A _ _ _ S k hk he hs hn
    by_cases h : ∀ s ∈ S, s + s ∉ AddSubgroup.closure ((S \ {s, -s} : Finset A) : Set A)
    · exact ha A S k he hs h
    · push Not at h
      exact hb A S k hk he hs hn h
