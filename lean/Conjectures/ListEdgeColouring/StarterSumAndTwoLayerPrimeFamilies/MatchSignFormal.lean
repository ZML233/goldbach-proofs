import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.MatchChart

open scoped BigOperators
open Finset

namespace PfaffianBridgeResearch

variable {V E : Type*} [DecidableEq E]

def crossPair {n : ℕ} (ends : E → Sym2 V) (ord : Fin n ↪ V) (P : Finset E) : Prop :=
  ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
    ∃ e ∈ P, ∃ f ∈ P, ends e = s(ord a, ord c) ∧ ends f = s(ord b, ord d)

noncomputable def crossFlag {n : ℕ} (ends : E → Sym2 V) (ord : Fin n ↪ V) (P : Finset E) : ℤ := by
  classical
  exact if crossPair ends ord P then -1 else 1

noncomputable def matchSign {n : ℕ} (ends : E → Sym2 V) (ord : Fin n ↪ V) (M : Finset E) : ℤ := by
  classical
  exact (-1 : ℤ) ^ ((M.powersetCard 2).filter (crossPair ends ord)).card

theorem sorted_sym2_eq {n : ℕ} (ord : Fin n ↪ V) {a b c d : Fin n}
    (hab : a < b) (hcd : c < d) (h : s(ord a,ord b) = s(ord c,ord d)) :
    a = c ∧ b = d := by
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨ord.injective h₁, ord.injective h₂⟩
  · have h₁' := ord.injective h₁
    have h₂' := ord.injective h₂
    omega

theorem crossPair_two_sorted {n : ℕ} (ends : E → Sym2 V) (ord : Fin n ↪ V)
    {e f : E} {a b c d : Fin n}
    (hab : a < b) (hcd : c < d)
    (he : ends e = s(ord a,ord b)) (hf : ends f = s(ord c,ord d)) :
    crossPair ends ord {e,f} ↔
      (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  constructor
  · rintro ⟨i,j,k,l,hij,hjk,hkl,x,hx,y,hy,hx',hy'⟩
    have hne : x ≠ y := by
      intro h
      subst y
      have h' := sorted_sym2_eq ord (hij.trans hjk) (hjk.trans hkl) (hx'.symm.trans hy')
      exact hij.ne h'.1
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with h | h <;> rcases hy with h' | h'
    · exact (hne (h.trans h'.symm)).elim
    · rw [h] at hx'
      rw [h'] at hy'
      obtain ⟨rfl,rfl⟩ := sorted_sym2_eq ord hab (hij.trans hjk) (he.symm.trans hx')
      obtain ⟨rfl,rfl⟩ := sorted_sym2_eq ord hcd (hjk.trans hkl) (hf.symm.trans hy')
      exact .inl ⟨hij,hjk,hkl⟩
    · rw [h] at hx'
      rw [h'] at hy'
      obtain ⟨rfl,rfl⟩ := sorted_sym2_eq ord hcd (hij.trans hjk) (hf.symm.trans hx')
      obtain ⟨rfl,rfl⟩ := sorted_sym2_eq ord hab (hjk.trans hkl) (he.symm.trans hy')
      exact .inr ⟨hij,hjk,hkl⟩
    · exact (hne (h.trans h'.symm)).elim
  · rintro (⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩)
    · exact ⟨a,c,b,d,h₁,h₂,h₃,e,by simp,f,by simp,he,hf⟩
    · exact ⟨c,a,d,b,h₁,h₂,h₃,f,by simp,e,by simp,hf,he⟩

theorem cross_sign_edges {n : ℕ} (ends : E → Sym2 V) (ord : Fin n ↪ V)
    {e f : E} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (he : ends e = s(ord a,ord b)) (hf : ends f = s(ord c,ord d)) :
    crossSign a b c d = crossFlag ends ord {e,f} := by
  classical
  unfold crossFlag
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases lt_or_gt_of_ne hcd with h₂ | h₂
  · rw [crossPair_two_sorted ends ord h₁ h₂ he hf]
    rw [crossSign_eq_if h₁ h₂ hac had hbc hbd]
    split_ifs <;> rfl
  · rw [← crossSign_swap_right a b c d, crossPair_two_sorted ends ord h₁ h₂ he (hf.trans Sym2.eq_swap)]
    rw [crossSign_eq_if h₁ h₂ had hac hbd hbc]
    split_ifs <;> rfl
  · rw [← crossSign_swap_left a b c d, crossPair_two_sorted ends ord h₁ h₂ (he.trans Sym2.eq_swap) hf]
    rw [crossSign_eq_if h₁ h₂ hbc hbd hac had]
    split_ifs <;> rfl
  · rw [← crossSign_swap_left a b c d, ← crossSign_swap_right b a c d,
      crossPair_two_sorted ends ord h₁ h₂ (he.trans Sym2.eq_swap) (hf.trans Sym2.eq_swap)]
    rw [crossSign_eq_if h₁ h₂ hbd hbc had hac]
    split_ifs <;> rfl

theorem pair_finset_eq {w x y z : E} (h₁ : w ≠ x)
    (h : ({w,x} : Finset E) = {y,z}) :
    (w = y ∧ x = z) ∨ (w = z ∧ x = y) := by
  have hw : w ∈ ({y,z} : Finset E) := h ▸ (by simp)
  have hx : x ∈ ({y,z} : Finset E) := h ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw hx
  rcases hw with hw | hw <;> rcases hx with hx | hx
  · exact (h₁ (hw.trans hx.symm)).elim
  · exact .inl ⟨hw,hx⟩
  · exact .inr ⟨hw,hx⟩
  · exact (h₁ (hw.trans hx.symm)).elim

def edgePairMap {m : ℕ} {M : Finset E} (lab : Fin m ≃ M) (p : IncPair m) : Finset E :=
  {(lab p.val.1).val,(lab p.val.2).val}

theorem edgePairMap_mem {m : ℕ} {M : Finset E} (lab : Fin m ≃ M) (p : IncPair m) :
    edgePairMap lab p ∈ M.powersetCard 2 := by
  rw [Finset.mem_powersetCard]
  have hN : (lab p.val.1).val ≠ (lab p.val.2).val :=
    fun h => p.prop.ne (lab.injective (Subtype.ext h))
  exact ⟨Finset.insert_subset_iff.mpr ⟨(lab p.val.1).prop, Finset.singleton_subset_iff.mpr (lab p.val.2).prop⟩,
    Finset.card_eq_two.mpr ⟨_,_,hN,rfl⟩⟩

theorem edgePairMap_injective {m : ℕ} {M : Finset E} (lab : Fin m ≃ M) :
    Function.Injective (edgePairMap lab) := by
  intro p q hp
  have hN : (lab p.val.1).val ≠ (lab p.val.2).val :=
    fun h => p.prop.ne (lab.injective (Subtype.ext h))
  rcases pair_finset_eq hN hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Subtype.ext (Prod.ext (lab.injective (Subtype.ext h₁)) (lab.injective (Subtype.ext h₂)))
  · have h₁' := lab.injective (Subtype.ext h₁)
    have h₂' := lab.injective (Subtype.ext h₂)
    exact (p.prop.not_ge (h₁'.symm ▸ h₂'.symm ▸ q.prop.le)).elim

theorem edgePairMap_surj {m : ℕ} {M : Finset E} (lab : Fin m ≃ M)
    (P : Finset E) (hp : P ∈ M.powersetCard 2) :
    ∃ p : IncPair m, P = edgePairMap lab p := by
  obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hp
  obtain ⟨e,f,hn,rfl⟩ := Finset.card_eq_two.mp hc
  let a := lab.symm ⟨e, hs (by simp)⟩
  let b := lab.symm ⟨f, hs (by simp)⟩
  have ha : (lab a).val = e := congrArg Subtype.val (lab.apply_symm_apply _)
  have hb : (lab b).val = f := congrArg Subtype.val (lab.apply_symm_apply _)
  have hne : a ≠ b := fun h => hn (ha.symm.trans (h ▸ hb))
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨⟨(a,b),h⟩, by simp [edgePairMap, ha,hb]⟩
  · refine ⟨⟨(b,a),h⟩, ?_⟩
    simp [edgePairMap, ha,hb, Finset.pair_comm]

theorem pairSign_eq_matchSign {m : ℕ} (ends : E → Sym2 V) (ord : Fin (m*2) ↪ V)
    (M : Finset E) (lab : Fin m ≃ M) (q : Equiv.Perm (Fin (m*2)))
    (rep : ∀ i, ends (lab i).val = s(ord (q (blockPt i 0)), ord (q (blockPt i 1)))) :
    pairSign q = matchSign ends ord M := by
  classical
  have hh : (∏ P ∈ M.powersetCard 2, crossFlag ends ord P) = matchSign ends ord M :=
    @prod_flag (Finset E) (M.powersetCard 2) (crossPair ends ord) (fun P => Classical.propDecidable (crossPair ends ord P))
  rw [← hh]
  unfold pairSign
  refine Finset.prod_nbij (edgePairMap lab) (fun p _ => edgePairMap_mem lab p)
    (edgePairMap_injective lab |>.injOn) ?_ ?_
  · intro P hP
    obtain ⟨p,hp⟩ := edgePairMap_surj lab P hP
    exact ⟨p,Finset.mem_univ _,hp.symm⟩
  · intro p _
    unfold blockCross edgePairMap
    have neq {i j : Fin m} {u v : Fin 2} (h : (i,u) ≠ (j,v)) :
        q (blockPt i u) ≠ q (blockPt j v) :=
      fun hq => h (finProdFinEquiv.injective (q.injective hq))
    apply cross_sign_edges ends ord
    · exact neq (fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd h))
    · exact neq (fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd h))
    · exact neq (fun h => p.prop.ne (congrArg Prod.fst h))
    · exact neq (fun h => p.prop.ne (congrArg Prod.fst h))
    · exact neq (fun h => p.prop.ne (congrArg Prod.fst h))
    · exact neq (fun h => p.prop.ne (congrArg Prod.fst h))
    · exact rep p.val.1
    · exact rep p.val.2


end PfaffianBridgeResearch
