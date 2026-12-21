import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.GlynnPfaffFiber
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.AntiDiagonalSum
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.MatchSignFormal

open Finset
open scoped BigOperators

namespace GlynnPfaffMatching

open OMA.BGS GlynnPfaffDet GlynnPfaffFiber GlynnAntiDiagonal PfaffianBridgeResearch

private abbrev num {m : ℕ} : Slot m ≃ Fin (m*2) := finProdFinEquiv

abbrev Elt (m : ℕ) := Edge (m*2)

private abbrev idOrd (n : ℕ) : Fin n ↪ Fin n := Function.Embedding.refl _

def endpoints {n : ℕ} (e : Edge n) : Sym2 (Fin n) := s(e.1.1,e.1.2)

@[simp] theorem mem_endpoints {n : ℕ} (e : Edge n) (v : Fin n) :
    v ∈ endpoints e ↔ incident e v := by
  simp [endpoints, incident, Sym2.mem_iff, eq_comm]

private theorem pm_subset_eq {n : ℕ} {M N : Finset (Edge n)}
    (hN : perfect N) (hM : perfect M) (hs : M ⊆ N) : M = N := by
  refine Subset.antisymm hs fun e he => ?_
  obtain ⟨f,⟨hf,hfv⟩,-⟩ := hM e.1.1
  obtain ⟨g,-,hg⟩ := hN e.1.1
  have hfe : f = e := (hg f ⟨hs hf,hfv⟩).trans (hg e ⟨he,Or.inl rfl⟩).symm
  simpa only [hfe] using hf

private theorem active_self {n : ℕ} {M : Finset (Edge n)} (h : perfect M) :
    univ.map (idOrd n) = active endpoints M := by
  ext v
  rw [mem_active]
  simp only [Finset.map_refl, mem_univ, true_iff, mem_endpoints]
  obtain ⟨e,he,-⟩ := h v
  exact ⟨e,he.1,he.2⟩

private theorem graph_perfect {n : ℕ} {M : Finset (Edge n)} (h : perfect M) :
    isPM endpoints M M := by
  refine ⟨Subset.rfl, ?_, ?_⟩
  · intro e he f hf ⟨hne,v,hev,hfv⟩
    obtain ⟨g,-,hg⟩ := h v
    exact hne ((hg e ⟨he,(mem_endpoints _ _).mp hev⟩).trans
      (hg f ⟨hf,(mem_endpoints _ _).mp hfv⟩).symm)
  · intro v _
    obtain ⟨e,⟨he,hev⟩,-⟩ := h v
    exact ⟨e,he,(mem_endpoints _ _).mpr hev⟩

private noncomputable def chart {n : ℕ} {M : Finset (Edge n)} (h : perfect M) :
    MatchingChart n endpoints (idOrd n) M := by
  let p (e : M) := e.val.val
  let hlt (e : M) : (p e).1 < (p e).2 := e.val.prop
  let mem (e : M) : endpoints e.val = s(idOrd n (p e).1,idOrd n (p e).2) := rfl
  let f : M × Fin 2 ≃ Fin n :=
    Equiv.ofBijective (side p) (side_bijective endpoints _ M M (active_self h)
      (graph_perfect h) p hlt mem)
  exact ⟨f, hlt, mem⟩

theorem perfect_card {m : ℕ} {M : Finset (Elt m)} (h : perfect M) : M.card = m := by
  have := MatchingChart.card_eq (chart h)
  omega

private def onFin {m : ℕ} (σ : Equiv.Perm (Slot m)) : Equiv.Perm (Fin (m*2)) :=
  num.permCongr σ

private theorem onFin_apply {m : ℕ} (σ : Equiv.Perm (Slot m)) (v : Fin (m*2)) :
    onFin σ v = num (σ (num.symm v)) := rfl

private theorem onFin_fpf {m : ℕ} {σ : Equiv.Perm (Slot m)}
    (h : σ ∈ fpfInvolutions (Slot m)) :
    (∀ v, onFin σ (onFin σ v) = v) ∧ ∀ v, onFin σ v ≠ v := by
  have hh := (mem_filter.mp h).2
  constructor
  · intro v
    simp only [onFin_apply, Equiv.symm_apply_apply, ← Equiv.Perm.mul_apply, hh.1,
      Equiv.Perm.one_apply, Equiv.apply_symm_apply]
  · intro v hv
    have ht : num (σ (num.symm v)) = num (num.symm v) := by
      simpa only [onFin_apply, Equiv.apply_symm_apply] using hv
    exact hh.2 _ (num.injective ht)

noncomputable def matchOf {m : ℕ} (σ : Equiv.Perm (Slot m)) : Finset (Elt m) :=
  univ.filter fun e => onFin σ e.1.1 = e.1.2

private theorem mem_matchOf {m : ℕ} {σ : Equiv.Perm (Slot m)} {e : Elt m} :
    e ∈ matchOf σ ↔ onFin σ e.1.1 = e.1.2 := by simp [matchOf]

private theorem matchOf_partner {m : ℕ} {σ : Equiv.Perm (Slot m)}
    (h : σ ∈ fpfInvolutions (Slot m)) {e : Elt m} (he : e ∈ matchOf σ) {v : Fin (m*2)}
    (hv : incident e v) :
    (e.1.1 = v ∧ e.1.2 = onFin σ v) ∨ (e.1.2 = v ∧ e.1.1 = onFin σ v) := by
  have hp := mem_matchOf.mp he
  rcases hv with hl | hr
  · exact Or.inl ⟨hl, by rw [← hl,hp]⟩
  · refine Or.inr ⟨hr, ?_⟩
    rw [← hr, ← hp, (onFin_fpf h).1]

theorem matchOf_perfect {m : ℕ} {σ : Equiv.Perm (Slot m)}
    (h : σ ∈ fpfInvolutions (Slot m)) : perfect (matchOf σ) := by
  intro v
  rcases lt_or_gt_of_ne ((onFin_fpf h).2 v).symm with hv | hv
  · let e : Elt m := ⟨(v,onFin σ v),hv⟩
    refine ⟨e,⟨mem_matchOf.mpr rfl,Or.inl rfl⟩,?_⟩
    intro f ⟨hf,hi⟩
    rcases matchOf_partner h hf hi with ⟨hl,hr⟩ | ⟨hr,hl⟩
    · exact Subtype.ext (Prod.ext hl hr)
    · have hf' := f.prop
      rw [hl,hr] at hf'
      exact (hv.not_gt hf').elim
  · let e : Elt m := ⟨(onFin σ v,v),hv⟩
    refine ⟨e,⟨mem_matchOf.mpr ((onFin_fpf h).1 v),Or.inr rfl⟩,?_⟩
    intro f ⟨hf,hi⟩
    rcases matchOf_partner h hf hi with ⟨hl,hr⟩ | ⟨hr,hl⟩
    · have hf' := f.prop
      rw [hl,hr] at hf'
      exact (hv.not_gt hf').elim
    · exact Subtype.ext (Prod.ext hl hr)

private theorem matchOf_inj {m : ℕ} {σ τ : Equiv.Perm (Slot m)}
    (hσ : σ ∈ fpfInvolutions (Slot m)) (hτ : τ ∈ fpfInvolutions (Slot m))
    (he : matchOf σ = matchOf τ) : σ = τ := by
  apply Equiv.ext
  intro x
  let v := num x
  obtain ⟨e,⟨heσ,hiv⟩,-⟩ := matchOf_perfect hσ v
  have heτ : e ∈ matchOf τ := he ▸ heσ
  have ht : onFin σ v = onFin τ v := by
    rcases matchOf_partner hσ heσ hiv with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
      rcases matchOf_partner hτ heτ hiv with ⟨h3,h4⟩ | ⟨h3,h4⟩
    · exact h2.symm.trans h4
    · exact (e.prop.ne (h1.trans h3.symm)).elim
    · exact (e.prop.ne (h3.trans h1.symm)).elim
    · exact h2.symm.trans h4
  exact num.injective (by simpa only [onFin_apply, v, Equiv.symm_apply_apply] using ht)

private noncomputable def lab {m : ℕ} {M : Finset (Elt m)} (h : perfect M) : Fin m ≃ M :=
  (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using perfect_card h : Fintype.card M = m)).symm

private noncomputable def rep {m : ℕ} {M : Finset (Elt m)} (h : perfect M) : Equiv.Perm (Slot m) :=
  ((lab h).prodCongr (Equiv.refl (Fin 2))).trans ((chart h).label.trans num.symm)

private theorem rep_endpoint {m : ℕ} {M : Finset (Elt m)} (h : perfect M) (i : Fin m) :
    num (rep h (i,0)) = (lab h i).val.val.1 ∧
    num (rep h (i,1)) = (lab h i).val.val.2 := by
  constructor
  · exact num.apply_symm_apply (lab h i).val.val.1
  · exact num.apply_symm_apply (lab h i).val.val.2

private theorem project_apply_rep {m : ℕ} (π : Equiv.Perm (Slot m)) (i : Fin m) :
    project π (π (i,0)) = π (i,1) := by
  simp [project, Equiv.Perm.mul_apply, baseInv]

private theorem matchOf_rep {m : ℕ} {M : Finset (Elt m)} (h : perfect M) :
    matchOf (project (rep h)) = M := by
  symm
  refine pm_subset_eq (matchOf_perfect (project_mem _)) h ?_
  intro e he
  let i : Fin m := (lab h).symm ⟨e,he⟩
  have hi : lab h i = ⟨e,he⟩ := (lab h).apply_symm_apply _
  have hev := rep_endpoint h i
  rw [hi] at hev
  rw [mem_matchOf,← hev.1,← hev.2,onFin_apply,Equiv.symm_apply_apply,project_apply_rep]

theorem crossing_pred {n : ℕ} (P : Finset (Edge n)) :
    PfaffianBridgeResearch.crossPair endpoints (idOrd n) P ↔ GlynnAntiDiagonal.crossPair P := by
  constructor
  · rintro ⟨a,b,c,d,hab,hbc,hcd,e,he,f,hf,heq,hfq⟩
    have ha : a < c := hab.trans hbc
    have hb : b < d := hbc.trans hcd
    obtain ⟨h1,h2⟩ := sorted_sym2_eq (idOrd n) e.prop ha heq
    obtain ⟨h3,h4⟩ := sorted_sym2_eq (idOrd n) f.prop hb hfq
    refine ⟨e,he,f,hf,?_⟩
    exact ⟨h1 ▸ h3 ▸ hab,h3 ▸ h2 ▸ hbc,h2 ▸ h4 ▸ hcd⟩
  · rintro ⟨e,he,f,hf,h1,h2,h3⟩
    exact ⟨e.1.1,f.1.1,e.1.2,f.1.2,h1,h2,h3,e,he,f,hf,rfl,rfl⟩

theorem matchingSign_eq {n : ℕ} {R : Type*} [CommRing R] (M : Finset (Edge n)) :
    ((matchSign endpoints (idOrd n) M : ℤ) : R) = matchingSign M := by
  classical
  unfold matchSign matchingSign
  push_cast
  congr 2
  ext P
  simp [crossing_pred]

private theorem rep_sign {m : ℕ} {R : Type*} [CommRing R] {M : Finset (Elt m)} (h : perfect M) :
    ((Equiv.Perm.sign (rep h) : ℤ) : R) = matchingSign M := by
  let q := onFin (rep h)
  have hpt (i : Fin m) (b : Fin 2) : q (blockPt i b) = num (rep h (i,b)) := by
    simp [q, onFin_apply, blockPt]
  have hq (i : Fin m) : q (blockPt i 0) < q (blockPt i 1) := by
    rw [hpt,hpt,(rep_endpoint h i).1,(rep_endpoint h i).2]
    exact (lab h i).val.prop
  have hrep (i : Fin m) : endpoints (lab h i).val =
      s(idOrd (m*2) (q (blockPt i 0)), idOrd (m*2) (q (blockPt i 1))) := by
    rw [hpt,hpt,(rep_endpoint h i).1,(rep_endpoint h i).2]
    rfl
  have sq : Equiv.Perm.sign q = Equiv.Perm.sign (rep h) := Equiv.Perm.sign_permCongr _ _
  rw [← sq, sign_blocks_oriented q hq, pairSign_eq_matchSign endpoints _ M (lab h) q hrep,
    matchingSign_eq]

set_option maxHeartbeats 1200000 in
theorem pfaff_eq_expansion {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (m*2)) (Fin (m*2)) R) (hs : ∀ x y, A y x = -A x y) :
    pfaff A = expansion (fun e => A e.1.1 e.1.2) := by
  classical
  unfold pfaff raw expansion
  refine Finset.sum_nbij matchOf
    (fun σ hσ => mem_filter.mpr ⟨mem_univ _, matchOf_perfect hσ⟩)
    (fun _ hσ _ hτ => matchOf_inj hσ hτ) ?_ ?_
  · intro M hM
    let p := rep ((mem_filter.mp hM).2)
    exact ⟨project p,project_mem p,matchOf_rep _⟩
  · intro σ hσ
    let M := matchOf σ
    let hM : perfect M := matchOf_perfect hσ
    let p := rep hM
    have hp : project p = σ :=
      matchOf_inj (project_mem p) hσ (matchOf_rep hM)
    rw [pfTerm_repr (by intro x y; exact hs (num x) (num y)) hp]
    unfold permTerm
    rw [rep_sign hM]
    congr 1
    calc
      _ = ∏ i : Fin m, A (lab hM i).val.val.1 (lab hM i).val.val.2 := by
        refine prod_congr rfl fun i _ => ?_
        change A (num (p (i,0))) (num (p (i,1))) = _
        rw [(rep_endpoint hM i).1,(rep_endpoint hM i).2]
      _ = ∏ e : M, A e.val.val.1 e.val.val.2 := Fintype.prod_equiv (lab hM) _ _ (fun _ => rfl)
      _ = ∏ e ∈ M, A e.val.1 e.val.2 :=
        Finset.prod_coe_sort M (fun e => A e.val.1 e.val.2)

/-- Extend upper-triangular Edge weights to an alternating matrix. -/
def skew {n : ℕ} {R : Type*} [CommRing R] (w : Edge n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if h : i < j then w ⟨(i,j),h⟩ else if h : j < i then -w ⟨(j,i),h⟩ else 0

theorem skew_diag {n : ℕ} {R : Type*} [CommRing R] (w : Edge n → R) (i : Fin n) :
    skew w i i = 0 := by simp [skew]

theorem skew_off {n : ℕ} {R : Type*} [CommRing R] (w : Edge n → R) (i j : Fin n) :
    skew w j i = -skew w i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [skew, h, h.not_gt]
  · simp [skew]
  · simp [skew, h, h.not_gt]

theorem skew_upper {n : ℕ} {R : Type*} [CommRing R] (w : Edge n → R) (e : Edge n) :
    skew w e.1.1 e.1.2 = w e := by simp [skew,e.prop]

theorem skew_expansion {m : ℕ} {R : Type*} [CommRing R] (w : Elt m → R) :
    pfaff (skew w) = expansion w := by
  rw [pfaff_eq_expansion _ (skew_off w)]
  congr 1
  exact funext (skew_upper w)

theorem expansion_sq_eq_det {m : ℕ} {R : Type*} [CommRing R] (w : Elt m → R) :
    expansion w ^ 2 = (skew w).det := by
  rw [← skew_expansion, pfaff_sq_eq_det _ (skew_diag w) (skew_off w)]


end GlynnPfaffMatching
