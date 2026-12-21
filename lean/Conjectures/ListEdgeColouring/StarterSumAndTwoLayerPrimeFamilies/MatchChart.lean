import Mathlib.Data.Sym.Sym2
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.PairBlock

open scoped BigOperators
open Finset

namespace PfaffianBridgeResearch

variable {V E : Type*} [DecidableEq V]

def adj (ends : E → Sym2 V) (e f : E) : Prop :=
  e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f

def active (ends : E → Sym2 V) (S : Finset E) : Finset V :=
  S.biUnion (fun e => (ends e).toFinset)

theorem mem_active (ends : E → Sym2 V) (S : Finset E) (v : V) :
    v ∈ active ends S ↔ ∃ e ∈ S, v ∈ ends e := by simp [active]

def isPM (ends : E → Sym2 V) (S M : Finset E) : Prop :=
  M ⊆ S ∧ (∀ e ∈ M, ∀ f ∈ M, ¬ adj ends e f) ∧
    ∀ v ∈ active ends S, ∃ e ∈ M, v ∈ ends e

theorem ordered_endpoints {n : ℕ} (ends : E → Sym2 V) (S : Finset E)
    (ord : Fin n ↪ V) (hord : Finset.univ.map ord = active ends S)
    (e : E) (he : e ∈ S) (hn : ¬ (ends e).IsDiag) :
    ∃ p : Fin n × Fin n, p.1 < p.2 ∧ ends e = s(ord p.1, ord p.2) := by
  have H : ∃ u v : V, ends e = s(u,v) := by
    induction ends e using Sym2.inductionOn with
    | _ u v => exact ⟨u,v,rfl⟩
  obtain ⟨u,v,huv⟩ := H
  have hu : u ∈ Finset.univ.map ord := by
    rw [hord, mem_active]
    exact ⟨e,he,huv.symm ▸ Sym2.mem_mk_left u v⟩
  have hv : v ∈ Finset.univ.map ord := by
    rw [hord, mem_active]
    exact ⟨e,he,huv.symm ▸ Sym2.mem_mk_right u v⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv
  have hne : i ≠ j := by
    intro h
    apply hn
    rw [huv, h, Sym2.mk_isDiag_iff]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨(i,j),h,huv⟩
  · exact ⟨(j,i),h,huv.trans Sym2.eq_swap⟩

noncomputable def orderEnd {n : ℕ} (ends : E → Sym2 V) (S : Finset E)
    (ord : Fin n ↪ V) (hord : Finset.univ.map ord = active ends S)
    (e : E) (he : e ∈ S) (hn : ¬ (ends e).IsDiag) :
    { p : Fin n × Fin n // p.1 < p.2 ∧ ends e = s(ord p.1, ord p.2) } :=
  ⟨Classical.choose (ordered_endpoints ends S ord hord e he hn),
   Classical.choose_spec (ordered_endpoints ends S ord hord e he hn)⟩

def side {A : Type*} {n : ℕ} (p : A → Fin n × Fin n) (x : A × Fin 2) : Fin n :=
  if x.2 = 0 then (p x.1).1 else (p x.1).2

theorem side_mem {n : ℕ} (ends : E → Sym2 V) (ord : Fin n ↪ V)
    (M : Finset E) (p : M → Fin n × Fin n)
    (ep : ∀ e : M, ends e.val = s(ord (p e).1, ord (p e).2))
    (x : M × Fin 2) :
    ord (side p x) ∈ ends x.1.val := by
  rcases x with ⟨e,i⟩
  rw [ep e]
  fin_cases i <;> simp [side, Sym2.mem_iff]

theorem side_bijective {n : ℕ} (ends : E → Sym2 V) (ord : Fin n ↪ V)
    (S M : Finset E) (hord : Finset.univ.map ord = active ends S)
    (hm : isPM ends S M) (p : M → Fin n × Fin n)
    (oriented : ∀ e : M, (p e).1 < (p e).2)
    (ep : ∀ e : M, ends e.val = s(ord (p e).1, ord (p e).2)) :
    Function.Bijective (side p : M × Fin 2 → Fin n) := by
  constructor
  · rintro ⟨e,i⟩ ⟨f,j⟩ he
    have ef : e = f := by
      by_contra hne
      have hv₁ := side_mem ends ord M p ep (e,i)
      have hv₂ := side_mem ends ord M p ep (f,j)
      refine hm.2.1 e.val e.prop f.val f.prop ⟨fun h => hne (Subtype.ext h), ?_⟩
      exact ⟨ord (side p (e,i)), hv₁, by rw [he]; exact hv₂⟩
    subst f
    suffices i = j by rw [this]
    fin_cases i <;> fin_cases j <;> simp [side] at he ⊢
    · exact ((oriented e).ne he).elim
    · exact ((oriented e).ne he.symm).elim
  · intro i
    have hi : ord i ∈ active ends S := by
      rw [← hord]
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨e,he,hm'⟩ := hm.2.2 _ hi
    let e' : M := ⟨e,he⟩
    change ord i ∈ ends e'.val at hm'
    rw [ep e', Sym2.mem_iff] at hm'
    rcases hm' with h | h
    · exact ⟨(e',0), (ord.injective h).symm⟩
    · refine ⟨(e',1), ?_⟩
      simpa [side] using (ord.injective h).symm

structure MatchingChart (n : ℕ) (ends : E → Sym2 V) (ord : Fin n ↪ V) (M : Finset E) where
  label : M × Fin 2 ≃ Fin n
  oriented : ∀ e : M, label (e,0) < label (e,1)
  represents : ∀ e : M, ends e.val = s(ord (label (e,0)), ord (label (e,1)))

noncomputable def mkChart {n : ℕ} (ends : E → Sym2 V) (ord : Fin n ↪ V)
    (S M : Finset E) (hord : Finset.univ.map ord = active ends S)
    (hm : isPM ends S M) (hn : ∀ e, ¬ (ends e).IsDiag) :
    MatchingChart n ends ord M := by
  let a (e : M) := orderEnd ends S ord hord e.val (hm.1 e.prop) (hn e.val)
  let p (e : M) := (a e).val
  have hO (e : M) : (p e).1 < (p e).2 := (a e).prop.1
  have hE (e : M) : ends e.val = s(ord (p e).1, ord (p e).2) := (a e).prop.2
  let f : M × Fin 2 ≃ Fin n := Equiv.ofBijective (side p) (side_bijective ends ord S M hord hm p hO hE)
  refine ⟨f, fun e => ?_, fun e => ?_⟩
  · change side p (e,0) < side p (e,1)
    simpa [side] using hO e
  · change ends e.val = s(ord (side p (e,0)), ord (side p (e,1)))
    simpa [side] using hE e

theorem MatchingChart.card_eq {n : ℕ} {ends : E → Sym2 V} {ord : Fin n ↪ V}
    {M : Finset E} (C : MatchingChart n ends ord M) : n = M.card * 2 := by
  simpa using (Fintype.card_congr C.label).symm


end PfaffianBridgeResearch
