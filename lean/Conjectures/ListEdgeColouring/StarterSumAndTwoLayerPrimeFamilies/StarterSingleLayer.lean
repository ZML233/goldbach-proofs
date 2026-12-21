import Mathlib
import Conjectures.ListEdgeColouring.PfaffianCrossingBridgeAndTwinObstruction

open scoped BigOperators
open Finset

namespace StarterSingle
noncomputable section
open Classical

abbrev Vertex (p : ℕ) := Option (ZMod p)
abbrev Edge (p : ℕ) := {e : Sym2 (Vertex p) // ¬e.IsDiag}

def edge {p : ℕ} {u v : Vertex p} (h : u≠v) : Edge p :=
  ⟨s(u,v), by simpa [Sym2.mk_isDiag_iff] using h⟩

def spoke {p : ℕ} (a : ZMod p) : Edge p := edge (u:=none) (v:=some a) (by simp)

@[simp] theorem spoke_mem {p : ℕ} (a : ZMod p) (u : Vertex p) :
    u∈(spoke a).val ↔ u=none ∨ u=some a := by simp [spoke,edge,Sym2.mem_iff]

theorem spoke_inj {p : ℕ} : Function.Injective (spoke (p:=p)) := by
  intro a b h
  have he := congrArg Subtype.val h
  simpa [spoke,edge,Sym2.eq_iff] using he

def vertexTranslate {p : ℕ} (a : ZMod p) : Equiv.Perm (Vertex p) where
  toFun := Option.map (fun x => a+x)
  invFun := Option.map (fun x => x-a)
  left_inv x := by cases x <;> simp [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
  right_inv x := by cases x <;> simp [sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

@[simp] theorem vertexTranslate_none {p : ℕ} (a : ZMod p) :
    vertexTranslate a (none : Vertex p)=none := rfl
@[simp] theorem vertexTranslate_some {p : ℕ} (a x : ZMod p) :
    vertexTranslate a (some x)=some (a+x) := rfl

theorem notDiag_map {α β : Type*} (f : α ↪ β) (e : Sym2 α) (h : ¬e.IsDiag) :
    ¬(e.map f).IsDiag := by
  induction e using Sym2.inductionOn with
  | _ a b => simpa [Sym2.map_mk,Sym2.mk_isDiag_iff,f.injective.eq_iff] using h

def edgeTranslate {p : ℕ} (a : ZMod p) : Equiv.Perm (Edge p) where
  toFun e := ⟨e.val.map (vertexTranslate a),notDiag_map (vertexTranslate a).toEmbedding e.val e.prop⟩
  invFun e := ⟨e.val.map (vertexTranslate a).symm,notDiag_map (vertexTranslate a).symm.toEmbedding e.val e.prop⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map,Function.comp_def])
  right_inv e := Subtype.ext (by simp [Sym2.map_map,Function.comp_def])

@[simp] theorem edgeTranslate_spoke {p : ℕ} (a x : ZMod p) :
    edgeTranslate a (spoke x)=spoke (a+x) := rfl

theorem edgeTranslate_add {p : ℕ} (a b : ZMod p) (e : Edge p) :
    edgeTranslate a (edgeTranslate b e)=edgeTranslate (a+b) e := by
  apply Subtype.ext
  rw [show (edgeTranslate a (edgeTranslate b e)).val =
    (e.val.map (vertexTranslate b)).map (vertexTranslate a) from rfl,Sym2.map_map]
  have ef : (vertexTranslate a) ∘ (vertexTranslate b) = ⇑(vertexTranslate (a+b)) := by
    funext x
    cases x <;> simp [add_assoc]
  rw [ef]
  rfl

@[simp] theorem edgeTranslate_zero {p : ℕ} (e : Edge p) : edgeTranslate 0 e=e := by
  apply Subtype.ext
  have he : ⇑(vertexTranslate (0:ZMod p))=id := by funext x; cases x <;> simp
  exact (congrArg (fun f => e.val.map f) he).trans (by simp [Sym2.map_id])

theorem mem_edgeTranslate {p : ℕ} (a : ZMod p) (e : Edge p) (x : Vertex p) :
    vertexTranslate a x ∈ (edgeTranslate a e).val ↔ x∈e.val := by
  change vertexTranslate a x∈e.val.map (vertexTranslate a) ↔ _
  simp only [Sym2.mem_map]
  exact ⟨fun ⟨y,hy,he⟩ => (vertexTranslate a).injective he ▸ hy,fun h => ⟨x,h,rfl⟩⟩

def translate {p : ℕ} (a : ZMod p) (M : Finset (Edge p)) : Finset (Edge p) :=
  M.map (edgeTranslate a).toEmbedding

@[simp] theorem translate_zero {p : ℕ} (M : Finset (Edge p)) : translate 0 M=M := by
  ext x
  simp only [translate,mem_map,Equiv.toEmbedding_apply,edgeTranslate_zero,exists_eq_right]

theorem translate_add {p : ℕ} (a b : ZMod p) (M : Finset (Edge p)) :
    translate a (translate b M)=translate (a+b) M := by
  ext x
  simp only [translate,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨e,⟨f,hf,rfl⟩,rfl⟩
    exact ⟨f,hf,(edgeTranslate_add a b f).symm⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨edgeTranslate b e,⟨e,he,rfl⟩,edgeTranslate_add a b e⟩

def perfect {p : ℕ} (M : Finset (Edge p)) : Prop :=
  ∀ v : Vertex p, ∃! e, e∈M ∧ v∈e.val

theorem complete_active (p : ℕ) [Fact p.Prime] :
    LecCross.Act (Subtype.val : Edge p→Sym2 (Vertex p)) univ = univ := by
  ext v
  simp only [LecCross.vertex,mem_univ,true_and,iff_true]
  cases v with
  | none => exact ⟨spoke 0,by simp⟩
  | some x => exact ⟨spoke x,by simp⟩

theorem perfect_iff_pm {p : ℕ} [Fact p.Prime] (M : Finset (Edge p)) :
    perfect M ↔ LecCross.PM Subtype.val univ M := by
  constructor
  · intro h
    refine ⟨subset_univ _,?_,?_⟩
    · intro e he f hf ha
      obtain ⟨hne,v,x,y⟩ := ha
      obtain ⟨w,hw,uniq⟩ := h v
      exact hne ((uniq e ⟨he,x⟩).trans (uniq f ⟨hf,y⟩).symm)
    · intro v _
      exact (h v).exists
  · intro h v
    obtain ⟨e,he,hv⟩ := h.2.2 v (by simp [complete_active])
    exact ⟨e,⟨he,hv⟩,fun f hf => LecCross.pm_one h hf.1 he hf.2 hv⟩

theorem translate_perfect {p : ℕ} (a : ZMod p) {M : Finset (Edge p)} (h : perfect M) :
    perfect (translate a M) := by
  intro v
  obtain ⟨x,rfl⟩ := (vertexTranslate a).surjective v
  obtain ⟨e,⟨he,hx⟩,hn⟩ := h x
  refine ⟨edgeTranslate a e,⟨mem_map.mpr ⟨e,he,rfl⟩,(mem_edgeTranslate a e x).mpr hx⟩,?_⟩
  intro f hf
  obtain ⟨g,hg,rfl⟩ := mem_map.mp hf.1
  exact congrArg (edgeTranslate a) (hn g ⟨hg,(mem_edgeTranslate a g x).mp hf.2⟩)

abbrev F (p : ℕ) [Fact p.Prime] := LecCross.Facts (Subtype.val : Edge p→Sym2 (Vertex p))
    (univ : Finset (Edge p)) p

def fixed {p : ℕ} (T : Finset (Finset (Edge p))) : Prop :=
  ∀ a : ZMod p, T.map (mapEmbedding (edgeTranslate a).toEmbedding).toEmbedding=T

theorem exists_spoke_factor {p : ℕ} [Fact p.Prime] {T : Finset (Finset (Edge p))}
    (hT : T∈F p) (a : ZMod p) : ∃! M, M∈T ∧ spoke a∈M := by
  classical
  have hf := LecCross.facts_iff.mp hT
  have hmem := hf.2.1.symm ▸ (mem_univ (spoke a))
  simp only [Finset.mem_biUnion,id_eq] at hmem
  obtain ⟨M,hM,hsp⟩ := hmem
  refine ⟨M,⟨hM,hsp⟩,?_⟩
  intro N hN
  by_contra hne
  exact Finset.disjoint_left.mp (hf.2.2.2 N hN.1 M hM hne) hN.2 hsp

theorem translate_mem_fixed {p : ℕ} {T : Finset (Finset (Edge p))}
    (h : fixed T) (a : ZMod p) {M : Finset (Edge p)} (hM : M∈T) :
    translate a M∈T := h a ▸ mem_map.mpr ⟨M,hM,rfl⟩

theorem fixed_eq_orbit_of_spoke {p : ℕ} [Fact p.Prime] {T : Finset (Finset (Edge p))}
    (hT : T∈F p) (hf : fixed T) {M : Finset (Edge p)} (hM : M∈T) (hm : spoke 0∈M) :
    T = univ.image (fun a : ZMod p => translate a M) := by
  ext N
  constructor
  · intro hN
    have pm := (perfect_iff_pm N).mpr ((LecCross.facts_iff.mp hT).2.2.1 N hN)
    obtain ⟨e,⟨he,hNone⟩,_⟩ := pm none
    have hs (e : Edge p) (hh : (none:Vertex p) ∈ e.val) : ∃ a : ZMod p,e=spoke a := by
      obtain ⟨v,hv⟩ := Sym2.mem_iff_exists.mp hh
      cases v with
      | none => exact (e.prop (by simp [hv])).elim
      | some a => exact ⟨a,Subtype.ext hv⟩
    obtain ⟨a,rfl⟩ := hs e hNone
    obtain ⟨U,_,unique⟩ := exists_spoke_factor hT a
    have ht : translate a M∈T := translate_mem_fixed hf a hM
    have hsp : spoke a∈translate a M := mem_map.mpr ⟨spoke 0,hm,by simp⟩
    exact mem_image.mpr ⟨a,mem_univ _,(unique _ ⟨ht,hsp⟩).trans (unique _ ⟨hN,he⟩).symm⟩
  · rintro hN
    obtain ⟨a,_,rfl⟩ := mem_image.mp hN
    exact translate_mem_fixed hf a hM


def singleEquiv (p : ℕ) [Fact p.Prime] : Fin (p+1) ≃ Vertex p :=
  finSuccEquivLast.trans (Equiv.optionCongr (ZMod.finEquiv p).toEquiv)

def singleOrder (p : ℕ) [Fact p.Prime] : Fin (p+1) ↪ Vertex p :=
  (singleEquiv p).toEmbedding

@[simp] theorem singleOrder_inf (p : ℕ) [Fact p.Prime] :
    singleOrder p (Fin.last p)=none := by simp [singleOrder,singleEquiv]

@[simp] theorem singleOrder_finite (p : ℕ) [Fact p.Prime] (i : Fin p) :
    singleOrder p i.castSucc=some (ZMod.finEquiv p i) := by simp [singleOrder,singleEquiv]

theorem singleOrder_map (p : ℕ) [Fact p.Prime] : univ.map (singleOrder p)=univ := by
  ext v
  obtain ⟨i,h⟩ := (singleEquiv p).surjective v
  exact iff_of_true (mem_map.mpr ⟨i,mem_univ _, h⟩) (mem_univ _)



end
end StarterSingle
