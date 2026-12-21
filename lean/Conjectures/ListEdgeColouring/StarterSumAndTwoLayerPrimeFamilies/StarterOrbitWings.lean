import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterOrbitCross
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSingleCompletion

open Finset
open scoped BigOperators Classical

namespace StarterTwoLayer

def center {p : ℕ} (b : Bool) (d : ZMod p) : ZMod p := if b then d else 0

def wingPoint {p : ℕ} [Fact p.Prime] (b : Bool) (d : ZMod p)
    (i : Fin (p-1)) : Vert p := (b, center b d + StarterSingle.nonzeroEmb p i)

theorem wingPoint_injective {p : ℕ} [Fact p.Prime] (b : Bool) (d : ZMod p) :
    Function.Injective (wingPoint b d) := by
  intro i j hij
  exact (StarterSingle.nonzeroEmb p).injective (add_left_cancel (congrArg Prod.snd hij))

theorem wingPoint_avoid {p : ℕ} [Fact p.Prime] (b : Bool) (d : ZMod p) (i : Fin (p-1)) :
    (wingPoint b d i).2 ≠ center b d :=
  fun hn => StarterSingle.nonzeroEmb_ne i (add_left_cancel (hn.trans (add_zero _).symm))

theorem wingPoint_onto {p : ℕ} [Fact p.Prime] (b : Bool) (d : ZMod p) (x : Vert p)
    (hb : x.1 = b) (hx : x.2 ≠ center b d) : ∃ i, wingPoint b d i = x := by
  obtain ⟨i,hi⟩ := StarterSingle.nonzeroEmb_onto (sub_ne_zero.mpr hx)
  exact ⟨i,Prod.ext hb.symm (by change center b d + StarterSingle.nonzeroEmb p i = x.2; rw [hi]; ring)⟩

noncomputable def wing {p : ℕ} [Fact p.Prime] (b : Bool) (d : ZMod p)
    (M : Finset (Edge p)) : Finset (Sym2 (Fin (p-1))) :=
  univ.filter (fun e => ∃ f ∈ M, f.val = e.map (wingPoint b d))

theorem mem_wing {p : ℕ} [Fact p.Prime] {b : Bool} {d : ZMod p} {M : Finset (Edge p)}
    {e : Sym2 (Fin (p-1))} :
    e ∈ wing b d M ↔ ∃ f ∈ M, f.val = e.map (wingPoint b d) := by simp [wing]

theorem cross_is {p : ℕ} {e : Edge p} {x y : Vert p} (he : e.1 = s(x,y)) (hxy : x.1 ≠ y.1) :
    ∃ a d : ZMod p, e = crossEdge a d := by
  cases hx : x.1 <;> cases hy : y.1 <;> simp [hx,hy] at hxy
  · refine ⟨x.2,y.2-x.2, Subtype.ext ?_⟩
    rw [he]
    change s(x,y) = s((false,x.2),(true,x.2+(y.2-x.2)))
    rw [show x.2+(y.2-x.2) = y.2 by ring]
    exact congrArg₂ (fun u v => s(u,v)) (Prod.ext hx rfl) (Prod.ext hy rfl)
  · refine ⟨y.2,x.2-y.2, Subtype.ext ?_⟩
    rw [he]
    change s(x,y) = s((false,y.2),(true,y.2+(x.2-y.2)))
    rw [show y.2+(x.2-y.2) = x.2 by ring]
    exact Sym2.eq_swap.trans (congrArg₂ (fun u v => s(u,v)) (Prod.ext hy rfl) (Prod.ext hx rfl))

theorem anchor_incident {p : ℕ} (b : Bool) (d : ZMod p) :
    (b, center b d) ∈ (crossEdge 0 d).val := by
  cases b
  · exact Sym2.mem_mk_left _ _
  · change (true,d) ∈ s((false,0),(true,0+d))
    rw [zero_add]
    exact Sym2.mem_mk_right _ _

theorem internal_not_anchor {p : ℕ} {u v : Vert p} {e : Edge p} (he : e.1 = s(u,v))
    (hs : u.1 = v.1) (d : ZMod p) : e ≠ crossEdge 0 d := by
  intro hc
  have h := Sym2.eq_iff.mp (he.symm.trans (congrArg Subtype.val hc))
  rcases h with h|h
  · have hh := (congrArg Prod.fst h.1).symm.trans (hs.trans (congrArg Prod.fst h.2))
    exact Bool.false_ne_true hh
  · have hh := (congrArg Prod.fst h.1).symm.trans (hs.trans (congrArg Prod.fst h.2))
    exact Bool.false_ne_true hh.symm

theorem endpoint_avoid_center {p : ℕ} {M : Finset (Edge p)} {e : Edge p}
    (hp : perfect M) {d : ZMod p} (ha : crossEdge 0 d ∈ M) (he : e ∈ M)
    (hne : e ≠ crossEdge 0 d) {x : Vert p} (hx : x ∈ e.val) :
    x.2 ≠ center x.1 d := by
  intro hh
  have h := anchor_incident x.1 d
  have heq : x = (x.1, center x.1 d) := Prod.ext rfl hh
  have h' : x ∈ (crossEdge 0 d).val := heq.symm ▸ h
  exact hne (perfect_edge_unique hp he ha hx h')

theorem wing_perfect_parts {p : ℕ} [Fact p.Prime] (b : Bool) (d : ZMod p)
    {M : Finset (Edge p)} (hM : perfect M) (hanchor : crossEdge 0 d ∈ M)
    (hone : ∀ x t : ZMod p, crossEdge x t ∈ M → x=0 ∧ t=d) :
    (∀ e ∈ wing b d M, ¬ e.IsDiag) ∧
    (∀ e ∈ wing b d M, ∀ f ∈ wing b d M, e ≠ f →
      ∀ i : Fin (p-1), ¬ (i ∈ e ∧ i ∈ f)) ∧
    (∀ i : Fin (p-1), ∃ e ∈ wing b d M, i ∈ e) := by
  refine ⟨?_,?_,?_⟩
  · intro e he hd
    obtain ⟨f,-,hf⟩ := mem_wing.mp he
    exact f.2 (hf.symm ▸ (Sym2.isDiag_map (wingPoint_injective b d)).mpr hd)
  · intro e he f hf hn i hi
    obtain ⟨e',hem,hee⟩ := mem_wing.mp he
    obtain ⟨f',hfm,hff⟩ := mem_wing.mp hf
    have hE : wingPoint b d i ∈ e'.val := hee.symm ▸ Sym2.mem_map.mpr ⟨i,hi.1,rfl⟩
    have hF : wingPoint b d i ∈ f'.val := hff.symm ▸ Sym2.mem_map.mpr ⟨i,hi.2,rfl⟩
    have hEq := perfect_edge_unique hM hem hfm hE hF
    exact hn ((Sym2.map.injective (wingPoint_injective b d))
      (hee.symm.trans ((congrArg Subtype.val hEq).trans hff)))
  · intro i
    let x := wingPoint b d i
    obtain ⟨e,⟨hem,hx⟩,-⟩ := hM x
    obtain ⟨y,hy⟩ := Sym2.mem_iff_exists.mp hx
    have hey : y ∈ e.1 := hy.symm ▸ Sym2.mem_mk_right _ _
    have hne : e ≠ crossEdge 0 d := by
      intro h
      have hh : x ∈ (crossEdge 0 d).val := h ▸ hx
      have he' := perfect_edge_unique hM hem hanchor hx hh
      change x ∈ s((false,0),(true,0+d)) at hh
      rcases Sym2.mem_iff.mp hh with hl|hr
      · have hb : b = false := congrArg Prod.fst hl
        exact wingPoint_avoid b d i ((congrArg Prod.snd hl).trans (by simp [center,hb]))
      · have hb : b = true := congrArg Prod.fst hr
        exact wingPoint_avoid b d i ((congrArg Prod.snd hr).trans (by simp [center,hb]))
    have hsame : x.1 = y.1 := by
      by_contra h
      obtain ⟨a,c,hc⟩ := cross_is hy h
      have hC := hone a c (hc ▸ hem)
      exact hne (by rw [hc,hC.1,hC.2])
    have hyb : y.1 = b := hsame.symm
    obtain ⟨j,hj⟩ := wingPoint_onto b d y hyb (by
      simpa only [hyb] using endpoint_avoid_center hM hanchor hem hne hey)
    refine ⟨s(i,j),mem_wing.mpr ⟨e,hem,?_⟩,Sym2.mem_mk_left _ _⟩
    rw [hy,Sym2.map_mk,hj]

theorem starter_coverage {p : ℕ} [Fact p.Prime] (b : Bool) (d : ZMod p)
    {M : Finset (Edge p)} (hM : perfect M) (hanchor : crossEdge 0 d ∈ M)
    (hcover : ∀ e : Edge p, (∃ x y : ZMod p,e.val = s((b,x),(b,y))) →
      ∃ a : ZMod p, e ∈ diagTranslate a M) :
    ∀ δ : ZMod p, δ ≠ 0 → ∃ i j : Fin (p-1), s(i,j) ∈ wing b d M ∧
      ((i.val+1 : ZMod p)-(j.val+1 : ZMod p)) = δ := by
  intro δ hδ
  let e : Edge p := ⟨s((b,δ),(b,0)), by
    rw [Sym2.mk_isDiag_iff]
    exact fun h => hδ (congrArg Prod.snd h)⟩
  obtain ⟨a,ha⟩ := hcover e ⟨δ,0,rfl⟩
  obtain ⟨f,hfm,hf⟩ := mem_map.mp ha
  let x : Vert p := (b,δ-a)
  let y : Vert p := (b,0-a)
  have hrep : f.1 = s(x,y) := by
    apply Sym2.map.injective (translate (diagonal a)).injective
    change (edgeTranslate (diagonal a) f).1 = _
    change edgeTranslate (diagonal a) f = e at hf
    rw [hf,Sym2.map_mk,diagonal_translate,diagonal_translate]
    change s((b,δ),(b,0)) = s((b,δ-a+a),(b,0-a+a))
    simp
  have hNe := internal_not_anchor hrep (show x.1 = y.1 from rfl) d
  have hX : x ∈ f.1 := hrep.symm ▸ Sym2.mem_mk_left _ _
  have hY : y ∈ f.1 := hrep.symm ▸ Sym2.mem_mk_right _ _
  obtain ⟨i,hi⟩ := wingPoint_onto b d x rfl (endpoint_avoid_center hM hanchor hfm hNe hX)
  obtain ⟨j,hj⟩ := wingPoint_onto b d y rfl (endpoint_avoid_center hM hanchor hfm hNe hY)
  refine ⟨i,j,mem_wing.mpr ⟨f,hfm,?_⟩,?_⟩
  · rwa [Sym2.map_mk,hi,hj]
  · have hi' := congrArg Prod.snd hi
    have hj' := congrArg Prod.snd hj
    change center b d + ((i.val+1 : ℕ) : ZMod p) = δ-a at hi'
    change center b d + ((j.val+1 : ℕ) : ZMod p) = 0-a at hj'
    push_cast at hi' hj'
    linear_combination hi' - hj'

theorem anchored_wing_isStarter {p : ℕ} [Fact p.Prime]
    (b : Bool) (d : ZMod p) {M : Finset (Edge p)}
    (hM : perfect M) (hanchor : crossEdge 0 d ∈ M)
    (hone : ∀ x t : ZMod p, crossEdge x t ∈ M → x=0 ∧ t=d)
    (hcover : ∀ e : Edge p, (∃ x y : ZMod p,e.val = s((b,x),(b,y))) →
      ∃ a : ZMod p, e ∈ diagTranslate a M) :
    StarterResearch.isStarter p (wing b d M) := by
  obtain ⟨ha,hb,hc⟩ := wing_perfect_parts b d hM hanchor hone
  exact ⟨ha,hb,hc,starter_coverage b d hM hanchor hcover⟩

theorem internal_covered_by_moving_orbit {p : ℕ} [Fact p.Prime]
    {M : Finset (Edge p)} {F : Finset (Finset (Edge p))} {S : Finset (Edge p)}
    (hUnion : F.biUnion id = S)
    (hOrbit : ∀ K ∈ F, (∃ d, K = diagonalMatching d) ∨ (∃ a, K = diagTranslate a M))
    (b : Bool) (e : Edge p) (hInner : ∃ x y : ZMod p,e.1 = s((b,x),(b,y)))
    (he : e ∈ S) : ∃ a, e ∈ diagTranslate a M := by
  obtain ⟨K,hK,heK⟩ := mem_biUnion.mp (hUnion.symm ▸ he)
  rcases hOrbit K hK with ⟨d,rfl⟩|⟨a,rfl⟩
  · obtain ⟨x,_,rfl⟩ := mem_image.mp heK
    obtain ⟨u,v,h⟩ := hInner
    have heq := Sym2.eq_iff.mp h
    rcases heq with h|h
    · exact False.elim (Bool.false_ne_true ((congrArg Prod.fst h.1).trans (congrArg Prod.fst h.2).symm))
    · exact False.elim (Bool.false_ne_true ((congrArg Prod.fst h.1).trans (congrArg Prod.fst h.2).symm))
  · exact ⟨a,heK⟩


end StarterTwoLayer
