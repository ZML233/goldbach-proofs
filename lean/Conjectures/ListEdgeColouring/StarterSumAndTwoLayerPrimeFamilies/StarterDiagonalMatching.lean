import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.TwoLayerAxis
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.DeletedGraphRegular

open Finset
open scoped Classical

namespace StarterTwoLayer

def diagonal {p : ℕ} (a : ZMod p) : Shift p := (a,a)

@[simp] theorem diagonal_translate {p : ℕ} (a : ZMod p) (v : Vert p) :
    translate (diagonal a) v = (v.1,v.2+a) := by
  cases v with
  | mk b x => cases b <;> rfl

private theorem two_ne {p : ℕ} [Fact p.Prime] (ho : Odd p) : (2:ZMod p)≠0 := by
  change ((2:ℕ):ZMod p)≠0
  rw [ne_eq,ZMod.natCast_eq_zero_iff]
  intro hd
  have hi := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hj := (Fact.out : Nat.Prime p).two_le
  obtain ⟨m,hm⟩ := ho
  omega

theorem cross_if_diagonal_fixed {p : ℕ} [Fact p.Prime] (ho : Odd p)
    {M : Finset (Edge p)} (hM : perfect M)
    (hFix : ∀ a : ZMod p, M.map (edgeTranslate (diagonal a)).toEmbedding = M)
    {e : Edge p} (he : e∈M) (u v : Vert p) (hu : u∈e.val) (hv : v∈e.val)
    (hne : u≠v) : u.1≠v.1 := by
  intro hSide
  let a := v.2-u.2
  let w : Vert p := (v.1,v.2+a)
  let f := edgeTranslate (diagonal a) e
  have ea : e.val=s(u,v) := (Sym2.mem_and_mem_iff hne).mp ⟨hu,hv⟩
  have tu : translate (diagonal a) u=v := by
    rw [diagonal_translate]
    refine Prod.ext (show u.1=v.1 from hSide) ?_
    dsimp [a]
    abel
  have ef : f.val=s(v,w) := by
    change e.val.map (translate (diagonal a))=_
    rw [ea,Sym2.map_mk,tu,diagonal_translate]
  have hf : f∈M := hFix a ▸ mem_map.mpr ⟨e,he,rfl⟩
  have hv' : v∈f.val := ef.symm ▸ Sym2.mem_mk_left _ _
  have feq := perfect_edge_unique hM hf he hv' hv
  have eW : s(v,w)=s(v,u) := ef.symm.trans ((congrArg Subtype.val feq).trans (ea.trans Sym2.eq_swap))
  have hW := congrArg Prod.snd (Sym2.congr_right.mp eW)
  change v.2+(v.2-u.2)=u.2 at hW
  have hd : (2:ZMod p)*(v.2-u.2)=0 := by linear_combination hW
  have hzero := (mul_eq_zero.mp hd).resolve_left (two_ne ho)
  exact hne (Prod.ext hSide (sub_eq_zero.mp hzero).symm)

def crossEdge {p : ℕ} (x d : ZMod p) : Edge p :=
  ⟨s((false,x),(true,x+d)),by
    rw [Sym2.mk_isDiag_iff]
    intro h
    exact Bool.false_ne_true (congrArg Prod.fst h)⟩

noncomputable def diagonalMatching {p : ℕ} [NeZero p] (d : ZMod p) : Finset (Edge p) :=
  (univ : Finset (ZMod p)).image (fun x=>crossEdge x d)

private theorem false_left {p : ℕ} {x d u : ZMod p}
    (h : (false,u)∈(crossEdge x d).val) : u=x := by
  change (false,u) ∈ s((false,x),(true,x+d)) at h
  rcases Sym2.mem_iff.mp h with ha|ha
  · exact congrArg Prod.snd ha
  · exact False.elim (Bool.false_ne_true (congrArg Prod.fst ha))

private theorem true_right {p : ℕ} {x d u : ZMod p}
    (h : (true,u)∈(crossEdge x d).val) : u=x+d := by
  change (true,u) ∈ s((false,x),(true,x+d)) at h
  rcases Sym2.mem_iff.mp h with ha|ha
  · exact False.elim (Bool.false_ne_true (congrArg Prod.fst ha).symm)
  · exact congrArg Prod.snd ha

theorem diagonalMatching_perfect {p : ℕ} [NeZero p] (d : ZMod p) :
    perfect (diagonalMatching d) := by
  classical
  rintro ⟨b,u⟩
  cases b
  · refine ⟨crossEdge u d, ⟨mem_image.mpr ⟨u,mem_univ _,rfl⟩,Sym2.mem_mk_left _ _⟩,?_⟩
    intro e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he.1
    rw [false_left he.2]
  · have hx : u=(u-d)+d := (sub_add_cancel _ _).symm
    refine ⟨crossEdge (u-d) d, ⟨mem_image.mpr ⟨u-d,mem_univ _,rfl⟩,?_⟩,?_⟩
    · apply Sym2.mem_iff.mpr
      exact Or.inr (Prod.ext rfl hx)
    · intro e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he.1
      have hh := sub_eq_iff_eq_add.mpr (true_right he.2)
      rw [hh]

@[simp] theorem edgeTranslate_diagonal_cross {p : ℕ} (a x d : ZMod p) :
    edgeTranslate (diagonal a) (crossEdge x d)=crossEdge (x+a) d := by
  apply Subtype.ext
  change (s((false,x),(true,x+d)) : Sym2 (Vert p)).map (translate (diagonal a)) = _
  rw [Sym2.map_mk,diagonal_translate,diagonal_translate]
  change s((false,x+a),(true,x+d+a)) = s((false,x+a),(true,x+a+d))
  rw [show x+d+a=x+a+d by abel]

theorem diagonalMatching_fixed {p : ℕ} [NeZero p] (d a : ZMod p) :
    (diagonalMatching d).map (edgeTranslate (diagonal a)).toEmbedding=diagonalMatching d := by
  classical
  ext e
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    exact mem_image.mpr ⟨x+a,mem_univ _,edgeTranslate_diagonal_cross _ _ _ |>.symm⟩
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    refine mem_map.mpr ⟨crossEdge (x-a) d,mem_image.mpr ⟨x-a,mem_univ _,rfl⟩,?_⟩
    change edgeTranslate (diagonal a) (crossEdge (x-a) d)=crossEdge x d
    rw [edgeTranslate_diagonal_cross,sub_add_cancel]

theorem diagonalMatching_injective {p : ℕ} [NeZero p] :
    Function.Injective (diagonalMatching (p:=p)) := by
  intro d d' h
  have he : crossEdge 0 d∈diagonalMatching d' := h ▸ mem_image.mpr ⟨0,mem_univ _,rfl⟩
  obtain ⟨x,_,hx⟩ := mem_image.mp he
  have hl : (false,(0:ZMod p))∈(crossEdge x d').val := hx.symm ▸ Sym2.mem_mk_left _ _
  have hx0 := (false_left hl).symm
  subst x
  have heq := Sym2.congr_right.mp (congrArg Subtype.val hx)
  simpa using (congrArg Prod.snd heq).symm

theorem diagonal_fixed_classification {p : ℕ} [Fact p.Prime] (ho : Odd p)
    {M : Finset (Edge p)} (hM : perfect M)
    (hFix : ∀ a : ZMod p, M.map (edgeTranslate (diagonal a)).toEmbedding = M) :
    ∃! d : ZMod p, M=diagonalMatching d := by
  classical
  obtain ⟨e, ⟨he,hu⟩,_⟩ := hM (false,0)
  obtain ⟨v,ev⟩ := Sym2.mem_iff_exists.mp hu
  have hv : v∈e.val := ev.symm ▸ Sym2.mem_mk_right _ _
  have hne : (false,(0:ZMod p))≠v := by
    intro h
    apply e.2
    rw [ev,h]
    simp
  have ht := cross_if_diagonal_fixed ho hM hFix he _ _ hu hv hne
  have hv1 : v.1=true := by
    cases h : v.1 <;> simp [h] at ht ⊢
  let d := v.2
  have ed : e=crossEdge 0 d := by
    apply Subtype.ext
    rw [ev]
    have hx : v=(true,0+d) := Prod.ext hv1 (by simp [d])
    rw [hx]
    rfl
  have contained : diagonalMatching d ⊆ M := by
    intro f hf
    obtain ⟨x,_,rfl⟩ := mem_image.mp hf
    have hs : edgeTranslate (diagonal x) e∈M :=
      hFix x ▸ mem_map.mpr ⟨e,he,rfl⟩
    rw [ed,edgeTranslate_diagonal_cross,zero_add] at hs
    exact hs
  have back : M⊆diagonalMatching d := by
    intro f hf
    obtain ⟨z,w,ne,hrep⟩ := LecCross.sympair f.2
    have hz : z∈f.val := hrep.symm ▸ Sym2.mem_mk_left _ _
    have hw : w∈f.val := hrep.symm ▸ Sym2.mem_mk_right _ _
    have hh := cross_if_diagonal_fixed ho hM hFix hf z w hz hw ne
    have H : ∃ x : ZMod p, (false,x)∈f.val := by
      rcases z with ⟨b,x⟩
      rcases w with ⟨c,y⟩
      cases b <;> cases c <;> simp_all

    obtain ⟨x,hx⟩ := H
    have hxM : crossEdge x d∈diagonalMatching d := mem_image.mpr ⟨x,mem_univ _,rfl⟩
    have htM := contained hxM
    have hf' := perfect_edge_unique hM hf htM hx (Sym2.mem_mk_left _ _)
    exact hf' ▸ hxM
  have eq : M=diagonalMatching d := subset_antisymm back contained
  exact ⟨d,eq,fun e he=>diagonalMatching_injective (he.symm.trans eq)⟩

private theorem crossEdge_diff {p : ℕ} {x y d f : ZMod p}
    (he : crossEdge x d=crossEdge y f) : d=f := by
  have hx0 : (false,x)∈(crossEdge x d).val := Sym2.mem_mk_left _ _
  have hx1 : (false,x)∈(crossEdge y f).val := he ▸ hx0
  have hx : x=y := false_left hx1
  subst y
  have hs := Sym2.congr_right.mp (congrArg Subtype.val he)
  exact add_left_cancel (congrArg Prod.snd hs)

theorem equiv_horizontal {p : ℕ} [NeZero p] (x f : Fin p) :
    StarterResearch.edgeEquiv p (StarterResearch.horizontal p x f) =
      crossEdge (ZMod.finEquiv p x) (ZMod.finEquiv p f) :=
  Subtype.ext (StarterResearch.edgeEquiv_horizontal x f)

theorem surviving_edge_iff (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) (x d : ZMod p) :
    crossEdge x d ∈ (StarterResearch.deletedGraph p Eset).map (StarterResearch.edgeEquiv p).toEmbedding ↔
      d∉Eset.image (ZMod.finEquiv p) := by
  classical
  let g := StarterResearch.edgeEquiv p
  rw [StarterResearch.deletedGraph_eq]
  constructor
  · intro hu hd
    obtain ⟨e,he,ee⟩ := mem_map.mp hu
    obtain ⟨f,hf,hfd⟩ := mem_image.mp hd
    let i := (ZMod.finEquiv p).symm x
    have hf2 : g (StarterResearch.horizontal p i f)=crossEdge x d := by
      rw [equiv_horizontal,hfd]
      simp [i]
    have e' : e=StarterResearch.horizontal p i f := g.injective (ee.trans hf2.symm)
    have hen : e∈StarterResearch.deletedEdges p Eset := by
      rw [StarterResearch.deletedEdges]
      exact mem_filter.mpr ⟨mem_univ _,⟨i,f,hf,e'⟩⟩
    exact (mem_sdiff.mp he).2 hen
  · intro hd
    let e := g.symm (crossEdge x d)
    have ee : g e=crossEdge x d := by simp [e]
    refine mem_map.mpr ⟨e,mem_sdiff.mpr ⟨mem_univ _,?_⟩,ee⟩
    intro he
    obtain ⟨i,f,hf,eh⟩ := (mem_filter.mp he).2
    rw [eh,equiv_horizontal] at ee
    exact hd (mem_image.mpr ⟨f,hf,crossEdge_diff ee⟩)

theorem diagonal_survives_iff (p : ℕ) [Fact p.Prime] (Eset : Finset (Fin p)) (d : ZMod p) :
    diagonalMatching d ⊆ (StarterResearch.deletedGraph p Eset).map (StarterResearch.edgeEquiv p).toEmbedding ↔
      d∉Eset.image (ZMod.finEquiv p) := by
  constructor
  · intro h
    exact (surviving_edge_iff p Eset 0 d).mp (h (mem_image.mpr ⟨0,mem_univ _,rfl⟩))
  · intro h e he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact (surviving_edge_iff p Eset x d).mpr h

theorem diagonal_fixed_factors_card (p : ℕ) [Fact p.Prime] (ho : Odd p)
    (Eset : Finset (Fin p)) (F : Finset (Finset (Edge p)))
    (hAll : ∀ M∈F, perfect M ∧
      M⊆(StarterResearch.deletedGraph p Eset).map (StarterResearch.edgeEquiv p).toEmbedding) :
    (F.filter (fun M=>∀ a : ZMod p,
      M.map (edgeTranslate (diagonal a)).toEmbedding = M)).card ≤ p-Eset.card := by
  classical
  let avail : Finset (ZMod p) := univ \ Eset.image (ZMod.finEquiv p)
  have sub : F.filter (fun M=>∀ a : ZMod p,
      M.map (edgeTranslate (diagonal a)).toEmbedding = M) ⊆ avail.image diagonalMatching := by
    intro M hM
    obtain ⟨hm,hf⟩ := mem_filter.mp hM
    obtain ⟨d,eq,_⟩ := diagonal_fixed_classification ho (hAll M hm).1 hf
    have hs := (hAll M hm).2
    rw [eq] at hs
    have hd := (diagonal_survives_iff p Eset d).mp hs
    exact mem_image.mpr ⟨d,mem_sdiff.mpr ⟨mem_univ _,hd⟩,eq.symm⟩
  have h := card_le_card sub
  rw [card_image_of_injective _ diagonalMatching_injective] at h
  unfold avail at h
  rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,
    card_image_of_injective _ (ZMod.finEquiv p).injective] at h
  exact h

/-- A fixed factorization with at most p−r individually fixed matching
factors has exactly p−1−r such factors and one nontrivial orbit. -/
theorem forced_factor_card {p r fixed orbits : ℕ} (hp : 1 < p) (hr : r ≤ p-1)
    (cap : fixed ≤ p-r) (sz : fixed+p*orbits=2*p-1-r) :
    fixed=p-1-r ∧ orbits=1 := by
  have ho : 1 ≤ orbits := by
    by_contra! hn
    have h0 : orbits=0 := by omega
    rw [h0,mul_zero,add_zero] at sz
    omega
  have ho' : orbits ≤ 1 := by
    by_contra! hn
    have hz := Nat.mul_le_mul_left p (show 2 ≤ orbits by omega)
    omega
  have he : orbits=1 := by omega
  rw [he,mul_one] at sz
  omega

end StarterTwoLayer
