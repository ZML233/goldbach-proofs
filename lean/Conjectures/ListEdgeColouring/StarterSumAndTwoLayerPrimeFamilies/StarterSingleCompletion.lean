import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSingleLayer
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterDefinitions

open scoped BigOperators
open Finset

namespace StarterSingle
noncomputable section
open Classical

def nonzeroEmb (p : ℕ) [Fact p.Prime] : Fin (p-1) ↪ ZMod p where
  toFun x := (x.val+1:ℕ)
  inj' := by
    intro x y h
    have hx : x.val+1<p := by have := x.isLt; omega
    have hy : y.val+1<p := by have := y.isLt; omega
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at he
    exact Fin.ext (by omega)

theorem nonzeroEmb_ne {p : ℕ} [Fact p.Prime] (x : Fin (p-1)) : nonzeroEmb p x≠0 := by
  intro h
  have hx : x.val+1<p := by have := x.isLt; omega
  have eq := congrArg ZMod.val h
  change ((x.val+1:ℕ):ZMod p).val = _ at eq
  rw [ZMod.val_natCast_of_lt hx,ZMod.val_zero] at eq
  omega

theorem nonzeroEmb_onto {p : ℕ} [Fact p.Prime] {z : ZMod p} (hz : z≠0) :
    ∃ x,nonzeroEmb p x=z := by
  have za := ZMod.val_pos.mpr hz
  have zb := ZMod.val_lt z
  use ⟨z.val-1,by omega⟩
  change ((z.val-1+1:ℕ):ZMod p)=z
  rw [show z.val-1+1=z.val by omega,ZMod.natCast_zmod_val]

def finVert (p : ℕ) [Fact p.Prime] : Fin (p-1) ↪ Vertex p :=
  (nonzeroEmb p).trans ⟨some,Option.some_injective _⟩

def finPair (p : ℕ) [Fact p.Prime] : Sym2 (Fin (p-1)) ↪ Sym2 (Vertex p) :=
  ⟨Sym2.map (finVert p),(Sym2.map.injective (finVert p).injective)⟩

@[simp] theorem finVert_ne_none {p : ℕ} [Fact p.Prime] (x : Fin (p-1)) : finVert p x≠none := by simp [finVert]

@[simp] theorem finVert_ne_zero {p : ℕ} [Fact p.Prime] (x : Fin (p-1)) : finVert p x≠some 0 := by
  simpa [finVert] using nonzeroEmb_ne x

@[simp] theorem mem_finPair {p : ℕ} [Fact p.Prime] (e : Sym2 (Fin (p-1))) (x : Fin (p-1)) :
    finVert p x∈finPair p e ↔ x∈e := by
  change finVert p x ∈ e.map (finVert p) ↔ _
  rw [Sym2.mem_map]
  exact ⟨fun ⟨y,hy,h⟩ => (finVert p).injective h ▸ hy, fun hx => ⟨x,hx,rfl⟩⟩

theorem finPair_not_spoke {p : ℕ} [Fact p.Prime] (e : Sym2 (Fin (p-1))) (a : ZMod p) :
    finPair p e≠(spoke a).val := by
  intro h
  have hm : (none : Vertex p)∈finPair p e := by simp [h]
  obtain ⟨x,_,hx⟩ := Sym2.mem_map.mp hm
  exact finVert_ne_none x hx

def completeStarter {p : ℕ} [Fact p.Prime] (A : Finset (Sym2 (Fin (p-1)))) : Finset (Edge p) :=
  univ.filter fun e => e=spoke 0 ∨ ∃ f∈A, finPair p f=e.val

@[simp] theorem mem_completeStarter {p : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))} {e : Edge p} :
    e∈completeStarter A ↔ e=spoke 0 ∨ ∃ f∈A, finPair p f=e.val := by simp [completeStarter]

theorem completeStarter_has_spoke {p : ℕ} [Fact p.Prime] (A : Finset (Sym2 (Fin (p-1)))) :
    spoke 0∈completeStarter A := mem_completeStarter.mpr (Or.inl rfl)

theorem completeStarter_spoke_unique {p : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    {a : ZMod p} (h : spoke a∈completeStarter A) : a=0 := by
  rcases mem_completeStarter.mp h with h|⟨f,_,h⟩
  · exact spoke_inj h
  · exact (finPair_not_spoke f a h).elim

theorem completeStarter_perfect {p : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    (hA : StarterResearch.isStarter p A) : perfect (completeStarter A) := by
  have root (v : Vertex p) (hs : v∈(spoke 0).val) : ∃! e, e∈completeStarter A ∧ v∈e.val := by
    refine ⟨spoke 0,⟨completeStarter_has_spoke A,hs⟩,?_⟩
    intro e ⟨he,hv⟩
    rcases mem_completeStarter.mp he with he|⟨f,_,hf⟩
    · exact he
    · have hv' : v∈finPair p f := hf.symm ▸ hv
      change v∈f.map (finVert p) at hv'
      obtain ⟨x,_,xr⟩ := Sym2.mem_map.mp hv'
      rcases (spoke_mem 0 v).mp hs with e|e
      · exact (finVert_ne_none x (xr.trans e)).elim
      · exact (finVert_ne_zero x (xr.trans e)).elim
  intro v
  rcases v with _|z
  · exact root none (by simp)
  · by_cases hz : z=0
    · subst z
      exact root (some 0) (by simp)
    · obtain ⟨x,hx⟩ := nonzeroEmb_onto hz
      have he : finVert p x=some z := congrArg some hx
      rw [← he]
      obtain ⟨f,hf,hx⟩ := hA.2.2.1 x
      let e : Edge p := ⟨finPair p f,notDiag_map (finVert p) _ (hA.1 f hf)⟩
      refine ⟨e,⟨mem_completeStarter.mpr (Or.inr ⟨f,hf,rfl⟩),(mem_finPair f x).2 hx⟩,?_⟩
      intro g ⟨hg,hm⟩
      rcases mem_completeStarter.mp hg with rfl|⟨u,hu,hue⟩
      · simp [spoke_mem,finVert_ne_none,finVert_ne_zero] at hm
      · have xx : x∈u := (mem_finPair u x).mp (hue.symm ▸ hm)
        have ef : u=f := by
          by_contra hn
          exact hA.2.1 u hu f hf hn x ⟨xx,hx⟩
        exact Subtype.ext (hue.symm.trans (congrArg (finPair p) ef))

theorem completeStarter_injective {p : ℕ} [Fact p.Prime]
    {A B : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    (hB : StarterResearch.isStarter p B) (eq : completeStarter A=completeStarter B) : A=B := by
  have sub (A B : Finset (Sym2 (Fin (p-1)))) (hn : StarterResearch.isStarter p A)
      (eq : completeStarter A=completeStarter B) : A⊆B := by
    intro f hf
    let e : Edge p := ⟨finPair p f,notDiag_map (finVert p) f (hn.1 _ hf)⟩
    have ep : e∈completeStarter B := eq ▸ mem_completeStarter.mpr (Or.inr ⟨f,hf,rfl⟩)
    rcases mem_completeStarter.mp ep with hb|⟨g,hg,hge⟩
    · exact (finPair_not_spoke f 0 (congrArg Subtype.val hb)).elim
    · exact (finPair p).injective hge ▸ hg
  exact Subset.antisymm (sub A B hA eq) (sub B A hB eq.symm)


def nonzeroEquiv (p : ℕ) [Fact p.Prime] : Fin (p-1) ≃ {x : ZMod p // x≠0} :=
  Equiv.ofBijective (fun i => ⟨nonzeroEmb p i,nonzeroEmb_ne i⟩) ⟨
    fun i j h => (nonzeroEmb p).injective (congrArg Subtype.val h),
    fun i => by
      obtain ⟨j,hj⟩ := nonzeroEmb_onto i.prop
      exact ⟨j,Subtype.ext hj⟩⟩

theorem exists_mate {p : ℕ} {A : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    (x : Fin (p-1)) : ∃ y, s(x,y)∈A := by
  obtain ⟨e,he,hx⟩ := hA.2.2.1 x
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hx
  exact ⟨y,he⟩

def mate {p : ℕ} {A : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A) (x : Fin (p-1)) :=
  (exists_mate hA x).choose

theorem mate_mem {p : ℕ} {A : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A) (x : Fin (p-1)) :
    s(x,mate hA x)∈A := (exists_mate hA x).choose_spec

theorem mate_eq {p : ℕ} {A : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    {x y : Fin (p-1)} (hxy : s(x,y)∈A) : mate hA x=y := by
  have he : s(x,mate hA x)=s(x,y) := by
    by_contra h
    exact hA.2.1 _ (mate_mem hA x) _ hxy h x ⟨Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩
  rcases Sym2.eq_iff.mp he with h|h
  · exact h.2
  · exact h.2.trans h.1

def orientedDiff {p : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))} (hA : StarterResearch.isStarter p A)
    (x : Fin (p-1)) : {d : ZMod p // d≠0} :=
  ⟨nonzeroEmb p x-nonzeroEmb p (mate hA x),fun h =>
    (hA.1 _ (mate_mem hA x)) (Sym2.mk_isDiag_iff.mpr ((nonzeroEmb p).injective (sub_eq_zero.mp h)))⟩

theorem orientedDiff_injective {p : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    (hA : StarterResearch.isStarter p A) : Function.Injective (orientedDiff hA) := by
  have hs : Function.Surjective (orientedDiff hA) := by
    intro d
    obtain ⟨x,y,hxy,h⟩ := hA.2.2.2 d.val d.prop
    refine ⟨x,Subtype.ext ?_⟩
    change nonzeroEmb p x-nonzeroEmb p (mate hA x)=d.val
    rw [mate_eq hA hxy]
    simpa [nonzeroEmb,Nat.cast_add] using h
  have hcard : Fintype.card (Fin (p-1))=Fintype.card {d : ZMod p // d≠0} := Fintype.card_congr (nonzeroEquiv p)
  exact ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,hcard⟩).1

theorem oriented_pair_unique {p : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    (hA : StarterResearch.isStarter p A) {x y z w : Fin (p-1)}
    (hxy : s(x,y)∈A) (hzw : s(z,w)∈A)
    (h : nonzeroEmb p x-nonzeroEmb p y=nonzeroEmb p z-nonzeroEmb p w) : x=z ∧ y=w := by
  have hx : x=z := orientedDiff_injective hA (Subtype.ext (by
    change nonzeroEmb p x-nonzeroEmb p (mate hA x)=nonzeroEmb p z-nonzeroEmb p (mate hA z)
    rw [mate_eq hA hxy,mate_eq hA hzw,h]))
  subst z
  exact ⟨rfl,(mate_eq hA hxy).symm.trans (mate_eq hA hzw)⟩

theorem translate_complete_mem {p : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    (a : ZMod p) (e : Edge p) :
    e∈translate a (completeStarter A) ↔
      e=spoke a ∨ ∃ x y : Fin (p-1), s(x,y)∈A ∧
        e.val=s(some (a+nonzeroEmb p x),some (a+nonzeroEmb p y)) := by
  constructor
  · intro h
    obtain ⟨f,hf,rfl⟩ := mem_map.mp h
    rcases mem_completeStarter.mp hf with rfl|⟨g,hg,hgf⟩
    · exact Or.inl (by simp)
    · have hh : ∃ i j : Fin (p-1),g=s(i,j) := by
        induction g using Sym2.inductionOn with
        | _ i j => exact ⟨i,j,rfl⟩
      obtain ⟨i,j,rfl⟩ := hh
      refine Or.inr ⟨i,j,hg,?_⟩
      change f.val.map (vertexTranslate a) = _
      rw [← hgf]
      rfl
  · rintro (rfl|⟨x,y,hh,he⟩)
    · exact mem_map.mpr ⟨spoke 0,completeStarter_has_spoke A,by simp⟩
    · have nd : ¬(s(x,y):Sym2 (Fin (p-1))).IsDiag := by
        rw [Sym2.mk_isDiag_iff]; intro h; subst y
        exact e.prop (by simp [he])
      let f : Edge p := ⟨finPair p s(x,y),notDiag_map (finVert p) _ nd⟩
      refine mem_map.mpr ⟨f,mem_completeStarter.mpr (Or.inr ⟨s(x,y),hh,rfl⟩),?_⟩
      exact Subtype.ext he.symm

theorem translates_disjoint {p : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    (hA : StarterResearch.isStarter p A) {a b : ZMod p} (ne : a≠b) :
    Disjoint (translate a (completeStarter A)) (translate b (completeStarter A)) := by
  apply Finset.disjoint_left.mpr
  intro e ha hb
  rcases (translate_complete_mem a e).mp ha with rfl|⟨i,j,hij,ha'⟩
  · rcases (translate_complete_mem b (spoke a)).mp hb with h|⟨x,y,_,eq⟩
    · exact ne (spoke_inj h)
    · simpa [spoke,edge,Sym2.eq_iff] using eq
  · rcases (translate_complete_mem b e).mp hb with h|⟨x,y,hxy,hb'⟩
    · rw [h] at ha'
      simpa [spoke,edge,Sym2.eq_iff] using ha'
    · have hh := Sym2.eq_iff.mp (ha'.symm.trans hb')
      have aux (x y : Fin (p-1)) (hc : s(x,y)∈A)
          (h₁ : a+nonzeroEmb p i=b+nonzeroEmb p x) (h₂ : a+nonzeroEmb p j=b+nonzeroEmb p y) : False := by
        have he : nonzeroEmb p i-nonzeroEmb p j=nonzeroEmb p x-nonzeroEmb p y := by
          calc
            _ = (a+nonzeroEmb p i)-(a+nonzeroEmb p j) := by abel
            _ = _ := by rw [h₁,h₂]; abel
        obtain ⟨rfl,_⟩ := oriented_pair_unique hA hij hc he
        exact ne (add_right_cancel h₁)
      rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact aux x y hxy (Option.some.inj h₁) (Option.some.inj h₂)
      · exact aux y x (Sym2.eq_swap ▸ hxy) (Option.some.inj h₁) (Option.some.inj h₂)

theorem translates_cover {p : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    (hA : StarterResearch.isStarter p A) (e : Edge p) :
    ∃ a : ZMod p,e∈translate a (completeStarter A) := by
  obtain ⟨u,v,hn,he⟩ := LecCross.sympair e.prop
  cases u with
  | none =>
    cases v with
    | none => contradiction
    | some b => exact ⟨b,(translate_complete_mem b e).mpr (Or.inl (Subtype.ext he))⟩
  | some a =>
    cases v with
    | none => exact ⟨a,(translate_complete_mem a e).mpr (Or.inl (Subtype.ext (he.trans Sym2.eq_swap)))⟩
    | some b =>
      have d : a-b≠0 := fun h => hn (congrArg some (sub_eq_zero.mp h))
      obtain ⟨i,j,hd,h⟩ := hA.2.2.2 (a-b) d
      have hh : nonzeroEmb p i-nonzeroEmb p j=a-b := by simpa [nonzeroEmb,Nat.cast_add] using h
      let t := a-nonzeroEmb p i
      have et : t+nonzeroEmb p i=a := by simp [t]
      have et' : t+nonzeroEmb p j=b := by
        apply eq_of_sub_eq_zero
        calc
          _ = (a-b)-(nonzeroEmb p i-nonzeroEmb p j) := by dsimp [t]; abel
          _ = _ := by rw [hh,sub_self]
      exact ⟨t,(translate_complete_mem t e).mpr (Or.inr ⟨i,j,hd,by rw [et,et'];exact he⟩)⟩

def orbitFamily {p : ℕ} [Fact p.Prime] (A : Finset (Sym2 (Fin (p-1)))) : Finset (Finset (Edge p)) :=
  univ.image (fun a : ZMod p => translate a (completeStarter A))

theorem orbitFamily_facts {p : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    (hA : StarterResearch.isStarter p A) : orbitFamily A∈F p := by
  classical
  apply LecCross.facts_iff.mpr
  refine ⟨?_,?_,?_,?_⟩
  · have inj : Function.Injective (fun a : ZMod p => translate a (completeStarter A)) := by
      intro a b h
      change translate a (completeStarter A)=translate b (completeStarter A) at h
      by_contra hn
      have ea : spoke a∈translate a (completeStarter A) := (translate_complete_mem a _).mpr (Or.inl rfl)
      exact disjoint_left.mp (translates_disjoint hA hn) ea (h ▸ ea)
    rw [orbitFamily,card_image_of_injective _ inj,card_univ,ZMod.card]
  · ext e
    simp only [mem_biUnion,id_eq,mem_univ,iff_true]
    obtain ⟨a,ha⟩ := translates_cover hA e
    exact ⟨_,mem_image.mpr ⟨a,mem_univ _,rfl⟩,ha⟩
  · intro M hM
    obtain ⟨a,_,rfl⟩ := mem_image.mp hM
    exact (perfect_iff_pm _).mp (translate_perfect a (completeStarter_perfect hA))
  · intro M hM N hN hn
    obtain ⟨a,_,rfl⟩ := mem_image.mp hM
    obtain ⟨b,_,rfl⟩ := mem_image.mp hN
    exact translates_disjoint hA (fun h => hn (h ▸ rfl))

theorem orbitFamily_fixed {p : ℕ} [Fact p.Prime] (A : Finset (Sym2 (Fin (p-1)))) :
    fixed (orbitFamily A) := by
  intro d
  ext M
  constructor
  · intro h
    obtain ⟨N,hN,rfl⟩ := mem_map.mp h
    obtain ⟨a,_,rfl⟩ := mem_image.mp hN
    change translate d (translate a (completeStarter A))∈orbitFamily A
    rw [translate_add]
    exact mem_image.mpr ⟨d+a,mem_univ _,rfl⟩
  · intro h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    refine mem_map.mpr ⟨translate (a-d) (completeStarter A),mem_image.mpr ⟨a-d,mem_univ _,rfl⟩,?_⟩
    change translate d (translate (a-d) (completeStarter A))=_
    rw [translate_add,show d+(a-d)=a by abel]



theorem local_unique {p : ℕ} {M : Finset (Edge p)} (hM : perfect M)
    {e f : Edge p} (he : e∈M) (hf : f∈M) {v : Vertex p} (hev : v∈e.val) (hfv : v∈f.val) :
    e=f := by
  obtain ⟨g,_,uniq⟩ := hM v
  exact (uniq e ⟨he,hev⟩).trans (uniq f ⟨hf,hfv⟩).symm

theorem finite_edge_of_base {p : ℕ} [Fact p.Prime] {M : Finset (Edge p)} (hM : perfect M)
    (hs : spoke 0∈M) {e : Edge p} (he : e∈M) (ne : e≠spoke 0) :
    ∃ f : Sym2 (Fin (p-1)),finPair p f=e.val := by
  obtain ⟨u,v,_,h⟩ := LecCross.sympair e.prop
  have hvert (w : Vertex p) (hw : w∈e.val) : ∃ x : Fin (p-1),finVert p x=w := by
    have hn : w∉(spoke 0).val := fun hs' => ne (local_unique hM he hs hw hs')
    rw [spoke_mem] at hn
    cases w with
    | none => exact (hn (Or.inl rfl)).elim
    | some x =>
      obtain ⟨i,hi⟩ := nonzeroEmb_onto (fun eq => hn (Or.inr (congrArg some eq)))
      exact ⟨i,congrArg some hi⟩
  obtain ⟨x,ex⟩ := hvert u (h.symm ▸ Sym2.mem_mk_left u v)
  obtain ⟨y,ey⟩ := hvert v (h.symm ▸ Sym2.mem_mk_right u v)
  refine ⟨s(x,y),?_⟩
  change s(finVert p x,finVert p y)=_
  rw [ex,ey,h]

def extractStarter {p : ℕ} [Fact p.Prime] (M : Finset (Edge p)) : Finset (Sym2 (Fin (p-1))) :=
  univ.filter fun f => ∃ e∈M,finPair p f=e.val

@[simp] theorem mem_extractStarter {p : ℕ} [Fact p.Prime] {M : Finset (Edge p)} {f : Sym2 (Fin (p-1))} :
    f∈extractStarter M ↔ ∃ e∈M,finPair p f=e.val := by simp [extractStarter]

theorem complete_extract {p : ℕ} [Fact p.Prime] {M : Finset (Edge p)}
    (hM : perfect M) (hs : spoke 0∈M) : completeStarter (extractStarter M)=M := by
  ext e
  constructor
  · intro h
    rcases mem_completeStarter.mp h with rfl|⟨f,hf,he⟩
    · exact hs
    · obtain ⟨g,hg,hge⟩ := mem_extractStarter.mp hf
      exact (Subtype.ext (hge.symm.trans he) : g=e) ▸ hg
  · intro h
    by_cases h' : e=spoke 0
    · exact mem_completeStarter.mpr (Or.inl h')
    · obtain ⟨f,hf⟩ := finite_edge_of_base hM hs h h'
      exact mem_completeStarter.mpr (Or.inr ⟨f,mem_extractStarter.mpr ⟨e,h,hf⟩,hf⟩)

theorem extract_complete {p : ℕ} [Fact p.Prime] {A : Finset (Sym2 (Fin (p-1)))}
    (ha : StarterResearch.isStarter p A) : extractStarter (completeStarter A)=A := by
  ext f
  constructor
  · intro h
    obtain ⟨e,he,ef⟩ := mem_extractStarter.mp h
    rcases mem_completeStarter.mp he with he|⟨g,hg,ge⟩
    · exact (finPair_not_spoke f 0 (ef.trans (congrArg Subtype.val he))).elim
    · exact (finPair p).injective (ge.trans ef.symm) ▸ hg
  · intro hf
    let e : Edge p := ⟨finPair p f,notDiag_map (finVert p) f (ha.1 f hf)⟩
    exact mem_extractStarter.mpr ⟨e,mem_completeStarter.mpr (Or.inr ⟨f,hf,rfl⟩),rfl⟩

theorem extractStarter_isStarter {p : ℕ} [Fact p.Prime] {T : Finset (Finset (Edge p))}
    (hT : T∈F p) (hf : fixed T) {M : Finset (Edge p)} (hMM : M∈T) (hs : spoke 0∈M) :
    StarterResearch.isStarter p (extractStarter M) := by
  have hM := (perfect_iff_pm M).mpr ((LecCross.facts_iff.mp hT).2.2.1 M hMM)
  refine ⟨?_,?_,?_,?_⟩
  · intro f hf hDiag
    obtain ⟨e,_,he⟩ := mem_extractStarter.mp hf
    apply e.prop
    rw [←he]
    induction f using Sym2.inductionOn with
    | _ x y =>
      have eq := Sym2.mk_isDiag_iff.mp hDiag
      subst y
      exact Sym2.mk_isDiag_iff.mpr rfl
  · intro f hf g hg ne v h
    obtain ⟨e,he,ef⟩ := mem_extractStarter.mp hf
    obtain ⟨e',he',ef'⟩ := mem_extractStarter.mp hg
    have hx := ef ▸ (mem_finPair f v).mpr h.1
    have hy := ef' ▸ (mem_finPair g v).mpr h.2
    have ee := local_unique hM he he' hx hy
    exact ne ((finPair p).injective (ef.trans ((congrArg Subtype.val ee).trans ef'.symm)))
  · intro v
    obtain ⟨e,⟨he,hv⟩,_⟩ := hM (finVert p v)
    have ne : e≠spoke 0 := fun eq =>
      ((spoke_mem 0 _).1 (eq ▸ hv)).elim (finVert_ne_none v) (finVert_ne_zero v)
    obtain ⟨f,hf⟩ := finite_edge_of_base hM hs he ne
    exact ⟨f,mem_extractStarter.mpr ⟨e,he,hf⟩,(mem_finPair f v).1 (hf.symm ▸ hv)⟩
  · intro d hd
    let e : Edge p := edge (u:=some d) (v:=some 0) (fun h => hd (Option.some.inj h))
    have hfam := LecCross.facts_iff.mp hT
    have hmem := hfam.2.1.symm ▸ (mem_univ e)
    simp only [Finset.mem_biUnion,id_eq] at hmem
    obtain ⟨N,hN,he⟩ := hmem
    rw [fixed_eq_orbit_of_spoke hT hf hMM hs] at hN
    obtain ⟨a,_,rfl⟩ := mem_image.mp hN
    rw [← complete_extract hM hs] at he
    rcases (translate_complete_mem a e).mp he with he|⟨x,y,hxy,hv⟩
    · have zz := congrArg Subtype.val he
      simpa [e,edge,spoke,Sym2.eq_iff] using zz
    · have hh : s(some d,some 0)=s(some (a+nonzeroEmb p x),some (a+nonzeroEmb p y)) := hv
      rcases Sym2.eq_iff.mp hh with ⟨h1,h2⟩|⟨h1,h2⟩
      · have hd' := Option.some.inj h1
        have hz := Option.some.inj h2
        refine ⟨x,y,hxy,?_⟩
        change ((x.val:ZMod p)+1)-((y.val:ZMod p)+1)=d
        have ex : nonzeroEmb p x=(x.val:ZMod p)+1 := by simp [nonzeroEmb,Nat.cast_add]
        have ey : nonzeroEmb p y=(y.val:ZMod p)+1 := by simp [nonzeroEmb,Nat.cast_add]
        rw [←ex,←ey,hd']
        linear_combination hz
      · have hd' := Option.some.inj h1
        have hz := Option.some.inj h2
        refine ⟨y,x,Sym2.eq_swap ▸ hxy,?_⟩
        change ((y.val:ZMod p)+1)-((x.val:ZMod p)+1)=d
        have ex : nonzeroEmb p x=(x.val:ZMod p)+1 := by simp [nonzeroEmb,Nat.cast_add]
        have ey : nonzeroEmb p y=(y.val:ZMod p)+1 := by simp [nonzeroEmb,Nat.cast_add]
        rw [←ex,←ey,hd']
        linear_combination hz

theorem orbitFamily_bijective {p : ℕ} [Fact p.Prime] :
    Function.Bijective (fun A : StarterResearch.starters p =>
      (⟨orbitFamily A.val, mem_filter.mpr
        ⟨orbitFamily_facts (StarterResearch.mem_starters.mp A.prop),orbitFamily_fixed A.val⟩⟩ :
      (F p).filter fixed)) := by
  constructor
  · intro A B h
    have hA := StarterResearch.mem_starters.mp A.prop
    have hB := StarterResearch.mem_starters.mp B.prop
    have heq : orbitFamily A.val=orbitFamily B.val := congrArg Subtype.val h
    have a : completeStarter A.val∈orbitFamily A.val := by
      exact mem_image.mpr ⟨0,mem_univ _,translate_zero _⟩
    have b : completeStarter B.val∈orbitFamily B.val := by
      exact mem_image.mpr ⟨0,mem_univ _,translate_zero _⟩
    obtain ⟨M,_,uq⟩ := exists_spoke_factor (orbitFamily_facts hA) 0
    have ha := uq _ ⟨a,completeStarter_has_spoke A.val⟩
    have hb := uq _ ⟨heq.symm ▸ b,completeStarter_has_spoke B.val⟩
    exact Subtype.ext (completeStarter_injective hA hB (ha.trans hb.symm))
  · intro T
    obtain ⟨hT,hf⟩ := mem_filter.mp T.prop
    obtain ⟨M,⟨hM,hsp⟩,_⟩ := exists_spoke_factor hT 0
    have hs := extractStarter_isStarter hT hf hM hsp
    refine ⟨⟨extractStarter M,StarterResearch.mem_starters.mpr hs⟩,Subtype.ext ?_⟩
    change orbitFamily (extractStarter M)=T.val
    unfold orbitFamily
    rw [complete_extract ((perfect_iff_pm M).mpr ((LecCross.facts_iff.mp hT).2.2.1 M hM)) hsp]
    exact (fixed_eq_orbit_of_spoke hT hf hM hsp).symm


end
end StarterSingle
