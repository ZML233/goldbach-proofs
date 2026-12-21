import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.CompleteGraphTransfer
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterHEDiagonalSign

open Finset
open scoped BigOperators Classical

namespace StarterEquivTransport

section General
variable {V W E D : Type} {n k : ℕ}
variable (ve : V ≃ W) (ee : E ≃ D)
variable (g : E→Sym2 V) (h : D→Sym2 W)
variable (compat : ∀e : E,h (ee e)=(g e).map ve)
include compat

theorem incident (x : E) (v : V) : ve v∈h (ee x) ↔ v∈g x := by
  rw [compat,Sym2.mem_map]
  exact ⟨fun ⟨u,hu,eq⟩ => ve.injective eq ▸ hu,fun hu=>⟨v,hu,rfl⟩⟩

theorem act_iff (S : Finset E) (v : V) :
    ve v∈LecCross.Act h (S.map ee.toEmbedding) ↔ v∈LecCross.Act g S := by
  rw [LecCross.vertex,LecCross.vertex]
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    exact ⟨f,hf,(incident ve ee g h compat f v).mp hv⟩
  · rintro ⟨f,hf,hv⟩
    exact ⟨ee f,mem_map.mpr ⟨f,hf,rfl⟩,(incident ve ee g h compat f v).mpr hv⟩

theorem adj_iff (x y : E) :
    LecCross.Adj h (ee x) (ee y) ↔ LecCross.Adj g x y := by
  constructor
  · rintro ⟨ne,v,hv,hw⟩
    obtain ⟨u,rfl⟩ := ve.surjective v
    exact ⟨fun h=>ne (congrArg ee h),u,(incident ve ee g h compat x u).mp hv,
      (incident ve ee g h compat y u).mp hw⟩
  · rintro ⟨ne,u,hu,hv⟩
    exact ⟨ee.injective.ne ne,ve u,(incident ve ee g h compat x u).mpr hu,
      (incident ve ee g h compat y u).mpr hv⟩

theorem pm_iff (S M : Finset E) :
    LecCross.PM h (S.map ee.toEmbedding) (M.map ee.toEmbedding) ↔ LecCross.PM g S M := by
  classical
  constructor
  · intro hm
    refine ⟨map_subset_map.mp hm.1,?_,?_⟩
    · intro x hx y hy n
      exact hm.2.1 (ee x) (mem_map.mpr ⟨x,hx,rfl⟩) (ee y) (mem_map.mpr ⟨y,hy,rfl⟩)
        ((adj_iff ve ee g h compat x y).mpr n)
    · intro v hv
      obtain ⟨f,hf,hv'⟩ := hm.2.2 (ve v) ((act_iff ve ee g h compat S v).mpr hv)
      obtain ⟨e,he,rfl⟩ := mem_map.mp hf
      exact ⟨e,he,(incident ve ee g h compat e v).mp hv'⟩
  · intro hm
    refine ⟨map_subset_map.mpr hm.1,?_,?_⟩
    · intro x hx y hy
      obtain ⟨e,he,rfl⟩ := mem_map.mp hx
      obtain ⟨f,hf,rfl⟩ := mem_map.mp hy
      exact fun hh=>hm.2.1 e he f hf ((adj_iff ve ee g h compat e f).mp hh)
    · intro v hv
      obtain ⟨u,rfl⟩ := ve.surjective v
      obtain ⟨e,he,hu⟩ := hm.2.2 u ((act_iff ve ee g h compat S u).mp hv)
      exact ⟨ee e,mem_map.mpr ⟨e,he,rfl⟩,(incident ve ee g h compat e u).mpr hu⟩

theorem facts_iff [Fintype E] [Fintype D] (S : Finset E) (F : Finset (Finset E)) :
    ee.finsetCongr.finsetCongr F ∈ LecCross.Facts h (S.map ee.toEmbedding) k ↔
      F∈LecCross.Facts g S k := by
  classical
  change F.map ((mapEmbedding ee.toEmbedding).toEmbedding)∈_ ↔ _
  rw [LecCross.facts_iff,LecCross.facts_iff,card_map]
  change _ ∧ (F.map (mapEmbedding ee.toEmbedding).toEmbedding).biUnion id=S.map ee.toEmbedding ∧ _ ↔ _
  rw [StarterComplete.map_family_union,map_inj]
  constructor
  · rintro ⟨hc,hu,hm,hd⟩
    refine ⟨hc,hu,?_,?_⟩
    · intro M hM
      exact (pm_iff ve ee g h compat S M).mp
        (hm _ (mem_map.mpr ⟨M,hM,rfl⟩))
    · intro M hM N hN hn
      exact (disjoint_map _).mp (hd _ (mem_map.mpr ⟨M,hM,rfl⟩)
        _ (mem_map.mpr ⟨N,hN,rfl⟩) (fun he=>hn (map_inj.mp he)))
  · rintro ⟨hc,hu,hm,hd⟩
    refine ⟨hc,hu,?_,?_⟩
    · intro M hM
      obtain ⟨N,hN,rfl⟩ := mem_map.mp hM
      exact (pm_iff ve ee g h compat S N).mpr (hm N hN)
    · intro M hM N hN hn
      obtain ⟨A,hA,rfl⟩ := mem_map.mp hM
      obtain ⟨B,hB,rfl⟩ := mem_map.mp hN
      exact (disjoint_map _).mpr (hd A hA B hB (fun he=>hn (congrArg ((mapEmbedding ee.toEmbedding).toEmbedding) he)))

theorem facts_map [Fintype E] [Fintype D] (S : Finset E) :
    (LecCross.Facts g S k).map ee.finsetCongr.finsetCongr.toEmbedding =
      LecCross.Facts h (S.map ee.toEmbedding) k := by
  classical
  ext T
  obtain ⟨F,rfl⟩ := ee.finsetCongr.finsetCongr.surjective T
  change ee.finsetCongr.finsetCongr.toEmbedding F ∈ _ ↔ _
  rw [mem_map',facts_iff ve ee g h compat]

theorem cross_iff (ord : Fin n ↪ V) (P : Finset E) :
    LecCross.Cross h (ord.trans ve.toEmbedding) (P.map ee.toEmbedding) ↔ LecCross.Cross g ord P := by
  have eq (e : E) (i j : Fin n) :
      h (ee e)=s(ve (ord i),ve (ord j)) ↔ g e=s(ord i,ord j) := by
    rw [compat,←Sym2.map_mk]
    exact (Sym2.map.injective ve.injective).eq_iff
  constructor
  · rintro ⟨a,b,c,d,h₁,h₂,h₃,x,hx,y,hy,he,hf⟩
    obtain ⟨e,he',rfl⟩ := mem_map.mp hx
    obtain ⟨f,hf',rfl⟩ := mem_map.mp hy
    exact ⟨a,b,c,d,h₁,h₂,h₃,e,he',f,hf',(eq e a c).mp he,(eq f b d).mp hf⟩
  · rintro ⟨a,b,c,d,h₁,h₂,h₃,e,he,f,hf,he',hf'⟩
    exact ⟨a,b,c,d,h₁,h₂,h₃,ee e,mem_map.mpr ⟨e,he,rfl⟩,ee f,mem_map.mpr ⟨f,hf,rfl⟩,
      (eq e a c).mpr he',(eq f b d).mpr hf'⟩

theorem MS_map (ord : Fin n ↪ V) (M : Finset E) :
    LecCross.MS h (ord.trans ve.toEmbedding) (M.map ee.toEmbedding)=LecCross.MS g ord M := by
  classical
  unfold LecCross.MS
  congr 1
  rw [Finset.powersetCard_map,Finset.filter_map,card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro P _
  exact cross_iff ve ee g h compat ord P

theorem FS_map (ord : Fin n ↪ V) (F : Finset (Finset E)) :
    LecCross.factorizationSign h (ord.trans ve.toEmbedding) (ee.finsetCongr.finsetCongr F)=
      LecCross.factorizationSign g ord F := by
  unfold LecCross.factorizationSign
  change (∏ M∈F.map ee.finsetCongr.toEmbedding,LecCross.MS h (ord.trans ve.toEmbedding) M)=_
  rw [prod_map]
  exact prod_congr rfl fun M _=>MS_map ve ee g h compat ord M

theorem PF_map [Fintype E] [Fintype D] (ord : Fin n ↪ V) (S : Finset E) (k : ℕ) :
    LecCross.PF h (ord.trans ve.toEmbedding) (S.map ee.toEmbedding) k = LecCross.PF g ord S k := by
  unfold LecCross.PF
  rw [←facts_map ve ee g h compat,sum_map]
  exact sum_congr rfl fun F _=>FS_map ve ee g h compat ord F
end General

open StarterResearch StarterTwoLayer

noncomputable abbrev HE2 (p : ℕ) [Fact p.Prime] (D : Finset (Fin p)) :
    Finset (StarterTwoLayer.Edge p) := (deletedGraph p D).map (edgeEquiv p).toEmbedding

theorem HE2_PF (p : ℕ) [Fact p.Prime] (D : Finset (Fin p)) :
    LecCross.PF (Subtype.val : StarterTwoLayer.Edge p→Sym2 (StarterTwoLayer.Vert p))
      (finToLayers p).toEmbedding (HE2 p D) (2*p-1-D.card)=
    LecCross.PF (feEnds p) (feOrd p) (deletedGraph p D) (2*p-1-D.card) :=
  PF_map (finToLayers p) (edgeEquiv p) (feEnds p) Subtype.val (fun _=>rfl)
    (feOrd p) (deletedGraph p D) _


end StarterEquivTransport
