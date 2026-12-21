import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.TwoLayerNormalizer
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.DeletedGraphRegular

open Finset
open scoped BigOperators Classical
namespace StarterTwoLayer

abbrev edgeEnds (p : ℕ) : Edge p → Sym2 (Vert p) := Subtype.val

theorem full_act (p : ℕ) [NeZero p] :
    LecCross.Act (edgeEnds p) (univ : Finset (Edge p)) = univ := by
  ext x
  constructor
  · exact fun _ => mem_univ _
  · intro _
    let y : Vert p := (!x.1, x.2)
    have hxy : x ≠ y := by
      intro h
      have hh := congrArg Prod.fst h
      cases hx : x.1 <;> simp [y,hx] at hh
    let e : Edge p := ⟨s(x,y), by simpa only [Sym2.mk_isDiag_iff] using hxy⟩
    exact LecCross.vertex.mpr ⟨e, mem_univ e, Sym2.mem_mk_left _ _⟩

theorem full_reg (p : ℕ) [NeZero p] :
    LecCross.Reg (edgeEnds p) (univ : Finset (Edge p)) (2*p-1) := by
  intro e he
  refine ⟨StarterResearch.parallel_single _ he, ?_⟩
  intro v _
  have h := StarterResearch.star_complete v
  simpa [Fintype.card_prod,ZMod.card] using h

noncomputable def fullFacts (p : ℕ) [NeZero p] : Finset (Finset (Finset (Edge p))) :=
  LecCross.Facts (edgeEnds p) univ (2*p-1)

theorem fullFact_pm (p : ℕ) [NeZero p] {F : Finset (Finset (Edge p))}
    (hF : F ∈ fullFacts p) (M : Finset (Edge p)) (hM : M ∈ F) : perfect M := by
  have hm := (LecCross.facts_iff.mp hF).2.2.1 M hM
  intro v
  obtain ⟨e,he,hv⟩ := hm.2.2 v (full_act p ▸ mem_univ v)
  refine ⟨e,⟨he,hv⟩,fun f hf => ?_⟩
  by_contra hn
  exact hm.2.1 f hf.1 e he ⟨hn,v,hf.2,hv⟩

theorem fullFact_card_not_dvd (p : ℕ) [Fact (Nat.Prime p)] {F : Finset (Finset (Edge p))}
    (hF : F ∈ fullFacts p) : ¬p ∣ F.card := by
  have h := (LecCross.facts_iff.mp hF).1
  rw [h]
  intro hd
  have hp := (Fact.out : Nat.Prime p).two_le
  have hz := Nat.dvd_sub (dvd_mul_left p 2) hd
  rw [show 2*p-(2*p-1)=1 by omega,Nat.dvd_one] at hz
  omega

theorem full_signed_transport (p : ℕ) [NeZero p] (ord : Fin (2*p) ↪ Vert p)
    (ho : univ.map ord = univ)
    (a : Equiv.Perm (Vert p)) (b : Equiv.Perm (Edge p))
    (hb : ∀ e : Edge p, (b e).val = e.val.map a)
    (F : Finset (Finset (Edge p))) (hF : F ∈ fullFacts p) :
    b.finsetCongr.finsetCongr F ∈ fullFacts p ∧
      LecCross.factorizationSign (edgeEnds p) ord (b.finsetCongr.finsetCongr F) =
        LecCross.factorizationSign (edgeEnds p) ord F := by
  let ends := edgeEnds p
  let S : Finset (Edge p) := univ
  let o' := ord.trans a.toEmbedding
  have ho₁ : univ.map ord = LecCross.Act ends S := ho.trans (full_act p).symm
  have ho₂ : univ.map o' = LecCross.Act ends S := by
    change univ.map (ord.trans a.toEmbedding) = _
    rw [← Finset.map_map,ho,Finset.map_univ_equiv,full_act p]
  have hl : LecCross.Loop ends := fun e => e.2
  have move : LecCross.Move ends S ord o' b.toEmbedding := by
    refine ⟨Finset.map_univ_equiv b, ?_⟩
    intro e _ i j
    change e.1 = s(ord i,ord j) ↔ (b e).1 = s(a (ord i), a (ord j))
    rw [hb]
    exact ((Sym2.map.injective a.injective).eq_iff :
      Sym2.map a e.val = Sym2.map a (s(ord i,ord j)) ↔ _).symm
  have hf' : b.finsetCongr.finsetCongr F ∈ fullFacts p := by
    change F.map (LecCross.mEmb b.toEmbedding) ∈ _
    have hg := move.facts hl ho₁ ho₂ (2*p-1)
    change (fullFacts p).map (LecCross.mEmb (LecCross.mEmb b.toEmbedding)) = fullFacts p at hg
    rw [← hg]
    exact mem_map.mpr ⟨F,hF,rfl⟩
  refine ⟨hf',?_⟩
  have hmove := move.fs hF
  change LecCross.factorizationSign ends o' (b.finsetCongr.finsetCongr F) = _ at hmove
  obtain ⟨π,hπ⟩ := LecCross.order_perm ho₁ ho₂
  rw [hπ, LecCross.fs_move hl ho₁ π hf',
    LecCross.complete_factor hl ho₁ (full_reg p) ⟨p,by omega⟩,one_mul] at hmove
  exact hmove

theorem full_signed_burnside (p : ℕ) [Fact (Nat.Prime p)] (hp : Odd p)
    (ord : Fin (2*p) ↪ Vert p) (ho : univ.map ord = univ) :
    (LecCross.PF (edgeEnds p) ord univ (2*p-1) : ZMod (p^2)) +
      (((p-1)^2 : ℕ) : ZMod (p^2)) *
        (∑ F ∈ fullFacts p, if familyImage (1,1) F = F then
          (LecCross.factorizationSign (edgeEnds p) ord F : ZMod (p^2)) else 0) = 0 := by
  have h (t : Shift p) (F : Finset (Finset (Edge p))) (hF : F ∈ fullFacts p) :=
    full_signed_transport p ord ho (translate t) (edgeTranslate t) (fun _ => rfl) F hF
  have h' (r : Scales p) (F : Finset (Finset (Edge p))) (hF : F ∈ fullFacts p) :=
    full_signed_transport p ord ho (dilate r) (edgeDilate r) (fun _ => rfl) F hF
  have hh := complete_two_layer_burnside hp (fullFacts p)
    (fun F hF => fullFact_card_not_dvd p hF) (fun F hF => fullFact_pm p hF)
    (fun t F hF => (h t F hF).1) (fun r F hF => (h' r F hF).1)
    (fun F => (LecCross.factorizationSign (edgeEnds p) ord F : ZMod (p^2)))
    (fun t F hF => congrArg (fun z : ℤ => (z : ZMod (p^2))) (h t F hF).2)
    (fun r F hF => congrArg (fun z : ℤ => (z : ZMod (p^2))) (h' r F hF).2)
  simpa only [LecCross.PF,Int.cast_sum, fullFacts] using hh

end StarterTwoLayer
