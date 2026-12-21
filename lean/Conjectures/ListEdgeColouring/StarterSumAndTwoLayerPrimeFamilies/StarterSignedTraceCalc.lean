import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterRebuildSigned
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.CompleteTwoLayerSigned
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterMovingSign
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterHEValid

open Finset StarterResearch StarterEquivTransport
open scoped BigOperators Classical

namespace StarterTwoLayer

theorem he_signed_trace_calc (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (Eset : Finset (Fin p)) (hE : Eset.card ≤ p-1)
    (hValid : ∀ F, F ∈ HE2Facts p Eset ∧ familyImage (1,1) F = F ↔ validDiagonalFamily p Eset F)
    (hMoving : ∀ (d : ZMod p) (A B : Finset (Sym2 (Fin (p-1)))),
      isStarter p A → isStarter p B →
      HE2weight p (orbitFamily (anchorPair d A B)) = starterSign p A * starterSign p B) :
    (∑ F ∈ HE2Facts p Eset, if familyImage (1,1) F = F then HE2weight p F else 0) =
      residueFactor p Eset.card * ((p-Eset.card : ℕ) : ℤ) *
        (∑ A ∈ starters p, starterSign p A)^2 := by
  rw [← Finset.sum_filter]
  have hSet : (HE2Facts p Eset).filter (fun F => familyImage (1,1) F = F) =
      univ.filter (validDiagonalFamily p Eset) := by
    ext F
    simpa only [mem_filter,mem_univ,true_and] using hValid F
  rw [hSet]
  exact signed_diagonal_trace_of_moving p hp Eset hE hMoving

theorem fullFacts_HE2Facts_empty (p : ℕ) [Fact p.Prime] :
    HE2Facts p ∅ = fullFacts p := by
  have he : HE2 p ∅ = univ := by
    unfold HE2
    rw [deletedGraph_eq]
    have h0 : deletedEdges p ∅ = ∅ := by
      ext e
      simp [deletedEdges]
    rw [h0,sdiff_empty,Finset.map_univ_equiv]
  simp [HE2Facts,fullFacts,he]

theorem full_signed_trace_calc (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (hValid : ∀ F, F ∈ HE2Facts p ∅ ∧ familyImage (1,1) F = F ↔ validDiagonalFamily p ∅ F)
    (hMoving : ∀ (d : ZMod p) (A B : Finset (Sym2 (Fin (p-1)))),
      isStarter p A → isStarter p B →
      HE2weight p (orbitFamily (anchorPair d A B)) = starterSign p A * starterSign p B) :
    (∑ F ∈ fullFacts p, if familyImage (1,1) F = F then HE2weight p F else 0) =
      (p : ℤ) * (∑ A ∈ starters p, starterSign p A)^2 := by
  have h := he_signed_trace_calc p hp ∅ (by simp) hValid hMoving
  have he : Even (p-1) := by
    obtain ⟨m,hm⟩ := hp
    exact ⟨m,by omega⟩
  have hr : residueFactor p 0 = 1 := by
    dsimp [residueFactor]
    rw [mul_comm,pow_mul,he.neg_one_pow,one_pow]
  rw [fullFacts_HE2Facts_empty p,card_empty,hr,one_mul,Nat.sub_zero] at h
  exact h

theorem he_signed_trace (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (Eset : Finset (Fin p)) (hE : Eset.card ≤ p-1)
    (hValid : ∀ F, F ∈ HE2Facts p Eset ∧ familyImage (1,1) F = F ↔ validDiagonalFamily p Eset F) :
    (∑ F ∈ HE2Facts p Eset, if familyImage (1,1) F = F then HE2weight p F else 0) =
      residueFactor p Eset.card * ((p-Eset.card : ℕ) : ℤ) *
        (∑ A ∈ starters p, starterSign p A)^2 :=
  he_signed_trace_calc p hp Eset hE hValid (fun d A B hA hB => sign_orbit_anchor hp d hA hB)

theorem full_signed_trace (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (hValid : ∀ F, F ∈ HE2Facts p ∅ ∧ familyImage (1,1) F = F ↔ validDiagonalFamily p ∅ F) :
    (∑ F ∈ fullFacts p, if familyImage (1,1) F = F then HE2weight p F else 0) =
      (p : ℤ) * (∑ A ∈ starters p, starterSign p A)^2 :=
  full_signed_trace_calc p hp hValid (fun d A B hA hB => sign_orbit_anchor hp d hA hB)

theorem he_signed_trace_exact (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (Eset : Finset (Fin p)) (hE : Eset.card ≤ p-1) :
    (∑ F ∈ HE2Facts p Eset, if familyImage (1,1) F = F then HE2weight p F else 0) =
      residueFactor p Eset.card * ((p-Eset.card : ℕ) : ℤ) *
        (∑ A ∈ starters p, starterSign p A)^2 :=
  he_signed_trace p hp Eset hE (HE2_fixed_iff_valid p Eset hE)

theorem full_signed_trace_exact (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (∑ F ∈ fullFacts p, if familyImage (1,1) F = F then HE2weight p F else 0) =
      (p : ℤ) * (∑ A ∈ starters p, starterSign p A)^2 :=
  full_signed_trace p hp (HE2_fixed_iff_valid p ∅ (by simp))

end StarterTwoLayer
