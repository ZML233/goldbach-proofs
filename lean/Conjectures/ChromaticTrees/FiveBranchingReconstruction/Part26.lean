import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part25
import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part14

/- WeaveLink -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

variable {R : Type} [CommRing R]

namespace Weave
open Jet Multiset

abbrev Family := Multiset Block
abbrev pair (a b : ℕ) : Block := a ::ₘ b ::ₘ 0

def Sized (X : Family) := ∀ L ∈ X, card L = 2

lemma Sized.tail {X : Family} {L : Block} (h : Sized (L ::ₘ X)) : Sized X :=
  fun z hz => h z (mem_cons_of_mem hz)

lemma split_of {a : ℕ} {L : Block} (v : card L = 2) (h : a ∈ L) :
    ∃ b, L = pair a b := by
  obtain ⟨U,rfl⟩ := exists_cons_of_mem h
  rw [card_cons] at v
  obtain ⟨b,e⟩ := card_eq_one.mp (show card U = 1 by omega)
  exact ⟨b,by rw [e]; rfl⟩

lemma find_of {X : Family} {a : ℕ} (h : a ∈ X.sum) : ∃ L ∈ X, a ∈ L := by
  induction X using Multiset.induction_on with
  | empty => simp at h
  | cons L X ih =>
    rw [sum_cons,mem_add] at h
    rcases h with q|q
    · exact ⟨L,mem_cons_self _ _,q⟩
    obtain ⟨B,g,k⟩ := ih q
    exact ⟨B,mem_cons_of_mem g,k⟩

lemma pull {X : Family} {a : ℕ} (s : Sized X) (h : a ∈ X.sum) :
    ∃ b T, X = pair a b ::ₘ T := by
  obtain ⟨L,i,j⟩ := find_of h
  obtain ⟨b,e⟩ := split_of (s L i) j
  rw [e] at i
  exact ⟨b,exists_cons_of_mem i⟩

def Cycle (X Y : Family) := ∃ a b c d e f,
    X = pair a b ::ₘ pair c d ::ₘ pair e f ::ₘ 0 ∧
    Y = pair b c ::ₘ pair d e ::ₘ pair f a ::ₘ 0

set_option maxHeartbeats 1200000 in
lemma link {X Y : Family} (cX : card X=3) (cY : card Y=3)
    (sX : Sized X) (sY : Sized Y) (u : X.sum=Y.sum)
    (n : ∀ L ∈ X, L ∉ Y) : Cycle X Y := by
  obtain ⟨B,hB⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < card Y by omega)
  obtain ⟨R,rfl⟩ := exists_cons_of_mem hB
  obtain ⟨b,c,eB⟩ := card_eq_two.mp (sY B (mem_cons_self _ _))
  change B = pair b c at eB
  subst B
  rw [sum_cons] at u
  obtain ⟨a,T,rfl⟩ := pull sX (a:=b) (by rw [u]; simp [pair])
  have ba : pair b a = pair a b := cons_swap _ _ _
  have ca : c ≠ a := by
    intro e
    subst c
    exact n _ (mem_cons_self _ _) (mem_cons_self _ _)
  simp only [pair,sum_cons,cons_add,zero_add,cons_inj_right] at u
  obtain ⟨d,V,rfl⟩ := pull sX.tail (a:=c) (by
    have j : c ∈ a ::ₘ T.sum := by rw [u]; simp
    exact (mem_cons.mp j).resolve_left ca)
  simp only [card_cons] at cX
  obtain ⟨L,eV⟩ := card_eq_one.mp (show card V=1 by omega)
  change V=L ::ₘ 0 at eV
  subst V
  rw [sum_cons,sum_cons,sum_zero,add_zero] at u
  simp only [pair,cons_add,zero_add,cons_swap a c,cons_inj_right] at u
  obtain ⟨e,W,rfl⟩ := pull sY.tail (a:=d) (by rw [← u]; simp)
  simp only [card_cons] at cY
  obtain ⟨M,eW⟩ := card_eq_one.mp (show card W=1 by omega)
  change W=M ::ₘ 0 at eW
  subst W
  simp only [sum_cons,sum_zero,add_zero,pair,cons_add,zero_add,cons_swap a d,cons_inj_right] at u
  have em : e ∈ L := by
    have j : e ∈ a ::ₘ L := by rw [u]; simp
    rcases mem_cons.mp j with v|v
    · subst e
      rw [cons_inj_right] at u
      subst M
      exact False.elim (n L (by simp) (by simp))
    exact v
  obtain ⟨f,rfl⟩ := split_of (sX _ (by simp)) em
  change a ::ₘ e ::ₘ f ::ₘ 0 = e ::ₘ M at u
  rw [cons_swap a e,cons_inj_right,cons_swap a f] at u
  exact ⟨a,b,c,d,e,f,by rw [ba],by rw [← u]⟩

end Weave

end LeafSplit.Atlas.Gleam
end
