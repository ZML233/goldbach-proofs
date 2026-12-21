import Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge.Canonical
import Conjectures.ListEdgeColouring.PfaffianDenseRegularParentBridge.PrimeOrders

namespace LECDense
open Finset LecCross
noncomputable section
open Classical

variable {V E : Type} {g : E → Sym2 V} {S T : Finset E} {L : E → Finset ℕ} {k n : ℕ}

theorem all_orders [Fintype E] (hall : EvenOrders) (hg : Loop g) (hn : 2 ≤ n)
    (hr : Reg g S (n-1)) (hV : (Act g S).card = n)
    (hL : Exact S (if Even n then n-1 else n) L) : Sol g S L := by
  split at hL
  · next h => exact hall n hn h V E g hg S L hr hV hL
  next h =>
    let v : V ↪ Option V := Function.Embedding.some
    let A := insert (none : Option V) ((Act g S).map v)
    have hv (x : V) (hx : x ∈ Act g S) : v x ∈ A :=
      mem_insert_of_mem (mem_map.mpr ⟨x,hx,rfl⟩)
    have hc : A.card = n+1 := by
      have hno : none ∉ (Act g S).map v := by
        intro hn
        obtain ⟨x,_,hx⟩ := mem_map.mp hn
        change some x = none at hx
        contradiction
      unfold A
      rw [card_insert_of_notMem hno,card_map,hV]
    have h2 : 2 ≤ A.card := by omega
    have he : Even (n+1) := by
      obtain ⟨a,ha⟩ := Nat.not_even_iff_odd.mp h
      exact ⟨a+1,by omega⟩
    let f := embedEdges v hg hr hv
    have hreg : Reg (inc A) univ (n+1-1) := by rw [← hc];exact inc_reg h2
    have hsize : (Act (inc A) univ).card = n+1 := by rw [inc_act h2,hc]
    have hlist : Exact univ (n+1-1) (lists f L n) := lists_ok f _ hL
    have hs := hall (n+1) (by omega) he _ _ _ (inc_loop A) univ _ hreg hsize hlist
    exact pull (v := v) (hg := hg) (hr := hr) (hv := hv) (fun _ => mem_univ _) hs

theorem match_of_degree_one {I : Finset E} (hi : I ⊆ S)
    (hh : ∀ v ∈ Act g S, (Star g I v).card = 1) : PM g S I := by
  refine ⟨hi,?_,?_⟩
  · rintro e he f hf ⟨hne,v,hv,hw⟩
    exact hne (card_le_one.mp (hh v (vertex.mpr ⟨_,hi he,hv⟩)).le
      e (atStar.mpr ⟨he,hv⟩) f (atStar.mpr ⟨hf,hw⟩))
  intro v hv
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (Star g I v).card by rw [hh _ hv];decide)
  exact ⟨e,atStar.mp he⟩

theorem outside [Fintype E] (s : Finset E) (x : E) (hx : x ∉ s) : x ∈ univ \ s :=
  mem_sdiff.mpr ⟨mem_univ _,hx⟩

theorem six [Fintype E] (hg : Loop g) (hr : Reg g S 4)
    (hV : (Act g S).card = 6) (hL : Exact S 4 L) : Sol g S L := by
  let A := Act g S
  let v := Function.Embedding.refl V
  have hv (x : V) (hx : x ∈ Act g S) : v x ∈ A := hx
  let f := embedEdges v hg hr hv
  let T := S.attach.map f
  have htwo : 2 ≤ A.card := by change 2 ≤ (Act g S).card;omega
  have hreg := inc_reg htwo
  change Reg (inc A) univ ((Act g S).card - 1) at hreg
  rw [hV] at hreg
  have hstar (x : V) (hx : x ∈ A) : (Star (inc A) T x).card = 4 := by
    rw [← degree hr hx]
    symm
    refine card_bij (fun e he => f ⟨e,(atStar.mp he).1⟩) ?_ ?_ ?_
    · intro e he
      refine atStar.mpr ⟨mem_map.mpr ⟨_,mem_attach _ _,rfl⟩,?_⟩
      exact Sym2.mem_map.mpr ⟨x,(atStar.mp he).2,rfl⟩
    · intro e he a ha hfa
      exact congrArg Subtype.val (f.injective hfa)
    intro a ha
    obtain ⟨ha,hxa⟩ := atStar.mp ha
    obtain ⟨e,_,rfl⟩ := mem_map.mp ha
    change x ∈ Sym2.map id (g e.val) at hxa
    exact ⟨e.val,atStar.mpr ⟨e.property,by simpa using hxa⟩,rfl⟩
  let I := (univ : Finset ↥(edges A)) \ T
  have hI : PM (inc A) univ I := by
    apply match_of_degree_one (subset_univ _)
    intro x hx
    have hh : Star (inc A) I x = Star (inc A) univ x \ Star (inc A) T x := by
      ext e
      simp [I]
      tauto
    rw [hh,card_sdiff_of_subset (show Star (inc A) T x ⊆ Star (inc A) univ x from
      fun _ he => atStar.mpr ⟨mem_univ _,(atStar.mp he).2⟩),degree hreg hx,hstar x (by rwa [inc_act htwo] at hx)]
  have hs := remove_six (inc_loop A) hreg (by rw [inc_act htwo];exact hV) hI (lists_ok f _ hL)
  refine pull (v := v) (hg := hg) (hr := hr) (hv := hv) ?_ hs
  intro e
  exact outside I (f e) (fun h => (mem_sdiff.mp h).2 (mem_map.mpr ⟨e,mem_attach _ _,rfl⟩))

end
end LECDense
