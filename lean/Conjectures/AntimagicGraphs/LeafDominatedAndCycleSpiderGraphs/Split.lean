import Conjectures.AntimagicGraphs.CaterpillarsSpidersAndEvenPathTrees

open SimpleGraph Finset AntimagicCSE

namespace LeafCyclePeel
variable {V : Type} (G : SimpleGraph V) (c z : V)

def split : SimpleGraph (Option V) where
  Adj a b := match a,b with
    | some x,some y => G.Adj x y ∧ s(x,y)≠s(c,z)
    | none,some y => y=z
    | some x,none => x=z
    | none,none => False
  symm := ⟨by
    rintro (_|x) (_|y) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,fun e=>h.2 (Sym2.eq_swap.trans e)⟩⟩
  loopless := ⟨by rintro (_|x) h; exact h; exact G.loopless.irrefl _ h.1⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
open scoped Classical
noncomputable section
def liftEdge (e:Sym2 V) : Sym2 (Option V) :=
  if e=s(c,z) then s(none,some z) else Sym2.map some e
omit [Fintype V] in
lemma lower_lift (e:Sym2 V) : Sym2.map (fun w:Option V=>w.getD c) (liftEdge c z e)=e := by
  classical
  by_cases h:e=s(c,z)
  · subst e; simp [liftEdge]
  · simp [liftEdge,h,Sym2.map_map,Function.comp_def]
omit [Fintype V] in
lemma lift_inj : Function.Injective (liftEdge c z) :=
  fun e f h => (lower_lift c z e).symm.trans ((congrArg _ h).trans (lower_lift c z f))

lemma lift_mem {e} (he:e∈G.edgeSet) : liftEdge c z e∈(split G c z).edgeSet := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    by_cases h:s(x,y)=s(c,z)
    · rw [liftEdge,if_pos h];exact rfl
    · rw [liftEdge,if_neg h];exact ⟨he,h⟩

lemma lift_onto (hc:G.Adj c z) {e} (he:e∈(split G c z).edgeSet) :
    ∃ h∈G.edgeSet,liftEdge c z h=e := by
  classical
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with _|x <;> rcases y with _|y
    · exact False.elim he
    · change y=z at he;subst y;exact ⟨s(c,z),hc,by simp [liftEdge]⟩
    · change x=z at he;subst x;exact ⟨s(c,z),hc,by simp [liftEdge,Sym2.eq_swap]⟩
    · change G.Adj x y ∧ s(x,y)≠s(c,z) at he
      exact ⟨s(x,y),he.1,by simp [liftEdge,he.2]⟩

omit [Fintype V] in
lemma mem_lift {x:V} {e:Sym2 V} (h:some x∈liftEdge c z e) : x∈e := by
  rw [←lower_lift c z e]
  exact Sym2.mem_map.mpr ⟨some x,h,rfl⟩
omit [Fintype V] in
lemma mem_lift' {x:V} {e:Sym2 V} (ne:x≠c) (h:x∈e) : some x∈liftEdge c z e := by
  by_cases eq:e=s(c,z)
  · subst e;rw [liftEdge,if_pos rfl,Sym2.mem_iff]
    exact Or.inr (congrArg some ((Sym2.mem_iff.mp h).resolve_left ne))
  · rw [liftEdge,if_neg eq];exact Sym2.mem_map.mpr ⟨x,h,rfl⟩

theorem fold_label (hc:G.Adj c z)
    (f:Sym2 (Option V)→ℕ) (good:IsStrongLabel (split G c z) f)
    (peak:∀w,w≠some c→vsum (split G c z) f w < vsum (split G c z) f (some c)) :
    IsAntimagicG G := by
  classical
  let H:=split G c z
  let lift:=liftEdge c z
  have eqE : G.edgeFinset.image lift = H.edgeFinset := by
    ext e
    constructor
    · intro h;obtain ⟨a,ha,rfl⟩:=mem_image.mp h
      exact SimpleGraph.mem_edgeFinset.mpr (lift_mem G c z (SimpleGraph.mem_edgeFinset.mp ha))
    · intro h;obtain ⟨a,ha,eq⟩:=lift_onto G c z hc (SimpleGraph.mem_edgeFinset.mp h)
      exact mem_image.mpr ⟨a,SimpleGraph.mem_edgeFinset.mpr ha,eq⟩
  have card : G.edgeFinset.card=H.edgeFinset.card := by rw [←eqE,card_image_of_injective _ (lift_inj c z)]
  let F := f ∘ lift
  have sub (x:V) : H.incidenceFinset (some x) ⊆ (G.incidenceFinset x).image lift := by
    intro y hy
    obtain ⟨he,hm⟩:=SimpleGraph.mem_incidenceFinset.mp hy
    obtain ⟨a,ha,rfl⟩:=lift_onto G c z hc he
    exact mem_image.mpr ⟨a,SimpleGraph.mem_incidenceFinset.mpr ⟨ha,mem_lift c z hm⟩,rfl⟩
  have le (x:V) : vsum H f (some x) ≤ vsum G F x := by
    calc
      _ ≤ ∑ e ∈ (G.incidenceFinset x).image lift,f e := Finset.sum_le_sum_of_subset (sub x)
      _ = _ := Finset.sum_image (lift_inj c z).injOn
  have eq (x:V) (ne:x≠c) : vsum G F x=vsum H f (some x) := by
    have e : (G.incidenceFinset x).image lift=H.incidenceFinset (some x) := by
      apply Subset.antisymm _ (sub x)
      intro y hy;obtain ⟨a,ha,rfl⟩:=mem_image.mp hy
      obtain ⟨he,hm⟩:=SimpleGraph.mem_incidenceFinset.mp ha
      exact SimpleGraph.mem_incidenceFinset.mpr ⟨lift_mem G c z he,mem_lift' c z ne hm⟩
    unfold vsum
    rw [←e,Finset.sum_image (lift_inj c z).injOn]
    rfl
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · intro e he;rw [card];exact good.1.1 (lift_mem G c z he)
  · intro a ha b hb h;exact lift_inj c z (good.1.2.1 (lift_mem G c z ha) (lift_mem G c z hb) h)
  · intro y hy
    rw [card] at hy
    obtain ⟨v,hv,rfl⟩:=good.1.2.2 hy
    obtain ⟨a,ha,rfl⟩:=lift_onto G c z hc hv
    exact ⟨a,ha,rfl⟩
  · intro x y e
    by_cases hx:x=c
    · subst x;by_contra ne
      have hy : y≠c := Ne.symm ne
      have l := (peak (some y) (by simpa using hy)).trans_le (le c)
      rw [←eq y hy] at l; omega
    · by_cases hy:y=c
      · subst y;exfalso
        have lt:= (peak (some x) (by simpa using hx)).trans_le (le c)
        rw [←eq x hx] at lt;omega
      · rw [eq x hx,eq y hy] at e; exact Option.some.inj (good.2.1 e)
end
end LeafCyclePeel
