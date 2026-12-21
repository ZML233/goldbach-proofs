import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenSetup
import Conjectures.AntimagicGraphs.RegularGraphsComplete.EvenLinkLabels

namespace AntimagicResearch.RegularEven
open SimpleGraph Finset AntimagicResearch.Regular
noncomputable section

def turn (b s : Bool) : Bool := if s then !b else b

def turnEquiv {A : Type*} (s : A → Bool) : A × Bool ≃ A × Bool where
  toFun z := ⟨z.1,turn z.2 (s z.1)⟩
  invFun z := ⟨z.1,turn z.2 (s z.1)⟩
  left_inv z := by
    rcases z with ⟨a,b⟩
    cases h : s a <;> cases b <;> simp [turn,h]
  right_inv z := by
    rcases z with ⟨a,b⟩
    cases h : s a <;> cases b <;> simp [turn,h]

private theorem bad_high_not_free (B : Bool → Prop) [DecidablePred B] (b : Bool) (h : B b)
    (hb : turn b (decide (B true))=true) : ¬∃ t, ¬B t := by
  intro H
  obtain ⟨t,ht⟩ := H
  cases b with
  | false =>
    cases t with
    | false => exact ht h
    | true => simp [turn,ht] at hb
  | true => simp [turn,h] at hb

namespace Context

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {root : V} {k : ℕ} (D : Context G root k)

def fiberToLinks (hC : G.Connected) (i : ℕ) (hi : i+1 ≤ Fintype.card V) :
    Fiber (stage G root hC D.scheme.tag) (Scheme.linkKey (V:=V) i) ≃ (D.slices i).centers × Bool :=
  (D.scheme.linkEquiv D.proper hC i hi).trans (D.rawLinkEquiv i).symm

def linkElement (hC : G.Connected) (i : ℕ) (hi : i+1 ≤ Fintype.card V)
    (a : (D.slices i).centers × Bool) :
    Fiber (stage G root hC D.scheme.tag) (Scheme.linkKey (V:=V) i) :=
  (D.fiberToLinks hC i hi).symm a

theorem linkElement_val (hC : G.Connected) (i : ℕ) (hi : i+1 ≤ Fintype.card V)
    (a : (D.slices i).centers × Bool) :
    (D.linkElement hC i hi a).val.val = (D.slices i).rawLink a := rfl

theorem linkCount (hC : G.Connected) (i : ℕ) (hi : i+1 ≤ Fintype.card V) :
    blockSize (stage G root hC D.scheme.tag) (Scheme.linkKey (V:=V) i) = 2*Fintype.card (D.slices i).centers := by
  simpa [blockSize,Fintype.card_prod,Nat.mul_comm] using Fintype.card_congr (D.fiberToLinks hC i hi)

theorem prepare_link_rank (hC : G.Connected) (i : ℕ) (hi : i+1 ≤ Fintype.card V) :
    ∃ r : Fiber (stage G root hC D.scheme.tag) (Scheme.linkKey (V:=V) i) ≃
        Fin (blockSize (stage G root hC D.scheme.tag) (Scheme.linkKey (V:=V) i)),
      let localLabel (a : (D.slices i).centers × Bool) :=
        blockFirst (stage G root hC D.scheme.tag) (Scheme.linkKey (V:=V) i)+(r (D.linkElement hC i hi a)).val
      (∀ a, localLabel (a,false)+localLabel (a,true) =
        2*edgePrefix (blockSize (stage G root hC D.scheme.tag)) (Scheme.linkKey (V:=V) i)+
          blockSize (stage G root hC D.scheme.tag) (Scheme.linkKey (V:=V) i)+1) ∧
      (∀ a, (D.slices i).links.Bad (D.slices i).sigma k ((D.slices i).endVertex a) →
        localLabel a+k ≤ edgePrefix (blockSize (stage G root hC D.scheme.tag)) (Scheme.linkKey (V:=V) i)+
          blockSize (stage G root hC D.scheme.tag) (Scheme.linkKey (V:=V) i)) := by
  classical
  let Q := D.slices i
  let owner := stage G root hC D.scheme.tag
  let key := Scheme.linkKey (V:=V) i
  let m := Fintype.card Q.centers
  let B (a : Q.centers) (b : Bool) := Q.links.Bad Q.sigma k (Q.endVertex (a,b))
  let free (a : Q.centers) := ∃ b, ¬ B a b
  obtain ⟨z,_,hfree⟩ := free_first free
  let twist := turnEquiv (fun a : Q.centers => decide (B a true))
  let r := (((D.fiberToLinks hC i hi).trans twist).trans
    (z.prodCongr (Equiv.refl Bool))).trans ((mirrorEquiv m).trans (finCongr (D.linkCount hC i hi).symm))
  have rv (a : Q.centers) (b : Bool) :
      (r (D.linkElement hC i hi (a,b))).val = (mirror (z a) (turn b (decide (B a true)))).val := by
    change (r ((D.fiberToLinks hC i hi).symm (a,b))).val = _
    simp only [r,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl
  refine ⟨r,?_,?_⟩
  · intro a
    dsimp only
    rw [rv a false,rv a true,D.linkCount hC i hi]
    change (edgePrefix (blockSize owner) key+1+(mirror (z a) (turn false (decide (B a true)))).val)+
      (edgePrefix (blockSize owner) key+1+(mirror (z a) (turn true (decide (B a true)))).val) =
      2*edgePrefix (blockSize owner) key+2*m+1
    have H := link_pair_sum (edgePrefix (blockSize owner) key+1) (z a)
    have hs : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le (z a).val) (z a).isLt
    have H' : (edgePrefix (blockSize owner) key+1+(mirror (z a) false).val)+
        (edgePrefix (blockSize owner) key+1+(mirror (z a) true).val) =
        2*edgePrefix (blockSize owner) key+2*m+1 := by omega
    cases h : decide (B a true)
    · simpa [turn,h] using H'
    · have H'' := Eq.trans (add_comm _ _) H'
      simpa only [turn,h,Bool.not_false,Bool.not_true,ite_true] using H''
  · rintro ⟨a,b⟩ hb
    have Hf (x : Q.centers) : free x ↔ x∈Q.links.freeBad Q.sigma k := by
      simp [free,B,SliceLinks.freeBad,SliceLinks.freeCenters,SliceLinks.Free]
    have Hcard : (univ.filter free).card = (Q.links.freeBad Q.sigma k).card := by
      congr 1
      ext x
      simpa only [mem_filter,mem_univ,true_and] using Hf x
    have hkfree := Q.free_bound (Q.endVertex (a,b)) hb
    rw [← Hcard] at hkfree
    have hm : k ≤ m := hkfree.trans (by
      simpa [m] using (show (univ.filter free).card ≤ (univ : Finset Q.centers).card from
        Finset.card_filter_le _ _))
    have H (hh : turn b (decide (B a true))=true) : k ≤ (z a).val :=
      hkfree.trans (hfree a (bad_high_not_free (B a) b hb hh))
    dsimp only
    rw [rv a b,D.linkCount hC i hi]
    have comp := bad_link_label (edgePrefix (blockSize owner) key+1) k (z a)
      (turn b (decide (B a true))) hm H
    change edgePrefix (blockSize owner) key+1+(mirror (z a) (turn b (decide (B a true)))).val+k ≤
      edgePrefix (blockSize owner) key+2*m
    omega

theorem fullLink_eq (hC : G.Connected) (i : ℕ) (hi : i+1 ≤ Fintype.card V)
    (r : LocalRanks (stage G root hC D.scheme.tag)) (a : (D.slices i).centers × Bool) :
    fullLabelOf G (stage G root hC D.scheme.tag) r ((D.slices i).rawLink a) =
      blockFirst (stage G root hC D.scheme.tag) (Scheme.linkKey (V:=V) i)+
        (r _ (D.linkElement hC i hi a)).val := by
  rw [← D.linkElement_val hC i hi a,fullLabelOf_edge,labelAt,global_rank_fiber]
  unfold blockFirst
  omega

end Context
end
end AntimagicResearch.RegularEven
