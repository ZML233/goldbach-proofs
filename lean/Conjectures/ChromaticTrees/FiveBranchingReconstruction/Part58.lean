import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part57

/- GleamBoundPower -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

variable {z : Plan}

lemma aligns (h : BasePair x y) (b : x.B.w=1) : x.D.w = y.D.w := by
  rcases h.mode with r|r
  · exact r.2
  omega

lemma tags_off {i : ℕ} (e : 1 < i) : tags i = 0 := ite_eq_right e.ne

lemma tags_on {i : ℕ} (e : i=1) : tags i=1 := ite_eq_left e.symm

lemma tags_le (i : ℕ) : tags i ≤ 1 := by unfold tags; split <;> omega

lemma test_tag (i : ℕ) : (if 1 = i then 1 else 0 : ℕ) = tags i := rfl

lemma power (t : Contest G H .path .fork x y) (h : BasePair x y)
    (b : x.B.w=1) (v : y.B.w=2) (e : y.E.w=1) (q : y.q=1)
    (u : tags x.s=0) (o : tags x.p + tags x.q=1) (r : tags y.p + tags y.s=tags x.q) :
    False := by
  have z := congrArg (Multiset.count 1) t.gaps
  simp only [Plan.gaps,Counts.quad,Multiset.count_cons,Multiset.count_zero,test_tag] at z
  have a := tags_le x.r
  have l := tags_le x.q
  have g := tags_on q
  have d := aligns h b
  have eq := compare_units t h.a b h.c h.e h.u v h.w e
  have m : tags y.r + tags y.s ≤ 1 := by omega
  by_cases c : tags y.p + tags y.r=1
  · have k := eq 2 (by decide) (by omega) (by omega) (by omega) (by omega)
    simp only [eyes,tick] at k
    split_ifs at k <;> omega
  have k := eq 1 (by decide) (by omega) (by omega) (by omega) (by omega)
  have j : tags y.p = 0 := by omega
  have i : tags y.r = 0 := by omega
  have f : tags x.r=tags y.s := by omega
  simp only [eyes,o,g,u,j,i,d,f,Nat.add_zero,Nat.zero_add] at k
  rw [show tick 1 0=0 by decide,show tick 1 1=1 by decide] at k
  have y0 : tags y.s = tags x.q := by omega
  rcases Nat.eq_zero_or_pos (tags x.q) with l|l
  · rw [show tags y.s=0 by omega,show tags x.p=1 by omega] at k
    simp only [tick,ite_true,Nat.zero_ne_one,ite_false] at k
    omega
  rw [show tags y.s=1 by omega,show tags x.p=0 by omega] at k
  simp only [tick,ite_true,Nat.zero_ne_one,ite_false] at k
  omega

lemma danger (t : Contest G H .path .fork x y) (h : BasePair x y)
    (v : Port y z) (w : Move x z) (b : x.B.w=1) (u : y.B.w=2)
    (step : x.q=z.p) (single : x.p=1 ∨ z.p=1) : False := by
  obtain ⟨f,g,i,k,_,_⟩ := w.data
  have a := x.hp
  have c := z.hp
  have d := tags_off (show 1 < x.s by omega)
  have e := tags_off (show 1 < z.s by omega)
  have l : tags x.p+tags x.q=1 := by
    rcases single with p|p
    · rw [tags_on p,tags_off (by omega : 1 < x.q)]
    rw [tags_off (by omega : 1 < x.p),step,tags_on p]
  rcases v with ⟨_,r,q,j⟩|⟨a',_⟩
  · apply power t h b u r q d l
    rw [step]
    rcases j with rfl|rfl
    · rw [e,add_zero]
    simp only [Plan.reverse] at e ⊢
    rw [e,zero_add]
  omega

end Special
end LeafSplit.Atlas.Gleam
end

/- GleamSpecial -/
noncomputable section
namespace LeafSplit.Atlas.Gleam
open Polynomial Lens Bough Spray Classical

namespace Special
open Coin Jet Probe Beacon Layers Patch Avenue
variable {n : ℕ} {G H : SimpleGraph (Fin n)} {x y : Plan}

variable {z : Plan} {a : Site} {i : ℕ}

lemma moved_end (t : Contest G H .path .fork x y) (h : BasePair x y) (v : Port y z)
    (m : Move x z) : False := by
  have b := (marked t h v m).1
  have p : y.B.w=2 ∧ x.q=z.p ∧ (x.p=1 ∨ z.p=1) := by
    rcases h.d with e|e
    · exact one_side t h m v b e
    exact two t h m v b e
  exact danger t h v m b p.1 p.2.1 p.2.2

lemma directed_pair (t : Contest G H .path .fork x y) (h : BasePair x y) (s : Pairs y z a i)
    (p : x.p ≤ x.s) : False := by
  obtain ⟨m,g⟩ := BasePair.sight t h s
  rcases Sight.choose m p with e|e|e
  · exact matched t h s e g
  · exact moved_end t h (Pairs.port s g) e
  exact moved_end t h (Port.flip (Pairs.port s g)) e

lemma comparable (t : Contest G H .path .fork x y) (h : BasePair x y) (s : Pairs y z a i) :
    False := by
  rcases le_total x.p x.s with p|p
  · exact directed_pair t h s p
  exact directed_pair t.reverse h.reverse s p

theorem reject (t : Contest G H .path .fork x y)
    (a : x.A.w = 1) (b : x.B.w = 1) (c : x.C.w = 2)
    (r : x.D.w = y.D.w) (s : y.C.w = 1) (u : y.A.w = 1)
    (h : (x.D.w = 1 ∧ y.B.w = 2 ∧ x.E.w = y.E.w) ∨
      (x.D.w = 2 ∧ x.E.w = 1 ∧ ((y.B.w = 2 ∧ y.E.w = 1) ∨
        (y.B.w = 1 ∧ y.E.w = 2)))) : False := by
  rcases h with ⟨d,v,g⟩|⟨d,e,m⟩
  · have f := r.symm.trans d
    by_cases e : x.E.w = 1
    · have z : BasePair x y := ⟨a,c,e,u,s,Or.inl f,Or.inl ⟨b,r⟩⟩
      exact comparable (z:=y) (a:=y.B) (i:=y.q) t z
        (Or.inl ⟨v,g.symm.trans e,rfl,rfl,rfl⟩)
    have p := x.E.pos
    exact high t a b c d u v s f g (by omega)
  have f := r.symm.trans d
  have z : BasePair x y := ⟨a,c,e,u,s,Or.inr f,Or.inl ⟨b,r⟩⟩
  rcases m with ⟨v,l⟩|⟨v,l⟩
  · exact comparable (z:=y) (a:=y.B) (i:=y.q) t z (Or.inl ⟨v,l,rfl,rfl,rfl⟩)
  exact comparable (z:=splitEnd y) (a:=y.E) (i:=y.s) t z
    (Or.inr ⟨v,l,f,rfl,rfl,rfl⟩)

end Special
end LeafSplit.Atlas.Gleam
end
