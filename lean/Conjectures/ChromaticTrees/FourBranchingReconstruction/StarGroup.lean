import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarLayer

/- A sum of at most two packets determines its unordered family. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

def packetSum (S : Multiset Bag) := (S.map packet).sum

lemma packet_card (S : Multiset Bag) : eval (-1:F) (packetSum S) = S.card := by
  induction S using Multiset.induction_on with
  | empty => simp [packetSum]
  | cons i S ih =>
    unfold packetSum at *
    rw [Multiset.map_cons,Multiset.sum_cons,eval_add,packet_base,ih,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_comm]

lemma small_family {S T : Multiset Bag}
    (a : ∀ L ∈ S, TwigTree.good L) (b : ∀ L ∈ T, TwigTree.good L)
    (eq : packetSum S = packetSum T) (q : S.card ≤ 2) : S = T := by
  have t := congrArg (eval (-1:F)) eq
  rw [packet_card,packet_card] at t
  have h : S.card = T.card := by exact_mod_cast t
  rcases (show S.card=0 ∨ S.card=1 ∨ S.card=2 by omega) with e|e|e
  · rw [Multiset.card_eq_zero.mp e,Multiset.card_eq_zero.mp (h.symm.trans e)]
  · obtain ⟨A,rfl⟩ := Multiset.card_eq_one.mp e
    obtain ⟨B,rfl⟩ := Multiset.card_eq_one.mp (h.symm.trans e)
    rw [packet_injective (a A (by simp)) (b B (by simp)) (by simpa [packetSum] using eq)]
  obtain ⟨A,B,rfl⟩ := Multiset.card_eq_two.mp e
  obtain ⟨C,D,rfl⟩ := Multiset.card_eq_two.mp (h.symm.trans e)
  have p : packet A + packet B = packet C + packet D := by simpa [packetSum] using eq
  rcases two_packets (a A (by simp)) (a B (by simp)) (b C (by simp)) (b D (by simp)) p
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact Multiset.cons_swap _ _ _

def pick (d : ℕ) (A E : Bag) : Multiset Bag :=
  if A ≠ E ∧ A.card = d then {A} else 0

def family (d : ℕ) (x y : Row) : Multiset Bag :=
  pick d x.a y.a + pick d x.b y.b + pick d x.c y.c

lemma pick_sum (d : ℕ) (A E : Bag) :
    packetSum (pick d A E) = token d A E := by
  unfold pick token
  split <;> simp [packetSum]

lemma family_sum (d : ℕ) (x y : Row) :
    packetSum (family d x y) =
    token d x.a y.a + token d x.b y.b + token d x.c y.c := by
  rw [← pick_sum,← pick_sum,← pick_sum]
  simp [family,packetSum]

lemma family_member {L : Bag} :
    L ∈ family d x y ↔
      (x.a ≠ y.a ∧ x.a.card=d ∧ L=x.a) ∨
      (x.b ≠ y.b ∧ x.b.card=d ∧ L=x.b) ∨
      (x.c ≠ y.c ∧ x.c.card=d ∧ L=x.c) := by
  have h (A E : Bag) : L ∈ pick d A E ↔ A ≠ E ∧ A.card=d ∧ L=A := by
    unfold pick
    split <;> simp_all [and_assoc] <;> tauto
  simp only [family,Multiset.mem_add,h,or_assoc]

lemma family_good (a : Has G g h k x) (d : ℕ) (y : Row) :
    ∀ L ∈ family d x y, TwigTree.good L := by
  intro L hL
  rcases family_member.mp hL with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · exact a.good.1
  · exact a.good.2.1
  exact a.good.2.2.1

lemma full_family (a : 3 ≤ (family d x y).card) :
    (x.a ≠ y.a ∧ x.a.card=d) ∧ (x.b ≠ y.b ∧ x.b.card=d) ∧ (x.c ≠ y.c ∧ x.c.card=d) := by
  simp only [family,Multiset.card_add,pick] at a
  split_ifs at a <;> simp only [Multiset.card_singleton,Multiset.card_zero] at a <;>
    first | omega | tauto

lemma family_exclusive (u : Aligned g g k x y) (z : g=k ∨ ¬ seen d x.c y.c)
    (L : Bag) (a : L ∈ family d x y) (b : L ∈ family d y x) : False := by
  have ab := u.1 rfl
  have ac : x.a ≠ y.a → x.c ≠ y.c → x.c.card=d ∨ y.c.card=d →
      x.a ≠ y.c ∧ x.c ≠ y.a := by
    intro i j v
    rcases z with e|e
    · exact u.2.1 e i j
    exact (e ⟨j,v⟩).elim
  have bc : x.b ≠ y.b → x.c ≠ y.c → x.c.card=d ∨ y.c.card=d →
      x.b ≠ y.c ∧ x.c ≠ y.b := by
    intro i j v
    rcases z with e|e
    · exact u.2.2 e i j
    exact (e ⟨j,v⟩).elim
  unfold Clear at ab
  rw [family_member] at a b
  grind

lemma large_family (p : Match G H g g k x y) (m : Band g g k x y d)
    (no : ¬seen (d-2) x.o y.o) (z : g=k ∨ ¬seen d x.c y.c)
    (t : diff d x.a y.a + diff d x.b y.b + diff d x.c y.c = 0) :
    3 ≤ (family d x y).card ∧ 3 ≤ (family d y x).card := by
  have q : packetSum (family d x y) = packetSum (family d y x) := by
    rw [family_sum,family_sum]
    unfold diff at t
    linear_combination t
  have w := congrArg (eval (-1:F)) q
  rw [packet_card,packet_card] at w
  have h : (family d x y).card = (family d y x).card := by exact_mod_cast w
  rw [← h,and_self]
  by_contra! a
  have e := small_family (family_good p.left d y) (family_good p.right d x) q (by omega)
  have f (L : Bag) : L ∉ family d x y := fun hL =>
    family_exclusive p.ok z L hL (e ▸ hL)
  have r (L : Bag) : L ∉ family d y x := by rw [← e]; exact f L
  simp only [family_member] at f r
  rcases m.active with ⟨i,j|j⟩|⟨i,j|j⟩|⟨i,j|j⟩|i
  · exact f _ (Or.inl ⟨i,j,rfl⟩)
  · exact r _ (Or.inl ⟨i.symm,j,rfl⟩)
  · exact f _ (Or.inr (Or.inl ⟨i,j,rfl⟩))
  · exact r _ (Or.inr (Or.inl ⟨i.symm,j,rfl⟩))
  · exact f _ (Or.inr (Or.inr ⟨i,j,rfl⟩))
  · exact r _ (Or.inr (Or.inr ⟨i.symm,j,rfl⟩))
  exact no i

end StarCompare
