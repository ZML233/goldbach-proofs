import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Heights

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamOdd.Thin
variable {Q A I : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : I → Perm A} {p : I → Perm Q} {i k : I} {q x : Q}
  {U : Finset Q} {L : List Q} {paint : Q → ℤ}

lemma Patch.Sound.enlarge {F : Patch v π r p w i U} {c d : Q → Prop}
    (h : F.Sound c) (sub : ∀ y, c y → d y) : F.Sound d := by
  refine ⟨h.apart,?_,?_,h.trace⟩
  · exact fun f hf hw localD => h.regular f hf hw (fun x z => localD x (sub _ z))
  intro b nb
  exact ⟨sub _ (h.heavy b nb).1,sub _ (h.heavy b nb).2⟩

namespace Sat
variable [DecidableEq Q] {F : Patch v π r p w i U} {core : Q → Prop}
  {C : Chart v (r i) π (p i) q w}

def Assists (F : Patch v π r p w i U) (k : I) (x : Q) (b : Bool) : Prop :=
  ∃ H : Patch v π r p w k (field (p k) x b),
    H.Sound (area (p k) x b) ∧ (∀ u, H.D.writes u → area (p k) x b (π u)) ∧
    (∀ u, F.D.writes u → ¬H.D.writes u) ∧ ∀ e, ¬ H.D.cap e

variable [Fintype A] [Fintype Q] (S : Data v π r p w)

lemma fit (D : Chart v (r k) π (p k) (p k (p k (p k x))) w)
    (hx : Space (p k) x) (T : Strip w)
    (ok : T.n+1=(S.bands k).t ∨ T.n=(S.bands k).t ∧ Odd (S.bands k).t)
    (free : ∀ u, F.D.writes u → ¬((plot hx T).patch D).D.writes u) :
    Assists F k x T.more := by
  refine ⟨(plot hx T).patch D,?_,fun _ h => in_area hx T D h,free,fun _ => id⟩
  exact (sound hx T D (S.bands k) ok).enlarge (fun _ h => .inl h)

variable (E : Exposed F core C L (fun y => (paint y:Fin w)))
include S E

lemma four (H : Heights v r) (hx : Space (p k) x)
    (incl : ∀ e ∈ L, e ∈ U)
    (clear : ∀ y, area (p k) x true y → ¬core y)
    (thin : ∀ y, group (p k) x y → Sparse (p i) U y)
    (sep : ∀ e ∈ L, Incident (p i) e x → ∀ f ∈ L, Incident (p i) f (p k (p k x)) →
      Net.Script.close (paint e) (paint f)) :
    Assists F k x true := by
  let D := S.chart k (p k (p k (p k x)))
  have sa := clear _ (.inl (.inl rfl))
  have sb := clear _ (.inl (.inr (.inl rfl)))
  have sc := clear _ (.inl (.inr (.inr rfl)))
  have sd := clear _ (.inr ⟨rfl,rfl⟩)
  obtain ⟨a,c,ne,ha,hc⟩ := pickTwo (by have := S.width; omega)
    (E.unique D incl sa (thin _ (.inl rfl))) (E.unique D incl sc (thin _ (.inr (.inr rfl))))
    (E.distinct D H sa sc sep)
  obtain ⟨b,hb⟩ := pickOne (E.unique D incl sb (thin _ (.inr (.inl rfl))))
  obtain ⟨d,e,hd⟩ := E.two D sd
  obtain ⟨T,cnt,m,avoid⟩ := Strip.longFit S.even (S.bands k).large (S.bands k).divides a b c d e ne
  rw [←m]
  exact fit S D hx T cnt (safeFour hx T D F.D.writes a b c d e avoid ha hb hc hd)

lemma three (hx : Space (p k) x) (odd : Odd (S.bands k).t)
    (incl : ∀ e ∈ L, e ∈ U) (small : ∀ e, paint e=0 ∨ paint e=1)
    (clear : ∀ y, area (p k) x false y → ¬core y)
    (thin : Sparse (p i) U x ∧ Sparse (p i) U (p k (p k x))) :
    Assists F k x false := by
  let D := S.chart k (p k (p k (p k x)))
  obtain ⟨a,ha⟩ := pickOne (E.unique D incl (clear _ (.inl (.inl rfl))) thin.1)
  obtain ⟨c,hc⟩ := pickOne (E.unique D incl (clear _ (.inl (.inr (.inr rfl)))) thin.2)
  obtain ⟨b,hb⟩ := E.adjacent D (clear _ (.inl (.inr (.inl rfl)))) small
  obtain ⟨T,cnt,m,avoid⟩ := Strip.short S.even (S.bands k).large odd (S.bands k).divides a b c
  rw [←m]
  exact fit S D hx T (.inl cnt) (safeThree hx T D F.D.writes a b c m avoid ha hb hc)

end Sat

namespace Family
open Sat
variable {J : Type} [DecidableEq Q] [Fintype A] [Nonempty A] [Fintype Q] [Nonempty Q] [Fintype J]
  {r : Option J → Perm A} {p : Option J → Perm Q} {core cap : Q → Prop}

abbrev pools (p : J → Perm Q) (a : J → Q) (b : Bool) := fun i => field (p i) (a i) b

theorem applyAll (S : Data v π r p w) (G : SimpleGraph A) (arc : Arcs G (dirs v r))
    (hn : 9 ≤ Fintype.card Q) (F : Patch v π r p w none U) (a : J → Q) (b : Bool)
    (mf : F.Sound core) (aux : ∀ j, Assists F (some j) (a j) b)
    (protect : ∀ j y, area (other p j) (a j) b y → ¬core y)
    (sep : ∀ j l, j≠l → ∀ y, area (other p j) (a j) b y → ¬area (other p l) (a l) b y)
    (mc : ∀ e, F.D.cap e ↔ cap e.val) (one : ∀ x y, cap x → cap y → x=y)
    (m : ℕ) (len : 2+b.toNat=m)
    (counts : U.card + m*Fintype.card J + 1 = Fintype.card Q ∨
      U.card + m*Fintype.card J = Fintype.card Q)
    (net : Net.Good (p none) U (arcs (other p) (pools (other p) a b)) cap
      (U.card + m*Fintype.card J = Fintype.card Q)) :
    HamDecomp.PermDecomp G (Fintype.card (Option J) + 1) := by
  unfold Assists at aux
  choose H sound belongs free plain using aux
  refine finish (V:=pools (other p) a b) S G arc hn F H mf sound protect sep belongs free
    mc one plain m ?_ counts net
  exact fun i => (Sat.count (Sat.space (S.tour (some i)) hn (a i)) b).trans len

end Family

end EvenLift
