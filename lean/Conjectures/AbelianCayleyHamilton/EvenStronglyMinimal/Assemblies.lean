import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Assist

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamOdd.Thin Net HamDecomp
namespace Family
variable {Q A J : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : Option J → Perm A} {p : Option J → Perm Q} {x : Q} {a : J → Q}
  {U : Finset Q} {L : List Q} {paint : Q → ℤ}
  [DecidableEq Q] [Fintype A] [Nonempty A] [Fintype Q] [Nonempty Q] [Fintype J]
  (S : Data v π r p w) (G : SimpleGraph A) (arc : Arcs G (dirs v r))
  (hn : 9 ≤ Fintype.card Q)

include S arc hn

lemma useScript (H : Heights v r) {wrap : Prop}
    (D : Script (p none) (other p) a U wrap L) {cap core : Q → Prop}
    (F : Patch v π r p w none U) (C : Chart v (r none) π (p none) x w)
    (mf : F.Sound core) (exp : Exposed F core C L (fun e => (paint e : Fin w)))
    (protect : ∀ j y, Sat.area (other p j) (a j) true y → ¬core y)
    (sep : ∀ j e, e ∈ L → Incident (p none) e (a j) → ∀ f, f ∈ L →
        Incident (p none) f (other p j (other p j (a j))) → Script.close (paint e) (paint f))
    (mc : ∀ e, F.D.cap e ↔ cap e.val) (one : ∀ x y, cap x → cap y → x=y)
    (counts : U.card + 3*Fintype.card J + 1 = Fintype.card Q ∨
      U.card + 3*Fintype.card J = Fintype.card Q)
    (net : Net.Good (p none) U (arcs (other p) (pools (other p) a true)) cap
      (U.card + 3*Fintype.card J = Fintype.card Q)) :
    PermDecomp G (Fintype.card (Option J) + 1) := by
  apply applyAll S G arc hn F a true mf _ protect
    (fun j l h => (D.frame.frame.apart j l h).1) mc one 3 rfl counts net
  intro j
  apply Sat.four S exp H (D.frame.shape j) D.mem (protect j) _ (sep j)
  exact fun y hy => D.frame.sparse y ⟨j,mem_univ _,hy⟩

lemma crown (H : Heights v r) (even : Even (S.bands none).t)
    (D : Layout (p none) (other p) a U) (hx : x ∈ U)
    (clear : ∀ j y, Sat.area (other p j) (a j) true y → ¬Crown.core (p none) x y)
    (big : 4 ≤ U.card) (odd : Odd U.card)
    (counts : U.card + 3*Fintype.card J + 1 = Fintype.card Q ∨
      U.card + 3*Fintype.card J = Fintype.card Q)
    (net : Net.Good (p none) U (arcs (other p) (pools (other p) a true)) (fun y => y=x)
      (U.card + 3*Fintype.card J = Fintype.card Q)) :
    PermDecomp G (Fintype.card (Option J) + 1) := by
  obtain ⟨L,o⟩ := cap_order (S.tour none) hx
  have len := o.len
  have e : Even L.length := by rw [Nat.even_iff]; rw [Nat.odd_iff] at odd; omega
  have Z := cap_script (S.tour none) D o (by omega)
  obtain ⟨F,paint,s,hp,sep⟩ := Z.choose
  let C := S.chart none x
  have hl : 3 ≤ w := by have := S.width; omega
  let M := Crown.plot U x (fun y => (paint y : Fin w)) S.even hl
  have st := walkSteps (w:=w) s hp (fun h => h.elim)
  have par := walkParity S.even hp
  have sound : (M.patch C).Sound (Crown.core (p none) x) :=
    Crown.sound C (S.tour none) o (by omega) e (C.parity _ even) st par
  exact useScript S G arc hn H Z (M.patch C) C sound (Crown.exposed C o)
    clear sep (fun _ => Iff.rfl) (fun _ _ e f => e.trans f.symm) counts net

lemma rail (H : Heights v r) (even : Even (S.bands none).t)
    (D : Layout (p none) (other p) a U) (res : Reserve (p none) (other p) a U x)
    (hx : x ∈ U) (hy : p none x ∈ U)
    (big : 8 ≤ U.card) (odd : Odd U.card)
    (count : U.card + 3*Fintype.card J = Fintype.card Q)
    (net : Net.Good (p none) U (arcs (other p) (pools (other p) a true)) (fun _ => False)
      True) :
    PermDecomp G (Fintype.card (Option J) + 1) := by
  obtain ⟨L,o⟩ := ordered_exists (S.tour none) (by omega) hx hy
  have len := o.len
  have e : Odd L.length := by rw [Nat.odd_iff] at odd ⊢; omega
  have Z := long_script (S.tour none) D res o (by omega)
  obtain ⟨F,paint,s,hp,sep⟩ := Z.choose
  obtain ⟨T,hT,cnt,m⟩ := Track.big (S.bands none) even (by omega) e s hp
  let C := S.chart none ((p none).symm x)
  let M := Rail.plot (p none) x U T paint
  have sound := Rail.sound C (S.tour none) (Sat.space (S.tour none) hn x) o
    (S.bands none) hT (.inl cnt) (fun _ => m)
  exact useScript S G arc hn H Z (M.patch C) C sound (Rail.exposed C o)
    (fun j y h z => res.clean j y z h) sep (cap:=fun _ => False) (fun _ => Iff.rfl)
    (fun _ _ h => h.elim) (.inr count) ⟨net.conn,fun _ => net.signed trivial⟩

lemma shortRail (odd : ∀ i, Odd (S.bands i).t)
    (hx : x ∈ U) (hy : p none x ∈ U) (hz : (p none).symm x ∉ U)
    (large : 3 ≤ U.card)
    (protect : ∀ j y, Sat.area (other p j) (a j) false y → ¬ Sat.group (p none) x y)
    (sep : ∀ j l, j≠l → ∀ y, Sat.area (other p j) (a j) false y →
      ¬Sat.area (other p l) (a l) false y)
    (thin : ∀ j, Sparse (p none) U (a j) ∧
      Sparse (p none) U (other p j (other p j (a j))))
    (count : U.card + 2*Fintype.card J + 1 = Fintype.card Q)
    (conn : Stable (p none) U (arcs (other p) (pools (other p) a false))) :
    PermDecomp G (Fintype.card (Option J) + 1) := by
  obtain ⟨L,o⟩ := ordered_exists (S.tour none) (by omega) hx hy
  have len := o.len
  obtain ⟨T,f,t,cnt,small⟩ := Track.small (S.bands none) S.even (odd none) (by omega) o.nodup
  let C := S.chart none ((p none).symm x)
  let M := Rail.plot (p none) x U T f
  have sound := Rail.sound C (S.tour none) (Sat.space (S.tour none) hn x) o
    (S.bands none) t cnt (fun m => (hz m).elim)
  refine applyAll S G arc hn (M.patch C) a false sound ?_ protect sep
    (cap:=fun _ => False) (fun _ => Iff.rfl) (fun _ _ h => h.elim) 2 rfl
    (.inl count) ⟨conn,fun e => False.elim (by omega)⟩
  intro j
  exact Sat.three S (Rail.exposed C o) (Sat.space (S.tour (some j)) hn (a j))
    (odd (some j)) (fun _ h => o.incl h) small (protect j) (thin j)

end Family

end EvenLift
