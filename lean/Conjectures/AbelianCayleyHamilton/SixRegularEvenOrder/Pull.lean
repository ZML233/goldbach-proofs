import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.Triple
import Conjectures.AbelianCayleyHamilton.SixRegularEvenOrder.EvenLayout

namespace SixBridge
noncomputable section
open Equiv CaySq Finset Layers
variable {X Y : Type}

def pull (e : X ≃ Y) (g : Net Y) : Net X := fun x y => g (e x) (e y)
def via (e : X ≃ Y) (p : Perm Y) : Perm X := e.trans (p.trans e.symm)

lemma via_act (e : X ≃ Y) (p : Perm Y) (x : X) :
    e (via e p x) = p (e x) := e.apply_symm_apply _

lemma pull_circle (e : X ≃ Y) (p : Perm Y) : pull e (circle p) = circle (via e p) := by
  funext x y
  simp only [pull,circle,← via_act e,pull,e.injective.eq_iff]

lemma pull_add (e : X ≃ Y) (g l : Net Y) : pull e (g + l) = pull e g + pull e l := rfl

lemma pull_round [Fintype X] [Fintype Y] (e : X ≃ Y) {g : Net Y} (h : Round g) :
    Round (pull e g) := by
  refine ⟨fun _ _ => h.nn _ _,fun _ _ => h.sym _ _,?_,?_⟩
  · intro x
    exact (Equiv.sum_comp e (g (e x))).trans (h.two _)
  · intro F edge x y
    have a : Still g (fun t => F (e.symm t)) := by
      intro a b hab
      exact edge (by simpa only [pull,e.apply_symm_apply] using hab)
    simpa using h.mono _ a (e x) (e y)

lemma pull_complete [Fintype X] [Fintype Y] [AddCommGroup Y] [DecidableEq Y]
    (e : X ≃ Y) {G : SimpleGraph Y} {a b c : Net X}
    (ha : Round a) (hb : Round b) (hc : Round c)
    (eq : pull e (adjNet G) = a + b + c) : HamDecomp.PermDecomp G 3 := by
  apply complete (pull_round e.symm ha) (pull_round e.symm hb) (pull_round e.symm hc)
  rw [← pull_add,← pull_add,← eq]
  funext x y; simp [pull]

lemma circle_bit [Fintype X] {p : Perm X} (hp : p.IsCycleOn Set.univ)
    (h : 3 ≤ Fintype.card X) (x y : X) : circle p x y = bit (Adj p x y) := by
  have n : p x = y → p y ≠ x := by rintro rfl; exact no_return hp h x
  unfold circle Adj bit
  split_ifs <;> first | rfl | tauto

lemma duad [Fintype X] {G : SimpleGraph X} (H : HamDecomp.PermDecomp G 2)
    (h : 3 ≤ Fintype.card X) :
    ∃ p q : Perm X, p.IsCycleOn Set.univ ∧ q.IsCycleOn Set.univ ∧ Apart p q ∧
      adjNet G = circle p + circle q := by
  obtain ⟨f,hf,ha,hd,he⟩ := H
  have sep : Apart (f 0) (f 1) := by
    intro x y u v
    have aux (a b : X) (e : f 0 a = b) : ¬ Adj (f 1) a b := by
      rintro (k|k)
      · exact (hd 0 1 (by decide) a).1 (k.trans e.symm)
      · exact (hd 0 1 (by decide) b).2 (by rw [k,←e,Perm.inv_def]; simp)
    rcases u with g|g
    · exact aux _ _ g v
    · exact aux _ _ g v.symm
  have cov (x y : X) : G.Adj x y ↔ Adj (f 0) x y ∨ Adj (f 1) x y := by
    constructor
    · intro e
      obtain ⟨i,z,hz⟩ := he s(x,y) e
      have w : Adj (f i) x y := by
        rcases Sym2.eq_iff.mp hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inl rfl
        · exact .inr rfl
      fin_cases i
      · exact .inl w
      · exact .inr w
    · have v (i) : Adj (f i) x y → G.Adj x y := by
        rintro (rfl|rfl)
        · exact ha _ _
        · exact (ha _ _).symm
      exact fun e => e.elim (v 0) (v 1)
  refine ⟨f 0,f 1,hf _,hf _,sep,?_⟩
  funext x y
  simp only [adjNet,Pi.add_apply,circle_bit (hf _) h,cov]
  have := sep x y
  unfold bit
  split_ifs <;> first | rfl | tauto

open HamTorus AddSubgroup
variable {V : Type} [AddCommGroup V] [Fintype V] {a b : V}

lemma strand_circle (d : V) : strand d = circle (Equiv.addRight d) := by
  funext x y
  simp only [strand,step,circle,bit,Pi.one_apply,Equiv.coe_addRight]
  congr 2

lemma strand_reg (d : V) : Regular (strand d) := by rw [strand_circle]; exact regular _

lemma step_cycle (h : zmultiples a = ⊤) : (Equiv.addRight a).IsCycleOn Set.univ := by
  apply HamDecomp.all_cycle _ 0
  intro y
  have e : y ∈ AddSubgroup.closure ({a} : Set V) := by
    rw [← zmultiples_eq_closure,h];trivial
  have hu (x : V) : (Equiv.addRight a).SameCycle x (x+a) :=
    (Perm.SameCycle.refl (Equiv.addRight a) x).apply_right
  simpa using HamDecomp.additive_cycle (Equiv.addRight a) a hu e 0

lemma full_strand (h : zmultiples a = ⊤) : Round (strand a) := by
  rw [strand_circle]; exact round_of_cycle (step_cycle h)

lemma double (d : Directions a b) (s : Spans a b) :
    ∃ p q : Perm V, p.IsCycleOn Set.univ ∧ q.IsCycleOn Set.univ ∧ Layers.Apart p q ∧
      strand a + strand b = circle p + circle q := by
  classical
  have g := good4 d (fourFull s)
  have le := card_le_univ (four a b)
  rw [g.2.2.2.1] at le
  have r : adjNet (cay (four a b)) = strand a + strand b := by
    have sub : ({a,b} : Finset V) ⊆ four a b := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl <;> simp [four]
    have neg : Oriented ({a,b} : Finset V) := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx ⊢
      rcases hx with rfl|rfl <;>
        simp [neg_eq_iff_eq_neg,d.a2,d.b2,d.anb,d.flip.anb]
    have cover (x) (hx : x ∈ four a b) :
        x ∈ ({a,b} : Finset V) ∨ -x ∈ ({a,b} : Finset V) := by
      rcases (mem4 _ _ _).mp hx with rfl|rfl|rfl|rfl <;> simp
    rw [g.val.directions sub neg cover,fabric,sum_pair d.ab]
  rw [← r]
  exact duad (solve4 g) (by omega)

end
end SixBridge
