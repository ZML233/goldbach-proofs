import Conjectures.ChromaticTrees.FourBranchingReconstruction.PathRun
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Terminals
import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarKeep
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Pool

noncomputable section
namespace Line
open FourHub FourBoughs TwigTree SimpleGraph ForestSignature
variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B U D M O Z N : Multiset ℕ} {g k h s t r : ℕ}
variable {a i j : ℕ}

open Polynomial
open scoped Polynomial

def ticket (i : ℕ) (L : Multiset ℕ) := if L.card = i then packet L else 0
def showing (i : ℕ) (L : Multiset ℕ) := if L.card = i then L else 0

lemma show_good (i : ℕ) (v : good B) : good (showing i B) := by
  unfold showing; split
  · exact v
  simp [TwigTree.good]

lemma show_packet (i : ℕ) (L : Multiset ℕ) :
    packet (showing i L) = ticket i L + (1-C (eval (-1:F) (ticket i L))) := by
  unfold showing ticket
  split <;> simp [packet_base]
  simp [packet]

theorem paired (a : good B) (b : good U) (c : good O) (d : good Z)
    (q : ticket i B + ticket i U = ticket i O + ticket i Z) :
    (showing i B=showing i O ∧ showing i U=showing i Z) ∨
    (showing i B=showing i Z ∧ showing i U=showing i O) := by
  have h := congrArg (fun P : F[X] => C (eval (-1:F) P)) q
  simp only [eval_add,map_add] at h
  apply two_packets (show_good i a) (show_good i b) (show_good i c) (show_good i d)
  rw [show_packet,show_packet,show_packet,show_packet]
  linear_combination q - h

lemma by_pole (a : good B) (b : good O) (p : 0 < g)
    (e : eval (-(u0^g)) (ticket i B) = eval (-(u0^g)) (ticket i O)) :
    showing i B = showing i O := by
  unfold ticket at e
  unfold showing
  have l := (shifted_at g a).ne one_ne_zero
  have j := (shifted_at g b).ne one_ne_zero
  split_ifs at e ⊢ <;> simp only [packet_shift g a,packet_shift g b,Polynomial.eval_zero] at e
  · exact shifted_inj a b p e
  · exact (l e).elim
  · exact (j e.symm).elim
  · rfl

lemma pin_ne (pg : 0 < g) : port g ≠ 0 := C_ne_zero.mpr (delta_ne pg)

lemma rail_at (g h : ℕ) : eval (-(u0^g)) (rail h) = u0^h-u0^g := by
  rw [rail,eval_add,eval_X,eval_C]; ring

lemma pole_left (a : good B) (b : good O) (pg : 0 < g) (l : g ≠ h)
    (P Q : F[X])
    (e : port g * rail h * ticket i B + rail g * port h * P =
         port g * rail h * ticket i O + rail g * port h * Q) :
    showing i B = showing i O := by
  have v := congrArg (eval (-(u0^g))) e
  simp only [eval_add,eval_mul,rail_at,sub_self,zero_mul,add_zero,eval_port] at v
  exact by_pole a b pg (mul_left_cancel₀ (mul_ne_zero (delta_ne pg)
    (sub_ne_zero.mpr (param_injective.ne l.symm))) v)

def seats (i : ℕ) (B U : Multiset ℕ) (g h : ℕ) :=
  port g * rail h * ticket i B + rail g * port h * ticket i U

theorem separate (a : good B) (b : good U) (c : good O) (d : good Z)
    (pg : 0 < g) (ph : 0 < h) (e : seats i B U g h = seats i O Z g h) :
    (showing i B=showing i O ∧ showing i U=showing i Z) ∨
    (g=h ∧ showing i B=showing i Z ∧ showing i U=showing i O) := by
  unfold seats at e
  by_cases l : g = h
  · subst h
    rw [mul_comm (rail g) (port g),← mul_add,← mul_add] at e
    have v : rail g ≠ 0 := (monic_X_add_C _).ne_zero
    rcases paired a b c d (mul_left_cancel₀ (mul_ne_zero (pin_ne pg) v) e) with p|q
    · exact Or.inl p
    exact Or.inr ⟨rfl,q⟩
  left
  refine ⟨pole_left a c pg l _ _ e,?_⟩
  apply pole_left b d ph (Ne.symm l) (ticket i B) (ticket i O)
  linear_combination e

theorem shown (p : B.card = i) (h : 0 < i) (q : showing i B = showing i O) : B = O := by
  simp only [showing,p,ite_true] at q
  split at q
  · exact q
  rw [q,Multiset.card_zero] at p
  omega

end Line
