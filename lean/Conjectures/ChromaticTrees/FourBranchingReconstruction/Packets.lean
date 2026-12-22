import Conjectures.ChromaticTrees.FourBranchingReconstruction.Shift

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

open TwigTree
variable {L M N P : Multiset ℕ} {g i : ℕ}

def slant (l : ℕ) := u0^l / (1-u0^l)
def dot (l : ℕ) : F[X] := 1 + (1+X)*C (slant l)
def packet (L : Multiset ℕ) : F[X] := (L.map dot).prod

lemma packet_cons (i : ℕ) (L : Multiset ℕ) :
    packet (i ::ₘ L) = dot i * packet L := by simp [packet]

lemma packet_join (L M : Multiset ℕ) :
    packet (L + M) = packet L * packet M := by simp [packet]

lemma slant_first (i : ℕ) (h : 0 < i) : First (slant i) i 1 := by
  simpa [slant] using (First.monomial i).div (First.atZero.mpr (AtZero.delta h)) one_ne_zero

lemma dot_shift (g i : ℕ) (h : 0 < i) :
    eval (-(u0^g)) (dot i) = shiftLeg g i := by
  simp only [dot, eval_add,eval_one,eval_mul,eval_X,eval_C,shiftLeg,pow_add,slant]
  have q := delta_ne h
  field_simp
  ring

lemma dot_linear (i : ℕ) (h : 0 < i) :
    (C (1-u0^i) : F[X]) * dot i = 1 + X * C (u0^i) := by
  have eq : C (1-u0^i) * C (slant i) = C (u0^i) := by
    rw [← map_mul,slant,mul_div_cancel₀ _ (delta_ne h)]
  rw [dot,mul_add,mul_one,mul_left_comm _ (1+X),eq,map_sub,map_one]
  ring

lemma packet_shift (g : ℕ) (h : good L) :
    eval (-(u0^g)) (packet L) = shifted g L := by
  induction L using Multiset.induction_on with
  | empty => simp [packet,shifted,prodF]
  | cons i L ih =>
    rw [packet_cons,eval_mul,ih h.tail,dot_shift _ _ (h i (by simp))]
    simp [shifted,prodF]

lemma packet_nonzero (g : ℕ) (h : good L) :
    eval (-(u0^g)) (packet L) ≠ 0 := by
  rw [packet_shift g h]
  exact (shifted_at _ h).ne one_ne_zero

lemma packet_base (L : Multiset ℕ) : eval (-1:F) (packet L) = 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [packet]
  | cons i L ih =>
    rw [packet_cons,eval_mul,ih]
    simp [dot]

lemma packet_deriv (L : Multiset ℕ) :
    eval (-1:F) (derivative (packet L)) = sumF slant L := by
  induction L using Multiset.induction_on with
  | empty => simp [packet,sumF]
  | cons i L ih =>
    rw [packet_cons,derivative_mul,eval_add,eval_mul,eval_mul,packet_base,ih]
    simp [dot,sumF]

lemma packet_injective (a : good L) (b : good M) (h : packet L = packet M) : L = M := by
  apply sum_inj slant_first a b
  rw [← packet_deriv,← packet_deriv,h]

theorem two_packets (a : good L) (b : good M) (c : good N) (d : good P)
    (e : packet L + packet M = packet N + packet P) :
    (L = N ∧ M = P) ∨ (L = P ∧ M = N) := by
  have r := congrArg (fun x : F[X] => eval (-1:F) (derivative x)) e
  simp only [map_add,eval_add,packet_deriv] at r
  have q : L + M = N + P := sum_inj slant_first (a.join b) (c.join d) (by
    rw [sumF_add,sumF_add]; exact r)
  have f : packet L * packet M = packet N * packet P := by
    rw [← packet_join,← packet_join,q]
  have t : (packet L - packet N)*(packet L - packet P) = 0 := by
    linear_combination packet L * e - f
  rcases mul_eq_zero.mp t with h|h
  · have hl := sub_eq_zero.mp h
    rw [hl] at e
    exact Or.inl ⟨packet_injective a c hl,packet_injective b d (add_left_cancel e)⟩
  · have hl := sub_eq_zero.mp h
    rw [hl,add_comm] at e
    exact Or.inr ⟨packet_injective a d hl,packet_injective b c (add_right_cancel e)⟩

end FourHub
