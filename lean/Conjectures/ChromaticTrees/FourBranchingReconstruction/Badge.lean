import Conjectures.ChromaticTrees.FourBranchingReconstruction.Layer
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Fringe

noncomputable section
namespace FourHub
open Polynomial
open scoped Polynomial

open TwigTree FourBoughs
variable {L M A B U V : Multiset ℕ} {g h : ℕ}

def pins (L : Multiset ℕ) := (L.map port).prod
def tracks (L : Multiset ℕ) := (L.map rail).prod

def badge (L U V : Multiset ℕ) : F[X] :=
  X^(U.card-1) * (pins U * tracks V * packet L)

lemma param_injective : Function.Injective (fun i : ℕ => u0^i) := by
  intro i j h
  change inc X ^ i = inc X ^ j at h
  rw [← map_pow, ← map_pow] at h
  have a := congrArg natDegree (inc_inj h)
  simpa using a

lemma eval_port (x : F) (g : ℕ) : eval x (port g) = 1 - u0^g := by simp [port]

lemma eval_pins (x : F) (L : Multiset ℕ) : eval x (pins L) = decay u0 L := by
  induction L using Multiset.induction_on with
  | empty => simp [pins,decay]
  | cons i L ih =>
    unfold pins decay at *
    rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_port,ih]
    simp only [Multiset.map_cons,Multiset.prod_cons]

lemma eval_tracks (L : Multiset ℕ) : eval 0 (tracks L) = u0^L.sum := by
  induction L using Multiset.induction_on with
  | empty => simp [tracks]
  | cons i L ih =>
    unfold tracks at *
    rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,ih,Multiset.sum_cons,pow_add]
    simp [rail]

lemma packet_at_zero (h : good L) : eval 0 (packet L) * decay u0 L = 1 := by
  induction L using Multiset.induction_on with
  | empty => simp [decay,packet]
  | cons i L ih =>
    have a := dot_linear i (h i (by simp))
    have b := congrArg (eval (0:F)) a
    simp only [eval_mul,eval_C,eval_add,eval_one,eval_X,zero_mul,add_zero] at b
    have s : decay u0 (i ::ₘ L) = (1-u0^i)*decay u0 L := by simp [decay]
    rw [s,packet_cons,eval_mul]
    calc
      _ = ((1-u0^i)*eval 0 (dot i)) * (eval 0 (packet L) * decay u0 L) := by ring
      _ = _ := by rw [b,ih h.tail,one_mul]

lemma badge_at_zero (a : good L) (u : good U) (V : Multiset ℕ) :
    eval 0 (pins U * tracks V * packet L) ≠ 0 := by
  rw [eval_mul,eval_mul,eval_pins,eval_tracks]
  exact mul_ne_zero (mul_ne_zero (arms_nonzero u) (pow_ne_zero _ u0_ne))
    (left_ne_zero_of_mul ((packet_at_zero a).trans_ne one_ne_zero))

lemma badge_size (a : good L) (b : good M) (u : good U) (v : good V)
    (p : 1 ≤ U.card) (q : 1 ≤ V.card) (eq : badge L U A = badge M V B) :
    U.card = V.card := by
  have h := X_same_order _ _ _ _ (badge_at_zero a u A) (badge_at_zero b v B) eq
  omega

lemma vanishing_tracks (V : Multiset ℕ) (g : ℕ) :
    eval (-(u0^g)) (tracks V) = 0 ↔ g ∈ V := by
  induction V using Multiset.induction_on with
  | empty => simp [tracks]
  | cons i V ih =>
    unfold tracks at *
    rw [Multiset.map_cons,Multiset.prod_cons,eval_mul,mul_eq_zero,ih,Multiset.mem_cons]
    have eq : eval (-(u0^g)) (rail i) = 0 ↔ g = i := by
      simp only [rail,eval_add,eval_X,eval_C,neg_add_eq_zero]
      exact param_injective.eq_iff
    rw [eq]

lemma pinConst (U : Multiset ℕ) : pins U = C (decay u0 U) := by
  induction U using Multiset.induction_on with
  | empty => simp [pins,decay]
  | cons i U ih =>
    unfold pins decay at *
    rw [Multiset.map_cons,Multiset.prod_cons,ih]
    simp [port]

lemma read_tracks (_a : good L) (b : good M) (_u : good U) (v : good V)
    (eq : pins U * tracks A * packet L = pins V * tracks B * packet M) : A ⊆ B := by
  intro i hi
  have e := congrArg (eval (-(u0^i))) eq
  rw [eval_mul,eval_mul,(vanishing_tracks _ _).mpr hi,mul_zero,zero_mul,
    eval_mul,eval_mul,eval_pins] at e
  have y := (mul_eq_zero.mp e.symm).resolve_right (packet_nonzero _ b)
  exact (vanishing_tracks _ _).mp ((mul_eq_zero.mp y).resolve_left (arms_nonzero v))

theorem same_tracks (a : good L) (b : good M) (u : good U) (v : good V)
    (eq : pins U * tracks A * packet L = pins V * tracks B * packet M) : A = B := by
  induction A using Multiset.induction_on generalizing B with
  | empty =>
    have h := read_tracks b a v u eq.symm
    by_contra ne
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero (Ne.symm ne)
    simpa using h hi
  | cons i A ih =>
    have h := read_tracks a b u v eq (Multiset.mem_cons_self _ _)
    obtain ⟨B,rfl⟩ := Multiset.exists_cons_of_mem h
    have nz : rail i ≠ 0 := (monic_X_add_C _).ne_zero
    have q (W P T : Multiset ℕ) :
        pins W * tracks (i ::ₘ T) * packet P = rail i * (pins W * tracks T * packet P) := by
      simp only [tracks,Multiset.map_cons,Multiset.prod_cons]
      ring
    rw [q,q] at eq
    rw [ih (mul_left_cancel₀ nz eq)]

theorem badge_unique (a : good L) (b : good M) (u : good U) (v : good V)
    (p : 1 ≤ U.card) (q : 1 ≤ V.card) (all : U+A = V+B)
    (eq : badge L U A = badge M V B) : U = V ∧ A = B ∧ L = M := by
  have hn := badge_size a b u v p q eq
  rw [badge,badge,hn] at eq
  have x := mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) eq
  obtain rfl := same_tracks a b u v x
  obtain rfl := add_right_cancel all
  have nz : pins U * tracks A * packet L ≠ 0 := by
    intro r
    exact badge_at_zero a u A (by rw [r]; simp)
  exact ⟨rfl,rfl,packet_injective a b (mul_left_cancel₀ (left_ne_zero_of_mul nz) x)⟩

end FourHub
