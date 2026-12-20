import Conjectures.ArxivProblems.StrongFour.Pairing
import Conjectures.ArxivProblems.StrongFour.Matching
import Mathlib.Algebra.BigOperators.Group.List.Basic

/- Take a second copy of the variables. Each matching edge gets all
   four links between its two pairs, and each other edge gets two.
   Vertical links fill the remaining degrees up to three. -/

namespace FourBlocks
open Finset Function

def Factors (d : ℕ) (f : R → R) : Prop :=
  ∃ (c : R) (l : List R), l.length = d ∧ ∀ t, f t = c * (l.map (fun z => t-z)).prod

lemma Factors.constant (c : R) : Factors 0 (fun _ => c) :=
  ⟨c, [], rfl, fun _ => by simp⟩

lemma Factors.mul {d e : ℕ} {f g : R → R} (h : Factors d f) (k : Factors e g) :
    Factors (d+e) (fun t => f t * g t) := by
  obtain ⟨a,l,hl,hf⟩ := h
  obtain ⟨b,m,hm,hg⟩ := k
  refine ⟨a*b,l++m,by simp [hl,hm],?_⟩
  intro t
  simp only [hf,hg,List.map_append,List.prod_append]
  ring

lemma Factors.finite_prod {I : Type} (s : Finset I) (d : I → ℕ) (f : I → R → R)
    (h : ∀ i ∈ s, Factors (d i) (f i)) :
    Factors (∑ i ∈ s, d i) (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Factors.constant 1
  | @insert i s hi ih =>
    simp only [sum_insert hi, prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Factors.power (a : R) (n : ℕ) : Factors n (fun t => (t-a)^n) := by
  induction n with
  | zero => simpa using Factors.constant 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul (show Factors 1 (fun t => t-a) from
      ⟨1,[a],rfl,fun t => by simp⟩)

lemma sum_cubic : ∀ a b c : R, (∑ t : R, (t-a)*(t-b)*(t-c)) = 0 := by decide +kernel

lemma Factors.zero {f : R → R} (h : Factors 3 f) : (∑ t, f t) = 0 := by
  obtain ⟨z,l,hl,hf⟩ := h
  obtain _|⟨a,l⟩ := l
  · simp at hl
  obtain _|⟨b,l⟩ := l
  · simp at hl
  obtain _|⟨c,l⟩ := l
  · simp at hl
  have hem : l = [] := by simpa using hl
  subst l
  simp only [hf,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    ← mul_assoc]
  simp_rw [mul_assoc z]
  rw [← mul_sum,sum_cubic,mul_zero]

variable {V : Type}

def rail (e : V × V) : Form V := fun x y =>
  (x e.1 - x e.2) * (y e.1 - y e.2)

def crossLink (e : V × V) : Form V := fun x y =>
  (x e.1 - y e.2) * (y e.1 - x e.2)

def band (e : V × V) : Form V := fun x y => rail e x y * crossLink e x y

variable [Fintype V]

def pillars (a : V → ℕ) : Form V := fun x y => ∏ i, (x i - y i) ^ a i

def network (M U : Edges V) (a : V → ℕ) : Form V := fun x y =>
  (pillars a x y * ∏ e ∈ U, rail e x y) * ∏ e ∈ M, band e x y

lemma network_fixed (M U : Edges V) (a : V → ℕ) (x y : V → R) :
    network M U a (rot x) (rot y) = network M U a x y := by
  simp only [network, pillars, band, rail, crossLink, rot, add_sub_add_right_eq_sub]

lemma network_flip (M U : Edges V) (a : V → ℕ) (x y : V → R) :
    network M U a y x = (∏ i, (-1 : R) ^ a i) * network M U a x y := by
  have ht : pillars a y x = (∏ i, (-1 : R) ^ a i) * pillars a x y := by
    unfold pillars
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [← mul_pow, neg_one_mul, neg_sub]
  have hr (e : V × V) : rail e y x = rail e x y := mul_comm _ _
  have hc (e : V × V) : crossLink e y x = crossLink e x y := mul_comm _ _
  simp only [network, ht, band, hr, hc, mul_assoc]

variable [DecidableEq V]

omit [Fintype V] in
lemma rail_factors (e : V × V) (he : e.1 ≠ e.2) (x y : V → R) (i : V) :
    Factors (hit e i) (fun t => rail e (update x i t) y) := by
  by_cases hi : i = e.1
  · subst i
    rw [hit_fst]
    refine ⟨y e.1 - y e.2, [x e.2], rfl, ?_⟩
    intro t
    simp [rail, Ne.symm he, mul_comm]
  by_cases hj : i = e.2
  · subst i
    rw [hit_snd]
    refine ⟨y e.2 - y e.1, [x e.1], rfl, ?_⟩
    intro t
    simp [rail, he]
    ring
  simp only [hit,hi,hj,or_self,ite_false,rail,update_of_ne (Ne.symm hi),
    update_of_ne (Ne.symm hj)]
  exact Factors.constant _

omit [Fintype V] in
lemma cross_factors (e : V × V) (he : e.1 ≠ e.2) (x y : V → R) (i : V) :
    Factors (hit e i) (fun t => crossLink e (update x i t) y) := by
  by_cases hi : i = e.1
  · subst i
    rw [hit_fst]
    refine ⟨y e.1 - x e.2, [y e.2], rfl, ?_⟩
    intro t
    simp [crossLink, Ne.symm he, mul_comm]
  by_cases hj : i = e.2
  · subst i
    rw [hit_snd]
    refine ⟨y e.2 - x e.1, [y e.1], rfl, ?_⟩
    intro t
    simp [crossLink, he]
    ring
  simp only [hit,hi,hj,or_self,ite_false,crossLink,update_of_ne (Ne.symm hi),
    update_of_ne (Ne.symm hj)]
  exact Factors.constant _

lemma pillar_factors (a : V → ℕ) (x y : V → R) (i : V) :
    Factors (a i) (fun t => pillars a (update x i t) y) := by
  let c := ∏ j ∈ univ.erase i, (x j-y j)^a j
  have hh (t : R) : pillars a (update x i t) y = (t-y i)^a i * c := by
    unfold pillars
    rw [← mul_prod_erase _ _ (mem_univ i), update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  simp only [hh]
  exact (Factors.power (y i) (a i)).mul (Factors.constant c)

theorem network_row {M U : Edges V} {a : V → ℕ}
    (hm : Clean M) (hu : Clean U) (ha : Balanced M U a) (x y : V → R) (i : V) :
    (∑ t, network M U a (update x i t) y) = 0 := by
  apply Factors.zero
  rw [← ha i]
  apply Factors.mul
  · apply Factors.mul
    · exact pillar_factors a x y i
    · exact Factors.finite_prod U (fun e => hit e i)
        (fun e t => rail e (update x i t) y) fun e he => rail_factors e (hu e he) x y i
  · rw [two_mul]
    simp only [band, prod_mul_distrib]
    exact (Factors.finite_prod M (fun e => hit e i) (fun e t => rail e (update x i t) y)
      fun e he => rail_factors e (hm e he) x y i).mul
      (Factors.finite_prod M (fun e => hit e i) (fun e t => crossLink e (update x i t) y)
      fun e he => cross_factors e (hm e he) x y i)

theorem network_good {M U : Edges V} {a : V → ℕ}
    (hm : Clean M) (hu : Clean U) (ha : Balanced M U a) :
    Good (network M U a) where
  fixed := network_fixed M U a
  row := network_row hm hu ha
  col x y i := by
    simp_rw [network_flip M U a (update y i _) x]
    rw [← mul_sum, network_row hm hu ha, mul_zero]

end FourBlocks
