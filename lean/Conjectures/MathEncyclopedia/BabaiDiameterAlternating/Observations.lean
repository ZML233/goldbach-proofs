import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.ObservationsPartOne

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/Observations.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

section

namespace Hexagon.Variance
open Law LowDegree Finset Five Start Four.Scale Block Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {σ : Prob V}

set_option maxRecDepth 8192 in
lemma poincare (h : Expands σ k) (f : Tuple V k → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, f x ^ 2 ≤ 800*σ.E (fun g => ∑ x, (f x-f (onTuple k g x))^2) := by
  have ht := Five.gap σ (1/4) (by norm_num) h f hf
  have hs := sum_le_sum (s:=univ) fun x _ =>
    (show f x*Start.move σ f x ≤ ((f x + Start.move σ f x)/2)^2 by
      linarith only [sq_nonneg (f x-Start.move σ f x)])
  have hx := hs.trans ht
  have he (g : Perm V) :
      (∑ x, (f x-f (onTuple k g x))^2) =
      (2*∑ x, f x^2) - 2*∑ x, f x*f (onTuple k g x) := by
    have hu := Equiv.sum_comp (onTuple k g) (fun x => f x^2)
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,hu,mul_assoc,← mul_sum]
    ring
  have hh : ∑ x, f x*Start.move σ f x = σ.E (fun g => ∑ x, f x*f (onTuple k g x)) :=
    mean_E f σ (fun x g => f (onTuple k g x))
  simp_rw [he]
  rw [Prob.E_sub,Prob.E_const,Prob.E_mul,← hh]
  linarith only [hx]

set_option maxRecDepth 8192 in
lemma centered (h : Expands σ k) (f : Tuple V k → ℝ) (hk : Nonempty (Tuple V k)) :
    avg (fun x => (f x-avg f)^2) ≤
      800*avg (fun x => σ.E (fun g => (f x-f (onTuple k g x))^2)) := by
  have hf : (∑ x, (f x - avg f)) = 0 := by
    have hp : (Fintype.card (Tuple V k):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hk).ne'
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,avg,← mul_assoc,mul_inv_cancel₀ hp,one_mul,sub_self]
  have hp := poincare h _ hf
  simp only [sub_sub_sub_cancel_right] at hp
  conv_lhs => rw [avg]
  conv_rhs => rw [avg]
  rw [mul_left_comm (800:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he := mean_E (fun _ : Tuple V k => 1) σ
    (fun x g => (f x-f (onTuple k g x))^2)
  simp only [one_mul] at he
  rwa [he]

set_option maxRecDepth 8192 in
lemma lift (h : Expands σ k) (x : Tuple V k) (F : Perm V → ℝ)
    (hf : ∀ g u, onTuple k g x = onTuple k u x → F g = F u) :
    (Prob.unif V).E (fun g => (F g-(Prob.unif V).E F)^2) ≤
      800*(Prob.unif V).E (fun g => σ.E fun u => (F g - F (u*g))^2) := by
  let f := Function.extend (fun g => onTuple k g x) F (fun _ => 0)
  have ht : Function.FactorsThrough F (fun g => onTuple k g x) := fun _ _ he => hf _ _ he
  have he (g : Perm V) : f (onTuple k g x) = F g := ht.extend_apply _ _
  have hm (v : Tuple V k → ℝ) : avg v = (Prob.unif V).E (fun g => v (onTuple k g x)) := by
    rw [Prob.E_unif,avg,mul_sum]
  have hc := centered h f ⟨x⟩
  rw [hm,hm f,hm] at hc
  simp only [← onTuple_mul,he] at hc
  exact hc

set_option maxRecDepth 8192 in
lemma uniform_change (g : Perm V) (F : Perm V → ℝ) :
    (Prob.unif V).E (fun u => F (u*g)) = (Prob.unif V).E F := by
  exact Equiv.sum_comp (Equiv.mulRight g) (fun u => (Prob.unif V).w u * F u)

variable {X : Type} [Fintype X]

set_option maxRecDepth 8192 in
lemma orbit (h : Expands σ k) (act : Perm V → Perm X)
    (hm : ∀ g u x, act (g*u) x = act g (act u x))
    (hs : ∀ x, ∃ y : Tuple V k, ∀ g u, onTuple k g y = onTuple k u y → act g x = act u x)
    (f : X → ℝ) :
    let m := fun x => (Prob.unif V).E (fun g => f (act g x))
    ∑ x, (f x-m x)^2 ≤ 800*σ.E (fun g => ∑ x, (f x - f (act g x))^2) := by
  intro m
  have he (x : X) (g : Perm V) : m (act g x) = m x := by
    have hh := uniform_change g (fun u => f (act u x))
    simp only [hm] at hh
    exact hh
  have hu (x : X) :
      (Prob.unif V).E (fun g => (f (act g x)-m (act g x))^2) ≤
        800*(Prob.unif V).E (fun g => σ.E fun u => (f (act g x)-f (act u (act g x)))^2) := by
    obtain ⟨y,hy⟩ := hs x
    have hh := lift h y (fun g => f (act g x)) (fun g u hgu => congrArg f (hy g u hgu))
    simp only [hm] at hh
    simp only [he]
    exact hh
  have aux (p : Prob V) (G : X → Perm V → ℝ) :
      (∑ x, p.E (G x)) = p.E fun g => ∑ x, G x g := by
    simpa only [one_mul] using mean_E (fun _ : X => 1) p G
  have hi := sum_le_sum (s:=univ) fun x _ => hu x
  rw [← mul_sum,aux (Prob.unif V) (fun x g => (f (act g x)-m (act g x))^2),
    aux (Prob.unif V) (fun x g => σ.E (fun u => (f (act g x)-f (act u (act g x)))^2))] at hi
  have h₁ (g : Perm V) := Equiv.sum_comp (act g) (fun x => (f x-m x)^2)
  have h₂ (g : Perm V) := Equiv.sum_comp (act g) (fun x => σ.E fun u => (f x-f (act u x))^2)
  simp only [h₁,h₂,Prob.E_const] at hi
  rw [← aux σ (fun x g => (f x-f (act g x))^2)]
  exact hi

end
end Hexagon.Variance

end

section

namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

set_option maxRecDepth 8192 in
def fresh (X : Tuple V r) (H : PairOp V) :=
  ∑ i, ∑ j, ∑ x, ∑ z, if z ∈ fringe X i j x then 0 else H i j x z ^ 2

set_option maxRecDepth 8192 in
def flip (H : PairOp V) : PairOp V := fun i j x z => H i j z x

set_option maxRecDepth 8192 in
def sums (H : PairOp V) := ∑ i, ∑ j, ∑ x, (∑ z, H i j x z)^2

omit [Fintype V] in
set_option maxRecDepth 8192 in
lemma fringe_card (X : Tuple V r) (i j x : V) : (fringe X i j x).card ≤ r+3 := by
  unfold fringe
  have h₁ := card_insert_le x (insert i (insert j (univ.map X)))
  have h₂ := card_insert_le i (insert j (univ.map X))
  have h₃ := card_insert_le j (univ.map X)
  have h₄ : (univ.map X).card = r := by simp
  omega

set_option maxRecDepth 8192 in
lemma fresh_le (X : Tuple V r) (H F : PairOp V)
    (hf : ∀ i j x, ∃ c, ∀ z ∉ fringe X i j x, F i j x z = c)
    (hu : 2*(r+3) ≤ Fintype.card V) :
    let n := (Fintype.card V:ℝ)
    fresh X H ≤ 30*dist H F + 30/n*sums H + 30*((r:ℝ)+3)/n*pairMass H := by
  intro n
  have he (i j x : V) :
      (∑ z, if z ∈ fringe X i j x then 0 else H i j x z ^ 2) ≤
        30*(∑ z, (H i j x z - F i j x z)^2) + 30/n*(∑ z,H i j x z)^2 +
          30*((r:ℝ)+3)/n*(∑ z,H i j x z ^ 2) := by
    have ha := fringe_card X i j x
    refine (Sparse.outside _ _ _ (hf i j x) (by omega) (by omega)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by norm_num)) (by positivity))
      (sum_nonneg fun _ _ => sq_nonneg _))
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun x _ => he i j x
  simp only [sum_add_distrib,← mul_sum] at h
  exact h

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma flip_back (H F : PairOp V) : dist (flip H) (flip F) = dist H F ∧
    pairMass (flip H) = pairMass H := by
  constructor <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

set_option maxRecDepth 8192 in
lemma fresh_flip (X : Tuple V r) (H : PairOp V) :
    fresh X (flip H) = ∑ i, ∑ j, ∑ x, ∑ z, if x ∈ fringe X i j z then 0 else H i j x z ^ 2 :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

end
end Hexagon.Variance

end

section

namespace Hexagon.Block
open Real Start
noncomputable section

set_option maxRecDepth 8192 in
lemma possible {D n t : ℝ} {Q : ℕ} (hd : 1 ≤ D) (hq : 2 ≤ Q)
    (ht : 1 ≤ t) (hs : t*D < n/10^10) :
    (t*(Q*D) ≤ n/10^9) ∨
      ∃ q : ℕ, 2 ≤ q ∧ q ≤ Q ∧ t*(q*D) ≤ n/10^9 ∧ n/10^10 ≤ t*(q*D)*D := by
  by_cases he : ∃ q : ℕ, 2 ≤ q ∧ q ≤ Q ∧ t*(q*D) ≤ n/10^9 ∧ n/10^10 ≤ t*(q*D)*D
  · exact Or.inr he
  left
  have hp : 0 ≤ t*D := by nlinarith
  have h (q : ℕ) (h₂ : 2 ≤ q) (hu : q ≤ Q) : t*(q*D) ≤ n/10^9 := by
    induction q, h₂ using Nat.le_induction with
    | base =>
      push_cast
      linarith only [hs,hp]
    | succ q hq ih =>
      have hf := lt_of_not_ge fun h => he ⟨q,hq,by omega,ih (by omega),h⟩
      have hp' : 0 ≤ t*((q:ℝ)*D) := by
        have ht₀ : 0 < t := by linarith
        have hd₀ : 0 < D := by linarith
        positivity
      have hle := le_mul_of_one_le_right hp' hd
      push_cast
      linarith only [hs,hp,hf,hle]
  exact h Q hq le_rfl

set_option maxRecDepth 8192 in
lemma run_length (n : ℕ) (hn : 10^16 ≤ n) (ℓ : ℕ) (hl : 1 ≤ ℓ) :
    ∃ N : ℕ, (N:ℝ) ≤ 5*scale (log n) (ℓ+1) ∧ (n:ℝ) ≤ ((2^ℓ:ℕ):ℝ)^N := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hl' : 1 ≤ (ℓ:ℝ) := by exact_mod_cast hl
  have hl₀ : 0 < (ℓ:ℝ) := zero_lt_one.trans_le hl'
  have h₂ : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith only [h]
  let N := ⌈2*log n/ℓ⌉₊
  refine ⟨N,?_,?_⟩
  · have hq : 2*log n/(ℓ:ℝ) ≤ 4*log n/(ℓ+1:ℝ) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hl' hL]
    unfold scale
    push_cast
    refine le_trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*log n/ℓ)).le ?_
    rw [mul_div_assoc 4] at hq
    linarith only [hq,div_nonneg hL (show 0 ≤ (ℓ:ℝ)+1 by positivity)]
  · have hN : 2*log n ≤ (N:ℝ)*ℓ := (div_le_iff₀ hl₀).mp (Nat.le_ceil _)
    push_cast
    apply (log_le_log_iff hp (by positivity)).mp
    rw [log_pow,log_pow]
    linarith only [hN,mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ N*ℓ by positivity)]

set_option maxRecDepth 8192 in
theorem schedule {n ℓ : ℕ} {D : ℝ} (hn : 10^16 ≤ n) (hl : 1 ≤ ℓ) (hd : 1 ≤ D)
    (P : ℕ → ℝ → Prop) (h₀ : P 0 1)
    (step : ∀ (i : ℕ) (t : ℝ), (i:ℝ)+1 ≤ 5*scale (log n) (ℓ+1) → 1 ≤ t → P i t →
      ∀ q : ℕ, 2 ≤ q → q ≤ 2^ℓ → t*(q*D) ≤ (n:ℝ)/10^9 → P (i+1) (t*(q*D))) :
    ∃ (i : ℕ) (t : ℝ), (i:ℝ) ≤ 5*scale (log n) (ℓ+1) ∧ 1 ≤ t ∧ t ≤ (n:ℝ)/10^9 ∧
      (n:ℝ)/10^10 ≤ t*D ∧ P i t := by
  obtain ⟨N,hN,hu⟩ := run_length n hn ℓ hl
  let Q : ℕ := 2^ℓ
  have hQ : 2 ≤ Q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 2 by decide) hl
  have hQ' : 2 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hn' : (10:ℝ)^16 ≤ n := by exact_mod_cast hn
  by_contra he
  have aux (i : ℕ) (hi : i ≤ N) :
      ∃ t : ℝ, (Q:ℝ)^i ≤ t ∧ t ≤ (n:ℝ)/10^9 ∧ P i t := by
    induction i with
    | zero => exact ⟨1,by simp,by linarith only [hn'],h₀⟩
    | succ i ih =>
      obtain ⟨t,h₁,h₂,h₃⟩ := ih (by omega)
      have ht : 1 ≤ t := (one_le_pow₀ (by linarith only [hQ'] : 1 ≤ (Q:ℝ))).trans h₁
      have hb := (Nat.cast_le (α:=ℝ) |>.mpr hi).trans hN
      have hb' : (i:ℝ)+1 ≤ 5*scale (log n) (ℓ+1) := by simpa using hb
      have hs : t*D < (n:ℝ)/10^10 :=
        lt_of_not_ge fun hh => he ⟨i,t,by linarith only [hb'],ht,h₂,hh,h₃⟩
      rcases possible hd hQ ht hs with hfull|⟨q,hq,hq',hcost,hend⟩
      · refine ⟨_,?_,hfull,step i t hb' ht h₃ Q hQ le_rfl hfull⟩
        rw [pow_succ]
        exact mul_le_mul h₁ (le_mul_of_one_le_right (Nat.cast_nonneg _) hd)
          (Nat.cast_nonneg _) (by linarith)
      · have hq₂ : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        exact (he ⟨i+1,_,hb,one_le_mul_of_one_le_of_one_le ht
          (one_le_mul_of_one_le_of_one_le hq₂ hd),hcost,hend,
          step i t hb' ht h₃ q hq hq' hcost⟩).elim
  obtain ⟨t,ht,ht',_⟩ := aux N le_rfl
  have hf : (n:ℝ) ≤ t := hu.trans ht
  linarith only [hf,ht',hn']

end
end Hexagon.Block

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Hexagon.Code
open Finset

abbrev Letter := Fin 16
abbrev Word (k : ℕ) := Fin k → Letter

variable {k q : ℕ}

set_option maxRecDepth 8192 in
def diff (x y : Word k) : Finset (Fin k) := univ.filter fun i => x i ≠ y i

set_option maxRecDepth 8192 in
lemma diff_comm (x y : Word k) : diff x y = diff y x := by
  ext
  simp [diff,ne_comm]

set_option maxRecDepth 8192 in
def weight (x y : Word k) : ℕ := ∏ i, if x i = y i then 16 else 1

set_option maxRecDepth 8192 in
lemma total (x : Word k) : ∑ y, weight x y = 31^k := by
  have hc (a : Letter) : (∑ b : Letter, if a = b then (16:ℕ) else 1) = 31 := by
    have hh (b : Letter) : (if a = b then 16 else 1 : ℕ) = 1 + (if a = b then 15 else 0) := by
      split <;> decide
    simp [hh,sum_add_distrib,Letter]
  unfold weight
  rw [← Fintype.prod_sum (κ:= fun _ : Fin k => Letter) (fun i b => if x i = b then (16:ℕ) else 1)]
  simp [hc]

set_option maxRecDepth 8192 in
lemma near (x y : Word k) (h : 2*(diff x y).card ≤ k) : 4^k ≤ weight x y := by
  let A := univ.filter fun i => x i = y i
  have ha : A.card+(diff x y).card = k := by
    simpa only [card_univ,Fintype.card_fin,A,diff,ne_eq] using
      card_filter_add_card_filter_not (s:=univ) (fun i => x i = y i)
  have he : weight x y = 4^(2*A.card) := by
    unfold weight
    rw [← prod_filter,prod_const,pow_mul]
    exact congrArg (fun a : ℕ => a^A.card) (by decide : 16 = 4^2)
  rw [he]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxRecDepth 8192 in
lemma fresh (hq : q < 2^k) (f : Fin q → Word k) :
    ∃ y : Word k, ∀ a, k < 2*(diff (f a) y).card := by
  by_contra! h
  have he (y : Word k) : 4^k ≤ ∑ a, weight (f a) y := by
    obtain ⟨a,ha⟩ := h y
    exact (near _ _ ha).trans (single_le_sum (f:=fun i => weight (f i) y)
      (fun _ _ => Nat.zero_le _) (mem_univ a))
  have hu := sum_le_sum (s:=univ) fun y _ => he y
  rw [sum_comm] at hu
  simp only [total,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul,
    Word,Letter] at hu
  have hh : q*31^k < 16^k*4^k := calc
    _ < 2^k*31^k := Nat.mul_lt_mul_of_pos_right hq (by positivity)
    _ ≤ _ := by rw [← mul_pow,← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  exact hh.not_ge hu

set_option maxRecDepth 8192 in
def Far (f : Fin q → Word k) : Prop := ∀ a b, a ≠ b → k < 2*(diff (f a) (f b)).card

set_option maxRecDepth 8192 in
theorem family (hq : q ≤ 2^k) : ∃ f : Fin q → Word k, Far f := by
  induction q with
  | zero => exact ⟨Fin.elim0,fun a => a.elim0⟩
  | succ q ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    obtain ⟨y,hy⟩ := fresh (show q < 2^k from hq) f
    refine ⟨Fin.cons y f,?_⟩
    intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact (hab rfl).elim
    · rename_i b
      simpa only [Fin.cons_zero,Fin.cons_succ,diff_comm y] using hy b
    · rename_i a
      simpa only [Fin.cons_zero,Fin.cons_succ] using hy a
    · rename_i a b
      simpa only [Fin.cons_succ] using hf a b (fun h => hab (congrArg Fin.succ h))

end Hexagon.Code

end

section

namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section

set_option maxRecDepth 8192 in
lemma median_exists {X : Type*} [Fintype X] (f : X → ℝ) :
    ∃ m : ℝ, 2*(univ.filter (fun x => m < f x)).card ≤ Fintype.card X ∧
      2*(univ.filter (fun x => f x < m)).card ≤ Fintype.card X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0, by simp, by simp⟩
  | inr h =>
    let U (z : X) := univ.filter fun x => f z < f x
    let A := univ.filter fun z => 2*(U z).card ≤ Fintype.card X
    have hA : A.Nonempty := by
      obtain ⟨w,hw,hmax⟩ := univ.exists_max_image f univ_nonempty
      have he : U w = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        (mem_filter.mp hx).2.not_ge (hmax x (mem_univ _))
      exact ⟨w,mem_filter.mpr ⟨hw,by simp [he]⟩⟩
    obtain ⟨v,hv,hmin⟩ := A.exists_min_image f hA
    refine ⟨f v,(mem_filter.mp hv).2,?_⟩
    let B := univ.filter fun x => f x < f v
    change 2*B.card ≤ _
    by_cases hb : B.Nonempty
    · obtain ⟨y,hy,hymax⟩ := B.exists_max_image f hb
      have hlt : Fintype.card X < 2*(U y).card :=
        lt_of_not_ge fun hle => (mem_filter.mp hy).2.not_ge
          (hmin y (mem_filter.mpr ⟨mem_univ _,hle⟩))
      have hd : Disjoint B (U y) := disjoint_left.mpr fun x hx hx' =>
        (mem_filter.mp hx').2.not_ge (hymax x hx)
      have hu := card_le_univ (B ∪ U y)
      rw [card_union_of_disjoint hd] at hu
      omega
    · rw [not_nonempty_iff_eq_empty.mp hb]
      simp

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

set_option maxRecDepth 8192 in
def variation (p : Prob V) (f : Tuple V k → ℝ) : ℝ :=
  p.E fun g => ∑ x, |f x - f (onTuple k g x)|

set_option maxRecDepth 8192 in
lemma peel (a b t u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (a = 0 ∧ u = 0) ∨ (t ≤ a ∧ u = 1))
    (hv : (b = 0 ∧ v = 0) ∨ (t ≤ b ∧ v = 1)) :
    |a-b| = |(a-t*u)-(b-t*v)| + t*|u-v| := by
  rcases hu with ⟨rfl,rfl⟩ | ⟨ha',rfl⟩ <;> rcases hv with ⟨rfl,rfl⟩ | ⟨hb',rfl⟩
  · simp
  · simp [abs_of_nonneg hb,abs_of_nonpos (sub_nonpos.mpr hb')]
  · simp [abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr ha')]
  · rw [show (a-t*1)-(b-t*1) = a-b by ring]
    simp

set_option maxRecDepth 8192 in
theorem coarea (p : Prob V) (φ : ℝ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : 2*(univ.filter (fun x => 0 < f x)).card ≤ Fintype.card (Tuple V k)) :
    φ*(∑ x, f x) ≤ variation p f := by
  let E := univ.filter fun x => 0 < f x
  by_cases hE : E.Nonempty
  · obtain ⟨w,hw,hmin⟩ := E.exists_min_image f hE
    have hw' : 0 < f w := (mem_filter.mp hw).2
    let r (x : Tuple V k) := f x - f w * bit E x
    have hspl (x : Tuple V k) : (f x = 0 ∧ bit E x = 0) ∨
        (f w ≤ f x ∧ bit E x = 1) := by
      by_cases hx : x ∈ E
      · exact Or.inr ⟨hmin x hx,by simp [bit,hx]⟩
      · exact Or.inl ⟨le_antisymm (le_of_not_gt fun h =>
          hx (mem_filter.mpr ⟨mem_univ _,h⟩)) (hf x),by simp [bit,hx]⟩
    have hr (x : Tuple V k) : 0 ≤ r x := by
      unfold r
      rcases hspl x with ⟨he,hb'⟩ | ⟨hle,hb'⟩
      · simp [he,hb']
      · simpa [hb'] using sub_nonneg.mpr hle
    have hlt : (univ.filter (fun x => 0 < r x)).card < E.card := by
      apply card_lt_card
      constructor
      · intro x hx
        refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 ?_⟩
        exact sub_le_self _ (mul_nonneg hw'.le (by unfold bit; split <;> norm_num))
      · intro hh
        have h := (mem_filter.mp (hh hw)).2
        simp [r,bit,hw] at h
    have hrec := coarea p φ hb r hr ((Nat.mul_le_mul_left 2 hlt.le).trans hs)
    have he : variation p f = variation p r + f w * boundary p E := by
      unfold variation boundary changeSum Prob.E
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [mul_left_comm (f w),← mul_add]
      congr 1
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => peel _ _ _ _ _ (hf x) (hf _) (hspl x) (hspl _)
    have hbit : ∑ x, bit E x = (E.card:ℝ) := by
      simp only [bit,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    have hr' : ∑ x, r x = ∑ x, f x - f w * E.card := by
      unfold r
      rw [sum_sub_distrib,← mul_sum,hbit]
    rw [hr'] at hrec
    rw [he]
    linarith only [hrec,mul_le_mul_of_nonneg_left (hb E hs) hw'.le]
  · have hzero : f = fun _ => 0 := by
      funext x
      exact le_antisymm (le_of_not_gt fun hx => hE ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩) (hf x)
    simp [hzero,variation,Prob.E]
termination_by (univ.filter (fun x => 0 < f x)).card
decreasing_by exact hlt

set_option maxRecDepth 8192 in
lemma split_abs (a b m : ℝ) :
    |max (a-m) 0-max (b-m) 0|+|max (m-a) 0-max (m-b) 0| = |a-b| := by
  rcases le_total a m with ha|ha <;> rcases le_total b m with hb|hb
  · rw [max_eq_right (by linarith : a-m ≤ 0),max_eq_right (by linarith : b-m ≤ 0),
      max_eq_left (by linarith : 0 ≤ m-a),max_eq_left (by linarith : 0 ≤ m-b),
      show (m-a)-(m-b) = b-a by ring, abs_sub_comm b]
    simp
  · rw [max_eq_right (by linarith : a-m ≤ 0),max_eq_left (by linarith : 0 ≤ b-m),
      max_eq_left (by linarith : 0 ≤ m-a),max_eq_right (by linarith : m-b ≤ 0),
      abs_of_nonpos (by linarith : 0-(b-m) ≤ 0), abs_of_nonneg (by linarith : 0 ≤ m-a-0),
      abs_of_nonpos (by linarith : a-b ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ a-m),max_eq_right (by linarith : b-m ≤ 0),
      max_eq_right (by linarith : m-a ≤ 0),max_eq_left (by linarith : 0 ≤ m-b),
      abs_of_nonneg (by linarith : 0 ≤ a-m-0),abs_of_nonpos (by linarith : 0-(m-b) ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ a-b)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ a-m),max_eq_left (by linarith : 0 ≤ b-m),
      max_eq_right (by linarith : m-a ≤ 0),max_eq_right (by linarith : m-b ≤ 0),
      show (a-m)-(b-m) = a-b by ring]
    simp

set_option maxRecDepth 8192 in
lemma median_bound {p : Prob V} (h : Expands p k) (f : Tuple V k → ℝ) :
    ∃ m : ℝ, (∑ x, |f x-m|) ≤ 4*variation p f := by
  obtain ⟨m,ha,hb⟩ := median_exists f
  let u (x : Tuple V k) := max (f x-m) 0
  let v (x : Tuple V k) := max (m-f x) 0
  have hu := coarea p (1/4) h u (fun _ => le_max_right _ _)
    (by simpa [u,sub_pos] using ha)
  have hv := coarea p (1/4) h v (fun _ => le_max_right _ _)
    (by simpa [v,sub_pos] using hb)
  have he : variation p u + variation p v = variation p f := by
    unfold variation Prob.E
    rw [← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [← mul_add,← sum_add_distrib]
    exact congrArg (p.w g * ·) (sum_congr rfl fun x _ => split_abs _ _ _)
  have hsum : ∑ x, |f x-m| = ∑ x, u x + ∑ x, v x := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases le_total (f x) m with h₁|h₁
    · simp [u,v,max_eq_left (sub_nonneg.mpr h₁),max_eq_right (sub_nonpos.mpr h₁),
        abs_of_nonpos (sub_nonpos.mpr h₁)]
    · simp [u,v,max_eq_left (sub_nonneg.mpr h₁),max_eq_right (sub_nonpos.mpr h₁),
        abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact ⟨m,by linarith only [hu,hv,he,hsum]⟩

set_option maxRecDepth 8192 in
lemma deviation {p : Prob V} (h : Expands p k) (f : Tuple V k → ℝ) (d : ℝ)
    (hd : ∑ x, f x = (Fintype.card (Tuple V k):ℝ)*d) :
    (∑ x, |f x-d|) ≤ 8*variation p f := by
  obtain ⟨m,hm⟩ := median_bound h f
  have hu := abs_sum_le_sum_abs (s:=univ) (f:=fun x => f x-m)
  rw [sum_sub_distrib,hd,sum_const,card_univ,nsmul_eq_mul,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm d m] at hu
  have hl := sum_le_sum (s:=univ) fun x _ => abs_sub_le (f x) m d
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hl
  linarith only [hu,hm,hl]

end
end Hexagon.Start

end

section

namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section

open Four
variable {V : Type} [Fintype V] [DecidableEq V] {k j : ℕ} {σ : Prob V}

variable {r : ℕ}

set_option maxRecDepth 8192 in
def completions (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (x : Tuple V k) : ℝ :=
  (E.filter fun z => i.trans z = x).card

set_option maxRecDepth 8192 in
lemma completion_sum (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) :
    ∑ x, completions E i x = E.card := by
  unfold completions
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter E univ (fun z => i.trans z)]
  simp

set_option maxRecDepth 8192 in
lemma completion_fiber (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (x : Tuple V k) :
    completions E i x = ∑ z, if i.trans z = x then bit E z else 0 := by
  unfold completions
  rw [← sum_filter]
  simp only [bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext z
  simp [and_comm]

set_option maxRecDepth 8192 in
lemma completion_move (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (x : Tuple V k)
    (g : Equiv.Perm V) :
    completions E i (onTuple k g x) =
      ∑ z, if i.trans z = x then bit E (onTuple r g z) else 0 := by
  rw [completion_fiber,← Equiv.sum_comp (onTuple r g)]
  refine sum_congr rfl fun z _ => ?_
  have h : i.trans (onTuple r g z) = onTuple k g (i.trans z) :=
    Function.Embedding.ext fun _ => rfl
  simp only [h,Equiv.apply_eq_iff_eq]

set_option maxRecDepth 8192 in
lemma completion_variation (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) :
    variation σ (completions E i) ≤ boundary σ E := by
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (σ.nonneg g)
  have hh (P : Prop) [Decidable P] (a b : ℝ) :
      |(if P then a else 0)-(if P then b else 0)| = if P then |a-b| else 0 := by
    split <;> simp
  simp only [completion_move]
  simp only [completion_fiber,← sum_sub_distrib]
  refine (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  simp [hh,changeSum]

set_option maxRecDepth 8192 in
def meanDegree (E : Finset (Tuple V r)) (k : ℕ) : ℝ :=
  E.card/(Fintype.card (Tuple V k):ℝ)

set_option maxRecDepth 8192 in
theorem marginal (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (h : Expands σ k) :
    (∑ x, |completions E i x - meanDegree E k|) ≤ 8*boundary σ E := by
  refine le_trans (deviation h _ _ ?_) (mul_le_mul_of_nonneg_left
    (completion_variation E i) (by norm_num))
  rw [completion_sum]
  by_cases hp : E.Nonempty
  · obtain ⟨x,_⟩ := hp
    have hk : 0 < (Fintype.card (Tuple V k):ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i.trans x⟩)
    unfold meanDegree
    field_simp
  · simp [meanDegree,not_nonempty_iff_eq_empty.mp hp]

set_option maxRecDepth 8192 in
theorem omitted_bound (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r)
    (h : Expands σ k) {a : ℝ} (ha : 0 ≤ a) :
    a*(discard E a i).card ≤ (1+a)*(8*boundary σ E) := by
  let H := heavy E a i
  have hdis : (discard E a i).card = ∑ x ∈ H, (E.filter fun z => i.trans z = x).card := by
    rw [sum_card_fiberwise_eq_card_filter E H (fun z => i.trans z)]
    rfl
  rw [hdis,Nat.cast_sum,mul_sum]
  have hb := (sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (f:=fun x => |completions E i x - meanDegree E k|) (fun _ _ _ => abs_nonneg _)).trans
    (marginal E i h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by linarith))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have hc := (mem_filter.mp hx).2
  rw [mul_div_assoc] at hc
  change (1+a)*meanDegree E k < completions E i x at hc
  change a*completions E i x ≤ _
  linarith only [hc,mul_le_mul_of_nonneg_left (le_abs_self (completions E i x - meanDegree E k))
    (show 0 ≤ 1+a by linarith)]

end
end Hexagon.Start

end

section

open Finset LowDegree Law Law.Prob BoundaryDecay StepBridge Ten WordBall Sixteen
namespace Hexagon.Early
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)}
    {W U D : ℕ} {σ : Prob V}

set_option maxRecDepth 8192 in
theorem amplified {k q : ℕ} {L : ℝ} (hL : 100000000 ≤ L)
    (hk : (k : ℝ) ≤ 5 * L^4) (hq : q = ⌈100 * L⌉₊) (W : ℕ) :
    2*(20*k+1)*(k*(q*(W+rad W L 10))) ≤ rad W L 100 := by
  have h : 0 ≤ L := by linarith only [hL]
  have hc : (q : ℝ) ≤ 101*L := by
    rw [hq]
    exact (Nat.ceil_lt_add_one (show 0 ≤ 100*L by positivity)).le.trans (by linarith only [hL])
  have hk' : 20*(k : ℝ)+1 ≤ 101 * L^4 := by
    linarith only [hk,one_le_pow₀ (by linarith only [hL] : 1 ≤ L) (n := 4)]
  have hw : (W:ℝ) ≤ rad W L 10 := Nat.cast_le.mpr (rad_base W _ hL)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  calc
    _ ≤ 2*(101*L^4)*(5*L^4*(101*L*((rad W L 10:ℝ)+rad W L 10))) := by gcongr
    _ = 204020 * ((rad W L 10:ℝ)*L^9) := by ring
    _ ≤ 204020 * (rad W L (10+9):ℝ) :=
      mul_le_mul_of_nonneg_left (rad_real W 10 9 hL) (by norm_num)
    _ ≤ _ := by
      exact_mod_cast rad_factor W hL (by decide : 204020 ≤ 100000000) (by decide : 10+9 < 100)

set_option maxRecDepth 8192 in
theorem approximate (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hT : 100000 * Real.log (Fintype.card V) ≤ exponent S W)
    (hT' : exponent S W ≤ 5 * Real.log (Fintype.card V)^4)
    (hD : D = ⌊(1-eta) * exponent S W⌋₊)
    {F : ℝ} (hF : Real.log (Fintype.card V)^20 ≤ F)
    (hF' : F ≤ (Fintype.card V:ℝ)^((999:ℝ)/1000))
    (hfix : ∀ g ∈ ball S (2*W), g ≠ 1 → ((fixed g).card:ℝ) ≤ F)
    (hσ : σ.Supported S (rad W (Real.log (Fintype.card V)) 10)) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w) :
    let m := ⌊exponent S W-1⌋₊
    let k := m - ⌈10000 * Real.log F⌉₊
    Sixteen.Ready S (rad W (Real.log (Fintype.card V)) 100) k := by
  intro m k
  have hn := Sixteen.two_le _ hL
  have ht : 2 ≤ exponent S W := by linarith only [hL,hT]
  obtain ⟨hm,hhalf,hmt,htn⟩ := sizes hs h hn ht m rfl
  have hcap : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ ⌊F⌋₊ :=
    fun g hg he => Nat.le_floor (hfix g hg he)
  have hmF := le_fixed_cap hs hcap hn hm hmt
  have hd : 2 ≤ D := by
    rw [hD]
    apply Nat.le_floor
    norm_num [eta]
    linarith only [hT,hL]
  have hd' : D ≤ Fintype.card V := by
    rw [hD]
    refine Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le ?_).trans ?_)
    · norm_num [eta]
      linarith only [ht]
    · unfold eta
      linarith only [htn,ht]
  have hkm : k ≤ m := Nat.sub_le _ _
  let q := ⌈100 * Real.log (Fintype.card V)⌉₊
  have hg : Good (chunk S W σ q) k (1/16) := by
    refine Ten.budget hs hcap hkm hhalf hd hd' hinv hmix ?_
    intro i hi
    exact small_nums hn hL hT hT' hF hF' rfl hD rfl rfl hd hhalf hmF hi
  obtain ⟨p,hp,herr⟩ := hg.every (hkm.trans hm) (by norm_num) (length_bound hσ W q)
  have he : p.Err k (1/8) := by
    rw [err_iff]
    intro x
    have hrow := herr x
    unfold Ten.dist imageMass at hrow
    linarith only [hrow]
  obtain ⟨u,he',hu,hi⟩ := Law.Prob.amplify hs he (by norm_num) hp (20*k+1) (by omega)
  have hk : (k : ℝ) ≤ 5 * Real.log (Fintype.card V)^4 :=
    (Nat.cast_le.mpr hkm).trans (hmt.le.trans hT')
  refine ⟨u,fun g hg => ball_mono (amplified (q:=q) hL hk rfl W) (hu g hg),hi,
    (accurate_iff u k).mpr ?_⟩
  have hpow : (1/8:ℝ)^(20*k+1) ≤ 2 * Real.exp (-10*k) := calc
    _ ≤ Real.exp (-1/2)^(20*k+1) := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (Real.add_one_le_exp (-1/2))) _
    _ ≤ Real.exp (-10*k) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      push_cast
      linarith only
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
  intro x f hf
  exact (he' x f hf).trans hpow

end
end Hexagon.Early

end

section

namespace Hexagon.Anchor
open Equiv Real LowDegree Finset Law WordBall MatrixTransfer
open LayerNorm SupersetMap PrefixMixing
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m i s D : ℕ}

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
theorem rows_bound (hm : m ≤ Fintype.card V)
    (M : Rows (Entry V m s)) (hb : ∀ e, |M e| ≤ 1) :
    meanSq M ≤ ((Fintype.card V:ℝ)^s)^2 := by
  unfold meanSq
  rw [div_le_iff₀ (count_pos hm),← real_inner_self_eq_norm_sq,
    PiLp.inner_apply]
  calc
    _ ≤ ∑ _e : Entry V m s, (1:ℝ) := by
      refine sum_le_sum fun e _ => ?_
      simpa only [Real.inner_apply] using
        (show M e * M e ≤ 1 by nlinarith only [sq_abs (M e),hb e,abs_nonneg (M e)])
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,Fintype.card_prod,
        Nat.cast_mul,Nat.cast_mul,card_layer,mul_comm (count V m),← pow_two]
      have hh : (Fintype.card (Tuple V s):ℝ) ≤ (Fintype.card V:ℝ)^s := by
        rw [label_card]
        exact_mod_cast Nat.descFactorial_le_pow _ _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2)
        (count_nonneg V m)

set_option maxRecDepth 8192 in
theorem frob_entry (E : Rows (Entry V i s)) (x : Tuple V i) (z t : Tuple V s) :
    E (index x,z,t)^2 ≤ frobSq (block E (index x)) := by
  have h : block E (index x) z t = E (index x,z,t) := by
    simp [block,z.injective,t.injective]
  rw [← h]
  unfold frobSq
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (mem_univ (z : Fin s → V)))
  exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ (t : Fin s → V))

set_option maxRecDepth 8192 in
theorem concentration (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2*s ≤ D)
    (hd : D ≤ Fintype.card V) (σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g)
    (hmix : Accuracy.Accurate D σ.w)
    (A : ℕ → Rows (Entry V m s)) (hA : ∀ d e, |A d e| ≤ 1)
    (p δ : ℝ) (hδ : 0 < δ)
    (hnum : (Fintype.card V+1:ℝ) *
        ((max (2*exp (-10*D)) (beta m i (D-2*s)))^2 * ((Fintype.card V:ℝ)^s)^2) ≤ p*δ^2) :
    ∃ G : Finset (Tuple V i), ((univ \ G).card:ℝ) ≤ p*Fintype.card (Tuple V i) ∧
      ∀ x ∈ G, ∀ d ≤ Fintype.card V, ∀ z t : Tuple V s,
        |relabel i σ.w (A d) (index x,z,t) -
          relabel i (uniformWeight _) (A d) (index x,z,t)| ≤ δ := by
  let n := Fintype.card V
  let K := (max (2*exp (-10*D)) (beta m i (D-2*s)))^2 * ((Fintype.card V:ℝ)^s)^2
  let c := (Fintype.card (Tuple V i):ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hp : 0 < Fintype.card (Tuple V i) := by
    rw [label_card,Nat.descFactorial_pos]
    exact hi.trans hm
  have hc1 : (∑ _x : Tuple V i, c) = 1 := by
    unfold c
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  let E (d : ℕ) := relabel i (centeredWeight σ.w) (A d)
  let Z (x : Tuple V i) := ∑ d ∈ range (n+1), frobSq (block (E d) (index x))
  have hz (x : Tuple V i) (d : ℕ) : 0 ≤ frobSq (block (E d) (index x)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hZ (x : Tuple V i) : 0 ≤ Z x := sum_nonneg fun d _ => hz x d
  have hsum : c * ∑ x, Z x ≤ p*δ^2 := by
    unfold Z
    rw [sum_comm,mul_sum]
    refine le_trans ?_ hnum
    calc
      _ ≤ ∑ _d ∈ range (n+1), K := by
        refine sum_le_sum fun d _ => ?_
        rw [mean_block (E d) c hc1]
        exact (lemma_six hi hm hs hd σ.w σ.nonneg σ.total hinv (by positivity : 0 ≤ 2*exp (-10*D))
          (Accuracy.spectral σ.w hinv hmix) (A d)).trans
            (mul_le_mul_of_nonneg_left (rows_bound hm _ (hA d)) (sq_nonneg _))
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  let G := univ.filter fun x => Z x ≤ δ^2
  refine ⟨G,?_,?_⟩
  · have he := exceptional hc hδ Z hZ hsum
    have heq : univ \ G = univ.filter (fun x => δ^2 < Z x) := by ext; simp [G]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← heq] at he
    unfold c at he
    rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at he
    exact he
  intro x hx d hd' z t
  rw [← centered_entry]
  have h := (frob_entry (E d) x z t).trans ((single_le_sum
    (fun j _ => hz x j) (mem_range.mpr (Nat.lt_succ_of_le hd'))).trans (mem_filter.mp hx).2)
  change |E d (index x,z,t)| ≤ δ
  nlinarith only [h,sq_abs (E d (index x,z,t)),hδ,abs_nonneg (E d (index x,z,t))]

end
end Hexagon.Anchor

end

section

namespace Hexagon.Route
open Finset Twelve
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxRecDepth 8192 in
def score (b : ℝ) (p : V → ℝ) : ℝ :=
  (∑ y, p y)^2 + b*(∑ y, (p y)^2) - 2*(∑ y, p y) + 1

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
theorem score_nn (b : ℝ) (hb : 0 < b) (p : V → ℝ) : 0 ≤ score b p := by
  unfold score
  linarith only [sq_nonneg ((∑ y, p y)-1),
    mul_nonneg hb.le (sum_nonneg (s:=univ) (fun y _ => sq_nonneg (p y)))]

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
theorem large_support (b : ℝ) (_hb : 0 < b) (p : V → ℝ) (T : Finset V)
    (h : score b p < 1/2) (hp : ∀ y, p y ≠ 0 → y ∈ T) : b ≤ 4*(T.card:ℝ) := by
  by_contra! hh
  have hs : (∑ y, p y)^2 ≤ T.card * ∑ y, (p y)^2 := by
    have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) p
    have ht : ∑ y ∈ T, p y = ∑ y, p y :=
      sum_subset (subset_univ _) fun y _ hn => Classical.byContradiction fun he => hn (hp y he)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,ht] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  have ht := mul_le_mul_of_nonneg_right hh.le
    (sum_nonneg (s:=univ) (fun y _ => sq_nonneg (p y)))
  unfold score at h
  linarith only [h,hs,ht,sq_nonneg ((∑ y,p y)-1/2),sq_nonneg (∑ y,p y)]

set_option maxRecDepth 8192 in
theorem representatives (X Y : Finset V) (E : Setoid V) (b D : ℝ) (hb : 0 < b)
    (hsize : 4*(X.card:ℝ) ≤ D*b) (h : ∀ x ∈ Y, b ≤ 4*((X ∩ cls E x).card:ℝ)) :
    ∃ k : ℕ, (k:ℝ) ≤ D ∧ ∃ r : Fin k → V, ∀ y ∈ Y, ∃ j, E.r (r j) y := by
  classical
  let T (x : V) := X ∩ cls E x
  let U := Y.image T
  have hd : (U : Set (Finset V)).PairwiseDisjoint id := by
    intro A ha B hb' hne
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb'
    have hx := (mem_cls _ _ _).mp (mem_inter.mp hz).2
    have hy := (mem_cls _ _ _).mp (mem_inter.mp hz').2
    have he := E.trans hx (E.symm hy)
    apply hne
    have heq : cls E x = cls E y := by
      ext a
      rw [mem_cls,mem_cls]
      exact ⟨E.trans (E.symm he),E.trans he⟩
    unfold T
    rw [heq]
  have hu : (U.biUnion id).card ≤ X.card := by
    apply card_le_card
    intro z hz
    obtain ⟨A,hA,hz⟩ := mem_biUnion.mp hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hA
    exact (mem_inter.mp hz).1
  rw [card_biUnion hd] at hu
  have hcost : (U.card:ℝ) ≤ D := by
    apply (mul_le_mul_iff_left₀ hb).mp
    have hu' := Nat.cast_le (α:=ℝ) |>.mpr hu
    rw [Nat.cast_sum] at hu'
    simp only [id_eq] at hu'
    have he : ∑ _A ∈ U, b ≤ ∑ A ∈ U, 4*(A.card:ℝ) := by
      refine sum_le_sum fun A hA => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hA
      exact h x hx
    rw [sum_const,nsmul_eq_mul,← mul_sum] at he
    linarith only [he,hu',hsize]
  have hex (A : ↥U) : ∃ y, T y = A.val := by
    obtain ⟨y,_,hy⟩ := mem_image.mp A.property
    exact ⟨y,hy⟩
  choose g hg using hex
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  refine ⟨U.card,hcost,g ∘ e,fun y hy => ?_⟩
  let A : ↥U := ⟨T y,mem_image_of_mem T hy⟩
  obtain ⟨j,hj⟩ := e.surjective A
  have hh : T (g A) = T y := hg A
  have hy' : b ≤ 4*((T y).card:ℝ) := h y hy
  have ht : 0 < (T y).card := Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [hy',hb])
  obtain ⟨z,hz⟩ := card_pos.mp ht
  have hz' : z ∈ T (g A) := hh.symm ▸ hz
  refine ⟨j,?_⟩
  rw [Function.comp_apply,hj]
  exact E.trans ((mem_cls _ _ _).mp (mem_inter.mp hz').2)
    (E.symm ((mem_cls _ _ _).mp (mem_inter.mp hz).2))

set_option maxRecDepth 8192 in
theorem extract (X : Finset V) (E : Setoid V) (b D : ℝ) (hb : 0 < b)
    (hsize : 4*(X.card:ℝ) ≤ D*b) (p : V → V → ℝ)
    (hp : ∀ x ∈ X, ∀ y, p x y ≠ 0 → y ∈ X ∧ E.r x y)
    (hs : ∑ x ∈ X, score b (p x) ≤ (X.card:ℝ)/200) :
    ∃ k : ℕ, (k:ℝ) ≤ D ∧ ∃ (r : Fin k → V) (Y : Finset V),
      99*X.card ≤ 100*Y.card ∧ ∀ y ∈ Y, ∃ j, E.r (r j) y := by
  let Y := X.filter fun x => score b (p x) < 1/2
  have h (x) (hx : x ∈ Y) : b ≤ 4*((X ∩ cls E x).card:ℝ) := by
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    exact large_support b hb _ _ hl fun y hy =>
      mem_inter.mpr ⟨(hp x hx y hy).1,(mem_cls _ _ _).mpr (hp x hx y hy).2⟩
  obtain ⟨k,hk,r,hr⟩ := representatives X Y E b D hb hsize h
  refine ⟨k,hk,r,Y,?_,hr⟩
  have hY : Y ⊆ X := filter_subset _ _
  have hy (x) (hx : x ∈ X \ Y) : 1/2 ≤ score b (p x) :=
    le_of_not_gt fun he => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩)
  have hc := ((sum_le_sum hy).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
    (fun x _ _ => score_nn b hb (p x)))).trans hs
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hY,Nat.cast_sub (card_le_card hY)] at hc
  exact_mod_cast (show 99*(X.card:ℝ) ≤ 100*(Y.card:ℝ) by linarith only [hc])

end
end Hexagon.Route

end

section

namespace Hexagon.Early
open Real Finset

set_option maxRecDepth 8192 in
theorem log_gap {L T U a : ℝ} (hl : 0 < L) (hp : 0 < T)
    (ha : 0 ≤ a) (hu : a ≤ L) (hg : T*L + (1/10^10)*T*a ≤ U*L) :
    (1/10^22)*a ≤ (log U - log T)*L := by
  let z := (1/10^10)*a/L
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z ≤ 1 := (div_le_one hl).mpr (by linarith only [ha,hu])
  have hlog : z/2 ≤ log (1+z) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg hz)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [hz,hz']
  have he : T*(1+z) ≤ U := by
    rw [← mul_le_mul_iff_left₀ hl]
    unfold z
    field_simp
    linarith only [hg]
  have hm := log_le_log (by positivity) he
  rw [log_mul hp.ne' (by positivity)] at hm
  have ht := mul_le_mul_of_nonneg_right (show z/2 ≤ log U - log T by linarith only [hlog,hm]) hl.le
  unfold z at ht
  rw [div_right_comm,div_mul_cancel₀ _ hl.ne'] at ht
  linarith only [ht,ha]

set_option maxRecDepth 8192 in
theorem poly_log {L T : ℝ} (hL : 100000000 ≤ L) (ht : 0 < T) (hu : T ≤ 5*L^4) :
    log T ≤ 5*log L := by
  have h1 : 0 < L := by linarith only [hL]
  have h := log_le_log ht (hu.trans (show 5*L^4 ≤ L^5 by
    rw [pow_succ L 4,mul_comm (L^4) L]
    exact mul_le_mul_of_nonneg_right (by linarith only [hL]) (by positivity)))
  simpa only [log_pow,Nat.cast_ofNat] using h

set_option maxRecDepth 8192 in
theorem loop {L : ℝ} {W D : ℕ} (T : ℕ → ℝ) (Good : ℕ → ℕ → Prop) (Done : ℕ → Prop)
    (hL : 100000000 ≤ L) (hW : 1 ≤ W) (hinit : Good W D)
    (bounds : ∀ R d, W ≤ R → Good R d → ¬ Done R →
      1 ≤ T R ∧ 1 ≤ d ∧ log (T R)+log d ≤ 10*log L)
    (next : ∀ R d, W ≤ R → Good R d → ¬ Done R →
      (∃ U : ℕ, R ≤ U ∧ log U ≤ log R + 200*log L ∧ Done U) ∨
      ∃ (U e : ℕ) (b : ℝ), R < U ∧ b ≤ log L ∧ log U ≤ log R + 200*b ∧ Good U e ∧
        (1/10^22)*(b*log L) ≤ (log (T U)+log e-(log (T R)+log d))*L) :
    ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + 10^27*L ∧ Done R := by
  classical
  have hl : 0 < L := by linarith only [hL]
  have ha : 0 < log L := log_pos (by linarith only [hL])
  let B := log W + 10^27*L
  let fee (R d : ℕ) := 10^25*(log (T R)+log d)*L
  let P (R : ℕ) := W ≤ R ∧ ∃ d, Good R d ∧ log R * log L ≤ log W * log L + fee R d
  by_contra! he
  have base : P W := by
    obtain ⟨ht,hd,_⟩ := bounds W D le_rfl hinit (he W le_rfl (by linarith only [hL]))
    have ht' := log_nonneg ht
    have hd' := log_nonneg (by exact_mod_cast hd : (1:ℝ) ≤ D)
    exact ⟨le_rfl,D,hinit,le_add_of_nonneg_right (by unfold fee; positivity)⟩
  let F := (range (⌊exp B⌋₊+1)).filter P
  have mem (R : ℕ) (h : P R) (hb : log R ≤ B) : R ∈ F := by
    have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr (hW.trans h.1)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor ((log_le_iff_le_exp hp).mp hb))),h⟩
  obtain ⟨R,hR,hmax⟩ := F.exists_max_image id
    ⟨W,mem W base (by unfold B; linarith only [hL])⟩
  obtain ⟨hr,d,hd,hcost⟩ := (mem_filter.mp hR).2
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr (hW.trans hr)
  have hb : log R ≤ B := by
    have hm : R ≤ ⌊exp B⌋₊ := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hR).1)
    exact (log_le_iff_le_exp hp).mpr
      ((Nat.cast_le.mpr hm).trans (Nat.floor_le (exp_pos _).le))
  have hnd := he R hr hb
  obtain ⟨_,_,hdu⟩ := bounds R d hr hd hnd
  have hroom : log R + 200*log L ≤ B := by
    have hx := mul_le_mul_of_nonneg_right hdu hl.le
    have hy := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hl) ha.le
    unfold fee at hcost
    unfold B
    apply (mul_le_mul_iff_left₀ ha).mp
    linarith only [hx,hy,hcost,ha,mul_pos hl ha]
  rcases next R d hr hd hnd with ⟨U,hu,hlog,hs⟩ | ⟨U,e,b,hu,hb',hlog,hg,hinc⟩
  · exact he U (hr.trans hu) (hlog.trans hroom) hs
  have hpaid : log U * log L ≤ log W * log L + fee U e := by
    have h := mul_le_mul_of_nonneg_right hlog ha.le
    have hh : 0 ≤ b := by
      have hm := log_le_log hp (Nat.cast_le.mpr hu.le)
      linarith only [hlog,hm]
    unfold fee at hcost ⊢
    linarith only [h,hinc,hcost,mul_nonneg hh ha.le]
  have hub : log U ≤ B := by linarith only [hroom,hlog,hb']
  exact hu.not_ge (hmax U (mem U ⟨hr.trans hu.le,e,hg,hpaid⟩ hub))

end Hexagon.Early

end

section

open Finset LowDegree LayerNorm SupersetMap PrefixMixing MatrixTransfer
open Law Law.Prob WordBall BoundaryDecay StepBridge

open Ten TupleSplit
namespace Hexagon.Pairing
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {i m D : ℕ}
    {G C : Type} [Fintype G] [Fintype C]

set_option maxRecDepth 8192 in
theorem field_bound (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hs : 2 ≤ D)
    (hn : D ≤ Fintype.card V) (σ : Equiv.Perm V → ℝ) (hσ : ∀ g, 0 ≤ σ g)
    (hone : ∑ g, σ g = 1) (hinv : ∀ g, σ g⁻¹ = σ g) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hmix : ∀ u : Rows (Tuple V D), (∑ x, u x) = 0 →
      ‖walk σ (onTuple D) u‖ ≤ ξ * ‖u‖)
    (M : Rows (Entry V m 1))
    (W : Walk G (Tuple V i) (Fin 1 → V)) (J : Cells W C) (w : G → Equiv.Perm V)
    (hpref : ∀ g x j, W.p g x j = w g (x j))
    (hsuf : ∀ g z, W.s g z = postperm (Fin 1) (w g) z)
    (hmat : ∀ x (z t : Tuple V 1), J.matrix (fun g => postperm (Fin 1) (w g)) x z t =
        relabel i σ M (index x,z,t))

    (p δ lam r l B : ℝ) (hδ : 0 < δ) (hl : 0 < l)
    (hrate : lam + δ ≤ r^2)
    (hnum : (max ξ (beta m i (D-2)))^2 * meanSq M ≤ p * δ^2)
    (hZ : ∀ x : Tuple V i, ∀ v : (Fin 1 → V) → ℝ, harmonic prefixRow x v →
      form (block (relabel i (uniformWeight _) M) (index x)) v ≤ lam * PrefixMixing.sq v)
    (htr : ∀ Q : Layer V m, (∑ z : V, M (Q,WordBall.single z,WordBall.single z)) ≤ B)
    (hi' : i < Fintype.card V) :
    ∃ a : Tuple V i → (Fin 1 → V) → ℝ,
      av (fun y : Tuple V (i+1) => a (left y) (right y)) ≤
        p + (l * B / ((Fintype.card V-i:ℕ):ℝ) + (r*Real.sqrt (Fintype.card V))^2/l) ∧
      ∀ f : Tuple V i → (Fin 1 → V) → ℝ, Walk.GoodTest (harmonic prefixRow) f →
        (∀ x z, |f x z| ≤ 1) → ∀ x z, |(W.step^[2] f) x z| ≤ a x z := by
  let c := (Fintype.card (Tuple V i):ℝ)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hc1 : (∑ _x : Tuple V i, c) = 1 := by
    have hp : 0 < Fintype.card (Tuple V i) := by
      rw [label_card,Nat.descFactorial_pos]
      exact hi'.le
    unfold c
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
  let R₁ := J.matrix (fun g => postperm (Fin 1) (w g))
  let E := relabel i (centeredWeight σ) M
  let Z := fun x : Tuple V i => R₁ x - block E (index x)
  have hE : c * ∑ x, frobSq (R₁ x - Z x) ≤ p * δ^2 := by
    change c * ∑ x, frobSq (R₁ x - (R₁ x - block E (index x))) ≤ _
    simp only [sub_sub_cancel]
    rw [mean_block E c hc1]
    exact (lemma_six hi hm (by omega : 2*1 ≤ D) hn σ hσ hone hinv hξ hmix M).trans hnum
  have hz : ∀ x v, harmonic prefixRow x v → form (Z x) v ≤ lam * PrefixMixing.sq v := by
    intro x v hv
    apply le_trans _ (hZ x v hv)
    apply le_of_eq
    apply form_congr x v hv
    intro z t
    simp only [Z,R₁,Pi.sub_apply,hmat,block,z.injective,t.injective,↓reduceDIte,
      E,centered_entry]
    exact sub_sub_cancel (relabel i σ M (index x,z,t)) (relabel i (uniformWeight _) M (index x,z,t))
  let u := fun g => postperm (Fin 1) (w g)
  let E := fun x => frobSq (J.matrix u x - Z x)
  let bad := fun x => δ^2 < E x
  let _ : DecidablePred bad := fun x => inferInstanceAs (Decidable (δ^2 < E x))
  have h0 (x : Tuple V i) : 0 ≤ E x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsmall (x : Tuple V i) (hx : ¬ bad x) (v : (Fin 1 → V) → ℝ) (hv : harmonic prefixRow x v) :
      ∑ t, J.wt x t * PrefixMixing.sq (J.action u x v t) ≤ r^2 * PrefixMixing.sq v := by
    change J.energy u x v ≤ _
    rw [J.energy_eq_form]
    have hb := form_bound (J.matrix u x - Z x) v δ hδ.le (le_of_not_gt hx)
    rw [form_sub] at hb
    have h := mul_le_mul_of_nonneg_right hrate
      (show 0 ≤ PrefixMixing.sq v from sum_nonneg fun _ _ => sq_nonneg _)
    linarith only [hb, h, hz x v hv]
  have hstep := harmonic_step W prefixRow w hpref hsuf
  have hcontract (F : Tuple V i → (Fin 1 → V) → ℝ) (A : ℝ)
      (hF : Walk.GoodTest (harmonic prefixRow) F)
      (hA : ∀ y, PrefixMixing.sq (F y) ≤ A^2) (x : Tuple V i) (hx : ¬ bad x) :
      PrefixMixing.sq (W.step F x) ≤ (r*A)^2 := by
    apply row_bound (J.wt x) (J.action u x (W.step F x)) (fun t => F (J.Y x t))
      _ r A (J.wt_nonneg x) (J.wt_one x)
    · simpa only [PrefixMixing.sq,pow_two] using J.pairing u hsuf x F (W.step F x)
    · exact hsmall x hx _ (hstep F hF x)
    · exact fun _ => hA _

  let d (x : Tuple V i) (z : Fin 1 → V) := J.matrix u x z z
  let b (x : Tuple V i) : ℝ := if bad x then 1 else 0
  let R := (r*Real.sqrt (Fintype.card V))^2
  refine ⟨fun x z => W.avg b x + (l*d x z + R/l),?_,?_⟩
  · have htrace (x : Tuple V i) : (∑ z : V, d x (fun _ => z)) ≤ B := by
      refine le_trans ?_ (relabel_trace hi hm ⟨σ,hσ,hone⟩ M htr x)
      exact le_of_eq (sum_congr rfl fun z _ => hmat x (WordBall.single z) (WordBall.single z))
    rw [av_add,av_left hi']
    refine add_le_add ?_ (average hi' d hl.le (fun x z => diag_nonneg J u x z) htrace)
    rw [av,W.sum_avg]
    exact exceptional hc hδ E h0 hE
  · intro f hf hf1 x z
    refine two J u hsuf hl hf1 bad (sq_nonneg _) ?_ x z
    refine hcontract f (Real.sqrt (Fintype.card V)) hf ?_
    intro y
    rw [Real.sq_sqrt (by positivity)]
    simpa only [pow_one] using ConditionalMixing.bounded_sq (hf1 y)

variable {S : Finset (Equiv.Perm V)} {W F : ℕ}

set_option maxRecDepth 8192 in
theorem one_point (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hF : ∀ g ∈ ball S (2*W), g ≠ 1 → (fixed g).card ≤ F)
    (hi : i ≤ m) (hm : m ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V - i)
    (hd : 2 ≤ D) (hD : D ≤ Fintype.card V)
    (σ : Prob V) (hinv : ∀ g, σ.w g⁻¹ = σ.w g) (hmix : Accuracy.Accurate D σ.w)
    (p δ r : ℝ) (hδ : 0 < δ)
    (hrate : singleRate S W m i F + δ ≤ r^2)
    (hnum : (max (2 * Real.exp (-10 * D)) (LayerNorm.beta m i (D-2)))^2 *
        ((F : ℝ) + (Fintype.card V : ℝ) ^ ((1 : ℝ) + m - exponent S W)) ≤ p * δ^2)
    (l : ℝ) (hl : 0 < l) :
    let n := Fintype.card V
    let B := (F:ℝ)+(n:ℝ)^((1:ℝ)+m-exponent S W)
    meanTV (chunk S W σ 2) (i+1) ≤ meanTV (chunk S W σ 2) i +
      (p + (l*B/((n-i:ℕ):ℝ)+(r*Real.sqrt n)^2/l)) := by
  intro n B
  let u := BallMixing.weights (images S W m) (uniformWeight _)
  have hu (P : Layer V m) (l : Tuple V m) (b : ↥(ball S W)) : 0 ≤ u P l b := by
    unfold u BallMixing.weights uniformWeight
    split <;> positivity
  have h1 (P : Layer V m) (b : ↥(ball S W)) :
      ∑ l, u P l b = uniformWeight _ b := by simp [u,BallMixing.weights]
  have hag (P : Layer V m) (l : Tuple V m) (b c : ↥(ball S W))
      (hb : u P l b ≠ 0) (hc : u P l c ≠ 0) :
      ∀ v ∈ P.val, element S W b v = element S W c v := by
    have he (d : ↥(ball S W)) (hd' : u P l d ≠ 0) : images S W m P d = l := by
      by_contra hh
      simp [u,BallMixing.weights,hh] at hd'
    exact agree S W m P b c ((he b hb).trans (he c hc).symm)
  let J := ClassWalk.cells i m 1 hi hm (element S W) σ.w (uniformWeight _) σ.nonneg σ.total
    (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)) uniformWeight_sum u hu h1 hag
  have he := (mul_le_mul_of_nonneg_left (single_bound hs (by omega) hm hF)
      (sq_nonneg _)).trans hnum

  have hi' : i < Fintype.card V := by omega
  obtain ⟨a,hav,hpoint⟩ := field_bound hi hm hd hD σ.w σ.nonneg σ.total hinv
    (by positivity : 0 ≤ 2 * Real.exp (-10 * D)) (Accuracy.spectral σ.w hinv hmix)
    (M S W m 1) _ J (ClassWalk.move (element S W)) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (ClassMatrix.matrix_eq (element S W) σ.w u J rfl) p δ _ r l B
    hδ hl hrate he (single_form hs hF hi hm hn) (fun Q => trace_le Q hs (by omega) hF) hi'
  have ha : Strong (chunk S W σ 2) i a := by
    intro f hf hf1 x z
    rw [chunk_E]
    exact hpoint f hf hf1 x z
  exact (ha.mean hi').trans (add_le_add le_rfl hav)

end
end Hexagon.Pairing

end

section

namespace Hexagon.Route
open Anchor Equiv Finset Law LowDegree BabaiDiameter.Complement
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {R i : ℕ} {P : Tuple V i}

structure Trace (V : Type) [Fintype V] [DecidableEq V] where
  seen : Finset V
  test : Perm V → ℝ
  nn : ∀ g, 0 ≤ test g
  le : ∀ g, test g ≤ 1
  loc : localOn seen test
  inv : ∀ t : Perm V, (∀ x ∈ seen, t x = x) → ∀ g, test (t*g*t⁻¹) = test g

namespace Trace

set_option maxRecDepth 8192 in
def nil (V : Type) [Fintype V] [DecidableEq V] : Trace V where
  seen := ∅
  test _ := 1
  nn _ := zero_le_one
  le _ := le_rfl
  loc _ _ _ := rfl
  inv _ _ _ := rfl

set_option maxRecDepth 8192 in
def both (A B : Trace V) : Trace V where
  seen := A.seen ∪ B.seen
  test g := A.test g * B.test g
  nn g := mul_nonneg (A.nn g) (B.nn g)
  le g := (mul_le_of_le_one_right (A.nn g) (B.le g)).trans (A.le g)
  loc g h he := by
    dsimp only
    rw [A.loc g h (fun x hx => he x (mem_union_left _ hx)),
      B.loc g h (fun x hx => he x (mem_union_right _ hx))]
  inv t ht g := by
    rw [A.inv t (fun x hx => ht x (mem_union_left _ hx)),
      B.inv t (fun x hx => ht x (mem_union_right _ hx))]

set_option maxRecDepth 8192 in
def push (A : Trace V) (x y : V) : Trace V where
  seen := insert x (insert y A.seen)
  test g := if g x = y then A.test g else 0
  nn g := by split; exact A.nn g; exact le_rfl
  le g := by split; exact A.le g; exact zero_le_one
  loc g h he := by
    dsimp only
    rw [he _ (mem_insert_self _ _),A.loc g h
      (fun z hz => he z (mem_insert_of_mem (mem_insert_of_mem hz)))]
  inv t ht g := by
    have hx : t⁻¹ x = x := by
      have h := ht _ (mem_insert_self _ _)
      exact (show t⁻¹ x = t⁻¹ (t x) by rw [h]).trans (t.symm_apply_apply x)
    have hy := ht _ (mem_insert_of_mem (mem_insert_self y _))
    have he : (t*g*t⁻¹) x = y ↔ g x = y := by
      rw [Perm.mul_apply,Perm.mul_apply,hx]
      exact (show t (g x) = y ↔ t (g x) = t y by rw [hy]).trans t.injective.eq_iff
    rw [A.inv t (fun z hz => ht z (mem_insert_of_mem (mem_insert_of_mem hz)))]
    exact if_congr he rfl rfl

set_option maxRecDepth 8192 in
def val (A : Trace V) (p : Prob V) := p.E A.test

set_option maxRecDepth 8192 in
theorem pos (A : Trace V) (p : Prob V) : 0 ≤ A.val p :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (A.nn g)

set_option maxRecDepth 8192 in
theorem bound (A : Trace V) (p : Prob V) : A.val p ≤ 1 :=
  le_trans (sum_le_sum (fun g _ => mul_le_of_le_one_right (p.nonneg g) (A.le g))) p.total.le

set_option maxRecDepth 8192 in
theorem close (A : Trace V) (w : Witness S R P) (hs : A.seen.card ≤ width (Fintype.card V)) :
    |A.val w.κ - A.val w.ρ| ≤ error (Fintype.card V) :=
  w.approx A.seen hs A.test A.loc (fun g => by rw [abs_of_nonneg (A.nn g)]; exact A.le _)

set_option maxRecDepth 8192 in
theorem sum_out (A : Trace V) (p : Prob V) (x : V) :
    ∑ y, (A.push x y).val p = A.val p := by
  unfold val Prob.E
  rw [sum_comm]
  exact sum_congr rfl fun g _ => by simp [push]

set_option maxRecDepth 8192 in
theorem sum_in (A : Trace V) (p : Prob V) (y : V) :
    ∑ x, (A.push x y).val p = A.val p := by
  unfold val Prob.E
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  change (∑ x, p.w g * (if g x = y then A.test g else 0)) = _
  rw [Equiv.sum_comp g (fun x => p.w g * (if x = y then A.test g else 0))]
  simp

set_option maxRecDepth 8192 in
theorem transport (A : Trace V) (w : Witness S R P) (t : Perm V)
    (ht : fixes P t) (ha : ∀ v ∈ A.seen, t v = v) (x y : V) :
    (A.push (t x) (t y)).val w.ρ = (A.push x y).val w.ρ := by
  unfold val Prob.E
  rw [← (MulAut.conj t).toEquiv.sum_comp
    (fun g => w.ρ.w g * (A.push (t x) (t y)).test g)]
  refine sum_congr rfl fun g _ => ?_
  change w.ρ.w (t*g*t⁻¹) * (if (t*g*t⁻¹) (t x) = t y then A.test (t*g*t⁻¹) else 0) =
    w.ρ.w g * (if g x = y then A.test g else 0)
  rw [w.symm t ht g,A.inv t ha g]
  simp

set_option maxRecDepth 8192 in
theorem outside_sum (A : Trace V) (p : Prob V) (hp : ∀ g, p.w g ≠ 0 → fixes P g)
    {x : V} (hx : x ∈ outside P) : ∑ y ∈ outside P, (A.push x y).val p = A.val p := by
  refine (sum_subset (subset_univ _) ?_).trans (A.sum_out p x)
  intro y _ hy
  refine sum_eq_zero fun g _ => ?_
  by_cases hg : p.w g = 0
  · simp [hg]
  have he : g x ≠ y := by
    rintro rfl
    apply hy
    rw [mem_outside] at hx ⊢
    intro j
    rw [← hp g hg j]
    exact fun h => hx j (g.injective h)
  simp [push,he]

set_option maxRecDepth 8192 in
theorem swap_fixed {x y : V} (hx : x ∈ outside P) (hy : y ∈ outside P) :
    fixes P (swap x y) := by
  intro j
  exact swap_apply_of_ne_of_ne (fun h => mem_outside.mp hx j h.symm)
    (fun h => mem_outside.mp hy j h.symm)

set_option maxRecDepth 8192 in
theorem diag_eq (A : Trace V) (w : Witness S R P) {x y : V}
    (hx : x ∈ outside P) (hy : y ∈ outside P) (hx' : x ∉ A.seen) (hy' : y ∉ A.seen) :
    (A.push y y).val w.ρ = (A.push x x).val w.ρ := by
  have h := A.transport w _ (swap_fixed hx hy)
    (fun z hz => swap_apply_of_ne_of_ne (fun he => hx' (he ▸ hz)) (fun he => hy' (he ▸ hz))) x x
  simpa only [swap_apply_left] using h

set_option maxRecDepth 8192 in
theorem edge (A : Trace V) (w : Witness S R P) {x y : V}
    (hx : x ∈ outside P) (hx' : x ∉ A.seen) (hne : x ≠ y) :
    ((outside P).card-(A.seen.card:ℝ)-1)*(A.push x y).val w.ρ ≤ A.val w.ρ := by
  let T := outside P \ insert y A.seen
  have hcard : (outside P).card ≤ T.card + (A.seen.card+1) := by
    have hc := card_le_card (show outside P ⊆ T ∪ insert y A.seen by
      intro v hv
      by_cases h : v ∈ insert y A.seen
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩))
    exact hc.trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le _ _) _))
  have he (z) (hz : z ∈ T) : (A.push z y).val w.ρ = (A.push x y).val w.ρ := by
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    have hne' : y ≠ z := fun he => hz' (he ▸ mem_insert_self _ _)
    have h := A.transport w _ (swap_fixed hx hz)
      (fun u hu => swap_apply_of_ne_of_ne (fun hu' => hx' (hu' ▸ hu))
        (fun hu' => hz' (mem_insert_of_mem (hu' ▸ hu)))) x y
    rwa [swap_apply_left,swap_apply_of_ne_of_ne hne.symm hne'] at h
  have hh := sum_congr rfl he
  rw [sum_const,nsmul_eq_mul] at hh
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ T)
    (fun _ _ _ => (A.push _ y).pos w.ρ)).trans_eq (A.sum_in w.ρ y))
  rw [hh]
  apply mul_le_mul_of_nonneg_right _ ((A.push x y).pos w.ρ)
  have hc : ((outside P).card:ℝ) ≤ (T.card:ℝ)+(A.seen.card+1) := by exact_mod_cast hcard
  linarith only [hc]

end Trace
end
end Hexagon.Route

end

section

namespace Hexagon.Induct
open Equiv Real WordBall Diameter LowDegree Eleven Twelve Last
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ} {δ c₀ : ℝ}

set_option maxRecDepth 8192 in
theorem counts_of_input (h : Frame S) (hd : 1/log (log (Fintype.card V)) ≤ δ)
    (hp : PrefixInput S W δ c₀) : Counts S W δ c₀ := by
  intro R hw ht hs T η k hf
  let n := Fintype.card V
  obtain ⟨P,hm,b,hb,H,hlen,hh,r,Y,hy,hcov⟩ := hp R hw ht hs hf
  have hn : 100 ≤ n := le_trans (by decide) h.degree
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 100000000 ≤ log n := h.large
  have hl : 0 < log n := by linarith only [hL]
  have hT : exp (log n/log (log n)) ≤ T := by
    apply le_trans _ ht
    rw [rpow_def_of_pos hn',exp_le_exp,← mul_one_div]
    exact mul_le_mul_of_nonneg_left hd hl.le
  have hu : T ≤ exp (log n) := by
    rw [exp_log hn']
    exact Sixteen.exp_upper S R (by omega)
  have hkt : (k:ℝ) ≤ T :=
    (prefix_bounds hL hT hu (div_mul_cancel₀ _ hl.ne') rfl).2.2.1
  have hk : k ≤ (49*n+99)/100 := Nat.cast_le.mp
    (hkt.trans (cap h.symm (by omega) hs))
  have hc : OrbitCover S R P 100000 b := by
    refine ⟨H,hlen,hh,r,Y,?_,hcov⟩
    change 99*(n-k) ≤ 100*Y.card at hy
    change 49*n ≤ 100*Y.card
    omega
  refine ⟨_,b,hb,hm,?_⟩
  simpa only [Nat.cast_ofNat] using lemma_eleven h.symm hs (by omega) (by decide) hc

set_option maxRecDepth 8192 in
theorem gain_from_counts (h : Frame S) (hd : 1/log (log (Fintype.card V)) ≤ δ)
    (hcnt : Counts S W δ c₀) : GainExp S W δ (coefficient c₀) := by
  intro R hw ht
  by_cases hs : Small S (12*R)
  · exact Or.inl hs
  right
  let n := Fintype.card V
  let T := exponent S R
  let x := log T/log n
  have hn : 9 ≤ n := le_trans (by decide) h.degree
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 100000000 ≤ log n := h.large
  have hl : 0 < log n := by linarith only [hL]
  have hT : exp (log n/log (log n)) ≤ T := by
    apply le_trans _ ht
    rw [rpow_def_of_pos hp,exp_le_exp,← mul_one_div]
    exact mul_le_mul_of_nonneg_left hd hl.le
  have htp := (exp_pos _).trans_le hT
  have hlog := (threshold hL hT).1
  have hx : 0 < x := div_pos (by linarith only [hlog]) hl
  have hco (r : ℝ) (hr : coefficient c₀ ≤ r) :
      T*(1+coefficient c₀*x) ≤ T*(1+r*x) :=
    mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hr hx.le) _) htp.le
  by_cases hf : ((ball S R).card:ℝ)^(1+c₀*(x/100000000)) ≤ (ball S (9*R)).card
  · refine (hco _ (min_le_left _ _)).trans ?_
    apply le_trans _ (Sixteen.exp_mono S h.large (show 9*R ≤ 19*R by omega))
    have hb : (0:ℝ) < (ball S R).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one_mem S R⟩)
    have hg := log_le_log (rpow_pos_of_pos hb _) hf
    rw [log_rpow hb] at hg
    rw [show c₀/100000000*x = c₀*(x/100000000) by ring]
    conv_lhs => rw [mul_comm,show T = exponent S R from rfl,exponent,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hg hl.le
  · obtain ⟨M,b,hb,hm,hg⟩ := hcnt R hw ht hs (lt_of_not_ge hf)
    refine (hco _ (min_le_right _ _)).trans ?_
    rw [one_div,inv_mul_eq_div]
    exact centralizer_gain (by omega : 0 < n) hL hT (Sixteen.exp_upper S R hn)
      (show x*log n = log T from div_mul_cancel₀ _ hl.ne') rfl hb hm hg

end Hexagon.Induct

end

section

namespace Hexagon.Anchor
open Equiv Real LowDegree Finset Law WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}
  {S : Finset (Perm V)} {R : ℕ}

set_option maxRecDepth 8192 in
def prob {I : Type} [Fintype I] (w : I → ℝ) (f : I → Perm V)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) : Prob V where
  w g := ∑ i, if f i = g then w i else 0
  nonneg _ := sum_nonneg fun i _ => by split; exact hn i; exact le_rfl
  total := by
    rw [sum_comm]
    simpa using ht

set_option maxRecDepth 8192 in
theorem prob_mem {I : Type} [Fintype I] (w : I → ℝ) (f : I → Perm V)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (g : Perm V) (hg : (prob w f hn ht).w g ≠ 0) :
    ∃ i, w i ≠ 0 ∧ f i = g := by
  by_contra! h
  apply hg
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  · simp [h i hi]

abbrev Draw (S : Finset (Perm V)) (R m : ℕ) := Tuple V m × ↥(ball S R) × ↥(ball S R)

set_option maxRecDepth 8192 in
def qmass (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) (x : Draw S R m) : ℝ :=
  let u := RestrictionCount.weight S R Q
  u x.1 x.2.1 * u x.1 x.2.2 / (∑ k, u x.1 k)

set_option maxRecDepth 8192 in
def quotient (x : Draw S R m) : Perm V := x.2.2.val⁻¹*x.2.1.val

set_option maxRecDepth 8192 in
theorem qmass_nn (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) (x : Draw S R m) :
    0 ≤ qmass S R Q x := by
  have h (b) : 0 ≤ RestrictionCount.weight S R Q x.1 b := by
    rw [RestrictionCount.weight_eq]
    split <;> positivity
  exact div_nonneg (mul_nonneg (h _) (h _)) (sum_nonneg fun _ _ => h _)

set_option maxRecDepth 8192 in
theorem qmass_total (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) :
    ∑ x, qmass S R Q x = 1 := by
  simp only [Fintype.sum_prod_type,qmass,ClassField.class_mass]
  rw [sum_comm]
  simp only [RestrictionCount.weight,BallMixing.weights,sum_ite_eq,mem_univ,↓reduceIte,uniformWeight_sum]

set_option maxRecDepth 8192 in
def kernel (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) : Prob V :=
  prob (qmass S R Q) quotient (qmass_nn S R Q) (qmass_total S R Q)

set_option maxRecDepth 8192 in
theorem kernel_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (Q : Layer V m) (g : Perm V)
    (hg : (kernel S R Q).w g ≠ 0) :
    g ∈ ball S (2*R) ∧ ∀ v ∈ Q.val, g v = v := by
  obtain ⟨⟨l,b,c⟩,hp,rfl⟩ := prob_mem _ _ (qmass_nn S R Q) (qmass_total S R Q) g hg
  have hb : images S R m Q b = l := by
    by_contra h
    simp [qmass,RestrictionCount.weight,BallMixing.weights,h] at hp
  have hc : images S R m Q c = l := by
    by_contra h
    simp [qmass,RestrictionCount.weight,BallMixing.weights,h] at hp
  refine ⟨quotient_mem hs b.property c.property,fun v hv => ?_⟩
  have he : b.val v = c.val v := agree S R m Q b c (hb.trans hc.symm) v hv
  change c.val⁻¹ (b.val v) = v
  rw [he]
  exact c.val.symm_apply_apply v

set_option maxRecDepth 8192 in
theorem kernel_one (S : Finset (Perm V)) (R : ℕ) (Q : Layer V m) :
    (kernel S R Q).w 1 = RestrictionCount.diag S R Q := by
  change (∑ x : Draw S R m, if quotient x = 1 then qmass S R Q x else 0) = _
  simp only [Fintype.sum_prod_type,quotient,inv_mul_eq_one,Subtype.val_inj,
    sum_ite_eq',mem_univ,↓reduceIte]
  rfl

open MatrixTransfer
variable {i : ℕ}

set_option maxRecDepth 8192 in
def moved (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (σ : Prob V) (P : Tuple V i) : Prob V where
  w g := ∑ h : Perm V, ∑ Q : Layer V m, ClassWalk.coeff i m σ.w P h Q * (μ Q).w (h*g*h⁻¹)
  nonneg g := sum_nonneg fun h _ => sum_nonneg fun Q _ =>
    mul_nonneg (ClassWalk.coeff_nonneg σ.w σ.nonneg P h Q) ((μ Q).nonneg _)
  total := by
    rw [sum_comm]
    refine Eq.trans ?_ σ.total
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm,← ClassWalk.coeff_sum hi hm σ.w P h]
    refine sum_congr rfl fun Q _ => ?_
    rw [← mul_sum]
    have ht : (∑ g, (μ Q).w (h*g*h⁻¹)) = 1 :=
      ((MulAut.conj h).toEquiv.sum_comp (μ Q).w).trans (μ Q).total
    rw [ht,mul_one]

set_option maxRecDepth 8192 in
theorem moved_E (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (σ : Prob V) (P : Tuple V i) (f : Perm V → ℝ) :
    (moved hi hm μ σ P).E f = ∑ h : Perm V, ∑ Q : Layer V m,
      ClassWalk.coeff i m σ.w P h Q * (μ Q).E (fun g => f (h⁻¹*g*h)) := by
  unfold Prob.E moved
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← (MulAut.conj h).toEquiv.sum_comp (fun g => (μ Q).w g * f (h⁻¹*g*h)),mul_sum]
  refine sum_congr rfl fun g _ => ?_
  change _ = _ * ((μ Q).w (h*g*h⁻¹) * f (h⁻¹*(h*g*h⁻¹)*h))
  simp only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]

set_option maxRecDepth 8192 in
theorem moved_symm (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (μ : Layer V m → Prob V) (P : Tuple V i) (t : Perm V) (ht : fixes P t) (g : Perm V) :
    (moved hi hm μ (Prob.unif V) P).w (t*g*t⁻¹) =
      (moved hi hm μ (Prob.unif V) P).w g := by
  let c := ClassWalk.coeff i m (Prob.unif V).w P
  have ht' (h : Perm V) : onLayer i (h*t) (index P) = onLayer i h (index P) := by
    apply Subtype.ext
    change (index P).val.map (h*t).toEmbedding = (index P).val.map h.toEmbedding
    rw [index_val]
    ext v
    simp only [mem_map,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨j,rfl⟩,he⟩
      exact ⟨P j,⟨j,rfl⟩,show h (P j) = v by rw [← ht j]; exact he⟩
    · rintro ⟨_,⟨j,rfl⟩,he⟩
      exact ⟨P j,⟨j,rfl⟩,show h (t (P j)) = v by rw [ht j]; exact he⟩
  change _ = ∑ h, ∑ Q, c h Q * (μ Q).w (h*g*h⁻¹)
  rw [← Equiv.sum_comp (Equiv.mulRight t) (fun h => ∑ Q, c h Q * (μ Q).w (h*g*h⁻¹))]
  refine sum_congr rfl fun h _ => sum_congr rfl fun Q _ => ?_
  change c h Q * (μ Q).w (h*(t*g*t⁻¹)*h⁻¹) = c (h*t) Q * (μ Q).w (h*t*g*(h*t)⁻¹)
  simp only [c,ClassWalk.coeff,ht',mul_inv_rev,mul_assoc,Prob.unif,uniformWeight]

set_option maxRecDepth 8192 in
theorem moved_mem (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (hs : ∀ g ∈ S, g⁻¹ ∈ S) (σ : Prob V) (P : Tuple V i)
    (g : Perm V) (hg : (moved hi hm (kernel S R) σ P).w g ≠ 0) :
    fixes P g ∧ (σ.Supported S R → g ∈ ball S (4*R)) := by
  obtain ⟨h,_,hh⟩ := exists_ne_zero_of_sum_ne_zero hg
  obtain ⟨Q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨hc,hg'⟩ := mul_ne_zero_iff.mp hq
  obtain ⟨ha,hfix⟩ := kernel_mem hs Q _ hg'
  have hσ : σ.w h ≠ 0 := by
    intro he
    simp [ClassWalk.coeff,he] at hc
  have hsub : (onLayer i h (index P)).val ⊆ Q.val := by
    by_contra he
    simp [ClassWalk.coeff,he] at hc
  constructor
  · intro j
    have hj : P j ∈ (index P).val := by rw [index_val]; exact mem_image_of_mem P (mem_univ j)
    have hx : h (P j) ∈ Q.val := hsub (mem_map.mpr ⟨P j,hj,rfl⟩)
    have he := hfix _ hx
    simpa using he
  · intro hp
    have hmem := hp h hσ
    have hx := WordBall.mul_mem (inv_mem hs hmem) (WordBall.mul_mem ha hmem)
    rw [show 4*R = R+(2*R+R) by omega]
    simpa only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using hx

set_option maxRecDepth 8192 in
theorem moved_one (hi : i ≤ m) (hm : m ≤ Fintype.card V)
    (σ : Prob V) (P : Tuple V i) (hn : 1 < Fintype.card V) :
    (moved hi hm (kernel S R) σ P).w 1 ≤ (Fintype.card V:ℝ)^((m:ℝ)-exponent S R) := by
  let b := (Fintype.card V:ℝ)^((m:ℝ)-exponent S R)
  refine le_trans ?_ (σ.E_const b).le
  refine sum_le_sum fun h _ => ?_
  rw [← ClassWalk.coeff_sum hi hm σ.w P h,sum_mul]
  refine sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left ?_
    (ClassWalk.coeff_nonneg σ.w σ.nonneg P h Q)
  rw [mul_one,mul_inv_cancel,kernel_one]
  exact RestrictionCount.power_bound S R Q hn

end
end Hexagon.Anchor

end

section

namespace Hexagon.Anchor
open Real Induct LayerNorm
noncomputable section
variable {L T : ℝ} {i m s D n : ℕ}

set_option maxRecDepth 8192 in
theorem long_log (hl : 0 < L) (ha : 100000 ≤ log L) : 10^16 ≤ L := calc
  _ ≤ (1000:ℝ)^6 := by norm_num
  _ ≤ exp 10000 ^ 6 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 10000)) _
  _ ≤ _ := by
    rw [← exp_nat_mul,← le_log_iff_exp_le hl,Nat.cast_ofNat]
    linarith only [ha]

set_option maxRecDepth 8192 in
theorem gap (hL : 10^16 ≤ L) (hT : L^3 ≤ T) (ht : 6 ≤ log T)
    (hm : m = ⌊T-1⌋₊) (hi : (i:ℝ) ≤ (1-(log T/L)/100000000/4)*T) :
    i ≤ m ∧ 0 < (m:ℝ) ∧ (m:ℝ) ≤ 10^9*L*((m-i:ℕ):ℝ) := by
  have hl : 0 < L := by linarith only [hL]
  have hb : 10^11*L ≤ T := by
    have hh : 10^11 ≤ L^2 := by nlinarith only [hL]
    linarith only [mul_le_mul_of_nonneg_right hh hl.le,hT]
  have hp : 0 < T := by linarith only [hb,hl]
  have h₁ : (m:ℝ) ≤ T-1 := by rw [hm]; exact Nat.floor_le (by linarith only [hb,hL])
  have h₂ : T-1 < (m:ℝ)+1 := by rw [hm]; exact Nat.lt_floor_add_one _
  have h₃ := mul_le_mul_of_nonneg_right hi hl.le
  have h₄ := mul_le_mul_of_nonneg_right (div_mul_cancel₀ (log T) hl.ne').le hp.le
  have h₅ := mul_le_mul_of_nonneg_right (div_mul_cancel₀ (log T) hl.ne').ge hp.le
  have he : (m:ℝ) ≤ 10^9*L*((m:ℝ)-i) := by
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂.le hl.le,h₃,h₄,h₅,
      mul_le_mul_of_nonneg_right ht hp.le,hb,hl]
  have hm' : 0 < (m:ℝ) := by linarith only [h₂,hb,hL]
  have hi' : i ≤ m := Nat.cast_le.mp (sub_nonneg.mp
    (pos_of_mul_pos_right (hm'.trans_le he) (by positivity)).le)
  exact ⟨hi',hm',by rwa [Nat.cast_sub hi']⟩

set_option maxRecDepth 8192 in
theorem decay (hL : 10^16 ≤ L) (hs : (s:ℝ) ≤ 11*L) (hD : L^4 ≤ D)
    (hm : 0 < (m:ℝ)) (hi : (m:ℝ) ≤ 10^9*L*((m-i:ℕ):ℝ)) :
    2*s ≤ D ∧ (max (2*exp (-10*D)) (beta m i (D-2*s)))^2 ≤ exp (-10000*L^2) := by
  have hl : 0 < L := by linarith only [hL]
  have h1 : L^2 ≤ L^3 := pow_le_pow_right₀ (by linarith only [hL] : 1 ≤ L) (by decide)
  have h2 : 10^16*L^3 ≤ D := by
    linarith only [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ L^3),hD]
  have h3 : L ≤ L^2 := by nlinarith only [hL]
  have hd : 2*s ≤ D := by
    exact_mod_cast (show 2*(s:ℝ) ≤ D by linarith only [hs,h2,h1,h3,hl])
  refine ⟨hd,?_⟩
  rcases max_choice (2*exp (-10*D)) (beta m i (D-2*s)) with he|he
  · rw [he]
    calc
      _ ≤ (exp 1 * exp (-10*D))^2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (by positivity)) _
      _ ≤ _ := by
        rw [← exp_add,← exp_nat_mul,exp_le_exp,Nat.cast_ofNat]
        linarith only [h2,h1,h3,hL]
  rw [he,beta_sq]
  let a := ((D-2*s+1:ℕ):ℝ)
  have ha : 10000*10^9*L^3 ≤ a := by
    unfold a
    rw [Nat.cast_add,Nat.cast_sub hd,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith only [h2,h1,h3,hs,hl]
  have hstep : max (1-a/m) 0 ≤ exp (-(a/m)) :=
    max_le (by linarith only [add_one_le_exp (-(a/m))]) (exp_pos _).le
  refine (pow_le_pow_left₀ (le_max_right _ _) hstep _).trans ?_
  rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_mul,neg_le_neg_iff,← mul_div_assoc,le_div_iff₀ hm]
  linarith only [mul_le_mul_of_nonneg_right hi (sq_nonneg L),
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (m-i))]

set_option maxRecDepth 8192 in
theorem costs (hn : 0 < (n:ℝ)) (hL : 10^16 ≤ log n) (hs : (s:ℝ) ≤ 11*log n)
    {a : ℝ} (hnn : 0 ≤ a) (ha : a ≤ exp (-10000*(log n)^2)) :
    ((n:ℝ)+1)*(a*((n:ℝ)^s)^2) ≤ error n*(error n^2)^2 ∧
    4*n*((n:ℝ)^s*error n^2) ≤ error n ∧ error n < 1 := by
  let L := log n
  change 10^16 ≤ L at hL
  change (s:ℝ) ≤ 11*L at hs
  change a ≤ exp (-10000*L^2) at ha
  have hl : 0 < L := by linarith only [hL]
  have h₂ : L ≤ L^2 := by nlinarith only [hL]
  have hb : (n:ℝ) = exp L := (exp_log hn).symm
  have hc : (n:ℝ)^s ≤ exp (11*L^2) := by
    rw [hb,← exp_nat_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hs hl.le]
  have h4 : 4*(n:ℝ) ≤ exp (2*L) := by
    rw [two_mul,exp_add,hb]
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp L,hL]) (exp_pos _).le
  have hplus : (n:ℝ)+1 ≤ exp (2*L) := by linarith only [h4,hb,add_one_le_exp L,hL]
  change ((n:ℝ)+1)*(a*((n:ℝ)^s)^2) ≤ exp (-1000*L^2)*(exp (-1000*L^2)^2)^2 ∧
    4*n*((n:ℝ)^s*exp (-1000*L^2)^2) ≤ exp (-1000*L^2) ∧ exp (-1000*L^2) < 1
  refine ⟨?_,?_,exp_lt_one_iff.mpr (by nlinarith only [hl])⟩
  · have hh := mul_le_mul ha (pow_le_pow_left₀ (by positivity) hc 2) (by positivity) (exp_pos _).le
    refine le_trans (mul_le_mul hplus hh (by positivity) (exp_pos _).le) ?_
    simp only [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_ofNat]
    linarith only [h₂,hl]
  · refine (mul_le_mul h4 (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity) (exp_pos _).le).trans ?_
    simp only [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_ofNat]
    linarith only [h₂,hl]

end
end Hexagon.Anchor

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace Hexagon.Observe
open Finset Equiv Four.Dist Law LowDegree
noncomputable section
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R]
    {θ : ℝ} {ν : Prob V}

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma frob_pull (G H : Kernel V) (g : Perm V) : frob (pull G g) (pull H g) = frob G H := by
  let e : Test V ≃ Test V := Equiv.arrowCongr (Equiv.refl (Fin 3)) g
  refine Fintype.sum_equiv e _ _ fun _ => ?_
  refine Fintype.sum_equiv g _ _ fun _ => ?_
  exact Fintype.sum_equiv g _ _ fun _ => rfl

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma frob_triangle (G H K : Kernel V) : frob G K ≤ 2*frob G H + 2*frob H K := by
  unfold frob
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b _ => sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  linarith only [sq_nonneg (G x b z + K x b z - 2*H x b z)]

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma center_discrepancy (G H K : Kernel V) (g : Perm V) (hk : Centered K) :
    discrepancy (center G) K g ≤
      ((Fintype.card V:ℝ)^3)⁻¹ * (2*frob G (pull H g) + 2*frob H K) := by
  unfold discrepancy
  simp_rw [uniform_cube]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h (b : Test V) (x : V) : ∑ z, K (g x) (g ∘ b) (g z) = 0 :=
    (Equiv.sum_comp g (K (g x) (g ∘ b))).trans (hk _ _)
  refine (sum_le_sum fun b _ => sum_le_sum fun x _ =>
    center_contraction G x b _ (h b x)).trans ?_
  exact (frob_triangle G (pull H g) (pull K g)).trans_eq (by rw [frob_pull])

variable {r : ℕ} {a b : ℝ} {G K : (Fin r → V) → Kernel V} {H : Tuple V r → PairOp V}

set_option maxRecDepth 8192 in
theorem MatrixInput.mean_discrepancy (D : MatrixInput ν θ a b G K H)
    (hn : 0 < Fintype.card V) (hθ : 0 ≤ θ) :
    (∑ X : Tuple V r, prefixWeight X * ν.E
      (fun g => discrepancy (center (G X)) (K (g ∘ X)) g)) ≤
      (Fintype.card V:ℝ)^2*θ/10^25 := by
  let n := (Fintype.card V:ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  let d (g : Perm V) (X : Tuple V r) := frob (G X) (pull (G (g ∘ X)) g)
  let e (Y : Fin r → V) := frob (G Y) (K Y)
  have hx (g : Perm V) : (∑ X : Tuple V r, prefixWeight X * e (g ∘ X)) =
      ∑ X : Tuple V r, prefixWeight X * e X :=
    Fintype.sum_equiv (onTuple r g) _ _ (fun _ => rfl)
  have h (g : Perm V) :
      (∑ X : Tuple V r, prefixWeight X * discrepancy (center (G X)) (K (g ∘ X)) g) ≤
      (n^3)⁻¹ * (2*(∑ X, prefixWeight X * d g X) +
        2*(∑ X : Tuple V r, prefixWeight X * e X)) := by
    rw [← hx g]
    refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ => mul_le_mul_of_nonneg_left
      (center_discrepancy (G X) (G (g ∘ X)) (K (g ∘ X)) g (D.centered _))
      (by unfold prefixWeight; positivity : 0 ≤ prefixWeight X)).trans_eq ?_
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    unfold d e n
    ring
  rw [← avg_weights ν prefixWeight (fun (X : Tuple V r) g =>
    discrepancy (center (G X)) (K (g ∘ X)) g)]
  refine (e_mono ν h).trans ?_
  rw [ν.E_mul,avg_add,ν.E_mul,ν.E_const,avg_weights ν prefixWeight (fun X g => d g X)]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left D.moved (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left D.clip (by norm_num : (0:ℝ) ≤ 2)))
    (by positivity : 0 ≤ (n^3)⁻¹)).trans ?_
  change (n^3)⁻¹ * (2*(n^5*θ/10^27)+2*(n^5*θ/10^27)) ≤ n^2*θ/10^25
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (pow_nonneg hn'.le 5) hθ]

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {a b θ : ℝ}

set_option maxRecDepth 8192 in
lemma coefficient_numbers {n M E : ℝ} (hn : 100 ≤ n) (hθ : 0 ≤ θ)
    (h₁ : 4*M ≤ 5*(n^2*(a^2+b^2)+n*(2*a*b)) + 20*E)
    (h₂ : n^2*(a^2+b^2)+n*(2*a*b) ≤ 2*M + 2*E)
    (hl : 2/5*n^5*θ ≤ M) (hu : M ≤ 2*n^5*θ) (he : E ≤ n^5*θ/10^27) :
    n^3*θ/4 ≤ a^2+b^2 ∧ a^2+b^2 ≤ 8*n^3*θ := by
  have hn' : 0 < n := by linarith only [hn]
  have h := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ n*(a^2+b^2))
  have hp := mul_nonneg (pow_nonneg hn'.le 5) hθ
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
    linarith only [h,h₁,hl,he,hp,mul_nonneg hn'.le (sq_nonneg (a-b))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
  linarith only [h,h₂,hu,he,hp,mul_nonneg hn'.le (sq_nonneg (a+b))]

set_option maxRecDepth 8192 in
lemma average_bounds {J : Type} [Fintype J] (w f e : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) (A : ℝ)
    (h : ∀ j, 4*f j ≤ 5*A + 20*e j ∧ A ≤ 2*f j + 2*e j) :
    4*(∑ j, w j*f j) ≤ 5*A + 20*(∑ j, w j*e j) ∧
    A ≤ 2*(∑ j, w j*f j) + 2*(∑ j, w j*e j) := by
  have h₁ := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j).1 (hw j)
  have h₂ := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j).2 (hw j)
  have mul (b : ℝ) (v : J → ℝ) : (∑ j, w j*(b*v j)) = b*∑ j, w j*v j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [mul_add,sum_add_distrib] at h₁ h₂
  rw [mul 4 f,mul 20 e,← sum_mul,ht,one_mul] at h₁
  rw [mul 2 f,mul 2 e,← sum_mul,ht,one_mul] at h₂
  exact ⟨h₁,h₂⟩

set_option maxRecDepth 8192 in
theorem coefficient_bound (G : (Fin r → V) → Kernel V) (H : Tuple V r → PairOp V)
    (hn : 100 ≤ Fintype.card V) (hr : r ≤ Fintype.card V) (hθ : 0 ≤ θ)
    (hrep : ∀ X : Tuple V r, Represents (G X) (H X))
    (hl : 2/5*(Fintype.card V:ℝ)^5*θ ≤ ∑ X : Tuple V r, prefixWeight X * kernelMass (G X))
    (hu : (∑ X : Tuple V r, prefixWeight X * kernelMass (G X)) ≤ 2*(Fintype.card V:ℝ)^5*θ)
    (he : (∑ X, prefixWeight X * defect (H X) a b) ≤ (Fintype.card V:ℝ)^5*θ/10^27) :
    (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2 ∧ a^2+b^2 ≤ 8*(Fintype.card V:ℝ)^3*θ := by
  have hh := average_bounds prefixWeight (fun X : Tuple V r => kernelMass (G X))
    (fun X => defect (H X) a b) (fun _ => by unfold prefixWeight; positivity)
    (prefix_total hr) _ (fun X => mass_compare _ _ a b (hrep X))
  rw [model_mass] at hh
  exact coefficient_numbers (by exact_mod_cast hn) hθ hh.1 hh.2 hl hu he

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv Four Law Real
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R]
    {θ t : ℝ} {ξ ν : Prob V}

set_option maxRecDepth 8192 in
theorem kernel_atom (S : Scheme V) (w : J → ℝ) (X : J → R → V)
    (c : J → Kernel V) (K : (R → V) → Kernel V)
    (hn : 100 ≤ Fintype.card V) (hl : 1 ≤ log (Fintype.card V))
    (hξ : Five.Strong ξ 6) (hν : Five.Separated ν)
    (hw : ∀ j, 0 ≤ w j) (htot : ∑ j, w j = 1)
    (ht : 1 ≤ t) (hθ : 0 ≤ θ) (hz : 1/10^12 ≤ t*θ)
    (hlen : (Fintype.card S.K:ℝ) + Fintype.card R ≤ 10^30*log (Fintype.card V))
    (hc : ∀ j, Centered (c j))
    (hb : ∀ j x b z, |c j x b z| ≤ 2)
    (hsq : ∀ j x b, ∑ z, c j x b z ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ)
    (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ)
    (hsize : (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ 2*t)
    (hmove : S.transport ξ + S.transport ν ≤ t/10^25)
    (hmat : (∑ j, w j * ν.E (fun g => discrepancy (c j) (K (g ∘ X j)) g)) ≤
      (Fintype.card V:ℝ)^2*θ/10^25)
    (hspread : ∃ H : Finset ((J × S.I) × Perm V),
      9/10 ≤ ∑ p ∈ H, pairWeight S w p.1 * ξ.w p.2 ∧
      ∀ p ∈ H, ((S.U p.1.2).card:ℝ) ≤ 2*t ∧
        Spread (t*θ) (signal (S.U p.1.2) (c p.1.1) p.2)) :
    ∃ g, exp (-(10:ℝ)^66*(log (Fintype.card V))^2) ≤ ν.w g := by
  have D : Input ξ ν t θ (pairWeight S w)
      (fun p => S.U p.2) (fun p => c p.1)
      (fun p => pack S (X p.1) p.2) (predict S K) := by
    refine ⟨by omega,hl,hξ,hν,fun p => mul_nonneg (hw p.1) (S.nn p.2),
      pair_total S w htot,ht,hz,?_,fun p => hc p.1,fun p => hb p.1,
      fun p => hsq p.1,hspread,?_⟩
    · simpa only [Slots,Fintype.card_sum,Nat.cast_add] using hlen
    · exact price_total S w X c K hn hξ (zero_le_one.trans ht) hθ hw htot
        hc hk hK hsize hmove hmat
  exact D.atom

end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv Law LowDegree Four Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    {t θ a b : ℝ} {ξ ν : Prob V}
    {G K : (Fin r → V) → Kernel V} {H : Tuple V r → PairOp V}

set_option maxRecDepth 8192 in
theorem spread_rows {G : Kernel V} {H : PairOp V} {U : Finset V} {g : Perm V}
    (hn : 0 < Fintype.card V) (ht : 1 ≤ t) (hθ : 0 < θ)
    (hl : t/2 ≤ (U.card:ℝ)) (hu : (U.card:ℝ) ≤ t)
    (ht' : t ≤ (Fintype.card V:ℝ)/10^9)
    (hG : Represents G H) (hab : (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2)
    (he : ∑ x, row H a b (vec U g) x ≤ (Fintype.card V:ℝ)^4*θ*t/10^6) :
    Spread (t*θ) (signal U (center G) g) := by
  let n := (Fintype.card V:ℝ)
  let B := univ.filter fun x => n^3*(t*θ)/1000 < row H a b (vec U g) x
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hb : 100*B.card ≤ Fintype.card V := by
    have hs : B.card*(n^3*(t*θ)/1000) ≤ n^4*θ*t/10^6 := by
      rw [← nsmul_eq_mul,← sum_const]
      refine le_trans ?_ he
      exact (sum_le_sum fun x hx => (mem_filter.mp hx).2.le).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => row_nn _ _ _ _ _)
    have h : 100*(B.card:ℝ) ≤ n := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < n^3*(t*θ))
      linarith only [hs,mul_nonneg (Nat.cast_nonneg B.card)
        (by positivity : 0 ≤ n^3*(t*θ))]
    unfold n at h
    exact_mod_cast h
  have hu' : 100*U.card ≤ Fintype.card V := by
    exact_mod_cast (show 100*(U.card:ℝ) ≤ Fintype.card V by
      linarith only [hu,ht',Nat.cast_nonneg (α:=ℝ) (Fintype.card V)])
  let D := (B ∪ U.map g.toEmbedding)ᶜ
  have hd {x : V} (hx : x ∈ D) : x ∉ U.map g.toEmbedding ∧
      row H a b (vec U g) x ≤ n^3*(t*θ)/1000 := by
    have h := mem_compl.mp hx
    exact ⟨fun h' => h (mem_union_right _ h'),le_of_not_gt fun h' =>
      h (mem_union_left _ (mem_filter.mpr ⟨mem_univ x,h'⟩))⟩
  refine ⟨D,?_,?_⟩
  · have h := card_union_le B (U.map g.toEmbedding)
    rw [card_map] at h
    unfold D
    rw [card_compl]
    omega
  exact fun _ hx _ hy hxy => separated_rows hn ht hθ.le hl hu ht' hG hab hxy
    (hd hx).1 (hd hy).1 (hd hx).2 (hd hy).2

set_option maxRecDepth 8192 in
def rowCost (S : Scheme V) (H : Tuple V r → PairOp V) (a b : ℝ) (p : Trial S r) :=
  ∑ x, row (H p.1.1) a b (vec (S.U p.1.2) p.2) x

set_option maxRecDepth 8192 in
theorem MatrixInput.mean_cost (D : MatrixInput ν θ a b G K H)
    (S : Scheme V) (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (ht : 1 ≤ t) (hθ : 0 < θ) (hu : ∀ i, ((S.U i).card:ℝ) ≤ t) :
    (∑ p, weight S ξ p * rowCost S H a b p) ≤ (Fintype.card V:ℝ)^4*θ*t/10^20 := by
  let n := (Fintype.card V:ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr (by omega)
  have h (X : Tuple V r) : (∑ i, S.w i * ξ.E (fun h => rowCost S H a b ((X,i),h))) ≤
      2*t/n*defect (H X) a b := by
    have h₀ : 0 ≤ defect (H X) a b := by
      unfold defect
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have h₁ (i : S.I) := (row_mean hn hξ (S.U i) (H X) a b).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hu i) (by norm_num : (0:ℝ) ≤ 2)) hn'.le) h₀)
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (S.nn i)).trans_eq
      (by rw [← sum_mul,S.total,one_mul])
  rw [by_prefix]
  refine (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X)
    (by unfold prefixWeight; positivity : 0 ≤ prefixWeight X)).trans ?_
  have he : (∑ X, prefixWeight X * (2*t/n*defect (H X) a b)) =
      2*t/n * ∑ X, prefixWeight X * defect (H X) a b := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left D.approximation (by positivity : 0 ≤ 2*t/n)).trans ?_
  change 2*t/n*(n^5*θ/10^27) ≤ n^4*θ*t/10^20
  rw [div_mul_eq_mul_div,div_le_iff₀ hn']
  linarith only [mul_nonneg (mul_nonneg (pow_nonneg hn'.le 5) hθ.le) (zero_le_one.trans ht)]

set_option maxRecDepth 8192 in
theorem MatrixInput.spread (D : MatrixInput ν θ a b G K H)
    (S : Scheme V) (hn : 100 ≤ Fintype.card V) (hr : r ≤ Fintype.card V)
    (hξ : Five.Strong ξ 6) (ht : 1 ≤ t) (hθ : 0 < θ)
    (ht' : t ≤ (Fintype.card V:ℝ)/10^9)
    (hu : ∀ i, ((S.U i).card:ℝ) ≤ t)
    (hmean : t - (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ t/10^6) :
    ∃ A : Finset (Trial S r), 9/10 ≤ ∑ p ∈ A, weight S ξ p ∧
      ∀ p ∈ A, ((S.U p.1.2).card:ℝ) ≤ 2*t ∧
        Spread (t*θ) (signal (S.U p.1.2) (center (G p.1.1)) p.2) := by
  have hn' : 0 < Fintype.card V := by omega
  have he := D.mean_cost S hn hξ ht hθ hu
  obtain ⟨A,hA,ha⟩ := accepted (weight S ξ) (fun p => ((S.U p.1.2).card:ℝ))
    (rowCost S H a b) (show 0 < (Fintype.card V:ℝ)^4*θ by positivity)
    (zero_lt_one.trans_le ht) (weight_nn S ξ) (weight_total S ξ hr)
    (fun p => hu p.1.2) (fun _ => sum_nonneg fun _ _ => row_nn _ _ _ _ _)
    (by rw [weight_size S ξ hr]; exact hmean) he
  refine ⟨A,hA,?_⟩
  intro p hp
  obtain ⟨hsize,hcost⟩ := ha p hp
  exact ⟨(hu p.1.2).trans (by linarith only [ht]),spread_rows hn' ht hθ hsize
    (hu p.1.2) ht' (D.represents _) D.lower hcost⟩

end
end Hexagon.Observe

end

section

namespace HexOrder
open Hexagon Finset WordBall Seventeen Equiv Real

set_option maxRecDepth 8192 in
def CycleInput (C : ℝ) (E e n₀ : ℕ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] (S : Finset (Perm X)),
    let n := Fintype.card X
    n₀ ≤ n → Ready S → C+1 ≤ log n → ∀ R : ℕ, 1 ≤ R →
      ∀ h ∈ ball S R, n^(E+100) < orderOf h →
        (∀ r : ℕ, n ≤ r^e → orderOf h ≤ n^(6*r)) → ¬ Small S (R*n^E) →
        ∃ Q : ℕ, 0 < Q ∧ Q ≤ n^E ∧ Averaged S (h^Q) ⌈C*log n⌉₊ e (R*n^E)

set_option maxRecDepth 8192 in
theorem large_order_of_cycles {C : ℝ} {E e n₀ : ℕ}
    (hc : 0 < C) (pick : CycleInput C E e n₀) :
    LargeOrder C (exponent C (E+3) (e*4)) (max n₀ ⌈exp (C+1)⌉₊) := by
  intro X _ _ S n h₀ h R hr g hg ho
  have hn : 9 ≤ n := le_trans (by decide : 9 ≤ 10^16) h.degree
  have hn' : 0 < n := by omega
  have hl : 1 ≤ log n := le_trans (by norm_num : (1:ℝ) ≤ 100000000) h.large
  have ht : C+1 ≤ log n := (le_log_iff_exp_le (by positivity)).mpr
    (Nat.ceil_le.mp (le_trans (le_max_right _ _) h₀))
  have ha : R*n^(E+100) ≤ R*n^(exponent C (E+3) (e*4)) :=
    Nat.mul_le_mul_left R (Nat.pow_le_pow_right hn' (by unfold exponent; omega))
  by_cases hu : orderOf g ≤ n^(E+100)
  · obtain ⟨m,hm,hm',hm''⟩ := small_support_power g 2 (by change 9 ≤ Fintype.card X at hn; omega) ho
    exact Or.inl ⟨g^m,ball_mono ((Nat.mul_le_mul_left R (hm.trans hu)).trans ha)
      (word_power hg m),hm',by omega⟩
  by_cases hv : Small S (R*n^E)
  · obtain ⟨a,ha',ha₀,hc⟩ := hv
    exact Or.inl ⟨a,ball_mono ((Nat.mul_le_mul_left R
      (Nat.pow_le_pow_right hn' (by omega : E ≤ E+100))).trans ha) ha',ha₀,hc⟩
  by_cases hx : ∀ r : ℕ, n ≤ r^e → orderOf g ≤ n^(6*r)
  swap
  · push Not at hx
    obtain ⟨r,hr₀,hr₁⟩ := hx
    exact Or.inr ((extreme_order h.symm h.nine h.large hc ht hr hg hr₀ hr₁).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn' (by unfold exponent; omega))))
  obtain ⟨Q,hq,hq',hp⟩ :=
    pick S (le_trans (le_max_left _ _) h₀) h ht R hr g hg (lt_of_not_ge hu) hx hv
  have hm : g^Q ∈ ball S (R*n^E*n^3) :=
    ball_mono (le_trans (Nat.mul_le_mul_left _ hq')
      (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ hn'))) (word_power hg Q)
  have hk : 1 ≤ ⌈C*log n⌉₊ := Nat.ceil_pos.mpr (mul_pos hc (zero_lt_one.trans_le hl))
  have hu' : n^100 < orderOf (g^Q) := order_after_power hq hq' (lt_of_not_ge hu)
  have hw : 1 ≤ R*n^E*n^3 := Nat.mul_pos (Nat.mul_pos hr (pow_pos hn' _)) (pow_pos hn' _)
  have hk' : 2*⌈C*log n⌉₊ ≤ n :=
    (Nat.mul_le_mul_left 2 (show ⌈C*log n⌉₊ ≤ ⌈C*log n⌉₊^2 by nlinarith)).trans
      (tuple_room h.large hc ht)
  refine Or.inr ((routes h.symm h.nine hn hw hk hm hu'
    (hp.prepared (show 2 ≤ n by omega) hk')).mono ?_)
  change R*n^E*n^3*n^100*(4+2*(e*4))^⌈C*log n⌉₊ ≤ R*n^(exponent C (E+3) (e*4))
  rw [exponent,pow_add,pow_add,pow_add,← Nat.mul_assoc R,← Nat.mul_assoc R,← Nat.mul_assoc R]
  exact Nat.mul_le_mul_left _ (polynomial hl hc (e*4))

end HexOrder

end

section

namespace HexOrder
open Finset Equiv WordBall
variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
    {W K k : ℕ} {T : ℝ} {a : Perm X}

set_option maxRecDepth 8192 in
lemma centered (Y V : Finset X) (hp : 0 < (Y.card:ℝ))
    (h : ((Y ∩ V).card:ℝ)/Y.card ≤ 1) :
    let p := ((Y ∩ V).card:ℝ)/Y.card
    let f := fun z => mark V z - p
    (∑ z ∈ Y, f z) = 0 ∧ energy Y f ≤ Fintype.card X := by
  intro p f
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hp₁ : p ≤ 1 := h
  constructor
  · unfold f
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    unfold p
    rw [mul_div_cancel₀ _ hp.ne']
    simp only [mark,← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one,sub_self]
  · calc
      _ ≤ ∑ _z ∈ Y, (1:ℝ) := by
        refine sum_le_sum fun z _ => ?_
        unfold f mark
        split
        · nlinarith only [hp₀,hp₁]
        · nlinarith only [hp₀,hp₁]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_one]
        exact Nat.cast_le.mpr (card_le_univ _)

set_option maxRecDepth 8192 in
theorem Frame.averaged (H : Frame a K k T) (s : Hexagon.Ready S) (ha : ShortTurns S W a)
    (hl : 210^2080 ≤ Fintype.card X) : Averaged S a K 2080 W := by
  intro m hm hsmall
  obtain ⟨x,hx⟩ : ∃ x, (a^m) x ≠ x := by
    by_contra! he
    exact hm (Equiv.ext he)
  let y := (a^m) x
  let V := (a^m).support
  let Y := rest x y
  let p := ((Y ∩ V).card:ℝ)/Y.card
  let f := fun z => mark V z - p
  have hn := H.degree
  have hy := rest_card hx.symm
  have hp : 0 < (Y.card:ℝ) := Nat.cast_pos.mpr (by unfold Y y; omega)
  have hp' : p ≤ 1/50 := by
    refine (div_le_iff₀ hp).mpr ?_
    have hcap : (Y ∩ V).card ≤ (a^m).support.card := card_le_card inter_subset_right
    have hnat : (Y ∩ V).card*50 ≤ 1*Y.card := by
      rw [show Y.card = Fintype.card X - 2 from hy]
      omega
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    exact_mod_cast hnat
  obtain ⟨hf,he⟩ := centered Y V hp (hp'.trans (by norm_num))
  have hsub : a.supportᶜ ⊆ rest x y := by
    intro z hz
    have hz' := pow_at (Perm.notMem_support.mp (mem_compl.mp hz)) m
    rw [in_rest]
    exact ⟨fun e => hx (e ▸ hz'),fun e => hx ((a^m).injective (show (a^m) y = y from e ▸ hz'))⟩
  obtain ⟨C,hc,hK,F,hF,hb⟩ := H.run s ha hx.symm V p a.supportᶜ f hsub (Subset.refl _)
    hf (first_law _ _ _ _ _ _ _) (Or.inl ⟨rfl,he⟩)
  obtain ⟨b,hb',hcost⟩ := round_energy (by omega) hl (energy_nn _ _) hb
  obtain ⟨I,i,w,q,hw,ht,hq,heq⟩ := hF
  refine ⟨x,C,letters S W x y C,b,p,I,i,w,q,hx,hK,
    fun z hz => Perm.notMem_support.mp (mem_compl.mp (hc hz)),letters_inv s.symm,
    fun _ h => mem_filter.mp h,hw,ht,hq,hp',?_,hcost⟩
  change energy Y (fun z => load w q V z - p) ≤ (b:ℝ)/32
  rw [← funext heq]
  exact hb'

end HexOrder

end

end BabaiDiameter
