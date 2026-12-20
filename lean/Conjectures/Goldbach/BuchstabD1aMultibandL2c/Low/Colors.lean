import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Labels
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- A finite average over three colors removes repeated prime labels from
   the distribution estimates. Each analytic estimate is then used only
   for pairwise disjoint sets of primes, even on a diagonal box. -/
namespace L2c07.Paint
open Finset

abbrev Coloring (N : ℕ) := Fin (N+1) → Fin 3
def key (N p : ℕ) : Fin (N+1) := ⟨p % (N+1),Nat.mod_lt _ (by omega)⟩
def hue (i : ℕ) : Fin 3 := ⟨i % 3,Nat.mod_lt _ (by decide)⟩
variable {N : ℕ}

def tint (c : Coloring N) : ℕ → List (Finset ℕ) → List (Finset ℕ)
  | _, [] => []
  | i, s::L => s.filter (fun p => c (key N p) = hue i) :: tint c (i+1) L

theorem refines (c : Coloring N) (i : ℕ) (L : List (Finset ℕ)) :
    List.Forall₂ (· ⊆ ·) (tint c i L) L := by
  induction L generalizing i with
  | nil => exact .nil
  | cons s L ih => exact .cons (filter_subset _ _) (ih _)

private theorem tint_mem (c : Coloring N) (i : ℕ) {L : List (Finset ℕ)}
    {s : Finset ℕ} (hs : s ∈ tint c i L) {p : ℕ} (hp : p ∈ s) :
    ∃ j, i ≤ j ∧ j < i + L.length ∧ c (key N p) = hue j := by
  induction L generalizing i with
  | nil => simp [tint] at hs
  | cons a L ih =>
    rcases List.mem_cons.mp hs with h|h
    · subst s
      exact ⟨i,le_rfl,by simp,(mem_filter.mp hp).2⟩
    obtain ⟨j,h₁,h₂,h₃⟩ := ih _ h
    exact ⟨j,by omega,by simp; omega,h₃⟩

theorem separated (c : Coloring N) {i : ℕ} {L : List (Finset ℕ)}
    (hl : i + L.length ≤ 3) : (tint c i L).Pairwise Disjoint := by
  induction L generalizing i with
  | nil => simp [tint]
  | cons s L ih =>
    simp only [List.length_cons] at hl
    refine List.pairwise_cons.mpr ⟨?_,ih (by omega)⟩
    intro a ha
    apply disjoint_left.mpr
    intro p hp hpa
    obtain ⟨j,hj,hj',he⟩ := tint_mem c _ ha hpa
    have heq : i % 3 = j % 3 := congrArg Fin.val ((mem_filter.mp hp).2.symm.trans he)
    omega

def hasColors (c : Coloring N) (i : ℕ) (v : List ℕ) : Prop :=
  ∀ p ∈ v, c (key N p) = hue (i + v.idxOf p)

private theorem color_cons (c : Coloring N) (i p : ℕ) (v : List ℕ) (hp : p ∉ v) :
    hasColors c i (p::v) ↔ c (key N p) = hue i ∧ hasColors c (i+1) v := by
  have he (q : ℕ) (hq : q ∈ v) : i + (p::v).idxOf q = i+1 + v.idxOf q := by
    have hne : q ≠ p := fun h => hp (h ▸ hq)
    simp [Ne.symm hne]
    omega
  constructor
  · intro h
    refine ⟨by simpa using h p (by simp),fun q hq => ?_⟩
    rw [← he q hq]
    exact h q (by simp [hq])
  · rintro ⟨h₁,h₂⟩ q hq
    rcases List.mem_cons.mp hq with rfl|hs
    · simpa using h₁
    rw [he q hs]
    exact h₂ q hs

theorem mem_tint (c : Coloring N) (i : ℕ) (v : List ℕ) (L : List (Finset ℕ)) :
    v ∈ tuples (tint c i L) ↔ v ∈ tuples L ∧ hasColors c i v := by
  induction L generalizing i v with
  | nil =>
    cases v <;> simp [tuples,tint,hasColors]
  | cons s L ih =>
    cases v with
    | nil => simp [tuples,tint]
    | cons p v =>
      by_cases hp : p ∈ v
      · simp [tint,tuples_cons,hp]
      simp only [tint,tuples_cons,mem_filter,ih,color_cons c i p v hp]
      tauto

private theorem key_val {p : ℕ} (hp : p ≤ N) : (key N p).val = p :=
  Nat.mod_eq_of_lt (by omega : p < N+1)

open scoped Classical in
theorem num_colors (i : ℕ) (v : List ℕ) (h : v.Nodup) (hv : ∀ p ∈ v, p ≤ N) :
    (univ.filter (fun c : Coloring N => hasColors c i v)).card = 3^(N+1-v.length) := by
  let allowed (q : Fin (N+1)) : Finset (Fin 3) :=
    if q.val ∈ v then {hue (i+v.idxOf q.val)} else univ
  have he : univ.filter (fun c : Coloring N => hasColors c i v) = Fintype.piFinset allowed := by
    ext c
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro hc q
      dsimp only [allowed]
      split
      next hq =>
        have hkey : key N q.val = q := Fin.ext (key_val (by omega))
        rw [mem_singleton]
        simpa only [hkey] using hc _ hq
      exact mem_univ _
    · intro hc p hp
      have a := hc (key N p)
      simpa only [allowed,key_val (hv p hp),ite_eq_left hp,mem_singleton] using a
  have hcard : (univ.filter (fun q : Fin (N+1) => q.val ∈ v)).card = v.length := by
    rw [← List.toFinset_card_of_nodup h]
    apply card_bij (fun q _ => q.val)
    · exact fun q hq => List.mem_toFinset.mpr (mem_filter.mp hq).2
    · exact fun _ _ _ _ e => Fin.ext e
    · intro p hp
      have h' := List.mem_toFinset.mp hp
      exact ⟨⟨p,by have := hv p h';omega⟩,mem_filter.mpr ⟨mem_univ _,h'⟩,rfl⟩
  have ha (q : Fin (N+1)) : (allowed q).card = if q.val ∈ v then 1 else 3 := by
    unfold allowed
    split <;> simp
  rw [he,Fintype.card_piFinset]
  simp_rw [ha]
  rw [Finset.prod_ite]
  have hx : (univ.filter (fun q : Fin (N+1) => q.val ∉ v)).card = N+1-v.length := by
    have hsum := card_filter_add_card_filter_not (s:=univ) (fun q : Fin (N+1) => q.val ∈ v)
    rw [hcard,card_univ,Fintype.card_fin] at hsum
    omega
  simp [prod_const,hx]

theorem bounded {L : List (Finset ℕ)} (hL : ∀ s ∈ L, ∀ p ∈ s, p ≤ N)
    {v : List ℕ} (hv : v ∈ tuples L) : ∀ p ∈ v, p ≤ N := by
  have h := (tuples_iff.mp hv).2
  clear hv
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro p ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hL _ List.mem_cons_self _ hp
    exact ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)) p ha

theorem avg {L : List (Finset ℕ)} (hL : ∀ s ∈ L, ∀ p ∈ s, p ≤ N)
    (f : List ℕ → ℝ) :
    (∑ c : Coloring N, ∑ v ∈ tuples (tint c 0 L), f v) =
      (3:ℝ)^(N+1-L.length) * ∑ v ∈ tuples L, f v := by
  classical
  have h (c : Coloring N) : tuples (tint c 0 L) = (tuples L).filter (hasColors c 0) := by
    ext v
    exact (mem_tint c 0 v L).trans mem_filter.symm
  simp_rw [h,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hd,hf⟩ := tuples_iff.mp hv
  rw [← sum_filter,sum_const,nsmul_eq_mul,num_colors _ _ hd (bounded hL hv),
    hf.length_eq,Nat.cast_pow,Nat.cast_ofNat]

theorem of_disjoint {L : List (Finset ℕ)} (hL : ∀ s ∈ L, ∀ p ∈ s, p ≤ N)
    (hN : 2 ≤ N) (hl : L.length ≤ 3) {e : ℝ} (he : 0 ≤ e)
    (f : List ℕ → ℝ)
    (h : ∀ U : List (Finset ℕ), List.Forall₂ (· ⊆ ·) U L → U.Pairwise Disjoint →
      |∑ v ∈ tuples U, f v| ≤ e/27) :
    |∑ v ∈ tuples L, f v| ≤ e := by
  have ha : |∑ c : Coloring N, ∑ v ∈ tuples (tint c 0 L), f v| ≤
      (3:ℝ)^(N+1)*(e/27) := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _c : Coloring N, e/27 :=
        sum_le_sum fun c _ => h _ (refines c _ L) (separated c (by omega))
      _ = _ := by simp [sum_const, Coloring, Fintype.card_fun]
  have hp : 0 < (3:ℝ)^(N+1-L.length) := pow_pos (by norm_num) _
  have hx : (3:ℝ)^(N+1) = 3^(N+1-L.length)*3^L.length := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [avg hL,abs_mul,abs_of_pos hp,hx,mul_assoc] at ha
  refine ((mul_le_mul_iff_right₀ hp).mp ha).trans ?_
  have hb : (3:ℝ)^L.length ≤ 27 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hl).trans (by norm_num)
  exact (mul_le_mul_of_nonneg_right hb (div_nonneg he (by norm_num))).trans_eq (by ring)

end L2c07.Paint
