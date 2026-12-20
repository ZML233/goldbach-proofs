import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Labels
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Counting

/- The normalization for repeated occurrences is taken only after all cells
   are added. Tuples at a shared boundary go to the right half-interval. -/
noncomputable section
namespace L2c07
open Finset Filter
namespace Ordered
abbrev Window := ℝ × ℝ
abbrev Box := List Window

def sectionAt (N m : ℕ) (w : Window) := interval N m w.1 w.2
def T (l : Box) (N m : ℕ) : ℝ := ((tuples (l.map (sectionAt N m))).card:ℝ)
def Q (N : ℕ) (l : Box) : ℝ := weigh N (T l)

theorem Q_nn {N : ℕ} (h : 0 < H N) (l : Box) : 0 ≤ Q N l := by
  simp only [Q,weigh,← sum_filter,T]
  positivity

theorem section_split (N m : ℕ) (hN : 2 ≤ N) (a b c : ℝ) (hab : a < b) (hbc : b < c) :
    sectionAt N m (a,c) = sectionAt N m (a,b) ∪ sectionAt N m (b,c) ∧
    Disjoint (sectionAt N m (a,b)) (sectionAt N m (b,c)) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hn hab.le
  have h₂ := Real.rpow_le_rpow_of_exponent_le hn hbc.le
  constructor
  · ext q
    simp only [sectionAt,interval,mem_union,mem_filter]
    rcases lt_or_ge (q:ℝ) ((N:ℝ)^b) with h|h <;> grind
  · exact disjoint_left.mpr fun _ h h' => (mem_filter.mp h).2.2.not_ge (mem_filter.mp h').2.1

theorem split (N : ℕ) (hn : 2 ≤ N) (pre post : Box) (a b c : ℝ)
    (_ha : 0.07 ≤ a) (hab : a < b) (hbc : b < c) (_hc : c ≤ 0.3328) :
    Q N (pre ++ [(a,c)] ++ post) =
      Q N (pre ++ [(a,b)] ++ post) + Q N (pre ++ [(b,c)] ++ post) := by
  simp only [Q,weigh,← sum_filter,← add_div,← sum_add_distrib]
  refine congrArg (· / H N) (sum_congr rfl fun p _ => ?_)
  obtain ⟨he,hd⟩ := section_split N (N-p) hn a b c hab hbc
  obtain ⟨ht,hdis⟩ := tuples_split (pre.map (sectionAt N (N-p))) (post.map (sectionAt N (N-p))) _ _ hd
  simp only [T,List.map_append,List.map_cons,List.map_nil,he,ht,card_union_of_disjoint hdis,
    Nat.cast_add]

def bandA : Window := (0.07,0.108)
def bandB : Window := (0.108,0.193)
def bandC : Window := (0.193,0.239)
def bandD : Window := (0.239,0.3328)

def signedRows (q : Box → ℝ) : ℝ :=
  (-39*q [bandA] - 30*q [bandB] - 24*q [bandC] - 18*q [bandD] +
   15*q [bandA,bandA] + 21*q [bandA,bandB] + 15*q [bandA,bandC] +
    9*q [bandA,bandD] + 6*q [bandB,bandB] + 6*q [bandB,bandC] -
    7/2*q [bandA,bandA,bandA] - 6*q [bandA,bandA,bandB] -
    4*q [bandA,bandA,bandC] - 3*q [bandA,bandB,bandB]) / 48


private def part : Fin 4 → Window := ![bandA,bandB,bandC,bandD]
private def F (N m : ℕ) (i : Fin 4) := sectionAt N m (part i)

private theorem pairwise_F {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    Pairwise fun i j => Disjoint (F N m i) (F N m j) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hd {i j : Fin 4} (h : (part i).2 ≤ (part j).1) :
      Disjoint (F N m i) (F N m j) := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    exact (mem_filter.mp hp).2.2.not_ge
      ((Real.rpow_le_rpow_of_exponent_le hn h).trans (mem_filter.mp hp').2.1)
  have ord (i j : Fin 4) (h : i < j) : (part i).2 ≤ (part j).1 := by
    fin_cases i <;> fin_cases j <;> norm_num at h <;> norm_num [part,bandA,bandB,bandC,bandD]
  intro i j h
  exact (lt_or_gt_of_ne h).elim (fun h => hd (ord i j h)) (fun h => (hd (ord j i h)).symm)

private theorem two (a : ℕ) : a * (a-1) = 2 * a.choose 2 := by
  change _ = Nat.factorial 2 * a.choose 2
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial,mul_comm]

private theorem three (a : ℕ) : a * (a-1) * (a-2) = 6 * a.choose 3 := by
  change _ = Nat.factorial 3 * a.choose 3
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial,mul_comm,mul_left_comm,mul_assoc]

set_option maxHeartbeats 1300000 in
theorem row_eq {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    signedRows (fun l => T l N m) = score N m / 48 - 1 := by
  have h := pairwise_F hN m
  have hA : F N m 0 = A N m := by norm_num [A,F,sectionAt,part,bandA]
  have hB : F N m 1 = B N m := by norm_num [B,F,sectionAt,part,bandB]
  have hC : F N m 2 = C N m := by norm_num [C,F,sectionAt,part,bandC]
  have hD : F N m 3 = D N m := by norm_num [D,F,sectionAt,part,bandD]
  have hT (l : List (Fin 4)) : T (l.map part) N m = ((tuples (l.map (F N m))).card:ℝ) := by
    rw [T,List.map_map]
    rfl
  have h₀ : (tuples []).card = 1 := by simp [tuples]
  have tA : T [bandA] N m = (((A N m).card : ℕ) : ℝ) := by
    rw [show [bandA] = ([0] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    <;> rfl
  have tB : T [bandB] N m = (((B N m).card : ℕ) : ℝ) := by
    rw [show [bandB] = ([1] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    <;> rfl
  have tC : T [bandC] N m = (((C N m).card : ℕ) : ℝ) := by
    rw [show [bandC] = ([2] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    <;> rfl
  have tD : T [bandD] N m = (((D N m).card : ℕ) : ℝ) := by
    rw [show [bandD] = ([3] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    <;> rfl
  have tAA : T [bandA,bandA] N m = (((2 * (A N m).card.choose 2) : ℕ) : ℝ) := by
    rw [show [bandA,bandA] = ([0,0] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    rw [←two]
    <;> rfl
  have tAB : T [bandA,bandB] N m = (((B N m).card * (A N m).card : ℕ) : ℝ) := by
    rw [show [bandA,bandB] = ([0,1] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    <;> rfl
  have tAC : T [bandA,bandC] N m = (((C N m).card * (A N m).card : ℕ) : ℝ) := by
    rw [show [bandA,bandC] = ([0,2] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    <;> rfl
  have tAD : T [bandA,bandD] N m = (((D N m).card * (A N m).card : ℕ) : ℝ) := by
    rw [show [bandA,bandD] = ([0,3] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    <;> rfl
  have tBB : T [bandB,bandB] N m = (((2 * (B N m).card.choose 2) : ℕ) : ℝ) := by
    rw [show [bandB,bandB] = ([1,1] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    rw [←two]
    <;> rfl
  have tBC : T [bandB,bandC] N m = (((C N m).card * (B N m).card : ℕ) : ℝ) := by
    rw [show [bandB,bandC] = ([1,2] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    <;> rfl
  have tAAA : T [bandA,bandA,bandA] N m = (((6 * (A N m).card.choose 3) : ℕ) : ℝ) := by
    rw [show [bandA,bandA,bandA] = ([0,0,0] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    rw [←three]
    <;> rfl
  have tAAB : T [bandA,bandA,bandB] N m = (((B N m).card * (2 * (A N m).card.choose 2) : ℕ) : ℝ) := by
    rw [show [bandA,bandA,bandB] = ([0,0,1] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    rw [←two, ←mul_assoc]
    <;> rfl
  have tAAC : T [bandA,bandA,bandC] N m = (((C N m).card * (2 * (A N m).card.choose 2) : ℕ) : ℝ) := by
    rw [show [bandA,bandA,bandC] = ([0,0,2] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    rw [←two, ←mul_assoc]
    <;> rfl
  have tABB : T [bandA,bandB,bandB] N m = (((2 * (B N m).card.choose 2) * (A N m).card : ℕ) : ℝ) := by
    rw [show [bandA,bandB,bandB] = ([0,1,1] : List (Fin 4)).map part by rfl,hT]
    simp only [tuples_card h,List.map_nil,h₀,one_mul,hA,hB,hC,hD]
    rw [←two]
    <;> rfl
  simp only [signedRows,tA,tB,tC,tD,tAA,tAB,tAC,tAD,tBB,tBC,tAAA,tAAB,tAAC,tABB,score,poly,
    Pack.gain,Pack.loss,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul]
  ring

set_option maxHeartbeats 1200000 in
theorem signed_eq (N : ℕ) (hN : 2 ≤ N) :
    signedRows (Q N) + weigh N (fun _ _ => 1) =
      (∑ p ∈ inputs N, score N (N-p)) / H N / 48 := by
  have h : signedRows (Q N) =
      (∑ p ∈ inputs N, signedRows (fun l => T l N (N-p))) / H N := by
    simp only [signedRows,Q,weigh,← sum_filter,inputs,div_eq_mul_inv,
      sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul]
    ring
  simp_rw [h,row_eq hN]
  simp only [weigh,← sum_filter,inputs,sum_sub_distrib,div_eq_mul_inv,← sum_mul]
  ring

theorem from_rows
    (hroot : ∀ᶠ N : ℕ in atTop, Even N → 16.04164 ≤ weigh N (fun _ _ => 1))
    (hrows : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      -11.4999 - ε ≤ signedRows (Q N)) : SignedLower := by
  filter_upwards [hroot,hrows 0.00002 (by norm_num),eventually_ge_atTop 2] with N hr hs hn he
  linarith only [hr he,hs he,signed_eq N hn]

end Ordered
end L2c07
end
