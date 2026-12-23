import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private theorem scalar_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y = 0 → x = 0) : x-y ≤ x*Real.log (x/y) := by
  by_cases hx0 : x = 0
  · simp [hx0, hy]
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm (fun hy0 => hx0 (h hy0)))
  have hlog := Real.log_le_sub_one_of_pos (div_pos hypos hxpos)
  have hh := mul_le_mul_of_nonneg_left hlog hx
  have heq : x*(y/x-1) = y-x := by field_simp [hx0] <;> ring
  rw [heq, Real.log_div hypos.ne' hxpos.ne'] at hh
  rw [Real.log_div hxpos.ne' hypos.ne']
  linarith

theorem Conjectures.Goldbach.JointMutual : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let W := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (m*(N-m)).Coprime 6)
    let A := fun S : Finset ℕ => ((S.filter Nat.Prime).card : ℝ)
    let B := fun S : Finset ℕ => ((S.filter (fun m => (N-m).Prime)).card : ℝ)
    let H := fun S : Finset ℕ => ((S.filter (fun m => m.Prime ∧ (N-m).Prime)).card : ℝ)
    let E := fun S : Finset ℕ => A S * B S / (S.card:ℝ)
    let L := fun S : Finset ℕ => if H S < E S then E S - H S + H S * Real.log (H S / E S) else 0
    let T := fun q r : ℕ => W.filter (fun m => m % q = r)
    let M := fun q : ℕ => ∑ r ∈ Finset.range q, E (T q r)
    let D := fun q : ℕ => ∑ r ∈ Finset.range q, L (T q r)
    ∀ S ⊆ W,
    let n := (S.card:ℝ)
    let K := fun a b : ℝ => a * Real.log (a/b)
    let h := H S
    let a := A S
    let b := B S
    L S ≤ K h (E S) + K (a-h) (a*(n-b)/n) + K (b-h) ((n-a)*b/n) + K (n-a-b+h) ((n-a)*(n-b)/n)) := by
  classical
  intro N _ _ W A B H E L T M D S hS n K h a b
  have ha0 : 0 ≤ a := by dsimp [a,A]; positivity
  have hb0 : 0 ≤ b := by dsimp [b,B]; positivity
  have hh0 : 0 ≤ h := by dsimp [h,H]; positivity
  have hn0 : 0 ≤ n := by dsimp [n]; positivity
  have haN : a ≤ n := by
    dsimp [a,A,n]
    exact_mod_cast (Finset.card_filter_le S Nat.Prime)
  have hbN : b ≤ n := by
    dsimp [b,B,n]
    exact_mod_cast (Finset.card_filter_le S (fun m => (N-m).Prime))
  have hhA : h ≤ a := by
    dsimp [h,H,a,A]
    exact_mod_cast Finset.card_le_card (show S.filter (fun m => m.Prime ∧ (N-m).Prime) ⊆ S.filter Nat.Prime from
      fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2.1⟩)
  have hhB : h ≤ b := by
    dsimp [h,H,b,B]
    exact_mod_cast Finset.card_le_card (show S.filter (fun m => m.Prime ∧ (N-m).Prime) ⊆ S.filter (fun m => (N-m).Prime) from
      fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2.2⟩)
  have hAB : a+b ≤ n+h := by
    have heq : S.filter (fun m => m.Prime ∧ (N-m).Prime) = S.filter Nat.Prime ∩ S.filter (fun m => (N-m).Prime) := by
      ext m; simp [and_assoc, and_left_comm, and_comm]
    have hc := Finset.card_union_add_card_inter (S.filter Nat.Prime) (S.filter (fun m => (N-m).Prime))
    have hle : ((S.filter Nat.Prime) ∪ S.filter (fun m => (N-m).Prime)).card ≤ S.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    dsimp [a,b,h,A,B,H,n]
    rw [heq]
    exact_mod_cast (show (S.filter Nat.Prime).card + (S.filter (fun m => (N-m).Prime)).card ≤ S.card + ((S.filter Nat.Prime) ∩ S.filter (fun m => (N-m).Prime)).card from by omega)
  by_cases hn : n = 0
  · have ha : a = 0 := by linarith
    have hb : b = 0 := by linarith
    have hh : h = 0 := by linarith
    have he : E S = 0 := by change a*b/n = 0; simp [ha,hb,hn]
    change (if h < E S then E S-h+h*Real.log (h/E S) else 0) ≤ _
    simp [K,ha,hb,hh,he,hn]
  have hnpos : 0 < n := lt_of_le_of_ne hn0 (Ne.symm hn)
  have he : E S = a*b/n := rfl
  have h0 := scalar_bound h (a*b/n) hh0 (by positivity) (by
    intro hz
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hn) with hza|hzb <;> linarith)
  have h1 := scalar_bound (a-h) (a*(n-b)/n) (by linarith)
    (div_nonneg (mul_nonneg ha0 (sub_nonneg.mpr hbN)) hn0) (by
    intro hz
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hn) with hza|hzb <;> linarith)
  have h2 := scalar_bound (b-h) ((n-a)*b/n) (by linarith)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr haN) hb0) hn0) (by
    intro hz
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hn) with hza|hzb <;> linarith)
  have h3 := scalar_bound (n-a-b+h) ((n-a)*(n-b)/n) (by linarith)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr haN) (sub_nonneg.mpr hbN)) hn0) (by
    intro hz
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hn) with hza|hzb <;> linarith)
  have hsum : a*b/n + a*(n-b)/n + (n-a)*b/n + (n-a)*(n-b)/n = n := by field_simp; ring
  change (if h < E S then E S-h+h*Real.log (h/E S) else 0) ≤ _
  rw [he]
  dsimp [K]
  split <;> linarith
