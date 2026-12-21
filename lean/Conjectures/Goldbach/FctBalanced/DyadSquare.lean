import Conjectures.Goldbach.FctBalanced.SquareRadius
import Conjectures.Goldbach.FctBalanced.DyadPole

/-
SPDX-License-Identifier: Apache-2.0
The contribution at two above the square. The difference of the two
radii gives an exact count of the more expensive directions.
-/
noncomputable section
namespace SquareProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
variable {p : Nat.Primes} {Y a e i : PadicAlgCl p.val} {x y n : ℝ}

lemma square_half (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) 0)
    (ha : VExact p.val a (1/2)) (hA : VExact p.val (A a) (3/2))
    (hB : VExact p.val (B a) (3/2)) (hx : 2 ≤ x) (hn : n=0) :
    Net p (mark i a e) (-(1/14)) := by
  obtain ⟨S,hS,hs⟩ := viaSquare u v h2 hx hn
  have he := at_half v.aux hA
  obtain ⟨hL,hC⟩ := radius h2 h3 ha hA he hS.val hs hx hn
  have hZ : VBound p.val (Z a) 4 := (hL.mul hC).mono (by norm_num)
  have hu := ha.bound.mono (show (0:ℝ) ≤ 1/2 by norm_num)
  have h₁ := fun j => de j hu he.bound h2 v.aux
  have h₂ := fun j => ds j ha he.bound (hZ.mono (show (2:ℝ) ≤ 4 by norm_num))
    (Z_error j hu hL hC (by norm_num)) hS hs (by norm_num)
  have hj := solve_a h2 ha hB he.bound v.aux hs hZ h₁ h₂ (m:=-3/2) (by norm_num)
  have ht := derivative_A h2 hj (by norm_num) hA (by norm_num)
  exact (half_score (p:=p) hi v.aux hp h2 (by norm_num) (by norm_num) ht).mono (by norm_num)

lemma square_unit (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (ha : VExact p.val a 0) (hA : VExact p.val (A a) 0)
    (hB : VExact p.val (B a) 0) (hx : 2 ≤ x) (hn : n=0) :
    Net p (mark i a e) (-(2/7)) := by
  obtain ⟨S,hS,hs⟩ := viaSquare u v h2 hx hn
  obtain ⟨hu,he,hZ⟩ := at_unit h2 ha hA v.aux hS.val hs hx hn
  have h₁ := fun j => de j ha.bound (he.mono (by norm_num)) h2 v.aux
  have h₂ := fun j => ds j ha (he.mono (by norm_num)) (hZ.mono (by norm_num : (-1:ℝ) ≤ 1/2))
    ((Z_error j ha.bound (L_proxy j ha.bound).val (C_proxy j ha.bound).val le_rfl).mono (by norm_num)) hS hs (by norm_num)
  have hj := solve_a h2 ha hB he v.aux hs hZ h₁ h₂ (m:=-3/2) (by norm_num)
  have hF := F_bound ha.bound he (hS.val.bound.mono (show 1/2 ≤ (x-n)/2 by linarith))
  have hj' := solve_e h2 ha hB he v.aux hs hu hF h₁ h₂
  have hU : JBound (a-1) (1/2) (-3/2) := by
    exact (hj.bound.sub (JExact.one.bound.mono le_rfl (by norm_num))).tighten hu
  have hV : JBound ((a-1)*e) 0 (-1) := (hU.mul hj').mono (by norm_num) (by norm_num)
  have hA' := (derivative_A h2 hj le_rfl hA (by norm_num)).bound.mono le_rfl
    (show -1 ≤ (-3:ℝ)/2+1 by norm_num)
  have ht : JBound (mark i a e) 0 (-1) := by
    simpa [mark] using (i_jet hi h2).bound.mul (hA'.sub hV)
  have hv := unit_mark (mark_ne hi v.aux) ((h2.mul (i_unit hi)).mul hA)
    (mark_relation hi v.aux) (by norm_num)
  exact ((joint_gain hp (Chart.direct (p:=p) ht) le_rfl
    (by norm_num) (by norm_num)).net hv).mono (by norm_num)

end SquareProfile.Dyad
end
