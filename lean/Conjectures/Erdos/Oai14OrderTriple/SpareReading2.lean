import Conjectures.Erdos.Oai14OrderTriple.SpareReading
import Conjectures.Erdos.Oai14OrderTriple.Trial3

/-
SPDX-License-Identifier: Apache-2.0
The unused length is the length of the ordinary extension minus the earned reading.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement OrderTriple.Atlas
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus OrderTriple.Polar Slips Bridge Matrix
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {u : J → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)}
  {B : Matrix J J (𝓞 K)} {d : A → ℝ} {x : W.Val (fun _ => Points P)}
variable {S : Type} [DecidableEq A] [Nonempty A] [NeZero q] [Nonempty J]
    (O : Office K S q I) (X : History K S A)
    (Q : A × J → Panel K q I) [NeZero m] [NeZero n] (z : ℝ)

omit [DecidableEq A] [NeZero q] [Nonempty J] [DecidableEq J] in
lemma length_extension :
    remainderCost K J I q n O.top (raised O.floor X.depth) z =
      q*I.mass*Fintype.card A*(Fintype.card J*O.liftCost X m (m*n)-z) := by
  have ha : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [remainderCost,roomCost,Office.liftCost,Fintype.sum_prod_type,
    sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,
    log_mul (Nat.cast_ne_zero.mpr (NeZero.ne m)) (Nat.cast_ne_zero.mpr (NeZero.ne n)), add_sub_cancel_left,Fintype.expect_eq_sum_div_card,← Finset.mul_sum,
    sum_sub_distrib,← Finset.sum_mul]
  field_simp

omit [DecidableEq A] in
lemma recovered :
    extensionAt O X Q (m*n) - extensionAt O X Q m -
        remainderCost K J I q n O.top (raised O.floor X.depth) z =
      q*I.mass*Fintype.card A*(z+Fintype.card J*shortfall O X Q m (m*n)) := by
  rw [length_extension (m:=m),shortfall,Fintype.card_prod,Nat.cast_mul]
  have ha : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hj : (Fintype.card J:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hi := I.mass_pos.ne'
  field_simp
  ring

end OrderTriple.Exchange
end

/-
SPDX-License-Identifier: Apache-2.0
Removing the common basal tests from the difference of two zero-scale charges.
-/
noncomputable section
namespace OrderTriple.Exchange
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Tree OrderTriple.Hall
open OrderTriple.Sweep OrderTriple.Tensor OrderTriple.Placement OrderTriple.Atlas
open Finset Filter NumberField Real
open scoped Classical BigOperators Matrix Kronecker
open ProbeCalculus OrderTriple.Polar Slips Bridge Matrix
variable {K : Type} [Field K] [NumberField K] {q m n : ℕ} {I : Sector} {t h H : ℝ}
  {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {W : World Z.series}
  {A J : Type} [Fintype A] [Fintype J] [DecidableEq J] {u : J → ℝ}
  {P Q : A × J → Panel K q I} {M : Matrix A A (𝓞 K)}
  {B : Matrix J J (𝓞 K)} {d : A → ℝ} {x : W.Val (fun _ => Points P)}
open Reduction
variable {B' : Matrix J J (𝓞 K)} {u' : J → ℝ} [Nonempty A] [NeZero q]

lemma mixed_amount (C : PriceSystem K) (pr : Profiles) :
    C.C.cost (primeTest (join P Q) M (echo B) m H d (Sum.elim u 0)) -
      C.C.cost (primeTest P M B' m H d u') - C.C.cost (primeTest Q M 1 m H d 0) =
    q*I.mass*Fintype.card A*
      (changeBy C (join P Q) M (echo B) m H d (Sum.elim u 0) -
        changeBy C P M B' m H d u') := by
  have hj : payAt C (join P Q) M 1 m H d 0 = payAt C P M 1 m H d 0 +
      payAt C Q M 1 m H d 0 := by
    have hh : forwards (1 : Matrix J J (𝓞 K)) = 1 := by
      ext (x|x) (y|y) <;> simp [forwards,Matrix.one_apply]
    have hz : Sum.elim (0 : J → ℝ) (0 : J → ℝ) = 0 := by funext x; cases x <;> rfl
    simpa only [hh,hz,payAt] using separate (P:=P) (Q:=Q) (B:=1) (M:=M) (m:=m)
      (h:=H) (d:=d) (u:=0) (a:=0) C.C_transfer pr
  have hv := volume_pos I q A
  rw [changeBy,changeBy,hj,← sub_div,mul_div_cancel₀ _ hv.ne']
  unfold payAt
  ring

end OrderTriple.Exchange
end
