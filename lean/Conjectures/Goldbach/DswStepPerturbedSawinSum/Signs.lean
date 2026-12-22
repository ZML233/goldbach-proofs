import Conjectures.Goldbach.TgfqtShort.Counting
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Cancellation
import Conjectures.Goldbach.TgfqtShort.TraceSeries
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Polynomial.Lifts
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/- Silent -/
section
noncomputable section
namespace Fruit.Silent

open Finset TgfqtShortProof TgfqtShortProof.Toric
open Descent Fibre Table
open scoped Classical BigOperators

variable {p d : ℕ} [Fact p.Prime] [NeZero d]
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)
variable {β γ : J → Bar p}

/- A point with prescribed column products supported on a stable set of rows. -/
theorem supported_point (S : A → Prop) (hs : ∀ i, S (σ i) ↔ S i) (ho : ∃ i, S i)
    (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0) :
    ∃ u : Pts σ τ d β, ∀ i, ¬ S i → ∀ j, u.val i j = 1 := by
  obtain ⟨o,ho⟩ := ho
  obtain ⟨t⟩ := points_ex (σ.subtypePerm hs) τ ⟨o,ho⟩ (NeZero.pos d) hβ hb
  let u (i : A) (j : J) := if h : S i then t.val ⟨i,h⟩ j else 1
  have hu (i : A) (hi : S i) (j : J) : u i j = t.val ⟨i,hi⟩ j := dite_eq_left hi
  have hz (i : A) (hi : ¬ S i) (j : J) : u i j = 1 := dite_eq_right hi
  refine ⟨⟨u,⟨?_,?_⟩⟩,hz⟩
  · intro i j
    by_cases hi : S i
    · rw [hu _ ((hs i).mpr hi),hu _ hi]
      exact t.property.move ⟨i,hi⟩ j
    rw [hz _ (mt (hs i).mp hi),hz _ hi,one_pow]
  intro j
  rw [← Fintype.prod_subtype_mul_prod_subtype S (fun i => u i j),
    prod_eq_one (f := fun i : {i // ¬ S i} => u i.val j) (fun i _ => hz _ i.property _),
    mul_one,← t.property.prod]
  exact prod_congr rfl fun i _ => hu _ i.property _

variable (c : A → B → Option J → Bar p)

omit [Fintype A] [Fintype B] [NeZero d] in
theorem zero_row_turn (y : B → V σ p d) (i : A) :
    (∀ b, (y b).val (σ i) = 0) ↔ ∀ b, (y b).val i = 0 := by
  constructor
  · intro h b
    exact eq_zero_of_pow_eq_zero ((move σ (y b) i).symm.trans (h b))
  intro h b
  rw [move,h b,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

theorem sum_eq_of_zero_row (y : B → V σ p d) (hy : ∃ i, ∀ b, (y b).val i = 0)
    (ψ : Bar p → ℂ) (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (hγ : invariant τ (p^d) γ) (hg : ∀ j, γ j ≠ 0) :
    (∑ x : Pts σ τ d β, ψ (pairing σ c x.val y)) =
      ∑ x : Pts σ τ d γ, ψ (pairing σ c x.val y) := by
  let S (i : A) := ∀ b, (y b).val i = 0
  obtain ⟨u,hu⟩ := supported_point σ τ S (zero_row_turn σ y) hy hβ hb
  obtain ⟨v,hv⟩ := supported_point σ τ S (zero_row_turn σ y) hy hγ hg
  let e := fibreEquiv σ τ u v hb hg
  refine Fintype.sum_equiv e _ _ fun x => congrArg ψ ?_
  unfold Table.pairing
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  by_cases hi : S i
  · rw [hi b,zero_mul,zero_mul]
  have he (j : J) : (e x).val i j = x.val i j := by
    change x.val i j / u.val i j * v.val i j = _
    rw [hu i hi,hv i hi,div_one,mul_one]
  simp only [evalLine,he]

def emptyRows (y : B → V σ p d) : Finset A :=
  univ.filter fun i => ∀ b, (y b).val i = 0

def full (y : B → V σ p d) : Prop := ∀ i, ∃ b, (y b).val i ≠ 0

omit [NeZero d] in
theorem full_iff (y : B → V σ p d) : full σ y ↔ emptyRows σ y = ∅ := by
  simp [full,emptyRows,Finset.filter_eq_empty_iff]

def restrictSum (c : A → B → Option J → Bar p) (β : J → Bar p)
    (Y : Finset (B → V σ p d)) (ψ : Bar p → ℂ) : ℂ :=
  ∑ y ∈ Y, ∑ x : Pts σ τ d β, ψ (pairing σ c x.val y)

def fullSum (c : A → B → Option J → Bar p) (β : J → Bar p)
    (d : ℕ) [NeZero d] (ψ : Bar p → ℂ) : ℂ :=
  restrictSum σ τ c β ((univ : Finset (B → V σ p d)).filter (full σ)) ψ

variable (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
  (hγ : invariant τ (p^d) γ) (hg : ∀ j, γ j ≠ 0)

include hβ hb hγ hg in
theorem restrict_eq (Y : Finset (B → V σ p d)) (hy : ∀ y ∈ Y, ¬ full σ y)
    (ψ : Bar p → ℂ) :
    restrictSum σ τ c β Y ψ = restrictSum σ τ c γ Y ψ := by
  refine sum_congr rfl fun y h => sum_eq_of_zero_row σ τ c y ?_ ψ hβ hb hγ hg
  simpa [full] using hy y h

include hβ hb hγ hg in
theorem emptyRows_eq (s : Finset A) (hs : s.Nonempty) (ψ : Bar p → ℂ) :
    restrictSum σ τ c β (univ.filter fun y : B → V σ p d => emptyRows σ y = s) ψ =
      restrictSum σ τ c γ (univ.filter fun y : B → V σ p d => emptyRows σ y = s) ψ := by
  apply restrict_eq σ τ c hβ hb hγ hg
  intro y hy h
  exact hs.ne_empty (((mem_filter.mp hy).2).symm.trans ((full_iff σ y).mp h))

include hβ hb hγ hg in
theorem restrict_sub (Y : Finset (B → V σ p d)) (ψ : Bar p → ℂ) :
    restrictSum σ τ c β Y ψ - restrictSum σ τ c γ Y ψ =
      restrictSum σ τ c β (Y.filter (full σ)) ψ -
        restrictSum σ τ c γ (Y.filter (full σ)) ψ := by
  unfold restrictSum
  rw [← sum_sub_distrib,← sum_sub_distrib,sum_filter]
  refine sum_congr rfl fun y hy => ?_
  split
  · rfl
  next hn =>
    exact sub_eq_zero.mpr (sum_eq_of_zero_row σ τ c y (by simpa [full] using hn)
      ψ hβ hb hγ hg)

theorem fourier_total (h : follows σ τ (p^d) c) (ι : ℂ_[p] ≃+* ℂ) :
    restrictSum σ τ c β (univ : Finset (B → V σ p d)) (charAt ι d) =
      ((satisfying σ τ d β c).card : ℂ) * scale A B (p^d) := by
  unfold restrictSum
  rw [sum_comm]
  simp_rw [per_point σ τ c h _ ι]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

include hβ hb hγ hg in
theorem fourier_diff (h : follows σ τ (p^d) c) (ι : ℂ_[p] ≃+* ℂ) :
    (((satisfying σ τ d β c).card : ℂ) - (satisfying σ τ d γ c).card) *
      scale A B (p^d) =
      fullSum σ τ c β d (charAt ι d) - fullSum σ τ c γ d (charAt ι d) := by
  rw [sub_mul,← fourier_total σ τ c h ι,← fourier_total σ τ c h ι]
  exact restrict_sub σ τ c hβ hb hγ hg univ _

include hβ hb hγ hg in
theorem words_diff (h : follows σ τ (p^d) c) (ι : ℂ_[p] ≃+* ℂ)
    {a : J → Bar p} (ha : invariant τ (p^d) a) (hc : ∀ i b, Line a (c i b))
    (hg' : ∀ i, RowGood (c i)) (hB : Fintype.card B + 1 = Fintype.card J) (r : J) :
    (((words σ d a β).card : ℂ) - (words σ d a γ).card) * scale A B (p^d) =
      fullSum σ τ c β d (charAt ι d) - fullSum σ τ c γ d (charAt ι d) := by
  rw [satisfy_eq σ τ c ha hc hg' hB r,satisfy_eq σ τ c ha hc hg' hB r]
  exact fourier_diff σ τ c hβ hb hγ hg h ι

def errorSum (c : A → B → Option J → Bar p) (β : J → Bar p) (d : ℕ) [NeZero d] :=
  ((satisfying σ τ d β c).card : ℂ) * scale A B (p^d) - Fintype.card (Pts σ τ d β)

include hβ hb hγ hg in
theorem error_diff [Nonempty A] (h : follows σ τ (p^d) c) (ι : ℂ_[p] ≃+* ℂ) :
    errorSum σ τ c β d - errorSum σ τ c γ d =
      fullSum σ τ c β d (charAt ι d) - fullSum σ τ c γ d (charAt ι d) := by
  obtain ⟨u⟩ := points_ex σ τ (Classical.arbitrary A) (NeZero.pos d) hβ hb
  obtain ⟨v⟩ := points_ex σ τ (Classical.arbitrary A) (NeZero.pos d) hγ hg
  unfold errorSum
  rw [Fintype.card_congr (fibreEquiv σ τ u v hb hg),sub_sub_sub_cancel_right,← sub_mul]
  exact fourier_diff σ τ c hβ hb hγ hg h ι

end Fruit.Silent
end
end

/- SilentCycles -/
section
noncomputable section
namespace Fruit.Silent

open Finset TgfqtShortProof TgfqtShortProof.Toric
open Descent Fibre Table
open scoped Classical BigOperators

variable {p d : ℕ} [Fact p.Prime] [NeZero d]
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)

/- Include cycles of length one. The length is the size of the actual fibre. -/
abbrev Cycles := Quotient (Equiv.Perm.SameCycle.setoid σ)

def cycleId (i : A) : Cycles σ := Quotient.mk _ i

abbrev Rows (z : Cycles σ) := {i : A // cycleId σ i = z}

omit [Fintype A] in
theorem cycleId_step (i : A) : cycleId σ (σ i) = cycleId σ i :=
  Quotient.sound ((Equiv.Perm.SameCycle.refl σ i).apply_left)

def cyclePerm (z : Cycles σ) : Equiv.Perm (Rows σ z) :=
  σ.subtypePerm (fun i => by rw [cycleId_step])

omit [Fintype A] in
theorem cycle_nonempty (z : Cycles σ) : Nonempty (Rows σ z) := by
  obtain ⟨i,rfl⟩ := Quotient.exists_rep z
  exact ⟨⟨i,rfl⟩⟩

theorem cycle_reaches (z : Cycles σ) : reaches (cyclePerm σ z) := by
  intro i j
  have h : σ.SameCycle i.val j.val := Quotient.exact (i.property.trans j.property.symm)
  obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
  refine ⟨n,Subtype.ext ?_⟩
  rw [cyclePerm,Equiv.Perm.subtypePerm_pow]
  exact hn

theorem sum_lengths : (∑ z : Cycles σ, Fintype.card (Rows σ z)) = Fintype.card A := by
  simpa using Fintype.sum_fiberwise (cycleId σ) (fun _ => (1 : ℕ))

theorem num_cycles_le : Fintype.card (Cycles σ) ≤ Fintype.card A :=
  Fintype.card_le_of_surjective (cycleId σ) Quotient.exists_rep

def glue {X : Type} (w : ∀ z : Cycles σ, Rows σ z → X) (i : A) : X :=
  w (cycleId σ i) ⟨i,rfl⟩

omit [Fintype A] in
theorem glue_on {X : Type} (w : ∀ z : Cycles σ, Rows σ z → X)
    (z : Cycles σ) (i : Rows σ z) : glue σ w i.val = w z i := by
  rcases i with ⟨i,rfl⟩
  rfl

abbrev UnitsV (p d : ℕ) [Fact p.Prime] := {x : V σ p d // ∀ i, x.val i ≠ 0}

def unitCycles : UnitsV σ p d ≃ (∀ z : Cycles σ, OpenV (cyclePerm σ z) p d) where
  toFun x z := ⟨⟨fun i => x.val.val i.val,fun i => move σ x.val i.val⟩,by
    obtain ⟨i⟩ := cycle_nonempty σ z
    intro h
    exact x.property i.val (congrFun (congrArg Subtype.val h) i)⟩
  invFun w := by
    let u (z : Cycles σ) := (w z).val.val
    refine ⟨⟨glue σ u,?_⟩,fun i =>
      all_ne _ (cycle_reaches σ (cycleId σ i)) (w _) ⟨i,rfl⟩⟩
    intro i
    let z := cycleId σ i
    let k : Rows σ z := ⟨i,rfl⟩
    exact (glue_on σ u z (cyclePerm σ z k)).trans (move _ (w z).val k)
  left_inv x := rfl
  right_inv w := by
    funext z
    exact Subtype.ext (Subtype.ext (funext (glue_on σ (fun t => (w t).val.val) z)))

def unitProduct (q : ℕ) : ℕ :=
  ∏ z : Cycles σ, (q ^ Fintype.card (Rows σ z) - 1)

theorem card_units :
    Fintype.card (UnitsV σ p d) = unitProduct σ (p^d) := by
  rw [Fintype.card_congr (unitCycles σ),Fintype.card_pi,unitProduct]
  refine prod_congr rfl fun z _ => ?_
  have he := Fintype.card_subtype_compl (fun v : V (cyclePerm σ z) p d => v = 0)
  rw [Fintype.card_subtype_eq,card_V] at he
  exact he

omit [Fintype A] [NeZero d] in
theorem step_pow {v : A → Bar p} (hv : invariant σ (p^d) v) (i : A) (n : ℕ) :
    v ((σ ^ n) i) = v i ^ (p^(d*n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,hv,ih,Nat.mul_succ,pow_add,← pow_mul]

theorem cycle_return (hs : reaches σ) (o : A) : (σ ^ Fintype.card A) o = o := by
  have hu : roundSet σ o = univ := by
    refine eq_univ_of_forall fun i => ?_
    obtain ⟨n,rfl⟩ := hs o i
    induction n with
    | zero => exact round_start σ o
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      exact round_stable σ o _ ih
  have hc := congrArg Finset.card hu
  rw [roundSet,card_image_of_injOn (round_inj σ o),card_range,card_univ] at hc
  rw [← hc,Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_minimalPeriod σ o

def atRow [Nonempty A] (hs : reaches σ) (o : A) : V σ p d ≃ Ext p (d * Fintype.card A) 1 := by
  let f (v : V σ p d) : Ext p (d * Fintype.card A) 1 :=
    ⟨v.val o,(fixed_std (NeZero.pos (d * Fintype.card A))).mpr (by
      rw [← step_pow σ v.property o,cycle_return σ hs o])⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro x y h
    have he : x.val o = y.val o := congrArg Subtype.val h
    refine Subtype.ext (funext fun i => ?_)
    obtain ⟨n,rfl⟩ := hs o i
    rw [step_pow σ x.property,step_pow σ y.property,he]
  rw [card_V,std_card p (NeZero.pos (d * Fintype.card A)),pow_mul]

abbrev Matrices (p d : ℕ) [Fact p.Prime] := UnitsV (Equiv.prodCongr σ τ) p d

def matrix (x : Matrices σ τ p d) (i : A) (j : J) := x.val.val (i,j)

omit [Fintype A] [Fintype J] [NeZero d] in
theorem matrix_move (x : Matrices σ τ p d) (i : A) (j : J) :
    matrix σ τ x (σ i) (τ j) = matrix σ τ x i j ^ (p^d) :=
  x.val.property (i,j)

omit [Fintype A] [Fintype J] [NeZero d] in
theorem matrix_pow (x : V (Equiv.prodCongr σ τ) p d) (i : A) (j : J) (n : ℕ) :
    x.val ((σ ^ n) i,(τ ^ n) j) = x.val (i,j) ^ (p^(d*n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' τ,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
    change x.val (Equiv.prodCongr σ τ ((σ ^ n) i,(τ ^ n) j)) = _
    rw [move,ih,Nat.mul_succ,pow_add,← pow_mul]

def firstRow [Nonempty A] (hs : reaches σ) (o : A) :
    V (Equiv.prodCongr σ τ) p d ≃ V (τ ^ Fintype.card A) p (d * Fintype.card A) := by
  let f (x : V (Equiv.prodCongr σ τ) p d) : V (τ ^ Fintype.card A) p (d * Fintype.card A) :=
    ⟨fun j => x.val (o,j),fun j => by
      simpa only [cycle_return σ hs o] using matrix_pow σ τ x o j (Fintype.card A)⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro x y h
    have he (j) : x.val (o,j) = y.val (o,j) := congrFun (congrArg Subtype.val h) j
    apply Subtype.ext
    funext ij
    obtain ⟨i,j⟩ := ij
    obtain ⟨n,rfl⟩ := hs o i
    obtain ⟨j,rfl⟩ := (τ ^ n).surjective j
    rw [matrix_pow,matrix_pow,he]
  rw [card_V,card_V,Fintype.card_prod,← pow_mul,← pow_mul,Nat.mul_assoc]

def firstRowUnits [Nonempty A] (hs : reaches σ) (o : A) :
    Matrices σ τ p d ≃ UnitsV (τ ^ Fintype.card A) p (d * Fintype.card A) := by
  refine (firstRow σ τ hs o).subtypeEquiv (fun x => ⟨fun hx j => hx (o,j),?_⟩)
  intro hx ij
  obtain ⟨i,j⟩ := ij
  obtain ⟨n,rfl⟩ := hs o i
  obtain ⟨j,rfl⟩ := (τ ^ n).surjective j
  rw [matrix_pow]
  exact pow_ne_zero _ (hx j)

theorem card_matrices [Nonempty A] (hs : reaches σ) (o : A) :
    Fintype.card (Matrices σ τ p d) =
      unitProduct (τ ^ Fintype.card A) ((p^d) ^ Fintype.card A) := by
  rw [Fintype.card_congr (firstRowUnits σ τ hs o),card_units,pow_mul]

def fixCount := Fintype.card {j : J // τ j = j}

/- Each cycle contributes one factor. Q is the field size after extending
   along a row cycle, and the permutation here is the corresponding power. -/
def cycleWeight (Q b : ℕ) : ℂ :=
  ((Q - fixCount τ : ℕ) : ℂ) * (Q^b : ℕ) - unitProduct τ Q

theorem product_loss {I : Type} (s : Finset I) (u : I → ℕ) {Q : ℕ} (hQ : 1 ≤ Q)
    (hu : ∀ i, Q ≤ u i) :
    Q * (∏ i ∈ s, u i) ≤ Q * (∏ i ∈ s, (u i - 1)) + s.card * ∏ i ∈ s, u i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    let T := ∏ j ∈ s, u j
    let U := ∏ j ∈ s, (u j - 1)
    have hle : U ≤ T := prod_le_prod fun j _ => Nat.sub_le _ _
    have he : u i * (Q * U) = Q * ((u i - 1) * U) + Q * U := by
      rw [← mul_add Q,← add_one_mul,Nat.sub_add_cancel (hQ.trans (hu i))]
      ring
    calc
      Q * (u i * T) = u i * (Q * T) := by ring
      _ ≤ u i * (Q * U + s.card * T) := Nat.mul_le_mul_left _ ih
      _ = Q * ((u i - 1) * U) + Q * U + u i * (s.card * T) := by rw [mul_add,he]
      _ ≤ Q * ((u i - 1) * U) + u i * T + u i * (s.card * T) :=
        Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul (hu i) hle)) le_rfl
      _ = Q * ((u i - 1) * U) + (s.card + 1) * (u i * T) := by ring

theorem unit_bounds {Q b : ℕ} (hQ : 1 ≤ Q) (hm : b + 1 = Fintype.card J) :
    unitProduct τ Q ≤ Q * Q^b ∧ Q * Q^b ≤ unitProduct τ Q + Fintype.card J * Q^b := by
  let u (z : Cycles τ) := Q ^ Fintype.card (Rows τ z)
  have hu (z : Cycles τ) : Q ≤ u z := by
    have hz := Fintype.card_pos_iff.mpr (cycle_nonempty τ z)
    exact Nat.le_self_pow (by omega) _
  have hp : (∏ z : Cycles τ, u z) = Q * Q^b := by
    unfold u
    rw [prod_pow_eq_pow_sum,sum_lengths,← hm,pow_succ']
  have hl := product_loss univ u hQ hu
  rw [hp,card_univ] at hl
  constructor
  · rw [← hp]
    exact prod_le_prod fun _ _ => Nat.sub_le _ _
  apply Nat.le_of_mul_le_mul_left _ hQ
  calc
    Q * (Q * Q^b) ≤ Q * unitProduct τ Q + Fintype.card (Cycles τ) * (Q * Q^b) := hl
    _ ≤ Q * unitProduct τ Q + Fintype.card J * (Q * Q^b) :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (num_cycles_le τ))
    _ = Q * (unitProduct τ Q + Fintype.card J * Q^b) := by ring

theorem norm_cycleWeight {Q b : ℕ} (hQ : 1 ≤ Q) (hm : b + 1 = Fintype.card J) :
    ‖cycleWeight τ Q b‖ ≤ (Fintype.card J : ℝ) * (Q^b : ℕ) := by
  obtain ⟨hu,hl⟩ := unit_bounds τ hQ hm
  have hf : fixCount τ ≤ Fintype.card J := Fintype.card_subtype_le _
  have h₁ : (Q - fixCount τ) * Q^b ≤ unitProduct τ Q + Fintype.card J * Q^b :=
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hl
  have h₂ : unitProduct τ Q ≤ (Q - fixCount τ) * Q^b + Fintype.card J * Q^b := by
    rw [← add_mul]
    exact hu.trans (Nat.mul_le_mul_right _ (by omega))
  rw [cycleWeight,← Nat.cast_mul,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast h₁
  · rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast h₂

end Fruit.Silent
end
end

/- SilentTables -/
section
noncomputable section
namespace Fruit.Silent

open Finset TgfqtShortProof TgfqtShortProof.Toric
open Descent Fibre Table
open scoped Classical BigOperators

variable {p d : ℕ} [Fact p.Prime] [NeZero d]
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)
variable {β γ : J → Bar p}
open Dwork

/- Forgetting the column products identifies the disjoint union of unit
   fibres with all twisted matrices having nonzero entries. -/
def columns (x : Matrices σ τ p d) : UnitsV τ p d := by
  refine ⟨⟨fun j => ∏ i, matrix σ τ x i j,?_⟩,?_⟩
  · intro j
    change (∏ i, matrix σ τ x i (τ j)) = (∏ i, matrix σ τ x i j) ^ (p^d)
    rw [← Equiv.prod_comp σ (fun i => matrix σ τ x i (τ j)),← prod_pow]
    exact prod_congr rfl fun i _ => matrix_move σ τ x i j
  intro j
  exact prod_ne_zero_iff.mpr fun i _ => x.property (i,j)

def asPoint (x : Matrices σ τ p d) : Pts σ τ d (columns σ τ x).val.val :=
  ⟨matrix σ τ x,⟨matrix_move σ τ x,fun _ => rfl⟩⟩

def fromPoint (t : Σ b : UnitsV τ p d, Pts σ τ d b.val.val) : Matrices σ τ p d :=
  ⟨⟨fun ij => t.2.val ij.1 ij.2,fun ij => t.2.property.move ij.1 ij.2⟩,
    fun ij => t.2.property.nz σ τ t.1.property ij.1 ij.2⟩

def allFibres : (Σ b : UnitsV τ p d, Pts σ τ d b.val.val) ≃ Matrices σ τ p d := by
  refine Equiv.ofBijective (fromPoint σ τ) ⟨?_,fun x => ⟨⟨columns σ τ x,asPoint σ τ x⟩,rfl⟩⟩
  rintro ⟨b,x⟩ ⟨t,y⟩ h
  have he (i j) : x.val i j = y.val i j :=
    congrArg (fun u : Matrices σ τ p d => matrix σ τ u i j) h
  have ht : b = t := by
    refine Subtype.ext (Subtype.ext (funext fun j => ?_))
    rw [← x.property.prod,← y.property.prod]
    exact prod_congr rfl fun i _ => he i j
  subst t
  exact congrArg (Sigma.mk b) (Subtype.ext (funext fun i => funext (he i)))

theorem sum_fibres (f : (A → J → Bar p) → ℂ) :
    (∑ b : UnitsV τ p d, ∑ x : Pts σ τ d b.val.val, f x.val) =
      ∑ x : Matrices σ τ p d, f (matrix σ τ x) := by
  rw [← Fintype.sum_sigma' (f := fun (b : UnitsV τ p d) (x : Pts σ τ d b.val.val) => f x.val)]
  exact Fintype.sum_equiv (allFibres σ τ) _ _ fun _ => rfl

abbrev Active (B : Type) (p d : ℕ) [Fact p.Prime] := {y : B → V σ p d // full σ y}

variable (c : A → B → Option J → Bar p)

def freeSum (c : A → B → Option J → Bar p) (d : ℕ) [NeZero d] (ψ : Bar p → ℂ) : ℂ :=
  ∑ x : Matrices σ τ p d, ∑ y : Active σ B p d,
    ψ (pairing σ c (matrix σ τ x) y.val)

theorem fullSum_points (ψ : Bar p → ℂ) :
    fullSum σ τ c β d ψ =
      ∑ x : Pts σ τ d β, ∑ y : Active σ B p d, ψ (pairing σ c x.val y.val) := by
  unfold fullSum restrictSum
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  exact sum_subtype (p := fun y : B → V σ p d => full σ y) _ (fun y => by simp)
    (fun y => ψ (pairing σ c x.val y))

theorem sum_fullSum (ψ : Bar p → ℂ) :
    (∑ b : UnitsV τ p d, fullSum σ τ c b.val.val d ψ) = freeSum σ τ c d ψ := by
  simp_rw [fullSum_points]
  exact sum_fibres σ τ (fun x => ∑ y : Active σ B p d, ψ (pairing σ c x y.val))

/- The two row restrictions use exactly the same cycle indices. -/
def matrixCycles : Matrices σ τ p d ≃
    (∀ z : Cycles σ, Matrices (cyclePerm σ z) τ p d) where
  toFun x z := ⟨⟨fun ij => matrix σ τ x ij.1.val ij.2,
    fun ij => matrix_move σ τ x ij.1.val ij.2⟩,fun ij => x.property (ij.1.val,ij.2)⟩
  invFun w := by
    let u (z : Cycles σ) := matrix (cyclePerm σ z) τ (w z)
    refine ⟨⟨fun ij => glue σ u ij.1 ij.2,?_⟩,fun ij =>
      (w (cycleId σ ij.1)).property (⟨ij.1,rfl⟩,ij.2)⟩
    rintro ⟨i,j⟩
    let z := cycleId σ i
    let k : Rows σ z := ⟨i,rfl⟩
    exact (congrFun (glue_on σ u z (cyclePerm σ z k)) (τ j)).trans
      (matrix_move (cyclePerm σ z) τ (w z) k j)
  left_inv x := rfl
  right_inv w := by
    funext z
    refine Subtype.ext (Subtype.ext (funext fun ij => ?_))
    exact congrFun (glue_on σ (fun t => matrix (cyclePerm σ t) τ (w t)) z ij.1) ij.2

def activeCycles : Active σ B p d ≃ (∀ z : Cycles σ, Active (cyclePerm σ z) B p d) where
  toFun y z := ⟨fun b => ⟨fun i => (y.val b).val i.val,fun i => move σ (y.val b) i.val⟩,
    fun i => y.property i.val⟩
  invFun w := by
    let u (b : B) (z : Cycles σ) := ((w z).val b).val
    refine ⟨fun b => ⟨glue σ (u b),?_⟩,fun i => (w (cycleId σ i)).property ⟨i,rfl⟩⟩
    intro i
    let z := cycleId σ i
    let k : Rows σ z := ⟨i,rfl⟩
    exact (glue_on σ (u b) z (cyclePerm σ z k)).trans (move _ ((w z).val b) k)
  left_inv y := rfl
  right_inv w := by
    funext z
    exact Subtype.ext (funext fun b => Subtype.ext
      (funext (glue_on σ (fun t => ((w t).val b).val) z)))

def cut (z : Cycles σ) (i : Rows σ z) := c i.val

omit [Fintype A] [Fintype B] [Fintype J] [NeZero d] in
theorem cut_follows (h : follows σ τ (p^d) c) (z : Cycles σ) :
    follows (cyclePerm σ z) τ (p^d) (cut σ c z) :=
  fun i => h i.val

omit [NeZero d] in
theorem pairing_cycles (x : Matrices σ τ p d) (y : Active σ B p d) :
    pairing σ c (matrix σ τ x) y.val =
      ∑ z : Cycles σ, pairing (cyclePerm σ z) (cut σ c z)
        (matrix (cyclePerm σ z) τ (matrixCycles σ τ x z)) (activeCycles σ y z).val := by
  unfold Table.pairing
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  exact (Fintype.sum_fiberwise (cycleId σ) (fun i =>
    (y.val b).val i * evalLine c (matrix σ τ x) b i)).symm

omit [NeZero d] in
theorem charAt_sum {I : Type} [Fintype I] (ι : ℂ_[p] ≃+* ℂ)
    (f : I → Bar p) (hf : ∀ i, f i ∈ FqSubfield p d 1) :
    charAt ι d (∑ i, f i) = ∏ i, charAt ι d (f i) := by
  let g (i : I) : Ext p d 1 := ⟨f i,hf i⟩
  have he : (∑ i, g i).val = ∑ i, f i := by simp [g]
  rw [← he,charAt_val,basis_sum]
  exact prod_congr rfl fun i _ => (charAt_val ι (g i)).symm

theorem freeSum_cycles (h : follows σ τ (p^d) c) (ι : ℂ_[p] ≃+* ℂ) :
    freeSum σ τ c d (charAt ι d) =
      ∏ z : Cycles σ, freeSum (cyclePerm σ z) τ (cut σ c z) d (charAt ι d) := by
  unfold freeSum
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (matrixCycles σ τ) _ _ fun x => ?_
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (activeCycles σ) _ _ fun y => ?_
  rw [pairing_cycles]
  apply charAt_sum
  intro z
  exact pair_fixed (cyclePerm σ z) τ (cut σ c z) (cut_follows σ τ c h z)
    (asPoint _ τ (matrixCycles σ τ x z)) (NeZero.pos d) _

end Fruit.Silent
end
end

/- SilentAverage -/
section
noncomputable section
namespace Fruit.Silent

open Finset TgfqtShortProof TgfqtShortProof.Toric
open Descent Fibre Table
open scoped Classical BigOperators

variable {p d : ℕ} [Fact p.Prime] [NeZero d]
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J)
variable {β γ : J → Bar p}

variable {a : J → Bar p} (ha : invariant τ (p^d) a) (hinj : Function.Injective a)
variable (c : A → B → Option J → Bar p) (h : follows σ τ (p^d) c)
variable (hc : ∀ i b, Line a (c i b)) (hg : ∀ i, RowGood (c i))
variable (hB : Fintype.card B + 1 = Fintype.card J)

def goodWords (d : ℕ) [NeZero d] (a : J → Bar p) : Finset (V σ p d) :=
  univ.filter fun u => ∀ i j, u.val i ≠ a j

include ha in
theorem sum_words :
    (∑ b : UnitsV τ p d, (words σ d a b.val.val).card) = (goodWords σ d a).card := by
  let W (b : UnitsV τ p d) := words σ d a b.val.val
  have hd : ((univ : Finset (UnitsV τ p d)) : Set _).PairwiseDisjoint W := by
    intro b _ t _ hbt
    refine disjoint_left.mpr fun u hb ht => hbt ?_
    refine Subtype.ext (Subtype.ext (funext fun j => ?_))
    exact ((mem_filter.mp hb).2 j).symm.trans ((mem_filter.mp ht).2 j)
  have he : (univ.biUnion W) = goodWords σ d a := by
    ext u
    constructor
    · intro hu
      obtain ⟨b,_,hb⟩ := mem_biUnion.mp hu
      refine mem_filter.mpr ⟨mem_univ _,fun i j => sub_ne_zero.mp ?_⟩
      exact (matrixOf σ τ (β := b.val.val) (a := a) u hb ha).property.nz σ τ b.property i j
    intro hu
    have hn := (mem_filter.mp hu).2
    let x : Matrices σ τ p d :=
      ⟨⟨fun ij => u.val ij.1 - a ij.2,by
        rintro ⟨i,j⟩
        change u.val (σ i) - a (τ j) = (u.val i - a j)^(p^d)
        rw [move,ha,sub_pow_char_pow]⟩,fun ij => sub_ne_zero.mpr (hn ij.1 ij.2)⟩
    exact mem_biUnion.mpr ⟨columns σ τ x,mem_univ _,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
  rw [← he,card_biUnion hd]

include ha hinj in
theorem card_goodWords [Nonempty A] (hs : reaches σ) (o : A) :
    (goodWords σ d a).card = (p^d)^Fintype.card A - fixCount (τ ^ Fintype.card A) := by
  let L := Fintype.card A
  let E : V σ p d ≃ Ext p (d*L) 1 := atRow σ hs o
  let F := {j : J // (τ ^ L) j = j}
  let root (j : F) : Ext p (d*L) 1 :=
    ⟨a j.val,(fixed_std (NeZero.pos (d * L))).mpr (by rw [← step_pow τ ha,j.property])⟩
  let excluded (j : F) := E.symm (root j)
  have hin : Function.Injective excluded := by
    intro i j he
    exact Subtype.ext (hinj (congrArg Subtype.val (E.symm.injective he)))
  have hbad (u : V σ p d) :
      u ∈ univ.image excluded ↔ ∃ i j, u.val i = a j := by
    constructor
    · intro hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      exact ⟨o,j.val,congrArg Subtype.val (E.apply_symm_apply (root j))⟩
    rintro ⟨i,j,hij⟩
    obtain ⟨n,hn⟩ := hs i o
    let k := (τ ^ n) j
    have hk : u.val o = a k := by
      rw [← hn,step_pow σ u.property,hij]
      exact (step_pow τ ha j n).symm
    have hfix : (τ ^ L) k = k := by
      apply hinj
      rw [step_pow τ ha,← hk,← step_pow σ u.property]
      exact congrArg u.val (cycle_return σ hs o)
    refine mem_image.mpr ⟨⟨k,hfix⟩,mem_univ _,?_⟩
    exact E.symm_apply_eq.mpr (Subtype.ext hk.symm)
  have he : goodWords σ d a = (univ.image excluded)ᶜ := by
    ext u
    simp only [goodWords,mem_filter,mem_univ,true_and,mem_compl,hbad,not_exists,ne_eq]
  change (goodWords σ d a).card = (p^d)^Fintype.card A - Fintype.card F
  rw [he,card_compl,card_image_of_injective _ hin,card_univ,card_V]

omit [Fintype A] [Fintype B] [NeZero d] in
theorem full_on_cycle (hs : reaches σ) (o : A) (y : B → V σ p d) :
    full σ y ↔ y ≠ 0 := by
  constructor
  · intro hy he
    obtain ⟨b,hb⟩ := hy o
    subst y
    exact hb rfl
  intro hy i
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hy
  exact ⟨b,all_ne σ hs ⟨y b,hb⟩ i⟩

include ha h hc hg hB in
theorem fullSum_cycle (hs : reaches σ) (o : A) (r : J) (ι : ℂ_[p] ≃+* ℂ) :
    fullSum σ τ c β d (charAt ι d) =
      ((words σ d a β).card : ℂ) * scale A B (p^d) - Fintype.card (Pts σ τ d β) := by
  have hset : (univ : Finset (B → V σ p d)).filter (full σ) = univ.erase 0 := by
    ext y
    simp [full_on_cycle σ hs o]
  rw [satisfy_eq σ τ c ha hc hg hB r,← fourier_total σ τ c h ι,fullSum,hset]
  unfold restrictSum
  rw [sum_erase_eq_sub (mem_univ _)]
  simp [Table.pairing,at_zero]

include ha hinj h hc hg hB in
theorem freeSum_cycle [Nonempty A] (hs : reaches σ) (o : A) (r : J) (ι : ℂ_[p] ≃+* ℂ) :
    freeSum σ τ c d (charAt ι d) =
      cycleWeight (τ ^ Fintype.card A) ((p^d)^Fintype.card A) (Fintype.card B) := by
  have hpts : (∑ b : UnitsV τ p d, Fintype.card (Pts σ τ d b.val.val)) =
      unitProduct (τ ^ Fintype.card A) ((p^d)^Fintype.card A) := by
    rw [← Fintype.card_sigma (α := fun b : UnitsV τ p d => Pts σ τ d b.val.val),
      Fintype.card_congr (allFibres σ τ),card_matrices σ τ hs o]
  rw [← sum_fullSum]
  simp_rw [fullSum_cycle σ τ ha c h hc hg hB hs o r ι]
  rw [sum_sub_distrib,← sum_mul,← Nat.cast_sum,← Nat.cast_sum,sum_words σ τ ha,
    card_goodWords σ τ ha hinj hs o,hpts,cycleWeight,scale,pow_mul]

include ha hinj h hc hg hB in
theorem fullSum_product (ι : ℂ_[p] ≃+* ℂ) :
    (∑ b : UnitsV τ p d, fullSum σ τ c b.val.val d (charAt ι d)) =
      ∏ z : Cycles σ, cycleWeight (τ ^ Fintype.card (Rows σ z))
        ((p^d) ^ Fintype.card (Rows σ z)) (Fintype.card B) := by
  rw [sum_fullSum,freeSum_cycles σ τ c h ι]
  have hJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  refine prod_congr rfl fun z _ => ?_
  have hz := cycle_nonempty σ z
  exact freeSum_cycle (cyclePerm σ z) τ ha hinj (cut σ c z) (cut_follows σ τ c h z)
    (fun i => hc i.val) (fun i => hg i.val) hB (cycle_reaches σ z)
    (Classical.arbitrary _) (Classical.arbitrary J) ι

theorem scale_product (B : Type) [Fintype B] (q : ℕ) :
    (∏ z : Cycles σ, ((q ^ Fintype.card (Rows σ z)) ^ Fintype.card B)) =
      scale A B q := by
  rw [prod_pow,prod_pow_eq_pow_sum,sum_lengths,scale,pow_mul]

include ha hinj h hc hg hB in
theorem fullSum_bound (ι : ℂ_[p] ≃+* ℂ) :
    ‖∑ b : UnitsV τ p d, fullSum σ τ c b.val.val d (charAt ι d)‖ ≤
      (Fintype.card J : ℝ)^Fintype.card A * scale A B (p^d) := by
  rw [fullSum_product σ τ ha hinj c h hc hg hB ι,norm_prod]
  have hQ (z : Cycles σ) : 1 ≤ (p^d)^Fintype.card (Rows σ z) :=
    pow_pos (pow_pos (Fact.out : p.Prime).pos _) _
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun z _ =>
    norm_cycleWeight (τ ^ Fintype.card (Rows σ z)) (hQ z) hB)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,← Nat.cast_prod,scale_product σ B]
  have hm : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast (show 1 ≤ Fintype.card J by omega)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (num_cycles_le σ)) (Nat.cast_nonneg _)

def meanFull (c : A → B → Option J → Bar p) (d : ℕ) [NeZero d] (ψ : Bar p → ℂ) : ℂ :=
  (∑ b : UnitsV τ p d, fullSum σ τ c b.val.val d ψ) /
    (scale A B (p^d) : ℂ) / (Fintype.card (UnitsV τ p d) : ℂ)

include ha hinj h hc hg hB in
theorem meanFull_bound (ι : ℂ_[p] ≃+* ℂ) :
    ‖meanFull σ τ c d (charAt ι d)‖ ≤
      (Fintype.card J : ℝ)^Fintype.card A / Fintype.card (UnitsV τ p d) := by
  have hs : 0 < scale A B (p^d) := pow_pos (pow_pos (Fact.out : p.Prime).pos _) _
  rw [meanFull,norm_div,norm_div,Complex.norm_natCast,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀ (Nat.cast_pos.mpr hs)).mpr (fullSum_bound σ τ ha hinj c h hc hg hB ι))
    (Nat.cast_nonneg _)

theorem units_pos : 0 < Fintype.card (UnitsV τ p d) := by
  exact Fintype.card_pos_iff.mpr
    ⟨⟨⟨fun _ => 1,fun _ => (one_pow _).symm⟩,fun _ => one_ne_zero⟩⟩

include ha hinj h hc hg hB in
theorem meanFull_uniform (ι : ℂ_[p] ≃+* ℂ) :
    ‖meanFull σ τ c d (charAt ι d)‖ ≤ (Fintype.card J : ℝ)^Fintype.card A := by
  have hn : (1:ℝ) ≤ Fintype.card (UnitsV τ p d) := by
    exact_mod_cast (show 1 ≤ Fintype.card (UnitsV τ p d) from units_pos τ)
  exact (meanFull_bound σ τ ha hinj c h hc hg hB ι).trans
    (div_le_self (by positivity) hn)

/- Average the comparison identity before estimating any summand. -/
include ha h hc hg hB in
theorem words_centered (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (ι : ℂ_[p] ≃+* ℂ) :
    ((words σ d a β).card : ℂ) - (goodWords σ d a).card / (Fintype.card (UnitsV τ p d) : ℂ) =
      fullSum σ τ c β d (charAt ι d) / (scale A B (p^d) : ℂ) - meanFull σ τ c d (charAt ι d) := by
  have hJ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have he (b : UnitsV τ p d) := words_diff σ τ c (γ := b.val.val) hβ hb b.val.property b.property h ι
    ha hc hg hB (Classical.arbitrary J)
  have hs := sum_congr (rfl : (univ : Finset (UnitsV τ p d)) = univ) (fun b _ => he b)
  rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Nat.cast_sum,
    sum_words σ τ ha,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hs
  have hS : (scale A B (p^d) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (pow_ne_zero (Fintype.card A * Fintype.card B) (pow_ne_zero d (Fact.out : p.Prime).ne_zero))
  have hN : (Fintype.card (UnitsV τ p d) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (units_pos τ).ne'
  unfold meanFull
  field_simp
  linear_combination hs

include ha hinj h hc hg hB in
theorem words_centered_bound (hβ : invariant τ (p^d) β) (hb : ∀ j, β j ≠ 0)
    (ι : ℂ_[p] ≃+* ℂ) :
    ‖((words σ d a β).card : ℂ) - (goodWords σ d a).card / (Fintype.card (UnitsV τ p d) : ℂ)‖ ≤
      ‖fullSum σ τ c β d (charAt ι d)‖ / scale A B (p^d) +
        (Fintype.card J : ℝ)^Fintype.card A / Fintype.card (UnitsV τ p d) := by
  rw [words_centered σ τ ha c h hc hg hB hβ hb ι]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (meanFull_bound σ τ ha hinj c h hc hg hB ι))
  rw [norm_div,Complex.norm_natCast]

end Fruit.Silent
end
end

/- UniformMean -/
section
open Finset Polynomial TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Weak

variable {K : Type} [Field K] [Fintype K] {r m d p b : ℕ} {J : Type} [Fintype J]
variable {g : K[X]} [Fact p.Prime] [NeZero b]

def unitCount (d : ℕ) (g : K[X]) :=
  ((univ : Finset (Fin d → K)).filter fun v => IsCoprime (OddMonic10.M v) g).card

lemma unitCount_le : unitCount d g ≤ Fintype.card K ^ d := by
  unfold unitCount
  refine (card_le_univ _).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin]

lemma copSum_eq (r d : ℕ) (g : K[X]) :
    Word.copSum r d g =
      signed (r-d) (fun X => if IsCoprime X g then 1 else 0) * unitCount d g := by
  unfold Word.copSum signed
  rw [sum_mul]
  apply sum_congr rfl
  intro X _
  rw [mul_assoc]
  congr 1
  by_cases h : IsCoprime X.val g <;> simp [IsCoprime.mul_left_iff,h,unitCount,sum_boole]

def baseCost (r d m : ℕ) : ℝ := 2 * (((r-d:ℕ):ℝ) + 1) ^ (m+1)

lemma total_le (hd : d ≤ m) (hg : g ∈ monics K (m+1)) :
    |(Word.copSum r d g:ℝ)| ≤ baseCost r d m * (q K)^(m+1) := by
  have hj := (mem_monics.mp hg)
  have h := Fiber.signed_coprime_bound hj.1.ne_zero (r-d)
  rw [hj.2] at h
  have hq : 1 ≤ q K := Nat.one_le_cast.mpr Fintype.card_pos
  have hcnt : (unitCount d g:ℝ) ≤ (q K)^m := by
    refine le_trans ?_ (pow_le_pow_right₀ hq hd)
    unfold q
    exact_mod_cast (unitCount_le (d:=d) (g:=g))
  rw [copSum_eq,Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
  refine (mul_le_mul h hcnt (by positivity) (by positivity)).trans ?_
  unfold baseCost q
  rw [pow_succ (Fintype.card K:ℝ) m]
  nlinarith [show 0 ≤ (((r-d:ℕ):ℝ) + 1)^(m+1) * Fintype.card K *
    (Fintype.card K:ℝ)^m by positivity]

lemma phi_lo (τ : Equiv.Perm J) (hj : m+1 = Fintype.card J)
    (hq : 2*(m+1) ≤ p^b) :
    (p^b)^(m+1) ≤ 2*Fintype.card (Silent.UnitsV τ p b) := by
  have he := (Silent.unit_bounds τ (pow_pos (Fact.out : p.Prime).pos b) hj).2
  rw [← hj] at he
  rw [Silent.card_units,pow_succ']
  have h := Nat.mul_le_mul_right ((p^b)^m) hq
  rw [mul_assoc] at h
  omega

def meanCost (r d m : ℕ) : ℝ := 2 * baseCost r d m

lemma uniform_mean (τ : Equiv.Perm J) (hj : m+1 = Fintype.card J) (hd : d ≤ m)
    (hg : g ∈ monics K (m+1)) (hc : Fintype.card K = p^b) (hq : 2*(m+1) ≤ p^b) :
    ‖(Word.copSum r d g:ℂ) / (Fintype.card (Silent.UnitsV τ p b):ℂ)‖ ≤ meanCost r d m := by
  have he : (q K)^(m+1) ≤ 2*(Fintype.card (Silent.UnitsV τ p b):ℝ) := by
    rw [q,hc]
    exact_mod_cast phi_lo τ hj hq
  have hp : 0 < Fintype.card (Silent.UnitsV τ p b) := by
    have hh := phi_lo τ hj hq
    have hh' : 0 < (p^b)^(m+1) := pow_pos (pow_pos (Fact.out : p.Prime).pos _) _
    omega
  rw [norm_div,Complex.norm_natCast,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr
  refine (total_le hd hg).trans ?_
  rw [meanCost,mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by unfold baseCost; positivity)

open Equiv

lemma average {k : ℕ} (u : Perm (Fin d) → Perm (Fin k) → ℂ)
    (v : Perm (Fin d) → Perm (Fin k) → ℂ) {X Y M : ℂ} {C : ℝ}
    (hx : (d.factorial:ℂ)*k.factorial*X =
      ∑ a, ∑ b, (-1:ℂ)^k * (Perm.sign b:ℤ) * u a b)
    (hy : (d.factorial:ℂ)*k.factorial*Y =
      ∑ a, ∑ b, (-1:ℂ)^k * (Perm.sign b:ℤ) * v a b)
    (h : ∀ a b, ‖u a b - v a b/M‖ ≤ C) :
    ‖X-Y/M‖ ≤ C := by
  have hp : 0 < (d.factorial:ℝ)*k.factorial := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← Complex.norm_natCast,← Complex.norm_natCast,← norm_mul,← norm_mul,
    mul_sub,← mul_div_assoc,hx,hy,Finset.sum_div,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : Perm (Fin d), ∑ _b : Perm (Fin k), C := by
      apply sum_le_sum
      intro a _
      rw [sum_div,← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro b _
      rw [mul_div_assoc,← mul_sub,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,
        TgfqtShortProof.norm_sign_cast,one_pow,one_mul,one_mul]
      exact h a b
    _ = _ := by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_natCast]
      simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      ring

end Fruit.Weak
end
end

/- WordRoots -/
section
open Finset Equiv
open scoped Classical
noncomputable section
namespace Fruit.Word

variable {I L E : Type} [Fintype I] [Fintype L]

def bag (x : I → E) : Multiset E := univ.val.map x

lemma bag_card (x : I → E) : (bag x).card = Fintype.card I := by
  rw [bag, Multiset.card_map]
  rfl

lemma bag_nodup (x : I → E) : (bag x).Nodup ↔ Function.Injective x := by
  rw [bag, Multiset.nodup_map_iff_inj_on univ.nodup]
  exact ⟨fun h i j => h i (mem_univ i) j (mem_univ j), fun h _ _ _ _ he => h he⟩

lemma bag_comp (x : I → E) (e : L ≃ I) : bag (x ∘ e) = bag x := by
  rw [bag, bag, ← Multiset.map_map, Multiset.map_univ_val_equiv]

lemma bag_map (x : I → E) (F : E → E) : bag (F ∘ x) = (bag x).map F := by
  rw [bag, bag, Multiset.map_map]

lemma exists_layout (s : Multiset E) (hc : s.card = Fintype.card I) :
    ∃ x : I → E, bag x = s := by
  let e : I ≃ s := Fintype.equivOfCardEq (by rw [Multiset.card_coe, hc])
  refine ⟨(fun z : s => (z : E)) ∘ e, ?_⟩
  rw [bag_comp, bag, Multiset.map_univ_coe]

private def places (I : Type) [Fintype I] : (univ : Finset I).val ≃ I :=
  Equiv.ofBijective (fun i : (univ : Finset I).val => (i : I))
    ((Multiset.bijective_iff_map_univ_eq_univ _).mpr (Multiset.map_univ_coe _))

private def label (x : I → E) : I ≃ bag x :=
  (places I).symm.trans (univ.val.mapEquiv x)

private lemma label_apply (x : I → E) (i : I) : (label x i : E) = x i := by
  exact (Multiset.mapEquiv_apply univ.val x ((places I).symm i)).trans
    (congrArg x ((places I).apply_symm_apply i))

lemma reindex {x : I → E} {y : L → E} (h : bag x = bag y) :
    ∃ e : I ≃ L, ∀ i, y (e i) = x i := by
  let t := (label x).trans (Multiset.cast h)
  refine ⟨t.trans (label y).symm, fun i => ?_⟩
  rw [Equiv.trans_apply, ← label_apply y, Equiv.apply_symm_apply]
  exact label_apply x i

def moves (F : E → E) (σ : Perm I) (x : I → E) : Prop :=
  ∀ i, x (σ i) = F (x i)

lemma exists_move (F : E → E) (x : I → E) (h : (bag x).map F = bag x) :
    ∃ σ : Perm I, moves F σ x := by
  exact reindex ((bag_map x F).trans h)

variable [DecidableEq I]

def layouts (I : Type) [Fintype I] [DecidableEq I] (s : Multiset E) : Finset (I → E) :=
  (Fintype.piFinset fun _ : I => s.toFinset).filter fun x => bag x = s

lemma mem_layouts {s : Multiset E} {x : I → E} : x ∈ layouts I s ↔ bag x = s := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
  refine Fintype.mem_piFinset.mpr fun i => Multiset.mem_toFinset.mpr ?_
  rw [← h]
  exact Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩

private lemma count_moves (F : E → E) (x y : I → E) (h : (bag x).map F = bag y) :
    (∑ σ : Perm I, if moves F σ x then (1 : ℤ) else 0) =
      ∑ τ : Perm I, if y ∘ τ = x then (1 : ℤ) else 0 := by
  obtain ⟨u, hu⟩ := reindex ((bag_map x F).trans h)
  refine Fintype.sum_equiv (Equiv.divLeft u) _ _ fun σ => ?_
  have ht : moves F σ x ↔ y ∘ Equiv.divLeft u σ = x := by
    change moves F σ x ↔ y ∘ (u / σ) = x
    rw [div_eq_mul_inv]
    constructor
    · intro hx
      funext i
      change y (u (σ.symm i)) = x i
      rw [hu, Function.comp_apply, ← hx, Equiv.apply_symm_apply]
    · intro he i
      have H : y (u (σ.symm (σ i))) = x (σ i) := congrFun he (σ i)
      rw [Equiv.symm_apply_apply, hu] at H
      exact H.symm
  by_cases hm : moves F σ x
  · rw [ite_eq_left hm, ite_eq_left (ht.mp hm)]
  · rw [ite_eq_right hm, ite_eq_right (mt ht.mpr hm)]

theorem mass (I : Type) [Fintype I] [DecidableEq I] (F : E → E) (s : Multiset E)
    (hc : s.card = Fintype.card I) (hs : s.map F = s) :
    (∑ x ∈ layouts I s, ∑ σ : Perm I, if moves F σ x then (1 : ℤ) else 0) =
      (Nat.factorial (Fintype.card I) : ℤ) := by
  obtain ⟨y, hy⟩ := exists_layout s hc
  calc
    _ = ∑ x ∈ layouts I s, ∑ τ : Perm I, if y ∘ τ = x then (1 : ℤ) else 0 := by
      refine sum_congr rfl fun x hx => count_moves F x y ?_
      rw [mem_layouts.mp hx, hs, hy]
    _ = ∑ _ : Perm I, (1 : ℤ) := by
      rw [sum_comm]
      refine sum_congr rfl fun τ _ => ?_
      have hm : y ∘ τ ∈ layouts I s := mem_layouts.mpr ((bag_comp y τ).trans hy)
      simp [hm]
    _ = _ := by simp [Fintype.card_perm]

theorem repeated_cancel (F : E → E) (x : I → E) (h : ¬(bag x).Nodup) :
    (∑ σ : Perm I, if moves F σ x then (Perm.sign σ : ℤ) else 0) = 0 := by
  rw [bag_nodup, Function.Injective] at h
  push Not at h
  obtain ⟨i, j, he, hn⟩ := h
  have hswap (k : I) : x (swap i j k) = x k := by
    by_cases hi : k = i
    · subst k
      rw [swap_apply_left, he]
    by_cases hj : k = j
    · subst k
      rw [swap_apply_right, he]
    rw [swap_apply_of_ne_of_ne hi hj]
  let w (σ : Perm I) : ℤ := if moves F σ x then (Perm.sign σ : ℤ) else 0
  have hneg (σ : Perm I) : w (swap i j * σ) = -w σ := by
    have hm : moves F (swap i j * σ) x ↔ moves F σ x := by
      simp only [moves, Perm.mul_apply, hswap]
    simp only [w, hm, Perm.sign_mul, Perm.sign_swap hn, neg_one_mul]
    split <;> simp
  have ht : (∑ σ, w σ) = -∑ σ, w σ := by
    refine (Equiv.sum_comp (Equiv.mulLeft (swap i j)) w).symm.trans ?_
    change (∑ σ, w (swap i j * σ)) = -∑ σ, w σ
    simp_rw [hneg, sum_neg_distrib]
  change (∑ σ, w σ) = 0
  omega

end Fruit.Word
end
end

/- WordDescent -/
section
open Finset Equiv Polynomial
open scoped Classical
noncomputable section
namespace Fruit.Word

variable {I L K E : Type} [Fintype I] [Fintype L] [Field K] [Field E]

def rootPoly (x : I → E) : E[X] := ∏ i, (X - C (x i))

lemma rootPoly_monic (x : I → E) : (rootPoly x).Monic := monic_prod_X_sub_C _ _

lemma rootPoly_degree (x : I → E) : (rootPoly x).natDegree = Fintype.card I := by
  rw [rootPoly, natDegree_finsetProd_X_sub_C_eq_card, card_univ]

lemma rootPoly_bag (x : I → E) :
    rootPoly x = ((bag x).map fun a => X - C a).prod := by
  rw [rootPoly, prod_eq_multiset_prod, bag, Multiset.map_map]
  rfl

lemma rootPoly_roots (x : I → E) : (rootPoly x).roots = bag x := by
  rw [rootPoly_bag, roots_multiset_prod_X_sub_C]

lemma rootPoly_sum (x : I → E) (y : L → E) :
    rootPoly (Sum.elim x y) = rootPoly x * rootPoly y := by
  rw [rootPoly, Fintype.prod_sum_type]
  rfl

lemma bag_sum (x : I → E) (y : L → E) : bag (Sum.elim x y) = bag x + bag y := by
  rw [← rootPoly_roots, rootPoly_sum, roots_mul
    (mul_ne_zero (rootPoly_monic x).ne_zero (rootPoly_monic y).ne_zero),
    rootPoly_roots, rootPoly_roots]

lemma fixed_pow [Fintype K] (f : K →+* E) (z : E) :
    z ^ Fintype.card K = z ↔ z ∈ Set.range f := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hr : Multiset.map f univ.val = (X ^ Fintype.card K - X : E[X]).roots := by
    have hc : (X ^ Fintype.card K - X : K[X]).roots.card =
        (X ^ Fintype.card K - X : K[X]).natDegree := by
      rw [FiniteField.roots_X_pow_card_sub_X, natDegree_X_pow_sub_X hq]
      rfl
    have h := roots_map_of_injective_of_card_eq_natDegree f.injective hc
    rw [FiniteField.roots_X_pow_card_sub_X, Polynomial.map_sub, Polynomial.map_pow, map_X] at h
    exact h
  have hz : z ∈ (X ^ Fintype.card K - X : E[X]).roots ↔ z ^ Fintype.card K = z := by
    rw [mem_roots (X_pow_sub_X_ne_zero hq), IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
  rw [← hz, ← hr, Multiset.mem_map]
  exact ⟨fun ⟨w, _, hw⟩ => ⟨w, hw⟩, fun ⟨w, hw⟩ => ⟨w, mem_univ w, hw⟩⟩

variable (f : K →+* E) (F : E →+* E)

def fixedField : Prop := ∀ z, F z = z ↔ z ∈ Set.range f

lemma descend (hf : fixedField f F) {x : I → E} {σ : Perm I} (hx : moves F σ x) :
    ∃ A : K[X], A.map f = rootPoly x := by
  have h : (rootPoly x).map F = rootPoly x := by
    rw [rootPoly, Polynomial.map_prod]
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    rw [Polynomial.map_sub, map_X, map_C, hx]
  apply (mem_lifts (f := f) (rootPoly x)).mp
  refine (lifts_iff_coeff_lifts _).mpr fun n => (hf _).mp ?_
  rw [← coeff_map, h]

variable [IsAlgClosed E]

lemma roots_card (A : K[X]) : (A.map f).roots.card = A.natDegree := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map]

lemma roots_fixed (hf : fixedField f F) (A : K[X]) :
    (A.map f).roots.map F = (A.map f).roots := by
  have he : F.comp f = f := RingHom.ext fun a => (hf _).mpr ⟨a, rfl⟩
  rw [roots_map_of_injective_of_card_eq_natDegree F.injective
    (IsAlgClosed.splits (A.map f)).natDegree_eq_card_roots.symm, Polynomial.map_map, he]

lemma realize (hf : fixedField f F) (A : K[X]) :
    ∃ (x : Fin A.natDegree → E) (σ : Perm (Fin A.natDegree)),
      bag x = (A.map f).roots ∧ moves F σ x := by
  obtain ⟨x, hx⟩ := exists_layout (I := Fin A.natDegree) (A.map f).roots
    (by rw [roots_card, Fintype.card_fin])
  obtain ⟨σ, hσ⟩ := exists_move F x (by rw [hx, roots_fixed f F hf])
  exact ⟨x, σ, hx, hσ⟩

lemma roots_nodup [Fintype K] {A : K[X]} (ha : A ≠ 0) :
    (A.map f).roots.Nodup ↔ Squarefree A := by
  rw [nodup_roots_iff_of_splits (Polynomial.map_ne_zero ha) (IsAlgClosed.splits _),
    separable_map, PerfectField.separable_iff_squarefree]

lemma map_eq_rootPoly {A : K[X]} (ha : A.Monic) (x : I → E) :
    A.map f = rootPoly x ↔ bag x = (A.map f).roots := by
  constructor
  · intro h
    rw [h, rootPoly_roots]
  · intro h
    rw [rootPoly_bag, h]
    exact (IsAlgClosed.splits _).eq_prod_roots_of_monic (ha.map f)

end Fruit.Word
end
end

/- WordSign -/
section
open Finset Equiv Polynomial
open scoped Classical
noncomputable section
namespace Fruit.Word

variable {I L E K : Type} [Fintype I] [Fintype L]

def twist [DecidableEq I] (σ : Perm I) : ℤ :=
  (-1 : ℤ) ^ Fintype.card I * (Perm.sign σ : ℤ)

omit [Fintype I] [Fintype L] in
lemma moves_sum {F : E → E} {x : I → E} {y : L → E} {σ : Perm I} {τ : Perm L}
    (hx : moves F σ x) (hy : moves F τ y) :
    moves F (Equiv.sumCongr σ τ) (Sum.elim x y) := by
  rintro (i | j)
  · exact hx i
  · exact hy j

lemma twist_sum [DecidableEq I] [DecidableEq L] (σ : Perm I) (τ : Perm L) :
    twist (Equiv.sumCongr σ τ) = twist σ * twist τ := by
  rw [twist, Fintype.card_sum, pow_add, Perm.sign_sumCongr, Units.val_mul, twist, twist]
  ring

lemma twist_reindex [DecidableEq I] [DecidableEq L] {F : E → E}
    {x : I → E} {y : L → E} {σ : Perm I} {τ : Perm L}
    (hx : moves F σ x) (hy : moves F τ y) (h : bag x = bag y)
    (hn : (bag y).Nodup) : twist σ = twist τ := by
  obtain ⟨e, he⟩ := reindex h
  have ht : e.permCongr σ = τ := by
    ext j
    apply (bag_nodup y).mp hn
    rw [Equiv.permCongr_apply, he, hx, hy, ← he (e.symm j), Equiv.apply_symm_apply]
  rw [twist, twist, Fintype.card_congr e, ← ht, Perm.sign_permCongr]

private lemma twist_cycle [DecidableEq I] [Nonempty I] (σ : Perm I)
    (hc : ∀ i j, σ.SameCycle i j) : twist σ = -1 := by
  rcases subsingleton_or_nontrivial I with h | h
  · have he : σ = 1 := Equiv.ext fun i => Subsingleton.elim _ _
    rw [twist, he, Perm.sign_one, Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary I,
      fun i => Subsingleton.elim _ _⟩]
    simp
  have hm (i : I) : σ i ≠ i := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact fun hi => hj ((hc i j).eq_of_left hi).symm
  obtain ⟨i⟩ := ‹Nonempty I›
  have hcy : σ.IsCycle := ⟨i, hm i, fun j _ => hc i j⟩
  have hs : σ.support = univ := eq_univ_of_forall fun j => Perm.mem_support.mpr (hm j)
  rw [twist, hcy.sign, hs, card_univ, Units.val_neg, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, mul_neg, ← mul_pow]
  simp

variable [Field K] [Field E] [IsAlgClosed E]
variable (f : K →+* E) (F : E →+* E)

private lemma orbit_full (hf : fixedField f F) {A : K[X]} (ha : Irreducible A)
    {x : I → E} {σ : Perm I} (hb : bag x = (A.map f).roots) (hm : moves F σ x)
    (i j : I) : σ.SameCycle i j := by
  let P := σ.SameCycle i
  let y := Subtype.restrict P x
  let τ : Perm (Subtype P) := σ.subtypePerm fun _ => Perm.sameCycle_apply_right
  have hy : moves F τ y := fun k => hm k.val
  obtain ⟨D, hD⟩ := descend f F hf hy
  have hmon : D.Monic := monic_map_iff.mp (hD.symm ▸ rootPoly_monic y : (D.map f).Monic)
  have hdeg : D.natDegree = Fintype.card (Subtype P) := by
    rw [← natDegree_map f, hD, rootPoly_degree]
  have hpos : 0 < D.natDegree := by
    rw [hdeg]
    exact Fintype.card_pos_iff.mpr ⟨⟨i, Perm.SameCycle.refl σ i⟩⟩
  have hdvd : D ∣ A := by
    rw [← Polynomial.map_dvd_map f f.injective hmon, hD, rootPoly_bag,
      Multiset.prod_X_sub_C_dvd_iff_le_roots (Polynomial.map_ne_zero ha.ne_zero), ← hb]
    change univ.val.map (Subtype.restrict P x) ≤ univ.val.map x
    rw [univ_val_map_subtype_restrict]
    exact Multiset.map_le_map (Multiset.filter_le _ _)
  obtain ⟨R, hR⟩ := hdvd
  have hunit := (ha.isUnit_or_isUnit hR).resolve_left (not_isUnit_of_natDegree_pos _ hpos)
  have hd : Fintype.card I = Fintype.card (Subtype P) := by
    rw [← bag_card x, hb, roots_card, hR, natDegree_mul hmon.ne_zero hunit.ne_zero,
      natDegree_eq_zero_of_isUnit hunit, Nat.add_zero, hdeg]
  by_contra hj
  exact (Fintype.card_subtype_lt (p := P) (x := j) hj).ne hd.symm

lemma twist_irreducible (hf : fixedField f F) [DecidableEq I] {A : K[X]}
    (ha : Irreducible A) {x : I → E} {σ : Perm I}
    (hb : bag x = (A.map f).roots) (hm : moves F σ x) : twist σ = -1 := by
  have hi : Nonempty I := Fintype.card_pos_iff.mp (by
    rw [← bag_card x, hb, roots_card]
    exact Irreducible.natDegree_pos ha)
  exact twist_cycle σ (orbit_full f F hf ha hb hm)

variable [Fintype K]

theorem twist_moebius (hf : fixedField f F) (A : K[X]) :
    ∀ {U : Type} [Fintype U] [DecidableEq U] {x : U → E} {σ : Perm U},
      Squarefree A → bag x = (A.map f).roots → moves F σ x →
        twist σ = OddTwin.moebius K A := by
  induction A using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro U _ _ x σ hs
    exact (hs.ne_zero rfl).elim
  | unit A hu =>
    intro U _ _ x σ _ hb _
    have hc : Fintype.card U = 0 := by
      rw [← bag_card x, hb, roots_card, natDegree_eq_zero_of_isUnit hu]
    have hempty : IsEmpty U := Fintype.card_eq_zero_iff.mp hc
    have he : σ = 1 := Equiv.ext fun i => isEmptyElim i
    rw [twist, hc, he, Perm.sign_one, OddTwin.moebius, hu.moebius_eq]
    simp
  | mul A B ha hi ih =>
    intro U _ _ x σ hs hb hm
    obtain ⟨y, τ, hy, hτ⟩ := realize f F hf B
    obtain ⟨z, ρ, hz, hρ⟩ := realize f F hf A
    have hbag : bag (Sum.elim y z) = bag x := by
      rw [bag_sum, hy, hz, hb, Polynomial.map_mul,
        roots_mul (mul_ne_zero (Polynomial.map_ne_zero hi.ne_zero) (Polynomial.map_ne_zero ha))]
    have hn : (bag x).Nodup := hb.symm ▸ (roots_nodup f hs.ne_zero).mpr hs
    have htw := twist_reindex (moves_sum hτ hρ) hm hbag hn
    rw [← htw, twist_sum, twist_irreducible f F hf hi hy hτ, ih hs.of_mul_right hz hρ,
      OddTwin.moebius, OddTwin.moebius, (squarefree_mul_iff.mp hs).1.moebius_mul, hi.moebius_eq]

theorem signed_mass (hf : fixedField f F) (I : Type) [Fintype I] [DecidableEq I]
    (A : K[X]) (ha : A ≠ 0) (hd : A.natDegree = Fintype.card I) :
    (∑ x ∈ layouts I (A.map f).roots, ∑ σ : Perm I, if moves F σ x then twist σ else 0) =
      (Nat.factorial (Fintype.card I) : ℤ) * OddTwin.moebius K A := by
  by_cases hs : Squarefree A
  · rw [← mass I F (A.map f).roots ((roots_card f A).trans hd) (roots_fixed f F hf A), sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    split
    · next h =>
      rw [one_mul]
      exact twist_moebius f F hf A hs (mem_layouts.mp hx) h
    · rw [zero_mul]
  rw [OddTwin.moebius, UniqueFactorizationMonoid.moebius_of_not_squarefree hs, mul_zero]
  refine sum_eq_zero fun x hx => ?_
  have hn : ¬(bag x).Nodup := by rwa [mem_layouts.mp hx, roots_nodup f ha]
  have h := repeated_cancel F x hn
  refine Eq.trans ?_ ((congrArg (fun t => (-1 : ℤ) ^ Fintype.card I * t) h).trans (mul_zero _))
  rw [mul_sum]
  exact sum_congr rfl fun σ _ => by rw [mul_ite, mul_zero, twist]

end Fruit.Word
end
end

/- WordAverage -/
section
open Finset Equiv Polynomial OddTwin TgfqtShortProof Toric
open scoped Classical
noncomputable section
namespace Fruit.Word

variable {K : Type} [Field K] [Fintype K] {p b n d k : ℕ} [Fact p.Prime]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

include hq in
lemma fixed_bar : fixedField f (iterateFrobenius (Bar p) p b) := by
  intro z
  rw [iterateFrobenius_def, ← hq, fixed_pow]

include hq in
lemma exists_monic {σ : Perm (Fin n)} (u : Descent.V σ p b) :
    ∃ A : M K n, A.val.map f = rootPoly u.val := by
  have hm : moves (iterateFrobenius (Bar p) p b) σ u.val := fun i => by
    rw [iterateFrobenius_def, Descent.move]
  obtain ⟨A, hA⟩ := descend f _ (fixed_bar f hq) hm
  refine ⟨⟨A, ?_, ?_⟩, hA⟩
  · rw [← monic_map_iff (f := f), hA]
    exact rootPoly_monic _
  · rw [← natDegree_map f, hA, rootPoly_degree, Fintype.card_fin]

def polyOf {σ : Perm (Fin n)} (u : Descent.V σ p b) : M K n :=
  (exists_monic f hq u).choose

lemma polyOf_map {σ : Perm (Fin n)} (u : Descent.V σ p b) :
    (polyOf f hq u).val.map f = rootPoly u.val :=
  (exists_monic f hq u).choose_spec

lemma polyOf_eq {σ : Perm (Fin n)} (u : Descent.V σ p b) (A : M K n) :
    polyOf f hq u = A ↔ bag u.val = (A.val.map f).roots := by
  rw [← map_eq_rootPoly f A.property.1, ← polyOf_map f hq, (Polynomial.map_injective f f.injective).eq_iff]
  exact ⟨fun h => congrArg Subtype.val h.symm, fun h => Subtype.ext h.symm⟩

variable [NeZero b]

lemma regroup (w : Perm (Fin n) → ℤ) (W : K[X] → ℤ) :
    (∑ σ : Perm (Fin n), ∑ u : Descent.V σ p b, w σ * W (polyOf f hq u).val) =
      ∑ A : M K n, (∑ x ∈ layouts (Fin n) (A.val.map f).roots, ∑ σ : Perm (Fin n),
        if moves (iterateFrobenius (Bar p) p b) σ x then w σ else 0) * W A.val := by
  calc
    _ = ∑ σ : Perm (Fin n), ∑ A : M K n, ∑ u : Descent.V σ p b,
        if polyOf f hq u = A then w σ * W A.val else 0 := by
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun u _ => (Fintype.sum_ite_eq (polyOf f hq u)
        (fun A => w σ * W A.val)).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun A _ => ?_
      rw [sum_comm (s := layouts (Fin n) (A.val.map f).roots), sum_mul]
      refine sum_congr rfl fun σ _ => ?_
      rw [← sum_filter, ← sum_filter, sum_mul]
      refine sum_nbij (fun u : Descent.V σ p b => u.val) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro u hu
        refine mem_filter.mpr ⟨mem_layouts.mpr ((polyOf_eq f hq u A).mp
          (mem_filter.mp hu).2), fun i => ?_⟩
        rw [iterateFrobenius_def, Descent.move]
      · exact Subtype.val_injective.injOn
      · intro x hx
        obtain ⟨hx, hm⟩ := mem_filter.mp hx
        let u : Descent.V σ p b := ⟨x, fun i => by
          rw [hm i, iterateFrobenius_def]⟩
        exact ⟨u, mem_filter.mpr ⟨mem_univ _, (polyOf_eq f hq u A).mpr (mem_layouts.mp hx)⟩, rfl⟩

lemma unsigned_average (n : ℕ) (W : K[X] → ℤ) :
    (∑ σ : Perm (Fin n), ∑ u : Descent.V σ p b, W (polyOf f hq u).val) =
      (Nat.factorial n : ℤ) * ∑ A : M K n, W A.val := by
  have h := regroup f hq (fun _ : Perm (Fin n) => 1) W
  simp only [one_mul] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  have hc : (A.val.map f).roots.card = Fintype.card (Fin n) := by
    rw [roots_card, A.property.2, Fintype.card_fin]
  rw [mass (Fin n) _ _ hc (roots_fixed f _ (fixed_bar f hq) A.val), Fintype.card_fin]

lemma signed_average (n : ℕ) (W : K[X] → ℤ) :
    (∑ σ : Perm (Fin n), ∑ u : Descent.V σ p b, twist σ * W (polyOf f hq u).val) =
      (Nat.factorial n : ℤ) * signed n W := by
  rw [regroup, signed, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [signed_mass f _ (fixed_bar f hq) (Fin n) A.val A.property.1.ne_zero
    (by rw [A.property.2, Fintype.card_fin]), Fintype.card_fin, mul_assoc]

theorem pair_average (d k : ℕ) (W : K[X] → K[X] → ℤ) :
    (∑ σ : Perm (Fin d), ∑ τ : Perm (Fin k), ∑ u : Descent.V σ p b,
      ∑ v : Descent.V τ p b, twist τ * W (polyOf f hq v).val (polyOf f hq u).val) =
      (Nat.factorial d : ℤ) * (Nat.factorial k : ℤ) *
        signed k (fun A => ∑ D : M K d, W A D.val) := by
  calc
    _ = ∑ σ : Perm (Fin d), ∑ u : Descent.V σ p b,
        (Nat.factorial k : ℤ) * signed k (fun A => W A (polyOf f hq u).val) := by
      refine sum_congr rfl fun σ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun u _ => signed_average f hq k (fun A => W A (polyOf f hq u).val)
    _ = (Nat.factorial d : ℤ) * ∑ D : M K d,
        (Nat.factorial k : ℤ) * signed k (fun A => W A D.val) :=
      unsigned_average f hq d (fun D => (Nat.factorial k : ℤ) * signed k (fun A => W A D))
    _ = _ := by
      rw [← mul_sum, ← mul_assoc]
      congr 1
      unfold signed
      rw [sum_comm]
      exact sum_congr rfl fun A _ => (mul_sum _ _ _).symm

end Fruit.Word
end
end

/- WordClass -/
section
open Finset Equiv Polynomial OddTwin TgfqtShortProof Toric
open scoped Classical
noncomputable section
namespace Fruit.Word

variable {K J I L : Type} [Field K] [Fintype K] {p b n r d k : ℕ} [Fact p.Prime]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

def joinEquiv (p b : ℕ) [Fact p.Prime] (σ : Perm I) (τ : Perm L) :
    Descent.V σ p b × Descent.V τ p b ≃ Descent.V (Equiv.sumCongr σ τ) p b where
  toFun uv := ⟨Sum.elim uv.1.val uv.2.val, by
    rintro (i | j)
    · exact Descent.move σ uv.1 i
    · exact Descent.move τ uv.2 j⟩
  invFun w := (⟨fun i => w.val (Sum.inl i), fun i => Descent.move _ w (Sum.inl i)⟩,
    ⟨fun j => w.val (Sum.inr j), fun j => Descent.move _ w (Sum.inr j)⟩)
  left_inv _ := rfl
  right_inv w := by
    apply Subtype.ext
    funext i
    cases i <;> rfl

lemma root_list {g : K[X]} (hg : Squarefree g) :
    ∃ α : Fin g.natDegree → Bar p, Function.Injective α ∧
      ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z := by
  obtain ⟨α, hα⟩ := exists_layout (I := Fin g.natDegree) (g.map f).roots
    (by rw [roots_card, Fintype.card_fin])
  refine ⟨α, (bag_nodup α).mp ?_, fun z => ?_⟩
  · rw [hα]
    exact (roots_nodup f hg.ne_zero).mpr hg
  · rw [← hα, bag, Multiset.mem_map]
    exact ⟨fun ⟨j, _, hj⟩ => ⟨j, hj⟩, fun ⟨j, hj⟩ => ⟨j, mem_univ j, hj⟩⟩

lemma dvd_iff_eval {g : K[X]} (hg : Squarefree g) (α : J → Bar p)
    (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z) (P : K[X]) :
    g ∣ P ↔ ∀ j, eval (α j) (P.map f) = 0 := by
  rw [← Polynomial.map_dvd_map' f]
  have hn : g.map f ≠ 0 := Polynomial.map_ne_zero hg.ne_zero
  constructor
  · intro h j
    exact eval_eq_zero_of_dvd_of_eval_eq_zero h ((mem_roots hn).mp ((hα _).mpr ⟨j, rfl⟩))
  · intro h
    by_cases hz : P.map f = 0
    · rw [hz]
      exact dvd_zero _
    apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hn
    apply (Multiset.le_iff_subset ((roots_nodup f hg.ne_zero).mpr hg)).mpr
    intro z hz'
    obtain ⟨j, rfl⟩ := (hα z).mp hz'
    exact (mem_roots hz).mpr (h j)

lemma differences {σ : Perm (Fin n)} (u : Descent.V σ p b) (z : Bar p) :
    (∏ i, (u.val i - z)) = (-1 : Bar p) ^ n * eval z ((polyOf f hq u).val.map f) := by
  calc
    _ = ∏ i, (-1 : Bar p) * (z - u.val i) := by
      refine prod_congr rfl fun i _ => ?_
      ring
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, polyOf_map,
        rootPoly, eval_prod]
      simp only [eval_sub, eval_X, eval_C]

lemma word_iff (hr : d + k = r) {g : K[X]} (hg : Squarefree g) (a : K[X])
    (α β : J → Bar p) (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z)
    (hβ : ∀ j, β j = (-1 : Bar p) ^ r * eval (α j) (a.map f))
    {σ : Perm (Fin d)} {τ : Perm (Fin k)} (u : Descent.V σ p b) (v : Descent.V τ p b) :
    g ∣ (polyOf f hq v).val * (polyOf f hq u).val - a ↔
      ∀ j, (∏ i, ((joinEquiv p b σ τ (u, v)).val i - α j)) = β j := by
  rw [dvd_iff_eval f hg α hα]
  refine forall_congr' fun j => ?_
  rw [Polynomial.map_sub, Polynomial.map_mul, eval_sub, eval_mul, sub_eq_zero,
    Fintype.prod_sum_type, hβ]
  change _ ↔ (∏ i, (u.val i - α j)) * (∏ i, (v.val i - α j)) = _
  rw [differences f hq, differences f hq, mul_mul_mul_comm, ← pow_add, hr,
    mul_right_inj' (pow_ne_zero r (neg_ne_zero.mpr one_ne_zero)), mul_comm]

variable [Fintype J] [NeZero b]

lemma pair_words (hr : d + k = r) {g : K[X]} (hg : Squarefree g) (a : K[X])
    (α β : J → Bar p) (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z)
    (hβ : ∀ j, β j = (-1 : Bar p) ^ r * eval (α j) (a.map f))
    (σ : Perm (Fin d)) (τ : Perm (Fin k)) :
    (∑ u : Descent.V σ p b, ∑ v : Descent.V τ p b, twist τ *
      (if g ∣ (polyOf f hq v).val * (polyOf f hq u).val - a then (1 : ℤ) else 0)) =
      twist τ * ((Table.words (Equiv.sumCongr σ τ) b α β).card : ℤ) := by
  rw [Table.words, ← sum_boole, mul_sum, ← Equiv.sum_comp (joinEquiv p b σ τ),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have h := word_iff f hq hr hg a α β hα hβ u v
  by_cases hp : g ∣ (polyOf f hq v).val * (polyOf f hq u).val - a
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp)]

include hq in
theorem signedClass_words (hd : d ≤ r) {g : K[X]} (hg : Squarefree g) (a : K[X])
    (α β : J → Bar p) (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z)
    (hβ : ∀ j, β j = (-1 : Bar p) ^ r * eval (α j) (a.map f)) :
    (Nat.factorial d : ℤ) * (Nat.factorial (r - d) : ℤ) * signedClass r d g a =
      ∑ σ : Perm (Fin d), ∑ τ : Perm (Fin (r - d)),
        (-1 : ℤ) ^ (r - d) * (Perm.sign τ : ℤ) *
          ((Table.words (Equiv.sumCongr σ τ) b α β).card : ℤ) := by
  let W (A D : K[X]) : ℤ := if g ∣ A * D - a then 1 else 0
  have he : signedClass r d g a = signed (r - d) (fun A => ∑ D : M K d, W A D.val) := by
    unfold signedClass
    apply congrArg (signed (r - d))
    exact funext fun A => (sum_monomial d (W A)).symm
  rw [he, ← pair_average f hq d (r - d) W]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  have ht : twist τ = (-1 : ℤ) ^ (r - d) * (Perm.sign τ : ℤ) := by
    rw [twist, Fintype.card_fin]
  rw [← ht]
  exact pair_words f hq (Nat.add_sub_of_le hd) hg a α β hα hβ σ τ

end Fruit.Word
end
end

/- WordUnits -/
section
open Finset Equiv Polynomial OddTwin TgfqtShortProof Toric
open scoped Classical
noncomputable section
namespace Fruit.Word

variable {K J I : Type} [Field K] {p b d k r : ℕ} [Fact p.Prime]
variable (f : K →+* Bar p)

private lemma coprime_rootPoly [Fintype I] {g : K[X]} (hg : g ≠ 0)
    (α : J → Bar p) (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z) (x : I → Bar p) :
    IsCoprime (rootPoly x) (g.map f) ↔ ∀ i j, x i ≠ α j := by
  rw [rootPoly, IsCoprime.prod_left_iff]
  simp only [mem_univ, forall_true_left]
  refine forall_congr' fun i => ?_
  rw [(irreducible_X_sub_C (x i)).coprime_iff_not_dvd, dvd_iff_isRoot,
    ← mem_roots (Polynomial.map_ne_zero hg), hα]
  exact ⟨fun h j hj => h ⟨j, hj.symm⟩, fun h ⟨j, hj⟩ => h j hj.symm⟩

variable [Fintype K] [Fintype J] [NeZero b] (hq : Fintype.card K = p ^ b)

private lemma pair_goodWords {g : K[X]} (hg : g ≠ 0)
    (α : J → Bar p) (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z)
    (σ : Perm (Fin d)) (τ : Perm (Fin k)) :
    (∑ u : Descent.V σ p b, ∑ v : Descent.V τ p b, twist τ *
      (if IsCoprime ((polyOf f hq v).val * (polyOf f hq u).val) g then (1 : ℤ) else 0)) =
      twist τ * ((Silent.goodWords (Equiv.sumCongr σ τ) b α).card : ℤ) := by
  rw [Silent.goodWords, ← sum_boole, mul_sum, ← Equiv.sum_comp (joinEquiv p b σ τ),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have h : IsCoprime ((polyOf f hq v).val * (polyOf f hq u).val) g ↔
      ∀ i j, (joinEquiv p b σ τ (u, v)).val i ≠ α j := by
    rw [← Polynomial.isCoprime_map f, Polynomial.map_mul, polyOf_map, polyOf_map,
      mul_comm, ← rootPoly_sum]
    exact coprime_rootPoly f hg α hα (Sum.elim u.val v.val)
  by_cases hp : IsCoprime ((polyOf f hq v).val * (polyOf f hq u).val) g
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp)]

include hq in
theorem copSum_goodWords (hd : d ≤ r) {g : K[X]} (hg : Squarefree g)
    (α : J → Bar p) (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z) :
    (Nat.factorial d : ℤ) * (Nat.factorial (r - d) : ℤ) * copSum r d g =
      ∑ σ : Perm (Fin d), ∑ τ : Perm (Fin (r - d)),
        (-1 : ℤ) ^ (r - d) * (Perm.sign τ : ℤ) *
          ((Silent.goodWords (Equiv.sumCongr σ τ) b α).card : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  let W (A D : K[X]) : ℤ := if IsCoprime (A * D) g then 1 else 0
  have he : copSum (d + k) d g = signed k (fun A => ∑ D : M K d, W A D.val) := by
    rw [copSum, Nat.add_sub_cancel_left]
    apply congrArg (signed k)
    exact funext fun A => (sum_monomial d (W A)).symm
  rw [he, Nat.add_sub_cancel_left, ← pair_average f hq d k W]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  have ht : twist τ = (-1 : ℤ) ^ k * (Perm.sign τ : ℤ) := by
    rw [twist, Fintype.card_fin]
  rw [← ht]
  exact pair_goodWords f hq hg.ne_zero α hα σ τ

end Fruit.Word
end
end
