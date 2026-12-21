import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.LinearCombination

section
/- Jet -/
/- Cubic rows, following the divisibility weight of Du, Shen and Wang,
   Proposition 3.3. The argument with reduced representatives works
   even when the modulus is not squarefree. -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot
variable {K : Type*} [Field K] [CharP K 3] {Q : K[X]}

abbrev rep (h : Q.Monic) := modByMonicHom h

omit [CharP K 3] in
theorem rep_small (h : Q.Monic) (hq : 0 < Q.natDegree) (x : AdjoinRoot Q) :
    (rep h x).natDegree < Q.natDegree := by
  obtain ⟨f,rfl⟩ := mk_surjective x
  exact natDegree_modByMonic_lt f h (by intro he; simp [he] at hq)

omit [CharP K 3] in
theorem rep_mk (h : Q.Monic) (x : K[X]) (hx : x.natDegree < Q.natDegree) :
    rep h (mk Q x) = x :=
  (modByMonic_eq_self_iff h).mpr (degree_lt_degree hx)

abbrev Flat (h : Q.Monic) :=
  {x : AdjoinRoot (Q^3) // derivative (rep (h.pow 3) x) = 0}

def flatEquiv (h : Q.Monic) (hq : 0 < Q.natDegree) :
    AdjoinRoot Q ≃ Flat h := by
  have ht (x : AdjoinRoot Q) :
      rep (h.pow 3) (mk (Q^3) (expand K 3 (rep h x))) = expand K 3 (rep h x) := by
    apply rep_mk
    rw [natDegree_expand,natDegree_pow]
    have := rep_small h hq x
    omega
  have hl (x : Flat h) :
      rep h (mk Q (contract 3 (rep (h.pow 3) x.val))) =
        contract 3 (rep (h.pow 3) x.val) := by
    apply rep_mk
    have h3 : 0 < (Q^3).natDegree := by rw [natDegree_pow];omega
    have hh := rep_small (h.pow 3) h3 x.val
    rw [← expand_contract 3 x.property (by decide), natDegree_expand,natDegree_pow] at hh
    omega
  exact {
    toFun := fun x => ⟨mk (Q^3) (expand K 3 (rep h x)), by
      rw [ht,derivative_expand,CharP.cast_eq_zero K[X] 3,zero_mul,mul_zero]⟩
    invFun := fun x => mk Q (contract 3 (rep (h.pow 3) x.val))
    left_inv := fun x => by
      dsimp only
      rw [ht,contract_expand (p := 3) (by decide)]
      exact mk_leftInverse h x
    right_inv := fun x => by
      apply Subtype.ext
      dsimp only
      rw [hl, expand_contract 3 x.property (by decide)]
      exact mk_leftInverse (h.pow 3) x.val
  }

omit [CharP K 3] in
theorem card_ring (h : Q.Monic) :
    Nat.card (AdjoinRoot Q) = Nat.card K ^ Q.natDegree := by
  rw [Nat.card_congr (powerBasisAux' h).equivFun.toEquiv, Nat.card_fun, Nat.card_fin]

theorem card_flat (h : Q.Monic) (hq : 0 < Q.natDegree) :
    Nat.card (Flat h) = Nat.card K ^ Q.natDegree :=
  (Nat.card_congr (flatEquiv h hq).symm).trans (card_ring h)
end
end CubicRows
end

section
/- Transfer -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot
variable {K : Type*} [Field K] {Q B H : K[X]}

def wr (B Y : K[X]) := B * derivative Y - derivative B * Y

theorem unit_mk (hc : IsCoprime B Q) : IsUnit (mk (Q^3) B) := by
  have h := (hc.pow_right (n := 3)).map (mk (Q^3))
  exact h.isUnit_of_dvd (by rw [mk_self]; exact dvd_zero _)

def line (hb : IsCoprime B Q) (hh : IsCoprime H Q) (A : K[X]) :
    Equiv.Perm (AdjoinRoot (Q^3)) :=
  ((unit_mk hh).unit.mulLeft.trans (Equiv.addRight (mk (Q^3) A))).trans
    (unit_mk hb).unit.mulLeft.symm

theorem line_spec (hb : IsCoprime B Q) (hh : IsCoprime H Q) (A : K[X])
    (x : AdjoinRoot (Q^3)) :
    mk (Q^3) B * line hb hh A x = mk (Q^3) H * x + mk (Q^3) A := by
  exact (unit_mk hb).unit.mulLeft.apply_symm_apply _

variable [CharP K 3]

theorem deriv_cube (T : K[X]) : derivative (T^3) = 0 := by
  rw [derivative_pow,CharP.cast_eq_zero K 3,map_zero,zero_mul,zero_mul]

theorem wr_flat (hb : IsCoprime B Q) (Y R : K[X]) (h : Q^3 ∣ Y - B*R) :
    Q^3 ∣ wr B Y ↔ Q^3 ∣ derivative R := by
  obtain ⟨T,hT⟩ := h
  have he : Y = Q^3*T+B*R := sub_eq_iff_eq_add.mp hT
  have hw : wr B Y = B^2*derivative R + Q^3*wr B T := by
    rw [he,wr,wr,map_add,derivative_mul,deriv_cube,derivative_mul]
    ring
  rw [hw,dvd_add_left (dvd_mul_right _ _)]
  exact ⟨fun hd => ((hb.symm.pow_left (m := 3)).pow_right (n := 2)).dvd_of_dvd_mul_left hd,
    fun hd => dvd_mul_of_dvd_right hd _⟩

omit [CharP K 3] in
theorem flat_test (h : Q.Monic) (hq : 0 < Q.natDegree) (x : AdjoinRoot (Q^3)) :
    Q^3 ∣ derivative (rep (h.pow 3) x) ↔ derivative (rep (h.pow 3) x) = 0 := by
  refine ⟨fun hd => ?_,fun he => by rw [he];exact dvd_zero _⟩
  by_contra hn
  exact (rep_small (h.pow 3) (by rw [natDegree_pow];omega) x).not_ge
    ((natDegree_le_of_dvd hd hn).trans ((natDegree_derivative_le _).trans (Nat.sub_le _ _)))

theorem wr_test (h : Q.Monic) (hq : 0 < Q.natDegree)
    (hb : IsCoprime B Q) (hh : IsCoprime H Q) (A X : K[X]) :
    Q^3 ∣ wr B (H*X+A) ↔
    derivative (rep (h.pow 3) (line hb hh A (mk (Q^3) X))) = 0 := by
  rw [← flat_test h hq]
  apply wr_flat hb
  rw [← mk_eq_mk,map_add,map_mul,map_mul,mk_leftInverse (h.pow 3),line_spec]

end
end CubicRows
end

section
/- Fiber -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot
variable {K : Type*} [Field K] {Q B H : K[X]} {m : ℕ}

theorem card_V (K : Type*) [Field K] (m : ℕ) :
    Nat.card (degreeLT K m) = Nat.card K ^ m := by
  rw [Nat.card_congr (degreeLTEquiv K m).toEquiv,Nat.card_fun,Nat.card_fin]

def parts (h : Q.Monic) (hm : Q.natDegree < m) (x : degreeLT K m) :
    AdjoinRoot Q × degreeLT K (m - Q.natDegree) :=
  (mk Q x.val, ⟨x.val /ₘ Q, by
    apply mem_degreeLT.mpr
    by_cases hz : x.val = 0
    · simp [hz]
    have hl := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp x.property)
    apply lt_of_le_of_lt degree_le_natDegree
    rw [natDegree_divByMonic _ h]
    exact WithBot.coe_lt_coe.mpr (show x.val.natDegree-Q.natDegree < m-Q.natDegree by omega)⟩)

theorem parts_inj (h : Q.Monic) (hm : Q.natDegree < m) : Function.Injective (parts h hm) := by
  intro x y he
  have hr : x.val %ₘ Q = y.val %ₘ Q := congrArg (rep h) (congrArg Prod.fst he)
  have hd : x.val /ₘ Q = y.val /ₘ Q := congrArg (fun z => z.2.val) he
  apply Subtype.ext
  calc
    x.val = x.val %ₘ Q + Q*(x.val /ₘ Q) := (modByMonic_add_div _ _).symm
    _ = y.val := by rw [hr,hd,modByMonic_add_div]

variable [Finite K]

def partsEquiv (h : Q.Monic) (hm : Q.natDegree < m) :
    degreeLT K m ≃ AdjoinRoot Q × degreeLT K (m - Q.natDegree) := by
  letI : Finite (AdjoinRoot Q) := Finite.of_equiv _ (powerBasisAux' h).equivFun.symm.toEquiv
  letI : Finite (degreeLT K (m-Q.natDegree)) :=
    Finite.of_equiv _ (degreeLTEquiv K _).symm.toEquiv
  refine Equiv.ofBijective (parts h hm) ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨parts_inj _ _,?_⟩)
  rw [Nat.card_prod,card_ring h,card_V,card_V,←pow_add,Nat.add_sub_of_le hm.le]

def filterFst {α β : Type*} (p : α → Prop) :
    {x : α × β // p x.1} ≃ {a // p a} × β where
  toFun x := (⟨x.val.1,x.property⟩, x.val.2)
  invFun x := ⟨(x.1.val,x.2), x.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [CharP K 3]

def solutionEquiv (h : Q.Monic) (hq : 0 < Q.natDegree) (hm : 3*Q.natDegree < m)
    (hb : IsCoprime B Q) (hh : IsCoprime H Q) (A : K[X]) :
    {x : degreeLT K m // Q^3 ∣ wr B (H*x.val + A)} ≃
      Flat h × degreeLT K (m - (Q^3).natDegree) := by
  let e := partsEquiv (h.pow 3) (show (Q^3).natDegree < m by rw [natDegree_pow];omega)
  let f := e.trans (Equiv.prodCongr (line hb hh A) (Equiv.refl _))
  refine Equiv.trans ?_ (filterFst (fun x => derivative (rep (h.pow 3) x) = 0))
  exact f.subtypeEquiv (fun x => wr_test h hq hb hh A x.val)

theorem card_solutions (h : Q.Monic) (hq : 0 < Q.natDegree) (hm : 3*Q.natDegree < m)
    (hb : IsCoprime B Q) (hh : IsCoprime H Q) (A : K[X]) :
    Nat.card {x : degreeLT K m // Q^3 ∣ wr B (H*x.val + A)} =
      Nat.card K ^ (m - 2*Q.natDegree) := by
  rw [Nat.card_congr (solutionEquiv h hq hm hb hh A), Nat.card_prod, card_flat h hq, card_V,
    ←pow_add,natDegree_pow]
  congr 1
  omega

end
end CubicRows
end

section
/- Weights -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K : Type*} [Field K] [CharP K 3] {Q E D P : K[X]} {m : ℕ}

/-- Rows in the frozen equation J C = a E A + h use C₀ + a E x. -/
def critical (a : K) (C₀ E D P x : K[X]) :=
  wr (E*D) ((C₀ + C a * E * x)*P)

def weight (a : K) (C₀ E D P Q x : K[X]) : ℕ :=
  if Q^3 ∣ critical a C₀ E D P x then Nat.card K^(2*Q.natDegree) else 0

theorem wr_translate (B F Z : K[X]) :
    wr B (F + B * Z^3) = wr B F := by
  rw [wr,wr,map_add,derivative_mul,deriv_cube]
  ring

theorem critical_shift (a : K) (C₀ E D P x z : K[X]) :
    critical a C₀ E D P (x+D*P^2*z^3) = critical a C₀ E D P x := by
  have he : (C₀ + C a * E * (x+D*P^2*z^3))*P =
      (C₀ + C a * E*x)*P + (E*D)*(C a * (P*z)^3) := by ring
  rw [critical,critical,he,wr,wr,map_add]
  simp only [derivative_mul,deriv_cube,derivative_C]
  ring

theorem weight_shift (a : K) (C₀ E D P Q x z : K[X]) :
    weight a C₀ E D P Q (x+D*P^2*z^3) = weight a C₀ E D P Q x := by
  simp only [weight,critical_shift]

theorem card_critical [Finite K] (h : Q.Monic) (hq : 0 < Q.natDegree) (hm : 3*Q.natDegree < m)
    (he : IsCoprime E Q) (hd : IsCoprime D Q) (hp : IsCoprime P Q)
    {a : K} (ha : a ≠ 0) (C₀ : K[X]) :
    Nat.card {x : degreeLT K m // Q^3 ∣ critical a C₀ E D P x.val} =
      Nat.card K ^ (m-2*Q.natDegree) := by
  have hu : IsUnit (C a) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
  have hh : IsCoprime (C a * E * P) Q :=
    ((isCoprime_mul_unit_left_left hu E Q).mpr he).mul_left hp
  have heq (x : K[X]) : critical a C₀ E D P x =
      wr (E*D) (C a * E * P * x + C₀*P) := by
    unfold critical
    congr 1
    ring
  simp only [heq]
  exact card_solutions h hq hm (he.mul_left hd) hh _

theorem weight_sum [Finite K] (h : Q.Monic) (hq : 0 < Q.natDegree) (hm : 3*Q.natDegree < m)
    (he : IsCoprime E Q) (hd : IsCoprime D Q) (hp : IsCoprime P Q)
    {a : K} (ha : a ≠ 0) (C₀ : K[X]) [Fintype (degreeLT K m)] :
    ∑ x : degreeLT K m, weight a C₀ E D P Q x.val = Nat.card K ^ m := by
  simp only [weight,←sum_filter,sum_const,smul_eq_mul]
  rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card,card_critical h hq hm he hd hp ha C₀,
    ←pow_add,Nat.sub_add_cancel (by omega)]

end
end CubicRows
end

section
/- Quotient -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot
variable {K : Type*} [Field K] [CharP K 3] {Q E D B : K[X]}

/-- Divide out the forced cube without changing the Wronskian shape. -/
theorem quotient (h : Q.Monic) (hq : 0 < Q.natDegree) (hb : IsCoprime B Q)
    {Y : K[X]} (hy : Q^3 ∣ wr B Y) :
    ∃ L R : K[X], Y = B*R + Q^3*L ∧ R.natDegree < 3*Q.natDegree ∧
      derivative R = 0 ∧ wr B Y = Q^3 * wr B L := by
  let t := (unit_mk hb).unit.mulLeft.symm (mk (Q^3) Y)
  let R := rep (h.pow 3) t
  have hc : Q^3 ∣ Y-B*R := by
    rw [←mk_eq_mk,map_mul]
    have hr : mk (Q^3) R = t := mk_leftInverse (h.pow 3) t
    rw [hr]
    exact ((unit_mk hb).unit.mulLeft.apply_symm_apply _).symm
  have hf : derivative R = 0 := (flat_test h hq t).mp ((wr_flat hb Y R hc).mp hy)
  have hs : R.natDegree < 3*Q.natDegree := by
    have hl := rep_small (h.pow 3) (by rw [natDegree_pow];omega) t
    rw [natDegree_pow] at hl
    exact hl
  obtain ⟨L,hl⟩ := hc
  have he : Y = B*R + Q^3*L := by rw [add_comm];exact sub_eq_iff_eq_add.mp hl
  refine ⟨L,R,he,hs,hf,?_⟩
  rw [he,wr,wr,map_add,derivative_mul,derivative_mul,hf,deriv_cube]
  ring

/-- Target residue modulo E, with the sign and constant of the frozen equation. -/
theorem row_quotient (h : Q.Monic) (hq : 0 < Q.natDegree)
    (he : IsCoprime E Q) (hd : IsCoprime D Q)
    (a : K) (C₀ A₀ P J F x : K[X]) (hr : J*C₀ = C a * E * A₀ + F)
    (hw : Q^3 ∣ critical a C₀ E D P x) :
    ∃ L : K[X], critical a C₀ E D P x = Q^3 * wr (E*D) L ∧
      E ∣ J * Q^3 * L - F * P := by
  obtain ⟨L,R,hR,_,_,hg⟩ := quotient h hq (he.mul_left hd)
    (Y := (C₀ + C a * E * x)*P) hw
  refine ⟨L,hg,⟨C a * (A₀ + J*x)*P - J*D*R,?_⟩⟩
  have hh : F = J*C₀ - C a*E*A₀ := by rw [hr];ring
  rw [hh,mul_assoc J (Q^3),eq_sub_iff_add_eq'.mpr hR.symm]
  ring

end
end CubicRows
end

section
/- ShortClass -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {Q E D P I : K[X]} {m : ℕ}

/-- V is exactly the box in the frozen Goldbach task. -/
def V (K : Type*) [Field K] [Fintype K] (m : ℕ) :=
    (Finset.univ : Finset (Fin m → K)).image
      (fun a => ∑ i : Fin m, Polynomial.C (a i) * (Polynomial.X : Polynomial K) ^ i.val)

omit [CharP K 3] in
theorem V_sum [Fintype (degreeLT K m)] (f : K[X] → ℕ) :
    ∑ x ∈ V K m, f x = ∑ x : degreeLT K m, f x.val := by
  let e := (degreeLTEquiv K m).symm.toEquiv
  have hv (a : Fin m → K) :
      (∑ i : Fin m, C (a i)*X^i.val : K[X]) = (e a).val := by
    simp only [C_mul_X_pow_eq_monomial]
    rfl
  unfold V
  simp_rw [hv]
  rw [sum_image (by intro x _ y _ he;exact e.injective (Subtype.ext he))]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- An affine box allows both a prescribed class mod I and fixed high digits. -/
theorem short_mass (h : Q.Monic) (hq : 0 < Q.natDegree) (hm : 3*Q.natDegree < m)
    (he : IsCoprime E Q) (hd : IsCoprime D Q) (hp : IsCoprime P Q)
    (hi : IsCoprime I Q) {a : K} (ha : a ≠ 0) (C₀ X₀ : K[X]) :
    ∑ x ∈ V K m, weight a C₀ E D P Q (X₀+I*x) = Fintype.card K ^ m := by
  let : Fintype (degreeLT K m) := Fintype.ofEquiv (Fin m → K) (degreeLTEquiv K m).symm.toEquiv
  have hu : IsUnit (C a) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)
  have hh : IsCoprime (C a * E * P * I) Q :=
    (((isCoprime_mul_unit_left_left hu E Q).mpr he).mul_left hp).mul_left hi
  have heq (x : K[X]) : critical a C₀ E D P (X₀+I*x) =
      wr (E*D) (C a*E*P*I*x + (C₀+C a*E*X₀)*P) := by
    unfold critical
    congr 1
    ring
  rw [V_sum (fun x => weight a C₀ E D P Q (X₀+I*x))]
  simp only [weight,heq,←sum_filter,sum_const,smul_eq_mul]
  rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card,
    card_solutions h hq hm (he.mul_left hd) hh _,←pow_add,Nat.sub_add_cancel (by omega),
    Nat.card_eq_fintype_card]

theorem V_mass (h : Q.Monic) (hq : 0 < Q.natDegree) (hm : 3*Q.natDegree < m)
    (he : IsCoprime E Q) (hd : IsCoprime D Q) (hp : IsCoprime P Q)
    {a : K} (ha : a ≠ 0) (C₀ : K[X]) :
    ∑ x ∈ V K m, weight a C₀ E D P Q x = Fintype.card K ^ m := by
  simpa only [one_mul,zero_add] using short_mass h hq hm he hd hp isCoprime_one_left ha C₀ 0

end
end CubicRows
end

section
/- Collision -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K : Type*} [Field K] {L A B C₁ D F E P J : K[X]} {m : ℕ}

/-- In the second moment E varies by Jt, with A fixed. -/
def second (E J D C₁ A P t : K[X]) :=
  wr ((E+J*t)*D) ((C₁+A*t)*P)

/-- In this lemma A includes the frozen scalar a. The coefficient
    of the derivative of t is independent of t. -/
theorem second_residue (hr : J*C₁ = E*A + F) (D P L t z : K[X]) :
    mk L (second E J D C₁ A P (t+L*z)) =
      mk L (second E J D C₁ A P t) - mk L (D*P*F*derivative L*z) := by
  have hf : F = J*C₁ - E*A := by rw [hr];ring
  rw [hf]
  simp only [second,wr,derivative_mul,map_add,map_mul,map_sub,mk_self,zero_mul,add_zero]
  ring

theorem second_unique (hr : J*C₁ = E*A + F)
    (hc : IsCoprime (D*P*F*derivative L) L)
    {x y : K[X]} (hx : L ∣ second E J D C₁ A P x)
    (hy : L ∣ second E J D C₁ A P y) (he : mk L x = mk L y) :
    mk (L^2) x = mk (L^2) y := by
  obtain ⟨z,hz⟩ := mk_eq_mk.mp he
  have hx' := mk_eq_zero.mpr hx
  rw [show x = y+L*z by rw [add_comm];exact sub_eq_iff_eq_add.mp hz,
    second_residue hr, mk_eq_zero.mpr hy,zero_sub,neg_eq_zero] at hx'
  have h : L ∣ z := hc.symm.dvd_of_dvd_mul_left (mk_eq_zero.mp hx')
  rw [mk_eq_mk,hz,pow_two]
  exact mul_dvd_mul_left L h

theorem second_count [Finite K] (hr : J*C₁ = E*A + F)
    (hc : IsCoprime (D*P*F*derivative L) L) (hl : L.Monic)
    (hm : 2*L.natDegree < m) :
    Nat.card {x : degreeLT K m // L ∣ second E J D C₁ A P x.val} ≤
      Nat.card K ^ (m - L.natDegree) := by
  let S := {x : degreeLT K m // L ∣ second E J D C₁ A P x.val}
  let T := AdjoinRoot L × degreeLT K (m - (L^2).natDegree)
  have hh : (L^2).natDegree < m := by rw [natDegree_pow];omega
  let f : S → T := fun x => (mk L x.val.val,(parts (hl.pow 2) hh x.val).2)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply parts_inj (hl.pow 2) hh
    exact Prod.ext (second_unique hr hc x.property y.property (congrArg Prod.fst he))
      (congrArg (fun w : T => w.2) he)
  let : Finite (AdjoinRoot L) := Finite.of_equiv _ (powerBasisAux' hl).equivFun.symm.toEquiv
  let : Finite (degreeLT K (m-(L^2).natDegree)) :=
    Finite.of_equiv _ (degreeLTEquiv K _).symm.toEquiv
  refine (Nat.card_le_card_of_injective f hi).trans_eq ?_
  unfold T
  rw [Nat.card_prod,card_ring hl,card_V,←pow_add,natDegree_pow]
  congr 1
  omega
end
end CubicRows
end

section
/- Wedge -/
namespace CubicRows

/-- Degree margins of the official cubic row problem. -/
structure Range (δ : ℝ) (n u v : ℕ) : Prop where
  positive : 0 < δ
  order : u ≤ v
  cap : 2*v ≤ n
  sep : n ≤ (v-u)^2
  rows : δ*n ≤ ((n-u-v : ℕ) : ℝ)
  slope : 5*(v:ℝ)+δ*n ≤ 2*(n:ℝ)+u

theorem slope_iff {n u v : ℕ} (ho : u ≤ v) (hc : 2*v ≤ n) (δ : ℝ) :
    5*(v:ℝ)+δ*n ≤ 2*(n:ℝ)+u ↔
      3*((v-u:ℕ):ℝ)+δ*n ≤ 2*((n-u-v:ℕ):ℝ) := by
  rw [Nat.cast_sub ho,Nat.cast_sub (show v ≤ n-u by omega),Nat.cast_sub (show u ≤ n by omega)]
  constructor <;> intro h <;> linarith

/-- The separation entering the analytic large-interval case. -/
theorem integral_margin {n u v a : ℕ} {δ : ℝ} (r : Range δ n u v)
    (h : (30000:ℝ)*a ≤ δ*n) :
    30000*a ≤ n-u-v ∧ 3*(v-u)+30000*a ≤ 2*(n-u-v) := by
  constructor
  · exact_mod_cast h.trans r.rows
  · have e := (slope_iff r.order r.cap δ).mp r.slope
    have h' : 3*((v-u:ℕ):ℝ)+30000*a ≤ 2*((n-u-v:ℕ):ℝ) := by linarith
    exact_mod_cast h'

/-- These constraints are used by Wide.Choice in FfsumOdd.WideRow for p=3. -/
structure Slots (m Δ a r : ℕ) : Prop where
  cap : r < Δ
  many : 1000*a ≤ r
  low : 2*r+90*a ≤ m
  high : m ≤ 2*r+93*a

theorem split {m Δ a : ℕ} (ha : 1 ≤ a) (h0 : 30000*a ≤ m)
    (h3 : 3*Δ+30000*a ≤ 2*m) :
    2*Δ+90*a ≤ m ∨ ∃ r, Slots m Δ a r ∧
      (let τ := Δ-r+100*a
       2*τ+9000*a ≤ Δ ∧ 6*τ+27000*a ≤ m ∧ 3*τ+13000*a ≤ r) := by
  by_cases h : 2*Δ+90*a ≤ m
  · exact Or.inl h
  let r := (m-90*a)/2
  right
  refine ⟨r,⟨by omega,by omega,by omega,by omega⟩,?_⟩
  dsimp
  omega

/-- Direct specialization of the old characteristic-at-least-five rank cut fails. -/
theorem no_old_rank_cut {G τ a : ℕ} (ha : 0 < a) :
    ¬ 3*G+τ+20*a ≤ 3*G := by omega

theorem no_old_span {b D τ a x : ℕ} (ha : 0 < a) :
    ¬ (b+2*D+τ+50*a ≤ x ∧ x+2*D+τ+50*a ≤ b+3*D) := by omega

end CubicRows
end

section
/- Savings -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {L A C₁ D F E P J : K[X]} {m ℓ g : ℕ}

/-- The upper bound holds on every translate, in particular for monic t. -/
theorem weighted_hit (hr : J*C₁ = E*A + F)
    (hc : IsCoprime (D*P*F*derivative L) L) (hl : L.Monic)
    (hm : 2*L.natDegree < m) (hg : 2*ℓ+g ≤ L.natDegree)
    (z : K[X]) (W : K[X] → ℕ) (hw : ∀ t, W t ≤ Fintype.card K ^ (2*ℓ)) :
    (∑ x ∈ V K m, if L ∣ second E J D C₁ A P (z+x) then W (z+x) else 0)
      * Fintype.card K ^ g ≤ Fintype.card K ^ m := by
  let : Fintype (degreeLT K m) := Fintype.ofEquiv _ (degreeLTEquiv K m).symm.toEquiv
  have hr' : J*(C₁+A*z) = (E+J*z)*A + F := by
    rw [mul_add,hr]
    ring
  have ht (x : K[X]) : second E J D C₁ A P (z+x) =
      second (E+J*z) J D (C₁+A*z) A P x := by
    simp only [second,mul_add,add_assoc]
  have hb := second_count hr' hc hl hm
  let T := univ.filter (fun x : degreeLT K m => L ∣ second (E+J*z) J D (C₁+A*z) A P x.val)
  have ht' : T.card ≤ Fintype.card K ^ (m - L.natDegree) := by
    unfold T
    rw [←Fintype.card_subtype,← Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]
    exact hb
  rw [V_sum (fun x => if L ∣ second E J D C₁ A P (z+x) then W (z+x) else 0)]
  simp only [ht,←sum_filter]
  calc
    _ ≤ (∑ _x ∈ T, Fintype.card K ^ (2*ℓ)) * Fintype.card K ^ g :=
      Nat.mul_le_mul_right _ (sum_le_sum fun x _ => hw _)
    _ ≤ Fintype.card K ^ (m - L.natDegree) * Fintype.card K ^ (2*ℓ) * Fintype.card K ^ g := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht')
    _ ≤ _ := by
      rw [← pow_add,←pow_add]
      exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

/-- The extra degree room permits a direct use of the full weight cap.
    No mean over Q is required in this collision estimate. -/
theorem divisor_window {m Δ a r : ℕ} (ha : 1 ≤ a) (hc : Slots m Δ a r)
    (hs : 3*(Δ-r+100*a)+13000*a ≤ r) :
    let ℓ := Δ-r+100*a
    ∀ t : ℕ, 2*ℓ + 100*a ≤ t → t ≤ 2*ℓ + 200*a → 2*t + 1000*a < Δ := by
  have := hc.cap
  dsimp
  intro t _ _
  omega
end
end CubicRows
end

section
/- Pack -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical

theorem greedy {α : Type*} (w : α → ℕ) (t k : ℕ) (S : Finset α)
    (h : ∀ i ∈ S, w i ≤ k) (hl : t ≤ ∑ i ∈ S, w i) :
    ∃ T ⊆ S, t ≤ ∑ i ∈ T, w i ∧ (∑ i ∈ T, w i) ≤ t+k := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅,Subset.rfl,hl, by simp⟩
  | @insert i S hi ih =>
    rw [sum_insert hi] at hl
    by_cases h' : t ≤ ∑ j ∈ S, w j
    · obtain ⟨T,ht,ha,hb⟩ := ih (fun j hj => h j (mem_insert_of_mem hj)) h'
      exact ⟨T,ht.trans (subset_insert _ _),ha,hb⟩
    · refine ⟨insert i S,Subset.rfl,?_,?_⟩
      · rw [sum_insert hi]; exact hl
      · have := h i (mem_insert_self _ _)
        rw [sum_insert hi]
        omega

variable {K : Type*} [Field K] {L A C₁ D F E P J Y : K[X]} {m Δ a r : ℕ}

theorem deriv_sub {B : K[X]} (h : IsCoprime (derivative B) B) (hd : L ∣ B) :
    IsCoprime (derivative L) L := by
  obtain ⟨R,rfl⟩ := hd
  rw [derivative_mul] at h
  exact h.of_mul_right_left.of_add_mul_left_left.of_mul_left_left

/-- Once regularity yields enough small simple factors, extract a divisor
    simultaneously for all translations and all weights under the cubic cap. -/
theorem packed_hit [Fintype K] (hr : J*C₁ = E*A + F)
    (ha : 1 ≤ a) (hc : Slots m Δ a r) (hs : 3*(Δ-r+100*a)+13000*a ≤ r)
    (S : Finset K[X]) (hS : ∀ p ∈ S, p.Monic ∧ p.natDegree ≤ 100*a)
    (hy : (∏ p ∈ S, p) ∣ Y) (hd : IsCoprime (D*P*F) (∏ p ∈ S, p))
    (hf : IsCoprime (derivative (∏ p ∈ S, p)) (∏ p ∈ S, p))
    (ht : 2*(Δ-r+100*a) + 100*a ≤ ∑ p ∈ S, p.natDegree) :
    ∃ L : K[X], L ∣ Y ∧ L.Monic ∧ 2*L.natDegree < Δ ∧
      2*(Δ-r+100*a) + 100*a ≤ L.natDegree ∧
      ∀ (z : K[X]) (W : K[X] → ℕ), (∀ t, W t ≤ Fintype.card K ^ (2*(Δ-r+100*a))) →
      (∑ x ∈ V K Δ, if L ∣ second E J D C₁ A P (z+x) then W (z+x) else 0)
        * Fintype.card K ^ (100*a) ≤ Fintype.card K ^ Δ := by
  obtain ⟨T,hT,hl,hu⟩ := greedy natDegree _ (100*a) S (fun i hi => (hS i hi).2) ht
  let L := ∏ p ∈ T, p
  have hn : L.natDegree = ∑ p ∈ T, p.natDegree :=
    natDegree_prod T id (fun p hp => (hS p (hT hp)).1.ne_zero)
  have hm : L.Monic := monic_prod_of_monic T id (fun p hp => (hS p (hT hp)).1)
  have hdv : L ∣ ∏ p ∈ S, p := prod_dvd_prod_of_subset T S id hT
  rw [←hn] at hl hu
  have hw := divisor_window ha hc hs L.natDegree hl (by omega)
  have hΔ : 2*L.natDegree < Δ := by omega
  refine ⟨L,hdv.trans hy,hm,hΔ,hl,?_⟩
  intro z W hw'
  exact weighted_hit hr ((hd.of_isCoprime_of_dvd_right hdv).mul_left (deriv_sub hf hdv))
    hm hΔ hl z W hw'
end
end CubicRows
end

section
/- Avoid -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] {L A C₁ D F E P J Y : K[X]} {m Δ a r N : ℕ}

theorem avoid (S : Finset K[X]) (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p)
    (hn : F ≠ 0) :
    ∃ T ⊆ S, IsCoprime F (∏ p ∈ T, p) ∧
      ∑ p ∈ S, p.natDegree ≤ F.natDegree + ∑ p ∈ T, p.natDegree := by
  let B := S.filter (fun p => p ∣ F)
  have hb : (∏ p ∈ B, p) ∣ F := by
    refine Finset.prod_dvd_of_coprime (s := id) ?_ (fun p hp => (mem_filter.mp hp).2)
    intro p hp q hq hpq
    have hp' := hS p (mem_filter.mp hp).1
    have hq' := hS q (mem_filter.mp hq).1
    apply hp'.2.coprime_iff_not_dvd.mpr
    intro hd
    exact hpq (eq_of_monic_of_associated hp'.1 hq'.1 (hp'.2.associated_of_dvd hq'.2 hd))
  have hl := natDegree_le_of_dvd hb hn
  rw [natDegree_prod B _ (fun p hp => (hS p (mem_filter.mp hp).1).1.ne_zero)] at hl
  refine ⟨S.filter (fun p => ¬p ∣ F),filter_subset _ _,?_,?_⟩
  · refine IsCoprime.prod_right ?_
    intro p hp
    have h := mem_filter.mp hp
    exact ((hS p h.1).2.coprime_iff_not_dvd.mpr h.2).symm
  · rw [←sum_filter_add_sum_filter_not S (fun p => p ∣ F) natDegree]
    exact Nat.add_le_add_right hl _

/-- The degree hypothesis is phrased before removing any factors of F.
    Here Y is the critical polynomial after dividing by Q³. -/
theorem regular_hit [Fintype K] (hr : J*C₁ = E*A + F) (hn : F ≠ 0) (hF : F.natDegree ≤ N)
    (ha : 1 ≤ a) (hc : Slots m Δ a r) (hs : 3*(Δ-r+100*a)+13000*a ≤ r)
    (S : Finset K[X]) (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p ∧ p.natDegree ≤ 100*a)
    (hy : (∏ p ∈ S, p) ∣ Y) (hd : IsCoprime (D*P) Y)
    (hf : IsCoprime (derivative (∏ p ∈ S, p)) (∏ p ∈ S, p))
    (ht : N+Δ+r ≤ (∑ p ∈ S, p.natDegree) + 4*(Δ-r+100*a) + 100*a) :
    ∃ L : K[X], L ∣ Y ∧ L.Monic ∧ 2*L.natDegree < Δ ∧
      2*(Δ-r+100*a) + 100*a ≤ L.natDegree ∧
      ∀ (z : K[X]) (W : K[X] → ℕ), (∀ t, W t ≤ Fintype.card K ^ (2*(Δ-r+100*a))) →
      (∑ x ∈ V K Δ, if L ∣ second E J D C₁ A P (z+x) then W (z+x) else 0)
        * Fintype.card K ^ (100*a) ≤ Fintype.card K ^ Δ := by
  obtain ⟨T,hT,hcT,htT⟩ := avoid S (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩) hn
  have hv : (∏ p ∈ T, p) ∣ ∏ p ∈ S, p := prod_dvd_prod_of_subset T S id hT
  have hu := hv.trans hy
  refine packed_hit hr ha hc hs T (fun p hp => ?_) hu
    ((hd.of_isCoprime_of_dvd_right hu).mul_left hcT) (deriv_sub hf hv) ?_
  · exact ⟨(hS p (hT hp)).1, (hS p (hT hp)).2.2⟩
  · have := hc.cap
    omega
end
end CubicRows
end

section
/- Smooth -/
namespace CubicRows
noncomputable section
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {Y : K[X]} {a t : ℕ}

/-- The only assumptions on the critical quotient in the factor extraction.
    The length and failure measure of this regularity cut are separate questions. -/
structure Regular (Y : K[X]) (a t : ℕ) : Prop where
  nz : Y ≠ 0
  smooth : ∀ p : K[X], p.Monic → Irreducible p → p ∣ Y → p.natDegree ≤ a
  squares : ∀ R : K[X], R^2 ∣ Y → R.natDegree ≤ t

theorem simple_factors (hy : Regular Y a t) :
    ∃ T : Finset K[X], (∀ p ∈ T, p.Monic ∧ Irreducible p ∧ p.natDegree ≤ a) ∧
      (∏ p ∈ T, p) ∣ Y ∧ IsCoprime (derivative Y) (∏ p ∈ T, p) ∧
      Y.natDegree ≤ (∑ p ∈ T, p.natDegree) + 3*t := by
  obtain ⟨R,G,he,hg⟩ := exists_sq_mul_squarefree Y
  have hr : R ≠ 0 := by intro hz;apply hy.nz;rw [←he,hz];simp
  have hg0 : G ≠ 0 := hg.ne_zero
  have hdd : G ∣ Y := he ▸ dvd_mul_left _ _
  have hrr : R.natDegree ≤ t := hy.squares R (by rw [←he];exact dvd_mul_right _ _)
  let S : Finset K[X] := ⟨normalizedFactors G,(squarefree_iff_nodup_normalizedFactors hg0).mp hg⟩
  have hp : ∏ p ∈ S, p = normalize G := by
    change (S.val.map id).prod = normalize G
    rw [Multiset.map_id]
    exact prod_normalizedFactors_eq hg0
  have hs (p : K[X]) (h : p ∈ S) : p.Monic ∧ Irreducible p := by
    have hm : p ∈ normalizedFactors G := h
    have hi := irreducible_of_normalized_factor p hm
    exact ⟨(normalize_eq_self_iff_monic hi.ne_zero).mp (normalize_normalized_factor p hm),hi⟩
  have hds : (∏ p ∈ S, p) ∣ G := by rw [hp]; exact (normalize_associated G).dvd
  have hdg : G.natDegree = ∑ p ∈ S, p.natDegree := by
    rw [←natDegree_prod S (fun p => p) (fun p h => (hs p h).1.ne_zero)]
    change G.natDegree = (∏ p ∈ S, p).natDegree
    rw [hp,natDegree_normalize]
  obtain ⟨T,ht,hc,htd⟩ := avoid S hs hr
  have hd := (prod_dvd_prod_of_subset T S id ht).trans hds
  refine ⟨T,?_,hd.trans hdd,?_,?_⟩
  · intro p h
    obtain ⟨hm,hi⟩ := hs p (ht h)
    exact ⟨hm,hi,hy.smooth p hm hi ((dvd_prod_of_mem id h).trans (hd.trans hdd))⟩
  · have hgc : IsCoprime G (derivative G) := PerfectField.separable_iff_squarefree.mpr hg
    have hcd := hc.pow_left (m := 2) |>.mul_left (hgc.symm.of_isCoprime_of_dvd_right hd)
    obtain ⟨Z,hz⟩ := hd
    rw [←he,derivative_mul]
    conv_lhs => lhs;rhs;rw [hz]
    rw [mul_comm _ Z,←mul_assoc (derivative (R^2)),add_comm]
    exact hcd.add_mul_right_left _
  · rw [←he,natDegree_mul (pow_ne_zero _ hr) hg0,natDegree_pow,hdg]
    omega
end
end CubicRows
end

section
/- Lift -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot
variable {K : Type*} [Field K] [CharP K 3] {Y B L : K[X]}

theorem third_zero (f : K[X]) : derivative (derivative (derivative f)) = 0 := by
  ext n
  rw [coeff_zero,coeff_derivative,coeff_derivative,coeff_derivative]
  have h : 3 ∣ n+1 ∨ 3 ∣ n+1+1 ∨ 3 ∣ n+1+1+1 := by omega
  push_cast
  rcases h with h|h|h <;> have hh := (CharP.cast_eq_zero_iff K 3 _).mpr h <;> push_cast at hh <;> rw [hh,mul_zero] <;> simp

theorem polar (B Y : K[X]) : B * wr B Y = derivative (B^2 * Y) := by
  rw [wr,pow_two,derivative_mul,derivative_mul]
  have h : (3 : K[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero K[X] 3
  linear_combination -(B * derivative B * Y) * h

theorem lift_square (h : IsCoprime (derivative L) L) (hd : L^2 ∣ derivative Y) :
    L^3 ∣ derivative Y := by
  obtain ⟨Z,hZ⟩ := hd
  have h3 := third_zero Y
  rw [hZ,pow_two] at h3
  simp only [derivative_mul,map_add] at h3
  have hL : L ∣ 2 * (derivative L)^2 * Z := by
    rw [←mk_eq_zero]
    apply_fun mk L at h3
    simp only [map_add,map_mul,mk_self,zero_mul,mul_zero,map_zero,zero_add,add_zero] at h3
    rw [map_mul,map_mul,map_ofNat,map_pow]
    linear_combination h3
  have hu : IsUnit (2:K[X]) := by
    have he : (3 : K[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero K[X] 3
    refine isUnit_iff_exists_inv.mpr ⟨2,?_⟩
    linear_combination he
  have hZ' := h.symm.pow_right.dvd_of_dvd_mul_left (hu.dvd_mul_left.mp
    (show L ∣ 2*((derivative L)^2*Z) by rwa [←mul_assoc]))
  rw [hZ,pow_succ]
  exact mul_dvd_mul_left _ hZ'

theorem critical_lift (hb : IsCoprime B L) (h : IsCoprime (derivative L) L)
    (hd : L^2 ∣ wr B Y) : L^3 ∣ wr B Y := by
  have hh := dvd_mul_of_dvd_right hd B
  rw [polar] at hh
  have hc := lift_square h hh
  rw [←polar] at hc
  exact hb.symm.pow_left.dvd_of_dvd_mul_left hc
end
end CubicRows
end

section
/- SquareMass -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3]
  {L Q E D P I : K[X]} {m : ℕ}

theorem square_mass_point (hq : Q.Monic) (hl : L.Monic) (hs : Squarefree L)
    (he : IsCoprime (E*D) L) (hc : IsCoprime Q L)
    (a : K) (C₀ P x : K[X]) :
    (if L^2 ∣ critical a C₀ E D P x then weight a C₀ E D P Q x else 0)
      * Fintype.card K ^ (2 * L.natDegree) = weight a C₀ E D P (Q*L) x := by
  have hd : IsCoprime L (derivative L) := PerfectField.separable_iff_squarefree.mpr hs
  have hiff : (Q*L)^3 ∣ critical a C₀ E D P x ↔
      Q^3 ∣ critical a C₀ E D P x ∧ L^2 ∣ critical a C₀ E D P x := by
    rw [mul_pow]
    constructor
    · intro h
      exact ⟨(dvd_mul_right _ _).trans h,
        ((pow_dvd_pow L (show 2 ≤ 3 by decide)).trans (dvd_mul_left _ _)).trans h⟩
    · rintro ⟨h1,h2⟩
      exact hc.pow_left.pow_right.mul_dvd h1 (critical_lift he hd.symm h2)
  unfold weight
  rw [hiff,natDegree_mul hq.ne_zero hl.ne_zero,mul_add,pow_add,Nat.card_eq_fintype_card]
  split_ifs <;> simp_all

/-- Exact loss to a prescribed squarefree modulus, uniformly on short classes. -/
theorem square_mass (hq : Q.Monic) (hl : L.Monic) (hs : Squarefree L)
    (hc : IsCoprime Q L) (hq0 : 0 < Q.natDegree)
    (hm : 3*(Q.natDegree+L.natDegree) < m)
    (he : IsCoprime E (Q*L)) (hd : IsCoprime D (Q*L)) (hp : IsCoprime P (Q*L))
    (hi : IsCoprime I (Q*L)) {a : K} (ha : a ≠ 0) (C₀ X₀ : K[X]) :
    (∑ x ∈ V K m, if L^2 ∣ critical a C₀ E D P (X₀+I*x) then
      weight a C₀ E D P Q (X₀+I*x) else 0) * Fintype.card K ^ (2*L.natDegree) =
      Fintype.card K ^ m := by
  rw [sum_mul]
  have h := (he.mul_left hd).of_mul_right_right
  simp_rw [square_mass_point hq hl hs h hc]
  have hg := natDegree_mul hq.ne_zero hl.ne_zero
  exact short_mass (hq.mul hl) (by omega) (by omega) he hd hp hi ha _ _
end
end CubicRows
end

section
/- Union -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {L Q E D P I : K[X]} {m d : ℕ}

theorem monic_cap (S : Finset K[X]) (hs : ∀ p ∈ S, p.Monic ∧ p.natDegree = d) :
    S.card ≤ Fintype.card K ^ d := by
  let f : S → degreeLT K d := fun x => ⟨x.val-X^d, by
    obtain ⟨hm,hd⟩ := hs x.val x.property
    have he := degree_eq_natDegree hm.ne_zero
    rw [hd] at he
    apply mem_degreeLT.mpr
    exact (degree_sub_lt_left (he.trans (degree_X_pow d).symm)
      hm.ne_zero (hm.trans (monic_X_pow d).symm)).trans_eq he⟩
  have hf : Function.Injective f := by
    intro x y h
    have he : x.val-X^d = y.val-X^d := congrArg Subtype.val h
    exact Subtype.ext (sub_left_injective he)
  let : Finite (degreeLT K d) := Finite.of_equiv _ (degreeLTEquiv K d).symm.toEquiv
  have h := Nat.card_le_card_of_injective f hf
  rwa [card_V,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe] at h

theorem union_mass {α β : Type*} (S : Finset α) (T : Finset β) (W : β → ℕ)
    (p : α → β → Prop) {M q : ℕ} (hq : 0 < q)
    (hc : S.card ≤ q) (h : ∀ s ∈ S, (∑ x ∈ T, if p s x then W x else 0)* (q*q) = M) :
    (∑ x ∈ T, if ∃ s ∈ S, p s x then W x else 0)*q ≤ M := by
  have he (x : β) : (if ∃ s ∈ S, p s x then W x else 0) ≤
      ∑ s ∈ S, if p s x then W x else 0 := by
    split
    · next hx =>
      obtain ⟨s,hs,hp⟩ := hx
      exact (ite_eq_left hp : (if p s x then W x else 0) = W x).symm.le.trans
        (single_le_sum (f := fun a => if p a x then W x else 0) (fun _ _ => Nat.zero_le _) hs)
    · exact Nat.zero_le _
  apply (Nat.mul_le_mul_right_iff hq).mp
  rw [mul_assoc]
  refine (Nat.mul_le_mul_right _ (sum_le_sum fun x (_ : x ∈ T) => he x)).trans ?_
  rw [sum_comm,sum_mul,sum_congr rfl h,sum_const,smul_eq_mul,mul_comm M]
  exact Nat.mul_le_mul_right _ hc

variable [CharP K 3]

theorem square_union (hq : Q.Monic) (hq0 : 0 < Q.natDegree)
    (hm : 3*(Q.natDegree+d) < m) (S : Finset K[X])
    (hs : ∀ L ∈ S, L.Monic ∧ L.natDegree = d ∧ Squarefree L ∧ IsCoprime Q L ∧
      IsCoprime E (Q*L) ∧ IsCoprime D (Q*L) ∧ IsCoprime P (Q*L) ∧ IsCoprime I (Q*L))
    {a : K} (ha : a ≠ 0) (C₀ X₀ : K[X]) :
    (∑ x ∈ V K m, if ∃ L ∈ S, L^2 ∣ critical a C₀ E D P (X₀+I*x) then
      weight a C₀ E D P Q (X₀+I*x) else 0) * Fintype.card K ^ d ≤ Fintype.card K ^ m := by
  refine union_mass S (V K m) (fun x => weight a C₀ E D P Q (X₀+I*x))
    (fun L x => L^2 ∣ critical a C₀ E D P (X₀+I*x)) (pow_pos Fintype.card_pos _)
    (monic_cap S (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)) ?_
  intro L hL
  obtain ⟨hl,rfl,hf,hc,he,hd,hp,hi⟩ := hs L hL
  simpa only [two_mul,pow_add] using square_mass hq hl hf hc hq0 hm he hd hp hi ha C₀ X₀

end
end CubicRows
end

section
/- Repeated -/
namespace CubicRows
noncomputable section
open Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {R B Z : K[X]}

/-- Turn an arbitrary square divisor into a cube divisor of controlled degree.
    Repeated factors are allowed in both R and U. -/
theorem compress (hn : wr B Z ≠ 0) (hb : IsCoprime B (wr B Z)) (hR : R^2 ∣ wr B Z) :
    ∃ U : K[X], U.Monic ∧ U^3 ∣ wr B Z ∧ R.natDegree ≤ 2*U.natDegree := by
  obtain ⟨H,G,hg,hs⟩ := exists_sq_mul_squarefree R
  have hr : R ≠ 0 := by intro he;apply hn;simpa [he] using hR
  have hh : H ≠ 0 := by intro he;apply hr;rw [←hg,he];simp
  have hnG := hs.ne_zero
  have hd : G^2 ∣ wr B Z := (pow_dvd_pow_of_dvd (show G ∣ R by rw [←hg];exact dvd_mul_left _ _) 2).trans hR
  have hB : IsCoprime B G :=
    hb.of_isCoprime_of_dvd_right ((dvd_pow_self G (by decide : 2 ≠ 0)).trans hd)
  have hs' : IsCoprime G (derivative G) := PerfectField.separable_iff_squarefree.mpr hs
  have h3 := critical_lift hB hs'.symm hd
  obtain ⟨T,ht⟩ := hR
  have he : wr B Z = G^2*(H^4*T) := by rw [ht,←hg];ring
  rw [he,pow_succ G 2,mul_dvd_mul_iff_left (pow_ne_zero _ hnG)] at h3
  have hd' : G ∣ H*T := by
    apply (hs.dvd_pow_iff_dvd (by decide : 4 ≠ 0)).mp
    rw [mul_pow]
    exact h3.trans (mul_dvd_mul_left _ (dvd_pow_self _ (by decide : 4 ≠ 0)))
  refine ⟨normalize (H*G),monic_normalize (mul_ne_zero hh hnG),?_,?_⟩
  · apply (pow_dvd_pow_of_dvd (normalize_associated (H*G)).dvd 3).trans
    obtain ⟨W,hW⟩ := hd'
    refine ⟨W,?_⟩
    rw [he]
    linear_combination (G^2*H^3) * hW
  · rw [natDegree_normalize,←hg,natDegree_mul hh hnG,
      natDegree_mul (pow_ne_zero _ hh) hnG,natDegree_pow]
    omega
end
end CubicRows
end

section
/- Trim -/
namespace CubicRows
noncomputable section
open Polynomial
open scoped Classical
variable {K : Type*} [Field K] {Y U R Q E D P : K[X]} {a b : ℕ}

theorem trim (hu : U ≠ 0) (hs : ∀ p : K[X], p.Monic → Irreducible p → p ∣ U → p.natDegree ≤ a)
    (hb : b ≤ U.natDegree) :
    ∃ L : K[X], L.Monic ∧ L ∣ U ∧ b ≤ L.natDegree ∧ L.natDegree ≤ b+a := by
  induction he : U.natDegree using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases hl : U.natDegree ≤ b+a
    · exact ⟨normalize U,monic_normalize hu,(normalize_associated U).dvd,by rwa [natDegree_normalize],
        by rwa [natDegree_normalize]⟩
    obtain ⟨p,hm,hi,V,hv⟩ := exists_monic_irreducible_factor U
      (fun h => hl (by rw [natDegree_eq_zero_of_isUnit h];omega))
    have hp := hs p hm hi ⟨V,hv⟩
    have h0 := hm.natDegree_pos_of_not_isUnit hi.not_isUnit
    have hn : V ≠ 0 := by intro hz;apply hu;rw [hv,hz,mul_zero]
    have hvd : V ∣ U := by rw [hv];exact dvd_mul_left _ _
    have hn' : U.natDegree = p.natDegree + V.natDegree := by rw [hv,natDegree_mul hm.ne_zero hn]
    obtain ⟨L,hL,hV,hl',hu'⟩ := ih V.natDegree (by omega) hn
      (fun q hq hq' hd => hs q hq hq' (hd.trans hvd)) (by omega) rfl
    exact ⟨L,hL,hV.trans hvd,hl',hu'⟩

variable [Fintype K] [CharP K 3]

theorem detect (hq : Q.Monic) (hq0 : 0 < Q.natDegree)
    (he : IsCoprime E Q) (hd : IsCoprime D Q)
    {c : K} {C₀ x : K[X]} (hy : critical c C₀ E D P x = Q^3 * Y)
    (hn : Y ≠ 0) (hc : IsCoprime (E*D*P) Y)
    (hs : ∀ p : K[X], p.Monic → Irreducible p → p ∣ Y → p.natDegree ≤ a)
    (hr : R^2 ∣ Y) (hb : 2*b ≤ R.natDegree) :
    ∃ L : K[X], L.Monic ∧ (Q*L)^3 ∣ critical c C₀ E D P x ∧ IsCoprime (E*D*P) L ∧
      b ≤ L.natDegree ∧ L.natDegree ≤ b+a := by
  obtain ⟨Z,_,_,_,_,hz⟩ := quotient hq hq0 (he.mul_left hd) (Y := (C₀+C c*E*x)*P) ⟨Y,hy⟩
  have h : Y = wr (E*D) Z := mul_left_cancel₀ (pow_ne_zero 3 hq.ne_zero) (hy.symm.trans hz)
  subst Y
  obtain ⟨U,hu,hdU,hh⟩ := compress hn hc.of_mul_left_left hr
  have hdu := (dvd_pow_self U (by decide : 3 ≠ 0)).trans hdU
  obtain ⟨L,hm,hl,hl',hl''⟩ := trim (b := b) hu.ne_zero
    (fun p hp hi h => hs p hp hi (h.trans hdu)) (by omega)
  refine ⟨L,hm,?_,hc.of_isCoprime_of_dvd_right (hl.trans hdu),hl',hl''⟩
  rw [hy,mul_pow]
  exact mul_dvd_mul_left _ ((pow_dvd_pow_of_dvd hl 3).trans hdU)
end
end CubicRows
end

section
/- CubeMass -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {Q L E D P : K[X]} {m d : ℕ}

def M (K : Type*) [Field K] [Fintype K] (d : ℕ) :=
  (V K d).image fun x => (Polynomial.X : K[X]) ^ d + x

theorem V_mem (x : K[X]) (hx : x.degree < d) : x ∈ V K d := by
  let e := degreeLTEquiv K d
  let y : degreeLT K d := ⟨x,mem_degreeLT.mpr hx⟩
  refine mem_image.mpr ⟨e y,mem_univ _,?_⟩
  simp only [C_mul_X_pow_eq_monomial]
  exact congrArg Subtype.val (e.symm_apply_apply y)

theorem M_mem (hl : L.Monic) : L ∈ M K L.natDegree := by
  have he := degree_eq_natDegree hl.ne_zero
  have h := degree_sub_lt_left (he.trans (degree_X_pow L.natDegree).symm) hl.ne_zero
      (hl.trans (monic_X_pow L.natDegree).symm)
  exact mem_image.mpr ⟨_,V_mem _ (h.trans_eq he),add_sub_cancel _ _⟩

variable [CharP K 3]

theorem cube_mass (hq : Q.Monic) (hl : L.Monic) (hq0 : 0 < Q.natDegree)
    (hm : 3*(Q.natDegree+L.natDegree) < m)
    (he : IsCoprime E (Q*L)) (hd : IsCoprime D (Q*L)) (hp : IsCoprime P (Q*L))
    {a : K} (ha : a ≠ 0) (C₀ : K[X]) :
    (∑ x ∈ V K m, if (Q*L)^3 ∣ critical a C₀ E D P x then
      weight a C₀ E D P Q x else 0) * Fintype.card K ^ (2*L.natDegree) =
      Fintype.card K ^ m := by
  have hg := natDegree_mul hq.ne_zero hl.ne_zero
  rw [←V_mass (m := m) (hq.mul hl) (by omega) (by omega) he hd hp ha C₀,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  unfold weight
  rw [hg,mul_add,pow_add,Nat.card_eq_fintype_card]
  by_cases h : (Q*L)^3 ∣ critical a C₀ E D P x
  · have h' := (pow_dvd_pow_of_dvd (dvd_mul_right Q L) 3).trans h
    simp only [h,h',ite_true]
  · simp only [h,ite_false,zero_mul]

def candidates (E D P : K[X]) (d : ℕ) :=
  (M K d).filter fun L => L.Monic ∧ L.natDegree = d ∧ IsCoprime (E*D*P) L

theorem cube_union (hq : Q.Monic) (hq0 : 0 < Q.natDegree)
    (hm : 3*(Q.natDegree+d) < m) (hc : IsCoprime (E*D*P) Q)
    {a : K} (ha : a ≠ 0) (C₀ : K[X]) :
    (∑ x ∈ V K m, if ∃ L ∈ candidates E D P d, (Q*L)^3 ∣ critical a C₀ E D P x then
      weight a C₀ E D P Q x else 0) * Fintype.card K ^ d ≤ Fintype.card K ^ m := by
  refine union_mass (candidates E D P d) (V K m) (fun x => weight a C₀ E D P Q x)
    (fun L x => (Q*L)^3 ∣ critical a C₀ E D P x) (pow_pos Fintype.card_pos _)
    (monic_cap _ (fun p hp => ?_)) ?_
  · have h := (mem_filter.mp hp).2
    exact ⟨h.1,h.2.1⟩
  · intro L hL
    obtain ⟨hl,rfl,hcL⟩ := (mem_filter.mp hL).2
    have h := hc.mul_right hcL
    simpa only [two_mul,pow_add] using cube_mass hq hl hq0 hm h.of_mul_left_left.of_mul_left_left
      h.of_mul_left_left.of_mul_left_right h.of_mul_left_right ha C₀
end
end CubicRows
end

section
/- SquareTail -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical

theorem geometric_union {α : Type*} (S : Finset α) (w : α → ℕ) (A : ℕ → α → Prop)
    (bad : α → Prop) {q M b k : ℕ} (hq : 2 ≤ q)
    (h : ∀ d, b ≤ d → d ≤ b+k → (∑ x ∈ S, if A d x then w x else 0)*q^d ≤ M)
    (hc : ∀ x, bad x → ∃ d, b ≤ d ∧ d ≤ b+k ∧ A d x) :
    (∑ x ∈ S, if bad x then w x else 0)*q^b ≤ 2*M := by
  induction k generalizing b bad with
  | zero =>
    refine le_trans (b := (∑ x ∈ S, if A b x then w x else 0)*q^b)
      (Nat.mul_le_mul_right _ (sum_le_sum ?_)) ((h b le_rfl le_rfl).trans (by omega))
    intro x _
    by_cases hx : bad x
    · obtain ⟨d,hd,hd',ha⟩ := hc x hx
      rw [show d = b by omega] at ha
      simp [hx,ha]
    · simp [hx]
  | succ k ih =>
    let B := fun x => bad x ∧ ¬A b x
    have hh := ih B (b := b+1)
      (fun d hd hd' => h d (by omega) (by omega)) (by
        intro x hx
        obtain ⟨d,hd,hd',ha⟩ := hc x hx.1
        have : d ≠ b := fun he => hx.2 (he ▸ ha)
        exact ⟨d,by omega,by omega,ha⟩)
    rw [pow_succ,←mul_assoc] at hh
    have hh' := (Nat.mul_le_mul_left _ hq).trans hh
    rw [mul_comm 2 M] at hh'
    have ht := (Nat.mul_le_mul_right_iff (by decide : 0 < 2)).mp hh'
    have hf := h b le_rfl (by omega)
    rw [two_mul]
    refine le_trans ?_ (Nat.add_le_add hf ht)
    rw [←add_mul,←sum_add_distrib]
    refine Nat.mul_le_mul_right _ (sum_le_sum fun x _ => ?_)
    unfold B
    by_cases h1 : bad x <;> by_cases h2 : A b x <;> simp [h1,h2]
end
end CubicRows
end

section
/- SquareBound -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3]
  {Q E D P : K[X]} {m b s : ℕ}

def largeSquare (a : K) (C₀ E D P Q : K[X]) (b s : ℕ) (x : K[X]) :=
  ∃ Y : K[X], critical a C₀ E D P x = Q^3*Y ∧ Y ≠ 0 ∧ IsCoprime (E*D*P) Y ∧
    (∀ p : K[X], p.Monic → Irreducible p → p ∣ Y → p.natDegree ≤ s) ∧
    ∃ R : K[X], R^2 ∣ Y ∧ 2*b ≤ R.natDegree

/-- The square-factor exclusion costs at most 2 q^(-b) in the weighted measure.
    This is a bound on the simultaneous event, not conditional probability. -/
theorem large_square_bound (hq : Q.Monic) (hq0 : 0 < Q.natDegree)
    (hm : 3*(Q.natDegree+(b+s)) < m) (hc : IsCoprime (E*D*P) Q)
    {a : K} (ha : a ≠ 0) (C₀ : K[X]) :
    (∑ x ∈ V K m, if largeSquare a C₀ E D P Q b s x then
      weight a C₀ E D P Q x else 0) * Fintype.card K ^ b ≤ 2*Fintype.card K ^ m := by
  let A := fun (d : ℕ) (x : K[X]) =>
    ∃ L ∈ candidates E D P d, (Q*L)^3 ∣ critical a C₀ E D P x
  refine geometric_union (V K m) (weight a C₀ E D P Q) A (largeSquare a C₀ E D P Q b s)
    (k := s) Fintype.one_lt_card ?_ ?_
  · intro d _ hd
    have hh := cube_union (d := d) (m := m) hq hq0 (by omega) hc ha C₀
    refine le_trans (Nat.mul_le_mul_right _ (sum_le_sum ?_)) hh
    intro x _
    by_cases hx : A d x
    · rw [ite_eq_left hx,ite_eq_left (show ∃ L ∈ candidates E D P d, (Q*L)^3 ∣ critical a C₀ E D P x from hx)]
    · rw [ite_eq_right hx]; exact Nat.zero_le _
  · rintro x ⟨Y,hy,hn,hcY,hs,R,hr,hb⟩
    obtain ⟨L,hl,hd,hcL,h1,h2⟩ :=
      detect hq hq0 hc.of_mul_left_left.of_mul_left_left hc.of_mul_left_left.of_mul_left_right
        hy hn hcY hs hr hb
    exact ⟨L.natDegree,h1,h2,L,mem_filter.mpr ⟨M_mem hl,hl,rfl,hcL⟩,hd⟩
end
end CubicRows
end

section
/- Leading -/
namespace CubicRows
noncomputable section
open Polynomial
open scoped Classical
variable {K : Type*} [Field K] [CharP K 3] {Q E D P B Y : K[X]} {j m b : ℕ}

theorem derivative_top (hy : Y ≠ 0) (h : ¬ 3 ∣ Y.natDegree) :
    Y.natDegree ≤ (derivative Y).natDegree + 1 := by
  have hp : Y.natDegree - 1 + 1 = Y.natDegree := by omega
  have hn : (derivative Y).coeff (Y.natDegree - 1) ≠ 0 := by
    rw [coeff_derivative,←Nat.cast_succ,hp,coeff_natDegree,Nat.succ_eq_add_one,hp]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hy) (mt (CharP.cast_eq_zero_iff K 3 _).mp h)
  have := le_natDegree_of_ne_zero hn
  omega

theorem wr_top (hb : B ≠ 0) (hy : Y ≠ 0)
    (h : ¬ 3 ∣ 2*B.natDegree+Y.natDegree) :
    B.natDegree + Y.natDegree ≤ (wr B Y).natDegree + 1 := by
  have he : (B^2*Y).natDegree = 2*B.natDegree+Y.natDegree := by
    rw [natDegree_mul (pow_ne_zero 2 hb) hy,natDegree_pow]
  have hd := derivative_top (mul_ne_zero (pow_ne_zero 2 hb) hy) (by rwa [he])
  rw [he,←polar] at hd
  have := natDegree_mul_le (p := B) (q := wr B Y)
  omega

def jump (Q : K[X]) (j : ℕ) (z : K[X]) := Q^3*X^j*z^3

theorem jump_sub (Q : K[X]) (j : ℕ) (z t : K[X]) :
    jump Q j z - jump Q j t = jump Q j (z-t) := by
  simp only [jump,sub_pow_char, mul_sub]

omit [CharP K 3] in
theorem jump_degree (hq : Q ≠ 0) (j : ℕ) {z : K[X]} (hz : z ≠ 0) :
    (jump Q j z).natDegree = 3*Q.natDegree+j+3*z.natDegree := by
  unfold jump
  rw [natDegree_mul (mul_ne_zero (pow_ne_zero 3 hq) (pow_ne_zero _ X_ne_zero)) (pow_ne_zero 3 hz),
      natDegree_mul (pow_ne_zero 3 hq) (pow_ne_zero _ X_ne_zero),natDegree_X_pow,
      natDegree_pow,natDegree_pow]

omit [CharP K 3] in
theorem critical_diff (a : K) (C₀ E D P x y : K[X]) :
    critical a C₀ E D P x - critical a C₀ E D P y =
      wr (E*D) (C a*E*(x-y)*P) := by
  have he : C a*E*(x-y)*P = (C₀+C a*E*x)*P - (C₀+C a*E*y)*P := by ring
  rw [he,critical,critical,wr,wr,wr,map_sub]
  ring

theorem jump_detect (he : E ≠ 0) (hd : D ≠ 0) (hp : P ≠ 0) (hq : Q ≠ 0)
    {a : K} (ha : a ≠ 0) (C₀ x : K[X])
    (hj : ¬ 3 ∣ 2*D.natDegree+j+P.natDegree)
    {z t : K[X]} (hne : z ≠ t) :
    2*E.natDegree+D.natDegree+P.natDegree+3*Q.natDegree+j ≤
      (critical a C₀ E D P (x+jump Q j z) -
        critical a C₀ E D P (x+jump Q j t)).natDegree + 1 := by
  rw [critical_diff,add_sub_add_left_eq_sub,jump_sub]
  have hz := sub_ne_zero.mpr hne
  have hn : jump Q j (z-t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ X_ne_zero)) (pow_ne_zero _ hz)
  have hc := mul_ne_zero (C_ne_zero.mpr ha) he
  have hv := mul_ne_zero hc hn
  have hw : (C a*E*jump Q j (z-t)*P).natDegree =
      E.natDegree+(3*Q.natDegree+j+3*(z-t).natDegree)+P.natDegree := by
    rw [natDegree_mul hv hp,natDegree_mul hc hn,natDegree_C_mul ha,jump_degree hq _ hz]
  have ht := wr_top (mul_ne_zero he hd) (mul_ne_zero hv hp)
    (by rw [hw,natDegree_mul he hd]; omega)
  rw [hw,natDegree_mul he hd] at ht
  omega
end
end CubicRows
end

section
/- Orbit -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical

theorem translates {G Z : Type*} [AddCommGroup G] [Fintype G] [Fintype Z]
    (J : Z → G) (W : G → ℕ) (p : G → Prop) [DecidablePred p]
    (hw : ∀ x z, W (x+J z) = W x)
    (hu : ∀ (x : G) (z t : Z), p (x+J z) → p (x+J t) → z = t) :
    (∑ x : G, if p x then W x else 0) * Fintype.card Z ≤ ∑ x : G, W x := by
  let f : G → ℕ := fun x => if p x then W x else 0
  have he (z : Z) : ∑ x, f x = ∑ x, f (x+J z) :=
    (Fintype.sum_equiv (Equiv.addRight (J z)) _ f (fun _ => rfl)).symm
  calc
    _ = ∑ z : Z, ∑ x, f (x+J z) := by
      simp_rw [←he]
      rw [sum_const,card_univ,smul_eq_mul,mul_comm]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      by_cases hx : ∃ z, p (x+J z)
      · obtain ⟨z,hz⟩ := hx
        rw [sum_eq_single z]
        · exact (show f (x+J z) = W x by unfold f;rw [ite_eq_left hz,hw]).le
        · intro t _ hne
          exact ite_eq_right (fun ht => hne (hu x t z ht hz))
        · simp
      · push Not at hx
        simp [f,hx]

variable {K : Type*} [Field K] [CharP K 3] {Q : K[X]} {m b j : ℕ}

theorem jump_weight (a : K) (C₀ E D P Q x z : K[X]) (j : ℕ) :
    weight a C₀ E D P Q (x+jump Q j z) = weight a C₀ E D P Q x := by
  have hd : Q^3 ∣ critical a C₀ E D P (x+jump Q j z) - critical a C₀ E D P x := by
    rw [critical_diff,add_sub_cancel_left]
    have he : C a*E*jump Q j z*P = Q^3 * (C a * E * X^j * z^3 * P) := by unfold jump;ring
    rw [he,wr,derivative_mul,deriv_cube,zero_mul,zero_add]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  unfold weight
  exact if_congr (dvd_iff_dvd_of_dvd_sub hd) rfl rfl

omit [CharP K 3] in
def jumpIn (hq : Q ≠ 0) (hj : 3*Q.natDegree+j+3*b ≤ m+2)
    (z : degreeLT K b) : degreeLT K m :=
  ⟨jump Q j z.val,by
    apply mem_degreeLT.mpr
    by_cases hz : z.val = 0
    · simp [jump,hz]
    have hh := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp z.property)
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [jump_degree hq j hz]
    exact WithBot.coe_lt_coe.mpr (show 3*Q.natDegree+j+3*z.val.natDegree < m by omega)⟩
end
end CubicRows
end

section
/- Top -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {Q E D P : K[X]} {m b : ℕ}

/-- Exponential tail for the loss of leading digits under the actual cubic weight. -/
theorem low_mass (hq : Q.Monic) (hq0 : 0 < Q.natDegree)
    (hm : 3*Q.natDegree + 3*b < m) (hc : IsCoprime (E*D*P) Q)
    (he : E ≠ 0) (hd : D ≠ 0) (hp : P ≠ 0) {a : K} (ha : a ≠ 0) (C₀ : K[X]) :
    (∑ x ∈ V K m, if (critical a C₀ E D P x).natDegree + 3*b + 1 <
      2*E.natDegree + D.natDegree + P.natDegree + m then
      weight a C₀ E D P Q x else 0) * Fintype.card K ^ b ≤ Fintype.card K ^ m := by
  let : Fintype (degreeLT K m) := Fintype.ofEquiv _ (degreeLTEquiv K m).symm.toEquiv
  let : Fintype (degreeLT K b) := Fintype.ofEquiv _ (degreeLTEquiv K b).symm.toEquiv
  obtain ⟨j,hj,hcap,hn⟩ : ∃ j : ℕ, m ≤ 3*Q.natDegree+j+3*b ∧
      3*Q.natDegree+j+3*b ≤ m+2 ∧ ¬3 ∣ 2*D.natDegree+j+P.natDegree := by
    let r := m - (3*Q.natDegree+3*b)
    by_cases h : 3 ∣ 2*D.natDegree+r+P.natDegree
    · exact ⟨r+1,by omega,by omega,by omega⟩
    · exact ⟨r,by omega,by omega,h⟩
  let J := jumpIn hq.ne_zero hcap
  let p := fun x : degreeLT K m => (critical a C₀ E D P x.val).natDegree + 3*b+1 <
      2*E.natDegree+D.natDegree+P.natDegree+m
  have hu (x : degreeLT K m) (z t : degreeLT K b) (hz : p (x+J z)) (ht : p (x+J t)) : z = t := by
    by_contra hne
    have hδ := jump_detect he hd hp hq.ne_zero ha C₀ x.val hn
      (show z.val ≠ t.val from fun eq => hne (Subtype.ext eq))
    have hδ' := hδ.trans (Nat.add_le_add_right (natDegree_sub_le _ _) 1)
    change (critical a C₀ E D P (x.val+jump Q j z.val)).natDegree+3*b+1 < _ at hz
    change (critical a C₀ E D P (x.val+jump Q j t.val)).natDegree+3*b+1 < _ at ht
    omega
  have h := translates J (fun x => weight a C₀ E D P Q x.val) p
    (fun x z => jump_weight a C₀ E D P Q x.val z.val j) hu
  have hcard : Fintype.card (degreeLT K b) = Fintype.card K ^ b := by
    rw [←Nat.card_eq_fintype_card,card_V,Nat.card_eq_fintype_card]
  rw [hcard,weight_sum hq hq0 (by omega) hc.of_mul_left_left.of_mul_left_left
    hc.of_mul_left_left.of_mul_left_right hc.of_mul_left_right ha C₀,Nat.card_eq_fintype_card] at h
  rw [V_sum]
  exact h
end
end CubicRows
end

section
/- CollisionMain -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3]
  {L A C₁ D F E P J Y Q : K[X]} {m Δ a r N : ℕ}

/-- Collision estimate adapted from step (iii) of Du, Shen and Wang,
Proposition 3.3. The first copy must satisfy the displayed regularity and
degree conditions. No assumptions on the second copy other than the weight cap.
The same L works on all translates, including monic t. -/
theorem first_copy (hr : J*C₁ = E*A + F) (hn : F ≠ 0) (hF : F.natDegree ≤ N)
    (ha : 1 ≤ a) (hc : Slots m Δ a r) (hs : 3*(Δ-r+100*a)+13000*a ≤ r)
    {t : K[X]} (hq : Q.Monic) (hl : Q.natDegree = Δ-r+100*a)
    (hY : second E J D C₁ A P t = Q^3*Y) (hy : Regular Y (100*a) a)
    (hD : IsCoprime (D*P) Y)
    (ht : N+Δ+r ≤ (second E J D C₁ A P t).natDegree + a) :
    ∃ L : K[X], L ∣ second E J D C₁ A P t ∧ IsCoprime (derivative (second E J D C₁ A P t)) L ∧
      L.Monic ∧ 2*L.natDegree < Δ ∧ 2*Q.natDegree + 100*a ≤ L.natDegree ∧
      ∀ (z : K[X]) (W : K[X] → ℕ), (∀ u, W u ≤ Fintype.card K ^ (2*Q.natDegree)) →
      (∑ x ∈ V K Δ, if L ∣ second E J D C₁ A P (z+x) then W (z+x) else 0)
        * Fintype.card K ^ (100*a) ≤ Fintype.card K ^ Δ := by
  obtain ⟨S,hS,hSY,hdY,hdeg⟩ := simple_factors hy
  obtain ⟨T,hT,hQT,hdT⟩ :=
    avoid S (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩) hq.ne_zero
  have hTS : (∏ p ∈ T, p) ∣ ∏ p ∈ S, p := prod_dvd_prod_of_subset T S id hT
  have hTY := hTS.trans hSY
  rw [hY,natDegree_mul (pow_ne_zero 3 hq.ne_zero) hy.nz,natDegree_pow] at ht
  obtain ⟨L,hL,hm,hΔ,hmin,hw⟩ :=
    regular_hit hr hn hF ha hc hs T (fun p hp => hS p (hT hp)) (dvd_refl _)
      (hD.of_isCoprime_of_dvd_right hTY)
      (by have hcTY := hdY.of_isCoprime_of_dvd_right hTS; obtain ⟨Z,hZ⟩ := hTY; rw [hZ,derivative_mul] at hcTY; exact hcTY.of_add_mul_left_left.of_mul_left_left) (by omega)
  rw [hl,hY]
  refine ⟨L,dvd_mul_of_dvd_right (hL.trans hTY) _,?_,hm,hΔ,hmin,hw⟩
  rw [derivative_mul,deriv_cube,zero_mul,zero_add]
  exact ((hQT.of_isCoprime_of_dvd_right hL).pow_left).mul_left
    (hdY.of_isCoprime_of_dvd_right (hL.trans hTS))

end
end CubicRows
end

section
/- Joint -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {Q E D P J F : K[X]} {m b Δ a r N : ℕ}

def selected (c : K) (C₀ E D P Q : K[X]) (s : ℕ) (x : K[X]) :=
  ∃ Y : K[X], critical c C₀ E D P x = Q^3*Y ∧ Y ≠ 0 ∧ IsCoprime (E*D*P) Y ∧
    ∀ p : K[X], p.Monic → Irreducible p → p ∣ Y → p.natDegree ≤ s

def protectedRow (c : K) (C₀ A₀ E J D P Q : K[X]) (Δ a : ℕ) (x : K[X]) :=
  let K₁ := critical c C₀ E D P x
  let C₁ := C₀+C c*E*x
  let A := C c*(A₀+J*x)
  ∃ L : K[X], L ∣ K₁ ∧ IsCoprime (derivative K₁) L ∧ L.Monic ∧ 2*L.natDegree < Δ ∧
    2*Q.natDegree+100*a ≤ L.natDegree ∧
    ∀ (z : K[X]) (W : K[X] → ℕ), (∀ u, W u ≤ Fintype.card K ^ (2*Q.natDegree)) →
    (∑ y ∈ V K Δ, if L ∣ second E J D C₁ A P (z+y) then W (z+y) else 0)
      * Fintype.card K ^ (100*a) ≤ Fintype.card K ^ Δ

theorem protect (ha : 1 ≤ a) (hc : Slots m Δ a r)
    (hs : 3*(Δ-r+100*a)+13000*a ≤ r)
    (hq : Q.Monic) (hl : Q.natDegree = Δ-r+100*a)
    (hn : F ≠ 0) (hF : F.natDegree ≤ N)
    {c : K} {C₀ A₀ x : K[X]} (hr : J*C₀ = C c*E*A₀ + F)
    (he : N+Δ+r ≤ (critical c C₀ E D P x).natDegree + a)
    (hx : selected c C₀ E D P Q (100*a) x) (hb : 2*b ≤ a)
    (hh : ¬largeSquare c C₀ E D P Q b (100*a) x) :
    protectedRow c C₀ A₀ E J D P Q Δ a x := by
  let C₁ := C₀+C c*E*x
  let A := C c*(A₀+J*x)
  have h₁ : J*C₁ = E*A + F := by
    dsimp [C₁,A]
    rw [mul_add,hr]
    ring
  have heq : second E J D C₁ A P 0 = critical c C₀ E D P x := by
    simp only [second,critical,C₁,mul_zero,add_zero]
  obtain ⟨Y,hy,hy0,hyc,hys⟩ := hx
  have hy' : Regular Y (100*a) a := by
    refine ⟨hy0,hys,?_⟩
    intro R hd
    by_contra! h
    exact hh ⟨Y,hy,hy0,hyc,hys,R,hd,by omega⟩
  have hdp : IsCoprime (D*P) Y :=
    hyc.of_mul_left_left.of_mul_left_right.mul_left hyc.of_mul_left_right
  have H := first_copy h₁ hn hF ha hc hs hq hl (heq.trans hy) hy' hdp (by rwa [heq])
  rw [heq] at H
  exact H
end
end CubicRows
end

section
/- MainBound -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {Q E D P J F : K[X]} {m b Δ a r N : ℕ}

/-- The weighted exceptional mass for the collision step is at most 3 q^(-b).
    Applied to m=N-u-v, Δ=v-u, deg E=v, deg P=r. -/
theorem collision_exceptions (ha : 1 ≤ a) (hc : Slots m Δ a r)
    (hs : 3*(Δ-r+100*a)+13000*a ≤ r) (hb : 3*b+1 ≤ a)
    (hq : Q.Monic) (hl : Q.natDegree = Δ-r+100*a)
    (hn : F ≠ 0) (hF : F.natDegree ≤ N)
    (he : E ≠ 0) (hd : D ≠ 0) (hp : P ≠ 0) (hcop : IsCoprime (E*D*P) Q)
    (hdim : N+Δ+r ≤ 2*E.natDegree+D.natDegree+P.natDegree+m)
    {c : K} (h0 : c ≠ 0) {C₀ A₀ : K[X]} (hr : J*C₀ = C c*E*A₀ + F) :
    (∑ x ∈ V K m, if selected c C₀ E D P Q (100*a) x ∧
        ¬protectedRow c C₀ A₀ E J D P Q Δ a x then weight c C₀ E D P Q x else 0)
      * Fintype.card K ^ b ≤ 3 * Fintype.card K ^ m := by
  have hl' : 0 < Q.natDegree := by omega
  have hm := hc.low
  have h₁ := large_square_bound (b := b) (m := m) (s := 100*a) hq hl' (by omega) hcop h0 C₀
  have h₂ := low_mass (b := b) (m := m) hq hl' (by omega) hcop he hd hp h0 C₀
  rw [show 3 * Fintype.card K ^ m = 2 * Fintype.card K ^ m + Fintype.card K ^ m by omega]
  refine le_trans ?_ (Nat.add_le_add h₁ h₂)
  rw [←add_mul,←sum_add_distrib]
  refine Nat.mul_le_mul_right _ (sum_le_sum fun x _ => ?_)
  split
  · next hx =>
    split
    · exact Nat.le_add_right _ _
    · next hbad =>
      split
      · exact Nat.le_add_left _ _
      · next hlow =>
        exact False.elim (hx.2 (protect ha hc hs hq hl hn hF hr (by omega)
          hx.1 (b := b) (by omega) hbad))
  · exact Nat.zero_le _
end
end CubicRows
end

section
/- WideBound -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical

/-- The wide branch of the frozen slope has sufficient room for the
    cubic divisor and both exponential error rates. This result controls
    the collision term, not the full signed row sum. -/
theorem wide_bound {K : Type*} [Field K] [Fintype K] [CharP K 3]
    {n u v a : ℕ} {δ : ℝ} (h : Range δ n u v) (ha : 4 ≤ a)
    (hd : (30000:ℝ)*a ≤ δ*n) (hw : n-u-v < 2*(v-u)+90*a) :
    ∃ r : ℕ, Slots (n-u-v) (v-u) a r ∧
      ∀ E D P Q J F C₀ A₀ : K[X], ∀ c : K, E.Monic → E.natDegree = v →
      D ≠ 0 → P.Monic → P.natDegree = r → Q.Monic → Q.natDegree = v-u-r+100*a →
      IsCoprime (E*D*P) Q → F ≠ 0 → F.natDegree ≤ n → c ≠ 0 →
      J*C₀ = C c*E*A₀ + F →
      (∑ x ∈ V K (n-u-v), if selected c C₀ E D P Q (100*a) x ∧
          ¬protectedRow c C₀ A₀ E J D P Q (v-u) a x then weight c C₀ E D P Q x else 0)
        * Fintype.card K ^ (a/4) ≤ 3 * Fintype.card K ^ (n-u-v) := by
  obtain ⟨h₀,h₃⟩ := integral_margin h hd
  obtain hn|⟨r,hc,_,_,hs⟩ := split (by omega : 1 ≤ a) h₀ h₃
  · omega
  refine ⟨r,hc,?_⟩
  intro E D P Q J F C₀ A₀ c he hv hD hp hr hq hl hcop hf hF h0 heq
  have ho := h.order
  have hcap := h.cap
  exact collision_exceptions (by omega) hc hs (by omega) hq hl hf hF he.ne_zero hD hp.ne_zero
    hcop (by omega) h0 heq
end
end CubicRows
end

section
/- EraseSlot -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {P B Q L : K[X]}

/-- The cube map permutes the residue ring of the squarefree multiplier. -/
def cubePerm (hp : P.Monic) (hs : Squarefree P) : Equiv.Perm (AdjoinRoot P) := by
  let : Finite (AdjoinRoot P) := Finite.of_equiv _ (powerBasisAux' hp).equivFun.symm.toEquiv
  let f := fun z : AdjoinRoot P => z^3
  refine Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨?_,rfl⟩)
  intro z t h
  obtain ⟨Z,rfl⟩ := mk_surjective z
  obtain ⟨T,rfl⟩ := mk_surjective t
  rw [mk_eq_mk]
  apply (hs.dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp
  rw [← mk_eq_zero,sub_pow_char,map_sub,map_pow,map_pow,sub_eq_zero]
  exact h

theorem erase_slot (hp : P.Monic) (hs : Squarefree P) (hb : IsCoprime B P) (Q L : K[X]) :
    ∃! Z : degreeLT K P.natDegree, P ∣ B*Z.val^3 + Q^3*L := by
  have hu : IsUnit (mk P B) := (hb.map (mk P)).isUnit_of_dvd (by rw [mk_self]; exact dvd_zero _)
  let e := (cubePerm hp hs).trans hu.unit.mulLeft
  let t := e.symm (-(mk P (Q^3*L)))
  have he (Z : K[X]) : P ∣ B*Z^3 + Q^3*L ↔ mk P Z = t := by
    rw [←mk_eq_zero,map_add,map_mul,map_pow,add_eq_zero_iff_eq_neg]
    change e (mk P Z) = -(mk P (Q^3*L)) ↔ mk P Z = e.symm (-(mk P (Q^3*L)))
    exact e.eq_symm_apply.symm
  have hr : (rep hp t).degree < P.degree := by
    obtain ⟨Z,hZ⟩ := mk_surjective t
    rw [← hZ]
    exact degree_modByMonic_lt _ hp
  rw [degree_eq_natDegree hp.ne_zero] at hr
  refine ⟨⟨rep hp t,mem_degreeLT.mpr hr⟩,(he _).mpr (mk_leftInverse hp t),?_⟩
  intro Z hZ
  apply Subtype.ext
  change Z.val = rep hp t
  rw [←(he _).mp hZ]
  exact ((modByMonic_eq_self_iff hp).mpr
    ((mem_degreeLT.mp Z.property).trans_eq (degree_eq_natDegree hp.ne_zero).symm)).symm
end
end CubicRows
end

section
/- Realize -/
namespace CubicRows
noncomputable section
open Polynomial
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {P E D Q L : K[X]} {m : ℕ}

theorem realize (hp : P.Monic) (hs : Squarefree P) (hb : IsCoprime (E*D) P)
    (he : E ≠ 0) (hd : D ≠ 0) {c : K} (hc : c ≠ 0)
    (hm : 2*P.natDegree + D.natDegree < m) (C₀ : K[X])
    (hr : E ∣ Q^3*L - C₀*P)
    (ht : (Q^3*L - C₀*P).natDegree < E.natDegree+P.natDegree+m) :
    ∃ x ∈ V K m, ∃ Z : degreeLT K P.natDegree,
      (C₀+C c*E*x)*P = E*D*Z.val^3+Q^3*L ∧ critical c C₀ E D P x = Q^3*wr (E*D) L := by
  obtain ⟨Z,hz,_⟩ := erase_slot hp hs hb Q L
  have hu : IsUnit (C c) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hi : E*P ∣ E*D*Z.val^3+(Q^3*L-C₀*P) := by
    apply hb.of_mul_left_left.mul_dvd
    · exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hr
    · rw [← add_sub_assoc]
      exact dvd_sub hz (dvd_mul_left _ _)
  have hDiv : C c * (E*P) ∣ E*D*Z.val^3+(Q^3*L-C₀*P) := by
    apply Dvd.dvd.trans _ hi
    rw [mul_comm (C c)]
    simpa using mul_dvd_mul_left (E*P) (hu.dvd : C c ∣ 1)
  obtain ⟨x,hx⟩ := hDiv
  have hEq : (C₀+C c*E*x)*P = E*D*Z.val^3+Q^3*L := by
    linear_combination -hx
  have hxv : x ∈ V K m := by
    apply V_mem
    by_cases hx0 : x = 0
    · simp [hx0]
    apply (natDegree_lt_iff_degree_lt hx0).mp
    have hz0 : Z.val.natDegree ≤ P.natDegree := by
      by_cases h : Z.val = 0
      · simp [h]
      exact ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp Z.property)).le
    have ht' := natDegree_add_le (E*D*Z.val^3) (Q^3*L-C₀*P)
    rw [hx,natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) (mul_ne_zero he hp.ne_zero)) hx0,
      natDegree_C_mul hc,natDegree_mul he hp.ne_zero] at ht'
    have hzz := natDegree_mul_le (p := E*D) (q := Z.val^3)
    rw [natDegree_mul he hd,natDegree_pow] at hzz
    omega
  refine ⟨x,hxv,Z,hEq,?_⟩
  rw [critical,hEq,wr,wr,map_add,derivative_mul,derivative_mul]
  simp only [derivative_mul,deriv_cube]
  ring
end
end CubicRows
end

section
/- Fibers -/
namespace CubicRows
noncomputable section
open Polynomial AdjoinRoot Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {P E D Q B Y L M : K[X]} {m : ℕ}

omit [Fintype K] in
theorem same_rep (hb : IsCoprime B Q) (hq : Q.Monic)
    (hh : Q.natDegree < m) {Z T : degreeLT K m}
    (hz : Y = B*Z.val^3+Q^3*L) (ht : Y = B*T.val^3+Q^3*M)
    (hs : (parts hq hh Z).2 = (parts hq hh T).2) : L = M := by
  have hd : Q^3 ∣ B*(Z.val-T.val)^3 := by
    refine ⟨M-L,?_⟩
    rw [sub_pow_char]
    linear_combination ht-hz
  have hc : Q ∣ Z.val-T.val :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 3 ≠ 0)).mp (hb.symm.pow_left.dvd_of_dvd_mul_left hd)
  have hzt : Z = T := parts_inj hq hh (Prod.ext (mk_eq_mk.mpr hc) hs)
  subst T
  exact mul_left_cancel₀ (pow_ne_zero 3 hq.ne_zero) (add_left_cancel (hz.symm.trans ht))

/-- A finite collection of quotient targets, with no multiplicities. -/
theorem transfer_card (hp : P.Monic) (hs : Squarefree P) (hb : IsCoprime (E*D) P)
    (hq : Q.Monic) (hh : Q.natDegree < P.natDegree) (hcq : IsCoprime (E*D) Q)
    (he : E ≠ 0) (hd : D ≠ 0) {c : K} (hc : c ≠ 0)
    (hm : 2*P.natDegree+D.natDegree < m) (C₀ : K[X]) (T : Finset K[X]) (f : K[X] → Prop)
    (hr : ∀ L ∈ T, E ∣ Q^3*L - C₀*P)
    (ht : ∀ L ∈ T, (Q^3*L - C₀*P).natDegree < E.natDegree+P.natDegree+m)
    (hf : ∀ L ∈ T, f (wr (E*D) L)) :
    T.card ≤ ((V K m).filter fun x => ∃ Y, critical c C₀ E D P x = Q^3*Y ∧ f Y).card *
      Fintype.card K ^ (P.natDegree-Q.natDegree) := by
  let S := (V K m).filter fun x => ∃ Y, critical c C₀ E D P x = Q^3*Y ∧ f Y
  have h (L : T) : ∃ x : S, ∃ Z : degreeLT K P.natDegree,
      (C₀+C c*E*x.val)*P = E*D*Z.val^3+Q^3*L.val := by
    obtain ⟨x,hx,Z,hz,hg⟩ := realize hp hs hb he hd hc hm C₀
      (hr L L.property) (ht L L.property)
    exact ⟨⟨x,mem_filter.mpr ⟨hx,_,hg,hf L L.property⟩⟩,Z,hz⟩
  choose x Z hz using h
  let e : T → S × degreeLT K (P.natDegree-Q.natDegree) :=
    fun L => (x L,(parts hq hh (Z L)).2)
  have hi : Function.Injective e := by
    intro L M hLM
    have he' : x L = x M := congrArg Prod.fst hLM
    have h1 := hz L
    rw [he'] at h1
    exact Subtype.ext (same_rep hcq hq hh h1 (hz M) (congrArg (fun w : S × degreeLT K (P.natDegree-Q.natDegree) => w.2) hLM))
  let : Finite (degreeLT K (P.natDegree-Q.natDegree)) :=
    Finite.of_equiv _ (degreeLTEquiv K _).symm.toEquiv
  have hh' := Nat.card_le_card_of_injective e hi
  rw [Nat.card_prod,card_V,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_coe] at hh'
  exact hh'
end
end CubicRows
end

section
/- Targets -/
namespace CubicRows
noncomputable section
open Polynomial Finset AdjoinRoot
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] {P E Q : K[X]} {m k : ℕ}

theorem V_small {x : K[X]} (h : x ∈ V K k) : x.degree < k := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  simp only [C_mul_X_pow_eq_monomial]
  exact mem_degreeLT.mp ((degreeLTEquiv K k).symm a).property

theorem V_card (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    (V K k).card = Fintype.card K ^ k := by
  let : Fintype (degreeLT K k) := Fintype.ofEquiv _ (degreeLTEquiv K k).symm.toEquiv
  have h := V_sum (m := k) (fun _ : K[X] => (1:ℕ))
  simpa [Fintype.card_congr (degreeLTEquiv K k).toEquiv] using h

def targets (E L₀ : K[X]) (k : ℕ) := (V K k).image (fun z => L₀ + E*z)

theorem targets_card (he : E ≠ 0) (L₀ : K[X]) (k : ℕ) :
    (targets E L₀ k).card = Fintype.card K ^ k := by
  unfold targets
  rw [card_image_iff.mpr (fun _ _ _ _ h => mul_left_cancel₀ he (add_left_cancel h)),V_card]

theorem targets_exist (hq : Q.Monic) (hq0 : 0 < Q.natDegree)
    (hc : IsCoprime E Q) (hk : k+3*Q.natDegree = m+P.natDegree) (hk0 : 0 < k)
    (C₀ : K[X]) :
    ∃ L₀ : K[X], ∀ L ∈ targets E L₀ k, E ∣ Q^3*L-C₀*P ∧
      (Q^3*L-C₀*P).natDegree < E.natDegree+P.natDegree+m := by
  let t := (unit_mk hc).unit.mulLeft.symm (-(mk (Q^3) (C₀*P)))
  let U := rep (hq.pow 3) t
  have hU : Q^3 ∣ C₀*P+E*U := by
    rw [←mk_eq_zero,map_add,map_mul _ E U,show mk (Q^3) U = t from mk_leftInverse (hq.pow 3) t]
    exact (congrArg (mk (Q^3) (C₀*P) + ·) ((unit_mk hc).unit.mulLeft.apply_symm_apply
      (-(mk (Q^3) (C₀*P))))).trans (add_neg_cancel _)
  obtain ⟨L₀,hL₀⟩ := hU
  refine ⟨L₀,?_⟩
  intro L hL
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hL
  have h₁ : Q^3*(L₀+E*z)-C₀*P = E*(U+Q^3*z) := by rw [mul_add,←hL₀];ring
  rw [h₁]
  refine ⟨dvd_mul_right _ _,?_⟩
  have h₂ := rep_small (hq.pow 3) (by rw [natDegree_pow];omega) t
  change U.natDegree < _ at h₂
  rw [natDegree_pow] at h₂
  have h₃ : z.natDegree < k := by
    by_cases h : z = 0
    · simpa only [h,natDegree_zero] using hk0
    exact (natDegree_lt_iff_degree_lt h).mpr (V_small hz)
  have h₄ := natDegree_mul_le (p := Q^3) (q := z)
  rw [natDegree_pow] at h₄
  have h₅ := natDegree_add_le U (Q^3*z)
  have h₆ := natDegree_mul_le (p := E) (q := U+Q^3*z)
  omega
end
end CubicRows
end

section
/- Exact -/
namespace CubicRows
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 3] {P E D Q : K[X]} {m k : ℕ}

omit [Fintype K] [CharP K 3] in
theorem split_count (S : Finset K[X]) (hq : Q.Monic) (W : K[X] → K[X]) (f : K[X] → Prop) :
    (S.filter fun x => ∃ Y, W x = Q^3*Y ∧ f Y).card +
    (S.filter fun x => ∃ Y, W x = Q^3*Y ∧ ¬f Y).card =
    (S.filter fun x => Q^3 ∣ W x).card := by
  let A := S.filter fun x => ∃ Y, W x = Q^3*Y ∧ f Y
  let B := S.filter fun x => ∃ Y, W x = Q^3*Y ∧ ¬f Y
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro x ha hb
    obtain ⟨Y,he,hf⟩ := (mem_filter.mp ha).2
    obtain ⟨Z,he',hf'⟩ := (mem_filter.mp hb).2
    exact hf' ((mul_left_cancel₀ (pow_ne_zero 3 hq.ne_zero) (he.symm.trans he')) ▸ hf)
  have he : A ∪ B = S.filter fun x => Q^3 ∣ W x := by
    ext x
    simp only [A,B,mem_union,mem_filter]
    constructor
    · rintro (⟨h,Y,e,_⟩|⟨h,Y,e,_⟩) <;> exact ⟨h,Y,e⟩
    · rintro ⟨hx,Y,hY⟩
      by_cases h : f Y
      · exact Or.inl ⟨hx,Y,hY,h⟩
      · exact Or.inr ⟨hx,Y,hY,h⟩
  exact (card_union_of_disjoint hd).symm.trans (congrArg Finset.card he)

/-- For every condition on the quotient, the normalized cubic weight
    distribution is exactly an unweighted sample in one affine class. -/
theorem exact_transfer (hp : P.Monic) (hs : Squarefree P) (hb : IsCoprime (E*D) P)
    (hq : Q.Monic) (hq0 : 0 < Q.natDegree) (hh : Q.natDegree < P.natDegree)
    (hcq : IsCoprime (E*D) Q) (hpq : IsCoprime P Q)
    (he : E ≠ 0) (hd : D ≠ 0) {c : K} (hc : c ≠ 0)
    (hm : 2*P.natDegree+D.natDegree < m) (hm' : 3*Q.natDegree < m)
    (hk : k+3*Q.natDegree = m+P.natDegree) (C₀ : K[X]) :
    ∃ L₀ : K[X], (∀ L ∈ targets E L₀ k, E ∣ Q^3*L - C₀*P ∧
      (Q^3*L-C₀*P).natDegree < E.natDegree+P.natDegree+m) ∧
      ∀ f : K[X] → Prop,
      ((targets E L₀ k).filter fun L => f (wr (E*D) L)).card =
        ((V K m).filter fun x => ∃ Y, critical c C₀ E D P x = Q^3*Y ∧ f Y).card *
          Fintype.card K ^ (P.natDegree-Q.natDegree) := by
  obtain ⟨L₀,hL⟩ := targets_exist hq hq0 hcq.of_mul_left_left hk (by omega) C₀
  refine ⟨L₀,hL,?_⟩
  intro f
  let T := targets E L₀ k
  have hlo (g : K[X] → Prop) :
      (T.filter fun L => g (wr (E*D) L)).card ≤
      ((V K m).filter fun x => ∃ Y, critical c C₀ E D P x = Q^3*Y ∧ g Y).card *
        Fintype.card K ^ (P.natDegree-Q.natDegree) :=
    transfer_card hp hs hb hq hh hcq he hd hc hm C₀ _ g
      (fun L h => (hL L (mem_filter.mp h).1).1) (fun L h => (hL L (mem_filter.mp h).1).2)
      (fun _ h => (mem_filter.mp h).2)
  have hsum := split_count (V K m) hq (critical c C₀ E D P) f
  have hmass := V_mass (m := m) hq hq0 hm' hcq.of_mul_left_left hcq.of_mul_left_right hpq hc C₀
  simp only [weight,←sum_filter,sum_const,smul_eq_mul,Nat.card_eq_fintype_card] at hmass
  have htot : ((V K m).filter fun x => Q^3 ∣ critical c C₀ E D P x).card *
      Fintype.card K ^ (P.natDegree-Q.natDegree) = T.card := by
    unfold T
    rw [targets_card he]
    apply (Nat.mul_right_cancel (show 0 < Fintype.card K ^ (2*Q.natDegree) from
      pow_pos Fintype.card_pos _))
    rw [mul_right_comm,hmass,←pow_add,←pow_add]
    congr 1
    omega
  rw [←hsum,add_mul] at htot
  have ht := @card_filter_add_card_filter_not _ T (fun L => f (wr (E*D) L)) _ (fun L => Classical.propDecidable _) 
  refine le_antisymm (hlo f) ?_
  have hneg := hlo (fun Y => ¬f Y)
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left hneg _).trans_eq (htot.trans ht.symm))
end
end CubicRows
end
