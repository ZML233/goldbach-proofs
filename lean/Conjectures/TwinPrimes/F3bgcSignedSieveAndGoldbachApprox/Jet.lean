import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches
import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction

/-
SPDX-License-Identifier: Apache-2.0
Prime row with a marked outer divisor. Completion in the two Wronskian
columns over one prime, following Du, Wang and Shen, 2612.02854, §3.
-/
namespace Paired
open Chowla02 Chowla05 Chowla05.Inverse Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section

variable {G H J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]
variable [Fintype G] [Fintype H] [Fintype J]

def zeros (A : G →+ H) : ℕ := (univ.filter fun z => A z = 0).card

def mass (A : G →+ H) (χ : AddChar H ℂ) : ℂ := ∑ z, χ (A z)

theorem mass_eq (A : G →+ H) :
    ∑ χ : AddChar H ℂ, ‖mass A χ‖ = (Fintype.card H:ℝ) * zeros A := by
  have sp (χ : AddChar H ℂ) : (‖mass A χ‖:ℂ) = mass A χ := by
    change (‖∑ z, χ.compAddMonoidHom A z‖:ℂ) = ∑ z, χ.compAddMonoidHom A z
    rw [AddChar.sum_eq_ite]
    split <;> simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp_rw [sp]
  unfold mass zeros
  rw [sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

def valChar (J : Type) [AddCommGroup J] (χ : AddChar H ℂ) : AddChar (H × J) ℂ :=
  χ.compAddMonoidHom (AddMonoidHom.fst H J)

def vertical (H J : Type) [AddCommGroup H] [AddCommGroup J] [Fintype H] :=
  (univ.erase (0 : AddChar H ℂ)).image (valChar J)

omit [Fintype H] [Fintype J] in
theorem valChar_inj : Function.Injective (valChar J (H := H)) := by
  intro a b h
  ext x
  exact congrArg (fun χ : AddChar (H × J) ℂ => χ (x,0)) h

omit [Fintype J] in
theorem vertical_mass (A : G →+ H × J) :
    ∑ χ ∈ vertical H J, ‖mass A χ‖ =
    (Fintype.card H:ℝ)*zeros ((AddMonoidHom.fst H J).comp A) - Fintype.card G := by
  let B := (AddMonoidHom.fst H J).comp A
  rw [vertical, sum_image valChar_inj.injOn, ← mass_eq]
  have h : ‖mass B 0‖ = Fintype.card G := by simp [mass]
  rw [← add_sum_erase _ (fun χ => ‖mass B χ‖) (mem_univ 0), h, add_comm, add_sub_cancel_right]
  rfl

theorem twisted_shift (F : H → ℂ) (b : H) (χ : AddChar H ℂ) :
    ‖∑ y, χ y * F (y+b)‖ = ‖∑ y, χ y * F y‖ := by
  rw [← one_mul (‖∑ y, χ y * F (y+b)‖), ← AddChar.norm_apply χ b, ← norm_mul, mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight b)]
  congr 1
  exact sum_congr rfl fun y _ => by
    rw [← mul_assoc, ← χ.map_add_eq_mul, add_comm]; rfl

theorem split_poisson (A : G →+ H × J) (f : H × J → ℂ) (b : H × J)
    (R S : ℝ) (hb : ∀ χ : AddChar (H × J) ℂ, ‖∑ y, χ y*f y‖ ≤
      R + if χ ∈ vertical H J then S else 0) :
    (Fintype.card (H × J) : ℝ) * ‖∑ z, f (A z + b)‖ ≤
      (Fintype.card (H × J):ℝ)*zeros A*R +
      ((Fintype.card H:ℝ)*zeros ((AddMonoidHom.fst H J).comp A) - Fintype.card G)*S := by
  let F (x : H × J) := f (x+b)
  have he : (Fintype.card (H × J):ℂ)*(∑ z, F (A z)) =
      ∑ χ : AddChar (H × J) ℂ, mass A χ * ∑ y, (-χ) y*F y := by
    have id (x : H × J) : (Fintype.card (H × J):ℂ)*F x =
        ∑ χ : AddChar (H × J) ℂ, χ x * ∑ y, (-χ) y*F y := by
      rw [coeffHat_inverse F x,mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [coeffHat,← mul_assoc,mul_comm (Fintype.card (H × J):ℂ),mul_assoc,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    rw [mul_sum]
    simp_rw [id]
    rw [sum_comm]
    exact sum_congr rfl fun χ _ => (sum_mul _ _ _).symm
  have hv (χ : AddChar (H × J) ℂ) : -χ ∈ vertical H J ↔ χ ∈ vertical H J := by
    constructor
    · rintro h
      obtain ⟨ψ,hψ,h⟩ := mem_image.mp h
      refine mem_image.mpr ⟨-ψ, mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hψ).1,
        mem_univ _⟩, ?_⟩
      exact (show valChar J (-ψ) = -(valChar J ψ) by rfl).trans (by rw [h,neg_neg])
    · rintro h
      obtain ⟨ψ,hψ,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨-ψ,mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hψ).1,mem_univ _⟩,rfl⟩
  rw [← vertical_mass A, ← mass_eq A, ← Complex.norm_natCast, ← norm_mul, he]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul, sum_mul]
  have he' : ∑ χ ∈ vertical H J, ‖mass A χ‖ * S =
      ∑ χ, if χ ∈ vertical H J then ‖mass A χ‖*S else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [he', ← sum_add_distrib]
  refine sum_le_sum fun χ _ => ?_
  rw [norm_mul, ← mul_ite_zero, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold F
  rw [twisted_shift]
  simpa only [hv] using hb (-χ)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {ψ : AddChar K ℂ} {z w : K}

omit [DecidableEq K] in
theorem linear_char (hψ : ψ ≠ 1) (χ : AddChar (K × K) ℂ) :
    ∃ l k : K, ∀ a b, χ (a,b) = ψ (l*a+k*b) := by
  have ht := ((Fintype.bijective_iff_injective_and_card ψ.mulShift).mpr
    ⟨AddChar.to_mulShift_inj_of_isPrimitive (.of_ne_one hψ),(AddChar.card_eq (α := K)).symm⟩).2
  obtain ⟨l,hl⟩ := ht (χ.compAddMonoidHom (AddMonoidHom.inl K K))
  obtain ⟨k,hk⟩ := ht (χ.compAddMonoidHom (AddMonoidHom.inr K K))
  refine ⟨l,k,fun a b => ?_⟩
  rw [ψ.map_add_eq_mul, ← AddChar.mulShift_apply, ← AddChar.mulShift_apply, hl, hk]
  change χ (a,b) = χ (a,0) * χ (0,b)
  rw [← χ.map_add_eq_mul]
  simp

theorem jet_zero_axis (hψ : ψ ≠ 1) (hz : z ≠ 0) :
    ‖jetMode ψ z 0 0 0 0 0‖ ≤ (Fintype.card K : ℝ)^2 := by
  have he : jetMode ψ z 0 0 0 0 0 = valueMode ψ z 0 := by
    simp only [jetMode, valueMode,zero_mul,add_zero]
  have h : ((CubicJet.nz K).filter fun u => z/u^2 + 0 = 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hu,hz'⟩ := mem_filter.mp hu
    exact div_ne_zero hz (pow_ne_zero _ (mem_filter.mp hu).2) ((add_zero _).symm.trans hz')
  rw [he,valueMode_exact ψ hψ,h,card_empty,Nat.cast_zero,mul_zero,zero_sub,norm_neg,norm_mul,
    Complex.norm_natCast]
  have hp : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp)]
  nlinarith

theorem jet_zero (hψ : ψ ≠ 1) (hn : z ≠ 0 ∨ w ≠ 0) :
    ‖jetMode ψ z w 0 0 0 0‖ ≤ (Fintype.card K : ℝ)^2 := by
  by_cases hz : z = 0
  · rw [jetMode_swap,hz]
    exact jet_zero_axis hψ (hn.resolve_left (not_not.mpr hz))
  rw [jetMode_shear ψ z w 0 0 0 0 (w/z),mul_div_cancel₀ _ hz,sub_self,zero_mul,sub_zero]
  exact jet_zero_axis hψ hz

abbrev Four (K : Type) := (K × K) × (K × K)

def row (ψ : AddChar K ℂ) (z w : K) (t : Four K) : ℂ :=
  let d := t.1.1*t.2.2-t.2.1*t.1.2
  if d ≠ 0 then ψ ((z*t.1.1+w*t.1.2)/d^2) else 0

theorem row_hat [CharP K 3] (hψ : ψ ≠ 1) (hn : z ≠ 0 ∨ w ≠ 0) (χ : AddChar (Four K) ℂ) :
    ‖∑ y, χ y * row ψ z w y‖ ≤ 4*(Fintype.card K:ℝ)^2 +
      if χ ∈ vertical (K × K) (K × K) then 2*(Fintype.card K:ℝ)^3 else 0 := by
  let ξ := χ.compAddMonoidHom (AddMonoidHom.inl (K × K) (K × K))
  obtain ⟨l,k,h⟩ := linear_char hψ ξ
  obtain ⟨α,β,h'⟩ := linear_char hψ (χ.compAddMonoidHom (AddMonoidHom.inr (K × K) (K × K)))
  have hc (a b c d : K) : χ ((a,b),(c,d)) = ψ (l*a+k*b+(α*c+β*d)) := by
    rw [ψ.map_add_eq_mul, ← h, ← h']
    change χ ((a,b),(c,d)) = χ ((a,b),0) * χ (0,(c,d))
    rw [← χ.map_add_eq_mul]; simp
  have he : (∑ y, χ y * row ψ z w y) = jetMode ψ z w l k α β := by
    simp only [Fintype.sum_prod_type,jetMode]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
      sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [hc]
    simp only [row]
    split
    · rw [← ψ.map_add_eq_mul]
      congr 1
      ring
    · rw [mul_zero]
  rw [he]
  have hp : 0 ≤ if χ ∈ vertical (K × K) (K × K) then 2*(Fintype.card K:ℝ)^3 else 0 :=
    by split <;> positivity
  by_cases h0 : α = 0 ∧ β = 0
  · obtain ⟨rfl,rfl⟩ := h0
    have hd : valChar (K × K) ξ = χ := by
      ext ⟨⟨a,b⟩,⟨c,d⟩⟩
      change ξ (a,b) = χ ((a,b),(c,d))
      rw [h,hc]; simp
    by_cases hx : ξ = 0
    · have ht (a b : K) : ψ (l*a+k*b) = 1 := by rw [← h,hx]; rfl
      have hz : jetMode ψ z w l k 0 0 = jetMode ψ z w 0 0 0 0 := by
        unfold jetMode
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
          sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
        simp only [zero_mul,add_zero]
        rw [add_assoc, ψ.map_add_eq_mul, ht, mul_one]
      rw [hz]
      linarith [jet_zero hψ hn, sq_nonneg (Fintype.card K:ℝ)]
    have hv : χ ∈ vertical (K × K) (K × K) := mem_image.mpr ⟨ξ,mem_erase.mpr ⟨hx,mem_univ _⟩,hd⟩
    rw [ite_eq_left hv]
    exact (jetMode_value ψ hψ _ _ _ _ hn).trans (le_add_of_nonneg_left (by positivity))
  exact (jetMode_regular ψ hψ _ _ _ _ _ _ (not_and_or.mp h0)).trans (le_add_of_nonneg_right hp)

variable {m n x : ℕ}

def localCost (x m n : ℕ) : ℕ := 2*x + (m-2*x) + (n-2*x)

theorem local_arith (m n x : ℕ) :
    (3:ℝ)^(4*x)*3^(m-2*x+(n-2*x))*(4*(3^x)^2) +
      (3^(2*x)*3^(m-x+(n-x)) - 3^(m+n))*(2*(3^x)^3) ≤
      3^(4*x)*(6*3^localCost x m n) := by
  let d := 4*x+localCost x m n
  have he : (3:ℝ)^(4*x)*3^(m-2*x+(n-2*x))*(4*(3^x)^2) = 4*3^d := by
    rw [← pow_mul,← pow_add,mul_left_comm _ 4,← pow_add]
    congr 2
    unfold d localCost
    omega
  rw [he,← pow_add,mul_left_comm _ 6,← pow_add]
  change _ ≤ 6*3^d
  by_cases h : x ≤ m ∧ x ≤ n
  · rw [show 2*x+(m-x+(n-x)) = m+n by omega,sub_self,zero_mul,add_zero]
    gcongr
    norm_num
  have h₁ : (3:ℝ)^(2*x+(m-x+(n-x)))*(2*(3^x)^3) ≤ 2*3^d := by
    rw [← pow_mul,mul_left_comm _ 2,← pow_add]
    apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ?_) (by norm_num)
    unfold d localCost
    omega
  linarith only [h₁, show 0 ≤ (3:ℝ)^(m+n)*(2*(3^x)^3) by positivity]

theorem row_complete [CharP K 3] (hψ : ψ ≠ 1) (hn : z ≠ 0 ∨ w ≠ 0)
    (A : G →+ Four K) (b : Four K) (hk : Fintype.card K = 3^x)
    (hg : Fintype.card G = 3^(m+n))
    (ha : zeros A = 3^(m-2*x+(n-2*x)))
    (hv : zeros ((AddMonoidHom.fst (K × K) (K × K)).comp A) = 3^(m-x+(n-x))) :
    ‖∑ t, row ψ z w (A t+b)‖ ≤ 6*(3:ℝ)^localCost x m n := by
  have h := split_poisson A (row ψ z w) b _ _ (row_hat hψ hn)
  simp only [Fintype.card_prod, hk,ha,hv,hg,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [← pow_add,← pow_add, show x+x+(x+x) = 4*x by omega, show x+x = 2*x by omega] at h
  exact (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 3^(4*x))).mp
    (h.trans (local_arith _ _ _))

variable {P R : R3}

theorem zeroCount [Fintype (V3 m)] (hP : P ≠ 0) :
    (univ.filter fun a : V3 m => P ∣ a.val).card = 3^(m-P.natDegree) := by
  have hh := boundFiber_filter_card (m := m) hP 0 0
  simp only [Submodule.coe_zero, sub_zero, tsub_zero] at hh
  refine Eq.trans (congrArg card ?_) hh
  ext a
  simp [mem_degreeLT.mp a.property]

omit [Fintype H] in
theorem zeroProd [Fintype (V3 m)] [Fintype (V3 n)] {A : V3 m × V3 n →+ H}
    (hP : P ≠ 0) (h : ∀ z, A z = 0 ↔ P ∣ z.1.val ∧ P ∣ z.2.val) :
    zeros A = 3^((m-P.natDegree)+(n-P.natDegree)) := by
  have he : (univ.filter fun z => A z = 0) = (univ.filter fun a : V3 m => P ∣ a.val) ×ˢ
      (univ.filter fun b : V3 n => P ∣ b.val) := by ext; simp [h]
  rw [zeros,he,card_product,zeroCount hP,zeroCount hP,pow_add]

def tuple (P L U : R3) : Four (AdjoinRoot P) :=
  ((AdjoinRoot.mk P L,AdjoinRoot.mk P U),
    (AdjoinRoot.mk P (derivative L),AdjoinRoot.mk P (derivative U)))

def colMap (P R : R3) (m n : ℕ) : V3 m × V3 n →+ Four (AdjoinRoot P) where
  toFun z := tuple P (R*z.1.val) (R*z.2.val)
  map_zero' := by simp [tuple,Prod.mk_zero_zero]
  map_add' := by intros; simp [tuple,mul_add,Prod.mk_add_mk]

theorem colMap_zeros [Fintype (V3 m)] [Fintype (V3 n)] (hc : IsCoprime P R)
    (hi : Irreducible P) :
    zeros (colMap P R m n) = 3^(m-2*P.natDegree+(n-2*P.natDegree)) := by
  rw [← natDegree_pow P]
  apply zeroProd (pow_ne_zero _ hi.ne_zero)
  intro v
  have eq (F : R3) : P ∣ R*F ∧ P ∣ derivative (R*F) ↔ P^2 ∣ F :=
    (jet_zero_iff_sq (PerfectField.separable_of_irreducible hi) _).trans
      ⟨hc.pow_left.dvd_of_dvd_mul_left, fun h => h.mul_left _⟩
  have e (A B : R3) : (AdjoinRoot.mk P A,AdjoinRoot.mk P B) = 0 ↔ P ∣ A ∧ P ∣ B :=
    Prod.ext_iff.trans (and_congr AdjoinRoot.mk_eq_zero AdjoinRoot.mk_eq_zero)
  change tuple P (R*v.1.val) (R*v.2.val) = 0 ↔ _
  exact Prod.ext_iff.trans ((and_congr (e _ _) (e _ _)).trans
    (and_and_and_comm.trans (and_congr (eq _) (eq _))))

theorem val_zeros [Fintype (V3 m)] [Fintype (V3 n)] (hc : IsCoprime P R) (hp : P ≠ 0) :
    zeros ((AddMonoidHom.fst _ _).comp (colMap P R m n)) =
    3^(m-P.natDegree+(n-P.natDegree)) := by
  apply zeroProd hp
  intro v
  exact Prod.ext_iff.trans (and_congr
    (AdjoinRoot.mk_eq_zero.trans ⟨hc.dvd_of_dvd_mul_left,fun h => h.mul_left _⟩)
    (AdjoinRoot.mk_eq_zero.trans ⟨hc.dvd_of_dvd_mul_left,fun h => h.mul_left _⟩))

theorem tuple_add (P L U A B : R3) :
    tuple P (L+A) (U+B) = tuple P L U + tuple P A B := by
  simp [tuple,Prod.mk_add_mk]

theorem row_box (hd : P.Monic) (hi : Irreducible P) (hc : IsCoprime P R)
    [Fact (Irreducible P)] (ψ : AddChar (AdjoinRoot P) ℂ) (hp : ψ ≠ 1)
    {z w : AdjoinRoot P} (hn : z ≠ 0 ∨ w ≠ 0)
    (L U : R3) (l k δ : ℕ) :
    ‖∑ E ∈ boundFiber R l δ L, ∑ F ∈ boundFiber R k δ U, row ψ z w (tuple P E F)‖ ≤
      6*(3:ℝ)^localCost P.natDegree (l-δ-R.natDegree) (k-δ-R.natDegree) := by
  let _ := crtField hd
  let _ : CharP (AdjoinRoot P) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot P)).injective 3
  let _ := boxFintype (l-δ-R.natDegree)
  let _ := boxFintype (k-δ-R.natDegree)
  have hR : R ≠ 0 := fun h => hi.not_isUnit (isCoprime_zero_right.mp (h ▸ hc))
  have h := row_complete hp hn (colMap P R (l-δ-R.natDegree) (k-δ-R.natDegree))
    (tuple P L U) (crtField_card hd)
    (by rw [Fintype.card_prod,degreeLT_card_three,degreeLT_card_three,pow_add])
    (colMap_zeros hc hi) (val_zeros hc hi.ne_zero)
  simp_rw [boundFiber_sum hR]
  rw [Fintype.sum_prod_type] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    rw [tuple_add, add_comm]; rfl

theorem row_mul (ψ : AddChar K ℂ) (z w z' w' : K) (t : Four K) :
    row ψ z w t * conj (row ψ z' w' t) = row ψ (z-z') (w-w') t := by
  simp only [row]
  split
  · rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, ← ψ.map_add_eq_mul]
    congr 1
    ring
  rw [zero_mul]

theorem row_le (ψ : AddChar K ℂ) (z w : K) (t : Four K) : ‖row ψ z w t‖ ≤ 1 := by
  simp only [row]
  split
  · exact (AddChar.norm_apply _ _).le
  simp

abbrev Coords := R3 × R3
abbrev Index := R3 × Coords

def params (m n : ℕ) := (basisBox m ×ˢ basisBox n).erase ((0,0) : Coords)
def grid (S : Finset R3) (m n : ℕ) : Finset Index := S ×ˢ params m n
def coeff (P : R3) (a : R3 → AdjoinRoot P) (i : Index) :=
  (a i.1 * (AdjoinRoot.mk P i.2.1)^3, a i.1 * (AdjoinRoot.mk P i.2.2)^3)

theorem params_le : (params m n).card ≤ 3^(m+n) := by
  refine (card_le_card (erase_subset _ _)).trans ?_
  rw [card_product,basisBox_card,basisBox_card,pow_add]

theorem grid_le {S : Finset R3} {u : ℕ} (hs : S.card ≤ 3^u) :
    (grid S m n).card ≤ 3^(u+m+n) := by
  rw [grid,card_product,add_assoc,pow_add]
  exact Nat.mul_le_mul hs params_le

theorem grid_mem {S : Finset R3} {i : Index} (hi : i ∈ grid S m n) :
    i.1 ∈ S ∧ i.2 ≠ (0,0) ∧ i.2.1.degree < ↑m ∧ i.2.2.degree < ↑n := by
  simpa only [grid,params,mem_product,mem_erase,basisBox_mem] using hi

theorem residue_ne {F : R3} (hf : F ≠ 0) (hd : F.degree < ↑P.natDegree) :
    AdjoinRoot.mk P F ≠ 0 := fun h => ((natDegree_lt_iff_degree_lt hf).mpr hd).not_ge
      (natDegree_le_of_dvd (AdjoinRoot.mk_eq_zero.mp h) hf)

theorem cross_zero {A B C D : R3} (ha : A.degree < ↑m) (hb : B.degree < ↑n)
    (hc : C.degree < ↑m) (hd : D.degree < ↑n) (hs : m+n ≤ P.natDegree)
    (he : AdjoinRoot.mk P A*AdjoinRoot.mk P D = AdjoinRoot.mk P C*AdjoinRoot.mk P B) :
    A*D-C*B = 0 := by
  by_contra hn
  have h (X Y : R3) (hx : X.degree < ↑m) (hy : Y.degree < ↑n) :
      (X*Y).degree < ↑P.natDegree := by
    by_cases hz : X*Y = 0
    · simp [hz]
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hz
    replace hx := (natDegree_lt_iff_degree_lt h₁).mpr hx
    replace hy := (natDegree_lt_iff_degree_lt h₂).mpr hy
    rw [← natDegree_lt_iff_degree_lt hz, natDegree_mul h₁ h₂]
    omega
  apply residue_ne (P := P) hn ((degree_sub_le _ _).trans_lt
    (max_lt (h A D ha hd) (h C B hc hb)))
  rw [map_sub,map_mul,map_mul,he,sub_self]

variable {S : Finset R3} {a : R3 → AdjoinRoot P} {i j : Index}

theorem parallel [Fact (Irreducible P)] (ha : ∀ M ∈ S, a M ≠ 0)
    (hi : i ∈ grid S m n) (hj : j ∈ grid S m n)
    (hs : m+n ≤ P.natDegree) (he : coeff P a i = coeff P a j) :
    i.2.1*j.2.2-j.2.1*i.2.2 = 0 := by
  let _ : CharP (AdjoinRoot P) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot P)).injective 3
  obtain ⟨h,_,h₁,h₂⟩ := grid_mem hi
  obtain ⟨_,_,h₃,h₄⟩ := grid_mem hj
  refine cross_zero h₁ h₂ h₃ h₄ hs ?_
  apply (frobenius (AdjoinRoot P) 3).injective
  simp only [map_mul,frobenius_def]
  apply mul_left_cancel₀ (ha i.1 h)
  obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
  rw [← mul_assoc,he₁, mul_left_comm (a i.1), he₂]
  ring

theorem unscale [Fact (Irreducible P)] (ha : Set.InjOn a S) (hi : i ∈ grid S m n)
    (hj : j ∈ grid S m n) (hs : m+n ≤ P.natDegree)
    (he : coeff P a i = coeff P a j) (ht : i.2 = j.2) : i = j := by
  obtain ⟨h,h0,h₁,h₂⟩ := grid_mem hi
  refine Prod.ext (ha h (grid_mem hj).1 ?_) ht
  unfold coeff at he
  rw [← ht] at he
  by_cases hz : i.2.1 = 0
  · have hz' : i.2.2 ≠ 0 := fun e => h0 (Prod.ext hz e)
    exact mul_right_cancel₀ (pow_ne_zero 3 (residue_ne hz'
      (h₂.trans_le (Nat.cast_le.mpr (by omega : n ≤ P.natDegree))))) (Prod.mk.inj he).2
  exact mul_right_cancel₀ (pow_ne_zero 3 (residue_ne hz
    (h₁.trans_le (Nat.cast_le.mpr (by omega : m ≤ P.natDegree))))) (Prod.mk.inj he).1

theorem grid_diag [Fact (Irreducible P)] (ha : ∀ M ∈ S, a M ≠ 0) (hi : Set.InjOn a S)
    (hs : m+n ≤ P.natDegree) (hk : n ≤ m) :
    (((grid S m n) ×ˢ (grid S m n)).filter fun ij => coeff P a ij.1 = coeff P a ij.2).card ≤
      S.card*((9*m+1)*3^(2*m)) := by
  let f (t : Index × Index) := (t.1.1,t.1.2,t.2.2)
  let U := basisBox m ×ˢ basisBox n
  let C := (U ×ˢ U).filter fun t => t.1.1*t.2.2 - t.2.1*t.1.2 = 0
  refine le_trans (b := (S ×ˢ C).card) ?_ ?_
  · apply card_le_card_of_injOn f
    · intro t ht
      obtain ⟨h,hc⟩ := mem_filter.mp ht
      obtain ⟨h₁,h₂⟩ := mem_product.mp h
      have h' (i : Index) (hi : i ∈ grid S m n) := mem_erase.mp (mem_product.mp hi).2
      exact mem_product.mpr ⟨(grid_mem h₁).1, mem_filter.mpr
        ⟨mem_product.mpr ⟨(h' _ h₁).2,(h' _ h₂).2⟩,parallel ha h₁ h₂ hs hc⟩⟩
    intro t ht u hu he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₂
    have h : t.1 = u.1 := Prod.ext h₁ h₃
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    exact Prod.ext h (unscale hi (mem_product.mp ht).2 (mem_product.mp hu).2 hs
      (ht'.symm.trans (by rw [h,hu'])) h₄)
  rw [card_product]
  exact Nat.mul_le_mul_left _ (countParallel_card hk)

def atom [Fact (Irreducible P)] (ψ : AddChar (AdjoinRoot P) ℂ)
    (a : R3 → AdjoinRoot P) (i : Index) (t : Coords) :=
  row ψ (coeff P a i).1 (coeff P a i).2 (tuple P t.1 t.2)

def totalCost (x u m n l k : ℕ) : ℝ :=
  (9*(m:ℝ)+1)*3^(u+2*m+(l+k)) + 6*3^((u+m+n)*2+localCost x l k)

theorem block [Fact (Irreducible P)] (hd : P.Monic) (hir : Irreducible P)
    (hc : IsCoprime P R) (ψ : AddChar (AdjoinRoot P) ℂ) (hp : ψ ≠ 1)
    (ha : ∀ M ∈ S, a M ≠ 0) (hi : Set.InjOn a S)
    {u : ℕ} (hS : S.card ≤ 3^u) (hs : m+n ≤ P.natDegree) (hk : n ≤ m)
    (w : Index → ℂ) (hw : ∀ i ∈ grid S m n, ‖w i‖ ≤ 1)
    (L U : R3) (l k δ : ℕ) :
    ∑ E ∈ boundFiber R l δ L, ∑ F ∈ boundFiber R k δ U,
      ‖∑ i ∈ grid S m n, w i * atom ψ a i (E,F)‖^2 ≤
      totalCost P.natDegree u m n (l-δ-R.natDegree) (k-δ-R.natDegree) := by
  let _ := crtField hd
  let T := (boundFiber R l δ L) ×ˢ (boundFiber R k δ U)
  let B := grid S m n
  let W := B ×ˢ B
  let p (z : Index × Index) := coeff P a z.1 = coeff P a z.2
  let f (z : Index × Index) := ‖∑ t ∈ T, atom ψ a z.1 t * conj (atom ψ a z.2 t)‖
  let l' := l-δ-R.natDegree
  let k' := k-δ-R.natDegree
  have he : (∑ t ∈ T, ‖∑ i ∈ B, w i * atom ψ a i t‖^2) ≤ ∑ z ∈ W, f z := by
    conv_rhs => rw [sum_product]
    exact energy B T w (atom ψ a) hw
  rw [sum_product] at he
  refine he.trans ?_
  have hR : R ≠ 0 := fun h => hir.not_isUnit (isCoprime_zero_right.mp (h ▸ hc))
  have h₁ (z : Index × Index) (_ : z ∈ W.filter p) : f z ≤ (3:ℝ)^(l'+k') := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
    · intro t _
      rw [norm_mul,RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (row_le _ _ _ _)).trans (row_le _ _ _ _)
    rw [nsmul_eq_mul,mul_one]
    simp only [T,card_product,boundFiber_card hR,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    exact le_rfl
  have h₂ (z : Index × Index) (hz : z ∈ W.filter fun z => ¬p z) :
      f z ≤ 6*(3:ℝ)^localCost P.natDegree l' k' := by
    have h := (mem_filter.mp hz).2
    unfold f atom
    rw [sum_product]
    simp_rw [row_mul]
    apply row_box hd hir hc ψ hp
    by_contra! h'
    exact h (Prod.ext (sub_eq_zero.mp h'.1) (sub_eq_zero.mp h'.2))
  rw [← sum_filter_add_sum_filter_not W p f]
  refine add_le_add ((sum_le_card_nsmul _ _ _ h₁).trans ?_) ((sum_le_card_nsmul _ _ _ h₂).trans ?_)
  · have h : ((W.filter p).card:ℝ) ≤ (3:ℝ)^u*((9*m+1)*3^(2*m)) := by
      exact_mod_cast (grid_diag ha hi hs hk).trans (Nat.mul_le_mul_right _ hS)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
    rw [pow_add _ (u+2*m),pow_add]
    unfold l' k'
    ring
  · have h : ((W.filter fun z => ¬p z).card:ℝ) ≤ ((3:ℝ)^(u+m+n))^2 := by
      have ht : W.card ≤ (3^(u+m+n))^2 := by
        rw [card_product,← sq]
        exact Nat.pow_le_pow_left (grid_le hS) _
      exact_mod_cast (card_filter_le _ _).trans ht
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
    rw [pow_add _ ((u+m+n)*2),pow_mul]
    unfold l' k'
    ring

def near (R : R3) (l δ : ℕ) (e f : R3) := R ∣ e-f ∧ (e-f).degree < ↑(l-δ)

theorem near.refl (R : R3) (l δ : ℕ) (e : R3) : near R l δ e e := by simp [near]

variable {l k δ : ℕ} {e f g : R3}

theorem near.swap (h : near R l δ e f) : near R l δ f e :=
  ⟨dvd_sub_comm.mp h.1, by rw [← neg_sub,degree_neg]; exact h.2⟩

theorem near.trans (h : near R l δ e f) (h' : near R l δ f g) : near R l δ e g := by
  unfold near
  rw [← sub_add_sub_cancel e f g]
  exact ⟨dvd_add h.1 h'.1,(degree_add_le _ _).trans_lt (max_lt h.2 h'.2)⟩

def fiber (R : R3) (l k δ : ℕ) (s t : Coords) :=
  near R l δ s.1 t.1 ∧ near R k δ s.2 t.2

variable {s t v : Coords}

theorem fiber.refl (R : R3) (l k δ : ℕ) (s : Coords) : fiber R l k δ s s :=
  ⟨near.refl _ _ _ _,near.refl _ _ _ _⟩

theorem fiber.swap (h : fiber R l k δ s t) : fiber R l k δ t s :=
  ⟨h.1.swap,h.2.swap⟩

theorem fiber.trans (h : fiber R l k δ s t) (h' : fiber R l k δ t v) : fiber R l k δ s v :=
  ⟨h.1.trans h'.1,h.2.trans h'.2⟩

def represents (T : Finset R3) (l k : ℕ) (s : Coords) :=
  W s.1 s.2 ∈ T ∧ s.1.natDegree = l ∧ s.2.natDegree = k

variable {T : Finset R3}

theorem extend (w : Coords → Index → ℂ)
    (hb : ∀ s, represents T l k s → ∀ i ∈ grid S m n, ‖w s i‖ ≤ 1)
    (hw : ∀ s t, represents T l k s → represents T l k t →
      fiber R (l+1) (k+1) δ s t → ∀ i ∈ grid S m n, w s i = w t i) :
    ∃ g : Coords → Index → ℂ, (∀ t, ∀ i ∈ grid S m n, ‖g t i‖ ≤ 1) ∧
    (∀ t, represents T l k t → ∀ i ∈ grid S m n, g t i = w t i) ∧
    ∀ s t, fiber R (l+1) (k+1) δ s t → ∀ i ∈ grid S m n, g s i = g t i := by
  let p (s t : Coords) := represents T l k t ∧ fiber R (l+1) (k+1) δ t s
  let F (P : Coords → Prop) := if h : ∃ t, P t then w h.choose else (0 : Index → ℂ)
  refine ⟨fun s => F (p s),?_,?_,?_⟩
  · intro s i hi
    change ‖F (p s) i‖ ≤ 1
    unfold F
    split
    · exact hb _ (Exists.choose_spec ‹∃ t, p s t›).1 i hi
    simp
  · intro t ht i hi
    have h : ∃ s, p t s := ⟨t,ht,fiber.refl _ _ _ _ _⟩
    change F (p t) i = w t i
    rw [show F (p t) = w h.choose from dite_eq_left h]
    exact hw _ _ h.choose_spec.1 ht h.choose_spec.2 i hi
  · intro s t h i _
    have hst : p s = p t := by
      funext v
      exact propext ⟨fun hv => ⟨hv.1,hv.2.trans h⟩,fun hv => ⟨hv.1,hv.2.trans h.swap⟩⟩
    change F (p s) i = F (p t) i
    rw [hst]

theorem layer [Fact (Irreducible P)] (hd : P.Monic) (hir : Irreducible P)
    (hc : IsCoprime P R) (ψ : AddChar (AdjoinRoot P) ℂ) (hp : ψ ≠ 1)
    (ha : ∀ M ∈ S, a M ≠ 0) (hi : Set.InjOn a S)
    {u b : ℕ} (hS : S.card ≤ 3^u) (hs : m+n ≤ P.natDegree) (hk : n ≤ m)
    (hT : ∀ Z ∈ T, Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = k)
    (hh : 3*b ≤ k-l+2)
    (f : R3 → ℂ) (w : Coords → Index → ℂ)
    (hb : ∀ s, represents T l k s → ∀ i ∈ grid S m n, ‖w s i‖ ≤ 1)
    (hw : ∀ s t, represents T l k s → represents T l k t →
      fiber R (l+1) (k+1) δ s t → ∀ i ∈ grid S m n, w s i = w t i)
    (hf : ∀ s, represents T l k s → f (W s.1 s.2) = ∑ i ∈ grid S m n, w s i * atom ψ a i s)
    (C : ℝ) (hc' : totalCost P.natDegree u m n (l+1-δ-R.natDegree) (k+1-δ-R.natDegree) ≤
      3^((l+1-δ-R.natDegree)+(k+1-δ-R.natDegree))*C) :
    (3:ℝ)^(2*b) * ‖∑ Z ∈ T, f Z‖^2 ≤ (3:ℝ)^(2*(l+k+2))*C := by
  obtain ⟨g,hb',hg,hg'⟩ := extend w hb hw
  let G (t : Coords) := ∑ i ∈ grid S m n, g t i * atom ψ a i t
  have hR : R ≠ 0 := fun h => hir.not_isUnit (isCoprime_zero_right.mp (h ▸ hc))
  refine varColumns hh hT f G ?_ hR δ C ?_
  · rintro _ hz t rfl he hf'
    have h : represents T l k t := ⟨hz,he,hf'⟩
    rw [hf t h]
    exact sum_congr rfl fun i hi => by rw [hg t h i hi]
  intro x y
  refine le_trans (le_of_eq ?_)
    ((block hd hir hc ψ hp ha hi hS hs hk (g (x.val,y.val)) (hb' _) x.val y.val
      (l+1) (k+1) δ).trans hc')
  refine sum_congr rfl fun e he => sum_congr rfl fun f hf => ?_
  have h : fiber R (l+1) (k+1) δ (e,f) (x.val,y.val) :=
    ⟨(boundFiber_mem hR _ _ _ _).mp he,(boundFiber_mem hR _ _ _ _).mp hf⟩
  exact congrArg (fun z : ℂ => ‖z‖^2) (sum_congr rfl fun i hi => by rw [hg' _ _ h i hi])

end
end Paired

namespace Paired
open Chowla02 Chowla05 Chowla05.Inverse Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section

def gap (t j : ℕ) := (3*t-2*j)/3

def widthC (t r j l : ℕ) := (r+(2*t-j)+2-l)/3

structure Sixth (N t r j x u : ℕ) : Prop where
  hr : 10000 ≤ r
  margin : j+10*r ≤ 2*t
  head : N+2 ≤ j+r
  upper : j ≤ N
  first : gap t j+400*r ≤ u
  inc : u ≤ x
  second : 2*gap t j+2*x+400*r ≤ t
  small : 9*(t+2)+7 ≤ 3^r

structure Heights (t r j l k b m n : ℕ) : Prop where
  hk : l ≤ k
  sum : l+k = t+1
  skew : b = (k-l)/3
  hm : m = widthC t r j l
  hn : n = widthC t r j k

variable {N t r j x u l k b m n : ℕ}

theorem Heights.big (H : Heights t r j l k b m n) (hr : 10000 ≤ r)
    (h : gap t j+60*r < b) : m+n+20*r ≤ b := by
  obtain ⟨hk,hs,hb,hm,hn⟩ := H
  unfold gap at h
  unfold widthC at hm hn
  omega

theorem Heights.limits (H : Heights t r j l k b m n) (hr : 10000 ≤ r)
    (h : b ≤ gap t j+60*r) :
    n ≤ m ∧ 2*m ≤ gap t j+b+2*r ∧ m+n ≤ gap t j+34*r ∧ m ≤ t+2+r := by
  obtain ⟨hk,hs,hb,hm,hn⟩ := H
  unfold gap at *
  unfold widthC at hm hn
  omega

theorem Sixth.cost (B : Sixth N t r j x u) (H : Heights t r j l k b m n)
    (h : b ≤ gap t j+60*r) {p q : ℕ} (hp : l ≤ p+8*r) (hq : k ≤ q+8*r) :
    (u+m+n)*2+localCost x p q+40*r ≤ p+q+(2*u+2*b) := by
  obtain ⟨_,_,hm,_⟩ := H.limits B.hr h
  have hx := B.first.trans B.inc
  have hs := B.second
  have hl := H.hk
  have hk := H.skew
  have ht := H.sum
  unfold localCost
  omega

theorem Sixth.price (B : Sixth N t r j x u) (H : Heights t r j l k b m n)
    (h : b ≤ gap t j+60*r) {p q : ℕ} (hp : l ≤ p+8*r) (hq : k ≤ q+8*r) :
    totalCost x u m n p q ≤ 3^(p+q)*((3:ℝ)^(2*u+2*b)/3^(32*r)) := by
  have hc := B.cost H h hp hq
  have h₁ := B.first
  have h₂ := B.hr
  have ht := B.second
  obtain ⟨_,hm,_,_⟩ := H.limits h₂ h
  have h₃ : (9*(m:ℝ)+1)+6 ≤ 3^r := by
    exact_mod_cast le_trans (by omega : 9*m+1+6 ≤ 9*(t+2)+7) B.small
  let d := p+q+(2*u+2*b)-33*r
  have hu : u+2*m+(p+q) ≤ d := by unfold d; omega
  have hv : (u+m+n)*2+localCost x p q ≤ d := by unfold d; omega
  unfold totalCost
  have Hle (a : ℕ) (ha : a ≤ d) : (3:ℝ)^a ≤ 3^d := pow_le_pow_right₀ (by norm_num) ha
  refine (add_le_add (mul_le_mul_of_nonneg_left (Hle _ hu) (by positivity))
    (mul_le_mul_of_nonneg_left (Hle _ hv) (by norm_num))).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold d; omega)

theorem save_sq {v : ℝ} (hr : 10000 ≤ r) (hs : l+k = t+1)
    (h : (3:ℝ)^(2*b)*v^2 ≤ 3^(2*(l+k+2))*(3^(2*u+2*b)/3^(32*r))) :
    v * 3^(12*r) ≤ 3^(t+u) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^(2*b))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

variable {P p q F : R3} {S T : Finset R3} {V A : R3 → R3} {w : R3 → ℂ}
variable {χ : AddChar (V3 N) ℂ} {y z : Coords}

def valAt (s c : Coords) := basisValue s.1 s.2 c
def detAt (s : Coords) := W s.1 s.2

def multiplier [Fact (Irreducible P)] (p q : R3) (A : R3 → R3) (M : R3) : AdjoinRoot P :=
  AdjoinRoot.mk P (A M) / (AdjoinRoot.mk P p * AdjoinRoot.mk P q ^ 3)

def fixed (p q : R3) (V : R3 → R3) (χ : AddChar (V3 N) ℂ)
    (s c : Coords) : ℂ :=
  let B := valAt s c /ₘ p
  if p ∣ valAt s c ∧ resTest (detAt s) q B χ then Single.phase (detAt s) (V (detAt s)) B
  else 0

def localSum (S : Finset R3) (P p q : R3) (j : ℕ) (V A : R3 → R3) (χ : AddChar (V3 N) ℂ)
    (w : R3 → ℂ) (Z : R3) : ℂ :=
  ∑ M ∈ S, w M * ∑ B ∈ resBox Z 1 p q j χ,
    Single.phase Z (V Z) B * localValue P (B*A M) q Z

structure DataVI (P p q F : R3) (N t r j u : ℕ) (S T : Finset R3) (A V : R3 → R3)
    (w : R3 → ℂ) : Prop where
  room : Sixth N t r j P.natDegree u
  mon : P.Monic
  prime : Irreducible P
  axis : p.Monic
  axisPrime : Irreducible p
  pd : p.natDegree = r
  low : q.Monic
  qd : 3*q.natDegree ≤ r
  lift : F.natDegree ≤ N
  slots : ∀ Z ∈ T, Z.Monic ∧ Z.natDegree = t ∧ IsCoprime Z (derivative Z) ∧
    IsCoprime Z P ∧ IsCoprime Z q ∧ Z^2 ∣ q^3*V Z-F
  labels : S.card ≤ 3^u
  nonzero : ∀ M ∈ S, ¬P ∣ A M
  inj : ∀ M ∈ S, ∀ M' ∈ S, P ∣ A M-A M' → M = M'
  amp : ∀ M ∈ S, ‖w M‖ ≤ 1

theorem DataVI.small (H : DataVI P p q F N t r j u S T A V w) :
    IsCoprime P p ∧ IsCoprime P q ∧ IsCoprime p q := by
  have hr := H.room.hr
  have h := H.room.first.trans H.room.inc
  have hp := H.pd
  have hq := H.qd
  refine ⟨resSmall_irreducible H.axis.ne_zero H.prime (by omega),
    resSmall_irreducible H.low.ne_zero H.prime (by omega),?_⟩
  exact resSmall_irreducible H.low.ne_zero (by exact H.axisPrime) (by omega)

theorem DataVI.den [Fact (Irreducible P)] (H : DataVI P p q F N t r j u S T A V w) :
    AdjoinRoot.mk P p * AdjoinRoot.mk P q ^ 3 ≠ 0 :=
  mul_ne_zero (mt AdjoinRoot.mk_eq_zero.mp (H.prime.coprime_iff_not_dvd.mp H.small.1))
    (pow_ne_zero _ (mt AdjoinRoot.mk_eq_zero.mp (H.prime.coprime_iff_not_dvd.mp H.small.2.1)))

theorem DataVI.regular [Fact (Irreducible P)] (H : DataVI P p q F N t r j u S T A V w) :
    (∀ M ∈ S, multiplier (P := P) p q A M ≠ 0) ∧ Set.InjOn (multiplier (P := P) p q A) S := by
  refine ⟨fun M hM => div_ne_zero (mt AdjoinRoot.mk_eq_zero.mp (H.nonzero M hM)) H.den,?_⟩
  intro M hM M' hM' he
  exact H.inj M hM M' hM' (AdjoinRoot.mk_eq_mk.mp ((div_left_inj₀ H.den).mp he))

theorem DataVI.atom_eq [Fact (Irreducible P)] (H : DataVI P p q F N t r j u S T A V w)
    (i : Index) (h : p ∣ valAt y i.2) :
    localValue P (valAt y i.2 /ₘ p*A i.1) q (detAt y) =
    atom (jetResidueChar H.mon) (multiplier p q A) i y := by
  rw [localValue_eq H.mon]
  have ha : AdjoinRoot.mk P (detAt y) =
      (tuple P y.1 y.2).1.1*(tuple P y.1 y.2).2.2 -
        (tuple P y.1 y.2).2.1*(tuple P y.1 y.2).1.2 := by
    simp [tuple,detAt,W,hasseDeriv_one]
  let a := multiplier (P := P) p q A
  have he : AdjoinRoot.mk P (valAt y i.2 /ₘ p * A i.1) / (AdjoinRoot.mk P q)^3 =
      (coeff P a i).1*(tuple P y.1 y.2).1.1 + (coeff P a i).2*(tuple P y.1 y.2).1.2 := by
    obtain ⟨B,hB⟩ := h
    rw [hB,mul_divByMonic_cancel_left B H.axis,map_mul]
    have hv := congrArg (AdjoinRoot.mk P) hB
    simp only [valAt,basisValue,map_add,map_mul,map_pow] at hv
    have hn := left_ne_zero_of_mul H.den
    have hq : AdjoinRoot.mk P q ≠ 0 := mt AdjoinRoot.mk_eq_zero.mp (H.prime.coprime_iff_not_dvd.mp H.small.2.1)
    simp only [coeff,a,multiplier,tuple]
    field_simp
    linear_combination -AdjoinRoot.mk P (A i.1) * hv
  rw [he]
  simp only [invPhase,atom,row,← ha,a]
  by_cases hd : AdjoinRoot.mk P (detAt y) = 0 <;> simp [hd]

theorem fixed_le (p q : R3) (V : R3 → R3) (χ : AddChar (V3 N) ℂ) (s c : Coords) :
    ‖fixed p q V χ s c‖ ≤ 1 := by
  simp only [fixed]
  split
  · exact (AddChar.norm_apply _ _).le
  simp

def freeze (p q : R3) := (p*q^3)^2

theorem DataVI.frozen (H : DataVI P p q F N t r j u S T A V w) :
    IsCoprime P (freeze p q) ∧ (freeze p q).natDegree ≤ 4*r := by
  refine ⟨(H.small.1.mul_right H.small.2.1.pow_right).pow_right,?_⟩
  rw [Paired.freeze,natDegree_pow,natDegree_mul H.axis.ne_zero (H.low.pow 3).ne_zero,
    H.pd,natDegree_pow]
  have := H.qd
  omega

theorem DataVI.boundary (H : DataVI P p q F N t r j u S T A V w)
    (D : Heights t r j l k b m n) (hy : represents T l k y) (hz : represents T l k z)
    (hf : fiber (freeze p q) (l+1) (k+1) (3*r) y z)
    {c : Coords} (hc : c ∈ params m n) :
    BoundaryEq (p*q^3) (detAt y ^ 2 * p) (detAt z ^ 2 * p)
      (valAt y c) (valAt z c) (2*t+r) j N := by
  have hr := H.room.hr
  have hh := H.room.head
  have hm := H.room.margin
  have ht := H.room.second
  have hsum := D.sum
  obtain ⟨hy₁,hy₂,_⟩ := H.slots _ hy.1
  obtain ⟨hz₁,hz₂,_⟩ := H.slots _ hz.1
  have hc' (v : R3) (e f : ℕ) (hv : v ∈ basisBox e) (he : e = widthC t r j f) :
      v = 0 ∨ 3*v.natDegree+f+j < 2*t+r := by
    by_cases h : v = 0
    · exact Or.inl h
    have hd := (natDegree_lt_iff_degree_lt h).mpr ((basisBox_mem _ _).mp hv)
    unfold widthC at he
    right
    omega
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_erase.mp hc).2
  have hs := boundary_columns monic_one H.axis hy₁ hz₁ hy₂ hz₂
    hy.2.1.le hy.2.2.le hz.2.1.le hz.2.2.le hf.1.2 hf.2.2
    (H := p*q^3) hf.1.1 hf.2.1 hsum.symm (by omega) (by omega : N < 3*r+j)
    (by rw [H.pd,natDegree_one,add_zero] : 2*t+r = 2*(t+(1:R3).natDegree)+p.natDegree)
    (by omega) (hc' _ _ _ h₁ D.hm) (hc' _ _ _ h₂ D.hn)
  simpa only [mul_one,detAt,valAt,basisValue] using hs

theorem DataVI.stable (H : DataVI P p q F N t r j u S T A V w)
    (D : Heights t r j l k b m n) (hy : represents T l k y) (hz : represents T l k z)
    (hf : fiber (freeze p q) (l+1) (k+1) (3*r) y z)
    {c : Coords} (hc : c ∈ params m n) (χ : AddChar (V3 N) ℂ) :
    fixed p q V χ y c = fixed p q V χ z c := by
  have hb := H.boundary D hy hz hf hc
  have hd : p ∣ valAt y c ↔ p ∣ valAt z c :=
    dvd_iff_dvd_of_dvd_sub ((dvd_mul_right _ _).trans hb.low)
  obtain ⟨hy₁,_,_,_,hy₂,hy₃⟩ := H.slots _ hy.1
  obtain ⟨hz₁,_,_,_,hz₂,hz₃⟩ := H.slots _ hz.1
  have h₁ : IsCoprime (q^3) (detAt y^2*p) :=
    (hy₂.symm.pow_right.mul_right H.small.2.2.symm).pow_left
  have h₂ : IsCoprime (q^3) (detAt z^2*p) :=
    (hz₂.symm.pow_right.mul_right H.small.2.2.symm).pow_left
  replace hb := hb.of_dvd (dvd_mul_left (q^3) p)
  by_cases h : p ∣ valAt y c
  · have h' := hd.mp h
    have he := boundStable (hy₁.pow 2) (hz₁.pow 2) (H.low.pow 3) H.axis H.axis h₁ h₂
      hy₃ hz₃ h h' (H.lift.trans (Nat.le_add_right _ _)) hb
    have he' := boundTest hy₁ hz₁ H.low H.axis H.axis h₁ h₂ h h' hb χ
    simp only [fixed, h, h',true_and,Single.phase,detAt] 
    simp only [he',he]
  simp only [fixed,h,mt hd.mpr h,false_and,ite_false]

theorem DataVI.pack [Fact (Irreducible P)] (H : DataVI P p q F N t r j u S T A V w)
    (D : Heights t r j l k b m n) (hy : represents T l k y) (hl : l % 3 ≠ k % 3)
    (χ : AddChar (V3 N) ℂ) :
    localSum S P p q j V A χ w (detAt y) = ∑ i ∈ grid S m n,
      (w i.1 * fixed p q V χ y i.2) * atom (jetResidueChar H.mon) (multiplier p q A) i y := by
  obtain ⟨hy₁,hy₂,hy₃,_⟩ := H.slots _ hy.1
  have ht : y.1.natDegree % 3 ≠ y.2.natDegree % 3 := by rwa [hy.2.1,hy.2.2]
  have he : basisParams y.1 y.2 (basisLength (detAt y) 1 p j) =
      basisBox m ×ˢ basisBox n := by
    simp only [basisParams,basisLength,mul_one,hy.2.1,hy.2.2,detAt,hy₂,H.pd,D.hm,D.hn,widthC]
  have hs : basisSet (detAt y) 1 p q y.1 y.2 j χ =
      (params m n).filter fun c =>
        p ∣ valAt y c ∧ resTest (detAt y) q (valAt y c /ₘ p) χ := by
    ext c
    have h0 : valAt y c ≠ 0 ↔ c ≠ (0,0) := by
      constructor
      · rintro h rfl
        simp [valAt,basisValue] at h
      intro h h'
      apply h
      exact basis_unique hy₁.ne_zero rfl (show basisValue y.1 y.2 c =
        basisValue y.1 y.2 (0,0) from h'.trans (by simp [basisValue]))
    rw [basisSet,he]
    simp only [mem_filter,mul_one,params,mem_erase,← h0]
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩
  rw [localSum,grid,sum_product]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_resBox_basis (Z := detAt y) hy₁.ne_zero hy₃ (show W y.1 y.2 = detAt y from rfl)
    ht H.axis monic_one,hs,sum_filter,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : p ∣ valAt y c ∧ resTest (detAt y) q (valAt y c /ₘ p) χ
  · have hf : fixed p q V χ y c = Single.phase (detAt y) (V (detAt y)) (valAt y c /ₘ p) :=
      ite_eq_left h
    rw [ite_eq_left h, hf, ← H.atom_eq (y := y) (M,c) h.1,mul_one,mul_assoc]
    rfl
  have hf : fixed p q V χ y c = 0 := ite_eq_right h
  rw [ite_eq_right h,hf,mul_zero,zero_mul]

theorem DataVI.stratum (H : DataVI P p q F N t r j u S T A V w)
    (D : Heights t r j l k b m n) (hl : l % 3 ≠ k % 3)
    (hT : ∀ Z ∈ T, Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧ E.natDegree = l ∧ F.natDegree = k)
    (χ : AddChar (V3 N) ℂ) :
    ‖∑ Z ∈ T, localSum S P p q j V A χ w Z‖ * 3^(12*r) ≤ (3:ℝ)^(t+u) := by
  let _ : Fact (Irreducible P) := ⟨H.prime⟩
  let _ := crtField H.mon
  let B := H.room
  have hr := B.hr
  have hs := D.sum
  have hk := D.hk
  have hb : 3*b ≤ k-l+2 := by have := D.skew; omega
  let Wt (s : Coords) (i : Index) := w i.1 * fixed p q V χ s i.2
  have hw (s : Coords) (i : Index) (hi : i ∈ grid S m n) : ‖Wt s i‖ ≤ 1 := by
    unfold Wt
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (H.amp i.1 (grid_mem hi).1)).trans (fixed_le ..)
  by_cases h : b ≤ gap t j+60*r
  · obtain ⟨hn,_,hm,_⟩ := D.limits hr h
    have hd := B.first.trans B.inc
    have hf := H.frozen.2
    apply save_sq hr hs
    refine layer H.mon H.prime H.frozen.1 (jetResidueChar H.mon)
      (jetResidueChar_ne_one H.mon H.prime.natDegree_pos) H.regular.1 H.regular.2
      H.labels (by omega : m+n ≤ P.natDegree) hn hT hb _ Wt (fun s _ => hw s)
      (δ := 3*r) ?_ (fun s hy => H.pack D hy hl χ) _
      (B.price D h (by omega) (by omega))
    intro s t hs ht hst i hi
    exact congrArg (w i.1 * ·) (H.stable D hs ht hst (mem_product.mp hi).2 χ)
  have hsize := D.big hr (lt_of_not_ge h)
  have hcard := basisCopies_mass hb hT
  have hZ (Z : R3) (hz : Z ∈ T) :
      ‖localSum S P p q j V A χ w Z‖ ≤ (3:ℝ)^(u+m+n) := by
    obtain ⟨_,E,F,rfl,he,hf⟩ := hT Z hz
    change ‖localSum S P p q j V A χ w (detAt (E,F))‖ ≤ _
    rw [H.pack D (y := (E,F)) ⟨hz,he,hf⟩ hl χ]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
    · intro i hi
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw (E,F) i hi)).trans (row_le ..)
    rw [nsmul_eq_mul,mul_one]
    exact_mod_cast grid_le (m := m) (n := n) H.labels
  refine (mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
    (sum_le_card_nsmul _ _ _ hZ)) (by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^b)
  rw [nsmul_eq_mul,← mul_assoc,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
    (by positivity)) (by positivity)).trans ?_
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem DataVI.total (H : DataVI P p q F N t r j u S T A V w)
    (χ : AddChar (V3 N) ℂ) :
    ‖∑ Z ∈ T, localSum S P p q j V A χ w Z‖ * 3^(11*r) ≤ (3:ℝ)^(t+u) := by
  have h (Z : R3) (hz : Z ∈ T) :
      ∃ L K : R3, W L K = Z ∧ L.natDegree ≤ K.natDegree ∧ L.natDegree % 3 ≠ K.natDegree % 3 ∧
        L.natDegree+K.natDegree = t+1 := by
    obtain ⟨hm,hd,hc,_⟩ := H.slots Z hz
    obtain ⟨L,K,hw,hs,hk⟩ := basisReduce hm.ne_zero (squarefree_W_exists Z hc)
    obtain ⟨hL,hK⟩ := basis_ne hm.ne_zero hw
    refine ⟨L,K,hw,hs,hk,?_⟩
    rw [← W_natDegree_add_one hL hK hk,hw,hd]
  choose! L K ht using h
  let len (Z : R3) := (L Z).natDegree
  let I := T.image len
  let T' (l : ℕ) := T.filter fun Z => len Z = l
  let f := localSum S P p q j V A χ w
  have hc : (I.card:ℝ) ≤ 3^r := by
    have hh : I ⊆ range (t+2) := by
      intro i hi
      obtain ⟨Z,hz,rfl⟩ := mem_image.mp hi
      have := (ht Z hz).2.2.2
      rw [mem_range]; unfold len; omega
    have hi := (card_le_card hh).trans_eq (card_range _)
    have := H.room.small
    exact_mod_cast (by omega : I.card ≤ 3^r)
  have hl (l : ℕ) (hl : l ∈ I) : ‖∑ Z ∈ T' l, f Z‖ * 3^(12*r) ≤ (3:ℝ)^(t+u) := by
    let k := t+1-l
    obtain ⟨Y,hy,rfl⟩ := mem_image.mp hl
    obtain ⟨_,h₁,h₂,h₃⟩ := ht Y hy
    have he : k = (K Y).natDegree := by unfold k len; omega
    have ht' : ∀ Z ∈ T' (len Y), Z ≠ 0 ∧ ∃ E F : R3, W E F = Z ∧
        E.natDegree = len Y ∧ F.natDegree = k := by
      intro Z hz
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      obtain ⟨hw,_,_,hs⟩ := ht Z hz
      refine ⟨(H.slots Z hz).1.ne_zero,L Z,K Z,hw,hz',?_⟩
      unfold len at hz'
      omega
    have H' : DataVI P p q F N t r j u S (T' (len Y)) A V w :=
      { H with slots := fun Z hz => H.slots _ (mem_filter.mp hz).1 }
    have D : Heights t r j (len Y) k ((k-len Y)/3) (widthC t r j (len Y))
        (widthC t r j k) := ⟨he.symm ▸ h₁,by rw [he];exact h₃,rfl,rfl,rfl⟩
    exact H'.stratum D (by rw [he];exact h₂) ht' χ
  have hL : ∀ Z ∈ T, len Z ∈ I := fun Z hz => mem_image_of_mem _ hz
  rw [← sum_fiberwise_of_maps_to hL]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^r)
  rw [mul_left_comm, ← pow_add, show r+11*r = 12*r by omega]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ _ hl).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- Remove the varying polynomial quotient before applying reciprocity.
The character condition on the dual box turns it into a row scalar. -/
structure Top (D a F : R3) (N : ℕ) : Prop where
  deg : (D*X^N+a-D*F).degree < ↑(N+D.natDegree)

variable {D a Z c B U v : R3}

theorem Top.split (h : Top D a F N) (hd : D.Monic)
    (hc : IsCoprime D q) (hq : 3*q.natDegree ≤ N) :
    ∃ c : R3, ∃ x : V3 N, c.degree < D.degree ∧ D ∣ q^3*c-a ∧
      D*X^N+a = D*(F+x.val)+q^3*c := by
  obtain ⟨c,hs,hc⟩ := boundRecip_exists_short hd
    (hc.pow_right.mul_right isCoprime_one_right : IsCoprime D (q^3*1)) a
  rw [mul_one] at hc
  have hh : D ∣ D*X^N+a-D*F-q^3*c := by
    rw [show D*X^N+a-D*F-q^3*c = D*(X^N-F)-(q^3*c-a) by ring]
    exact dvd_sub (dvd_mul_right _ _) hc
  obtain ⟨x,hx⟩ := hh
  have ht : (q^3*c).degree < ↑(N+D.natDegree) := by
    by_cases hz : q^3*c = 0
    · simp [hz]
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hz
    have h₃ := (natDegree_lt_iff_degree_lt h₂).mpr (hs.trans_le degree_le_natDegree)
    rw [← natDegree_lt_iff_degree_lt hz,natDegree_mul h₁ h₂,natDegree_pow]
    omega
  have hv : x ∈ V3 N := by
    by_cases hz : x = 0
    · subst x; exact Submodule.zero_mem _
    have he : (D*x).degree < ↑(N+D.natDegree) := by
      rw [← hx]
      exact (degree_sub_le _ _).trans_lt (max_lt h.deg ht)
    rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hd.ne_zero hz), natDegree_mul hd.ne_zero hz] at he
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt hz]
    omega
  refine ⟨c,⟨x,hv⟩,hs,hc,?_⟩
  change D*X^N+a = D*(F+x)+q^3*c
  linear_combination hx

theorem separate (hd : D.Monic) (hi : Irreducible D) (hz : Z.Monic)
    (hc : IsCoprime Z D) (hq : IsCoprime D q) (hzq : IsCoprime Z q)
    (hn : c.degree < D.degree) (ha : D ∣ q^3*c-a)
    {x : V3 N} (h : D*X^N+a = D*(F+x.val)+q^3*c)
    (hu : Z^2 ∣ D*q^3*U-(D*X^N+a)) (hv : Z^2 ∣ q^3*v-F)
    (ht : resTest Z q B χ) (hb : B.natDegree+1 < 2*Z.natDegree) :
    Single.phase Z U B = conj (χ x) * (Single.phase Z v B * localValue D (B*a) q Z) := by
  obtain ⟨w,hw⟩ := resTest_lift hzq x.val
  have hf : Z^2 ∣ D*(U-w-v)-c := by
    apply (hzq.pow_left.pow_right : IsCoprime (Z^2) (q^3)).dvd_of_dvd_mul_left
    rw [show q^3*(D*(U-w-v)-c) =
      D*q^3*U-(D*X^N+a) - D*(q^3*w-x.val) - D*(q^3*v-F) by linear_combination h]
    exact dvd_sub (dvd_sub hu (hw.mul_left _)) (hv.mul_left _)
  obtain ⟨K,hK⟩ := boundRecip_exists (hc.symm.pow_right.mul_right isCoprime_one_right :
    IsCoprime D (Z^2*1)) c
  rw [mul_one] at hK
  have h₀ : B.natDegree+c.natDegree+1 < (Z^2*D).natDegree := by
    rw [natDegree_mul (hz.pow 2).ne_zero hd.ne_zero,natDegree_pow]
    have := natDegree_le_of_degree_le (hn.le.trans degree_le_natDegree)
    omega
  have hr := res3_reciprocity_low (hz.pow 2) hd B _ _ _ hf hK hc.pow_left h₀
  rw [mul_sub,mul_sub,res3_sub,res3_sub] at hr
  have hloc : D ∣ q^3*Z^2*(B*K)-B*a := by
    rw [show q^3*Z^2*(B*K)-B*a = B*(q^3*(Z^2*K-c)+(q^3*c-a)) by ring]
    exact (dvd_add (hK.mul_left _) ha).mul_left _
  rw [localValue_res hd hi (hi.coprime_iff_not_dvd.mp hq)
    (hi.coprime_iff_not_dvd.mp hc.symm) hloc, ht x w hw, Single.phase,Single.phase,
    ← AddChar.inv_apply_eq_conj,← AddChar.map_neg_eq_inv,
    ← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  apply congrArg ZMod.stdAddChar
  linear_combination -hr

end
end Paired

/- The linear-box completion for branch I is adapted from the verified
F3ChowlaMacroscopic18deAndSingleRowFourBranches.Proof006 (1d0b6847e).
Here the two residue numerators may be different. -/
namespace Paired
open Chowla02 Chowla05 Chowla05.Inverse Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section

variable {n x N r m t u j : ℕ} {D E p B Z q a a' : R3} {J T : Finset R3}
variable {A : R3 → R3}

theorem residue_pair {G : Type} [AddCommGroup G] [Fintype G] (A : G →+ R3)
    (hD : D.Monic) (hE : E.Monic) (hi : Irreducible D) (hj : Irreducible E)
    (hd : D.natDegree = x) (he : E.natDegree = x)
    (h₁ : ¬D ∣ a) (h₂ : ¬E ∣ a') (h₃ : ¬D ∣ q) (h₄ : ¬E ∣ q) :
    ‖∑ z, localValue D a q (A z) * conj (localValue E a' q (A z))‖ ≤
      ((univ.filter (fun z => D ∣ A z ∧ E ∣ A z)).card:ℝ) * (301^2 * 3^x) := by
  let _ : Fact (Irreducible D) := ⟨hi⟩
  let _ : Fact (Irreducible E) := ⟨hj⟩
  let _ := crtField hD
  let _ := crtField hE
  let _ : CharP (AdjoinRoot D) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot D)).injective 3
  let _ : CharP (AdjoinRoot E) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot E)).injective 3
  let d := AdjoinRoot.mk D a/(AdjoinRoot.mk D q)^3
  let e := AdjoinRoot.mk E (-a')/(AdjoinRoot.mk E q)^3
  let f (z : AdjoinRoot D × AdjoinRoot E) :=
    invPhase (jetResidueChar hD) d z.1 * invPhase (jetResidueChar hE) e z.2
  let R := (((AdjoinRoot.mk D).toAddMonoidHom).prod
    (AdjoinRoot.mk E).toAddMonoidHom).comp A
  have hr (z : G) : R z = 0 ↔ D ∣ A z ∧ E ∣ A z :=
    Prod.ext_iff.trans (and_congr AdjoinRoot.mk_eq_zero AdjoinRoot.mk_eq_zero)
  have hdc : Fintype.card (AdjoinRoot D) = 3^x := by rw [crtField_card hD,hd]
  have hde : Fintype.card (AdjoinRoot D) = Fintype.card (AdjoinRoot E) := by
    rw [hdc,crtField_card hE,he]
  have hd' : d ≠ 0 := div_ne_zero (mt AdjoinRoot.mk_eq_zero.mp h₁)
    (pow_ne_zero _ (mt AdjoinRoot.mk_eq_zero.mp h₃))
  have he' : e ≠ 0 := by
    unfold e
    rw [map_neg]
    exact div_ne_zero (neg_ne_zero.mpr (mt AdjoinRoot.mk_eq_zero.mp h₂))
      (pow_ne_zero _ (mt AdjoinRoot.mk_eq_zero.mp h₄))
  have hp (χ : AddChar (AdjoinRoot D × AdjoinRoot E) ℂ) :
      ‖∑ y, χ y * f y‖ ≤ 301^2 * (3:ℝ)^x := by
    have h := pair_phase _ _ (jetResidueChar_ne_one hD hi.natDegree_pos)
      (jetResidueChar_ne_one hE hj.natDegree_pos) hd' he' hde χ
    rw [hdc,Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  have hh := poisson R f _ hp
  simp_rw [hr] at hh
  simp_rw [localValue_conj hE hj,localValue_eq hD,localValue_eq hE]
  exact hh

theorem line_pair (t : ℕ) (p B : R3)
    (hD : D.Monic) (hE : E.Monic) (hi : Irreducible D) (hj : Irreducible E)
    (hd : D.natDegree = x) (he : E.natDegree = x)
    (h₁ : ¬D ∣ a) (h₂ : ¬E ∣ a') (h₃ : ¬D ∣ q) (h₄ : ¬E ∣ q) :
    ‖∑ Z ∈ line t p B, localValue D a q Z * conj (localValue E a' q Z)‖ ≤
      (((line t p B).filter (fun Z => D ∣ Z ∧ E ∣ Z)).card:ℝ) * (301^2 * 3^x) := by
  let W := subspace t p B
  let _ : Fintype W := Fintype.ofFinset (line t p B) (fun _ => Iff.rfl)
  have h := residue_pair W.subtype hD hE hi hj hd he h₁ h₂ h₃ h₄
  have hc : (univ.filter (fun z : W => D ∣ z.val ∧ E ∣ z.val)).card =
      ((line t p B).filter (fun Z => D ∣ Z ∧ E ∣ Z)).card := by
    apply card_bij (fun z _ => z.val)
    · intro z hz
      exact mem_filter.mpr ⟨z.property,(mem_filter.mp hz).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    intro Z hz
    exact ⟨⟨Z,(mem_filter.mp hz).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩,rfl⟩
  rw [← hc,← sum_coe_sort]
  exact h

theorem line_good (hJ : ∀ D ∈ J, Eligible x (A D) D)
    (hdiv : Sparse.DivCap (12*n) (3^u)) (ht : t ≤ 12*n)
    (hq : q ≠ 0) (hqd : q.natDegree < x) (p B : R3)
    (hB : ∀ D ∈ J, ¬D ∣ B)
    (w : R3 → ℂ) (hw : ∀ D ∈ J, ‖w D‖ ≤ 1) :
    (∑ Z ∈ line t p B, ‖∑ D ∈ J, w D * localValue D (B*A D) q Z‖^2) ≤
      ((3^x)^2 + ((line t p B).card:ℝ)*(3^u)^2) * (301^2 * 3^x) := by
  have hqa (D : R3) (hd : D ∈ J) : ¬D ∣ B*A D ∧ ¬D ∣ q := by
    obtain ⟨_,hi,hd',ha⟩ := hJ D hd
    exact ⟨fun h => (hi.prime.dvd_or_dvd h).elim (hB D hd) ha,
      fun h => hqd.not_ge (hd' ▸ natDegree_le_of_dvd h hq)⟩
  refine (energy J (line t p B) w (fun D Z => localValue D (B*A D) q Z) hw).trans ?_
  have hp (D : R3) (hd : D ∈ J) (E : R3) (he : E ∈ J) :=
    line_pair t p B (hJ D hd).1 (hJ E he).1 (hJ D hd).2.1 (hJ E he).2.1
      (hJ D hd).2.2.1 (hJ E he).2.2.1 (hqa D hd).1 (hqa E he).1
      (hqa D hd).2 (hqa E he).2
  refine (sum_le_sum (s := J) fun D hd => sum_le_sum (s := J) (hp D hd)).trans ?_
  simp only [← sum_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast kernel_count (a := 1) (fun D hd => ⟨(hJ D hd).1,(hJ D hd).2.1,(hJ D hd).2.2.1,(hJ D hd).2.1.not_dvd_one⟩) hdiv ht p B) (by positivity)

theorem line_moment (hJ : ∀ D ∈ J, Eligible x (A D) D)
    (hdiv : Sparse.DivCap (12*n) (3^u)) (ht : t ≤ 12*n)
    (hq : q ≠ 0) (hqd : q.natDegree < x) (p : R3)
    (hB : B ≠ 0) (hb : B.natDegree ≤ 12*n)
    (w : R3 → ℂ) (hw : ∀ D ∈ J, ‖w D‖ ≤ 1) :
    (∑ Z ∈ line t p B, ‖∑ D ∈ J, w D * localValue D (B*A D) q Z‖^2) ≤
      (3:ℝ)^(3*x+12) + ((line t p B).card:ℝ)*3^(x+2*u+12) := by
  let G := J.filter (fun D => ¬D ∣ B)
  let R := J.filter (fun D => D ∣ B)
  let f (T : Finset R3) (Z : R3) := ∑ D ∈ T, w D * localValue D (B*A D) q Z
  have hb' (Z : R3) : ‖f R Z‖ ≤ (3:ℝ)^u := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_)
    · intro D hd
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw _ (mem_filter.mp hd).1)).trans
        (localValue_norm _ _ _ _)
    rw [nsmul_eq_mul,mul_one]
    exact_mod_cast divisor_card hdiv hB hb J
  have he (Z : R3) (_ : Z ∈ line t p B) : ‖f J Z‖^2 ≤ 2*‖f G Z‖^2+2*((3:ℝ)^u)^2 := by
    have hs : f R Z + f G Z = f J Z := sum_filter_add_sum_filter_not _ _ _
    rw [← hs]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖f R Z‖-‖f G Z‖),pow_le_pow_left₀ (norm_nonneg _) (hb' Z) 2]
  have hg : (∑ Z ∈ line t p B, ‖f G Z‖^2) ≤ _ :=
    line_good (J := G) (fun D hd => hJ D (mem_filter.mp hd).1) hdiv ht hq hqd p B
      (fun _ hd => (mem_filter.mp hd).2) w (fun D hd => hw D (mem_filter.mp hd).1)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity)) le_rfl).trans ?_
  rw [pow_add (3:ℝ) (3*x) 12,mul_comm 3 x,pow_mul,pow_add (3:ℝ) (x+2*u) 12,pow_add,
    mul_comm 2 u,pow_mul]
  have h₀ : 1 ≤ (3:ℝ)^x := one_le_pow₀ (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left h₀
    (show (0:ℝ) ≤ ((line t p B).card:ℝ)*((3:ℝ)^u)^2 by positivity)
  nlinarith only [h₁,show (0:ℝ) ≤ ((line t p B).card:ℝ)*((3:ℝ)^u)^2 by positivity,
    show (0:ℝ) ≤ (((3:ℝ)^x))^3 by positivity]

theorem line_energy (H : Budget n x N r t u j)
    (hp : p ≠ 0) (hpr : p.natDegree = r) (hq : q ≠ 0) (hqd : q.natDegree < x)
    (hJ : ∀ D ∈ J, Eligible x (A D) D) (w : R3 → ℂ) (hw : ∀ D ∈ J, ‖w D‖ ≤ 1) :
    ((lines t (2*t-j) p).card:ℝ) *
      (∑ z ∈ lines t (2*t-j) p, ‖∑ D ∈ J, w D * localValue D (z.1*A D) q z.2‖^2) ≤
      ((3:ℝ)^(x+t-8*r))^2 := by
  let l := 2*t-j
  let d := width r t l u
  have hr := H.hr
  have ht := H.ht
  have hn := H.bound
  have hi := H.small
  have ha : d+l+x+20*r ≤ 2*t := H.main
  have hb : 2*d+20*r ≤ 2*t+x := H.diag
  have hc : ((lines t l p).card:ℝ) ≤ 3^d := by
    exact_mod_cast lines_card H.div (by unfold l;omega) (by unfold l;omega) hp hpr
  have hm : ((modes l).card:ℝ) ≤ 3^l := by
    exact_mod_cast (card_le_card (erase_subset (0:R3) (basisBox l))).trans_eq (basisBox_card l)
  have hs : (∑ z ∈ lines t l p, ‖∑ D ∈ J, w D * localValue D (z.1*A D) q z.2‖^2) ≤
      (3:ℝ)^l*3^(3*x+12) + 3^d*3^(x+2*u+12) := by
    unfold lines
    rw [sum_sigma]
    refine (sum_le_sum fun B hB =>
      line_moment hJ H.div (by omega) hq hqd p (H.modes_degree hB).1
        (H.modes_degree hB).2 w hw).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,← Nat.cast_sum,← card_sigma]
    exact add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
      (mul_le_mul_of_nonneg_right hc (by positivity))
  refine (mul_le_mul hc hs (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  rw [mul_add,← pow_add,← pow_add,← pow_add,← pow_add,← pow_mul]
  let b := (x+t-8*r)*2-1
  have h₁ : (3:ℝ)^(d+(l+(3*x+12))) ≤ 3^b :=
    pow_le_pow_right₀ (by norm_num) (by unfold b;omega)
  have h₂ : (3:ℝ)^(d+(d+(x+2*u+12))) ≤ 3^b :=
    pow_le_pow_right₀ (by norm_num) (by unfold b;omega)
  refine (add_le_add h₁ h₂).trans ?_
  rw [show (x+t-8*r)*2 = b+1 by unfold b;omega,pow_succ]
  linarith only [show (0:ℝ) ≤ 3^b by positivity]

theorem first_bound (H : Budget n x N r t u j)
    (hp : p ≠ 0) (hpr : p.natDegree = r) (hq : q ≠ 0) (hqd : q.natDegree < x)
    (hJ : ∀ D ∈ J, Eligible x (A D) D)
    (hT : ∀ Z ∈ T, Z.Monic ∧ Z.natDegree = t)
    (V : R3 → R3) (w : R3 → ℂ) (hw : ∀ D ∈ J, ‖w D‖ ≤ 1) (χ : AddChar (V3 N) ℂ) :
    ‖∑ D ∈ J, w D * ∑ Z ∈ T, ∑ B ∈ resBox Z 1 p q j χ,
       Single.phase Z (V Z) B * localValue D (B*A D) q Z‖ ≤ (3:ℝ)^(x+t-8*r) := by
  let P := pairs T p q j χ
  let g (v : Σ _ : R3, R3) := ∑ D ∈ J, w D * (Single.phase v.1 (V v.1) v.2 * localValue D (v.2*A D) q v.1)
  let f (v : Σ _ : R3, R3) := ‖∑ D ∈ J, w D * localValue D (v.1*A D) q v.2‖^2
  let W := lines t (2*t-j) p
  have sub : P.image flip ⊆ W := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact (pairs_mem (χ := χ) (q := q) (p := p) (j := j) hT hv).2.2
  have hsum : (∑ D ∈ J, w D * ∑ Z ∈ T, ∑ B ∈ resBox Z 1 p q j χ, Single.phase Z (V Z) B * localValue D (B*A D) q Z) =
      ∑ v ∈ P, g v := by
    unfold g
    rw [sum_comm (s := P) (t := J)]
    refine sum_congr rfl fun D _ => ?_
    unfold P pairs
    rw [← mul_sum,sum_sigma]
  have hv (v : Σ _ : R3, R3) (h : v ∈ P) : ‖g v‖^2 = f (flip v) := by
    unfold g f
    simp only [Inverse.flip]
    rw [show (∑ D ∈ J, w D * (Single.phase v.1 (V v.1) v.2 * localValue D (v.2*A D) q v.1)) =
      Single.phase v.1 (V v.1) v.2 * ∑ D ∈ J, w D * localValue D (v.2*A D) q v.1 by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _, norm_mul, Single.phase,
        AddChar.norm_apply,one_mul]
  rw [hsum]
  have h₁ : (P.card:ℝ) ≤ W.card := by
    exact_mod_cast (card_image_of_injective P flip_inj).symm.le.trans (card_le_card sub)
  have h₂ : (∑ v ∈ P, ‖g v‖^2) ≤ ∑ y ∈ W, f y := by
    rw [sum_congr rfl hv,← sum_image flip_inj.injOn]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ g) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ((mul_le_mul h₁ h₂
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
      (line_energy H hp hpr hq hqd hJ w hw)))


open Chowla05.Single

structure Long (n x N r m t u : ℕ) : Prop where
  base : Single.Params n x N r m (2*m-50*r) u
  hx : 2*r ≤ x
  ht : 10*r ≤ t
  bound : t ≤ n

structure Packet (n x N r m t u e : ℕ) (σ A : R3 → R3) (F : R3) (J : Finset R3) : Prop where
  size : J.card ≤ 3^e
  top : ∀ i ∈ J, Top (σ i) (A i) F N
  short : F.natDegree ≤ N
  elig : ∀ i ∈ J, Eligible x (A i) (σ i)
  deg : ∀ i ∈ J, (A i).natDegree ≤ n
  shape : (σ = id ∧ e = x ∧ Budget n x N r t u (resLength r m (r/1000))) ∨
    (∃ P, σ = (fun _ => P) ∧ Sixth N t r (resLength r m (r/1000)) x e ∧
      ∀ i ∈ J, ∀ i' ∈ J, P ∣ A i - A i' → i = i')

variable {e : ℕ} {σ V : R3 → R3} {F : R3}

theorem Long.raw_bound (H : Long n x N r m t u) (C : Packet n x N r m t u e σ A F J)
    (hj : j = resLength r m (r/1000)) (hp : p.Monic) (hp' : Irreducible p) (hpr : p.natDegree = r)
    (hq : q.Monic) (hqd : q.natDegree ≤ 6*(r/1000)) (B : ∀ i ∈ J, Band n r t (σ i) T)
    (hv : ∀ Z ∈ T, Z^2 ∣ q^3*V Z-F) (w : R3 → ℂ) (hw : ∀ i ∈ J, ‖w i‖ ≤ 1)
    (χ : AddChar (V3 N) ℂ) :
    ‖∑ i ∈ J, w i * ∑ Z ∈ T, ∑ b ∈ resBox Z 1 p q j χ,
      Single.phase Z (V Z) b * localValue (σ i) (b*A i) q Z‖ * 3^(8*r) ≤ (3:ℝ)^(t+e) := by
  rcases J.eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h,sum_empty,norm_zero,zero_mul]; positivity
  have hr := H.base.hr
  have hx := H.hx
  have ht := H.ht
  subst j
  rcases C.shape with ⟨rfl,rfl,h⟩|⟨P,rfl,h,hinj⟩
  · refine (mul_le_mul_of_nonneg_right (first_bound h hp.ne_zero hpr hq.ne_zero
      (by omega) C.elig (B i hi).monic V w hw χ) (by positivity)).trans ?_
    rw [← pow_add,show e+t-8*r+8*r = t+e by omega]
  obtain ⟨hm,hir,hd,_⟩ := C.elig i hi
  have hs : DataVI P p q F N t r (resLength r m (r/1000)) e J T A V w := by
    refine ⟨hd.symm ▸ h,hm,hir,hp,hp',hpr,hq,by omega,C.short,?_,C.size,
      fun M hM => (C.elig M hM).2.2.2,hinj,hw⟩
    intro Z hz
    obtain ⟨hm',hd'⟩ := (B i hi).monic Z hz
    obtain ⟨hs,hc⟩ := (B i hi).sep Z hz
    exact ⟨hm',hd',hs,hc,((B i hi).unit hz hp' hpr hq.ne_zero hqd (by omega)).of_mul_right_right,
      hv Z hz⟩
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : 8*r ≤ 11*r)) (norm_nonneg _)) ?_
  simp_rw [mul_sum]
  rw [sum_comm (s := J) (t := T)]
  simpa only [localSum,mul_sum] using hs.total χ

theorem Long.dual (H : Long n x N r m t u) (C : Packet n x N r m t u e σ A F J)
    (hj : j = resLength r m (r/1000)) (hp : p.Monic) (hp' : Irreducible p) (hpr : p.natDegree = r)
    (hq : q.Monic) (hqd : q.natDegree ≤ 6*(r/1000)) (B : ∀ i ∈ J, Band n r t (σ i) T)
    (χ : AddChar (V3 N) ℂ)
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1) :
    (∑ i ∈ J, ‖∑ z ∈ poolPairs T {1}, dualRemainder p (σ i) 1 (A i) 0 z χ‖) *
      3^(6*r) ≤ (3:ℝ)^e * T.card := by
  rcases J.eq_empty_or_nonempty with h|⟨i₀,h₀⟩
  · rw [h,sum_empty,zero_mul]; positivity
  have hr := H.base.hr
  have hx := H.hx
  have hu := H.base.small
  have hl := H.base.length
  have hs := H.base.shift
  have hf := H.base.round
  have hjr : r ≤ j := by unfold resLength at hj; omega
  have hjn : j+3*q.natDegree ≤ N := by unfold resLength at hj; omega
  have hq' (Z : R3) (hz : Z ∈ T) : IsCoprime Z q :=
    ((B i₀ h₀).unit hz hp' hpr hq.ne_zero hqd (by omega)).of_mul_right_right
  choose! V hv using (fun Z hz => resTest_lift (hq' Z hz) F)
  let f (i : R3) := ∑ z ∈ poolPairs T {1}, dualRemainder p (σ i) 1 (A i) 0 z χ
  let g (i : R3) := ∑ Z ∈ T, ∑ b ∈ resBox Z 1 p q j χ,
      Single.phase Z (V Z) b * localValue (σ i) (b*A i) q Z
  have he (i : R3) (hi : i ∈ J) : ‖f i‖ = ‖g i‖ := by
    obtain ⟨hm,hir,hd,_⟩ := C.elig i hi
    have hqD : IsCoprime (σ i) q := resSmall_irreducible hq.ne_zero hir (by omega)
    obtain ⟨c,x,hn,ha,hc⟩ := (C.top i hi).split hm hqD (by omega)
    obtain ⟨U,hU,he⟩ := (B i hi).dual_sum (by omega) hp' hpr hq.ne_zero hqd hjr hjn (A i) χ hχ
    have hfg : f i = conj (χ x)*g i := by
      unfold f g
      rw [he,mul_sum]
      refine sum_congr rfl fun Z hz => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b hb => ?_
      obtain ⟨_,hb',_,ht⟩ := (resBox_mem _ _ _ _ _ _ _).mp hb
      rw [mul_one] at hb' ht
      exact separate hm hir ((B i hi).monic Z hz).1 ((B i hi).sep Z hz).2 hqD (hq' Z hz)
        hn ha hc (hU Z hz) (hv Z hz) ht (by omega)
    let _ := boxFintype N
    rw [hfg,norm_mul,RCLike.norm_conj,AddChar.norm_apply,one_mul]
  change (∑ i ∈ J, ‖f i‖) * 3^(6*r) ≤ _
  obtain ⟨w,hw,heq⟩ := sum_norm_phase J g
  rw [sum_congr rfl he, heq]
  have hb := H.raw_bound C hj hp hp' hpr hq hqd B hv w hw χ
  have hfee : Single.fee n r ≤ 3^u := (fee_le_cost n r).trans H.base.price
  have ht : (3:ℝ)^t ≤ (3:ℝ)^u * T.card := by
    exact_mod_cast (B i₀ h₀).supply.trans (Nat.mul_le_mul_right _ hfee)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^u)
  rw [mul_left_comm _ ((3:ℝ)^e),mul_left_comm,← pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [← pow_add,add_comm e t]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (by omega : u+6*r ≤ 8*r)) (norm_nonneg _)).trans hb


variable {S I : Finset R3}

theorem Long.band (H : Long n x N r m t u) :
    ∃ T, ∀ D, Eligible x a D → Band n r t D T := by
  have hr := H.base.hr
  have hn := H.bound
  obtain ⟨j,k,q,hj,hjq,hq,_,he,hk⟩ := exists_degree_split (by omega : 100 ≤ r) (show 3*r ≤ t by have := H.ht; omega)
  have hj' : 0 < j := by omega
  have hq' : q ≤ n := by have := H.base.rn; omega
  have hk' : k ≤ n := by have := Nat.mul_le_mul_left k hj'; omega
  refine ⟨poolBand j q k 1,fun D hd => ?_⟩
  constructor
  · rw [he]
    have h₁ := poolBand_lower hj' hjq hq' hk' (one_ne_zero : (1:R3) ≠ 0)
      (by simp) (H.base.supply.trans (Nat.pow_le_pow_right (by decide) (by omega : r/10 ≤ j)))
    refine h₁.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (poolPrice_pos n)
      ((Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (hk.trans ?_))))
    omega
  · intro Z hz
    obtain ⟨hm,hd',_⟩ := poolBand_spec (H := 1) (t := k) hjq hz
    exact ⟨hm,hd'.trans he.symm⟩
  · intro Z hz
    obtain ⟨_,_,hs,_,_,U,hu,hU⟩ := poolBand_spec (H := 1) (t := k) hjq hz
    refine ⟨PerfectField.separable_iff_squarefree.mpr hs,?_⟩
    rw [hu]
    refine IsCoprime.prod_left fun P hP => ?_
    obtain ⟨_,hi,hdeg⟩ := hU P hP
    have := H.hx
    exact (resSmall_irreducible hi.ne_zero hd.2.1 (by rw [hd.2.2.1];omega)).symm
  · intro Z hz
    obtain ⟨_,_,_,_,_,U,hu,hU⟩ := poolBand_spec (H := 1) (t := k) hjq hz
    refine ⟨U,hu,fun P hp => ?_⟩
    obtain ⟨hm,hi,hp'⟩ := hU P hp
    exact ⟨hm,hi,by omega,by omega⟩

theorem Long.control (H : Long n x N r m t u) (hD : Eligible x a D)
    (ha : a.natDegree ≤ n) (hS : Box S N) (A : Axes n r D a I) (B : Band n r t D T) :
    BoxControl n r S I D D a a (fun _ F _ => Single.raw I T t F) (amp n r) := by
  have hr := H.base.hr
  have hx := H.hx
  refine ⟨amp_nonneg _ _,?_,?_⟩
  · intro V hv p hp
    obtain ⟨_,hi,hpr⟩ := A.mem hp
    exact B.amp A (by omega) (hD.nozero hi (by omega) V)
      (H.base.wdeg hD.2.2.1 ha ((hS V).mp hv).2 hpr)
  intro V hv
  rw [union_idempotent]
  have hf : D*V+a ≠ 0 := by
    intro h
    exact hD.2.2.2 ((dvd_add_right (dvd_mul_right D V)).mp (h ▸ dvd_zero _))
  refine (badAxes_card (M := D) (I := I) (by omega : 0 < r) hf (fun _ hp => A.mem hp)
    ?_).trans (Nat.div_le_div_right ((H.base.deg hD.2.2.1 ha ((hS V).mp hv).2).trans (by omega)))
  intro p hp
  have hi := (A.mem hp).2.1
  exact (hi.coprime_iff_not_dvd.mpr (fun h => A.good p hp (h.mul_right a))).mul_right
    (PerfectField.separable_of_irreducible hi)

theorem Long.hat_le (H : Long n x N r m t u)
    [Fintype (V3 N)] (hD : Eligible x a D) (ha : a.natDegree ≤ n) (hS : Box S N)
    (A : Axes n r D a I) (B : Band n r t D T) (χ : AddChar (V3 N) ℂ) :
    ‖localHat I T t a D χ‖ ≤ ‖response I T a D χ‖ + ((2*n/r:ℕ):ℝ)*amp n r := by
  have hc := H.control hD ha hS A B
  refine mixture_truncate I (poolPairs T {1}) (fun _ _ => Single.coeff I T)
    (B.coeff_sum A.pos) D 1 a 0 (fun p F _ => cut I T t p F) χ
    (le_refl _) (le_trans (le_of_eq ?_) (hc.loss hS))
  refine congrArg ((Fintype.card (V3 N):ℝ)⁻¹ * ·) (sum_congr rfl fun v _ =>
    congrArg norm ?_)
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  simp only [boxWeight,weight,B.raw_eq,cut_good hp]

theorem Long.hat_max (H : Long n x N r m t u)
    [Fintype (V3 N)] (hD : Eligible x a D) (ha : a.natDegree ≤ n) (hS : Box S N)
    (A : Axes n r D a I) (B : Band n r t D T) (χ : AddChar (V3 N) ℂ) :
    ‖localHat I T t a D χ‖ ≤ 2*3^u := by
  have hc := H.control hD ha hS A B
  let f (V : R3) := ‖1 - ∑ p ∈ I, cut I T t p (W (D*p) (D*V+a))‖
  refine (coeffHat_l1_bound _ _).trans ((energy_monic S hS f).ge.trans ?_)
  have hpos : (0:ℝ) < S.card := by rw [monicBoxCard hS]; positivity
  rw [inv_mul_le_iff₀ hpos,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun V hv =>
    (norm_sub_le _ _).trans ((add_le_add le_rfl (norm_sum_le _ _)).trans ?_)
  rw [norm_one]
  have hle : (∑ p ∈ I, ‖cut I T t p (W (D*p) (D*V+a))‖) ≤ (3:ℝ)^u := by
    refine (sum_le_card_nsmul _ _ (amp n r) ?_).trans ?_
    · intro p hp
      rw [cut_good hp]
      exact (goodWeight_le _ _ _ _).trans (hc.amp V hv p hp)
    rw [nsmul_eq_mul]
    have hi : (I.card:ℝ) ≤ 3^r := by exact_mod_cast A.upper
    refine (mul_le_mul_of_nonneg_right hi hc.nonneg).trans ?_
    rw [amp,mul_comm,div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast H.base.price
  have h₁ : (1:ℝ) ≤ 3^u := one_le_pow₀ (by norm_num)
  linarith only [hle,h₁]

theorem Long.loss (H : Long n x N r m t u) : 2*n/r ≤ 3^u := by
  refine (Nat.div_le_self _ _).trans ((show 2*n ≤ poolPrice n by
    unfold poolPrice; nlinarith).trans (le_trans ?_ H.base.price))
  exact Nat.le_self_pow (by simp : 100*n/r+20 ≠ 0) _

theorem Long.high (H : Long n x N r m t u)
    (hi : I.card ≤ 3^r) :
    (3:ℝ)^(r-r/1000) * ((I.card:ℝ)*(amp n r)^2) ≤ ((3:ℝ)^(4*u))⁻¹ := by
  have hr := H.base.hr
  have hu := H.base.small
  have h₁ : amp n r * 3^r ≤ (3:ℝ)^u := by
    rw [amp,div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast H.base.price
  have he := axisEnergy (t := r/1000) (u := 2*u) (α := 0) (by omega : 0 < r)
    (by omega) (by omega) hi H.loss (amp_nonneg n r) (by norm_num)
    h₁ (by rw [zero_mul]; positivity)
  rw [inv_pow,← pow_mul,show 2*u*2 = 4*u by omega] at he
  exact (le_add_of_nonneg_left (by positivity)).trans he

theorem Long.spectrum (H : Long n x N r m t u)
    [Fintype (V3 N)] (hD : Eligible x a D) (ha : a.natDegree ≤ n) (hS : Box S N)
    (A : Axes n r D a I) (B : Band n r t D T) :
    ∑ V ∈ S, ‖1-∑ p ∈ primePool3 r, cut I T t p (W (D*p) (D*V+a))‖^2 ≤
      (S.card:ℝ) * ((∑ χ ∈ lowFrequencies N r m (r/1000), ‖localHat I T t a D χ‖^2) +
        ((3:ℝ)^(4*u))⁻¹) := by
  have he (V : R3) :
      (∑ p ∈ I, cut I T t p (W (D*p) (D*V+a))) =
      ∑ p ∈ primePool3 r, cut I T t p (W (D*p) (D*V+a)) := by
    exact sum_subset A.sub fun p _ hp => by simp [cut,hp]
  simp_rw [← he]
  let E := (∑ χ ∈ lowFrequencies N r m (r/1000), ‖localHat I T t a D χ‖^2) +
    ((3:ℝ)^(4*u))⁻¹
  have hE : 0 ≤ E := add_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  refine le_trans ?_ (le_of_eq (congrArg ((S.card:ℝ)*·) (Real.sq_sqrt hE)))
  refine spectrum_to_cover hS I (fun p hp => ⟨(A.mem hp).1,(A.mem hp).2.2⟩)
    (fun p hp => H.base.shift_degree (A.mem hp).2.2)
    D 1 a 0 (fun p F _ => cut I T t p F) (r/1000) ?_
  rw [Real.sq_sqrt hE]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (H.high A.upper))
  refine le_trans (le_of_eq ?_) ((H.control hD ha hS A B).energy)
  refine sum_congr rfl fun p hp => ?_
  simp only [weight,cut_good hp]

theorem Long.cut_cap (H : Long n x N r m t u) (hD : Eligible x a D)
    (ha : a.natDegree ≤ n) (hS : Box S N) (A : Axes n r D a I) (B : Band n r t D T)
    (V : R3) (hv : V ∈ S) (p : R3) :
    ‖cut I T t p (W (D*p) (D*V+a))‖ ≤ amp n r := by
  by_cases hp : p ∈ I
  · rw [cut_good hp]
    exact (goodWeight_le _ _ _ _).trans ((H.control hD ha hS A B).amp V hv p hp)
  rw [cut,ite_eq_right (fun h => hp h.1),norm_zero]
  exact amp_nonneg _ _

theorem Long.cert (H : Long n x N r m t u) (hD : Eligible x a D)
    (ha : a.natDegree ≤ n) (hS : Box S N) (A : Axes n r D a I) (B : Band n r t D T) :
    Cert n r t D a S (cut I T t) := by
  refine ⟨?_,fun _ _ _ _ h => B.support A h⟩
  intro V hv p _
  exact (le_div_iff₀ (by positivity : (0:ℝ) < 3^r)).mp (H.cut_cap hD ha hS A B V hv p)

theorem Long.response_sum (H : Long n x N r m t u) (C : Packet n x N r m t u e σ A F J)
    (L : R3 → Finset R3) (hL : ∀ i ∈ J, Axes n r (σ i) (A i) (L i))
    (B : ∀ i ∈ J, Band n r t (σ i) T) [Fintype (V3 N)] (χ : AddChar (V3 N) ℂ)
    (hχ : χ ∈ lowFrequencies N r m (r/1000)) :
    (∑ D ∈ J, ‖response (L D) T (A D) (σ D) χ‖) ≤ (3:ℝ)^e / 3^(4*r) := by
  rcases J.eq_empty_or_nonempty with hj|⟨D₀,h₀⟩
  · rw [hj,sum_empty];positivity
  have hr := H.base.hr
  have hl := H.base.length
  have hs := H.base.shift
  have hf := H.base.round
  obtain ⟨q,hq,hd,he⟩ := low_member (by omega) (by omega) χ hχ
  obtain ⟨q',hm,hdeg,hx⟩ := resSmall_monic hq χ he
  rw [← hdeg] at hd
  let R (D p : R3) := ∑ z ∈ poolPairs T {1}, dualRemainder p (σ D) 1 (A D) 0 z χ
  have hd₀ (p : R3) (hp : p ∈ primePool3 r) :
      (∑ D ∈ J, ‖R D p‖) * 3^(6*r) ≤ (3:ℝ)^e * T.card := by
    obtain ⟨h₁,h₂,h₃⟩ := primePool3_spec r p hp
    exact H.dual C rfl h₁ h₂ h₃ hm hd B χ (resLength_annihilator (by omega) rfl hd χ hx)
  have he₀ (D : R3) (hD : D ∈ J) :
      ‖response (L D) T (A D) (σ D) χ‖ ≤ (T.card:ℝ)⁻¹ * ∑ p ∈ primePool3 r, ‖R D p‖ := by
    unfold response
    simp_rw [← mul_sum]
    rw [norm_mul,coeff_norm]
    refine mul_le_mul ?_ ((norm_sum_le _ _).trans
      (sum_le_sum_of_subset_of_nonneg (hL D hD).sub (fun _ _ _ => norm_nonneg _)))
      (norm_nonneg _) (by positivity)
    have ht := (B D hD).pos
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show 1 ≤ (L D).card from (hL D hD).pos)))
  have hcard : ((primePool3 r).card:ℝ) ≤ 3^r := by
    have hh (p : R3) (hp : p ∈ primePool3 r) : Eligible r 1 p := by
      obtain ⟨h₁,h₂,h₃⟩ := primePool3_spec r p hp
      exact ⟨h₁,h₂,h₃,h₂.not_dvd_one⟩
    exact_mod_cast eligible_card hh
  have ht := (B D₀ h₀).pos
  refine (sum_le_sum he₀).trans ?_
  rw [← mul_sum,sum_comm,inv_mul_le_iff₀ (by positivity),← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 3^(2*r))
  rw [mul_assoc,← pow_add, show 4*r+2*r = 6*r by omega,sum_mul]
  refine (sum_le_card_nsmul _ _ _ hd₀).trans ?_
  rw [nsmul_eq_mul,mul_comm (T.card:ℝ),mul_comm _ ((3:ℝ)^(2*r))]
  exact mul_le_mul_of_nonneg_right
    (hcard.trans (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)

theorem Long.low_mass (H : Long n x N r m t u)
    (C : Packet n x N r m t u e σ A F J) (hS : Box S N)
    (L : R3 → Finset R3)
    (hL : ∀ i ∈ J, Axes n r (σ i) (A i) (L i)) (B : ∀ i ∈ J, Band n r t (σ i) T)
    [Fintype (V3 N)] (χ : AddChar (V3 N) ℂ)
    (hχ : χ ∈ lowFrequencies N r m (r/1000)) :
    (∑ D ∈ J, ‖localHat (L D) T t (A D) (σ D) χ‖) ≤ (3:ℝ)^e * 3^(2*u+1) / 3^r := by
  have h₀ : ((2*n/r:ℕ):ℝ) ≤ 3^u := by exact_mod_cast H.loss
  have h₁ : amp n r * 3^r ≤ (3:ℝ)^u := by
    rw [amp,div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast H.base.price
  have h₂ : (J.card:ℝ) ≤ 3^e := by exact_mod_cast C.size
  refine (sum_le_sum (s := J) fun D hd => H.hat_le (C.elig D hd) (C.deg D hd) hS (hL D hd) (B D hd) χ).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,le_div_iff₀ (by positivity),add_mul]
  have h₃ : (∑ D ∈ J, ‖response (L D) T (A D) (σ D) χ‖) * 3^r ≤ (3:ℝ)^e := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : r ≤ 4*r))
      (sum_nonneg (fun _ _ => norm_nonneg _))).trans ?_
    exact (le_div_iff₀ (by positivity)).mp (H.response_sum C L hL B χ hχ)
  rw [mul_assoc (J.card:ℝ),mul_assoc ((2*n/r:ℕ):ℝ)]
  refine (add_le_add h₃ (mul_le_mul h₂
    (mul_le_mul h₀ h₁ (mul_nonneg (amp_nonneg _ _) (by positivity)) (by positivity))
    (mul_nonneg (by positivity) (mul_nonneg (amp_nonneg _ _) (by positivity)))
    (by positivity))).trans ?_
  rw [pow_succ,show 2*u = u+u by omega,pow_add,← mul_one_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₄ : (1:ℝ) ≤ 3^u := one_le_pow₀ (by norm_num)
  nlinarith

theorem Long.low (H : Long n x N r m t u)
    (C : Packet n x N r m t u e σ A F J) (hS : Box S N)
    (L : R3 → Finset R3)
    (hL : ∀ i ∈ J, Axes n r (σ i) (A i) (L i)) (B : ∀ i ∈ J, Band n r t (σ i) T)
    [Fintype (V3 N)] :
    (∑ D ∈ J, ∑ χ ∈ lowFrequencies N r m (r/1000), ‖localHat (L D) T t (A D) (σ D) χ‖^2) ≤
      (3:ℝ)^e * ((3:ℝ)^(4*u))⁻¹ := by
  have hr := H.base.hr
  have hu := H.base.small
  have hs := H.base.shift
  have hl := H.base.length
  have hc := low_card (k := r/1000) (by omega) (by omega) hs H.base.round
  let LF := lowFrequencies N r m (r/1000)
  have hp (χ : AddChar (V3 N) ℂ) (hχ : χ ∈ LF) :
      (∑ D ∈ J, ‖localHat (L D) T t (A D) (σ D) χ‖^2) ≤
        (3:ℝ)^(u+1) * ((3:ℝ)^e * 3^(2*u+1) / 3^r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.low_mass C hS L hL B χ hχ) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun D hd => ?_
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (H.hat_max (C.elig D hd) (C.deg D hd) hS (hL D hd) (B D hd) χ).trans ?_
    rw [pow_succ]
    linarith only [show (0:ℝ) ≤ 3^u by positivity]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ hp).trans ?_
  rw [nsmul_eq_mul]
  have hc' : (LF.card:ℝ) ≤ 3^(12*(r/1000)+4) := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hc' (by positivity)).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem Long.error (H : Long n x N r m t u)
    (C : Packet n x N r m t u e σ A F J) (hS : Box S N)
    (L : R3 → Finset R3)
    (hL : ∀ i ∈ J, Axes n r (σ i) (A i) (L i)) (B : ∀ i ∈ J, Band n r t (σ i) T) :
    (∑ D ∈ J, ∑ V ∈ S, ‖1-∑ p ∈ primePool3 r,
        cut (L D) T t p (W (σ D*p) (σ D*V+A D))‖^2) ≤ (3:ℝ)^(N+e) * (((3:ℝ)^u)⁻¹)^2 := by
  let _ := boxFintype N
  have h₂ : (J.card:ℝ) ≤ 3^e := by exact_mod_cast C.size
  refine (sum_le_sum (s := J) fun D hd => H.spectrum (C.elig D hd) (C.deg D hd) hS (hL D hd) (B D hd)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,monicBoxCard hS,Nat.cast_pow,
    Nat.cast_ofNat,pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (add_le_add (H.low C hS L hL B)
    (mul_le_mul_of_nonneg_right h₂ (by positivity))).trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← two_mul,← div_eq_mul_inv,inv_pow,← one_div,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_mul]
  have hu := H.base.pos
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : u*2+1 ≤ 4*u))
  rw [pow_succ]
  linarith only [show (0:ℝ) ≤ 3^(u*2) by positivity]


def Covered (n N r t u e : ℕ) (σ A : R3 → R3) (J S : Finset R3) :=
  ∃ w : R3 → R3 → R3 → ℂ, (∀ i ∈ J, Cert n r t (σ i) (A i) S (w i)) ∧
      (∑ i ∈ J, ∑ v ∈ S, ‖1 - ∑ p ∈ primePool3 r,
        w i p (W (σ i*p) (σ i*v+A i))‖^2) ≤ (3:ℝ)^(N+e) * (((3:ℝ)^u)⁻¹)^2

theorem Long.covered (H : Long n x N r m t u)
    (C : Packet n x N r m t u e σ A F J) (hS : Box S N) :
    Covered n N r t u e σ A J S := by
  have h (i : R3) (hi : i ∈ J) : ∃ I, Axes n r (σ i) (A i) I := by
    obtain ⟨hm,_,hd,ha⟩ := C.elig i hi
    exact axes_exists H.base hm hd (fun h => ha (h ▸ dvd_zero _)) (C.deg i hi)
  choose! L hL using h
  obtain ⟨T,hT⟩ := H.band (a := 1)
  have B (i : R3) (hi : i ∈ J) : Band n r t (σ i) T := by
    obtain ⟨hm,hir,hd,_⟩ := C.elig i hi
    exact hT _ ⟨hm,hir,hd,hir.not_dvd_one⟩
  exact ⟨fun i => cut (L i) T t,
    fun i hi => H.cert (C.elig i hi) (C.deg i hi) hS (hL i hi) (B i hi), H.error C hS L hL B⟩

theorem short_covered (H : Single.Params n x N r m t u)
    (hS : Box S N) (hj : J.card ≤ 3^e) (hE : ∀ i ∈ J, Eligible x (A i) (σ i))
    (ha : ∀ i ∈ J, (A i).natDegree ≤ n) :
    Covered n N r t u e σ A J S := by
  have h (i : R3) (hi : i ∈ J) : ∃ w, Control n r t u (σ i) (A i) S w := by
    obtain ⟨hm,_,hd,h⟩ := hE i hi
    exact Single.cover H hm hd (fun h' => h (h' ▸ dvd_zero _)) (ha i hi) hS
  choose! w hw using h
  refine ⟨w, fun i hi => (hw i hi).cert,?_⟩
  refine (sum_le_card_nsmul _ _ _ (fun i hi => (hw i hi).error)).trans ?_
  rw [nsmul_eq_mul,← mul_assoc,monicBoxCard hS]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast (Nat.mul_le_mul_right (3^N) hj).trans_eq
    (by rw [Nat.mul_comm,pow_add])

end
end Paired

/- The discarded-axis and two-row estimates below adapt Proof005 of the
same verified bundle to two different constant terms. -/
namespace Paired
open Chowla02 Chowla05 Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {n x z r t N m k l K j : ℕ} {M L h g p : R3} {V : Finset R3}
variable {ρ τ ψ c d : R3 → ℂ} {C T ε : ℝ} {mu : R3 → ℤ}

structure TwinRate (n x z r t N m k l K j : ℕ) (C T ε : ℝ) : Prop where
  R : PairBudget n x z z r t m k l
  hK : Sparse.DivCap (12*n) K
  hx : 3*x ≤ n
  hN : N+x = n
  hNr : 4*r ≤ N
  hj : 6*j ≤ r/10
  hlen : r+3*(6*j+m) ≤ N
  hC : 0 ≤ C
  hT : 0 < T
  hε : 0 ≤ ε
  hprice : 3^(12*j)*(T*C)^2*pairCost z z k l K T ≤ ε*3^(m/Sparse.fixedDen l (k+1))
  hbad : ((2*(r/2+1)+4*n:ℕ):ℝ) ≤ ε*3^(r/10-1)
  haxis : (4:ℝ)*n ≤ 3^r*ε
  htail : K*((n:ℝ)+1)*3^(n-j) ≤ 3^x*3^N*ε


theorem TwinRate.discarded_card (B : TwinRate n x z r t N m k l K j C T ε)
    (hV : Box V N) (hM : M.natDegree = x) (hL : L.natDegree = x)
    (hi : Irreducible p) (hp : p.natDegree = r) (hh : h.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (hgood : ¬ p ∣ M*L*(M*g-L*h)) :
    ((discarded V M L h g p r j).card:ℝ) ≤
    exceptionCount V M h j + exceptionCount V L g j + V.card*ε := by
  have hD : (W (p*(M*L)) (M*g-L*h)).natDegree ≤ 4*n := by
    have h₁ := natDegree_sub_le_of_le (natDegree_mul_le_of_le hM.le hg)
      (natDegree_mul_le_of_le hL.le hh)
    rw [max_self] at h₁
    have := B.hx
    have := B.R.hrn
    exact (axis_det_degree p M L _).trans (by omega)
  have ht := pairBad_card hV hp B.R.hr B.hNr (axis_det_ne_zero hi hgood) hD
  have h₀ : ((pairBad V M L h g p r).card:ℝ) ≤ V.card*ε := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (3:ℝ)^(r/10-1))
    refine le_trans (b := ((2*(r/2+1)+4*n:ℕ):ℝ) * V.card) (by exact_mod_cast ht) ?_
    exact (mul_le_mul_of_nonneg_right B.hbad (Nat.cast_nonneg _)).trans_eq (by ring)
  have hc : (discarded V M L h g p r j).card ≤ (pairBad V M L h g p r).card +
      (V.filter fun v => tailLarge j (M*v+h)).card + (V.filter fun v => tailLarge j (L*v+g)).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  refine (Nat.cast_le (α := ℝ) |>.mpr hc).trans ?_
  unfold exceptionCount
  rw [Nat.cast_add,Nat.cast_add]
  linarith



theorem TwinRate.bound (B : TwinRate n x z r t N m k l K j C T ε)
    (H : AxisRow V M h p ρ n x r t (C/3^r)) (J : AxisRow V L g p τ n x r t (C/3^r))
    (hV : Box V N) (hi : Irreducible p) (hp : p.natDegree = r) (hh : h.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (hmu : IsMobius3 mu)
    (hc : ∀ M : R3, M.Monic → M.natDegree = z → ‖c M‖ ≤ T)
    (hd : ∀ M : R3, M.Monic → M.natDegree = z → ‖d M‖ ≤ T)
    (hψ : Character ψ) :
    T^2 * ‖∑ v ∈ V, sample M L h g p (raw ρ τ) ψ (gamma mu z c) (gamma mu z d) v‖ *
      ((3:ℝ)^r)^2 ≤ V.card*ε +
      (exceptionCount V M h j + exceptionCount V L g j + V.card*ε +
        (if p ∣ M*L*(M*g-L*h) then (V.card:ℝ) else 0))*pairLoss K C T := by
  have hε := B.hε
  have hT := B.hT
  by_cases ha : p ∣ M*L*(M*g-L*h)
  · rw [ite_eq_left ha]
    have hl : 0 ≤ pairLoss K C T := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    refine le_trans (b := V.card*pairLoss K C T) ?_
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (by unfold exceptionCount; positivity)) hl).trans (le_add_of_nonneg_left (by positivity)))
    have h₀ := (norm_sum_le _ _).trans (sum_le_card_nsmul V _ _
      (raw_point H J hmu B.hK hT.le hc hd hψ))
    rw [nsmul_eq_mul] at h₀
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))
      (sq_nonneg _)).trans_eq ?_
    unfold pairLoss
    field_simp
  · rw [ite_eq_right ha,add_zero]
    have hl := sample_estimate B.R (H.pair J hi hp (by have := B.R.hr; omega)) hV
      hmu B.hK hT (sq_nonneg _) hc hd B.hj B.hlen hψ
    refine scaled_sample (Nat.cast_nonneg _) (by positivity) (sq_nonneg _) (by positivity)
      (discard_bound H J hmu B.hK hT.le hc hd hψ j) hl B.hprice ?_
    exact B.discarded_card hV H.deg J.deg hi hp hh hg ha

theorem correlation_eq (lam : ZMod 3) (H : R3 → R3) (w : R3 → R3 → R3 → ℂ)
    (a : R3 → ℂ) (mu : R3 → ℤ) (z : ℕ) (c : R3 → ℂ) (p D E : R3) (V : Finset R3) :
    (∑ v ∈ V, (axisFactor lam (H D) w D p v * Chowla05.multiplier lam (H D) a (fun _ => 1) mu z c D v) *
      conj (axisFactor lam (H E) w E p v * Chowla05.multiplier lam (H E) a (fun _ => 1) mu z c E v)) =
    (a D*conj (a E)) * ∑ v ∈ V, sample (slope lam D) (slope lam E) (H D) (H E) p
      (raw (w D p) (w E p)) (fun _ => 1)
      (gamma mu z c) (gamma mu z (fun M => conj (c M))) v := by
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have ht (f : R3) : shift lam (H f) (f*v) = slope lam f*v+H f := by simp only [Chowla05.shift,Chowla05.slope,mul_assoc]
  simp only [sample,onAxis,raw,axisFactor,Chowla05.multiplier,map_mul,map_one,gamma_conj,ht]
  ring


variable {S : Finset R3} {H : R3 → R3} {w : R3 → R3 → R3 → ℂ}
variable {a b : R3 → ℂ} {lam : ZMod 3} {A Y : ℝ}

def trouble (r : ℕ) (lam : ZMod 3) (H : R3 → R3) (D E : R3) :=
  (primePool3 r).filter fun p =>
    p ∣ slope lam D*slope lam E*(slope lam D*H E-slope lam E*H D)

def countBad (V : Finset R3) (lam : ZMod 3) (H : R3 → R3) (j : ℕ) (D : R3) :=
  exceptionCount V (slope lam D) (H D) j

def term (lam : ZMod 3) (H : R3 → R3) (a : R3 → ℂ) (mu : R3 → ℤ)
    (z : ℕ) (c : R3 → ℂ) (D v : R3) :=
  Chowla05.multiplier lam (H D) a (fun _ => 1) mu z c D v

def onRow (lam : ZMod 3) (H : R3 → R3) (w : R3 → R3 → R3 → ℂ) (D p v : R3) :=
  axisFactor lam (H D) w D p v

def away (r : ℕ) (S V : Finset R3) (ρ : R3 → R3 → R3 → ℂ) (F : R3 → R3 → ℂ) :=
  ∑ p ∈ primePool3 r, ∑ D ∈ S, ∑ E ∈ S.erase D,
      ‖∑ v ∈ V, (ρ D p v * F D v) * conj (ρ E p v * F E v)‖

structure Block (n x z r t : ℕ) (C T : ℝ) (lam : ZMod 3) (H : R3 → R3)
    (S V : Finset R3) (w : R3 → R3 → R3 → ℂ) (a c : R3 → ℂ) : Prop where
  deg : ∀ D ∈ S, (H D).natDegree ≤ n
  slope : ∀ D ∈ S, Chowla05.slope lam D ≠ 0 ∧ (Chowla05.slope lam D).natDegree = x
  sep : ∀ D ∈ S, ∀ E ∈ S.erase D, Chowla05.slope lam D*H E-Chowla05.slope lam E*H D ≠ 0
  alpha : ∀ D ∈ S, ‖a D‖ ≤ T
  weight : ∀ M : R3, M.Monic → M.natDegree = z → ‖c M‖ ≤ T
  axes : ∀ D ∈ S, ∀ p ∈ primePool3 r,
      AxisRow V (Chowla05.slope lam D) (H D) p (w D p) n x r t (C/3^r)

theorem TwinRate.away (B : TwinRate n x z r t N m k l K j C T ε)
    (G : Block n x z r t C T lam H S V w a c)
    (hV : Box V N) (hmu : IsMobius3 mu)
    (hx : (S.card:ℝ) ≤ A) (hy : ε ≤ Y)
    (hz : ∑ D ∈ S, countBad V lam H j D ≤ A*3^N*Y) :
    away r S V (onRow lam H w) (term lam H a mu z c)*3^r ≤
      A^2*3^N*(ε+4*Y*pairLoss K C T) := by
  have hT := B.hT
  have he := B.hε
  have hp : ((primePool3 r).card:ℝ) ≤ 3^r := by exact_mod_cast pool_upper r
  have hv : (V.card:ℝ) = 3^N := by exact_mod_cast monicBoxCard hV
  have hf (D : R3) (hD : D ∈ S) (E : R3) (hE : E ∈ S.erase D) (p : R3)
      (hpi : p ∈ primePool3 r) :
      ‖∑ v ∈ V, (onRow lam H w D p v * term lam H a mu z c D v) *
        conj (onRow lam H w E p v * term lam H a mu z c E v)‖ * ((3:ℝ)^r)^2 ≤
        3^N * ε + (countBad V lam H j D + countBad V lam H j E + 3^N * Y +
        (if p ∈ trouble r lam H D E then (3:ℝ)^N else 0)) * pairLoss K C T := by
    obtain ⟨_,hi,hr⟩ := primePool3_spec r p hpi
    have hd : ∀ M : R3, M.Monic → M.natDegree = z → ‖conj (c M)‖ ≤ T :=
      fun M hm heq => by rw [RCLike.norm_conj]; exact G.weight M hm heq
    have hE' := mem_of_mem_erase hE
    have hpair := B.bound (G.axes D hD p hpi) (G.axes E hE' p hpi) hV hi hr
      (G.deg D hD) (G.deg E hE') hmu G.weight hd (ψ := fun _ => 1) (by simp [Character])
    unfold onRow term countBad
    rw [correlation_eq,norm_mul,norm_mul,RCLike.norm_conj]
    rw [hv] at hpair
    simp only [trouble,mem_filter,hpi,true_and]
    have hh₁ : ‖a D‖ * ‖a E‖ ≤ T^2 :=
      (mul_le_mul (G.alpha _ hD) (G.alpha _ hE') (norm_nonneg _) hT.le).trans_eq (sq T).symm
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh₁ (norm_nonneg _))
      (sq_nonneg _)).trans (hpair.trans ?_)
    have : 0 ≤ pairLoss K C T := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    gcongr
  have hb (D : R3) (hd : D ∈ S) (E : R3) (hE : E ∈ S.erase D) :
      ((trouble r lam H D E).card:ℝ) ≤ 3^r*Y := by
    have he' := mem_of_mem_erase hE
    obtain ⟨hm,h₁⟩ := G.slope D hd
    obtain ⟨hm',h₂⟩ := G.slope E he'
    refine le_trans ?_ (B.haxis.trans (mul_le_mul_of_nonneg_left hy (by positivity)))
    have hx := B.hx
    have h₁' : (slope lam D).natDegree ≤ n := by omega
    have h₂' : (slope lam E).natDegree ≤ n := by omega
    have hc : (trouble r lam H D E).card ≤ 4*n := by
      refine (axis_card_le (by have := B.R.hr; omega : 0 < r)
        (mul_ne_zero (mul_ne_zero hm hm') (G.sep D hd E hE))
        (fun p hp => primePool3_spec r p (mem_filter.mp hp).1)
        (fun p hp => (mem_filter.mp hp).2)).trans ?_
      refine (Nat.div_le_self _ _).trans ?_
      exact (natDegree_mul_le_of_le (natDegree_mul_le_of_le h₁' h₂')
        (natDegree_sub_le_of_le (natDegree_mul_le_of_le h₁' (G.deg E he'))
          (natDegree_mul_le_of_le h₂' (G.deg D hd)))).trans (by omega)
    exact_mod_cast hc
  exact pair_summation (primePool3 r) S (countBad V lam H j) (trouble r lam H)
    _ hx hp (by positivity) (by positivity) he
    (show 0 ≤ pairLoss K C T from mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (he.trans hy) (fun _ _ => Nat.cast_nonneg _) hz hb hf

def charge (W B T ε R E Z : ℝ) :=
  2*W*B^2 * (E*T^6 + W*(T⁻¹+ε+4*ε*R) + Z*(4*R))

theorem charge_bound {X L P i B O E Z R : ℝ}
    (hx : 0 < X) (hl : 0 < L) (hp : 0 < P)
    (hi : 0 ≤ i) (hi' : i ≤ P) (ht : 0 < T) (hd : T^9 ≤ X)
    (ho : 0 ≤ O) (hO : O*P ≤ X^2*L*(ε+4*(ε+Z/(X*L))*R)) :
    2*(E*(X*L*(B*T^3)^2) + (i*(L*B^2))*(i*(X*(L*((T/P)*T^3)^2))+O)) ≤
      charge (X*L) B T ε R E Z := by
  have h₁ : T^8 ≤ X*T⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ ht,← pow_succ]
    exact hd
  have h₂ : P*(i*(X*(L*((T/P)*T^3)^2))+O) ≤
      X*L*(X*T⁻¹) + X^2*L*(ε+4*(ε+Z/(X*L))*R) := by
    rw [mul_add,mul_comm P O]
    refine add_le_add (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hi' (by positivity)) hp.le) ?_) hO
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
    apply le_of_eq
    field_simp
  have h₃ : i*(L*B^2)*(i*(X*(L*((T/P)*T^3)^2))+O) ≤
      L*B^2*(X*L*(X*T⁻¹) + X^2*L*(ε+4*(ε+Z/(X*L))*R)) := by
    rw [mul_comm i (L*B^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hi' (by positivity)).trans h₂)
      (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl h₃) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold charge
  field_simp
  ring

theorem sum_charge {ι : Type*} (I : Finset ι) (E Z : ι → ℝ) {W B R D : ℝ}
    (hI : (I.card:ℝ) ≤ D) (hw : 0 ≤ W) (ht : 1 ≤ T) (hr : 0 ≤ R) (he : 0 ≤ ε)
    (hr' : ε + 4*ε*R ≤ T⁻¹)
    (hE : ∑ i ∈ I, E i ≤ D*W*((T^10)⁻¹)^2)
    (hZ : ∑ i ∈ I, Z i ≤ D*W*ε) :
    (∑ i ∈ I, charge W B T ε R (E i) (Z i)) ≤ 8*D*W^2*B^2*T⁻¹ := by
  have ht' : 0 < T := by linarith
  have hd := (Nat.cast_nonneg _).trans hI
  have h₁ : ((T^10)⁻¹)^2 * T^6 ≤ T⁻¹ := by
    field_simp
    ring_nf
    exact one_le_pow₀ ht
  have h₂ : T⁻¹+ε+4*ε*R ≤ 2*T⁻¹ := by linarith
  have h₃ : ε*(4*R) ≤ T⁻¹ := by linarith
  unfold charge
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,← sum_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hE (by positivity))
      (mul_le_mul hI (mul_le_mul_of_nonneg_left h₂ hw) (by positivity) hd))
    (mul_le_mul_of_nonneg_right hZ (by positivity))) (by positivity : (0:ℝ) ≤ 2*W*B^2)).trans ?_
  rw [mul_assoc (D*W) _ (T^6),mul_assoc (D*W) ε]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity)) le_rfl)
    (mul_le_mul_of_nonneg_left h₃ (by positivity))) (by positivity : (0:ℝ) ≤ 2*W*B^2)).trans_eq ?_
  ring

def inaccuracy (r : ℕ) (S V : Finset R3) (ρ : R3 → R3 → R3 → ℂ) :=
  ∑ D ∈ S, ∑ v ∈ V, ‖1 - ∑ p ∈ primePool3 r, ρ D p v‖^2

theorem cell_charge (r : ℕ) (S V : Finset R3) (ρ : R3 → R3 → R3 → ℂ)
    (f : R3 → R3 → ℂ) (b : R3 → ℂ) {B R Z L : ℝ}
    (hx : 0 < A) (hl : 0 < L) (ht : 0 < T) (hd : T^9 ≤ A)
    (hs : (S.card:ℝ) ≤ A) (hv : (V.card:ℝ) = L)
    (hb : ∀ v ∈ V, ‖b v‖ ≤ B)
    (hf : ∀ D ∈ S, ∀ v ∈ V, ‖f D v‖ ≤ T^3)
    (hρ : ∀ D ∈ S, ∀ p ∈ primePool3 r, ∀ v ∈ V, ‖ρ D p v‖ ≤ T/3^r)
    (ho : away r S V ρ f * 3^r ≤ A^2*L*(ε+4*(ε+Z/(A*L))*R)) :
    ‖∑ D ∈ S, ∑ v ∈ V, b v * f D v‖^2 ≤
      charge (A*L) B T ε R (inaccuracy r S V ρ) Z := by
  have h0 : 0 ≤ away r S V ρ f := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => norm_nonneg _
  have hs' (g : R3 → R3 → ℂ) (Q : ℝ) (h : ∀ D ∈ S, ∀ v ∈ V, ‖g D v‖ ≤ Q) :
      (∑ D ∈ S, ∑ v ∈ V, ‖g D v‖^2) ≤ A*(L*Q^2) := by
    refine (sum_le_card_nsmul _ _ (L*Q^2) ?_).trans ?_
    · intro D hD
      refine (sum_le_card_nsmul _ _ (Q^2) (fun v hv =>
        pow_le_pow_left₀ (norm_nonneg _) (h _ hD v hv) _)).trans ?_
      rw [nsmul_eq_mul,hv]
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  refine le_trans (Katai.insert_bound S V (primePool3 r) b f ρ (inaccuracy r S V ρ)
    (A*L*(B*T^3)^2) (L*B^2) (((primePool3 r).card:ℝ)*(A*(L*((T/3^r)*T^3)^2)))
    (away r S V ρ f) le_rfl ?_ ?_ ?_ (by unfold away; apply le_of_eq; congr! 8))
    (charge_bound hx hl (by positivity) (Nat.cast_nonneg _)
      (by exact_mod_cast pool_upper r) ht hd h0 ho)
  · rw [mul_assoc A L]
    refine hs' _ _ ?_
    intro D hD v hv
    rw [norm_mul]
    exact mul_le_mul (hb v hv) (hf _ hD v hv) (norm_nonneg _)
      ((norm_nonneg _).trans (hb v hv))
  · refine (sum_le_card_nsmul _ _ (B^2) (fun v hv =>
      pow_le_pow_left₀ (norm_nonneg _) (hb v hv) _)).trans ?_
    rw [nsmul_eq_mul,hv]
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p hp => hs' _ _ ?_
  intro D hD v hv
  rw [norm_mul]
  exact mul_le_mul (hρ D hD p hp v hv) (hf _ hD v hv) (norm_nonneg _) (by positivity)

def defect (r : ℕ) (lam : ZMod 3) (H : R3 → R3) (w : R3 → R3 → R3 → ℂ)
    (V : Finset R3) (D : R3) : ℝ :=
  ∑ v ∈ V, ‖1-∑ p ∈ primePool3 r, onRow lam H w D p v‖^2

theorem TwinRate.cell (R : TwinRate n x z r t N m k l K j C T ε)
    (G : Block n x z r t C T lam H S V w a c)
    (hV : Box V N) (hmu : IsMobius3 mu) (hK : (K:ℝ) ≤ T) (hC : C ≤ T)
    (hs : (S.card:ℝ) ≤ A) (hd : T^9 ≤ A) {B : ℝ} (hb : ∀ v ∈ V, ‖b v‖ ≤ B) :
    ‖∑ D ∈ S, ∑ v ∈ V, b v * term lam H a mu z c D v‖^2 ≤
      charge (A*3^N) B T ε (pairLoss K C T)
      (∑ D ∈ S, defect r lam H w V D) (∑ D ∈ S, countBad V lam H j D) := by
  have hT := R.hT
  have hx : 0 < A := lt_of_lt_of_le (by positivity) hd
  have hv : (V.card:ℝ) = 3^N := by exact_mod_cast monicBoxCard hV
  refine cell_charge r S V (onRow lam H w) _ b hx (by positivity) hT hd hs hv hb ?_ ?_ ?_
  · intro D hD v hV'
    have hp : 0 < (primePool3 r).card := by
      have hh := primePool3_card (by have := R.R.hr; omega : 0 < r)
      by_contra! hzero
      rw [Nat.eq_zero_of_le_zero hzero,mul_zero] at hh
      exact (by positivity : 0 < 3^r).not_ge hh
    obtain ⟨p,hp⟩ := card_pos.mp hp
    obtain ⟨hm,hd'⟩ := (G.axes D hD p hp).shape v hV'
    have hc : ∀ M : R3, M.Monic → M.natDegree=z → ‖c M‖ ≤ T*tau M^0 := by
      simpa only [pow_zero,mul_one] using G.weight
    have hg := Moment.gamma_bound hmu hm hT.le hc
    rw [zero_add,pow_one] at hg
    have hτ := (divCap_tau R.hK hm (by omega)).trans hK
    have hg' := hg.trans (mul_le_mul_of_nonneg_left hτ hT.le)
    simp only [term,Chowla05.multiplier,mul_one,Chowla05.shift,← mul_assoc (Polynomial.C lam) D v,
      norm_mul]
    rw [show T^3 = T*(T*T) by ring]
    exact mul_le_mul (G.alpha D hD) hg' (norm_nonneg _) (by positivity)
  · intro D hD p hp v hv'
    exact ((G.axes D hD p hp).amp v hv').trans
      (div_le_div_of_nonneg_right hC (by positivity))
  let Z := ∑ D ∈ S, countBad V lam H j D
  have hz : 0 ≤ Z := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine R.away G hV hmu hs (le_add_of_nonneg_right (by positivity)) ?_
  rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) R.hε)

end
end Paired

namespace Paired
open Chowla02 Chowla05 Chowla05.Inverse Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section

variable {n x y z N r t m k l u K q J Y H : ℕ} {η : ℝ}

def permits (n x y z r : ℕ) :=
  y+10*r ≤ x ∧ ((6*x+4*z+5000*r ≤ n ∧ 11*x+12*z+5000*r ≤ 2*n) ∨
    (7*x+6*z+5000*r ≤ n+3*y ∧ 5*x+2*z+5000*r ≤ n))

def lengthT (N x z r m : ℕ) := max (2*m-50*r) (N/3+2*x+2*z+10*r)

def IndexWindow (n x y N r m t u : ℕ) :=
  Single.Params n x N r m (2*m-50*r) (10*u) ∧
    (t = 2*m-50*r ∨ (Long n x N r m t (10*u) ∧
      (Budget n x N r t (10*u) (resLength r m (r/1000)) ∨
        Sixth N t r (resLength r m (r/1000)) x y)))

theorem get_geometry (A : Scale η n q J Y H r k l u K) (ht : N+x=n)
    (hp : permits n x y z r)
    (hm : m = localM N r) (ht' : t = lengthT N x z r m) :
    PairBudget n x z z r t (m-r/100) k l ∧ 3*x ≤ n ∧ 4*r ≤ N ∧
      6*(40*u) ≤ r/10 ∧ r+3*(6*(40*u)+(m-r/100)) ≤ N := by
  have hr := A.hr
  have hs := A.reserve
  have hn := A.hrn
  have hk := A.hk
  have hl := A.hl
  have hh := A.hm
  unfold permits at hp
  unfold localM at hm
  unfold lengthT at ht'
  refine ⟨?_,by omega,by omega,by omega,by omega⟩
  constructor <;> omega

theorem twinRate (A : Scale η n q J Y H r k l u K) (ht : N+x=n)
    (hp : permits n x y z r)
    (hm : m = localM N r) (ht' : t = lengthT N x z r m) :
    TwinRate n x z r t N (m-r/100) k l K (40*u) (Single.cost n r) (3^u)
      (((3:ℝ)^(20*u))⁻¹) := by
  obtain ⟨R,hx,hN,hj,hlen⟩ := get_geometry A ht hp hm ht'
  have hr := R.hrn
  have hg : 520*u ≤ (m-r/100)/Sparse.fixedDen l (k+1) := by
    apply (Nat.le_div_iff_mul_le (Sparse.fixedDen_pos A.hl (k+1))).mpr
    have := A.gain
    have := R.hlen
    omega
  have hz : ((z+z+1:ℕ):ℝ) ≤ 3^u := by
    apply le_trans _ A.big
    unfold permits at hp
    exact_mod_cast (by omega : z+z+1 ≤ 10*(n+1))
  have hK : (K:ℝ) ≤ 3^u := by exact_mod_cast A.hK
  have he := Price.exceptions A.small hr A.big
  exact ⟨R,A.hdiv,hx,ht,hN,hj,hlen,Nat.cast_nonneg _,by positivity,Price.price_nonneg _,
    Price.clean hK hz A.base (Nat.cast_nonneg _) (by exact_mod_cast A.hprice) hg,
    he.1,he.2,Price.tail hK A.big (A.small.trans hr) ht⟩

theorem geometryFirst (A : Long n x N r m t u) (ht' : t = N/3+2*x+2*z+10*r)
    (hp : 6*x+4*z+5000*r ≤ n ∧ 11*x+12*z+5000*r ≤ 2*n) :
    Budget n x N r t u (resLength r m (r/1000)) := by
  have hr := A.base.hr
  have hx := A.hx
  have h₀ := A.base.shift
  have h₁ := A.base.round
  have h₂ := A.base.total
  have h₃ := A.base.small
  have h₄ := A.ht
  refine ⟨h₂,hr,hx,by unfold resLength;omega,by omega,A.bound,h₃,A.base.div,?_,?_⟩
  · unfold width resLength
    omega
  · unfold width resLength
    omega

theorem geometrySixth (A : Long n x N r m t u) (ht' : t = N/3+2*x+2*z+10*r)
    (hy : y+10*r ≤ x) (h : 9*(t+2)+7 ≤ 3^r)
    (hp : 7*x+6*z+5000*r ≤ n+3*y ∧ 5*x+2*z+5000*r ≤ n)
    (hl : 2*m-50*r < t) :
    Sixth N t r (resLength r m (r/1000)) x y := by
  have hr := A.base.hr
  have hx := A.hx
  have h₀ := A.base.shift
  have h₁ := A.base.round
  have h₂ := A.base.total
  have h₃ := A.base.small
  have h₄ := A.ht
  have h₅ := A.base.length
  refine ⟨hr,?_,?_,?_,?_,by omega,?_,h⟩ <;> unfold resLength
  · omega
  · omega
  · omega
  · unfold gap
    omega
  · unfold gap
    omega

theorem window (A : Scale η n q J Y H r k l u K) (ht : N+x=n)
    (hp : permits n x y z r) (hm : m = localM N r) (ht' : t = lengthT N x z r m) :
    IndexWindow n x y N r m t u := by
  have hu := A.pos
  have hr := A.reserve
  have hr' := A.hrn
  unfold permits at hp
  unfold localM at hm
  unfold lengthT at ht'
  have hd : u ≤ 10*u := by omega
  have ho := Nat.pow_le_pow_right (by decide : 0 < 3) hd
  have h : Single.Params n x N r m (2*m-50*r) (10*u) :=
    ⟨ht,by omega,by omega,by omega,rfl,by omega,by omega,A.hprice.trans ho,
      fun f hf hf' j => (A.cap f hf hf' j).trans ho⟩
  refine ⟨h,?_⟩
  rcases le_or_gt t (2*m-50*r) with h'|h'
  · exact Or.inl (by omega)
  have B : Long n x N r m t (10*u) := ⟨h,by omega,by omega,by omega⟩
  refine Or.inr ⟨B,?_⟩
  have he : t = N/3+2*x+2*z+10*r := by omega
  obtain ⟨hy,h₁|h₂⟩ := hp
  · exact Or.inl (geometryFirst B he h₁)
  refine Or.inr (geometrySixth B he hy ?_ h₂ h')
  have hh : 10*(n+1) ≤ 3^u := by exact_mod_cast A.big
  exact le_trans (by omega : 9*(t+2)+7 ≤ 10*(n+1))
    (hh.trans (Nat.pow_le_pow_right (by decide) (by omega : u ≤ r)))

end
end Paired
