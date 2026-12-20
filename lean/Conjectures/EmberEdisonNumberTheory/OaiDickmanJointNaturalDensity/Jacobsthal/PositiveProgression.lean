import Mathlib

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Jacobsthal/Estimates/BivariateCalculus.lean
Apache License 2.0.
-/

namespace OAI

namespace Erdos970

section

namespace ErdosImplicitCurvature

abbrev Bivariate := MvPolynomial (Fin 2) ℝ

noncomputable def peval (Q : Bivariate) (x y : ℝ) : ℝ :=
  MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) Q

noncomputable def partialX (Q : Bivariate) : Bivariate := MvPolynomial.pderiv 0 Q
noncomputable def partialY (Q : Bivariate) : Bivariate := MvPolynomial.pderiv 1 Q

@[simp] theorem peval_C (c x y : ℝ) : peval (MvPolynomial.C c) x y = c := by
  simp [peval]
@[simp] theorem peval_add (P Q : Bivariate) (x y : ℝ) :
    peval (P+Q) x y = peval P x y+peval Q x y := by simp [peval]
@[simp] theorem peval_mul (P Q : Bivariate) (x y : ℝ) :
    peval (P*Q) x y = peval P x y*peval Q x y := by simp [peval]
@[simp] theorem peval_X_zero (x y : ℝ) : peval (MvPolynomial.X 0) x y = x := by simp [peval]
@[simp] theorem peval_X_one (x y : ℝ) : peval (MvPolynomial.X 1) x y = y := by simp [peval]
@[simp] theorem peval_zero (x y : ℝ) : peval 0 x y = 0 := by simp [peval]
@[simp] theorem peval_one (x y : ℝ) : peval 1 x y = 1 := by simp [peval]

theorem mixed_partials (Q : Bivariate) : partialY (partialX Q) = partialX (partialY Q) := by
  classical
  ext m
  simp [partialX, partialY, MvPolynomial.coeff_pderiv,
    (add_assoc), add_left_comm, add_comm, mul_left_comm, mul_comm]

theorem hasDerivAt_peval (Q : Bivariate) (u v : ℝ → ℝ) (du dv x : ℝ)
    (hu : HasDerivAt u du x) (hv : HasDerivAt v dv x) :
    HasDerivAt (fun t => peval Q (u t) (v t))
      (peval (partialX Q) (u x) (v x)*du+peval (partialY Q) (u x) (v x)*dv) x := by
  induction Q using MvPolynomial.induction_on with
  | C c => simpa [partialX, partialY, MvPolynomial.pderiv_C] using hasDerivAt_const x c
  | add P Q hP hQ =>
      have h := (hP.add hQ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun t => peval_add P Q (u t) (v t)))
      apply h.congr_deriv
      simp only [partialX, partialY, map_add, peval_add]
      ring
  | mul_X P i hP =>
      fin_cases i
      · have h := (hP.mul hu).congr_of_eventuallyEq
          (Filter.Eventually.of_forall (fun t => show peval (P*MvPolynomial.X 0) (u t) (v t) =
            peval P (u t) (v t)*u t by simp))
        apply h.congr_deriv
        simp [partialX, partialY]
        ring
      · have h := (hP.mul hv).congr_of_eventuallyEq
          (Filter.Eventually.of_forall (fun t => show peval (P*MvPolynomial.X 1) (u t) (v t) =
            peval P (u t) (v t)*v t by simp))
        apply h.congr_deriv
        simp [partialX, partialY]
        ring

theorem hasDerivAt_peval_graph (Q : Bivariate) (f : ℝ → ℝ) (df x : ℝ)
    (hf : HasDerivAt f df x) :
    HasDerivAt (fun t => peval Q t (f t))
      (peval (partialX Q) x (f x)+peval (partialY Q) x (f x)*df) x := by
  simpa using hasDerivAt_peval Q id f 1 df x (hasDerivAt_id x) hf

end ErdosImplicitCurvature

end

end Erdos970

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Jacobsthal/Estimates/SortedRealGaps.lean
Apache License 2.0.
-/

namespace OAI

namespace Erdos970

section

open Set
namespace ErdosMarkedStrips

noncomputable def gapLeft (E : Finset ℝ) (i : Fin (E.card-1)) : ℝ :=
  E.orderEmbOfFin rfl ⟨i.val,by have h := i.isLt; omega⟩

noncomputable def gapRight (E : Finset ℝ) (i : Fin (E.card-1)) : ℝ :=
  E.orderEmbOfFin rfl ⟨i.val+1,by have h := i.isLt; omega⟩

theorem gapLeft_mem (E : Finset ℝ) (i : Fin (E.card-1)) : gapLeft E i ∈ E :=
  E.orderEmbOfFin_mem rfl _

theorem gapRight_mem (E : Finset ℝ) (i : Fin (E.card-1)) : gapRight E i ∈ E :=
  E.orderEmbOfFin_mem rfl _

theorem gap_lt (E : Finset ℝ) (i : Fin (E.card-1)) : gapLeft E i < gapRight E i := by
  apply (E.orderEmbOfFin rfl).strictMono
  change i.val < i.val+1
  omega

theorem no_mark_in_gap (E : Finset ℝ) (i : Fin (E.card-1)) {x : ℝ}
    (hx : x ∈ Ioo (gapLeft E i) (gapRight E i)) : x ∉ E := by
  intro hE
  obtain ⟨j,hj⟩ := (E.range_orderEmbOfFin rfl).symm.subset hE
  have hl : gapLeft E i < E.orderEmbOfFin rfl j := by simpa only [hj] using hx.1
  have hh : E.orderEmbOfFin rfl j < gapRight E i := by simpa only [hj] using hx.2
  have hlo := (E.orderEmbOfFin rfl).lt_iff_lt.mp hl
  have hhi := (E.orderEmbOfFin rfl).lt_iff_lt.mp hh
  change i.val < j.val at hlo
  change j.val < i.val+1 at hhi
  omega

theorem exists_gap_of_not_mem (E : Finset ℝ) {S x : ℝ} (h0 : 0 ∈ E) (hS : S ∈ E)
    (hx : x ∈ Icc 0 S) (hxE : x ∉ E) :
    ∃ i : Fin (E.card-1), x ∈ Ioo (gapLeft E i) (gapRight E i) := by
  classical
  let e := E.orderEmbOfFin rfl
  obtain ⟨j0,hj0⟩ := (E.range_orderEmbOfFin rfl).symm.subset h0
  obtain ⟨jS,hjS⟩ := (E.range_orderEmbOfFin rfl).symm.subset hS
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 (fun he => hxE (he ▸ h0))
  let A := Finset.univ.filter (fun j : Fin E.card => e j < x)
  have hA : A.Nonempty := ⟨j0,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by simpa only [e,hj0] using hx0⟩⟩
  let j := A.max' hA
  have hjA : j ∈ A := A.max'_mem hA
  have hjx : e j < x := (Finset.mem_filter.mp hjA).2
  have hjSlt : j < jS := e.lt_iff_lt.mp (hjx.trans_le (by simpa only [e,hjS] using hx.2))
  have hnext : j.val+1 < E.card := by have hj := jS.isLt; change j.val < jS.val at hjSlt; omega
  let k : Fin E.card := ⟨j.val+1,hnext⟩
  have hnot : ¬e k < x := by
    intro hkx
    have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkx⟩
    have hle : k ≤ j := A.le_max' k hkA
    change j.val+1 ≤ j.val at hle
    omega
  have hxne : x ≠ e k := by
    intro he
    apply hxE
    rw [he]
    exact E.orderEmbOfFin_mem rfl k
  let i : Fin (E.card-1) := ⟨j.val,by omega⟩
  refine ⟨i,?_,?_⟩
  · exact hjx
  · exact lt_of_le_of_ne (le_of_not_gt hnot) hxne

theorem number_of_gaps_le (E : Finset ℝ) : Fintype.card (Fin (E.card-1)) ≤ E.card := by simp

end ErdosMarkedStrips

end

end Erdos970

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Jacobsthal/Estimates/PositiveProgression.lean
Apache License 2.0.
-/

namespace OAI

namespace Erdos970

section

namespace ErdosInverseHits

def hitLength (Y M b : ℕ) : ℕ := (Y+M-b)/M

theorem lt_hitLength_iff (Y M b j : ℕ) (hM : 0 < M) (hb : b ≤ M) :
    j < hitLength Y M b ↔ b+M*j ≤ Y := by
  unfold hitLength
  rw [Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le hM,
    Nat.le_sub_iff_add_le (by omega : b ≤ Y+M)]
  constructor <;> intro h <;> nlinarith

theorem exists_positive_coordinate (M b n : ℕ) (_hM : 0 < M)
    (hb1 : 1 ≤ b) (hbM : b ≤ M) (hn : 1 ≤ n) (hres : Nat.ModEq M n b) :
    ∃ j : ℕ,n = b+M*j := by
  have hsub : Nat.ModEq M (n-1) (b-1) := by
    apply Nat.ModEq.add_left_cancel' 1
    simpa only [Nat.add_sub_of_le hn,Nat.add_sub_of_le hb1] using hres
  have hbsmall : b-1 < M := by omega
  have hrem : (n-1) % M = b-1 := by
    change (n-1) % M = (b-1) % M at hsub
    simpa only [Nat.mod_eq_of_lt hbsmall] using hsub
  refine ⟨(n-1)/M,?_⟩
  have heq := Nat.mod_add_div (n-1) M
  rw [hrem] at heq
  omega

noncomputable def positiveHits (Y M b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 Y).filter (fun n => Nat.ModEq M n b)

theorem positiveHits_eq_image (Y M b : ℕ) (hM : 0 < M) (hb1 : 1 ≤ b) (hbM : b ≤ M) :
    positiveHits Y M b = (Finset.range (hitLength Y M b)).image (fun j => b+M*j) := by
  classical
  ext n
  simp only [positiveHits,Finset.mem_filter,Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨⟨hn1,hnY⟩,hres⟩
    obtain ⟨j,rfl⟩ := exists_positive_coordinate M b n hM hb1 hbM hn1 hres
    exact ⟨j,(lt_hitLength_iff Y M b j hM hbM).mpr hnY,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    refine ⟨⟨by omega,(lt_hitLength_iff Y M b j hM hbM).mp hj⟩,?_⟩
    change (b+M*j) % M = b % M
    simp

theorem positiveHits_card (Y M b : ℕ) (hM : 0 < M) (hb1 : 1 ≤ b) (hbM : b ≤ M) :
    (positiveHits Y M b).card = hitLength Y M b := by
  rw [positiveHits_eq_image Y M b hM hb1 hbM,Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel hij)

theorem hitLength_error (Y M b : ℕ) (hM : 0 < M) (hb1 : 1 ≤ b) (hbM : b ≤ M) :
    |(hitLength Y M b : ℝ)-(Y : ℝ)/M| ≤ 1 := by
  have hsub : b ≤ Y+M := by omega
  have hdivision := Nat.mod_add_div (Y+M-b) M
  have hmod := Nat.mod_lt (Y+M-b) hM
  have heq : (((Y+M-b) % M : ℕ) : ℝ)+(M : ℝ)*hitLength Y M b = (Y : ℝ)+M-b := by
    simpa only [hitLength,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hsub] using
      congrArg (fun n : ℕ => (n : ℝ)) hdivision
  have hmR : (0 : ℝ) < M := by exact_mod_cast hM
  have hrR : (((Y+M-b) % M : ℕ) : ℝ) < M := by exact_mod_cast hmod
  have hbR : (b : ℝ) ≤ M := by exact_mod_cast hbM
  have hbR1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hremR : (0 : ℝ) ≤ ((Y+M-b) % M : ℕ) := Nat.cast_nonneg _
  have hlo : (Y : ℝ)/M ≤ (hitLength Y M b : ℝ)+1 := by
    apply (div_le_iff₀ hmR).mpr
    nlinarith
  have hhi : (hitLength Y M b : ℝ)-1 ≤ (Y : ℝ)/M := by
    apply (le_div_iff₀ hmR).mpr
    nlinarith
  rw [abs_le]
  constructor <;> linarith

end ErdosInverseHits

end

end Erdos970

end OAI

end
