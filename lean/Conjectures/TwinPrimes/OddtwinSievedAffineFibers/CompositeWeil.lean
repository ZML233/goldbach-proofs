import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure04

section
/- Polynomial representatives and exact lowering of the common factor.
   We use the residue character and modular inverse of Changlong Du's Closure04. -/

namespace FruitG1Affine.CompositeWeil

open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure

noncomputable section

variable {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
lemma eq_of_dvd_diff {M : F[X]} (hM : M.Monic) {u v : V F M.natDegree}
    (h : M ∣ u.val - v.val) : u = v := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hne
  have hle := Polynomial.degree_le_of_dvd h hne
  rw [degree_eq_natDegree hM.ne_zero] at hle
  exact (not_lt_of_ge hle) ((degree_sub_le _ _).trans_lt
    (max_lt (Polynomial.mem_degreeLT.mp u.2) (Polynomial.mem_degreeLT.mp v.2)))

omit [Fintype F] in
private lemma digit_mem {A B : F[X]} (hA : A.Monic) (hB : B.Monic)
    (u : V F A.natDegree) (v : V F B.natDegree) :
    u.val + A * v.val ∈ V F (A*B).natDegree := by
  rw [hA.natDegree_mul hB]
  apply Polynomial.mem_degreeLT.mpr
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact (Polynomial.mem_degreeLT.mp u.2).trans_le
      (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
  · by_cases hz : v.val = 0
    · simp [hz]
    have hv := Polynomial.mem_degreeLT.mp v.2
    rw [degree_eq_natDegree hz, Nat.cast_lt] at hv
    rw [degree_eq_natDegree (mul_ne_zero hA.ne_zero hz),
      natDegree_mul hA.ne_zero hz, Nat.cast_lt]
    omega

/-- Split a complete sum into lower digits modulo A and upper digits modulo B. -/
theorem sum_digits {A B : F[X]} (hA : A.Monic) (hB : B.Monic) (f : F[X] → ℂ) :
    (∑ x : V F (A*B).natDegree, f x.val) =
      ∑ u : V F A.natDegree, ∑ v : V F B.natDegree, f (u.val + A * v.val) := by
  let lift : V F A.natDegree × V F B.natDegree → V F (A*B).natDegree :=
    fun p => ⟨p.1.val + A * p.2.val, digit_mem hA hB p.1 p.2⟩
  have hi : Function.Injective lift := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ he
    have h : u.val + A * v.val = u'.val + A * v'.val := congrArg Subtype.val he
    have hu : u = u' := eq_of_dvd_diff hA ⟨v'.val - v.val, by linear_combination h⟩
    subst u'
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ hA.ne_zero (add_left_cancel h)))
  have hb : Function.Bijective lift := by
    refine (Fintype.bijective_iff_injective_and_card lift).mpr ⟨hi, ?_⟩
    rw [Fintype.card_prod, card_V, card_V, card_V, hA.natDegree_mul hB, pow_add]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.ofBijective lift hb) _ _ (fun _ => rfl)).symm

omit [Fintype F] in
lemma cancel_char (ψ : AddChar F ℂ) {D M : F[X]} (hD : D.Monic) (hM : M.Monic)
    (x : F[X]) : residueChar F ψ (D*M) (D*x) = residueChar F ψ M x := by
  unfold residueChar
  rw [residueCoeff_eq_laurent_atInfinity F (hD.mul hM),
    residueCoeff_eq_laurent_atInfinity F hM, map_mul, map_mul,
    mul_div_mul_left _ _ (atInfinity_ne_zero' hD.ne_zero)]

omit [Fintype F] in
lemma coprime_digit {A B : F[X]} (hs : ∀ x : F[X], IsCoprime x A → IsCoprime x B)
    (u v : F[X]) : IsCoprime (u + A*v) (A*B) ↔ IsCoprime u A := by
  constructor
  · intro h
    obtain ⟨s,t,hst⟩ := h.of_mul_right_left
    exact ⟨s, t+s*v, by linear_combination hst⟩
  · rintro ⟨s,t,hst⟩
    have h' : IsCoprime (u + A*v) A := ⟨s, t-s*v, by linear_combination hst⟩
    exact h'.mul_right (hs _ h')

/-- Remove D when every prime divisor of D still divides M. -/
theorem cancel_common (ψ : AddChar F ℂ) {D M : F[X]} (hD : D.Monic) (hM : M.Monic)
    (hs : ∀ x : F[X], IsCoprime x M → IsCoprime x D) (a b : F[X]) :
    polyKloostermanSum ψ (D * M) (D * a) (D * b) =
      (Fintype.card F : ℂ) ^ D.natDegree * polyKloostermanSum ψ M a b := by
  rw [mul_comm D M]
  unfold polyKloostermanSum
  rw [sum_filter, sum_filter]
  rw [sum_digits hM hD (fun x => if IsCoprime x (M*D) then
      residueChar F ψ (M*D) (D*a*x + D*b*polyModInv (M*D) x) else 0), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have he (v : V F D.natDegree) :
      (if IsCoprime (u.val + M*v.val) (M*D) then
          residueChar F ψ (M*D) (D*a*(u.val + M*v.val) +
            D*b*polyModInv (M*D) (u.val + M*v.val)) else 0) =
      (if IsCoprime u.val M then residueChar F ψ M
        (a*u.val + b*polyModInv M u.val) else 0) := by
    by_cases hu : IsCoprime u.val M
    · have hx := (coprime_digit hs u.val v.val).mpr hu
      rw [ite_eq_left hx, ite_eq_left hu]
      let i := polyModInv (M*D) (u.val + M*v.val)
      have hi : M ∣ i - polyModInv M u.val := by
        apply dvd_sub_polyModInv_of_mul_sub_one hu
        have hx' : M ∣ (u.val + M*v.val)*i - 1 :=
          (dvd_mul_right M D).trans (dvd_mul_polyModInv_sub_one hx)
        rw [show u.val*i - 1 = ((u.val + M*v.val)*i - 1) - M*(v.val*i) by ring]
        exact dvd_sub hx' (dvd_mul_right _ _)
      have hch := cancel_char ψ hD hM (a*u.val + b*polyModInv M u.val)
      rw [mul_comm D M] at hch
      refine Eq.trans (residueChar_eq_of_dvd_sub ψ (hM.mul hD) ?_) hch
      obtain ⟨w, hw⟩ := hi
      exact ⟨a*v.val + b*w, by dsimp only [i] at hw; linear_combination D*b*hw⟩
    · rw [ite_eq_right (mt (coprime_digit hs u.val v.val).mp hu), ite_eq_right hu]
  rw [sum_congr rfl (fun v _ => he v), sum_const, card_univ, card_V, nsmul_eq_mul, Nat.cast_pow]

/-- Retaining a positive power of P gives the exact common-power reduction. -/
theorem cancel_prime_pow (ψ : AddChar F ℂ) {P : F[X]} (hP : P.Monic)
    (j k : ℕ) (hk : 0 < k) (a b : F[X]) :
    polyKloostermanSum ψ (P ^ (j+k)) (P^j * a) (P^j * b) =
      (Fintype.card F : ℂ) ^ (P^j).natDegree * polyKloostermanSum ψ (P^k) a b := by
  rw [pow_add]
  apply cancel_common ψ (hP.pow j) (hP.pow k)
  intro x hx
  exact ((IsCoprime.pow_right_iff hk).mp hx).pow_right


end
end FruitG1Affine.CompositeWeil
end

section
/- A complete square by differencing in the additive box. The orthogonality
   formula is OddTwin.Char3ReflectionEngine.sum_V_residueChar_eq_ite. -/

namespace FruitG1Affine.CompositeWeil

open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure

noncomputable section

variable {F : Type} [Field F] [Fintype F]

open OddTwin.Char3ReflectionEngine

variable {ψ : AddChar F ℂ} {A D : F[X]}

set_option maxHeartbeats 1200000 in
lemma norm_quadratic (hψ : ψ ≠ 1) (hD : D.Monic) (c E : F[X])
    (he : IsCoprime (2 * E) D) :
    ‖∑ u : V F D.natDegree, residueChar F ψ D (c * u.val + E * u.val^2)‖ =
      Real.sqrt ((Fintype.card F : ℝ)^D.natDegree) := by
  let f := fun x : V F D.natDegree => residueChar F ψ D (c * x.val + E * x.val^2)
  have hcorr (z : V F D.natDegree) :
      (∑ y : V F D.natDegree, f (y+z) * conj (f y)) =
        if z = 0 then (Fintype.card F : ℂ)^D.natDegree else 0 := by
    have hterm (y : V F D.natDegree) : f (y+z) * conj (f y) =
        f z * residueChar F ψ D (y.val * (2*E*z.val)) := by
      unfold f
      rw [conj_residueChar, ← residueChar_add, ← residueChar_add]
      congr 1
      rw [Submodule.coe_add]
      ring
    rw [sum_congr rfl (fun y _ => hterm y), ← mul_sum,
      sum_V_residueChar_eq_ite ψ hψ ⟨hD, rfl⟩]
    by_cases hz : z = 0
    · subst z
      simp [f, residueChar_zero]
    · have hnd : ¬ D ∣ 2*E*z.val := by
        intro hd
        exact hz (eq_of_dvd_diff hD (by simpa using he.symm.dvd_of_dvd_mul_left hd))
      rw [ite_eq_right hnd, ite_eq_right hz, mul_zero]
  have hs : (∑ x, f x) * conj (∑ y, f y) = (Fintype.card F : ℂ)^D.natDegree := by
    calc
      _ = ∑ y, ∑ z, f (y+z) * conj (f y) := by
        rw [map_sum, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_mul]
        exact (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ => rfl).symm
      _ = _ := by
        rw [sum_comm]
        simp_rw [hcorr]
        simp
  rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, Complex.ofReal_inj] at hs
  change ‖∑ x, f x‖ = _
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

def innerSum (ψ : AddChar F ℂ) (A D L E : F[X]) : ℂ :=
  ∑ v : V F (A*D).natDegree, residueChar F ψ (A*D) (L*v.val + A*E*v.val^2)

/-- The upper digits impose A ∣ L. The lower digits only see a quadratic modulo D. -/
lemma inner_split (hψ : ψ ≠ 1) (hA : A.Monic) (hD : D.Monic) (L E : F[X]) :
    innerSum ψ A D L E =
      (if A ∣ L then (Fintype.card F : ℂ)^A.natDegree else 0) *
      ∑ y : V F D.natDegree, residueChar F ψ (A*D) (L*y.val + A*E*y.val^2) := by
  unfold innerSum
  rw [mul_comm A D, sum_digits hD hA
    (fun v => residueChar F ψ (D*A) (L*v + A*E*v^2)), mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_V_residueChar_eq_ite ψ hψ (show A ∈ M F A.natDegree from ⟨hA, rfl⟩) L,
    sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [← cancel_char ψ hD hA (z.val * L), ← residueChar_add]
  apply OddTwin.Char3Prop26Closure.residueChar_eq_of_dvd_sub ψ (hD.mul hA)
  exact ⟨E*z.val*(2*y.val + D*z.val), by ring⟩

lemma inner_zero (hψ : ψ ≠ 1) (hA : A.Monic) (hD : D.Monic) {L : F[X]}
    (hL : ¬ A ∣ L) (E : F[X]) : innerSum ψ A D L E = 0 := by
  rw [inner_split hψ hA hD, ite_eq_right hL, zero_mul]

lemma norm_inner (hψ : ψ ≠ 1) (hA : A.Monic) (hD : D.Monic) {L E : F[X]}
    (hL : A ∣ L) (he : IsCoprime (2*E) D) :
    ‖innerSum ψ A D L E‖ = Real.sqrt ((Fintype.card F : ℝ)^(A*(A*D)).natDegree) := by
  rw [inner_split hψ hA hD, ite_eq_left hL]
  obtain ⟨c, rfl⟩ := hL
  have hh (y : V F D.natDegree) :
      residueChar F ψ (A*D) (A*c*y.val + A*E*y.val^2) =
      residueChar F ψ D (c*y.val + E*y.val^2) := by
    rw [mul_assoc A c, mul_assoc A E, ← mul_add, cancel_char ψ hA hD]
  rw [sum_congr rfl (fun y _ => hh y), norm_mul, norm_pow, Complex.norm_natCast,
    norm_quadratic hψ hD c E he, hA.natDegree_mul (hA.mul hD), hA.natDegree_mul hD,
    ← add_assoc, ← two_mul, pow_add, mul_comm 2, pow_mul, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

end
end FruitG1Affine.CompositeWeil
end

section
/- For M = A * (A * D), D dividing A, the cubic remainder vanishes modulo M.
   The cases D = 1 and D = P cover even and odd exponents together. -/

namespace FruitG1Affine.CompositeWeil

open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure

noncomputable section

variable {F : Type} [Field F] [Fintype F]

open OddTwin.Char3ReflectionEngine (residueChar_add)

variable {ψ : AddChar F ℂ} {P A D a b x : F[X]}

omit [Fintype F] in
private lemma inverse_expansion {z : F[X]} (hd : D ∣ A) (hx : IsCoprime x (A*(A*D)))
    (hz : IsCoprime (x+A*z) (A*(A*D))) :
    let i := polyModInv (A*(A*D)) x
    A*(A*D) ∣ (i - A*z*i^2 + (A*z)^2*i^3) - polyModInv (A*(A*D)) (x+A*z) := by
  intro i
  apply dvd_sub_polyModInv_of_mul_sub_one hz
  have hi : A*(A*D) ∣ x*i - 1 := dvd_mul_polyModInv_sub_one hx
  have hc : A*(A*D) ∣ (A*z*i)^3 := by
    obtain ⟨d, h⟩ := hd
    refine ⟨d*z^3*i^3, ?_⟩
    conv_rhs => rw [show A * (A*D) * (d*z^3*i^3) = A^2 * (D*d) * z^3*i^3 by ring, ← h]
    ring
  rw [show (x + A*z)*(i - A*z*i^2 + (A*z)^2*i^3) - 1 =
    (x*i-1)*(1 - A*z*i + (A*z*i)^2) + (A*z*i)^3 by ring]
  exact dvd_add (dvd_mul_of_dvd_left hi _) hc

omit [Fintype F] in
set_option maxHeartbeats 1200000 in
private lemma phase_split (ψ : AddChar F ℂ) (hd : D ∣ A)
    (hA : A.Monic) (hD : D.Monic) (hx : IsCoprime x (A*(A*D)))
    (a b z : F[X]) (hz : IsCoprime (x+A*z) (A*(A*D))) :
    let M := A*(A*D)
    let i := polyModInv M x
    residueChar F ψ M (a*(x+A*z) + b*polyModInv M (x+A*z)) =
      residueChar F ψ M (a*x + b*i) *
      residueChar F ψ (A*D) ((a-b*i^2)*z + A*(b*i^3)*z^2) := by
  intro M i
  rw [← cancel_char ψ hA (hA.mul hD), ← residueChar_add]
  symm
  apply residueChar_eq_of_dvd_sub ψ (hA.mul (hA.mul hD))
  have hinv : M ∣ (i - A*z*i^2 + (A*z)^2*i^3) - polyModInv M (x+A*z) :=
    inverse_expansion hd hx hz
  convert dvd_mul_of_dvd_right hinv b using 1
  ring

def row (ψ : AddChar F ℂ) (A D a b x : F[X]) : ℂ :=
  let M := A*(A*D)
  let i := polyModInv M x
  residueChar F ψ M (a*x + b*i) * innerSum ψ A D (a-b*i^2) (b*i^3)

lemma split_rows (ψ : AddChar F ℂ) (hd : D ∣ A) (hA : A.Monic) (hD : D.Monic)
    (a b : F[X]) :
    polyKloostermanSum ψ (A*(A*D)) a b =
      ∑ x ∈ (univ : Finset (V F A.natDegree)).filter (fun x => IsCoprime x.val A),
        row ψ A D a b x.val := by
  have hs (x : F[X]) (hx : IsCoprime x A) : IsCoprime x (A*D) :=
    hx.mul_right (hx.of_isCoprime_of_dvd_right hd)
  unfold polyKloostermanSum
  rw [sum_filter, sum_filter, sum_digits hA (hA.mul hD)
    (fun x => if IsCoprime x (A*(A*D)) then
      residueChar F ψ (A*(A*D)) (a*x + b*polyModInv (A*(A*D)) x) else 0)]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : IsCoprime x.val A
  · rw [ite_eq_left hx]
    dsimp only [row, innerSum]
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have hz := (coprime_digit hs x.val z.val).mpr hx
    rw [ite_eq_left hz]
    exact phase_split ψ hd hA hD (hx.mul_right (hs _ hx)) a b z.val hz
  · rw [ite_eq_right hx]
    exact sum_eq_zero fun z _ => ite_eq_right (mt (coprime_digit hs x.val z.val).mp hx)

omit [Fintype F] in
private lemma stationarity {i : F[X]} (hi : A ∣ x*i-1) (hL : A ∣ a-b*i^2) :
    A ∣ a*x^2-b := by
  rw [show a*x^2-b = (a-b*i^2)*x^2 + b*(x*i+1)*(x*i-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hL _) (dvd_mul_of_dvd_right hi _)

omit [Fintype F] in
private lemma primitive_root (hP : Irreducible P) (hp : ¬ (P ∣ a ∧ P ∣ b))
    (hx : IsCoprime x P) (hr : P ∣ a*x^2-b) :
    IsCoprime P a ∧ IsCoprime P b := by
  have ha : ¬ P ∣ a := by
    intro h
    apply hp
    refine ⟨h, ?_⟩
    obtain ⟨u, hu⟩ := h
    obtain ⟨v, hv⟩ := hr
    exact ⟨u*x^2-v, by linear_combination x^2*hu - hv⟩
  refine ⟨hP.coprime_iff_not_dvd.mpr ha, hP.coprime_iff_not_dvd.mpr ?_⟩
  intro hb
  have h : P ∣ a*x^2 := by simpa using dvd_add hr hb
  exact ha ((hx.symm.pow_right : IsCoprime P (x^2)).dvd_of_dvd_mul_right h)

private lemma two_unit (ho : Odd (Fintype.card F)) (A : F[X]) :
    IsCoprime A 2 := by
  have h2 : (2 : F) ≠ 0 := by
    apply Ring.two_ne_zero
    intro he
    have hd := (FiniteField.even_card_iff_char_two (F := F)).mp he
    have ho' := Nat.odd_iff.mp ho
    omega
  have hu : IsUnit (2 : F[X]) := by
    simpa only [map_ofNat] using (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr h2))
  obtain ⟨v,hv⟩ := hu
  exact ⟨0, ↑(v⁻¹), by rw [zero_mul, zero_add, ← hv, Units.inv_mul]⟩

omit [Fintype F] in
private lemma pair_of_roots {k : ℕ} (hP : Irreducible P)
    (h2 : IsCoprime P 2) {x y : F[X]} (hy : IsCoprime y P)
    (ha : IsCoprime P a) (hx' : P^k ∣ a*x^2-b) (hy' : P^k ∣ a*y^2-b) :
    P^k ∣ x-y ∨ P^k ∣ x+y := by
  have hd : P^k ∣ a*((x-y)*(x+y)) := by
    convert dvd_sub hx' hy' using 1
    ring
  have hd' := (ha.pow_left : IsCoprime (P^k) a).dvd_of_dvd_mul_left hd
  by_cases hn : P ∣ x-y
  · have hn' : ¬ P ∣ x+y := by
      intro h
      have hh : P ∣ 2*y := by
        convert dvd_sub h hn using 1
        ring
      exact hP.not_isUnit ((h2.mul_right hy.symm).isUnit_of_dvd' (dvd_refl P) hh)
    exact Or.inl ((hP.coprime_iff_not_dvd.mpr hn').pow_left.dvd_of_dvd_mul_right hd')
  · exact Or.inr ((hP.coprime_iff_not_dvd.mpr hn).pow_left.dvd_of_dvd_mul_left hd')

private lemma root_count (ho : Odd (Fintype.card F)) (hP : Irreducible P) (hPm : P.Monic)
    {k : ℕ} (hk : 0 < k) (hp : ¬ (P ∣ a ∧ P ∣ b))
    (S : Finset (V F (P^k).natDegree))
    (hc : ∀ x ∈ S, IsCoprime x.val (P^k)) (hr : ∀ x ∈ S, P^k ∣ a*x.val^2-b) :
    S.card ≤ 2 := by
  by_cases h : S.Nonempty
  · obtain ⟨y, hy⟩ := h
    have hyP := (IsCoprime.pow_right_iff hk).mp (hc y hy)
    have ha := (primitive_root hP hp hyP ((dvd_pow_self P hk.ne').trans (hr y hy))).1
    have hs : S ⊆ {y, -y} := by
      intro x hx
      rw [mem_insert, mem_singleton]
      rcases pair_of_roots hP (two_unit ho P) hyP ha (hr x hx) (hr y hy) with hxy | hxy
      · exact Or.inl (eq_of_dvd_diff (hPm.pow k) hxy)
      · exact Or.inr (eq_of_dvd_diff (hPm.pow k) (by simpa using hxy))
    exact (card_le_card hs).trans (card_insert_le y {-y})
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    omega

set_option maxHeartbeats 1600000 in
lemma primitive_bound (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (hP : Irreducible P) (hPm : P.Monic) {k : ℕ} (hk : 0 < k)
    (hD : D.Monic) (hd : D ∣ P^k) (hp : ¬ (P ∣ a ∧ P ∣ b)) :
    ‖polyKloostermanSum ψ (P^k*(P^k*D)) a b‖ ≤
      2 * Real.sqrt ((Fintype.card F : ℝ)^(P^k*(P^k*D)).natDegree) := by
  let A := P^k
  have hA : A.Monic := hPm.pow k
  let M := A*(A*D)
  let i (x : F[X]) := polyModInv M x
  let S := (univ : Finset (V F A.natDegree)).filter fun x => IsCoprime x.val A
  let T := S.filter fun x => A ∣ a-b*(i x.val)^2
  have hc (x : V F A.natDegree) (hx : x ∈ T) : IsCoprime x.val A :=
    (mem_filter.mp (mem_filter.mp hx).1).2
  have hi (x : V F A.natDegree) (hx : x ∈ T) : A ∣ x.val*i x.val - 1 := by
    have hu := hc x hx
    have hM : IsCoprime x.val M :=
      hu.mul_right (hu.mul_right (hu.of_isCoprime_of_dvd_right hd))
    exact (dvd_mul_right A (A*D)).trans (dvd_mul_polyModInv_sub_one hM)
  have hr (x : V F A.natDegree) (hx : x ∈ T) : A ∣ a*x.val^2-b :=
    stationarity (hi x hx) (mem_filter.mp hx).2
  have hcard : T.card ≤ 2 := root_count ho hP hPm hk hp T hc hr
  have hrow (x : V F A.natDegree) (hx : x ∈ T) :
      ‖row ψ A D a b x.val‖ = Real.sqrt ((Fintype.card F : ℝ)^M.natDegree) := by
    have hxP := (IsCoprime.pow_right_iff hk).mp (hc x hx)
    have hb := (primitive_root hP hp hxP ((dvd_pow_self P hk.ne').trans (hr x hx))).2
    have hiA : IsCoprime (i x.val) A := by
      obtain ⟨w, hw⟩ := hi x hx
      exact ⟨x.val, -w, by linear_combination hw⟩
    have he : IsCoprime (2*(b*(i x.val)^3)) D :=
      ((two_unit ho A).mul_right (hb.pow_left.mul_right hiA.symm.pow_right)).symm.of_isCoprime_of_dvd_right hd
    change ‖residueChar F ψ M (a*x.val + b*i x.val) *
      innerSum ψ A D (a-b*(i x.val)^2) (b*(i x.val)^3)‖ = _
    rw [norm_mul, norm_inner hψ hA hD (mem_filter.mp hx).2 he]
    unfold residueChar
    rw [norm_addChar_eq_one, one_mul]
  rw [split_rows ψ hd hA hD]
  have hsum : (∑ x ∈ S, row ψ A D a b x.val) = ∑ x ∈ T, row ψ A D a b x.val := by
    symm
    refine sum_subset (filter_subset _ _) fun x hx hn => ?_
    have hL : ¬ A ∣ a-b*(i x.val)^2 := fun h => hn (mem_filter.mpr ⟨hx, h⟩)
    dsimp only [row]
    rw [inner_zero hψ hA hD hL, mul_zero]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.sqrt_nonneg _)

end
end FruitG1Affine.CompositeWeil
end

section
/- The coprime splitting uses OddTwin.Char3Prop26Closure in the Goldbach library.
   In the induction it suffices that the two local common divisors have coprime
   product dividing the global common divisor. -/

namespace FruitG1Affine.CompositeWeil

open scoped Classical Polynomial ComplexConjugate
open Polynomial Finset OddTwin OddTwin.Char3Prop26Closure

noncomputable section

variable {F : Type} [Field F] [Fintype F]

variable {ψ : AddChar F ℂ} {P A B u v a b : F[X]}

private def sizeRoot (M : F[X]) : ℝ := Real.sqrt ((Fintype.card F : ℝ)^M.natDegree)

private def common (M a b : F[X]) := EuclideanDomain.gcd M (EuclideanDomain.gcd a b)

private lemma root_ge (M : F[X]) : 1 ≤ sizeRoot M :=
  Real.one_le_sqrt.mpr (one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := F)))

private lemma root_pos (M : F[X]) : 0 < sizeRoot M := zero_lt_one.trans_le (root_ge M)

private lemma root_mul (hA : A ≠ 0) (hB : B ≠ 0) :
    sizeRoot (A*B) = sizeRoot A * sizeRoot B := by
  unfold sizeRoot
  rw [natDegree_mul hA hB, pow_add, Real.sqrt_mul (by positivity)]

private lemma root_dvd (h : A ∣ B) (hB : B ≠ 0) : sizeRoot A ≤ sizeRoot B :=
  Real.sqrt_le_sqrt (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := F))
    (natDegree_le_of_dvd h hB))

omit [Fintype F] in
private lemma common_ne (hA : A ≠ 0) (a b : F[X]) : common A a b ≠ 0 :=
  fun hz => hA (zero_dvd_iff.mp (hz ▸ (EuclideanDomain.gcd_dvd_left A (EuclideanDomain.gcd a b))))

omit [Fintype F] in
private lemma common_dvd (A a b : F[X]) :
    common A a b ∣ A ∧ common A a b ∣ a ∧ common A a b ∣ b :=
  ⟨EuclideanDomain.gcd_dvd_left _ _,
    (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_left a b),
    (EuclideanDomain.gcd_dvd_right _ _).trans (EuclideanDomain.gcd_dvd_right a b)⟩

omit [Fintype F] in
private lemma divides_common {d : F[X]} (hA : d ∣ A) (ha : d ∣ a) (hb : d ∣ b) :
    d ∣ common A a b := EuclideanDomain.dvd_gcd hA (EuclideanDomain.dvd_gcd ha hb)

private lemma lower_common (hP : P.Monic) (hA : A.Monic) (a b : F[X]) :
    sizeRoot P * sizeRoot (common A a b) ≤ sizeRoot (common (P*A) (P*a) (P*b)) := by
  rw [← root_mul hP.ne_zero (common_ne hA.ne_zero a b)]
  obtain ⟨hd, ha, hb⟩ := common_dvd A a b
  exact root_dvd (divides_common (mul_dvd_mul_left P hd) (mul_dvd_mul_left P ha)
    (mul_dvd_mul_left P hb)) (common_ne (hP.mul hA).ne_zero _ _)

private lemma lower_step (ψ : AddChar F ℂ) (hP : P.Monic) (hA : A.Monic)
    (hp : ∀ x, IsCoprime x A → IsCoprime x P)
    (h : ‖polyKloostermanSum ψ A a b‖ ≤ 2 * sizeRoot A * sizeRoot (common A a b)) :
    ‖polyKloostermanSum ψ (P*A) (P*a) (P*b)‖ ≤
      2 * sizeRoot (P*A) * sizeRoot (common (P*A) (P*a) (P*b)) := by
  rw [cancel_common ψ hP hA hp, norm_mul, norm_pow, Complex.norm_natCast,
    root_mul hP.ne_zero hA.ne_zero]
  have hs : (Fintype.card F : ℝ)^P.natDegree = sizeRoot P * sizeRoot P :=
    (Real.mul_self_sqrt (by positivity)).symm
  calc
    _ ≤ (Fintype.card F : ℝ)^P.natDegree * (2 * sizeRoot A * sizeRoot (common A a b)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * (sizeRoot P * sizeRoot A) * (sizeRoot P * sizeRoot (common A a b)) := by
      rw [hs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (lower_common hP hA a b)
      (mul_nonneg (by norm_num) (mul_nonneg (root_pos _).le (root_pos _).le))

private lemma local_bound (ho : Odd (Fintype.card F)) (hψ : ψ ≠ 1)
    (hP : P.Monic) (hi : Irreducible P) (j : ℕ) (a b : F[X]) :
    ‖polyKloostermanSum ψ (P^(j+1)) a b‖ ≤
      2 * sizeRoot (P^(j+1)) * sizeRoot (common (P^(j+1)) a b) := by
  induction j generalizing a b with
  | zero =>
    rw [zero_add, pow_one]
    exact norm_polyKloostermanSum_irreducible_le hP hi hψ a b
  | succ j ih =>
    by_cases hp : P ∣ a ∧ P ∣ b
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hp
      rw [pow_succ']
      exact lower_step ψ hP (hP.pow (j+1)) (fun _ hx =>
        (IsCoprime.pow_right_iff (Nat.succ_pos j)).mp hx) (ih a b)
    · have hprim : ‖polyKloostermanSum ψ (P^(j+1+1)) a b‖ ≤
          2 * sizeRoot (P^(j+1+1)) := by
        let k := (j+2)/2
        let d := (j+2) - (k+k)
        have hk : 0 < k := by unfold k; omega
        have hd : d ≤ k := by dsimp only [d, k]; omega
        have heq : P^(j+1+1) = P^k * (P^k * P^d) := by
          rw [← pow_add, ← pow_add, show j+1+1 = k+(k+d) by dsimp only [d, k]; omega]
        rw [heq]
        exact primitive_bound ho hψ hi hP hk (hP.pow d) (pow_dvd_pow P hd) hp
      exact hprim.trans (le_mul_of_one_le_right
        (mul_nonneg (by norm_num) (root_pos _).le) (root_ge _))

omit [Fintype F] in
private lemma local_divisibility (hu : IsCoprime A u) (a b : F[X]) :
    common A (u*a) (u*b) ∣ A ∧ common A (u*a) (u*b) ∣ a ∧ common A (u*a) (u*b) ∣ b := by
  obtain ⟨h, h₁, h₂⟩ := common_dvd A (u*a) (u*b)
  have hc := hu.of_isCoprime_of_dvd_left h
  exact ⟨h, hc.dvd_of_dvd_mul_left h₁, hc.dvd_of_dvd_mul_left h₂⟩

private lemma crt_common (hA : A.Monic) (hB : B.Monic)
    (hbez : u*B + v*A = 1) (a b : F[X]) :
    sizeRoot (common A (u*a) (u*b)) * sizeRoot (common B (v*a) (v*b)) ≤
      sizeRoot (common (A*B) a b) := by
  have hu : IsCoprime A u := ⟨v, B, by linear_combination hbez⟩
  have hv : IsCoprime B v := ⟨u, A, by linear_combination hbez⟩
  have hab : IsCoprime A B := ⟨v, u, by linear_combination hbez⟩
  obtain ⟨h₁, ha, hb⟩ := local_divisibility hu a b
  obtain ⟨h₂, ha', hb'⟩ := local_divisibility hv a b
  have hc := (hab.of_isCoprime_of_dvd_left h₁).of_isCoprime_of_dvd_right h₂
  rw [← root_mul (common_ne hA.ne_zero _ _) (common_ne hB.ne_zero _ _)]
  exact root_dvd (divides_common (mul_dvd_mul h₁ h₂) (hc.mul_dvd ha ha') (hc.mul_dvd hb hb'))
    (common_ne (hA.mul hB).ne_zero _ _)

private lemma combine_crt {k : ℕ} (hA : A.Monic) (hB : B.Monic) (hbez : u*B + v*A = 1)
    (h₁ : ‖polyKloostermanSum ψ A (u*a) (u*b)‖ ≤
      2 * sizeRoot A * sizeRoot (common A (u*a) (u*b)))
    (h₂ : ‖polyKloostermanSum ψ B (v*a) (v*b)‖ ≤
      2^k * sizeRoot B * sizeRoot (common B (v*a) (v*b))) :
    ‖polyKloostermanSum ψ (A*B) a b‖ ≤
      2^(k+1) * sizeRoot (A*B) * sizeRoot (common (A*B) a b) := by
  rw [polyKloostermanSum_mul_of_coprime ψ hA hB hbez, norm_mul]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)).trans ?_
  calc
    _ = 2^(k+1) * sizeRoot (A*B) *
        (sizeRoot (common A (u*a) (u*b)) * sizeRoot (common B (v*a) (v*b))) := by
      rw [pow_succ, root_mul hA.ne_zero hB.ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (crt_common hA hB hbez a b)
      (mul_nonneg (by positivity) (root_pos _).le)

omit [Fintype F] in
private lemma card_split (hP : P.Monic) (hi : Irreducible P) (hB : B.Monic)
    (hn : ¬ P ∣ B) (j : ℕ) :
    (AsymmetricRough.factorSet (P^(j+1) * B)).card = (AsymmetricRough.factorSet B).card + 1 := by
  have he : AsymmetricRough.factorSet (P^(j+1)*B) = insert P (AsymmetricRough.factorSet B) := by
    ext p
    rw [AsymmetricRough.mem_factorSet ((hP.pow _).mul hB).ne_zero, mem_insert,
      AsymmetricRough.mem_factorSet hB.ne_zero]
    constructor
    · rintro ⟨hpi, hpm, hd⟩
      rcases hpi.prime.dvd_or_dvd hd with h | h
      · exact Or.inl (eq_of_monic_of_associated hpm hP
          (hpi.associated_of_dvd hi (hpi.prime.dvd_of_dvd_pow h)))
      · exact Or.inr ⟨hpi, hpm, h⟩
    · rintro (rfl | ⟨hpi, hpm, hd⟩)
      · exact ⟨hi, hP, dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) _⟩
      · exact ⟨hpi, hpm, dvd_mul_of_dvd_right hd _⟩
  rw [he, card_insert_of_notMem]
  exact fun h => hn ((AsymmetricRough.mem_factorSet hB.ne_zero).mp h).2.2

/-- The Weil bound for every monic modulus over an odd finite field. -/
theorem bound {F : Type} [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {M : F[X]} (hMm : M.Monic) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a b : F[X]) :
    ‖polyKloostermanSum ψ M a b‖ ≤
      (2 : ℝ) ^ (AsymmetricRough.factorSet M).card *
        Real.sqrt ((Fintype.card F : ℝ) ^ M.natDegree) *
        Real.sqrt ((Fintype.card F : ℝ) ^
          (EuclideanDomain.gcd M (EuclideanDomain.gcd a b)).natDegree) := by
  suffices hall : ∀ k : ℕ, ∀ M : F[X], M.Monic → (AsymmetricRough.factorSet M).card = k →
      ∀ a b : F[X], ‖polyKloostermanSum ψ M a b‖ ≤
        2^k * sizeRoot M * sizeRoot (common M a b) from hall _ M hMm rfl a b
  intro k
  induction k with
  | zero =>
    intro N hN hn a b
    have h1 : N = 1 := by
      have hs := card_eq_zero.mp hn
      have h := eq_prod_prime_pow_of_subset (S := ∅) (fun _ hx => (notMem_empty _ hx).elim)
        hN (by rw [hs])
      simpa using h.symm
    subst N
    rw [polyKloostermanSum_one, norm_one, pow_zero, one_mul]
    exact one_le_mul_of_one_le_of_one_le (root_ge _) (root_ge _)
  | succ k ih =>
    intro N hN hn a b
    obtain ⟨P,hp⟩ := card_pos.mp (show 0 < (AsymmetricRough.factorSet N).card by omega)
    obtain ⟨hi, hP, hd⟩ := (AsymmetricRough.mem_factorSet hN.ne_zero).mp hp
    obtain ⟨j, B, hnd, rfl⟩ := WfDvdMonoid.max_power_factor hN.ne_zero hi
    cases j with
    | zero => exact (hnd (by simpa using hd)).elim
    | succ j =>
      have hB := (hP.pow (j+1)).of_mul_monic_left hN
      rw [card_split hP hi hB hnd j] at hn
      have hcop : IsCoprime B (P^(j+1)) := (hi.coprime_iff_not_dvd.mpr hnd).symm.pow_right
      obtain ⟨u,v,hbez⟩ := hcop
      exact combine_crt (hP.pow (j+1)) hB hbez (local_bound ho hψ hP hi j (u*a) (u*b))
        (ih B hB (Nat.succ.inj hn) (v*a) (v*b))

end
end FruitG1Affine.CompositeWeil
end
