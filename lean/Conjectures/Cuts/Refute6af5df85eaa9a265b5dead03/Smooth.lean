import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Valuation
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Descent
import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Basis

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

open OAI.NumberTheory.Transcendence.FieldDerivation

/-- Numerators of the two derivatives of P/Q. -/
private def crit (P Q : B C) (i : Fin 2) : B C :=
  Q * MvPolynomial.pderiv i P - P * MvPolynomial.pderiv i Q

private theorem two_var_chain {M k : Type} [Field M] [Field k] [Algebra k M]
    (e : B C →+* M) (D : Derivation k M M)
    (hc : ∀ a : C, D (e (MvPolynomial.C a)) = 0) (p : B C) :
    D (e p) = e (MvPolynomial.pderiv 0 p) * D (e (MvPolynomial.X 0)) +
      e (MvPolynomial.pderiv 1 p) * D (e (MvPolynomial.X 1)) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [hc]; simp only [MvPolynomial.pderiv_C, map_zero, zero_mul, add_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    rw [map_mul, D.leibniz, hp, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
    fin_cases i <;>
      simp [smul_eq_mul] <;> ring

private theorem crit_chain {M k : Type} [Field M] [Field k] [Algebra k M]
    (e : B C →+* M) (D : Derivation k M M)
    (hc : ∀ a : C, D (e (MvPolynomial.C a)) = 0) (P Q : B C) :
    e Q * D (e P) - e P * D (e Q) =
      e (crit P Q 0) * D (e (MvPolynomial.X 0)) +
      e (crit P Q 1) * D (e (MvPolynomial.X 1)) := by
  rw [two_var_chain e D hc P, two_var_chain e D hc Q]
  simp only [crit, map_sub, map_mul]
  ring

/-- At the generic point of a critical component, the map to the line is constant. -/
private theorem crit_const {M : Type} [Field M] (e : B C →+* M)
    (P Q : B C) (hQ : e Q ≠ 0) (h : ∀ i, e (crit P Q i) = 0) :
    ∃ a : C, e (P - MvPolynomial.C a * Q) = 0 := by
  let : Algebra C M := (e.comp MvPolynomial.C).toAlgebra
  let : CharZero M := Algebra.charZero_of_charZero C M
  have alg : IsAlgebraic C (e P / e Q) := by
    apply isAlgebraic_iff_deriv_zero.mpr
    intro D
    have hc : ∀ a : C, D (e (MvPolynomial.C a)) = 0 := fun a => D.map_algebraMap a
    rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, crit_chain e D hc]
    rw [h, h, zero_mul, zero_mul, add_zero, mul_zero]
  have hm := mem_algebraicClosure_iff.mpr alg
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C M),
    IntermediateField.mem_bot] at hm
  obtain ⟨a, ha⟩ := hm
  change e (MvPolynomial.C a) = e P / e Q at ha
  refine ⟨a, ?_⟩
  rw [map_sub, map_mul, ha, div_mul_cancel₀ _ hQ, sub_self]

private theorem crit_prime (P Q : B C) (I : Ideal (B C)) [I.IsPrime]
    (hQ : Q ∉ I) (h : ∀ i, crit P Q i ∈ I) :
    ∃ a : C, P - MvPolynomial.C a * Q ∈ I := by
  let M := FractionRing ((B C) ⧸ I)
  let e : B C →+* M :=
    (algebraMap ((B C) ⧸ I) M).comp (Ideal.Quotient.mk I)
  have ker (p : B C) : e p = 0 ↔ p ∈ I := by
    change algebraMap ((B C) ⧸ I) M (Ideal.Quotient.mk I p) = 0 ↔ _
    rw [← map_zero (algebraMap ((B C) ⧸ I) M),
      (IsFractionRing.injective ((B C) ⧸ I) M).eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨a, ha⟩ := crit_const e P Q (mt (ker Q).mp hQ) (fun i => (ker _).mpr (h i))
  exact ⟨a, (ker _).mp ha⟩

private theorem crit_finite (P Q : B C) :
    ∃ S : Finset C, ∀ I : Ideal (B C), I.IsPrime → Q ∉ I →
      (∀ i, crit P Q i ∈ I) → ∃ a ∈ S, P - MvPolynomial.C a * Q ∈ I := by
  classical
  let J := Ideal.span ({crit P Q 0, crit P Q 1} : Set (B C))
  have cJ (i : Fin 2) : crit P Q i ∈ J := by
    apply Ideal.subset_span
    fin_cases i <;> simp
  have chooseC (p : Ideal (B C)) :
      ∃ a : C, p ∈ J.minimalPrimes → Q ∉ p → P - MvPolynomial.C a * Q ∈ p := by
    by_cases ht : p ∈ J.minimalPrimes ∧ Q ∉ p
    · have : p.IsPrime := ht.1.1.1
      obtain ⟨a, ha⟩ := crit_prime P Q p ht.2 (fun i => ht.1.1.2 (cJ i))
      exact ⟨a, fun _ _ => ha⟩
    exact ⟨0, fun hp hq => (ht ⟨hp, hq⟩).elim⟩
  choose c hc using chooseC
  refine ⟨J.finite_minimalPrimes_of_isNoetherianRing.toFinset.image c, ?_⟩
  intro I hI hQ h
  have hle : J ≤ I := by
    refine Ideal.span_le.mpr ?_
    rintro x (rfl | hx)
    · exact h _
    rw [Set.mem_singleton_iff] at hx
    exact hx.symm ▸ h 1
  obtain ⟨p, hp, hpI⟩ := Ideal.exists_minimalPrimes_le hle
  exact ⟨c p, Finset.mem_image.mpr ⟨p, (by simpa using hp), rfl⟩,
    hpI (hc p hp (fun hq => hQ (hpI hq)))⟩

private def evChart {ι : C →ₐ[ℚ] L} (c : Chart ι) : B C →+* L :=
  MvPolynomial.eval₂Hom ι.toRingHom ![c.u,c.v]

private theorem evChart_c {ι : C →ₐ[ℚ] L} (c : Chart ι) (a : C) :
    evChart c (MvPolynomial.C a) = ι a :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem evChart_bdd {ι : C →ₐ[ℚ] L} (c : Chart ι) {V : ValuationSubring L}
    (hV : Triv V) (hu : V.valuation c.u ≤ 1) (hv : V.valuation c.v ≤ 1) (p : B C) :
    V.valuation (evChart c p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [evChart_c]; exact v_const_le hV ι a
  | add p q hp hq => rw [map_add]; exact V.valuation.map_add_le hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    have hx : V.valuation (evChart c (MvPolynomial.X i)) ≤ 1 := by
      unfold evChart
      rw [MvPolynomial.eval₂Hom_X']
      fin_cases i
      · exact hu
      · exact hv
    exact (mul_le_of_le_one_right zero_le hx).trans hp

/-- The kernel of evaluation followed by reduction, avoiding a choice of residue field. -/
private theorem crit_kernel (V : ValuationSubring L) (e : B C →+* L)
    (hb : ∀ p, V.valuation (e p) ≤ 1) :
    ∃ I : Ideal (B C), I.IsPrime ∧ ∀ p, p ∈ I ↔ V.valuation (e p) < 1 := by
  let I : Ideal (B C) := {
    toAddSubmonoid := ⟨⟨{p | V.valuation (e p) < 1}, by
      intro a b ha hb'
      change V.valuation (e (a + b)) < 1
      rw [map_add]
      exact V.valuation.map_add_lt ha hb'⟩, by simp⟩
    smul_mem' := by
      intro a b h
      change V.valuation (e (a * b)) < 1
      rw [map_mul, map_mul]
      exact (mul_le_of_le_one_left zero_le (hb a)).trans_lt h }
  refine ⟨I, ⟨?_, ?_⟩, fun _ => Iff.rfl⟩
  · intro he
    have h : (1 : B C) ∈ I := he.symm ▸ Submodule.mem_top
    change V.valuation (e 1) < 1 at h
    simp only [map_one, lt_self_iff_false] at h
  · intro p q h
    change V.valuation (e (p * q)) < 1 at h
    change V.valuation (e p) < 1 ∨ V.valuation (e q) < 1
    rw [map_mul, map_mul] at h
    by_contra! h'
    exact h.not_ge (one_le_mul_of_one_le_of_one_le h'.1 h'.2)

private def smoothAt {ι : C →ₐ[ℚ] L} (c : Chart ι) (a : ℚ) : Prop :=
  ∀ V : ValuationSubring L, Triv V → V.valuation c.u ≤ 1 → V.valuation c.v ≤ 1 →
    V.valuation (c.ev c.Q) = 1 →
    V.valuation (c.ev c.P - (a : L) * c.ev c.Q) < 1 →
    ∃ i : Fin 2, V.valuation (evChart c (crit c.P c.Q i)) = 1

private theorem smooth_outside {ι : C →ₐ[ℚ] L} (c : Chart ι) :
    ∃ S : Finset C, ∀ a : ℚ, (a : C) ∉ S → smoothAt c a := by
  classical
  obtain ⟨S, hS⟩ := crit_finite c.P c.Q
  refine ⟨S, ?_⟩
  intro a ha V hV hu hv hQ hA
  change V.valuation (evChart c c.Q) = 1 at hQ
  change V.valuation (evChart c c.P - (a : L) * evChart c c.Q) < 1 at hA
  have hb := evChart_bdd c hV hu hv
  obtain ⟨I, hI, hker⟩ := crit_kernel V (evChart c) hb
  by_contra! bad
  have hq : c.Q ∉ I := by rw [hker, hQ]; exact lt_irrefl _
  have hcrit (i) : crit c.P c.Q i ∈ I :=
    (hker _).mpr ((hb _).lt_of_ne (bad i))
  obtain ⟨z, hz, he⟩ := hS I hI hq hcrit
  have hsmall := (hker _).mp he
  rw [map_sub, map_mul, evChart_c] at hsmall
  have hdiff := V.valuation.map_sub_lt hA hsmall
  have hn : z - (a : C) ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hz))
  have hd : evChart c c.P - (a : L) * evChart c c.Q -
       (evChart c c.P - ι z * evChart c c.Q) = ι (z - (a : C)) * evChart c c.Q := by
    rw [map_sub, map_ratCast]
    ring
  rw [hd, map_mul, v_const_eq hV ι hn, hQ, one_mul] at hdiff
  exact lt_irrefl _ hdiff

private theorem two_smooth_values {ι : C →ₐ[ℚ] L} (T : Finset (Chart ι)) :
    ∃ a b : ℚ, a ≠ b ∧ ∀ c ∈ T, smoothAt c a ∧ smoothAt c b := by
  classical
  choose S hS using fun c : Chart ι => smooth_outside c
  let bad := T.biUnion S
  let badQ := bad.preimage (fun q : ℚ => (q : C)) (Rat.cast_injective (α := C)).injOn
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset badQ
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a badQ)
  rw [Finset.mem_insert, not_or] at hb
  refine ⟨a, b, Ne.symm hb.1, ?_⟩
  intro c hc
  have notbad (q : ℚ) (hq : q ∉ badQ) : (q : C) ∉ S c := by
    intro h
    exact hq (Finset.mem_preimage.mpr (Finset.mem_biUnion.mpr ⟨c,hc,h⟩))
  exact ⟨hS c a (notbad a ha), hS c b (notbad b hb.2)⟩

private theorem chart_diff {ι : C →ₐ[ℚ] L} (c : Chart ι) (D : Derivation ℚ L L) :
    c.ev c.Q * D (c.ev c.P) - c.ev c.P * D (c.ev c.Q) =
      evChart c (crit c.P c.Q 0) * D c.u + evChart c (crit c.P c.Q 1) * D c.v := by
  have hc (a : C) : D (evChart c (MvPolynomial.C a)) = 0 := by
    rw [evChart_c]
    exact deriv_zero_of_isAlgebraic D ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom ι)
  have he (i : Fin 2) : evChart c (MvPolynomial.X i) = ![c.u,c.v] i :=
    MvPolynomial.eval₂Hom_X' _ _ i
  have h := crit_chain (evChart c) D hc c.P c.Q
  rw [he, he] at h
  exact h

private theorem ratio_diff (D : Derivation ℚ L L) (P Q r : L) (a b : ℚ)
    (hr : r * (P - (b : L) * Q) = P - (a : L) * Q) :
    (P - (b : L) * Q)^2 * D r =
      ((a : L) - (b : L)) * (Q * D P - P * D Q) := by
  have hd := congrArg D hr
  have hc (z : ℚ) : D (z : L) = 0 := deriv_zero_of_isAlgebraic D (isAlgebraic_ratCast ℚ z)
  simp only [D.leibniz, map_sub, smul_eq_mul, hc, mul_zero, add_zero] at hd
  linear_combination (P - (b : L)*Q) * hd - (D P - (b : L)*D Q) * hr

private theorem chart_ratio_diff {ι : C →ₐ[ℚ] L} (c : Chart ι) (D : Derivation ℚ L L)
    {r : L} {a b : ℚ}
    (hr : r * (c.ev c.P - (b : L) * c.ev c.Q) = c.ev c.P - (a : L) * c.ev c.Q) :
    (c.ev c.P - (b : L) * c.ev c.Q)^2 * D r =
      ((a : L) - (b : L)) *
        (evChart c (crit c.P c.Q 0) * D c.u + evChart c (crit c.P c.Q 1) * D c.v) := by
  rw [ratio_diff D _ _ _ a b hr, chart_diff c D]

private theorem special_jacobian {ι : C →ₐ[ℚ] L} (c : Chart ι) (D F : Derivation ℚ L L)
    {r : L} {a b : ℚ} (hab : a ≠ b)
    (hr : r * (c.ev c.P - (b : L) * c.ev c.Q) = c.ev c.P - (a : L) * c.ev c.Q)
    {V : ValuationSubring L} (hV : Triv V)
    (hs : ∃ i, V.valuation (evChart c (crit c.P c.Q i)) = 1) :
    ∃ w : L, (w = c.u ∨ w = c.v) ∧
      V.valuation ((c.ev c.P - (b : L) * c.ev c.Q)^2 * jac D F r w) =
        V.valuation (jac D F c.u c.v) := by
  have hd := chart_ratio_diff c D hr
  have hf := chart_ratio_diff c F hr
  have hc : V.valuation ((a : L) - (b : L)) = 1 := by
    have h := v_const_eq hV ι (sub_ne_zero.mpr (Rat.cast_injective (α := C) |>.ne hab))
    rw [map_sub, map_ratCast, map_ratCast] at h
    exact h
  obtain ⟨i, hi⟩ := hs
  fin_cases i
  · refine ⟨c.v, Or.inr rfl, ?_⟩
    have he : (c.ev c.P - (b : L) * c.ev c.Q)^2 * jac D F r c.v =
        ((a : L) - (b : L)) * evChart c (crit c.P c.Q 0) * jac D F c.u c.v := by
      unfold jac
      linear_combination F c.v * hd - D c.v * hf
    change V.valuation (evChart c (crit c.P c.Q 0)) = 1 at hi
    rw [he, map_mul, map_mul, hc, hi, one_mul, one_mul]
  · refine ⟨c.u, Or.inl rfl, ?_⟩
    have he : (c.ev c.P - (b : L) * c.ev c.Q)^2 * jac D F r c.u =
        -(((a : L) - (b : L)) * evChart c (crit c.P c.Q 1) * jac D F c.u c.v) := by
      unfold jac
      linear_combination F c.u * hd - D c.u * hf
    change V.valuation (evChart c (crit c.P c.Q 1)) = 1 at hi
    rw [he, V.valuation.map_neg, map_mul, map_mul, hc, hi, one_mul, one_mul]

private theorem fiber_units {V : ValuationSubring L} (hV : Triv V) {P Q : L}
    (hmax : max (V.valuation P) (V.valuation Q) = 1) (a : ℚ) :
    V.valuation (P - (a : L) * Q) ≤ 1 ∧
     (V.valuation (P - (a : L) * Q) < 1 → V.valuation Q = 1) := by
  have hq := (le_max_right _ _).trans_eq hmax
  have hp := (le_max_left _ _).trans_eq hmax
  have hc : V.valuation ((a : L) * Q) ≤ V.valuation Q := by
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le (hV a)
  refine ⟨V.valuation.map_sub_le hp (hc.trans hq), ?_⟩
  intro hlt
  by_contra h
  have hqt := hq.lt_of_ne h
  have he : V.valuation P = 1 := by
    apply hp.eq_or_lt.resolve_right
    exact fun h' => (max_lt h' hqt).ne hmax
  rw [V.valuation.map_sub_eq_of_lt_left ((hc.trans_lt hqt).trans_eq he.symm), he] at hlt
  exact lt_irrefl _ hlt

private theorem fiber_cases {ι : C →ₐ[ℚ] L} (c : Chart ι) {a b : ℚ}
    (hab : a ≠ b) (ha : smoothAt c a) (hb : smoothAt c b)
    {V : ValuationSubring L} (hV : Triv V)
    (hu : V.valuation c.u ≤ 1) (hv : V.valuation c.v ≤ 1)
    (hm : max (V.valuation (c.ev c.P)) (V.valuation (c.ev c.Q)) = 1)
    {r : L} (hr : r * (c.ev c.P - (b : L) * c.ev c.Q) = c.ev c.P - (a : L) * c.ev c.Q) :
    (V.valuation (c.ev c.P - (a : L) * c.ev c.Q) = 1 ∧
      V.valuation (c.ev c.P - (b : L) * c.ev c.Q) = 1) ∨
    (V.valuation r ≠ 1 ∧ ∃ i, V.valuation (evChart c (crit c.P c.Q i)) = 1) := by
  obtain ⟨hA, qa⟩ := fiber_units hV hm a
  obtain ⟨hB, qb⟩ := fiber_units hV hm b
  by_cases h : V.valuation (c.ev c.P - (a : L) * c.ev c.Q) = 1 ∧
      V.valuation (c.ev c.P - (b : L) * c.ev c.Q) = 1
  · exact Or.inl h
  right
  constructor
  · intro he
    have eq := congrArg V.valuation hr
    rw [map_mul, he, one_mul] at eq
    have ht := hA.lt_of_ne (fun hx => h ⟨hx, eq.trans hx⟩)
    have hs := V.valuation.map_sub_lt ht (eq.trans_lt ht)
    have diff : c.ev c.P - (a : L) * c.ev c.Q - (c.ev c.P - (b : L) * c.ev c.Q) =
        ι ((b : C) - (a : C)) * c.ev c.Q := by
      rw [map_sub, map_ratCast, map_ratCast]
      ring
    have hn := sub_ne_zero.mpr ((Rat.cast_injective (α := C)).ne hab.symm)
    rw [diff, map_mul, v_const_eq hV ι hn, qa ht, one_mul] at hs
    exact lt_irrefl _ hs
  · rcases hA.eq_or_lt with he | ht
    · have ht := hB.lt_of_ne (fun ht => h ⟨he, ht⟩)
      exact hb V hV hu hv (qb ht) ht
    exact ha V hV hu hv (qa ht) ht

private def coordOk (D F : Derivation ℚ L L) (V : ValuationSubring L)
    (W : Finset K) (w : L) : Prop :=
  ∀ A B' : L, ∃ z ∈ W, V.valuation (liftK z) = 1 ∧
    V.valuation (A * D w + B' * F w) ≤ V.valuation (A * D (liftK z) + B' * F (liftK z))

private theorem chart_coords {ι : C →ₐ[ℚ] L} (T : Finset (Chart ι))
    (D F : Derivation ℚ L L) :
    ∃ W : Finset K, ∀ c ∈ T, ∀ V : ValuationSubring L, Triv V →
      V.valuation c.u ≤ 1 → V.valuation c.v ≤ 1 →
      coordOk D F V W c.u ∧ coordOk D F V W c.v := by
  classical
  choose U hU using fun c : Chart ι => descend_coord ι D F c.u c.hu
  choose Z hZ using fun c : Chart ι => descend_coord ι D F c.v c.hv
  refine ⟨T.biUnion U ∪ T.biUnion Z, ?_⟩
  intro c hc V hV hu hv
  constructor
  · intro A B'
    obtain ⟨z, hz, h1, he⟩ := hU c V hV hu A B'
    exact ⟨z, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c,hc,hz⟩), h1, he⟩
  · intro A B'
    obtain ⟨z, hz, h1, he⟩ := hZ c V hV hv A B'
    exact ⟨z, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,hc,hz⟩), h1, he⟩

private theorem descend_left {D F : Derivation ℚ L L} {V : ValuationSubring L}
    {W : Finset K} {u : L} (hu : coordOk D F V W u) (w : L) :
    ∃ p ∈ W, V.valuation (liftK p) = 1 ∧
      V.valuation (jac D F u w) ≤ V.valuation (jac D F (liftK p) w) := by
  have he (z : L) : jac D F z w = F w * D z + (-D w) * F z := by unfold jac; ring
  obtain ⟨p, hp, h1, h⟩ := hu (F w) (-D w)
  exact ⟨p, hp, h1, by rw [he, he]; exact h⟩

private theorem descend_right {D F : Derivation ℚ L L} {V : ValuationSubring L}
    {W : Finset K} {w : L} (hw : coordOk D F V W w) (u : L) :
    ∃ p ∈ W, V.valuation (liftK p) = 1 ∧
      V.valuation (jac D F u w) ≤ V.valuation (jac D F u (liftK p)) := by
  have he (z : L) : jac D F u z = -F u * D z + D u * F z := by unfold jac; ring
  obtain ⟨p, hp, h1, h⟩ := hw (-F u) (D u)
  exact ⟨p, hp, h1, by rw [he, he]; exact h⟩

private def dlogTwo {M : Type} [Field M] [CharZero M] (D F : Derivation ℚ M M)
    (x y : M) : M := jac D F x y / (x * y)

private theorem dlog_ratio_mul (D F : Derivation ℚ L L) (r y A B' : L)
    (hr : r * B' = A) (hr0 : r ≠ 0) (hy : y ≠ 0) :
    dlogTwo D F r y * A * B' * y = B'^2 * jac D F r y := by
  rw [← hr]
  unfold dlogTwo
  field_simp

/-- Both special fibers use the same ratio. The product of the two local
denominators gives a single estimate that includes the ordinary charts. -/
private theorem pick_pair {ι : C →ₐ[ℚ] L} (c : Chart ι) {a b : ℚ}
    (hab : a ≠ b) (ha : smoothAt c a) (hb : smoothAt c b)
    {V : ValuationSubring L} (hV : Triv V)
    (hu : V.valuation c.u ≤ 1) (hv : V.valuation c.v ≤ 1)
    (hm : max (V.valuation (c.ev c.P)) (V.valuation (c.ev c.Q)) = 1)
    {r : K} (hr0 : r ≠ 0)
    (hr : liftK r * (c.ev c.P - (b : L) * c.ev c.Q) = c.ev c.P - (a : L) * c.ev c.Q)
    {D F : Derivation ℚ L L} {W : Finset K}
    (coord : coordOk D F V W c.u ∧ coordOk D F V W c.v) :
    ∃ x y : K, (x = r ∨ x ∈ W) ∧ y ∈ W ∧
      (V.valuation (liftK r) = 1 → V.valuation (liftK x) = 1 ∧ V.valuation (liftK y) = 1) ∧
      V.valuation (jac D F c.u c.v) ≤
        V.valuation (dlogTwo D F (liftK x) (liftK y) *
          (c.ev c.P - (a : L) * c.ev c.Q) * (c.ev c.P - (b : L) * c.ev c.Q)) := by
  rcases fiber_cases c hab ha hb hV hu hv hm hr with ⟨hA,hB⟩ | ⟨hr1,hs⟩
  · obtain ⟨x, hx, hxu, h1⟩ := descend_left coord.1 c.v
    obtain ⟨y, hy, hyu, h2⟩ := descend_right coord.2 (liftK x)
    refine ⟨x, y, Or.inr hx, hy, fun _ => ⟨hxu, hyu⟩, ?_⟩
    unfold dlogTwo
    rw [map_mul, map_mul, V.valuation.map_div, map_mul, hA, hB, hxu, hyu,
      one_mul, div_one, mul_one, mul_one]
    exact h1.trans h2
  · obtain ⟨w, hw, he⟩ := special_jacobian c D F hab hr hV hs
    have hcw : coordOk D F V W w := hw.elim (fun h => h.symm ▸ coord.1)
      (fun h => h.symm ▸ coord.2)
    obtain ⟨y, hy, hyu, h2⟩ := descend_right hcw (liftK r)
    refine ⟨r, y, Or.inl rfl, hy, fun h => (hr1 h).elim, ?_⟩
    have hy0 := V.valuation.pos_iff.mp (hyu.symm ▸ zero_lt_one)
    have hm' := dlog_ratio_mul D F _ (liftK y) _ _ hr ((map_ne_zero liftK).mpr hr0) hy0
    have he' := congrArg V.valuation hm'
    rw [map_mul, hyu, mul_one] at he'
    rw [← he, he', map_mul, map_mul]
    exact mul_le_mul' le_rfl h2

private theorem dlog_lift {D F : Derivation ℚ K K} {D' F' : Derivation ℚ L L}
    (hD : ∀ k, D' (liftK k) = liftK (D k)) (hF : ∀ k, F' (liftK k) = liftK (F k))
    (x y : K) :
    liftK (dlogTwo D F x y) = dlogTwo D' F' (liftK x) (liftK y) := by
  simp only [dlogTwo, jac, map_div₀, map_mul, map_sub, hD, hF]

private theorem dlog_nonzero {D F : Derivation ℚ K K} {x y : K}
    (h : dlogTwo D F x y ≠ 0) : x ≠ 0 ∧ y ≠ 0 ∧ jac D F x y ≠ 0 := by
  unfold dlogTwo at h
  exact ⟨fun hx => h (by rw [hx, zero_mul, div_zero]),
    fun hy => h (by rw [hy, mul_zero, div_zero]), fun hj => h (by rw [hj, zero_div])⟩

private theorem chart_lower {V : ValuationSubring L} {A B' Z t H J : L}
    (hA : A ≠ 0) (hB : B' ≠ 0)
    (hZ : V.valuation (Z * A) ≤ V.valuation J)
    (ht : V.valuation (t * B') ≤ 1)
    (hJ : V.valuation J ≤ V.valuation (H * A * B')) :
    V.valuation (Z * t) ≤ V.valuation H := by
  apply (mul_le_mul_iff_left₀ (V.valuation.pos_iff.mpr (mul_ne_zero hA hB))).mp
  rw [← map_mul, ← map_mul, ← mul_assoc H, show Z * t * (A * B') = Z * A * (t * B') by ring,
    map_mul]
  exact (mul_le_of_le_one_right zero_le ht).trans (hZ.trans hJ)

private theorem fiber_eq {f : K} {P Q : L} (he : P = liftK f * Q) (a : ℚ) :
    P - (a : L) * Q = liftK (f - (a : K)) * Q := by
  rw [he, map_sub, map_ratCast, sub_mul]

private theorem quotient_eval {f : K} {P Q : L} (he : P = liftK f * Q) (a : ℚ)
    (ha : f - (a : K) ≠ 0) (x : K) :
    liftK (x / (f - (a : K))) * (P - (a : L) * Q) = liftK x * Q := by
  rw [fiber_eq he, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ ha]

private theorem fiber_bound {f g h J' : K} {P Q J : L} {a b : ℚ}
    {V : ValuationSubring L} (hV : Triv V) (hP : P = liftK f * Q) (hQ : Q ≠ 0)
    (hm : max (V.valuation P) (V.valuation Q) = 1)
    (hfa : f - (a : K) ≠ 0) (hfb : f - (b : K) ≠ 0) (hh0 : h ≠ 0)
    (hg : V.valuation (liftK g * Q) ≤ V.valuation J)
    (hh : V.valuation (liftK h * Q) ≤ V.valuation J)
    (hJ : V.valuation J ≤ V.valuation
      (liftK J' * (P - (a : L) * Q) * (P - (b : L) * Q))) :
    ∀ w t : K, (w = 1 ∨ w = g / h) → (t = 1 ∨ t = (f - a) / (f - b)) →
      V.valuation (liftK (h / (f - a) * w * t)) ≤ V.valuation (liftK J') := by
  intro w t hw ht
  have hz (c : ℚ) (hc : f - c ≠ 0) : P - (c : L) * Q ≠ 0 := by
    rw [fiber_eq hP]
    exact mul_ne_zero ((map_ne_zero liftK).mpr hc) hQ
  rw [map_mul]
  refine chart_lower (hz a hfa) (hz b hfb) ?_ ?_ hJ
  · rcases hw with rfl | rfl
    · rw [mul_one, quotient_eval hP a hfa]; exact hh
    have hx : h / (f - (a : K)) * (g / h) = g / (f - a) := by
      rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hh0]
    rw [hx, quotient_eval hP a hfa]
    exact hg
  · rcases ht with rfl | rfl
    · rw [map_one, one_mul]
      exact (fiber_units hV hm b).1
    rw [quotient_eval hP b hfb, ← fiber_eq hP]
    exact (fiber_units hV hm a).1

private theorem log_pick (v : AbsoluteValue K ℝ) {x : K} (hx : x ≠ 0) :
    ∃ w : K, (w = 1 ∨ w = x) ∧ w ≠ 0 ∧ Real.log (v w) = max (Real.log (v x)) 0 := by
  rcases le_total 0 (Real.log (v x)) with h | h
  · exact ⟨x, Or.inr rfl, hx, (max_eq_left h).symm⟩
  exact ⟨1, Or.inl rfl, one_ne_zero, by rw [map_one, Real.log_one, max_eq_right h]⟩

private theorem lift_unit {v : AbsoluteValue K ℝ} {V : ValuationSubring L}
    (h : ∀ a b : K, V.valuation (liftK a) ≤ V.valuation (liftK b) ↔ v a ≤ v b) (a : K) :
    V.valuation (liftK a) = 1 ↔ v a = 1 := by
  have hl := h a 1
  have hr := h 1 a
  rw [map_one, map_one, map_one] at hl hr
  exact ⟨fun e => le_antisymm (hl.mp e.le) (hr.mp e.ge),
    fun e => le_antisymm (hl.mpr e.le) (hr.mpr e.ge)⟩

private theorem score_lower {D F : Derivation ℚ K K} {v : AbsoluteValue K ℝ}
    {V : ValuationSubring L} {τ : ℝ} {r U G x y : K}
    (hr : r ≠ 0) (hU : U ≠ 0) (hG : G ≠ 0)
    (hv : ∀ a b : K, V.valuation (liftK a) ≤ V.valuation (liftK b) ↔ v a ≤ v b)
    (hτ : v r ≠ 1 → τ ≤ |Real.log (v r)| / 4)
    (hp : V.valuation (liftK r) = 1 →
      V.valuation (liftK x) = 1 ∧ V.valuation (liftK y) = 1)
    (h : ∀ w t : K, (w = 1 ∨ w = G) → (t = 1 ∨ t = r) →
      V.valuation (liftK (U * w * t)) ≤ V.valuation (liftK (dlogTwo D F x y))) :
    dlogTwo D F x y ≠ 0 ∧
    Real.log (v U) + max (Real.log (v G)) 0 + max (Real.log (v r)) 0 -
      |Real.log (v r)| / 4 ≤ menuScore D F v τ (x,y) := by
  obtain ⟨w, hw, hw0, hew⟩ := log_pick v hG
  obtain ⟨t, ht, ht0, het⟩ := log_pick v hr
  have hbt := (hv _ _).mp (h w t hw ht)
  have hu := mul_ne_zero hU hw0
  have hpos := v.pos (mul_ne_zero hu ht0)
  have hlog := Real.log_le_log hpos hbt
  rw [map_mul, Real.log_mul (v.pos hu).ne' (v.pos ht0).ne', map_mul,
    Real.log_mul (v.pos hU).ne' (v.pos hw0).ne', hew, het] at hlog
  constructor
  · intro he
    rw [he, map_zero] at hbt
    exact hpos.not_ge hbt
  · change _ ≤ Real.log (v (dlogTwo D F x y)) - if v x = 1 ∧ v y = 1 then 0 else τ
    apply sub_le_sub hlog
    split
    · exact div_nonneg (abs_nonneg _) (by norm_num)
    · rename_i hxy
      apply hτ
      intro e
      obtain ⟨hx,hy⟩ := hp ((lift_unit hv r).mpr e)
      exact hxy ⟨(lift_unit hv x).mp hx, (lift_unit hv y).mp hy⟩

private theorem lift_deriv (D : Derivation ℚ K K) :
    ∃ D' : Derivation ℚ L L, ∀ k, D' (liftK k) = liftK (D k) := by
  obtain ⟨D', hD, _⟩ := extend_derivation
    (algebraicIndependent_empty_type (x := fun _ : Empty => (0 : L))) D (fun _ => 0)
  exact ⟨D', hD⟩

private theorem standard_lift {D F : Derivation ℚ K K} {D' F' : Derivation ℚ L L}
    (hD : ∀ k, D' (liftK k) = liftK (D k)) (hF : ∀ k, F' (liftK k) = liftK (F k))
    (h : Standard D F XX YY) : Standard D' F' (liftK XX) (liftK YY) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  simp only [Standard, hD, hF, h1, h2, h3, h4, map_one, map_zero, and_self]

private theorem standard_nz {D F : Derivation ℚ K K} (h : Standard D F XX YY) :
    XX ≠ 0 ∧ YY ≠ 0 ∧ jac D F XX YY ≠ 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨fun he => ?_, fun he => ?_, ?_⟩
  · exact zero_ne_one (by rw [he, map_zero] at h1; exact h1)
  · exact zero_ne_one (by rw [he, map_zero] at h4; exact h4)
  · rw [jac, h1, h2, h3, h4, one_mul, zero_mul, sub_zero]
    exact one_ne_zero

private theorem pair_at_place {f g h : B ℚ}
    {D F : Derivation ℚ K K} {D' F' : Derivation ℚ L L}
    (hD : ∀ k, D' (liftK k) = liftK (D k)) (hF : ∀ k, F' (liftK k) = liftK (F k))
    {ι : C →ₐ[ℚ] L} {W : Finset K} {a b : ℚ} {v : AbsoluteValue K ℝ}
    {V : ValuationSubring L} {τ : ℝ} (hab : a ≠ b)
    (hfa : emb f - a ≠ 0) (hfb : emb f - b ≠ 0) (hg : emb g ≠ 0) (hh : emb h ≠ 0)
    (hv : ∀ x y : K, V.valuation (liftK x) ≤ V.valuation (liftK y) ↔ v x ≤ v y)
    (hV : Triv V) (hτ : v (ratio f a b) ≠ 1 → τ ≤ |Real.log (v (ratio f a b))| / 4)
    (c : Chart ι) (hs : smoothAt c a ∧ smoothAt c b)
    (hu : V.valuation c.u ≤ 1) (hw : V.valuation c.v ≤ 1)
    (hc : coordOk D' F' V W c.u ∧ coordOk D' F' V W c.v)
    (hm : max (V.valuation (c.ev c.P)) (V.valuation (c.ev c.Q)) = 1)
    (hq : c.ev c.Q ≠ 0) (he : c.ev c.P = liftK (emb f) * c.ev c.Q)
    (hg' : V.valuation (liftK (emb g) * c.ev c.Q) ≤ V.valuation (jac D' F' c.u c.v))
    (hh' : V.valuation (liftK (emb h) * c.ev c.Q) ≤ V.valuation (jac D' F' c.u c.v)) :
    ∃ x y : K, (x = ratio f a b ∨ x ∈ W) ∧ y ∈ W ∧ dlogTwo D F x y ≠ 0 ∧
      Real.log (v (emb h / (emb f - a))) + max (Real.log (v (emb g / emb h))) 0 +
        max (Real.log (v (ratio f a b))) 0 - |Real.log (v (ratio f a b))| / 4 ≤
        menuScore D F v τ (x,y) := by
  have hr0 : ratio f a b ≠ 0 := div_ne_zero hfa hfb
  have hr : liftK (ratio f a b) * (c.ev c.P - (b : L) * c.ev c.Q) =
      c.ev c.P - (a : L) * c.ev c.Q := by
    rw [ratio, quotient_eval he b hfb, ← fiber_eq he]
  obtain ⟨x, y, hx, hy, hp, hj⟩ := pick_pair c hab hs.1 hs.2 hV hu hw hm hr0 hr hc
  rw [← dlog_lift hD hF] at hj
  exact ⟨x, y, hx, hy, score_lower hr0 (div_ne_zero hh hfa) (div_ne_zero hg hh)
    hv hτ hp (fiber_bound hV he hq hm hfa hfb hh hg' hh' hj)⟩

theorem make_menu {f : B ℚ} {d : ℕ} (hf : Normal f d) (H : High f d)
    (D₀ D₁ : Derivation ℚ K K) (hD : Standard D₀ D₁ XX YY) :
    ∃ a b : ℚ, a ≠ b ∧ ∃ U : K, U ≠ 0 ∧
      Menu D₀ D₁ (ratio f a b) (emb H.g / emb H.h) U := by
  classical
  let ι : C →ₐ[ℚ] L := IsAlgClosed.lift
  obtain ⟨D, h0⟩ := lift_deriv D₀
  obtain ⟨F, h1⟩ := lift_deriv D₁
  obtain ⟨T, hT⟩ := H.charts ι D F (standard_lift h0 h1 hD)
  obtain ⟨a,b,hab,hs⟩ := two_smooth_values T
  obtain ⟨W,hW⟩ := chart_coords T D F
  have ht : Transcendental ℚ (emb f) := (xf_ind hf).transcendental 1
  have hq (z : ℚ) : emb f - z ≠ 0 := sub_ne_zero.mpr (fun e =>
    ht (e.symm ▸ isAlgebraic_ratCast ℚ z))
  have hg : emb H.g ≠ 0 := (map_ne_zero_iff emb (IsFractionRing.injective _ _)).mpr
    (H.li.ne_zero 0)
  have hh : emb H.h ≠ 0 := (map_ne_zero_iff emb (IsFractionRing.injective _ _)).mpr
    (H.li.ne_zero 1)
  let T' := ((insert (ratio f a b) W) ×ˢ W).filter
    (fun z => dlogTwo D₀ D₁ z.1 z.2 ≠ 0)
  refine ⟨a,b,hab,emb H.h / (emb f - a),div_ne_zero hh (hq a),insert (XX,YY) T',
    ⟨_, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact standard_nz hD
    exact dlog_nonzero (Finset.mem_filter.mp h).2
  intro v hv hn τ _ hτ
  have hv' (z : ℚ) : v (z : K) ≤ 1 := by
    by_cases hz : z = 0
    · simp [hz]
    exact (hv z hz).le
  obtain ⟨V, hV, cmp⟩ := v_extend_real v hn hv'
  obtain ⟨c,hc,hu,hw,hm,hQ,he,_,hg',hh'⟩ := hT V hV
  obtain ⟨x,y,hx,hy,hj,hl⟩ := pair_at_place h0 h1 hab (hq a) (hq b) hg hh cmp hV hτ
    c (hs c hc) hu hw (hW c hc V hV hu hw) hm hQ he hg' hh'
  refine ⟨(x,y), Finset.mem_insert_of_mem ?_, hl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_insert.mpr hx, hy⟩, hj⟩

end Paired
