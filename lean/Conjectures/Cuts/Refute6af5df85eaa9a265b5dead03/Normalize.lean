import Conjectures.Cuts.Refute6af5df85eaa9a265b5dead03.Common

noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry
namespace Paired

section
open MvPolynomial

private lemma norm_deg_pair (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma norm_eval_pair {k A : Type} [CommSemiring k] [CommSemiring A] [Algebra k A]
    (x y : A) (m : Fin 2 →₀ ℕ) (a : k) :
    aeval ![x,y] (monomial m a) = algebraMap k A a * (x ^ m 0 * y ^ m 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  rfl

private lemma norm_pair_iff (m : Fin 2 →₀ ℕ) (i j : ℕ) :
    m = Finsupp.single 0 i + Finsupp.single 1 j ↔ i = m 0 ∧ j = m 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl, rfl⟩
    ext l
    fin_cases l <;> simp

private lemma norm_coeff_vanish {k : Type} [CommSemiring k] (p : B k) (i j : ℕ)
    (h : p.totalDegree < i + j) :
    AddMonoidAlgebra.coeff p (Finsupp.single 0 i + Finsupp.single 1 j) = 0 := by
  by_contra hn
  have hm := le_totalDegree (mem_support_iff.mpr hn)
  rw [norm_deg_pair] at hm
  exact h.not_ge (by simpa using hm)

private def norm_slice (f : B ℚ) : Polynomial ℚ :=
  aeval ![(0 : Polynomial ℚ), Polynomial.X] f

private lemma norm_slice_coeff (f : B ℚ) (j : ℕ) :
    (norm_slice f).coeff j = AddMonoidAlgebra.coeff f (Finsupp.single 1 j) := by
  unfold norm_slice
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | monomial m a =>
    have hm : m = Finsupp.single 1 j ↔ 0 = m 0 ∧ j = m 1 := by
      simpa using norm_pair_iff m 0 j
    rw [norm_eval_pair, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply,
      coeff_monomial]
    simp only [hm]
    by_cases ht : m 0 = 0
    · simp [ht]
    · simp [zero_pow ht, Ne.symm ht]

private lemma norm_slice_eval (f : B ℚ) (y : ℚ) :
    (norm_slice f).eval y = MvPolynomial.eval ![0,y] f := by
  unfold norm_slice
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, aeval_X, eval_X]
    fin_cases n <;> simp

private lemma norm_low (f : B ℚ) (h : RationalBij f) : 3 ≤ f.totalDegree := by
  by_contra! hn
  have hb : (norm_slice f).natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [norm_slice_coeff]
    simpa using norm_coeff_vanish f 0 j (by omega)
  let a := (norm_slice f).coeff 2
  let b := (norm_slice f).coeff 1
  let c := (norm_slice f).coeff 0
  have he (y : ℚ) : MvPolynomial.eval ![0,y] f = c + b * y + a * y ^ 2 := by
    rw [← norm_slice_eval]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (norm_slice f) (n := 3) (by omega)]
    simp [Finset.sum_range_succ, a, b, c]
  have inj (z w : ℚ) (heq : c + b * z + a * z ^ 2 = c + b * w + a * w ^ 2) : z = w := by
    have hp : (![0,z] : Fin 2 → ℚ) = ![0,w] :=
      h.1 ((he z).trans (heq.trans (he w).symm))
    exact congrFun hp 1
  by_cases ha : a = 0
  · by_cases hb' : b = 0
    · exact zero_ne_one (inj 0 1 (by simp [ha, hb']))
    let z := (MvPolynomial.eval ![1,0] f - c) / b
    have hq : (![0,z] : Fin 2 → ℚ) = ![1,0] := by
      apply h.1
      change MvPolynomial.eval ![0,z] f = _
      rw [he, ha, zero_mul, add_zero]
      dsimp [z]
      field_simp
      ring
    exact (zero_ne_one : (0 : ℚ) ≠ 1) (congrFun hq 0)
  · by_cases hb' : b = 0
    · exact (by norm_num : (1 : ℚ) ≠ -1) (inj 1 (-1) (by simp [hb']))
    exact (div_ne_zero (neg_ne_zero.mpr hb') ha) (inj (-b / a) 0 (by field_simp; ring))

private def norm_direction (f : B ℚ) : Polynomial ℚ :=
  ∑ m ∈ f.support, if f.totalDegree = m 0 + m 1 then
    Polynomial.C (AddMonoidAlgebra.coeff f m) * Polynomial.X ^ m 0 else 0

private lemma norm_direction_ne (f : B ℚ) (h : 3 ≤ f.totalDegree) :
    ∃ a, (norm_direction f).eval a ≠ 0 := by
  have hn : f ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨m,hm,hd⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hn)
    (fun n => n.sum fun _ e => e)
  change f.totalDegree = m.sum fun _ e => e at hd
  rw [norm_deg_pair] at hd
  have hc : (norm_direction f).coeff (m 0) = AddMonoidAlgebra.coeff f m := by
    rw [norm_direction, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem m hm]
    · rw [ite_eq_left hd, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro n _ hne
      split
      · rename_i hh
        have hx : m 0 ≠ n 0 := by
          intro h0
          apply hne
          ext i
          fin_cases i <;> simp <;> omega
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hx]
      · simp
  by_contra! ha
  have hz : norm_direction f = 0 := Polynomial.funext (by simpa using ha)
  rw [hz, Polynomial.coeff_zero] at hc
  exact mem_support_iff.mp hm hc.symm

private def norm_shear (a : ℚ) : Fin 2 → B ℚ :=
  ![X 0 + MvPolynomial.C a * X 1, X 1]

private lemma norm_shear_coeff (a : ℚ) (f : B ℚ) :
    AddMonoidAlgebra.coeff (bind₁ (norm_shear a) f) (Finsupp.single 1 f.totalDegree) =
      (norm_direction f).eval a := by
  rw [← norm_slice_coeff, norm_slice, aeval_bind₁]
  have he : (fun i => aeval ![(0 : Polynomial ℚ), Polynomial.X] (norm_shear a i)) =
      ![Polynomial.C a * Polynomial.X, Polynomial.X] := by
    ext i : 1
    fin_cases i <;> simp [norm_shear]
  rw [he, norm_direction, Polynomial.eval_finsetSum]
  conv_lhs => pattern (aeval _ f); rw [f.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro m _
  rw [norm_eval_pair, Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply,
    mul_pow, mul_assoc, ← pow_add, ← mul_assoc, ← map_pow, ← map_mul,
    Polynomial.coeff_C_mul_X_pow]
  split <;> simp

private lemma norm_shear_degree (a : ℚ) (f : B ℚ) :
    (bind₁ (norm_shear a) f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  have h := le_totalDegree hm
  rw [norm_deg_pair] at h
  change (aeval ![(X 0 + MvPolynomial.C a * X 1 : B ℚ), X 1]
    (monomial m (AddMonoidAlgebra.coeff f m))).totalDegree ≤ f.totalDegree
  rw [norm_eval_pair]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ((Nat.add_le_add ?_ ?_).trans h)
  · apply (totalDegree_pow _ _).trans
    have hd : (X 0 + MvPolynomial.C a * X 1 : B ℚ).totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
      simp
    simpa using Nat.mul_le_mul_left (m 0) hd
  · simp

private lemma norm_bij (a b : ℚ) (hb : b ≠ 0) (f : B ℚ) (h : RationalBij f) :
    RationalBij (MvPolynomial.C b * bind₁ (norm_shear a) f) := by
  let T : (Fin 2 → ℚ) → Fin 2 → ℚ := fun p => ![p 0 + a * p 1, p 1]
  let U : (Fin 2 → ℚ) → Fin 2 → ℚ := fun p => ![p 0 - a * p 1, p 1]
  have hl : Function.LeftInverse U T := by
    intro p
    ext i
    fin_cases i <;> simp [U, T]
  have hr : Function.RightInverse U T := by
    intro p
    ext i
    fin_cases i <;> simp [U, T]
  have hm : Function.Bijective (fun x : ℚ => b * x) :=
    ⟨fun _ _ hxy => mul_left_cancel₀ hb hxy, fun z => ⟨z / b, mul_div_cancel₀ _ hb⟩⟩
  unfold RationalBij
  have he (p : Fin 2 → ℚ) :
      MvPolynomial.eval p (MvPolynomial.C b * bind₁ (norm_shear a) f) =
        b * MvPolynomial.eval (T p) f := by
    rw [map_mul, eval_C, ← aeval_eq_eval, aeval_bind₁, ← aeval_eq_eval (T p)]
    have hh : (fun i => aeval p (norm_shear a i)) = T p := by
      ext i
      fin_cases i <;> simp [norm_shear, T]
    rw [hh]
  simp_rw [he]
  exact hm.comp (h.comp ⟨hl.injective, hr.surjective⟩)

theorem normalize_exists (f : B ℚ) (h : RationalBij f) :
    ∃ (g : B ℚ) (d : ℕ), Normal g d ∧ RationalBij g := by
  have hd := norm_low f h
  obtain ⟨a,ha⟩ := norm_direction_ne f hd
  let g := MvPolynomial.C ((norm_direction f).eval a)⁻¹ * bind₁ (norm_shear a) f
  have hc : AddMonoidAlgebra.coeff g (Finsupp.single 1 f.totalDegree) = 1 := by
    unfold g
    rw [coeff_C_mul, norm_shear_coeff, inv_mul_cancel₀ ha]
  refine ⟨g, f.totalDegree, ⟨hd, le_antisymm ?_ ?_, hc⟩,
    norm_bij _ _ (inv_ne_zero ha) f h⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact norm_shear_degree a f
  · have hm : Finsupp.single 1 f.totalDegree ∈ g.support :=
      mem_support_iff.mpr (hc.trans_ne one_ne_zero)
    simpa [norm_deg_pair] using le_totalDegree hm

private lemma norm_plane_coeff (f : B K) (i j : ℕ) :
    ((planePoly f).coeff j).coeff i = AddMonoidAlgebra.coeff f (Finsupp.single 0 i + Finsupp.single 1 j) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  | monomial m a =>
    rw [planePoly, norm_eval_pair, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self_apply, ← mul_assoc, ← map_pow, ← map_mul,
      Polynomial.coeff_C_mul_X_pow, coeff_monomial]
    simp only [norm_pair_iff]
    split <;> simp_all

private lemma norm_plane_bound (f : B K) : (planePoly f).natDegree ≤ f.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext i
  rw [norm_plane_coeff, Polynomial.coeff_zero]
  exact norm_coeff_vanish _ _ _ (by omega)

private lemma norm_map_bound (f : B ℚ) :
    (MvPolynomial.map (algebraMap ℚ K) f).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem pf_monic {f : B ℚ} {d : ℕ} (hf : Normal f d) :
    (pf f).Monic ∧ (pf f).natDegree = d := by
  have hd := hf.1
  have hb : (MvPolynomial.map (algebraMap ℚ K) f -
      MvPolynomial.C (emb f)).totalDegree ≤ d :=
    (totalDegree_sub _ _).trans (max_le ((norm_map_bound f).trans hf.2.1.le) (by simp))
  have hu : (pf f).natDegree ≤ d := (norm_plane_bound _).trans hb
  have hc : (pf f).coeff d = 1 := by
    ext i
    rw [pf, norm_plane_coeff, Polynomial.coeff_one]
    by_cases hi : i = 0
    · subst i
      have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 d := by
        intro he
        have := DFunLike.congr_fun he 1
        simp at this
        omega
      simp [coeff_map, hf.2.2, coeff_C, hne]
    · rw [ite_eq_right hi]
      exact norm_coeff_vanish _ _ _ (by omega)
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one d hu hc,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hu (hc ▸ one_ne_zero)⟩

theorem ps_bound {f : B ℚ} {d : ℕ} (W : Low f d) (s : SectionData f d W.W) :
    (ps s).natDegree ≤ d + 1 := by
  refine (norm_plane_bound _).trans (totalDegree_finsetSum_le ?_)
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (norm_map_bound _).trans (W.deg _ (s.mem i))

theorem plane_eval {M : Type} [CommRing M] [Algebra K M]
    (x y : M) (f : B K) :
    Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap K M) x) y (planePoly f) =
      MvPolynomial.aeval ![x,y] f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [planePoly, Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul, aeval_X]
    fin_cases n <;> simp [planePoly]

theorem fy_nonzero {f : B ℚ} {d : ℕ} (hf : Normal f d) :
    emb (MvPolynomial.pderiv 1 f) ≠ 0 := by
  intro h
  have hp : MvPolynomial.pderiv 1 f = 0 :=
    IsFractionRing.injective (B ℚ) K (h.trans (map_zero emb).symm)
  have hc := congrArg (fun p : B ℚ => AddMonoidAlgebra.coeff p (Finsupp.single 1 (d - 1))) hp
  have hd := hf.1
  have h1 : AddMonoidAlgebra.coeff f (Finsupp.single 1 d) = 1 := hf.2.2
  rw [coeff_pderiv, ← Finsupp.single_add, Nat.sub_add_cancel (by omega), h1,
    Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  exact (by positivity : (0 : ℚ) < 1 * (↑(d - 1) + 1)).ne' hc

end

end Paired
