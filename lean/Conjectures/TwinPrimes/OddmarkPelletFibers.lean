import Mathlib

open Finset Polynomial Classical

namespace Conjectures.TwinPrimes.OddmarkPelletFibersAux

noncomputable section

private lemma mkV_degree_lt {F : Type} [Field F] (k : ℕ) (c : Fin k → F) :
    (∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree < (k : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun i _ => ?_
  exact (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (c i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)

private lemma mkM_spec {F : Type} [Field F] (k : ℕ) (c : Fin k → F) :
    let P := Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    P.Monic ∧ P.natDegree = k := by
  have hlt : (∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).degree <
      (Polynomial.X ^ k : Polynomial F).degree := by
    rw [Polynomial.degree_X_pow]
    exact mkV_degree_lt k c
  refine ⟨(Polynomial.monic_X_pow k).add_of_left hlt, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

private noncomputable def readVec {F : Type} [Field F] (k : ℕ) (P : Polynomial F) : Fin k → F :=
  fun i => P.coeff (i : ℕ)

private lemma mkV_readVec {F : Type} [Field F] (k : ℕ) (P : Polynomial F)
    (hdeg : P.natDegree < k ∨ P = 0) (hk : 0 < k ∨ P = 0) :
    (∑ i : Fin k, Polynomial.C (readVec k P i) * Polynomial.X ^ (i : ℕ)) = P := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m < k
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp [readVec]
    · intro j _ hj
      simp only [Polynomial.coeff_C_mul_X_pow]
      split_ifs with hjm
      · exact absurd (Fin.ext hjm.symm) hj
      · rfl
    · intro hmem
      simp at hmem
  · have hzero : P.coeff m = 0 := by
      rcases hdeg with hd | rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hd (not_lt.mp hm))
      · simp
    rw [hzero]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hjm
    · exact absurd (hjm ▸ j.isLt) hm
    · rfl

private lemma mkM_readVec {F : Type} [Field F] (k : ℕ) (P : Polynomial F)
    (hm : P.Monic) (hdeg : P.natDegree = k) :
    Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (readVec k P i) * Polynomial.X ^ (i : ℕ) = P := by
  have hsub : (P - Polynomial.X ^ k).natDegree < k ∨ P - Polynomial.X ^ k = 0 := by
    by_cases h0 : P - Polynomial.X ^ k = 0
    · exact Or.inr h0
    · left
      have hlt : (P - Polynomial.X ^ k).degree < (k : WithBot ℕ) := by
        rw [← hdeg, ← Polynomial.degree_eq_natDegree hm.ne_zero]
        exact Polynomial.degree_sub_lt_left (by rw [hdeg, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hm.ne_zero, hdeg])
          hm.ne_zero (by rw [hm.leadingCoeff, Polynomial.leadingCoeff_X_pow])
      exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hlt
  have hk : 0 < k ∨ P - Polynomial.X ^ k = 0 := by
    by_cases hk0 : k = 0
    · subst hk0
      right
      rw [Polynomial.eq_one_of_monic_natDegree_zero hm hdeg, pow_zero, sub_self]
    · exact Or.inl (Nat.pos_of_ne_zero hk0)
  have hcoeff : ∀ i : Fin k, readVec k (P - Polynomial.X ^ k) i = readVec k P i := by
    intro i
    simp [readVec, Polynomial.coeff_X_pow, i.isLt.ne]
  have heq : (∑ i : Fin k, Polynomial.C (readVec k P i) * Polynomial.X ^ (i : ℕ)) =
      P - Polynomial.X ^ k := by
    calc (∑ i : Fin k, Polynomial.C (readVec k P i) * Polynomial.X ^ (i : ℕ))
        = ∑ i : Fin k, Polynomial.C (readVec k (P - Polynomial.X ^ k) i) * Polynomial.X ^ (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hcoeff i]
      _ = P - Polynomial.X ^ k := mkV_readVec k (P - Polynomial.X ^ k) hsub hk
  rw [heq]
  ring

private lemma mkM_inj {F : Type} [Field F] (k : ℕ) :
    Function.Injective (fun c : Fin k → F =>
      Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) := by
  intro c1 c2 heq
  ext i
  have hc := congrArg (fun P : Polynomial F => (P - Polynomial.X ^ k).coeff (i : ℕ)) heq
  simp only [add_sub_cancel_left, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    split_ifs with hji
    · exact absurd (Fin.ext hji.symm) hj
    · rfl
  · intro hmem; exact absurd (Finset.mem_univ i) hmem
  · intro j _ hj
    split_ifs with hji
    · exact absurd (Fin.ext hji.symm) hj
    · rfl
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma char_odd {F : Type} [Field F] [Fintype F] (h : Odd (Fintype.card F)) :
    ringChar F ≠ 2 := by
  intro he
  have : CharP F 2 := he ▸ ringChar.charP F
  obtain ⟨n, _, hn⟩ := FiniteField.card F 2
  have hd : 2 ∣ Fintype.card F := hn.symm ▸ dvd_pow_self _ n.ne_zero
  exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr hd)

private lemma char_int {F : Type} [Field F] [Fintype F] {x : F} {z : ℤ}
    (ho : Odd (Fintype.card F)) (hx : x ≠ 0) (hz : z ^ 2 = 1)
    (he : x ^ (Fintype.card F / 2) = (z : F)) : quadraticChar F x = z := by
  have hc := Ring.neg_one_ne_one_of_char_ne_two (char_odd ho)
  have hcast : ((quadraticChar F x : ℤ) : F) = (z : F) :=
    (quadraticChar_eq_pow_of_char_ne_two' (char_odd ho) x).trans he
  rcases quadraticChar_dichotomy hx with ha | ha <;>
    rcases sq_eq_one_iff.mp hz with hb | hb <;>
    rw [ha, hb] at hcast ⊢ <;> norm_num at hcast ⊢
  · exact hc hcast.symm
  · exact hc hcast

private lemma rotate_pow {F : Type} [Field F] {d q : ℕ} (x : F) (hq : x ^ (q ^ d) = x) (j : Fin d) :
    (x ^ (q ^ j.val)) ^ q = x ^ (q ^ (finRotate d j).val) := by
  rw [← pow_mul, ← pow_succ]
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    obtain ⟨j, hj⟩ := j
    by_cases h : j < d
    · rw [finRotate_of_lt h]
    · have he : j = d := by omega
      subst j
      rw [finRotate_last']
      simpa using hq

private lemma discr_basis {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [Module.Finite F E] (ho : Odd (Fintype.card F)) {d : ℕ}
    (b : Module.Basis (Fin d) F E) :
    quadraticChar F (Algebra.discr F b) = (-1 : ℤ) ^ (d - 1) := by
  have hd : Module.finrank F E = d := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hq : Fintype.card E = Fintype.card F ^ d := by
    rw [Module.card_eq_pow_finrank (K := F), hd]
  let M : Matrix (Fin d) (Fin d) E :=
    Matrix.of (fun i j => b i ^ (Fintype.card F ^ j.val))
  have htr : (algebraMap F E).mapMatrix (Algebra.traceMatrix F b) =
      M * M.transpose := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, FiniteField.algebraMap_trace_eq_sum_pow, hd, Nat.card_eq_fintype_card,
      Finset.sum_range, Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, mul_pow]
  have hsq : algebraMap F E (Algebra.discr F b) = M.det ^ 2 := by
    rw [Algebra.discr_def, RingHom.map_det, htr, Matrix.det_mul, Matrix.det_transpose, sq]
  have hne := Algebra.discr_not_zero_of_basis F b
  have hm : M.det ≠ 0 := by
    intro he
    exact (map_ne_zero_iff _ (algebraMap F E).injective).mpr hne
      (hsq.trans (by rw [he]; simp))
  let fr := (FiniteField.frobeniusAlgHom F E).toRingHom
  have hfr : fr.mapMatrix M = M.submatrix id (finRotate d) := by
    ext i j
    change (b i ^ (Fintype.card F ^ j.val)) ^ (Fintype.card F) =
      b i ^ (Fintype.card F ^ (finRotate d j).val)
    exact rotate_pow (b i) (by rw [← hq, FiniteField.pow_card]) j
  have hdet : M.det ^ (Fintype.card F) = (-1 : E) ^ (d - 1) * M.det := by
    change fr M.det = _
    rw [RingHom.map_det, hfr, Matrix.det_permute']
    simp
  apply char_int ho hne
  · rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
  apply (algebraMap F E).injective
  rw [map_pow, hsq, ← pow_mul, Nat.two_mul_odd_div_two (Nat.odd_iff.mp ho)]
  push_cast
  apply mul_right_cancel₀ hm
  rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
  exact hdet

private lemma resultant_norm {F E : Type} [Field F] [Fintype F] [Field E]
    [Algebra F E] [Module.Finite F E] (b : PowerBasis F E) (g : Polynomial F) :
    (minpoly F b.gen).resultant g = Algebra.norm F (aeval b.gen g) := by
  let L := AlgebraicClosure E
  let i := algebraMap F L
  let f := minpoly F b.gen
  have hm : f.Monic := minpoly.monic b.isIntegral_gen
  have hn : (f.map i).roots.Nodup :=
    Polynomial.nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable F b.gen))
  have hres : i (f.resultant g) = ((f.map i).roots.map (fun y => (g.map i).eval y)).prod := by
    have he := Polynomial.resultant_eq_prod_eval (f.map i) (g.map i) g.natDegree
      (Polynomial.natDegree_map i).le (IsAlgClosed.splits _)
    rw [Polynomial.natDegree_map, (hm.map i).leadingCoeff, one_pow, one_mul,
      Polynomial.resultant_map_map] at he
    exact he
  apply i.injective
  rw [hres, ← Finset.prod_mk _ hn, Algebra.norm_eq_prod_embeddings F L]
  symm
  refine Finset.prod_bij (fun σ _ => σ b.gen) ?_ ?_ ?_ ?_
  · intro σ _
    rw [Finset.mem_mk, Polynomial.mem_roots (hm.map i).ne_zero, Polynomial.IsRoot.def]
    rw [Polynomial.eval_map_algebraMap, aeval_algHom_apply]
    simp [f]
  · intro σ _ τ _ he
    exact b.algHom_ext he
  · intro y hy
    rw [Finset.mem_mk, Polynomial.mem_roots (hm.map i).ne_zero, Polynomial.IsRoot.def] at hy
    rw [Polynomial.eval_map_algebraMap] at hy
    exact ⟨b.lift y hy, Finset.mem_univ _, b.lift_gen y hy⟩
  · intro σ _
    rw [Polynomial.eval_map_algebraMap, aeval_algHom_apply]

private lemma res_degree {F : Type} [Field F] {f : Polynomial F} (hf : f.Monic) (g : Polynomial F)
    {k : ℕ} (hk : g.natDegree ≤ k) : f.resultant g f.natDegree k = f.resultant g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl, hf.coeff_natDegree, one_pow, one_mul]

private lemma res_congr {F : Type} [Field F] {f g h : Polynomial F} (hf : f.Monic)
    (he : f ∣ g - h) : f.resultant g = f.resultant h := by
  obtain ⟨u, hu⟩ := he
  have heq : g = h + f * u := by rw [← hu]; ring
  let k := g.natDegree + h.natDegree + (u.natDegree + f.natDegree)
  rw [← res_degree hf g (show g.natDegree ≤ k by unfold k; omega),
      ← res_degree hf h (show h.natDegree ≤ k by unfold k; omega)]
  exact (congrArg (fun r => f.resultant r f.natDegree k) heq).trans
    (Polynomial.resultant_add_mul_right _ _ _ _ _ (by unfold k; omega) le_rfl)

private lemma res_mul {F : Type} [Field F] {f : Polynomial F} (hf : f.Monic) (g h : Polynomial F) :
    f.resultant (g * h) = f.resultant g * f.resultant h := by
  rw [← res_degree hf (g * h) (Polynomial.natDegree_mul_le),
    Polynomial.resultant_mul_right _ _ _ _ le_rfl]

private def eps (F : Type) [Field F] (n : ℕ) : F := (-1 : F) ^ (n * (n - 1) / 2)

private lemma eps_sq (F : Type) [Field F] (n : ℕ) : eps F n * eps F n = 1 := by
  rw [← sq, eps, ← pow_mul, mul_comm, pow_mul]; simp

private lemma eps_add (F : Type) [Field F] (a b : ℕ) :
    eps F (a + b) = eps F a * eps F b * (-1 : F) ^ (a * b) := by
  unfold eps
  rw [← pow_add, ← pow_add]
  congr 1
  have hu (c : ℕ) : c * (c - 1) + c = c * c := by
    cases c with
    | zero => simp
    | succ c => simp only [Nat.add_sub_cancel]; ring
  have h : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
    nlinarith [hu a, hu b, hu (a + b)]
  obtain ⟨u, hu⟩ := Nat.even_mul_pred_self a
  obtain ⟨v, hv⟩ := Nat.even_mul_pred_self b
  omega

private lemma res_deriv {F : Type} [Field F] {f : Polynomial F} (hf : f.Monic) :
    f.resultant f.derivative = eps F f.natDegree * f.discr := by
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hf hn]
    have h : Polynomial.discr (1 : Polynomial F) = 1 := by simpa using (Polynomial.discr_C (1 : F))
    simp [eps, h]
  rw [← res_degree hf f.derivative (Polynomial.natDegree_derivative_le f),
    Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)),
    hf.leadingCoeff, mul_one]
  rfl

private lemma discr_res {F : Type} [Field F] {f : Polynomial F} (hf : f.Monic) :
    f.discr = eps F f.natDegree * f.resultant f.derivative := by
  rw [res_deriv hf, ← mul_assoc, eps_sq, one_mul]

private lemma discr_mul {F : Type} [Field F] {f g : Polynomial F} (hf : f.Monic) (hg : g.Monic) :
    (f * g).discr = f.discr * g.discr * f.resultant g ^ 2 := by
  have hr : (f * g).resultant (f * g).derivative =
      f.resultant (f.derivative * g) * g.resultant (f * g.derivative) := by
    rw [Polynomial.natDegree_mul hf.ne_zero hg.ne_zero, Polynomial.resultant_mul_left _ _ _ _ le_rfl]
    congr 1
    · apply res_congr hf
      rw [Polynomial.derivative_mul, add_sub_cancel_left]
      exact dvd_mul_right _ _
    · apply res_congr hg
      rw [Polynomial.derivative_mul, add_sub_cancel_right]
      exact dvd_mul_left _ _
  rw [discr_res (hf.mul hg), hr, Polynomial.natDegree_mul hf.ne_zero hg.ne_zero, eps_add,
    res_mul hf, res_mul hg, Polynomial.resultant_comm g f, mul_comm g.natDegree f.natDegree,
    discr_res hf, discr_res hg]
  have hn : ((-1 : F) ^ (f.natDegree * g.natDegree)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination eps F f.natDegree * eps F g.natDegree * f.resultant f.derivative *
    g.resultant g.derivative * f.resultant g ^ 2 * hn

private lemma minpoly_pb {F : Type} [Field F] {P : Polynomial F} (hm : P.Monic) :
    minpoly F (AdjoinRoot.powerBasis' hm).gen = P := by
  rw [AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hm.ne_zero,
    hm.leadingCoeff, inv_one, map_one, mul_one]

private lemma prime_discr {F : Type} [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    {P : Polynomial F} (hm : P.Monic) (hi : Irreducible P) :
    quadraticChar F P.discr = (-1 : ℤ) ^ (P.natDegree - 1) := by
  have : Fact (Irreducible P) := ⟨hi⟩
  have : Module.Finite F (AdjoinRoot P) := hm.finite_adjoinRoot
  have : Finite (AdjoinRoot P) := Module.finite_of_finite F
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have he := discr_basis ho (AdjoinRoot.powerBasis' hm).basis
  rw [Algebra.discr_powerBasis_eq_norm, PowerBasis.finrank, AdjoinRoot.powerBasis'_dim,
    ← resultant_norm, minpoly_pb hm] at he
  rw [discr_res hm]
  exact he

private lemma exists_monic_irreducible_dvd {F : Type} [Field F] {f : Polynomial F}
    (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) :
    ∃ P : Polynomial F, P.Monic ∧ Irreducible P ∧ P ∣ f := by
  have hnu : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨Q, hQ_irr, hQ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf.ne_zero
  refine ⟨normalize Q, Polynomial.monic_normalize hQ_irr.ne_zero,
    (associated_normalize Q).irreducible hQ_irr, normalize_dvd_iff.mpr hQ_dvd⟩

private lemma pellet {F : Type} [Field F] [Fintype F] (ho : Odd (Fintype.card F))
    (f : Polynomial F) (hf : f.Monic) :
    UniqueFactorizationMonoid.moebius f = (-1 : ℤ) ^ f.natDegree * quadraticChar F f.discr := by
  induction en : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hn : n = 0
    · have he := Polynomial.eq_one_of_monic_natDegree_zero hf (en.trans hn)
      have hd : Polynomial.discr (1 : Polynomial F) = 1 := by
        simpa using (Polynomial.discr_C (1 : F))
      simp [he, hn, hd]
    obtain ⟨P, hm, hi, g, rfl⟩ := exists_monic_irreducible_dvd hf (by omega)
    have hg : g.Monic := hm.of_mul_monic_left hf
    have hn' : 1 ≤ P.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr hi.degree_pos
    have he := Polynomial.natDegree_mul hm.ne_zero hg.ne_zero
    rw [he] at en
    have hrec := ih g.natDegree (by omega) g hg rfl
    rw [discr_mul hm hg]
    by_cases hc : IsCoprime P g
    · have hmu : UniqueFactorizationMonoid.moebius (P * g) =
          UniqueFactorizationMonoid.moebius P * UniqueFactorizationMonoid.moebius g :=
        hc.isRelPrime.moebius_mul
      have hmuP : UniqueFactorizationMonoid.moebius P = -1 := hi.moebius_eq
      rw [hmu, hmuP, map_mul, map_mul,
        quadraticChar_sq_one' (Polynomial.resultant_ne_zero P g hc), mul_one,
        prime_discr ho hm hi, ← en, pow_add, hrec]
      have hsign : (-1 : ℤ) ^ P.natDegree * (-1 : ℤ) ^ (P.natDegree - 1) = -1 := by
        rw [← pow_add, show P.natDegree + (P.natDegree - 1) =
          2 * (P.natDegree - 1) + 1 by omega, pow_succ, pow_mul]
        simp
      linear_combination - (-1 : ℤ) ^ g.natDegree * quadraticChar F g.discr * hsign
    · have hz : P.resultant g = 0 := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hm.ne_zero, hc⟩
      have hPdvdg : P ∣ g := by_contra fun hnd => hc (hi.coprime_iff_not_dvd.mpr hnd)
      have hsqdvd : P * P ∣ P * g := mul_dvd_mul_left P hPdvdg
      have hnsq : ¬ Squarefree (P * g) := fun h => hi.not_isUnit (h P hsqdvd)
      have hmu0 : UniqueFactorizationMonoid.moebius (P * g) = 0 :=
        UniqueFactorizationMonoid.moebius_of_not_squarefree hnsq
      simp [hmu0, hz]

private lemma quadraticChar_eq_D {F : Type} [Field F] [Fintype F] (x : F) :
    (quadraticChar F x : ℝ) = if x = 0 then (0 : ℝ) else if IsSquare x then 1 else -1 := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hx h))]
    by_cases hsq : IsSquare x
    · have hq : quadraticChar F x = 1 := (quadraticChar_one_iff_isSquare hx).mpr hsq
      simp [hq, hsq]
    · have hq : quadraticChar F x = -1 := by
        rcases quadraticChar_dichotomy hx with h1 | h1
        · exact absurd ((quadraticChar_one_iff_isSquare hx).mp h1) hsq
        · exact h1
      simp [hq, hsq]

end

end Conjectures.TwinPrimes.OddmarkPelletFibersAux

open Finset Polynomial Classical Conjectures.TwinPrimes.OddmarkPelletFibersAux

theorem Conjectures.TwinPrimes.OddmarkPelletFibers : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let D := fun Y : Polynomial F =>
        if Y.discr = 0 then (0 : ℝ) else if IsSquare Y.discr then 1 else -1
      ∀ (N m : ℕ) (g a : Polynomial F),
        2 ≤ m → m ≤ N → g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes : ℝ := ∑ Y : Fin N → F, if g ∣ mkM N Y - a then (mu (mkM N Y) : ℝ) else 0
        let totCop : ℝ := ∑ Y : Fin N → F, if IsCoprime (mkM N Y) g then (mu (mkM N Y) : ℝ) else 0
        let fiber := ∑ X : Fin (N-m) → F, D ((a %ₘ g) + g * mkM _ X)
        let bulk := ∑ Y : Fin N → F, if IsCoprime (mkM _ Y) g then D (mkM _ Y) else 0
        atRes - totCop / phi = (-1 : ℝ)^N * (fiber - bulk / phi)) := by
  intro F _ _ ho _q mkV mkM mu D N m g a hm hmN hgMonic _hgSq hgDeg _hacop phi atRes totCop fiber bulk
  have hpel : ∀ (k : ℕ) (c : Fin k → F), (mu (mkM k c) : ℝ) = (-1 : ℝ) ^ k * D (mkM k c) := by
    intro k c
    obtain ⟨hmon, hdeg⟩ := mkM_spec k c
    have hp := congrArg (Int.cast : ℤ → ℝ) (pellet ho (mkM k c) hmon)
    push_cast at hp
    rw [hdeg, quadraticChar_eq_D] at hp
    exact hp
  have htot : totCop = (-1 : ℝ) ^ N * bulk := by
    dsimp only [totCop, bulk]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    split_ifs with hcop
    · exact hpel N Y
    · simp
  have hg_ne_one : g ≠ 1 := by
    intro h1
    rw [h1, Polynomial.natDegree_one] at hgDeg
    omega
  have ha_deg : (a %ₘ g).natDegree < m := by
    rw [← hgDeg]
    exact Polynomial.natDegree_modByMonic_lt a hgMonic hg_ne_one
  have hfiber_eq :
      (∑ Y : Fin N → F, if g ∣ mkM N Y - a then D (mkM N Y) else 0) = fiber := by
    dsimp only [fiber]
    rw [← Finset.sum_filter]
    symm
    have hX_prop : ∀ X : Fin (N - m) → F,
        (a %ₘ g + g * mkM (N - m) X).Monic ∧
        (a %ₘ g + g * mkM (N - m) X).natDegree = N := by
      intro X
      obtain ⟨hX, hdX⟩ := mkM_spec (N - m) X
      have h1M : (g * mkM (N - m) X).Monic := hgMonic.mul hX
      have h1D : (g * mkM (N - m) X).natDegree = N := by
        rw [Polynomial.natDegree_mul hgMonic.ne_zero hX.ne_zero, hgDeg, hdX]
        omega
      have hlt : (a %ₘ g).degree < (g * mkM (N - m) X).degree := by
        by_cases h0 : a %ₘ g = 0
        · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree h1M.ne_zero, h1D]
          exact WithBot.bot_lt_coe N
        · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree h1M.ne_zero, h1D]
          exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le ha_deg hmN)
      exact ⟨h1M.add_of_right hlt, by rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, h1D]⟩
    refine Finset.sum_bij
      (fun X _ => readVec N (a %ₘ g + g * mkM (N - m) X)) ?_ ?_ ?_ ?_
    · intro X _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      obtain ⟨hmX, hdX⟩ := hX_prop X
      rw [show mkM N (readVec N (a %ₘ g + g * mkM (N - m) X)) =
        Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (readVec N (a %ₘ g + g * mkM (N - m) X) i) * Polynomial.X ^ (i : ℕ) from rfl]
      rw [mkM_readVec N _ hmX hdX]
      have heq : a %ₘ g + g * mkM (N - m) X - a = g * (mkM (N - m) X - a /ₘ g) := by
        have hdiv := Polynomial.modByMonic_add_div a g
        linear_combination hdiv
      rw [heq]
      exact dvd_mul_right g _
    · intro X1 _ X2 _ heq
      obtain ⟨hm1, hd1⟩ := hX_prop X1
      obtain ⟨hm2, hd2⟩ := hX_prop X2
      have hpoly := congrArg (mkM N) heq
      change Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (readVec N _ i) * Polynomial.X ^ (i : ℕ) =
          Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (readVec N _ i) * Polynomial.X ^ (i : ℕ) at hpoly
      rw [mkM_readVec N _ hm1 hd1, mkM_readVec N _ hm2 hd2] at hpoly
      have hmul : g * mkM (N - m) X1 = g * mkM (N - m) X2 := add_left_cancel hpoly
      exact mkM_inj (N - m) (mul_left_cancel₀ hgMonic.ne_zero hmul)
    · intro Y hY
      rw [Finset.mem_filter] at hY
      rcases hY with ⟨_, hdvd⟩
      have hdvd_rem : g ∣ mkM N Y - a %ₘ g := by
        have heq : mkM N Y - a %ₘ g = (mkM N Y - a) + g * (a /ₘ g) := by
          have hdiv := Polynomial.modByMonic_add_div a g
          linear_combination -hdiv
        rw [heq]
        exact dvd_add hdvd (dvd_mul_right g _)
      let Q := (mkM N Y - a %ₘ g) /ₘ g
      have hQ_eq : g * Q = mkM N Y - a %ₘ g := by
        have hdiv := Polynomial.modByMonic_add_div (mkM N Y - a %ₘ g) g
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hgMonic).mpr hdvd_rem, zero_add] at hdiv
        exact hdiv
      obtain ⟨hMY, hdMY⟩ := mkM_spec N Y
      have hlt_a : (a %ₘ g).degree < (mkM N Y).degree := by
        by_cases h0 : a %ₘ g = 0
        · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hMY.ne_zero, hdMY]
          exact WithBot.bot_lt_coe N
        · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hMY.ne_zero, hdMY]
          exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le ha_deg hmN)
      have hsub_mon : (mkM N Y - a %ₘ g).Monic := hMY.sub_of_left hlt_a
      have hsub_deg : (mkM N Y - a %ₘ g).natDegree = N := by
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_degree_lt
          (by simpa [Polynomial.degree_neg] using hlt_a), hdMY]
      have hQ_mon : Q.Monic := hgMonic.of_mul_monic_left (hQ_eq.symm ▸ hsub_mon)
      have hQ_deg : Q.natDegree = N - m := by
        have hd := congrArg Polynomial.natDegree hQ_eq
        rw [Polynomial.natDegree_mul hgMonic.ne_zero hQ_mon.ne_zero, hgDeg, hsub_deg] at hd
        omega
      refine ⟨readVec (N - m) Q, Finset.mem_univ _, ?_⟩
      apply mkM_inj N
      have hmkQ : mkM (N - m) (readVec (N - m) Q) = Q := mkM_readVec (N - m) Q hQ_mon hQ_deg
      change mkM N (readVec N (a %ₘ g + g * mkM (N - m) (readVec (N - m) Q))) = mkM N Y
      rw [hmkQ, hQ_eq]
      have heq_add : a %ₘ g + (mkM N Y - a %ₘ g) = mkM N Y := by ring
      have hm_add : (a %ₘ g + (mkM N Y - a %ₘ g)).Monic := heq_add.symm ▸ hMY
      have hd_add : (a %ₘ g + (mkM N Y - a %ₘ g)).natDegree = N := heq_add.symm ▸ hdMY
      rw [show (mkM N (readVec N (a %ₘ g + (mkM N Y - a %ₘ g)))) =
        Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (readVec N (a %ₘ g + (mkM N Y - a %ₘ g)) i) * Polynomial.X ^ (i : ℕ) from rfl]
      rw [mkM_readVec N _ hm_add hd_add, heq_add]
    · intro X _
      have h1 : (g * mkM (N - m) X).Monic ∧ (g * mkM (N - m) X).natDegree = N := by
        obtain ⟨hX, hdX⟩ := mkM_spec (N - m) X
        refine ⟨hgMonic.mul hX, ?_⟩
        rw [Polynomial.natDegree_mul hgMonic.ne_zero hX.ne_zero, hgDeg, hdX]
        omega
      have hlt1 : (a %ₘ g).degree < (g * mkM (N - m) X).degree := by
        by_cases h0 : a %ₘ g = 0
        · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree h1.1.ne_zero, h1.2]
          exact WithBot.bot_lt_coe N
        · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree h1.1.ne_zero, h1.2]
          exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le ha_deg hmN)
      have hm1 : (a %ₘ g + g * mkM (N - m) X).Monic := h1.1.add_of_right hlt1
      have hd1 : (a %ₘ g + g * mkM (N - m) X).natDegree = N := by
        rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt1, h1.2]
      change D (a %ₘ g + g * mkM (N - m) X) = D (mkM N (readVec N (a %ₘ g + g * mkM (N - m) X)))
      rw [show mkM N (readVec N (a %ₘ g + g * mkM (N - m) X)) =
        Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (readVec N (a %ₘ g + g * mkM (N - m) X) i) * Polynomial.X ^ (i : ℕ) from rfl]
      rw [mkM_readVec N _ hm1 hd1]
  have hat : atRes = (-1 : ℝ) ^ N * fiber := by
    dsimp only [atRes]
    rw [← hfiber_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    split_ifs with hdvd
    · exact hpel N Y
    · simp
  rw [hat, htot]
  ring
