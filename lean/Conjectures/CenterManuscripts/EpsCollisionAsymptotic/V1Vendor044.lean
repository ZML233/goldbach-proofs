import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor043

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.GraphTesting =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.GraphTesting with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real DirectedSpectral WithLp
open scoped Classical
noncomputable section
variable (G : Stage2Graph.Data)

def testVector (t : ℕ) (f : ℕ → ℂ) : EuclideanSpace ℂ (Fin G.M) := toLp 2 fun i =>
  let n := blockSite t i.val
  if i ∈ G.projectedSites t ∧ (degree G.Q n : ℝ) ≤ 400 * log G.L then
    (sqrt (G.siteWeight n) : ℂ) * f n else 0

private theorem test_fixed (t : ℕ) (f : ℕ → ℂ) :
    cutoffOp (G.projectedSites t) (G.testVector t f) = G.testVector t f := by
  apply ofLp_injective
  funext i
  change (cutoffOp _ _ i) = _
  rw [cutoffOp_apply]
  by_cases h : i ∈ G.projectedSites t <;> simp [h,testVector]

theorem test_squared_sum (j : ℕ) (f : ℕ → ℂ) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1)
    (hweight : ∀ i : Fin G.M, let N := ⌊G.T j⌋₊
      (∑ t ∈ range N, let n : ℤ := blockSite t i.val
        if (degree G.Q n : ℝ) ≤ 400 * log G.L then G.siteWeight n else 0) ≤
          2 * (N : ℝ) * G.S) :
    ∑ t ∈ range ⌊G.T j⌋₊, ‖G.testVector t f‖^2 ≤ G.M * (2 * (⌊G.T j⌋₊ : ℝ) * G.S) := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : Fin G.M, 2 * (⌊G.T j⌋₊ : ℝ) * G.S := by
      apply sum_le_sum
      intro i _
      apply le_trans _ (hweight i)
      apply sum_le_sum
      intro t _
      let n := blockSite t i.val
      have hn : 0 < n := Nat.succ_pos _
      have hw : 0 ≤ G.siteWeight n := by unfold siteWeight; positivity
      by_cases hq : (degree G.Q n : ℝ) ≤ 400 * log G.L
      · by_cases hP : i ∈ G.projectedSites t
        · have hf' := pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2
          simpa [testVector,hP,← show n = blockSite t i.val from rfl,hq,
            norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
            mul_pow,sq_sqrt hw] using mul_le_mul_of_nonneg_left hf' hw
        · simpa [testVector,hP,← show n = blockSite t i.val from rfl,hq] using hw
      · simp [testVector,← show n = blockSite t i.val from rfl,hq]
    _ = _ := by simp

def forwardSum (j t : ℕ) (a : G.binPairs j → ℂ) :=
  ∑ e, a e • G.forwardEdge j t e

def forwardOp (j t : ℕ) (a : G.binPairs j → ℂ) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin G.M) (G.forwardSum j t a)

private theorem label_sum (j t : ℕ) (a : G.binPairs j → ℂ) (minus : Bool) :
    (∑ d, G.labelMatrix j t minus a d) =
      if minus then minusPart (G.forwardSum j t a) else plusPart (G.forwardSum j t a) := by
  unfold labelMatrix
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  cases minus <;> simp [forwardSum, plusPart, minusPart, Matrix.conjTranspose_sum,
    sum_add_distrib]
  rw [← Finset.smul_sum, sum_sub_distrib]

private theorem split_forward (j t : ℕ) (a : G.binPairs j → ℂ) :
    G.forwardOp j t a = (1/2 : ℂ) • ((∑ d, G.labelOp j t false a d) -
      Complex.I • ∑ d, G.labelOp j t true a d) := by
  let Φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin G.M)
  have h := congrArg Φ (reconstruct_directed (G.forwardSum j t a))
  simp only [labelOp,← map_sum,G.label_sum, Bool.false_eq_true, ↓reduceIte]
  simp only [map_smul, map_sub] at h
  convert h using 1
  rfl

private theorem test_compress (j t : ℕ) (minus : Bool) (a : G.binPairs j → ℂ) (f g : ℕ → ℂ) :
    inner ℂ (G.testVector t f) (G.compressedOp j t minus a (G.testVector t g)) =
    inner ℂ (G.testVector t f) ((∑ d, G.labelOp j t minus a d) (G.testVector t g)) := by
  simp only [compressedOp, mul_apply_eq_comp, G.test_fixed]
  have he := (cutoffOp_projection (G.projectedSites t)).isSelfAdjoint.isSymmetric
    (G.testVector t f) ((∑ d, G.labelOp j t minus a d) (G.testVector t g))
  exact he.symm.trans (congrArg (fun x => inner ℂ x _) (G.test_fixed t f))

theorem good_forward_test (j : ℕ) (a : G.binPairs j → ℂ) (f g : ℕ → ℂ)
    (s : Finset ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hok : ∀ t ∈ s, ∀ minus, ‖G.compressedOp j t minus a‖ ≤ B) :
    ‖∑ t ∈ s, inner ℂ (G.testVector t f) (G.forwardOp j t a (G.testVector t g))‖ ≤
      B * (sqrt (∑ t ∈ s, ‖G.testVector t f‖ ^ 2) * sqrt (∑ t ∈ s, ‖G.testVector t g‖^2)) := by
  let F (minus : Bool) := ∑ t ∈ s, inner ℂ (G.testVector t f)
    (G.compressedOp j t minus a (G.testVector t g))
  have bound minus := two_vector_block_test s (fun t => G.compressedOp j t minus a)
    (fun t => G.testVector t f) (fun t => G.testVector t g) hB (fun t ht => hok t ht minus)
  have heq : (∑ t ∈ s, inner ℂ (G.testVector t f) (G.forwardOp j t a (G.testVector t g))) =
      (1/2 : ℂ) * (F false - Complex.I * F true) := by
    simp only [F, G.test_compress, mul_sub, mul_sum, ← sum_sub_distrib, G.split_forward,
      smul_apply, sub_apply, inner_smul_right, inner_sub_right]
  rw [heq,norm_mul]
  have hs := norm_sub_le (F false) (Complex.I * F true)
  rw [norm_mul,Complex.norm_I,one_mul] at hs
  have hhalf : ‖(1/2 : ℂ)‖ = (1/2 : ℝ) := by norm_num
  rw [hhalf]
  linarith only [hs,show ‖F false‖ ≤ _ from bound false,show ‖F true‖ ≤ _ from bound true]

end
end AllScalesEPSElliott.Stage2Graph.Data

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.BlockCorrelation =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.BlockCorrelation with local module paths and explicit expressions.

namespace AllScalesEPSElliott.Stage2Graph.Data

open Finset Real WithLp DirectedSpectral
open scoped Classical
noncomputable section
variable (G : Stage2Graph.Data)

def retainedTerm (j : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) (n : ℕ) (e : ℕ × ℕ) : ℂ :=
  if G.keepPair j n e.1 e.2 then G.summand a f g n e.1 e.2 else 0

private theorem weighted_edge_test (j t : ℕ) (e : G.binPairs j) (i k : Fin G.M)
    (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :
    a e.val.1 e.val.2 * G.forwardEdge j t e i k * G.testVector t g k *
        star (G.testVector t (fun n => star (f n)) i) =
      if blockSite t k = G.arrival (blockSite t i) e.val.1 e.val.2 then
        (G.L : ℂ) * G.retainedTerm j a f g (blockSite t i) e.val else 0 := by
  let n := blockSite t i
  let n' := blockSite t k
  let d := e.val.1
  let q := e.val.2
  by_cases hend : n' = G.arrival n d q
  · have he : i ∈ G.projectedSites t ↔ (degree G.P n : ℝ) ≤ 6*G.W*G.J := by simp [projectedSites,n]
    have he' : k ∈ G.projectedSites t ↔ (degree G.P n' : ℝ) ≤ 6*G.W*G.J := by simp [projectedSites,n']
    have hk : G.keepPair j n d q ↔
        G.traceKeep j d n ∧ G.traceKeep j d n' ∧ i ∈ G.projectedSites t ∧ k ∈ G.projectedSites t := by
      simp only [keepPair,keep,← hend,he,he']
      tauto
    change a d q * (if n' = G.arrival n d q ∧ q ∣ n ∧ G.congruent n d q ∧
      G.traceKeep j d n ∧ G.traceKeep j d n' then
      ((G.L*u q*centered d n/sqrt (G.siteWeight n * G.siteWeight n') : ℝ) : ℂ) else 0) *
      (if k ∈ G.projectedSites t ∧ (degree G.Q n' : ℝ) ≤ 400*log G.L then
        (sqrt (G.siteWeight n') : ℂ)*g n' else 0) *
      star (if i ∈ G.projectedSites t ∧ (degree G.Q n : ℝ) ≤ 400*log G.L then
        (sqrt (G.siteWeight n) : ℂ)*star (f n) else 0) =
      if n' = G.arrival n d q then (G.L : ℂ) * (if G.keepPair j n d q then
        (if q ∣ n ∧ G.congruent n d q then ((u q*centered d n : ℝ):ℂ) * a d q * f n *
          g (G.arrival n d q) else 0) else 0) else 0
    simp only [hend, true_and, ↓reduceIte, hk] at *
    by_cases hd : q ∣ n
    · by_cases hcon : G.congruent n d q
      · by_cases h0 : G.traceKeep j d n
        · by_cases h1 : G.traceKeep j d (G.arrival n d q)
          · by_cases hP : i ∈ G.projectedSites t
            · by_cases hP' : k ∈ G.projectedSites t
              · have wpos (x : ℤ) : 0 < G.siteWeight x := by unfold siteWeight; positivity
                simp only [hd,hcon,h0,h1,hP,hP',h0.1,h1.1,and_self,↓reduceIte,
                  sqrt_mul (wpos _).le,Complex.ofReal_div,Complex.ofReal_mul,map_mul,
                  Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
                have nz (x : ℤ) : (sqrt (G.siteWeight x) : ℂ) ≠ 0 := by
                  exact_mod_cast (sqrt_pos.mpr (wpos x)).ne'
                field_simp [nz]
              · simp [hP']
            · simp [hP]
          · simp [h1]
        · simp [h0]
      · simp [hcon]
    · simp [hd]
  · change a d q * (if n' = G.arrival n d q ∧ _ then _ else _) * _ * _ =
      if n' = G.arrival n d q then _ else _
    simp [hend]

def blockForm (j t : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :=
  inner ℂ (G.testVector t fun n => star (f n)) (G.forwardOp j t
    (fun e => a e.val.1 e.val.2) (G.testVector t g))

theorem blockForm_edges (j t : ℕ) (a : ℕ → ℕ → ℂ) (f g : ℕ → ℂ) :
    G.blockForm j t a f g =
      (G.L : ℂ) * ∑ i : Fin G.M, ∑ e ∈ G.binPairs j,
        if G.arrival (blockSite t i) e.1 e.2 ∈ stridedBlock t G.M 1 then
          G.retainedTerm j a f g (blockSite t i) e else 0 := by
  unfold blockForm forwardOp
  rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM]
  simp only [dotProduct,Matrix.mulVec,forwardSum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    dotProduct,Finset.sum_mul,Pi.star_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  conv_rhs => rw [← sum_coe_sort (G.binPairs j)]
  apply sum_congr rfl
  intro e _
  change (∑ k, a _ _ * G.forwardEdge j t e i k * _ * _) = _
  simp_rw [G.weighted_edge_test j t e i _ a f g]
  let v := G.arrival (blockSite t i.val) e.val.1 e.val.2
  have hv : v ∈ stridedBlock t G.M 1 ↔ ∃ k : Fin G.M, blockSite t k.val = v := by
    simp only [stridedBlock,mem_image,mem_Icc,mul_one]
    constructor
    · rintro ⟨k,⟨h1,h2⟩,hk⟩
      refine ⟨⟨k-1,by omega⟩,?_⟩
      dsimp [blockSite]
      omega
    · rintro ⟨k,hk⟩
      exact ⟨k+1,⟨by omega,by omega⟩,by simpa [blockSite,Nat.add_assoc] using hk⟩
  by_cases hmem : v ∈ stridedBlock t G.M 1
  · obtain ⟨k,hk⟩ := hv.mp hmem
    rw [ite_eq_left hmem, sum_eq_single k]
    · rw [ite_eq_left hk]
    · intro i' _ hi
      apply ite_eq_right
      intro he
      have heq : blockSite t i'.val = blockSite t k.val := he.trans hk.symm
      exact hi (Fin.ext (by dsimp [blockSite] at heq; omega))
    · simp
  · rw [ite_eq_right hmem,mul_zero]
    exact sum_eq_zero fun k _ => ite_eq_right fun hk => hmem (hv.mpr ⟨k,hk⟩)

end
end AllScalesEPSElliott.Stage2Graph.Data
