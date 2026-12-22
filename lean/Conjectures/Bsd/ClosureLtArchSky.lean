import Mathlib
open MeasureTheory
open scoped ComplexConjugate
namespace KernelSections

variable {X T : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] [TopologicalSpace T] [CompactSpace T]

-- A continuous functional killing the kernel sections also kills every sample.
-- First test it against point evaluations, then integrate against its own conjugate.
lemma recover (μ : Measure X) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (F : X → C(T, ℂ)) (hF : Continuous F) {M : ℝ} (b : ∀ x, ‖F x‖ ≤ M)
    (A : Submodule ℂ C(T, ℂ)) (hA : IsClosed (A : Set C(T, ℂ)))
    (mem : ∀ y : T, ∃ g ∈ A, ∀ t, (∫ x, star (F x y) * F x t ∂μ) = g t)
    (x₀ : X) : F x₀ ∈ A := by
  classical
  let : IsClosed (A : Set C(T, ℂ)) := hA
  by_contra hc
  have hn : A.mkQL (F x₀) ≠ 0 := by
    exact fun h => hc ((Submodule.Quotient.mk_eq_zero A).mp h)
  obtain ⟨q, _, hq⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hn)
  let L : C(T, ℂ) →L[ℂ] ℂ := q.comp A.mkQL
  have int (p : C(T, ℂ) →L[ℂ] ℂ) :
      Integrable (fun x => conj (p (F x)) • F x) μ := by
    refine Integrable.of_bound ((p.continuous.comp hF).star.smul hF).aestronglyMeasurable
      (‖p‖ * M * M) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_smul, Complex.norm_conj]
    exact mul_le_mul ((p.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b x) (norm_nonneg _)))
      (b x) (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (b x)))
  let e (t : T) : C(T, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ t
  have vanish (y : T) : (∫ x, conj (F x y) * L (F x) ∂μ) = 0 := by
    obtain ⟨g, hg, he⟩ := mem y
    have hv : (∫ x, conj (e y (F x)) • F x ∂μ) = g := by
      ext t : 1
      change e t (∫ x, conj (e y (F x)) • F x ∂μ) = _
      rw [← (e t).integral_comp_comm (int (e y))]
      exact he t
    have hl : L g = 0 := by
      have z : A.mkQL g = 0 := (Submodule.Quotient.mk_eq_zero A).mpr hg
      exact (congrArg q z).trans (map_zero q)
    rw [← hv, ← L.integral_comp_comm (int (e y))] at hl
    simpa only [map_smul, smul_eq_mul, e, ContinuousMap.evalCLM_apply] using hl
  have hz : (∫ x, conj (L (F x)) • F x ∂μ) = 0 := by
    ext t : 1
    change e t (∫ x, conj (L (F x)) • F x ∂μ) = 0
    rw [← (e t).integral_comp_comm (int L)]
    have hr := congrArg (conj : ℂ → ℂ) (vanish t)
    rw [← integral_conj] at hr
    simp only [map_mul, starRingEnd_self_apply, map_zero] at hr
    simpa only [map_smul, smul_eq_mul, e, ContinuousMap.evalCLM_apply, mul_comm] using hr
  have hf := congrArg L hz
  rw [← L.integral_comp_comm (int L), map_zero] at hf
  simp only [map_smul, smul_eq_mul, Complex.conj_mul', ← Complex.ofReal_pow] at hf
  have hreal : (∫ x, ‖L (F x)‖ ^ 2 ∂μ) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero]
    exact (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun x => ‖L (F x)‖ ^ 2)).symm.trans hf
  have cont : Continuous (fun x => ‖L (F x)‖ ^ 2) := (L.continuous.comp hF).norm.pow 2
  have hi : Integrable (fun x => ‖L (F x)‖ ^ 2) μ := by
    refine Integrable.of_bound cont.aestronglyMeasurable ((‖L‖ * M) ^ 2)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b x) (norm_nonneg _))) _
  have hall := (cont.ae_eq_iff_eq μ continuous_zero).mp
    ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hreal)
  have hv : L (F x₀) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hall x₀))
  exact hn (norm_eq_zero.mp (Complex.ofReal_eq_zero.mp (hq.symm.trans hv)))
end KernelSections

open MeasureTheory Filter
namespace KernelSections
open scoped Classical

noncomputable def lift (k : Set ℂ) (f : C(k,ℂ)) (z : ℂ) : ℂ :=
  if h : z ∈ k then f ⟨z,h⟩ else 0

lemma lift_eq {k : Set ℂ} (f : C(k,ℂ)) {z : ℂ} (h : z ∈ k) :
    lift k f z = f ⟨z,h⟩ := dite_eq_left h

-- On a compact disk the restrictions holomorphic in its interior form a
-- closed subspace. The extension outside the closed disk is immaterial.
noncomputable def analyticSpace (k u : Set ℂ) (h : u ⊆ k) : Submodule ℂ C(k,ℂ) := by
  refine Submodule.ofLinearComb {f | DifferentiableOn ℂ (lift k f) u} ⟨0, ?_⟩ ?_
  · exact (differentiableOn_const (c := (0:ℂ))).congr fun _ hz => lift_eq _ (h hz)
  · intro f hf g hg a b
    change DifferentiableOn ℂ (lift k f) u at hf
    change DifferentiableOn ℂ (lift k g) u at hg
    refine ((hf.const_smul a).add (hg.const_smul b)).congr fun z hz => ?_
    simp only [Pi.add_apply, Pi.smul_apply, lift_eq _ (h hz), ContinuousMap.add_apply,
      ContinuousMap.smul_apply]

lemma closed (k u : Set ℂ) [CompactSpace k] (h : u ⊆ k) (op : IsOpen u) :
    IsClosed (analyticSpace k u h : Set C(k,ℂ)) := by
  apply IsSeqClosed.isClosed
  intro f g hf hg
  have tt : TendstoUniformlyOn (fun i => lift k (f i)) (lift k g) atTop u := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hg ε hε] with i hi z hz
    rw [dist_comm, lift_eq _ (h hz), lift_eq _ (h hz)]
    exact (ContinuousMap.dist_apply_le_dist (⟨z,h hz⟩ : k)).trans_lt hi
  exact tt.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hf) op

lemma along {X T Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [TopologicalSpace T] [CompactSpace T] [TopologicalSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    (F : X → Y → ℂ) (cf : Continuous (Function.uncurry F))
    (bd : ∀ k : Set Y, IsCompact k → ∃ C : ℝ, ∀ x y, y ∈ k → ‖F x y‖ ≤ C)
    (d : T → Y) (cd : Continuous d)
    (A : Submodule ℂ C(T, ℂ)) (hA : IsClosed (A : Set C(T, ℂ)))
    (mem : ∀ y : T, ∃ g ∈ A, ∀ t, (∫ x, star (F x (d y)) * F x (d t) ∂μ) = g t)
    (x₀ : X) : (⟨fun t => F x₀ (d t), cf.comp (continuous_const.prodMk cd)⟩ : C(T,ℂ)) ∈ A := by
  let f : C(X × T,ℂ) := ⟨fun p => F p.1 (d p.2), cf.comp
    (continuous_fst.prodMk (cd.comp continuous_snd))⟩
  obtain ⟨M, hM⟩ := bd (Set.range d) (isCompact_range cd)
  apply recover μ f.curry f.curry.continuous (M := |M|) _ A hA mem x₀
  intro x
  exact (ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun t =>
    (hM x _ (Set.mem_range_self t)).trans (le_abs_self _)
end KernelSections

open MeasureTheory
namespace KernelSections
-- Work on closed disks to obtain holomorphy, and on Bool to identify each fibre.
theorem general : ∀ {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
            [SecondCountableTopology X] [TopologicalSpace Y] (μ : MeasureTheory.Measure X)
            [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.Measure.IsOpenPosMeasure μ]
            (q : Y → ℂ) (s : {z : ℂ // 0 < z.im} → Y)
            (hq : ∀ y : Y, 0 < (q y).im) (cq : Continuous q) (cs : Continuous s)
            (e : ∀ z : {z : ℂ // 0 < z.im}, q (s z) = (z : ℂ))
            (F : X → Y → ℂ) (cf : Continuous (Function.uncurry F))
            (bd : ∀ k : Set Y, IsCompact k → ∃ C : ℝ, ∀ (x : X) (y : Y), y ∈ k → ‖F x y‖ ≤ C)
            (hg : ∀ y : Y, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z : ℂ | 0 < z.im} ∧
              ∀ t : Y, (∫ x, star (F x y) * F x t ∂μ) = g (q t))
            (x : X),
            ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z : ℂ | 0 < z.im} ∧ ∀ y : Y, F x y = g (q y) := by
  classical
  intro X Y _ _ _ _ _ μ _ _ q s hq _cq cs e F cf bd hg x
  let U := {z : ℂ | 0 < z.im}
  let G (z : ℂ) := if hz : z ∈ U then F x (s ⟨z,hz⟩) else 0
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
    obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hz)
    let k := Metric.closedBall z r
    let u := Metric.ball z r
    have : CompactSpace k := isCompact_iff_compactSpace.mp (isCompact_closedBall z r)
    let d : k → Y := fun w => s ⟨w.val, sub w.property⟩
    have cd : Continuous d := cs.comp (continuous_subtype_val.subtype_mk _)
    have h : u ⊆ k := Metric.ball_subset_closedBall
    let A := analyticSpace k u h
    have mem (y : k) : ∃ g ∈ A, ∀ t : k, (∫ v, star (F v (d y)) * F v (d t) ∂μ) = g t := by
      obtain ⟨g,hg',he⟩ := hg (d y)
      refine ⟨⟨fun t => g t, hg'.continuousOn.comp_continuous continuous_subtype_val
        (fun w => sub w.property)⟩, ?_, fun t => ?_⟩
      · refine (hg'.mono (h.trans sub)).congr (fun w hw => ?_)
        exact lift_eq _ (h hw)
      · rw [he]
        dsimp only [d]
        rw [e]
        rfl
    have res := along μ F cf bd d cd A (closed k u h Metric.isOpen_ball) mem x
    have hres : DifferentiableOn ℂ G u := by
      change DifferentiableOn ℂ (lift _ _) u at res
      refine res.congr fun w hw => ?_
      rw [lift_eq _ (h hw)]
      exact dite_eq_left (sub (h hw))
    exact (hres.differentiableAt (Metric.ball_mem_nhds z hr)).differentiableWithinAt
  · intro y
    let w := s ⟨q y,hq y⟩
    let d : Bool → Y := fun b => if b then y else w
    let L : C(Bool,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ true - ContinuousMap.evalCLM ℂ false
    have mem (v : Bool) : ∃ g ∈ LinearMap.ker L.toLinearMap,
        ∀ t : Bool, (∫ a, star (F a (d v)) * F a (d t) ∂μ) = g t := by
      obtain ⟨g,_,he⟩ := hg (d v)
      refine ⟨⟨fun t => g (q (d t)), continuous_of_discreteTopology⟩, ?_, fun t => he _⟩
      change g (q y) - g (q (s ⟨q y,hq y⟩)) = 0
      rw [e, sub_self]
    have hl := along μ F cf bd d continuous_of_discreteTopology _ L.isClosed_ker mem x
    change F x y - F x w = 0 at hl
    dsimp only [G]
    rw [dite_eq_left (show q y ∈ U from hq y)]
    exact sub_eq_zero.mp hl
end KernelSections

namespace SkyCalc
open scoped ComplexConjugate
noncomputable def M : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun g => (g : Matrix (Fin 2) (Fin 2) ℝ)
noncomputable def sqrtAbs : GL (Fin 2) ℝ → ℝ := fun g => Real.sqrt |Matrix.det (M g)|
noncomputable def letter : GL (Fin 2) ℝ → ℂ := fun g =>
  ((M g 1 0 : ℝ) : ℂ) * Complex.I + ((M g 1 1 : ℝ) : ℂ)
noncomputable def spin : GL (Fin 2) ℝ → ℂ := fun g =>
  ((((M g 0 0 : ℝ) : ℂ) + ((M g 1 1 : ℝ) : ℂ)) +
    (((M g 1 0 : ℝ) : ℂ) - ((M g 0 1 : ℝ) : ℂ)) * Complex.I) / (sqrtAbs g : ℂ)
noncomputable def flag : GL (Fin 2) ℝ → ℂ := fun g => letter g / (sqrtAbs g : ℂ)
noncomputable def sky : GL (Fin 2) ℝ → ℂ := fun g =>
  ((((M g 0 0 : ℝ) : ℂ) * Complex.I + ((M g 0 1 : ℝ) : ℂ)) / letter g)


lemma root (g : GL (Fin 2) ℝ) (hg : 0 < (M g).det) : 0 < sqrtAbs g :=
  Real.sqrt_pos.2 (abs_pos.2 hg.ne')

lemma letter_ne (g : GL (Fin 2) ℝ) (hg : 0 < (M g).det) : letter g ≠ 0 := by
  intro he
  simp [letter, Complex.ext_iff] at he
  rw [Matrix.det_fin_two, he.1, he.2] at hg
  simp at hg

lemma upper (g : GL (Fin 2) ℝ) (hg : 0 < (M g).det) : 0 < (sky g).im := by
  have r := Complex.normSq_pos.mpr (letter_ne g hg)
  unfold sky
  rw [Complex.div_im, ← sub_div]
  apply div_pos _ r
  simpa [letter, Matrix.det_fin_two, mul_comm] using hg

lemma flag_ne (g : GL (Fin 2) ℝ) (hg : 0 < (M g).det) : flag g ≠ 0 :=
  div_ne_zero (letter_ne g hg) (Complex.ofReal_ne_zero.mpr (root g hg).ne')

lemma denom (g h : GL (Fin 2) ℝ) (hg : 0 < (M g).det) (hh : 0 < (M h).det) :
    sky h - star (sky g) ≠ 0 := by
  intro he
  have him := congrArg Complex.im (sub_eq_zero.mp he)
  simp at him
  linarith [upper g hg, upper h hh]

lemma clear (g a : GL (Fin 2) ℝ) :
    (star (letter g) * (((M (g*a) 0 0 : ℝ) : ℂ) * Complex.I + (M (g*a) 0 1 : ℂ)) -
      star (((M g 0 0 : ℝ) : ℂ) * Complex.I + (M g 0 1 : ℂ)) * letter (g*a)) =
    ((M g).det : ℂ) * ((M a 0 0 : ℂ) + (M a 1 1 : ℂ) +
      ((M a 1 0 : ℂ) - (M a 0 1 : ℂ)) * Complex.I) * Complex.I := by
  apply Complex.ext <;>
    simp [letter, M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

end SkyCalc

namespace SkyCalc
open scoped ComplexConjugate

lemma identity (g h : GL (Fin 2) ℝ) (hg : 0 < (M g).det) (hh : 0 < (M h).det) :
    spin (g⁻¹ * h) * Complex.I = star (flag g) * flag h * (sky h - star (sky g)) ∧
    star (flag g) * flag h * (2 / spin (g⁻¹ * h)) = 2 * Complex.I / (sky h - star (sky g)) := by
  have hd := denom g h hg hh
  have hn := flag_ne h hh
  have hm := star_ne_zero.mpr (flag_ne g hg)
  have eq : spin (g⁻¹ * h) * Complex.I =
      star (flag g) * flag h * (sky h - star (sky g)) := by
    generalize he : g⁻¹ * h = a
    have he' : h = g*a := by rw [← he, mul_inv_cancel_left]
    subst h
    have d : (M (g * a)).det = (M g).det * (M a).det := Matrix.det_mul _ _
    have ha : 0 < (M a).det := pos_of_mul_pos_right (d ▸ hh) hg.le
    have sq : (sqrtAbs (g*a) : ℂ) = (sqrtAbs g : ℂ) * (sqrtAbs a : ℂ) := by
      unfold sqrtAbs
      rw [d, abs_mul, Real.sqrt_mul (abs_nonneg _), Complex.ofReal_mul]
    have gg : (sqrtAbs g : ℂ)^2 = ((M g).det : ℂ) := by
      rw [← Complex.ofReal_pow, sqrtAbs, Real.sq_sqrt (abs_nonneg _), abs_of_pos hg]
    have xg := Complex.ofReal_ne_zero.mpr (root g hg).ne'
    have xa := Complex.ofReal_ne_zero.mpr (root a ha).ne'
    have l := letter_ne (g*a) hh
    have j := star_ne_zero.mpr (letter_ne g hg)
    unfold flag sky spin
    rw [star_div₀, star_div₀, show star (sqrtAbs g : ℂ) = (sqrtAbs g : ℂ) by simp, sq]
    field_simp
    rw [gg]
    linear_combination (norm := ring_nf) -(clear g a)
  have sn : spin (g⁻¹*h) ≠ 0 := left_ne_zero_of_mul
    (eq.symm ▸ mul_ne_zero (mul_ne_zero hm hn) hd)
  refine ⟨eq, ?_⟩
  field_simp
  linear_combination -eq
end SkyCalc

namespace SkyCalc
open scoped Matrix.Norms.Operator
abbrev Pos := {g : GL (Fin 2) ℝ // 0 < (M g).det}
abbrev Half := {z : ℂ // 0 < z.im}

lemma cM : Continuous fun g : Pos => M g.val := Units.continuous_val.comp continuous_subtype_val
lemma letter_cont : Continuous fun g : Pos => letter g.val :=
  ((Complex.continuous_ofReal.comp (cM.matrix_elem 1 0)).mul continuous_const).add (Complex.continuous_ofReal.comp (cM.matrix_elem 1 1))
lemma flag_cont : Continuous fun g : Pos => flag g.val :=
  letter_cont.div (Complex.continuous_ofReal.comp cM.matrix_det.abs.sqrt)
    (fun g => Complex.ofReal_ne_zero.mpr (root g.val g.property).ne')
lemma sky_cont : Continuous fun g : Pos => sky g.val :=
  (((Complex.continuous_ofReal.comp (cM.matrix_elem 0 0)).mul continuous_const).add (Complex.continuous_ofReal.comp (cM.matrix_elem 0 1))).div
    letter_cont (fun g => letter_ne g.val g.property)

noncomputable def mat (z : Half) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![z.val.im, z.val.re; 0, 1]
lemma dp (z : Half) : 0 < (mat z).det := by
  simpa [mat, Matrix.det_fin_two] using z.property
noncomputable def rep (z : Half) : Pos :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (mat z) (dp z).ne', dp z⟩
lemma reps (z : Half) : sky (rep z).val = (z : ℂ) := by
  change ((↑(mat z 0 0) * Complex.I + ↑(mat z 0 1)) / (↑(mat z 1 0) * Complex.I +
    ↑(mat z 1 1))) = z.val
  simp [mat, add_comm, Complex.re_add_im]
lemma rep_cont : Continuous rep := by
  apply Continuous.subtype_mk
  have he : Topology.IsEmbedding (fun g : GL (Fin 2) ℝ => g.val) :=
    (Units.isOpenEmbedding_val (R := Matrix (Fin 2) (Fin 2) ℝ)).isEmbedding
  apply he.continuous_iff.mpr
  change Continuous mat
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mat] <;> fun_prop
end SkyCalc

namespace SkyCalc
lemma kernel (A z : ℂ) (h : 0 < z.im) :
    DifferentiableOn ℂ (fun w => A * (2 * Complex.I / (w - star z))) {w : ℂ | 0 < w.im} := by
  intro w hw
  have he : w - star z ≠ 0 := by
    intro e
    have hh := congrArg Complex.im (sub_eq_zero.mp e)
    change 0 < w.im at hw
    simp at hh
    linarith
  apply DifferentiableAt.differentiableWithinAt
  fun_prop (disch := exact he)
end SkyCalc

open SkyCalc MeasureTheory

theorem Conjectures.Bsd.ClosureLtArchSky : (by
  classical
  exact
    let M : GL (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun g => (g : Matrix (Fin 2) (Fin 2) ℝ)
        let sqrtAbs : GL (Fin 2) ℝ → ℝ := fun g => Real.sqrt |Matrix.det (M g)|
        let letter : GL (Fin 2) ℝ → ℂ := fun g =>
          ((M g 1 0 : ℝ) : ℂ) * Complex.I + ((M g 1 1 : ℝ) : ℂ)
        let spin : GL (Fin 2) ℝ → ℂ := fun g =>
          ((((M g 0 0 : ℝ) : ℂ) + ((M g 1 1 : ℝ) : ℂ)) +
            (((M g 1 0 : ℝ) : ℂ) - ((M g 0 1 : ℝ) : ℂ)) * Complex.I) / (sqrtAbs g : ℂ)
        let flag : GL (Fin 2) ℝ → ℂ := fun g => letter g / (sqrtAbs g : ℂ)
        let sky : GL (Fin 2) ℝ → ℂ := fun g =>
          ((((M g 0 0 : ℝ) : ℂ) * Complex.I + ((M g 0 1 : ℝ) : ℂ)) / letter g)
        let radial : GL (Fin 2) ℝ → ℝ := fun g =>
          (((M g 0 0) ^ 2 + (M g 0 1) ^ 2 + (M g 1 0) ^ 2 + (M g 1 1) ^ 2) / |Matrix.det (M g)|)
        let rot : GL (Fin 2) ℝ → Prop := fun k =>
          M k * Matrix.transpose (M k) = 1 ∧ 0 < Matrix.det (M k)
        (∀ g h : GL (Fin 2) ℝ, 0 < Matrix.det (M g) → 0 < Matrix.det (M h) →
            spin (g⁻¹ * h) * Complex.I = star (flag g) * flag h * (sky h - star (sky g)) ∧
            star (flag g) * flag h * (2 / spin (g⁻¹ * h)) = 2 * Complex.I / (sky h - star (sky g))) ∧
        (∀ {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
            [SecondCountableTopology X] [TopologicalSpace Y] (μ : MeasureTheory.Measure X)
            [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.Measure.IsOpenPosMeasure μ]
            (q : Y → ℂ) (s : {z : ℂ // 0 < z.im} → Y)
            (hq : ∀ y : Y, 0 < (q y).im) (cq : Continuous q) (cs : Continuous s)
            (e : ∀ z : {z : ℂ // 0 < z.im}, q (s z) = (z : ℂ))
            (F : X → Y → ℂ) (cf : Continuous (Function.uncurry F))
            (bd : ∀ k : Set Y, IsCompact k → ∃ C : ℝ, ∀ (x : X) (y : Y), y ∈ k → ‖F x y‖ ≤ C)
            (hg : ∀ y : Y, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z : ℂ | 0 < z.im} ∧
              ∀ t : Y, (∫ x, star (F x y) * F x t ∂μ) = g (q t))
            (x : X),
            ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {z : ℂ | 0 < z.im} ∧ ∀ y : Y, F x y = g (q y)) ∧
        (∀ {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
            [SecondCountableTopology X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ] [MeasureTheory.Measure.IsOpenPosMeasure μ]
            (f : X → GL (Fin 2) ℝ → ℂ) (cf : Continuous (Function.uncurry f)) {C : ℝ}
            (bd : ∀ (x : X) (g : GL (Fin 2) ℝ), ‖f x g‖ ≤ C)
            (stationary : ∀ g h : GL (Fin 2) ℝ,
              (∫ x, star (f x g) * f x h ∂μ) = ∫ x, star (f x 1) * f x (g⁻¹ * h) ∂μ)
            (s : ℝ → GL (Fin 2) ℝ) (hscalar : ∀ z : ℝ, M (s z) = (Real.exp z) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
            (center : ∀ (x : X) (z : ℝ) (g : GL (Fin 2) ℝ), f x (s z * g) = f x g)
            (right : ∀ (x : X) (g k : GL (Fin 2) ℝ), rot k → f x (g * k) = (letter k)⁻¹ * f x g)
            (hcoef : ∀ g : GL (Fin 2) ℝ, 0 < Matrix.det (M g) → (∫ x, star (f x 1) * f x g ∂μ) = (∫ x, star (f x 1) * f x 1 ∂μ) * (2 / spin g)) (a : X),
            ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | 0 < z.im} ∧
              ∀ g : GL (Fin 2) ℝ, 0 < Matrix.det (M g) →
                f a g = (Real.sqrt (Matrix.det (M g)) : ℂ) / letter g * F (sky g))) := by
  classical
  refine ⟨SkyCalc.identity, KernelSections.general, ?_⟩
  intro X _ _ _ _ μ _ _ f cf C bd stationary _s _hscalar _center _right hcoef x₀
  let F (x : X) (g : Pos) := flag g.val * f x g.val
  have cont : Continuous (Function.uncurry F) :=
    (flag_cont.comp continuous_snd).mul (cf.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have b (k : Set Pos) (hk : IsCompact k) : ∃ C : ℝ, ∀ x g, g ∈ k → ‖F x g‖ ≤ C := by
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn flag_cont.continuousOn
    refine ⟨|B| * |C|, fun x g hg => ?_⟩
    unfold F
    rw [norm_mul]
    exact mul_le_mul ((hB g hg).trans (le_abs_self _)) ((bd _ _).trans
      (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  let A := ∫ x, star (f x 1) * f x 1 ∂μ
  have hg (g : Pos) : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z : ℂ | 0 < z.im} ∧
      ∀ h : Pos, (∫ x, star (F x g) * F x h ∂μ) = G (sky h.val) := by
    refine ⟨fun z => A * (2 * Complex.I / (z - star (sky g.val))), ?_, ?_⟩
    · exact SkyCalc.kernel _ _ (upper _ g.property)
    intro h
    have hh : 0 < (M (g.val⁻¹*h.val)).det := by
      change 0 < ((g.val⁻¹*h.val).val.det)
      rw [Units.val_mul, Matrix.det_mul]
      exact mul_pos (by
        have aux : (g.val⁻¹).val.det * g.val.val.det = 1 := by
          rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
        exact pos_of_mul_pos_left (by unfold M; rw [aux]; norm_num) g.property.le) h.property
    have rearr (x : X) : star (F x g) * F x h =
        (star (flag g.val) * flag h.val) * (star (f x g.val) * f x h.val) := by
      unfold F
      rw [star_mul]
      ring
    simp_rw [rearr]
    rw [integral_const_mul, stationary, hcoef _ hh, ← (SkyCalc.identity _ _ g.property h.property).2]
    exact mul_left_comm _ _ (2 / spin (g.val⁻¹ * h.val))
  obtain ⟨G,dG,eq⟩ := KernelSections.general μ (fun g : Pos => sky g.val) rep
    (fun g => upper g.val g.property) sky_cont rep_cont reps F cont b hg x₀
  refine ⟨G,dG,?_⟩
  intro g h
  change f x₀ g = (↑(Real.sqrt (M g).det) : ℂ) / letter g * G (sky g)
  rw [← eq ⟨g,h⟩]
  change f x₀ g = _ * (flag g * f x₀ g)
  unfold flag sqrtAbs
  change 0 < (M g).det at h
  rw [abs_of_pos h]
  have l := letter_ne g h
  have u : (↑(Real.sqrt (M g).det) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 h).ne'
  field_simp
