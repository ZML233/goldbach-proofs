import Mathlib
open MeasureTheory
namespace DomainPiece

theorem partition {G H : Type*} [Group G] [Group H] [Countable H]
    [MeasurableSpace G] [MeasurableMul G] (μ : Measure G)
    (z : H →* G) (a : G) (s r : Set G) (hs : MeasurableSet s) (hr : MeasurableSet r)
    (sep : ∀ x ∈ s, ∀ g, x * z g ∈ s → g = 1)
    (adj : G → H) (ha : ∀ x, x * z (adj x) ∈ s)
    (win : ∀ x g, a * x * z g ∈ r ↔ x ∈ r)
    (mp : ∀ g (t : Set G), μ ((fun x => a * x * z g) '' t) = μ t) :
    MeasurePreserving (fun x => a * x * z (adj (a * x))) (μ.restrict (s ∩ r))
      (μ.restrict (s ∩ r)) := by
  classical
  let f (x : G) := a * x * z (adj (a * x))
  have uniq (x : G) (i j : H) (hi : x * z i ∈ s) (hj : x * z j ∈ s) : i = j := by
    have e := sep _ hi (i⁻¹ * j) (by simpa [mul_assoc] using hj)
    exact (inv_mul_eq_one.mp e)
  let T (i : H) (x : G) := a * x * z i
  let V (i : H) (x : G) := a⁻¹ * x * z (i⁻¹)
  have tv (i : H) (x : G) : T i (V i x) = x := by simp [T, V, mul_assoc]
  have vt (i : H) (x : G) : V i (T i x) = x := by simp [T, V, mul_assoc]
  have tm (i : H) : Measurable (T i) := (measurable_id.const_mul _).mul_const _
  have vm (i : H) : Measurable (V i) := (measurable_id.const_mul _).mul_const _
  have eq (x : G) (i : H) (hx : T i x ∈ s) : f x = T i x := by
    unfold f
    rw [uniq (a*x) (adj _) i (ha _) hx]
  have fm : Measurable f := by
    intro t ht
    have he : f ⁻¹' t = ⋃ i, T i ⁻¹' (t ∩ s) := by
      ext x
      rw [Set.mem_iUnion]
      exact ⟨fun hx => ⟨adj (a*x), hx, ha _⟩, by
        rintro ⟨i, ht', hs'⟩
        change f x ∈ t
        rw [eq x i hs']
        exact ht'⟩
    rw [he]
    exact MeasurableSet.iUnion fun i => (ht.inter hs).preimage (tm i)
  refine ⟨fm, ?_⟩
  ext t ht
  change (Measure.map f _ ) t = _
  rw [Measure.map_apply fm ht, Measure.restrict_apply' (hs.inter hr),
      Measure.restrict_apply' (hs.inter hr)]
  let A (i : H) := T i ⁻¹' (t ∩ s) ∩ (s ∩ r)
  let B (i : H) := (t ∩ (s ∩ r)) ∩ V i ⁻¹' s
  have left : f ⁻¹' t ∩ (s ∩ r) = ⋃ i, A i := by
    ext x
    rw [Set.mem_iUnion]
    refine ⟨fun h => ⟨adj (a*x), ⟨h.1, ha _⟩, h.2⟩, ?_⟩
    rintro ⟨i, ⟨h₁,h₂⟩, h⟩
    refine ⟨?_, h⟩
    change f x ∈ t
    rwa [eq x i h₂]
  have right : t ∩ (s ∩ r) = ⋃ i, B i := by
    ext y
    rw [Set.mem_iUnion]
    refine ⟨fun h => ⟨(adj (a⁻¹ * y))⁻¹,h, ?_⟩, fun ⟨_, h, _⟩ => h⟩
    simp only [Set.mem_preimage, V, inv_inv]
    exact ha _
  have da : Pairwise (Function.onFun Disjoint A) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun x h k => ne (uniq (a*x) i j h.1.2 k.1.2)
  have db : Pairwise (Function.onFun Disjoint B) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun y h k => ne (inv_injective (uniq (a⁻¹*y) i⁻¹ j⁻¹ h.2 k.2))
  have ma (i : H) : MeasurableSet (A i) := ((ht.inter hs).preimage (tm i)).inter (hs.inter hr)
  have mb (i : H) : MeasurableSet (B i) := (ht.inter (hs.inter hr)).inter (hs.preimage (vm i))
  rw [left, right, measure_iUnion da ma, measure_iUnion db mb]
  refine tsum_congr fun i => ?_
  have im : T i '' A i = B i := by
    ext y
    constructor
    · rintro ⟨x, ⟨h₁,h₂⟩, rfl⟩
      refine ⟨⟨h₁.1,h₁.2,(win x i).2 h₂.2⟩, ?_⟩
      change V i (T i x) ∈ s
      rw [vt]
      exact h₂.1
    · rintro ⟨⟨ht',hs',hr'⟩,hv⟩
      refine ⟨V i y, ⟨?_, hv, (win (V i y) i).1 ?_⟩, tv i y⟩
      · change T i (V i y) ∈ t ∩ s
        rw [tv]
        exact ⟨ht',hs'⟩
      · change T i (V i y) ∈ r
        rwa [tv]
  rw [← im]
  exact (mp i _).symm
end DomainPiece

namespace DomainSection
open MeasureTheory Matrix
open scoped Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

def flat (g : GL n ℝ) (i : n × n) := g.val i.2 i.1

theorem embedding : Topology.IsOpenEmbedding (flat (n := n)) := by
  let e : Matrix n n ℝ ≃ₜ (n × n → ℝ) :=
    { toFun := fun m i => m i.2 i.1
      invFun := fun f => Matrix.of (fun i j => f (j,i))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun p => continuous_id'.matrix_elem p.2 p.1
      continuous_invFun := continuous_matrix fun i j => continuous_apply (j,i) }
  exact e.isOpenEmbedding.comp (Units.isOpenEmbedding_val (R := Matrix n n ℝ))

theorem leftImage (a : GL n ℝ) (ha : |a.val.det| = 1) (t : Set (GL n ℝ)) :
    volume (flat '' ((fun x => a*x) '' t)) = volume (flat '' t) := by
  let D := blockDiagonal (fun _ : n => a.val)
  let e := Equiv.prodComm n n
  let L := (D.submatrix e e).toLin'
  have detL : |LinearMap.det L| = 1 := by
    dsimp [L, D]
    rw [LinearMap.det_toLin', det_submatrix_equiv_self, det_blockDiagonal,
      Finset.prod_const, abs_pow, ha, one_pow]
  have acts (x : GL n ℝ) : flat (a*x) = L (flat x) := by
    funext p
    simp [L, D, e, toLin'_apply, mulVec, dotProduct, Fintype.sum_prod_type, flat,
      blockDiagonal_apply, Matrix.mul_apply, Finset.sum_ite_eq]
  have hh : flat '' ((fun x => a*x) '' t) = L '' (flat '' t) := by
    rw [Set.image_image, Set.image_image]
    exact congrArg (fun f => f '' t) (funext acts)
  rw [hh, Measure.addHaar_image_linearMap, detL, ENNReal.ofReal_one, one_mul]

theorem rightImage (b : GL n ℝ) (hb : |b.val.det| = 1) (t : Set (GL n ℝ)) :
    volume (flat '' ((fun x => x*b) '' t)) = volume (flat '' t) := by
  let D := blockDiagonal (fun _ : n => b.val.transpose)
  let L := D.toLin'
  have detL : |LinearMap.det L| = 1 := by
    dsimp [L, D]
    rw [LinearMap.det_toLin', det_blockDiagonal, Finset.prod_const, det_transpose, abs_pow, hb, one_pow]
  have acts (x : GL n ℝ) : flat (x*b) = L (flat x) := by
    funext p
    simp [L, D, toLin'_apply, mulVec, dotProduct, Fintype.sum_prod_type, flat,
      blockDiagonal_apply, Matrix.mul_apply, Finset.sum_ite_eq, mul_comm]
  have hh : flat '' ((fun x => x*b) '' t) = L '' (flat '' t) := by
    rw [Set.image_image, Set.image_image]
    exact congrArg (fun f => f '' t) (funext acts)
  rw [hh, Measure.addHaar_image_linearMap, detL, ENNReal.ofReal_one, one_mul]

theorem absdet (g : GL n ℤ) :
    |(Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) g).val.det| = 1 := by
  change |((Int.castRingHom ℝ).mapMatrix g.val).det| = 1
  rw [← RingHom.map_det]
  rcases Int.isUnit_iff.mp (show IsUnit g.val.det from (g.det).isUnit) with h|h <;> simp [h]
end DomainSection

theorem Conjectures.Bsd.ClosureFundamentalDomain : (by
  classical
  exact
    ∀ {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
        (a : GL n ℝ) (ha : |a.val.det| = 1)
        (s : Set (GL n ℝ)) (hs : @MeasurableSet (GL n ℝ) (borel (GL n ℝ)) s)
        (sep : ∀ g ∈ s, ∀ γ : GL n ℤ,
          g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ ∈ s → γ = 1)
        (cover : ∀ g : GL n ℝ, ∃ γ : GL n ℤ,
          g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ ∈ s)
        (adj : GL n ℝ → GL n ℤ)
        (hadj : ∀ g : GL n ℝ, g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (adj g) ∈ s),
        (by
          classical
          letI : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
          let zg : GL n ℤ →* GL n ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)
          let vol : MeasureTheory.Measure (GL n ℝ) :=
            MeasureTheory.Measure.comap (fun g : GL n ℝ => fun i : n × n => g.val i.2 i.1)
              (MeasureTheory.volume : MeasureTheory.Measure (n × n → ℝ))
          let μ : MeasureTheory.Measure (GL n ℝ) :=
            vol.restrict (s ∩ {g : GL n ℝ | |g.val.det| ∈ Set.Icc (1 / 2 : ℝ) 2})
          exact 0 < μ Set.univ ∧
            MeasureTheory.MeasurePreserving (fun g : GL n ℝ => a * g * zg (adj (a * g))) μ μ)) := by
  classical
  intro n _ _ _ a ha s hs sep cover adj hadj
  letI : MeasurableSpace (GL n ℝ) := borel (GL n ℝ)
  haveI : BorelSpace (GL n ℝ) := ⟨rfl⟩
  haveI : Countable (GL n ℤ) :=
    Function.Injective.countable (f := fun g : GL n ℤ => fun i j => g.val i j) (by
      intro x y e
      apply Units.ext
      exact e)
  let z : GL n ℤ →* GL n ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)
  let m : MeasureTheory.Measure (GL n ℝ) :=
    MeasureTheory.Measure.comap DomainSection.flat MeasureTheory.volume
  let r := {g : GL n ℝ | |g.val.det| ∈ Set.Icc (1/2 : ℝ) 2}
  have c : Continuous (fun x : GL n ℝ => |x.val.det|) :=
    Units.continuous_val.matrix_det.abs
  have hr : MeasurableSet r := measurableSet_Icc.preimage c.measurable
  have mp (g : GL n ℤ) (t : Set (GL n ℝ)) :
      m ((fun x => x * z g) '' t) = m t := by
    dsimp [m]
    rw [DomainSection.embedding.measurableEmbedding.comap_apply,
        DomainSection.embedding.measurableEmbedding.comap_apply]
    exact DomainSection.rightImage (z g) (DomainSection.absdet g) t
  have det (x : GL n ℝ) (g : GL n ℤ) : |(x * z g).val.det| = |x.val.det| := by
    rw [Units.val_mul, Matrix.det_mul, abs_mul, DomainSection.absdet, mul_one]
  change 0 < (m.restrict (s ∩ r)) Set.univ ∧ MeasureTheory.MeasurePreserving
    (fun g => a * g * z (adj (a * g))) (m.restrict (s ∩ r)) (m.restrict (s ∩ r))
  constructor
  · rw [MeasureTheory.Measure.restrict_apply' (hs.inter hr), Set.univ_inter]
    let u := {g : GL n ℝ | |g.val.det| ∈ Set.Ioo (1/2 : ℝ) 2}
    have op : IsOpen u := isOpen_Ioo.preimage c
    have ne : u.Nonempty := ⟨1, by norm_num [u]⟩
    have pos : 0 < m u := by
      dsimp [m]
      rw [DomainSection.embedding.measurableEmbedding.comap_apply]
      exact (DomainSection.embedding.isOpenMap u op).measure_pos _ (ne.image _)
    let t (g : GL n ℤ) := (fun x => x * z g) '' (s ∩ r)
    have sub : u ⊆ ⋃ g, t g := by
      intro x hx
      obtain ⟨g,hg⟩ := cover x
      refine Set.mem_iUnion.mpr ⟨g⁻¹, x * z g, ⟨hg, ?_⟩, ?_⟩
      · change |(x * z g).val.det| ∈ Set.Icc (1/2:ℝ) 2
        rw [det]
        exact Set.Ioo_subset_Icc_self hx
      · simp [mul_assoc]
    by_contra! hn
    have nh : m (s ∩ r) = 0 := nonpos_iff_eq_zero.mp hn
    have nu : m (⋃ g, t g) = 0 := MeasureTheory.measure_iUnion_null
      (fun g => (mp g (s ∩ r)).trans nh)
    exact (ne_of_gt (lt_of_lt_of_le pos (MeasureTheory.measure_mono sub))) nu
  · refine DomainPiece.partition m z a s r hs hr sep adj hadj ?_ ?_
    · intro x g
      simp only [r, Set.mem_setOf_eq]
      rw [det, Units.val_mul, Matrix.det_mul, abs_mul, ha, one_mul]
    · intro g t
      have eq : (fun x => a * x * z g) '' t =
          (fun y => y * z g) '' ((fun x => a * x) '' t) := by rw [Set.image_image]
      rw [eq, mp]
      dsimp [m]
      rw [DomainSection.embedding.measurableEmbedding.comap_apply,
          DomainSection.embedding.measurableEmbedding.comap_apply]
      exact DomainSection.leftImage a ha t
