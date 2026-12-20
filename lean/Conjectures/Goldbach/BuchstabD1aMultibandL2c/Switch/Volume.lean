import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Foundation

section
/- SPDX-License-Identifier: Apache-2.0
Turn an interval upper bound for a finite measure into disjoint intervals.
The rank of a prime is decided first by its label and then by its value.
-/
open Finset
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Slots

def before (x : ℕ → ℝ) (p q : ℕ) : Prop :=
  x p < x q ∨ (x p = x q ∧ p < q)

theorem before_trans {x : ℕ → ℝ} {a b c : ℕ}
    (h : before x a b) (h' : before x b c) : before x a c := by
  unfold before at *
  grind

theorem before_le {x : ℕ → ℝ} {a b : ℕ} (h : before x a b) : x a ≤ x b := by
  rcases h with h|⟨h,_⟩
  · exact h.le
  exact h.le

theorem before_total {x : ℕ → ℝ} {a b : ℕ} (h : a ≠ b) :
    before x a b ∨ before x b a := by
  unfold before
  grind

def earlier (P : Finset ℕ) (x : ℕ → ℝ) (p : ℕ) := P.filter (fun q => before x q p)

structure Slots (P : Finset ℕ) (x w l : ℕ → ℝ) (ε : ℝ) : Prop where
  lower : ∀ p ∈ P, x p ≤ l p
  upper : ∀ p ∈ P, l p + w p ≤ x p + ε
  ordered : ∀ p ∈ P, ∀ q ∈ P, before x p q → l p + w p ≤ l q

theorem assign {P : Finset ℕ} {x w : ℕ → ℝ} {ε : ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hm : ∀ p ∈ P, ∀ q ∈ P, x p ≤ x q →
      (∑ j ∈ P with x p ≤ x j ∧ x j ≤ x q, w j) ≤ x q - x p + ε) :
    ∃ l, Slots P x w l ε := by
  let E := earlier P x
  let A (p : ℕ) := insert p (E p)
  let b (p : ℕ) := ∑ j ∈ E p, w j
  have hn (p : ℕ) : p ∉ E p := by
    intro h
    have hh : before x p p := (mem_filter.mp h).2
    unfold before at hh
    grind
  have hA (p : ℕ) (hp : p ∈ P) : A p ⊆ P := by
    intro j hj
    rcases mem_insert.mp hj with h|h
    · exact h.symm ▸ hp
    exact (mem_filter.mp h).1
  have he (p : ℕ) (hp : p ∈ P) (q : ℕ) (hpq : before x p q) : A p ⊆ E q := by
    intro j hj
    refine mem_filter.mpr ⟨hA p hp hj,?_⟩
    rcases mem_insert.mp hj with h|h
    · exact h.symm ▸ hpq
    exact before_trans (mem_filter.mp h).2 hpq
  have hval (p : ℕ) : ∑ j ∈ A p, w j = w p + b p := sum_insert (hn p)
  have hst (p : ℕ) : ∃ t, (∀ j ∈ A p, x j-b j ≤ t) ∧ ∃ j ∈ A p, t = x j-b j := by
    obtain ⟨j,hj,h⟩ := exists_max_image (A p) (fun j => x j-b j)
      ⟨p,mem_insert_self _ _⟩
    exact ⟨_,h,j,hj,rfl⟩
  let m (p : ℕ) := (hst p).choose
  have hm₁ (p : ℕ) : ∀ j ∈ A p, x j-b j ≤ m p := (hst p).choose_spec.1
  have hm₂ (p : ℕ) : ∃ j ∈ A p, m p = x j-b j := (hst p).choose_spec.2
  refine ⟨fun p => b p + m p, ?_, ?_, ?_⟩
  · intro p _
    linarith only [hm₁ p p (mem_insert_self _ _)]
  · intro p hp
    obtain ⟨j,hj,hj'⟩ := hm₂ p
    have hjP := hA p hp hj
    have hjp : x j ≤ x p := by
      rcases mem_insert.mp hj with h|h
      · exact le_of_eq (congrArg x h)
      exact before_le (mem_filter.mp h).2
    have hsub : E j ⊆ A p := by
      intro i hi
      rcases mem_insert.mp hj with h|h
      · exact mem_insert_of_mem (h ▸ hi)
      exact mem_insert_of_mem (he j hjP p (mem_filter.mp h).2 (mem_insert_of_mem hi))
    have hh : A p \ E j ⊆ P.filter (fun i => x j ≤ x i ∧ x i ≤ x p) := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
      have hiP := hA p hp h₁
      refine mem_filter.mpr ⟨hiP,le_of_not_gt fun h => h₂ (mem_filter.mpr ⟨hiP,.inl h⟩),?_⟩
      rcases mem_insert.mp h₁ with h|h
      · exact le_of_eq (congrArg x h)
      exact before_le (mem_filter.mp h).2
    have hb := (sum_le_sum_of_subset_of_nonneg hh
      (fun i hi _ => hw i (mem_filter.mp hi).1)).trans (hm j hjP p hp hjp)
    rw [sum_sdiff_eq_sub hsub,hval] at hb
    change w p + b p - b j ≤ _ at hb
    linarith only [hj',hb]
  · intro p hp q _ hpq
    have hs := he p hp q hpq
    have hb := sum_le_sum_of_subset_of_nonneg hs (fun j hj _ => hw j (mem_filter.mp hj).1)
    rw [hval] at hb
    change w p + b p ≤ b q at hb
    obtain ⟨j,hj,hj'⟩ := hm₂ p
    have hle := hm₁ q j (mem_insert_of_mem (hs hj))
    linarith only [hj',hle,hb]

end EXBrick.SW613.Slots
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The volume of the ordered part of a unit cube is at most 1/n!.
To keep all chamber boundaries, translate by a small strictly increasing
vector before applying the permutation argument.
-/
open MeasureTheory Filter
open scoped ENNReal Classical Topology
noncomputable section
namespace EXBrick.SW613.Volume

variable {n : ℕ}

def cube (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc 0 R

def ordered (n : ℕ) : Set (Fin n → ℝ) := {v | v ∈ cube n 1 ∧ Monotone v}

def strict (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) := {v | v ∈ cube n R ∧ StrictMono v}

private theorem strict_measurable (n : ℕ) (R : ℝ) : MeasurableSet (strict n R) := by
  have h : MeasurableSet (cube n R) :=
    (measurableSet_pi (Set.countable_univ : (Set.univ : Set (Fin n)).Countable)).mpr
      (.inl fun _ _ => measurableSet_Icc)
  have h' : MeasurableSet {v : Fin n → ℝ | StrictMono v} := by
    change MeasurableSet {v : Fin n → ℝ | ∀ ⦃i j⦄, i < j → v i < v j}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  exact h.inter h'

private def act (σ : Equiv.Perm (Fin n)) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ

private theorem act_apply (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    act σ v (σ i) = v i := by
  unfold act
  rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]

private theorem unique_order {σ τ : Equiv.Perm (Fin n)} {v : Fin n → ℝ}
    (hs : StrictMono (act σ v)) (ht : StrictMono (act τ v)) : σ = τ := by
  have h : StrictMono (fun i => σ (τ.symm i)) := by
    intro i j hij
    apply hs.lt_iff_lt.mp
    rw [act_apply,act_apply,← act_apply τ v (τ.symm i),← act_apply τ v (τ.symm j),
      Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact ht hij
  apply Equiv.ext
  intro i
  simpa using congrFun h.eq_id (τ i)

def product (μ : Measure ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

theorem strict_volume (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ) (R : ℝ) :
    (n.factorial:ℝ≥0∞) * product μ n (strict n R) ≤ product μ n (cube n R) := by
  let B (σ : Equiv.Perm (Fin n)) := act σ ⁻¹' strict n R
  have hB (σ : Equiv.Perm (Fin n)) : MeasurableSet (B σ) :=
    (strict_measurable n R).preimage (act σ).measurable
  have hv (σ : Equiv.Perm (Fin n)) : product μ n (B σ) = product μ n (strict n R) :=
    (measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ).measure_preimage
      (strict_measurable n R).nullMeasurableSet
  have hd : (↑(Finset.univ : Finset (Equiv.Perm (Fin n))) : Set _).PairwiseDisjoint B := by
    intro σ _ τ _ hne
    exact Set.disjoint_left.mpr fun _ hs ht => hne (unique_order hs.2 ht.2)
  have hsub : (⋃ σ ∈ Finset.univ, B σ) ⊆ cube n R := by
    intro v h i _
    obtain ⟨σ,_,hs⟩ := Set.mem_iUnion₂.mp h
    rw [← act_apply σ v i]
    exact hs.1 _ (Set.mem_univ _)
  have h : product μ n (⋃ σ ∈ Finset.univ, B σ) ≤ product μ n (cube n R) :=
    measure_mono hsub
  rw [measure_biUnion_finset hd (fun σ _ => hB σ)] at h
  simpa only [hv,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul] using h

theorem ordered_volume (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ)
    [Measure.IsAddRightInvariant (product μ n)]
    (hμ : ∀ R : ℝ, 0 ≤ R → μ (Set.Icc 0 R) = ENNReal.ofReal R) :
    (n.factorial:ℝ≥0∞) * product μ n (ordered n) ≤ 1 := by
  have hh (δ : ℝ) (hd : 0 < δ) :
      (n.factorial:ℝ≥0∞) * product μ n (ordered n) ≤ ENNReal.ofReal ((1+δ*n)^n) := by
    let v : Fin n → ℝ := fun i => δ*i.val
    have hs : ordered n ⊆ (fun u => u + v) ⁻¹' strict n (1+δ*n) := by
      intro u hu
      constructor
      · intro i _
        have hu' := add_le_add (hu.1 i (Set.mem_univ _)).2
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le) hd.le)
        exact ⟨add_nonneg (hu.1 i (Set.mem_univ _)).1 (mul_nonneg hd.le (Nat.cast_nonneg _)),hu'⟩
      intro i j hij
      exact add_lt_add_of_le_of_lt (hu.2 hij.le)
        (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) hd)
    have hb : product μ n (ordered n) ≤ product μ n (strict n (1+δ*n)) :=
      (measure_mono hs).trans_eq (measure_preimage_add_right _ _ _)
    refine (mul_le_mul_right hb _).trans ((strict_volume μ n (1+δ*n)).trans_eq ?_)
    have hpos : 0 ≤ 1 + δ*(n:ℝ) := add_nonneg zero_le_one (mul_nonneg hd.le (Nat.cast_nonneg _))
    rw [product,cube,Measure.pi_pi,ENNReal.ofReal_pow hpos]
    simp only [hμ _ hpos,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have ht : Tendsto (fun δ : ℝ => (1+δ*(n:ℝ))^n) (𝓝[>] 0) (𝓝 ((1+0*(n:ℝ))^n)) :=
    (tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ))).mul_const _)).pow _
  have hu := ge_of_tendsto (ENNReal.tendsto_ofReal ht)
    (Filter.eventually_mem_set.mpr self_mem_nhdsWithin |>.mono fun δ h => hh δ h)
  simpa only [zero_mul,add_zero,one_pow,ENNReal.ofReal_one] using hu

end EXBrick.SW613.Volume
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The cumulative sum matrix sends the standard simplex into a chamber of
the unit cube. Its diagonal entries are all one.
-/
open Finset Matrix
noncomputable section
namespace EXBrick.SW613.Volume

def standard (n : ℕ) : Set (Fin n → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i ≤ 1}

def cum (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if j ≤ i then 1 else 0

theorem det_cum (n : ℕ) : (cum n).det = 1 := by
  have h : (cum n).IsLowerTriangular := by
    intro i j hij
    exact ite_eq_right (not_le_of_gt (show i < j from hij))
  rw [Matrix.det_of_isLowerTriangular _ h]
  simp only [cum,Matrix.of_apply,le_refl,ite_true,prod_const_one]

variable {n : ℕ}

theorem cum_subset (n : ℕ) : (cum n).mulVec '' standard n ⊆ ordered n := by
  rintro _ ⟨v,hv,rfl⟩
  have h (i : Fin n) : (cum n).mulVec v i = ∑ j : Fin n, if j ≤ i then v j else 0 := by
    simp only [Matrix.mulVec,dotProduct,cum,Matrix.of_apply,ite_mul,one_mul,zero_mul]
  constructor
  · intro i _
    rw [h]
    exact ⟨sum_nonneg fun j _ => ite_nonneg (hv.1 _) le_rfl,
      sum_le_sum (s := Finset.univ) (g := v) (fun j _ => by split <;> first | exact le_rfl | exact hv.1 j)
        |>.trans hv.2⟩
  intro i j hij
  rw [h,h]
  exact sum_le_sum fun k _ => by
    by_cases hk : k ≤ i
    · rw [ite_eq_left hk,ite_eq_left (hk.trans hij)]
    rw [ite_eq_right hk]
    exact ite_nonneg (hv.1 _) le_rfl

def simplex (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :=
  (fun w => w + v) '' (A.mulVec '' standard n)

theorem mem_simplex {A : Matrix (Fin n) (Fin n) ℝ} {v u : Fin n → ℝ}
    (hv : u ∈ standard n) : A.mulVec u + v ∈ simplex A v :=
  ⟨_,⟨u,hv,rfl⟩,rfl⟩

end EXBrick.SW613.Volume
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The hypograph of a nonnegative affine function above an n-simplex can be
covered by n+1 simplices. Given barycentric weights, split a single column
where the prescribed height crosses the running sum.
-/
open Finset Matrix
noncomputable section
namespace EXBrick.SW613.Volume

variable {n : ℕ}

private theorem crossing {w e : Fin (n+1) → ℝ} {a : ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : 0 ≤ a) (hh : a ≤ ∑ i, w i * e i) :
    ∃ (j : Fin (n+1)) (b : ℝ), 0 ≤ b ∧ b ≤ w j ∧
      a = (∑ i ∈ Iio j, w i * e i) + b * e j := by
  let F (i : Fin (n+1)) := w i * e i
  let G := univ.filter (fun j => a ≤ ∑ i ∈ Iic j, F i)
  have hG : G.Nonempty := by
    refine ⟨⊤,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simpa only [Iic_top] using hh
  let j := G.min' hG
  let s := ∑ i ∈ Iio j, F i
  have h₁ : s ≤ a := by
    rcases (Iio j).eq_empty_or_nonempty with h|h
    · simpa only [s,h,sum_empty] using ha
    let k := (Iio j).max' h
    have hk : k ∈ Iio j := max'_mem _ _
    have he : Iio j = Iic k := by
      ext i
      exact ⟨fun hi => mem_Iic.mpr (le_max' _ _ hi),
        fun hi => mem_Iio.mpr ((mem_Iic.mp hi).trans_lt (mem_Iio.mp hk))⟩
    have h' : k ∉ G := fun h' => (mem_Iio.mp hk).not_ge (min'_le _ _ h')
    exact le_of_not_gt fun h'' => h' (mem_filter.mpr ⟨mem_univ _,by rw [← he]; exact h''.le⟩)
  have h₂ : a ≤ s + w j * e j := by
    have h' := (mem_filter.mp (min'_mem G hG)).2
    change a ≤ ∑ i ∈ Iic j, F i at h'
    have he : Iic j = insert j (Iio j) := by
      ext i
      simp only [mem_Iic,mem_insert,mem_Iio]
      exact le_iff_eq_or_lt
    rw [he,sum_insert (by simp),add_comm] at h'
    exact h'
  rcases h₁.eq_or_lt with h|h
  · exact ⟨j,0,le_rfl,hw _,by rw [zero_mul,add_zero];exact h.symm⟩
  have hj : 0 < e j := by
    by_contra! h'
    linarith only [mul_nonpos_of_nonneg_of_nonpos (hw j) h',h,h₂]
  refine ⟨j,(a-s)/e j,div_nonneg (sub_nonneg.mpr h.le) hj.le,
    (div_le_iff₀ hj).mpr (by linarith only [h₂]),?_⟩
  rw [div_mul_cancel₀ _ hj.ne']
  exact (add_sub_cancel _ _).symm

def graph (v : Fin (n+1) → Fin n → ℝ) (e : Fin (n+1) → ℝ) :
    Set (Fin (n+1) → ℝ) :=
  {z | ∃ w : Fin (n+1) → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    0 ≤ z 0 ∧ z 0 ≤ ∑ i, w i * e i ∧ ∀ k : Fin n, z k.succ = ∑ i, w i * v i k}

def lift (v : Fin (n+1) → Fin n → ℝ) (e : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (Fin.cons (fun i => if i ≤ j then e i else 0)
    (fun k i => v i k - v j k))

def anchor (v : Fin (n+1) → Fin n → ℝ) (j : Fin (n+1)) : Fin (n+1) → ℝ :=
  Fin.cons 0 (v j)

theorem graph_sub (v : Fin (n+1) → Fin n → ℝ) (e : Fin (n+1) → ℝ) :
    graph v e ⊆ ⋃ j, simplex (lift v e j) (anchor v j) := by
  rintro z ⟨w,hw,hs,h₀,h₁,hv⟩
  obtain ⟨j,b,hb,hb',ha⟩ := crossing hw h₀ h₁
  let u := fun i => if i = j then b else w i
  have hu : u ∈ standard (n+1) := by
    constructor
    · intro i
      exact ite_nonneg hb (hw i)
    apply le_trans _ hs.le
    exact sum_le_sum fun i _ => by
      unfold u
      split
      · next h => rwa [h]
      exact le_rfl
  have he : (lift v e j).mulVec u + anchor v j = z := by
    funext k
    cases k using Fin.cases with
    | zero =>
      simp only [Pi.add_apply,anchor,Fin.cons_zero,add_zero,Matrix.mulVec,
        dotProduct,lift,Matrix.of_apply]
      have hsum : (∑ i, (if i ≤ j then e i else 0) * u i) =
          ∑ i ∈ Iic j, u i * e i := by
        have hi : Iic j = univ.filter (· ≤ j) := by ext; simp
        rw [hi,sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hi : i ≤ j
        · rw [ite_eq_left hi,ite_eq_left hi,mul_comm]
        rw [ite_eq_right hi,ite_eq_right hi,zero_mul]
      rw [hsum,ha]
      have hi : Iic j = insert j (Iio j) := by
        ext i
        simp only [mem_Iic,mem_insert,mem_Iio]
        exact le_iff_eq_or_lt
      rw [hi,sum_insert (by simp),add_comm]
      exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by
        rw [show u i = w i from ite_eq_right (mem_Iio.mp hi).ne]) (by simp [u])
    | succ k =>
      simp only [Pi.add_apply,anchor,Fin.cons_succ,Matrix.mulVec,dotProduct,lift,
        Matrix.of_apply]
      have h (i) : (v i k - v j k)*u i = w i * v i k - w i * v j k := by
        unfold u
        by_cases hi : i = j
        · rw [hi,sub_self,zero_mul,sub_self]
        rw [ite_eq_right hi]
        ring
      simp only [h,sum_sub_distrib,← sum_mul,hs,one_mul,sub_add_cancel,hv]
  exact Set.mem_iUnion.mpr ⟨j,he ▸ mem_simplex hu⟩

def affine (v : Fin (n+1) → Fin n → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (Fin.cons (fun _ => 1) (fun k i => v i k))

private def shifted (v : Fin (n+1) → Fin n → ℝ) (j : Fin (n+1)) (s : Finset (Fin n)) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  Matrix.of (Fin.cons (fun _ => 1) (fun k i => v i k - if k ∈ s then v j k else 0))

private theorem det_shifted (v : Fin (n+1) → Fin n → ℝ) (j : Fin (n+1))
    (s : Finset (Fin n)) : (shifted v j s).det = (affine v).det := by
  induction s using Finset.induction_on with
  | empty =>
    congr 1
    ext i k
    cases i using Fin.cases <;> simp [shifted,affine]
  | @insert k s hk ih =>
    let M := shifted v j s
    have he : shifted v j (insert k s) =
        M.updateRow k.succ (M k.succ + (-v j k) • M 0) := by
      ext i t
      cases i using Fin.cases with
      | zero => rw [Matrix.updateRow_ne (Fin.succ_ne_zero k).symm]; rfl
      | succ i =>
        by_cases hi : i = k
        · subst i
          rw [Matrix.updateRow_self]
          simp [M,shifted,hk,sub_eq_add_neg]
        rw [Matrix.updateRow_ne (fun h => hi (Fin.succ_injective _ h))]
        simp [M,shifted,hi]
    rw [he,Matrix.det_updateRow_add_smul_self _ (Fin.succ_ne_zero _)]
    exact ih

theorem det_lift (v : Fin (n+1) → Fin n → ℝ) (e : Fin (n+1) → ℝ) (j : Fin (n+1)) :
    (lift v e j).det = e j * (affine v).det := by
  let M := shifted v j univ
  let f := (lift v e j) 0 - e j • M 0
  have he : lift v e j = M.updateRow 0 (f + e j • M 0) := by
    ext i k
    cases i using Fin.cases with
    | zero => rw [Matrix.updateRow_self]; simp [f]
    | succ i =>
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]
      simp [M,shifted,lift]
  have hz : (M.updateRow 0 f).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Matrix.updateRow_self]
      simp [f,M,lift,shifted]
    | succ i =>
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]
      simp [M,shifted]
  rw [he,Matrix.det_updateRow_add,hz,zero_add,Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self,det_shifted]

end EXBrick.SW613.Volume
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Push forward standard volume along cumulative sums, translation and the
matrix of edges. Only an upper estimate is used, including singular matrices.
-/
open Finset MeasureTheory Matrix
open scoped ENNReal Classical
noncomputable section
namespace EXBrick.SW613.Volume

variable {n : ℕ}

def Jacobian (μ : Measure ℝ) (n : ℕ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℝ) (s : Set (Fin n → ℝ)),
    product μ n (A.mulVec '' s) = ENNReal.ofReal |A.det| * product μ n s

theorem simplex_volume (μ : Measure ℝ) [Measure.IsAddRightInvariant (product μ n)]
    (hjac : Jacobian μ n)
    (hc : (n.factorial:ℝ≥0∞) * product μ n (ordered n) ≤ 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (n.factorial:ℝ≥0∞) * product μ n (simplex A v) ≤ ENNReal.ofReal |A.det| := by
  have h : (n.factorial:ℝ≥0∞) * product μ n (standard n) ≤ 1 := by
    have h' := (mul_le_mul_right (measure_mono (μ := product μ n) (cum_subset n))
      (n.factorial:ℝ≥0∞)).trans hc
    rwa [hjac,det_cum,abs_one,ENNReal.ofReal_one,one_mul] at h'
  have ht : simplex A v = (fun u => u + -v) ⁻¹' (A.mulVec '' standard n) := by
    ext u
    change (∃ w, w ∈ A.mulVec '' standard n ∧ w + v = u) ↔ u + -v ∈ A.mulVec '' standard n
    constructor
    · rintro ⟨w,hw,rfl⟩
      rwa [add_neg_cancel_right]
    exact fun hu => ⟨_,hu,neg_add_cancel_right _ _⟩
  rw [ht,measure_preimage_add_right,hjac,mul_left_comm]
  exact (mul_le_mul_right h _).trans_eq (mul_one _)

theorem graph_volume (μ : Measure ℝ) [Measure.IsAddRightInvariant (product μ (n+1))]
    (hjac : Jacobian μ (n+1))
    (hc : ((n+1).factorial:ℝ≥0∞) * product μ (n+1) (ordered (n+1)) ≤ 1)
    (v : Fin (n+1) → Fin n → ℝ) (e : Fin (n+1) → ℝ) (he : ∀ i, 0 ≤ e i) :
    ((n+1).factorial:ℝ≥0∞) * product μ (n+1) (graph v e) ≤
      ENNReal.ofReal ((∑ i, e i) * |(affine v).det|) := by
  have h := (measure_mono (μ := product μ (n+1)) (graph_sub v e)).trans
    (measure_iUnion_fintype_le _ _)
  refine (mul_le_mul_right h _).trans ?_
  rw [mul_sum,sum_mul,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (he i) (abs_nonneg _))]
  refine sum_le_sum fun i _ => (simplex_volume μ hjac hc _ _).trans_eq ?_
  rw [det_lift,abs_mul,abs_of_nonneg (he i)]

end EXBrick.SW613.Volume
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Instantiate the linear change-of-variables identity with Lebesgue measure.
-/
open Finset MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace EXBrick.SW613.Volume

theorem jacobian_volume (n : ℕ) : Jacobian volume n := by
  intro A s
  change volume (Matrix.toLin' A '' s) = ENNReal.ofReal |A.det| * volume s
  rw [Measure.addHaar_image_linearMap,LinearMap.det_toLin']

theorem graph_le {n : ℕ} (v : Fin (n+1) → Fin n → ℝ)
    (e : Fin (n+1) → ℝ) (he : ∀ i, 0 ≤ e i) :
    ((n+1).factorial:ℝ≥0∞) * volume (graph v e) ≤
      ENNReal.ofReal ((∑ i, e i) * |(affine v).det|) := by
  letI : Measure.IsAddRightInvariant (product volume (n+1)) :=
    inferInstanceAs (Measure.IsAddRightInvariant (volume : Measure (Fin (n+1) → ℝ)))
  exact graph_volume volume (jacobian_volume _) (ordered_volume volume _ (by
    intro r _
    rw [Real.volume_Icc,sub_zero])) v e he

end EXBrick.SW613.Volume
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Integrate a finite family by placing the mass of each ordered tuple in a
rectangular prism. Increasing coordinate zero measures the price of the tuple.
-/
open Finset MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace EXBrick.SW613.Volume
open EXBrick.SW613.Slots

variable {n : ℕ} {P s : Finset ℕ} {x m l : ℕ → ℝ} {ε : ℝ}

def prism (l m : ℕ → ℝ) (s : Finset ℕ) (hc : s.card = n) (H : ℝ) :
    Set (Fin (n+1) → ℝ) :=
  Set.univ.pi (Fin.cons (Set.Ioc 0 H) (fun i =>
    Set.Ioc (l (s.orderEmbOfFin hc i)) (l (s.orderEmbOfFin hc i) + m (s.orderEmbOfFin hc i))))

theorem prism_slice {hc : s.card = n} {H : ℝ} {z : Fin (n+1) → ℝ}
    (hz : z ∈ prism l m s hc H) (i : Fin n) :
    z i.succ ∈ Set.Ioc (l (s.orderEmbOfFin hc i))
      (l (s.orderEmbOfFin hc i) + m (s.orderEmbOfFin hc i)) := by
  have h := hz i.succ (Set.mem_univ _)
  simpa only [Fin.cons_succ] using h

theorem prism_height {hc : s.card = n} {H : ℝ} {z : Fin (n+1) → ℝ}
    (hz : z ∈ prism l m s hc H) : z 0 ∈ Set.Ioc 0 H := by
  have h := hz 0 (Set.mem_univ _)
  simpa only [Fin.cons_zero] using h

theorem prism_bounds {hc : s.card = n} {H : ℝ} {z : Fin (n+1) → ℝ}
    (hs : s ⊆ P) (ho : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → x p ≤ x q)
    (hl : Slots P x m l ε) (hz : z ∈ prism l m s hc H) :
    StrictMono (fun i : Fin n => z i.succ) ∧
      ∀ i : Fin n, z i.succ ∈ Set.Ioc (x (s.orderEmbOfFin hc i))
        (x (s.orderEmbOfFin hc i)+ε) := by
  let e := s.orderEmbOfFin hc
  have hm (i : Fin n) : e i ∈ s := s.orderEmbOfFin_mem hc i
  constructor
  · intro i j hij
    have he := e.strictMono hij
    have h : before x (e i) (e j) := by
      rcases (ho _ (hm i) _ (hm j) he.le).lt_or_eq with h|h
      · exact .inl h
      exact .inr ⟨h,he⟩
    exact ((prism_slice hz i).2.trans (hl.ordered _ (hs (hm i)) _ (hs (hm j)) h)).trans_lt
      (prism_slice hz j).1
  intro i
  exact ⟨(hl.lower _ (hs (hm i))).trans_lt (prism_slice hz i).1,
    (prism_slice hz i).2.trans (hl.upper _ (hs (hm i)))⟩

theorem prism_unique {r : Finset ℕ} {hc : s.card = n} {hr : r.card = n} {H K : ℝ}
    {z : Fin (n+1) → ℝ} (hs : s ⊆ P) (hr' : r ⊆ P) (hl : Slots P x m l ε)
    (hz : z ∈ prism l m s hc H) (hz' : z ∈ prism l m r hr K) : s = r := by
  have he : (s.orderEmbOfFin hc : Fin n → ℕ) = r.orderEmbOfFin hr := by
    funext i
    by_contra h
    have h₁ := hs (s.orderEmbOfFin_mem hc i)
    have h₂ := hr' (r.orderEmbOfFin_mem hr i)
    rcases before_total (x:=x) h with h|h
    · exact (prism_slice hz' i).1.not_ge ((prism_slice hz i).2.trans (hl.ordered _ h₁ _ h₂ h))
    exact (prism_slice hz i).1.not_ge ((prism_slice hz' i).2.trans (hl.ordered _ h₂ _ h₁ h))
  exact Finset.coe_injective (by rw [← s.range_orderEmbOfFin hc,← r.range_orderEmbOfFin hr,he])

theorem prism_measurable (hc : s.card = n) (H : ℝ) : MeasurableSet (prism l m s hc H) := by
  apply (measurableSet_pi (Set.countable_univ : (Set.univ : Set (Fin (n+1))).Countable)).mpr
  left
  intro i _
  cases i using Fin.cases <;> simp only [Fin.cons_succ,Fin.cons_zero] <;> exact measurableSet_Ioc

theorem prism_volume (μ : Measure ℝ) [SigmaFinite μ]
    (hμ : ∀ a b : ℝ, μ (Set.Ioc a b) = ENNReal.ofReal (b-a))
    (hc : s.card = n) (H : ℝ) (hm : ∀ i ∈ s, 0 ≤ m i) :
    product μ (n+1) (prism l m s hc H) =
      ENNReal.ofReal H * ENNReal.ofReal (∏ i ∈ s, m i) := by
  rw [product,prism,Measure.pi_pi,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,hμ,sub_zero,add_sub_cancel_left]
  congr 1
  rw [ENNReal.ofReal_prod_of_nonneg hm]
  have he := s.map_orderEmbOfFin_univ hc
  conv_rhs => rw [← he,prod_map]
  rfl

theorem sum_prism (μ : Measure ℝ) [SigmaFinite μ]
    (hμ : ∀ a b : ℝ, μ (Set.Ioc a b) = ENNReal.ofReal (b-a))
    (Fs : Finset (Finset ℕ)) (H : Finset ℕ → ℝ)
    (hm : ∀ i ∈ P, 0 ≤ m i) (hl : Slots P x m l ε)
    (hc : ∀ s ∈ Fs, s.card = n) (hs : ∀ s ∈ Fs, s ⊆ P)
    (hH : ∀ s ∈ Fs, 0 ≤ H s) (R : Set (Fin (n+1) → ℝ))
    (hR : ∀ s, ∀ h : s ∈ Fs, prism l m s (hc s h) (H s) ⊆ R) :
    ENNReal.ofReal (∑ s ∈ Fs, H s * ∏ i ∈ s, m i) ≤ product μ (n+1) R := by
  let box (s : ↥Fs) := prism l m s.val (hc _ s.property) (H s.val)
  have hd : (↑Fs.attach : Set ↥Fs).PairwiseDisjoint box := by
    intro s _ t _ hne
    exact Set.disjoint_left.mpr fun _ hz hz' => hne (Subtype.ext
      (prism_unique (hs _ s.property) (hs _ t.property) hl hz hz'))
  have hsub : (⋃ s ∈ Fs.attach, box s) ⊆ R := by
    intro z hz
    obtain ⟨s,_,h⟩ := Set.mem_iUnion₂.mp hz
    exact hR _ s.property h
  refine le_trans ?_ (measure_mono hsub)
  rw [measure_biUnion_finset hd (fun s _ => prism_measurable _ _),
    ENNReal.ofReal_sum_of_nonneg (fun s h => mul_nonneg (hH s h)
      (prod_nonneg fun i hi => hm i (hs s h hi))),← Finset.sum_attach]
  exact sum_le_sum fun s _ => le_of_eq (by
    rw [ENNReal.ofReal_mul (hH _ s.property)]
    exact (prism_volume μ hμ _ _ (fun i hi => hm i (hs _ s.property hi))).symm)

end EXBrick.SW613.Volume
end
end

section
/- SPDX-License-Identifier: Apache-2.0
An affine majorant of the price over a simplex. Reciprocal products are
convex on the positive orthant by the elementary tangent inequality for
log. The pairwise conditions handle the product of two affine majorants.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Volume

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def mean (w f : ι → ℝ) : ℝ := ∑ i, w i * f i

theorem mean_add (w f g : ι → ℝ) :
    mean w (fun i => f i + g i) = mean w f + mean w g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem mean_mul_left (w f : ι → ℝ) (c : ℝ) :
    mean w (fun i => c * f i) = c * mean w f := by
  simp only [mean,mul_sum,mul_left_comm]

theorem mean_mul_right (w f : ι → ℝ) (c : ℝ) :
    mean w (fun i => f i * c) = mean w f * c := by
  simp only [mean,sum_mul,mul_assoc]

theorem mean_const (w : ι → ℝ) (hs : ∑ i, w i = 1) (c : ℝ) :
    mean w (fun _ => c) = c := by
  rw [mean,← sum_mul,hs,one_mul]

theorem mean_le {w f g : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    mean w f ≤ mean w g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem pair_majorant {w f g h : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hp : ∀ i j, f i * g j + f j * g i ≤ h i + h j) :
    mean w f * mean w g ≤ mean w h := by
  have hr (i : ι) : f i * mean w g + mean w f * g i ≤ h i + mean w h := by
    have ht := mean_le hw (hp i)
    rwa [mean_add,mean_mul_left,mean_mul_right,mean_add,mean_const w hs] at ht
  have ht := mean_le hw hr
  rw [mean_add,mean_mul_right,mean_mul_left,mean_add,mean_const w hs] at ht
  linarith only [ht]

private theorem product_tangent {x z : κ → ℝ} (hx : ∀ j, 0 < x j) (hz : ∀ j, 0 < z j) :
    1 + ∑ j, (1 - x j / z j) ≤ (∏ j, z j) / ∏ j, x j := by
  have hx' : 0 < ∏ j, x j := prod_pos fun j _ => hx j
  have hz' : 0 < ∏ j, z j := prod_pos fun j _ => hz j
  have h := Real.log_le_sub_one_of_pos (div_pos hz' hx')
  rw [Real.log_div hz'.ne' hx'.ne',Real.log_prod (fun j _ => (hz j).ne'),
    Real.log_prod (fun j _ => (hx j).ne'),← sum_sub_distrib] at h
  have hr : ∑ j, (1 - x j / z j) ≤ ∑ j, (Real.log (z j) - Real.log (x j)) := by
    apply sum_le_sum
    intro j _
    have hh := Real.log_le_sub_one_of_pos (div_pos (hx j) (hz j))
    rw [Real.log_div (hx j).ne' (hz j).ne'] at hh
    linarith only [hh]
  linarith only [hr,h]

theorem reciprocal_mean {w : ι → ℝ} {a : ι → κ → ℝ} {z : κ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ha : ∀ i j, 0 < a i j) (hz : ∀ j, 0 < z j)
    (he : ∀ j, mean w (fun i => a i j) = z j) :
    (∏ j, z j)⁻¹ ≤ mean w (fun i => (∏ j, a i j)⁻¹) := by
  have h := mean_le hw (fun i => product_tangent (ha i) hz)
  have h₀ : mean w (fun i => ∑ j, (1 - a i j / z j)) = 0 := by
    unfold mean
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp only [mul_sub,mul_one,div_eq_mul_inv,← mul_assoc,sum_sub_distrib,hs,← sum_mul]
    change 1 - mean w (fun i => a i j) * (z j)⁻¹ = 0
    rw [he j,mul_inv_cancel₀ (hz j).ne',sub_self]
  rw [mean_add,mean_const w hs,h₀,add_zero] at h
  have hb : 0 < ∏ j, z j := prod_pos fun j _ => hz j
  rw [← one_div,div_le_iff₀ hb,mul_comm]
  simpa only [div_eq_mul_inv,mean_mul_left] using h

theorem envelope {w a b h : ι → ℝ} {d : ι → κ → ℝ} {x z : κ → ℝ} {H F : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hd : ∀ i j, 0 < d i j) (hz : ∀ j, 0 < z j)
    (he : ∀ j, mean w (fun i => d i j) = z j)
    (hx : ∀ j, z j ≤ x j)
    (ha : F ≤ mean w a) (hb : ∀ i, (∏ j, d i j)⁻¹ ≤ b i)
    (hp : ∀ i j, a i * b j + a j * b i ≤ h i + h j)
    (hH : H * ∏ j, x j ≤ F) (hH' : 0 ≤ H) : H ≤ mean w h := by
  have hr := (reciprocal_mean hw hs hd hz he).trans (mean_le hw hb)
  have hz' : 0 < ∏ j, z j := prod_pos fun j _ => hz j
  have h₁ : H * ∏ j, z j ≤ mean w a := (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun j _ => (hz j).le) (fun j _ => hx j)) hH').trans (hH.trans ha)
  have h₂ : 0 ≤ mean w a := (mul_nonneg hH' hz'.le).trans h₁
  have h₃ := (le_div_iff₀ hz').mpr h₁
  rw [div_eq_mul_inv] at h₃
  exact h₃.trans ((mul_le_mul_of_nonneg_left hr h₂).trans (pair_majorant hw hs hp))

end EXBrick.SW613.Volume
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The perspective tΔ/(t+Δ) is concave. A tangent parameter r is supplied
for each simplex so that pricing uses only affine functions of the labels.
-/
noncomputable section
namespace EXBrick.SW613.High

theorem fee_nonneg {t Δ : ℝ} (ht : 0 < t) (hΔ : 0 ≤ Δ) : 0 ≤ fee t Δ := by
  unfold fee
  apply le_min
  · positivity
  split <;> positivity

theorem fee_coarse {t Δ : ℝ} (ht : 0 < t) : fee t Δ * t^2 ≤ 1.126*t := by
  have h : fee t Δ ≤ 1.126/t := min_le_left _ _
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg t)).trans_eq (by field_simp)

theorem fee_linear {t Δ : ℝ} (ht : 0 < t) (hΔ : 0 ≤ Δ) :
    fee t Δ * t^2 ≤ 2.005*Δ + 0.0045*t := by
  have h : fee t Δ ≤ (4.01*(Δ/t)+0.009)/(2*t) := by
    unfold fee
    refine (min_le_right _ _).trans ?_
    split
    · have h' := div_le_div_of_nonneg_left hΔ ht (le_add_of_nonneg_right hΔ)
      exact div_le_div_of_nonneg_right (by linarith only [h']) (by positivity)
    exact le_rfl
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg t)).trans_eq (by field_simp;ring)

theorem fee_tangent {t Δ r : ℝ} (ht : 0 < t) (hΔ : 0 ≤ Δ)
    (h : Δ ≤ 0.99*t) (hr : 0 ≤ r) :
    fee t Δ * t^2 ≤ (2.005*r^2/(1+r)^2 + 0.0045)*t + (2.005/(1+r)^2)*Δ := by
  have h' : fee t Δ ≤ (4.01*(Δ/(t+Δ))+0.009)/(2*t) := by
    unfold fee
    rw [ite_eq_left h]
    exact min_le_right _ _
  have hs : Δ*t/(t+Δ) ≤ (r^2*t+Δ)/(1+r)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [sq_nonneg (r*t-Δ)]
  calc
    _ ≤ ((4.01*(Δ/(t+Δ))+0.009)/(2*t))*t^2 :=
      mul_le_mul_of_nonneg_right h' (sq_nonneg t)
    _ = 2.005*(Δ*t/(t+Δ)) + 0.0045*t := by field_simp; ring
    _ ≤ 2.005*((r^2*t+Δ)/(1+r)^2) + 0.0045*t := by linarith only [hs]
    _ = _ := by ring

end EXBrick.SW613.High
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The stopped sum in one rank is bounded by the volume of a region in one
additional dimension. Use the first-moment estimate on the part of the
prime set that can actually occur, so the restriction at 0.01 is respected.
-/
open Finset MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace EXBrick.SW613.Star
open EXBrick.SW613.Slots EXBrick.SW613.Volume High

def region (ν : ℝ) (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {z | ∃ (u : Fin n → ℝ) (t : ℝ),
    let Δ := 0.613 - (∑ i, u i) - 2*t
    (∀ i, 0.01 ≤ u i ∧ u i ≤ 0.204318) ∧ Monotone u ∧
    (∀ (i : Fin n), i.val = 0 → u i = t) ∧
    (∀ i : Fin n, Odd (Ici i).card → (∑ j ∈ Ici i, u j) + 2*u i ≤ 0.613) ∧
    0 ≤ Δ ∧ Δ < 1.5*t - 0.02356 ∧
    (n = 1 → min 0.200997 (firstCap ν) ≤ t) ∧
    (1 < n → ∀ i, u i ≤ min 0.201 (firstCap ν)) ∧
    (1 < n → ¬ Fits ν (univ.val.map u) t) ∧
    StrictMono (fun i : Fin n => z i.succ) ∧
    (∀ i : Fin n, z i.succ ∈ Set.Ioc (u i) (u i+1/10^10)) ∧
    z 0 ∈ Set.Ioc 0 (fee t Δ / ∏ i, u i)}

variable {ν : ℝ} {n : ℕ} {P s : Finset ℕ} {x w : ℕ → ℝ} {f : Finset ℕ → ℝ}

theorem Bad.low (hs : Bad ν P x w f s) (i : ℕ) (hi : i ∈ s) : 0.01 ≤ x i := by
  have h := hs.ordered _ (min'_mem _ hs.ne) i hi (min'_le _ _ hi)
  linarith only [h,hs.narrow,hs.gap_nonneg]

def height (x : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  if h : s.Nonempty then
    fee (x (s.min' h)) (gap x s (s.min' h)) / (∏ i ∈ s, x i)
  else 0

theorem Bad.height_nonnegative (hs : Bad ν P x w f s) : 0 ≤ height x s := by
  have hx (i : ℕ) (hi : i ∈ s) : 0 < x i :=
    lt_of_lt_of_le (by norm_num) (hs.low i hi)
  rw [height,dite_eq_left hs.ne]
  exact div_nonneg (fee_nonneg (hx _ (min'_mem _ _)) hs.gap_nonneg)
    (prod_pos hx).le

theorem Bad.cost_height (hs : Bad ν P x w f s) :
    f s ≤ height x s * ∏ i ∈ s, (w i * x i) := by
  have hx : 0 < ∏ i ∈ s, x i := prod_pos fun i hi =>
    lt_of_lt_of_le (by norm_num) (hs.low i hi)
  rw [height,dite_eq_left hs.ne,prod_mul_distrib,mul_left_comm,div_mul_cancel₀ _ hx.ne']
  exact hs.cost

theorem Bad.region_bound {l : ℕ → ℝ} (hs : Bad ν P x w f s)
    (hc : s.card = n) (hu : ∀ i ∈ P, x i ≤ 0.204318)
    (hl : Slots (P.filter (fun i => 0.01 ≤ x i)) x (fun i => w i * x i) l (1/10^10)) :
    prism l (fun i => w i * x i) s hc (height x s) ⊆ region ν n := by
  intro z hz
  let e := s.orderEmbOfFin hc
  let u := fun i => x (e i)
  let t := x (s.min' hs.ne)
  have hm (i : Fin n) : e i ∈ s := s.orderEmbOfFin_mem hc i
  have hmap : univ.map e.toEmbedding = s := s.map_orderEmbOfFin_univ hc
  have hsum : ∑ i ∈ s, x i = ∑ i, u i := by
    conv_lhs => rw [← hmap,sum_map]
    rfl
  have hp : ∏ i ∈ s, x i = ∏ i, u i := by
    conv_lhs => rw [← hmap,prod_map]
    rfl
  have hg : gap x s (s.min' hs.ne) = 0.613 - (∑ i, u i) - 2*t := by
    rw [gap,hsum]
  have hsub : s ⊆ P.filter (fun i => 0.01 ≤ x i) :=
    fun i hi => mem_filter.mpr ⟨hs.sub hi,hs.low i hi⟩
  obtain ⟨h₁,h₂⟩ := prism_bounds hsub hs.ordered hl hz
  refine ⟨u,t,fun i => ⟨hs.low _ (hm i),hu _ (hs.sub (hm i))⟩,
    fun i j h => hs.ordered _ (hm i) _ (hm j) (e.monotone h),?_,?_,
    hg ▸ hs.gap_nonneg,hg ▸ hs.narrow,fun h => hs.single (hc.trans h),
    fun h i => hs.cap (by omega) _ (hm i),?_,h₁,h₂,?_⟩
  · intro i hi
    obtain ⟨i,h⟩ := i
    change i = 0 at hi
    subst i
    exact congrArg x (orderEmbOfFin_zero hc h)
  · intro i hi
    have he : s.filter (e i ≤ ·) = (Ici i).map e.toEmbedding := by
      conv_lhs => rw [← hmap,filter_map]
      congr 1
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_Ici]
      exact e.le_iff_le
    have ho : Odd (s.filter (e i ≤ ·)).card := by rwa [he,card_map]
    have hh := hs.cubes _ (hm i) ho
    rw [gap,he,sum_map] at hh
    change 0 ≤ 0.613 - (∑ j ∈ Ici i, u j) - 2*u i at hh
    linarith only [hh]
  · intro h
    have he : s.val.map x = univ.val.map u := by
      conv_lhs => rw [← hmap,Finset.map_val,Multiset.map_map]
      rfl
    rw [← he]
    exact hs.blocked (by omega)
  have hh := prism_height hz
  rwa [height,dite_eq_left hs.ne,hg,hp] at hh

theorem rank_bound (μ : Measure ℝ) [SigmaFinite μ]
    (hμ : ∀ a b : ℝ, μ (Set.Ioc a b) = ENNReal.ofReal (b-a))
    (Fs : Finset (Finset ℕ)) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hu : ∀ i ∈ P, x i ≤ 0.204318)
    (hm : ∀ a b : ℝ, 0.01 ≤ a → a ≤ b → b ≤ 1 →
      (∑ i ∈ P with a ≤ x i ∧ x i ≤ b, w i * x i) ≤ b-a+1/10^10)
    (hs : ∀ s ∈ Fs, Bad ν P x w f s) (hc : ∀ s ∈ Fs, s.card = n) :
    ENNReal.ofReal (∑ s ∈ Fs, f s) ≤ product μ (n+1) (region ν n) := by
  let Q := P.filter (fun i => 0.01 ≤ x i)
  let m := fun i => w i * x i
  have hn (i : ℕ) (hi : i ∈ Q) : 0 ≤ m i := mul_nonneg (hw i (mem_filter.mp hi).1)
    ((show (0:ℝ) ≤ 0.01 by norm_num).trans (mem_filter.mp hi).2)
  have hmass (p : ℕ) (hp : p ∈ Q) (q : ℕ) (hq : q ∈ Q) (hpq : x p ≤ x q) :
      (∑ i ∈ Q with x p ≤ x i ∧ x i ≤ x q, m i) ≤ x q-x p+1/10^10 := by
    have h₀ := (mem_filter.mp hp).2
    have h₁ := hu q (mem_filter.mp hq).1
    have he : Q.filter (fun i => x p ≤ x i ∧ x i ≤ x q) =
        P.filter (fun i => x p ≤ x i ∧ x i ≤ x q) := by
      ext i
      simp only [Q,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h₀.trans h.2.1⟩,h.2⟩⟩
    rw [he]
    exact hm _ _ h₀ hpq (by linarith only [h₁])
  obtain ⟨l,hl⟩ := EXBrick.SW613.Slots.assign hn hmass
  have hsub (s : Finset ℕ) (h : s ∈ Fs) : s ⊆ Q := fun i hi =>
    mem_filter.mpr ⟨(hs s h).sub hi,(hs s h).low i hi⟩
  have hH (s : Finset ℕ) (h : s ∈ Fs) := (hs s h).height_nonnegative
  exact (ENNReal.ofReal_le_ofReal (sum_le_sum (fun s h => (hs s h).cost_height))).trans
    (sum_prism μ hμ Fs (height x) hn hl hc hsub hH _ (fun s h =>
      (hs s h).region_bound (hc s h) hu hl))

end EXBrick.SW613.Star
end
end

section
/- SPDX-License-Identifier: Apache-2.0
The single-prime end cells can be summed directly. Pairing each ordered
pair with its reverse gives the factor one half for a linear cost.
-/
open Finset
open scoped Classical
noncomputable section
namespace EXBrick.SW613.Star
open High

variable {ν a r : ℝ} {P s : Finset ℕ} {x w : ℕ → ℝ} {f : Finset ℕ → ℝ}

private theorem sum_linear {I : Finset ℕ} {m : ℕ → ℝ} {b : ℝ}
    (hn : ∀ i ∈ I, 0 ≤ m i)
    (hm : ∀ i ∈ I, (∑ j ∈ I with x j ≤ x i, m j) ≤ x i - a) :
    (∑ i ∈ I, m i * (b-x i)) ≤ (b-a)^2/2 := by
  let M := ∑ i ∈ I, m i
  let A (i j : ℕ) := if x j ≤ x i then m i*m j else 0
  have h₀ : M^2 ≤ ∑ i ∈ I, ∑ j ∈ I, (A i j + A j i) := by
    rw [sq]
    unfold M
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have h : 0 ≤ m i*m j := mul_nonneg (hn i hi) (hn j hj)
    unfold A
    rw [mul_comm (m j)]
    split_ifs <;> linarith
  have h₁ : ∑ i ∈ I, ∑ j ∈ I, A i j ≤ ∑ i ∈ I, m i * (x i - a) := by
    apply sum_le_sum
    intro i hi
    have h := mul_le_mul_of_nonneg_left (hm i hi) (hn i hi)
    rw [sum_filter,mul_sum] at h
    simpa only [A,mul_ite,mul_zero] using h
  simp only [sum_add_distrib] at h₀
  rw [sum_comm (f := fun i j => A j i)] at h₀
  have h₂ : (∑ i ∈ I, m i * (b-x i)) + (∑ i ∈ I, m i * (x i-a)) = M*(b-a) := by
    rw [← sum_add_distrib]
    unfold M
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  nlinarith only [h₀,h₁,h₂,sq_nonneg (M-(b-a))]

def topSlope (r : ℝ) := 6.015/(1+r)^2
def topConstant (r : ℝ) :=
  (2.005*r^2/(1+r)^2+0.0045)*0.204318 + (2.005/(1+r)^2)*0.000046

def topPrice (a r : ℝ) :=
  let B := 0.204318-(a-1/10^10)
  (topSlope r * (B^2/2) + topConstant r * B) / a^3

private theorem one_rate {t : ℝ} (ht : 0.1934 ≤ t) (ht' : t ≤ 0.204318)
    (hr : 0 ≤ r) :
    fee t (0.613-t-2*t) * t^2 ≤ topSlope r * (0.204318-t) + topConstant r := by
  have h := fee_tangent (t:=t) (Δ:=0.613-t-2*t) (by linarith) (by linarith)
    (by linarith) hr
  unfold topSlope topConstant
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left ht'
    (by positivity : 0 ≤ 2.005*r^2/(1+r)^2+0.0045)) le_rfl).trans_eq ?_)
  ring

theorem one_bound (Fs : Finset (Finset ℕ)) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hu : ∀ i ∈ P, x i ≤ 0.204318)
    (hm : ∀ a b : ℝ, 0.01 ≤ a → a ≤ b → b ≤ 1 →
      (∑ i ∈ P with a ≤ x i ∧ x i ≤ b, w i * x i) ≤ b-a+1/10^10)
    (hs : ∀ s ∈ Fs, Bad ν P x w f s) (hc : ∀ s ∈ Fs, s.card = 1)
    (ha : 0.1934 ≤ a) (ha' : a ≤ min 0.200997 (firstCap ν)) (hr : 0 ≤ r) :
    (∑ s ∈ Fs, f s) ≤ topPrice a r := by
  let I := P.filter (fun i => a ≤ x i ∧ x i ≤ 0.204318)
  let m := fun i => w i * x i
  let g := fun i => m i * (topSlope r * (0.204318-x i) + topConstant r)
  have ha₀ : 0 < a := by linarith
  have ha₁ : a ≤ 0.204318 := by linarith [ha'.trans (min_le_left _ _)]
  have hn (i : ℕ) (hi : i ∈ I) : 0 ≤ m i := mul_nonneg
    (hw _ (mem_filter.mp hi).1) (ha₀.le.trans (mem_filter.mp hi).2.1)
  have hC : 0 ≤ topConstant r := by unfold topConstant; positivity
  have hD : 0 ≤ topSlope r := by unfold topSlope; positivity
  have hg (i : ℕ) (hi : i ∈ I) : 0 ≤ g i := mul_nonneg (hn i hi)
    (add_nonneg (mul_nonneg hD (sub_nonneg.mpr (mem_filter.mp hi).2.2)) hC)
  have he (s : Finset ℕ) (h : s ∈ Fs) : s = {s.min' (hs s h).ne} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (min'_mem _ _))
      (by rw [hc _ h,card_singleton])).symm
  let p := fun s : Finset ℕ => if h : s.Nonempty then s.min' h else 0
  have hp (s : Finset ℕ) (h : s ∈ Fs) : p s = s.min' (hs s h).ne :=
    dite_eq_left (hs s h).ne
  have hmem (s : Finset ℕ) (h : s ∈ Fs) : p s ∈ I := by
    rw [hp s h]
    have hh := (hs s h).sub (min'_mem _ (hs s h).ne)
    exact mem_filter.mpr ⟨hh,ha'.trans ((hs s h).single (hc _ h)),hu _ hh⟩
  have hinj : Set.InjOn p Fs := by
    intro s h t h' he'
    have hs' : s = {p s} := by rw [hp s h]; exact he _ h
    have ht' : t = {p t} := by rw [hp t h']; exact he _ h'
    exact hs'.trans ((congrArg (fun i => ({i} : Finset ℕ)) he').trans ht'.symm)
  have hcost (s : Finset ℕ) (h : s ∈ Fs) : f s * a^3 ≤ g (p s) := by
    have hp' := hmem s h
    have ht := (mem_filter.mp hp').2.1
    have ht' := (mem_filter.mp hp').2.2
    have hx := ha₀.trans_le ht
    have hw' := hw _ (mem_filter.mp hp').1
    have he' : s = {p s} := by rw [hp s h]; exact he _ h
    have h₁ : f s ≤ w (p s) * fee (x (p s)) (0.613-x (p s)-2*x (p s)) := by
      refine (hs s h).cost.trans_eq ?_
      rw [← hp s h,gap]
      have hf (v : ℕ → ℝ) : ∑ i ∈ s, v i = v (p s) := by
        conv_lhs => rw [he',sum_singleton]
      have hf' : ∏ i ∈ s, w i = w (p s) := by
        conv_lhs => rw [he',prod_singleton]
      rw [hf,hf']
    have h₂ := fee_nonneg (Δ:=0.613-x (p s)-2*x (p s)) hx (by linarith)
    calc
      _ ≤ (w (p s) * fee (x (p s)) (0.613-x (p s)-2*x (p s))) * x (p s)^3 :=
        mul_le_mul h₁ (pow_le_pow_left₀ ha₀.le ht 3) (by positivity) (mul_nonneg hw' h₂)
      _ = m (p s) * (fee (x (p s)) (0.613-x (p s)-2*x (p s)) * x (p s)^2) := by
        unfold m
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_rate (ha.trans ht) ht' hr) (hn _ hp')
  have hi : Fs.image p ⊆ I := by
    intro i h
    obtain ⟨s,h',rfl⟩ := mem_image.mp h
    exact hmem s h'
  have hlin : ∑ i ∈ I, m i * (0.204318-x i) ≤ (0.204318-(a-1/10^10))^2/2 := by
    apply sum_linear hn
    intro i hi
    obtain ⟨_,ha',hb⟩ := mem_filter.mp hi
    have hI : I.filter (fun j => x j ≤ x i) = P.filter (fun j => a ≤ x j ∧ x j ≤ x i) := by
      ext j
      simp only [I,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.trans hb⟩,h.2.2⟩⟩
    rw [hI,sub_sub_eq_add_sub]
    exact (hm _ _ (by linarith) ha' (by linarith)).trans_eq (by ring)
  have hmass : ∑ i ∈ I, m i ≤ 0.204318-(a-1/10^10) :=
    (hm a 0.204318 (by linarith) ha₁ (by norm_num)).trans_eq (by ring)
  rw [topPrice,le_div_iff₀ (by positivity),sum_mul]
  refine (sum_le_sum hcost).trans ?_
  rw [← sum_image hinj]
  refine (sum_le_sum_of_subset_of_nonneg hi (fun i h _ => hg i h)).trans ?_
  have hform : (∑ i ∈ I, g i) = topSlope r * (∑ i ∈ I, m i * (0.204318-x i)) +
      topConstant r * ∑ i ∈ I, m i := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold g; ring
  rw [hform]
  exact add_le_add (mul_le_mul_of_nonneg_left hlin hD) (mul_le_mul_of_nonneg_left hmass hC)

def middle (ν : ℝ) : Prop := 0.1858 ≤ ν-0.00002 ∧ ν-0.00002 ≤ 0.201

def oneBudget (ν : ℝ) : ℝ := if middle ν then 0.0475 else 0.0045

theorem one_budget (Fs : Finset (Finset ℕ)) (hw : ∀ i ∈ P, 0 ≤ w i)
    (hu : ∀ i ∈ P, x i ≤ 0.204318)
    (hm : ∀ a b : ℝ, 0.01 ≤ a → a ≤ b → b ≤ 1 →
      (∑ i ∈ P with a ≤ x i ∧ x i ≤ b, w i * x i) ≤ b-a+1/10^10)
    (hs : ∀ s ∈ Fs, Bad ν P x w f s) (hc : ∀ s ∈ Fs, s.card = 1) :
    (∑ s ∈ Fs, f s) ≤ oneBudget ν := by
  have hl (a r : ℝ) (ha : 0.1934 ≤ a) (ha' : a ≤ min 0.200997 (firstCap ν))
      (hr : 0 ≤ r) := one_bound Fs hw hu hm hs hc ha ha' hr
  unfold oneBudget
  split
  · have h₀ : 0.1934 ≤ firstCap ν := by
      unfold firstCap
      rw [le_max_iff]
      by_cases h : 0.1934 ≤ ν-0.00002
      · exact .inl h
      exact .inr (by linarith)
    refine (hl 0.1934 0.08 le_rfl (le_min (by norm_num) h₀) (by norm_num)).trans ?_
    norm_num [topPrice,topConstant,topSlope]
  next h =>
    have h₀ : 0.200997 ≤ firstCap ν := by
      unfold firstCap
      rw [le_max_iff]
      by_cases h' : 0.1858 ≤ ν-0.00002
      · have : ¬ν-0.00002 ≤ 0.201 := fun h'' => h ⟨h',h''⟩
        exact .inl (by linarith)
      exact .inr (by linarith)
    refine (hl 0.200997 0 (by norm_num) (le_min le_rfl h₀) le_rfl).trans ?_
    norm_num [topPrice,topConstant,topSlope]

end EXBrick.SW613.Star
end
end
