import Conjectures.Goldbach.Hpz85sArcs
import Mathlib
/- A minimum-index argument for the forest, followed by a disjoint lift of
   the grid cells. Inspired by Le Cao, GRID-LIFT and the task description. -/
open MeasureTheory Finset
namespace Lift85
noncomputable section
open Classical
abbrev I := Set.Ico (0:ℝ) 1
abbrev m : Set ℝ → ℝ := volume.real
def bad (n : ℕ) (b t : ℝ) := {x : ℝ | x ∈ I ∧ Int.fract ((n:ℝ)*x+t) < b}
def F (n m : ℕ) (b c : ℝ) :=
  let a : ℝ := ↑(n / Nat.gcd n m)
  let d : ℝ := ↑(m / Nat.gcd n m)
  let u := Int.fract (d*b)
  let v := Int.fract (a*c)
  b*c + (max 0 (u+v-1) - u*v)/(a*d)
lemma fin {S : Set ℝ} (h : S ⊆ I) : volume S ≠ ⊤ := measure_ne_top_of_subset h (by simp [I,Real.volume_Ico])
lemma mb (n) (b t : ℝ) : MeasurableSet (bad n b t) :=
  (show MeasurableSet I from measurableSet_Ico).inter (measurableSet_lt
    (show Measurable (fun x : ℝ => Int.fract ((n:ℝ)*x+t)) by fun_prop)
    (measurable_const (a:=b)))

lemma cover {k : ℕ} (B : Fin k → Set ℝ) (hm : ∀ i, MeasurableSet (B i)) (hi : ∀ i, B i ⊆ I)
    (p : Fin k → Fin k) (b w : Fin k → ℝ) (hb : ∀ i, m (B i) ≤ b i)
    (hw : ∀ i, w i ≤ m (B i ∩ B (p i))) :
    m (⋃ i, B i) ≤ (∑ i, b i) - (∑ i ∈ univ.filter (fun i => p i < i), w i) := by
  let A := fun i => if p i < i then B i \ B (p i) else B i
  have sub : (⋃ i, B i) ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    let T := univ.filter fun j => x ∈ B j
    have hn : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    let j := T.min' hn
    have hj := (mem_filter.mp (T.min'_mem hn)).2
    refine Set.mem_iUnion.mpr ⟨j,?_⟩
    unfold A
    split
    · next h => exact ⟨hj,fun hp => h.not_ge (T.min'_le (p j) (mem_filter.mpr ⟨mem_univ _,hp⟩))⟩
    · exact hj
  have hfin : (⋃ i, A i) ⊆ I := Set.iUnion_subset fun i => by
    unfold A
    split
    · exact Set.sdiff_subset.trans (hi i)
    · exact hi i
  refine (measureReal_mono sub (fin hfin)).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  rw [sum_filter, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold A
  by_cases h : p i < i
  · rw [ite_eq_left h, ite_eq_left h,show B i \ B (p i) = B i \ (B i ∩ B (p i)) by ext; simp]
    rw [measureReal_sdiff Set.inter_subset_left ((hm i).inter (hm _)) (fin (hi i))]
    exact sub_le_sub (hb i) (hw i)
  · simp [h,hb i]

lemma liftGrid (q h : ℕ) (A V B : Set ℝ) (hq : 0 < q) (hA : MeasurableSet A)
    (hv : V ⊆ I) (hm : MeasurableSet V) (hb : B ⊆ I)
    (hb' : ∀ x ∈ I, x ∈ A → Int.fract ((q:ℝ)*x) ∈ V → x ∈ B)
    (hh : ∀ u ∈ V, h ≤ ((range q).filter fun j : ℕ => (u+(j:ℝ))/(q:ℝ) ∈ A).card) :
    (h:ℝ) * m V ≤ (q:ℝ) * m B := by
  let H := fun j : ℕ => V ∩ ((fun u : ℝ => (u+(j:ℝ))/(q:ℝ)) ⁻¹' A)
  let D := fun j : ℕ => (fun x : ℝ => (q:ℝ)*x + -(j:ℝ)) ⁻¹' H j
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have mh (j) : MeasurableSet (H j) := hm.inter (hA.preimage (by fun_prop))
  have md (j) : MeasurableSet (D j) := (mh j).preimage (by fun_prop)
  have h1 : (h:ℝ) * m V ≤ ∑ j ∈ range q, m (H j) := by
    have hc : Integrable (V.indicator (fun _ => (h:ℝ))) volume :=
      (integrable_indicator_iff hm).mpr (integrableOn_const (fin hv))
    have hi (j) (_ : j ∈ range q) : Integrable ((H j).indicator (1 : ℝ → ℝ)) volume :=
      (integrable_indicator_iff (mh j)).mpr (integrableOn_const (fin (Set.inter_subset_left.trans hv)))
    have hle : ∫ u, V.indicator (fun _ => (h:ℝ)) u ≤
        ∫ u, ∑ j ∈ range q, (H j).indicator (1 : ℝ → ℝ) u := by
      refine integral_mono hc (integrable_finsetSum _ hi) fun u => ?_
      by_cases hu : u ∈ V
      · simp only [Set.indicator_of_mem hu]
        have he : ∀ j, (H j).indicator (1 : ℝ → ℝ) u =
            if (u+(j:ℝ))/(q:ℝ) ∈ A then (1:ℝ) else 0 := by
          intro j; simp [H,Set.indicator,hu]
        simp_rw [he]
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast hh _ hu
      · simp [Set.indicator,H,hu]
    rw [integral_indicator_const _ hm,integral_finsetSum _ hi,smul_eq_mul,mul_comm] at hle
    exact hle.trans (le_of_eq (sum_congr rfl fun j _ => integral_indicator_one (mh j)))
  have scale (j) : m (H j) = (q:ℝ) * m (D j) := by
    have hmu : volume (D j) = ENNReal.ofReal |(q:ℝ)⁻¹| * volume (H j) := by
      exact (Real.volume_preimage_mul_left hp.ne' ((fun x => x + -(j:ℝ)) ⁻¹' H j)).trans
        (by rw [measure_preimage_add_right])
    simp only [m, measureReal_def,hmu,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_pos.mpr hp).le,
      abs_of_pos (inv_pos.mpr hp)]
    field_simp
  have fd (x : ℝ) (j : ℕ) (hx : x ∈ D j) :
      Int.fract ((q:ℝ)*x) = (q:ℝ)*x + -(j:ℝ) := by
    calc
      _ = Int.fract ((q:ℝ)*x + -(j:ℝ) + (j:ℝ)) := by ring_nf
      _ = _ := by rw [Int.fract_add_natCast,Int.fract_eq_self];exact hv hx.1
  have sub (j) (hj : j ∈ range q) : D j ⊆ B := by
    intro x hx
    let u := (q:ℝ)*x + -(j:ℝ)
    have hu : u ∈ V := hx.1
    have he : (u+j)/q = x := by unfold u;field_simp;ring
    have hn : (j:ℝ)+1 ≤ q := by exact_mod_cast (show j+1 ≤ q from mem_range.mp hj)
    apply hb'
    · rw [← he]
      exact ⟨div_nonneg (add_nonneg (hv hu).1 (Nat.cast_nonneg _)) hp.le,
        (div_lt_one hp).mpr (by linarith [(hv hu).2])⟩
    · exact he ▸ (show (u+j)/q ∈ A from hx.2)
    · rw [fd x j hx];exact hu
  have hd : (↑(range q) : Set ℕ).PairwiseDisjoint D := by
    intro i _ j _ h
    apply Set.disjoint_left.mpr
    intro x hi hj
    have := (fd x i hi).symm.trans (fd x j hj)
    exact h (by exact_mod_cast (show (i:ℝ) = j by linarith))
  refine h1.trans ?_
  simp_rw [scale]
  rw [← mul_sum,← measureReal_biUnion_finset hd (fun j _ => md j)
    (fun j hj => fin ((sub j hj).trans hb))]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.iUnion₂_subset sub) (fin hb)) hp.le

lemma arcs (n l : ℕ) (b c t : ℝ) (hn : 0 < n) (hl : 0 < l) (hb : 0 ≤ b) (hB : b ≤ 1)
    (hc : 0 ≤ c) (hC : c ≤ 1) :
    IsLeast {z : ℝ | ∃ s : ℝ, z = m (bad n b t ∩ bad l c s)} (F n l b c) :=
  Conjectures.Goldbach.Hpz85sArcs n l b c t hn hl hb hB hc hC

lemma onebad (n : ℕ) (b t : ℝ) (hn : 0 < n) (hb : 0 ≤ b) (hB : b ≤ 1) :
    m (bad n b t) ≤ b := by
  obtain ⟨s,hs⟩ := (arcs n n b 1 t hn hn hb hB zero_le_one le_rfl).1
  change F n n b 1 = m (bad n b t ∩ bad n 1 s) at hs
  have hu : bad n b t ∩ bad n 1 s = bad n b t := Set.inter_eq_left.mpr fun x h =>
    ⟨h.1,Int.fract_lt_one _⟩
  rw [hu] at hs
  have hf : F n n b 1 = b := by
    simp [F,Nat.div_self hn, max_eq_left (sub_nonpos.mpr (Int.fract_lt_one b).le)]
  exact hs.symm.le.trans hf.le
end
end Lift85
open Lift85


theorem Conjectures.Goldbach.Hpz85sLift : (by
  classical
  exact
    let mu := fun S : Set ℝ => (MeasureTheory.volume S).toReal
    let bad := fun (n : ℕ) (b t : ℝ) => {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧ Int.fract ((n:ℝ)*x+t) < b}
    let F := fun (n m : ℕ) (b c : ℝ) =>
      let a : ℝ := ↑(n / Nat.gcd n m)
      let d : ℝ := ↑(m / Nat.gcd n m)
      let u := Int.fract (d*b)
      let v := Int.fract (a*c)
      b*c + (max 0 (u+v-1) - u*v)/(a*d)
    ∀ (k : ℕ) (n : Fin k → ℕ) (b : Fin k → ℝ) (p : Fin k → Fin k),
      (∀ i, 0 < n i ∧ 0 ≤ b i ∧ b i ≤ 1) → (∀ i, p i ≤ i) →
      let E := Finset.univ.filter fun i => p i < i
      let L := ∑ i ∈ E, F (n i) (n (p i)) (b i) (b (p i))
      ∀ (q h : ℕ) (t : Fin k → ℝ) (A D : Set ℝ), 0 < q → h ≤ q →
        MeasurableSet A → MeasurableSet D → D ⊆ Set.Ico (0:ℝ) 1 →
        (∀ u ∈ Set.Ico (0:ℝ) 1, u ∉ D →
          h ≤ ((Finset.range q).filter fun j => (u+(j:ℝ))/(q:ℝ) ∈ A).card) →
        (h:ℝ) * (1 - mu D - (∑ i, b i) + L) ≤
          (q:ℝ) * mu {x : ℝ | x ∈ Set.Ico (0:ℝ) 1 ∧ x ∈ A ∧
            ∀ i, Int.fract ((q:ℝ)*x) ∉ bad (n i) (b i) (t i)}) := by
  classical
  dsimp only
  intro k n b p hn _ q h t A D hq _ ma md hd hit
  let B := fun i => bad (n i) (b i) (t i)
  let w := fun i => F (n i) (n (p i)) (b i) (b (p i))
  let V := I \ (D ∪ ⋃ i, B i)
  let U := {x : ℝ | x ∈ I ∧ x ∈ A ∧ ∀ i, Int.fract ((q:ℝ)*x) ∉ B i}
  have hm (i) : MeasurableSet (B i) := mb _ _ _
  have hi (i) : B i ⊆ I := fun _ h => h.1
  have hb (i) : m (B i) ≤ b i := onebad _ _ _ (hn i).1 (hn i).2.1 (hn i).2.2
  have hw (i) : w i ≤ m (B i ∩ B (p i)) :=
    (arcs _ _ _ _ (t i) (hn i).1 (hn (p i)).1 (hn i).2.1 (hn i).2.2
      (hn (p i)).2.1 (hn (p i)).2.2).2 ⟨t (p i),rfl⟩
  have hcov := Lift85.cover B hm hi p b w hb hw
  have hu : D ∪ (⋃ i, B i) ⊆ I := Set.union_subset hd (Set.iUnion_subset hi)
  have hmu := md.union (MeasurableSet.iUnion hm)
  have mv : MeasurableSet V := (show MeasurableSet I from measurableSet_Ico).diff hmu
  have hv : V ⊆ I := Set.sdiff_subset
  have hv' : 1 - m D - ∑ i, b i + (∑ i ∈ univ.filter (fun i => p i < i), w i) ≤ m V := by
    have hV : m V = 1 - m (D ∪ ⋃ i, B i) := by
      unfold m V
      rw [measureReal_sdiff hu hmu (fin (Set.Subset.refl I)),Real.volume_real_Ico]
      norm_num
    have he := measureReal_union_le (μ:=volume) D (⋃ i, B i)
    unfold m at *
    linarith
  refine (mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg (α:=ℝ) h)).trans ?_
  apply liftGrid q h A V U hq ma hv mv (fun _ h => h.1)
  · intro x hx ha hf
    exact ⟨hx,ha,fun i hi => hf.2 (Or.inr (Set.mem_iUnion.mpr ⟨i,hi⟩))⟩
  · intro u hu
    have ht := hit u hu.1 (fun hud => hu.2 (Or.inl hud))
    have eq : ((range q) : Finset ℝ) = (range q).image (fun j : ℕ => (j:ℝ)) := by
      ext x
      simp
    rw [eq,filter_image,card_image_of_injective _ (show Function.Injective (fun j : ℕ => (j:ℝ))
      from Nat.cast_injective)] at ht
    exact ht
