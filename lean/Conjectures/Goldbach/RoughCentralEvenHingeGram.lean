import Mathlib
import Conjectures.Goldbach.RoughAllRankHingeIsometry
import Conjectures.Goldbach.RoughSimplexLaplaceGram

noncomputable section
namespace Cen
open Finset MeasureTheory
open scoped Classical
def lift (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) :=
  if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
def mass (k : ℕ) (u : ℝ) (A : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) :=
  let x := lift k u y
  if ∀ i, 0 < x i then A x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
def F (k : ℕ) (x : Fin (k+1) → ℝ) (t : ℝ) :=
  ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
    (-1:ℝ)^J.card * max (t - ∑ i ∈ J, x i) 0
def I (u s t : ℝ) (k : ℕ) := mass k u (fun x => F k x s * F k x t)
def L (a : ℝ) := if a ≤ 1/2 then (1-a) * Real.log (2*(1-a)) - 1/2 + a else 0
def C (s t : ℝ) := s/2 - L 0 + L s + L t / 2 - L (s+t) / 2
def O (u s t : ℝ) := min u s - max (u-t) 0 / 2 + max (u-(s+t)) 0 / 2
def evenI (u s t : ℝ) (k : ℕ) (y : Fin k → ℝ) := if Even (k+1) then I u s t k y else 0
def oddI (u s t : ℝ) (k : ℕ) (y : Fin k → ℝ) := if Even (k+1) then 0 else I u s t k y
def piece (s t : ℝ) (k : ℕ) (y : Fin k → ℝ) :=
  if 4 ≤ k+1 ∧ Even (k+1) ∧ ∀ i, lift k 1 y i ≤ 1/2 then I 1 s t k y else 0
def rem (s t : ℝ) (k : ℕ) (y : Fin k → ℝ) :=
  ∑ i, (if 1/2 < lift k 1 y i then (1:ℝ) else 0) * evenI 1 s t k y
def Gram := ∀ u s t : ℝ, 0 < u → 0 ≤ s → 0 ≤ t →
    (∀ k, Integrable (I u s t k)) ∧ HasSum (fun k => ∫ y, I u s t k y) (min u (min s t))
end Cen
end


noncomputable section
namespace Cen
open MeasureTheory Finset

private def reflect (k : ℕ) (u : ℝ) : ((Fin k → ℝ) × ℝ) ≃ᵐ ((Fin k → ℝ) × ℝ) where
  toFun p := (p.1, (u - ∑ i, p.1 i) - p.2)
  invFun p := (p.1, (u - ∑ i, p.1 i) - p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : (Fin k → ℝ) × ℝ => (p.1, (u - ∑ i, p.1 i) - p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : (Fin k → ℝ) × ℝ => (p.1, (u - ∑ i, p.1 i) - p.2))
    fun_prop

private theorem mp_reflect (k : ℕ) (u : ℝ) :
    MeasurePreserving (reflect k u) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure (Fin k → ℝ))).skew_product
    (g := fun (x : Fin k → ℝ) (t : ℝ) => (u - ∑ i, x i) - t)
    (by unfold Function.uncurry; fun_prop)
    (Filter.Eventually.of_forall fun x => ((volume : Measure ℝ).measurePreserving_sub_left (u - ∑ i, x i)).map_eq)

theorem exch (k : ℕ) (u : ℝ) (i : Fin (k+1)) :
    ∃ e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ), MeasurePreserving e volume volume ∧
      ∀ y, lift k u (e y) = lift k u y ∘ Equiv.swap i (Fin.last k) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ⟨MeasurableEquiv.refl _, MeasurePreserving.id _, by simp⟩
  cases k with
  | zero => exact Fin.elim0 j
  | succ n =>
    let a := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
    let b := a.trans (MeasurableEquiv.prodComm)
    have ha : MeasurePreserving a volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) j
    have hb : MeasurePreserving b volume volume := by
      change MeasurePreserving (Prod.swap ∘ a) (volume) (volume.prod volume)
      exact Measure.measurePreserving_swap.comp ha
    let e := b.trans ((reflect n u).trans b.symm)
    refine ⟨e, hb.symm.comp ((mp_reflect n u).comp hb), ?_⟩
    intro y
    have hy : b (e y) = reflect n u (b y) := b.apply_symm_apply _
    have he1 : (fun l => e y (j.succAbove l)) = fun l => y (j.succAbove l) :=
      congrArg Prod.fst hy
    have he2 : e y j = u - (∑ l, y (j.succAbove l)) - y j := congrArg Prod.snd hy
    have hh (v : Fin (n+1) → ℝ) (l : Fin (n+1)) :
        lift (n+1) u v l.castSucc = v l := by simp [lift,l.isLt]
    have hl (v : Fin (n+1) → ℝ) :
        lift (n+1) u v (Fin.last (n+1)) = u - (∑ l, v (j.succAbove l)) - v j := by
      simp [lift,Fin.sum_univ_succAbove v j];ring
    ext1 l
    simp only [Function.comp_apply]
    refine Fin.lastCases ?_ (fun m => ?_) l
    · rw [Equiv.swap_apply_right,hl,hh,he2,he1];ring
    · by_cases hm : m = j
      · subst m;rw [Equiv.swap_apply_left,hh,he2,hl]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using hm) (Fin.castSucc_ne_last _),hh,hh]
        obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hm
        exact congrFun he1 l


open scoped Classical
open Filter
private theorem perm_F (f : ℝ) (k : ℕ) (x : Fin (k+1) → ℝ)
    (σ : Equiv.Perm (Fin (k+1))) : F k (x ∘ σ) f = F k x f := by
  unfold F
  refine Finset.sum_nbij (fun J => J.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro J _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro J1 _ J2 _ h; exact Finset.map_injective σ.toEmbedding h
  · intro K _
    refine ⟨K.map σ.symm.toEmbedding, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    ext i; simp
  · intro J _
    rw [Finset.card_map, Finset.sum_map]
    rfl

theorem lift_sum (n : ℕ) (u : ℝ) (y : Fin n → ℝ) :
    (∑ i, lift n u y i) = u := by
  rw [Fin.sum_univ_castSucc]
  simp [lift]


private theorem cons_F (n : ℕ) (x : Fin (n+1) → ℝ) (hx : ∀ i, 0 < x i)
    (r s : ℝ) (hrs : s ≤ r) : F (n+1) (Fin.cons r x) s = F n x s := by
  have h0 (J : Finset (Fin (n+1))) : (0 : Fin (n+2)) ∉ J.image Fin.succ := by simp
  have hu : (univ : Finset (Fin (n+2))) = insert 0 (univ.image Fin.succ) := by
    ext i
    cases i using Fin.cases <;> simp
  have hin : Function.Injective (@Fin.succ (n+1)) := Fin.succ_injective _
  have hin' := image_injOn_powerset_of_injOn (s := (univ : Finset (Fin (n+1)))) hin.injOn
  unfold F
  rw [hu, sum_powerset_insert (h0 _), powerset_image, sum_image hin', sum_image hin',
    ← sum_add_distrib]
  refine sum_congr rfl fun J _ => ?_
  rw [card_insert_of_notMem (h0 J), sum_insert (h0 J), card_image_of_injective _ hin,
    sum_image hin.injOn]
  simp only [Fin.cons_zero,Fin.cons_succ,pow_succ]

  have hn : 0 ≤ ∑ i ∈ J, x i := sum_nonneg fun i _ => (hx i).le
  rw [max_eq_right (show s-(r+∑ i ∈ J,x i) ≤ 0 by linarith),mul_zero,add_zero]

def tag (r : ℝ) := if 1/2 < r then (1:ℝ) else 0
def slice (s t : ℝ) (n : ℕ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  ((n:ℝ)+2) * (tag p.1 * evenI 1 s t (n+1) (Fin.cons p.1 p.2))
theorem split_slice (s t : ℝ) (n : ℕ) (hst : s ≤ t) (ht : t ≤ 1/2)
    (r : ℝ) (hr : 1/2 < r) (y : Fin n → ℝ) :
    slice s t n (r,y) = (1/r) * oddI (1-r) s t n y := by
  have hr0 : 0 < r := by linarith
  let x := lift n (1-r) y
  have hx : lift (n+1) 1 (Fin.cons r y) = Fin.cons r x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [lift]
    · rw [Fin.cons_succ]
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp [lift,x,Fin.sum_univ_succ,sub_sub]
      · simp [lift,x,l.isLt]
        exact @Fin.cons_succ n (fun _ => ℝ) r y l
  have hc : (∀ i : Fin (n+2), 0 < (Fin.cons r x : Fin (n+2) → ℝ) i) ↔ ∀ i, 0 < x i :=
    ⟨fun h i => by simpa using h i.succ,
      fun h i => Fin.cases (by simpa using hr0) (fun j => by simpa using h j) i⟩

  unfold slice tag evenI oddI I mass
  dsimp only
  rw [hx,if_pos hr]
  simp only [Nat.even_add_one (n:=n+1)]
  by_cases hpar : Even (n+1)
  · simp [hpar]
  rw [if_pos hpar, if_neg hpar]
  by_cases h : ∀ i, 0 < x i
  · rw [if_pos (hc.mpr h),if_pos h, cons_F n x h r s (by linarith),cons_F n x h r t (by linarith),
      Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add,Nat.cast_one,one_mul]
    have h2 : (n:ℝ)+1+1 ≠ 0 := by positivity
    rw [show (n:ℝ)+2 = n+1+1 by ring]
    field_simp
    <;> rfl
  · rw [if_neg (mt hc.mp h),if_neg h];ring

theorem exchange_part (s t : ℝ) (n : ℕ)
    (hi : Integrable (slice s t n)) :
    Integrable (rem s t (n+1)) ∧ (∫ y, rem s t (n+1) y) = ∫ p, slice s t n p := by
  let m (i : Fin (n+2)) (y : Fin (n+1) → ℝ) := tag (lift (n+1) 1 y i) * evenI 1 s t (n+1) y
  have equal (i : Fin (n+2)) :
      (Integrable (m i) ↔ Integrable (m (Fin.last (n+1)))) ∧
      (∫ y, m i y) = ∫ y, m (Fin.last (n+1)) y := by
    obtain ⟨e,he,heq⟩ := exch (n+1) 1 i
    have hc : m (Fin.last (n+1)) ∘ e = m i := by
      funext y
      let σ := Equiv.swap i (Fin.last (n+1))
      let x := lift (n+1) 1 y
      have h : (∀ j, 0 < (x ∘ σ) j) ↔ ∀ j, 0 < x j := by
        constructor
        · intro hh j; obtain ⟨r,rfl⟩ := σ.surjective j; exact hh r
        · exact fun hh j => hh (σ j)
      have hp : (∏ j, (x ∘ σ) j) = ∏ j, x j := Equiv.prod_comp σ x
      simp only [Function.comp_apply,m,evenI,I,mass,heq]
      simp only [Function.comp_apply,x,σ] at hp h
      rw [perm_F,perm_F,hp,Equiv.swap_apply_right]
      by_cases hx : ∀ j, 0 < lift (n+1) 1 y j
      · rw [if_pos (h.mpr hx),if_pos hx]
      · rw [if_neg (mt h.mp hx),if_neg hx]
    rw [← hc]
    exact ⟨he.integrable_comp_emb e.measurableEmbedding, he.integral_comp' _⟩
  let a := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have ha : MeasurePreserving a volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hs : slice s t n ∘ a = fun y => ((n:ℝ)+2) * m 0 y := by
    funext y
    have hh : (Fin.cons (a y).1 (a y).2 : Fin (n+1) → ℝ) = y := by
      simpa only [a,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero']
        using a.symm_apply_apply y
    change ((n:ℝ)+2) * (tag (a y).1 * evenI 1 s t (n+1) (Fin.cons (a y).1 (a y).2)) = _
    rw [hh]
    rfl
  have hi0 : Integrable (m 0) := by
    have hh := (ha.integrable_comp_emb a.measurableEmbedding).mpr hi
    rw [hs] at hh
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : (n:ℝ)+2 ≠ 0)) _).mp hh
  have hm (i) (_ : i ∈ univ) : Integrable (m i) := (equal i).1.mpr ((equal 0).1.mp hi0)
  refine ⟨integrable_finsetSum _ hm, ?_⟩
  change (∫ y, ∑ i, m i y) = _
  rw [integral_finsetSum _ hm, ← ha.integral_comp' (slice s t n)]
  change _ = ∫ y, (slice s t n ∘ a) y
  rw [hs, integral_const_mul]
  have ei (i) : (∫ y, m i y) = ∫ y, m 0 y := (equal i).2.trans (equal 0).2.symm
  simp only [ei, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]

end Cen
end


noncomputable section
namespace Cen
open Finset MeasureTheory Filter
open scoped Classical

theorem dom_I (u s t : ℝ) (k : ℕ) (y : Fin k → ℝ) :
    |I u s t k y| ≤ I u s s k y + I u t t k y := by
  unfold I mass
  dsimp only
  split
  next h =>
    rw [abs_div,abs_of_pos (show 0 < ((k+1).factorial:ℝ) * ∏ i, lift k u y i from
      mul_pos (by positivity) (prod_pos fun i _ => h i)),← add_div]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (by positivity) (prod_nonneg fun i _ => (h i).le))
    generalize F k (lift k u y) s = a
    generalize F k (lift k u y) t = b
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a+b)],by nlinarith [sq_nonneg (a-b)]⟩
  simp

theorem int_even (h : Gram) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    Integrable (evenI 1 s t k) := by
  unfold evenI
  by_cases he : Even (k+1)
  · simpa [evenI,he] using (h 1 s t one_pos hs ht).1 k
  simp [he]

theorem int_odd (h : Gram) (s t u : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 < u) (k : ℕ) :
    Integrable (oddI u s t k) := by
  unfold oddI
  by_cases he : Even (k+1)
  · simp [he]
  simpa [oddI,he] using (h u s t hu hs ht).1 k

lemma int_slice (h : Gram) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (n : ℕ) :
    Integrable (slice s t n) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hm : Integrable (fun p : ℝ × (Fin n → ℝ) => evenI 1 s t (n+1) (Fin.cons p.1 p.2)) := by
    simpa only [e, Function.comp_def,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_zero']
      using (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (int_even h s t hs ht (n+1))
  have ha := hm.indicator (show MeasurableSet {p : ℝ × (Fin n → ℝ) | 1/2 < p.1} from
      measurableSet_lt measurable_const measurable_fst)
  unfold slice
  simpa only [tag,Set.indicator,Set.mem_setOf_eq,ite_mul,one_mul,zero_mul] using
    ha.const_mul ((n:ℝ)+2)

def sliceInt (s t : ℝ) (n : ℕ) (r : ℝ) := ∫ y, slice s t n (r,y)

lemma slice_eq (s t : ℝ) (n : ℕ) (hst : s ≤ t) (ht : t ≤ 1/2) (r : ℝ) (hr : 1/2 < r) :
    sliceInt s t n r = (1/r) * ∫ y, oddI (1-r) s t n y := by
  simp_rw [sliceInt,split_slice s t n hst ht r hr,integral_const_mul]

lemma outside (s t : ℝ) (n : ℕ) (hst : s ≤ t) (ht : t ≤ 1/2) (r : ℝ)
    (hr : r ∉ Set.Ioo (1/2:ℝ) 1) : sliceInt s t n r = 0 := by
  by_cases hr' : 1/2 < r
  · have h1 : 1 ≤ r := le_of_not_gt (fun h => hr ⟨hr',h⟩)
    rw [slice_eq s t n hst ht r hr']
    have he (y : Fin n → ℝ) : ¬∀ i, 0 < lift n (1-r) y i := by
      intro hh
      have hh' := sum_pos (s:=univ) (fun i _ => hh i) univ_nonempty
      rw [lift_sum] at hh';linarith
    simp [oddI,I,mass,he]
  simp only [sliceInt,slice,tag,if_neg hr',zero_mul,mul_zero,integral_zero]

lemma sum_slice (s t : ℝ) (hst : s ≤ t) (ht : t ≤ 1/2)
    (ho : ∀ u : ℝ, 0 < u → HasSum (fun k => ∫ y, oddI u s t k y) (O u s t))
    (r : ℝ) : HasSum (fun n => sliceInt s t n r)
      ((Set.Ioo (1/2:ℝ) 1).indicator (fun x => (1/x) * O (1-x) s t) r) := by
  by_cases hr : r ∈ Set.Ioo (1/2:ℝ) 1
  · rw [Set.indicator_of_mem hr]
    simp_rw [slice_eq s t _ hst ht r hr.1]
    exact (ho (1-r) (sub_pos.mpr hr.2)).mul_left _
  rw [Set.indicator_of_notMem hr]
  simp [outside s t _ hst ht r hr]

theorem int_rem (h : Gram) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    Integrable (rem s t k) := by
  cases k with
  | zero => unfold rem; simp [evenI]
  | succ k => exact (exchange_part _ _ _ (int_slice h s t hs ht k)).1

lemma int_O (s t : ℝ) : Integrable ((Set.Ioo (1/2:ℝ) 1).indicator
    (fun x => (1/x) * O (1-x) s t)) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
  apply IntegrableOn.mono_set _ Set.Ioo_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  refine ContinuousOn.mul (continuousOn_const.div continuousOn_id ?_) ?_
  · intro x hx; change x ≠ 0; linarith [hx.1]
  change ContinuousOn (fun x : ℝ => O (1-x) s t) (Set.Icc (1/2:ℝ) 1)
  unfold O
  fun_prop

theorem remove (h : Gram) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2)
    (ho : ∀ u : ℝ, 0 < u → HasSum (fun k => ∫ y, oddI u s t k y) (O u s t))
    (hss : ∀ u : ℝ, 0 < u → HasSum (fun k => ∫ y, oddI u s s k y) (O u s s))
    (htt : ∀ u : ℝ, 0 < u → HasSum (fun k => ∫ y, oddI u t t k y) (O u t t)) :
    HasSum (fun k => ∫ y, rem s t k y) (∫ x in Set.Ioo (1/2:ℝ) 1, (1/x) * O (1-x) s t) := by
  have hi := int_slice h s t hs (hs.trans hst)
  have he (n : ℕ) : (∫ y, rem s t (n+1) y) = ∫ r, sliceInt s t n r := by
    rw [(exchange_part s t n (hi n)).2]
    exact integral_prod _ (hi n)
  have hz : rem s t 0 = 0 := by funext y; simp [rem,evenI]
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,hz,Pi.zero_apply,integral_zero,sub_zero,he]
  rw [← integral_indicator measurableSet_Ioo]
  let B := fun k r => sliceInt s s k r + sliceInt t t k r
  have hb (r : ℝ) := (sum_slice s s le_rfl (hst.trans ht) hss r).add (sum_slice t t le_rfl ht htt r)
  apply hasSum_integral_of_dominated_convergence B
  · intro n; exact (hi n).aestronglyMeasurable.integral_prod_right'
  · intro n
    filter_upwards with r
    unfold B
    by_cases hr : r ∈ Set.Ioo (1/2:ℝ) 1
    swap
    · simp [outside s t _ hst ht r hr,outside s s _ le_rfl (hst.trans ht) r hr,
        outside t t _ le_rfl ht r hr]
    rw [slice_eq s t n hst ht r hr.1, slice_eq s s n le_rfl (hst.trans ht) r hr.1,
      slice_eq t t n le_rfl ht r hr.1,Real.norm_eq_abs,abs_mul,
      abs_of_pos (show 0<1/r from one_div_pos.mpr (by linarith [hr.1])),← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (by linarith [hr.1]))
    have hu := sub_pos.mpr hr.2
    rw [← integral_add (int_odd h s s _ hs hs hu n) (int_odd h t t _ (hs.trans hst) (hs.trans hst) hu n)]
    refine abs_integral_le_integral_abs.trans (integral_mono (int_odd h s t _ hs (hs.trans hst) hu n).abs
      ((int_odd h s s _ hs hs hu n).add (int_odd h t t _ (hs.trans hst) (hs.trans hst) hu n)) ?_)
    intro y
    by_cases hp : Even (n+1)
    · simp [oddI,hp]
    simpa [oddI,hp] using dom_I (1-r) s t n y
  · exact Eventually.of_forall fun r => (hb r).summable
  · convert (int_O s s).add (int_O t t) using 1
    exact funext fun r => (hb r).tsum_eq
  · exact Eventually.of_forall (sum_slice s t hst ht ho)
end Cen
end


noncomputable section
namespace Cen
open Finset MeasureTheory
open scoped Classical

private lemma affine_cancel {k : ℕ} (hk : 0 < k) (x : Fin (k+1) → ℝ) (t : ℝ) :
    (∑ J ∈ (univ : Finset (Fin (k+1))).powerset,
      (-1:ℝ)^J.card * (t - ∑ i ∈ J, x i)) = 0 := by
  let T := (univ : Finset (Fin (k+1))).erase 0
  have h0 : (0:Fin (k+1)) ∉ T := notMem_erase _ _
  have he : insert 0 T = univ := insert_erase (mem_univ _)
  have ht : T.Nonempty := by
    rw [← card_pos,show T.card = k by simp [T]]
    exact hk
  have hc : (∑ J ∈ T.powerset, (-1:ℝ)^J.card) = 0 := by
    exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty ht
  rw [← he,sum_powerset_insert h0,← sum_add_distrib]
  trans ∑ J ∈ T.powerset, (-1:ℝ)^J.card * x 0
  · refine sum_congr rfl fun J hJ => ?_
    have hj : (0:Fin (k+1)) ∉ J := fun h => h0 (mem_powerset.mp hJ h)
    rw [sum_insert hj,card_insert_of_notMem hj,pow_succ];ring
  · rw [←sum_mul,hc,zero_mul]

private lemma F_reflect {k : ℕ} (hk : 0 < k) (x : Fin (k+1) → ℝ) (u t : ℝ)
    (hx : ∀ i, 0 < x i) (hu : ∑ i, x i = u) :
    F k x (max (u-t) 0) = (-1:ℝ)^(k+1) * F k x t := by
  have e : F k x (max (u-t) 0) = F k x (u-t) := by
    unfold F
    refine sum_congr rfl fun J _ => ?_
    have h0 : 0 ≤ ∑ i ∈ J, x i := sum_nonneg fun i _ => (hx i).le
    congr 1
    simp only [max_def]; split_ifs <;> linarith
  rw [e]
  let f := fun J : Finset (Fin (k+1)) => (-1:ℝ)^J.card * max ((∑ i ∈ J,x i)-t) 0
  have ha : F k x (u-t) = (-1:ℝ)^(k+1) * ∑ J ∈ univ.powerset, f J := by
    rw [F,mul_sum]
    refine sum_nbij (fun J => univ \ J) (fun J _ => mem_powerset.mpr (subset_univ _)) ?_ ?_ ?_
    · intro J _ K _ h
      ext i;have e := Finset.ext_iff.mp h i
      simp at e;exact not_iff_not.mp e
    · intro J _
      exact ⟨univ \ J,mem_powerset.mpr (subset_univ _),by ext i;simp⟩
    · intro J _
      have hc : k+1 = J.card + (univ \ J).card := by
        rw [card_sdiff_of_subset (subset_univ J),card_univ,Fintype.card_fin]
        have hle : J.card ≤ k+1 := by simpa using card_le_univ J
        omega
      have he : (-1:ℝ)^(k+1) * (-1:ℝ)^(univ \ J).card = (-1:ℝ)^J.card := by
        conv_lhs => lhs;rw [hc,pow_add]
        rw [mul_assoc,←sq,←pow_mul,mul_comm (univ \ J).card,pow_mul];norm_num
      have hs : (∑ i ∈ univ \ J, x i)-t = u-t-(∑ i ∈ J,x i) := by
        linarith [sum_sdiff (subset_univ J) (f:=x)]
      unfold f
      rw [←mul_assoc,he,hs]
  rw [ha]
  congr 1
  apply Eq.symm;apply sub_eq_zero.mp
  rw [F,←sum_sub_distrib]
  refine Eq.trans ?_ (show (∑ J ∈ (univ : Finset (Fin (k+1))).powerset, (-1:ℝ)^J.card * (t - ∑ i ∈ J, x i)) = 0 from affine_cancel hk x t) 
  refine sum_congr rfl fun J _ => ?_
  unfold f
  rw [← mul_sub]
  congr 1
  simp only [max_def];split_ifs <;> linarith

private lemma unit_rank (u s t : ℝ) (hu : 0 < u) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ y, I u s t 0 y) = min u s * min u t / u := by
  have eu : (univ : Finset (Fin (0+1))) = {0} := by ext i;fin_cases i;simp
  have ef (y : Fin 0 → ℝ) (r : ℝ) (hr : 0 ≤ r) : F 0 (lift 0 u y) r = min u r := by
    have es : ({0} : Finset (Fin (0+1))).powerset = {∅,{0}} := by decide
    rw [F,eu,es]
    simp [lift,Finset.sum_insert,max_eq_left hr]
    simp only [max_def,min_def];split_ifs <;> linarith
  have hI (y : Fin 0 → ℝ) : I u s t 0 y = min u s * min u t / u := by
    have hx : ∀ i, 0 < lift 0 u y i := by simp [lift,hu]
    unfold I mass
    simp only [ite_eq_left hx,ef y s hs,ef y t ht]
    simp [lift]
  simp_rw [hI]
  have h : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => volume) from rfl,Measure.pi_univ]
    simp
  rw [integral_const]
  simp [Measure.real,h]

private lemma ip_reflect (k : ℕ) (hk : 0 < k) (u s t : ℝ) :
    (∫ y, I u s (max (u-t) 0) k y) = (-1:ℝ)^(k+1) * ∫ y, I u s t k y := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  have hh : ∑ i, lift k u y i = u := by
    rw [Fin.sum_univ_castSucc];simp [lift]
  unfold I mass;dsimp only
  split
  · rename_i hx
    rw [F_reflect hk _ _ _ hx hh]
    ring
  · simp

private lemma odd_eq (k : ℕ) (u s t : ℝ) (hu : 0 < u) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ y, oddI u s t k y) = ((∫ y, I u s t k y) - (∫ y, I u s (max (u-t) 0) k y) +
      if k=0 then min u s else 0) / 2 := by
  by_cases hk : k=0
  · subst k
    simp only [oddI,show ¬Even (0+1:ℕ) by decide,ite_false,ite_true]
    rw [unit_rank u s t hu hs ht,unit_rank u s _ hu hs (le_max_right _ _)]
    have hmin : min u (max (u-t) 0) = u-min u t := by
      simp only [max_def,min_def];split_ifs <;> linarith
    rw [hmin];field_simp;ring
  rw [ip_reflect k (Nat.pos_of_ne_zero hk),ite_eq_right hk]
  by_cases he : Even (k+1)
  · simp only [oddI,he,ite_true,he.neg_one_pow];simp
  · have ho : Odd (k+1) := Nat.not_even_iff_odd.mp he
    simp only [oddI,he,ite_false,ho.neg_one_pow];ring

theorem parity (h : Gram) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2) :
    HasSum (fun k => ∫ y, evenI 1 s t k y) (s/2) ∧
    ∀ u : ℝ, 0 < u → HasSum (fun k => ∫ y, oddI u s t k y) (O u s t) := by
  have ht' := hs.trans hst
  have odd (u : ℝ) (hu : 0 < u) : HasSum (fun k => ∫ y, oddI u s t k y) (O u s t) := by
    have e : O u s t = (min u (min s t) - min u (min s (max (u-t) 0)) + min u s) / 2 := by
      have hmin : min u (min s (max (u-t) 0)) = max (u-t) 0 - max (u-(s+t)) 0 := by
        rw [min_eq_right ((min_le_right _ _).trans (max_le (by linarith) hu.le))]
        simp only [min_def,max_def];split_ifs <;> linarith
      rw [O,min_eq_left hst,hmin];ring
    rw [e]
    simp_rw [odd_eq _ u s t hu hs ht']
    exact (((h u s t hu hs ht').2.sub (h u s _ hu hs (le_max_right _ _)).2).add
      (hasSum_ite_eq (0:ℕ) (min u s))).div_const 2
  refine ⟨?_,odd⟩
  have e : (fun k => ∫ y, evenI 1 s t k y) =
      fun k => (∫ y, I 1 s t k y) - ∫ y, oddI 1 s t k y := by
    funext k
    by_cases he : Even (k+1) <;> simp [evenI,oddI,he]
  have e' : min 1 (min s t) - O 1 s t = s/2 := by
    rw [O,min_eq_left hst,min_eq_right (by linarith : s ≤ 1),
      max_eq_left (by linarith : 0 ≤ 1-t),max_eq_left (by linarith : 0 ≤ 1-(s+t))];ring
  rw [e,← e']
  exact (h 1 s t one_pos hs ht').2.sub (odd 1 one_pos)

end Cen
end


noncomputable section
namespace Cen
open MeasureTheory Set

def ramp (a x : ℝ) := (1/x)*max (1-x-a) 0

lemma ramp_int (a b c : ℝ) (hb : 0 < b) (h : b ≤ c) :
    IntervalIntegrable (ramp a) volume b c := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h]
  unfold ramp
  have hi : ContinuousOn (fun x : ℝ => 1/x) (Icc b c) :=
    continuousOn_const.div continuousOn_id (fun x hx => (hb.trans_le hx.1).ne')
  have hm : Continuous (fun x : ℝ => max (1-x-a) 0) := by fun_prop
  exact hi.mul hm.continuousOn

lemma ramp_eval (a : ℝ) (ha : 0 ≤ a) : (∫ x in (1/2:ℝ)..1, ramp a x) = L a := by
  unfold L
  split
  next h =>
    have hb : (1/2:ℝ) ≤ 1-a := by linarith
    have hc : 1-a ≤ 1 := by linarith
    have hd : 0 < 1-a := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (ramp_int a _ _ (by norm_num) hb)
      (ramp_int a _ _ hd hc)]
    have z : (∫ x in (1-a)..1, ramp a x) = ∫ _x in (1-a)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hc]
      intro x hx
      simp [ramp,max_eq_right (show 1-x-a ≤ 0 by linarith [hx.1])]
    have w : (∫ x in (1/2:ℝ)..(1-a), ramp a x) =
        ∫ x in (1/2:ℝ)..(1-a), (1/x)*(1-a)-1 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb]
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      unfold ramp
      rw [max_eq_left (by linarith [hx.2] : 0 ≤ 1-x-a)]
      field_simp
      ring
    have hi : IntervalIntegrable (fun x : ℝ => 1/x) volume (1/2) (1-a) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hb]
      exact continuousOn_const.div continuousOn_id (fun x hx => (show 0 < x by linarith [hx.1]).ne')
    rw [z,w,intervalIntegral.integral_sub (hi.mul_const _) intervalIntegrable_const,
      intervalIntegral.integral_mul_const, integral_one_div_of_pos (by norm_num) hd,
      show (1-a)/(1/2) = 2*(1-a) by ring,intervalIntegral.integral_const,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  next h =>
    have z : (∫ x in (1/2:ℝ)..1, ramp a x) = ∫ _x in (1/2:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
      intro x hx
      simp [ramp,max_eq_right (show 1-x-a ≤ 0 by linarith [hx.1])]
    rw [z]
    simp

theorem eval (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2) :
    (∫ x in Set.Ioo (1/2:ℝ) 1, (1/x) * O (1-x) s t) = s/2 - C s t := by
  have h : (1/2:ℝ) ≤ 1 := by norm_num
  have hi (a : ℝ) := ramp_int a _ _ (by norm_num) h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h]
  calc
    _ = ∫ x in (1/2:ℝ)..1, ramp 0 x - ramp s x - ramp t x / 2 + ramp (s+t) x / 2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le h]
      intro x hx
      dsimp only [ramp,O]
      rw [sub_zero,max_eq_left (by linarith [hx.2] : 0 ≤ 1-x)]
      rcases le_total (1-x) s with e|e
      · rw [min_eq_left e,max_eq_right (sub_nonpos.mpr e)]
        ring
      · rw [min_eq_right e,max_eq_left (sub_nonneg.mpr e)]
        ring
    _ = _ := by
      rw [intervalIntegral.integral_add (((hi 0).sub (hi s)).sub ((hi t).div_const 2))
        ((hi (s+t)).div_const 2), intervalIntegral.integral_sub ((hi 0).sub (hi s)) ((hi t).div_const 2),
        intervalIntegral.integral_sub (hi 0) (hi s), intervalIntegral.integral_div,
        intervalIntegral.integral_div,ramp_eval 0 le_rfl,ramp_eval s hs,ramp_eval t (hs.trans hst),
        ramp_eval (s+t) (add_nonneg hs (hs.trans hst))]
      unfold C
      ring
end Cen
end


noncomputable section
namespace Cen
open MeasureTheory Finset
open scoped Classical

theorem same (s t : ℝ) (k : ℕ) :
    piece s t k =ᵐ[volume] fun y => evenI 1 s t k y - rem s t k y := by
  by_cases he : Even (k+1)
  swap
  · exact Filter.Eventually.of_forall fun y => by simp [piece,evenI,rem,he]
  have hk : 0 < k := by obtain ⟨m,hm⟩ := he;omega
  have hne : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hy : ∀ᵐ y : Fin k → ℝ, y ≠ fun _ => (1/2:ℝ) := by
    rw [ae_iff];simp
  filter_upwards [hy] with y hy
  by_cases hp : ∀ i, 0 < lift k 1 y i
  swap
  · have hz : I 1 s t k y = 0 := ite_eq_right hp
    simp [piece,evenI,rem,hz]
  by_cases hb : ∀ i, lift k 1 y i ≤ 1/2
  · have hk4 : 4 ≤ k+1 := by
      by_contra hn
      have hk1 : k=1 := by obtain ⟨m,hm⟩ := he;omega
      subst k
      apply hy
      funext i
      have h0 : y 0 ≤ 1/2 := by simpa [lift] using hb 0
      have h1 : 1-y 0 ≤ 1/2 := by simpa [lift] using hb (Fin.last 1)
      rw [Subsingleton.elim i 0]
      linarith
    have hr : rem s t k y = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [ite_eq_right (not_lt.mpr (hb i)),zero_mul]
    rw [hr,sub_zero,piece,ite_eq_left ⟨hk4,he,hb⟩,evenI,ite_eq_left he]
  · obtain ⟨i,hi⟩ := not_forall.mp hb
    have hi' := lt_of_not_ge hi
    have hsum : ∑ i, lift k 1 y i = 1 := by
      rw [Fin.sum_univ_castSucc];simp [lift]
    have hr : rem s t k y = evenI 1 s t k y := by
      unfold rem
      rw [sum_eq_single i]
      · rw [ite_eq_left hi',one_mul]
      · intro j _ hji
        have hh := sum_le_sum_of_subset_of_nonneg (f:=lift k 1 y)
          (subset_univ ({j,i} : Finset (Fin (k+1)))) (fun m _ _ => (hp m).le)
        rw [sum_pair hji,hsum] at hh
        have hle : lift k 1 y j ≤ 1/2 := by linarith
        rw [ite_eq_right (not_lt.mpr hle),zero_mul]
      · simp
    rw [hr,sub_self,piece,ite_eq_right (fun h => hb h.2.2)]
end Cen
end


noncomputable section
namespace Cen
open Finset MeasureTheory Filter
open scoped Classical

theorem center (h : Gram) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1/2) :
    (∀ k, Integrable (piece s t k)) ∧ Summable (fun k => ∫ y, |piece s t k y|) ∧
      HasSum (fun k => ∫ y, piece s t k y) (C s t) := by
  have ht0 := hs.trans hst
  have he := int_even h s t hs ht0
  have hr := int_rem h s t hs ht0
  have hi (k : ℕ) : Integrable (piece s t k) := ((he k).sub (hr k)).congr (same s t k).symm
  refine ⟨hi,?_,?_⟩
  · have h1 := h 1 s s one_pos hs hs
    have h2 := h 1 t t one_pos ht0 ht0
    apply (h1.2.summable.add h2.2.summable).of_nonneg_of_le
      (fun k => integral_nonneg (fun _ => abs_nonneg _))
    intro k
    rw [← integral_add (h1.1 k) (h2.1 k)]
    apply integral_mono (hi k).abs ((h1.1 k).add (h2.1 k))
    intro y
    change |piece s t k y| ≤ I 1 s s k y + I 1 t t k y
    unfold piece
    split
    · exact dom_I 1 s t k y
    · rw [abs_zero];exact (abs_nonneg _).trans (dom_I 1 s t k y)
  · obtain ⟨hev,ho⟩ := parity h s t hs hst ht
    have hrm := remove h s t hs hst ht ho (parity h s s hs le_rfl (hst.trans ht)).2
      (parity h t t ht0 le_rfl ht).2
    rw [eval s t hs hst ht] at hrm
    have hh := hev.sub hrm
    rw [sub_sub_cancel] at hh
    have hh' (k : ℕ) : (∫ y, piece s t k y) =
        (∫ y, evenI 1 s t k y) - (∫ y, rem s t k y) := by
      rw [integral_congr_ae (same s t k)]
      exact integral_sub (he k) (hr k)
    simp_rw [hh']
    exact hh
end Cen
end


namespace Cen
theorem num : C 0.249 0.249 / 0.249^2 - C 0.249 (1/2) / 0.249 + C (1/2) (1/2) / 4 ≤ 0.28243075 := by
  have a : Real.log (751/500) ≤ 0.40679756 := by
    have h := Real.log_div_le_sum_range_add (x := 251/1251) (by norm_num) (by norm_num) 6
    rw [show (1+(251:ℝ)/1251)/(1-251/1251) = 751/500 by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  have b : 0.00399202 ≤ Real.log (251/250) := by
    have h := Real.sum_range_le_log_div (x := 1/501) (by norm_num) (by norm_num) 2
    rw [show (1+(1:ℝ)/501)/(1-1/501) = 251/250 by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    linarith
  norm_num [C,L]
  linarith only [a,b,Real.log_two_gt_d9]
end Cen



open MeasureTheory in
theorem Cen.finish (hc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1/2 → (∀ k, Integrable (Cen.piece s t k)) ∧ Summable (fun k => ∫ y, |Cen.piece s t k y|) ∧ HasSum (fun k => ∫ y, Cen.piece s t k y) (Cen.C s t)) : (by
  classical
  exact
    let lift := fun (k : ℕ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else 1 - ∑ j, y j
    let mass := fun (k : ℕ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k y
      if 4 ≤ k+1 ∧ Even (k+1) ∧ ∀ i, 0 < x i ∧ x i ≤ 1/2 then
        f x / (((k+1).factorial:ℝ) * ∏ i, x i)
      else 0
    let F := fun (k : ℕ) (x : Fin (k+1) → ℝ) (t : ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * max (t - ∑ i ∈ J, x i) 0
    let L := fun a : ℝ =>
      if a ≤ 1/2 then (1-a) * Real.log (2*(1-a)) - 1/2 + a else 0
    let C := fun s t : ℝ => s/2 - L 0 + L s + L t / 2 - L (s+t) / 2
    let I := fun (s t : ℝ) (k : ℕ) => mass k (fun x => F k x s * F k x t)
    let U := fun k : ℕ => mass k (fun x => (F k x 0.249 / 0.249 - F k x (1/2) / 2)^2)
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1/2 →
      (∀ k, MeasureTheory.Integrable (I s t k)) ∧
      Summable (fun k => ∫ y, |I s t k y|) ∧
      HasSum (fun k => ∫ y, I s t k y) (C s t)) ∧
    (∀ k, MeasureTheory.Integrable (U k)) ∧
    ∃ E : ℝ, HasSum (fun k => ∫ y, U k y) E ∧ E ≤ 0.28243075) := by
  classical
  intro lift0 mass0 F0 L0 C0 I0 U0
  have eq (s t : ℝ) (k : ℕ) : I0 s t k = Cen.piece s t k := by
    funext y
    let x := lift0 k y
    let val := F0 k x s * F0 k x t / (((k+1).factorial:ℝ) * ∏ i, x i)
    change (if 4 ≤ k+1 ∧ Even (k+1) ∧ ∀ i, 0 < x i ∧ x i ≤ 1/2 then val else 0) =
      (if 4 ≤ k+1 ∧ Even (k+1) ∧ ∀ i, x i ≤ 1/2 then
        (if ∀ i, 0 < x i then val else 0) else 0)
    simp only [forall_and]
    split_ifs <;> first | rfl | exfalso; tauto
  have u (k : ℕ) : U0 k = fun y =>
      (1 / (0.249:ℝ)^2) * I0 0.249 0.249 k y -
      (1 / (0.249:ℝ)) * I0 0.249 (1/2) k y +
      (1 / (4:ℝ)) * I0 (1/2) (1/2) k y := by
    funext y
    dsimp only [U0,I0,mass0]
    split_ifs <;> ring
  have h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1/2 →
      (∀ k, Integrable (I0 s t k)) ∧ Summable (fun k => ∫ y, |I0 s t k y|) ∧
      HasSum (fun k => ∫ y, I0 s t k y) (Cen.C s t) := by
    intro s t hs hst ht
    simp_rw [eq]
    exact hc s t hs hst ht
  obtain ⟨aa,_,ha⟩ := h 0.249 0.249 (by norm_num) le_rfl (by norm_num)
  obtain ⟨ab,_,hb⟩ := h 0.249 (1/2) (by norm_num) (by norm_num) le_rfl
  obtain ⟨bb,_,hd⟩ := h (1/2) (1/2) (by norm_num) le_rfl le_rfl
  refine ⟨h,?_,_,?_,Cen.num⟩
  · intro k
    rw [u]
    exact (((aa k).const_mul _).sub ((ab k).const_mul _)).add ((bb k).const_mul _)
  · have e (k : ℕ) : (∫ y, U0 k y) =
        (1 / (0.249:ℝ)^2) * (∫ y, I0 0.249 0.249 k y) -
        (1 / (0.249:ℝ)) * (∫ y, I0 0.249 (1/2) k y) +
        (1 / (4:ℝ)) * (∫ y, I0 (1/2) (1/2) k y) := by
      have hsub : Integrable (fun y => 1 / (0.249:ℝ)^2 * I0 0.249 0.249 k y - 1 / (0.249:ℝ) * I0 0.249 (1/2) k y) :=
        ((aa k).const_mul _).sub ((ab k).const_mul _)
      rw [u]
      dsimp only
      rw [integral_add hsub ((bb k).const_mul (1 / (4:ℝ))),
        integral_sub ((aa k).const_mul _) ((ab k).const_mul _)]
      simp only [integral_const_mul]
    simp_rw [e]
    convert ((ha.mul_left (1 / (0.249:ℝ)^2)).sub (hb.mul_left (1 / (0.249:ℝ)))).add
      (hd.mul_left (1 / (4:ℝ))) using 1 <;> ring




theorem Conjectures.Goldbach.RoughCentralEvenHingeGram : (by
  classical
  exact
    let lift := fun (k : ℕ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else 1 - ∑ j, y j
    let mass := fun (k : ℕ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k y
      if 4 ≤ k+1 ∧ Even (k+1) ∧ ∀ i, 0 < x i ∧ x i ≤ 1/2 then
        f x / (((k+1).factorial:ℝ) * ∏ i, x i)
      else 0
    let F := fun (k : ℕ) (x : Fin (k+1) → ℝ) (t : ℝ) =>
      ∑ J ∈ (Finset.univ : Finset (Fin (k+1))).powerset,
        (-1:ℝ)^J.card * max (t - ∑ i ∈ J, x i) 0
    let L := fun a : ℝ =>
      if a ≤ 1/2 then (1-a) * Real.log (2*(1-a)) - 1/2 + a else 0
    let C := fun s t : ℝ => s/2 - L 0 + L s + L t / 2 - L (s+t) / 2
    let I := fun (s t : ℝ) (k : ℕ) => mass k (fun x => F k x s * F k x t)
    let U := fun k : ℕ => mass k (fun x => (F k x 0.249 / 0.249 - F k x (1/2) / 2)^2)
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1/2 →
      (∀ k, MeasureTheory.Integrable (I s t k)) ∧
      Summable (fun k => ∫ y, |I s t k y|) ∧
      HasSum (fun k => ∫ y, I s t k y) (C s t)) ∧
    (∀ k, MeasureTheory.Integrable (U k)) ∧
    ∃ E : ℝ, HasSum (fun k => ∫ y, U k y) E ∧ E ≤ 0.28243075) := by
  exact Cen.finish (Cen.center (Conjectures.Goldbach.RoughAllRankHingeIsometry
    Conjectures.Goldbach.RoughSimplexLaplaceGram).1)
