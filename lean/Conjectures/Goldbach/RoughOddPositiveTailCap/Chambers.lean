import Conjectures.Goldbach.RoughOddPositiveTailCap.Definitions

/-! # Ordered chambers for the gamma and Fourier kernels -/

section ODBoxPart

/- Integrate in descending order. The first coordinate is the outer variable
   in the recurrence OC.ord. Ties are allowed throughout. -/
noncomputable section
namespace OTail.OD
open MeasureTheory
open scoped ENNReal Classical

variable {n : ℕ}

def gate (b : ℝ) (x : Fin n → ℝ) := Antitone x ∧ ∀ i, x i ≤ b

lemma antiM (n : ℕ) : MeasurableSet {x : Fin n → ℝ | Antitone x} := by
  have h : {x : Fin n → ℝ | Antitone x} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i ≤ j, {x : Fin n → ℝ | x j ≤ x i} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Antitone]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)

lemma gateM (n : ℕ) (b : ℝ) : MeasurableSet {x : Fin n → ℝ | gate b x} := by
  change MeasurableSet ({x : Fin n → ℝ | Antitone x} ∩ {x | ∀ i, x i ≤ b})
  apply (antiM n).inter
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const

def box (q : Bool) (c : Fin n → ℕ) (b : ℝ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  if gate b x then ∏ i, ENNReal.ofReal (OC.F q (c i) (x i)) else 0

lemma boxM (q : Bool) (c : Fin n → ℕ) (b : ℝ) : Measurable (box q c b) := by
  unfold box
  exact Measurable.ite (gateM n b) (Finset.measurable_prod _ fun i _ =>
    ((OC.Fmeas q (c i)).comp (measurable_pi_apply i)).ennreal_ofReal) measurable_const

lemma gate_step (x : Fin (n+1) → ℝ) (b : ℝ) :
    gate b x ↔ x 0 ≤ b ∧ gate (x 0) (fun i : Fin n => x i.succ) := by
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨hb 0,fun _ _ h => ha (Fin.succ_le_succ_iff.mpr h),fun i => ha (Fin.zero_le _)⟩
  rintro ⟨h,ha,hb⟩
  constructor
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => le_rfl
    · exact fun _ => hb _
    · simp
    · exact fun h' => ha (Fin.succ_le_succ_iff.mp h')
  · intro i
    cases i using Fin.cases
    · exact h
    · exact (hb _).trans h

lemma box_step (q : Bool) (c : Fin (n+1) → ℕ) (b t : ℝ) (y : Fin n → ℝ) :
    box q c b (Fin.cons (α:=fun _ => ℝ) t y) =
      (Set.Iic b).indicator (fun z => ENNReal.ofReal (OC.F q (c 0) z) *
        box q (fun i => c i.succ) z y) t := by
  unfold box
  rw [gate_step,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  by_cases h : t ≤ b
  · rw [Set.indicator_of_mem (show t ∈ Set.Iic b from h)]
    simp [h,mul_ite]
  · rw [Set.indicator_of_notMem (show t ∉ Set.Iic b from h)]
    simp [h]

lemma box_int (q : Bool) (c : Fin n → ℕ) (b : ℝ) :
    (∫⁻ x, box q c b x) = OC.ord q (List.ofFn c) b := by
  induction n generalizing b with
  | zero =>
    have he (x : Fin 0 → ℝ) : gate b x := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    simp [box,he,OC.ord,MeasureTheory.volume_pi]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have h : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove _ _
    have h' := h.symm e
    have he (t : ℝ) (y : Fin n → ℝ) : e.symm (t,y) = Fin.cons (α:=fun _ => ℝ) t y := by
      change Fin.insertNth (α:=fun _ => ℝ) 0 t y = _
      rw [Fin.insertNth_zero]
      simp
    rw [← h'.lintegral_comp' (boxM q c b).aemeasurable]
    change (∫⁻ p, box q c b (e.symm p) ∂(volume : Measure ℝ).prod volume) = _
    rw [lintegral_prod (fun p : ℝ × (Fin n → ℝ) => box q c b (e.symm p)) ((boxM q c b).comp e.symm.measurable).aemeasurable,
      List.ofFn_succ,OC.ord,← lintegral_indicator measurableSet_Iic]
    apply lintegral_congr
    intro t
    simp_rw [he,box_step]
    by_cases ht : t ∈ Set.Iic b
    · simp only [Set.indicator_of_mem ht]
      rw [lintegral_const_mul _ (boxM _ _ _),ih]
    · simp [Set.indicator_of_notMem ht]

end OTail.OD
end

end ODBoxPart

section ODCoverPart

noncomputable section
namespace OTail.OD
open MeasureTheory Filter
open scoped Classical ENNReal

variable {n : ℕ}

def move (q : Bool) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  if q then -(x ∘ σ) else x ∘ σ

lemma preserves (q : Bool) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (move q σ) volume volume := by
  have h : MeasurePreserving (fun x : Fin n → ℝ => x ∘ σ) volume volume := by
    have hm := volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
    rw [MeasurableEquiv.coe_piCongrLeft] at hm
    convert hm using 1
    funext x i
    exact (by simpa using
      (Equiv.piCongrLeft_apply_apply (fun _ => ℝ) σ.symm x (σ i)).symm)
  cases q
  · exact h
  · exact (Measure.measurePreserving_neg volume).comp h

def upper (q : Bool) (c : Fin n → ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ⨆ b : ℕ, box q c b x

lemma upperM (q : Bool) (c : Fin n → ℕ) : Measurable (upper q c) :=
  Measurable.iSup fun b : ℕ => boxM q c b

lemma upper_int {q : Bool} {c : Fin n → ℕ} {p : ℝ}
    (hc : List.ofFn c = (OC.powers q n).reverse) (hp : OC.Cert q n p) :
    (∫⁻ x, upper q c x) ≤ ENNReal.ofReal p := by
  have hm : Monotone (fun b : ℕ => box q c b) := by
    intro a b hab x
    by_cases h : gate a x
    · have h' : gate b x := ⟨h.1,fun i => (h.2 i).trans (Nat.cast_le.mpr hab)⟩
      simp [box,h,h']
    simp [box,h]
  unfold upper
  rw [lintegral_iSup (fun b : ℕ => boxM q c b) hm]
  refine iSup_le fun b => ?_
  rw [box_int,hc]
  exact hp.2 b

lemma upper_le_sum (q : Bool) (c : Fin n → ℕ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (hσ : Antitone (move q σ x)) :
    ENNReal.ofReal (∏ i, OC.F q (c i) (move q σ x i)) ≤
      ∑ τ : Equiv.Perm (Fin n), upper q c (move q τ x) := by
  obtain ⟨r,hr⟩ := (Set.finite_range (move q σ x)).bddAbove
  obtain ⟨b,hb⟩ := exists_nat_ge r
  have hg : gate b (move q σ x) := ⟨hσ,fun i => (hr (Set.mem_range_self i)).trans hb⟩
  refine le_trans ?_ (Finset.single_le_sum (f:=fun τ => upper q c (move q τ x))
    (fun _ _ => zero_le) (Finset.mem_univ σ))
  refine le_trans ?_ (le_iSup (fun b : ℕ => box q c b (move q σ x)) b)
  rw [box,ite_eq_left hg,ENNReal.ofReal_prod_of_nonneg (fun i _ => OC.Fnn _ _ _)]

lemma cover {q : Bool} {c : Fin n → ℕ} {p : ℝ}
    (hc : List.ofFn c = (OC.powers q n).reverse) (hp : OC.Cert q n p)
    {f : (Fin n → ℝ) → ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (he : ∀ x, 0 < f x → ∃ σ : Equiv.Perm (Fin n), Antitone (move q σ x) ∧
      f x = ∏ i, OC.F q (c i) (move q σ x i)) :
    Integrable f ∧ (∫ x, f x) ≤ (n.factorial : ℝ)*p := by
  have h : (∫⁻ x, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal ((n.factorial:ℝ)*p) := by
    calc
      _ ≤ ∫⁻ x, ∑ σ : Equiv.Perm (Fin n), upper q c (move q σ x) := by
        refine lintegral_mono fun x => ?_
        by_cases hx : 0 < f x
        · obtain ⟨σ,hσ,hf⟩ := he x hx
          rw [hf]
          exact upper_le_sum q c x σ hσ
        rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hx)]
        exact zero_le
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), ENNReal.ofReal p := by
        have hme (σ : Equiv.Perm (Fin n)) : Measurable fun x => upper q c (move q σ x) :=
          (upperM q c).comp (preserves q σ).measurable
        rw [lintegral_finsetSum _ (fun σ _ => hme σ)]
        exact Finset.sum_le_sum fun σ _ =>
          ((preserves q σ).lintegral_comp' (upperM q c).aemeasurable).trans_le (upper_int hc hp)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  have hp' : 0 ≤ (n.factorial:ℝ)*p := mul_nonneg (Nat.cast_nonneg _) hp.1
  refine ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall hn)).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hp')

end OTail.OD
end

end ODCoverPart

section ODRankPart

noncomputable section
namespace OTail.OD
open Real MeasureTheory
open scoped Classical

variable {n : ℕ}

lemma list_fn (cs : List ℕ) (hl : cs.length = n) : ∃ c : Fin n → ℕ, List.ofFn c = cs := by
  subst n
  exact ⟨cs.get,List.ofFn_get cs⟩

lemma rank_fn (hn : 8 ≤ n) : ∃ c : Fin n → ℕ, List.ofFn c = OC.ranks n := by
  apply list_fn
  simp only [OC.ranks,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

lemma rank_sum {c : Fin n → ℕ} (hc : List.ofFn c = OC.ranks n) :
    (∑ i, (c i:ℝ)/16) = 5 := by
  have h : ∑ i, c i = 80 := by
    rw [← List.sum_ofFn,hc]
    simp [OC.ranks,List.sum_replicate]
  rw [← Finset.sum_div,← Nat.cast_sum,h]
  norm_num

lemma reverse_list (c : Fin n → ℕ) :
    List.ofFn (fun i : Fin n => c i.rev) = (List.ofFn c).reverse := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp [Fin.val_rev]
  omega

def sorted (x : Fin n → ℝ) := x ∘ Tuple.sort x

lemma anti_iff (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    Antitone (move true σ x) ↔ Monotone (x ∘ σ) := by
  simp only [Antitone,Monotone,move,ite_true,Pi.neg_apply,neg_le_neg_iff]

lemma sortedM (i : Fin n) : Measurable (fun x : Fin n → ℝ => sorted x i) := by
  intro s hs
  have he : (fun x : Fin n → ℝ => sorted x i) ⁻¹' s =
      ⋃ σ : Equiv.Perm (Fin n), (move true σ ⁻¹' {y | Antitone y}) ∩
        ((fun x : Fin n → ℝ => x (σ i)) ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,anti_iff]
    constructor
    · exact fun h => ⟨Tuple.sort x,Tuple.monotone_sort x,h⟩
    · rintro ⟨σ,hσ,h⟩
      change (x ∘ σ) i ∈ s at h
      rw [Tuple.comp_sort_eq_comp_iff_monotone.mpr hσ] at h
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun σ =>
    ((preserves true σ).measurable (antiM n)).inter (measurable_pi_apply _ hs)

def weight (c : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, sorted x i ^ ((c i : ℝ)/16)

lemma weightM (c : Fin n → ℕ) : Measurable (weight c) :=
  Finset.measurable_prod _ fun i _ => (sortedM i).pow_const ((c i:ℝ)/16)

lemma weightPos (c : Fin n → ℕ) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    0 < weight c x :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx (Tuple.sort x i)) _

lemma weightScale {c : Fin n → ℕ} (hc : List.ofFn c = OC.ranks n)
    (x : Fin n → ℝ) (s : ℝ) (hx : ∀ i, 0 < x i) (hs : 0 < s) :
    weight c (s • x) = s^5 * weight c x := by
  have h : Monotone ((s • x) ∘ (Tuple.sort x)) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (Tuple.monotone_sort x hij) hs.le
  have he : sorted (s • x) = (s • x) ∘ Tuple.sort x :=
    (Tuple.comp_sort_eq_comp_iff_monotone.mpr h).symm
  have hpow (i : Fin n) : sorted (s • x) i ^ ((c i:ℝ)/16) =
      s ^ ((c i:ℝ)/16) * sorted x i ^ ((c i:ℝ)/16) := by
    rw [he]
    exact Real.mul_rpow hs.le (hx (Tuple.sort x i)).le
  unfold weight
  simp_rw [hpow]
  rw [Finset.prod_mul_distrib,← Real.rpow_sum_of_pos hs,rank_sum hc,Real.rpow_ofNat]

end OTail.OD
end

end ODRankPart

section ODKernelsPart

noncomputable section
namespace OTail.OD
open MeasureTheory Real Finset
open scoped Classical
variable {n : ℕ} (c : Fin n → ℕ)

lemma positiveM (n : ℕ) : MeasurableSet {x : Fin n → ℝ | ∀ i, 0 < x i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

lemma gpM : Measurable (gp (weight c)) := by
  unfold gp
  refine Measurable.ite (positiveM n) ((weightM c).mul ?_) measurable_const
  exact Finset.measurable_prod _ fun _ _ => by fun_prop

lemma spM : Measurable (sp (weight c)) := by
  unfold sp
  refine Measurable.ite (positiveM n) ((weightM c).inv.mul ?_) measurable_const
  exact Finset.measurable_prod _ fun _ _ => by fun_prop

lemma gpNN (x : Fin n → ℝ) : 0 ≤ gp (weight c) x := by
  unfold gp
  split
  next hx =>
    exact mul_nonneg (weightPos c x hx).le (prod_nonneg fun i _ => div_nonneg (exp_pos _).le (hx i).le)
  exact le_rfl

lemma spNN (x : Fin n → ℝ) : 0 ≤ sp (weight c) x := by
  unfold sp
  split
  next hx =>
    exact mul_nonneg (inv_nonneg.mpr (weightPos c x hx).le) (prod_nonneg fun i _ =>
      div_nonneg (by positivity) (hx i).le)
  exact le_rfl

lemma gp_sorted (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    gp (weight c) x = ∏ i, OC.F false (c i) (sorted x i) := by
  rw [gp,ite_eq_left hx,weight,← Equiv.prod_comp (Tuple.sort x) (fun i => exp (-x i) / x i),
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h : 0 < sorted x i := hx _
  change sorted x i ^ ((c i:ℝ)/16) * (exp (-sorted x i) / sorted x i) = _
  simp only [OC.F,Bool.false_eq_true,ite_false,ite_eq_left h,rpow_sub_one h.ne']
  ring

lemma sp_sorted (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    sp (weight c) x = ∏ i, OC.F true (c i) (-sorted x i) := by
  rw [sp,ite_eq_left hx,weight,← prod_inv_distrib,← Equiv.prod_comp (Tuple.sort x)
    (fun i => 4 * sin (x i)^2 / x i),← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h : 0 < sorted x i := hx _
  change (sorted x i ^ ((c i:ℝ)/16))⁻¹ * (4 * sin (sorted x i)^2 / sorted x i) = _
  simp only [OC.F,ite_true,ite_eq_left (neg_neg_of_pos h),neg_neg,rpow_sub_one h.ne',
    rpow_neg h.le]
  ring

lemma gp_bound {p : ℝ} (hc : List.ofFn c = OC.ranks n) (hp : OC.Cert false n p) :
    Integrable (gp (weight c)) ∧ (∫ x, gp (weight c) x) ≤ (n.factorial:ℝ)*p := by
  have he : List.ofFn (fun i : Fin n => c i.rev) = (OC.powers false n).reverse := by
    rw [reverse_list,hc]; rfl
  apply cover he hp (gpM c) (gpNN c)
  intro x h
  have hx : ∀ i, 0 < x i := by
    by_contra hn
    simp [gp,hn] at h
  refine ⟨Fin.revPerm.trans (Tuple.sort x),?_,?_⟩
  · intro i j hij
    exact Tuple.monotone_sort x (Fin.rev_le_rev.mpr hij)
  · rw [gp_sorted c x hx]
    exact (Equiv.prod_comp Fin.revPerm (fun i => OC.F false (c i) (sorted x i))).symm

lemma sp_bound {p : ℝ} (hc : List.ofFn c = OC.ranks n) (hp : OC.Cert true n p) :
    Integrable (sp (weight c)) ∧ (∫ x, sp (weight c) x) ≤ (n.factorial:ℝ)*p := by
  have he : List.ofFn c = (OC.powers true n).reverse := by simp [hc,OC.powers]
  apply cover he hp (spM c) (spNN c)
  intro x h
  have hx : ∀ i, 0 < x i := by
    by_contra hn
    simp [sp,hn] at h
  exact ⟨Tuple.sort x,(anti_iff ..).mpr (Tuple.monotone_sort x),sp_sorted c x hx⟩

end OTail.OD
end

end ODKernelsPart

section ODPart

noncomputable section
namespace OTail
open MeasureTheory OD

theorem chamber : WeightedBound → ∀ (k : ℕ), 8 ≤ k → Even k → ∀ p h : ℝ,
    OC.Cert false k p → OC.Cert true k h →
    (∫ y, absolute k y) ≤ Real.sqrt (31 * p * h / (480 * Real.pi)) := by
  intro hw k hk he p h hp hh
  obtain ⟨c,hc⟩ := rank_fn hk
  obtain ⟨hgi,hgb⟩ := gp_bound c hc hp
  obtain ⟨hsi,hsb⟩ := sp_bound c hc hh
  have hok : okWeight (weight c) :=
    ⟨weightM c,weightPos c,weightScale hc,hgi,hsi⟩
  refine (hw k hk he _ hok).trans (Real.sqrt_le_sqrt ?_)
  have hf : 0 < (k.factorial:ℝ) := by positivity
  have hs := integral_nonneg (μ:=volume) (spNN c)
  have ha : 0 ≤ (31/160) / (3 * Real.pi * (k.factorial:ℝ)^2) := by positivity
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hgb hsb hs (mul_nonneg hf.le hp.1)) ha).trans_eq ?_
  field_simp
  ring

end OTail
end

end ODPart
