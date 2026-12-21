import Mathlib
open Finset
namespace HPZProfile

variable {n : ℕ} (H : ℕ)
noncomputable def band (w : Fin n → ℝ) (i : Fin n) := ∑ j : Fin n,
  if Nat.dist i.val j.val ≤ H then w j else 0
noncomputable def mass (w : Fin n → ℝ) := ∑ i, w i * band H w i
noncomputable def norm2 (w : Fin n → ℝ) := ∑ i, (w i)^2

def Shape (w : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∀ i, w i = w i.rev) ∧
    ∀ i j : Fin n, i ≤ j → i.val + j.val < n → w i ≤ w j

def reflect (t : ℕ) (ht : t < n) (k : Fin n) : Fin n :=
  if h : k.val ≤ t then ⟨t - k.val,by omega⟩ else k

lemma inv_reflect (t : ℕ) (ht : t < n) :
    Function.Involutive (reflect t ht) := by
  intro i
  apply Fin.ext
  simp only [reflect]
  split <;> simp_all
  omega

lemma bandShape {w : Fin n → ℝ} (hw : Shape w) : Shape (band H w) := by
  refine ⟨fun i => sum_nonneg (fun j _ => ?_), ?_, ?_⟩
  · split
    · exact hw.1 _
    · exact le_rfl
  · intro i
    unfold band
    conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
    apply sum_congr rfl
    intro j _
    have h : Nat.dist i.rev.val j.rev.val = Nat.dist i.val j.val := by
      rw [Fin.val_rev, Fin.val_rev]
      unfold Nat.dist
      omega
    change _ = if Nat.dist i.rev.val j.rev.val ≤ H then w j.rev else 0
    rw [h, ← hw.2.1 j]
  · intro i j hij ht
    let e := (inv_reflect (i.val+j.val) ht).toPerm
    let f (i k : Fin n) := if Nat.dist i.val k.val ≤ H then w k else 0
    have hpair (k : Fin n) : f i k + f i (e k) ≤ f j k + f j (e k) := by
      have hj : i.val ≤ j.val := hij
      have he : e k = reflect (i.val+j.val) ht k := rfl
      by_cases hk : k.val ≤ i.val+j.val
      · have hk' : (e k).val = i.val+j.val-k.val := by simp [he,reflect,hk]
        have hki : Nat.dist i.val (e k).val = Nat.dist j.val k.val := by unfold Nat.dist; omega
        have hkj : Nat.dist j.val (e k).val = Nat.dist i.val k.val := by unfold Nat.dist; omega
        simp only [f,hki,hkj]
        by_cases hi : Nat.dist i.val k.val ≤ H <;> by_cases hj' : Nat.dist j.val k.val ≤ H <;> simp only [hi,hj',ite_true,ite_false]
        · exact le_rfl
        · simp
          exact hw.2.2 k (e k) (by unfold Nat.dist at hi hj'; omega) (by omega)
        · simp
          exact hw.2.2 (e k) k (by unfold Nat.dist at hi hj'; omega) (by omega)
        · exact le_rfl
      · have hk' : e k = k := by simp [he,reflect,hk]
        have hwk := hw.1 k
        simp only [f,hk',Nat.dist]
        by_cases hi : i.val - k.val + (k.val - i.val) ≤ H <;> by_cases hj2 : j.val - k.val + (k.val - j.val) ≤ H <;> simp only [hi,hj2,ite_true,ite_false] <;> first | omega | linarith
    have hs := sum_le_sum (s := univ) (fun k _ => hpair k)
    rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp e (f i), Equiv.sum_comp e (f j)] at hs
    change (∑ k, f i k) ≤ ∑ k, f j k
    linarith

lemma scale (a : ℝ) (w : Fin n → ℝ) :
    norm2 (fun i => a * w i) = a^2 * norm2 w ∧
    mass H (fun i => a * w i) = a^2 * mass H w := by
  constructor
  · simp [norm2, mul_pow, mul_sum]
  · unfold mass
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have h : band H (fun i => a * w i) i = a * band H w i := by
      simp [band,mul_sum,mul_ite]
    rw [h]
    ring

lemma scaleShape {a : ℝ} (ha : 0 ≤ a) {w : Fin n → ℝ} (hw : Shape w) :
    Shape (fun i => a * w i) :=
  ⟨fun i => mul_nonneg ha (hw.1 i), fun i => congrArg (a * ·) (hw.2.1 i),
  fun i j hij hj => mul_le_mul_of_nonneg_left (hw.2.2 i j hij hj) ha⟩

lemma continuous_mass : Continuous (mass H (n:=n)) := by
  unfold mass band
  apply continuous_finsetSum
  intro i _
  refine Continuous.mul (continuous_apply i) ?_
  change Continuous (fun w : Fin n → ℝ => ∑ j : Fin n, if Nat.dist i.val j.val ≤ H then w j else 0)
  apply continuous_finsetSum
  intro j _
  by_cases h : Nat.dist i.val j.val ≤ H
  · simp only [h]; exact continuous_apply j
  · simp only [h]; exact continuous_const

lemma maximize (hn : 0 < n) :
    ∃ v : Fin n → ℝ, Shape v ∧ norm2 v = 1 ∧
    ∀ w : Fin n → ℝ, Shape w → 0 < norm2 w → mass H w ≤ mass H v * norm2 w := by
  let S := {v : Fin n → ℝ | Shape v ∧ norm2 v = 1}
  have hs : IsClosed S := by
    unfold S Shape
    simp only [Set.ofPred_and]
    apply IsClosed.inter
    · apply IsClosed.inter
      · rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      apply IsClosed.inter
      · rw [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_eq (continuous_apply i) (continuous_apply i.rev)
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_le (continuous_apply i) (continuous_apply j)
    · exact isClosed_eq (show Continuous (norm2 (n:=n)) by unfold norm2; fun_prop) continuous_const
  have hc : IsCompact S := by
    refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset hs ?_
    intro v hv
    refine ⟨hv.1.1,fun i => ?_⟩
    have h : (v i)^2 ≤ norm2 v := single_le_sum (f:=fun j => (v j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
    change v i ≤ 1
    nlinarith [hv.2]
  have he : S.Nonempty := by
    let a := (Real.sqrt (n : ℝ))⁻¹
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine ⟨fun _ => a, ⟨fun _ => by unfold a; positivity, fun _ => rfl, fun _ _ _ _ => le_rfl⟩,?_⟩
    simp [norm2, a,inv_pow,Real.sq_sqrt hn'.le,hn'.ne']
  obtain ⟨v,hv,hv'⟩ := hc.exists_isMaxOn he (continuous_mass H).continuousOn
  refine ⟨v,hv.1,hv.2,?_⟩
  intro w hw hw'
  let a := (Real.sqrt (norm2 w))⁻¹
  have heq : a^2 = (norm2 w)⁻¹ := by simp [a,inv_pow,Real.sq_sqrt hw'.le]
  have hw'' : (fun i => a * w i) ∈ S := by
    refine ⟨scaleShape (by unfold a; positivity) hw,?_⟩
    rw [(scale H a w).1,heq,inv_mul_cancel₀ hw'.ne']
  have hm : mass H (fun i => a * w i) ≤ mass H v := hv' hw''
  rw [(scale H a w).2, heq,inv_mul_le_iff₀ hw',mul_comm (norm2 w)] at hm
  exact hm

lemma bandSymm (v w : Fin n → ℝ) :
    (∑ i, v i * band H w i) = ∑ i, w i * band H v i := by
  simp only [band,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [Nat.dist_comm,mul_comm]

lemma perturb (v w : Fin n → ℝ) (t : ℝ) :
    mass H (fun i => v i + t * w i) =
      mass H v + 2*t*(∑ i, w i * band H v i) + t^2 * mass H w := by
  have h (i : Fin n) :
      band H (fun j => v j + t*w j) i = band H v i + t * band H w i := by
    unfold band
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp
  calc
    _ = mass H v + t*(∑ i, w i * band H v i) +
        t*(∑ i, v i * band H w i) + t^2 * mass H w := by
      unfold mass
      simp only [h,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [bandSymm H v w]; ring

lemma linear_nonpos {a b : ℝ} (h : ∀ t : ℝ, 0 < t → a*t ≤ b*t^2) : a ≤ 0 := by
  by_contra! ha
  let t := a / (|b|+1)
  have ht : 0 < t := by unfold t; positivity
  have hb : a ≤ b * t := by
    apply le_of_mul_le_mul_right _ ht
    nlinarith only [h t ht]
  have he : t * (|b|+1) = a := div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self b) ht.le]

lemma eigen {v : Fin n → ℝ} (hv : Shape v) (hn : norm2 v = 1)
    (hm : ∀ w : Fin n → ℝ, Shape w → 0 < norm2 w → mass H w ≤ mass H v * norm2 w) :
    ∀ i, band H v i = mass H v * v i := by
  have hw := bandShape H hv
  have hc : 0 ≤ mass H v := sum_nonneg fun i _ => mul_nonneg (hv.1 i) (hw.1 i)
  have hq : 0 ≤ norm2 (band H v) := sum_nonneg fun i _ => sq_nonneg _
  have hle : 2*(norm2 (band H v) - mass H v ^ 2) ≤ 0 := by
    apply linear_nonpos (b := mass H v * norm2 (band H v) - mass H (band H v))
    intro t ht
    let u (i : Fin n) := v i + t * band H v i
    have hshape : Shape u := by
      refine ⟨fun i => add_nonneg (hv.1 i) (mul_nonneg ht.le (hw.1 i)),?_,?_⟩
      · intro i
        unfold u
        rw [hv.2.1 i, hw.2.1 i]
      · intro i j hij h
        exact add_le_add (hv.2.2 i j hij h) (mul_le_mul_of_nonneg_left (hw.2.2 i j hij h) ht.le)
    have hnorm : norm2 u = 1 + 2*t*mass H v + t^2*norm2 (band H v) := by
      rw [← hn]
      unfold u norm2 mass
      simp only [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    have h := hm u hshape (by rw [hnorm]; positivity)
    have hmass : mass H u = mass H v + 2*t*norm2 (band H v) + t^2 * mass H (band H v) := by
      simpa only [norm2,sq] using perturb H v (band H v) t
    rw [hmass,hnorm] at h
    linarith
  have hs : (∑ i, (band H v i - mass H v * v i)^2) =
      norm2 (band H v) - 2*mass H v * mass H v + mass H v ^ 2 * norm2 v := by
    generalize hdef : mass H v = c
    have he : c = ∑ i, v i * band H v i := hdef.symm
    conv_rhs => lhs; rhs; rhs; rw [he]
    unfold norm2
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hn] at hs
  have hz := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => sq_nonneg (band H v i - mass H v * v i))).mp
    (le_antisymm (by linarith) (sum_nonneg (fun _ _ => sq_nonneg _)))
  intro i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hz i (mem_univ i)))

lemma connected {α : Sort*} (f : Fin n → α) (hH : 0 < H)
    (h : ∀ i j : Fin n, Nat.dist i.val j.val ≤ H → f i = f j) :
    ∀ i j, f i = f j := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    have ha (i : Fin (n+1)) : f 0 = f i := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
        refine ih.trans (h _ _ ?_)
        simp only [Fin.val_castSucc,Fin.val_succ,Nat.dist]
        omega
    exact fun i j => (ha i).symm.trans (ha j)

lemma positive (hH : 0 < H) {v : Fin n → ℝ} (hv : Shape v) (hn : norm2 v = 1)
    (he : ∀ i, band H v i = mass H v * v i) : ∀ i, 0 < v i := by
  have step (i j : Fin n) (h : Nat.dist i.val j.val ≤ H) (hi : v i = 0) : v j = 0 := by
    have hz := he i
    rw [hi,mul_zero] at hz
    unfold band at hz
    have := (sum_eq_zero_iff_of_nonneg (fun k _ => show 0 ≤
      if Nat.dist i.val k.val ≤ H then v k else 0 from by split; exact hv.1 k; exact le_rfl)).mp hz j (mem_univ j)
    simpa [h] using this
  have hc := connected H (fun i => v i = 0) hH
    (fun i j h => propext ⟨step i j h,step j i (by rwa [Nat.dist_comm])⟩)
  intro i
  refine (hv.1 i).lt_of_ne ?_
  intro h
  have hzero (j : Fin n) : v j = 0 := (hc i j).mp h.symm
  simp [norm2,hzero] at hn

lemma universal (hH : 0 < H) {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (hn : norm2 v = 1)
    (he : ∀ i, band H v i = mass H v * v i)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : norm2 w = 1) :
    mass H w ≤ mass H v ∧ (mass H w = mass H v → w = v) := by
  let r (i : Fin n) := w i / v i
  let f (i j : Fin n) := if Nat.dist i.val j.val ≤ H then w i ^2 / v i * v j else 0
  let g (i j : Fin n) := if Nat.dist i.val j.val ≤ H then w i * w j else 0
  let d (i j : Fin n) := f i j + f j i - 2 * g i j
  have hf : (∑ i, ∑ j, f i j) = mass H v := by
    calc
      _ = mass H v * norm2 w := by
        unfold norm2
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        calc
          _ = (w i ^2 / v i) * band H v i := by simp [f,band,mul_sum,mul_ite]
          _ = _ := by rw [he i]; field_simp [(hv i).ne']
      _ = _ := by rw [hw',mul_one]
  have hg : (∑ i, ∑ j, g i j) = mass H w := by simp [mass,band,mul_sum,g,mul_ite]
  have hsum : (∑ i, ∑ j, d i j) = 2 * (mass H v - mass H w) := by
    have hf' : (∑ i, ∑ j, f j i) = mass H v := by rw [sum_comm,hf]
    simp only [d, sum_sub_distrib, sum_add_distrib, ← mul_sum,hf,hf',hg]
    ring
  have hnear (i j : Fin n) (h : Nat.dist i.val j.val ≤ H) :
      d i j = v i * v j * (r i - r j)^2 := by
    have h' : Nat.dist j.val i.val ≤ H := by rwa [Nat.dist_comm]
    simp only [d,f,g,h,h',ite_true,r]
    field_simp [(hv i).ne',(hv j).ne']
    ring
  have hd (i j : Fin n) : 0 ≤ d i j := by
    by_cases h : Nat.dist i.val j.val ≤ H
    · rw [hnear i j h]
      exact mul_nonneg (mul_nonneg (hv i).le (hv j).le) (sq_nonneg _)
    · have h' : ¬ Nat.dist j.val i.val ≤ H := by rwa [Nat.dist_comm]
      simp [d,f,g,h,h']
  have hnneg (i : Fin n) : 0 ≤ ∑ j, d i j := sum_nonneg fun j _ => hd i j
  constructor
  · have h : 0 ≤ ∑ i, ∑ j, d i j := sum_nonneg fun i _ => hnneg i
    linarith
  intro h
  rw [h,sub_self,mul_zero] at hsum
  have hr : ∀ i j, r i = r j := by
    apply connected H r hH
    intro i j hij
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => hnneg i)).mp hsum i (mem_univ i)
    have heq := (sum_eq_zero_iff_of_nonneg (fun j _ => hd i j)).mp hz j (mem_univ j)
    rw [hnear i j hij] at heq
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp heq).resolve_left
      (mul_pos (hv i) (hv j)).ne'))
  funext i
  have hscale : w = fun j => r i * v j := by
    funext j
    rw [hr i j]
    exact (div_mul_cancel₀ _ (hv j).ne').symm
  have hsq := (scale H (r i) v).1
  rw [← hscale,hn,hw',mul_one] at hsq
  have hri : 0 ≤ r i := div_nonneg (hw i) (hv i).le
  have hr1 : r i = 1 := by nlinarith
  exact (div_eq_iff (hv i).ne').mp hr1 |>.trans (one_mul _)
end HPZProfile

open HPZProfile

theorem hpzProfile : (by
  classical
  exact
    ∀ (n H : ℕ), 0 < n → 0 < H →
      let B := fun (w : Fin n → ℝ) (i : Fin n) => ∑ j : Fin n,
        if Nat.dist i.val j.val ≤ H then w j else 0
      let C := fun w : Fin n → ℝ => ∑ i, w i * B w i
      let ok := fun w : Fin n → ℝ => (∀ i, 0 ≤ w i) ∧ (∑ i, (w i)^2) = 1
      ∃ v, ok v ∧ (∀ i, 0 < v i ∧ B v i = C v * v i) ∧
        (∀ i j : Fin n, i.val+j.val+1 = n → v i = v j) ∧
        (∀ i j : Fin n, i ≤ j → 2*j.val < n → v i ≤ v j) ∧
        ∀ w, ok w → C w ≤ C v ∧ (C w = C v → w = v)) := by
  classical
  intro n H hn hH
  dsimp only
  obtain ⟨v,hv,hnorm,hm⟩ := maximize H hn
  have he := eigen H hv hnorm hm
  have hp := positive H hH hv hnorm he
  refine ⟨v, ⟨hv.1,hnorm⟩, fun i => ⟨hp i,he i⟩, ?_, ?_, ?_⟩
  · intro i j hj
    have heq : i.rev = j := by
      apply Fin.ext
      rw [Fin.val_rev]
      omega
    exact (hv.2.1 i).trans (congrArg v heq)
  · intro i j hij hj
    exact hv.2.2 i j hij (by omega)
  · intro w hw
    exact universal H hH hp hnorm he w hw.1 hw.2


theorem Conjectures.Goldbach.Hpz84mProfile : (
by
  classical
  exact
    ∀ (n H : ℕ), 0 < n → 0 < H →
      let B := fun (w : Fin n → ℝ) (i : Fin n) => ∑ j : Fin n,
        if Nat.dist i.val j.val ≤ H then w j else 0
      let C := fun w : Fin n → ℝ => ∑ i, w i * B w i
      let ok := fun w : Fin n → ℝ => (∀ i, 0 ≤ w i) ∧ (∑ i, (w i)^2) = 1
      ∃ v, ok v ∧ (∀ i, 0 < v i ∧ B v i = C v * v i) ∧
        (∀ i j : Fin n, i.val+j.val+1 = n → v i = v j) ∧
        (∀ i j : Fin n, i ≤ j → 2*j.val < n → v i ≤ v j) ∧
        ∀ w, ok w → C w ≤ C v ∧ (C w = C v → w = v)
) :=
  hpzProfile
