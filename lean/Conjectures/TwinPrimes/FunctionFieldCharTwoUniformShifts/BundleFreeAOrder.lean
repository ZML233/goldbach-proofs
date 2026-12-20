import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleFreeARead
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRelDProjBasic
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleTopDDivided

/- FreeAOrder -/
section
/-!
# Measuring the total pole order

The multiplication error at a rank cut is constant in its first free
coordinate. A single lost pole can decrease total order by only one.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}


theorem linear_remove {p : RingPoly n} (i : Fin n) (hp : Tame p 1 1)
    (hi : p.degreeOf (some i) = 1) :
    ∃ c : ℂ_[2], (X (some i) - c • p).degreeOf (some i) = 0 := by
  let d := Finsupp.single (some i) 1
  let a := p.coeff d
  have h : (p - a • X (some i)).degreeOf (some i) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    intro m hm
    by_contra! hpos
    apply mem_support_iff.mp hm
    rw [coeff_sub,coeff_smul,smul_eq_mul,coeff_X]
    by_cases he : m = d
    · subst m
      simp [a,d]
    have hm' : p.coeff m = 0 := by
      by_contra hne
      have hd : d < m := lt_of_le_of_ne (Finsupp.single_le_iff.mpr hpos) (Ne.symm he)
      have heq := Finsupp.degree_strictMono hd
      rw [show d = _ from rfl,Finsupp.degree_single] at heq
      exact heq.not_ge (hp.order (mem_support_iff.mpr hne))
    simp [hm',show Finsupp.single (some i) 1 ≠ m from Ne.symm he]
  have ha : a ≠ 0 := by
    intro ha
    rw [ha,zero_smul,sub_zero,hi] at h
    exact one_ne_zero h
  refine ⟨a⁻¹,?_⟩
  have he : X (some i) - a⁻¹ • p = (-a⁻¹) • (p - a • X (some i)) := by
    rw [neg_smul,smul_sub,smul_smul,inv_mul_cancel₀ ha,one_smul,neg_sub]
  rw [he,smul_eq_C_mul]
  exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans h.le)

theorem flat_iff (A : Family n K N) (i : Fin n) (f : A.ScalarP) :
    A.flat i f ↔ ∀ t e, (f t).coeff (expn e) ≠ 0 → e (some i) = 0 := by
  constructor
  · intro hf t e he
    exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ (mem_support_iff.mpr he)).trans (hf t).le)
  intro hf t
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro m hm
  have he : expn (m : Var n → ℕ) = m := by ext; rfl
  exact (hf t m (by rw [he];exact mem_support_iff.mp hm)).le

def orderOf (A : Family n K N) (s : A.FaceT) (e : Index (Var n)) : ℕ :=
  ∑ j, A.pole s e j

def heavy (A : Family n K N) (m : ℕ) : Submodule ℂ_[2] A.ScalarP := {
  carrier := {f | ∀ s a e, (f (s,a)).coeff (expn e) ≠ 0 → m ≤ A.orderOf s e}
  zero_mem' := fun _ _ _ h => (h rfl).elim, add_mem' := by
    intro f g hf hg s a e he
    by_cases h : (f (s,a)).coeff (expn e) = 0
    · apply hg s a e
      intro e'
      apply he
      change (f (s,a)).coeff (expn e) + (g (s,a)).coeff (expn e) = 0
      rw [h,e',add_zero]
    exact hf s a e h
  smul_mem' := by
    intro c f hf s a e he
    exact hf s a e fun h => he (by rw [Pi.smul_apply,coeff_smul,h,smul_zero]) }

theorem order_range (A : Family n K N) (s : A.FaceT) {e : Index (Var n)}
    (he : A.scalarMeek s e) : s.val.card ≤ A.orderOf s e ∧ A.orderOf s e ≤ 2*s.val.card := by
  have hsum : A.orderOf s e = ∑ j ∈ s.val, A.pole s e j := by
    exact (sum_subset (subset_univ _) fun j _ hj => ite_eq_right hj).symm
  have h₁ : (∑ _j ∈ s.val, 1) ≤ ∑ j ∈ s.val, A.pole s e j :=
    sum_le_sum fun j hj => by rw [pole,ite_eq_left hj];omega
  have h₂ : (∑ j ∈ s.val, A.pole s e j) ≤ ∑ _j ∈ s.val, 2 := by
    apply sum_le_sum
    intro j hj
    rw [pole,ite_eq_left hj]
    have hb := he j hj
    rw [limit] at hb
    split at hb <;> omega
  rw [hsum,mul_comm]
  simpa using And.intro h₁ h₂

theorem active_pole (A : Family n K N) (s : A.FaceT) (e : Index (Var n)) :
    active (A.pole s e) = s.val := by
  ext j
  simp [pole]

theorem normal_iff (A : Family n K N) (s : A.FaceT) (i : Fin n) :
    some i ∈ A.normal s ↔ i.val < s.val.card := by
  rw [A.normal_eq,← A.axes_iff]
  simp

theorem flat_ready (A : Family n K N) (s : A.FaceT) (e : Index (Var n))
    (i : Fin n) (hi : i.val < s.val.card) :
    A.free s e (some i) = 0 :=
  A.free_at s e ((A.normal_iff _ _).mpr hi)

def timesY (A : Family n K N) (i : Fin n) : Module.End ℂ_[2] A.ScalarP :=
  A.repack.comp ((LinearMap.mulLeft ℂ_[2] (put (X (some i)))).comp A.unpackScalar)

theorem timesY_apply (A : Family n K N) (i : Fin n) (f : A.ScalarP) :
    A.timesY i f = A.repack (put (X (some i)) * A.unpackScalar f) := rfl

theorem scalar_frac (A : Family n K N) (s : A.FaceT) (a : MonicBase.Tag N)
    (e : Index (Var n)) :
    A.scalar s a e = A.fraction (A.numer s a e)
      (MonicBase.den none a (A.free s e)) (A.pole s e) := rfl

theorem timesY_atom (A : Family n K N) (i : Fin n) (s : A.FaceT) (a : MonicBase.Tag N)
    (e : Index (Var n)) :
    A.timesY i (atom (s,a) e) = A.repack (A.fraction (X (some i) * A.numer s a e)
      (MonicBase.den none a (A.free s e)) (A.pole s e)) := by
  rw [A.timesY_apply,A.unpackScalar_atom,A.scalar_frac,fraction,fraction,map_mul put,
    mul_div_assoc,mul_div_assoc]

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAUpper -/
section
/-!
# The first free coordinate at the poles of an upper rank

At a new slope, the coordinate differs from a multiple of the
corresponding hyperplane equation by a polynomial constant along
the transverse line. Only the multiple can contribute at the cut.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}


theorem normal_subset (A : Family n K N) (s t : A.FaceT) (hst : s.val.card ≤ t.val.card) :
    A.normal s ⊆ A.normal t := by
  intro v hv
  cases v with
  | none => exact (A.normal_t _ hv).elim
  | some i => exact (A.normal_iff _ _).mpr (((A.normal_iff _ _).mp hv).trans_le hst)

theorem cancelled_atom (A : Family n K N) (t : A.FaceT) (a : MonicBase.Tag N)
    (u : Index (Var n)) (j : Fin K) :
    ∃ (w : A.FaceT) (v : Index (Var n)), A.pole w v = A.pole t u - bit j ∧
      A.free w v = A.free t u ∧
      A.repack (A.fraction (A.numer t a u) (MonicBase.den none a (A.free t u))
        (A.pole t u - bit j)) = atom (w,a) v := by
  let d := A.pole t u - bit j
  have h : active d ⊆ t.val := by
    rw [← A.active_pole t u]
    exact fun k hk => mem_active.mpr fun he =>
      (mem_active.mp hk) (by simp [d,he])
  let w : A.FaceT := ⟨active d,(card_le_card h).trans t.property.1,t.property.2.mono h⟩
  let v := A.ready w d (A.free t u)
  have hp : A.pole w v = d := A.ready_pole (s:=w) rfl _
  have hf : A.free w v = A.free t u := A.ready_free w d fun k hk =>
    A.free_at t _ (A.normal_subset w t (card_le_card h) hk)
  refine ⟨w,v,hp,hf,?_⟩
  rw [← A.repack_scalar w a v,A.scalar_frac,numer,numer,hp,hf]

theorem transverse (A : Family n K N) (s t : A.FaceT) (i : Fin n) (hi : i.val = s.val.card)
    (ht : i.val < t.val.card) (j : Fin K) (hj : A.β j ∉ s.val.image A.β)
    (a : MonicBase.Tag N) (u : Index (Var n)) :
    ∃ c : ℂ_[2], (bind₁ (A.chart s).back
      ((X (some i) - c • A.L j) * A.numer t a u)).degreeOf (some i) = 0 := by
  obtain ⟨c,hc⟩ := linear_remove i (Tame.subst (A.chart s).rev (A.linear_tame j))
    (A.degree_fresh s i hi j hj)
  refine ⟨c,?_⟩
  rw [map_mul,map_sub,map_smul,bind₁_X_right,A.back_tail s i hi.ge]
  apply Nat.eq_zero_of_le_zero
  apply (degreeOf_mul_le _ _ _).trans
  rw [hc,A.degree_back_zero s _ _ (A.numer_degree t a u) i hi (hi.symm.trans_lt ht),zero_add]

theorem timesY_upper_atom (A : Family n K N) {s t : A.FaceT} {i : Fin n}
    (hs : i.val = s.val.card) (ht : i.val < t.val.card)
    {a b : MonicBase.Tag N} {u e : Index (Var n)}
    (he : (A.timesY i (atom (t,a) u) (s,b)).coeff (expn e) ≠ 0) :
    e (some i) = 0 ∧ A.orderOf t u = 1 + A.orderOf s e := by
  have hcard : (s.val.image A.β).card < (t.val.image A.β).card := by
    rw [card_image_of_injOn t.property.2]
    exact card_image_le.trans_lt (hs.symm.trans_lt ht)
  obtain ⟨_,hj,hj'⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨j,hjt,rfl⟩ := mem_image.mp hj
  have hjd : A.pole t u j ≠ 0 := by rw [pole,ite_eq_left hjt];exact Nat.succ_ne_zero _
  obtain ⟨c,hc⟩ := A.transverse s t i hs ht j hj' a u
  let d := A.pole t u
  let k := MonicBase.den none a (A.free t u)
  let p := A.numer t a u
  let g := (X (some i) - c • A.L j) * p
  have hz : (A.repack (A.fraction g k d) (s,b)).coeff (expn e) = 0 := by
    apply A.detect s e
    rw [A.unpack_repack]
    exact Submodule.subset_span ⟨g,k,d,rfl,Or.inr ⟨i,hs,j,hjd,hj',hc⟩⟩
  have hq : A.fraction g k d = A.fraction (X (some i) * p) k d -
      c • A.fraction p k (d - bit j) := by
    rw [← A.frac_cancel hjd]
    simp only [g,d,fraction,sub_mul,smul_mul_assoc,map_sub,map_smul,sub_div,smul_div_assoc]
  rw [hq,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,coeff_sub,coeff_smul] at hz
  obtain ⟨w,v,hp,hf,hv⟩ := A.cancelled_atom t a u j
  have he' : (atom (w,a) v (s,b)).coeff (expn e) ≠ 0 := by
    intro hz'
    apply he
    rw [A.timesY_atom]
    rw [sub_eq_zero] at hz
    rw [hz,hv,hz',smul_zero]
  rw [atom_coefficient] at he'
  obtain ⟨hw,rfl⟩ := of_not_not fun h => he' (ite_eq_right h)
  obtain rfl : s = w := congrArg Prod.fst hw
  constructor
  · rw [← A.free_away s v (mt (A.normal_iff s i).mp (not_lt.mpr hs.ge)),hf,A.flat_ready t u i ht]
  rw [orderOf,orderOf,hp]
  have ho : ∑ k, d k = ∑ k, (bit j + (d-bit j)) k :=
    congrArg (fun f : Fin K → ℕ => ∑ k, f k) (add_tsub_cancel_of_le (bit_le hjd)).symm
  simp only [Pi.add_apply,sum_add_distrib] at ho
  rw [ho,show (∑ k, bit j k) = 1 from by simp [bit,Pi.single_apply]]

theorem timesY_upper (A : Family n K N) (i : Fin n) {f : A.ScalarP}
    (hf : A.rankGe (i.val+1) f) {m : ℕ} (hm : m=0 ∨ f ∈ A.heavy (m+1)) :
    A.flat i (A.atRank i.val (A.timesY i f)) ∧ A.atRank i.val (A.timesY i f) ∈ A.heavy m := by
  let V := Primitive.flatSpace A i ⊓ A.heavy m
  suffices A.atRank i.val (A.timesY i f) ∈ V from this
  apply poly_induction ((A.atRank i.val).comp (A.timesY i)) f V
  rintro ⟨t,a⟩ u hu
  have ht : i.val < t.val.card := le_of_not_gt fun h => hu (by rw [hf t a h];rfl)
  have h (s : A.FaceT) (b : MonicBase.Tag N) (e : Index (Var n))
      (he : (A.atRank i.val (A.timesY i (atom (t,a) u)) (s,b)).coeff (expn e) ≠ 0) :
      e (some i) = 0 ∧ m ≤ A.orderOf s e := by
    rw [atRank_apply] at he
    split at he
    · next hs =>
      obtain ⟨h₁,h₂⟩ := A.timesY_upper_atom hs.symm ht he
      rcases hm with h|hm
      · exact ⟨h₁,h ▸ Nat.zero_le _⟩
      have hb := hm t a u hu
      rw [h₂] at hb
      exact ⟨h₁,by omega⟩
    exact (he rfl).elim
  exact ⟨(A.flat_iff i _).mpr (fun t e he => (h t.1 t.2 e he).1),fun s b e he => (h s b e he).2⟩

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeADeriv -/
section
/-!
# Differentiation along a free chart coordinate
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}


variable (A : Family n K N) (s : A.FaceT) (i : Fin n)

def chartDeriv : Derivation ℂ_[2] (Rat n) (Rat n) :=
  ∑ k, (A.chart s).b i k • Ratio.diff (some k)

theorem chartDeriv_apply (z : Rat n) :
    A.chartDeriv s i z = ∑ k, (A.chart s).b i k • Ratio.diff (some k) z := by
  unfold chartDeriv
  generalize (univ : Finset (Fin n)) = T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert k T hk ih =>
    rw [sum_insert hk,sum_insert hk,add_apply,ih,smul_apply]

theorem direction_X {j : Fin n} (hj : s.val.card ≤ j.val) :
    A.chartDeriv s i (put (X (some j))) = if j = i then 1 else 0 := by
  have hj' : j ∉ A.axes s := mt (A.axes_iff s j).mp hj.not_gt
  rw [A.chartDeriv_apply]
  simp only [Ratio.apply_put,pderiv_X,Pi.single_apply,Option.some.injEq]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · rw [A.tail_dual s hj',ite_eq_left rfl,map_one]
    split <;> simp
  intro k _ h
  rw [ite_eq_right h.symm,map_zero,smul_zero]

theorem direction_none : A.chartDeriv s i (put (X none)) = 0 := by
  simp [chartDeriv_apply,Ratio.apply_put,pderiv_X]

theorem direction_base : A.chartDeriv s i (put (A.base.atVar none)) = 0 := by
  rw [A.chartDeriv_apply]
  apply sum_eq_zero
  intro k _
  have hk : some k ∉ (A.base.atVar (none : Var n)).vars :=
    fun h => mem_vars_iff_degreeOf_ne_zero.mp h (A.base_degree k)
  rw [Ratio.apply_put,pderiv_eq_zero_of_notMem_vars hk,map_zero,smul_zero]

def rate (j : Fin K) : ℂ_[2] := A.slope j ⬝ᵥ (A.chart s).b i

theorem pderiv_L (j : Fin K) (k : Fin n) :
    pderiv (some k) (A.L j) = C (A.slope j k) := by
  simp [L,eqn,slope,pderiv_X,Pi.single_apply,mul_ite]

theorem rate_zero (hi : s.val.card ≤ i.val) (j : Fin K) (hj : A.β j ∈ s.val.image A.β) :
    A.rate s i j = 0 := by
  obtain ⟨l,hl,h⟩ := mem_image.mp hj
  have he : A.slope j = (A.chart s).a ((A.chart s).pl l) := by
    funext k
    have hd := (A.chart s).dL ((A.chart s).pl l) k
    rw [← (A.chart s).place_eq l hl,(A.chart s).corr l hl,
      show eqn n A.β A.u l = A.L l by rfl,A.pderiv_L] at hd
    rw [← C_injective (Var n) ℂ_[2] hd,slope,slope,h]
  have hne : (A.chart s).pl l ≠ i := fun he =>
    ((A.pl_lt s hl).trans_le hi).ne (congrArg Fin.val he)
  rw [rate,he,(A.chart s).dual _ (mem_univ _) i (mem_univ _),ite_eq_right hne]

theorem direction_L (j : Fin K) :
    A.chartDeriv s i (put (A.L j)) = algebraMap ℂ_[2] (Rat n) (A.rate s i j) := by
  simp only [A.chartDeriv_apply,Ratio.apply_put,A.pderiv_L,Ratio.putC,
    Algebra.smul_def,rate,dotProduct,map_sum,map_mul]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem deriv_prod_zero {I : Type} (D : Derivation ℂ_[2] (Rat n) (Rat n)) (T : Finset I)
    (z : I → Rat n) (hz : ∀ k ∈ T, D (z k) = 0) : D (∏ k ∈ T, z k) = 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert k T hk ih =>
    rw [prod_insert hk,Derivation.leibniz,ih (fun l hl => hz l (mem_insert_of_mem hl)),
      hz k (mem_insert_self ..),smul_zero,smul_zero,add_zero]

theorem direction_pole (hi : s.val.card ≤ i.val) (e : Index (Var n)) :
    A.chartDeriv s i (put (multi A.L (A.pole s e))) = 0 := by
  simp only [multi,map_prod,map_pow]
  apply deriv_prod_zero
  intro j _
  by_cases hj : j ∈ s.val
  · rw [Derivation.leibniz_pow,A.direction_L,A.rate_zero s i hi j (mem_image_of_mem _ hj),
      map_zero,smul_zero,nsmul_zero]
  rw [pole,ite_eq_right hj,pow_zero]
  simp

theorem direction_numer (hi : s.val.card ≤ i.val) (a : MonicBase.Tag N) (e : Index (Var n)) :
    A.chartDeriv s i (put (A.numer s a e)) =
      (e (some i) : ℂ_[2]) • put (A.numer s a (e - bit (some i))) := by
  let m := MonicBase.idx none a (A.free s e)
  let v := some i
  let H := univ.erase v
  have hv : v ∉ A.normal s := mt (A.normal_iff _ _).mp hi.not_gt
  have hv' : m v = e v := (idx_away _ _ (Option.some_ne_none _)).trans (A.free_away s _ hv)
  have hm (k : Var n) (hk : k ≠ v) :
      MonicBase.idx none a (A.free s (e - bit v)) k = m k := by
    have h (j : Var n) (hj : j ≠ v) : A.free s (e - bit v) j = A.free s e j := by
      simp only [free,Pi.sub_apply,bit_at,ite_eq_right hj,tsub_zero]
    cases a with
    | none => exact h k hk
    | some l =>
      rw [show m = _ from rfl,MonicBase.idx]
      by_cases hkn : k = none
      · subst k; simp [m,MonicBase.idx]
      simp [m,MonicBase.idx,hkn,h k hk]
  have hz : A.chartDeriv s i (∏ k ∈ H, put (X k) ^ m k) = 0 := by
    apply deriv_prod_zero
    intro k hk
    cases k with
    | none => rw [Derivation.leibniz_pow,A.direction_none,smul_zero,nsmul_zero]
    | some l =>
      by_cases hl : l.val < s.val.card
      · rw [show m (some l) = 0 from A.normal_idx s a e ((A.normal_iff _ _).mpr hl),pow_zero]
        simp
      have hne : l ≠ i := fun he => (mem_erase.mp hk).1 (congrArg some he)
      rw [Derivation.leibniz_pow,A.direction_X s i (le_of_not_gt hl),ite_eq_right hne,
        smul_zero,nsmul_zero]
  let m' := MonicBase.idx none a (A.free s (e - bit v))
  have hv'' : m' v = e v - 1 := by
    rw [show m' v = _ from idx_away _ _ (Option.some_ne_none _),A.free_away s _ hv,
      Pi.sub_apply,bit_at,ite_eq_left rfl]
  have hh : (∏ k ∈ H, put (X (R:=ℂ_[2]) k) ^ m' k) = ∏ k ∈ H, put (X k) ^ m k :=
    prod_congr rfl (fun k hk => congrArg _ (hm k (mem_erase.mp hk).1))
  have hsplit (u : Index (Var n)) : put (multi (X (R:=ℂ_[2])) u) =
      put (X v)^u v * ∏ k ∈ H, put (X k) ^ u k := by
    simp only [multi,map_prod,map_pow]
    exact (mul_prod_erase _ _ (mem_univ _)).symm
  change A.chartDeriv s i (put (multi X m)) = (e v:ℂ_[2]) • put (multi X m')
  rw [hsplit,hsplit,Derivation.leibniz,hz,smul_zero,zero_add,Derivation.leibniz_pow,
    A.direction_X s i hi,ite_eq_left rfl,hv',hv'',hh]
  simp only [smul_eq_mul,mul_one,nsmul_eq_mul,Algebra.smul_def,map_natCast]
  ac_rfl

end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAScalar -/
section
/-!
# The scalar connection in a free chart direction
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}

open Dwork

variable (A : Family n K N) (s : A.FaceT) (i : Fin n)

theorem pole_congr {e v : Index (Var n)}
    (he : ∀ l : Fin n, l.val < s.val.card → e (some l) = v (some l)) :
    A.pole s e = A.pole s v := by
  funext j
  by_cases hj : j ∈ s.val
  · rw [pole,pole,he _ (A.pl_lt s hj)]
  rw [pole,pole,ite_eq_right hj,ite_eq_right hj]

theorem pole_step (hi : s.val.card ≤ i.val) (e : Index (Var n)) :
    A.pole s (e-bit (some i)) = A.pole s e := by
  apply A.pole_congr
  intro l hl
  have hn : l ≠ i := fun h => (hl.trans_le hi).ne (congrArg Fin.val h)
  rw [Pi.sub_apply,bit_at,ite_eq_right (mt Option.some.inj hn),tsub_zero]

theorem pole_raise (hi : s.val.card ≤ i.val) (e : Index (Var n)) :
    A.pole s (bit (some i)+e) = A.pole s e := by
  apply A.pole_congr
  intro l hl
  have hn : l ≠ i := fun h => (hl.trans_le hi).ne (congrArg Fin.val h)
  rw [Pi.add_apply,bit_at,ite_eq_right (mt Option.some.inj hn),zero_add]

theorem den_congr (a : MonicBase.Tag N) {e v : Index (Var n)} (he : e none = v none) :
    MonicBase.den none a (A.free s e) = MonicBase.den none a (A.free s v) := by
  cases a with
  | none => rfl
  | some j => rw [MonicBase.den,MonicBase.den,A.free_away s _ (A.normal_t s),
      A.free_away s _ (A.normal_t s),he]

theorem numer_raise (hi : s.val.card ≤ i.val) (a : MonicBase.Tag N) (e : Index (Var n)) :
    A.numer s a (bit (some i)+e) = X (some i) * A.numer s a e := by
  have h : MonicBase.idx none a (A.free s (bit (some i)+e)) =
      bit (some i) + MonicBase.idx none a (A.free s e) := by
    funext l
    cases l with
    | none =>
      cases a <;> simp [MonicBase.idx,free,bit_at]
    | some j =>
      rw [idx_away _ _ (Option.some_ne_none _),Pi.add_apply,idx_away _ _ (Option.some_ne_none _)]
      by_cases hj : j = i
      · subst j
        have hm : some i ∉ A.normal s := mt (A.normal_iff _ _).mp hi.not_gt
        rw [A.free_away s _ hm,A.free_away s _ hm,Pi.add_apply]
      simp [free,bit_at,hj]
  rw [numer,numer,h,multi_add,multi_bit]

theorem unpack_Y_atom (hi : s.val.card ≤ i.val) (a : MonicBase.Tag N) (e : Index (Var n)) :
    A.unpackScalar (A.Y i (atom (s,a) e)) = put (X (some i)) * A.scalar s a e := by
  rw [A.Y_atom]
  change A.unpackScalar (atom (s,a) (bit (some i)+e)) = _
  rw [A.unpackScalar_atom,A.scalar_frac,A.scalar_frac,A.pole_raise s i hi,A.numer_raise s i hi,
    A.den_congr s a (e:=bit (some i)+e) (v:=e) (by simp [bit_at]),
    fraction,fraction,map_mul put,mul_div_assoc,mul_div_assoc]

theorem ddiv_zero (D : Derivation ℂ_[2] (Rat n) (Rat n)) {z : Rat n} (hz : D z = 0)
    (w : Rat n) : D (w / z) = D w / z := by
  rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,hz,smul_zero,smul_zero,zero_add,
    smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem direction_scalar (hi : s.val.card ≤ i.val) (a : MonicBase.Tag N) (e : Index (Var n)) :
    A.chartDeriv s i (A.scalar s a e) =
      (e (some i) : ℂ_[2]) • A.scalar s a (e - bit (some i)) := by
  have hz (k : ℕ) : A.chartDeriv s i (put (A.base.atVar none)^k) = 0 := by
    rw [Derivation.leibniz_pow,A.direction_base,smul_zero,nsmul_zero]
  rw [A.scalar_frac,A.scalar_frac,A.pole_step s i hi,
    A.den_congr s a (e:=e-bit (some i)) (v:=e) (by simp [bit_at]),
    fraction,fraction,den,ddiv_zero _ (A.direction_pole s i hi e),ddiv_zero _ (hz _),
    A.direction_numer s i hi,smul_div_assoc,smul_div_assoc]

theorem tangent_eq (x : Rat n) :
    (∑ k, (A.chart s).b i k • A.conn k x) =
      A.chartDeriv s i x + (dworkGamma 2 • A.chartDeriv s i A.potential)*x := by
  simp only [chartDeriv_apply,conn,twist_at,smul_add,sum_add_distrib,Finset.smul_sum,
    Finset.sum_mul]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← smul_mul_assoc,smul_comm]

theorem twist_rate (x : Rat n) :
    (dworkGamma 2 • A.chartDeriv s i A.potential)*x =
      ∑ j, (-(dworkGamma 2 * A.γ j * A.rate s i j)) • (x / put (A.L j)^2) := by
  rw [potential,map_sum,Finset.smul_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Derivation.map_smul,Derivation.leibniz_inv,A.direction_L]
  simp only [smul_eq_mul,Algebra.smul_def,map_mul,map_neg,div_eq_mul_inv,inv_pow]
  ring

namespace Comparison
variable {A} (C : A.Comparison)

theorem tangent_Y_atom (hi : s.val.card ≤ i.val) (a : MonicBase.Tag N) (e : Index (Var n)) :
    C.tangent i (A.Y i (atom (s,a) e)) = atom (s,a) e + A.timesY i (C.tangent i (atom (s,a) e)) := by
  have h := A.unpack_Y_atom s i hi a e
  rw [A.Y_atom,A.unpackScalar_atom] at h
  rw [A.Y_atom,A.timesY_apply]
  conv_lhs => rw [← A.repack_unpack (C.tangent i _)]
  conv_rhs => lhs; rw [← A.repack_scalar s a e]
  rw [← map_add,C.unpack_tangent,C.unpack_tangent,h,A.tangent_eq,A.tangent_eq,
    Derivation.leibniz,A.direction_X s i hi,ite_eq_left rfl,smul_eq_mul,smul_eq_mul]
  congr 1
  ring

theorem tangent_Y {f : A.ScalarP} (hf : A.scalarLayer i.val f) :
    C.tangent i (A.Y i f) = f + A.timesY i (C.tangent i f) := by
  refine poly_eq ((C.tangent i).comp (A.Y i)) (LinearMap.id + (A.timesY i).comp (C.tangent i)) f ?_
  rintro ⟨t,a⟩ e he
  exact C.tangent_Y_atom t i (hf t a e he).1.le a e

theorem timesY_layer {f : A.ScalarP} (hf : A.scalarLayer i.val f) :
    A.timesY i f = A.Y i f := by
  apply poly_eq (A.timesY i) (A.Y i) f
  rintro ⟨t,a⟩ e he
  rw [A.timesY_apply,A.unpackScalar_atom,← A.unpack_Y_atom t i (hf t a e he).1.le,A.repack_unpack]

end Comparison
end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end

/- FreeAJump -/
section
/-!
# A new pole in a free chart direction

For an input constant in the first free coordinate the derivative of the
phase inserts one new double pole. The new normal form has that same
numerator. This accounts for both rank and total pole order.
-/

noncomputable section
namespace ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family

open TgfqtLongProof.Polar TgfqtLongProof.Polar.Forms TgfqtLongProof.EvalSum Gysin Finset
open MvPolynomial
open scoped Classical

variable {n K N : ℕ} {A : Family n K N} {r : ℕ}

open Dwork

theorem heavy_atom (A : Family n K N) (s : A.FaceT) (a : MonicBase.Tag N)
    (u : Index (Var n)) {m : ℕ} (hm : m ≤ A.orderOf s u) :
    atom (s,a) u ∈ A.heavy m := by
  intro t b e he
  rw [atom_coefficient] at he
  obtain ⟨h,rfl⟩ := of_not_not fun h => he (ite_eq_right h)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact hm

theorem rank_atom (A : Family n K N) (s : A.FaceT) (a : MonicBase.Tag N)
    (u : Index (Var n)) (hr : r ≤ s.val.card) : A.rankGe r (atom (s,a) u) := by
  intro t b ht
  rw [mono_at,ite_eq_right (fun h => (ht.trans_le hr).ne
    (congrArg (fun q : A.Label => q.1.val.card) h))]

theorem jump_atom (A : Family n K N) (s : A.FaceT) (a : MonicBase.Tag N)
    (u : Index (Var n)) (l : Fin n) (hl : s.val.card = l.val) (hu : u (some l) = 0)
    (j : Fin K) (hj : A.β j ∉ s.val.image A.β) :
    ∃ (t : A.FaceT) (v : Index (Var n)), t.val.card = l.val+1 ∧
      A.orderOf t v = A.orderOf s u + 2 ∧
      A.repack (A.scalar s a u / put (A.L j)^2) = atom (t,a) v := by
  have hjs : j ∉ s.val := fun h => hj (mem_image_of_mem _ h)
  let d := A.pole s u + bit j + bit j
  have hd : active d = insert j s.val := by
    ext k
    simp [d,pole,bit_at]; tauto
  have ht : admissible n A.β (insert j s.val) := by
    constructor
    · rw [card_insert_of_notMem hjs,hl];exact l.isLt
    rw [coe_insert,Set.injOn_insert (show j ∉ (s.val : Set _) from hjs)]
    exact ⟨s.property.2,by simpa only [coe_image] using
      (show A.β j ∉ (s.val.image A.β : Set _) from hj)⟩
  let t : A.FaceT := ⟨insert j s.val,ht⟩
  have ht' : t.val.card = l.val+1 := (card_insert_of_notMem hjs).trans (congrArg Nat.succ hl)
  have hm (k : Var n) (hk : k ∈ A.normal t) : A.free s u k = 0 := by
    cases k with
    | none => exact (A.normal_t t hk).elim
    | some k =>
      have hkl := (A.normal_iff t k).mp hk
      rcases (show k.val ≤ l.val from by omega).eq_or_lt with h|h
      · obtain rfl : k = l := Fin.ext h
        rw [A.free_away s _ (mt (A.normal_iff _ _).mp (not_lt.mpr hl.le)),hu]
      exact A.flat_ready s _ _ (h.trans_eq hl.symm)
  let v := A.ready t d (A.free s u)
  have hp : A.pole t v = d := A.ready_pole (s:=t) hd.symm _
  have hf : A.free t v = A.free s u := A.ready_free t d hm
  refine ⟨t,v,ht',?_,?_⟩
  · rw [orderOf,hp,orderOf]
    simp [d,sum_add_distrib,bit,Pi.single_apply,add_assoc]
  rw [← A.repack_scalar t a v,scalar,scalar,hf,hp]
  simp only [d,multi_add,multi_bit,map_mul put,← div_mul_eq_div_div, sq,mul_assoc]

namespace Comparison
variable (C : A.Comparison)

theorem tangent_jump (s : A.FaceT) (a : MonicBase.Tag N) (u : Index (Var n))
    (l : Fin n) (hl : s.val.card = l.val) (hu : u (some l) = 0)
    (i : Fin n) (hi : l.val ≤ i.val) :
    C.tangent i (atom (s,a) u) - (u (some i):ℂ_[2]) • atom (s,a) (u-bit (some i))
      ∈ A.rankSpace (l.val+1) ⊓ A.heavy (A.orderOf s u+2) := by
  have hi' := hl.trans_le hi
  rw [← A.repack_unpack (C.tangent i _)]
  rw [C.unpack_tangent,A.tangent_eq,A.direction_scalar s i hi',A.twist_rate,
    map_add,map_smul,A.repack_scalar,add_sub_cancel_left,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  by_cases hj : A.β j ∈ s.val.image A.β
  · rw [A.rate_zero s i hi' j hj,mul_zero,neg_zero,zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨t,v,ht,hv,he⟩ := A.jump_atom s a u l hl hu j hj
  rw [he]
  exact Submodule.smul_mem _ _ ⟨A.rank_atom t a v ht.ge,A.heavy_atom t a v hv.ge⟩

theorem ordinary_block (s : A.FaceT) (a : MonicBase.Tag N) (u : Index (Var n))
    (l : Fin n) (hl : s.val.card = l.val) (hu : u (some l) = 0)
    (i : Fin n) (hi : l.val ≤ i.val) :
    C.block l.val i (atom (s,a) u) = (u (some i):ℂ_[2]) • atom (s,a) (u-bit (some i)) := by
  have h := (C.tangent_jump s a u l hl hu i hi).1
  have hz := rankGe.truncate h
  rw [map_sub,map_smul,sub_eq_zero] at hz
  rw [block_def,hz]
  congr 1
  funext ⟨t,b⟩
  rw [atRank_apply]
  split
  · rfl
  next ht =>
    rw [mono_at,ite_eq_right (fun he => ht ((congrArg (fun z : A.Label => z.1.val.card) he).trans hl))]

theorem tangent_const (i : Fin n) (f : A.Layer i.val) (hf : A.flat i f.val)
    {m : ℕ} (hm : f.val ∈ A.heavy m) :
    C.tangent i f.val ∈ A.rankSpace (i.val+1) ⊓ A.heavy (m+2) := by
  apply poly_induction (C.tangent i) f.val _
  rintro ⟨s,a⟩ u hu
  have hv := (A.flat_iff i f.val).mp hf (s,a) _ hu
  have h := C.tangent_jump s a u i (f.property s a u hu).1 hv i le_rfl
  rw [hv,Nat.cast_zero,zero_smul,sub_zero] at h
  exact ⟨h.1,fun t b e he => (Nat.add_le_add_right (hm s a u hu) _).trans (h.2 t b e he)⟩

theorem vanishes (i : Fin n) (f : A.Layer i.val) (hf : A.flat i f.val) : C.B i f = 0 := by
  have h := (C.tangent_const i f hf (m:=0) (fun _ _ _ _ => Nat.zero_le _)).1
  exact Subtype.ext (rankGe.truncate h)

end Comparison
end ChowlaAndTwinPrimeOverFqT.Pole.RelD.Family
end
end
