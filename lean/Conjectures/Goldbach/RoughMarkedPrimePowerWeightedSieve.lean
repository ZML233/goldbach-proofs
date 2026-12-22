import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Conjectures.Goldbach.FixedEvenDownwardClosedOptimalSelbergSquare
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Defs

namespace Sd
open Finset

noncomputable def expect (P : Finset ℕ) (t : ℕ → ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ s ∈ P.powerset, (∏ p ∈ P, if p ∈ s then t p else 1-t p) * f s

theorem factor (P : Finset ℕ) (t : ℕ → ℝ) (g : ℕ → Bool → ℝ) :
    expect P t (fun s => ∏ p ∈ P, g p (decide (p ∈ s))) =
    ∏ p ∈ P, (t p * g p true + (1-t p)*g p false) := by
  rw [expect, Finset.prod_add]
  refine sum_congr rfl fun s hs => ?_
  have he := prod_piecewise P s (fun p => t p * g p true) (fun p => (1-t p)*g p false)
  rw [inter_eq_right.mpr (mem_powerset.mp hs)] at he
  rw [← he, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ s <;> simp [Finset.piecewise, hp]

theorem pair (P : Finset ℕ) (t : ℕ → ℝ) (g : ℕ → Bool → Bool → ℝ) :
    expect P t (fun s => expect P t (fun r =>
      ∏ p ∈ P, g p (decide (p ∈ s)) (decide (p ∈ r)))) =
    ∏ p ∈ P, (t p * (t p * g p true true + (1-t p)*g p true false) +
      (1-t p)*(t p * g p false true + (1-t p)*g p false false)) := by
  have he (s : Finset ℕ) := factor P t (fun p => g p (decide (p ∈ s)))
  simp_rw [he]
  exact factor P t (fun p x => t p * g p x true + (1-t p) * g p x false)

end Sd

namespace Sd
open Finset

theorem marginal (P D : Finset ℕ) (hd : D ⊆ P) (t : ℕ → ℝ) :
    expect P t (fun s => if D ⊆ s then (1:ℝ) else 0) = ∏ p ∈ D, t p := by
  let g : ℕ → Bool → ℝ := fun p b => if p ∈ D then if b then 1 else 0 else 1
  have hg (s : Finset ℕ) : (if D ⊆ s then (1:ℝ) else 0) =
      ∏ p ∈ P, g p (decide (p ∈ s)) := by
    by_cases h : D ⊆ s
    · rw [ite_eq_left h]
      symm
      apply prod_eq_one
      intro p _
      by_cases hp : p ∈ D
      · simp [g,hp,h hp]
      · simp [g,hp]
    · rw [ite_eq_right h]
      obtain ⟨p,hp,hs⟩ := not_subset.mp h
      exact (prod_eq_zero (hd hp) (by simp [g,hp,hs])).symm
  simp_rw [hg]
  rw [factor]
  calc
    _ = ∏ p ∈ P, if p ∈ D then t p else 1 := by
      refine prod_congr rfl fun p _ => ?_
      by_cases hp : p ∈ D <;> simp [g,hp]
    _ = _ := by
      rw [← prod_filter, show P.filter (fun p => p ∈ D) = D by
        ext p; simp only [mem_filter]; exact and_iff_right_of_imp fun h => hd h]

noncomputable def expand (D : Finset ℕ) (a : ℕ → ℝ) (s : Finset ℕ) :=
  ∑ d ∈ D, if d.primeFactors ⊆ s then a d else 0

private theorem expanded_aux (P D : Finset ℕ) (A : ℕ → Finset ℕ)
    (hd : ∀ d ∈ D, A d ⊆ P) (t : ℕ → ℝ) (a : ℕ → ℝ) :
    expect P t (fun s => ∑ d ∈ D, if A d ⊆ s then a d else 0) =
    ∑ d ∈ D, a d * ∏ p ∈ A d, t p := by
  unfold expect
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d h => ?_
  rw [← marginal P (A d) (hd d h) t, expect, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  by_cases he : A d ⊆ s <;> simp [he, mul_comm]

theorem expanded (P D : Finset ℕ) (hd : ∀ d ∈ D, d.primeFactors ⊆ P)
    (t : ℕ → ℝ) (a : ℕ → ℝ) :
    expect P t (expand D a) = ∑ d ∈ D, a d * ∏ p ∈ d.primeFactors, t p :=
  expanded_aux P D Nat.primeFactors hd t a

theorem marked (P D : Finset ℕ) (hd : ∀ d ∈ D, d.primeFactors ⊆ P)
    (t : ℕ → ℝ) (a : ℕ → ℝ) (q : ℕ) (hq : q ∈ P) :
    expect P t (fun s => if q ∈ s then expand D a s else 0) =
    ∑ d ∈ D, a d * ∏ p ∈ insert q d.primeFactors, t p := by
  rw [← expanded_aux P D (fun d => insert q d.primeFactors)
    (fun d h => insert_subset hq (hd d h)) t a]
  apply congrArg (expect P t)
  funext s
  by_cases h : q ∈ s <;> simp [expand,h,insert_subset_iff]
end Sd


namespace Tr
open Finset

theorem divsum (R : ℕ) (hr : 2 ≤ R) :
    (∑ d ∈ Finset.Icc 1 R, (d.divisors.card:ℝ)) ≤ (R:ℝ)*(1 + Real.log R) := by
  have count (d : ℕ) (hd : d ∈ Icc 1 R) :
      (d.divisors.card : ℝ) = ∑ k ∈ Icc 1 R, if k ∣ d then (1:ℝ) else 0 := by
    have eq : d.divisors = (Icc 1 R).filter (fun k => k ∣ d) := by
      ext k
      obtain ⟨h1,h2⟩ := mem_Icc.mp hd
      rw [Nat.mem_divisors, mem_filter,mem_Icc]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 h1,(Nat.le_of_dvd h1 h.1).trans h2⟩,h.1⟩,
        fun h => ⟨h.2, Nat.ne_of_gt h1⟩⟩
    rw [eq, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_congr rfl count, sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log R)
    (Nat.cast_nonneg R))
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
  apply sum_le_sum
  intro k hk
  have hpos : 0 < k := (mem_Icc.mp hk).1
  have eq : (Icc 1 R).filter (fun d => k ∣ d) =
      (range R.succ).filter (fun d => d ≠ 0 ∧ k ∣ d) := by
    ext d
    simp only [mem_filter,mem_Icc,mem_range,Nat.lt_succ_iff,Nat.one_le_iff_ne_zero]
    exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩, fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, eq, Nat.card_multiples', ← div_eq_mul_inv]
  exact (le_div_iff₀ (by exact_mod_cast hpos : 0 < (k:ℝ))).mpr
    (by exact_mod_cast Nat.div_mul_le_self R k)
end Tr


namespace Tr
open Finset

theorem cost (P : Finset ℕ) (R : ℕ) (ν : ℕ → ℝ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hv : ∀ p ∈ P, 0 ≤ ν p ∧ ν p ≤ 2) :
    let D := P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ R)
    (∑ s ∈ D, ∏ p ∈ s, ν p) ≤ ∑ d ∈ Finset.Icc 1 R, (d.divisors.card:ℝ) := by
  classical
  intro D
  let f := fun s : Finset ℕ => ∏ p ∈ s, p
  have hsub (s : Finset ℕ) (hs : s ∈ D) : s ⊆ P := mem_powerset.mp (mem_filter.mp hs).1
  have hpos (s : Finset ℕ) (hs : s ⊆ P) : 0 < f s := prod_pos fun p h => (hp _ (hs h)).pos
  have hinj (s t : Finset ℕ) (hs : s ⊆ P) (ht : t ⊆ P) (he : f s = f t) : s = t := by
    have hh := congrArg Nat.primeFactors he
    unfold f at hh
    rwa [Nat.primeFactors_prod (fun p h => hp p (hs h)),
      Nat.primeFactors_prod (fun p h => hp p (ht h))] at hh
  have hi : Set.InjOn f (↑D : Set (Finset ℕ)) :=
    fun s hs t ht => hinj s t (hsub s hs) (hsub t ht)
  have hmap : D.image f ⊆ Icc 1 R := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨hpos s (hsub s hs),(mem_filter.mp hs).2⟩
  calc
    _ ≤ ∑ s ∈ D, ((f s).divisors.card : ℝ) := by
      apply sum_le_sum
      intro s hs
      have sp := hsub s hs
      have hc : s.powerset.card ≤ (f s).divisors.card := by
        apply card_le_card_of_injOn f
        · intro t ht
          exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht),(hpos s sp).ne'⟩
        · intro t ht u hu
          exact hinj t u (Subset.trans (mem_powerset.mp ht) sp) (Subset.trans (mem_powerset.mp hu) sp)
      rw [card_powerset] at hc
      calc
        _ ≤ ∏ _p ∈ s, (2 : ℝ) :=
          prod_le_prod₀ (fun p h => (hv p (sp h)).1) (fun p h => (hv p (sp h)).2)
        _ = (2:ℝ)^s.card := prod_const _
        _ ≤ _ := by exact_mod_cast hc
    _ = ∑ d ∈ D.image f, (d.divisors.card : ℝ) := by rw [sum_image hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => Nat.cast_nonneg _)
end Tr


namespace Tr
open Finset

theorem mass (P : Finset ℕ) (R : ℕ) (h : ℕ → ℝ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hr : 2 ≤ R) (hh : ∀ p ∈ P, 0 < h p ∧ h p < 1) :
    let D := P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ R)
    let Z := ∑ s ∈ D, ∏ p ∈ s, h p / (1 - h p)
    (∑ p ∈ P, h p * Real.log p) ≤ Real.log R / 2 → 1 / Z ≤ 2 * (∏ p ∈ P, (1 - h p)) := by
  intro D Z hm
  let W := ∏ p ∈ P, (1 - h p)
  let w := fun s : Finset ℕ => ∏ p ∈ P, if p ∈ s then h p else 1-h p
  let L := fun s : Finset ℕ => ∑ p ∈ s, Real.log p
  have hl : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hw (s : Finset ℕ) : 0 < w s := by
    apply prod_pos
    intro p hpp
    split
    · exact (hh p hpp).1
    · exact sub_pos.mpr (hh p hpp).2
  have hW : 0 < W := prod_pos fun p hpp => sub_pos.mpr (hh p hpp).2
  have ht : (∑ s ∈ P.powerset, w s) = 1 := by
    simpa [w,Sd.expect] using Sd.marginal P ∅ (empty_subset _) h
  have hs : (∑ s ∈ D, w s) = Z * W := by
    unfold Z W
    rw [sum_mul]
    refine sum_congr rfl fun s hs => ?_
    have hsp := mem_powerset.mp (mem_filter.mp hs).1
    have hh' : P.filter (fun p => p ∈ s) = s := by
      ext p; simp only [mem_filter]; exact and_iff_right_of_imp fun h => hsp h
    have eq : (∏ p ∈ s, h p / (1-h p)) =
        ∏ p ∈ P, if p ∈ s then h p / (1-h p) else 1 := by rw [← prod_filter,hh']
    rw [eq, ← prod_mul_distrib]
    refine prod_congr rfl fun p hpp => ?_
    by_cases hu : p ∈ s
    · simp only [ite_eq_left hu, div_mul_cancel₀ _ (sub_pos.mpr (hh p hpp).2).ne']
    · simp [hu]
  have hlog : (∑ s ∈ P.powerset, w s * L s) = ∑ p ∈ P, h p * Real.log p := by
    have heq (s : Finset ℕ) (hs : s ∈ P.powerset) :
        L s = ∑ p ∈ P, if p ∈ s then Real.log p else 0 := by
      rw [← sum_filter, show P.filter (fun p => p ∈ s) = s by
        ext p; simp only [mem_filter]; exact and_iff_right_of_imp fun h => mem_powerset.mp hs h]
    calc
      _ = ∑ s ∈ P.powerset, ∑ p ∈ P, w s * (if p ∈ s then Real.log p else 0) := by
        refine sum_congr rfl fun s h => ?_
        rw [heq s h, mul_sum]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun p hpp => ?_
        have hm := Sd.marginal P {p} (singleton_subset_iff.mpr hpp) h
        rw [prod_singleton] at hm
        rw [← hm,Sd.expect,sum_mul]
        refine sum_congr rfl fun s _ => ?_
        by_cases he : p ∈ s <;> simp [w,he]
  have hb : Real.log R ≤ (Z*W)*Real.log R + ∑ p ∈ P, h p * Real.log p := by
    rw [← hlog, ← hs]
    conv_lhs => rw [← one_mul (Real.log R), ← ht]
    unfold D
    rw [sum_filter, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have hsp := mem_powerset.mp hs
    split
    next =>
      have hz : 0 ≤ L s := sum_nonneg fun p hps =>
        Real.log_nonneg (by exact_mod_cast (hp p (hsp hps)).pos)
      exact le_add_of_nonneg_right (mul_nonneg (hw s).le hz)
    next hbad =>
      rw [zero_mul,zero_add]
      apply mul_le_mul_of_nonneg_left _ (hw s).le
      unfold L
      rw [← Real.log_prod (fun p hps => by exact_mod_cast (hp p (hsp hps)).ne_zero),
        ← Nat.cast_prod]
      exact Real.log_le_log (by positivity) (by exact_mod_cast le_of_not_ge hbad)
  have hzw : 1 ≤ 2 * W * Z := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [hm,hb]
  have hz : 0 < Z := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hzw) (by positivity)
  exact (div_le_iff₀ hz).mpr hzw
end Tr

namespace Tr
open Finset

theorem single (N a v p : ℕ) (hp : Nat.Prime p) (hv : ¬ p ∣ v) :
    (((Finset.range p).filter (fun i => p ∣ (a+v*i) ∨ (a+v*i) % p = N % p)).card:ℝ) =
      if p ∣ N then 1 else 2 := by
  let F := fun i => (a+v*i) % p
  have hf : Set.InjOn F (range p) := by
    intro i hi j hj he
    have h : Nat.ModEq p (v*i) (v*j) := Nat.ModEq.add_left_cancel' a he
    exact (h.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hv)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have hs : (range p).image F = range p := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hf).ge
    exact image_subset_iff.mpr fun i _ => mem_range.mpr (Nat.mod_lt _ hp.pos)
  let S := (range p).filter (fun i => p ∣ (a+v*i) ∨ (a+v*i) % p = N % p)
  have him : S.image F = {0,N % p} := by
    ext x
    have hx (i : ℕ) : i ∈ S ↔ i ∈ range p ∧ (F i = 0 ∨ F i = N % p) := by
      simp only [S,mem_filter,F,Nat.dvd_iff_mod_eq_zero]
    simp only [mem_insert,mem_singleton]
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact ((hx i).mp hi).2
    · intro he
      have hr : x ∈ range p := mem_range.mpr (he.elim (fun e => e.symm ▸ hp.pos)
        (fun e => e.symm ▸ Nat.mod_lt N hp.pos))
      rw [← hs] at hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      exact mem_image.mpr ⟨i,(hx i).mpr ⟨hi,he⟩,rfl⟩
  have hf' : Set.InjOn F S := hf.mono (show S ⊆ range p from filter_subset _ _)
  change (S.card : ℝ) = _
  rw [← card_image_of_injOn hf',him]
  by_cases h : p ∣ N
  · simp [h,Nat.mod_eq_zero_of_dvd h]
  · have h0 : 0 ≠ N % p := Ne.symm (mt Nat.dvd_of_mod_eq_zero h)
    simp [h,h0]
end Tr

namespace Tr
open Finset

private lemma blocks (p Q : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ range (p*Q), f n) = ∑ i ∈ range Q, ∑ j ∈ range p, f (i+Q*j) := by
  rw [sum_comm]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Nat.mul_comm p Q, Nat.add_comm]

private lemma shift_ok (S : Finset ℕ) (a v N i j : ℕ) :
    (∀ q ∈ S, q ∣ (a+v*(i+(∏ p ∈ S, p)*j)) ∨ (a+v*(i+(∏ p ∈ S, p)*j)) % q = N % q) ↔
    (∀ q ∈ S, q ∣ (a+v*i) ∨ (a+v*i) % q = N % q) := by
  refine forall_congr' fun q => forall_congr' fun hq => ?_
  have h : q ∣ ∏ p ∈ S, p := dvd_prod_of_mem id hq
  have hm : (a+v*(i+(∏ p ∈ S, p)*j)) % q = (a+v*i) % q := by
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h j) v), Nat.add_zero, Nat.mod_mod]
  simp only [Nat.dvd_iff_mod_eq_zero, hm]

theorem period (N a v : ℕ) (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ v) :
    let ν := fun p : ℕ => if p ∣ N then (1:ℝ) else 2
    let Q := ∏ p ∈ S, p
    let ok := fun i : ℕ => ∀ p ∈ S, p ∣ (a+v*i) ∨ (a+v*i) % p = N % p
    (((Finset.range Q).filter ok).card:ℝ) = ∏ p ∈ S, ν p := by
  dsimp only
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hnot ih =>
    have hps (q : ℕ) (hq : q ∈ S) := hp q (mem_insert_of_mem hq)
    obtain ⟨hpr,hv⟩ := hp p (mem_insert_self _ _)
    have hq : ¬ p ∣ (∏ q ∈ S, q) := by
      intro hd
      obtain ⟨q,hq,h⟩ := (hpr.prime.dvd_finsetProd_iff id).mp hd
      have he := ((Nat.dvd_prime (hps q hq).1).mp h).resolve_left hpr.ne_one
      exact hnot (he.symm ▸ hq)
    have hw : ¬ p ∣ v*(∏ q ∈ S, q) := fun h => (hpr.dvd_mul.mp h).elim hv hq
    rw [prod_insert hnot, prod_insert hnot, ← ih hps, natCast_card_filter,
      natCast_card_filter, blocks, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hs := single N (a+v*i) (v * ∏ p ∈ S, p) p hpr hw
    rw [natCast_card_filter] at hs
    by_cases h : ∀ q ∈ S, q ∣ (a+v*i) ∨ (a+v*i) % q = N % q
    · rw [ite_eq_left h, mul_one, ← hs]
      refine sum_congr rfl fun j _ => ?_
      simp only [forall_mem_insert, shift_ok]
      rw [show a + v * (i + (∏ p ∈ S, p) * j) = a + v*i + (v * ∏ p ∈ S, p) * j by ring]
      exact if_congr (and_iff_left h) rfl rfl
    · rw [ite_eq_right h, mul_zero]
      refine sum_eq_zero fun j _ => ?_
      simp only [forall_mem_insert, shift_ok, h, and_false, ite_false]

end Tr


namespace Tr
open Finset

theorem progressionBlocks (M Q : ℕ) (ok : ℕ → Prop) [DecidablePred ok] (hq : 0 < Q)
    (h : ∀ i, ok (i+Q) ↔ ok i) :
    |(((range M).filter ok).card:ℝ) - M * ((((range Q).filter ok).card:ℝ) / Q)| ≤
      (((range Q).filter ok).card:ℝ) := by
  let A (n : ℕ) := (((range n).filter ok).card:ℝ)
  have eq (n : ℕ) : A n = ∑ i ∈ range n, if ok i then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [A]
  have step (n : ℕ) : A (Q+n) = A Q + A n := by
    rw [eq,eq,eq,sum_range_add]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    simp only [Nat.add_comm Q i,h]
  have full (j : ℕ) : A (j*Q) = j * A Q := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
      rw [Nat.succ_mul,Nat.add_comm,step,ih,Nat.cast_succ,add_mul,one_mul,add_comm]
  have monoA : Monotone A := by
    intro n m hnm
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter ok (range_mono hnm)))
  let k := M / Q
  have l : k*Q ≤ M := Nat.div_mul_le_self _ _
  have u : M ≤ (k+1)*Q := by
    have dd := Nat.mod_add_div M Q
    have rr := Nat.mod_lt M hq
    rw [Nat.mul_comm Q] at dd
    unfold k
    rw [Nat.succ_mul]
    omega
  have lo := monoA l
  have hi := monoA u
  rw [full] at lo
  rw [full,Nat.cast_add,Nat.cast_one] at hi
  have hp : 0 < (Q:ℝ) := by exact_mod_cast hq
  have hn : 0 ≤ A Q := Nat.cast_nonneg _
  have dl : (k:ℝ) ≤ M / (Q:ℝ) := (le_div_iff₀ hp).mpr (by exact_mod_cast l)
  have du : M / (Q:ℝ) ≤ (k:ℝ)+1 := (div_le_iff₀ hp).mpr (by exact_mod_cast u)
  change |A M - M * (A Q / Q)| ≤ A Q
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  exact abs_sub_le_iff.mpr ⟨by linarith [mul_le_mul_of_nonneg_right dl hn],
    by linarith [mul_le_mul_of_nonneg_right du hn]⟩
end Tr

namespace Tr
open Finset
theorem square (P : Finset ℕ) (D : Finset (Finset ℕ)) (a : Finset ℕ → ℝ) (h ν : ℕ → ℝ)
    (M : ℕ) (hit : ℕ → ℕ → Prop) [DecidableRel hit]
    (hD : D ⊆ P.powerset) (ha : a ∅ = 1) (hb : ∀ d ∈ D, |a d| ≤ 1)
    (hd : ∅ ∈ D) (hv : ∀ p ∈ P, 1 ≤ ν p)
    (hc : ∀ s ⊆ P, |(((Finset.range M).filter (fun i => ∀ p ∈ s, hit i p)).card:ℝ) -
      M * (∏ p ∈ s, h p)| ≤ ∏ p ∈ s, ν p) :
    (((Finset.range M).filter (fun i => ∀ p ∈ P, ¬hit i p)).card:ℝ) ≤
      M * (∑ d ∈ D, ∑ e ∈ D, a d * a e * (∏ p ∈ d ∪ e, h p)) +
      (∑ s ∈ D, ∏ p ∈ s, ν p)^2 := by
  classical
  let v := fun (i : ℕ) (s : Finset ℕ) => if ∀ p ∈ s, hit i p then a s else 0
  let N := fun s : Finset ℕ => (((range M).filter (fun i => ∀ p ∈ s, hit i p)).card:ℝ)
  have sub (d) (h : d ∈ D) : d ⊆ P := mem_powerset.mp (hD h)
  have low : (((range M).filter (fun i => ∀ p ∈ P, ¬hit i p)).card:ℝ) ≤
      ∑ i ∈ range M, (∑ d ∈ D, v i d)^2 := by
    have eq (i : ℕ) (hi : ∀ p ∈ P, ¬hit i p) : ∑ d ∈ D, v i d = 1 := by
      rw [sum_eq_single_of_mem ∅ hd]
      · simp [v,ha]
      intro d h hne
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hne
      exact ite_eq_right (fun hf => hi p (sub d h hp) (hf p hp))
    rw [← show (∑ _i ∈ (range M).filter (fun i => ∀ p ∈ P, ¬hit i p), (1:ℝ)) =
        (((range M).filter (fun i => ∀ p ∈ P, ¬hit i p)).card:ℝ) by simp, sum_filter]
    apply sum_le_sum
    intro i _
    split
    · rename_i k
      rw [eq i k,one_pow]
    · exact sq_nonneg _
  have pair (d e : Finset ℕ) :
      (∑ i ∈ range M, v i d * v i e) = N (d ∪ e) * (a d * a e) := by
    unfold N
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    have iff : (∀ p ∈ d ∪ e, hit i p) ↔ (∀ p ∈ d, hit i p) ∧ (∀ p ∈ e, hit i p) := by
      simp only [mem_union, or_imp, forall_and]
    unfold v
    by_cases hu : ∀ p ∈ d ∪ e, hit i p
    · rw [ite_eq_left hu, ite_eq_left (iff.mp hu).1, ite_eq_left (iff.mp hu).2]
    · rw [ite_eq_right hu]
      by_cases ht : ∀ p ∈ d, hit i p
      · rw [ite_eq_right (show ¬ ∀ p ∈ e, hit i p from fun k => hu (iff.mpr ⟨ht,k⟩)), mul_zero]
      · rw [ite_eq_right ht, zero_mul]
  have ex : (∑ i ∈ range M, (∑ d ∈ D, v i d)^2) =
      ∑ d ∈ D, ∑ e ∈ D, N (d ∪ e) * (a d * a e) := by
    simp_rw [sq,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    exact sum_congr rfl fun e _ => pair d e
  apply (low.trans_eq ex).trans
  rw [sq,sum_mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun d h1 => ?_)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum (fun e h2 => ?_)
  have ht := union_subset (sub d h1) (sub e h2)
  have hν : (∏ p ∈ d ∪ e, ν p) ≤ (∏ p ∈ d, ν p) * (∏ p ∈ e, ν p) := by
    rw [← prod_union_inter]
    exact le_mul_of_one_le_right (prod_nonneg fun p hp => zero_le_one.trans (hv p (ht hp)))
      (one_le_prod₀ (fun p hp => hv p (sub d h1 (mem_inter.mp hp).1)))
  have hab : |a d * a e| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb d h1)).trans (hb e h2)
  have bound : (N (d ∪ e) - M * (∏ p ∈ d ∪ e, h p)) * (a d * a e) ≤
      (∏ p ∈ d, ν p) * (∏ p ∈ e, ν p) := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hab).trans ((hc _ ht).trans hν)
  linarith only [bound]
end Tr

open Tr Finset in
set_option maxHeartbeats 3800000 in
theorem Mp.localSieve : (by
  classical
  exact
    ∀ N a v M R : ℕ, 0 < N → Even N → 0 < v → 2 ≤ R →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ ¬ p ∣ v) →
    let ν := fun p : ℕ => if p ∣ N then (1:ℝ) else 2
    let μ := fun p : ℕ => ν p / (p:ℝ)
    let D := P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ R)
    let Z := ∑ s ∈ D, ∏ p ∈ s, μ p / (1 - μ p)
    let T := ((Finset.range M).filter (fun i =>
      ∀ p ∈ P, ¬ p ∣ (a+v*i) ∧ (a+v*i) % p ≠ N % p)).card
    let E := ((R:ℝ)*(1 + Real.log R))^2
    (T:ℝ) ≤ (M:ℝ)/Z + E ∧
    ((∑ p ∈ P, μ p * Real.log p) ≤ Real.log R / 2 →
      (T:ℝ) ≤ 2 * M * (∏ p ∈ P, (1 - μ p)) + E)) := by
  classical
  intro N a v M R _ hn _ hr P hp ν μ D Z T E
  let hit := fun i p : ℕ => p ∣ (a+v*i) ∨ (a+v*i) % p = N % p
  have hh (p : ℕ) (h : p ∈ P) := (hp p h).1
  have nv (p : ℕ) (_ : p ∈ P) : 1 ≤ ν p ∧ ν p ≤ 2 := by
    unfold ν
    split <;> norm_num
  have mu (p : ℕ) (h : p ∈ P) : 0 < μ p ∧ μ p < 1 := by
    have hl : (0:ℝ) < p := by exact_mod_cast (hh p h).pos
    have h2 := (hh p h).two_le
    refine ⟨div_pos (lt_of_lt_of_le zero_lt_one (nv p h).1) hl, (div_lt_one hl).mpr ?_⟩
    unfold ν
    split
    · exact_mod_cast (show 1 < p by omega)
    next hnp =>
      have : p ≠ 2 := fun h' => hnp (h'.symm ▸ even_iff_two_dvd.mp hn)
      exact_mod_cast (show 2 < p by omega)
  have hd : ∅ ∈ D := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp; omega⟩
  have hs : D ⊆ P.powerset := filter_subset _ _
  have down : ∀ d ∈ D, ∀ e : Finset ℕ, e ⊆ d → e ∈ D := by
    intro d h e he
    exact mem_filter.mpr ⟨mem_powerset.mpr (he.trans (mem_powerset.mp (hs h))),
      (Nat.le_of_dvd (prod_pos fun p h₁ => (hh p (mem_powerset.mp (hs h) h₁)).pos)
        (prod_dvd_prod_of_subset _ _ _ he)).trans (mem_filter.mp h).2⟩
  have hc (s : Finset ℕ) (h : s ⊆ P) : |(((range M).filter (fun i => ∀ p ∈ s, hit i p)).card:ℝ) -
      M * (∏ p ∈ s, μ p)| ≤ ∏ p ∈ s, ν p := by
    let Q := ∏ p ∈ s, p
    let ok := fun i : ℕ => ∀ p ∈ s, hit i p
    have hq : 0 < Q := prod_pos (fun p hh' => (hh p (h hh')).pos)
    have per (i : ℕ) : ok (i+Q) ↔ ok i := by
      unfold ok
      refine forall_congr' fun p => forall_congr' fun hps => ?_
      have hv : p ∣ v*Q := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun x => x) hps) _
      have hm : (a+v*(i+Q)) % p = (a+v*i) % p := by
        rw [mul_add,← add_assoc,Nat.add_mod,Nat.mod_eq_zero_of_dvd hv,add_zero,Nat.mod_mod]
      simp only [hit,Nat.dvd_iff_mod_eq_zero,hm]
    have hb := Tr.progressionBlocks M Q ok hq per
    have hv : (((range Q).filter ok).card:ℝ) = ∏ p ∈ s, ν p := Tr.period N a v s (fun p h' => hp p (h h'))
    rw [hv] at hb
    simpa only [μ,prod_div_distrib,Q,Nat.cast_prod,ok] using hb
  let g := fun p : ℕ => μ p / (1-μ p)
  let w := fun d : Finset ℕ => ∏ p ∈ d, g p
  let c := fun d : Finset ℕ =>
    (-1 : ℝ)^d.card / Z * (∏ p ∈ d, (1+g p)) *
      (∑ b ∈ D.filter (fun b => Disjoint b d ∧ b ∪ d ∈ D), w b)
  have opt := Conjectures.Goldbach.FixedEvenDownwardClosedOptimalSelbergSquare P D μ hd hs down mu
  have fo : (∑ d ∈ D, ∑ e ∈ D, c d * c e * (∏ p ∈ d ∪ e, μ p)) = 1/Z := opt.2.2.1
  have sq := Tr.square P D c μ ν M hit hs opt.2.1 opt.2.2.2.1 hd (fun p h => (nv p h).1) hc
  rw [fo] at sq
  have et : ((range M).filter (fun i => ∀ p ∈ P, ¬hit i p)).card = T := by
    simp only [hit,not_or,T,ne_eq]
  rw [et,mul_one_div] at sq
  have hi : (∑ s ∈ D, ∏ p ∈ s, ν p) ≤ (R:ℝ)*(1 + Real.log R) :=
    (Tr.cost P R ν hh (fun p h => ⟨zero_le_one.trans (nv p h).1,(nv p h).2⟩)).trans (Tr.divsum R hr)
  have h0 : 0 ≤ ∑ s ∈ D, ∏ p ∈ s, ν p :=
    sum_nonneg fun s h => prod_nonneg fun p h' => zero_le_one.trans (nv p (mem_powerset.mp (hs h) h')).1
  have result : (T:ℝ) ≤ (M:ℝ)/Z + E := sq.trans (add_le_add le_rfl (pow_le_pow_left₀ h0 hi 2))
  refine ⟨result, fun h => result.trans (add_le_add ?_ le_rfl)⟩
  have hl : 1/Z ≤ 2 * (∏ p ∈ P, (1-μ p)) := Tr.mass P R μ hh hr mu h
  rw [← mul_one_div]
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg M)).trans_eq (by ring)


namespace Mp
open Finset
theorem average (P I : Finset ℕ) (d h : ℕ → ℝ) (ok : ℕ → ℕ → Prop) [DecidableRel ok]
    (A E : ℝ) (hd : ∀ p ∈ P, 0 ≤ d p ∧ d p ≤ 1)
    (hc : ∀ S ⊆ P, ((I.filter (fun i => ∀ p ∈ S, ok i p)).card:ℝ) ≤
        A * (∏ p ∈ S, (1-h p)) + E) :
    (∑ i ∈ I, ∏ p ∈ P, if ok i p then (1:ℝ) else d p) ≤
        A * (∏ p ∈ P, (1-(1-d p)*h p)) + E := by
  let t := fun p => 1 - d p
  let W := fun S : Finset ℕ => ∏ p ∈ P, if p ∈ S then t p else 1 - t p
  have hw (S : Finset ℕ) : 0 ≤ W S := by
    refine prod_nonneg fun p hp => ?_
    by_cases hs : p ∈ S
    · simp only [hs, if_true, t]
      exact sub_nonneg.mpr (hd p hp).2
    · simp only [hs, if_false, t, sub_sub_cancel]
      exact (hd p hp).1
  have aux (f : ℕ → ℝ) :
      (∑ S ∈ P.powerset, W S * ∏ p ∈ S, f p) =
      ∏ p ∈ P, (t p * f p + (1-t p)) := by
    have hx := Sd.factor P t (fun p z => if z then f p else 1)
    simp only [Sd.expect, decide_eq_true_eq, if_true, Bool.false_eq_true, if_false, mul_one] at hx
    rw [← hx]
    refine sum_congr rfl fun S hS => ?_
    rw [← prod_filter]
    have eq : P.filter (fun p => p ∈ S) = S := by
      ext p
      exact mem_filter.trans (and_iff_right_of_imp (fun hp => mem_powerset.mp hS hp))
    rw [eq]
  have hi (i : ℕ) :
      (∏ p ∈ P, if ok i p then (1:ℝ) else d p) =
      ∑ S ∈ P.powerset, W S * (if ∀ p ∈ S, ok i p then (1:ℝ) else 0) := by
    trans ∑ S ∈ P.powerset, W S * ∏ p ∈ S, if ok i p then (1:ℝ) else 0
    · rw [aux (fun p => if ok i p then (1:ℝ) else 0)]
      refine prod_congr rfl fun p hp => ?_
      by_cases hop : ok i p <;> simp [hop, t]
    · refine sum_congr rfl fun S _ => ?_
      by_cases H : ∀ p ∈ S, ok i p
      · rw [if_pos H, prod_eq_one (fun p hp => if_pos (H p hp))]
      · rw [if_neg H]
        obtain ⟨p,hp⟩ := not_forall.mp H
        obtain ⟨hp, hn⟩ := not_imp.mp hp
        rw [prod_eq_zero hp (if_neg hn)]
  have h1 : (∑ S ∈ P.powerset, W S) = 1 := by
    simpa using aux (fun _ => 1)
  have h2 : (∑ S ∈ P.powerset, W S * ∏ p ∈ S, (1-h p)) =
      ∏ p ∈ P, (1-(1-d p)*h p) := by
    rw [aux (fun p => 1-h p)]
    refine prod_congr rfl fun p hp => ?_
    dsimp [t]
    ring
  simp_rw [hi]
  rw [sum_comm]
  calc
    _ ≤ ∑ S ∈ P.powerset, W S * (A * (∏ p ∈ S, (1-h p)) + E) := by
      refine sum_le_sum fun S hS => ?_
      rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact mul_le_mul_of_nonneg_left (hc S (mem_powerset.mp hS)) (hw S)
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, h1, one_mul]
      rw [← h2, mul_sum]
      exact congrArg (· + E) (sum_congr rfl fun S _ => mul_left_comm _ _ _)
end Mp
namespace Mp
open Finset
theorem base (N R a v M : ℕ) (P : Finset ℕ) (d : ℕ → ℝ)
    (hn : 0 < N) (he : Even N) (hr : 2 ≤ R) (hv : 0 < v)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ ¬p ∣ v)
    (hd : ∀ p ∈ P, 0 ≤ d p ∧ d p ≤ 1) :
    let ν := fun p : ℕ => if p ∣ N then (1:ℝ) else 2
    (∑ q ∈ P, ν q / (q:ℝ) * Real.log q) ≤ Real.log R / 2 →
    (∑ i ∈ Finset.range M, ∏ p ∈ P, if ¬p ∣ (a+v*i) ∧ (a+v*i) % p ≠ N % p then (1:ℝ) else d p) ≤
      2 * M * (∏ p ∈ P, (1-(1-d p)*(ν p/(p:ℝ)))) + ((R:ℝ)*(1+Real.log R))^2 := by
  intro ν hl
  refine average P (range M) d (fun p => ν p / (p:ℝ))
    (fun i p : ℕ => ¬p ∣ (a+v*i) ∧ (a+v*i) % p ≠ N % p)
    (2*M) (((R:ℝ)*(1+Real.log R))^2) hd ?_
  intro Q hQ
  have hq : ∀ p ∈ Q, Nat.Prime p ∧ ¬p ∣ v := fun p h => hp p (hQ h)
  have lm : (∑ p ∈ Q, ν p / (p:ℝ)*Real.log p) ≤ Real.log R / 2 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hQ ?_) hl
    intro p ph _
    have nu0 : 0 ≤ ν p := by unfold ν; split <;> norm_num
    exact mul_nonneg (div_nonneg nu0 (Nat.cast_nonneg p))
      (Real.log_nonneg (by exact_mod_cast (hp p ph).1.one_lt.le))
  exact (Mp.localSieve N a v M R hn he hv hr Q hq).2 lm
end Mp


namespace Mp
open Finset
theorem class_sum (N v a : ℕ) (_hv : 1 ≤ v) (_ha : a ∈ Finset.range v)
    (bad : ℕ → Prop) [DecidablePred bad] (F G : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ n, 0 ≤ G n)
    (hf : ∀ n ∈ Finset.Ico 1 N, bad n → F n ≤ c * G n) :
    (∑ n ∈ (Finset.Ico 1 N).filter (fun n => n % v = a ∧ bad n), F n) ≤
      c * ∑ i ∈ Finset.range (N/v+1), G (a+v*i) := by
  rw [mul_sum]
  let S := (Finset.Ico 1 N).filter (fun n => n % v = a ∧ bad n)
  have h (n : ℕ) (hn : n ∈ S) : a + v * (n/v) = n := by
    rw [← (mem_filter.mp hn).2.1, Nat.mod_add_div]
  refine sum_le_sum_of_injOn (fun n => n/v) ?_ ?_ ?_ (fun i _ _ => mul_nonneg hc (hg _))
  · intro n hn k hk eq
    exact (h n hn).symm.trans ((congrArg (fun i => a + v*i) eq).trans (h k hk))
  · intro i hi
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Ico.mp (mem_filter.mp hn).1).2.le))
  · intro i hi
    rw [h i hi]
    exact hf i (mem_filter.mp hi).1 (mem_filter.mp hi).2.2
end Mp


namespace Mp
open Finset

theorem weight (N n : ℕ) (w : ℕ → ℝ)
    (hw : ∀ q : ℕ, Nat.Prime q → 0 ≤ w q ∧ w q ≤ 1)
    (hn : n ∈ Finset.Ico 1 N) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    let H := fun m : ℕ => ∏ q ∈ m.primeFactors, w q
    let d := fun q : ℕ => if q ∣ N then (w q)^2 else w q
    H n * H (N-n) ≤ ∏ p ∈ P, if ¬ p ∣ n ∧ n % p ≠ N % p then (1:ℝ) else d p := by
  intro H d
  let V := fun m : ℕ => ∏ p ∈ P, if p ∣ m then w p else 1
  have hnon : ∀ m : ℕ, 0 ≤ H m := fun m =>
    prod_nonneg (fun q hq => (hw q (Nat.prime_of_mem_primeFactors hq)).1)
  have hsub : ∀ m : ℕ, m ≠ 0 → H m ≤ V m := by
    intro m hm
    unfold H V
    rw [← prod_filter]
    refine prod_le_prod_of_subset_of_le_one₀ ?_ ?_ ?_
    · intro p h
      obtain ⟨hp',hd⟩ := mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨hp p hp',hd,hm⟩
    · exact fun q hq => (hw q (Nat.prime_of_mem_primeFactors hq)).1
    · exact fun q hq _ => (hw q (Nat.prime_of_mem_primeFactors hq)).2
  obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
  have h1 := hsub n (by omega)
  have h2 := hsub (N-n) (by omega)
  refine (mul_le_mul h1 h2 (hnon _) ((hnon _).trans h1)).trans (le_of_eq ?_)
  unfold V
  rw [← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro p _
  have he : p ∣ N-n ↔ n % p = N % p := (Nat.modEq_iff_dvd' hn2.le).symm
  by_cases hd : p ∣ n
  · have he' : n % p = N % p ↔ p ∣ N := by
      rw [Nat.mod_eq_zero_of_dvd hd, eq_comm, Nat.dvd_iff_mod_eq_zero]
    by_cases hN : p ∣ N <;> simp [d, hd, he, he', hN, pow_two]
  · by_cases h : n % p = N % p
    · have hN : ¬ p ∣ N := fun hh => hd (Nat.dvd_of_mod_eq_zero
        (h.trans (Nat.mod_eq_zero_of_dvd hh)))
      simp [d, hd, he, h, hN]
    · simp [hd, he, h]

end Mp


namespace Mp
open Finset

theorem bad (N n p e : ℕ) (w : ℕ → ℝ)
    (hw : ∀ q : ℕ, Nat.Prime q → 0 ≤ w q ∧ w q ≤ 1)
    (hn : n ∈ Finset.Ico 1 N) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (pr : p.Prime) (he : e=1 ∨ e=2) (hb : p^e ∣ n*(N-n)) :
    let H := fun m : ℕ => ∏ q ∈ m.primeFactors, w q
    let d := fun q : ℕ => if q ∣ N then (w q)^2 else w q
    H n * H (N-n) ≤ d p * ∏ q ∈ P.erase p, if ¬ q ∣ n ∧ n % q ≠ N % q then (1:ℝ) else d q := by
  intro H d
  have hp' : ∀ q ∈ insert p (P.erase p), Nat.Prime q := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact pr
    · exact hp q (mem_erase.mp hq).2
  have hd : p ∣ n*(N-n) := (dvd_pow_self p (show e ≠ 0 by omega)).trans hb
  have h : ¬ (¬ p ∣ n ∧ n % p ≠ N % p) := by
    intro h
    exact h.2 ((Nat.modEq_iff_dvd' (mem_Ico.mp hn).2.le).mpr
      ((pr.dvd_mul.mp hd).resolve_left h.1))
  have hs := weight N n w hw hn _ hp'
  dsimp only at hs
  rw [prod_insert (notMem_erase _ _), ite_eq_right h] at hs
  exact hs

end Mp


namespace Mp
open Finset
theorem split_sum (N p e : ℕ) (hp : Nat.Prime p) (he : e = 1 ∨ e = 2)
    (F : ℕ → ℝ) (hF : ∀ n ∈ Finset.Ico 1 N, 0 ≤ F n) (B : ℝ) :
    let I := Finset.Ico 1 N
    let v := if p ∣ N then p else p^e
    (∀ a ∈ Finset.range v, (∑ n ∈ I.filter (fun n => n % v = a ∧ p^e ∣ n * (N-n)), F n) ≤ B) →
    (∑ n ∈ I.filter (fun n => p^e ∣ n * (N-n)), F n) ≤ (if p ∣ N then (1:ℝ) else 2) * B := by
  intro I v h
  have hpv : 0 < v := by unfold v; split; exact hp.pos; exact pow_pos hp.pos _
  have hpw : p ∣ p^e := dvd_pow_self _ (by omega)
  have hzero := h 0 (mem_range.mpr hpv)
  by_cases hN : p ∣ N
  · rw [ite_eq_left hN, one_mul]
    apply le_trans _ hzero
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => hF n (mem_filter.mp hn).1)
    intro n hn
    obtain ⟨hn,hnp⟩ := mem_filter.mp hn
    have hle := (mem_Ico.mp hn).2.le
    refine mem_filter.mpr ⟨hn, ?_, hnp⟩
    rw [show v = p from ite_eq_left hN, ← Nat.dvd_iff_mod_eq_zero]
    rcases hp.dvd_mul.mp (hpw.trans hnp) with hh | hh
    · exact hh
    · exact Nat.dvd_iff_mod_eq_zero.mpr
        (Eq.trans (show n % p = N % p from (Nat.modEq_iff_dvd' hle).mpr hh)
          (Nat.dvd_iff_mod_eq_zero.mp hN))
  · rw [ite_eq_right hN, two_mul, ← sum_filter_add_sum_filter_not _ (fun n => n % v = 0)]
    refine add_le_add (le_trans ?_ hzero) (le_trans ?_ (h (N % v) (mem_range.mpr (Nat.mod_lt _ hpv))))
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => hF n (mem_filter.mp hn).1)
      intro n hn
      obtain ⟨hn,hn0⟩ := mem_filter.mp hn
      obtain ⟨hn,hnp⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hn,hn0,hnp⟩
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ => hF n (mem_filter.mp hn).1)
      intro n hn
      obtain ⟨hn,hn0⟩ := mem_filter.mp hn
      obtain ⟨hn,hnp⟩ := mem_filter.mp hn
      have hle := (mem_Ico.mp hn).2.le
      refine mem_filter.mpr ⟨hn, ?_, hnp⟩
      rw [show v = p^e from ite_eq_right hN] at hn0 ⊢
      by_cases hpn : p ∣ n
      · have hsub : ¬ p ∣ N-n := by
          intro hs
          exact hN ((Nat.sub_add_cancel hle) ▸ (dvd_add hs hpn) : p ∣ N)
        exact (hn0 (Nat.dvd_iff_mod_eq_zero.mp
          (((hp.coprime_iff_not_dvd.mpr hsub).pow_left e).dvd_of_dvd_mul_right hnp))).elim
      · exact (Nat.modEq_iff_dvd' hle).mpr
          (((hp.coprime_iff_not_dvd.mpr hpn).pow_left e).dvd_of_dvd_mul_left hnp)
end Mp


namespace Mp
open Finset

theorem bound (N : ℕ) (P : Finset ℕ) (d : ℕ → ℝ) (_hn : Even N)
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : ∀ p ∈ P, 0 ≤ d p ∧ d p ≤ 1) :
    let ν := fun p : ℕ => if p ∣ N then (1:ℝ) else 2
    0 ≤ (∏ p ∈ P, (1-(1-d p)*(ν p/(p:ℝ)))) ∧
    (∏ p ∈ P, (1-(1-d p)*(ν p/(p:ℝ)))) ≤ 1 := by
  intro ν
  have hh (p : ℕ) (h : p ∈ P) :
      0 ≤ 1-(1-d p)*(ν p/(p:ℝ)) ∧ 1-(1-d p)*(ν p/(p:ℝ)) ≤ 1 := by
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
    have hv : 0 ≤ ν p ∧ ν p ≤ 2 := by unfold ν; split <;> constructor <;> linarith
    have h0 := div_nonneg hv.1 (Nat.cast_nonneg p)
    have h1 : ν p/(p:ℝ) ≤ 1 :=
      (div_le_one (by linarith : 0 < (p:ℝ))).mpr (hv.2.trans h2)
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left h0 (sub_le_self _ (hd p h).1)).trans h1),
      sub_le_self _ (mul_nonneg (sub_nonneg.mpr (hd p h).2) h0)⟩
  refine ⟨prod_nonneg fun p h => (hh p h).1, ?_⟩
  exact (prod_le_prod₀ (fun p h => (hh p h).1) (fun p h => (hh p h).2)).trans_eq
    (prod_const_one)

theorem ratio (N v : ℕ) (hv : 0 < v) (B E : ℝ) (hb : B ≤ 1) (hb0 : 0 ≤ B) :
    2 * ((N/v+1:ℕ):ℝ) * B + E ≤ 2 * (N:ℝ) / v * B + E + 2 := by
  have hh : ((N/v:ℕ):ℝ) ≤ (N:ℝ)/v := (le_div_iff₀ (by exact_mod_cast hv : 0 < (v:ℝ))).mpr
    (by exact_mod_cast Nat.div_mul_le_self N v)
  rw [Nat.cast_add,Nat.cast_one,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right hh hb0,hb]
end Mp

open Mp Finset in
set_option maxHeartbeats 3800000 in
theorem Conjectures.Goldbach.RoughMarkedPrimePowerWeightedSieve : (by
  classical
  exact
    ∀ (N R : ℕ) (P : Finset ℕ) (w : ℕ → ℝ),
    0 < N → Even N → 2 ≤ R → (∀ q ∈ P, Nat.Prime q) →
    (∀ q : ℕ, Nat.Prime q → 0 ≤ w q ∧ w q ≤ 1) →
    let ν := fun q : ℕ => if q ∣ N then (1:ℝ) else 2
    let d := fun q : ℕ => if q ∣ N then (w q)^2 else w q
    let B := fun Q : Finset ℕ => ∏ q ∈ Q, (1 - (1 - d q) * (ν q / (q:ℝ)))
    let E := ((R:ℝ) * (1 + Real.log R))^2
    let H := fun m : ℕ => ∏ q ∈ m.primeFactors, w q
    let I := Finset.Ico 1 N
    (∑ q ∈ P, ν q / (q:ℝ) * Real.log q) ≤ Real.log R / 2 →
    (∑ n ∈ I, H n * H (N-n)) ≤ 2 * (N:ℝ) * B P + E ∧
    ∀ p e : ℕ, Nat.Prime p → (e = 1 ∨ e = 2) →
      let v := if p ∣ N then p else p^e
      (∑ n ∈ I.filter (fun n => p^e ∣ n * (N-n)), H n * H (N-n)) ≤
        ν p * d p * (2 * (N:ℝ) / (v:ℝ) * B (P.erase p) + E + 2)) := by
  classical
  intro N R P w hn he hr hp hw ν d B E H I h
  have hd (p : ℕ) (pr : p.Prime) : 0 ≤ d p ∧ d p ≤ 1 := by
    obtain ⟨a,b⟩ := hw p pr
    unfold d
    split
    · exact ⟨sq_nonneg _,pow_le_one₀ a b⟩
    · exact ⟨a,b⟩
  let G := fun (Q : Finset ℕ) (n : ℕ) => ∏ p ∈ Q, if ¬p ∣ n ∧ n % p ≠ N % p then (1:ℝ) else d p
  have ng (Q : Finset ℕ) (hq : Q ⊆ P) (n : ℕ) : 0 ≤ G Q n := by
    refine prod_nonneg fun p h' => ?_
    split
    · exact zero_le_one
    · exact (hd p (hp p (hq h'))).1
  have nh (n : ℕ) : 0 ≤ H n := prod_nonneg fun p pp => (hw p (Nat.prime_of_mem_primeFactors pp)).1
  constructor
  · have h' := Mp.base N R 0 1 N P d hn he hr (by decide)
      (fun p hpp => ⟨hp p hpp,(hp p hpp).not_dvd_one⟩) (fun p hpp => hd p (hp p hpp)) h
    refine le_trans (sum_le_sum (fun n hi => Mp.weight N n w hw hi P hp)) ?_
    refine le_trans (b := ∑ n ∈ range N, G P n) ?_ ?_
    · exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
        (fun n _ _ => ng P (Subset.refl _) n)
    · simpa only [zero_add,one_mul] using h'
  intro p e pr ee v
  let Q := P.erase p
  have sub : Q ⊆ P := erase_subset _ _
  have hv : 0 < v := by unfold v; split; exact pr.pos; exact pow_pos pr.pos _
  have pp (q : ℕ) (hq : q ∈ Q) : Nat.Prime q := hp q (sub hq)
  have nv (q : ℕ) (hq : q ∈ Q) : ¬ q ∣ v := by
    have hh := pp q hq
    have ne := (mem_erase.mp hq).1
    have no : ¬ q ∣ p := fun h' => ne ((Nat.prime_dvd_prime_iff_eq hh pr).mp h')
    unfold v
    split
    · exact no
    · exact fun h' => no (hh.dvd_of_dvd_pow h')
  have hl : (∑ q ∈ Q, ν q / (q:ℝ) * Real.log q) ≤ Real.log R / 2 := by
    refine (sum_le_sum_of_subset_of_nonneg sub ?_).trans h
    intro i hi _
    have hi' := (hp i hi).one_le
    exact mul_nonneg (div_nonneg (by unfold ν; split <;> norm_num) (Nat.cast_nonneg _))
      (Real.log_nonneg (by exact_mod_cast hi'))
  have bb : 0 ≤ B Q ∧ B Q ≤ 1 := Mp.bound N Q d he pp (fun q hq => hd q (pp q hq))
  rw [mul_assoc (ν p)]
  refine Mp.split_sum N p e pr ee (fun n => H n * H (N-n)) (fun n _ => mul_nonneg (nh _) (nh _)) _ ?_
  intro a ha
  refine (Mp.class_sum N v a hv ha (fun n => p^e ∣ n*(N-n)) (fun n => H n * H (N-n))
    (G Q) (d p) (hd p pr).1 (ng Q sub) (fun n hi hb => Mp.bad N n p e w hw hi P hp pr ee hb)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (hd p pr).1
  exact (Mp.base N R a v (N/v+1) Q d hn he hr hv (fun q hq => ⟨pp q hq,nv q hq⟩)
    (fun q hq => hd q (pp q hq)) hl).trans (Mp.ratio N v hv (B Q) E bb.2 bb.1)
