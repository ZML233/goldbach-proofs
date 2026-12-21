import Conjectures.Bsd.LfunctionRational.Part03
import Conjectures.Bsd.LfunctionRational.Part08
import Conjectures.Bsd.LfunctionRational.Part09
import Conjectures.Bsd.LfunctionRational.Part11
import Conjectures.Bsd.LfunctionRational.Part12
import Conjectures.Bsd.LfunctionRational.Part13
import Conjectures.Bsd.LfunctionRational.Part14
import Conjectures.Bsd.LfunctionRational.Part15
import Conjectures.Bsd.LfunctionRational.Part19
import Conjectures.Bsd.LfunctionRational.Part20
import Conjectures.Bsd.LfunctionRational.Part56
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Algebra.Module.Cardinality

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Switch -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi



namespace Flow
open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology


open ModularGroup

structure Switch (n l : ℕ) where
  j : ℕ → ℕ
  mat : ℕ → SL(2,ℤ)
  j_zero : j 0 = 0
  zero : mat 0 = S
  entries : ∀ i < l, i ≠ 0 →
    mat i 0 0 = j i ∧ mat i 1 0 = l ∧ mat i 1 1 = -(n:ℤ)*i
  perm : Set.BijOn j (Finset.range l) (Finset.range l)

variable {n l : ℕ}

open Matrix in
lemma switch_exists (hn : 0 < n) (hl : l.Prime) (h : n < l) :
    Nonempty (Switch n l) := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  have nz (i : ℕ) (hi : 0 < i) (hi' : i < l) : (i : ZMod l) ≠ 0 :=
    fun e => hi'.not_ge (Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff _ l i).mp e))
  have nn := nz n hn h
  let j (i : ℕ) := (-((n : ZMod l) * i)⁻¹).val
  have j0 : j 0 = 0 := by simp [j]
  have lt i : j i < l := ZMod.val_lt _
  have inv (i) (hi : i < l) : j (j i) = i := by
    unfold j
    rw [ZMod.natCast_zmod_val,mul_neg,inv_neg,neg_neg,
      mul_inv,inv_inv, ← mul_assoc,inv_mul_cancel₀ nn,one_mul,
      ZMod.val_natCast_of_lt hi]
  have ex (i : ℕ) : ∃ g : SL(2,ℤ), (i = 0 → g = S) ∧ (i < l → i ≠ 0 →
      g 0 0 = j i ∧ g 1 0 = l ∧ g 1 1 = -(n:ℤ)*i) := by
    by_cases b : i < l ∧ i ≠ 0
    · have dvd : (l:ℤ) ∣ (j i:ℤ) * (-(n:ℤ)*i) - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
        unfold j
        push_cast
        rw [neg_mul,ZMod.natCast_zmod_val,neg_mul_neg,inv_mul_cancel₀ (mul_ne_zero nn (nz i (by omega) b.1)),sub_self]
      obtain ⟨k,e⟩ := dvd
      refine ⟨⟨!![j i,k;l,-(n:ℤ)*i],?_⟩,fun z => (b.2 z).elim,fun _ _ => by simp⟩
      simp only [det_fin_two_of]
      linear_combination e
    · exact ⟨S,fun _ => rfl,fun a c => (b ⟨a,c⟩).elim⟩
  choose g z e using ex
  refine ⟨j,g,j0,z 0 rfl,e,?_⟩
  exact ⟨fun i _ => Finset.mem_range.mpr (lt i),
    fun i hi k hk p => (inv i (Finset.mem_range.mp hi)).symm.trans
      ((congrArg j p).trans (inv k (Finset.mem_range.mp hk))),
    fun i hi => ⟨j i,Finset.mem_range.mpr (lt i),inv i (Finset.mem_range.mp hi)⟩⟩

def stretch (m : ℕ) (hm : m ≠ 0) := (Aff.dil m hm).move
def shift (m : ℕ) (hm : m ≠ 0) (a : ℕ) := (Aff.twist m hm a).move

lemma stretch_coe (m : ℕ) (hm : m ≠ 0) (z : ℍ) : (stretch m hm z : ℂ) = m*z := by
  simp [stretch,Aff.coe_move,Aff.dil]

lemma shift_coe (m : ℕ) (hm : m ≠ 0) (a : ℕ) (z : ℍ) :
    (shift m hm a z : ℂ) = z + a/m := by simp [shift,Aff.coe_move,Aff.twist]

lemma shift_zero (m : ℕ) (hm : m ≠ 0) (z : ℍ) : shift m hm 0 z = z :=
  UpperHalfPlane.ext (by simp [shift_coe])

namespace Switch
variable (s : Switch n l) (hl : l ≠ 0)

lemma interchange (f : Fn) (z : ℍ) (i : ℕ) (hi : i < l) (hn : i ≠ 0) :
    act f (s.mat i) (shift l hl (n*i) z) =
      f (shift l hl (s.j i) (S • stretch (l^2) (pow_ne_zero _ hl) z)) / ((l:ℂ)*z)^2 := by
  obtain ⟨a,c,d⟩ := s.entries i hi hn
  have nl : (l:ℂ) ≠ 0 := by exact_mod_cast hl
  have de : denom (s.mat i) (shift l hl (n*i) z) = (l:ℂ)*z := by
    rw [sl_denom,c,d,shift_coe]
    push_cast
    field_simp
    ring
  have arg : s.mat i • shift l hl (n*i) z =
      shift l hl (s.j i) (S • stretch (l^2) (pow_ne_zero _ hl) z) := by
    apply UpperHalfPlane.ext
    rw [sl_action,de,a,shift_coe,shift_coe,S_arg,stretch_coe]
    have det := (s.mat i).property
    rw [Matrix.det_fin_two,a,c,d] at det
    have p := congrArg (Int.cast (R := ℂ)) det
    push_cast at *
    have nz := z.ne_zero
    field_simp
    linear_combination -p
  rw [act_apply,arg,de]

lemma switch_sum (f : Fn) (z : ℍ) :
    (∑ i ∈ Finset.range l, act f (s.mat i) (shift l hl (n*i) z)) -
      (∑ j ∈ Finset.range l,
        f (shift l hl j (S • stretch (l^2) (pow_ne_zero _ hl) z))) / ((l:ℂ)*z)^2 =
    act f S z - (l:ℂ)^2 * act f S (stretch (l^2) (pow_ne_zero _ hl) z) := by
  have perm (g : ℕ → ℂ) : ∑ i ∈ Finset.range l, g (s.j i) = ∑ i ∈ Finset.range l, g i :=
    Finset.sum_nbij _ (fun _ h => s.perm.1 h) s.perm.2.1 s.perm.2.2 (fun _ _ => rfl)
  rw [Finset.sum_div, ← perm (fun j => f (shift l hl j _) / _), ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hl))]
  · rw [s.zero,s.j_zero,mul_zero,shift_zero,shift_zero,
      act_S f (stretch _ _ z),stretch_coe,Nat.cast_pow]
    congr 1
    have nz := z.ne_zero
    field_simp
  · intro i hi hn
    rw [s.interchange hl f z i (Finset.mem_range.mp hi) hn,sub_self]

variable {B : ℕ} {a : ℕ → ℤ} {f : Fn}

lemma sum_eq (h : RoughHecke B a) (hf : Shows 1 (intSeries a) f)
    (p : l.Prime) (hb : B < l) :
    (∑ i ∈ Finset.range l, act f (s.mat i) ∘ shift l hl (n*i)) =
      a l • (l • (act f S ∘ stretch l hl)) -
        l^2 • (act f S ∘ stretch (l^2) (pow_ne_zero _ hl)) := by
  funext z
  simp only [Finset.sum_apply,Function.comp_apply,Pi.sub_apply,Pi.smul_apply]
  rw [sub_eq_iff_eq_add.mp (s.switch_sum hl f z)]
  let w := S • stretch (l^2) (pow_ne_zero _ hl) z
  have nl : (l:ℂ) ≠ 0 := by exact_mod_cast hl
  have nz := z.ne_zero
  have one : stretch l hl w = S • stretch l hl z := by
    apply UpperHalfPlane.ext
    unfold w; rw [stretch_coe,S_arg,S_arg,stretch_coe,stretch_coe,Nat.cast_pow]
    field_simp
  have two : stretch (l^2) (pow_ne_zero _ hl) w = S • z := by
    apply UpperHalfPlane.ext
    unfold w; rw [stretch_coe,S_arg,S_arg,stretch_coe,Nat.cast_pow]
    field_simp
  have e := congrFun (h.trace_fn hf p hb) w
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply,Function.comp_apply] at e
  simp only [zsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow] at e ⊢
  change _ * (_ * f (stretch l hl w)) = _ * f (stretch (l^2) (pow_ne_zero _ hl) w) +
    ∑ j ∈ Finset.range l, f (shift l hl j w) at e
  rw [one,two] at e
  rw [show ∑ j ∈ Finset.range l, f (shift l hl j w) = _ from (sub_eq_of_eq_add' e).symm,
    act_S f z, act_S f (stretch l hl z),stretch_coe]
  field_simp
  ring


lemma vanished (h : RoughHecke B a) (hf : Shows 1 (intSeries a) f) (F : Family f n)
    (p : l.Prime) (hb : B < l) (m : ℕ) (hm : ¬l ∣ m) :
    (∑ i ∈ Finset.range l,
      (root l ^ m)^i * coeff m (qExpansion n (act f (s.mat i)))) = 0 := by
  let series (γ : SL(2,ℤ)) := qExpansion n (act f γ)
  have showγ γ : Shows n (series γ) (act f γ) := F.shows _ (act_mem ..)
  have dil (r) (hr : r ≠ 0) : Shows n (expand r hr (series S)) (act f S ∘ stretch r hr) := by
    simpa [rescale_one] using (showγ S).substitute n (stretch r hr) 1 r hr (fun z => by
      rw [one_mul,stretch_coe]
      unfold Function.Periodic.qParam
      rw [← exp_nat_mul]; congr 1; ring)
  have tr i : Shows n (rescale (root l ^ i) (series (s.mat i)))
      (act f (s.mat i) ∘ shift l p.ne_zero (n*i)) := by
    have nz : (n:ℂ) ≠ 0 := by exact_mod_cast F.pos.ne'
    simpa using (showγ (s.mat i)).substitute n (shift l p.ne_zero (n*i)) (root l^i)
      1 one_ne_zero (fun z => by
        rw [pow_one,shift_coe]
        unfold Function.Periodic.qParam root
        rw [← exp_nat_mul,← exp_add]
        congr 1
        push_cast
        have : (l:ℂ) ≠ 0 := by exact_mod_cast p.ne_zero
        field_simp
        ring)
  have sum := Shows.sum (Finset.range l) _ _ (fun i _ => tr i)
  rw [s.sum_eq p.ne_zero h hf p hb] at sum
  have e := congrArg (coeff m) (sum.series_unique
    ((((dil l p.ne_zero).nsmul l).zsmul (a l)).sub
      ((dil (l^2) (pow_ne_zero _ p.ne_zero)).nsmul (l^2))) (Nat.cast_pos.mpr F.pos))
  rw [map_sub,map_zsmul,map_nsmul,map_nsmul,coeff_expand,coeff_expand,
    ite_eq_right hm,ite_eq_right (fun d => hm ((dvd_pow_self _ (by decide)).trans d)),
    smul_zero,smul_zero,smul_zero,sub_self,map_sum] at e
  exact (Finset.sum_congr rfl (fun i _ => by rw [coeff_rescale,pow_right_comm])).trans e

end Switch
end Flow
end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Quasi.Proof -/
section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.XL.Quasi



namespace Flow
open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology


open ModularGroup

open Filter

variable {f : Fn} {a : ℕ → ℤ} {n B : ℕ}

lemma eventually_coeff (h : RoughHecke B a) (hf : Shows 1 (intSeries a) f) (F : Family f n)
    (m : ℕ) (hm : m ≠ 0) :
    ∀ᶠ l in atTop, l.Prime → ∀ s : Switch n l, ∀ i < l,
      coeff m (qExpansion n (act f (s.mat i))) = coeff m (qExpansion n (act f S)) := by
  have := F.fin.fintype
  obtain ⟨N,k⟩ := Alphabet.rigid (fun g : orbit f => coeff m (qExpansion n g))
  filter_upwards [eventually_gt_atTop N, eventually_gt_atTop m, eventually_gt_atTop B]
    with l ln lm lb p s i hi
  have nd : ¬l ∣ m := fun d => lm.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) d)
  rw [← s.zero]
  exact k l p ln _ ((primitive_root p.ne_zero).pow_of_coprime m
    (p.coprime_iff_not_dvd.mpr nd).symm)
    (fun r => ⟨_,act_mem _ (s.mat r)⟩) (s.vanished h hf F p lb m nd) i hi

lemma eventually_same (h : RoughHecke B a) (hf : Shows 1 (intSeries a) f) (F : Family f n) :
    ∀ᶠ l in atTop, l.Prime → ∀ s : Switch n l, ∀ i < l, act f (s.mat i) = act f S := by
  have := F.fin.fintype
  have e (g : orbit f) : ∀ᶠ l in atTop, l.Prime → ∀ s : Switch n l, ∀ i < l,
      act f (s.mat i) = g.val → g.val = act f S := by
    by_cases eq : g.val = act f S
    · exact Eventually.of_forall fun _ _ _ _ _ _ => eq
    have fail := mt (F.separate g.property (act_mem f S)) eq
    push Not at fail
    obtain ⟨m,hm,k⟩ := fail
    filter_upwards [eventually_coeff h hf F m hm] with l c p s i hi same
    exact (k (by rw [← same]; exact c p s i hi)).elim
  filter_upwards [eventually_all.mpr e] with l E p s i hi
  exact E ⟨_,act_mem f (s.mat i)⟩ p s i hi rfl

lemma upper_turn {r : PowerSeries ℂ} (hf : Shows 1 r f) (k : ℤ) :
    act f (T^k) = f := by
  funext z
  rw [act_T]
  refine (hf _).unique ((hf z).congr_fun (fun i => ?_))
  unfold Function.Periodic.qParam
  rw [coe_vadd, ofReal_one, div_one, div_one, ofReal_intCast, mul_add, mul_comm _ (k:ℂ),
    exp_add,exp_int_mul_two_pi_mul_I, one_mul]

lemma top_turn {r : PowerSeries ℂ} (hf : Shows 1 r f) (γ : SL(2,ℤ))
    (c : γ 1 0 = 0) (d : γ 1 1 = 1) : act f γ = f := by
  have e := γ.property
  rw [Matrix.det_fin_two,c,d,mul_one,mul_zero,sub_zero] at e
  have eq : γ = T ^ (γ 0 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coe_T_zpow,c,d,e]
  exact (congrArg (act f) eq).trans (upper_turn hf _)

lemma same_lower {r : PowerSeries ℂ} (hf : Shows 1 r f) (γ x : SL(2,ℤ))
    (c : γ 1 0 = x 1 0) (d : γ 1 1 = x 1 1) : act f γ = act f x := by
  have e j : (γ*x⁻¹) 1 j = (1 : SL(2,ℤ)) 1 j := by
    rw [← mul_inv_cancel x]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, c,d]
  have h := top_turn hf (γ*x⁻¹) ((e 0).trans (by simp)) ((e 1).trans (by simp))
  rw [← inv_mul_cancel_right γ x, act_mul, h]

lemma lower_positive (h : RoughHecke B a) (hf : Shows 1 (intSeries a) f)
    (F : Family f n) (γ : SL(2,ℤ)) (cd : (n:ℤ) ∣ γ 1 0) (cp : 0 < γ 1 0) :
    act f γ = f := by
  obtain ⟨k,hk⟩ := cd
  have kp : 0 < k := pos_of_mul_pos_right (hk ▸ cp) (Int.natCast_nonneg n)
  obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le kp.le
  obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le cp.le
  have gcd : IsCoprime (γ 1 1) (q:ℤ) := by
    rw [← hq]
    refine ⟨γ 0 0,-(γ 0 1),?_⟩
    rw [neg_mul,← sub_eq_add_neg]
    exact (Matrix.det_fin_two _).symm.trans γ.property
  obtain ⟨t,ht⟩ := eventually_atTop.mp (eventually_same h hf F)
  obtain ⟨l,b,p,e⟩ := Nat.forall_exists_prime_gt_and_zmodEq (t+n+i) (by omega) gcd
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp e.symm
  rw [← hq,sub_eq_iff_eq_add] at hj
  obtain ⟨s⟩ := switch_exists F.pos p (by omega)
  obtain ⟨-,c,d⟩ := s.entries i (by omega) (by omega)
  apply act_inj (T^j)
  rw [upper_turn hf, ← act_mul]
  apply act_inj S
  rw [← act_mul]
  refine (same_lower hf _ (s.mat i) ?_ ?_).trans (ht l (by omega) p s i (by omega))
  · rw [c,hj]
    simp [Matrix.mul_apply,Fin.sum_univ_two,S,coe_T_zpow]
  · rw [d]
    simp [Matrix.mul_apply,Fin.sum_univ_two,S,coe_T_zpow,hk]

lemma act_neg (f : Fn) (γ : SL(2,ℤ)) : act f (-γ) = act f γ := by
  funext z
  rw [act_apply,act_apply,SL_neg_smul,sl_denom,sl_denom]
  simp [-neg_add_rev, ← neg_add,neg_mul]

lemma invariant (h : RoughHecke B a) (hf : Shows 1 (intSeries a) f)
    (F : Family f n) (γ : SL(2,ℤ)) (cd : (n:ℤ) ∣ γ 1 0) :
    act f γ = f := by
  rcases lt_trichotomy 0 (γ 1 0) with pos | z | neg
  · exact lower_positive h hf F γ cd pos
  · have e := γ.property
    rw [Matrix.det_fin_two, ← z,mul_zero,sub_zero] at e
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp e with d | d
    · exact top_turn hf γ z.symm d.2
    rw [← act_neg]
    exact top_turn hf _ (by simp [← z]) (by simp [d.2])
  · rw [← act_neg]
    exact lower_positive h hf F (-γ) (by simpa using cd) (by simpa using neg)

end Flow

open Flow

theorem criterion : Criterion := by
  constructor
  intro _ _ _ _ hv hp h ha
  obtain ⟨f,hf,m,o⟩ := finite_orbit hv hp h ha
  obtain ⟨n,F⟩ := family o m (hf.holomorphic one_pos)
  exact ⟨n,F.pos,m.hol_of_slash hf F.pos (fun γ hg => invariant h hf F γ
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (CongruenceSubgroup.Gamma_mem.mp hg).2.2.1))⟩

end OAI.NumberTheory.RankCircuits.XL.Quasi
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Extend -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Cardinal

private lemma dense_le {X Y : Type} [MetricSpace Y] {f : X → Y}
    (hf : DenseRange f) (h : #X ≤ 𝔠) : #Y ≤ 𝔠 := by
  choose s hs using show ∀ y, ∃ s : ℕ → X, Filter.Tendsto (f ∘ s) Filter.atTop (nhds y) from by
    intro y
    obtain ⟨t,tin,ht⟩ := mem_closure_iff_seq_limit.mp (hf y)
    choose s hs using tin
    exact ⟨s,by rwa [show f ∘ s = t from funext hs]⟩
  have hi : Function.Injective s :=
    fun y z e => tendsto_nhds_unique (hs y) (e.symm ▸ hs z)
  refine (mk_le_of_injective hi).trans ?_
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right h).trans continuum_power_aleph0.le

lemma mk_Cp (p : Nat.Primes) : #(Cp p) = 𝔠 := by
  refine le_antisymm (dense_le (X:=PadicAlgCl p.val)
    UniformSpace.Completion.denseRange_coe ?_)
    (continuum_le_cardinal_of_nontriviallyNormedField _)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max (Padic p.val) _).trans (max_le
    (dense_le (Padic.denseRange_ratCast p.val)
      (mk_le_aleph0.trans aleph0_lt_continuum.le)) aleph0_lt_continuum.le)

variable {K L M : Type}
  [Field L] [IsAlgClosed L]
  [Field M] [IsAlgClosed M]



lemma extend_pair_inj [CommRing K] [Nontrivial K] [Countable K]
    (i : K →+* L) (j : K →+* M)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hL : #L = 𝔠) (hM : #M = 𝔠) :
    ∃ g : L ≃+* M, ∀ x, g (i x) = j x := by
  let := i.toAlgebra
  let := j.toAlgebra
  let := (faithfulSMul_iff_algebraMap_injective K L).mpr hi
  let := (faithfulSMul_iff_algebraMap_injective K M).mpr hj
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K L
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis K M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := by
    apply Cardinal.eq.mp
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ hs mk_le_aleph0 (by rw [hL]; exact aleph0_lt_continuum),
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 (by rw [hM]; exact aleph0_lt_continuum), hL,hM]
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let a := hs.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv _ _ a.toRingEquiv, fun x => ?_⟩
  have c := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L M a.toRingEquiv)
    (algebraMap K _ x)
  exact c.trans (congrArg Subtype.val (a.commutes x))

variable [Field K] [Countable K]

lemma extend_pair (i : K →+* ℂ) (j : K →+* ℂ) :
    ∃ g : ℂ ≃+* ℂ, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex mk_complex

lemma extend_pair_Cp {p} (i : K →+* ℂ) (j : K →+* Cp p) :
    ∃ g : ℂ ≃+* Cp p, ∀ x, g (i x) = j x :=
  extend_pair_inj i j i.injective j.injective mk_complex (mk_Cp _)

instance (p) : Nonempty (ℂ ≃+* Cp p) :=
  (extend_pair_Cp (algebraMap ℚ ℂ) (algebraMap ℚ (Cp p))).nonempty

open Polynomial IntermediateField in
lemma exists_of_fixed (i : K →+* ℂ) {z : ℂ}
    (h : ∀ g : ℂ ≃+* ℂ, (∀ x, g (i x) = i x) → g z = z) :
    ∃ x, i x = z := by
  let := i.toAlgebra
  let := i.charZero
  have hz : IsAlgebraic K z := by
    by_contra e
    have e' : Transcendental K (z+1) :=
      fun ha => e (by simpa using ha.sub isAlgebraic_one)
    let : Countable K[X] := mk_le_aleph0_iff.mp
      (Polynomial.cardinalMk_le_max.trans (max_le mk_le_aleph0 le_rfl))
    obtain ⟨g,hg⟩ := extend_pair_inj
      (aeval (R:=K) z).toRingHom (aeval (R:=K) (z+1)).toRingHom
      (transcendental_iff_injective.mp e) (transcendental_iff_injective.mp e')
      mk_complex mk_complex
    have hx := h g (fun x => by simpa using! hg (C x))
    simpa [hx] using hg X
  let := adjoin.finiteDimensional hz.isIntegral
  let : Countable K⟮z⟯ := mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max K _).trans (max_le mk_le_aleph0 le_rfl))
  have e : K⟮z⟯ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff, ← AlgHom.card _ _ ℂ, Fintype.card_eq_one_iff]
    refine ⟨K⟮z⟯.val, fun j => adjoin_algHom_ext _ ?_⟩
    intro u hu
    obtain rfl : z = u := (Set.mem_singleton_iff.mp hu).symm
    obtain ⟨g,hg⟩ := extend_pair K⟮z⟯.val.toRingHom j.toRingHom
    exact (hg _).symm.trans (h g fun x => (hg (algebraMap K _ x)).trans (j.commutes x))
  exact (e ▸ mem_adjoin_simple_self _ _ : z ∈ (⊥ : IntermediateField K ℂ))

end OAI.NumberTheory.RankCircuits.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.GeometryProof -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {F : Type} [Field F] [CharZero F]

open Cardinal in
private lemma embedding (F : Type) [Field F] [CharZero F] [Countable F] :
    Nonempty (F →+* ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ F
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  obtain ⟨e⟩ : #s ≤ #t := by
    have h : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 h]
    exact mk_le_aleph0.trans h.le
  let R := Algebra.adjoin ℚ (Set.range (Subtype.val : s → F))
  let j := hs.1.aevalEquiv.symm.trans (ht.1.comp e e.injective).aevalEquiv
  let f := (Subalgebra.val _).comp j.toAlgHom
  let : Algebra R ℂ := f.toRingHom.toAlgebra
  have : Module.IsTorsionFree R ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (Subtype.val_injective.comp j.injective)
  have := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : F →ₐ[R] ℂ).toRingHom⟩

variable [IsAlgClosed F]


open Cardinal Polynomial IntermediateField in
omit [CharZero F] in
private lemma orbit [Countable F] (i : F →+* ℂ)
    {z : ℂ} {s : Set ℂ} (hs : s.Finite)
    (h : ∀ g : ℂ ≃+* ℂ, (∀ x, g (i x) = i x) → g z ∈ s) :
    z ∈ Set.range i := by
  let := i.toAlgebra
  have hb : algebraicClosure F ℂ = ⊥ :=
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
  change z ∈ (⊥ : IntermediateField F ℂ)
  rw [← hb, mem_algebraicClosure_iff]
  by_contra hz
  apply Set.infinite_range_of_injective (f := fun n : ℕ => z + (n : ℂ))
    (fun _ _ e => Nat.cast_injective (add_left_cancel e))
  apply hs.subset
  rintro _ ⟨n,rfl⟩
  have ht : Transcendental F (z+n) :=
    fun ha => hz (by simpa using ha.sub (isAlgebraic_natCast n))
  have : Countable F[X] := mk_le_aleph0_iff.mp
    (Polynomial.cardinalMk_le_max.trans (max_le mk_le_aleph0 le_rfl))
  obtain ⟨g,hg⟩ := EC.extend_pair_inj
    (aeval (R:=F) z).toRingHom (aeval (R:=F) (z+n)).toRingHom
    (transcendental_iff_injective.mp hz) (transcendental_iff_injective.mp ht)
    mk_complex mk_complex
  change z + n ∈ s
  rw [← show g z = z+n from by simpa using hg X]
  exact h g (fun x => by simpa using! hg (C x))

private lemma countable_fiber [Countable F] (E : WeierstrassCurve F) [E.IsElliptic] :
    Fibrous (Pt E) := by
  intro n hn Q
  obtain ⟨i⟩ := embedding F
  let j := Pt.map i (rfl : E.map i = _)
  have ji := Pt.map_injective i (rfl : E.map i = _)
  have hc := complex_fibrous (E.map i)
  rw [← hc n hn (j Q)]
  refine Nat.card_eq_of_bijective (Pull.map j) ⟨Pull.map_injective ji, ?_⟩
  rintro ⟨P,hP⟩
  have := hc.finite hn (j Q)
  have hg (g : ℂ ≃+* ℂ) (h : ∀ x, g (i x) = i x) :
      ∃ U : Pull n (j Q), U.val.x = g P.x ∧ U.val.y = g P.y := by
    have e : (E.map i).map g.toRingHom = E.map i := by
      rw [E.map_map]; exact congrArg E.map (RingHom.ext h)
    have eq : Pt.map g.toRingHom e (j Q) = j Q := by
      apply Pt.ext <;> simp [j,h]
    exact ⟨⟨Pt.map g.toRingHom e P, by rw [← map_nsmul, hP, eq]⟩,Pt.x_map ..,Pt.y_map ..⟩
  obtain ⟨P',rfl⟩ := Pt.exists_map i (rfl : E.map i = _) (Q := P)
    (orbit i (Set.finite_range (fun U : Pull n (j Q) => U.val.x)) (fun g h => by
      obtain ⟨U,u,_⟩ := hg g h; exact ⟨U,u⟩))
    (orbit i (Set.finite_range (fun U : Pull n (j Q) => U.val.y)) (fun g h => by
      obtain ⟨U,_,u⟩ := hg g h; exact ⟨U,u⟩))
  exact ⟨⟨P', ji (by rw [map_nsmul]; exact hP)⟩, rfl⟩

open Cardinal in
omit [CharZero F] in
private lemma countable_closure (s : Set F) (hs : s.Countable) :
    ∃ K : Subfield F, Countable K ∧ IsAlgClosed K ∧ s ⊆ K := by
  have : Countable s := hs
  let K := Subfield.closure s
  let L := algebraicClosure K F
  haveI : Module.IsTorsionFree K L := DivisionSemiring.to_moduleIsTorsionFree
  have hK : #K ≤ ℵ₀ :=
    (Subfield.cardinalMk_closure_le_max s).trans (max_le mk_le_aleph0 le_rfl)
  refine ⟨L.toSubfield, show Countable L from mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max K L).trans (max_le hK le_rfl)),
    (IsAlgClosed.algebraicClosure_eq_bot_iff L F).mp
      (algebraicClosure.algebraicClosure_eq_bot K F), ?_⟩
  intro x hx
  exact L.algebraMap_mem (⟨x,Subfield.subset_closure hx⟩ : K)

private lemma card_from_patches {X : Type} (n : ℕ) (hn : n ≠ 0)
    (h : ∀ s : Set X, s.Countable → ∃ (T : Type) (f : T → X),
      Nat.card T = n ∧ Function.Injective f ∧ s ⊆ Set.range f) :
    Nat.card X = n := by
  have : Finite X := by
    by_contra! hx
    let i := Infinite.natEmbedding X
    obtain ⟨T,f,hT,_,hs⟩ := h _ (Set.countable_range i)
    have := Nat.finite_of_card_ne_zero (hT ▸ hn : Nat.card T ≠ 0)
    exact Set.infinite_range_of_injective i.injective ((Set.finite_range f).subset hs)
  obtain ⟨T,f,hT,hf,hs⟩ := h _ (Set.to_countable Set.univ)
  exact (Nat.card_eq_of_bijective f ⟨hf,fun _ => hs trivial⟩).symm.trans hT

private lemma fiber (E : WeierstrassCurve F) [E.IsElliptic] : Fibrous (Pt E) := by
  intro n hn Q
  apply card_from_patches _ (pow_ne_zero _ hn)
  intro s hs
  let coords := (fun P : Pull n Q => P.val.x) '' s ∪ (fun P => P.val.y) '' s
  let base : Set F := {E.a₁,E.a₂,E.a₃,E.a₄,E.a₆,Q.x,Q.y}
  have hb : base.Countable := by simp [base]
  obtain ⟨K,hK,ha,inc⟩ := countable_closure (base ∪ coords)
    (hb.union ((hs.image _).union (hs.image _)))
  let mk (x : F) (hx : x ∈ base) : K := ⟨x,inc (.inl hx)⟩
  let D : WeierstrassCurve K :=
    ⟨mk E.a₁ (by simp [base]), mk E.a₂ (by simp [base]), mk E.a₃ (by simp [base]),
     mk E.a₄ (by simp [base]), mk E.a₆ (by simp [base])⟩
  have e : D.map K.subtype = E := rfl
  have : D.IsElliptic := by
    constructor
    refine isUnit_iff_ne_zero.mpr (fun hz => E.isUnit_Δ.ne_zero ?_)
    exact (congrArg WeierstrassCurve.Δ e.symm).trans (by rw [map_Δ,hz,map_zero])
  let j := Pt.map K.subtype e
  have ji : Function.Injective j := Pt.map_injective ..
  obtain ⟨Q',eq⟩ := Pt.exists_map K.subtype e (Q := Q)
    ⟨mk Q.x (by simp [base]),rfl⟩ ⟨mk Q.y (by simp [base]),rfl⟩
  let f : Pull n Q' → Pull n Q :=
    fun P => ⟨j P, ((map_nsmul _ _ _).symm.trans (congrArg j P.prop)).trans eq⟩
  refine ⟨_,f,countable_fiber D n hn Q',
    fun _ _ h => Subtype.ext (ji (congrArg Subtype.val h)), ?_⟩
  intro P hp
  obtain ⟨P',eP⟩ := Pt.exists_map K.subtype e (Q := P.val)
    ⟨⟨_, inc (.inr (.inl ⟨P,hp,rfl⟩))⟩,rfl⟩
    ⟨⟨_, inc (.inr (.inr ⟨P,hp,rfl⟩))⟩,rfl⟩
  exact ⟨⟨P',ji (by unfold j; rw [map_nsmul, eP, P.prop, eq])⟩,Subtype.ext eP⟩

theorem geometry : Geometry := ⟨fiber⟩
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Surge -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open Gal North
open scoped Matrix

namespace Tack

variable {p q : Nat.Primes} {W : GRep p}


lemma span_rho (hi : W.Irred) : Submodule.span ℤ_[p] (Set.range W.rho) = ⊤ := by
  let S := Submodule.span ℤ_[p] (Set.range W.rho)
  let pr : Mat ℤ_[p] →+* Mat (ZMod p) := PadicInt.toZMod.mapMatrix
  have cover (B : Mat (ZMod p)) : ∃ A ∈ S, pr A = B := by
    have h : B ∈ Submodule.span (ZMod p) (Set.range W.bar.rho) := hi.ge Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem B h =>
      obtain ⟨g,rfl⟩ := h
      exact ⟨W.rho g, Submodule.subset_span ⟨g,rfl⟩,rfl⟩
    | zero => exact ⟨0,S.zero_mem,map_zero _⟩
    | add B C _ _ h h' =>
      obtain ⟨_,h,rfl⟩ := h
      obtain ⟨_,h',rfl⟩ := h'
      exact ⟨_,S.add_mem h h', map_add ..⟩
    | smul a B _ h =>
      obtain ⟨A,h,rfl⟩ := h
      refine ⟨a.val • A,S.toAddSubmonoid.nsmul_mem h _, ?_⟩
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  refine top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge (fun A _ => ?_))
  obtain ⟨B,hB,he⟩ := cover (pr A)
  have hz : pr (A-B) = 0 := by rw [map_sub,he,sub_self]
  choose C hC using fun i => (flush_eq_zero ((A-B) i)).mp
    (funext fun j => congrArg (fun M => M i j) hz)
  have hd : A - B = (p.val : ℤ_[p]) • Matrix.of C := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Matrix.ext fun i j => congrFun (hC i) j
  refine Submodule.mem_sup.mpr ⟨B,hB,A-B,?_,add_sub_cancel _ _⟩
  rw [hd]
  refine Submodule.smul_mem_smul ?_ Submodule.mem_top
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]

variable {M : Type} [AddCommGroup M]

lemma far {f : ℕ → M} (hf : ∀ k, f k = p.val • f (k+1)) (k j : ℕ) :
    f k = (p.val^j : ℕ) • f (k+j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,mul_smul,← Nat.add_assoc, ← hf, ← ih]

variable [Module ℤ_[p] M]


lemma stretch {f : ℕ → M} (hf : ∀ k, f k = p.val • f (k+1))
    {a : ℤ_[p]} (ha : a ≠ 0) (hz : ∀ k, a • f k = 0) (k : ℕ) :
    f k = 0 := by
  have h (n) := hz n
  rw [PadicInt.unitCoeff_spec ha] at h
  specialize h (k + a.valuation)
  rw [mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,← far hf] at h
  have h' := congrArg ((↑((PadicInt.unitCoeff ha)⁻¹) : ℤ_[p]) • ·) h
  rwa [← mul_smul,Units.inv_mul,one_smul,smul_zero] at h'





lemma comm_test (hi : W.Irred) (F : Mat ℤ_[p]) (hn : F.trace ^ 2 ≠ 4 * F.det)
    (δ : ℕ → Lane p →ₗ[ℤ_[p]] M) (hd : ∀ k v, δ k v = p.val • δ (k+1) v)
    (hc : ∀ g k v, δ k (W.rho g *ᵥ (F *ᵥ v)) = δ k (F *ᵥ (W.rho g *ᵥ v)))
    (b : ℕ) (w : Lane p) : δ b w = 0 := by
  have he (A : Mat ℤ_[p]) (k v) : δ k (A *ᵥ (F *ᵥ v)) = δ k (F *ᵥ (A *ᵥ v)) := by
    have hm := (span_rho hi).ge (Submodule.mem_top (x := A))
    induction hm using Submodule.span_induction with
    | mem A h => obtain ⟨g,rfl⟩ := h; exact hc g k v
    | zero => simp
    | add X Y _ _ h h' => rw [Matrix.add_mulVec,map_add,h,h',Matrix.add_mulVec,Matrix.mulVec_add,map_add]
    | smul a X _ h => rw [Matrix.smul_mulVec,map_smul,h, Matrix.smul_mulVec,Matrix.mulVec_smul,map_smul]
  by_contra hw
  have hs (a : ℤ_[p]) (ha : ∀ k, a • δ k w = 0) : a = 0 := by
    by_contra hne
    exact hw (stretch (fun k => hd k w) hne ha b)
  have hp (i j : Fin 2) (k) : F i j • δ k w = (if i = j then δ k (F *ᵥ w) else 0) := by
    let A : Mat ℤ_[p] := Matrix.of fun s t => if i = t then w s else 0
    have hA (v) : A *ᵥ v = v i • w := by
      funext s
      simp [A,Matrix.mulVec,dotProduct,mul_comm]
    have ha := he A k (Pi.single j 1)
    rw [Matrix.mulVec_single_one,hA,map_smul,hA,Pi.single_apply] at ha
    refine ha.trans ?_
    split <;> simp
  have hd' : F 0 0 = F 1 1 := sub_eq_zero.mp (hs _ (fun k => by rw [sub_smul,hp,hp]; simp))
  have hz : F 0 1 = 0 := hs _ (fun k => by rw [hp]; simp)
  apply hn
  rw [Matrix.trace_fin_two,Matrix.det_fin_two,hz,hd']
  ring
end Tack
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Weave -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
variable {p : Nat.Primes} {G H : Type} [AddCommGroup G] [AddCommGroup H]
variable {E E' : WeierstrassCurve ℚ} {V W : GRep p}


def mask (p : Nat.Primes) (k : ℕ) : Lane p →+ Vec (ZMod (p.val^k)) where
  toFun v i := Auto.residue p k (v i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma mask_surjective (p : Nat.Primes) (k : ℕ) :
    Function.Surjective (mask p k) :=
  fun x => ⟨fun i => (x i).val, funext fun i =>
    (map_natCast (Auto.residue p k) _).trans (ZMod.natCast_zmod_val (x i))⟩

lemma mask_eq_zero (k : ℕ) (v : Lane p) :
    mask p k v = 0 ↔ ∃ w, v = (p.val^k : ℕ) • w := by
  have hv (i) : mask p k v i = 0 ↔ ∃ a, v i = (p.val^k : ℕ) • a := by
    change Auto.residue p k (v i) = 0 ↔ _
    rw [Auto.residue_eq_zero_iff]
    simp only [nsmul_eq_mul, Nat.cast_pow]
    rfl
  constructor
  · intro h
    choose w hw using fun i => (hv i).mp (congrFun h i)
    exact ⟨w,funext hw⟩
  · rintro ⟨w,rfl⟩
    exact funext fun i => (hv i).mpr ⟨w i,rfl⟩

lemma continuous_mask (p : Nat.Primes) (k : ℕ) :
    Continuous (mask p k) :=
  continuous_pi fun i => (Auto.continuous_residue p k).comp (continuous_apply i)

lemma mask_ext {v w : Lane p} (h : ∀ k, mask p k v = mask p k w) : v = w :=
  funext fun i => PadicInt.ext_of_toZModPow.mp (fun k => congrFun (h k) i)

lemma embedding_mask (p : Nat.Primes) :
    Topology.IsEmbedding (fun v : Lane p => fun k => mask p k v) :=
  ((continuous_pi (continuous_mask p)).isClosedEmbedding
    (fun _ _ h => mask_ext (congrFun h))).isEmbedding

open Filter
open scoped Topology

namespace Mesh
variable (m : Mesh p G)

lemma node_eq (k v w) : m.node k v = m.node k w ↔ mask p k v = mask p k w := by
  rw [← sub_eq_zero, ← map_sub, m.kernel, ← mask_eq_zero, map_sub, sub_eq_zero]

lemma node_smul (k v) (a : ℤ_[p]) :
    m.node k (a • v) = (Auto.residue p k a).val • m.node k v := by
  rw [← map_nsmul, node_eq]
  funext i
  change Auto.residue p k (a * v i) = Auto.residue p k ((Auto.residue p k a).val • v i)
  rw [nsmul_eq_mul,map_mul,map_mul,map_natCast,ZMod.natCast_zmod_val]

lemma detect {v w : Lane p} (h : ∀ k, m.node k v = m.node k w) : v = w :=
  mask_ext (fun k => (m.node_eq ..).mp (h k))

lemma compat_pow (k j v) : m.node k v = (p.val^j : ℕ) • m.node (k+j) v := by
  induction j with
  | zero => simp
  | succ j ih => rw [ih, pow_succ, mul_smul, ← Nat.add_assoc, ← m.compat (k+j)]

lemma separate {v w : Lane p} (h : v ≠ w) : ∀ᶠ k in atTop, m.node k v ≠ m.node k w := by
  obtain ⟨k,hk⟩ := not_forall.mp (mt m.detect h)
  filter_upwards [eventually_ge_atTop k] with n hn hnv
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact hk (by rw [m.compat_pow k j v,m.compat_pow k j w,hnv])

lemma eventually_ne {v : Lane p} (h : v ≠ 0) : ∀ᶠ k in atTop, m.node k v ≠ 0 := by
  simpa using m.separate h

lemma zero_of_frequently {v : Lane p} (h : ∃ᶠ k in atTop, m.node k v = 0) : v = 0 :=
  of_not_not (fun hn => h (m.eventually_ne hn))

lemma thread (P : ℕ → G) (hP : ∀ k, (p.val^k : ℕ) • P k = 0)
    (hc : ∀ k, P k = p.val • P (k+1)) : ∃ v, ∀ k, m.node k v = P k := by
  let S (k) := {v | m.node k v = P k}
  have hd (k) : S (k+1) ⊆ S k :=
    fun v (hv : m.node (k+1) v = _) => show m.node k v = _ by rw [m.compat,hv,← hc]
  have hn (k) : (S k).Nonempty := m.full _ _ (hP k)
  have hcl (k) : IsClosed (S k) := by
    obtain ⟨v,hv⟩ := m.full _ _ (hP k)
    unfold S
    simp only [← hv, m.node_eq]
    exact isClosed_eq (continuous_mask p k) continuous_const
  obtain ⟨v,hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hd hn (hcl 0).isCompact hcl
  exact ⟨v,Set.mem_iInter.mp hv⟩

lemma thread_matrix (f : G →+ G) :
    ∃ A : Mat ℤ_[p], ∀ k v, m.node k (A *ᵥ v) = f (m.node k v) := by
  choose a ha using fun v => m.thread (fun k => f (m.node k v))
    (fun k => by rw [← map_nsmul,m.kill,map_zero])
    (fun k => by rw [m.compat,map_nsmul])
  let l : Lane p →ₗ[ℤ_[p]] Lane p :=
    { toFun := a
      map_add' := fun v w => m.detect fun k => by rw [ha,map_add,map_add,map_add,ha,ha]
      map_smul' := fun r v => m.detect fun k => by
        rw [ha,RingHom.id_apply,m.node_smul,m.node_smul,map_nsmul,ha] }
  refine ⟨LinearMap.toMatrix' l, fun k v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact ha v k

lemma galois (r : Mesh p (Pt (spread E QB))) :
    ∃ ρ : GQ →* Mat ℤ_[p], Continuous ρ ∧
      ∀ (g : GQ) k v, Pt.act (g : QB →+* QB) (r.node k v) = r.node k (ρ g *ᵥ v) := by
  choose A hA using fun g : GQ => r.thread_matrix (Pt.act g)
  have ho : A 1 = 1 := Matrix.ext_of_mulVec_single fun i =>
    r.detect fun k => by
      rw [hA, Matrix.one_mulVec]
      exact Pt.act_id _
  have hm (g h) : A (g*h) = A g * A h := Matrix.ext_of_mulVec_single fun i =>
    r.detect fun k => by rw [hA, ← Matrix.mulVec_mulVec, hA, hA, Pt.act_act]; rfl
  have hc (v) : Continuous (fun g => A g *ᵥ v) := by
    rw [(embedding_mask p).continuous_iff]
    refine continuous_pi fun k => continuous_iff_continuousAt.mpr fun g => ?_
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_eval _ g (r.node k v).x,eventually_eval _ g (r.node k v).y]
      with h hx hy
    change mask p k (A h *ᵥ v) = mask p k (A g *ᵥ v)
    rw [← r.node_eq, hA, hA]
    apply Pt.ext
    · simp
    · rw [Pt.x_act,Pt.x_act]; exact hx
    · rw [Pt.y_act,Pt.y_act]; exact hy
  refine ⟨⟨⟨A,ho⟩,hm⟩,continuous_matrix fun i j => ?_,fun g k v => (hA g k v).symm⟩
  have hj := hc (Pi.single j 1)
  simp only [Matrix.mulVec_single_one] at hj
  exact (continuous_apply i).comp hj

lemma pull (hG : Fibrous G) (hH : Fibrous H) (f : G →+ H) (hf : Function.Injective f)
    (r : Mesh p H) : ∃ r' : Mesh p G, ∀ k v, f (r'.node k v) = r.node k v := by
  choose x _ hx using fun k v => hG.reflect hH (pow_ne_zero k p.prop.ne_zero) f hf
    (Q := 0) (P := r.node k v) (by rw [r.kill,map_zero])
  let nodes k : Lane p →+ G :=
    ⟨⟨x k,hf (by rw [hx,map_zero,map_zero])⟩,
      fun v w => hf (by rw [hx,map_add,map_add,hx,hx])⟩
  have hc (k v) : x k v = p.val • x (k+1) v :=
    hf (by rw [map_nsmul,hx,hx,r.compat k v])
  have hk (k v) : x k v = 0 ↔ ∃ w, v = (p.val^k : ℕ) • w := by
    rw [← hf.eq_iff,hx,map_zero,r.kernel]
  have hl k P (hP : (p.val^k : ℕ) • P = (0:G)) : ∃ v, x k v = P := by
    obtain ⟨v,hv⟩ := r.full k (f P) (by rw [← map_nsmul,hP,map_zero])
    exact ⟨v,hf ((hx k v).trans hv)⟩
  exact ⟨⟨nodes,hc,hk,hl⟩,hx⟩

def push (hG : Fibrous G) (hH : Fibrous H) (f : G →+ H) (hf : Function.Injective f) :
    Mesh p H where
  node k := f.comp (m.node k)
  compat k v := (congrArg f (m.compat k v)).trans (map_nsmul ..)
  kernel k v := (map_eq_zero_iff f hf).trans (m.kernel k v)
  full k P hP := by
    obtain ⟨Q,hQ,rfl⟩ := hG.reflect hH (pow_ne_zero k p.prop.ne_zero) f hf
      (Q := 0) (P := P) (by rw [hP,map_zero])
    obtain ⟨v,rfl⟩ := m.full k Q hQ
    exact ⟨v,rfl⟩

end Mesh
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Probe -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix
variable {p q : Nat.Primes}
variable {A : Mat ℤ_[p]}


structure Probe (q : Nat.Primes) (A : Mat ℤ_[p]) : Prop where
  ne : q ≠ p
  det : A.det = q.val

lemma cayley (A : Mat ℤ_[p]) (v : Lane p) :
    A *ᵥ (A *ᵥ v) - A.trace • (A *ᵥ v) + A.det • v = 0 := by
  rw [trace_fin_two,det_fin_two]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

namespace Probe

lemma unit (h : Probe q A) : IsUnit A := by
  rw [isUnit_iff_isUnit_det,h.det]
  exact Auto.padic_isUnit_prime h.ne.symm

lemma output_ne (h : Probe q A) {v : Lane p} (hv : v ≠ 0) : A *ᵥ v ≠ 0 :=
  fun he => hv (mulVec_injective_of_isUnit h.unit (he.trans (mulVec_zero _).symm))

lemma trace (h : Probe q A) {v : Lane p} (hv : v ≠ 0) {a : ℤ_[p]}
    (he : A *ᵥ (A *ᵥ v) - a • (A *ᵥ v) + (q.val : ℤ_[p]) • v = 0) :
    A.trace = a := by
  have hc := cayley A v
  rw [h.det] at hc
  exact smul_left_injective _ (h.output_ne hv)
    (sub_right_injective (add_right_cancel (hc.trans he.symm)))

lemma not_involution (h : Probe q A) : ∃ v, A *ᵥ (A *ᵥ v) ≠ v := by
  by_contra! he
  have ee : A*A = 1 :=
    ext_of_mulVec_single (fun _ => by rw [← mulVec_mulVec,he,one_mulVec])
  have ed := congrArg Matrix.det ee
  rw [det_mul,h.det,det_one] at ed
  have : q.val * q.val = 1 := by exact_mod_cast ed
  nlinarith [q.prop.one_lt]

lemma mult_trace (h : Probe q A) {e : ℤ_[p]} (hs : e*e = 1)
    {v : Lane p} (hv : v ≠ 0) (he : A *ᵥ v = (q.val * e) • v) :
    A.trace = (q.val + 1 : ℤ_[p]) * e := by
  apply h.trace hv
  rw [he,mulVec_smul,he,smul_smul,smul_smul,← sub_smul,← add_smul]
  apply smul_eq_zero.mpr
  left
  linear_combination -(q.val : ℤ_[p])*hs

lemma not_scalar (h : Probe q A) {e : ℤ_[p]} (hs : e*e = 1) :
    ¬∀ v, A *ᵥ v = (q.val * e) • v := by
  intro he
  have ea : A = (q.val * e) • (1 : Mat ℤ_[p]) :=
    ext_of_mulVec_single (fun _ => by rw [he,smul_mulVec,one_mulVec])
  have ed := congrArg Matrix.det ea
  rw [h.det,det_smul,Fintype.card_fin,det_one,mul_one,mul_pow,sq e,hs,mul_one] at ed
  have : q.val = q.val ^ 2 := by exact_mod_cast ed
  nlinarith [q.prop.one_lt]

end Probe

lemma finite_thread_zero {G : Type*} [AddCommGroup G] (p : Nat.Primes) (x : ℕ → G)
    (hk : ∀ k, (p.val^k : ℕ) • x k = 0)
    (hc : ∀ k j, x k = (p.val^j : ℕ) • x (k+j))
    (hf : (Set.range x).Finite) (k : ℕ) : x k = 0 := by
  classical
  let pick (y : G) := Function.invFun x y
  obtain ⟨j,hj⟩ := (hf.image pick).exists_le
  let n := pick (x (k+j))
  have hx : x n = x (k+j) := Function.apply_invFun_apply
  have hn : n ≤ j := hj _ ⟨_,⟨_,rfl⟩,rfl⟩
  obtain ⟨r,hr⟩ := pow_dvd_pow p.val hn
  rw [hc k j, ← hx, hr,mul_comm,mul_smul,hk,smul_zero]

lemma Mesh.finite_thread_zero {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (m : Mesh p G) (f : G →+ H) (v : Lane p)
    (hf : (Set.range (fun k => f (m.node k v))).Finite) (k) :
    f (m.node k v) = 0 :=
  Reef.finite_thread_zero p (fun k => f (m.node k v))
    (fun _ => by rw [← map_nsmul,m.kill,map_zero])
    (fun i j => by rw [m.compat_pow i j,map_nsmul]) hf k

end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Gale -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open Gal North
open scoped Matrix

namespace Tack

variable {p q : Nat.Primes} {W : GRep p}

open Auto Filter

abbrev fr (q : Nat.Primes) : GQ := loc q (frob q)

lemma det_fr (W : GRep p) (h : q ≠ p) : (W.rho (fr q)).det = q.val :=
  (W.det _).trans (cycl_frob h.symm)

lemma distinct {A : Classic.Atlas} (h : A.Everywhere W) :
    ∀ᶠ q in cofinite, (W.rho (fr q)).trace ^ 2 ≠ 4 * (W.rho (fr q)).det := by
  filter_upwards [large_val 4,eventually_cofinite_ne p,h.traces] with q hq hne he
  rw [det_fr W hne, show (W.rho (fr q)).trace = _ from he]
  intro hc
  have hq' : Prime (q.val : ℤ) := Nat.prime_iff_prime_int.mp q.prop
  have hi : A.trace q ^ 2 = 4 * (q.val : ℤ) := by exact_mod_cast hc
  obtain ⟨c,hc⟩ := hq'.dvd_of_dvd_pow (show (q.val : ℤ) ∣ A.trace q ^ 2 by rw [hi]; exact dvd_mul_left ..)
  have hz : (q.val : ℤ) ∣ 4 :=
    ⟨c*c,mul_right_cancel₀ hq'.ne_zero (by rw [← hi,hc]; ring)⟩
  have := Int.le_of_dvd (by decide) hz
  omega

variable {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [DistribMulAction GA M]
variable [DistribMulAction GQ M]



structure Braid (W : GRep p) (M : Type) [AddCommGroup M] [Module ℤ_[p] M]
    [DistribMulAction GA M] [DistribMulAction GQ M] where
  send : ℕ → Lane p →ₗ[ℤ_[p]] M
  kill (k v) : (p.val^k : ℕ) • send k v = 0
  compat (k v) : send k v = p.val • send (k+1) v
  action (g : GQ) (k v) : g • send k v = send k (W.rho g *ᵥ v)
  level : ∃ N, N ≠ 0 ∧ ∀ k v, Fixed (Level.full N) (send k v)
  nonvanish : ∃ k v, send k v ≠ 0


def Puff (p : Nat.Primes) (M : Type) [AddCommGroup M] [Module ℤ_[p] M]
    [DistribMulAction GA M] [DistribMulAction GQ M] (q : Nat.Primes) (z : GA) : Prop :=
  ∃ a : ℤ_[p], a ≠ 0 ∧ ∀ x : M, Sph q x →
    a • (Hec q x - (fr q • x + q.val • z • (fr q)⁻¹ • x)) = 0

namespace Braid
variable (b : Braid W M) {z : GA}

lemma spherical : ∀ᶠ q in cofinite, ∀ k v, Sph q (b.send k v) := by
  obtain ⟨N,_,h⟩ := b.level
  exact (Level.good_full N).eventually_top.mono (fun _ he k v => (h k v).sph he)

lemma exact_order {n : ℕ} (hn : 0 < n) :
    ∃ k v, (p.val^n : ℕ) • b.send k v = 0 ∧ (p.val^(n-1) : ℕ) • b.send k v ≠ 0 := by
  classical
  obtain ⟨j,w,hjw⟩ := b.nonvanish
  have h : ∃ k, b.send k w ≠ 0 := ⟨j,hjw⟩
  let i := Nat.find h
  have hi : b.send i w ≠ 0 := Nat.find_spec h
  have h0 : i ≠ 0 := fun e => hi (by simpa [e] using b.kill i w)
  have hc k := b.compat k w
  have hk : p.val • b.send i w = 0 := by
    have hprev := Nat.find_min h (show i-1 < i by omega)
    push Not at hprev
    rwa [b.compat (i-1),show i-1+1=i by omega] at hprev
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨i+r,w,by rw [pow_succ', mul_smul, ← far hc, hk],
    by rwa [Nat.succ_sub_one,← far hc i r]⟩

lemma es (h : Puff p M q z) (hs : ∀ k v, Sph q (b.send k v)) (k v) :
    Hec q (b.send k v) = fr q • b.send k v + q.val • z • (fr q)⁻¹ • b.send k v := by
  obtain ⟨a,ha,he⟩ := h
  let f j := Hec q (b.send j v) - (fr q • b.send j v + q.val • z • (fr q)⁻¹ • b.send j v)
  refine sub_eq_zero.mp (stretch (p := p) (f := f) (fun j => ?_) ha (fun j => he _ (hs j v)) k)
  unfold f
  rw [b.compat j, Hec_smul, smul_comm (fr q), smul_comm (fr q)⁻¹, smul_comm z p.val,
    smul_comm q.val p.val, ← smul_add, ← smul_sub]




lemma turn (hne : q ≠ p) (h : Puff p M q z)
    (hs : ∀ k v, Sph q (b.send k v)) (k v) :
    b.send k (W.rho (fr q) *ᵥ v) - z • b.send k (W.rho (fr q) *ᵥ v) =
      Hec q (b.send k v) - z • W.trFr q • b.send k v := by
  have hc := cayley (W.rho (fr q)) (W.rho (fr q)⁻¹ *ᵥ v)
  have inv : W.rho (fr q) *ᵥ (W.rho (fr q)⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← map_mul,mul_inv_cancel,map_one, Matrix.one_mulVec]
  rw [inv,det_fr W hne,Nat.cast_smul_eq_nsmul,sub_add_eq_add_sub,sub_eq_zero] at hc
  have hc' : W.trFr q • b.send k v =
      b.send k (W.rho (fr q) *ᵥ v) + q.val • (fr q)⁻¹ • b.send k v := by
    rw [b.action,← map_nsmul,← map_add,hc,map_smul]
    rfl
  rw [b.es h hs, hc', smul_add, smul_comm z q.val, add_sub_add_right_eq_sub,b.action]

variable [SMulCommClass GA ℤ_[p] M] [SMulCommClass GQ GA M] [SMulCommClass GQ ℤ_[p] M]

lemma sparks (hi : W.Irred) {A : Classic.Atlas} (ha : A.Everywhere W)
    {z : Nat.Primes → GA} (hz : ∀ᶠ q in cofinite, Puff p M q (z q)) :
    ∀ᶠ q in cofinite, ∀ k v,
      z q • b.send k v = b.send k v ∧ Hec q (b.send k v) = W.trFr q • b.send k v := by
  have : SMulCommClass GA GQ M := ⟨fun _ _ _ => (smul_comm ..).symm⟩
  filter_upwards [hz,b.spherical,eventually_cofinite_ne p,distinct ha] with q he hs hne hn
  let zm := DistribSMul.toLinearMap ℤ_[p] M (z q)
  let δ k := b.send k - zm.comp (b.send k)
  have ctr (k v) : z q • b.send k v = b.send k v := by
    symm
    refine sub_eq_zero.mp (comm_test hi (W.rho (fr q)) hn δ ?_ ?_ k v)
    · intro k w
      change b.send k w - zm (b.send k w) = _
      rw [b.compat k, map_nsmul, ← smul_sub]
      rfl
    · intro g k w
      change b.send k _ - z q • b.send k _ = b.send k _ - z q • b.send k _
      rw [← b.action,smul_comm (z q) g, ← smul_sub, b.turn hne he hs, b.turn hne he hs,
        smul_sub,smul_comm g (z q), smul_comm g (W.trFr q), ← b.action, Hec_smul]
  intro k v
  have e := b.turn hne he hs k v
  rw [ctr,sub_self,smul_comm (z q) (W.trFr q), ctr] at e
  exact ⟨ctr k v,sub_eq_zero.mp e.symm⟩
end Braid
end Tack
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Mast -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open Gal North
open scoped Matrix

namespace Tack

variable {p q : Nat.Primes} {W : GRep p}

open Auto Filter

variable {V : Type} [AddCommGroup V] [DistribMulAction QG V]
    [Module ℤ_[p] V] [SMulCommClass QG ℤ_[p] V]
    [DistribMulAction GQ (Sect V)]
    [SMulCommClass GQ GA (Sect V)]
    [SMulCommClass GQ ℤ_[p] (Sect V)]

theorem Braid.signal [Germs] (b : Braid W (Sect V)) (hi : W.Irred)
    (dg : Diagnostic p W.trFr)
    {A : Classic.Atlas} (ha : A.Everywhere W)
    (hz : ∀ᶠ q in cofinite, Puff p (Sect V) q (Zq q))
    (hr : ∀ z (v : V), QG.scalar z • v = v)
    {loop : V → (QG → Divs p) → Prop} (h : LoopLaw p loop) :
    Classic.Signal p W.trFr := by
  let f := SymH.bridge p W.trFr loop
  have hf : SymH.IsBridge _ _ loop f := Germs.bridge dg h
  have hs := b.sparks hi ha hz
  obtain ⟨B,hB⟩ := large_iff.mp hs
  obtain ⟨N,hN,hl⟩ := b.level
  refine ⟨dg,N,B,1,hN,fun n hn => ?_⟩
  obtain ⟨k,v,h0,h1⟩ := b.exact_order hn
  have hc : Centered (b.send k v) :=
    centered_of_Zq ((b.send k v).scalar_fix hr) (hs.mono (fun _ h => (h k v).1))
  obtain ⟨x,hx⟩ := (hf.image (b.send k v)).mpr
    ⟨hc,Localized.of_eigen (hs.mono (fun _ h => (h k v).2))⟩
  have hx' : Fixed (Level.full N) x :=
    (fixed_map_iff f hf.shift hf.injective).mp (by rw [hx]; exact hl k v)
  refine ⟨x,⟨fun q _ => hx' q,.inl (hx' p)⟩,hf.injective (by rw [map_nsmul,hx,map_zero,h0]),
    fun h => h1 (by rw [← hx, ← map_nsmul,h,map_zero]),fun q hq => hf.injective ?_⟩
  rw [map_Hec q f hf.shift,map_smul,hx,(hB q hq k v).2]
end Tack
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Token -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
namespace Jet

variable {p : Nat.Primes} {k : ℕ}

def area (v w : Lane p) := v 0 * w 1 - v 1 * w 0

def token (k : ℕ) (v w : Lane p) : QB :=
  zeta (p.val^k) ^ (Auto.residue p k (area v w)).val

lemma root_ok (p : Nat.Primes) (k : ℕ) : zeta (p.val^k) ^ (p.val^k) = 1 :=
  (primitive_zeta (NeZero.ne _)).pow_eq_one

lemma token_pow (k) (v w : Lane p) : token k v w ^ (p.val^k) = 1 := by
  rw [token,pow_right_comm,root_ok,one_pow]

@[simp] lemma token_zero (k) (v : Lane p) : token k v 0 = 1 := by simp [token,area]

lemma token_add (k) (v w z : Lane p) : token k v (w+z) = token k v w * token k v z := by
  have : area v (w+z) = area v w + area v z := by
    simp only [area,Pi.add_apply]; ring
  rw [token,this,map_add,root_add (root_ok ..)]
  rfl

lemma token_add_left (k) (v w z : Lane p) : token k (v+w) z = token k v z * token k w z := by
  have : area (v+w) z = area v z + area w z := by
    simp only [area,Pi.add_apply]; ring
  rw [token,this,map_add,root_add (root_ok ..)]
  rfl

lemma token_lift (k) (v w : Lane p) : token (k+1) (p.val • v) w = token k v w := by
  have h : area (p.val • v) w = p.val * area v w := by
    simp only [area,Pi.smul_apply,nsmul_eq_mul]; ring
  have hz : zeta (p.val^(k+1)) ^ p.val = zeta (p.val^k) := by
    rw [pow_succ',zeta_pow p.prop.ne_zero]
  rw [token,token,h,map_mul,map_natCast,root_mul (root_ok ..),root_nat (root_ok ..),hz,
      ← Auto.castHom_residue p (Nat.le_succ k), root_cast (root_ok ..)]

lemma token_congr {v w z : Lane p} (h : mask p k w = mask p k z) :
    token k v w = token k v z := by
  have he (i) : Auto.residue p k (w i) = Auto.residue p k (z i) := congrFun h i
  simp only [token,area,map_sub,map_mul,he]

lemma token_detect {w : Lane p} (h : ∀ v, token k v w = 1) : mask p k w = 0 := by
  have ha (v) : Auto.residue p k (area v w) = 0 :=
    root_injective (primitive_zeta (NeZero.ne _)) ((h v).trans (by simp))
  funext i
  change Auto.residue p k (w i) = 0
  fin_cases i
  · simpa [area] using ha ![0,1]
  · simpa [area] using ha ![1,0]

lemma token_ne (k) (v w : Lane p) : token k v w ≠ 0 := by
  intro h
  exact zero_ne_one ((zero_pow (NeZero.ne _)).symm.trans ((congrArg (· ^ (p.val^k)) h.symm).trans
    (token_pow k v w)))

lemma token_action (W : GRep p) (g : GQ) (k) (v w : Lane p) :
    g (token k v w) = token k (W.rho g *ᵥ v) (W.rho g *ᵥ w) := by
  have ha : area (W.rho g *ᵥ v) (W.rho g *ᵥ w) = (W.rho g).det * area v w := by
    simp only [area, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  rw [token,token,ha,map_mul,W.det,root_mul (root_ok ..),map_pow,cycl_pow p g (root_ok ..)]
end Jet
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Prize -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
namespace Jet

variable {p : Nat.Primes} {k : ℕ}

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {W : GRep p}
variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
variable [Geometry] (i : QB →+* L) (r : Realization E W)

abbrev Harbor (E : WeierstrassCurve ℚ) (L : Type) [Field L] [CharZero L] :=
  Pt (spread E L)

def lines : Mesh p (Harbor E L) :=
  r.toMesh.push (Geometry.fibrous _) (Geometry.fibrous _) (Pt.act i) (Pt.act_injective i)

lemma lines_map (g : GQ) (σ : L →+* L) (hg : ∀ x, σ (i x) = i (g x)) (k w) :
    Pt.act σ ((lines i r).node k w) = (lines i r).node k (W.rho g *ᵥ w) := by
  change Pt.act σ (Pt.act i _) = Pt.act i (r.node k _)
  rw [← r.action,Pt.act_act,Pt.act_act]
  exact congrArg (fun f => Pt.act f (r.node k w)) (RingHom.ext hg)

lemma lines_fixed (σ : L →+* L) (hσ : ∀ x, σ (i x) = i x) (k w) :
    Pt.act σ ((lines i r).node k w) = (lines i r).node k w := by
  simpa using lines_map i r 1 σ hσ k w

variable {P : Harbor E L}
abbrev Fleet (p : Nat.Primes) (k : ℕ) (P : Harbor E L) := Pull (p.val^k) P

lemma fleet_nonempty (p : Nat.Primes) (k : ℕ) (P : Harbor E L) :
    Nonempty (Fleet p k P) := by
  obtain ⟨Q,hQ⟩ := (Geometry.fibrous _).divide (NeZero.ne (p.val^k)) P
  exact ⟨⟨Q,hQ⟩⟩

lemma gap (R Q : Fleet p k P) : ∃ w, (lines i r).node k w = R.val - Q.val :=
  (lines i r).full k _ (by rw [smul_sub,R.prop,Q.prop,sub_self])

def Shift (P : Harbor E L) (k : ℕ) (σ : L →+* L) (w : Lane p) : Prop :=
  ∃ Q : Fleet p k P, Pt.act σ Q.val - Q.val = (lines i r).node k w

lemma shift_ex (k : ℕ) (σ : L →+* L) (h : Pt.act σ P = P) :
    ∃ w, Shift i r P k σ w := by
  obtain ⟨Q⟩ := fleet_nonempty p k P
  have : (p.val^k : ℕ) • Pt.act σ Q.val = P := by rw [← map_nsmul,Q.prop,h]
  obtain ⟨w,hw⟩ := gap i r ⟨_,this⟩ Q
  exact ⟨w,Q,hw.symm⟩


structure Prize (P : Harbor E L) (k : ℕ) (v : Lane p) (U : L) : Prop where
  ne : U ≠ 0
  rule (σ : L →+* L) (hσ : ∀ x, σ (i x) = i x) (hp : Pt.act σ P = P)
    (w) (hw : Shift i r P k σ w) : σ U = i (token k v w) * U

variable {i r} {σ : L →+* L} {v v' w : Lane p} {U V : L}

lemma Shift.apply (h : Shift i r P k σ w) (hσ : ∀ x, σ (i x) = i x) (Q : Fleet p k P) :
    Pt.act σ Q.val - Q.val = (lines i r).node k w := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨u,hu⟩ := gap i r Q R
  rw [← hR, sub_eq_sub_iff_sub_eq_sub, ← map_sub, ← hu, lines_fixed i r σ hσ]

lemma Shift.prev (h : Shift i r P (k+1) σ w) : Shift i r P k σ w := by
  obtain ⟨Q,hQ⟩ := h
  have hn : (p.val^k : ℕ) • p.val • Q.val = P := by rw [← mul_smul,← pow_succ,Q.prop]
  exact ⟨⟨_,hn⟩, by dsimp; rw [map_nsmul,← smul_sub,hQ, ← Mesh.compat]⟩

namespace Prize

lemma power (h : Prize i r P k v U) (hσ : ∀ x, σ (i x) = i x) (hp : Pt.act σ P = P) :
    σ (U ^ (p.val^k)) = U ^ (p.val^k) := by
  obtain ⟨w,hw⟩ := shift_ex i r k σ hp
  rw [map_pow,h.rule σ hσ hp w hw,mul_pow,← map_pow,token_pow,map_one,one_mul]

lemma ratio (h : Prize i r P k v U) (h' : Prize i r P k v V)
    (hσ : ∀ x, σ (i x) = i x) (hp : Pt.act σ P = P) : σ (U/V) = U/V := by
  obtain ⟨w,hw⟩ := shift_ex i r k σ hp
  rw [map_div₀,h.rule σ hσ hp w hw,h'.rule σ hσ hp w hw,mul_div_mul_left]
  exact (map_ne_zero _).mpr (token_ne _ _ _)

lemma mul (h : Prize i r P k v U) (h' : Prize i r P k v' V) : Prize i r P k (v+v') (U*V) :=
  ⟨mul_ne_zero h.ne h'.ne,fun σ hσ hp w hw => by
    rw [map_mul,h.rule σ hσ hp w hw,h'.rule σ hσ hp w hw,token_add_left,map_mul,mul_mul_mul_comm]⟩

lemma nextLevel (h : Prize i r P k v U) : Prize i r P (k+1) (p.val • v) U :=
  ⟨h.ne,fun σ hσ hp w hw => by rw [h.rule σ hσ hp w hw.prev,token_lift]⟩

lemma transport (h : Prize i r P k v U) (g : GQ) (a : L ≃+* L)
    (ha : ∀ x, a (i x) = i (g x)) :
    Prize i r (Pt.act a.toRingHom P) k (W.rho g *ᵥ v) (a U) := by
  refine ⟨(map_ne_zero a).mpr h.ne, fun σ hσ hp w hw => ?_⟩
  let τ := a.symm.toRingHom.comp (σ.comp a.toRingHom)
  have sq (x) : a (τ x) = σ (a x) := a.apply_symm_apply _
  have ht (x) : τ (i x) = i x := a.injective (by rw [sq,ha,hσ])
  have sq' (Q : Harbor E L) :
      Pt.act a.toRingHom (Pt.act τ Q) = Pt.act σ (Pt.act a.toRingHom Q) := by
    rw [Pt.act_act,Pt.act_act]
    congr 2
    exact RingHom.ext sq
  have hb := (Pt.act_injective a.toRingHom) ((sq' P).trans hp)
  obtain ⟨z,hz⟩ := shift_ex i r k τ hb
  obtain ⟨Q⟩ := fleet_nonempty p k P
  have he : (lines i r).node k (W.rho g *ᵥ z) = (lines i r).node k w := by
    rw [← lines_map i r g a.toRingHom ha,← hz.apply ht Q,map_sub,sq']
    exact hw.apply hσ ⟨Pt.act a.toRingHom Q.val, by rw [← map_nsmul,Q.prop]⟩
  rw [← sq,h.rule τ ht hb z hz,map_mul,ha,token_action W,
      token_congr (((lines i r).node_eq ..).mp he)]

lemma detect (hσ : ∀ x, σ (i x) = i x) (hp : Pt.act σ P = P)
    (h : ∀ v, ∃ U, Prize i r P k v U ∧ σ U = U) (Q : Fleet p k P) :
    Pt.act σ Q.val = Q.val := by
  obtain ⟨w,hw⟩ := shift_ex i r k σ hp
  have hm : mask p k w = 0 := token_detect (fun v => by
    obtain ⟨U,hU,he⟩ := h v
    exact i.injective (mul_right_cancel₀ hU.ne (by rw [← hU.rule σ hσ hp w hw,he,map_one,one_mul])))
  rw [← sub_eq_zero,hw.apply hσ Q,(lines i r).kernel, ← mask_eq_zero]
  exact hm
end Prize
end Jet
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

structure Lagoon (F k : Type*) [Field F] [Field k] where
  Res : F → k → Prop
  unique' : ∀ {x a b}, Res x a → Res x b → a = b
  one : Res 1 1
  sub' : ∀ {x y a b}, Res x a → Res y b → Res (x-y) (a-b)
  mul' : ∀ {x y a b}, Res x a → Res y b → Res (x*y) (a*b)
  huge_inv : ∀ {x}, (¬∃ a, Res x a) → Res x⁻¹ 0

namespace Lagoon

variable {F k : Type*} [Field F] [Field k] (v : Lagoon F k)

def Bdd (x : F) := ∃ a, v.Res x a

variable {x y u : F} {a b : k}

lemma zero : v.Res 0 0 := by simpa only [sub_self] using v.sub' v.one v.one

lemma transfer (h : x = y) (hx : v.Res x a) (hy : v.Res y b) : a = b :=
  v.unique' (h ▸ hx) hy

lemma huge_ne (h : ¬v.Bdd x) : x ≠ 0 := by rintro rfl; exact h ⟨_,v.zero⟩

namespace Res
variable {v}

lemma unique (h : v.Res x a) (h' : v.Res x b) : a = b := v.unique' h h'
lemma ne (h : v.Res x a) (ha : a ≠ 0) : x ≠ 0 := fun e => ha (v.transfer e h v.zero)
lemma bdd (h : v.Res x a) : v.Bdd x := ⟨_,h⟩

lemma sub (hx : v.Res x a) (hy : v.Res y b) : v.Res (x-y) (a-b) := v.sub' hx hy
lemma mul (hx : v.Res x a) (hy : v.Res y b) : v.Res (x*y) (a*b) := v.mul' hx hy

lemma neg (h : v.Res x a) : v.Res (-x) (-a) := by simpa only [zero_sub] using v.zero.sub h
lemma add (hx : v.Res x a) (hy : v.Res y b) : v.Res (x+y) (a+b) := by
  simpa only [sub_neg_eq_add] using hx.sub hy.neg

lemma pow (h : v.Res x a) (n : ℕ) : v.Res (x^n) (a^n) := by
  induction n with
  | zero => simpa using v.one
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma inv (h : v.Res x a) (ha : a ≠ 0) : v.Res x⁻¹ a⁻¹ := by
  have H : v.Bdd x⁻¹ := by
    by_contra hn; exact ha (h.unique (by simpa using v.huge_inv hn))
  obtain ⟨b,hb⟩ := H
  have hab := v.transfer (mul_inv_cancel₀ (h.ne ha)) (h.mul hb) v.one
  rwa [inv_eq_of_mul_eq_one_right hab]

lemma div (hx : v.Res x a) (hy : v.Res y b) (hb : b ≠ 0) : v.Res (x/y) (a/b) := by
  simpa only [div_eq_mul_inv] using hx.mul (hy.inv hb)

lemma small_mul (hx : v.Res x 0) (hy : v.Bdd y) : v.Res (x*y) 0 := by
  obtain ⟨_,h⟩ := hy; simpa using hx.mul h

lemma sum {ι : Type*} {s : Finset ι} {f : ι → F} {g : ι → k}
    (h : ∀ i ∈ s, v.Res (f i) (g i)) : v.Res (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Res

lemma natCast (n : ℕ) : v.Res n n := by
  induction n with
  | zero => simpa using v.zero
  | succ n ih => simpa using ih.add v.one

lemma ofNat (n : ℕ) [n.AtLeastTwo] : v.Res ofNat(n) ofNat(n) := v.natCast n

lemma bdd_zero : v.Bdd 0 := v.zero.bdd
lemma bdd_one : v.Bdd 1 := v.one.bdd
lemma bdd_natCast (n : ℕ) : v.Bdd n := (v.natCast n).bdd
lemma bdd_ofNat (n : ℕ) [n.AtLeastTwo] : v.Bdd ofNat(n) := (v.ofNat n).bdd

namespace Bdd
variable {v}

lemma add (hx : v.Bdd x) (hy : v.Bdd y) : v.Bdd (x+y) := by
  obtain ⟨_,hx⟩ := hx; obtain ⟨_,hy⟩ := hy; exact (hx.add hy).bdd

lemma mul (hx : v.Bdd x) (hy : v.Bdd y) : v.Bdd (x*y) := by
  obtain ⟨_,hx⟩ := hx; obtain ⟨_,hy⟩ := hy; exact (hx.mul hy).bdd

lemma sub (hx : v.Bdd x) (hy : v.Bdd y) : v.Bdd (x-y) := by
  obtain ⟨_,hx⟩ := hx; obtain ⟨_,hy⟩ := hy; exact (hx.sub hy).bdd

lemma neg (hx : v.Bdd x) : v.Bdd (-x) := by
  obtain ⟨_,hx⟩ := hx; exact hx.neg.bdd

lemma pow (hx : v.Bdd x) (n : ℕ) : v.Bdd (x^n) := by
  obtain ⟨_,hx⟩ := hx; exact (hx.pow n).bdd

lemma mul_small (hx : v.Bdd x) (hy : v.Res y 0) : v.Res (x*y) 0 :=
  mul_comm y x ▸ hy.small_mul hx

end Bdd

lemma quadratic (hx : v.Bdd x) (hy : v.Bdd y) (h : u^2 + x*u = y) : v.Bdd u := by
  by_contra hn
  have hu := v.huge_ne hn
  have hi := v.huge_inv hn
  have e : 1+x*u⁻¹ = y*u⁻¹*u⁻¹ := by rw [← h]; field_simp
  have H := v.transfer e (v.one.add (hx.mul_small hi)) ((hy.mul_small hi).small_mul hi.bdd)
  simp at H

lemma quadratic_small (hx : v.Res x 0) (hy : v.Res y 0) (h : u^2 + x*u = y) :
    v.Res u 0 := by
  obtain ⟨b,hb⟩ := v.quadratic hx.bdd hy.bdd h
  have : b = 0 := by simpa using v.transfer h ((hb.pow 2).add (hx.mul hb)) hy
  exact this ▸ hb







open WeierstrassCurve
variable {E : WeierstrassCurve F} {D : WeierstrassCurve k}


structure Coast (E : WeierstrassCurve F) (D : WeierstrassCurve k) : Prop where
  a₁ : v.Res E.a₁ D.a₁
  a₂ : v.Res E.a₂ D.a₂
  a₃ : v.Res E.a₃ D.a₃
  a₄ : v.Res E.a₄ D.a₄
  a₆ : v.Res E.a₆ D.a₆

namespace Coast
variable {v}

lemma of_map {R : Type*} [CommRing R] (A : WeierstrassCurve R)
    (f : R →+* F) (g : R →+* k) (h : ∀ x, v.Res (f x) (g x)) :
    v.Coast (A.map f) (A.map g) :=
  ⟨h _, h _, h _, h _, h _⟩

lemma equation (c : v.Coast E D) (he : E.toAffine.Equation x y)
    (hx : v.Res x a) (hy : v.Res y b) : D.toAffine.Equation a b := by
  cases c
  exact (Affine.equation_iff ..).mpr (v.transfer ((Affine.equation_iff ..).mp he)
    (by (focus with_reducible_and_instances (repeat' first | assumption | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.mul | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.add | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.pow | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.sub | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.neg | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.zero | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.one | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.natCast | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.ofNat))) (by (focus with_reducible_and_instances (repeat' first | assumption | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.mul | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.add | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.pow | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.sub | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.neg | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.zero | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.one | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.natCast | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.ofNat))))

lemma disc (c : v.Coast E D) : v.Res E.Δ D.Δ := by
  cases c
  have h₂ : v.Res E.b₂ D.b₂ := by unfold b₂; (focus with_reducible_and_instances (repeat' first | assumption | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.mul | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.add | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.pow | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.sub | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.neg | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.zero | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.one | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.natCast | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.ofNat))
  have h₄ : v.Res E.b₄ D.b₄ := by unfold b₄; (focus with_reducible_and_instances (repeat' first | assumption | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.mul | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.add | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.pow | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.sub | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.neg | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.zero | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.one | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.natCast | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.ofNat))
  have h₆ : v.Res E.b₆ D.b₆ := by unfold b₆; (focus with_reducible_and_instances (repeat' first | assumption | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.mul | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.add | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.pow | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.sub | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.neg | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.zero | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.one | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.natCast | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.ofNat))
  have h₈ : v.Res E.b₈ D.b₈ := by unfold b₈; (focus with_reducible_and_instances (repeat' first | assumption | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.mul | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.add | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.pow | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.sub | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.neg | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.zero | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.one | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.natCast | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.ofNat))
  unfold Δ
  (focus with_reducible_and_instances (repeat' first | assumption | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.mul | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.add | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.pow | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.sub | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.Res.neg | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.zero | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.one | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.natCast | apply OAI.NumberTheory.RankCircuits.XL.Reef.Lagoon.ofNat))

lemma elliptic (c : v.Coast E D) [D.IsElliptic] : E.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (c.disc.ne D.isUnit_Δ.ne_zero)⟩

end Coast
end Lagoon
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Specialization -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

namespace Lagoon

variable {F k : Type*} [Field F] [Field k] {v : Lagoon F k}

open WeierstrassCurve
variable {E : WeierstrassCurve F} {D : WeierstrassCurve k}

open Pt
variable {P Q : Pt E} {P' Q' : Pt D}


def Disk (v : Lagoon F k) (P : Pt E) : Prop := P ≠ 0 → ¬v.Bdd P.x


structure Wet (v : Lagoon F k) (P : Pt E) (a b : k) : Prop where
  ne : P ≠ 0
  x : v.Res P.x a
  y : v.Res P.y b


def Spec (v : Lagoon F k) (P : Pt E) (P' : Pt D) : Prop :=
  (P' = 0 ∧ v.Disk P) ∨ (P' ≠ 0 ∧ v.Wet P P'.x P'.y)

lemma disk_zero (v : Lagoon F k) : v.Disk (0 : Pt E) := by simp [Disk]
lemma disk_neg : v.Disk (-P) ↔ v.Disk P := by simp [Disk]
lemma Disk.neg (h : v.Disk P) : v.Disk (-P) := disk_neg.mpr h

lemma not_disk : ¬v.Disk P ↔ P ≠ 0 ∧ v.Bdd P.x := by simp [Disk]

lemma Wet.not_disk {a b} (h : v.Wet P a b) : ¬v.Disk P := fun hd => hd h.ne h.x.bdd

lemma spec_zero_iff : v.Spec P (0 : Pt D) ↔ v.Disk P := by simp [Spec]

lemma spec_zero (v : Lagoon F k) : v.Spec (0 : Pt E) (0 : Pt D) :=
  spec_zero_iff.mpr v.disk_zero

lemma Spec.wet (h : v.Spec P P') (hp : P' ≠ 0) : v.Wet P P'.x P'.y :=
  (h.resolve_left fun hz => hp hz.1).2

lemma Spec.unique (h : v.Spec P P') (h' : v.Spec P Q') : P' = Q' := by
  rcases h with ⟨rfl,hd⟩ | ⟨hp,hp'⟩ <;> rcases h' with ⟨rfl,hd⟩ | ⟨hq,hq'⟩
  · rfl
  · exact (hq'.not_disk hd).elim
  · exact (hp'.not_disk hd).elim
  · exact eq_of_xy hp hq (hp'.x.unique hq'.x) (hp'.y.unique hq'.y)

lemma Spec.zero_iff (h : v.Spec P P') : P' = 0 ↔ v.Disk P :=
  ⟨fun he => spec_zero_iff.mp (he ▸ h), fun hd => h.unique (spec_zero_iff.mpr hd)⟩

namespace Coast
variable (c : v.Coast E D)
include c

lemma y_bdd (hp : v.Bdd P.x) : v.Bdd P.y := by
  by_cases hz : P = 0
  · rw [hz,y_zero]; exact v.bdd_zero
  refine v.quadratic ((c.a₁.bdd.mul hp).add c.a₃.bdd)
    ((((hp.pow 3).add (c.a₂.bdd.mul (hp.pow 2))).add (c.a₄.bdd.mul hp)).add c.a₆.bdd) ?_
  linear_combination eqn hz

lemma exists_wet (h : ¬v.Disk P) : ∃ a b, v.Wet P a b := by
  obtain ⟨hp,hx⟩ := not_disk.mp h
  obtain ⟨b,hy⟩ := c.y_bdd hx
  obtain ⟨a,hx⟩ := hx
  exact ⟨a,b,hp,hx,hy⟩

lemma equation_wet {a b} (h : v.Wet P a b) : D.toAffine.Equation a b :=
  c.equation (ns h.ne).1 h.x h.y

lemma exists_spec [D.IsElliptic] (P : Pt E) : ∃ P' : Pt D, v.Spec P P' := by
  by_cases hd : v.Disk P
  · exact ⟨_,spec_zero_iff.mpr hd⟩
  obtain ⟨a,b,h⟩ := c.exists_wet hd
  have hns := Affine.equation_iff_nonsingular.mp (c.equation_wet h)
  exact ⟨ofNS hns,.inr ⟨ofNS_ne hns,h⟩⟩

lemma spec_neg (h : v.Spec P P') : v.Spec (-P) (-P') := by
  rcases h with ⟨rfl,h⟩ | ⟨hp,h⟩
  · rw [neg_zero]; exact spec_zero_iff.mpr h.neg
  · refine .inr ⟨neg_ne_zero.mpr hp, neg_ne_zero.mpr h.ne, by simpa using h.x, ?_⟩
    rw [y_neg h.ne, y_neg hp]
    exact (h.y.neg.sub (c.a₁.mul h.x)).sub c.a₃

lemma slope_bdd {m} (h : Chord P Q m) (hp : v.Bdd P.x) (hq : v.Bdd Q.x)
    (ha : v.Bdd (P+Q).x) : v.Bdd m :=
  v.quadratic c.a₁.bdd (((c.a₂.bdd.add hp).add hq).add ha) (by rw [h.x_add]; ring)

omit c in
private lemma mul_forces_small {m x : F} (hm : ¬v.Bdd m) (hx : v.Bdd (m*x)) :
    v.Res x 0 := by
  have h := (v.huge_inv hm).small_mul hx
  rwa [inv_mul_cancel_left₀ (v.huge_ne hm)] at h



lemma wet_close {a b} (hp : v.Wet P a b) (hq : ¬v.Disk Q)
    (hd : v.Disk (P-Q)) : v.Wet Q a b := by
  by_cases he : P = Q
  · exact he ▸ hp
  rw [sub_eq_add_neg] at hd
  obtain ⟨hq, hx⟩ := not_disk.mp hq
  have hx' : v.Bdd (-Q).x := by rwa [x_neg]
  obtain ⟨m,h⟩ := exists_chord hp.ne (neg_ne_zero.mpr hq)
    (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr he)
  have hm : ¬v.Bdd m := by
    intro hm
    apply hd h.ne
    rw [h.x_add]
    exact ((((hm.pow 2).add (c.a₁.bdd.mul hm)).sub c.a₂.bdd).sub hp.x.bdd).sub hx'
  refine ⟨hq,?_,?_⟩
  · have hh : v.Res (P.x-(-Q).x) 0 :=
      mul_forces_small hm (by rw [h.through]; exact hp.y.bdd.sub (c.y_bdd hx'))
    simpa using hp.x.sub hh
  · have hh : v.Res (P.y-Q.y) 0 := by
      refine mul_forces_small hm ?_
      have ee : P.y-Q.y = (-Q).y + P.y + E.a₁*(-Q).x + E.a₃ := by
        rw [y_neg hq, x_neg]; ring
      rw [ee, h.symm.cross]
      have hx := hp.x.bdd
      have hy := hp.y.bdd
      have h1 := c.a₁.bdd; have h2 := c.a₂.bdd; have h4 := c.a₄.bdd
      (focus with_reducible_and_instances (repeat' first | assumption | apply Bdd.mul | apply Bdd.add | apply Bdd.pow | apply Bdd.sub | apply Bdd.neg | apply bdd_zero | apply bdd_one | apply bdd_natCast | apply bdd_ofNat))
    simpa using hp.y.sub hh

lemma dx_bdd (hx : v.Bdd P.x) : v.Bdd P.dx :=
  ((((v.bdd_ofNat 3).mul (hx.pow 2)).add (((v.bdd_ofNat 2).mul c.a₂.bdd).mul hx)).add
    c.a₄.bdd).sub (c.a₁.bdd.mul (c.y_bdd hx))

lemma dy_bdd (hx : v.Bdd P.x) : v.Bdd P.dy :=
  (((v.bdd_ofNat 2).mul (c.y_bdd hx)).add (c.a₁.bdd.mul hx)).add c.a₃.bdd

lemma away_add (hp : ¬v.Disk P) (hq : v.Disk Q) : ¬v.Disk (P+Q) := by
  by_cases hz : Q = 0
  · rwa [hz, add_zero]
  have ha : P + Q ≠ 0 := fun he => hp ((add_eq_zero_iff_eq_neg.mp he).symm ▸ hq.neg)

  
  obtain ⟨hp,hx⟩ := not_disk.mp hp
  obtain ⟨m,h⟩ := exists_chord hp hz ha
  let t := (P.x-Q.x)⁻¹
  have hr : ¬v.Bdd (P.x-Q.x) :=
    fun hb => hq hz (by simpa using hx.sub hb)
  have ht : v.Bdd t := (v.huge_inv hr).bdd
  have tr : t*(P.x-Q.x) = 1 := inv_mul_cancel₀ (v.huge_ne hr)
  have ez : (P+Q).x = P.x-P.dx*t + (m*t)*P.dy := by
    linear_combination -t*h.derivative + (P.x-(P+Q).x)*tr
  have hd := c.dx_bdd hx; have he := c.dy_bdd hx
  have hm : v.Bdd (m*t) := by
    have h1 := c.a₁.bdd; have h2 := c.a₂.bdd
    apply v.quadratic (x := (E.a₁-P.dy*t)*t)
      (y := ((E.a₂+3*P.x-P.dx*t)*t-1)*t) (by (focus with_reducible_and_instances (repeat' first | assumption | apply Bdd.mul | apply Bdd.add | apply Bdd.pow | apply Bdd.sub | apply Bdd.neg | apply bdd_zero | apply bdd_one | apply bdd_natCast | apply bdd_ofNat))) (by (focus with_reducible_and_instances (repeat' first | assumption | apply Bdd.mul | apply Bdd.add | apply Bdd.pow | apply Bdd.sub | apply Bdd.neg | apply bdd_zero | apply bdd_one | apply bdd_natCast | apply bdd_ofNat)))
    linear_combination t^2 * (ez - h.x_add) - t * tr
  exact not_disk.mpr ⟨ha, by rw [ez]; (focus with_reducible_and_instances (repeat' first | assumption | apply Bdd.mul | apply Bdd.add | apply Bdd.pow | apply Bdd.sub | apply Bdd.neg | apply bdd_zero | apply bdd_one | apply bdd_natCast | apply bdd_ofNat))⟩

lemma disk_add (hp : v.Disk P) (hq : v.Disk Q) : v.Disk (P+Q) := by
  by_contra ha
  apply c.away_add ha hq.neg
  simpa using hp

lemma wet_add_disk {a b} (hp : v.Wet P a b) (hq : v.Disk Q) : v.Wet (P+Q) a b :=
  c.wet_close hp (c.away_add hp.not_disk hq) (by simpa using hq.neg)

lemma slope_res {m m'} (hp : P' ≠ 0) (hq : Q' ≠ 0)
    (hP : v.Wet P P'.x P'.y) (hQ : v.Wet Q Q'.x Q'.y)
    (h : Chord P Q m) (hm : v.Res m m') : Chord P' Q' m' := by
  cases c; cases hP; cases hQ
  exact ⟨hp,hq,v.transfer h.through (by (focus with_reducible_and_instances (repeat' first | assumption | apply Res.mul | apply Res.add | apply Res.pow | apply Res.sub | apply Res.neg | apply zero | apply one | apply natCast | apply ofNat))) (by (focus with_reducible_and_instances (repeat' first | assumption | apply Res.mul | apply Res.add | apply Res.pow | apply Res.sub | apply Res.neg | apply zero | apply one | apply natCast | apply ofNat))),
    v.transfer h.cross (by (focus with_reducible_and_instances (repeat' first | assumption | apply Res.mul | apply Res.add | apply Res.pow | apply Res.sub | apply Res.neg | apply zero | apply one | apply natCast | apply ofNat))) (by (focus with_reducible_and_instances (repeat' first | assumption | apply Res.mul | apply Res.add | apply Res.pow | apply Res.sub | apply Res.neg | apply zero | apply one | apply natCast | apply ofNat)))⟩

lemma spec_add (hp : v.Spec P P') (hq : v.Spec Q Q') : v.Spec (P+Q) (P'+Q') := by
  rcases hp with ⟨rfl,hP⟩ | ⟨hp,hP⟩ <;> rcases hq with ⟨rfl,hQ⟩ | ⟨hq,hQ⟩
  · rw [zero_add]; exact spec_zero_iff.mpr (c.disk_add hP hQ)
  · rw [zero_add, add_comm]; exact .inr ⟨hq,c.wet_add_disk hQ hP⟩
  · rw [add_zero]; exact .inr ⟨hp,c.wet_add_disk hP hQ⟩
  · by_cases hd : v.Disk (P+Q)
    · refine .inl ⟨add_eq_zero_iff_eq_neg.mpr ?_,hd⟩
      have h : v.Spec (-Q) P' :=
        .inr ⟨hp,c.wet_close hP (disk_neg.not.mpr hQ.not_disk) (by simpa using hd)⟩
      exact h.unique (c.spec_neg (.inr ⟨hq,hQ⟩))
    · obtain ⟨ha,hb⟩ := not_disk.mp hd
      obtain ⟨m,h⟩ := exists_chord hP.ne hQ.ne ha
      obtain ⟨m',hm⟩ := c.slope_bdd h hP.x.bdd hQ.x.bdd hb
      have h' := c.slope_res hp hq hP hQ h hm
      cases c; cases hP; cases hQ
      have hx : v.Res (P+Q).x (P'+Q').x := by rw [h.x_add, h'.x_add]; (focus with_reducible_and_instances (repeat' first | assumption | apply Res.mul | apply Res.add | apply Res.pow | apply Res.sub | apply Res.neg | apply zero | apply one | apply natCast | apply ofNat))
      exact .inr ⟨h'.ne,ha,hx,by rw [h.y_add, h'.y_add]; (focus with_reducible_and_instances (repeat' first | assumption | apply Res.mul | apply Res.add | apply Res.pow | apply Res.sub | apply Res.neg | apply zero | apply one | apply natCast | apply ofNat))⟩

lemma spec_sub (hp : v.Spec P P') (hq : v.Spec Q Q') : v.Spec (P-Q) (P'-Q') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact c.spec_add hp (c.spec_neg hq)

lemma spec_nsmul (hp : v.Spec P P') (n : ℕ) : v.Spec (n • P) (n • P') := by
  induction n with
  | zero => rw [zero_smul, zero_smul]; exact v.spec_zero
  | succ n ih => rw [succ_nsmul, succ_nsmul]; exact c.spec_add ih hp

def shore : AddSubgroup (Pt E) where
        carrier := {P | ∃ P' : Pt D, v.Spec P P'}
        zero_mem' := ⟨_,v.spec_zero⟩
  /- -/ add_mem' := by rintro _ _ ⟨_,hp⟩ ⟨_,hq⟩; exact ⟨_,c.spec_add hp hq⟩
        neg_mem' := by rintro _ ⟨_,hp⟩; exact ⟨_,c.spec_neg hp⟩

lemma mem_shore : P ∈ c.shore ↔ ∃ P' : Pt D, v.Spec P P' := Iff.rfl

variable [D.IsElliptic]


def reduce : Pt E →+ Pt D where
  toFun P := (c.exists_spec P).choose
  map_zero' := (c.exists_spec 0).choose_spec.unique v.spec_zero
  map_add' P Q := (c.exists_spec _).choose_spec.unique
    (c.spec_add (c.exists_spec P).choose_spec (c.exists_spec Q).choose_spec)

lemma spec_reduce (P : Pt E) : v.Spec P (c.reduce P) := (c.exists_spec P).choose_spec

end Coast

lemma Spec.map (h : v.Spec P P')
    {L k' : Type*} [Field L] [Field k'] {B : WeierstrassCurve L} {B' : WeierstrassCurve k'}
    {w : Lagoon L k'}
    (f : F →+* L) (hf : E.map f = B) (g : k →+* k') (hg : D.map g = B')
    (hw : ∀ {x a}, v.Res x a → w.Res (f x) (g a)) :
    w.Spec (Pt.map f hf P) (Pt.map g hg P') := by
  rcases h with ⟨rfl,hp⟩ | ⟨hp,h⟩
  · rw [map_zero, spec_zero_iff]
    intro h
    have hh := hp ((Pt.map_eq_zero ..).not.mp h)
    have hi := hw (v.huge_inv hh)
    rw [map_zero] at hi
    rw [x_map]
    intro hx
    have e := hx.mul_small hi
    rw [← map_mul, mul_inv_cancel₀ (v.huge_ne hh), map_one] at e
    exact one_ne_zero (w.one.unique e)
  · refine .inr ⟨Pt.map_ne_zero _ _ hp,Pt.map_ne_zero _ _ h.ne,?_,?_⟩
    · rw [x_map, x_map]; exact hw h.x
    · rw [y_map, y_map]; exact hw h.y

end Lagoon
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Hinge -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {F : Type*} [Field F] {E : WeierstrassCurve F}

variable {P Q : Pt E}


open Pt

structure Hinge (E : WeierstrassCurve F) : Prop where
  a₃ : E.a₃ = 0
  a₄ : E.a₄ = 0
  a₆ : E.a₆ = 0

def Root (E : WeierstrassCurve F) (α : F) : Prop := α^2 + E.a₁*α - E.a₂ = 0

namespace Hinge
variable {x y α : F}

def ray (P : Pt E) : F := P.y / P.x
def dial (α : F) (P : Pt E) : F := P.x / (P.y - α*P.x)
def char (α : F) (P : Pt E) : F := 1 + (2*α+E.a₁)*dial α P

@[simp] lemma dial_zero (α : F) : dial α (0 : Pt E) = 0 := by simp [dial]
@[simp] lemma char_zero (α : F) : char α (0 : Pt E) = 1 := by simp [char]

variable (s : Hinge E)
include s

lemma singular : ¬E.toAffine.Nonsingular 0 0 := by
  simp [toAffine, Affine.nonsingular_zero, s.a₃, s.a₄]

lemma eqn_hinge (he : E.toAffine.Equation x y) :
    y^2 + E.a₁*x*y = x^3 + E.a₂*x^2 := by
  simpa [toAffine,s.a₃,s.a₄,s.a₆] using (Affine.equation_iff ..).mp he

lemma y_zero (he : E.toAffine.Equation x y) (hx : x = 0) : y = 0 := by
  simpa [hx] using s.eqn_hinge he

lemma smooth (he : E.toAffine.Equation x y) (hx : x ≠ 0) :
    E.toAffine.Nonsingular x y := by
  refine (Affine.nonsingular_iff' ..).mpr ⟨he,?_⟩
  simp only [toAffine,s.a₃,s.a₄]
  by_contra! hn
  apply pow_ne_zero 3 hx
  linear_combination -x*hn.1 - y*hn.2 + 2*s.eqn_hinge he

lemma x_ne (hp : P ≠ 0) : P.x ≠ 0 := by
  intro h
  apply s.singular
  simpa only [h,s.y_zero (ns hp).1 h] using ns hp

lemma y_ray (hp : P ≠ 0) : P.y = ray P * P.x := (div_mul_cancel₀ _ (s.x_ne hp)).symm

lemma x_ray (hp : P ≠ 0) : P.x = ray P^2 + E.a₁*ray P - E.a₂ := by
  have he := s.eqn_hinge (ns hp).1
  rw [s.y_ray hp] at he
  apply mul_right_cancel₀ (pow_ne_zero 2 (s.x_ne hp))
  linear_combination -he

lemma chord_ray {m} (h : Chord P Q m) :
    (ray P + ray Q + E.a₁) * (m - ray P) = Q.x := by
  have hc := h.cross
  have ht := h.through
  rw [s.y_ray h.left, s.y_ray h.right] at hc ht
  rw [s.a₃,s.a₄] at hc
  apply mul_right_cancel₀ (s.x_ne h.left)
  linear_combination hc + ray Q * ht + P.x * s.x_ray h.left + Q.x * s.x_ray h.right

lemma ray_add {m} (h : Chord P Q m) : ray (P+Q) = ray P + ray Q - m := by
  have hx : (P+Q).x = (m - ray P)*(m - ray Q) := by
    linear_combination h.x_add + s.chord_ray h - s.x_ray h.left
  apply mul_right_cancel₀ (s.x_ne h.ne)
  rw [← s.y_ray h.ne, h.y_add, hx, s.y_ray h.left, s.a₃]
  linear_combination (ray P-m) * s.chord_ray h.symm

lemma ray_neg (hp : P ≠ 0) : ray (-P) = -ray P - E.a₁ := by
  apply mul_right_cancel₀ (s.x_ne (neg_ne_zero.mpr hp))
  rw [← s.y_ray (neg_ne_zero.mpr hp), y_neg hp, x_neg, s.y_ray hp, s.a₃]; ring

lemma dial_eq (α : F) (hp : P ≠ 0) : dial α P = (ray P - α)⁻¹ := by
  rw [dial, s.y_ray hp, ← sub_mul, div_mul_eq_div_div_swap, div_self (s.x_ne hp), one_div]

variable (hα : Root E α)
include hα

lemma ray_sub_ne (hp : P ≠ 0) : ray P - α ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  apply s.x_ne hp
  rw [s.x_ray hp,h]
  exact hα

lemma dial_ne (hp : P ≠ 0) : dial α P ≠ 0 := by
  rw [s.dial_eq _ hp]
  exact inv_ne_zero (s.ray_sub_ne hα hp)

lemma dial_add (P Q : Pt E) :
    dial α (P+Q) = dial α P + dial α Q + (2*α+E.a₁)*dial α P*dial α Q := by
  by_cases hp : P = 0
  · simp [hp]
  by_cases hq : Q = 0
  · simp [hq]
  rw [s.dial_eq _ hp, s.dial_eq _ hq]
  have hu := s.ray_sub_ne hα hp
  have hv := s.ray_sub_ne hα hq
  symm
  calc
    _ = (ray P + ray Q + E.a₁) / ((ray P-α)*(ray Q-α)) := by field_simp; ring
    _ = _ := by
      by_cases ha : P+Q = 0
      · rw [ha,dial_zero,add_eq_zero_iff_eq_neg.mp ha, s.ray_neg hq]
        ring
      obtain ⟨m,h⟩ := exists_chord hp hq ha
      rw [s.dial_eq _ ha, ← one_div, div_eq_div_iff (mul_ne_zero hu hv) (s.ray_sub_ne hα ha),
        s.ray_add h]
      unfold Root at hα
      linear_combination -s.chord_ray h - s.x_ray hq - hα

lemma cusp (hc : 2*α+E.a₁ = 0) {n : ℕ} (hn : (n:F) ≠ 0)
    (h : n • P = 0) : P = 0 := by
  by_contra hp
  have hd (m : ℕ) : dial α (m • P) = m * dial α P := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, s.dial_add hα, hc, ih, Nat.cast_succ]; ring
  apply mul_ne_zero hn (s.dial_ne hα hp)
  rw [← hd,h,dial_zero]

lemma char_add (P Q : Pt E) : char α (P+Q) = char α P * char α Q := by
  unfold char
  rw [s.dial_add hα]
  ring

lemma char_injective (hn : 2*α+E.a₁ ≠ 0) : Function.Injective (char α : Pt E → F) := by
  intro P Q h
  apply sub_eq_zero.mp
  by_contra hp
  have he : char α (P-Q) = 1 := by
    rw [sub_eq_add_neg,s.char_add hα,h,← s.char_add hα,add_neg_cancel,char_zero]
  unfold char at he
  exact mul_ne_zero hn (s.dial_ne hα hp) (by linear_combination he)

lemma char_nsmul (P : Pt E) (n : ℕ) : char α (n • P) = char α P ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul,s.char_add hα,ih,pow_succ]

omit hα in
lemma char_swap (P : Pt E) : char (-α-E.a₁) P = char α (-P) := by
  by_cases hp : P = 0
  · simp [hp]
  unfold char
  rw [s.dial_eq _ hp, s.dial_eq _ (neg_ne_zero.mpr hp), s.ray_neg hp,
    show -ray P-E.a₁-α = -(ray P - (-α-E.a₁)) by ring, inv_neg]
  ring

omit s hα in
lemma char_map {B : WeierstrassCurve F} (f : F →+* F) (hf : E.map f = B)
    (P : Pt E) : char (f α) (Pt.map f hf P) = f (char α P) := by
  subst B
  simp [char,dial,map_ofNat]

lemma froben_split (hn : 2*α+E.a₁ ≠ 0) (f : F →+* F) (hf : E.map f = E)
    {q : ℕ} (hq : ∀ x, f x = x^q) (hs : f α = α) (P : Pt E) :
    Pt.map f hf P = q • P := by
  apply s.char_injective hα hn
  rw [s.char_nsmul hα, ← hq, ← char_map _ hf, hs]

lemma froben_nonsplit (hn : 2*α+E.a₁ ≠ 0) (f : F →+* F) (hf : E.map f = E)
    {q : ℕ} (hq : ∀ x, f x = x^q) (hs : f α = -α-E.a₁) (P : Pt E) :
    Pt.map f hf P = -(q • P) := by
  rw [← neg_eq_iff_eq_neg]
  apply s.char_injective hα hn
  rw [s.char_nsmul hα, ← hq, ← char_map _ hf, hs, s.char_swap]

end Hinge
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Reduction -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {F : Type*} [Field F] {E : WeierstrassCurve F}

def shrink (u : Fˣ) : VariableChange F := ⟨u,0,0,0⟩

lemma shrink_eq (u : Fˣ) (E : WeierstrassCurve F) :
    shrink u • E = ⟨(u:F)⁻¹*E.a₁,(u:F)⁻¹^2*E.a₂,(u:F)⁻¹^3*E.a₃,
      (u:F)⁻¹^4*E.a₄,(u:F)⁻¹^6*E.a₆⟩ := by
  simp [shrink, variableChange_def]

namespace Lagoon

variable {k : Type*} [Field k] {v : Lagoon F k} {D : WeierstrassCurve k}
variable {P Q : Pt E} {P' Q' : Pt D} {n : ℕ}

open Pt

namespace Coast
variable (c : v.Coast E D)
include c

private lemma radius (hp : P ≠ 0) (hd : v.Disk P) :
    ∃ u : Fˣ, v.Res (u:F)⁻¹ 0 ∧ v.Res (P.x / (u:F)^2) 1 := by
  
  have hx := hd hp
  have hx0 := v.huge_ne hx
  let a := E.a₁ + E.a₃*P.x⁻¹
  let b := E.a₂ + E.a₄*P.x⁻¹ + E.a₆*P.x⁻¹^2
  let r := P.y / P.x
  have eq : P.x = r^2 + a*r - b := by
    unfold r a b
    field_simp
    linear_combination -(eqn hp)
  have hi := (v.huge_inv hx).bdd
  have ha : v.Bdd a := c.a₁.bdd.add (c.a₃.bdd.mul hi)
  have hb : v.Bdd b := (c.a₂.bdd.add (c.a₄.bdd.mul hi)).add (c.a₆.bdd.mul (hi.pow 2))
  have hr : ¬v.Bdd r := by
    intro h; apply hx; rw [eq]; exact ((h.pow 2).add (ha.mul h)).sub hb
  have h0 := v.huge_ne hr
  have ht := v.huge_inv hr
  refine ⟨Units.mk0 r h0,ht,?_⟩
  change v.Res (P.x / r^2) 1
  have : P.x / r^2 = 1 + a*r⁻¹ - b*r⁻¹*r⁻¹ := by rw [eq]; field_simp
  rw [this]
  simpa using (v.one.add (ha.mul_small ht)).sub ((hb.mul ht.bdd).mul_small ht)

lemma spec_torsion (h : v.Spec P P') (ht : n • P = 0) : n • P' = 0 :=
  (c.spec_nsmul h n).unique (by rw [ht]; exact v.spec_zero)

lemma disk_torsion [E.IsElliptic] (hn : (n : k) ≠ 0) (ht : n • P = 0)
    (hd : v.Disk P) : P = 0 := by
  by_contra hp
  obtain ⟨u,hu,hx⟩ := c.radius hp hd
  let C : WeierstrassCurve k := ⟨0,0,0,0,0⟩
  have c' : v.Coast (shrink u • E) C := by
    rw [shrink_eq]
    refine ⟨hu.small_mul c.a₁.bdd,?_,?_,?_,?_⟩
    · simpa [C] using (hu.pow 2).mul c.a₂
    · simpa [C] using (hu.pow 3).mul c.a₃
    · simpa [C] using (hu.pow 4).mul c.a₄
    · simpa [C] using (hu.pow 6).mul c.a₆

  let P' := Pt.change (shrink u) rfl P
  have hx' : v.Res P'.x 1 := by
    unfold P'
    rw [x_change _ _ hp]
    simpa [shrink] using hx
  obtain ⟨b,hb⟩ := c'.y_bdd hx'.bdd
  have hw : v.Wet P' 1 b := ⟨by simpa [P'] using hp, hx', hb⟩

  have s : Hinge C := ⟨rfl,rfl,rfl⟩
  have ns := s.smooth (c'.equation_wet hw) one_ne_zero
  have hs : v.Spec P' (ofNS ns) := .inr ⟨ofNS_ne _, hw⟩
  have ht' := c'.spec_torsion hs (n := n) (by dsimp [P']; rw [← map_nsmul, ht, map_zero])
  exact ofNS_ne _ (s.cusp (α := 0) (by simp [Root,C]) (by simp [C]) hn ht')

lemma spec_inj [E.IsElliptic] (hn : (n : k) ≠ 0)
    (tp : n • P = 0) (tq : n • Q = 0) (hp : v.Spec P P') (hq : v.Spec Q P') : P = Q :=
  sub_eq_zero.mp (c.disk_torsion hn (by rw [smul_sub, tp, tq, sub_self])
    ((c.spec_sub hp hq).zero_iff.mp (sub_self _)))

variable [D.IsElliptic]

lemma reduce_inj (hn : (n : k) ≠ 0) (tp : n • P = 0) (tq : n • Q = 0)
    (h : c.reduce P = c.reduce Q) : P = Q := by
  let := c.elliptic
  exact c.spec_inj hn tp tq (c.spec_reduce P) (by rw [h]; exact c.spec_reduce Q)

lemma reduce_ne (hn : (n : k) ≠ 0) (tp : n • P = 0) (hp : P ≠ 0) : c.reduce P ≠ 0 :=
  fun h => hp (c.reduce_inj hn tp (smul_zero _) (by rw [map_zero,h]))

lemma reduce_xy (hn : (n : k) ≠ 0) (tp : n • P = 0) :
    v.Res P.x (c.reduce P).x ∧ v.Res P.y (c.reduce P).y := by
  by_cases hp : P = 0
  · simp only [hp,map_zero,x_zero,y_zero]; exact ⟨v.zero,v.zero⟩
  have hw := (c.spec_reduce P).wet (c.reduce_ne hn tp hp)
  exact ⟨hw.x,hw.y⟩

lemma reduce_map
    {L k' : Type*} [Field L] [Field k'] {B : WeierstrassCurve L} {B' : WeierstrassCurve k'}
    {w : Lagoon L k'} (d : w.Coast B B') [B'.IsElliptic]
    (f : F →+* L) (hf : E.map f = B) (g : k →+* k') (hg : D.map g = B')
    (hw : ∀ {x a}, v.Res x a → w.Res (f x) (g a)) (P : Pt E) :
    d.reduce (Pt.map f hf P) = Pt.map g hg (c.reduce P) :=
  (d.spec_reduce _).unique ((c.spec_reduce P).map f hf g hg hw)

end Coast
end Lagoon
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Draw -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
namespace Jet

variable {p : Nat.Primes} {k : ℕ}

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {W : GRep p}
variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
variable [Geometry] (i : QB →+* L) (r : Realization E W)

variable {K : Type} [Field K] [CharZero K] (j : QB →+* K) (d : Lagoon L K)

omit [IsAlgClosed L] in
private lemma x_separates (P : Harbor E L) (hd : ∀ z, d.Res (i z) (j z)) (p : Nat.Primes) (k : ℕ) :
    ∃ (A : Harbor E QB) (u : Fleet p k P → K), Function.Injective u ∧
      ∀ Q, d.Res (Q.val + Pt.act i A).x (u Q) := by
  have cc := Lagoon.Coast.of_map (spread E QB) i j hd
  rw [spread_map,spread_map] at cc
  have hc (A : Harbor E QB) : cc.reduce (Pt.act i A) = Pt.act j A := by
    by_cases h : A = 0
    · simp [h]
    refine (cc.spec_reduce _).unique (.inr ⟨by simpa,by simpa,?_,?_⟩)
    · simp [hd]
    · simp [hd]
  
  obtain ⟨B,hB⟩ : ∃ B : Harbor E QB, cc.reduce P + cc.reduce P + Pt.act j B ≠ 0 := by
    by_contra! h
    have he (B) : Pt.act j B = Pt.act j 0 :=
/- -/ add_left_cancel ((h B).trans (h 0).symm)
    have := (Geometry.fibrous (spread E QB)).infinite
    obtain ⟨B,hB⟩ := exists_ne (0 : Harbor E QB)
    exact hB (Pt.act_injective j (he B))
  obtain ⟨A,hA⟩ := (Geometry.fibrous _).divide (NeZero.ne (2*p.val^k)) B
  let J (Q : Fleet p k P) := cc.reduce (Q.val + Pt.act i A)
  have hnon (Q R : Fleet p k P) : J Q + J R ≠ 0 := by
    intro he
    replace he := congrArg ((p.val^k : ℕ) • ·) he
    unfold J at he
    rw [smul_zero,map_add,map_add,hc,add_add_add_comm,← two_smul ℕ,
      smul_add,smul_add,← map_nsmul,← map_nsmul cc.reduce,Q.prop,R.prop,
      smul_comm (p.val^k : ℕ) (2 : ℕ),← mul_smul,← map_nsmul,hA] at he
    exact hB he
  have hn (Q) : J Q ≠ 0 := fun he => hnon Q Q (by rw [he,add_zero])
  refine ⟨A,fun Q => (J Q).x,?_, fun Q => ((cc.spec_reduce _).wet (hn Q)).x⟩
  intro Q R hx
  have hqr := ((Pt.x_eq_iff (hn Q) (hn R)).mp hx).resolve_right
    (fun he => hnon Q R (by rw [he,neg_add_cancel]))
  unfold J at hqr
  rw [map_add,map_add,add_left_inj] at hqr
  refine Subtype.ext (sub_eq_zero.mp (by_contradiction fun h => ?_))
  exact cc.reduce_ne (Nat.cast_ne_zero.mpr (NeZero.ne (p.val^k)))
    (by rw [smul_sub,Q.prop,R.prop,sub_self]) h (by rw [map_sub,hqr,sub_self])

omit [Geometry] [CharZero K] in
private lemma draw_exp {T : Type} [Fintype T] {u : T → K} (hu : Function.Injective u)
    (f : T → K) (b : T) (hb : f b ≠ 0) :
    ∃ m : ℕ, ∑ Q, f Q * u Q ^ m ≠ 0 := by
  by_contra! h
  let e := (Fintype.equivFin T).symm
  have hc : f ∘ e = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hu.comp e.injective)
    (fun m => (e.sum_comp (fun t => f t * u t ^ (m : ℕ))).trans (h m))
  exact hb (by simpa using congrFun hc (e.symm b))

lemma draw (P : Harbor E L) (k) (v : Lane p) (hd : ∀ z, d.Res (i z) (j z)) :
    ∃ U a, Prize i r P k v U ∧ d.Res U a ∧ a ≠ 0 := by
  have : Finite (Fleet p k P) := (Geometry.fibrous _).finite (NeZero.ne _) _
  let := Fintype.ofFinite (Fleet p k P)
  obtain ⟨A,u,hu,hx⟩ := x_separates i j d P hd p k
  obtain ⟨B⟩ := fleet_nonempty p k P
  choose z hz using gap i r B
  let f Q := token k v (z Q)
  obtain ⟨m,hm⟩ := draw_exp hu (fun Q => j (f Q)) B ((map_ne_zero _).mpr (token_ne _ _ _))
  let U := ∑ Q, i (f Q) * (Q.val + Pt.act i A).x ^ m
  have hU : d.Res U (∑ Q, j (f Q) * u Q ^ m) :=
    Lagoon.Res.sum (fun Q _ => (hd _).mul ((hx Q).pow m))
  refine ⟨U,_,⟨hU.ne hm,fun σ hσ hp w hw => ?_⟩,hU,hm⟩
  let s : Fleet p k P → Fleet p k P := fun Q =>
    ⟨Pt.act σ Q.val, by rw [← map_nsmul,Q.prop,hp]⟩
  have hs : Function.Bijective s := Finite.injective_iff_bijective.mp
    (fun _ _ e => Subtype.ext (Pt.act_injective σ (congrArg Subtype.val e)))
  have hA : Pt.act σ (Pt.act i A) = Pt.act i A := by
    rw [Pt.act_act, show σ.comp i = i from RingHom.ext hσ]
  dsimp only [U]
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_bijective s hs _ _ (fun Q => ?_)
  have he : mask p k (z Q) = mask p k (w + z (s Q)) := by
    rw [← (lines i r).node_eq, map_add,hz,hz,← hw.apply hσ Q]
    dsimp [s]
    abel
  have hf : f Q = token k v w * f (s Q) := (token_congr he).trans (token_add ..)
  rw [map_mul,map_pow,hσ,hf,map_mul,mul_assoc,← Pt.x_act,map_add,hA]

lemma prize_exists (P : Harbor E L) (k) (v : Lane p) : ∃ U, Prize i r P k v U := by
  let d : Lagoon L L := {
    Res := Eq
    unique' := fun e e' => e.symm.trans e'
    one := rfl
    sub' := fun e e' => by rw [e,e']
    mul' := fun e e' => by rw [e,e']
    huge_inv := fun h => (h ⟨_,rfl⟩).elim
  }
  obtain ⟨U,_,h,_⟩ := draw i r i d P k v (fun _ => rfl)
  exact ⟨U,h⟩
end Jet
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Estuary -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

namespace Estuary

open IsLocalRing

variable {F K : Type} [Field F] [Field K] (A : ValuationSubring K)

lemma inv_mem_of_unit {x : A} (hx : IsUnit x) : (x : K)⁻¹ ∈ A := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
  rw [inv_eq_of_mul_eq_one_right (show (x : K) * y = 1 from congrArg Subtype.val hy)]
  exact y.prop

def basin : Lagoon K (ResidueField A) where
  Res x a := ∃ h, residue A (⟨x,h⟩ : A) = a
  unique' := by rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; rfl
  one := ⟨one_mem A,map_one (residue A)⟩
  sub' := by rintro _ _ _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩; exact ⟨sub_mem hx hy,by rw [← map_sub]; rfl⟩
  mul' := by rintro _ _ _ _ ⟨hx,rfl⟩ ⟨hy,rfl⟩; exact ⟨mul_mem hx hy,by rw [← map_mul]; rfl⟩
  huge_inv := by
    intro x h
    have hn : x ∉ A := fun hx => h ⟨_,hx,rfl⟩
    refine ⟨(A.mem_or_inv_mem x).resolve_left hn,(residue_eq_zero_iff _).mpr (fun hu => hn ?_)⟩
    exact inv_inv x ▸ (show x⁻¹⁻¹ ∈ A from inv_mem_of_unit A hu)

lemma prolong (f : F →+* K) (V : ValuationSubring F) :
    ∃ A : ValuationSubring K, ∀ x, f x ∈ A ↔ x ∈ V := by
  obtain ⟨A,h,h'⟩ := exists_factor_valuationRing (f.comp (algebraMap V F))
  refine ⟨A, fun x => ⟨fun hx => ?_, fun hx => h ⟨x,hx⟩⟩⟩
  by_cases hz : x = 0
  · rw [hz]; exact zero_mem _
  rcases V.mem_or_inv_mem x with h | hi
  · exact h
  have hu := h'.1 ⟨_,hi⟩ (isUnit_iff_exists_inv.mpr ⟨⟨_,hx⟩,Subtype.ext (by
    change f (x⁻¹) * f x = 1
    rw [← map_mul,inv_mul_cancel₀ hz,map_one])⟩)
  exact inv_inv x ▸ (show x⁻¹⁻¹ ∈ V from inv_mem_of_unit V hu)

def estuaryRing (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) :
          ValuationSubring F where
        carrier := {x | v x ≤ 1}
        mul_mem' hx hy := (map_mul v _ _).le.trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hx (v.nonneg _) hy)
  /- -/ add_mem' hx hy := (hv _ _).trans (max_le hx hy)
        neg_mem' hx := (v.map_neg _).le.trans hx
        one_mem' := (map_one v).le
        zero_mem' := (map_zero v).le.trans zero_le_one
        mem_or_inv_mem' x := (le_total (v x) 1).imp id
          (fun h => (map_inv₀ v _).le.trans (inv_le_one_of_one_le₀ h))

lemma estuary {C : Type} [Field C] [CharZero C] (i : C →+* F) (f : F →+* K)
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (hi : ∀ x, v (i x) ≤ 1) :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M) (j : C →+* M) (d : Lagoon K M),
      (∀ x, d.Res (f (i x)) (j x)) ∧
      (∀ z a, d.Res (f z) a → a ≠ 0 → v z = 1) := by
  obtain ⟨A,h⟩ := prolong f (estuaryRing v hv)
  change ∀ x, f x ∈ A ↔ v x ≤ 1 at h
  let hf (x) := (h _).mpr (hi x)
  let j := (residue A).comp ((f.comp i).codRestrict A hf)
  refine ⟨_,inferInstance,charZero_of_injective_ringHom j.injective,j,basin A,fun x => ⟨hf x,rfl⟩,
    fun z a hz ha => ?_⟩
  have hne : z ≠ 0 := (map_ne_zero _).mp (hz.ne ha)
  have he := hz.inv ha
  rw [← map_inv₀] at he
  apply le_antisymm ((h _).mp hz.choose)
  have hl := (h _).mp he.choose
  rw [map_inv₀] at hl
  exact (inv_le_one₀ (v.pos hne)).mp hl
end Estuary
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Spool -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
namespace Jet

variable {p : Nat.Primes} {k : ℕ}

open Analytic Analytic.Radicals
variable {E : WeierstrassCurve ℚ} {P : Harbor E X} {N : ℕ}

abbrev headway := liftX.comp (constX.comp arch)

def Home (N) (P : Harbor E X) := P.x ∈ full N ∧ P.y ∈ full N

lemma home_exists (P : Harbor E X) : ∃ N : ℕ, 3 ≤ N ∧ Home N P := by
  obtain ⟨a,ha,hx⟩ := full_cover P.x
  obtain ⟨b,hb,hy⟩ := full_cover P.y
  exact ⟨a*b*3, Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb),
    full_mono (dvd_mul_of_dvd_left (dvd_mul_right a b) 3) hx, full_mono (dvd_mul_of_dvd_left (dvd_mul_left b a) 3) hy⟩

lemma full_fixed (s : Gal(Ω/↥(full N))) {x : X} (hx : x ∈ full N) :
    s (liftX x) = liftX x :=
  s.commutes ⟨x,hx⟩

lemma full_capture {U : Ω} (h : ∀ s : Gal(Ω/↥(full N)), s U = U) :
    ∃ x ∈ full N, liftX x = U := by
  obtain ⟨x,hx⟩ := North.of_gal_fixed _ h
  exact ⟨x,x.prop,hx⟩

abbrev peak : Harbor E X →+ Harbor E Ω := Pt.act liftX

lemma headway_fixed (s : Gal(Ω/↥(full N))) (z) :
    (s : Ω →+* Ω) (headway z) = headway z :=
  full_fixed s (constX_mem_full N (arch z))

lemma Home.fixed (h : Home N P) (s : Gal(Ω/↥(full N))) :
    Pt.act (s : Ω →+* Ω) (peak P) = peak P := by
  apply Pt.ext
  · rw [Pt.act_eq_zero]
  · rw [Pt.x_act,Pt.x_act]; exact full_fixed s h.1
  · rw [Pt.y_act,Pt.y_act]; exact full_fixed s h.2

variable [E.IsElliptic] [Geometry] {W : GRep p} {r : Realization E W}
variable {v : Lane p} {U U' : Ω} {x y : X}

def Tag (r : Realization E W) (P : Harbor E X) (k : ℕ) (v : Lane p) (x : X) :=
  ∃ U, Prize headway r (peak P) k v U ∧ liftX x = U ^ (p.val^k)

lemma Prize.cash (h : Prize headway r (peak P) k v U) (hp : Home N P) :
    ∃ x ∈ full N, liftX x = U ^ (p.val^k) :=
  full_capture (fun s => h.power (headway_fixed s) (hp.fixed s))

lemma Prize.split (h : Prize headway r (peak P) k v U) (h' : Prize headway r (peak P) k v U')
    (hp : Home N P) : ∃ z ∈ full N, liftX z = U/U' :=
  full_capture (fun s => h.ratio h' (headway_fixed s) (hp.fixed s))

lemma tag_exists (r : Realization E W) (P : Harbor E X) (k) (v) : ∃ x, Tag r P k v x := by
  obtain ⟨N,_,hp⟩ := home_exists P
  obtain ⟨U,hU⟩ := prize_exists headway r (peak P) k v
  obtain ⟨x,_,hx⟩ := hU.cash hp
  exact ⟨x,U,hU,hx⟩

namespace Tag

lemma horiz (h : Tag r P k v x) (hp : Home N P) : Horiz (full N) (p.val^k) x := by
  obtain ⟨U,hU,hx⟩ := h
  refine ⟨?_, (map_ne_zero liftX).mp (by rw [hx]; exact pow_ne_zero _ hU.ne),
    fun w hw => ?_⟩
  · obtain ⟨y,hy,he⟩ := hU.cash hp
    exact (liftX.injective (hx.trans he.symm)) ▸ hy
  · obtain ⟨K,inK,charK,j,d,hd,reflect⟩ :=
      Estuary.estuary (constX.comp arch) liftX w hw.nonarch (fun z => by
        by_cases hz : z = 0
        · rw [hz,map_zero,map_zero]; exact zero_le_one
        exact (hw.trivial _ ((map_ne_zero arch).mpr hz)).le)
    obtain ⟨W,a,hW,hWa,ha⟩ := draw headway r j d (peak P) k v hd
    obtain ⟨z,hz,he⟩ := hU.split hW hp
    refine ⟨z,hz, reflect _ (a^(p.val^k)) ?_ (pow_ne_zero _ ha)⟩
    rw [map_div₀,hx,map_pow,he,← div_pow,div_div_cancel₀ hU.ne]
    exact hWa.pow _

lemma mul (h : Tag r P k v x) {w} (h' : Tag r P k w y) : Tag r P k (v+w) (x*y) := by
  obtain ⟨_,h,hx⟩ := h; obtain ⟨_,h',hy⟩ := h'
  exact ⟨_,h.mul h',by rw [map_mul,hx,hy,mul_pow]⟩

lemma advance (h : Tag r P k v x) : Tag r P (k+1) (p.val • v) (x ^ p.val) := by
  obtain ⟨_,h,hx⟩ := h
  exact ⟨_,h.nextLevel,by rw [map_pow,hx,← pow_mul,pow_succ]⟩

lemma ratio (h : Tag r P k v x) (h' : Tag r P k v y) : ∃ z, z ^ (p.val^k) = x/y := by
  obtain ⟨_,h,hx⟩ := h; obtain ⟨_,h',hy⟩ := h'
  obtain ⟨_,_,hp⟩ := home_exists P
  obtain ⟨z,_,hz⟩ := h.split h' hp
  exact ⟨z,liftX.injective (by rw [map_pow,hz,map_div₀,hx,hy,div_pow])⟩

lemma transport (h : Tag r P k v x) (g : GQ) (s : X ≃+* X)
    (hs : ∀ z, s (constX (arch z)) = constX (arch (g z))) :
    Tag r (Pt.act s.toRingHom P) k (W.rho g *ᵥ v) (s x) := by
  obtain ⟨U,h,hx⟩ := h
  obtain ⟨a,ha⟩ := North.prolong_ring Ω s
  change ∀ x, a (liftX x) = liftX (s x) at ha
  have sq : peak (Pt.act s.toRingHom P) = Pt.act a.toRingHom (peak P) := by
    unfold peak
    rw [Pt.act_act,Pt.act_act,show a.toRingHom.comp liftX = liftX.comp s.toRingHom from RingHom.ext ha]
  refine ⟨a U, ?_, by rw [← ha,hx,map_pow]⟩
  rw [sq]
  exact h.transport g a (fun z => (ha _).trans (congrArg liftX (hs z)))
end Tag
end Jet
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Strand -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
namespace Jet

variable {p : Nat.Primes} {k : ℕ}

open Analytic Analytic.Radicals
variable {E : WeierstrassCurve ℚ} {P : Harbor E X} {N : ℕ}

variable [E.IsElliptic] [Geometry] {W : GRep p} (r : Realization E W)

lemma strand_exists (P : Harbor E X) (k : ℕ) :
    ∃ f : Lane p →ₗ[ℤ_[p]] V p, ∀ v x, Tag r P k v x → Rep (p.val^k) (f v) x := by
  obtain ⟨N,hN,hp⟩ := home_exists P
  choose t ht using tag_exists r P k
  have rep v x (h : Tag r P k v x) : ∃ y : V p, Rep (p.val^k) y x :=
    (h.horiz hp).exists_rep p (by omega)
  choose d hd using fun v => rep v _ (ht v)
  have hrep v x (h : Tag r P k v x) : Rep (p.val^k) (d v) x := by
    obtain ⟨y,hy⟩ := rep v x h
    exact (((hd v).eq_iff hy (NeZero.ne _)).mpr ((ht v).ratio h)) ▸ hy
  have ha (v w) : d (v+w) = d v + d w :=
    (hrep _ _ ((ht v).mul (ht w))).unique ((hd v).add (hd w)) (NeZero.ne _)
  let f : Lane p →+ V p := ⟨⟨d,by simpa using ha 0 0⟩,ha⟩
  refine ⟨{ f with map_smul' := fun a v => ?_ }, hrep⟩
  change f (a • v) = a • f v
  have kill (v) : (p.val^k : ℕ) • f v = 0 := (hd v).kill
  let n := (Auto.residue p k a).val
  have hr : Auto.residue p k a = Auto.residue p k (n : ℤ_[p]) := by simp [n]
  obtain ⟨b,hb⟩ := (Auto.residue_eq_iff ..).mp hr
  rw [Primary.smul_congr p (kill v) hr, Nat.cast_smul_eq_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← map_sub, ← sub_smul,
      hb,mul_smul,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,map_nsmul,kill]


def strand (P : Harbor E X) (k : ℕ) : Lane p →ₗ[ℤ_[p]] V p :=
  (strand_exists r P k).choose

variable {r} {v : Lane p} {x : X}

lemma strand_rep (h : Tag r P k v x) : Rep (p.val^k) (strand r P k v) x :=
  (strand_exists r P k).choose_spec v x h

variable (r)

lemma strand_kill (P : Harbor E X) (k) (v) : (p.val^k : ℕ) • strand r P k v = 0 := by
  obtain ⟨_,h⟩ := tag_exists r P k v
  exact (strand_rep h).kill

lemma strand_at (hp : Home N P) (k) (v) : At N (strand r P k v) := by
  obtain ⟨_,h⟩ := tag_exists r P k v
  exact (strand_rep h).gives_at (h.horiz hp)

lemma strand_compat (P : Harbor E X) (k) (v) :
    strand r P k v = p.val • strand r P (k+1) v := by
  obtain ⟨_,h⟩ := tag_exists r P k v
  have hn := strand_rep h.advance
  rw [map_nsmul,pow_succ] at hn
  exact ((strand_rep h).raise p.val).unique hn (NeZero.ne _)

lemma strand_transport (g : GQ) (s : X ≃+* X) (hs : ∀ z, s (constX (arch z)) = constX (arch (g z)))
    (a : V p → V p) (ha : ∀ n y x, Rep n y x → Rep n (a y) (s x))
    (P : Harbor E X) (k) (v) :
    a (strand r P k v) = strand r (Pt.act s.toRingHom P) k (W.rho g *ᵥ v) := by
  obtain ⟨_,h⟩ := tag_exists r P k v
  exact (ha _ _ _ (strand_rep h)).unique (strand_rep (h.transport g s hs)) (NeZero.ne _)



lemma strand_capture (hp : Home N P)
    (hd : ∀ x, Horiz (full N) (p.val^k) x → (∃ y, y^(p.val^k) = x) →
      ∃ y ∈ full N, y^(p.val^k) = x)
    (hz : ∀ v, strand r P k v = 0) (Q : Fleet p k (peak P)) :
    ∃ z ∈ full N, liftX z = Q.val.x := by
  apply full_capture
  intro s
  suffices e : Pt.act (s : Ω →+* Ω) Q.val = Q.val by
    simpa using congrArg Pt.x e
  refine Prize.detect (r := r) (headway_fixed s) (hp.fixed s) (fun v => ?_) Q
  obtain ⟨x,h⟩ := tag_exists r P k v
  obtain ⟨y,hy,he⟩ := hd x (h.horiz hp) (((strand_rep h).zero_iff (NeZero.ne _)).mp (hz v))
  obtain ⟨U,hU,hx⟩ := h
  refine ⟨U,hU,?_⟩
  have hw : (liftX y/U)^(p.val^k) = 1 := by
    rw [div_pow,← map_pow,he,hx,div_self (pow_ne_zero _ hU.ne)]
  obtain ⟨j,_,hj⟩ := ((primitive_zeta (NeZero.ne _)).map_of_injective
    headway.injective).eq_pow_of_pow_eq_one hw
  rw [← map_pow] at hj
  
  have hne : liftX y / U ≠ 0 := fun h0 => by
    rw [h0,zero_pow (NeZero.ne _)] at hw
    exact zero_ne_one hw
  let b := zeta (p.val^k) ^ j
  have hdvd : U = liftX y / headway b := by
    rw [eq_div_iff (show headway b ≠ 0 from hj.symm ▸ hne),mul_comm]
    exact (eq_div_iff hU.ne).mp hj
  rw [hdvd,map_div₀,headway_fixed,show (s : Ω →+* Ω) (liftX y) = _ from full_fixed s hy]
end Jet
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Voyage -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
namespace Jet

variable {p : Nat.Primes} {k : ℕ}

open Analytic Analytic.Radicals
variable {E : WeierstrassCurve ℚ} {P : Harbor E X} {N : ℕ}

open FieldChart

private lemma closure {x : X} (hx : x ∉ Set.range constX) :
    IsAlgClosure (baseOf x) Ω := by
  have : Algebra.IsAlgebraic (baseOf x) X := by
    refine ⟨fun z => ?_⟩
    obtain ⟨n,hn,hz⟩ := full_cover z
    obtain ⟨_,hd⟩ := degree x hx n hn
    obtain ⟨f,hf,_,he⟩ := hd z hz
    exact ⟨f,hf,he⟩
  exact ⟨inferInstance,Algebra.IsAlgebraic.trans _ X _⟩

private lemma move {x y : X} (hx : x ∉ Set.range constX) (hy : y ∉ Set.range constX) :
    ∃ s : Ω →ₐ[ℂ] Ω, s (liftX x) = liftX y := by
  let f := RatFunc.algEquivOfTranscendental x (fun h => hx (const_of_alg h))
  let g := RatFunc.algEquivOfTranscendental y (fun h => hy (const_of_alg h))
  let e := f.symm.trans g
  have := closure hx
  have := closure hy
  let s := IsAlgClosure.equivOfEquiv Ω Ω e.toRingEquiv
  have h (z : baseOf x) : s (algebraMap (baseOf x) Ω z) = algebraMap (baseOf y) Ω (e z) :=
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e.toRingEquiv z
  have hc (z) : s (algebraMap ℂ Ω z) = algebraMap ℂ Ω z := by
    rw [IsScalarTower.algebraMap_apply ℂ (baseOf x) Ω z,h,e.commutes]
    exact (IsScalarTower.algebraMap_apply ℂ (baseOf y) Ω z).symm.trans
      (IsScalarTower.algebraMap_apply ℂ (baseOf x) Ω z)
  refine ⟨{ s.toRingHom with commutes' := hc }, ?_⟩
  have hv := h (f RatFunc.X)
  rw [show e (f RatFunc.X) = g RatFunc.X from congrArg g (f.symm_apply_apply _)] at hv
  change s (liftX (f RatFunc.X)) = liftX (g RatFunc.X) at hv
  have hfx : ((f RatFunc.X : baseOf x) : X) = x := RatFunc.algEquivOfTranscendental_X x _
  have hgy : ((g RatFunc.X : baseOf y) : X) = y := RatFunc.algEquivOfTranscendental_X y _
  rw [hfx, hgy] at hv
  exact hv

private lemma follows {Q R : Fleet p k (peak P)} (hn : peak P ≠ 0)
    (s : Ω →+* Ω) (hs : s Q.val.x = R.val.x) :
    s (liftX P.x) = liftX P.x := by
  have ne (Z : Fleet p k (peak P)) : Z.val ≠ 0 :=
    fun h => hn (by rw [← Z.prop,h,smul_zero])
  have hx : (Pt.act s Q.val).x = R.val.x := by rw [Pt.x_act,hs]
  suffices he : (Pt.act s (peak P)).x = (peak P).x by simpa only [peak,Pt.x_act] using he
  rw [show Pt.act s (peak P) = _ from ((congrArg _ Q.prop).symm.trans (map_nsmul ..))]
  rcases (Pt.x_eq_iff (by simpa using ne Q) (ne R)).mp hx with h | h
  · rw [h,R.prop]
  · rw [h,smul_neg,R.prop,Pt.x_neg]

private lemma conj (hx : P.x ∉ Set.range constX) (hn : peak P ≠ 0)
    (z : Fleet p k (peak P) → X) (hz : ∀ Q, liftX (z Q) = Q.val.x)
    (Q R : Fleet p k (peak P)) :
    ∃ s : Ω →ₐ[↥(baseOf P.x)] Ω, s Q.val.x = R.val.x := by
  have hz' (S) : z S ∉ Set.range constX := by
    rintro ⟨w,hw⟩
    obtain ⟨a,ha⟩ := North.of_gal_fixed ℂ (x := liftX P.x) (fun g =>
      follows (Q := S) (R := S) hn (g : Ω →+* Ω) (by
        rw [← hz,← hw]
        exact g.commutes w))
    exact hx ⟨a,liftX.injective ha⟩
  obtain ⟨s,hs⟩ := move (hz' Q) (hz' R)
  rw [hz,hz] at hs
  let i := IsScalarTower.toAlgHom ℂ (baseOf P.x) Ω
  have he : s.comp i = i := IntermediateField.algHom_ext_of_eq_adjoin ℂ rfl (by
    rintro _ rfl
    exact follows (Q := Q) (R := R) hn s.toRingHom hs)
  exact ⟨{ s with commutes' := DFunLike.congr_fun he },hs⟩

variable [E.IsElliptic] [Geometry]

private lemma double_peak (hx : P.x ∉ Set.range constX) :
    2 • peak P ≠ 0 := by
  intro h
  obtain ⟨A,_,ha⟩ := (Geometry.fibrous (spread E ℂ)).reflect (Geometry.fibrous _)
    (NeZero.ne 2) (Pt.act (algebraMap ℂ Ω)) (Pt.act_injective _) (Q := 0) (h.trans (map_zero _).symm)
  exact hx ⟨A.x,liftX.injective (by
    have he := congrArg Pt.x ha
    simp only [peak,Pt.x_act] at he
    exact he)⟩

open Polynomial hiding X

variable {W : GRep p}

lemma strand_nonzero (r : Realization E W) (hx : P.x ∉ Set.range constX) (hp : Home N P)
    (hN : 0 < N)
    (hd : ∀ k x, Horiz (full N) (p.val^k) x → (∃ y, y^(p.val^k) = x) →
      ∃ y ∈ full N, y^(p.val^k) = x) :
    ∃ k v, strand r P k v ≠ 0 := by
  classical
  by_contra! hh
  have h2 := double_peak hx
  have hn : peak P ≠ 0 := fun h => h2 (by rw [h,smul_zero])
  obtain ⟨D,hD⟩ := FieldChart.degree P.x hx N hN
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt D p.prop.one_lt
  choose z hz hz' using strand_capture r hp (hd k) (hh k)
  obtain ⟨Q⟩ := fleet_nonempty p k (peak P)
  obtain ⟨f,hf,hle,he⟩ := hD _ (hz Q)
  have hr (R : Fleet p k (peak P)) : R.val.x ∈ f.rootSet Ω := by
    obtain ⟨s,hs⟩ := conj hx hn z hz' Q R
    refine mem_rootSet.mpr ⟨hf,?_⟩
    rw [← hs,aeval_algHom_apply,← hz',aeval_algebraMap_apply,he,map_zero,map_zero]
  have ne (S : Fleet p k (peak P)) : S.val ≠ 0 :=
    fun h => hn (by rw [← S.prop,h,smul_zero])
  have le : Nat.card (Fleet p k (peak P)) ≤ Nat.card (f.rootSet Ω) := by
    refine Nat.card_le_card_of_injective (fun R => ⟨_,hr R⟩) (fun R S h => ?_)
    rcases (Pt.x_eq_iff (ne R) (ne S)).mp (congrArg Subtype.val h) with ha | hb
    · exact Subtype.ext ha
    · have he : peak P = -peak P :=
        R.prop.symm.trans (by rw [hb,smul_neg,S.prop])
      exact (h2 (by rw [two_smul ℕ]; exact add_eq_zero_iff_eq_neg.mpr he)).elim
  rw [Fleet,Geometry.fibrous _ _ (NeZero.ne _), Nat.card_coe_set_eq] at le
  exact (not_le_of_gt hk) (((Nat.le_self_pow (by decide) _).trans le).trans
    ((f.ncard_rootSet_le Ω).trans hle))
end Jet
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Reef.Cruise -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Analytic Auto Filter
open scoped Matrix Topology

namespace Jet

variable {E : WeierstrassCurve ℚ}


structure Cruise (E : WeierstrassCurve ℚ) where
  go : GA → Harbor E X
  turn (a : CX) (g : GA) : go (a.ga * g) = Pt.act (companion a) (go g)
  smooth : ∀ᶠ u in 𝓝 1, ∀ g, go (g * u) = go g
  fresh : (go 1).x ∉ Set.range constX

lemma cruise [Globe] (P : Harbor E Xcyc) (hx : Transcendental ℚ P.x) :
    Nonempty (Cruise E) := by
  let Q := Pt.act Xcyc.subtype P
  obtain ⟨m,hm,hm'⟩ := Xcyc_smooth P.x.prop
  obtain ⟨n,hn,hn'⟩ := Xcyc_smooth P.y.prop
  let L := Level.full (m*n)
  have mn := mul_ne_zero hm.ne' hn.ne'
  let f (a : CX) := Pt.act (companion a) Q
  have fixed (a : CX) (ha : a.ga ∈ L.ga) : f a = Q := Pt.ext (Pt.act_eq_zero ..)
    (by rw [show (f a).x = _ from Pt.x_act _ _, show Q.x = _ from Pt.x_act ..]
        exact hm' a (Level.ga_mono (Level.full_anti mn (dvd_mul_right ..)) ha))
    (by rw [show (f a).y = _ from Pt.y_act _ _, show Q.y = _ from Pt.y_act ..]
        exact hn' a (Level.ga_mono (Level.full_anti mn (dvd_mul_left ..)) ha))

  have move (a b : CX) : f (a*b) = Pt.act (companion a) (f b) := by
    unfold f
    rw [map_mul]
    exact (Pt.act_act ..).symm
  have compare (a b : CX) (h : a.ga⁻¹ * b.ga ∈ L.ga) : f b = f a := by
    rw [← mul_inv_cancel_left a b,move,fixed _ h]
  have lift (g : GA) : ∃ a : CX, a.ga = g :=
    let ⟨σ,hσ⟩ := surjective_cyclC (dpos g)
    ⟨⟨g,σ,hσ.symm⟩,rfl⟩
  choose b hb using lift
  refine ⟨⟨fun g => f (b g), fun a g => ?_, ?_, ?_⟩⟩
  · rw [← move]
    exact compare _ _ (by simp [hb])
  · filter_upwards [(Level.good_full (m*n)).isOpen_ga.mem_nhds (one_mem _)] with u hu g
    exact compare _ _ (by simpa [hb] using hu)
  · rw [fixed _ (by rw [hb]; exact one_mem _),show Q.x = _ from Pt.x_act ..]
    exact Xcyc_not_const hx

namespace Cruise

variable {p : Nat.Primes} [Globe] [E.IsElliptic] [Geometry]
  (c : Cruise E) {W : GRep p} (r : Realization E W)

lemma tied (a : CX) (g : GA) (k v) :
    cxCV a • strand r (c.go g) k v =
      strand r (c.go (a.ga * g)) k (W.rho (cxCV a).base *ᵥ v) := by
  rw [c.turn]
  let s := MulSemiringAction.toRingEquiv CX X a
  exact strand_transport r _ s (fun z => by
    rw [cxCV_base,arch_resC]
    exact smul_constX ..) _ (fun _ _ _ h => h.smul a) _ k v

lemma tied_rat (γ : QG) (g : GA) (k v) :
    strand r (c.go (irat γ * g)) k v = γ • strand r (c.go g) k v := by
  have h := c.tied r (Duo.rat cyclC γ) g k v
  rw [cxCV_rat,Duo.rat_base,map_one,Matrix.one_mulVec] at h
  exact h.symm

def send (k : ℕ) : Lane p →ₗ[ℤ_[p]] Sect (V p) where
  toFun v := {
    toFun := fun g => strand r (c.go g) k v
    equivariance := fun _ _ => c.tied_rat r _ _ _ _
    smooth := c.smooth.mono (fun _ h g => by rw [h g])
  }
  map_add' x y := Sect.ext fun g => map_add (strand r (c.go g) k) x y
  map_smul' x y := Sect.ext fun g => map_smul (strand r (c.go g) k) x y

lemma send_apply (k v g) : c.send r k v g = strand r (c.go g) k v := rfl

lemma send_action_base (a : CV) (k v) :
    a.base • c.send r k v = c.send r k (W.rho a.base *ᵥ v) := by
  refine Sect.ext fun g => ?_
  rw [← mul_inv_cancel_left a.ga g, sect_action, send_apply, send_apply]
  obtain ⟨b,rfl⟩ := surjective_cxCV a
  exact c.tied r b _ k v

def braid : Tack.Braid W (Sect (V p)) where
  send := c.send r
  kill k v := Sect.ext fun g => strand_kill r (c.go g) k v
  compat k v := Sect.ext fun g => strand_compat r (c.go g) k v
  action σ := c.send_action_base r (Duo.diag cyclHat σ)
  level := by
    obtain ⟨n,hn,h⟩ := Level.full_basis_ga.eventually_iff.mp c.smooth
    exact ⟨n,hn,fun _ _ => (Sect.fixed_iff ..).mpr
      (fun _ hu g => by rw [send_apply,send_apply,h hu g])⟩
  nonvanish := by
    obtain ⟨n,hn,h⟩ := home_exists (c.go 1)
    have := strand_nonzero r c.fresh h (by omega) (by
      rintro k _ hh ⟨z,rfl⟩
      exact ⟨z,ReturnLaw.descent p hn hh,rfl⟩)
    obtain ⟨k,v,hv⟩ := this
    exact ⟨k,v,fun he => hv (DFunLike.congr_fun he 1)⟩
end Cruise
end Jet
end OAI.NumberTheory.RankCircuits.XL.Reef
end
end
end

