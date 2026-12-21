import Conjectures.TwinPrimes.F3bgcSignedSieveAndGoldbachApprox.Jet
import Conjectures.TwinPrimes.FqMoebiusInverseLiouvilleSieve

/-
SPDX-License-Identifier: Apache-2.0
Congruence classes and the signed bilinear estimate with a marked divisor.
-/
namespace Paired
open Chowla02 Chowla05 Chowla05.Inverse Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section

abbrev box := countMonicBox

variable {n x y z N r t m k l u K : ℕ} {P Q M D E F f g h a v : R3} {lam : ZMod 3}

theorem box_spec : f ∈ box n ↔ f.Monic ∧ f.natDegree = n := countMonicBox_mem n f
theorem box_num (n : ℕ) : (box n).card = 3^n := countMonicBox_card _
theorem box_real (n : ℕ) : ((box n).card:ℝ) = 3^n := by rw [box_num]; push_cast; rfl

theorem box_mul (hf : f ∈ box x) (hg : g ∈ box y) : f*g ∈ box (x+y) := by
  obtain ⟨hm,hd⟩ := box_spec.mp hf
  obtain ⟨hm',hd'⟩ := box_spec.mp hg
  exact box_spec.mpr ⟨hm.mul hm',by rw [hm.natDegree_mul hm',hd,hd']⟩

theorem box_cancel (hf : f ∈ box x) (h : f*g ∈ box (x+y)) : g ∈ box y := by
  obtain ⟨hm,hd⟩ := box_spec.mp hf
  obtain ⟨hm',hd'⟩ := box_spec.mp h
  have hg := hm.of_mul_monic_left hm'
  exact box_spec.mpr ⟨hg,by rw [hm.natDegree_mul hg,hd] at hd';omega⟩

theorem box_add (hf : f ∈ box n) (ha : a.degree < ↑n) : f+a ∈ box n := by
  obtain ⟨hm,hd⟩ := box_spec.mp hf
  rw [box_spec,monic_degree_iff_sub_lt hm hd,add_sub_cancel_left]
  exact ha

theorem box_sub (hf : f ∈ box n) (ha : a.degree < ↑n) : f-a ∈ box n := by
  rw [sub_eq_add_neg]
  exact box_add hf (by rwa [degree_neg])

theorem residue (hM : M ∈ box y) (F : R3) : F %ₘ M ∈ basisBox y := by
  obtain ⟨hm,rfl⟩ := box_spec.mp hM
  exact (basisBox_mem _ _).mpr ((degree_modByMonic_lt _ hm).trans_le degree_le_natDegree)

theorem quotient (hM : M ∈ box y) (hF : F ∈ box x) (hy : y ≤ x) :
    F /ₘ M ∈ box (x-y) := by
  have hj := box_sub hF (((basisBox_mem _ _).mp (residue hM F)).trans_le (Nat.cast_le.mpr hy))
  apply box_cancel hM
  rw [Nat.add_sub_of_le hy]
  rw [show M*(F /ₘ M) = F-F %ₘ M by rw [eq_sub_iff_add_eq,add_comm];exact modByMonic_add_div F M]
  exact hj

theorem mul_quot (hM : M.Monic) (hf : M ∣ f) : M * (f /ₘ M) = f := by
  simpa only [(modByMonic_eq_zero_iff_dvd hM).mpr hf,zero_add] using modByMonic_add_div f M

theorem box_distinct (hf : f ∈ box n) (hg : g ∈ box n) (hP : P.natDegree ≥ n)
    (hp : P ∣ f-g) : f = g := by
  obtain ⟨hm,hd⟩ := box_spec.mp hg
  have he := (monic_degree_iff_sub_lt hm hd f).mp (box_spec.mp hf)
  by_contra h
  exact residue_ne (sub_ne_zero.mpr h) (he.trans_le (Nat.cast_le.mpr hP))
    (AdjoinRoot.mk_eq_zero.mpr hp)

theorem sign_ne (hl : lam = 1 ∨ lam = -1) : lam ≠ 0 := by rcases hl with rfl|rfl <;> decide

theorem sign_unit (hl : lam = 1 ∨ lam = -1) : IsUnit (C lam : R3) :=
  (isUnit_iff_ne_zero.mpr (sign_ne hl)).map C

theorem sign_mul (hl : lam = 1 ∨ lam = -1) (f : R3) : C lam * (C lam*f) = f := by
  rcases hl with rfl|rfl <;> simp

def Shifted (n : ℕ) (lam : ZMod 3) (h : R3) :=
  (lam = 1 ∨ lam = -1) ∧ h ≠ 0 ∧ ∀ f ∈ box n, shift lam h f ∈ box n

theorem Shifted.maps (H : Shifted n lam h) (hf : f ∈ box n) : C lam*f+h ∈ box n := H.2.2 f hf

theorem Shifted.inj (H : Shifted n lam h) : Function.Injective (shift lam h) :=
  fun _ _ he => mul_left_cancel₀ (C_ne_zero.mpr (sign_ne H.1)) (add_right_cancel he)

theorem solve (hM : M.Monic) (hc : IsCoprime M f) (h : R3) :
    ∃ a : R3, a.degree < M.degree ∧ M ∣ f*a+h := by
  obtain ⟨a,ha,hf⟩ := boundRecip_exists_short hM (hc.mul_right isCoprime_one_right) (-h)
  exact ⟨a,ha,by simpa only [mul_one,sub_neg_eq_add] using hf⟩

def seed (lam : ZMod 3) (h M d : R3) : R3 :=
  if H : M.Monic ∧ IsCoprime M (C lam*d) then (solve H.1 H.2 h).choose else 0

def entry (lam : ZMod 3) (h M d v : R3) := M*v+seed lam h M d

def offset (lam : ZMod 3) (h M D : R3) :=
  (Chowla05.slope lam D*seed lam h M (D %ₘ M)+h) /ₘ M

def target (lam : ZMod 3) (h M D v : R3) := Chowla05.slope lam D*v+offset lam h M D

theorem seed_small (hM : M ∈ box y) (lam : ZMod 3) (h d : R3) :
    (seed lam h M d).degree < ↑y := by
  obtain ⟨_,rfl⟩ := box_spec.mp hM
  unfold seed
  split
  · rename_i H
    exact (solve H.1 H.2 h).choose_spec.1.trans_le degree_le_natDegree
  simp

theorem entry_mem (hM : M ∈ box y) (lam : ZMod 3) (h d : R3) (hv : v ∈ box N) :
    entry lam h M d v ∈ box (y+N) :=
  box_add (box_mul hM hv) ((seed_small hM lam h d).trans_le (Nat.cast_le.mpr (by omega)))

theorem entry_inj (hM : M.Monic) (lam : ZMod 3) (h d : R3) :
    Function.Injective (entry lam h M d) :=
  fun _ _ he => mul_left_cancel₀ hM.ne_zero (add_right_cancel he)

theorem residue_coprime (hc : IsCoprime M D) : IsCoprime M (D %ₘ M) := by
  have he := hc.symm.add_mul_right_left (-(D /ₘ M))
  rwa [modByMonic_eq_sub_mul_div,sub_eq_add_neg,mul_comm M,← neg_mul, isCoprime_comm]

theorem offset_eq (hl : lam = 1 ∨ lam = -1) (hM : M.Monic) (hc : IsCoprime M D) (h : R3) :
    M*offset lam h M D = Chowla05.slope lam D*seed lam h M (D %ₘ M)+h := by
  have he := (isCoprime_mul_unit_left_right (sign_unit hl) M _).mpr (residue_coprime hc)
  have hs : M ∣ C lam * (D %ₘ M) * seed lam h M (D %ₘ M)+h := by
    rw [seed,dite_eq_left (show M.Monic ∧ IsCoprime M (C lam*(D %ₘ M)) from ⟨hM,he⟩)]
    exact (solve hM he h).choose_spec.2
  refine mul_quot hM ?_
  refine (dvd_iff_dvd_of_dvd_sub ?_).mpr hs
  rw [Chowla05.slope, add_sub_add_right_eq_sub,← sub_mul,← mul_sub]
  exact ((dvd_sub_comm.mp (dvd_modByMonic_sub D M)).mul_left _).mul_right _

theorem target_eq (hl : lam = 1 ∨ lam = -1) (hM : M.Monic) (hc : IsCoprime M D) (h v : R3) :
    M*target lam h M D v = shift lam h (D*entry lam h M (D %ₘ M) v) := by
  rw [target,mul_add,offset_eq hl hM hc]
  unfold Chowla05.slope entry shift
  ring

theorem entry_iff (hl : lam = 1 ∨ lam = -1) (hM : M ∈ box y) (hc : IsCoprime M D)
    (h : R3) (hf : f ∈ box (y+N)) :
    M ∣ shift lam h (D*f) ↔ ∃ v ∈ box N, entry lam h M (D %ₘ M) v = f := by
  have hm := (box_spec.mp hM).1
  constructor
  · intro h₁
    have hx : M ∣ f-seed lam h M (D %ₘ M) := by
      apply ((isCoprime_mul_unit_left_right (sign_unit hl) M D).mpr hc).dvd_of_dvd_mul_left
      have hh := dvd_sub h₁ (dvd_mul_right M (offset lam h M D))
      rw [offset_eq hl hm hc] at hh
      simpa only [shift,add_sub_add_right_eq_sub,Chowla05.slope,← mul_assoc, mul_sub] using hh
    obtain ⟨v,hv⟩ := hx
    refine ⟨v,box_cancel hM ?_,(eq_sub_iff_add_eq.mp hv.symm)⟩
    rw [← hv]
    exact box_sub hf ((seed_small hM _ _ _).trans_le (Nat.cast_le.mpr (by omega)))
  rintro ⟨v,_,rfl⟩
  rw [← target_eq hl hm hc]
  exact dvd_mul_right _ _

variable {J : Finset R3} {d : R3}

structure Family (n x y N : ℕ) (lam : ZMod 3) (h : R3) (J : Finset R3) : Prop where
  deg : N+x=n
  gap : y<x
  valid : Shifted (n+y) lam h
  good : ∀ D ∈ J, Eligible x h D

def piece (J : Finset R3) (M d : R3) := J.filter fun D => D %ₘ M = d
def label (lam : ZMod 3) (h M D : R3) := C lam * offset lam h M D

theorem Xmem (n : ℕ) : (X^n : R3) ∈ box n := box_spec.mpr ⟨monic_X_pow n,natDegree_X_pow n⟩

namespace Family
variable (H : Family n x y N lam h J)
include H

theorem row (hD : D ∈ J) : D ∈ box x := box_spec.mpr ⟨(H.good _ hD).1,(H.good _ hD).2.2.1⟩

theorem cross (hM : M ∈ box y) (hD : D ∈ J) : IsCoprime M D := by
  obtain ⟨hm,hy⟩ := box_spec.mp hM
  obtain ⟨_,hi,hx,_⟩ := H.good _ hD
  exact (resSmall_irreducible hm.ne_zero hi (hy.trans_lt (H.gap.trans_eq hx.symm))).symm

theorem source (hM : M ∈ box y) (hD : D ∈ J) (hv : v ∈ box N) :
    D * entry lam h M (D %ₘ M) v ∈ box (n+y) := by
  rw [show n+y=x+(y+N) by have := H.deg;omega]
  exact box_mul (H.row hD) (entry_mem hM lam h _ hv)

theorem image (hM : M ∈ box y) (hD : D ∈ J) (hv : v ∈ box N) :
    target lam h M D v ∈ box n := by
  apply box_cancel hM
  rw [target_eq H.valid.1 (box_spec.mp hM).1 (H.cross hM hD),Nat.add_comm y]
  exact H.valid.maps (H.source hM hD hv)

theorem unit_offset (hM : M ∈ box y) (hD : D ∈ J) : IsCoprime D (offset lam h M D) := by
  obtain ⟨_,hi,_,hnd⟩ := H.good _ hD
  apply hi.coprime_iff_not_dvd.mpr
  intro hbad
  have hh := hbad.mul_left M
  rw [offset_eq H.valid.1 (box_spec.mp hM).1 (H.cross hM hD)] at hh
  exact hnd ((dvd_add_right ((dvd_mul_left D (C lam)).mul_right _)).mp hh)

theorem size_offset (hM : M ∈ box y) (hD : D ∈ J) : (offset lam h M D).natDegree ≤ n := by
  have he := (box_spec.mp (H.image hM hD (Xmem N))).2
  have hd := (box_spec.mp (box_mul (H.row hD) (Xmem N))).2
  rw [Nat.add_comm,H.deg] at hd
  have ht := natDegree_sub_le (target lam h M D (X^N)) (Chowla05.slope lam D*X^N)
  rw [he,target,add_sub_cancel_left,Chowla05.slope,mul_assoc,natDegree_C_mul (sign_ne H.valid.1),
    hd,max_self] at ht
  exact ht

theorem labeled (hM : M ∈ box y) (hD : D ∈ J) : Eligible x (label lam h M D) D := by
  obtain ⟨hm,hi,hx,_⟩ := H.good _ hD
  exact ⟨hm,hi,hx,hi.coprime_iff_not_dvd.mp ((isCoprime_mul_unit_left_right
    (sign_unit H.valid.1) _ _).mpr (H.unit_offset hM hD))⟩

theorem size_label (hM : M ∈ box y) (hD : D ∈ J) : (label lam h M D).natDegree ≤ n := by
  rw [label,natDegree_C_mul (sign_ne H.valid.1)]
  exact H.size_offset hM hD

theorem top (hM : M ∈ box y) (hD : D ∈ J) :
    Top D (label lam h M D) (C lam * X^N) N := by
  obtain ⟨hm,hd⟩ := box_spec.mp (box_mul (H.row hD) (Xmem N))
  rw [Nat.add_comm,H.deg] at hd
  have ha := (monic_degree_iff_sub_lt hm hd _).mp (box_spec.mp (H.image hM hD (Xmem N)))
  have he : D * X^N + label lam h M D - D*(C lam * X^N) =
      C lam * (target lam h M D (X^N) - D*X^N) := by
    rw [target,Chowla05.slope,mul_sub,mul_add,mul_assoc (C lam) D,sign_mul H.valid.1,label,
      mul_left_comm D]
  constructor
  rwa [he,degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (sign_ne H.valid.1)),
    (H.good _ hD).2.2.1,H.deg]

theorem separate {M' : R3} (hD : D ∈ J) (hM : M ∈ box y) (hM' : M' ∈ box y)
    (he : D ∣ label lam h M D - label lam h M' D) : M=M' := by
  have hdiv : D ∣ offset lam h M D - offset lam h M' D := by
    rw [label,label,← mul_sub] at he
    have hh := he.mul_left (C lam)
    rwa [sign_mul H.valid.1] at hh
  have h₁ : D ∣ M*offset lam h M D - M'*offset lam h M' D := by
    rw [offset_eq H.valid.1 (box_spec.mp hM).1 (H.cross hM hD),
      offset_eq H.valid.1 (box_spec.mp hM').1 (H.cross hM' hD),add_sub_add_right_eq_sub,← mul_sub]
    exact (dvd_mul_left _ _).mul_right _
  have hh := dvd_sub h₁ (hdiv.mul_left M')
  rw [mul_sub,sub_sub_sub_cancel_right,← sub_mul] at hh
  exact box_distinct hM hM' (H.gap.le.trans (H.good _ hD).2.2.1.symm.le)
    ((H.unit_offset hM hD).dvd_of_dvd_mul_right hh)

theorem determinant (hM : M ∈ box y) (hD : D ∈ piece J M d)
    (hE : E ∈ (piece J M d).erase D) :
    Chowla05.slope lam D*offset lam h M E - Chowla05.slope lam E*offset lam h M D ≠ 0 := by
  obtain ⟨hne,hE⟩ := mem_erase.mp hE
  obtain ⟨hd,hd'⟩ := mem_filter.mp hD
  obtain ⟨he,he'⟩ := mem_filter.mp hE
  intro hh
  have hz := congrArg (M*·) hh
  rw [mul_zero,mul_sub,mul_left_comm M,mul_left_comm M (Chowla05.slope lam E),
    offset_eq H.valid.1 (box_spec.mp hM).1 (H.cross hM he),
    offset_eq H.valid.1 (box_spec.mp hM).1 (H.cross hM hd),hd',he'] at hz
  have hn := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (sign_ne H.valid.1))
    (sub_ne_zero.mpr hne.symm)) H.valid.2.1
  unfold Chowla05.slope at hz
  exact hn (by linear_combination hz)

theorem piece_card (hM : M ∈ box y) (d : R3) : (piece J M d).card ≤ 3^(x-y) := by
  rw [← box_num]
  refine card_le_card_of_injOn (· /ₘ M) ?_ ?_
  · exact fun _ hD => quotient hM (H.row (mem_filter.mp hD).1) H.gap.le
  intro D hD E hE he
  have hd := (mem_filter.mp hD).2
  have he' := (mem_filter.mp hE).2
  change D /ₘ M = E /ₘ M at he
  calc
    D = D %ₘ M + M*(D /ₘ M) := (modByMonic_add_div D M).symm
    _ = E := by rw [he,hd,← he',modByMonic_add_div]

theorem cover_rows (hM : M ∈ box y)
    (hs : Single.Params n x N r m t (10*u) ∨
      (Long n x N r m t (10*u) ∧ Budget n x N r t (10*u) (resLength r m (r/1000)))) :
    Covered n N r t (10*u) x id (label lam h M) J (box N) := by
  have hg := eligible_card H.good
  rcases hs with hs|⟨hl,hb⟩
  · exact short_covered hs (countMonicBox_mem _) hg
      (fun _ hd => H.labeled hM hd) (fun _ hd => H.size_label hM hd)
  exact hl.covered (F := C lam * X^N) ⟨hg,fun _ hd => H.top hM hd,
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le,
    fun _ hd => H.labeled hM hd, fun _ hd => H.size_label hM hd,
    .inl ⟨rfl,rfl,hb⟩⟩ (countMonicBox_mem _)

theorem cover_moduli (hD : D ∈ J)
    (hl : Long n x N r m t (10*u)) (hb : Sixth N t r (resLength r m (r/1000)) x y) :
    Covered n N r t (10*u) y (fun _ => D) (fun M => label lam h M D) (box y) (box N) := by
  exact hl.covered (F := C lam * X^N) ⟨(box_num _).le,fun _ hm => H.top hm hD,
    (natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le,
    fun _ hm => H.labeled hm hD, fun _ hm => H.size_label hm hD,
    .inr ⟨D,rfl,hb,fun _ hm _ hm' => H.separate hD hm hm'⟩⟩ (countMonicBox_mem _)

theorem uniform (hi : IndexWindow n x y N r m t u) :
    ∃ w : R3 → R3 → R3 → R3 → ℂ, (∀ M ∈ box y, ∀ D ∈ J,
      Single.Cert n r t D (label lam h M D) (box N) (w M D)) ∧
      (∑ M ∈ box y, ∑ D ∈ J, defect r lam (offset lam h M) (w M) (box N) D) ≤
        (3:ℝ)^(n+y) * ((((3:ℝ)^u)^10)⁻¹)^2 := by
  have hd := H.deg
  simp only [defect,onRow,axisFactor,Chowla05.slope,Single.sign lam H.valid.1,
    ← pow_mul, Nat.mul_comm u 10]
  by_cases hs : ∀ M ∈ box y, Covered n N r t (10*u) x id (label lam h M) J (box N)
  · unfold Covered at hs
    choose! w hw he using hs
    refine ⟨w,hw,?_⟩
    refine (sum_le_card_nsmul _ _ _ he).trans ?_
    rw [nsmul_eq_mul,box_real,← mul_assoc,← pow_add,hd,Nat.add_comm y]
  have hb : Long n x N r m t (10*u) ∧ Sixth N t r (resLength r m (r/1000)) x y := by
    rcases hi with ⟨h₀,ht|⟨hl,h₁|h₂⟩⟩
    · subst t
      exact (hs fun _ hm => H.cover_rows hm (.inl h₀)).elim
    · exact (hs fun _ hm => H.cover_rows hm (.inr ⟨hl,h₁⟩)).elim
    exact ⟨hl,h₂⟩
  have hc := fun D (hD : D ∈ J) => H.cover_moduli hD hb.1 hb.2
  unfold Covered at hc
  choose! w hw he using hc
  refine ⟨fun M D => w D M,fun M hm D hD => hw D hD M hm,?_⟩
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ _ he).trans ?_
  rw [nsmul_eq_mul]
  have hj : (J.card:ℝ) ≤ 3^x := by exact_mod_cast eligible_card H.good
  apply (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ (3:ℝ)^(N+y)*_)).trans
  rw [← mul_assoc,← pow_add,show x+(N+y) = n+y by omega]

theorem bad_inj (hM : M ∈ box y) (hD : D ∈ J) (hv : v ∈ box N) :
    M*target lam h M D v - h ≠ 0 ∧ D ∣ M*target lam h M D v - h := by
  rw [target_eq H.valid.1 (box_spec.mp hM).1 (H.cross hM hD),shift,add_sub_cancel_right]
  exact ⟨mul_ne_zero (C_ne_zero.mpr (sign_ne H.valid.1))
    (box_spec.mp (H.source hM hD hv)).1.ne_zero,(dvd_mul_right _ _).mul_left _⟩

theorem bad_count (hM : M ∈ box y) (hK : Sparse.DivCap (12*n) K) (j : ℕ) :
    (∑ D ∈ J, countBad (box N) lam (offset lam h M) j D) ≤
      (K:ℝ)*((n:ℝ)+1)*3^(n-j) := by
  let U := (box n).filter (tailLarge j)
  let B := fun Z => M*Z-h
  let I := fun D : R3 => U.filter (fun Z => B Z ≠ 0 ∧ D ∣ B Z)
  have he (D : R3) (hd : D ∈ J) : countBad (box N) lam (offset lam h M) j D ≤
      ((I D).card:ℝ) := by
    unfold countBad exceptionCount
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (target lam h M D) ?_ ?_
    · intro v hv
      obtain ⟨hv,ht⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨H.image hM hd hv,ht⟩,H.bad_inj hM hd hv⟩
    exact fun _ _ _ _ h => mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr (sign_ne H.valid.1))
      (H.good _ hd).1.ne_zero) (add_right_cancel h)
  have hb (Z : R3) (hz : Z ∈ U) : (J.filter (fun D => B Z ≠ 0 ∧ D ∣ B Z)).card ≤ K := by
    by_cases h0 : B Z = 0
    · simp [h0]
    have hdeg : (B Z).natDegree ≤ 12*n := by
      have hh := (box_spec.mp (box_mul hM (mem_filter.mp hz).1)).2
      have hu : h.natDegree ≤ n+y := shift_size H.valid.2.2
      have := H.deg
      have := H.gap
      exact (natDegree_sub_le _ _).trans (by omega)
    exact (card_le_card fun _ hd => Sparse.shortDivs_mem h0 hdeg (mem_filter.mp hd).2.2).trans
      (hK _ h0 hdeg _)
  have hc : ∑ D ∈ J, (I D).card ≤ K*(n+1)*3^(n-j) := by
    calc
      _ = ∑ Z ∈ U, (J.filter (fun D => B Z ≠ 0 ∧ D ∣ B Z)).card := by
        simp only [I,card_filter]
        rw [sum_comm]
      _ ≤ K*U.card := by simpa only [smul_eq_mul,mul_comm] using sum_le_card_nsmul _ _ _ hb
      _ ≤ _ := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left K (tail05_card (countMonicBox_mem n) j)
  refine (sum_le_sum he).trans ?_
  exact_mod_cast hc
end Family

def marked (y z N : ℕ) (lam : ZMod 3) (h : R3) (J : Finset R3)
    (mu : R3 → ℤ) (a b : R3 → ℂ) (c : R3 → R3 → ℂ) :=
  ∑ M ∈ box y, ∑ D ∈ J, ∑ F ∈ box (y+N), if M ∣ shift lam h (D*F) then
      b F * (a D * gamma mu z (c M) (shift lam h (D*F) /ₘ M)) else 0

def indices (y : ℕ) := box y ×ˢ basisBox y

def chunk (z N : ℕ) (lam : ZMod 3) (h : R3) (J : Finset R3)
    (mu : R3 → ℤ) (a b : R3 → ℂ) (c : R3 → R3 → ℂ) (i : R3 × R3) :=
  ∑ D ∈ piece J i.1 i.2, ∑ v ∈ box N,
    b (entry lam h i.1 i.2 v) * term lam (offset lam h i.1) a mu z (c i.1) D v

variable {mu : R3 → ℤ} {a₀ b₀ : R3 → ℂ} {c : R3 → R3 → ℂ} {L q Y H : ℕ}
variable {w : R3 → R3 → R3 → R3 → ℂ} {η T B ε : ℝ}

theorem indices_card (y : ℕ) : ((indices y).card:ℝ) = 3^(2*y) := by
  rw [indices,card_product,basisBox_card,box_num,two_mul,pow_add]
  norm_cast

theorem pieces {V : Type*} [AddCommMonoid V] (J : Finset R3) (y : ℕ) (g : R3 → R3 → V) :
    (∑ i ∈ indices y, ∑ D ∈ piece J i.1 i.2, g i.1 D) = ∑ M ∈ box y, ∑ D ∈ J, g M D := by
  rw [indices,sum_product]
  exact sum_congr rfl fun M hm => sum_fiberwise_of_maps_to (fun D _ => residue hm D) (g M)

theorem Family.expand (F : Family n x y N lam h J) (z : ℕ)
    (mu : R3 → ℤ) (a b : R3 → ℂ) (c : R3 → R3 → ℂ) :
    marked y z N lam h J mu a b c = ∑ i ∈ indices y, chunk z N lam h J mu a b c i := by
  unfold marked
  rw [← pieces]
  refine sum_congr rfl fun ⟨M,d⟩ hi => ?_
  have hm := (mem_product.mp hi).1
  have hM := (box_spec.mp hm).1
  refine sum_congr rfl fun D hd => ?_
  obtain ⟨hD,he⟩ := mem_filter.mp hd
  change D %ₘ M = d at he
  subst d
  have hc := F.cross hm hD
  rw [← sum_filter]
  symm
  refine sum_bij (fun v _ => entry lam h M (D %ₘ M) v) ?_ ?_ ?_ ?_
  · intro v hv
    exact mem_filter.mpr ⟨entry_mem hm _ _ _ hv,
      (target_eq F.valid.1 hM hc h v) ▸ dvd_mul_right M (target lam h M D v)⟩
  · exact fun _ _ _ _ he => entry_inj hM _ _ _ he
  · intro f hf
    obtain ⟨v,hv,he⟩ := (entry_iff F.valid.1 hm hc _ (mem_filter.mp hf).1).mp (mem_filter.mp hf).2
    exact ⟨v,hv,he⟩
  intro v _
  rw [← target_eq F.valid.1 hM hc, mul_divByMonic_cancel_left _ hM]
  simp only [target,Chowla05.slope,term,Chowla05.multiplier,shift,mul_one,mul_assoc]

theorem Family.block (F : Family n x y N lam h J) (hM : M ∈ box y) (d : R3)
    (ha : ∀ D ∈ J, ‖a₀ D‖ ≤ T) (hc : ∀ f ∈ box z, ‖c M f‖ ≤ T)
    (hw : ∀ D ∈ J, Single.Cert n r t D (label lam h M D) (box N) (w M D)) :
    Block n x z r t (Single.cost n r) T lam (offset lam h M) (piece J M d) (box N) (w M) a₀ (c M) := by
  have hd : piece J M d ⊆ J := filter_subset _ _
  refine ⟨fun _ hD => F.size_offset hM (hd hD),?_,fun _ hD _ hE => F.determinant hM hD hE,
    fun _ hD => ha _ (hd hD),fun _ hm hx => hc _ (box_spec.mpr ⟨hm,hx⟩),?_⟩
  · intro D hD
    obtain ⟨hm,_,hx,_⟩ := F.good _ (hd hD)
    exact ⟨mul_ne_zero (C_ne_zero.mpr (sign_ne F.valid.1)) hm.ne_zero,
      (natDegree_C_mul (sign_ne F.valid.1)).trans hx⟩
  intro D hD p hp
  exact axis_of_cert F.valid.1 (hw _ (hd hD)) hp (F.good _ (hd hD)).2.2.1
    (F.unit_offset hM (hd hD)) (fun _ hv => box_spec.mp (F.image hM (hd hD) hv))

theorem combine {ι : Type*} (I : Finset ι) (g : ι → ℂ) (E Z : ι → ℝ) {W R D : ℝ}
    (hI : (I.card:ℝ) = D) (hw : 0 ≤ W) (ht : 1 ≤ T) (hr : 0 ≤ R) (he : 0 ≤ ε)
    (hr' : ε + 4*ε*R ≤ T⁻¹)
    (hE : ∑ i ∈ I, E i ≤ D*W*((T^10)⁻¹)^2)
    (hZ : ∑ i ∈ I, Z i ≤ D*W*ε)
    (hg : ∀ i ∈ I, ‖g i‖^2 ≤ charge W B T ε R (E i) (Z i)) :
    ‖∑ i ∈ I, g i‖^2 ≤ 8*(D*W)^2*B^2*T⁻¹ := by
  have h₁ := (sum_le_sum hg).trans (sum_charge I E Z hI.le hw ht hr he hr' hE hZ)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I g) 2).trans ?_
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  refine (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)).trans_eq ?_
  rw [hI]
  ring

theorem Family.combined (F : Family n x y N lam h J) (A : Scale η n q L Y H r k l u K)
    (hp : permits n x y z r) (hmu : IsMobius3 mu)
    (ha : ∀ D ∈ J, ‖a₀ D‖ ≤ 3^u)
    (hb : ∀ f ∈ box (y+N), ‖b₀ f‖ ≤ B)
    (hc : ∀ M ∈ box y, ∀ f ∈ box z, ‖c M f‖ ≤ 3^u) :
    ‖marked y z N lam h J mu a₀ b₀ c‖^2 ≤ 8*((3:ℝ)^(n+y))^2*B^2*((3:ℝ)^u)⁻¹ := by
  let m := localM N r
  let t := lengthT N x z r m
  obtain ⟨w,hw,he⟩ := F.uniform (window (m := m) (t := t) A F.deg hp rfl rfl)
  have R := twinRate (m := m) (t := t) A F.deg hp rfl rfl
  have hi : (3:ℝ)^(2*y)*(3^(x-y)*3^N) = 3^(n+y) := by
    have := F.deg
    have := F.gap
    rw [← pow_add,← pow_add,show 2*y+(x-y+N)=n+y by omega]
  let E := fun M => defect r lam (offset lam h M) (w M) (box N)
  let Z := fun M => countBad (box N) lam (offset lam h M) (40*u)
  rw [F.expand,← hi]
  refine combine (indices y) _ (fun i => ∑ D ∈ piece J i.1 i.2, E i.1 D)
    (fun i => ∑ D ∈ piece J i.1 i.2, Z i.1 D) (indices_card y) (by positivity)
    (one_le_pow₀ (by norm_num)) (by unfold pairLoss; positivity) R.hε A.prices ?_ ?_ ?_
  · rwa [pieces,hi]
  · rw [pieces,hi]
    refine (sum_le_card_nsmul _ _ _ (fun M hm => (F.bad_count hm A.hdiv _).trans R.htail)).trans ?_
    rw [nsmul_eq_mul,box_real,← pow_add,← mul_assoc,← pow_add,
      show y+(x+N)=n+y by have := F.deg;omega]
  rintro ⟨M,d⟩ hi
  have hm := (mem_product.mp hi).1
  have hl : ((3:ℝ)^u)^9 ≤ 3^(x-y) := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    have := A.small
    have := hp.1
    omega
  exact R.cell (F.block (w := w) hm d ha (hc _ hm) (hw _ hm)) (countMonicBox_mem _)
    hmu (by exact_mod_cast A.hK) (by exact_mod_cast A.hprice)
    (by exact_mod_cast F.piece_card hm d) hl (fun _ hv => hb _ (entry_mem hm _ _ _ hv))

def tax (n d : ℕ) := ((n:ℝ)+1)^d
def fee (n d : ℕ) (f : R3) := tax n d * tau f^d
def rated (n d x : ℕ) (a : R3 → ℂ) := ∀ f ∈ box x, ‖a f‖ ≤ fee n d f
def rated₂ (n d y z : ℕ) (c : R3 → R3 → ℂ) :=
  ∀ M ∈ box y, ∀ f ∈ box z, ‖c M f‖ ≤ fee n d M * tau f^d
def saving (n L : ℕ) (s : ℂ) := ‖s‖ * tax n L ≤ 3^n

theorem tax_one (n d : ℕ) : 1 ≤ tax n d := one_le_pow₀ (by simp)
theorem tax_pos (n d : ℕ) : 0 < tax n d := lt_of_lt_of_le zero_lt_one (tax_one _ _)
theorem tax_add (n d e : ℕ) : tax n (d+e) = tax n d * tax n e := pow_add _ _ _
theorem tax_mono {d e : ℕ} (n : ℕ) (h : d ≤ e) : tax n d ≤ tax n e :=
  pow_le_pow_right₀ (by simp) h
theorem tax_inc {n m : ℕ} (d : ℕ) (h : n ≤ m) : tax n d ≤ tax m d :=
  pow_le_pow_left₀ (by positivity) (by gcongr) d
theorem tax_le {d : ℕ} (hf : f.Monic) : tax n d ≤ fee n d f :=
  le_mul_of_one_le_right (tax_pos _ _).le (one_le_pow₀ (one_le_tau hf))

def units (n K : ℕ) := ((n:ℝ)+1)*K

theorem units_large (hK : Sparse.DivCap (12*n) K) : 2 ≤ units n K ∨ n = 0 := by
  by_cases hn : n=0
  · exact .inr hn
  have h : 1 ≤ (K:ℝ) := (one_le_tau (monic_one (R := ZMod 3))).trans
    (divCap_tau hK monic_one (by simp))
  exact .inl (le_trans (by exact_mod_cast (by omega : 2 ≤ n+1))
    (le_mul_of_one_le_right (by positivity : 0 ≤ (n:ℝ)+1) h))

theorem tax_units (_hK : Sparse.DivCap (12*n) K) (hy : y ≤ n) (d : ℕ) :
    tax (n+y) d * ((K:ℝ)^d * K^d) ≤ units n K^(2*d) := by
  rw [units,mul_pow,← pow_add (K:ℝ),← two_mul, pow_mul ((n:ℝ)+1)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold tax
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [show (y:ℝ) ≤ n by exact_mod_cast hy]

theorem cap_fee {j d : ℕ} (hK : Sparse.DivCap (12*n) K) (hy : y ≤ n) (hj : j ≤ 12*n)
    (hf : f ∈ box j) : fee (n+y) d f ≤ units n K^(2*d) := by
  have h₁ := (one_le_tau (box_spec.mp hf).1).trans
    (divCap_tau hK (box_spec.mp hf).1 ((box_spec.mp hf).2.le.trans hj))
  refine le_trans ?_ (tax_units hK hy d)
  have ht := divCap_tau hK (box_spec.mp hf).1 ((box_spec.mp hf).2.le.trans hj)
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (tau_nonneg _) ht d).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁))) (tax_pos _ _).le

theorem cap_fee₂ {d : ℕ} (hK : Sparse.DivCap (12*n) K) (hy : y ≤ n) (hz : z ≤ 12*n)
    (hM : M ∈ box y) (hf : f ∈ box z) : fee (n+y) d M * tau f^d ≤ units n K^(2*d) := by
  have ht := divCap_tau hK (box_spec.mp hf).1 ((box_spec.mp hf).2.le.trans hz)
  have ht' := divCap_tau hK (box_spec.mp hM).1 (by have := (box_spec.mp hM).2;omega)
  rw [fee,mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (tau_nonneg _) ht' d)
    (pow_le_pow_left₀ (tau_nonneg _) ht d) (pow_nonneg (tau_nonneg _) _) (by positivity))
    (tax_pos _ _).le) (tax_units hK hy d)

theorem clear_charge {v : ℂ} (ht : 0 < T)
    (hv : ‖v‖^2 ≤ 8*((3:ℝ)^n)^2*B^2*T⁻¹)
    (hb : 8*B^2*(tax n L)^2 ≤ T) : saving n L v := by
  have hs : (‖v‖ * tax n L)^2 ≤ ((3:ℝ)^n)^2 := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans ?_
    calc
      _ = (3^n)^2 * (8*B^2*tax n L^2*T⁻¹) := by ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (by rw [← div_eq_mul_inv,div_le_iff₀ ht,one_mul];exact hb)
  exact le_of_sq_le_sq hs (by positivity)

theorem Family.estimate {d : ℕ} (F : Family n x y N lam h J)
    (A : Scale η n (3+4*d+4*L) L Y H r k l u K) (hp : permits n x y z r)
    (hmu : IsMobius3 mu) (ha : ∀ D ∈ J, ‖a₀ D‖ ≤ fee (n+y) d D)
    (hb : rated (n+y) d (y+N) b₀) (hc : rated₂ (n+y) d y z c) :
    saving (n+y) L (marked y z N lam h J mu a₀ b₀ c) := by
  have hy : y ≤ n := by have := F.gap; have := F.deg; omega
  have hz : z ≤ 12*n := by unfold permits at hp; omega
  have hx : x ≤ 12*n := by have := F.deg;omega
  have hN : y+N ≤ 12*n := by have := F.deg;omega
  have hU := (units_large A.hdiv).resolve_right (by have := A.hn;omega)
  have hu : 1 ≤ units n K := by linarith
  have htop : units n K^(3+4*d+4*L) ≤ 3^u := by rw [units,mul_pow]; exact A.bounds
  have hsmall := (pow_le_pow_right₀ hu (by omega : 2*d ≤ 3+4*d+4*L)).trans htop
  have h₁ (D : R3) (hd : D ∈ J) := (ha D hd).trans ((cap_fee A.hdiv hy hx (F.row hd)).trans hsmall)
  have h₂ (f : R3) (hf : f ∈ box (y+N)) := (hb f hf).trans (cap_fee A.hdiv hy hN hf)
  have h₃ (M : R3) (hm : M ∈ box y) (f : R3) (hf : f ∈ box z) :=
    (hc M hm f hf).trans ((cap_fee₂ A.hdiv hy hz hm hf).trans hsmall)
  apply clear_charge (by positivity) (F.combined A hp hmu h₁ h₂ h₃)
  have ht : tax (n+y) L ≤ units n K^(2*L) := (tax_le (f := (1:R3)) monic_one).trans
    (cap_fee A.hdiv hy (Nat.zero_le _) (box_spec.mpr ⟨monic_one,natDegree_one⟩))
  have he : 8 ≤ units n K^3 := by simpa only [show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_left₀ (by norm_num) hU 3
  refine le_trans ?_ htop
  rw [pow_add,pow_add]
  have hg (a : ℕ) : (units n K^(2*a))^2 = units n K^(4*a) := by
    rw [← pow_mul,show 2*a*2=4*a by omega]
  rw [← hg d,← hg L]
  exact mul_le_mul (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    (pow_le_pow_left₀ (tax_pos _ _).le ht _) (sq_nonneg _) (mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _))

theorem zero_box : box 0 = {1} := by
  have h := Xmem 0
  rw [pow_zero] at h
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr h)
    (by rw [box_num,pow_zero,card_singleton])).symm

theorem one_tau : tau (1:R3) = 1 := by simp [tau,Selberg.div_one]

theorem shift_off (hl : lam = 1 ∨ lam = -1) (hh : h ≠ 0)
    (hs : ∀ f ∈ box n, C lam*f+h ∈ box n) : Shifted n lam h := ⟨hl,hh,hs⟩

variable {p i j s : ℕ}

theorem save_aux {v : ℂ} :
    ‖((3:ℂ)^n)⁻¹ * v‖ ≤ (tax n L)⁻¹ ↔ saving n L v := by
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_ofNat,← div_eq_inv_mul,
    div_le_iff₀ (by positivity),mul_comm _ ((3:ℝ)^n),← div_eq_mul_inv,le_div_iff₀ (tax_pos _ _)]
  rfl

theorem short_estimate (R : SingleBound n x z j L) (H : Shifted n lam h)
    (hmu : IsMobius3 mu) (ha : rated n j x a₀)
    (hcop : ∀ D ∈ box x, a₀ D ≠ 0 → IsCoprime D h)
    (hb : rated n j (n-x) b₀) (hc : rated₂ n j 0 z c) :
    saving n L (marked 0 z (n-x) lam h (box x) mu a₀ b₀ c) := by
  have hc' : rated n j z (c 1) := by
    intro f hf
    have hh := hc 1 (by simp [zero_box]) f hf
    simpa only [fee,one_tau,one_pow,mul_one] using hh
  have he := R lam h mu a₀ b₀ (c 1) (fun _ => 1) H.1 H.2.1 H.2.2 hmu
    ⟨rfl,fun _ _ => by simp,fun _ => norm_one⟩ hcop ha hb hc'
  rw [← save_aux]
  simp only [marked,zero_box,sum_singleton,zero_add,one_dvd,ite_true,divByMonic_one]
  simpa only [singleSum,mul_one,shift,tax,box] using he

def wide (n x y z p : ℕ) :=
  y+p ≤ x ∧ ((6*x+4*z+y+p ≤ n ∧ 11*x+12*z+2*y+p ≤ 2*n) ∨
    (7*x+6*z+p ≤ n+2*y ∧ 5*x+2*z+y+p ≤ n))

def Valid (s j L n : ℕ) :=
  ∀ x y z p : ℕ, n ≤ s*p → wide n x y z p →
    ∀ lam h J mu a b c, Shifted n lam h → IsMobius3 mu →
      (∀ D ∈ J, Eligible x h D) → (∀ D ∈ J, ‖a D‖ ≤ fee n j D) →
      rated n j (n-x) b → rated₂ n j y z c →
      saving n L (marked y z (n-x-y) lam h J mu a b c)

theorem valid_large (s j L : ℕ) : ∃ n₀, ∀ n ≥ n₀, Valid s j L n := by
  let η : ℝ := 1/(10*((s:ℝ)+1))
  obtain ⟨n₀,Y,H,hA⟩ := Scale.exists_scale η (by unfold η;positivity) (3+4*j+4*L) L
  refine ⟨2*n₀+1,?_⟩
  intro n hn x y z p hs hp lam h J mu a b c hh hmu hJ ha hb hc
  have hd := hp
  unfold wide at hd
  obtain ⟨r,k,l,u,K,A⟩ := hA (n-y) (by omega)
  have hr : 5000*r ≤ p := by
    have h₀ : (n:ℝ) ≤ s*(p:ℝ) := by exact_mod_cast hs
    have h₁ : ((n-y:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n y
    have h₂ := A.hη
    unfold η at h₂
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)] at h₂
    by_contra! h
    have h' : (p:ℝ) < 5000*r := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_left h'.le (Nat.cast_nonneg (α := ℝ) s)]
  have hp' : permits (n-y) x y z r := by unfold permits;omega
  have hm : n-y+y=n := by omega
  have hN : y+(n-x-y)=n-x := by omega
  have F : Family (n-y) x y (n-x-y) lam h J :=
    ⟨by omega,by have := A.hr;omega,by rwa [hm],hJ⟩
  simpa only [hm] using F.estimate A hp' hmu (by rwa [hm]) (by rwa [hm,hN]) (by rwa [hm])

def MarkedBound (s Y j L n : ℕ) :=
  ∀ x y z p : ℕ, n ≤ s*p → (n+1)^Y ≤ 3^x →
    (wide n x y z p ∨ y = 0 ∧ 7*x+6*z+p ≤ n) →
    ∀ lam h mu a b c, Shifted n lam h → IsMobius3 mu →
      (∀ D ∈ box x, a D ≠ 0 → Eligible x h D) → rated n j x a →
      rated n j (n-x) b → rated₂ n j y z c →
      saving n L (marked y z (n-x-y) lam h (box x) mu a b c)

theorem marked_large (s j L : ℕ) : ∃ Y n₀, ∀ n ≥ n₀, MarkedBound s Y j L n := by
  let η : ℝ := 1/((s:ℝ)+2)
  obtain ⟨n₀,Y,hR⟩ := short_row η (by unfold η;positivity)
    (by unfold η;rw [div_lt_iff₀ (by positivity)];linarith [(Nat.cast_nonneg (α := ℝ) s)]) j L
  obtain ⟨n₁,hw⟩ := valid_large s j L
  refine ⟨Y,n₀+n₁,?_⟩
  intro n hn x y z p hs hx hp lam h mu a b c hh hmu hJ ha hb hc
  rcases hp with hp|⟨rfl,hp⟩
  · let J := (box x).filter (fun D => a D ≠ 0)
    have he : marked y z (n-x-y) lam h J mu a b c = marked y z (n-x-y) lam h (box x) mu a b c := by
      refine sum_congr rfl fun M _ => sum_subset (filter_subset _ _) fun D hd hn => ?_
      have hz : a D = 0 := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hd,h⟩)
      simp [hz]
    rw [← he]
    exact hw n (by omega) x y z p hs hp lam h J mu a b c hh hmu
      (fun D hd => hJ _ (mem_filter.mp hd).1 (mem_filter.mp hd).2)
      (fun D hd => ha D (mem_filter.mp hd).1) hb hc
  have he : η*n ≤ p := by
    rw [show η = ((s:ℝ)+2)⁻¹ by unfold η; rw [one_div],← div_eq_inv_mul,div_le_iff₀ (by positivity)]
    nlinarith [show (n:ℝ) ≤ s*(p:ℝ) by exact_mod_cast hs]
  have hb' : 7*(x:ℝ)+6*z ≤ (1-η)*n := by
    linarith [show 7*(x:ℝ)+6*z+p ≤ n by exact_mod_cast hp]
  refine short_estimate (hR _ _ _ (by omega) hx hb') hh hmu ha ?_ hb hc
  intro D hd ha
  obtain ⟨_,hi,_,hd⟩ := hJ D hd ha
  exact hi.coprime_iff_not_dvd.mpr hd

/-- Split at x − 2p. On the larger shells take the whole mark. -/
def breakpoint (x y p : ℕ) := min y (x-2*p)

theorem split_range {a b e : ℕ} (ha : 19*a+200*p ≤ 3*n) (hb : 6*b+200*p ≤ n)
    (hx : x ≤ a) (hy : y ≤ b) (he : e ≤ 2*p)
    (hi : i ≤ breakpoint x y p) (hj : j ≤ b-breakpoint x y p) (hs : i+j=y)
    (hall : breakpoint x y p = y → i = y) :
    wide n x i (j+e) p ∨ i = 0 ∧ 7*x+6*(j+e)+p ≤ n := by
  unfold breakpoint at *
  unfold wide
  by_cases h : x ≤ 2*p
  · right;omega
  left
  refine ⟨by omega,?_⟩
  by_cases h' : y ≤ x-2*p
  · have := hall (min_eq_left h')
    by_cases hi : 6*x+y+9*p ≤ n
    · left;omega
    right;omega
  by_cases h'' : 2*i ≤ x
  · left;omega
  right;omega

open UniqueFactorizationMonoid

def mob : R3 → ℤ := Wave152A.moeb
def parity (f : R3) : ℂ := (-1)^(normalizedFactors f).card
abbrev divs := monicDivisors05

theorem mob_ok : IsMobius3 mob := by
  intro f
  unfold mob Wave152A.moeb
  refine ⟨by rintro rfl;exact moebius_zero, fun _ => ⟨?_,moebius_of_not_squarefree⟩⟩
  intro hs
  rw [hs.moebius_eq,normalizedFactors,Multiset.card_map]

theorem parity_norm (f : R3) : ‖parity f‖ = 1 := by simp [parity]
theorem parity_one : parity 1 = 1 := by simp [parity]
theorem parity_mul (hf : f.Monic) (hg : g.Monic) : parity (f*g) = parity f * parity g := by
  rw [parity,normalizedFactors_mul hf.ne_zero hg.ne_zero,Multiset.card_add,pow_add]
  rfl
theorem parity_prime (hi : Irreducible P) : parity P = -1 := by
  rw [parity,normalizedFactors_irreducible hi,Multiset.card_singleton,pow_one]

theorem divs_mem (hf : f.Monic) : D ∈ divs f ↔ D.Monic ∧ D ∣ f :=
  mem_monicDivisors05 hf.ne_zero

theorem div_box (hf : f ∈ box n) (hd : D ∈ box i) (h : D ∣ f) :
    f /ₘ D ∈ box (n-i) := by
  have he := natDegree_le_of_dvd h (box_spec.mp hf).1.ne_zero
  exact quotient hd hf (by have := (box_spec.mp hf).2; have := (box_spec.mp hd).2;omega)

theorem div_monic (hf : f.Monic) (hd : D.Monic) (h : D ∣ f) : (f /ₘ D).Monic :=
  hd.of_mul_monic_left (by rwa [mul_quot hd h])

theorem div_div (hd : D.Monic) (he : E.Monic) (h : D * E ∣ f) :
    f /ₘ (D*E) = f /ₘ D /ₘ E := by
  obtain ⟨g,rfl⟩ := h
  rw [mul_divByMonic_cancel_left _ (hd.mul he),mul_assoc,mul_divByMonic_cancel_left _ hd,
    mul_divByMonic_cancel_left _ he]

theorem sub_div (hd : D.Monic) (hf : D ∣ f) : D*E ∣ f ↔ E ∣ f /ₘ D := by
  obtain ⟨g,rfl⟩ := hf
  rw [mul_divByMonic_cancel_left _ hd,mul_dvd_mul_iff_left hd.ne_zero]

def slice (i : ℕ) (g : R3 → R3 → ℂ) (f : R3) :=
  ∑ D ∈ box i, if D ∣ f then g D (f /ₘ D) else 0

theorem slice_eq {w : R3 → R3 → ℂ} (hf : f.Monic) (i : ℕ) :
    slice i w f = ∑ D ∈ (divs f).filter (fun D => D.natDegree = i), w D (f /ₘ D) := by
  have he : (box i).filter (fun D => D ∣ f) = (divs f).filter (fun D => D.natDegree = i) := by
    ext D
    simp only [mem_filter,divs_mem hf,box_spec]
    tauto
  rw [slice,← sum_filter,he]

theorem slice_congr {w w' : R3 → R3 → ℂ} (hf : f.Monic)
    (h : ∀ D ∈ box i, ∀ g : R3, g.Monic → D*g=f → w D g=w' D g) :
    slice i w f = slice i w' f := by
  refine sum_congr rfl fun D hd => ?_
  split
  · exact h D hd _ (div_monic hf (box_spec.mp hd).1 ‹_›) (mul_quot (box_spec.mp hd).1 ‹_›)
  rfl

theorem slice_bound {w : R3 → R3 → ℂ} (hf : f.Monic)
    (h : ∀ D ∈ box i, ∀ g : R3, g.Monic → D*g=f → ‖w D g‖ ≤ B) (hb : 0 ≤ B) :
    ‖slice i w f‖ ≤ tau f * B := by
  rw [slice_eq hf]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ B ?_).trans ?_)
  · intro D hd
    obtain ⟨hd,hx⟩ := mem_filter.mp hd
    obtain ⟨hm,he⟩ := (divs_mem hf).mp hd
    exact h _ (box_spec.mpr ⟨hm,hx⟩) _ (div_monic hf hm he) (mul_quot hm he)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hb

theorem sum_slice (hi : i ≤ n) (w : R3 → R3 → ℂ) :
    ∑ f ∈ box n, slice i w f = ∑ D ∈ box i, ∑ g ∈ box (n-i), w D g := by
  rw [← split_sum n i hi w]
  exact sum_congr rfl fun _ hf => slice_eq (box_spec.mp hf).1 _

theorem split_slice (i j : ℕ) (w : R3 → R3 → R3 → ℂ) (f : R3) :
    slice i (fun D => slice j (w D)) f =
      slice (i+j) (fun E g => slice i (fun D M => w D M g) E) f := by
  let W := fun D M => if D*M ∣ f then w D M (f /ₘ (D*M)) else 0
  trans ∑ D ∈ box i, ∑ M ∈ box j, W D M
  · refine sum_congr rfl fun D hd => ?_
    have hm := (box_spec.mp hd).1
    by_cases hD : D ∣ f
    · rw [ite_eq_left hD]
      refine sum_congr rfl fun M hM => ?_
      unfold W
      by_cases h : D*M ∣ f
      · rw [ite_eq_left h,ite_eq_left ((sub_div hm hD).mp h), div_div hm (box_spec.mp hM).1 h]
      rw [ite_eq_right h,ite_eq_right (mt (sub_div hm hD).mpr h)]
    rw [ite_eq_right hD]
    exact (sum_eq_zero (fun M _ => ite_eq_right (fun h => hD (dvd_of_mul_right_dvd h)))).symm
  have he := sum_slice (n := i+j) (Nat.le_add_right i j) W
  rw [Nat.add_sub_cancel_left] at he
  rw [← he]
  refine sum_congr rfl fun E he => ?_
  by_cases hE : E ∣ f
  · rw [ite_eq_left hE]
    refine slice_congr (box_spec.mp he).1 fun D _ M _ h => ?_
    simp only [W,h,ite_eq_left hE]
  rw [ite_eq_right hE,slice_eq (box_spec.mp he).1]
  refine sum_eq_zero fun D hd => ?_
  obtain ⟨hm,hf⟩ := (divs_mem (box_spec.mp he).1).mp (mem_filter.mp hd).1
  simp only [W,mul_quot hm hf,ite_eq_right hE]

def divisor (i : ℕ) (a : R3 → ℂ) (f : R3) := slice i (fun D _ => a D) f

theorem gamma_slice (hf : f.Monic) (i : ℕ) (a : R3 → ℂ) :
    gamma mob i a f = slice i (fun D g => a D * mob g) f :=
  (slice_eq (w := fun D g => a D * mob g) hf i).symm

def isSquare (e : ℕ) (f : R3) := ∃ d ∈ box e, d^2 = f

theorem sq_unique (hf : f.Monic) (hg : g.Monic) (h : f^2=g^2) : f=g := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact h
  have hu := hf
  rw [h,Monic,leadingCoeff_neg,hg.leadingCoeff] at hu
  exact (by decide : (-1:ZMod 3) ≠ 1).elim hu

theorem sq_sum (e : ℕ) (w : R3 → ℂ) :
    (∑ d ∈ box e, w (d^2)) = ∑ g ∈ box (2*e), if isSquare e g then w g else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun d _ => d^2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    obtain ⟨hm,hx⟩ := box_spec.mp hd
    exact mem_filter.mpr ⟨box_spec.mpr ⟨hm.pow 2,by rw [hm.natDegree_pow,hx]⟩,d,hd,rfl⟩
  · exact fun _ ha _ hb h => sq_unique (box_spec.mp ha).1 (box_spec.mp hb).1 h
  intro g hg
  obtain ⟨d,hd,h⟩ := (mem_filter.mp hg).2
  exact ⟨d,hd,h⟩

def wild (p : ℕ) (f : R3) := ∃ d : R3, d.Monic ∧ p ≤ d.natDegree ∧ d^2 ∣ f
theorem wild_card (n p : ℕ) :
    ((box n).filter (wild p)).card ≤ (n+1)*3^(n-p) :=
  tail05_square_card _ _ _ (fun _ hf =>
    ⟨(box_spec.mp (mem_filter.mp hf).1).1,(box_spec.mp (mem_filter.mp hf).1).2,(mem_filter.mp hf).2⟩)
theorem wild_of_dvd (hd : D ∣ f) (hw : wild p D) : wild p f := by
  obtain ⟨d,hm,hx,he⟩ := hw
  exact ⟨d,hm,hx,dvd_trans he hd⟩

def clean (p : ℕ) (f : R3) := ¬wild p f

theorem clean_dvd (hd : D ∣ f) (hw : clean p f) : clean p D :=
  fun h => hw (wild_of_dvd hd h)

def sqTerm (e : ℕ) (f : R3) :=
  slice (2*e) (fun D g => if isSquare e D then (mob g : ℂ) else 0) f

theorem sqTerm_eq (f : R3) (e : ℕ) :
    sqTerm e f = ∑ d ∈ box e, if d^2 ∣ f then (mob (f /ₘ (d^2)) : ℂ) else 0 := by
  rw [sq_sum e (fun D => if D ∣ f then (mob (f /ₘ D) : ℂ) else 0)]
  refine sum_congr rfl fun D _ => ?_
  by_cases h : D ∣ f <;> simp [h]

theorem parity_expand (hf : f.Monic) (hc : clean p f) :
    parity f = ∑ e ∈ range p, sqTerm e f := by
  let W := fun d : R3 => if d^2 ∣ f then (mob (f /ₘ (d^2)) : ℂ) else 0
  have he : parity f = ∑ d ∈ Wave152A.MDle (f.natDegree/2), W d := by
    have hh := congrArg (Int.cast (R := ℂ)) (Wave152A.sqSum_eq_liou _ _ hf rfl)
    rw [Wave152A.sqSum,Int.cast_sum,Wave152A.liou,Int.cast_pow,Int.cast_neg,Int.cast_one] at hh
    refine hh.symm.trans (sum_congr rfl fun d hd => ?_)
    have hm := (Wave152A.mem_MDle.mp hd).1
    simp only [W,mob,divByMonic_eq_div _ (hm.pow 2),Int.cast_ite,Int.cast_zero]
  let S := (Wave152A.MDle (F := ZMod 3) (f.natDegree/2)).filter (fun d => d.natDegree < p)
  have he' : parity f = ∑ d ∈ S, W d := by
    rw [he]
    symm
    refine sum_subset (filter_subset _ _) fun d hd hn => ?_
    have hx : p ≤ d.natDegree := le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hd,h⟩))
    exact ite_eq_right (fun h => hc ⟨d,(Wave152A.mem_MDle.mp hd).1,hx,h⟩)
  have hm (d : R3) (hd : d ∈ S) : d.natDegree ∈ range p := mem_range.mpr (mem_filter.mp hd).2
  rw [he',← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun e he => ?_
  rw [sqTerm_eq]
  have ha : (S.filter (fun d => d.natDegree=e)) ⊆ box e := by
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    exact box_spec.mpr ⟨(Wave152A.mem_MDle.mp (mem_filter.mp hd).1).1,h⟩
  refine sum_subset ha fun d hd hn => ?_
  refine ite_eq_right fun h => hn ?_
  have ht := natDegree_le_of_dvd h hf.ne_zero
  obtain ⟨hm,hx⟩ := box_spec.mp hd
  rw [hm.natDegree_pow] at ht
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨Wave152A.mem_MDle.mpr ⟨hm,by omega⟩,
    hx.trans_lt (mem_range.mp he)⟩,hx⟩

def carry (j e : ℕ) (a : R3 → ℂ) (f : R3) :=
  slice j (fun D M => if isSquare e M then parity D * a D else 0) f

def signedDiv (j : ℕ) (a : R3 → ℂ) (f : R3) := parity f * divisor j a f
def approx (j p : ℕ) (a : R3 → ℂ) (f : R3) :=
  ∑ e ∈ range p, gamma mob (j+2*e) (carry j e a) f

theorem carried (hf : f.Monic) (j e : ℕ) (a : R3 → ℂ) :
    gamma mob (j+2*e) (carry j e a) f =
      slice j (fun D M => parity D * a D * sqTerm e M) f := by
  let w := fun D M g => (if isSquare e M then parity D*a D else 0) * (mob g:ℂ)
  rw [gamma_slice hf]
  trans slice (j+2*e) (fun E g => slice j (fun D M => w D M g) E) f
  · refine slice_congr hf fun E he g _ _ => ?_
    simp only [carry,slice,sum_mul,w,ite_mul,zero_mul]
  rw [← split_slice]
  refine slice_congr hf fun D _ g _ _ => ?_
  simp only [sqTerm,slice,w,mul_sum]
  refine sum_congr rfl fun M _ => ?_
  by_cases hm : M ∣ g <;> by_cases hs : isSquare e M <;> simp [hm,hs]

theorem signed_eq (hf : f.Monic) (hc : clean p f) (j : ℕ) (a : R3 → ℂ) :
    signedDiv j a f = approx j p a f := by
  simp only [signedDiv,divisor,approx,carried hf,slice,mul_sum]
  rw [sum_comm (s := range p)]
  refine sum_congr rfl fun D hd => ?_
  by_cases h : D ∣ f
  · have hm := (box_spec.mp hd).1
    have hg := div_monic hf hm h
    have hh : f /ₘ D ∣ f := ⟨D, by rw [mul_comm,mul_quot hm h]⟩
    have he : parity f = parity D * parity (f /ₘ D) :=
      (congrArg parity (mul_quot hm h).symm).trans (parity_mul hm hg)
    simp only [h,ite_true,← mul_sum,he,parity_expand hg (clean_dvd hh hc)]
    ring
  simp [h]

def light (j : ℕ) (a : R3 → ℂ) := ∀ f ∈ box j, ‖a f‖ ≤ 1

theorem carry_bound (hf : f.Monic) (ha : light j a₀) (e : ℕ) :
    ‖carry j e a₀ f‖ ≤ tau f := by
  rw [← mul_one (tau f)]
  refine slice_bound hf (fun D hd M _ _ => ?_) zero_le_one
  split
  · rw [norm_mul,parity_norm,one_mul]; exact ha _ hd
  simp

theorem divisor_bound (hf : f.Monic) (ha : light j a₀) : ‖divisor j a₀ f‖ ≤ tau f := by
  rw [← mul_one (tau f)]
  exact slice_bound hf (fun D hd _ _ _ => ha _ hd) zero_le_one

theorem signed_bound (hf : f.Monic) (ha : light j a₀) : ‖signedDiv j a₀ f‖ ≤ tau f := by
  rw [signedDiv,norm_mul,parity_norm,one_mul]
  exact divisor_bound hf ha

theorem approx_bound (hf : f.Monic) (ha : light j a₀) (p : ℕ) :
    ‖approx j p a₀ f‖ ≤ p * tau f^2 := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (tau f^2) ?_).trans_eq
    (by rw [nsmul_eq_mul,card_range]))
  intro e _
  rw [gamma_slice hf,sq]
  refine slice_bound hf (fun D hd g _ he => ?_) (tau_nonneg _)
  have hm := (box_spec.mp hd).1
  have hh := tau_dvd hm hf (show D ∣ f from ⟨_,he.symm⟩)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mu_bound mob_ok _)).trans
    ((carry_bound hm ha _).trans hh)

theorem tax_succ (n d : ℕ) : tax n (d+1) = tax n d * ((n:ℝ)+1) := pow_succ _ _
theorem tax_big (hn : 1 ≤ n) : 2 ≤ (n:ℝ)+1 := by exact_mod_cast (show 2 ≤ n+1 by omega)

theorem saving.weaken {v : ℂ} (h : saving n L v) (hi : i ≤ L) : saving n i v :=
  le_trans (mul_le_mul_of_nonneg_left (tax_mono n hi) (norm_nonneg _)) h

theorem saving.add {v w : ℂ} (h : saving n (L+1) v) (g : saving n (L+1) w)
    (hn : 1 ≤ n) : saving n L (v+w) := by
  unfold saving at *
  rw [tax_succ,mul_left_comm] at h g
  refine (mul_le_mul_of_nonneg_right (norm_add_le v w) (tax_pos _ _).le).trans ?_
  have hh := mul_le_mul_of_nonneg_left (tax_big hn) (norm_nonneg v)
  have hg := mul_le_mul_of_nonneg_left (tax_big hn) (norm_nonneg w)
  nlinarith [mul_le_mul_of_nonneg_right hh (tax_pos n L).le,
    mul_le_mul_of_nonneg_right hg (tax_pos n L).le]

theorem saving.neg {v : ℂ} (h : saving n L v) : saving n L (-v) := by
  rwa [saving,norm_neg]

theorem saving.sub {v w : ℂ} (h : saving n (L+1) v) (g : saving n (L+1) w)
    (hn : 1 ≤ n) : saving n L (v-w) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg hn

theorem save_sum {α : Type*} {I : Finset α} {a : α → ℂ} (hI : I.card ≤ n+1)
    (hs : ∀ i ∈ I, saving n (L+1) (a i)) : saving n L (∑ i ∈ I, a i) := by
  have ht : 0 < (n:ℝ)+1 := by positivity
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc,← tax_succ]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (tax_pos _ _).le).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ ((3:ℝ)^n) hs).trans ?_
  rw [nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hI) (by positivity)

theorem save_zero (n L : ℕ) : saving n L 0 := by simp [saving]

def rare (n l : ℕ) (P : R3 → Prop) := (((box n).filter P).card:ℝ)*tax n l ≤ 3^n

theorem rare.weaken {P : R3 → Prop} (h : rare n L P) (hi : i ≤ L) : rare n i P :=
  le_trans (mul_le_mul_of_nonneg_left (tax_mono n hi) (Nat.cast_nonneg _)) h

theorem rare.mono {P Q : R3 → Prop} (h : rare n L P) (hq : ∀ f ∈ box n, Q f → P f) :
    rare n L Q := by
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_))
    (tax_pos _ _).le) h
  exact fun _ hf => mem_filter.mpr ⟨(mem_filter.mp hf).1,hq _
    (mem_filter.mp hf).1 (mem_filter.mp hf).2⟩

theorem rare_of_card {P : R3 → Prop} (hp : p ≤ n)
    (h : ((box n).filter P).card ≤ (n+1)^j * 3^(n-p))
    (hb : (n+1)^(j+L) ≤ 3^p) : rare n L P := by
  have h' : ((box n).filter P).card * (n+1)^L ≤ 3^n := by
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [mul_right_comm,← pow_add]
    exact (Nat.mul_le_mul_right _ hb).trans_eq (by rw [← pow_add,Nat.add_sub_of_le hp])
  unfold rare tax
  exact_mod_cast h'

theorem rare_wild (hp : p ≤ n) (hb : (n+1)^(1+L) ≤ 3^p) : rare n L (wild p) :=
  rare_of_card (j := 1) hp (by simpa using wild_card n p) hb

theorem Shifted.perm (H : Shifted n lam h) : (box n).image (shift lam h) = box n :=
  eq_of_subset_of_card_le (image_subset_iff.mpr H.2.2)
    (by rw [card_image_of_injective _ H.inj])

theorem Shifted.reindex {V : Type*} [AddCommMonoid V] (H : Shifted n lam h)
    (g : R3 → V) : ∑ f ∈ box n, g (shift lam h f) = ∑ f ∈ box n, g f :=
  (sum_image (g := shift lam h) (s := box n) (f := g) H.inj.injOn).symm.trans
    (congrArg (fun s => ∑ f ∈ s, g f) H.perm)

theorem rare.pull {P : R3 → Prop} (hP : rare n L P) (H : Shifted n lam h) :
    rare n L (fun f => P (shift lam h f)) := by
  have h : ((box n).filter (fun f => P (shift lam h f))).card = ((box n).filter P).card := by
    simp only [card_filter]
    exact H.reindex (fun f => if P f then 1 else 0)
  rwa [rare,h]

def loss (d L : ℕ) := 2*L+2*d+2^(4*d)
def major (n d : ℕ) (f g : R3) := tax n d * (tau f^d * tau g^d)

theorem major_mono (hf : f.Monic) (hg : g.Monic) (h : i ≤ j) :
    major n i f g ≤ major n j f g := by
  have := tau_nonneg f
  have := tau_nonneg g
  exact mul_le_mul (tax_mono n h) (mul_le_mul (pow_le_pow_right₀ (one_le_tau hf) h)
    (pow_le_pow_right₀ (one_le_tau hg) h) (by positivity) (by positivity)) (by positivity) (tax_pos _ _).le

theorem major_moment (H : Shifted n lam h) (hn : 1 ≤ n) (d : ℕ) :
    (∑ f ∈ box n, major n d f (shift lam h f)^2) ≤ 3^n*tax n (2*d+2^(4*d)) := by
  have hp (f g : R3) : (tau f^d*tau g^d)^2 ≤ tau f^(4*d)+tau g^(4*d) := by
    rw [Nat.mul_comm 4,pow_mul,pow_mul]
    nlinarith [sq_nonneg ((tau f^d)^2-(tau g^d)^2),sq_nonneg (tau f^d*tau g^d)]
  let V := fun f => tau f^(4*d)
  have hv : ∑ f ∈ box n, V f ≤ 3^n*tax n (2^(4*d)-1) := tau_moment _ _
  have hv' := (H.reindex V).le.trans hv
  have hc : ∑ f ∈ box n, (tau f^d*tau (shift lam h f)^d)^2 ≤ 3^n*tax n (2^(4*d)) := by
    refine (sum_le_sum (s := box n) fun f _ => hp f (shift lam h f)).trans ?_
    rw [sum_add_distrib]
    refine (add_le_add hv hv').trans ?_
    have he : tax n (2^(4*d)) = tax n (2^(4*d)-1)*((n:ℝ)+1) := by
      rw [← tax_succ,Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))]
    rw [he,← mul_assoc,← two_mul,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (tax_big hn) (mul_nonneg (by positivity) (tax_pos _ _).le)
  simp only [major,mul_pow,← mul_sum]
  rw [tax_add,two_mul,tax_add,← sq,mul_left_comm]
  simp only [mul_pow] at hc
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

theorem save_rare {P : R3 → Prop} (H : Shifted n lam h) (hn : 1 ≤ n)
    (hr : rare n (loss j L) P) (w : R3 → ℂ)
    (hs : ∀ f ∈ box n, ¬P f → w f = 0)
    (hw : ∀ f ∈ box n, ‖w f‖ ≤ major n j f (shift lam h f)) :
    saving n L (∑ f ∈ box n, w f) := by
  let S := (box n).filter P
  have he : ∑ f ∈ box n, w f = ∑ f ∈ S, w f :=
    (sum_subset (filter_subset _ _) (fun f hf hn => hs _ hf fun h => hn (mem_filter.mpr ⟨hf,h⟩))).symm
  have hh : ∑ f ∈ S, ‖w f‖^2 ≤ 3^n*tax n (2*j+2^(4*j)) := by
    apply le_trans _ (major_moment H hn j)
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
      (sum_le_sum fun f hf => pow_le_pow_left₀ (norm_nonneg _) (hw f hf) _)
  have hu : ‖∑ f ∈ S, w f‖^2 ≤ (S.card:ℝ)*(3^n*tax n (2*j+2^(4*j))) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
      (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)))
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans ?_
  unfold rare loss at hr
  rw [Nat.add_assoc,tax_add,two_mul,tax_add,← sq] at hr
  refine le_trans (le_of_eq ?_) (show _ ≤ ((3:ℝ)^n)^2 from
    (mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ 3^n)).trans_eq (sq _).symm)
  dsimp [S]
  ring

def decomp (b d : ℕ) (f M : R3) :=
  M.Monic ∧ M ∣ f ∧ M.natDegree ≤ d ∧ f.natDegree ≤ M.natDegree+(b-d)
def factorable (b y : ℕ) (a : R3 → ℂ) :=
  ∀ f ∈ box y, a f ≠ 0 → ∀ d ≤ b, ∃ M, decomp b d f M

def cuts (b d y : ℕ) :=
  (range (y+1)).filter (fun i => i ≤ d ∧ y-i ≤ b-d ∧ (d=y → i=y))

theorem cuts_card (b d y : ℕ) : (cuts b d y).card ≤ y+1 :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem cuts_le {b d : ℕ} (hi : i ∈ cuts b d y) : i ≤ y :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)

def splitWeight (D : R3 → R3) (a : R3 → ℂ) (M B : R3) :=
  if D (M*B) = M then parity M * a (M*B) else 0

theorem pick {b d : ℕ} (hy : y ≤ b) (hd : d ≤ y) (ha : factorable b y a₀) :
    ∃ D : R3 → R3, ∀ f ∈ box y, a₀ f ≠ 0 → (D f).Monic ∧ D f ∣ f ∧
      (D f).natDegree ∈ cuts b d y := by
  have h (f : R3) (hf : f ∈ box y) (hne : a₀ f ≠ 0) :
      ∃ M : R3, M.Monic ∧ M ∣ f ∧ M.natDegree ∈ cuts b d y := by
    obtain ⟨hm,hx⟩ := box_spec.mp hf
    by_cases he : d = y
    · exact ⟨f,hm,dvd_refl _,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩⟩
    obtain ⟨M,hm,hdiv,hu,hv⟩ := ha f hf hne d (hd.trans hy)
    exact ⟨M,hm,hdiv,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩⟩
  choose! D hD using h
  exact ⟨D,hD⟩

theorem split_light (ha : light y a₀) (D : R3 → R3) (hi : i ≤ y) (hm : M ∈ box i) :
    light (y-i) (splitWeight D a₀ M) := by
  intro B hb
  unfold splitWeight
  split
  · rw [norm_mul,parity_norm,one_mul]
    exact ha _ (by simpa only [Nat.add_sub_of_le hi] using box_mul hm hb)
  simp

def inner (i j : ℕ) (c : R3 → R3 → ℂ) (g : R3) :=
  slice i (fun M => signedDiv j (c M)) g

def proxy (i j p : ℕ) (c : R3 → R3 → ℂ) (g : R3) :=
  slice i (fun M => approx j p (c M)) g

theorem rejoin (D : R3 → R3) (a : R3 → ℂ) (hf : f.Monic) (hi : i ≤ y) :
    inner i (y-i) (splitWeight D a) f =
      slice y (fun E _ => if (D E).Monic ∧ D E ∣ E ∧ (D E).natDegree = i then
        parity f * a E else 0) f := by
  let w := fun M B Z => parity (B*Z)*splitWeight D a M B
  have he : inner i (y-i) (splitWeight D a) f = slice i (fun M => slice (y-i) (w M)) f := by
    refine slice_congr hf fun M _ g hg _ => ?_
    rw [signedDiv,divisor,slice_eq hg,mul_sum,slice_eq hg]
    refine sum_congr rfl fun B hb => ?_
    obtain ⟨hm,hd⟩ := (divs_mem hg).mp (mem_filter.mp hb).1

    simp only [w,mul_quot hm hd]
  rw [he,split_slice,Nat.add_sub_of_le hi]
  refine slice_congr hf fun E hE g hg hef => ?_
  have hm := (box_spec.mp hE).1
  have hn : ∀ M ∈ (divs E).filter (fun M => M.natDegree=i),
      w M (E /ₘ M) g = if D E = M then parity f*a E else 0 := by
    intro M hd
    obtain ⟨hd,hdiv⟩ := (divs_mem hm).mp (mem_filter.mp hd).1
    have hb := div_monic hm hd hdiv
    simp only [w,splitWeight,mul_quot hd hdiv]
    split
    · have ht := parity_mul hd (hb.mul hg)
      rw [← mul_assoc,mul_quot hd hdiv,hef] at ht
      rw [ht];ring
    simp
  rw [slice_eq hm,sum_congr rfl hn]
  simp only [sum_ite_eq,mem_filter,divs_mem hm,and_assoc]

theorem signed_split {S : Finset ℕ} {D : R3 → R3}
    (hD : ∀ g ∈ box y, a₀ g ≠ 0 → (D g).Monic ∧ D g ∣ g ∧ (D g).natDegree ∈ S)
    (hS : ∀ i ∈ S, i ≤ y) (hf : f.Monic) :
    signedDiv y a₀ f = ∑ i ∈ S, inner i (y-i) (splitWeight D a₀) f := by
  rw [sum_congr rfl (fun i hi => rejoin D a₀ hf (hS i hi))]
  simp only [signedDiv,divisor,slice_eq hf,mul_sum]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun E hE => ?_
  by_cases ha : a₀ E = 0
  · simp [ha]
  obtain ⟨hE,hy⟩ := mem_filter.mp hE
  obtain ⟨hm,hd,hi⟩ := hD E (box_spec.mpr ⟨((divs_mem hf).mp hE).1,hy⟩) ha
  simp [hm,hd,hi]

theorem proxy_eq (hf : f.Monic) (hw : clean p f) (i j : ℕ) (c : R3 → R3 → ℂ) :
    inner i j c f = proxy i j p c f := by
  refine slice_congr hf fun M _ g hg h => ?_
  exact signed_eq hg (clean_dvd (show g ∣ f from ⟨M,h.symm.trans (mul_comm M g)⟩) hw) _ _

theorem proxy_bound (hf : f.Monic) (hc : ∀ M ∈ box i, light j (c M)) (p : ℕ) :
    ‖proxy i j p c f‖ ≤ p*tau f^3 := by
  rw [show (p:ℝ)*tau f^3=tau f*(p*tau f^2) by ring]
  refine slice_bound hf (fun M hm g hg h => ?_) (by positivity)
  have ht := tau_dvd hg hf (show g ∣ f from ⟨M,h.symm.trans (mul_comm M g)⟩)
  exact (approx_bound hg (hc M hm) _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_nonneg _) ht _) (Nat.cast_nonneg _))

theorem approx_error {S : Finset ℕ} {D : R3 → R3} (ha : light y a₀)
    (hy : y ≤ n) (hp : p ≤ n) (hn : 1 ≤ n)
    (hS : ∀ i ∈ S, i ≤ y) (hf : f.Monic) :
    ‖signedDiv y a₀ f - ∑ i ∈ S, proxy i (y-i) p (splitWeight D a₀) f‖ ≤ tax n 3*tau f^3 := by
  have ht := one_le_tau hf
  have ht' := tau_nonneg f
  have hh : (S.card:ℝ) ≤ (n:ℝ)+1 := by
    have hs : S ⊆ range (n+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le ((hS i hi).trans hy))
    exact_mod_cast (card_le_card hs).trans_eq (card_range _)
  have hu : tau f ≤ tau f^3 := by simpa using pow_le_pow_right₀ ht (by decide : 1 ≤ 3)
  have hv := sum_le_card_nsmul S _ _ (fun i hi => proxy_bound hf
    (c := splitWeight D a₀) (fun M hm => split_light ha D (hS i hi) hm) p)
  rw [nsmul_eq_mul] at hv
  refine (norm_sub_le _ _).trans ((add_le_add (signed_bound hf ha) ((norm_sum_le _ _).trans
    (hv.trans (mul_le_mul_of_nonneg_right hh (by positivity))))).trans ?_)
  have hh' : 1+((n:ℝ)+1)*p ≤ tax n 3 := by
    have he := pow_le_pow_right₀ ((by norm_num : (1:ℝ) ≤ 2).trans (tax_big hn)) (by decide : 2 ≤ 3)
    exact le_trans (by nlinarith [show (p:ℝ) ≤ n by exact_mod_cast hp]) he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ tau f^3))
  rw [add_mul 1,one_mul,mul_assoc ((n:ℝ)+1)]
  exact add_le_add hu le_rfl

def source (x : ℕ) (a b : R3 → ℂ) (f : R3) :=
  slice x (fun D v => a D * b v) f

def corr (n : ℕ) (lam : ZMod 3) (h : R3) (a b : R3 → ℂ) :=
  ∑ f ∈ box n, a f * b (shift lam h f)

theorem source_sum (hx : x ≤ n) (a b c : R3 → ℂ) :
    (∑ f ∈ box n, source x a b f * c f) =
      ∑ D ∈ box x, ∑ v ∈ box (n-x), a D*b v*c (D*v) := by
  rw [← sum_slice hx (fun D v => a D*b v*c (D*v))]
  refine sum_congr rfl fun f hf => ?_
  rw [source,slice_eq (box_spec.mp hf).1,sum_mul,slice_eq (box_spec.mp hf).1]
  refine sum_congr rfl fun D hd => ?_
  obtain ⟨hm,hh⟩ := (divs_mem (box_spec.mp hf).1).mp (mem_filter.mp hd).1
  rw [mul_quot hm hh]

theorem proxy_sum (hx : x+i ≤ n) (lam : ZMod 3) (h : R3)
    (p j : ℕ) (a b : R3 → ℂ) (c : R3 → R3 → ℂ) :
    corr n lam h (source x a b) (proxy i j p c) =
      ∑ e ∈ range p, marked i (j+2*e) (n-x-i) lam h (box x) mob a b
        (fun M => carry j e (c M)) := by
  unfold corr
  rw [source_sum (by omega : x ≤ n) a b (fun f => proxy i j p c (shift lam h f))]
  simp only [proxy,slice,approx,marked,Nat.add_sub_of_le (by omega : i ≤ n-x)]
  rw [sum_comm (s := range p)]
  conv_lhs => enter [2,D,2,v]; rw [mul_sum]
  conv_lhs => enter [2,D];rw [sum_comm]
  rw [sum_comm (s := box x)]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_comm (t := box x) (s := range p)]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm (t := box (n-x)) (s := range p)]
  refine sum_congr rfl fun v _ => ?_
  by_cases hh : M ∣ shift lam h (D*v)
  · simp only [hh,ite_true,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp [hh]

def mild (j : ℕ) (a : R3 → ℂ) := ∀ f ∈ box j, ‖a f‖ ≤ tau f

theorem source_bound (ha : light x a₀) (hb : mild (n-x) b₀) (hf : f ∈ box n) :
    ‖source x a₀ b₀ f‖ ≤ tau f^2 := by
  have hm := (box_spec.mp hf).1
  rw [sq]
  refine slice_bound hm (fun D hd g hg he => ?_) (tau_nonneg _)
  have hgn : g ∈ box (n-x) := by
    have hx := (box_spec.mp hd).2
    have hh := (box_spec.mp hf).2
    rw [← he,((box_spec.mp hd).1).natDegree_mul hg,hx] at hh
    exact box_spec.mpr ⟨hg,by omega⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha _ hd)).trans ((hb _ hgn).trans
    (tau_dvd hg hm ⟨_,he.symm.trans (mul_comm _ _)⟩))

theorem mild.rated (ha : mild x a₀) (n : ℕ) : rated n 1 x a₀ := by
  intro f hf
  rw [fee,pow_one]
  exact (ha f hf).trans (le_mul_of_one_le_left (tau_nonneg _) (tax_one _ _))

theorem light.mild (ha : light x a₀) : mild x a₀ :=
  fun _ hd => (ha _ hd).trans (one_le_tau (box_spec.mp hd).1)

theorem carry_rated (hc : ∀ M ∈ box i, light j (c M)) (n e : ℕ) :
    rated₂ n 1 i (j+2*e) (fun M => carry j e (c M)) := by
  intro M hm f hf
  rw [pow_one]
  exact (carry_bound (box_spec.mp hf).1 (hc _ hm) e).trans
    (le_mul_of_one_le_left (tau_nonneg _) ((tax_one _ _).trans (tax_le (box_spec.mp hm).1)))

theorem proxy_save {a b : ℕ} (R : MarkedBound s Y 1 (L+1) n)
    (H₀ : Shifted n lam h) (hs : n ≤ s*p)
    (ha : 19*a+200*p ≤ 3*n) (hb : 6*b+200*p ≤ n)
    (hx : x ≤ a) (hy : y ≤ b) (hx' : (n+1)^Y ≤ 3^x)
    (hi : i ∈ cuts b (breakpoint x y p) y)
    (ha₀ : light x a₀) (hb₀ : mild (n-x) b₀)
    (hJ : ∀ D ∈ box x, a₀ D ≠ 0 → Eligible x h D)
    (hc : ∀ M ∈ box i, light (y-i) (c M)) :
    saving n L (corr n lam h (source x a₀ b₀) (proxy i (y-i) p c)) := by
  have hii := cuts_le hi
  obtain ⟨_,hi',hj',hall⟩ := mem_filter.mp hi
  rw [proxy_sum (by omega : x+i ≤ n)]
  refine save_sum (by rw [card_range];omega) fun e he => ?_
  have he' := mem_range.mp he
  exact R x i (y-i+2*e) p hs hx' (split_range ha hb hx hy (by omega) hi' hj'
    (Nat.add_sub_of_le hii) hall) lam h mob _ _ _ H₀ mob_ok hJ (ha₀.mild.rated n)
    (hb₀.rated n) (carry_rated hc n e)

theorem shells {a b : ℕ} (R : MarkedBound s Y 1 (L+3) n)
    (H₀ : Shifted n lam h) (hn : 1 ≤ n) (hs : n ≤ s*p)
    (ha : 19*a+200*p ≤ 3*n) (hb : 6*b+200*p ≤ n)
    (hx : x ≤ a) (hy : y ≤ b) (hx' : (n+1)^Y ≤ 3^x)
    (hw : rare n (loss 3 (L+1)) (wild p))
    (ha₀ : light x a₀) (hb₀ : mild (n-x) b₀)
    (hJ : ∀ D ∈ box x, a₀ D ≠ 0 → Eligible x h D)
    {g : R3 → ℂ} (hg : light y g) (hfact : factorable b y g) :
    saving n L (corr n lam h (source x a₀ b₀) (signedDiv y g)) := by
  let S := cuts b (breakpoint x y p) y
  have hc : ∀ i ∈ S, i ≤ y := fun _ hi => cuts_le hi
  obtain ⟨D,hD⟩ := pick hy (min_le_left y (x-2*p)) hfact
  let T := fun f => ∑ i ∈ S, proxy i (y-i) p (splitWeight D g) f
  let U := source x a₀ b₀
  have hT : saving n (L+1) (corr n lam h U T) := by
    simp only [corr,T,mul_sum]
    rw [sum_comm]
    exact save_sum ((cuts_card _ _ _).trans (by omega))
      (fun i hi => proxy_save (L := L+2) R H₀ hs ha hb hx hy hx' hi ha₀ hb₀ hJ
        (fun _ hm => split_light hg D (hc i hi) hm))
  have he : saving n (L+1) (corr n lam h U (signedDiv y g) - corr n lam h U T) := by
    rw [corr,corr,← sum_sub_distrib]
    refine save_rare H₀ hn (hw.pull H₀) _ ?_ ?_
    · intro f hf hclean
      have hm := (box_spec.mp (H₀.2.2 f hf)).1
      rw [signed_split hD hc hm]
      exact sub_eq_zero.mpr (congrArg (_ * ·) (sum_congr rfl fun i _ => proxy_eq hm hclean _ _ _))
    intro f hf
    rw [← mul_sub,norm_mul]
    have h₁ := source_bound ha₀ hb₀ hf
    have h₂ := approx_error (D := D) (p := p) hg (by omega : y ≤ n) (by omega) hn hc
      (box_spec.mp (H₀.2.2 f hf)).1
    have h₃ := h₁.trans (pow_le_pow_right₀ (one_le_tau (box_spec.mp hf).1) (by decide : 2 ≤ 3))
    refine (mul_le_mul h₃ h₂ (norm_nonneg _) (pow_nonneg (tau_nonneg _) _)).trans_eq ?_
    rw [major,mul_left_comm]
  simpa only [sub_add_cancel] using he.add hT hn

open Unbal (primeIn prime_mul)

def primes (x : ℕ) := (box x).filter Irreducible
def rough (x : ℕ) (f : R3) := ∀ P, primeIn P f → x < P.natDegree
def touches (x : ℕ) (h f : R3) := ∃ P ∈ primes x, P ∣ h ∧ P ∣ f

theorem prime_mem : P ∈ primes x ↔ P.Monic ∧ Irreducible P ∧ P.natDegree = x := by
  rw [primes,mem_filter,box_spec];tauto

theorem rough_mul : rough x (f*g) ↔ rough x f ∧ rough x g := by
  refine ⟨fun h => ⟨fun P hp => h _ (prime_mul.mpr (.inl hp)),
    fun P hp => h _ (prime_mul.mpr (.inr hp))⟩,?_⟩
  exact fun h P hp => (prime_mul.mp hp).elim (h.1 P) (h.2 P)

theorem rough_dvd (hd : g ∣ f) (hr : rough x f) : rough x g :=
  fun P hp => hr P (hp.mono hd)

theorem rough_mono (h : i ≤ j) (hr : rough j f) : rough i f :=
  fun P hp => lt_of_le_of_lt h (hr P hp)

theorem rough_prime (hm : P.Monic) (hi : Irreducible P) (hx : x < P.natDegree) : rough x P :=
  fun _ hp => (Unbal.prime_dvd hi hp hm).symm ▸ hx

theorem multiples (hd : D ∈ box x) (hx : x ≤ n) :
    ((box n).filter (D ∣ ·)).card = 3^(n-x) := by
  have he : (box n).filter (D ∣ ·) = (box (n-x)).image (D*·) := by
    ext f
    constructor
    · intro h
      obtain ⟨hf,he⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨f /ₘ D,div_box hf hd he,mul_quot (box_spec.mp hd).1 he⟩
    intro h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨by simpa [Nat.add_sub_of_le hx] using box_mul hd hg,dvd_mul_right _ _⟩
  rw [he,card_image_of_injective _ (mul_right_injective₀ (box_spec.mp hd).1.ne_zero),box_num]

theorem touches_count (hh : h ≠ 0) (hd : h.natDegree ≤ n) (hx : x ≤ n) :
    ((box n).filter (touches x h)).card ≤ n*3^(n-x) := by
  let U := (primes x).filter (· ∣ h)
  have hu : U.card ≤ h.natDegree/1 :=
    band_prime_card (by decide) hh (fun P hp =>
      ⟨(prime_mem.mp hp).1,(prime_mem.mp hp).2.1,
      (prime_mem.mp hp).1.natDegree_pos_of_not_isUnit (prime_mem.mp hp).2.1.not_isUnit⟩)
  rw [Nat.div_one] at hu
  have he : (box n).filter (touches x h) ⊆ U.biUnion (fun D => (box n).filter (D ∣ ·)) := by
    intro f hf
    obtain ⟨hf,P,hp,hd,ht⟩ := mem_filter.mp hf
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨hp,hd⟩,mem_filter.mpr ⟨hf,ht⟩⟩
  refine ((card_le_card he).trans card_biUnion_le).trans ?_
  refine (sum_le_card_nsmul _ _ (3^(n-x)) (fun _ hp =>
    (multiples (mem_filter.mp (mem_filter.mp hp).1).1 hx).le)).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hu.trans hd)

theorem rare_touch (H : Shifted n lam h) (hx : x ≤ n) (hp : (n+1)^(1+L) ≤ 3^x) :
    rare n L (touches x h) := by
  apply rare_of_card hx _ hp
  rw [pow_one]
  exact (touches_count H.2.1 (shift_size H.2.2) hx).trans (Nat.mul_le_mul_right _ (by omega))

def degreePrimes (x : ℕ) (f : R3) := (primes x).filter (· ∣ f)
def key (n x : ℕ) (f : R3) := ((degreePrimes x f).image (Unbal.code n) ∪ {3^(n+1)}).min'
  ⟨3^(n+1),mem_union_right _ (mem_singleton_self _)⟩

theorem key_le (n x : ℕ) (f : R3) : key n x f ≤ 3^(n+1) :=
  min'_le _ _ (mem_union_right _ (mem_singleton_self _))

theorem key_iff : Unbal.code n P ≤ key n x f ↔
    ∀ Q ∈ degreePrimes x f, Unbal.code n P ≤ Unbal.code n Q := by
  constructor
  · exact fun h Q hQ => h.trans (min'_le _ _ (mem_union_left _ (mem_image_of_mem _ hQ)))
  intro hh
  have hy : key n x f ∈ (degreePrimes x f).image (Unbal.code n) ∪ {3^(n+1)} := min'_mem _ _
  generalize key n x f = y at hy ⊢
  rcases mem_union.mp hy with hy|hy
  · obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hy
    exact hh _ hQ
  rw [mem_singleton.mp hy]
  exact (Unbal.code_lt _ _).le

theorem layer_mem : P ∈ degreePrimes x f ↔ primeIn P f ∧ P.natDegree=x := by
  rw [degreePrimes,mem_filter,prime_mem,Unbal.primeIn];tauto

theorem layer_empty (h : rough x f) : degreePrimes x f = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  obtain ⟨hp,he⟩ := layer_mem.mp hp
  exact (h P hp).ne he.symm

theorem layer_exists (hx : 0 < x) (hf : rough (x-1) f) (hn : ¬rough x f) :
    (degreePrimes x f).Nonempty := by
  unfold rough at hn
  push Not at hn
  obtain ⟨P,hp,h⟩ := hn
  exact ⟨P,layer_mem.mpr ⟨hp,by have := hf P hp;omega⟩⟩

def leading (n x : ℕ) (D f : R3) :=
  Irreducible D ∧ rough (x-1) f ∧ Unbal.code n D ≤ key n x f

theorem lead_iff (hx : 0 < x) (_hf : f.Monic) (hd : D ∈ box x) (he : D ∣ f) :
    leading n x D (f /ₘ D) ↔
      rough (x-1) f ∧ D ∈ degreePrimes x f ∧ Unbal.code n D ≤ key n x f := by
  obtain ⟨hm,hx'⟩ := box_spec.mp hd
  have ht := mul_quot hm he
  constructor
  · rintro ⟨hi,hr,hk⟩
    have hh : rough (x-1) D := rough_prime hm hi (by omega)
    refine ⟨ht ▸ rough_mul.mpr ⟨hh,hr⟩,layer_mem.mpr ⟨⟨hm,hi,he⟩,hx'⟩,key_iff.mpr ?_⟩
    intro P hp
    obtain ⟨hp,hx''⟩ := layer_mem.mp hp
    rw [← ht,prime_mul] at hp
    rcases hp with h|h
    · rw [Unbal.prime_dvd hi h hm]
    exact key_iff.mp hk _ (layer_mem.mpr ⟨h,hx''⟩)
  rintro ⟨hr,hd,hk⟩
  have hd' : f /ₘ D ∣ f := ⟨D,ht.symm.trans (mul_comm _ _)⟩
  refine ⟨(layer_mem.mp hd).1.2.1,rough_dvd hd' hr,key_iff.mpr fun P hp => ?_⟩
  obtain ⟨hp,hx''⟩ := layer_mem.mp hp
  exact key_iff.mp hk P (layer_mem.mpr ⟨hp.mono hd',hx''⟩)

def peel (n x : ℕ) (A : R3 → ℂ) (f : R3) :=
  slice x (fun D v => if leading n x D v then A (D*v) else 0) f

def sift (x : ℕ) (A : R3 → ℂ) (f : R3) := if rough x f then A f else 0

theorem peel_eq (hx : 0 < x) (hf : f ∈ box n) (A : R3 → ℂ) :
    peel n x A f = sift (x-1) A f - sift x A f := by
  obtain ⟨hm,hn⟩ := box_spec.mp hf
  let S := (degreePrimes x f).filter fun D => rough (x-1) f ∧ Unbal.code n D ≤ key n x f
  have he : peel n x A f = ∑ _ ∈ S, A f := by
    rw [peel,slice,← sum_filter]
    rw [← sum_filter]
    refine sum_congr ?_ fun D hd => ?_
    · ext D
      simp only [S,mem_filter,degreePrimes,primes]
      by_cases h : D ∈ box x ∧ D ∣ f
      · rw [lead_iff hx hm h.1 h.2,degreePrimes,primes,mem_filter,mem_filter];tauto
      tauto
    rw [mul_quot (prime_mem.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
      (mem_filter.mp (mem_filter.mp hd).1).2]
  rw [he,sift,sift]
  by_cases hr : rough (x-1) f
  · by_cases hr' : rough x f
    · simp [S,hr,hr',layer_empty hr']
    obtain ⟨P,hp,hmin⟩ := exists_min_image (degreePrimes x f) (Unbal.code n) (layer_exists hx hr hr')
    have hs : S = {P} := by
      ext D
      simp only [S,mem_singleton,mem_filter]
      constructor
      · rintro ⟨hd,_,hk⟩
        exact Unbal.code_inj hm hn.le (layer_mem.mp hd).1 (layer_mem.mp hp).1
          (le_antisymm (key_iff.mp hk P hp) (hmin D hd))
      rintro rfl
      exact ⟨hp,hr,key_iff.mpr hmin⟩
    simp [hs,hr,hr']
  have hr' : ¬rough x f := fun h => hr (rough_mono (Nat.sub_le _ _) h)
  simp [S,hr,hr']

def trim (n x : ℕ) (h : R3) (A : R3 → ℂ) (f : R3) :=
  slice x (fun D v => if leading n x D v ∧ ¬D ∣ h then A (D*v) else 0) f

def rank (n : ℕ) := 2*(n+1)
def scale (n L : ℕ) := (3:ℝ)^n/tax n L

theorem scale_iff {s : ℂ} : ‖s‖ ≤ scale n L ↔ saving n L s :=
  le_div_iff₀ (tax_pos _ _)

theorem factor_compare {α β : Type*} {I : Finset α} {J : Finset β}
    {w : α → β → ℂ} (hn : 1 ≤ n)
    (H : ∀ (a : α → ℂ) (b : β → ℂ), (∀ d, ‖a d‖ ≤ 1) → (∀ r, ‖b r‖ ≤ 1) →
      saving n (L+3) (∑ d ∈ I, ∑ r ∈ J, a d*b r*w d r))
    (i : α → ℕ) (j : β → ℕ) (hi : ∀ d ∈ I, i d ≤ 3^(n+1)) (hj : ∀ r ∈ J, j r ≤ 3^(n+1)) :
    saving n L (∑ d ∈ I, ∑ r ∈ J, if i d ≤ j r then w d r else 0) := by
  have hb : Unbal.Bounded I J w (scale n (L+3)) := fun a b ha hb =>
    scale_iff.mpr (H a b ha hb)
  have h := hb.compare i j (fun _ hd => (hi _ hd).trans_lt (Unbal.rank_lt n))
    (fun _ hr => (hj _ hr).trans_lt (Unbal.rank_lt n))
  have ht : ((↑(2*(n+1):ℕ):ℝ)+1) ≤ tax n 3 := by
    unfold tax
    push_cast
    have hx := tax_big hn
    nlinarith [mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ n+1 from hx)
      (sq_nonneg ((n:ℝ)+1))]
  apply scale_iff.mp
  refine h.trans ((mul_le_mul_of_nonneg_right ht (div_nonneg (by positivity)
    (tax_pos n (L+3)).le)).trans_eq ?_)
  rw [scale,tax_add]
  have := tax_pos n L
  have := tax_pos n 3
  field_simp

theorem sum_slice_mul (hi : i ≤ n) (w : R3 → R3 → ℂ) (G : R3 → ℂ) :
    (∑ f ∈ box n, slice i w f * G f) = ∑ D ∈ box i, ∑ v ∈ box (n-i), w D v*G (D*v) := by
  rw [← sum_slice hi (fun D v => w D v*G (D*v))]
  refine sum_congr rfl fun f hf => ?_
  rw [slice_eq (box_spec.mp hf).1,sum_mul,slice_eq (box_spec.mp hf).1]
  refine sum_congr rfl fun D hd => ?_
  obtain ⟨hm,hh⟩ := (divs_mem (box_spec.mp hf).1).mp (mem_filter.mp hd).1
  rw [mul_quot hm hh]

def peels (n a : ℕ) (A : R3 → ℂ) :=
  mild n A ∧ ∀ x ≤ a, ∃ u v, light x u ∧ mild (n-x) v ∧
    ∀ D ∈ primes x, ∀ f ∈ box (n-x), A (D*f) = u D * v f

def unitPrime (a : R3 → ℂ) (h : R3) (D : R3) :=
  if Irreducible D ∧ ¬ D ∣ h then a D else 0

theorem unitPrime_light {a : R3 → ℂ} (ha : light x a) (h : R3) : light x (unitPrime a h) := by
  intro D hd
  unfold unitPrime
  split
  · exact ha D hd
  simp

theorem unitPrime_good (a : R3 → ℂ) (h : R3) :
    ∀ D ∈ box x, unitPrime a h D ≠ 0 → Eligible x h D := by
  intro D hd he
  unfold unitPrime at he
  split at he
  · exact ⟨(box_spec.mp hd).1,‹_ ∧ _›.1,(box_spec.mp hd).2,‹_ ∧ _›.2⟩
  contradiction

theorem trim_save {A G : R3 → ℂ} {a : ℕ} (hn : 1 ≤ n) (hx : x ≤ a) (ha : a ≤ n)
    (hA : peels n a A)
    (hB : ∀ u v, light x u → mild (n-x) v →
      (∀ D ∈ box x, u D ≠ 0 → Eligible x h D) → saving n (L+3) (corr n lam h (source x u v) G)) :
    saving n L (corr n lam h (trim n x h A) G) := by
  obtain ⟨u,v,hu,hv,he⟩ := hA.2 x hx
  let U := fun D => unitPrime u h D
  let V := sift (x-1) v
  let W := fun D f => U D * V f * G (shift lam h (D*f))
  have H (c d : R3 → ℂ) (hc : ∀ D, ‖c D‖ ≤ 1) (hd : ∀ f, ‖d f‖ ≤ 1) :
      saving n (L+3) (∑ D ∈ box x, ∑ f ∈ box (n-x), c D * d f * W D f) := by
    have h₁ : light x (fun D => c D * U D) := by
      intro D hh
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (unitPrime_light hu _ _ hh)
    have h₂ : mild (n-x) (fun f => d f * V f) := by
      intro f hh
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (hd _)).trans
      unfold V sift
      split
      · exact hv _ hh
      simpa using tau_nonneg f
    have h₃ := hB _ _ h₁ h₂ (fun D hD he => unitPrime_good u _ _ hD
      (fun hh => he (by rw [show U D=0 from hh,mul_zero])))
    rw [corr,source_sum (hx.trans ha) _ _ (fun f => G (shift lam h f))] at h₃
    refine Eq.mpr (congrArg (saving n (L+3)) ?_) h₃
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    unfold W;ring
  have hT := factor_compare hn H (Unbal.code n) (key n x)
    (fun D _ => (Unbal.code_lt _ _).le) (fun f _ => key_le _ _ _)
  unfold corr trim
  rw [sum_slice_mul (hx.trans ha) _ (fun f => G (shift lam h f))]
  refine Eq.mpr (congrArg (saving n L) ?_) hT
  refine sum_congr rfl fun D hD => sum_congr rfl fun f hf => ?_
  unfold leading W U V unitPrime sift
  by_cases hi : Irreducible D
  · rw [he D (mem_filter.mpr ⟨hD,hi⟩) f hf]
    by_cases h₁ : D ∣ h <;> by_cases h₂ : rough (x-1) f <;> by_cases h₃ : Unbal.code n D ≤ key n x f <;> simp [hi,h₁,h₂,h₃]
  simp [hi]

def removed (n x : ℕ) (h : R3) (A : R3 → ℂ) (f : R3) :=
  slice x (fun D v => if leading n x D v ∧ D ∣ h then A (D*v) else 0) f

theorem peel_trim (n x : ℕ) (h : R3) (A : R3 → ℂ) (f : R3) :
    peel n x A f = trim n x h A f + removed n x h A f := by
  unfold peel trim removed slice
  rw [← sum_add_distrib]
  refine sum_congr rfl fun D _ => ?_
  by_cases ht : D ∣ f <;> by_cases hh : D ∣ h <;> simp [ht,hh]

theorem removed_save {A G : R3 → ℂ} (H : Shifted n lam h) (hn : 1 ≤ n)
    (hr : rare n (loss 2 L) (touches x h)) (hA : mild n A) (hG : mild n G) :
    saving n L (corr n lam h (removed n x h A) G) := by
  refine save_rare H hn hr _ ?_ ?_
  · intro f hf hp
    apply mul_eq_zero_of_left
    refine sum_eq_zero fun D hd => ?_
    by_cases hD : D ∣ f
    · have hu : ¬ (leading n x D (f /ₘ D) ∧ D ∣ h) := fun hh =>
        hp ⟨D,mem_filter.mpr ⟨hd,hh.1.1⟩,hh.2,hD⟩
      simp [hD,hu]
    exact ite_eq_right hD
  intro f hf
  have hh := H.2.2 f hf
  have hu : ‖removed n x h A f‖ ≤ tau f^2 := by
    rw [sq]
    refine slice_bound (box_spec.mp hf).1 (fun D _ v _ h => ?_) (tau_nonneg _)
    split
    · rw [h];exact hA _ hf
    simpa using tau_nonneg f
  have hv := (hG _ hh).trans (show tau (shift lam h f) ≤ tau (shift lam h f)^2 by
    simpa using pow_le_pow_right₀ (one_le_tau (box_spec.mp hh).1) (by decide : 1 ≤ 2))
  rw [norm_mul]
  exact (mul_le_mul hu hv (norm_nonneg _) (sq_nonneg _)).trans
    (le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (tax_one _ _))

theorem save_step {a b : ℕ} {A g : R3 → ℂ} (R : MarkedBound s Y 1 (L+7) n)
    (H₀ : Shifted n lam h) (hn : 1 ≤ n) (hs : n ≤ s*p)
    (ha : 19*a+200*p ≤ 3*n) (hb : 6*b+200*p ≤ n) (hy : y ≤ b)
    (hw : rare n (loss 3 (L+5)) (wild p))
    (hA : peels n a A) (hg : light y g) (hfact : factorable b y g)
    (hx : x < a) (hx' : (n+1)^Y ≤ 3^(x+1)) (ht : rare n (loss 2 (L+1)) (touches (x+1) h)) :
    saving n L (corr n lam h (sift (x+1) A) (signedDiv y g) -
      corr n lam h (sift x A) (signedDiv y g)) := by
  have hG : mild n (signedDiv y g) := fun _ hf => signed_bound (box_spec.mp hf).1 hg
  have hu := removed_save H₀ hn ht hA.1 hG
  have hv : saving n (L+1) (corr n lam h (trim n (x+1) h A) (signedDiv y g)) := by
    apply trim_save hn hx (by omega : a ≤ n) hA
    intro u v hu hv hJ
    exact shells (L := L+4) R H₀ hn hs ha hb hx hy hx' hw hu hv hJ hg hfact
  have he : corr n lam h (sift (x+1) A) (signedDiv y g) - corr n lam h (sift x A) (signedDiv y g) =
      -(corr n lam h (trim n (x+1) h A) (signedDiv y g) +
        corr n lam h (removed n (x+1) h A) (signedDiv y g)) := by
    simp only [corr,← sum_sub_distrib,← sum_add_distrib,← sum_neg_distrib]
    refine sum_congr rfl fun f hf => ?_
    have hh := peel_eq (Nat.succ_pos x) hf A
    rw [peel_trim n (x+1) h,Nat.succ_sub_one] at hh
    rw [← sub_mul,← add_mul,hh,← neg_mul,neg_sub]
  rw [he]
  exact (hv.add hu hn).neg

theorem sqrt_power (s d : ℕ) : ∃ N, ∀ n p : ℕ, N ≤ n → n ≤ s*p →
    (n+1)^d ≤ 2^(Nat.sqrt p) := by
  let C := (s+1)^d
  let j := 2*d
  let L := 2*(j+1)
  let T := (C+2*L)*L
  refine ⟨s*(T*T)+1,?_⟩
  intro n p hn hp
  have hr := Nat.lt_succ_sqrt p
  have ht : T ≤ Nat.sqrt p := by
    by_contra! h
    have he := Nat.mul_le_mul h h
    exact (Nat.not_lt.mpr (hp.trans (Nat.mul_le_mul_left s (hr.le.trans he)))) hn
  have he : n+1 ≤ (s+1)*(p.sqrt+1)^2 := by
    rw [sq,add_mul,one_mul]
    have hg := Nat.mul_le_mul_left s hr.le
    exact Nat.add_le_add (hp.trans hg) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  refine (Nat.pow_le_pow_left he d).trans ?_
  rw [mul_pow,← pow_mul]
  refine (divPoly C j 2 p.sqrt (by decide) ht).trans ?_
  refine (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (p.sqrt/2)).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

structure Settings (n a b p L : ℕ) : Prop where
  hn : 1 ≤ n
  hp : 1 ≤ p
  ha : 19*a+200*p ≤ 3*n
  hb : 6*b+200*p ≤ n
  hr : p.sqrt ≤ a
  power : (n+1)^(1+loss 3 (L+7)) ≤ 2^p.sqrt
  bound : ∃ s Y, n ≤ s*p ∧ (n+1)^Y ≤ 2^p.sqrt ∧ MarkedBound s Y 1 (L+9) n

variable {a₁ b₁ : ℕ}

theorem settings (s L : ℕ) : ∃ N, ∀ n a b p : ℕ, N ≤ n → n ≤ s*p →
    19*a+200*p ≤ 3*n → 6*b+200*p ≤ n → p ≤ a → Settings n a b p L := by
  obtain ⟨Y,N,hR⟩ := marked_large s 1 (L+9)
  obtain ⟨N',hp⟩ := sqrt_power s (1+loss 3 (L+7))
  obtain ⟨N'',hq⟩ := sqrt_power s Y
  refine ⟨N+N'+N''+1,?_⟩
  intro n a b p hn hs ha hb hpa
  have he : 1 ≤ p := by by_contra! h;rw [show p=0 by omega,mul_zero] at hs;omega
  exact ⟨by omega,he,ha,hb,(Nat.sqrt_le_self p).trans hpa,hp n p (by omega) hs,
    s,Y,hs,hq n p (by omega) hs,hR n (by omega)⟩

theorem Settings.peeling {A g : R3 → ℂ} (S : Settings n a₁ b₁ p L) (H₀ : Shifted n lam h)
    (hy : y ≤ b₁) (hA : peels n a₁ A) (hg : light y g) (hfact : factorable b₁ y g)
    (hbase : saving n (L+1) (corr n lam h (sift p.sqrt A) (signedDiv y g))) :
    saving n L (corr n lam h (sift a₁ A) (signedDiv y g)) := by
  obtain ⟨s,Y,hs,hY,hR⟩ := S.bound
  have ha := S.ha
  have hb := S.hb
  have hpow (x : ℕ) (hx : p.sqrt ≤ x) : 2^p.sqrt ≤ 3^x :=
    (Nat.pow_le_pow_left (by decide) _).trans (Nat.pow_le_pow_right (by decide) hx)
  let V := fun x => corr n lam h (sift x A) (signedDiv y g)
  have h : saving n (L+1) (V a₁ - V p.sqrt) := by
    rw [← sum_Ico_sub V S.hr]
    refine save_sum (by rw [Nat.card_Ico];omega) fun x hx => ?_
    obtain ⟨hx,hx'⟩ := mem_Ico.mp hx
    have hw := rare_wild (by omega : p ≤ n) (S.power.trans (hpow _ (Nat.sqrt_le_self p)))
    have ht : rare n (loss 2 (L+3)) (touches (x+1) h) := by
      apply rare_touch H₀ (by omega)
      have he : 1+loss 2 (L+3) ≤ 1+loss 3 (L+7) := by unfold loss;omega
      exact (Nat.pow_le_pow_right (by omega) he).trans (S.power.trans (hpow _ (by omega)))
    exact save_step (L := L+2) hR H₀ S.hn hs ha hb hy hw hA hg hfact hx'
      (hY.trans (hpow _ (by omega))) ht
  change saving n (L+1) (V p.sqrt) at hbase
  simpa only [sub_add_cancel] using h.add hbase S.hn

open Unbal (Smooth smooth_mul)

theorem smooth_dvd (hg : g ∣ f) (hf : Smooth r f) : Smooth r g :=
  fun P hp => hf P (hp.mono hg)

theorem smooth_coprime (hf : f.Monic) (hs : Smooth r f) (hr : rough r g) :
    IsCoprime f g := by
  refine isCoprime_of_irreducible_dvd (fun hh => hf.ne_zero hh.1) ?_
  intro Q hi hq hq'
  obtain ⟨P,hp,hpi,hpd⟩ := exists_monic_irreducible_factor Q hi.not_isUnit
  exact (hr P ⟨hp,hpi,hpd.trans hq'⟩).not_ge (hs P ⟨hp,hpi,hpd.trans hq⟩)

theorem prime_smooth (hm : P.Monic) (hi : Irreducible P) (hx : P.natDegree ≤ r) :
    Smooth r P := fun _ h => (Unbal.prime_dvd hi h hm).symm ▸ hx

theorem smooth_one (r : ℕ) : Smooth r 1 := fun _ hp =>
  (hp.2.1.not_isUnit (isUnit_of_dvd_one hp.2.2)).elim

theorem rough_one (r : ℕ) : rough r 1 := fun _ hp =>
  (hp.2.1.not_isUnit (isUnit_of_dvd_one hp.2.2)).elim

theorem smoothPart {f : R3} (hf : f.Monic) (r : ℕ) :
    ∃ D E : R3, D.Monic ∧ E.Monic ∧ Smooth r D ∧ rough r E ∧ D*E=f := by
  by_cases hr : rough r f
  · exact ⟨1,f,monic_one,hf,smooth_one _,hr,one_mul f⟩
  unfold rough at hr
  push Not at hr
  obtain ⟨P,⟨hm,hi,g,he⟩,hd⟩ := hr
  have hg := hm.of_mul_monic_left (show (P*g).Monic from he ▸ hf)
  obtain ⟨D,E,hD,hE,hs,hR,hde⟩ := smoothPart hg r
  exact ⟨P*D,E,hm.mul hD,hE,smooth_mul.mpr ⟨prime_smooth hm hi hd,hs⟩,hR,
    by rw [mul_assoc,hde,← he]⟩
termination_by f.natDegree
decreasing_by
  rw [he,hm.natDegree_mul hg]
  have := hm.natDegree_pos_of_not_isUnit hi.not_isUnit
  omega

theorem mob_divisor (hf : f.Monic) :
    (∑ D ∈ divs f, (mob D : ℂ)) = if f=1 then 1 else 0 := by
  have he : divs f = (Wave152A.MDle f.natDegree).filter (· ∣ f) := by
    ext D
    rw [divs_mem hf,mem_filter,Wave152A.mem_MDle]
    exact ⟨fun h => ⟨⟨h.1,natDegree_le_of_dvd h.2 hf.ne_zero⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he,← Int.cast_sum]
  unfold mob
  rw [sum_filter,Wave152A.sum_moebius_divisors hf]
  split <;> simp

def tiny (r : ℕ) (D : R3) : ℂ := if Smooth r D then mob D else 0

theorem tiny_norm (r : ℕ) (D : R3) : ‖tiny r D‖ ≤ 1 := by
  unfold tiny
  split
  · exact mu_bound mob_ok D
  simp

theorem tiny_identity (hf : f.Monic) (r : ℕ) :
    (∑ D ∈ divs f, tiny r D) = if rough r f then 1 else 0 := by
  obtain ⟨D,E,hm,_,hs,hr,rfl⟩ := smoothPart hf r
  have hd : (divs (D*E)).filter (Smooth r) = divs D := by
    ext M
    rw [mem_filter,divs_mem hf,divs_mem hm]
    exact ⟨fun h => ⟨h.1.1,(smooth_coprime h.1.1 h.2 hr).dvd_of_dvd_mul_right h.1.2⟩,
      fun h => ⟨⟨h.1,h.2.mul_right E⟩,smooth_dvd h.2 hs⟩⟩
  have he : rough r (D*E) ↔ D=1 := by
    rw [rough_mul]
    refine ⟨fun h => hm.eq_one_of_isUnit ?_,fun h => ⟨h.symm ▸ rough_one _,hr⟩⟩
    by_contra hno
    obtain ⟨P,hp⟩ := exists_monic_irreducible_factor D hno
    exact (h.1 P hp).not_ge (hs P hp)
  unfold tiny
  rw [← sum_filter,hd,mob_divisor hm,he]
  by_cases h : D=1 <;> simp [h]

theorem tau_extend (hp : P.Monic) (hi : Irreducible P) (hf : f.Monic)
    (hc : IsCoprime P f) : tau (P*f) = 2*tau f := by
  have he := Selberg.div_sum_prime hp hi hf hc (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,one_add_one_eq_two] at he
  exact he.trans (mul_comm _ _)

theorem thin_degree {f : R3} (hf : f.Monic) (h : Squarefree f) (hs : Smooth r f) :
    ∃ m : ℕ, f.natDegree ≤ r*m ∧ tau f = 2^m := by
  by_cases hu : IsUnit f
  · rw [hf.eq_one_of_isUnit hu]
    exact ⟨0,by simp,by simp [one_tau]⟩
  obtain ⟨P,hp,hi,g,hfg⟩ := exists_monic_irreducible_factor f hu
  have hg := hp.of_mul_monic_left (show (P*g).Monic from hfg ▸ hf)
  rw [hfg] at h hs ⊢
  have h₁ := (squarefree_mul_iff.mp h)
  obtain ⟨m,hm,he⟩ := thin_degree hg h₁.2.2 (smooth_mul.mp hs).2
  refine ⟨m+1,?_,?_⟩
  · have hx := hs P ⟨hp,hi,dvd_mul_right _ _⟩
    rw [hp.natDegree_mul hg,Nat.mul_succ];omega
  rw [tau_extend hp hi hg (IsRelPrime.of_squarefree_mul h).isCoprime,he,pow_succ']
termination_by f.natDegree
decreasing_by
  rw [hfg,hp.natDegree_mul hg]
  have := hp.natDegree_pos_of_not_isUnit hi.not_isUnit
  omega

def bulky (r : ℕ) (f : R3) := 2^r ≤ tau f

theorem rare_bulky (hh : (n+1)^(L+1) ≤ 2^r) : rare n L (bulky r) := by
  let S := (box n).filter (bulky r)
  have h₁ : (S.card:ℝ)*tax n (L+1) ≤ (3:ℝ)^n*tax n 1 := by
    have hp : tax n (L+1) ≤ 2^r := by unfold tax;exact_mod_cast hh
    rw [← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g := tau) fun f hf => hp.trans (mem_filter.mp hf).2).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => tau_nonneg _)).trans ?_
    simpa [tax] using tau_moment 1 n
  rw [tax_add,← mul_assoc] at h₁
  exact le_of_mul_le_mul_right h₁ (tax_pos n 1)

def sieveShort (p r : ℕ) (f : R3) := ∑ i ∈ range (p+1), divisor i (tiny r) f

theorem short_exact (hf : f.Monic) (he : ¬bulky r f) (hr : r*r ≤ p) :
    sieveShort p r f = if rough r f then 1 else 0 := by
  have hi (D : R3) (hD : D ∈ divs f) (hd : tiny r D ≠ 0) : D.natDegree ≤ p := by
    obtain ⟨hm,hdiv⟩ := (divs_mem hf).mp hD
    unfold tiny at hd
    split at hd
    · rename_i hs
      have hsq : Squarefree D := by
        by_contra hn
        rw [((mob_ok D).2 hm.ne_zero).2 hn,Int.cast_zero] at hd
        contradiction
      obtain ⟨m,hm',hτ⟩ := thin_degree hm hsq hs
      have hm₁ : m ≤ r := by
        by_contra! h
        exact he ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.le).trans
          (hτ.ge.trans (tau_dvd hm hf hdiv)))
      exact (hm'.trans (Nat.mul_le_mul_left _ hm₁)).trans hr
    contradiction
  simp only [sieveShort,divisor,slice_eq hf,sum_filter]
  rw [sum_comm,← tiny_identity hf]
  refine sum_congr rfl fun D hD => ?_
  by_cases h : tiny r D = 0
  · simp [h]
  simp [mem_range.mpr (Nat.lt_succ_of_le (hi D hD h))]

theorem sieve_bound (hf : f.Monic) (r p : ℕ) :
    ‖sieveShort p r f‖ ≤ ((p:ℝ)+1)*tau f := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (tau f)
    (fun _ _ => divisor_bound hf (fun _ _ => tiny_norm _ _))).trans_eq ?_)
  rw [nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]

theorem short_err {A G : R3 → ℂ} (hn : 1 ≤ n) (hp : p ≤ n) (hf : f ∈ box n)
    (hg : g ∈ box n) (hA : mild n A) (hG : mild n G) (r : ℕ) :
    ‖sift r A f * G g - A f * sieveShort p r f * G g‖ ≤ major n 2 f g := by
  have hm := (box_spec.mp hf).1
  have t := tau_nonneg f
  have u := tau_nonneg g
  have hh : ‖sift r A f‖ ≤ tau f := by
    unfold sift
    split
    · exact hA f hf
    simpa using t
  have hv : ‖A f * sieveShort p r f‖ ≤ ((n:ℝ)+1)*tau f^2 := by
    rw [norm_mul]
    calc
      _ ≤ tau f*(((p:ℝ)+1)*tau f) := mul_le_mul (hA f hf) (sieve_bound hm _ _) (norm_nonneg _) t
      _ = ((p:ℝ)+1)*tau f^2 := by ring
      _ ≤ _ := by gcongr
  have hu := one_le_tau hm
  have h₁ : ‖sift r A f - A f*sieveShort p r f‖ ≤ tax n 2*tau f^2 := by
    refine (norm_sub_le _ _).trans ((add_le_add hh hv).trans ?_)
    have h₂ : tau f ≤ tau f^2 := by simpa using pow_le_pow_right₀ hu (by decide : 1 ≤ 2)
    have h₃ : 1+((n:ℝ)+1) ≤ tax n 2 := by unfold tax; nlinarith [tax_big hn]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ (sq_nonneg (tau f)))
    rw [add_mul 1,one_mul]
    exact add_le_add h₂ le_rfl
  rw [← sub_mul,norm_mul,major,← mul_assoc]
  refine mul_le_mul h₁ ((hG _ hg).trans ?_) (norm_nonneg _) (mul_nonneg (tax_pos _ _).le (sq_nonneg _))
  simpa using pow_le_pow_right₀ (one_le_tau (box_spec.mp hg).1) (by decide : 1 ≤ 2)

def baseTerm (i r : ℕ) (A : R3 → ℂ) (f : R3) := A f * divisor i (tiny r) f

theorem Settings.complete {A g : R3 → ℂ} (S : Settings n a₁ b₁ p L) (H₀ : Shifted n lam h)
    (hy : y ≤ b₁) (hA : peels n a₁ A) (hg : light y g) (hfact : factorable b₁ y g)
    (hbase : ∀ i ≤ p, saving n (L+3)
      (corr n lam h (baseTerm i p.sqrt A) (signedDiv y g))) :
    saving n L (corr n lam h (sift a₁ A) (signedDiv y g)) := by
  apply S.peeling H₀ hy hA hg hfact
  let U := fun f => A f * sieveShort p p.sqrt f
  have hp : p ≤ n := by have := S.hb;omega
  have hu : saving n (L+2) (corr n lam h U (signedDiv y g)) := by
    simp only [corr,U,sieveShort,mul_sum,sum_mul]
    rw [sum_comm]
    exact save_sum (by rw [card_range];omega) fun i hi => hbase i (Nat.le_of_lt_succ (mem_range.mp hi))
  have he : saving n (L+2) (corr n lam h (sift p.sqrt A) (signedDiv y g) -
      corr n lam h U (signedDiv y g)) := by
    have hb : rare n (loss 2 (L+2)) (bulky p.sqrt) := by
      apply rare_bulky
      exact le_trans (Nat.pow_le_pow_right (by omega) (by unfold loss;omega)) S.power
    rw [corr,corr,← sum_sub_distrib]
    refine save_rare H₀ S.hn hb _ ?_ (fun f hf => short_err S.hn hp hf (H₀.2.2 _ hf)
      hA.1 (fun _ hx => signed_bound (box_spec.mp hx).1 hg) _)
    intro f hf hh
    simp only [U,short_exact (box_spec.mp hf).1 hh (Nat.sqrt_le p),sift]
    split <;> simp
  simpa only [sub_add_cancel] using he.add hu S.hn

theorem parity_peels (n a : ℕ) : peels n a parity := by
  refine ⟨(show light n parity from fun _ _ => (parity_norm _).le).mild,?_⟩
  intro x _
  refine ⟨parity,parity,fun _ _ => (parity_norm _).le,
    (show light (n-x) parity from fun _ _ => (parity_norm _).le).mild,?_⟩
  exact fun _ hd _ hf => parity_mul (prime_mem.mp hd).1 (box_spec.mp hf).1

def roughWeight (a d : ℕ) (w : R3 → ℂ) :=
  light d w ∧ ∀ D ∈ box d, w D ≠ 0 → rough a D

theorem divisor_peels {a d : ℕ} (n : ℕ) (ha : roughWeight a d a₀) :
    peels n a (divisor d a₀) := by
  have h₀ (x : ℕ) : mild x (divisor d a₀) := fun _ hf => divisor_bound (box_spec.mp hf).1 ha.1
  refine ⟨h₀ n,fun x hx => ⟨fun _ => 1,divisor d a₀,fun _ _ => norm_one.le,h₀ _,?_⟩⟩
  intro P hP f _
  obtain ⟨hm,hi,hx'⟩ := prime_mem.mp hP
  rw [one_mul]
  refine sum_congr rfl fun D hd => ?_
  by_cases he : a₀ D=0
  · simp [he]
  have hc := smooth_coprime hm (prime_smooth hm hi (hx'.le.trans hx)) (ha.2 _ hd he)
  have hh : D ∣ P*f ↔ D ∣ f :=
    ⟨hc.symm.dvd_of_dvd_mul_left,fun h => h.mul_left _⟩
  simp only [hh]

def merge (i : ℕ) (u w : R3 → ℂ) (f : R3) := slice i (fun D M => u D*w M) f

theorem merge_bound {d : ℕ} (hu : light i a₀) (hw : light d b₀) :
    mild (i+d) (merge i a₀ b₀) := by
  intro f hf
  have hm := (box_spec.mp hf).1
  rw [← mul_one (tau f)]
  refine slice_bound hm (fun D hd M hM he => ?_) zero_le_one
  have hM' : M ∈ box d := box_cancel hd (he.symm ▸ hf)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hu _ hd)).trans (hw _ hM')

theorem merge_divisor (_hf : f.Monic) (i d : ℕ) (u w : R3 → ℂ)
    (hc : ∀ D ∈ box i, u D ≠ 0 → ∀ M ∈ box d, w M ≠ 0 → IsCoprime D M) :
    divisor i u f * divisor d w f = divisor (i+d) (merge i u w) f := by
  unfold divisor merge
  rw [← split_slice i d (fun D M _ => u D*w M)]
  unfold slice
  rw [sum_mul]
  refine sum_congr rfl fun D hd => ?_
  by_cases hu : u D = 0
  · simp [hu]
  by_cases hD : D ∣ f
  · rw [ite_eq_left hD,ite_eq_left hD,mul_sum]
    refine sum_congr rfl fun M hm => ?_
    by_cases hw : w M = 0
    · simp [hw]
    have he : M ∣ f /ₘ D ↔ M ∣ f := by
      rw [← sub_div (box_spec.mp hd).1 hD]
      exact ⟨fun h => dvd_of_mul_left_dvd h,(hc D hd hu M hm hw).mul_dvd hD⟩
    by_cases hh : M ∣ f <;> simp [he,hh]
  simp [hD]

theorem base_divisor {a d : ℕ} (hw : roughWeight a d a₀)
    (hr : r ≤ a) (i : ℕ) (hf : f.Monic) :
    baseTerm i r (divisor d a₀) f = divisor (i+d) (merge i (tiny r) a₀) f := by
  rw [baseTerm,mul_comm]
  apply merge_divisor hf
  intro D hd hu M hm hv
  have hs : Smooth r D := by unfold tiny at hu;split at hu <;> simp_all only [ne_eq,not_true_eq_false]
  exact smooth_coprime (box_spec.mp hd).1 hs (rough_mono hr (hw.2 M hm hv))
