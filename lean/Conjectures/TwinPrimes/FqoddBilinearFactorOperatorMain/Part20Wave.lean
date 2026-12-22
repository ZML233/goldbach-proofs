import Conjectures.TwinPrimes.FqoddBilinearFactorOperatorMain.Part19Primitive
-- SPDX-License-Identifier: Apache-2.0

-- Wave
namespace ShiftFactor
open Polynomial Finset FqMonicThree.Jet
open scoped Classical ComplexConjugate
noncomputable section

abbrev GroupDual (G : Type) [CommGroup G] := G →* ℂˣ

def dual (G : Type) [CommGroup G] [Fintype G] := @univ (GroupDual G) dualFintype

lemma mem_dual {G : Type} [CommGroup G] [Fintype G] (χ : GroupDual G) : χ ∈ dual G :=
  @mem_univ _ dualFintype _

lemma dual_card (G : Type) [CommGroup G] [Fintype G] :
    (dual G).card = Fintype.card G := by
  let _ : Fintype (GroupDual G) := dualFintype
  rw [dual,card_univ]
  simpa only [Nat.card_eq_fintype_card] using
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ

variable {K : Type} [Field K] {F G H : K[X]} {y : ℕ}

abbrev Digits (K : Type) [Field K] (y : ℕ) := Multiplicative (Fin y → K)
abbrev Freq (K : Type) [Field K] (y : ℕ) := GroupDual (Digits K y)

def bottom (y : ℕ) (F : K[X]) : Digits K y := Multiplicative.ofAdd fun i => F.coeff (i:ℕ)
def wave (ω : Freq K y) (F : K[X]) : ℂ := (ω (bottom y F):ℂ)

lemma bottom_add (y : ℕ) (F G : K[X]) : bottom y (F+G) = bottom y F*bottom y G := by
  apply Multiplicative.toAdd.injective
  exact funext fun i => coeff_add F G (i:ℕ)

lemma bottom_zero (y : ℕ) : bottom y (0:K[X]) = 1 := by
  apply Multiplicative.toAdd.injective
  exact funext fun i => coeff_zero (R:=K) (i:ℕ)

lemma wave_add (ω : Freq K y) (F G : K[X]) : wave ω (F+G) = wave ω F * wave ω G := by
  rw [wave,wave,wave,bottom_add,map_mul,Units.val_mul]

lemma wave_zero (ω : Freq K y) : wave ω 0 = 1 := by rw [wave,bottom_zero,map_one,Units.val_one]

variable [Fintype K]

lemma wave_norm (ω : Freq K y) (F : K[X]) : ‖wave ω F‖ = 1 :=
  norm_eval_character ω (bottom _ F)

lemma wave_neg (ω : Freq K y) (F : K[X]) : wave ω (-F) = conj (wave ω F) := by
  rw [←Complex.inv_eq_conj (wave_norm ..)]
  exact eq_inv_of_mul_eq_one_right (by rw [←wave_add,add_neg_cancel,wave_zero])

lemma wave_sub (ω : Freq K y) (F G : K[X]) : wave ω (F-G) = wave ω F * conj (wave ω G) := by
  rw [sub_eq_add_neg,wave_add,wave_neg]

omit [Fintype K] in
lemma wave_same (ω : Freq K y) (h : wave ω (F-G)=1) : wave ω F = wave ω G := by
  calc
    _ = wave ω (F-G+G) := by rw [sub_add_cancel]
    _ = _ := by rw [wave_add,h,one_mul]

lemma bottom_eq (hf : F ∈ ball K y) : bottom y F = 1 ↔ F = 0 := by
  refine ⟨fun he => ?_,fun he => by rw [he,bottom_zero]⟩
  ext i
  rw [coeff_zero]
  by_cases hi : i < y
  · exact congrFun (congrArg Multiplicative.toAdd he) ⟨i,hi⟩
  rw [mem_ball,degree_lt_iff_coeff_zero] at hf
  exact hf i (le_of_not_gt hi)

lemma wave_orth (hf : F ∈ ball K y) [DecidableEq K] :
    ∑ ω ∈ dual (Digits K y), wave ω F =
      if F=0 then (Fintype.card K:ℂ)^y else 0 := by
  have hc : Fintype.card (Digits K y) = Fintype.card K ^ y := by
    simp [Digits]
  have h := dual_orthogonality (bottom y F)
  rw [hc,Nat.cast_pow] at h
  by_cases he : F = 0
  · rw [ite_eq_left ((bottom_eq hf).mpr he)] at h
    rw [ite_eq_left he]; exact h
  rw [ite_eq_right (mt (bottom_eq hf).mp he)] at h
  rw [ite_eq_right he]; exact h

end
end ShiftFactor

-- Annihilator
namespace ShiftFactor
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {y j l : ℕ} {A F G : K[X]}

lemma ball_add (hf : F ∈ ball K j) (hg : G ∈ ball K j) : F+G ∈ ball K j :=
  mem_ball.mpr ((degree_add_le ..).trans_lt (max_lt (mem_ball.mp hf) (mem_ball.mp hg)))

lemma ball_neg (hf : F ∈ ball K j) : -F ∈ ball K j :=
  mem_ball.mpr (by rw [degree_neg];exact mem_ball.mp hf)

lemma ball_sub (hf : F ∈ ball K j) (hg : G ∈ ball K j) : F-G ∈ ball K j := by
  rw [sub_eq_add_neg]
  exact ball_add hf (ball_neg hg)

lemma zero_ball (K : Type) [Field K] [Fintype K] (j : ℕ) : (0:K[X]) ∈ ball K j := by
  simp [mem_ball]

lemma ball_mono (hf : F ∈ ball K j) (h : j ≤ y) : F ∈ ball K y :=
  mem_ball.mpr ((mem_ball.mp hf).trans_le (by exact_mod_cast h))

lemma shift_ball {R : Type*} [AddCommMonoid R] (f : K[X] → R) (hf : F ∈ ball K j) :
    ∑ G ∈ ball K j, f (G+F) = ∑ G ∈ ball K j, f G := by
  refine sum_bij (fun G _ => G+F) (fun _ h => ball_add h hf)
    (fun _ _ _ _ he => add_right_cancel he) ?_ (fun _ _ => rfl)
  exact fun G hG => ⟨G-F,ball_sub hG hf,sub_add_cancel ..⟩

def kills (ω : Freq K y) (A : K[X]) (j : ℕ) :=
  ∀ F ∈ ball K j, wave ω (A*F)=1

lemma wave_sum (ω : Freq K y) (A : K[X]) (j : ℕ) :
    ∑ F ∈ ball K j, wave ω (A*F) =
      if kills ω A j then (Fintype.card K:ℂ)^j else 0 := by
  split
  · rename_i hh
    rw [sum_congr rfl (g:=fun _ => 1) hh,sum_const,nsmul_eq_mul,ball_card,Nat.cast_pow,mul_one]
  rename_i hh
  unfold kills at hh
  push Not at hh
  obtain ⟨G,hg,hn⟩ := hh
  have he := shift_ball (fun F => wave ω (A*F)) hg
  simp only [mul_add,wave_add,←sum_mul] at he
  exact by_contra fun h => hn (mul_left_cancel₀ h (he.trans (mul_one _).symm))

def annihilator (y : ℕ) (A : K[X]) (j : ℕ) :=
  (dual (Digits K y)).filter fun ω => kills ω A j

lemma mem_annihilator {ω : Freq K y} :
    ω ∈ annihilator y A j ↔ kills ω A j := by
  rw [annihilator,mem_filter,and_iff_right (mem_dual _)]

lemma annihilator_count (ha : A ≠ 0) (hj : A.natDegree+j ≤ y) :
    (annihilator y A j).card = Fintype.card K^(y-j) := by
  let _ := Classical.decEq K
  have he : (annihilator y A j).card*(Fintype.card K:ℂ)^j =
      (Fintype.card K:ℂ)^y := by
    calc
      _ = ∑ _ω ∈ annihilator y A j, (Fintype.card K:ℂ)^j := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ ω ∈ dual (Digits K y), ∑ F ∈ ball K j, wave ω (A*F) := by
        rw [annihilator,sum_filter];simp_rw [wave_sum]
      _ = _ := by
        rw [sum_comm,sum_eq_single_of_mem 0 (zero_ball K j),mul_zero,wave_orth (zero_ball K y),
          ite_eq_left rfl]
        intro F hF hn
        have hv : A*F ∈ ball K y :=
          mem_ball.mpr ((length_mul ha).mpr (mem_ball.mp (ball_mono hF (by omega))))
        rw [wave_orth hv,ite_eq_right (mul_ne_zero ha hn)]
  apply mul_right_cancel₀ (by positivity : (Fintype.card K)^j ≠ 0)
  rw [←pow_add,Nat.sub_add_cancel (by omega : j ≤ y)]
  exact_mod_cast he

end
end ShiftFactor

-- Frequencies
namespace ShiftFactor
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] {y l : ℕ} {A F G : K[X]}

def project (M : Finset (Freq K y)) (F : K[X]) : ℝ :=
  (∑ ω ∈ M, (wave ω F).re)/(Fintype.card K:ℝ)^y

lemma project_neg (M : Finset (Freq K y)) (F : K[X]) : project M (-F) = project M F := by
  unfold project
  simp only [wave_neg,Complex.conj_re]

lemma project_le (M : Finset (Freq K y)) (F : K[X]) :
    |project M F| ≤ M.card/(Fintype.card K:ℝ)^y := by
  rw [project,abs_div,abs_of_pos (by positivity : (0:ℝ)<(Fintype.card K:ℝ)^y)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ ω : Freq K y, |(wave ω F).re| ≤ 1 := fun ω =>
    (Complex.abs_re_le_norm _).trans_eq (wave_norm ω F)
  simpa using sum_le_sum (s:=M) (fun ω _ => h ω)

variable [DecidableEq K]

lemma project_all (hf : F ∈ ball K y) :
    project (dual (Digits K y)) F = if F=0 then 1 else 0 := by
  have h := congrArg Complex.re (wave_orth hf)
  rw [Complex.re_sum] at h
  rw [project,h]
  split
  · rw [show (Fintype.card K:ℂ)^y = ((Fintype.card K:ℝ)^y:ℝ) by norm_cast,
      Complex.ofReal_re,div_self (by positivity)]
  simp

lemma minor_project (M : Finset (Freq K y)) (hf : F ∈ ball K y) :
    minor (project M) F = project (dual (Digits K y) \ M) F := by
  have hs : M ⊆ dual (Digits K y) := fun _ _ => mem_dual _
  rw [minor,←project_all hf,project,project,project,←sub_div,sum_sdiff_eq_sub hs]

def majors (K : Type) [Field K] [Fintype K] [DecidableEq K] (y l : ℕ) :=
  (upto K l).biUnion fun A => annihilator y A (y-l-A.natDegree)

def major (K : Type) [Field K] [Fintype K] [DecidableEq K] (y l : ℕ) :=
  project (majors K y l)

lemma mem_majors {ω : Freq K y} :
    ω ∈ majors K y l ↔ ∃ A ∈ upto K l, kills ω A (y-l-A.natDegree) := by
  simp only [majors,mem_biUnion,mem_annihilator]

lemma majors_count (K : Type) [Field K] [Fintype K] [DecidableEq K] (y l : ℕ) (hl : l ≤ y) :
    (majors K y l).card ≤ (l+1)*Fintype.card K^(3*l) := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _A ∈ upto K l, Fintype.card K^(2*l) := by
      refine sum_le_sum fun A hA => ?_
      obtain ⟨hm,hd⟩ := mem_upto.mp hA
      rw [annihilator_count hm.ne_zero (by omega)]
      exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      refine (Nat.mul_le_mul_right _ (upto_bound K l)).trans_eq ?_
      rw [mul_assoc,←pow_add,show l+2*l=3*l by omega]

omit [DecidableEq K] in
lemma major_phase {ω : Freq K y} (hω : kills ω A (y-l-A.natDegree))
    (hm : A ≠ 0) (h : Agree A y l F G) : wave ω F = wave ω G := by
  apply wave_same
  obtain ⟨T,ht⟩ := h.1
  have hh := h.2
  rw [ht] at hh ⊢
  exact hω T (mem_ball.mpr ((length_mul hm).mp hh))

end
end ShiftFactor

-- ArcGoal
namespace ShiftFactor
open Filter Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n : ℕ}

def Regime.quad {q : ℕ} (r : Regime p q) (n : ℕ) := r.order n^2
def Regime.span {q : ℕ} (r : Regime p q) (n : ℕ) := 20*r.quad n
def Regime.cut {q : ℕ} (r : Regime p q) (n : ℕ) := 2000*r.quad n

namespace Batch

variable (b : Batch r c n)

def phase := major K b.y (r.span n)
def budget := (Fintype.card K:ℝ)^(n+b.y)/(Fintype.card K:ℝ)^(5*r.quad n)

lemma target_room (hu : 16*r.B+2 ≤ r.order n) : b.budget ≤ b.target/4 := by
  let q := (Fintype.card K:ℝ)
  have hq : 2 ≤ q := by unfold q;exact_mod_cast r.qlarge
  have he : b.D.natDegree*2+4*r.loss (r.order n)+2 ≤ 5*r.quad n := by
    have ht := Nat.mul_le_mul_right (r.order n) hu
    have hv := b.profile.small
    rw [add_mul,←sq] at ht
    rw [Regime.quad,Regime.loss,mul_assoc 4 r.B,←mul_assoc 4 4,←mul_assoc,show (4:ℕ)*4=16 from rfl]
    omega
  have h1 : normP b.D^2 * q^(4*r.loss (r.order n))*4 ≤ q^(5*r.quad n) := by
    have h4 : 4 ≤ q^2 := by nlinarith
    unfold normP
    change (q^b.D.natDegree)^2*_ * _ ≤ _
    rw [←pow_mul,←pow_add]
    exact (mul_le_mul_of_nonneg_left h4 (by positivity)).trans
      ((pow_add q _ _).symm.le.trans (pow_le_pow_right₀ (by linarith) he))
  rw [budget,target,div_div,←pow_add]
  exact div_le_div₀ (by unfold normP;positivity) (le_mul_of_one_le_right (by positivity) (norm_ge _))
    (by unfold normP;positivity) h1

end Batch

def ArcBound (high : Bool) :=
  ∀ (p : Plan) (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (r : Regime p (Fintype.card K)) (c : ℝ),
    3 ≤ ringChar K → 0 < c → c < (1:ℝ)/4 →
    ∀ᶠ n : ℕ in atTop, ∀ b : Batch r c n,
      |b.arcs (if high then minor b.phase else b.phase)| ≤ b.budget

lemma primitive_of_arcs (ha : ArcBound false) (hi : ArcBound true) : PrimitiveGoal := by
  intro p K _ _ _ r c hk hc hc'
  filter_upwards [ha p K r c hk hc hc',hi p K r c hk hc hc',
    r.grows.eventually (eventually_ge_atTop (16*r.B+2))] with n hl hh hu b
  rw [b.arc_split b.phase]
  have h1 : b.arcs b.phase ≤ b.budget := (le_abs_self _).trans (hl b)
  have h2 : b.arcs (minor b.phase) ≤ b.budget := (le_abs_self _).trans (hh b)
  linarith only [h1,h2,b.target_room hu]

theorem pair_of_arcs (ha : ArcBound false) (hi : ArcBound true) : MainGoal ∧ SplitGoal :=
  pair_of_primitive (primitive_of_arcs ha hi)

end
end ShiftFactor
