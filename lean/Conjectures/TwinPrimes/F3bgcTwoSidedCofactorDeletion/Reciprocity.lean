import Conjectures.TwinPrimes.F3bgcTwoSidedCofactorDeletion.Quartet

/-
SPDX-License-Identifier: Apache-2.0
A divisor bound for short numerator sums with two auxiliary characters.
The possible zero polynomial is retained and counted over both twists.
-/
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace Cofactor
open FlatThree

variable {n s a b H v r w k j : ℕ} {D U₀ g L h Y B P Q z A F t : R}
variable {G : Vec} {i : Ix} {y : R → R} {α : R → ℂ} {β : Wt} {cost : ℤ}

theorem nz_mul (hl : L.Monic) (he : L.natDegree ≤ H) (ht : t ∈ Nz (H-L.natDegree)) :
    L*t ∈ numSet H L := by
  obtain ⟨hn,hv⟩ := nzMem.mp ht
  exact mem_filter.mpr ⟨nzMem.mpr ⟨mul_ne_zero hl.ne_zero hn,vMul le_rfl hv (by omega)⟩,
    dvd_mul_right _ _⟩

theorem sum_num_mul (hl : L.Monic) (he : L.natDegree ≤ H) (W : R → ℂ) :
    ∑ t ∈ numSet H L, W t = ∑ t ∈ Nz (H-L.natDegree), W (L*t) := by
  symm
  refine sum_bij (fun t _ => L*t) (fun _ ht => nz_mul hl he ht)
    (fun _ _ _ _ e => mul_left_cancel₀ hl.ne_zero e) ?_ (fun _ _ => rfl)
  exact fun t ht => ⟨t/L,num_div hl ht,EuclideanDomain.mul_div_cancel' hl.ne_zero
    (mem_filter.mp ht).2⟩

theorem low_prod {d e : ℕ} (hf : F ∈ V d) (ht : t ∈ V e) (hh : d+e ≤ k) :
    F*t ∈ V (k-1) := by
  by_cases h₀ : F = 0
  · rw [h₀,zero_mul];exact vZero _
  by_cases h₁ : t = 0
  · rw [h₁,mul_zero];exact vZero _
  have hd := vLt hf h₀
  have he := vLt ht h₁
  rw [vIff,natDegree_mul h₀ h₁]
  exact .inr (by omega)

theorem iv_scale (h : IsCoprime (L*A) P) (x : R) :
    ψ P (x*(L*t)*iv P (L*A)) = ψ P (x*t*iv P A) := by
  apply ψ_r
  have hl := h.of_mul_left_left
  have ha := h.of_mul_left_right
  simp only [map_mul,iv_mul hl ha]
  linear_combination red P x * red P t * red P (iv P A) * ir hl

theorem psi_lower (h : A.Monic) (hl : L.Monic) (x : R) :
    ψ (L*A) (x*(L*t)) = ψ A (x*t) := by
  rw [mul_comm L A,mul_comm L t,← mul_assoc,ψ_scale h hl]

theorem psi_transfer (h : A.Monic) (hl : L.Monic) (x : R) :
    ψ A x = ψ (L*A) (L*x) := by rw [mul_comm L A,mul_comm L x,ψ_scale h hl]

theorem omega_inf (ha : H ≤ a) (hh : 0 < H) (hm : A ∈ M a) (ht : t ∈ V H) :
    ω H t = ψ A ((-(X^(a-H):R))*t) := by
  rw [neg_mul,ψ_neg,mul_comm,ψ_top (mMem.mp hm).1 ht (memX _) hh
    (by rw [(mMem.mp hm).2];omega)]
  exact AddChar.map_neg_eq_conj _ _

def twist (a H : ℕ) (Y : R) : R := X^(a-H)*Y-X^(a-H)

def obstacle (a H : ℕ) (D g L h Y B P z F : R) :=
  P*h*(F-D*twist a H Y) + D*z*h + P*D*(g/L)*(L*B % h)

def obstruction (a H : ℕ) (D g L h Y B P z : R) : Prop :=
  ∃ F ∈ V (a-H+D.natDegree), obstacle a H D g L h Y B P z F = 0

structure Focus where
  n : ℕ
  s : ℕ
  a : ℕ
  H : ℕ
  D : R
  U₀ : R
  g : R
  L : R
  h : R
  Y : R
  B : R
  P : R
  z : R
  budget : Budget n s
  layer : Layer a H U₀ g L
  ha : H ≤ a
  an : a ≤ n
  slack : g.natDegree-L.natDegree ≤ a-H
  dm : D.Monic
  dd : D.natDegree ≤ s
  hm : h.Monic
  hd : h.natDegree ≤ 8*n
  hs : supported U₀ h
  pm : P.Monic
  pd : P.natDegree ≤ 5*n
  yb : Y ∈ V (3*a+H)
  zb : z ∈ V P.natDegree
  cp : IsCoprime g P

namespace Focus

variable (f : Focus)

def C₁ := f.g/f.L
def rest (A : R) := A/f.g
def modulus (A : R) := f.C₁ * f.rest A
def W := f.L*f.B % f.h
def gap := f.H-f.L.natDegree
def limit := f.a-f.H+f.D.natDegree
def high := twist f.a f.H f.Y
def core (A : R) := f.high - f.z*iv (f.modulus A) f.P -
  f.C₁*f.W*iv (f.rest A) f.h
def candidate (A : R) := (f.D*f.core A) % f.modulus A
def side := f.D*(f.high - f.z*iv f.C₁ f.P)
def active := (denomSet f.a f.U₀ f.g).filter fun A => IsCoprime A f.P
def χ (y : R → R) (A T : R) :=
  ψ (f.modulus A) (f.core A*T) * ψ f.D (y A*f.L*T)

theorem C₁_mon : f.C₁.Monic := (mon_div f.layer.mg f.layer.ml f.layer.lg).1
theorem C₁_mul : f.L*f.C₁ = f.g := (mon_div f.layer.mg f.layer.ml f.layer.lg).2.1
theorem C₁_deg : f.L.natDegree+f.C₁.natDegree = f.g.natDegree :=
  (mon_div f.layer.mg f.layer.ml f.layer.lg).2.2

theorem C₁_le : f.C₁.natDegree ≤ f.a-f.H := by
  have := f.C₁_deg
  have := f.slack
  omega

theorem C₁_cop : IsCoprime f.C₁ f.P :=
  f.cp.of_isCoprime_of_dvd_left ⟨f.L,f.C₁_mul.symm.trans (mul_comm _ _)⟩
theorem ha' : 0 < f.H := Nat.zero_lt_of_lt f.layer.e
theorem ge : 0 < f.gap := Nat.sub_pos_of_lt f.layer.e

theorem dom_mem (he : A ∈ f.active) : A ∈ denomSet f.a f.U₀ f.g := (mem_filter.mp he).1
theorem monicA (he : A ∈ f.active) : A ∈ M f.a := (mem_filter.mp (f.dom_mem he)).1
theorem copA (he : A ∈ f.active) : IsCoprime A f.P := (mem_filter.mp he).2
theorem rest_mem (he : A ∈ f.active) : f.rest A ∈ M (f.a-f.g.natDegree) :=
  f.layer.dom (f.dom_mem he)
theorem rest_mon (he : A ∈ f.active) : (f.rest A).Monic := (mMem.mp (f.rest_mem he)).1
theorem rest_eq (he : A ∈ f.active) : f.g*f.rest A = A := (f.layer.split (f.dom_mem he)).eq.symm
theorem rest_cop (he : A ∈ f.active) : IsCoprime f.h (f.rest A) :=
  sup_cop f.hs (f.layer.split (f.dom_mem he)).cop

theorem rest_long (he : A ∈ f.active) : f.gap ≤ (f.rest A).natDegree := by
  have := f.layer.d
  have := f.layer.e
  have := f.slack
  have := f.ha
  rw [gap,(mMem.mp (f.rest_mem he)).2]
  omega

theorem mod_mon (he : A ∈ f.active) : (f.modulus A).Monic := f.C₁_mon.mul (f.rest_mon he)
theorem rebuild (he : A ∈ f.active) : f.L*f.modulus A = A := by
  rw [modulus,← mul_assoc,f.C₁_mul,f.rest_eq he]
theorem mod_cop (he : A ∈ f.active) : IsCoprime f.P (f.modulus A) :=
  (f.copA he).symm.of_isCoprime_of_dvd_right ⟨f.L,(f.rebuild he).symm.trans (mul_comm _ _)⟩
theorem mod_deg (he : A ∈ f.active) : (f.modulus A).natDegree = f.a-f.L.natDegree := by
  have h := congrArg natDegree (f.rebuild he)
  rw [f.layer.ml.natDegree_mul (f.mod_mon he),(mMem.mp (f.monicA he)).2] at h
  omega
theorem mod_long (he : A ∈ f.active) : f.gap ≤ (f.modulus A).natDegree := by
  rw [f.mod_deg he,gap]
  exact Nat.sub_le_sub_right f.ha _
theorem W_mem : f.W ∈ V f.h.natDegree := vMod f.hm _

theorem inf_phase (he : A ∈ f.active) (ht : t ∈ V f.gap) :
    ω f.H (f.L*t) * infTwist f.a f.H f.Y (A,f.L*t) =
      ψ (f.modulus A) (f.high*t) := by
  have hm : f.L*t ∈ V f.H := vMul le_rfl ht (by unfold gap;have := f.layer.e;omega)
  rw [omega_inf f.ha f.ha' (f.monicA he) hm]
  change ψ A _ * ψ A (X^(f.a-f.H)*f.Y*(f.L*t)) = _
  rw [← ψ_add,← add_mul,add_comm,← sub_eq_add_neg]
  exact (congrArg (fun p => ψ p (f.high*(f.L*t))) (f.rebuild he).symm).trans
    (psi_lower (f.mod_mon he) f.layer.ml _)

theorem prime_phase (he : A ∈ f.active) (ht : t ∈ V f.gap) :
    freq f.P f.z (A,f.L*t) =
      ψ (f.modulus A) (-(f.z*iv (f.modulus A) f.P*t)) := by
  have hc : IsCoprime (f.L*f.modulus A) f.P := (f.rebuild he).symm ▸ f.copA he
  have hv : f.z*t ∈ V ((f.P*f.modulus A).natDegree-1) :=
    low_prod f.zb ht (by rw [f.pm.natDegree_mul (f.mod_mon he)]
                         exact Nat.add_le_add_left (f.mod_long he) _)
  change ψ f.P (f.z*(f.L*t)*iv f.P A) = _
  rw [show iv f.P A = iv f.P (f.L*f.modulus A) by rw [f.rebuild he],iv_scale hc,
    ψ_recip_low f.pm (f.mod_mon he) (f.mod_cop he) hv,mul_right_comm f.z]

theorem finite_phase (he : A ∈ f.active) (ht : t ∈ V f.gap) :
    finTwist f.h f.g f.B (A,f.L*t) =
      ψ (f.modulus A) (-(f.C₁*f.W*iv (f.rest A) f.h*t)) := by
  have hv : f.W*t ∈ V ((f.h*f.rest A).natDegree-1) :=
    low_prod f.W_mem ht (by rw [f.hm.natDegree_mul (f.rest_mon he)]
                            exact Nat.add_le_add_left (f.rest_long he) _)
  have hh : ψ f.h (f.B*(f.L*t)*iv f.h (A/f.g)) = ψ f.h (f.W*t*iv f.h (f.rest A)) := by
    apply ψ_r
    simp only [W,rest,map_mul,rmod]
    ring
  change ψ f.h (f.B*(f.L*t)*iv f.h (A/f.g)) = _
  rw [hh,ψ_recip_low f.hm (f.rest_mon he) (f.rest_cop he) hv,
    psi_transfer (f.rest_mon he) f.C₁_mon,modulus]
  congr 1
  ring

theorem ray_phase (he : A ∈ f.active) (ht : t ∈ V f.gap) (y : R → R) (α : R → ℂ) :
    ray f.a f.H f.D f.g f.h f.Y f.B y α (f.P,f.z) (A,f.L*t) = α A * f.χ y A t := by
  rw [ray,ite_eq_left (f.copA he),tone,f.prime_phase he ht,f.finite_phase he ht]
  have he' : amp f.H f.D y α (A,f.L*t) * infTwist f.a f.H f.Y (A,f.L*t) =
      α A * ψ f.D (y A*f.L*t) * ψ (f.modulus A) (f.high*t) := by
    rw [← f.inf_phase he ht]
    simp only [amp]
    ring_nf
  rw [he',χ,core,sub_mul,sub_mul,sub_eq_add_neg,sub_eq_add_neg,ψ_add,ψ_add]
  ring

theorem beam_sum (y : R → R) (α : R → ℂ) :
    beam f.a f.H f.D f.U₀ f.g f.L f.h f.Y f.B y α (f.P,f.z) =
      ∑ A ∈ f.active, α A * ∑ T ∈ Nz f.gap, f.χ y A T := by
  rw [beam,region,sum_product,active,sum_filter]
  refine sum_congr rfl fun A hA => ?_
  split
  next hc =>
    have he : A ∈ f.active := mem_filter.mpr ⟨hA,hc⟩
    rw [sum_num_mul f.layer.ml f.layer.e.le,mul_sum]
    exact sum_congr rfl fun t ht => f.ray_phase he (nzMem.mp ht).2 y α
  next hc => simp [ray,hc]

theorem char_add (y : R → R) (A x t : R) :
    f.χ y A (x+t) = f.χ y A x * f.χ y A t := by
  simp only [χ,mul_add,ψ_add]
  ring

theorem char_norm (y : R → R) (A t : R) : ‖f.χ y A t‖ = 1 := by simp [χ]
theorem char_zero (y : R → R) (A : R) : f.χ y A 0 = 1 := by simp [χ]

def low (A : R) := f.candidate A ∈ V f.limit

theorem char_vanish (he : A ∈ f.active) (he' : f.D.natDegree ≤ f.gap)
    (h : ¬f.low A) (y : R → R) : ∑ t ∈ V f.gap, f.χ y A t = 0 := by
  have hd : (f.modulus A).natDegree-(f.gap-f.D.natDegree) = f.limit := by
    have := f.mod_long he
    have := f.layer.e
    have := f.ha
    rw [f.mod_deg he,limit]
    unfold gap at *
    omega
  have hv : (f.D*f.core A) % f.modulus A ∉
      V ((f.modulus A).natDegree-(f.gap-f.D.natDegree)) := by rw [hd];exact h
  obtain ⟨t,ht,hn⟩ := orth_witness (f.mod_mon he) hv
  apply vvanish (f.char_add y A) (vMul (x := f.D) le_rfl ht (by omega))
  rw [χ,ψ_dvd (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),mul_one,
    mul_left_comm (f.core A) f.D,← mul_assoc]
  exact hn

theorem candidate_mod (he : A ∈ f.active) (hd : Q ∣ f.modulus A) :
    red Q (f.candidate A) = red Q (f.D*(f.high-f.z*iv Q f.P-f.C₁*f.W*iv (f.rest A) f.h)) := by
  have hh := rdown hd (rmod (f.modulus A) (f.D*f.core A))
  rw [candidate,hh,core]
  simp only [map_mul,map_sub,iv_down (f.mod_cop he) hd]

theorem candidate_C₁ (he : A ∈ f.active) : red f.C₁ (f.candidate A) = red f.C₁ f.side := by
  rw [f.candidate_mod he (dvd_mul_right f.C₁ (f.rest A)),side]
  simp only [map_mul,map_sub,rSelf,zero_mul,sub_zero]

theorem candidate_dvd (he : A ∈ f.active) :
    f.rest A ∣ obstacle f.a f.H f.D f.g f.L f.h f.Y f.B f.P f.z (f.candidate A) := by
  change f.rest A ∣ f.P*f.h*(f.candidate A-f.D*f.high) + f.D*f.z*f.h + f.P*f.D*f.C₁*f.W
  rw [← rz]
  have hc := (f.mod_cop he).of_isCoprime_of_dvd_right (dvd_mul_left (f.rest A) f.C₁)
  have hr := f.rest_cop he
  rw [map_add,map_add,map_mul,map_sub,f.candidate_mod he (dvd_mul_left (f.rest A) f.C₁)]
  simp only [map_mul,map_sub]
  let R₀ := red (f.rest A)
  linear_combination
    -R₀ f.h * R₀ f.D * R₀ f.z * ir hc - R₀ f.P * R₀ f.D * R₀ f.C₁ * R₀ f.W * ir hr

theorem twist_deg : f.high.natDegree ≤ 4*f.n+f.n := by
  have he := vLe f.yb
  have h₁ := f.ha
  have h₂ := f.an
  rw [high,twist]
  refine (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans ?_) ?_) <;> rw [natDegree_X_pow] <;> omega

theorem obstacle_deg (hd : f.D.natDegree ≤ f.gap) (hf : F ∈ V f.limit) :
    (obstacle f.a f.H f.D f.g f.L f.h f.Y f.B f.P f.z F).natDegree ≤ 100*f.n := by
  have hf' := vLe hf
  have h₁ := f.ha
  have h₂ := f.an
  have h₃ := f.pd
  have h₄ := f.hd
  have h₅ := vLe f.zb
  have h₆ := vLe f.W_mem
  have h₇ := f.C₁_le
  have h₈ := f.twist_deg
  unfold gap at hd
  unfold limit at hf'
  change (f.P*f.h*(F-f.D*f.high)+f.D*f.z*f.h+f.P*f.D*f.C₁*f.W).natDegree ≤ _
  have hu : (F-f.D*f.high).natDegree ≤ 10*f.n :=
    (natDegree_sub_le _ _).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))
  have hmul {x y : R} {i j : ℕ} (hx : x.natDegree ≤ i) (hy : y.natDegree ≤ j) :
      (x*y).natDegree ≤ i+j := natDegree_mul_le.trans (Nat.add_le_add hx hy)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le ((hmul (hmul h₃ h₄) hu).trans (by omega))
      ((hmul (hmul hd h₅) h₄).trans (by omega))))
    ((hmul (hmul (hmul h₃ hd) h₇) h₆).trans (by omega)))

def options := (V f.limit).filter fun F => red f.C₁ F = red f.C₁ f.side
def good := f.active.filter f.low

theorem opt_le : (f.options.card:ℝ) ≤ q ((f.limit:ℤ)-f.C₁.natDegree) := by
  have hd : f.C₁.natDegree ≤ f.limit := f.C₁_le.trans (Nat.le_add_right _ _)
  have he := card_res_long f.C₁_mon hd f.side
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at he
  rw [← Nat.cast_sub hd,qnat]
  exact le_of_eq (by exact_mod_cast he)

theorem good_card (hd : f.D.natDegree ≤ f.gap)
    (h : ¬obstruction f.a f.H f.D f.g f.L f.h f.Y f.B f.P f.z) :
    (f.good.card:ℝ) ≤ q ((f.limit:ℤ)-f.C₁.natDegree+f.s) := by
  have hm (A : R) (ha : A ∈ f.good) : f.candidate A ∈ f.options := by
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hb,f.candidate_C₁ ha⟩
  refine card_by hm f.opt_le ?_
  intro F hF
  have h₁ := (mem_filter.mp hF).1
  have hn : obstacle f.a f.H f.D f.g f.L f.h f.Y f.B f.P f.z F ≠ 0 :=
    fun hh => h ⟨F,h₁,hh⟩
  refine le_trans ?_ (f.budget.dv hn (f.obstacle_deg hd h₁))
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn f.rest ?_ ?_
  · intro A ha
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    have hh := (mem_filter.mp ha).1
    rw [← e]
    exact (FlatThree.div_mem (show obstacle f.a f.H f.D f.g f.L f.h f.Y f.B f.P f.z (f.candidate A) ≠ 0 by rw [e];exact hn)).mpr ⟨f.rest_mon hh,f.candidate_dvd hh⟩
  intro A ha B hb e
  have hA := (mem_filter.mp (mem_filter.mp ha).1).1
  have hB := (mem_filter.mp (mem_filter.mp hb).1).1
  exact (f.rest_eq hA).symm.trans ((congrArg (f.g * ·) e).trans (f.rest_eq hB))

theorem limit_eq :
    (f.limit:ℤ)-f.C₁.natDegree+f.gap = f.a-(f.g.natDegree:ℤ)+f.D.natDegree := by
  have := f.C₁_deg
  have := f.ha
  have := f.layer.e
  unfold limit gap
  omega

theorem full_bound (hd : f.D.natDegree ≤ f.gap)
    (h : ¬obstruction f.a f.H f.D f.g f.L f.h f.Y f.B f.P f.z)
    (hα : ∀ A ∈ M f.a, ‖α A‖ ≤ q (12*(f.s:ℤ))) (y : R → R) :
    ‖∑ A ∈ f.active, α A * ∑ T ∈ V f.gap, f.χ y A T‖ ≤
      q (f.a-(f.g.natDegree:ℤ)+14*f.s) := by
  have he : (∑ A ∈ f.active, α A * ∑ T ∈ V f.gap, f.χ y A T) =
      ∑ A ∈ f.good, α A * ∑ T ∈ V f.gap, f.χ y A T := by
    rw [good,sum_filter]
    refine sum_congr rfl fun A hA => ?_
    split
    · rfl
    next hn => rw [f.char_vanish hA hd hn,mul_zero]
  rw [he]
  refine norm_q' (f.good_card hd h) (y := 12*(f.s:ℤ)+f.gap) ?_ ?_
  · intro A hA
    refine norm_qmul (hα A (f.monicA (mem_filter.mp hA).1)) ?_
    exact norm_q' (qv _).le (y := 0) (fun t _ => by rw [f.char_norm,qzero]) (by omega)
  have := f.limit_eq
  have := f.dd
  omega

theorem beam_limit (h : ¬obstruction f.a f.H f.D f.g f.L f.h f.Y f.B f.P f.z)
    (hα : ∀ A ∈ M f.a, ‖α A‖ ≤ q (12*(f.s:ℤ))) (y : R → R) :
    ‖beam f.a f.H f.D f.U₀ f.g f.L f.h f.Y f.B y α (f.P,f.z)‖ ≤
      q (peak f.s f.a f.g) := by
  by_cases hd : f.D.natDegree ≤ f.gap
  · have h₁ := f.full_bound hd h hα y
    have h₂ : ‖∑ A ∈ f.active, α A‖ ≤ q (f.a-(f.g.natDegree:ℤ)+12*f.s) :=
      norm_q (card_sub f.layer.dc _) fun A hA => hα A (f.monicA hA)
    have he (A : R) : (∑ T ∈ Nz f.gap, f.χ y A T) =
        (∑ T ∈ V f.gap, f.χ y A T)-1 := by
      have ht := sum_erase_add (V f.gap) (f.χ y A) (vZero _)
      rw [f.char_zero] at ht
      exact eq_sub_of_add_eq ht
    rw [f.beam_sum]
    simp_rw [he,mul_sub,mul_one,sum_sub_distrib]
    have := f.budget.big
    exact (norm_sub_le _ _).trans (qsum h₁ h₂ (by unfold peak;omega) (by unfold peak;omega))
  refine (f.layer.beam_raw hα _ _ _ _ _ _).trans (qle ?_)
  have := f.dd
  have := f.layer.e
  unfold gap at hd
  unfold vol peak
  omega

end Focus

/- Three consequences of the vanishing of the obstruction polynomial. -/
theorem obstruction_P (ho : obstruction a H D g L h Y B P z) (hp : IsCoprime P h)
    (hz : IsCoprime z P) : P ∣ D := by
  obtain ⟨F,_,he⟩ := ho
  have hh := congrArg (red P) he
  simp only [obstacle,map_mul,map_add,rSelf,map_zero,zero_mul,zero_add,add_zero] at hh
  exact hz.symm.dvd_of_dvd_mul_right (hp.dvd_of_dvd_mul_right
    (rz.mp (by rw [map_mul,map_mul];exact hh : red P (D*z*h) = 0)))

theorem obstruction_h (ho : obstruction a H D g L h Y B P z) (hp : IsCoprime P h)
    (hl : L.Monic) (hd : L ∣ g) : h ∣ D*g*B := by
  obtain ⟨F,_,he⟩ := ho
  have hh := congrArg (red h) he
  simp only [obstacle,map_mul,map_add,rSelf,rmod,map_zero,mul_zero,zero_mul,add_zero,zero_add] at hh
  have h₁ : h ∣ P*(D*g*B) := by
    apply rz.mp
    rw [show P*(D*g*B) = P*D*(g/L)*(L*B) by
      linear_combination -P*D*B * (EuclideanDomain.mul_div_cancel' hl.ne_zero hd)]
    simpa only [map_mul] using hh
  exact hp.symm.dvd_of_dvd_mul_left h₁

theorem obstruction_unique {Y' : R} (ho : obstruction a H D g L h Y B P z)
    (ho' : obstruction a H D g L h Y' B P z) (hm : h.Monic) (hp : P.Monic) (hd : D.Monic) :
    Y = Y' := by
  obtain ⟨F,hF,h₁⟩ := ho
  obtain ⟨F',hF',h₂⟩ := ho'
  have hh : F-F' = D*(X^(a-H):R)*(Y-Y') := by
    apply mul_left_cancel₀ (hp.mul hm).ne_zero
    unfold obstacle twist at h₁ h₂
    linear_combination h₁-h₂
  by_contra hn
  have hv := vSub hF hF'
  rw [hh] at hv
  have hm' := hd.mul (monic_X_pow (a-H))
  have he := vLt hv (mul_ne_zero hm'.ne_zero (sub_ne_zero.mpr hn))
  rw [natDegree_mul hm'.ne_zero (sub_ne_zero.mpr hn),hd.natDegree_mul (monic_X_pow _),
    natDegree_X_pow] at he
  omega

theorem obstruction_total (ho : obstruction a H D (G i) L h Y (residue h G B i) P z)
    (hp : IsCoprime P h) (hl : L.Monic) (hd : L ∣ G i) :
    h ∣ D*(∏ j, G j)*B := by
  have he := rz.mpr (obstruction_h ho hp hl hd)
  rw [← other_mul G i]
  apply rz.mp
  simp only [residue,map_mul,rmod] at he
  simp only [map_mul]
  rw [← mul_assoc, mul_assoc (red h D * red h (G i))]
  exact he

def soluble (a H : ℕ) (D g L h : R) (G : Vec) (i : Ix) (t : Sample) :=
  obstruction a H D g L h t.1.1 (residue h G t.1.2 i) t.2.1 t.2.2

theorem soluble_card (hd : D.Monic) (hh : h.Monic)
    (hg : ∀ i, (G i).Monic) (hl : L.Monic) (hlg : L ∣ G i)
    (hc : supported (∏ i, G i) h) (hs : D.natDegree ≤ s) (a H r w : ℕ) :
    (((samples r w h (∏ i, G i)).filter (soluble a H D (G i) L h G i)).card:ℝ)
      ≤ q (degV G + 3*(s:ℤ)) := by
  let T := (samples r w h (∏ i, G i)).filter (soluble a H D (G i) L h G i)
  let Q := D * ∏ j, G j
  have hq : Q.Monic := hd.mul (all_mon hg)
  have h₁ (t : Sample) (ht : t ∈ T) :
      t.2.1 ∈ M w ∧ t.2.2 ∈ V w ∧ w ≤ s ∧ Q*t.1.2/h ∈ V Q.natDegree ∧ h ∣ Q*t.1.2 := by
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨hu,hv⟩ := mem_product.mp ht
    obtain ⟨h₁,h₂,h₃,h₄⟩ := arc_mem.mp hv
    have hcop := (sup_cop hc h₃).symm
    have h₅ := obstruction_P he hcop h₄
    have h₆ : h ∣ Q*t.1.2 := obstruction_total he hcop hl hlg
    refine ⟨h₁,h₂,(mMem.mp h₁).2.symm.le.trans
      ((natDegree_le_of_dvd h₅ hd.ne_zero).trans hs),?_,h₆⟩
    have h₇ : Q*t.1.2 ∈ V (Q.natDegree+h.natDegree) :=
      vMul le_rfl (mem_product.mp hu).2 le_rfl
    by_cases hn : Q*t.1.2 = 0
    · rw [hn,EuclideanDomain.zero_div]; exact vZero _
    have hb := vLt h₇ hn
    have hmul := EuclideanDomain.mul_div_cancel' hh.ne_zero h₆
    have hn' : Q*t.1.2/h ≠ 0 := right_ne_zero_of_mul (hmul.symm ▸ hn : h*(Q*t.1.2/h) ≠ 0)
    have e := congrArg natDegree hmul
    rw [natDegree_mul hh.ne_zero hn'] at e
    exact vIff.mpr (.inr (by omega))
  rcases T.eq_empty_or_nonempty with ht|⟨t,ht⟩
  · change (T.card:ℝ) ≤ _
    rw [ht,card_empty,Nat.cast_zero]
    exact qn _
  have hw := (h₁ t ht).2.2.1
  have hc' := card_prod (card_prod (qM w).le (qv w).le) (qv Q.natDegree).le
  refine le_trans ?_ (hc'.trans (qle ?_))
  · apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (fun t : Sample => (t.2,Q*t.1.2/h)) ?_ ?_
    · intro t ht
      obtain ⟨hp,hz,_,ho,_⟩ := h₁ t ht
      exact mem_product.mpr ⟨mem_product.mpr ⟨hp,hz⟩,ho⟩
    intro t ht u hu e
    obtain ⟨hp,_,_,_,hpt⟩ := h₁ t ht
    have hpu := (h₁ u hu).2.2.2.2
    obtain ⟨he,hb⟩ := Prod.mk.inj e
    have hB : t.1.2 = u.1.2 := mul_left_cancel₀ hq.ne_zero
      ((EuclideanDomain.mul_div_cancel' hh.ne_zero hpt).symm.trans
        ((congrArg (h * ·) hb).trans (EuclideanDomain.mul_div_cancel' hh.ne_zero hpu)))
    have h₀ := (mem_filter.mp ht).2
    have h₀' := (mem_filter.mp hu).2
    unfold soluble at h₀ h₀'
    rw [← hB,← he] at h₀'
    exact Prod.ext (Prod.ext (obstruction_unique h₀ h₀' hh (mMem.mp hp).1 hd) hB) he
  rw [show Q.natDegree = D.natDegree + degV G from hd.natDegree_mul (all_mon hg)]
  omega

theorem rare_soluble (M₀ : Stage n s a b H v D) (c : Cluster a H U₀ G)
    (hp : price U₀ G < need s b H) (hb : SmallWt a s 12 β)
    (hw : Window n a H v r w U₀ h cost)
    {t : Sample} (ht : t ∈ samples r w h (∏ j, G j))
    (hr : rare a H s D U₀ h G y β i t) :
    soluble a H D (G i) (uniqueP U₀ G i) h G i t := by
  obtain ⟨hy,ht⟩ := mem_product.mp ht
  obtain ⟨hm,hz,hg,_⟩ := arc_mem.mp ht
  have h₁ := M₀.band.gaps.1
  have h₂ := c.charge i
  have hsl : (G i).natDegree - (uniqueP U₀ G i).natDegree ≤ a-H := by omega
  have hP := (mMem.mp hm).1
  have hdeg := (mMem.mp hm).2
  let F : Focus := {
    n := n, s := s, a := a, H := H, D := D, U₀ := U₀, g := G i, L := uniqueP U₀ G i
    h := h, Y := t.1.1, B := residue h G t.1.2 i, P := t.2.1, z := t.2.2
    budget := M₀.hs, layer := c.layer i, ha := M₀.ha, an := M₀.an, slack := hsl
    dm := M₀.dm, dd := M₀.dd, hm := hw.mon, hd := hw.deg, hs := hw.sup
    pm := hP, pd := hdeg.le.trans hw.hi, yb := vMono (mem_product.mp hy).1 hw.top
    zb := by rw [hdeg];exact hz
    cp := hg.of_isCoprime_of_dvd_left (pos_dvd G i) }
  by_contra he
  exact not_lt_of_ge (F.beam_limit he (hb i) y) hr

theorem rare_estimate (n s : ℕ) : RareEstimate n s := by
  intro a b H v r w D U₀ h G cost y β M₀ c hp hb hw i
  refine le_trans ?_ (soluble_card M₀.dm hw.mon c.mg (c.ml i) (c.layer i).lg
    (sup_prod hw.sup c.cov) M₀.dd a H r w)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨ht,hr⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,rare_soluble M₀ c hp hb hw ht hr⟩

theorem centered (hs : Budget n s) : Centered n s :=
  RareEstimate.centered (rare_estimate n s) hs

end Cofactor
