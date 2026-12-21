import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.LongLocal

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
The Gram matrix and its dual quadratic form at radius m/4.
-/
noncomputable section
namespace Neighbours.Sieve
open Real OrderTriple NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open scoped Matrix

def metric137 (m : ℕ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![5*(m:ℂ)*s/4, 2*s; 2*s, 4*s/m]

variable {m h : ℕ} {s c d : ℝ}

lemma det137 (hm : 0 < m) (s : ℝ) : (metric137 m s).det = (s:ℂ)^2 := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [Matrix.det_fin_two,metric137]
  field_simp
  ring

lemma inv137 (hm : 0 < m) (hs : 0 < s) :
    (metric137 m s)⁻¹ = !![4/((m:ℂ)*s), -2/s; -2/s, 5*m/(4*s)] := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [metric137,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring

lemma quad137 (hm : 0 < m) (hs : 0 < s) (h : ℕ) :
    (![(h:ℂ),1] ᵥ* (metric137 m s)⁻¹) ⬝ᵥ ![(h:ℂ),1] = ((radius m h/s:ℝ):ℂ) := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [inv137 hm hs]
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_two,radius]
  field_simp
  ring

lemma detNorm137 (hm : 0 < m) (hs : 0 < s) :
    log ‖(metric137 m s).det‖ = 2*log s := by
  rw [det137 hm,norm_pow,Complex.norm_of_nonneg hs.le,log_pow,Nat.cast_ofNat]

lemma fee137 (hm : 0 < m) (hs : 0 < s) (hd : 14 ≤ d) (hc : 0 ≤ c) :
    (monitor h d c hd hc).fee (metric137 m s) = log (radius m h)/2 := by
  have hr := radius_pos hm h
  have ha : (fun i => ((monitor h d c hd hc).α i:ℂ)) = ![(h:ℂ),1] := by
    funext i
    fin_cases i <;> simp [Flag.α,monitor]
  simp only [Flag.fee,ha,detNorm137 hm hs,quad137 hm hs,Complex.norm_of_nonneg
    (div_pos hr hs).le,log_div hr.ne' hs.ne']
  ring

end Neighbours.Sieve
end

/-
The volume term in the spectral bound, including the scalar content.
-/
noncomputable section
namespace Neighbours.Sieve
open Real

def scale137 (a m : ℕ) : ℝ :=
  m*(4*(m:ℝ)^2+16*((m:ℝ)-2*((a+m:ℕ):ℝ))^2+8)

variable {a m : ℕ} {d : ℝ}

lemma scale_pos (a : ℕ) (hm : 0 < m) : 0 < scale137 a m := by
  unfold scale137
  positivity

lemma scale_bound (a : ℕ) (hm : 0 < m) :
    scale137 a m ≤ ((4*m:ℕ):ℝ)^2*((a+m:ℕ):ℝ)^2*(4/m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm'' : (0:ℝ) < m := by exact_mod_cast hm
  have ha : (m:ℝ) ≤ ((a+m:ℕ):ℝ) := by exact_mod_cast Nat.le_add_left _ _
  unfold scale137
  rw [Nat.cast_mul,Nat.cast_ofNat,show (4*(m:ℝ))^2*((a+m:ℕ):ℝ)^2*(4/m) =
    m*(64*((a+m:ℕ):ℝ)^2) by field_simp;ring]
  apply mul_le_mul_of_nonneg_left _ hm''.le
  nlinarith [mul_le_mul_of_nonneg_left ha hm''.le]

lemma logScale_bound (a : ℕ) (hm : 0 < m) (hd : 0 < d) :
    log (scale137 a m) - 2*log ((4*m:ℕ):ℝ) + 2*log d ≤ 2*topLog a m + log (4*d^2/m) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h := log_le_log (scale_pos a hm) (scale_bound a hm)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_ofNat] at h
  rw [show 4*d^2/m=4/m*d^2 by ring,log_mul (by positivity) (by positivity),log_pow,
    Nat.cast_ofNat,topLog]
  linarith

end Neighbours.Sieve
end

/-
An integral realization of the metric from Xiru An's proof.
The first row realizes every conjugate of the input vector.
-/
noncomputable section
namespace Neighbours.Sieve
open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open scoped Matrix

def layer {A : Type} {b : ℕ} (l : ℕ) (r : A) (t : Fin b → A) :=
  Fin.append (fun _ : Fin l => r) t

lemma layer_sum {A : Type} {b : ℕ} (l : ℕ) (r : A) (t : Fin b → A) (f : A → ℂ) :
    ∑ i, f (layer l r t i) = l*f r + ∑ i, f (t i) := by
  simp [layer,Fin.sum_univ_add]

abbrev size137 (m : ℕ) := 1+(1+(7+(2+(1+(m^2-1)))))

def second137 (a m : ℕ) (R : Type) [CommRing R] : Fin 2 → R :=
  ![8*m*((a+m:ℕ):R)-5*(m:R)^2,16*((a+m:ℕ):R)-8*m]

def family137 (a m : ℕ) (R : Type) [CommRing R] : Fin (size137 m) → Fin 2 → R :=
  layer 1 (vec137 a m R) (layer 1 (second137 a m R)
    (layer 7 ![(m:R),2] (layer 2 ![(m:R),1] (layer 1 ![0,1] (fun _ => ![1,0])))))

def slot137 (m : ℕ) : Fin (size137 m) := Fin.castAdd _ (0 : Fin 1)

def mat137 (a m : ℕ) (R : Type) [CommRing R] :
    Matrix (Fin (size137 m) ⊕ Fin 2) (Fin 2) R :=
  Matrix.of (Sum.elim (family137 a m R) (fun _ => 0))

variable {a m : ℕ} {R : Type} [CommRing R] {K : Type} [Field K] [NumberField K]

lemma mat137_inl (a m : ℕ) (j : Fin (size137 m)) :
    mat137 a m R (.inl j) = family137 a m R j := rfl

lemma mat137_inr (a m : ℕ) (j : Fin 2) :
    mat137 a m R (.inr j) = 0 := rfl

lemma slot137_eq (a m : ℕ) :
    mat137 a m R (.inl (slot137 m)) = vec137 a m R := by
  rw [mat137_inl,family137,slot137,layer,Fin.append_left]

omit [NumberField K] in
lemma vec137_cast (a m : ℕ) :
    (fun i => ((vec137 a m (𝓞 K) i) : K)) = vec137 a m K := by
  funext i
  fin_cases i <;> simp [vec137,map_ofNat]

lemma slot137_gal (a m : ℕ) (τ : Gal(K/ℚ)) (i : Fin 2) :
    (mat137 a m (𝓞 K) (.inl (slot137 m)) i : K) = τ (vec137 a m (𝓞 K) i : K) := by
  rw [slot137_eq]
  fin_cases i <;> simp [vec137,map_ofNat]

lemma sum137 (hm : 0 < m) (a : ℕ) (f : (Fin 2 → R) → ℂ) (hz : f 0 = 0) :
    ∑ j, f (mat137 a m R j) =
    f (vec137 a m R) + (f (second137 a m R) + (7*f ![m,2] +
    (2*f ![m,1] + (f ![0,1] + ((m:ℂ)^2-1)*f ![1,0])))) := by
  have hm' : 1 ≤ m^2 := by exact Nat.one_le_pow 2 m hm
  simp only [Fintype.sum_sum_type, mat137_inl,mat137_inr,
    hz,sum_const_zero,add_zero,family137,layer_sum]
  simp [Nat.cast_sub hm']

end Neighbours.Sieve
end

/-
Evaluation of the integral Gram matrix at each embedding.
-/
noncomputable section
namespace Neighbours.Sieve
open Real NumberField Finset
open scoped Matrix

variable {a m : ℕ} {R : Type} [CommRing R]

def pair137 (σ : R →+* ℂ) (i j : Fin 2) (r : Fin 2 → R) := star (σ (r i)) * σ (r j)

lemma gram137 (a : ℕ) (hm : 0 < m) (σ : R →+* ℂ) :
    1 + ((mat137 a m R).map σ)ᴴ * (mat137 a m R).map σ = metric137 m (scale137 a m) := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  ext i j
  rw [Matrix.add_apply,Matrix.mul_apply]
  change (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
    ∑ k, pair137 σ i j (mat137 a m R k) = _
  rw [sum137 hm a (pair137 σ i j) (by simp [pair137])]
  fin_cases i <;> fin_cases j <;>
    simp [vec137,second137,pair137,metric137,scale137,map_ofNat] <;> field_simp <;> ring

end Neighbours.Sieve
end

/-
Building the spectral input for one long interval of integers.
-/
noncomputable section
namespace Neighbours.Sieve
open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith
open scoped Matrix BigOperators

structure Setup (a m : ℕ) (d : ℝ) : Prop where
  ha : 0 < a
  hm : 0 < m
  hd : 14 ≤ d
  hs : d-1 < totalMass a m - 2*topLog a m

namespace Setup
variable {a m : ℕ} {d : ℝ} (s : Setup a m d) (K : Type) [Field K] [NumberField K]

def input : Input K where
  band := band137 d s.hd
  x := vec137 a m (𝓞 K)
  x_ne_zero := by
    intro hx
    have he := congrFun hx 1
    change ((4*m:ℕ):𝓞 K) = 0 at he
    have : 4*m = 0 := by exact_mod_cast he
    have := s.hm
    omega
  flag := flags137 K a m d s.hd
  fits := by
    intro v
    rw [vec137_cast]
    exact fits137 s.hd s.ha s.hm v
  stable := stable137 s.ha s.hd s.hs
  finite := finiteFlags s.hd
  m := size137 m
  L := mat137 a m (𝓞 K)
  slot := fun _ => .inl (slot137 m)
  slot_eq := slot137_gal a m
  Ldummy := fun _ _ => rfl

lemma xi (σ : K →+* ℂ) : (s.input K).Xi σ = metric137 m (scale137 a m) :=
  gram137 a s.hm (σ.comp (algebraMap (𝓞 K) K))

lemma vol : (s.input K).j = log (scale137 a m) := by
  simp [Input.j,xi,detNorm137 s.hm (scale_pos a s.hm)]

lemma penalty (v : FinPlace K) :
    (s.input K).S v = log (radius m (peak a m v.resPrime.val))/2 := by
  unfold Input.S
  simp only [xi]
  change (𝔼 _σ : K →+* ℂ, (at137 a m d s.hd v.resPrime).fee (metric137 m (scale137 a m))) = _
  simp [at137,fee137 s.hm (scale_pos a s.hm),radius_flip (peak_le ..)]

lemma content : Weighted.Total (s.input K).δ (log ((4*m:ℕ):ℝ)) := by
  change Weighted.Total (fun v => delta v (fun i => (vec137 a m (𝓞 K) i : K))) _
  rw [vec137_cast]
  exact totalDelta ..

end Setup
end Neighbours.Sieve
end

/-
Spectral comparison, now expressed entirely in terms of positions,
the mass carried by each position, and the top of the interval.
-/
noncomputable section
namespace Neighbours.Sieve
open Real NumberField Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open OAI.NumberTheory.Transcendence.Arith

def reward (a m : ℕ) (d : ℝ) : ℝ :=
  ∑ i ∈ range (m+1), gain d (radius m i)*mass a m i

namespace Setup
variable {a m : ℕ} {d : ℝ} (s : Setup a m d) (K : Type) [Field K] [NumberField K]

lemma payment :
    Weighted.Total (fun v : FinPlace K =>
        ((s.input K).flag v).psi (s.input K).band +
        2 * (s.input K).band.width * (s.input K).δ v -
        ((s.input K).flag v).w * (s.input K).S v)
      (reward a m d/d + 2*(band137 d s.hd).width*log ((4*m:ℕ):ℝ)) := by
  have ht := (pieceTotal K a m (fun i => gain d (radius m i))).div d
  refine (ht.add ((s.content K).mul (2*(band137 d s.hd).width))).congr ?_
  intro v
  have hd : 0 < d := by linarith [s.hd]
  have hv : (at137 a m d s.hd v.resPrime).psi (band137 d s.hd) =
      peakCost a m v.resPrime*rate137 d/d :=
    (eq_div_iff hd.ne').mpr ((mul_comm _ _).trans (monitor_psi _ _))
  rw [s.penalty]
  change _ = (at137 a m d s.hd v.resPrime).psi (band137 d s.hd) +
    2*(band137 d s.hd).width*(s.input K).δ v -
    peakCost a m v.resPrime*(2/d)*(log (radius m (peak a m v.resPrime.val))/2)
  rw [hv,gain]
  ring

include s in
lemma spectral [IsGalois ℚ K] [IsTotallyComplex K] :
    reward a m d ≤ (d-1)*(2*topLog a m + log (4*d^2/m)) - 3.93*d := by
  have hd : 0 < d := by linarith [s.hd]
  have hb := Spectral.inequality (s.input K)
  have ht := (s.payment K).eq
  unfold Weighted.wsum at ht
  unfold Input.Bound at hb
  rw [ht,s.vol] at hb
  change _ ≤ (band137 d s.hd).width*
    (log (scale137 a m)+2*(band137 d s.hd).len+4*theta (band137 d s.hd)) at hb
  have h := mul_le_mul_of_nonneg_left hb hd.le
  rw [mul_add,mul_div_cancel₀ _ hd.ne',← mul_assoc d (2*_) _,mul_left_comm d 2,
    width137,← mul_assoc d _ _,width137,len137] at h
  have hu := mul_le_mul_of_nonneg_left (logScale_bound a s.hm hd) (show 0 ≤ d-1 by linarith [s.hd])
  linarith only [h,hu,thetaCost s.hd]

include s in
lemma compare : reward a m d ≤ (d-1)*(2*topLog a m + log (4*d^2/m)) - 3.93*d := by
  let K := CyclotomicField 4 ℚ
  have : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {4} ℚ K
  have : IsTotallyComplex K := IsCyclotomicExtension.Rat.isTotallyComplex K (n:=4) (by decide)
  exact s.spectral K

end Setup
end Neighbours.Sieve
end
