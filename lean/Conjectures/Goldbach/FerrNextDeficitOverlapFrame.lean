import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0
Deficit of overlapping weighted windows via the left kernel and Bessel's inequality.
-/

/- SPDX-License-Identifier: Apache-2.0
The first two lemmas are adapted from @jaan1025,
Conjectures/Goldbach/FerrPrimeSineRankResidual.lean,
commit 884ba2d32b732e5fcdf06412a9ff4119fb504861.
They are exposed in OFR for the weighted sine identity below. -/
noncomputable section
namespace OFR
open Finset
lemma sum_cos_two_pi_mul_div_eq_zero (N : ℕ) (hN : 0 < N) (z : ℤ)
    (hndvd : ¬ ((N : ℤ) ∣ z)) :
    ∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * (k : ℝ) * (z : ℝ) / (N : ℝ)) = 0 := by
  let ζ : ℂ := Complex.exp ((2 * Real.pi * (z : ℝ) / (N : ℝ) : ℝ) * Complex.I)
  have hterm : ∀ k : ℕ,
      Real.cos (2 * Real.pi * (k : ℝ) * (z : ℝ) / (N : ℝ)) = (ζ ^ k).re := by
    intro k
    have hpow : ζ ^ k = Complex.exp ((2 * Real.pi * (k : ℝ) * (z : ℝ) / (N : ℝ) : ℝ) * Complex.I) := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow, Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm]
  rw [← Complex.re_sum]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨q, hq⟩
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hq' : ((z : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) =
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
      convert hq using 1
      push_cast
      ring
    have hzN : (z : ℂ) / (N : ℂ) = (q : ℂ) := mul_right_cancel₀ hpi hq'
    have hzC : (z : ℂ) = (N : ℂ) * (q : ℂ) := by
      rw [div_eq_iff hN_ne] at hzN
      rw [hzN, mul_comm]
    have hzZ : z = (N : ℤ) * q := by
      exact_mod_cast hzC
    exact hndvd ⟨q, hzZ⟩
  have hζN : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    rw [Complex.exp_eq_one_iff]
    refine ⟨z, ?_⟩
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    push_cast
    field_simp [hN_ne]
  rw [geom_sum_eq hζ_ne, hζN, sub_self, zero_div, Complex.zero_re]

lemma sum_sin_mul_sin_eq (N : ℕ) (hN : 8 ≤ N) (_hNeven : Even N)
    {x y : ℕ} (hx : x ∈ Finset.Ico 1 (N / 2)) (hy : y ∈ Finset.Ico 1 (N / 2)) :
    ∑ k ∈ Finset.range N,
      Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) *
      Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ)) =
    if x = y then (N : ℝ) / 2 else 0 := by
  have hNpos : 0 < N := by omega
  have hx1 : 1 ≤ x := (Finset.mem_Ico.mp hx).1
  have hx2 : x < N / 2 := (Finset.mem_Ico.mp hx).2
  have hy1 : 1 ≤ y := (Finset.mem_Ico.mp hy).1
  have hy2 : y < N / 2 := (Finset.mem_Ico.mp hy).2
  have hrewrite : ∀ k : ℕ,
      Real.sin (2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ)) *
      Real.sin (2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ)) =
      (Real.cos (2 * Real.pi * (k : ℝ) * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) / (N : ℝ)) -
       Real.cos (2 * Real.pi * (k : ℝ) * (((x : ℤ) + (y : ℤ) : ℤ) : ℝ) / (N : ℝ))) / 2 := by
    intro k
    have hsp : ∀ a b : ℝ, Real.sin a * Real.sin b = (Real.cos (a - b) - Real.cos (a + b)) / 2 := by
      intro a b; rw [Real.cos_sub, Real.cos_add]; ring
    rw [hsp]
    have h1 : 2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ) -
        2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ) =
        2 * Real.pi * (k : ℝ) * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
      push_cast; ring
    have h2 : 2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ) +
        2 * Real.pi * (k : ℝ) * (y : ℝ) / (N : ℝ) =
        2 * Real.pi * (k : ℝ) * (((x : ℤ) + (y : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
      push_cast; ring
    rw [h1, h2]
  simp_rw [hrewrite, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]
  have hndvd_add : ¬ ((N : ℤ) ∣ ((x : ℤ) + (y : ℤ))) := by
    rintro ⟨q, hq⟩
    have hpos : (0 : ℤ) < (x : ℤ) + (y : ℤ) := by omega
    have hlt : (x : ℤ) + (y : ℤ) < (N : ℤ) := by omega
    have hq1 : 1 ≤ q := by nlinarith
    nlinarith
  rw [sum_cos_two_pi_mul_div_eq_zero N hNpos ((x : ℤ) + (y : ℤ)) hndvd_add, zero_div, sub_zero]
  split_ifs with hxy
  · subst hxy
    simp [Finset.sum_const, Finset.card_range]
  · have hndvd_sub : ¬ ((N : ℤ) ∣ ((x : ℤ) - (y : ℤ))) := by
      rintro ⟨q, hq⟩
      have hne : (x : ℤ) - (y : ℤ) ≠ 0 := by omega
      have hlt : (x : ℤ) - (y : ℤ) < (N : ℤ) := by omega
      have hgt : -(N : ℤ) < (x : ℤ) - (y : ℤ) := by omega
      have hqne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq
        exact hne hq
      rcases lt_or_gt_of_ne hqne with hqneg | hqpos
      · have : q ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ q := by omega
        nlinarith
    rw [sum_cos_two_pi_mul_div_eq_zero N hNpos ((x : ℤ) - (y : ℤ)) hndvd_sub, zero_div]


theorem parse {N:ℕ} (hn:8≤N) (he:Even N) (f:ℕ→ℝ) :
    (∑ k∈range N,(∑ x∈Ico 1 (N/2), f x * Real.sin (2*Real.pi*(k:ℝ)*(x:ℝ)/(N:ℝ)))^2) =
      (N:ℝ)/2 * ∑ x∈Ico 1 (N/2),f x^2 := by
  let S (k x : ℕ) := Real.sin (2*Real.pi*(k:ℝ)*(x:ℝ)/(N:ℝ))
  have hp (k x y : ℕ) : f x*S k x*(f y*S k y) = f x*f y*(S k x*S k y) := by ring
  change (∑ k∈range N,(∑ x∈Ico 1 (N/2), f x * S k x)^2) = _
  simp only [sq, sum_mul, mul_sum, hp]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, sum_eq_single_of_mem x hx]
  · rw [← mul_sum]
    unfold S
    rw [sum_sin_mul_sin_eq N hn he hx hx,ite_eq_left rfl,mul_comm]
  · intro y hy hyx
    rw [← mul_sum]
    unfold S
    rw [sum_sin_mul_sin_eq N hn he hy hx,ite_eq_right hyx,mul_zero]

end OFR
end

noncomputable section
namespace OFR
open Finset

theorem frame {m r:ℕ} (a:Fin m→Fin r→ℝ) (K:Finset ℕ) (R:Fin m→ℕ→ℝ)
    {B:ℝ} (hb:0≤B) (hr:r < m)
    (hf:∀ c:Fin m→ℝ,(∀j,∑ i,c i*a i j=0)→B*(∑ i,c i^2)≤∑ k∈K,(∑ i,c i*R i k)^2) :
    B*((m:ℝ)-(r:ℝ)) ≤ ∑ i,∑ k∈K,(R i k)^2 := by
  let T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun x j => ∑ i,x i*a i j
      map_add' := by
        intro x y
        funext j
        simp [add_mul,sum_add_distrib]
      map_smul' := by
        intro z x
        funext j
        simp [mul_sum,mul_assoc] }
  let d := Module.finrank ℝ T.ker
  let E := stdOrthonormalBasis ℝ T.ker
  let U : Fin d → EuclideanSpace ℝ (Fin m) := T.ker.subtypeₗᵢ ∘ E
  have hu : Orthonormal ℝ U := E.orthonormal.comp_linearIsometry T.ker.subtypeₗᵢ
  have hd : (m:ℝ) - (r:ℝ) ≤ (d:ℝ) := by
    have hdim := T.finrank_range_add_finrank_ker
    have hl := T.range.finrank_le
    rw [finrank_euclideanSpace,Fintype.card_fin] at hdim
    rw [Module.finrank_pi,Fintype.card_fin] at hl
    rw [← Nat.cast_sub hr.le]
    exact Nat.cast_le.mpr (by unfold d; omega)
  have hstep (j:Fin d) : B ≤ ∑ k∈K,(∑ i,U j i*R i k)^2 := by
    have hk : T (U j) = 0 := LinearMap.mem_ker.mp (E j).property
    have he : (∑ i,(U j i)^2) = 1 := by
      have hsq := (EuclideanSpace.norm_sq_eq (U j)).symm
      simpa only [Real.norm_eq_abs,sq_abs,hu.1 j,one_pow] using hsq
    have lo := hf (U j).ofLp (fun l => congrFun hk l)
    rwa [he,mul_one] at lo
  have hbess (k:ℕ) : (∑ j:Fin d,(∑ i,U j i*R i k)^2) ≤ ∑ i,(R i k)^2 := by
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => R i k)
    have hh := hu.sum_inner_products_le (s:=univ) v
    simp only [EuclideanSpace.norm_sq_eq,PiLp.inner_apply,Real.norm_eq_abs,sq_abs,
      RCLike.inner_apply,conj_trivial] at hh
    simpa only [mul_comm,v,WithLp.ofLp_toLp] using hh
  calc
    B*((m:ℝ)-(r:ℝ)) ≤ B*d := mul_le_mul_of_nonneg_left hd hb
    _ = ∑ _j:Fin d,B := by simp [mul_comm]
    _ ≤ ∑ j:Fin d,∑ k∈K,(∑ i,U j i*R i k)^2 := sum_le_sum fun j _ => hstep j
    _ = ∑ k∈K,∑ j:Fin d,(∑ i,U j i*R i k)^2 := sum_comm
    _ ≤ ∑ k∈K,∑ i,(R i k)^2 := sum_le_sum fun k _ => hbess k
    _ = _ := sum_comm

end OFR
end

open OFR Finset in
theorem Conjectures.Goldbach.FerrNextDeficitOverlapFrame : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let M := fun x : ℕ => P x + P (N-x)
    let H := X.filter (fun x => x.Prime ∧ (N-x).Prime)
    let S := fun (u : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, u x * (P x - P (N-x)) * Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ))
    let D := fun (u v : ℕ → ℝ) => (∑ x ∈ X, u x * v x * M x) - 2 / (N:ℝ) * ∑ k ∈ K, S u k * S v k
    ∀ (m r : ℕ) (u : Fin m → ℕ → ℝ) (a : Fin m → Fin r → ℝ) (b : Fin r → ℕ → ℝ),
    let R := fun (i : Fin m) (k : ℕ) => S (u i) k - ∑ j, a i j * b j k
    ∀ L : ℝ, 0 ≤ L → r < m → H = ∅ →
    (∀ c : Fin m → ℝ, L * (∑ i, c i ^ 2) ≤ ∑ x ∈ X, (∑ i, c i * u i x)^2 * M x) →
    (N:ℝ) * L * ((m:ℝ)-(r:ℝ)) ≤ 2 * ∑ i, ∑ k ∈ K, R i k ^ 2) := by
  classical
  intro N hn he X K P M H S D m r u a b R L hl hr hem hbound
  have hd (x:ℕ) (hx:x∈X) : (P x-P (N-x))^2=M x := by
    have hnot:¬(x.Prime ∧ (N-x).Prime):=by
      intro h
      have hm:x∈H:=mem_filter.mpr ⟨hx,h⟩
      rw [hem] at hm
      exact notMem_empty x hm
    unfold M P
    split_ifs <;> norm_num
    exact (hnot ⟨by assumption,by assumption⟩).elim
  have hker (c:Fin m→ℝ) (h:∀j,∑ i,c i*a i j=0) :
      (N:ℝ)/2*L*(∑ i,c i^2) ≤ ∑ k∈K,(∑ i,c i*R i k)^2 := by
    let f:=fun x => (∑ i,c i*u i x)*(P x-P (N-x))
    have eq (k:ℕ) : (∑ i,c i*R i k) =
        ∑ x∈X,f x * Real.sin (2*Real.pi*(k:ℝ)*(x:ℝ)/(N:ℝ)) := by
      unfold R
      simp only [mul_sub,sum_sub_distrib]
      have hz : (∑ i,c i*∑ j,a i j*b j k)=0 := by
        simp only [mul_sum,←mul_assoc]
        rw [sum_comm]
        simp only [←sum_mul,h,zero_mul,sum_const_zero]
      rw [hz,sub_zero]
      unfold S f
      simp only [mul_sum,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring
    simp_rw [eq]
    change _ ≤ ∑ k∈range N,(∑ x∈Ico 1 (N/2), f x * Real.sin (2*Real.pi*(k:ℝ)*(x:ℝ)/(N:ℝ)))^2
    rw [OFR.parse hn he f,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hbound c).trans_eq ?_) (by positivity)
    refine sum_congr rfl fun x hx => ?_
    unfold f
    rw [mul_pow,hd x hx]
  have hh:=OFR.frame a K R (by positivity) hr hker
  linarith only [hh]
