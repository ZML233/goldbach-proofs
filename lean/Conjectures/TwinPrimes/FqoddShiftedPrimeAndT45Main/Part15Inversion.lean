import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part14Chamber
-- SPDX-License-Identifier: Apache-2.0

-- Inversion
namespace ShiftFactor.Vaughan
open Polynomial Finset Filter ExtractAux FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k b u : ℕ} {c : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

def dsum (α : K[X] → ℝ) (F : K[X]) := ∑ D ∈ divs F, α D

omit [Fintype K] in
lemma negate (hp : primeP P) (hm : M.Monic) (hd : ¬P ∣ M) :
    signs false (P*M) = -signs false M := by
  rw [signs_eq _ (hp.1.mul hm),signs_eq _ hm,value_mul hp.2.ne_zero hm.ne_zero
    (hp.2.coprime_iff_not_dvd.mpr hd),value_irreducible hp.2,neg_one_mul]

lemma vanish (hf : F.Monic) (hp : primeP P) (hd : P ∣ F) :
    dsum (signs false) F = 0 := by
  let S := (divs F).filter fun D => ¬P ∣ D
  let T := (divs F).filter (P ∣ ·)
  have hs : S.image (P*·) ⊆ T := by
    intro D hD
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hD
    obtain ⟨hi,he⟩ := mem_filter.mp hM
    obtain ⟨hm,hf'⟩ := (mem_divs hf.ne_zero).mp hi
    exact mem_filter.mpr ⟨(mem_divs hf.ne_zero).mpr ⟨hp.1.mul hm,
      (hp.2.coprime_iff_not_dvd.mpr he).mul_dvd hd hf'⟩,dvd_mul_right ..⟩
  have he : (∑ D ∈ S.image (P*·), signs false D) = ∑ D ∈ T, signs false D := by
    refine sum_subset hs ?_
    intro D hT hn
    obtain ⟨hi,M,rfl⟩ := mem_filter.mp hT
    obtain ⟨hm,he⟩ := (mem_divs hf.ne_zero).mp hi
    have hn' : P ∣ M := by
      by_contra h
      exact hn (mem_image.mpr ⟨M,mem_filter.mpr ⟨(mem_divs hf.ne_zero).mpr
        ⟨hp.1.of_mul_monic_left hm,(dvd_mul_left ..).trans he⟩,h⟩,rfl⟩)
    have hns : ¬Squarefree (P*M) := fun h => hp.2.not_isUnit
      ((squarefree_mul_iff.mp h).1.isCoprime.isUnit_of_dvd hn')
    simp [signs,hns]
  rw [sum_image (mul_right_injective₀ hp.2.ne_zero).injOn] at he
  have hm : (∑ D ∈ S, signs false (P*D)) = -∑ D ∈ S, signs false D := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun D hD => negate hp
      ((mem_divs hf.ne_zero).mp (mem_filter.mp hD).1).1 (mem_filter.mp hD).2
  rw [hm] at he
  rw [dsum,←sum_filter_add_sum_filter_not _ (P ∣ ·)]
  exact he.symm ▸ neg_add_cancel _

lemma cancel (hf : F.Monic) (hn : F ≠ 1) : dsum (signs false) F = 0 := by
  have hu : ¬IsUnit F := fun h => hn (eq_of_monic_of_associated hf monic_one
    (associated_one_iff_isUnit.mpr h))
  obtain ⟨P,hp,hd⟩ := prime_factor hf.ne_zero hu
  exact vanish hf hp hd

end
end ShiftFactor.Vaughan

-- Interchange
namespace ShiftFactor.Vaughan
open Polynomial Finset Filter ExtractAux FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k b u : ℕ} {c : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

lemma divisor_fubini (hn : j ≤ n) (g : K[X] → K[X] → ℝ) :
    (∑ M ∈ monics K j, ∑ D ∈ divs M, g M D) =
      ∑ D ∈ upto K n, if D.natDegree ≤ j then
        ∑ F ∈ monics K (j-D.natDegree), g (D*F) D else 0 := by
  trans ∑ M ∈ monics K j, ∑ D ∈ upto K n, if D ∣ M then g M D else 0
  · refine sum_congr rfl fun M hm => ?_
    rw [←sum_filter]
    obtain ⟨h0,hd⟩ := mem_monics.mp hm
    refine sum_congr ?_ fun _ _ => rfl
    ext D
    rw [mem_divs h0.ne_zero,mem_filter,mem_upto]
    exact ⟨fun h => ⟨⟨h.1,(natDegree_le_of_dvd h.2 h0.ne_zero).trans (hd.le.trans hn)⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [sum_comm]
  refine sum_congr rfl fun D hd => ?_
  rw [←sum_filter]
  split
  · exact sum_multiple (mem_upto.mp hd).1 (by assumption) (fun M => g M D)
  rw [empty_multiples K (by omega),sum_empty]

lemma divisor_shell (n : ℕ) (g : K[X] → K[X] → ℝ) :
    (∑ M ∈ monics K n, ∑ D ∈ divs M, g M D) =
      ∑ a ∈ range (n+1), ∑ D ∈ monics K a, ∑ F ∈ monics K (n-a), g (D*F) D := by
  rw [divisor_fubini (le_refl n),upto,sum_biUnion]
  · refine sum_congr rfl fun a ha => sum_congr rfl fun D hD => ?_
    rw [(mem_monics.mp hD).2,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp ha))]
  intro a _ b _ hab
  exact disjoint_left.mpr fun _ h k => hab ((mem_monics.mp h).2.symm.trans (mem_monics.mp k).2)

lemma aggregate (hn : j ≤ n) (α φ : K[X] → ℝ) :
    (∑ M ∈ monics K j, dsum α M*φ M) =
      ∑ D ∈ upto K n, if D.natDegree ≤ j then
        α D*(∑ F ∈ monics K (j-D.natDegree), φ (D*F)) else 0 := by
  simp_rw [dsum,sum_mul,mul_sum]
  exact divisor_fubini hn (fun M D => α D * φ M)

end
end ShiftFactor.Vaughan

-- LogDiv
namespace ShiftFactor.Vaughan
open Polynomial Finset Filter ExtractAux FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k b u : ℕ} {c : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

lemma mu_one (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    dsum (signs false) (1:K[X]) = 1 := by
  have he : divs (1:K[X]) = {1} := by
    ext D
    rw [mem_divs one_ne_zero,mem_singleton]
    exact ⟨fun h => h.1.eq_one_of_isUnit (isUnit_of_dvd_one h.2),by rintro rfl;exact ⟨monic_one,dvd_rfl⟩⟩
  rw [dsum,he,sum_singleton]
  simp [signs]

lemma lambda_one (K : Type) [Field K] [Fintype K] [DecidableEq K] : Λ (1:K[X]) = 0 := by
  apply lambda_eq_zero_of_not_prime_pow
  rintro ⟨P,_,hi,a,ha,he⟩
  have hd : P ∣ (1:K[X]) := he.symm ▸ (dvd_pow_self P (by omega : a ≠ 0))
  exact hi.not_isUnit (isUnit_of_dvd_one hd)

lemma log_sum (hf : F.Monic) : dsum Λ F = (F.natDegree:ℝ) := by
  let W := fun k => sel (mon (F:=K) k) (fun D => D ∣ F)
  have he : ∀ i j, i ≠ j → Disjoint (W i) (W j) := by
    intro i j hn
    rw [disjoint_left]
    exact fun _ hi hj => hn ((mem_mon_iff.mp (mem_sel.mp hi).1).2.symm.trans
      (mem_mon_iff.mp (mem_sel.mp hj).1).2)
  have hh := sum_lambda_monic_divisors hf
  change (∑ k ∈ Icc 1 F.natDegree, ∑ D ∈ W k, Λ D) = _ at hh
  rw [←sum_biUnion (fun i _ j _ => he i j)] at hh
  rw [←hh,dsum]
  symm
  refine sum_subset ?_ ?_
  · intro D hD
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hD
    obtain ⟨hm,hd⟩ := mem_sel.mp hk
    exact (mem_divs hf.ne_zero).mpr ⟨(mem_mon_iff.mp hm).1,hd⟩
  intro D hd hn
  obtain ⟨hm,he⟩ := (mem_divs hf.ne_zero).mp hd
  by_cases hD : D.natDegree=0
  · rw [hm.natDegree_eq_zero.mp hD,lambda_one]
  exact (hn (mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hD,
    natDegree_le_of_dvd he hf.ne_zero⟩,mem_sel.mpr ⟨mem_mon_iff.mpr ⟨hm,rfl⟩,he⟩⟩)).elim

def rho (n : ℕ) (F : K[X]) := Λ F/(n:ℝ)

lemma log_weight (hf : F.Monic) (n : ℕ) :
    dsum (rho n) F = (F.natDegree:ℝ)/n := by
  unfold dsum rho
  rw [←sum_div]
  exact congrArg (fun x => x/(n:ℝ)) (log_sum hf)

end
end ShiftFactor.Vaughan

-- Triple
namespace ShiftFactor.Vaughan
open Polynomial Finset Filter ExtractAux FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k b u : ℕ} {c : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

def triple (n : ℕ) (α β φ : K[X] → ℝ) :=
  ∑ D ∈ upto K n, α D * ∑ F ∈ monics K (n-D.natDegree), dsum β F * φ (D*F)

lemma triple_shell (n : ℕ) (α β φ : K[X] → ℝ) :
    triple n α β φ = ∑ a ∈ range (n+1), ∑ D ∈ monics K a, α D *
      ∑ F ∈ monics K (n-a), dsum β F * φ (D*F) := by
  rw [triple,upto,sum_biUnion]
  · refine sum_congr rfl fun a _ => sum_congr rfl fun D hD => ?_
    rw [(mem_monics.mp hD).2]
  intro a _ b _ hab
  exact disjoint_left.mpr fun _ h k => hab ((mem_monics.mp h).2.symm.trans (mem_monics.mp k).2)

lemma open_triple (n : ℕ) (α β φ : K[X] → ℝ) :
    triple n α β φ =
      ∑ D ∈ upto K n, ∑ P ∈ upto K n, if D.natDegree+P.natDegree ≤ n then
        α D * β P * ∑ M ∈ monics K (n-(D.natDegree+P.natDegree)), φ (D*P*M)
        else 0 := by
  refine sum_congr rfl fun D hD => ?_
  have hd := (mem_upto.mp hD).2
  rw [aggregate (Nat.sub_le n D.natDegree) β (fun F => φ (D*F)),mul_sum]
  refine sum_congr rfl fun P _ => ?_
  simp only [show P.natDegree ≤ n-D.natDegree ↔ D.natDegree+P.natDegree ≤ n
    from by omega,mul_ite,mul_zero,Nat.sub_sub,mul_assoc]

lemma commute (n : ℕ) (α β φ : K[X] → ℝ) :
    triple n α β φ = triple n β α φ := by
  rw [open_triple,open_triple,sum_comm]
  exact sum_congr rfl fun P _ => sum_congr rfl fun D _ => by
    rw [add_comm D.natDegree,mul_comm D P,mul_comm (α D)]

lemma single (n : ℕ) (α φ : K[X] → ℝ) :
    triple n α (signs false) φ = ∑ D ∈ monics K n, α D * φ D := by
  have hs : monics K n ⊆ upto K n := fun _ hd =>
    mem_upto.mpr ⟨(mem_monics.mp hd).1,(mem_monics.mp hd).2.le⟩
  rw [triple,←sum_subset hs (f:=fun D => α D *
    ∑ F ∈ monics K (n-D.natDegree), dsum (signs false) F * φ (D*F))]
  · refine sum_congr rfl fun D hD => ?_
    rw [(mem_monics.mp hD).2,Nat.sub_self,sum_eq_single_of_mem 1
      (mem_monics.mpr ⟨monic_one,natDegree_one⟩),mu_one,one_mul,mul_one]
    exact fun F hf hn => by rw [cancel (mem_monics.mp hf).1 hn,zero_mul]
  intro D hd hn
  have he : D.natDegree < n := lt_of_le_of_ne (mem_upto.mp hd).2
    (fun h => hn (mem_monics.mpr ⟨(mem_upto.mp hd).1,h⟩))
  rw [sum_eq_zero,mul_zero]
  intro F hF
  obtain ⟨hm,hd⟩ := mem_monics.mp hF
  rw [cancel hm (fun h => by have := hm.natDegree_eq_zero.mpr h;omega),zero_mul]

end
end ShiftFactor.Vaughan

-- Vaughan
namespace ShiftFactor.Vaughan
open Polynomial Finset Filter ExtractAux FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k b u : ℕ} {c : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

def below (u : ℕ) (α : K[X] → ℝ) (F : K[X]) := if F.natDegree ≤ u then α F else 0
def above (u : ℕ) (α : K[X] → ℝ) (F : K[X]) := if u < F.natDegree then α F else 0

lemma parts (n u : ℕ) (α β φ : K[X] → ℝ) :
    triple n α β φ = triple n (below u α) β φ + triple n (above u α) β φ := by
  unfold triple
  rw [←sum_add_distrib]
  refine sum_congr rfl fun D _ => ?_
  by_cases h : D.natDegree ≤ u
  · simp only [above,below,ite_eq_left h,ite_eq_right (not_lt.mpr h),zero_mul,add_zero]
  simp only [above,below,ite_eq_right h,ite_eq_left (lt_of_not_ge h),zero_mul,zero_add]

lemma parts_right (n u : ℕ) (α β φ : K[X] → ℝ) :
    triple n α β φ = triple n α (below u β) φ + triple n α (above u β) φ := by
  rw [commute,parts n u β,commute n (below u β),commute n (above u β)]

theorem decomposition (hu : u < n) (β φ : K[X] → ℝ) :
    (∑ D ∈ monics K n, β D * φ D) =
      triple n (below u (signs false)) β φ -
      triple n (below u (signs false)) (below u β) φ +
      triple n (above u (signs false)) (above u β) φ := by
  have he : triple n (signs false) (below u β) φ = 0 := by
    rw [commute,single]
    exact sum_eq_zero fun D hD => by
      rw [below,(mem_monics.mp hD).2,ite_eq_right (not_le.mpr hu),zero_mul]
  rw [parts n u] at he
  rw [←single,commute,parts n u,parts_right n u (above u (signs false))]
  linarith only [he]

omit [Fintype K] [DecidableEq K] in
lemma below_le (ha : ∀ F, |α F| ≤ 1) (u : ℕ) (F : K[X]) : |below u α F| ≤ 1 := by
  unfold below
  split
  · exact ha _
  norm_num

omit [Fintype K] [DecidableEq K] in
lemma above_le (ha : ∀ F, |α F| ≤ 1) (u : ℕ) (F : K[X]) : |above u α F| ≤ 1 := by
  unfold above
  split
  · exact ha _
  norm_num

end
end ShiftFactor.Vaughan

-- Diagonal
namespace ShiftFactor
open Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {p : Plan} {q a n j : ℕ} {r : Regime p q} {X Y Z : ℝ}

def volume (q n : ℕ) : ℝ := (q:ℝ)^n/((n:ℝ)*Real.sqrt n)

lemma vol_pos (hq : 0 < q) (hn : 0<n) : 0 < volume q n := by unfold volume;positivity

def Regime.central (r : Regime p q) (n : ℕ) :=
  Icc (n/2-r.reach n) (n/2+r.reach n)

def Regime.charge (r : Regime p q) (n a : ℕ) :=
  (q:ℝ)^n/((n:ℝ)+1)^5 +
    if a ∈ r.central n then 4*(q:ℝ)^n/((r.zone n:ℝ)+1)^2 else 0

lemma Regime.charge_nonneg (r : Regime p q) (n a : ℕ) : 0 ≤ r.charge n a := by
  unfold charge
  split <;> positivity

lemma Regime.central_bounds (r : Regime p q) {n : ℕ} (hr : r.reach n^2 ≤ n) (hn : 1 ≤ n) :
    ((r.central n).card:ℝ) ≤ 3*Real.sqrt n := by
  have he : (r.reach n:ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hr)
  have ho : (1:ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by rw [one_pow];exact_mod_cast hn)
  have hl : (r.central n).card ≤ 2*r.reach n+1 := by
    rw [central,Nat.card_Icc];omega
  exact le_trans (by exact_mod_cast hl : _ ≤ 2*(r.reach n:ℝ)+1) (by linarith)

lemma vol_large (q : ℕ) (hn : 0<n) : (q:ℝ)^n/((n:ℝ)+1)^2 ≤ volume q n := by
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  nlinarith

lemma vol_price (t : WideStage r n) :
    3*Real.sqrt n*(4*(q:ℝ)^n/((r.zone n:ℝ)+1)^2) ≤
      12*(r.order n:ℝ)^12 * volume q n := by
  have hn := t.pos
  have he : (n:ℝ)^2 ≤ ((r.zone n:ℝ)+1)^2*(r.order n:ℝ)^12 := by
    have hl := pow_le_pow_left₀ (by positivity) t.zone_power 2
    rwa [mul_pow,←pow_mul] at hl
  unfold volume
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = 12*(q:ℝ)^n*(n:ℝ)*(Real.sqrt n)^2 := by ring
    _ = 12*(q:ℝ)^n*(n:ℝ)^2 := by rw [Real.sq_sqrt (by positivity)];ring
    _ ≤ 12*(q:ℝ)^n*(((r.zone n:ℝ)+1)^2*(r.order n:ℝ)^12) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end
end ShiftFactor

-- TotalCharge
namespace ShiftFactor
open Finset Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {p : Plan} {q a n j : ℕ} {r : Regime p q} {X Y Z : ℝ}

lemma WideStage.charges (t : WideStage r n) (hr : r.reach n^2 ≤ n) :
    (∑ a ∈ range (n+1), r.charge n a) ≤ (1+12*(r.order n:ℝ)^12)*volume q n := by
  simp only [Regime.charge,sum_add_distrib]
  rw [add_mul,one_mul]
  refine add_le_add ?_ ?_
  · rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ,←mul_div_assoc,pow_succ' _ 4,
      mul_div_mul_left _ _ (by positivity)]
    exact (scaled_drop (by simp) (by positivity) (by decide : (2:ℕ)≤4)).trans
      (vol_large q t.pos)
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (vol_price t)
  exact (Nat.cast_le.mpr (card_le_card fun _ hx => (mem_filter.mp hx).2)).trans
    (r.central_bounds hr t.pos)

lemma range_cost (q n b : ℕ) (hb : b ≤ 3) (hn : 1 ≤ n) :
    ((n:ℝ)+1)^b*((q:ℝ)^n/((n:ℝ)+1)^5) ≤ volume q n := by
  exact (scaled_mul (by simp) (by positivity) (le_refl _) (by omega : b+2 ≤ 5)).trans
    (vol_large q hn)

end
end ShiftFactor

-- ShortSum
namespace ShiftFactor.Vaughan
open Polynomial Finset Filter ExtractAux FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k b u : ℕ} {c : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

lemma complete {C : ℝ} (n : ℕ) (α : K[X] → ℝ)
    (h : ∀ D ∈ upto K n, (Fintype.card K:ℝ)^D.natDegree*|α D| ≤ C) :
    |∑ D ∈ upto K n, α D| ≤ ((n:ℝ)+1)*C := by
  rw [upto,sum_biUnion]
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ range (n+1), C := by
        refine sum_le_sum fun j hj => ?_
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _D ∈ monics K j, C/(Fintype.card K:ℝ)^j := by
            refine sum_le_sum fun D hD => ?_
            obtain ⟨hm,hd⟩ := mem_monics.mp hD
            rw [le_div_iff₀ (by positivity),mul_comm,←hd]
            exact h D (mem_upto.mpr ⟨hm,hd.le.trans (Nat.le_of_lt_succ (mem_range.mp hj))⟩)
          _ = _ := by
            rw [sum_const,nsmul_eq_mul,monics_card,Nat.cast_pow,mul_div_cancel₀ _ (by positivity)]
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ]
  intro a _ b _ hab
  exact disjoint_left.mpr fun _ h k => hab ((mem_monics.mp h).2.symm.trans (mem_monics.mp k).2)

lemma double {C : ℝ} (n : ℕ) (f : K[X] → K[X] → ℝ)
    (h : ∀ D ∈ upto K n, ∀ P ∈ upto K n,
      (Fintype.card K:ℝ)^(D.natDegree+P.natDegree)*|f D P| ≤ C) :
    |∑ D ∈ upto K n, ∑ P ∈ upto K n, f D P| ≤ ((n:ℝ)+1)^2*C := by
  rw [sq,mul_assoc]
  refine complete n _ fun D hd => ?_
  rw [←abs_of_nonneg (by positivity : 0 ≤ (Fintype.card K:ℝ)^D.natDegree),←abs_mul,mul_sum]
  refine complete n _ fun P hp => ?_
  rw [abs_mul,abs_of_nonneg (by positivity),←mul_assoc,mul_comm ((Fintype.card K:ℝ)^P.natDegree),
    ←pow_add]
  exact h D hd P hp

def weighted (r : Regime p (Fintype.card K)) (n : ℕ) (s : K) (h : K[X]) (lam : Bool) :=
  sift (obstacle (shift s h) (r.zone n)) (r.hitSign n lam s h)

lemma row_price (t : Chamber r c n) (h0 : shape 0 n 0 s h) (hm : A.Monic)
    (ha : 4*A.natDegree ≤ n) (lam : Bool) :
    (Fintype.card K:ℝ)^A.natDegree *
      |∑ F ∈ monics K (n-A.natDegree), weighted r n s h lam (A*F)| ≤
      (Fintype.card K:ℝ)^n/((n:ℝ)+1)^5 := by
  have he : A.natDegree + (n-A.natDegree) = n := by omega
  let U := obstacle (shift s h) (r.zone n)
  by_cases hh : Rough U A
  · have hp := t.type_one h0 hm he (by omega) lam
    simp only [weighted,sift,rough_mul (obstacle_set _ _),show Rough (obstacle (shift s h)
      (r.zone n)) A from hh,true_and]
    rw [←sum_filter]
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
    rw [←mul_div_assoc,←pow_add,he]
  have hx : ∀ F, weighted r n s h lam (A*F)=0 :=
    fun F => ite_eq_right (fun hr => hh ((rough_mul (obstacle_set _ _)).mp hr).1)
  rw [sum_eq_zero (fun F _ => hx F),abs_zero,mul_zero]
  positivity

end
end ShiftFactor.Vaughan

-- LogBounds
namespace ShiftFactor.Vaughan
open Polynomial Finset Filter ExtractAux FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k b u : ℕ} {c : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

lemma rho_nonneg (n : ℕ) (F : K[X]) : 0 ≤ rho n F := div_nonneg (lambda_nonneg _) (by positivity)

lemma rho_bounded (hm : F.Monic) (hd : F.natDegree ≤ n) (hn : 1 ≤ n) : |rho n F| ≤ 1 := by
  rw [abs_of_nonneg (rho_nonneg ..)]
  have he : rho n F ≤ dsum (rho n) F :=
    single_le_sum (fun D _ => rho_nonneg n D) ((mem_divs hm.ne_zero).mpr ⟨hm,dvd_rfl⟩)
  rw [log_weight hm] at he
  exact he.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hd))

def longLog (n u : ℕ) (F : K[X]) :=
  if F.Monic ∧ F.natDegree ≤ n then dsum (above u (rho n)) F else 0

lemma longLog_eq (u : ℕ) (hm : F.Monic) (hd : F.natDegree ≤ n) :
    longLog n u F = dsum (above u (rho n)) F := ite_eq_left ⟨hm,hd⟩

lemma longLog_small (hn : 1 ≤ n) (u : ℕ) (F : K[X]) : |longLog n u F| ≤ 1 := by
  unfold longLog
  split
  · rename_i h
    have he : ∀ D : K[X], 0 ≤ above u (rho n) D ∧ above u (rho n) D ≤ rho n D := by
      intro D
      unfold above
      split
      · exact ⟨rho_nonneg ..,le_rfl⟩
      exact ⟨le_rfl,rho_nonneg ..⟩
    rw [abs_of_nonneg (show 0 ≤ dsum (above u (rho n)) F from sum_nonneg fun D _ => (he D).1)]
    refine le_trans (show dsum (above u (rho n)) F ≤ dsum (rho n) F from
      sum_le_sum fun D _ => (he D).2) ?_
    rw [log_weight h.1]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast h.2)
  norm_num

lemma longLog_zero (hd : F.natDegree ≤ u) (n : ℕ) : longLog n u F = 0 := by
  unfold longLog
  split
  · rename_i h
    refine sum_eq_zero fun D hD => ite_eq_right (not_lt.mpr ?_)
    exact (natDegree_le_of_dvd ((mem_divs h.1.ne_zero).mp hD).2 h.1.ne_zero).trans hd
  rfl

end
end ShiftFactor.Vaughan

-- FirstType
namespace ShiftFactor.Vaughan
open Polynomial Finset Filter ExtractAux FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  {p : Plan} {r : Regime p (Fintype.card K)} {n j a k b u : ℕ} {c : ℝ} {s : K}
  {H h D P A B F M : K[X]} {U : Finset (K[X])} {α β φ : K[X] → ℝ} {lam : Bool}

lemma short_log (t : Chamber r c n) (h0 : shape 0 n 0 s h)
    (hu : 4*u ≤ n) (lam : Bool) :
    |triple n (below u (signs false)) (rho n) (weighted r n s h lam)| ≤
      volume (Fintype.card K) n := by
  have hC := range_cost (Fintype.card K) n 1 (by decide) t.pos
  rw [pow_one] at hC
  have hn := t.pos
  refine le_trans (complete n _ ?_) hC
  intro D hD
  obtain ⟨hm,hd⟩ := mem_upto.mp hD
  rw [below]
  split
  · rename_i hu'
    have he : (∑ F ∈ monics K (n-D.natDegree),
        dsum (rho n) F * weighted r n s h lam (D*F)) =
        (↑(n-D.natDegree)/(n:ℝ)) *
        ∑ F ∈ monics K (n-D.natDegree), weighted r n s h lam (D*F) := by
      rw [mul_sum]
      exact sum_congr rfl fun F hF => by
        rw [log_weight (mem_monics.mp hF).1,(mem_monics.mp hF).2]
    have hl : (↑(n-D.natDegree)/(n:ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.sub_le n D.natDegree)
    rw [he,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (↑(n-D.natDegree)/(n:ℝ)))]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (row_price t h0 hm (by omega) lam)
    exact (mul_le_of_le_one_left (by positivity) (sign_small ..)).trans
      (mul_le_of_le_one_left (abs_nonneg _) hl)
  rw [zero_mul,abs_zero,mul_zero]
  positivity

lemma short_two (t : Chamber r c n) (h0 : shape 0 n 0 s h)
    (hu : 8*u ≤ n) (lam : Bool) :
    |triple n (below u (signs false)) (below u (rho n)) (weighted r n s h lam)| ≤
      volume (Fintype.card K) n := by
  rw [open_triple]
  refine le_trans (double n _ ?_) (range_cost _ n 2 (by decide) t.pos)
  intro D hd P hp
  obtain ⟨hm,hD⟩ := mem_upto.mp hd
  obtain ⟨hm',hP⟩ := mem_upto.mp hp
  by_cases hb : D.natDegree ≤ u ∧ P.natDegree ≤ u
  · rw [ite_eq_left (by omega : D.natDegree+P.natDegree ≤ n),below,below,
      ite_eq_left hb.1,ite_eq_left hb.2,abs_mul,abs_mul]
    have he := row_price t h0 (hm.mul hm') (by rw [natDegree_mul hm.ne_zero hm'.ne_zero];omega) lam
    rw [natDegree_mul hm.ne_zero hm'.ne_zero] at he
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) (sign_small ..)).trans (rho_bounded hm' hP t.pos))) (by positivity)).trans he
  have he : below u (signs false) D * below u (rho n) P = 0 := by
    unfold below
    split_ifs <;> simp_all only [and_self,not_true_eq_false,mul_zero,zero_mul]
  rw [he,zero_mul,ite_self,abs_zero,mul_zero]
  positivity

end
end ShiftFactor.Vaughan

-- PairCharge
namespace ShiftFactor
open Polynomial Finset Filter ExtractAux
open scoped Classical ComplexConjugate
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : Plan}
  {r : Regime p (Fintype.card K)} {c : ℝ} {n a j z : ℕ} {s : K} {h H A B D F : K[X]}
  {α β : K[X] → ℝ} {lam : Bool}

namespace Chamber
variable (t : Chamber r c n)
include t

lemma min_size (ha : n ≤ 100*a) : c*n ≤ (a:ℝ) := by
  have h : (n:ℝ) ≤ 100*a := by exact_mod_cast ha
  linarith only [mul_le_mul_of_nonneg_right t.small (Nat.cast_nonneg (α:=ℝ) n),h]

lemma near_pair (h0 : shape 0 n 0 s h) (hn : a+j=n) (ha : n ≤ 100*a) (hj : n ≤ 100*j)
    (hs : Screened r n (shift s h) α) (hs' : Screened r n (shift s h) β)
    (hu : ∀ M, |α M| ≤ 1) (hv : ∀ F, |β F| ≤ 1) (lam : Bool) :
    |pair a j α β (r.hitSign n lam s h)| ≤ 4*(Fintype.card K:ℝ)^n/((r.zone n:ℝ)+1)^2 := by
  have hh := h0.shift_degree.1
  refine (simple_pair (hit_le r n lam s h) a j α β).trans ?_
  refine (mul_le_mul (t.screen_count ha hh hs hu) (t.screen_count hj hh hs' hv)
    (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq ?_
  rw [←hn]
  rw [pow_add,div_mul_div_comm,←sq]
  congr 1
  ring

lemma charge_pair (h0 : shape 0 n 0 s h) (hn : a+j=n) (ha : n ≤ 100*a) (hj : n ≤ 100*j)
    (hs : Screened r n (shift s h) α) (hs' : Screened r n (shift s h) β)
    (hu : ∀ M, |α M| ≤ 1) (hv : ∀ F, |β F| ≤ 1) (hf : Flat r n a α) (lam : Bool) :
    |pair a j α β (r.hitSign n lam s h)| ≤ r.charge n a := by
  unfold Regime.charge
  split
  · exact (t.near_pair h0 hn ha hj hs hs' hu hv lam).trans (le_add_of_nonneg_left (by positivity))
  rename_i he
  rw [add_zero]
  rw [Regime.central,mem_Icc] at he
  have h1 := t.clear h0.shift_degree.1 h0.shift_degree.2 hs
  have h2 := t.clear h0.shift_degree.1 h0.shift_degree.2 hs'
  by_cases hg : r.reach n+a ≤ j
  · exact t.control a j _ _ _ _ ⟨h0,t.min_size ha,t.min_size hj,hn,hg,hu,hv,h1,h2,.inl hf⟩ lam
  rw [swap_pair]
  exact t.control j a _ _ _ _ ⟨h0,t.min_size hj,t.min_size ha,by omega,by omega,
    hv,hu,h2,h1,.inr hf⟩ lam

end Chamber

end
end ShiftFactor
