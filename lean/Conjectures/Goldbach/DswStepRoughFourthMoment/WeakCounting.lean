import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakElementary

section
-- WeakRamanujanBound
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section

namespace DSWWeak
def primeConstant (m : ℕ) : ℝ := ∑' i : ℕ, ((i:ℝ)+1)^m / 2^i

lemma summable_shifted (m : ℕ) : Summable (fun i : ℕ => ((i:ℝ)+1)^m / 2^i) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) m (r:=(2:ℝ)⁻¹) (by norm_num)
  have hs := ((summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)^m * ((2:ℝ)⁻¹)^n) 1).mpr h).mul_left (2:ℝ)
  refine hs.congr (fun i => ?_)
  simp only [Nat.cast_add,Nat.cast_one,pow_succ,inv_pow,div_eq_mul_inv]
  ring

lemma mass_bound (m r : ℕ) (q : ℝ) (hq : 2≤q) (B : ℕ→ℕ)
    (h : ∀ i≤r, B i ≤ (i+1)^m) :
    (∑ i ∈ range (r+1), (B i:ℝ) / q^i) ≤ primeConstant m := by
  calc
    _ ≤ ∑ i ∈ range (r+1), ((i:ℝ)+1)^m/2^i := by
      apply sum_le_sum
      intro i hi
      have hi' : i≤r := by simpa using mem_range.mp hi
      apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ (by norm_num) hq i)
      exact_mod_cast h i hi'
    _ ≤ _ := (summable_shifted m).sum_le_tsum _ (by intros;positivity)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



theorem ramanujan_bound (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x ≠ 1) (D X : Polynomial K)
    (hD : D≠0) (hX : X≠0) (r k m : ℕ) (hk : 0<k)
    (hm : (normalizedFactors D).toFinset.card ≤ m) :
    let q : ℝ := Fintype.card K
    let tau : ℕ := (X.natDegree+1)^((Fintype.card K)^k) * 2^(X.natDegree/k)
    ‖∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
       ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*X)‖ ≤
      q^r * (2*tau) * primeConstant m := by
  let q : ℝ := Fintype.card K
  let U (i : ℕ) := (Mi.M K i).filter (fun c => IsCoprime c D)
  let d (i : ℕ) := ((U i).filter (fun c => c ∣ X)).card
  let B (i : ℕ) := ((Mi.M K i).filter (fun F => ∀ P : Polynomial K, Irreducible P → P ∣ F → P ∣ D)).card
  let T : ℕ := (X.natDegree+1)^((Fintype.card K)^k) * 2^(X.natDegree/k)
  have hd (i : ℕ) : d i ≤ T := by
    refine (card_le_card (show (U i).filter (fun c => c ∣ X) ⊆ (Mi.M K i).filter (fun c => c ∣ X) from ?_)).trans (monic_divisor_count X hX i k hk)
    exact fun c hc => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hc).1).1,(mem_filter.mp hc).2⟩
  have hB (i : ℕ) : B i ≤ (i+1)^m := (smooth_count D hD i).trans (Nat.pow_le_pow_right (by omega) hm)
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq : (2:ℝ) ≤ q := by dsimp [q]; exact_mod_cast hq2
  have eq := restricted_ramanujan ψ ha hn hne D X r
  change ‖_‖ ≤ q^r*(2*(T:ℝ))*primeConstant m
  rw [eq]
  change ‖∑ i ∈ range (r+1), (q:ℂ)^(r-i) * (B i:ℂ) *
    ((d (r-i):ℂ) - if i=r then 0 else (d (r-i-1):ℂ))‖ ≤ _
  refine (abs_inversion q T (by linarith) B d (fun i _ => by exact_mod_cast hd i)).trans ?_
  exact mul_le_mul_of_nonneg_left (mass_bound m r q hq B (fun i _ => hB i)) (by positivity)
end DSWWeak
end
end
section
-- WeakTruePhase
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

lemma char_zero (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖=1) :
    ψ 0=1 := by
  have hne : ψ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn];norm_num)
  exact mul_left_cancel₀ hne (by rw [mul_one,←ha,add_zero])




theorem common_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖=1)
    (A z : ι → Polynomial K) (hA : ∀ i, (A i).Monic) (θ : Polynomial K) :
    (∏ i, Mi.E ψ (A i) (θ*z i)) =
    Mi.E ψ (∏ i, A i) (θ*(∑ i, z i *∏ k ∈ univ.erase i, A k)) := by
  classical
  let D := ∏ i, A i
  have e0 : Mi.E ψ D 0 = 1 := by simp [Mi.E,char_zero ψ ha hn]
  have addall (s : Finset ι) (x : ι → Polynomial K) :
      Mi.E ψ D (∑ i ∈ s, x i) = ∏ i ∈ s, Mi.E ψ D (x i) := by
    induction s using Finset.induction_on with
    | empty => simpa using e0
    | insert i s h ih => simp only [sum_insert h,prod_insert h,Mi.eadd ψ ha,ih]
  rw [mul_sum,addall]
  apply prod_congr rfl
  intro i _
  let B := ∏ k ∈ univ.erase i, A k
  have hb : B.Monic := monic_prod_of_monic _ _ (fun j _ => hA j)
  have eq : B*A i = D := Finset.prod_erase_mul _ _ (mem_univ i)
  have h := Mi.liftE ψ B (A i) (θ*z i) hb (hA i)
  rw [eq] at h
  simpa only [mul_left_comm,mul_assoc,mul_comm] using h.symm




theorem numerator_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A z t : ι → Polynomial K) (c : Polynomial K) (hz : ∀ i, c ∣ A i*z i-1) :
    c ∣ (∏ i, A i)*(∑ i, t i*z i) - ∑ i, t i * ∏ k ∈ univ.erase i, A k := by
  classical
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  let B := ∏ k ∈ univ.erase i, A k
  have h : B*A i=∏ k, A k := Finset.prod_erase_mul _ _ (mem_univ i)
  rw [←h]
  change c ∣ B*A i*(t i*z i)-t i*B
  rw [show B*A i*(t i*z i)-t i*B=(t i*B)*(A i*z i-1) by ring]
  exact dvd_mul_of_dvd_right (hz i) _

end DSWWeak
end
end
section
-- WeakRoughDegree
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem length_bound (ds : Multiset ℕ) (κ : ℝ) (n M : ℕ)
    (hn : 0<n) (hκ : 0<κ) (hM : 1≤κ*(M:ℝ))
    (hd : ∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) (hs : ds.sum ≤ n) : ds.card ≤ M := by
  let z := ds.map (fun d : ℕ => (d:ℝ))
  have hem : ∀ d∈z, κ*(n:ℝ)≤d := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ht
    exact (hd i hi).le
  have h := Multiset.card_nsmul_le_sum hem
  have zeq : z.sum = (ds.sum:ℝ) := by
    dsimp [z]
    induction ds using Multiset.induction_on with
    | empty => simp
    | cons i d ih => simp [ih]
  have hbase : (ds.card:ℝ)*(κ*(n:ℝ)) ≤ n := by
    simpa [z,zeq] using (show (z.card:ℝ)*(κ*(n:ℝ)) ≤ n from
      (by simpa only [nsmul_eq_mul] using h : (z.card:ℝ)*(κ*(n:ℝ)) ≤ z.sum).trans
        (zeq.trans_le (by exact_mod_cast hs)))
  have nf : (0:ℝ)<n := by exact_mod_cast hn
  have hmn : (n:ℝ)≤κ*(M:ℝ)*n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM nf.le
  have hg : (ds.card:ℝ) ≤ M := by
    apply le_of_mul_le_mul_right _ (mul_pos hκ nf)
    calc
      _ ≤ (n:ℝ) := hbase
      _ ≤ κ*(M:ℝ)*n := hmn
      _ = _ := by ring
  exact_mod_cast hg

theorem prod_factors_length (A : Fin 4→Polynomial K)
    (ha : ∀ i, A i≠0) (M : ℕ) (h : ∀ i, (normalizedFactors (A i)).card ≤ M) :
    (normalizedFactors (∏ i,A i)).toFinset.card ≤ 4*M := by
  have z0 := ha (0:Fin 4)
  have z1 := ha (1:Fin 4)
  have z2 := ha (2:Fin 4)
  have z3 := ha (3:Fin 4)
  have hb : ((normalizedFactors (∏ i,A i)).toFinset.card) ≤ (normalizedFactors (∏ i,A i)).card := by
    simpa [Multiset.card_toFinset] using Multiset.card_le_card (Multiset.dedup_le (normalizedFactors (∏ i,A i)))
  refine hb.trans ?_
  rw [Fin.prod_univ_four,normalizedFactors_mul (mul_ne_zero (mul_ne_zero z0 z1) z2) z3,
    normalizedFactors_mul (mul_ne_zero z0 z1) z2,normalizedFactors_mul z0 z1]
  simp only [Multiset.card_add]
  have h0:= h (0:Fin 4)
  have h1:= h (1:Fin 4)
  have h2:= h (2:Fin 4)
  have h3:= h (3:Fin 4)
  omega

end DSWWeak
end
end
section
-- WeakTauGrowth
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWWeak



theorem tau_uniform {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (δ : ℝ) (hδ : 0<δ) (C : ℕ) :
    ∃ k : ℕ, 0<k ∧ ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, d≤C*n →
      ((d:ℝ)+1)^((Fintype.card K)^k) * (2:ℝ)^(d/k) ≤
          (Fintype.card K : ℝ) ^ (δ*(n:ℝ)) := by
  let q : ℝ := Fintype.card K
  have hq2n : 2≤Fintype.card K := Fintype.one_lt_card
  have hq : 2≤q := by dsimp [q]; exact_mod_cast hq2n
  have hqpos : 0<q := by linarith
  have hq1 : 1<q := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*(C:ℝ))/δ)
  have hK : (0:ℝ)<k := lt_of_le_of_lt (by positivity) hk
  have hki : 0<k := by exact_mod_cast hK
  have heps : (C:ℝ) ≤ δ/2*k := by
    have h := (div_lt_iff₀ hδ).mp hk
    nlinarith
  let v := (Fintype.card K)^k
  let c : ℝ := (C:ℝ)+1
  have hc : 0<c := by dsimp [c]; positivity
  let b : ℝ := δ/2*Real.log q
  have hb : 0<b := mul_pos (by positivity) (Real.log_pos hq1)
  have ho := ((isLittleO_pow_exp_pos_mul_atTop v hb).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show 0<1/c^v by positivity)
  refine ⟨k,hki,?_⟩
  filter_upwards [ho,eventually_ge_atTop (1:ℕ)] with n h hn
  intro d hd
  have hlow (d : ℕ) (hd' : d≤C*n) :
      ((d:ℝ)+1)^v ≤ Real.exp (b*(n:ℝ)) := by
    have hd'' : (d:ℝ)≤(C:ℝ)*n := by exact_mod_cast hd'
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    have hne : 0≤(n:ℝ)^v := by positivity
    have h' : (n:ℝ)^v ≤ (1/c^v)*Real.exp (b*(n:ℝ)) := by
      simpa only [Function.comp_apply, Real.norm_eq_abs,abs_of_nonneg hne,
        abs_of_pos (Real.exp_pos _)] using h
    have ha : (d:ℝ)+1 ≤ c*(n:ℝ) := by dsimp [c]; nlinarith
    calc
      _ ≤ (c*(n:ℝ))^v := pow_le_pow_left₀ (by positivity) ha _
      _ = c^v*(n:ℝ)^v := mul_pow _ _ _
      _ ≤ c^v*((1/c^v)*Real.exp (b*(n:ℝ))) := by gcongr
      _ = _ := by field_simp
  have high : ((d/k : ℕ):ℝ) ≤ δ/2*(n:ℝ) := by
    have hl : ((d/k : ℕ):ℝ)*(k:ℝ) ≤ (d:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self d k
    have hd' : (d:ℝ) ≤ (C:ℝ)*n := by exact_mod_cast hd
    apply (le_of_mul_le_mul_right _ hK)
    calc
      _ ≤ (C:ℝ)*n := hl.trans hd'
      _ ≤ (δ/2*k)*(n:ℝ) := mul_le_mul_of_nonneg_right heps (by positivity)
      _ = _ := by ring
  have eh : Real.exp (b*(n:ℝ))=q^(δ/2*(n:ℝ)) := by
    rw [Real.rpow_def_of_pos hqpos];congr 1;dsimp [b];ring
  have hx' : (2:ℝ)^(d/k) ≤ q^(δ/2*(n:ℝ)) := by
    calc
      _ ≤ q^(d/k) := pow_le_pow_left₀ (by norm_num) hq _
      _ = q^((d/k : ℕ):ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1.le high
  calc
    _ ≤ q^(δ/2*(n:ℝ)) * q^(δ/2*(n:ℝ)) :=
      mul_le_mul ((hlow _ hd).trans_eq eh) hx' (by positivity) (Real.rpow_nonneg hqpos.le _)
    _ = _ := by rw [←Real.rpow_add hqpos];congr 1;ring
end DSWWeak
end
end
section
-- WeakInfinity
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
theorem shift_minus (k j : ℕ) {u b : Polynomial K} (hu : u∈Mi.V K j) (hu0 : u ≠0)
    (hb : b∈Mi.V K k) :
    X^k*u-b ≠ 0 ∧ (X^k*u-b).natDegree ≤ k+j := by
  have hθ : (X^k:Polynomial K)*u ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hu0
  have hθd : ((X^k:Polynomial K)*u).natDegree = u.natDegree+k := natDegree_X_pow_mul _ hu0
  have hu' := Mi.memV.mp hu
  rw [degree_eq_natDegree hu0] at hu'
  have hud : u.natDegree < j := WithBot.coe_lt_coe.mp hu'
  have hb' := Mi.memV.mp hb
  constructor
  · intro he
    have eq := sub_eq_zero.mp he
    rw [← eq,degree_eq_natDegree hθ] at hb'
    have hh : ((X^k:Polynomial K)*u).natDegree < k := WithBot.coe_lt_coe.mp hb'
    omega
  · refine natDegree_sub_le _ _ |>.trans (max_le ?_ ?_)
    · omega
    · by_cases hz : b=0
      · simp [hz]
      · rw [degree_eq_natDegree hz] at hb'
        have hh : b.natDegree < k := WithBot.coe_lt_coe.mp hb'
        omega

theorem fourth_infinity_bound (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x ≠1) (a H j k : ℕ)
    (hH : 0<H) (hle : H≤a) (hk : 0<k) (den : Finset (Polynomial K))
    (hes : den ⊆ Mi.M K a) :
    let q : ℝ := Fintype.card K
    let deg := (a-H)+j
    let B : ℕ := (deg+1)^((Fintype.card K)^k) * 2^(deg/k)
    (∑ u ∈ Mi.V K j,
        ‖∑ A ∈ den, ∑ t ∈ Mi.V K H, Mi.E ψ A (X^(a-H)*u*t)‖^4)
      ≤ q^(4*(a+H)) + q^j * (q^a*(B:ℝ))^4 := by
  let q : ℝ := Fintype.card K
  let d := (a-H)+j
  let B : ℕ := (d+1)^((Fintype.card K)^k) * 2^(d/k)
  let S (u : Polynomial K) := ‖∑ A ∈ den, ∑ t ∈ Mi.V K H, Mi.E ψ A (X^(a-H)*u*t)‖
  have hpos : 0≤q := Nat.cast_nonneg _
  have hmax (u : Polynomial K) : S u ≤ q^(a+H) := by
    calc
      _ ≤ ∑ A ∈ den, ∑ t ∈ Mi.V K H, ‖Mi.E ψ A (X^(a-H)*u*t)‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
      _ = (den.card:ℝ)*q^H := by simp [Mi.E,hn,Mi.cardV,q]
      _ ≤ q^a*q^H := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hpos H)
        dsimp [q]; exact_mod_cast (card_le_card hes).trans_eq (Mi.cardM K a)
      _ = _ := (pow_add _ _ _).symm
  have hsmall (u : Polynomial K) (hu : u∈Mi.V K j) (h0 : u≠0) : S u ≤ q^a*B := by
    apply short_total ψ ha hn hne den hle hH (fun A hA => Mi.miff.mp (hes hA))
    intro b hb
    obtain ⟨hx, hdeg⟩ := shift_minus (a-H) j hu h0 hb
    refine (card_le_card (show den.filter (fun A => A ∣ X^(a-H)*u-b) ⊆
      (Mi.M K a).filter (fun A => A ∣ X^(a-H)*u-b) from fun A h => mem_filter.mpr
        ⟨hes (mem_filter.mp h).1,(mem_filter.mp h).2⟩)).trans ?_
    refine (monic_divisor_count _ hx a k hk).trans ?_
    apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_left (by omega) _
    · exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hdeg)
  have mem0 : (0:Polynomial K)∈Mi.V K j := Mi.memV.mpr (by simp)
  change (∑ u ∈ Mi.V K j, (S u)^4) ≤ _
  rw [← add_sum_erase _ _ mem0]
  apply add_le_add
  · have h := pow_le_pow_left₀ (norm_nonneg _) (hmax 0) 4
    change (S 0)^4 ≤ q^(4*(a+H))
    simpa only [←pow_mul,Nat.mul_comm 4] using h
  · calc
      _ ≤ ∑ _u ∈ (Mi.V K j).erase 0, (q^a*B)^4 := by
        refine sum_le_sum fun u hu => pow_le_pow_left₀ (norm_nonneg _) (hsmall u (mem_erase.mp hu).2 (mem_erase.mp hu).1) _
      _ = (((Mi.V K j).erase 0).card:ℝ)*(q^a*B)^4 := by simp
      _ ≤ q^j*(q^a*B)^4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [q]; exact_mod_cast (card_le_card (erase_subset (0:Polynomial K) (Mi.V K j))).trans_eq (Mi.cardV K j)
end DSWWeak
end
end
