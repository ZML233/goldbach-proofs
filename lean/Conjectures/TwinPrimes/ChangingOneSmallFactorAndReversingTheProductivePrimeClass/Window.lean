import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Parameters

open Filter Finset Topology
noncomputable section
namespace ProductiveT70


def lower (X : ℕ) (N : ℤ) (S : Finset ℕ) (a : ℕ) : ℝ :=
  if a ∈ S then (a:ℝ) * ((X:ℝ)+1) + (N:ℝ) else 2 * (X:ℝ)

def upper (X : ℕ) (N : ℤ) (S : Finset ℕ) (a : ℕ) : ℝ :=
  if a ∈ S then (a:ℝ) * (1.1 * (X:ℝ)) + (N:ℝ) else 2 * (X:ℝ)

variable {X a p q : ℕ} {v : Bool} {x : ℝ} {S : Finset ℕ} {N : ℤ}

lemma shift_range (v : Bool) : -(2:ℝ) ≤ shift v ∧ (shift v:ℝ) ≤ 2 := by
  cases v <;> norm_num [shift]

lemma valid_window (hX : 10 ≤ X) (hx : 2 * (X:ℝ) ≤ x)
    (ha : 1 ≤ a) (ha' : 4 * (a:ℝ) * X ≤ x) (v : Bool) (S : Finset ℕ) :
    (X:ℝ)/2 ≤ lower X (shift v) S a ∧ lower X (shift v) S a ≤ upper X (shift v) S a ∧
      upper X (shift v) S a ≤ x := by
  have hX' : (10:ℝ) ≤ X := by exact_mod_cast hX
  have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨hl,hr⟩ := shift_range v
  by_cases hs : a ∈ S
  · simp only [lower,upper,hs,ite_true]
    have hax := mul_le_mul_of_nonneg_right haR (show (0:ℝ) ≤ X by positivity)
    refine ⟨?_,?_,?_⟩
    · nlinarith
    · exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _
    · nlinarith
  · simp only [lower,upper,hs,ite_false]
    exact ⟨by linarith,le_rfl,hx⟩

lemma disabled_left (hs : a ∉ S) (hX : 10 ≤ X) (N : ℤ) (x : ℝ) :
    leftRow x N (lower X N S) (upper X N S) a = 0 := by
  unfold leftRow
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ite_eq_right ?_
  rintro ⟨hp,_,h1,h2,_⟩
  simp only [lower,upper,hs,ite_false] at h1 h2
  have he : p = 2*X := by exact_mod_cast le_antisymm h2 h1
  rw [he] at hp
  exact Nat.not_prime_mul (by decide) (by omega) hp

lemma allQ_props (hq : q ∈ allQ X) :
    q.Prime ∧ (X:ℝ)+1 ≤ q ∧ (q:ℝ) ≤ 1.1*(X:ℝ) := by
  obtain ⟨h,hp⟩ := mem_filter.mp hq
  obtain ⟨hl,hu⟩ := mem_Ioc.mp h
  rw [Nat.floor_natCast] at hl
  exact ⟨hp,by exact_mod_cast hl,(Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))⟩

lemma allQ_of (hp : q.Prime) (hl : (X:ℝ)+1 ≤ q) (hu : (q:ℝ) ≤ 1.1*(X:ℝ)) :
    q ∈ allQ X := by
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,Nat.le_floor hu⟩,hp⟩
  rw [Nat.floor_natCast]
  exact_mod_cast (show (X:ℝ) < q by linarith)

lemma allQ_sub (hx : 2 * (X:ℝ) ≤ x) (N : ℤ) : allQ X ⊆ dom x N := by
  intro q hq
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  linarith [(allQ_props hq).2.2, Nat.cast_nonneg (α:=ℝ) N.natAbs, Nat.cast_nonneg (α:=ℝ) X]

lemma right_nonneg_of_rho (hr : 1 ≤ rho N a) (u w : ℕ → ℝ) (x : ℝ) :
    0 ≤ rightRow x N u w a := by
  apply mul_nonneg (by linarith : 0 ≤ rho N a)
  exact sum_nonneg fun _ _ => by split <;> norm_num

lemma right_lb_of_rho (hr : 1 ≤ rho N a) (hs : a ∈ S) (hx : 2 * (X:ℝ) ≤ x) :
    ((allQ X).card:ℝ) ≤ rightRow x N (lower X N S) (upper X N S) a := by
  unfold rightRow
  let f : ℕ → ℝ := fun q =>
    if q.Prime ∧ lower X N S a ≤ (a:ℝ) * (q:ℝ) + (N:ℝ) ∧
      (a:ℝ)*(q:ℝ)+(N:ℝ) ≤ upper X N S a then 1 else 0
  have h0 : ∀ q, 0 ≤ f q := by intro q; unfold f; split <;> norm_num
  have hu : ((allQ X).card:ℝ) = ∑ q ∈ allQ X, f q := by
    rw [show ((allQ X).card:ℝ) = ∑ _ ∈ allQ X, (1:ℝ) by simp]
    apply sum_congr rfl
    intro q hq
    obtain ⟨hp,hl,hu⟩ := allQ_props hq
    simp only [f,lower,upper,hs,ite_true]
    symm
    refine ite_eq_left ⟨hp,?_,?_⟩
    · exact add_le_add_left (mul_le_mul_of_nonneg_left hl (by positivity)) _
    · exact add_le_add_left (mul_le_mul_of_nonneg_left hu (by positivity)) _
  rw [hu]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (allQ_sub hx N) (fun q _ _ => h0 q)) ?_
  exact le_mul_of_one_le_left (sum_nonneg fun q _ => h0 q) hr

lemma rem_three {n : ℕ} (hp : n.Prime) (hh : 3 < n) : n % 3 ≠ 0 := by
  intro h
  have h' := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
  omega

lemma shift_hit (hp : p.Prime) (hq : q.Prime) (hp' : 3 < p) (hq' : 3 < q)
    (ha : a % 3 = 1) (he : (p:ℤ) - shift v = (a:ℤ) * (q:ℤ)) :
    q % 3 = (if v then 1 else 2) ∧ (if v then a*q-2 else a*q+2) = p := by
  have h1 := rem_three hp hp'
  have h2 := rem_three hq hq'
  have h3 : a*q % 3 = q % 3 := by rw [Nat.mul_mod,ha,one_mul,Nat.mod_mod]
  rw [← Nat.cast_mul] at he
  cases v <;> simp only [shift,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

lemma contributes (hX : 10 ≤ X) (hs : a ∈ S) (ha : 1 ≤ a) (ha' : a % 3 = 1)
    (hp : p.Prime) (hq : q.Prime) (hl : lower X (shift v) S a ≤ (p:ℝ))
    (hu : (p:ℝ) ≤ upper X (shift v) S a)
    (he : (p:ℤ) - shift v = (a:ℤ) * (q:ℤ)) :
    q ∈ hit X a v := by
  simp only [lower,upper,hs,ite_true] at hl hu
  have he' : (p:ℝ) - (shift v:ℝ) = (a:ℝ)*(q:ℝ) := by exact_mod_cast he
  have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hX' : (10:ℝ) ≤ X := by exact_mod_cast hX
  have h1 : (X:ℝ)+1 ≤ (q:ℝ) :=
    le_of_mul_le_mul_left (a:=(a:ℝ)) (by linarith) (by positivity)
  have h2 : (q:ℝ) ≤ 1.1*(X:ℝ) :=
    le_of_mul_le_mul_left (a:=(a:ℝ)) (by linarith) (by positivity)
  have hq' : 3 < q := by exact_mod_cast (show (3:ℝ) < q by linarith)
  have hp' : 3 < p := by
    have hax := mul_le_mul_of_nonneg_right haR (show (0:ℝ) ≤ X by positivity)
    exact_mod_cast (show (3:ℝ) < p by nlinarith [(shift_range v).1])
  obtain ⟨h3,h4⟩ := shift_hit hp hq hp' hq' ha' he
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨allQ_of hq h1 h2,h3⟩,by rwa [h4]⟩

lemma hit_sub (X a : ℕ) (v : Bool) : hit X a v ⊆ allQ X :=
  fun _ h => (mem_filter.mp (mem_filter.mp h).1).1

lemma bad_score (hb : score X a v < 0.01) :
    Real.log X * ((hit X a v).card:ℝ) ≤ 0.01 * ((allQ X).card:ℝ) := by
  by_cases hn : (bandQ X v).card = 0
  · have h0 : (hit X a v).card = 0 := Nat.eq_zero_of_le_zero
      (le_trans (card_le_card (filter_subset _ (bandQ X v))) hn.le)
    rw [h0,Nat.cast_zero,mul_zero]
    positivity
  · have hc : (0:ℝ) < (bandQ X v).card := by positivity
    exact le_trans ((div_lt_iff₀ hc).mp hb).le
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by norm_num))

end ProductiveT70
