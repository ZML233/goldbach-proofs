import Mathlib
import Conjectures.TwinPrimes.OddtwinLowWeightedParityModel
import Conjectures.TwinPrimes.OddtwinLowFourModel

section

namespace RemainderModel
open Finset TPLowSq Filter PowerSeries
open scoped Classical
noncomputable section

def E0 (i : ℕ) : ℝ := if i = 0 then 1 else 0
def probeL (c : ℝ) (n i : ℕ) :=
  if (i:ℝ) / n ∈ Set.Ico (0:ℝ) (6/25) then ((i:ℝ)/n-c)/(c+1) else 0
def low (c : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  ∑ S : Finset ↥(marks m),
    let t := ∑ a ∈ S, (a.1.1:ℝ) / n
    if t ∈ Set.Ico (0:ℝ) (6/25) then
      (if t = 1/2 then (1:ℝ)/2 else 1) * (t-c) * (-1:ℝ)^Sᶜ.card else 0
def onSet (I : Set ℝ) (c : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  ∑ S : Finset ↥(marks m),
    let t := ∑ a ∈ S, (a.1.1:ℝ) / n
    if t ∈ I then
      (if t = 1/2 then (1:ℝ)/2 else 1) * (t-c) * (-1:ℝ)^Sᶜ.card else 0

lemma onSet_eq (c : ℝ) (n : ℕ) :
    onSet (Set.Ico (0:ℝ) (6/25)) c n = low c n := by
  funext m
  unfold onSet low
  apply sum_congr rfl
  intro S _
  by_cases h : (∑ a ∈ S, (a.1.1:ℝ) / n) ∈ Set.Ico (0:ℝ) (6/25)
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]

def lm (c : ℝ) (y n : ℕ) :=
  ∑ a ∈ (univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y < j),
    ((n:ℝ) * weight a.parts) * low c n a.parts

lemma e0 (m : Multiset ℕ) (hm : ∀ j ∈ m, 0 < j) : A m E0 = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp [A,E0]
  | @cons j m ih =>
    have hj := hm j (by simp)
    rw [A_cons]
    have e : (fun i => E0 i - E0 (i+j)) = E0 := by
      funext i
      rw [show E0 (i+j) = 0 from if_neg (by omega),sub_zero]
    rw [e]
    exact ih (fun i hi => hm i (Multiset.mem_cons_of_mem hi))

lemma low_eq (c : ℝ) (hc : 0 < c) (n : ℕ) (m : Multiset ℕ) :
    low c n m = (c+1) * (-1:ℝ)^m.card * A m (probeL c n) := by
  have h := as_labels (len m) univ (probeL c n)
  rw [stored, show (univ : Finset ↥(marks m)).powerset = univ by
    ext T; simp only [mem_powerset,subset_univ,mem_univ]] at h
  rw [← h, mul_sum]
  unfold low
  apply sum_congr rfl
  intro S _
  have he : (-1:ℝ)^m.card * (-1:ℝ)^S.card = (-1:ℝ)^Sᶜ.card := by
    have hh := congrArg Multiset.card (stored m)
    rw [Multiset.card_map] at hh
    change (univ : Finset ↥(marks m)).card = m.card at hh
    have ha : Sᶜ.card + S.card = m.card := by
      rw [← hh]
      rw [Finset.compl_eq_univ_sdiff, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)]
    rw [← ha,pow_add,mul_assoc,← mul_pow]
    norm_num
  have hw : (∑ x ∈ S, (x.1.1:ℝ)/n) = ((∑ x ∈ S, len m x : ℕ):ℝ)/n := by
    rw [← sum_div, ← Nat.cast_sum]
    all_goals rfl
  simp only [probeL, hw]
  by_cases ht : ((∑ x ∈ S, len m x : ℕ) : ℝ) / n ∈ Set.Ico (0:ℝ) (6/25)
  · rw [if_pos ht, if_pos ht]
    have hh := ht.2
    rw [if_neg (by linarith)]
    have e : (c+1:ℝ) ≠ 0 := by positivity
    rw [← he]
    field_simp
    <;> ring
  · simp only [if_neg ht, mul_zero]

lemma lm_eq (c : ℝ) (hc : 0<c) (y n : ℕ) :
    lm c y n = (c+1) * ((n:ℝ) * coeff n (RoughDecay.Z y (probeL c n) E0)) := by
  unfold lm RoughDecay.Z
  rw [sum_filter,coeff_mk,mul_sum,mul_sum]
  apply sum_congr rfl
  intro a _
  unfold RoughDecay.sign
  by_cases h : ∀ j ∈ a.parts, y < j
  · rw [if_pos h,if_pos h, e0 a.parts (fun j hj => Nat.zero_lt_of_lt (h j hj)),low_eq c hc]
    ring
  · simp [h]

lemma lm_bound {c : ℝ} (hc : 0<c) {n y k : ℕ} (hy : 0<y) (hn : 20 ≤ n)
    (hk : 4*((k+1)*y) ≤ n) :
    |lm c y n| * k.factorial ≤ (c+1)*(4*(1+3/(y:ℝ))^n) := by
  have hn0 : 0 < n := by omega
  have hf : RoughDecay.bounded (probeL c n) := by
    intro i
    unfold probeL
    split
    next h =>
      rw [abs_div, abs_of_pos (by positivity : 0 < c+1),div_le_iff₀ (by positivity)]
      exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    next => norm_num
  have hg : RoughDecay.bounded E0 := by intro i; unfold E0; split <;> norm_num
  have z := RoughDecay.Z_bound (n:=n) (r:=n/3) (k:=k) hy (by omega) (by omega) hf hg
    (by
      intro i j hij
      by_cases hj : j = 0
      · subst j
        left
        apply if_neg
        intro h
        have u : (i:ℝ)/n < 6/25 := h.2
        rw [div_lt_iff₀ (by positivity : (0:ℝ)<n)] at u
        have v : n ≤ 4*i := by omega
        have v' : (n:ℝ) ≤ 4*i := by exact_mod_cast v
        linarith
      · exact Or.inr (if_neg hj))
  rw [lm_eq c hc, abs_mul, abs_of_pos (by positivity : 0<c+1),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact z.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
lemma lm_exp {c : ℝ} (hc : 0<c) {n y k : ℕ} (hy : 0<y) (hn : 20 ≤ n)
    (hk : 4*((k+1)*y) ≤ n) (hu : n < (4*y)*(k+2)) :
    |lm c y n| ≤ ((c+1)*4*Real.exp 24)*(Real.exp 12 ^ k / k.factorial) := by
  have l : (n:ℝ) < 4*y*(k+2:ℝ) := by exact_mod_cast hu
  have h : (1+3/(y:ℝ))^n ≤ Real.exp 24 * Real.exp 12 ^ k := by
    have yp : (0:ℝ)<y := by exact_mod_cast hy
    calc
      _ ≤ Real.exp (3/(y:ℝ)) ^ n := by
        gcongr
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add, Real.exp_le_exp, ← mul_div_assoc,
          div_le_iff₀ yp]
        linarith
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : (0:ℝ) < k.factorial)]
  apply (lm_bound hc hy hn hk).trans
  calc
    _ ≤ (c+1)*(4*(Real.exp 24 * Real.exp 12 ^ k)) := by gcongr
    _ = _ := by ring

lemma lm_limit {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ δ →
    ∀ᶠ n : ℕ in atTop, |lm c (min ⌊κ*n⌋₊ (n-1)) n| ≤ ε := by
  have t := ((Real.summable_pow_div_factorial (Real.exp 12)).tendsto_atTop_zero).const_mul
    ((c+1)*4*Real.exp 24)
  rw [mul_zero] at t
  obtain ⟨N,hN⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds he))
  refine ⟨1/(((N:ℝ)+1)*4),by positivity,?_⟩
  intro κ hκ hk
  obtain ⟨A,hA⟩ := exists_nat_gt (1/κ)
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop 20] with n hn hn'
  let y := min ⌊κ*n⌋₊ (n-1)
  have hy : 0 < y := by
    have e : 1 ≤ ⌊κ*n⌋₊ := by
      apply Nat.le_floor
      have u : 1/κ < (n:ℝ) := hA.trans_le (by exact_mod_cast hn)
      rw [div_lt_iff₀ hκ] at u
      rw [Nat.cast_one,mul_comm]
      exact u.le
    exact lt_min (by omega) (by omega)
  have e : (y:ℝ) ≤ κ*n := by
    exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by positivity))
  have k0 : (N+1) ≤ n/(4*y) := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have u := (le_div_iff₀ (by positivity : (0:ℝ)<((N:ℝ)+1)*4)).mp hk
    have v := mul_le_mul_of_nonneg_right u (by positivity : (0:ℝ) ≤ n)
    have w := mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ (N+1:ℝ)*4)
    exact_mod_cast (show ((N:ℝ)+1)*(4*y) ≤ n by linarith)
  let k := n/(4*y)-1
  have kp : k+1 = n/(4*y) := by unfold k; omega
  have kl : 4*((k+1)*y) ≤ n := by
    rw [kp,show 4*(n/(4*y)*y) = n/(4*y)*(4*y) by ring]
    exact Nat.div_mul_le_self _ _
  have ku : n < 4*y*(k+2) := by
    rw [show k+2 = n/(4*y)+1 by omega]
    exact Nat.lt_mul_div_succ _ (by positivity)
  exact (lm_exp hc hy hn' kl ku).trans (hN k (by omega)).le

set_option maxHeartbeats 3000000 in
theorem small : (by
  classical
  exact ∀ c : ℝ, 0 < c → ∀ b : ℝ, 238/1000 ≤ b → b < 1/4 →
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let L := fun (n : ℕ) => Zc n c (Set.Ico 0 (6/25))
    let four := fun (n : ℕ) (m : Multiset ℕ) =>
      if m.card = 4 ∧ ∀ i ∈ m, b*(n:ℝ) ≤ (i:ℝ) then (1:ℝ) else 0
    let g := fun t : ℝ => min 1 (max (8/100-t) 0 / (56/1000))
    let alt := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      ∑ S ∈ V.powerset, (-1:ℝ)^S.card * g (∑ x ∈ S, wt n m x)
    let W := fun (n : ℕ) (m : Multiset ℕ) (V : Finset ↥(labels m)) =>
      c * (alt n m V)^2 + ∑ x ∈ V, if wt n m x ≤ 24/1000
        then wt n m x * (alt n m (V.erase x))^2 else 0
    let pos := fun (n : ℕ) (m : Multiset ℕ) => W n m Finset.univ
    let signed := fun (n : ℕ) (m : Multiset ℕ) => (-1:ℝ)^m.card * pos n m
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, |model κ n (four n) * model κ n (L n)| ≤ ε ∧
        |model κ n (four n) * model κ n (signed n)| ≤ ε) := by
  classical
  intro c hc b hb hb' labels wt Z Zc y model L four g alt W pos signed ε he
  have hε : 0 < ε/4 := by positivity
  obtain ⟨a,ha,hA⟩ := lm_limit hc hε
  obtain ⟨d,hd,hD⟩ := Conjectures.TwinPrimes.OddtwinLowWeightedParityModel c hc (ε/4) hε
  refine ⟨min a d,lt_min ha hd,?_⟩
  intro κ hk hκ
  filter_upwards [hA κ hk (hκ.trans (min_le_left _ _)),
    hD κ hk (hκ.trans (min_le_right _ _)),
    Conjectures.TwinPrimes.OddtwinLowFourModel b hb hb'] with n hl hs hf
  have hf' : |model κ n (four n)| ≤ 4 := by
    have t : 0 ≤ model κ n (four n) ∧ model κ n (four n) ≤ 4*(1-4*b)^3 := hf κ
    rw [abs_of_nonneg t.1]
    have u := pow_le_one₀ (n:=3) (show 0 ≤ 1-4*b by linarith) (by linarith)
    linarith [t.2]
  have aux (z : ℝ) (hz : |z| ≤ ε/4) : |model κ n (four n) * z| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_mul hf' hz (abs_nonneg _) (by norm_num)).trans (by linarith)
  have eq : L n = low c n := onSet_eq c n
  rw [eq]
  exact ⟨aux _ hl,aux _ hs⟩

end
end RemainderModel
end

