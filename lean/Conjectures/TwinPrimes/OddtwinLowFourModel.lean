import Mathlib

namespace ONine

private lemma sorted {m : Multiset ℕ} (hm : m.card = 4) :
    ∃ a b c d : ℕ, m = {a,b,c,d} ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d := by
  obtain ⟨a,ha,ma⟩ := m.exists_min_image id (by simp [← Multiset.card_eq_zero, hm])
  have e1 := Multiset.card_erase_of_mem ha
  obtain ⟨b,hb,mb⟩ := (m.erase a).exists_min_image id (by simp [← Multiset.card_eq_zero, e1, hm])
  have e2 := Multiset.card_erase_of_mem hb
  obtain ⟨c,hc,mc⟩ := ((m.erase a).erase b).exists_min_image id
    (by simp [← Multiset.card_eq_zero, e2, e1, hm])
  have e3 := Multiset.card_erase_of_mem hc
  obtain ⟨d,hd,_⟩ := (((m.erase a).erase b).erase c).exists_min_image id
    (by simp [← Multiset.card_eq_zero, e3, e2, e1, hm])
  have hf := Multiset.card_erase_of_mem hd
  have he : ((((m.erase a).erase b).erase c).erase d) = 0 := by
    simp [← Multiset.card_eq_zero, hf,e3,e2,e1,hm]
  refine ⟨a,b,c,d,?_, ma _ (Multiset.mem_of_mem_erase hb),
    mb _ (Multiset.mem_of_mem_erase hc), mc _ (Multiset.mem_of_mem_erase hd)⟩
  calc
    _ = a ::ₘ b ::ₘ c ::ₘ d ::ₘ ((((m.erase a).erase b).erase c).erase d) := by
      rw [Multiset.cons_erase hd, Multiset.cons_erase hc, Multiset.cons_erase hb, Multiset.cons_erase ha]
    _ = _ := by rw [he]; rfl

private lemma trip {a b c d e f : ℕ} (ab : a < b) (bc : b < c) (de : d < e) (ef : e < f)
    (q : ({a,b,c} : Finset ℕ) = {d,e,f}) : a=d ∧ b=e ∧ c=f := by
  simp only [Finset.ext_iff,Finset.mem_insert,Finset.mem_singleton] at q
  have qa := q a
  have qb := q b
  have qc := q c
  omega

private lemma cap {n L : ℕ} (S : Finset (Nat.Partition n))
    (hs : ∀ p ∈ S, p.parts.card = 4 ∧ ∀ i ∈ p.parts, L ≤ i) :
    144 * S.card ≤ (n - 4*L + 9)^3 := by
  classical
  have ht (p : ↥S) : ∃ a b c d : ℕ, p.val.parts = {a,b,c,d} ∧ L ≤ a ∧
      a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a + b + c + d = n := by
    obtain ⟨a,b,c,d,h,u,v,w⟩ := sorted (hs p p.property).1
    have hsum := p.val.parts_sum
    rw [h] at hsum
    simp at hsum
    exact ⟨a,b,c,d,h, (hs p p.property).2 a (by simp [h]),u,v,w, by omega⟩
  choose a b c d h using ht
  let I := ↥S × Fin 4 × Fin 3 × Fin 2
  let x (i : I) := 4 * (a i.1 - L) + i.2.1.val
  let y (i : I) := x i + 1 + 3 * (b i.1 - a i.1) + i.2.2.1.val
  let z (i : I) := y i + 1 + 2 * (c i.1 - b i.1) + i.2.2.2.val
  let F (i : I) : Finset ℕ := {x i, y i, z i}
  let M := n - 4*L + 9
  have hx (i : I) : x i < y i := by unfold y; omega
  have hy (i : I) : y i < z i := by unfold z; omega
  have hc : (Finset.univ : Finset I).card ≤ ((Finset.range M).powersetCard 3).card := by
    apply Finset.card_le_card_of_injOn F
    · intro i _
      have hz : z i < M := by
        have hh := h i.1
        unfold M z y x
        omega
      refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
      · intro t h'
        simp [F] at h'
        simp only [Finset.mem_range]
        have := hx i
        have := hy i
        omega
      · simp [F, (hx i).ne, (hy i).ne, ((hx i).trans (hy i)).ne]
    · intro i _ j _ h'
      have ⟨xx,yy,zz⟩ := trip (hx i) (hy i) (hx j) (hy j) h'
      have h1 := h i.1
      have h2 := h j.1
      unfold x at xx
      unfold y x at yy
      unfold z y x at zz
      have ha : a i.1 = a j.1 := by omega
      have hb : b i.1 = b j.1 := by omega
      have hcc : c i.1 = c j.1 := by omega
      have hd : d i.1 = d j.1 := by omega
      refine Prod.ext (Subtype.ext (Nat.Partition.ext ?_))
        (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
      · rw [h1.1,h2.1,ha,hb,hcc,hd]
      all_goals omega
  simp only [I, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_range] at hc
  have hp := Nat.descFactorial_le_pow M 3
  rw [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 3 = 6 by decide] at hp
  change 144*S.card ≤ M^3
  omega
end ONine

set_option maxHeartbeats 700000 in

theorem Conjectures.TwinPrimes.OddtwinLowFourModel : (by
  classical
  exact
    ∀ b : ℝ, 238/1000 ≤ b → b < 1/4 →
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let four := fun (n : ℕ) (m : Multiset ℕ) =>
      if m.card = 4 ∧ ∀ i ∈ m, b*(n:ℝ) ≤ (i:ℝ) then (1:ℝ) else 0
    ∀ᶠ n in Filter.atTop, ∀ κ : ℝ, 0 ≤ model κ n (four n) ∧
      model κ n (four n) ≤ 4 * (1-4*b)^3) := by
  classical
  intro b hb hb' y model four
  have hp : 0 < 1-4*b := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (90/(1-4*b))
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1] with n hn h1
  intro κ
  have hpos : 0 < (n:ℝ) := by exact_mod_cast h1
  have hlarge : 90 < (n:ℝ)*(1-4*b) :=
    (div_lt_iff₀ hp).mp (hN.trans_le (by exact_mod_cast hn))
  let L := ⌈b*(n:ℝ)⌉₊
  let S := (Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ j ∈ p.parts, y κ n < j)
  let good := fun p : Nat.Partition n => p.parts.card = 4 ∧ ∀ i ∈ p.parts, b*(n:ℝ) ≤ (i:ℝ)
  let w := fun p : Nat.Partition n => (n:ℝ) * ∏ j ∈ p.parts.toFinset,
    ((j:ℝ)^(p.parts.count j) * ((p.parts.count j).factorial:ℝ))⁻¹
  have eq : model κ n (four n) = ∑ p ∈ S.filter good, w p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    change w p * (if good p then (1:ℝ) else 0) = _
    split <;> simp_all only [mul_one, mul_zero]
  rw [eq]
  refine ⟨Finset.sum_nonneg (fun p _ => by unfold w; positivity), ?_⟩
  have hc := ONine.cap (L := L) (S.filter good) (fun p h => by
    obtain ⟨h1',h2'⟩ := (show p.parts.card = 4 ∧ _ from (Finset.mem_filter.mp h).2)
    exact ⟨h1', fun i hi => Nat.ceil_le.mpr (h2' i hi)⟩)
  have ht : (↑(n-4*L+9) : ℝ) ≤ (11/10)*(1-4*b)*n := by
    rw [Nat.cast_add]
    have hl : b*n ≤ (L:ℝ) := Nat.le_ceil _
    by_cases h : 4*L ≤ n
    · rw [Nat.cast_sub h]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]; push_cast; linarith
  have hc' : 144 * ((S.filter good).card : ℝ) ≤ ((11/10)*(1-4*b)*n)^3 := by
    exact le_trans (b := (↑(n-4*L+9) : ℝ)^3) (by exact_mod_cast hc)
      (pow_le_pow_left₀ (by positivity) ht 3)
  calc
    _ ≤ ∑ _p ∈ S.filter good, 400/(n:ℝ)^3 := by
      apply Finset.sum_le_sum
      intro p hx
      have hh : good p := (Finset.mem_filter.mp hx).2
      let P : ℝ := ∏ j ∈ p.parts.toFinset, (j:ℝ)^(p.parts.count j) * ((p.parts.count j).factorial:ℝ)
      have hl : (238/1000*(n:ℝ))^4 ≤ P := by
        rw [← hh.1, ← Multiset.toFinset_sum_count_eq p.parts, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) ?_
        intro i hi
        have hj := (mul_le_mul_of_nonneg_right hb hpos.le).trans (hh.2 i (Multiset.mem_toFinset.mp hi))
        exact (pow_le_pow_left₀ (by positivity) hj _).trans
          (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.factorial_pos _))
      have p0 : 0 < P := lt_of_lt_of_le (by positivity) hl
      unfold w
      rw [Finset.prod_inv_distrib, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ p0 (by positivity)).mpr
      change (n:ℝ) * n^3 ≤ 400 * P
      linarith only [hl, show 0 ≤ (n:ℝ)^4 by positivity]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [hc', show 0 ≤ (1-4*b)^3 * (n:ℝ)^3 by positivity]
