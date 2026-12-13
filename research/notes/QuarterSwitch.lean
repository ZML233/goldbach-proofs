import QuarterFifth

/- The finite square estimate adapts Conjectures.Goldbach.RoughFifthSquareError
   from goldbach-proofs, replacing the open middle third by the closed middle half. -/

open Finset

namespace QuarterFifth.Switch

private theorem tail (z k : ℕ) (hz : 1 ≤ z) :
    (∑ i ∈ range k, (1:ℝ) / ((z+i+1:ℕ):ℝ)^2) ≤ 1/(z:ℝ) - 1/((z+k:ℕ):ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hstep : (1:ℝ)/((z+k+1:ℕ):ℝ)^2 ≤ 1/((z+k:ℕ):ℝ) - 1/((z+k+1:ℕ):ℝ) := by
      let x : ℝ := z+k
      have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < z+k by omega)
      push_cast
      change 1/(x+1)^2 ≤ 1/x - 1/(x+1)
      field_simp
      nlinarith
    change _ ≤ 1/(z:ℝ) - 1/((z+k+1:ℕ):ℝ)
    linarith

private theorem multiples (N d : ℕ) :
    ((Icc 1 N).filter (fun n => d ∣ n)).card = N/d := by
  have hs : (Icc 1 N).filter (fun n => d ∣ n) = (range N.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_range]
    omega
  rw [hs,Nat.card_multiples']

private theorem cost (N z : ℕ) (hz : 1 ≤ z) :
    (∑ i ∈ range N, ((N/(z+i+1)^2 : ℕ) : ℝ)) ≤ (N:ℝ)/z := by
  let w (i : ℕ) : ℝ := 1/((z+i+1:ℕ):ℝ)^2
  have term (i : ℕ) : ((N/(z+i+1)^2:ℕ):ℝ) ≤ (N:ℝ)*w i := by
    change ((N/(z+i+1)^2:ℕ):ℝ) ≤ (N:ℝ)*(1/((z+i+1:ℕ):ℝ)^2)
    rw [mul_one_div, ← Nat.cast_pow]
    exact Nat.cast_div_le
  have h := sum_le_sum (s:=range N) (fun i _ => term i)
  rw [← Finset.mul_sum] at h
  have ht : ∑ i ∈ range N, w i ≤ 1/(z:ℝ) :=
    (tail z N hz).trans (sub_le_self _ (by positivity))
  simpa only [mul_one_div] using h.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N))

theorem bound :
    let C := fun N : ℕ => (Finset.range N).filter (fun p => Nat.Prime p ∧ N ≤ 4*p ∧ 4*p ≤ 3*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    ∀ N z : ℕ, 1 ≤ z → z^5 ≤ N → z*((C N).filter (fun p => ¬ Squarefree (N-p))).card ≤ N := by
  classical
  intro C N z hz hN
  let B := (C N).filter (fun p => ¬ Squarefree (N-p))
  let D (i : ℕ) := (Icc 1 N).filter (fun m => (z+i+1)^2 ∣ m)
  have hcover : B.card ≤ ((range N).biUnion D).card := by
    apply card_le_card_of_injOn (fun p => N-p)
    · intro p hp
      obtain ⟨hpC,hnot⟩ := mem_filter.mp hp
      obtain ⟨hpr,_,_,_,hgt,hrough⟩ := mem_filter.mp hpC
      rw [Nat.squarefree_iff_prime_squarefree] at hnot
      push Not at hnot
      obtain ⟨q,hq,hdiv⟩ := hnot
      have hqm : q ∣ N-p := dvd_trans (dvd_mul_right q q) hdiv
      have hfac := Nat.minFac_le_of_dvd hq.two_le hqm
      have hqz : z < q := by
        by_contra! h
        exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_left (hfac.trans h) 5) hN)) hrough
      have hqN := Nat.le_of_dvd (by omega : 0<N-p) hqm
      refine mem_biUnion.mpr ⟨q-z-1,mem_range.mpr (by omega),?_⟩
      change N-p ∈ D (q-z-1)
      apply mem_filter.mpr
      exact ⟨mem_Icc.mpr ⟨by omega,Nat.sub_le ..⟩,by simpa only [show z+(q-z-1)+1=q by omega,sq] using hdiv⟩
    · intro p hp q hq he
      have hpN := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
      have hqN := mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1
      change N-p=N-q at he
      omega
  have hcards : B.card ≤ ∑ i ∈ range N, N/(z+i+1)^2 := by
    have h := hcover.trans card_biUnion_le
    simpa only [D,multiples] using h
  have hcast : (B.card:ℝ) ≤ ∑ i ∈ range N, ((N/(z+i+1)^2:ℕ):ℝ) := by exact_mod_cast hcards
  have hR := hcast.trans (cost N z hz)
  have h := (le_div_iff₀ (by exact_mod_cast (show 0<z by omega))).mp hR
  exact_mod_cast (show (z:ℝ)*B.card ≤ N by linarith only [h])


open Filter ExplicitRoughFifth
open scoped Classical

noncomputable def clean (N : ℕ) := (hits N).filter (fun p => Squarefree (N-p))
noncomputable def bad (N : ℕ) := (hits N).filter (fun p => ¬ Squarefree (N-p))

theorem negligible (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ((bad N).card : ℝ) ≤ δ * theta N := by
  have hc := twinConstant_pos
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0:ℝ) < 1/5)).bound
      (show 0 < δ * twinConstant / 2 by positivity))
  filter_upwards [hg, cutoff_tendsto.eventually_ge_atTop 2, eventually_ge_atTop 2]
    with N h hcut hn
  let z := ⌊(N : ℝ) ^ (1/5 : ℝ)⌋₊
  change 2 ≤ z + 1 at hcut
  have hz : 1 ≤ z := by omega
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hzpos : (0:ℝ) < z := by linarith
  have hf : (N:ℝ)^(1/5 : ℝ) ≤ 2*(z:ℝ) := by
    have hlt : (N:ℝ)^(1/5 : ℝ) < (z:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hlog := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  change ‖Real.log (N:ℝ) ^ (2 : ℝ)‖ ≤ δ * twinConstant / 2 * ‖(N:ℝ)^(1/5 : ℝ)‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
  norm_num at h
  have hD := one_le_divisorCorrection N
  have hL : (Real.log N)^2 ≤ δ * twinConstant * divisorCorrection N * z := by
    calc
      _ ≤ δ * twinConstant / 2 * (2 * z) := h.trans (by gcongr)
      _ = δ * twinConstant * 1 * z := by ring
      _ ≤ _ := by gcongr
  have hz5 : z^5 ≤ N := pow_five_le_iff_lt_cutoff.mpr (Nat.lt_succ_self _)
  have hm : (z:ℝ) * (bad N).card ≤ N := by exact_mod_cast
    (show z * (bad N).card ≤ N from bound N z hz hz5)
  calc
    _ ≤ (N:ℝ)/z := (le_div_iff₀ hzpos).mpr (by rwa [mul_comm])
    _ ≤ δ * theta N := by
      unfold theta model
      field_simp
      linarith only [hL]

theorem clean_lower :
    ∀ᶠ N : ℕ in atTop, Even N → 1.62186 * theta N ≤ ((clean N).card : ℝ) := by
  let d : ℝ := (4 * Real.log (3/2) - 1.62186)/3
  have hd : 0 < d := by unfold d; linarith [log_bound]
  filter_upwards [count_lower d hd, negligible d hd] with N h hbad he
  have heq : ((clean N).card:ℝ) + (bad N).card = (hits N).card := by
    exact_mod_cast card_filter_add_card_filter_not (s := hits N) (fun p => Squarefree (N-p))
  specialize h he
  unfold theta at *
  unfold d at *
  linarith only [h, hbad, heq]

end QuarterFifth.Switch
#print axioms QuarterFifth.Switch.clean_lower

namespace QuarterFifth.Switch
open scoped Classical

/-- The cofactor need not be prime. Its prime divisors all exceed q. -/
noncomputable def products (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 2 N) ×ˢ (Icc 2 N)).filter fun x =>
    let q := x.1
    let r := x.2
    q.Prime ∧ N < q^5 ∧ q < r.minFac ∧ Squarefree (q*r) ∧
    N ≤ 4*(q*r) ∧ 4*(q*r) ≤ 3*N ∧ (N-q*r).Prime

noncomputable def comps (N : ℕ) :=
  (clean N).filter (fun p => ¬ (N-p).Prime)

def splitAt (N p : ℕ) : ℕ × ℕ :=
  ((N-p).minFac, (N-p)/(N-p).minFac)

lemma factor (N p : ℕ) :
    (splitAt N p).1 * (splitAt N p).2 = N-p :=
  Nat.mul_div_cancel' (Nat.minFac_dvd _)

theorem forward (N p : ℕ) (hp : p ∈ comps N) :
    splitAt N p ∈ products N := by
  obtain ⟨hs,hn⟩ := mem_filter.mp hp
  obtain ⟨hh,hsq⟩ := mem_filter.mp hs
  obtain ⟨_,hpr,hl,hu,hm,h5⟩ := mem_filter.mp hh
  let q := (N-p).minFac
  let r := (N-p)/q
  have e : q*r = N-p := factor N p
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have h2 := hq.two_le
  have hr : q ≤ r := Nat.minFac_le_div (by omega) hn
  have hrN : r ≤ N := (Nat.le_of_dvd (by omega : 0 < N-p)
    (show r ∣ N-p by rw [← e]; exact dvd_mul_left _ _)).trans (Nat.sub_le ..)
  have hf := Nat.minFac_prime (by omega : r ≠ 1)
  have hle : q ≤ r.minFac := Nat.minFac_le_of_dvd hf.two_le
    (show r.minFac ∣ N-p by rw [← e]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _)
  have hsf : Squarefree (q*r) := e.symm ▸ hsq
  have hlt : q < r.minFac := by
    apply lt_of_le_of_ne hle
    intro he
    have hd : q ∣ r := he.symm ▸ Nat.minFac_dvd r
    exact (hq.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hsf)) hd
  change (q,r) ∈ products N
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h2,hr.trans hrN⟩,mem_Icc.mpr ⟨h2.trans hr,hrN⟩⟩,
    hq,h5,hlt,hsf,?_,?_,?_⟩
  · change N ≤ 4*(q*r); omega
  · change 4*(q*r) ≤ 3*N; omega
  · change (N-q*r).Prime
    rwa [show N-q*r=p by omega]

lemma first_factor {q r : ℕ} (hq : q.Prime) (h : q < r.minFac) :
    (q*r).minFac = q := by
  apply le_antisymm (Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right _ _))
  have hf := Nat.minFac_prime (show q*r ≠ 1 from fun he =>
    hq.ne_one (Nat.eq_one_of_dvd_one (he ▸ dvd_mul_right q r)))
  rcases hf.dvd_mul.mp (Nat.minFac_dvd _) with hd | hd
  · exact (Nat.prime_dvd_prime_iff_eq hf hq).mp hd |>.symm.le
  · exact h.le.trans (Nat.minFac_le_of_dvd hf.two_le hd)

theorem reverse (N q r : ℕ) (hx : (q,r) ∈ products N) :
    N-q*r ∈ comps N ∧ splitAt N (N-q*r) = (q,r) := by
  simp only [products, mem_filter, mem_product, mem_Icc] at hx
  obtain ⟨⟨⟨hq2,_⟩,⟨hr2,_⟩⟩,hq,h5,hl,hs,ha,hb,hp⟩ := hx
  have hm := first_factor hq hl
  have hqr : q < q*r := by nlinarith
  have he : N-(N-q*r) = q*r := by omega
  constructor
  · simp only [comps, clean, hits, mem_filter, mem_range, he, hm]
    refine ⟨⟨⟨by omega,hp,by omega,by omega,by omega,h5⟩,hs⟩,?_⟩
    exact (Nat.not_prime_iff_minFac_lt (by omega)).mpr (hm.trans_lt hqr)
  · unfold splitAt
    rw [he, hm, Nat.mul_div_cancel_left _ hq.pos]

theorem switched_count (N : ℕ) : (comps N).card = (products N).card := by
  apply card_bij (fun p _ => splitAt N p) (fun p hp => forward N p hp)
  · intro p hp t ht he
    have h1 := factor N p
    rw [he, factor] at h1
    have h2 := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    have h3 := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1
    omega
  · rintro ⟨q,r⟩ hx
    exact ⟨_,(reverse N q r hx).1,(reverse N q r hx).2⟩

theorem partition (N : ℕ) :
    (pairs N).card + (products N).card = (clean N).card := by
  have he : (clean N).filter (fun p => (N-p).Prime) = pairs N := by
    rw [← rough_pairs_eq]
    ext p
    simp only [clean, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.squarefree⟩,h.2⟩⟩
  rw [← he, ← switched_count]
  exact card_filter_add_card_filter_not _

end QuarterFifth.Switch
#print axioms QuarterFifth.Switch.partition

namespace QuarterFifth.Switch
open Filter
open scoped Classical

def inner (N : ℕ) := (range N).filter fun p => p.Prime ∧ N < 3*p ∧
  3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5

noncomputable def short (N : ℕ) := (inner N).filter fun p =>
  ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ N-p = q*r ∧ q^100 ≤ N^21

noncomputable def marked (N : ℕ) := (products N).filter fun x =>
  N < 3*(N-x.1*x.2) ∧ 3*(N-x.1*x.2) < 2*N ∧ x.2.Prime ∧ x.1^100 ≤ N^21

noncomputable def rest (N : ℕ) := products N \ marked N

theorem marked_le (N : ℕ) : (marked N).card ≤ (short N).card := by
  apply card_le_card_of_injOn (fun x : ℕ × ℕ => N-x.1*x.2)
  · rintro ⟨q,r⟩ hx
    obtain ⟨h,ha,hb,hr,hpow⟩ := mem_filter.mp hx
    obtain ⟨hh,_⟩ := reverse N q r h
    obtain ⟨hs,_⟩ := mem_filter.mp hh
    obtain ⟨hp,_⟩ := mem_filter.mp hs
    obtain ⟨hlt,hpr,_,_,hm,h5⟩ := mem_filter.mp hp
    simp only [products, mem_filter] at h
    obtain ⟨_,hq,_,hq',_,_,hu,_⟩ := h
    have hqr : q < r.minFac := hq'
    rw [hr.minFac_eq] at hqr
    apply mem_filter.mpr
    exact ⟨mem_filter.mpr ⟨hlt,hpr,ha,hb,hm,h5⟩,q,r,hq,hr,hqr.le,by change N-(N-q*r)=q*r; omega,hpow⟩
  · rintro ⟨q,r⟩ hx ⟨s,t⟩ hy h
    change N-q*r = N-s*t at h
    exact (reverse N q r (mem_filter.mp hx).1).2.symm.trans
      ((congrArg (splitAt N) h).trans (reverse N s t (mem_filter.mp hy).1).2)

theorem inner_le (N : ℕ) : (inner N).card ≤ (hits N).card := by
  apply card_le_card
  intro p hp
  obtain ⟨h,hp',hl,hu,hm,h5⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h,hp',by omega,by omega,hm,h5⟩

/-- The input is exactly the narrow-window inequality, not a wide-window hypothesis. -/
theorem after_switch (N : ℕ) (ht : 10 * (short N).card ≤ (inner N).card) :
    9 * (hits N).card ≤ 10 * ((pairs N).card + (rest N).card + (bad N).card) := by
  have h := partition N
  have hs : (clean N).card + (bad N).card = (hits N).card :=
    card_filter_add_card_filter_not _
  have hr : (rest N).card = (products N).card - (marked N).card :=
    card_sdiff_of_subset (filter_subset _ _)
  have := marked_le N
  have := inner_le N
  omega

/-- Conditional on the same statement as RoughSemiprimeJointTenth.
    No GRH modules are imported here. -/
def JointInput : Prop := ∃ n : ℕ, 4 ≤ n ∧ ∀ N ≥ n, Even N →
  10 * (short N).card ≤ (inner N).card

theorem residual_lower (hj : JointInput) :
    ∀ᶠ N : ℕ in atTop, Even N →
      1.45967 * theta N ≤ ((pairs N).card : ℝ) + (rest N).card := by
  obtain ⟨n,_,ht⟩ := hj
  filter_upwards [eventually_ge_atTop n, lower_decimal, negligible 0.000004 (by norm_num)]
    with N hn hc hb he
  have hs : 9 * ((hits N).card:ℝ) ≤
      10 * (((pairs N).card:ℝ) + (rest N).card + (bad N).card) := by
    exact_mod_cast after_switch N (ht N hn he)
  linarith only [hs, hc he, hb]

/-- Keep the actual inner support. A tenth of the entire half-window
    would debit the two outer strips without justification. -/
theorem sharp_budget (N : ℕ) (ht : 10 * (short N).card ≤ (inner N).card) :
    (hits N).card ≤ ((pairs N).card : ℝ) + (rest N).card + (bad N).card +
      (inner N).card / 10 := by
  have h := partition N
  have hs : (clean N).card + (bad N).card = (hits N).card :=
    card_filter_add_card_filter_not _
  have hr : (rest N).card = (products N).card - (marked N).card :=
    card_sdiff_of_subset (filter_subset _ _)
  have hm := marked_le N
  have hc : 10 * (hits N).card ≤
      10 * ((pairs N).card + (rest N).card + (bad N).card) + (inner N).card := by omega
  have hc' : 10 * ((hits N).card:ℝ) ≤
      10 * (((pairs N).card:ℝ) + (rest N).card + (bad N).card) + (inner N).card := by
    exact_mod_cast hc
  linarith

theorem sufficient (hj : JointInput) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ((rest N).card : ℝ) + (inner N).card / 10 + (0.90 + δ) * theta N ≤ (hits N).card →
      0.90 * theta N ≤ ((pairs N).card : ℝ) := by
  obtain ⟨n,_,ht⟩ := hj
  filter_upwards [eventually_ge_atTop n, negligible δ hd] with N hn hb he hr
  linarith only [sharp_budget N (ht N hn he), hr, hb]

end QuarterFifth.Switch
#print axioms QuarterFifth.Switch.after_switch
#print axioms QuarterFifth.Switch.residual_lower
#print axioms QuarterFifth.Switch.sharp_budget
#print axioms QuarterFifth.Switch.sufficient
