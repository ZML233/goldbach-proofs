import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Core

noncomputable section
namespace L4Edge
open Finset
open scoped Classical

variable {N n p q r : ℕ} {m : ℝ}

def Fits (N : ℕ) (m : ℝ) (n : ℕ) : Prop :=
  0 ≤ major N m n ∧ Support N m n (major N m n)

theorem zero_fits (h : major N m n = 0) : Fits N m n :=
  ⟨h.ge,Or.inl h.le⟩

theorem unit_high (hp : m ≤ expo N p) : unit N m p = 0 :=
  ite_eq_right (not_lt.mpr hp)

theorem unit_low (hp : expo N p < m) : unit N m p = 1 - rate m (expo N p) :=
  ite_eq_left hp

theorem part_low (n : ℕ) (hp : expo N p < m) : part N m n p = 0 :=
  ite_eq_right (not_le.mpr hp)

theorem charge_small (hp : expo N p < m) : charge N m p = 0 := ite_eq_left hp

theorem charge_two (hp : m ≤ expo N p) (h : ∃ q ∈ p.primeFactors, m ≤ expo N q) :
    charge N m p = 1/2 := by rw [charge,ite_eq_right (not_lt.mpr hp),ite_eq_left h]

theorem charge_prime (hp : p.Prime) (ha : m ≤ expo N p) : charge N m p = 1/2 :=
  charge_two ha ⟨p,hp.mem_primeFactors_self,ha⟩

theorem part_of_mul (k : ℕ) (hp : 0 < p) (ha : m ≤ expo N p) :
    part N m (k*p) p = charge N m k := by
  rw [part,ite_eq_left ha,Nat.mul_div_cancel _ hp]

theorem part_of_mul' (k : ℕ) (hp : 0 < p) (ha : m ≤ expo N p) :
    part N m (p*k) p = charge N m k := by rw [mul_comm,part_of_mul k hp ha]

theorem major_prime (h : Level N m) (hp : p.Prime) (ht : 1 - delta ≤ expo N p) :
    major N m p = 1 := by
  have ha : m ≤ expo N p := by unfold delta at ht; linarith [h.high]
  have hz : expo N 1 < m := by rw [expo_one]; linarith [h.low]
  have hr : Rough N m p := by
    rw [Rough,primeFac hp]
    simpa using (floor_lt h).le.trans ha
  have hh : part N m p p = 0 := by
    rw [part,ite_eq_left ha,Nat.div_self hp.pos,charge_small hz]
  rw [major,core,ite_eq_left hr,remain,primeFac hp,sum_singleton,sum_singleton,hh,unit_high ha]
  norm_num

theorem fits_pair (h : Level N m) (hp : p.Prime) (hq : q.Prime)
    (hle : p ≤ q) (hl : 1 - delta ≤ expo N (p*q)) (hc : Rough N m (p*q)) :
    Fits N m (p*q) := by
  have ht := expo_mono N hp.pos hle
  rw [expo_mul N hp.pos hq.pos] at hl
  have hq' : m ≤ expo N q := by unfold delta at hl; linarith [h.high]
  by_cases h₁ : expo N p < m
  · have hne : p ≠ q := by rintro rfl; exact h₁.not_ge hq'
    have eq : major N m (p*q) = rate m (expo N p) := by
      rw [major,core,ite_eq_left hc,remain,fac2 hp hq,sum_insert (by simpa using hne),
        sum_singleton,sum_insert (by simpa using hne),sum_singleton,part_low _ h₁,
        part_of_mul p hq.pos hq',charge_small h₁,unit_low h₁,unit_high hq']
      ring
    by_cases h₂ : pivot m ≤ expo N p
    · exact ⟨eq.ge.trans' (rate_nn _ _),Or.inr (Or.inr (Or.inl
        ⟨p,q,hp,hq,rfl,h₂,h₁,eq.le⟩))⟩
    exact zero_fits (eq.trans (rate_below h (le_of_not_ge h₂)))
  have h₁' := le_of_not_gt h₁
  by_cases he : p = q
  · subst q
    have eq : major N m (p*p) = 1/2 := by
      rw [major,core,ite_eq_left hc,remain,fac2 hp hp,insert_eq_of_mem (mem_singleton_self _),
        sum_singleton,sum_singleton,part_of_mul p hp.pos h₁',charge_prime hp h₁',unit_high h₁']
      norm_num
    exact ⟨by rw [eq];norm_num,Or.inr (Or.inr (Or.inr (Or.inr
      ⟨p,hp,(floor_lt h).le.trans h₁',by rw [sq],by rw [eq]; norm_num⟩)))⟩
  apply zero_fits
  rw [major,remain,fac2 hp hq,sum_insert (by simpa using he),sum_singleton,
    part_of_mul' q hp.pos h₁',part_of_mul p hq.pos hq',charge_prime hp h₁',charge_prime hq hq']
  ring

theorem small_triple (h : Level N m) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h₁ : p ≤ q) (h₂ : q ≤ r) (ha : floorExp m ≤ expo N p)
    (hl : 1 - delta ≤ expo N p + expo N q + expo N r) (hc : Rough N m (p*q*r))
    (h₃ : expo N r < m) : Fits N m (p*q*r) := by
  have hb := (expo_mono N hq.pos h₂).trans_lt h₃
  have hd := (expo_mono N hp.pos h₁).trans_lt hb
  have ht := rate_three h hl
  have eq : major N m (p*q*r) = 1 - ∑ x ∈ ({p,q,r} : Finset ℕ), unit N m x := by
    rw [major,core,ite_eq_left hc,remain,fac3 hp hq hr]
    have hs : ∑ x ∈ ({p,q,r} : Finset ℕ), part N m (p*q*r) x = 0 := by
      apply sum_eq_zero
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact part_low _ hd
      · exact part_low _ hb
      · exact part_low _ h₃
    rw [hs,sub_zero,mul_one]
  have hu := rate_le h hd.le
  have hv := rate_le h hb.le
  have hw := rate_le h h₃.le
  by_cases he : p = q
  · subst q
    rw [insert_eq_of_mem (mem_insert_self _ _)] at eq
    have ht' : 0 ≤ major N m (p*p*r) ∧ major N m (p*p*r) ≤ 5 := by
      by_cases her : p = r
      · subst r
        rw [insert_eq_of_mem (mem_singleton_self _),sum_singleton,unit_low hd] at eq
        constructor <;> linarith [rate_nn m (expo N p)]
      rw [sum_insert (by simpa using her),sum_singleton,unit_low hd,unit_low h₃] at eq
      constructor <;> linarith [rate_nn m (expo N r)]
    exact ⟨ht'.1,Or.inr (Or.inr (Or.inr (Or.inr
      ⟨p,hp,ha,by rw [sq];exact dvd_mul_right _ _,ht'.2⟩)))⟩
  by_cases he' : q = r
  · subst r
    rw [insert_eq_of_mem (mem_singleton_self q),sum_insert (by simpa using he),sum_singleton,
      unit_low hd,unit_low hb] at eq
    exact ⟨by linarith [rate_nn m (expo N p)],Or.inr (Or.inr (Or.inr (Or.inr
      ⟨q,hq,ha.trans (expo_mono N hp.pos h₁),by rw [sq,mul_assoc];exact dvd_mul_left _ _,
        by linarith⟩)))⟩
  have hne : p ≠ r := by omega
  rw [sum_insert (by simp [he,hne]),sum_insert (by simpa using he'),sum_singleton,
    unit_low hd,unit_low hb,unit_low h₃] at eq
  exact ⟨by linarith,Or.inr (Or.inr (Or.inr (Or.inl
    ⟨p,q,r,hp,hq,hr,rfl,h₁,h₂,ha,h₃,by linarith⟩)))⟩

theorem fits_triple (h : Level N m) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h₁ : p ≤ q) (h₂ : q ≤ r) (hl : 1 - delta ≤ expo N (p*q*r))
    (hu : expo N (p*q*r) ≤ 1) (hc : Rough N m (p*q*r)) :
    Fits N m (p*q*r) := by
  have ha := hc p (by rw [fac3 hp hq hr]; simp)
  have hb := ha.trans (expo_mono N hp.pos h₁)
  have hc' := hb.trans (expo_mono N hq.pos h₂)
  have hh := floor_gt h
  rw [expo_mul N (Nat.mul_pos hp.pos hq.pos) hr.pos,expo_mul N hp.pos hq.pos] at hl hu
  by_cases hx : expo N r < m
  · exact small_triple h hp hq hr h₁ h₂ ha hl hc hx
  have hr' := le_of_not_gt hx
  have hp' : expo N p < m := by
    linarith [h.low,expo_mono N hp.pos h₁,expo_mono N hq.pos h₂]
  have hpr : p ≠ r := by rintro rfl; exact hp'.not_ge hr'
  have hl₂ : m ≤ expo N (p*q) := by rw [expo_mul N hp.pos hq.pos]; linarith [h.high]
  by_cases hy : expo N q < m
  · have hc₂ : charge N m (p*q) = 1 := by
      rw [charge,ite_eq_right (not_lt.mpr hl₂),fac2 hp hq]
      simp [hp'.not_ge,hy.not_ge]
    have hqr : q ≠ r := by rintro rfl; exact hy.not_ge hr'
    apply zero_fits
    rw [major,remain,fac3 hp hq hr]
    have hs : ∑ x ∈ ({p,q,r} : Finset ℕ), part N m (p*q*r) x = 1 := by
      rw [sum_eq_single r,part_of_mul _ hr.pos hr',hc₂]
      · intro x hx hne
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl | he
        · exact part_low _ hp'
        · exact part_low _ hy
        · exact (hne he).elim
      · simp
    rw [hs,sub_self,mul_zero]
  have hq' := le_of_not_gt hy
  have hpq : p ≠ q := by rintro rfl; exact hp'.not_ge hq'
  have hc₂ : charge N m (p*q) = 1/2 :=
    charge_two hl₂ ⟨q,by rw [fac2 hp hq];simp,hq'⟩
  by_cases he : q = r
  · subst r
    have eq : major N m (p*q*q) = rate m (expo N p) / 2 := by
      rw [major,core,ite_eq_left hc,remain,fac3 hp hq hq,insert_eq_of_mem (mem_singleton_self q),
        sum_insert (by simpa using hpq),sum_singleton,sum_insert (by simpa using hpq),
        sum_singleton,part_low _ hp',part_of_mul _ hq.pos hq',hc₂,unit_low hp',unit_high hq']
      ring
    exact ⟨by linarith [rate_nn m (expo N p)],Or.inr (Or.inr (Or.inr (Or.inr
      ⟨q,hq,hb,by rw [sq,mul_assoc];exact dvd_mul_left _ _,by linarith [rate_le h hp'.le]⟩)))⟩
  have hc₃ : charge N m (p*r) = 1/2 :=
    charge_two (by rw [expo_mul N hp.pos hr.pos]; linarith [h.high])
      ⟨r,by rw [fac2 hp hr];simp,hr'⟩
  have hf : part N m (p*q*r) q = 1/2 := by
    rw [mul_right_comm p q r,part_of_mul _ hq.pos hq',hc₃]
  apply zero_fits
  rw [major,remain,fac3 hp hq hr,sum_insert (by simp [hpq,hpr]),sum_insert (by simpa using he),
    sum_singleton,hf,part_low _ hp',part_of_mul _ hr.pos hr',hc₂]
  ring

theorem expo_prod (N : ℕ) {l : List ℕ} (h : ∀ q ∈ l, 0 < q) :
    expo N l.prod = (l.map (expo N)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.forall_mem_cons.mp h
    rw [List.prod_cons,expo_mul N hp (List.prod_pos hl),ih hl,List.map_cons,List.sum_cons]

theorem expo_floor (h : Level N m) {l : List ℕ}
    (hf : ∀ p ∈ l, p.Prime ∧ floorExp m ≤ expo N p) :
    (l.length:ℝ) * 0.277 ≤ expo N l.prod := by
  rw [expo_prod N (fun p hp => (hf p hp).1.pos)]
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.forall_mem_cons.mp hf
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    linarith [hp.2,floor_gt h,ih hl]

theorem major_fits (h : Level N m) (hn : n < N) (hl : 1 - delta ≤ expo N n) :
    Fits N m n := by
  by_cases hc : Rough N m n
  · have h₀ := expo_pos (by norm_num [delta] : 0 < 1 - delta) hl
    have h₁ := Nat.zero_lt_of_lt h₀
    have hu := (expo_mono N h₁ hn.le).trans_eq (expo_N h.size)
    have hf (p) (hp : p ∈ n.primeFactorsList) : p.Prime ∧ floorExp m ≤ expo N p :=
      ⟨Nat.prime_of_mem_primeFactorsList hp,hc p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)⟩
    have he := Nat.prod_primeFactorsList h₁.ne'
    have hs := List.sortedLE_iff_pairwise.mp (Nat.primeFactorsList_sorted n)
    have hb := expo_floor h hf
    rw [he] at hb
    have hk : (n.primeFactorsList.length:ℝ) < 4 := by linarith
    have ht : n.primeFactorsList.length < 4 := by exact_mod_cast hk
    generalize n.primeFactorsList = l at hf hs ht he
    match l with
    | [] => simp at he;omega
    | [p] =>
      simp at he
      subst n
      have hp := (hf p (by simp)).1
      have hx := major_prime h hp hl
      exact ⟨by rw [hx]; norm_num,Or.inr (Or.inl ⟨hp,hx.le⟩)⟩
    | [p,q] =>
      simp at he hs
      subst n
      exact fits_pair h (hf p (by simp)).1 (hf q (by simp)).1 hs hl hc
    | [p,q,r] =>
      simp [← mul_assoc] at he
      simp at hs
      subst n
      exact fits_triple h (hf p (by simp)).1 (hf q (by simp)).1 (hf r (by simp)).1
        hs.1.1 hs.2 hl hu hc
    | _::_::_::_::_ => simp at ht; omega
  apply zero_fits
  rw [major,core,ite_eq_right hc,zero_mul]

theorem W_nn (h : Level N m) (hn : n < N) : 0 ≤ W N m n := by
  rw [W]
  split
  next ht => exact (major_fits h hn ht).1
  exact le_rfl

theorem W_prime (h : Level N m) (hp : p.Prime) (ht : 1 - delta ≤ expo N p) :
    W N m p = 1 := by rw [W,ite_eq_left ht,major_prime h hp ht]

theorem W_support (h : Level N m) (n : ℕ) (hn : n ∈ range N) : Support N m n (W N m n) := by
  rw [W]
  split
  next ht => exact (major_fits h (mem_range.mp hn) ht).2
  exact Or.inl le_rfl

end L4Edge
end
