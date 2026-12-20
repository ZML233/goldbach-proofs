import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Moments
import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Low.Colors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- The marks use the same odd-prime convention as WangS4.marks.
   The tail of each tuple loses at most three terms to distinctness. -/
noncomputable section
namespace L2c07.Ordered
open Finset Filter
open scoped Topology Classical

def window (N : ℕ) (w : Window) : Finset ℕ :=
  (range (N+1)).filter fun q => q.Prime ∧ Odd q ∧ ¬ q ∣ N ∧
    (N:ℝ)^w.1 ≤ q ∧ (q:ℝ) < (N:ℝ)^w.2

def windows (N : ℕ) (l : Box) := l.map (window N)

def phiW (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)
def price (v : List ℕ) := (v.map phiW).prod
def sumPrice (L : List (Finset ℕ)) := ∑ v ∈ tuples L, price v
def P (l : Box) (N : ℕ) := sumPrice (windows N l)
def vol (l : Box) : ℝ := (l.map fun w => Real.log (w.2/w.1)).prod
def hit (v : List ℕ) (m : ℕ) : ℝ := if ∀ p ∈ v, p ∣ m then 1 else 0

variable {N m p : ℕ} {l : Box}

theorem windows_bounded (N : ℕ) (l : Box) :
    ∀ s ∈ windows N l, ∀ q ∈ s, q ≤ N := by
  intro s hs q hq
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hs
  exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)

theorem mark_iff (he : Even N) (hp : p ∈ primeInputs N) (q : ℕ) (w : Window) :
    q ∈ sectionAt N (N-p) w ↔ q ∈ window N w ∧ q ∣ N-p := by
  obtain ⟨hp',hpr,hnd⟩ := mem_filter.mp hp
  have hlt := mem_range.mp hp'
  simp only [sectionAt,interval,window,mem_filter,mem_range,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hq,hd,_⟩,lo,hi⟩
    have hn : ¬ q ∣ N := by
      intro hn
      have h := Nat.dvd_sub hn hd
      rw [show N-(N-p) = p by omega] at h
      exact hnd ((Nat.prime_dvd_prime_iff_eq hq hpr).mp h ▸ hn)
    have hodd : Odd q := hq.odd_iff.mpr (lt_of_le_of_ne hq.two_le (by
      rintro rfl
      exact hn (even_iff_two_dvd.mp he)))
    have hs := Nat.le_of_dvd (by omega : 0 < N-p) hd
    exact ⟨⟨by omega,hq,hodd,hn,lo,hi⟩,hd⟩
  · rintro ⟨⟨_,hq,_,_,lo,hi⟩,hd⟩
    exact ⟨⟨hq,hd,by omega⟩,lo,hi⟩

theorem T_sum (he : Even N) (hp : p ∈ primeInputs N) (l : Box) :
    T l N (N-p) = ∑ v ∈ tuples (windows N l), hit v (N-p) := by
  have h : tuples (l.map (sectionAt N (N-p))) =
      (tuples (windows N l)).filter fun v => ∀ q ∈ v, q ∣ N-p := by
    ext v
    unfold windows
    rw [mem_filter]
    induction l generalizing v with
    | nil => cases v <;> simp [tuples]
    | cons w l ih =>
      cases v with
      | nil => simp [tuples]
      | cons q v =>
        simp only [List.map_cons,tuples_cons,mark_iff he hp,ih,List.forall_mem_cons]
        tauto
  simp only [T,h,hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem price_nonneg {v : List ℕ} (h : v ∈ tuples (windows N l)) : 0 ≤ price v := by
  unfold windows at h
  induction l generalizing v with
  | nil =>
    have : v = [] := by simpa [tuples] using h
    simp [price,this]
  | cons w l ih =>
    cases v with
    | nil => simp [price]
    | cons q v =>
      obtain ⟨h₁,_,h₃⟩ := tuples_cons.mp h
      have hq : (1:ℝ) ≤ q := by exact_mod_cast (mem_filter.mp h₁).2.1.pos
      exact mul_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr hq)) (ih h₃)

theorem P_nn (l : Box) (N : ℕ) : 0 ≤ P l N :=
  sum_nonneg fun _ hv => price_nonneg hv

def Safe (l : Box) : Prop := ∀ w ∈ l, 0.07 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 0.3328
theorem vol_nn (hl : Safe l) : 0 ≤ vol l := by
  induction l with
  | nil => simp [vol]
  | cons w l ih =>
    obtain ⟨ha,hb,_⟩ := hl w List.mem_cons_self
    exact mul_nonneg (Real.log_nonneg ((one_le_div (by linarith : 0 < w.1)).mpr hb.le))
      (ih fun t ht => hl t (List.mem_cons_of_mem _ ht))

def Mertens : Prop := ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 →
  Tendsto (fun N : ℕ => ∑ q ∈ window N (a,b), phiW q) atTop (𝓝 (Real.log (b/a)))

def marginal (N : ℕ) (w : Window) := ∑ q ∈ window N w, phiW q

theorem P_bounds (w : Window) (l : Box) (hN : 2 < (N:ℝ)^w.1) :
    (marginal N w - l.length * (1 / ((N:ℝ)^w.1-1))) * P l N ≤ P (w::l) N ∧
    P (w::l) N ≤ marginal N w * P l N := by
  let s := window N w
  let L := windows N l
  have hprice : P (w::l) N =
      ∑ v ∈ tuples L, (∑ p ∈ s \ v.toFinset, phiW p) * price v := by
    change (∑ v ∈ tuples (s::L), price v) = _
    rw [tuples_sum]
    simp only [sum_mul,price,List.map_cons,List.prod_cons]
  have hb (v : List ℕ) (hv : v ∈ tuples L) :
      marginal N w - l.length * (1 / ((N:ℝ)^w.1-1)) ≤ ∑ p ∈ s \ v.toFinset, phiW p := by
    have hlength : v.length = l.length := by
      simpa only [L,windows,List.length_map] using (tuples_iff.mp hv).2.length_eq
    have hcard : (s ∩ v.toFinset).card ≤ l.length :=
      (card_le_card inter_subset_right).trans ((List.toFinset_card_le v).trans_eq hlength)
    have h₀ : 0 ≤ 1 / ((N:ℝ)^w.1-1) := one_div_nonneg.mpr (by linarith)
    have hsmall : (∑ p ∈ s ∩ v.toFinset, phiW p) ≤
        l.length * (1 / ((N:ℝ)^w.1-1)) := by
      refine (sum_le_card_nsmul _ _ (1 / ((N:ℝ)^w.1-1)) (fun p hp => ?_)).trans ?_
      · exact one_div_le_one_div_of_le (by linarith : 0 < (N:ℝ)^w.1-1)
          (sub_le_sub (mem_filter.mp (mem_inter.mp hp).1).2.2.2.2.1 (le_refl _))
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) h₀
    have he := sum_inter_add_sum_sdiff s v.toFinset phiW
    change (∑ p ∈ s, phiW p) - _ ≤ _
    linarith
  rw [hprice]
  constructor
  · unfold P sumPrice
    rw [mul_sum]
    exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (hb v hv) (price_nonneg hv)
  · unfold P sumPrice
    rw [mul_sum]
    refine sum_le_sum fun v hv => mul_le_mul_of_nonneg_right ?_ (price_nonneg hv)
    refine sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ => ?_)
    apply one_div_nonneg.mpr
    have := (mem_filter.mp hp).2.2.2.2.1
    linarith

theorem P_tendsto (hm : Mertens) (hl : Safe l) : Tendsto (P l) atTop (𝓝 (vol l)) := by
  induction l with
  | nil =>
    have he : P [] = fun _ => (1:ℝ) := by
      funext N
      simp [P,sumPrice,windows,tuples,price]
    rw [he]
    simpa [vol] using (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ)))
  | cons w l ih =>
    obtain ⟨ha,hb,hc⟩ := hl w List.mem_cons_self
    have hw : 0 < w.1 := by linarith
    have h := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    have hs : Tendsto (fun N => marginal N w) atTop (𝓝 (Real.log (w.2/w.1))) :=
      hm w.1 w.2 hw hb.le (by linarith)
    have ht := (tendsto_rpow_atTop hw).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have ht' : Tendsto (fun N : ℕ => (N:ℝ)^w.1 - 1) atTop atTop := by
      simpa only [sub_eq_add_neg,Function.comp_def] using tendsto_atTop_add_const_right _ (-1) ht
    have he := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht'
    have hx := (hs.sub (he.const_mul (l.length : ℝ))).mul h
    rw [mul_zero,sub_zero] at hx
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hx (hs.mul h) ?_ ?_
    · filter_upwards [ht.eventually_gt_atTop 2] with N hN
      exact (P_bounds w l hN).1
    · filter_upwards [ht.eventually_gt_atTop 2] with N hN
      exact (P_bounds w l hN).2

end L2c07.Ordered
end
