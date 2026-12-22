import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
open Finset
set_option maxHeartbeats 2500000 in

theorem Conjectures.Goldbach.RoughFirstFailureOfADivisorDensityCondition : (by
  classical
  exact
    ∀ (k : ℕ) (Y : ℝ), 1 ≤ k → 1 ≤ Y →
    let D := fun t : ℕ =>
      ∀ a ∈ t.divisors, 1 < a → (a:ℝ) * (a.minFac:ℝ)^k ≤ Y * (t:ℝ)
    let R := fun d b : ℕ => 1 < b ∧ Y * (d:ℝ) < (b.minFac:ℝ)^k
    (∀ n : ℕ, 1 ≤ n → ∃! d : ℕ, d ∈ n.divisors ∧ D d ∧ (d = n ∨ R d (n/d))) ∧
    (∀ (X : ℕ) (W : ℕ → ℝ),
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n => Squarefree n ∧ ¬ D n), W n) =
      ∑ d ∈ (Finset.Icc 1 X).filter (fun d => Squarefree d ∧ D d),
        ∑ b ∈ (Finset.Icc 2 (X/d)).filter (fun b => Squarefree b ∧ R d b), W (d*b))) := by
  classical
  intro k Y _ hY D R
  have yn : 0 ≤ Y := by linarith
  have one : D 1 := by
    intro a ha h
    have h1 := Nat.le_of_dvd (by decide : 0 < 1) (Nat.mem_divisors.mp ha).1
    omega
  -- Every admissible divisor divides the last successful one.
  have dominates (d b e : ℕ) (hd : 0 < d) (r : R d b)
      (he : e ∣ d*b) (de : D e) : e ∣ d := by
    obtain ⟨x,a,hx,ha,rfl⟩ := Nat.dvd_mul.mp he
    have hb := r.1
    have pa := Nat.pos_of_dvd_of_pos ha (by omega : 0 < b)
    by_cases h : a = 1
    · simpa [h] using hx
    have px := Nat.pos_of_dvd_of_pos hx hd
    have hh := de a (Nat.mem_divisors.mpr ⟨Nat.dvd_mul_left _ _, by positivity⟩) (by omega)
    have ap : 0 < (a:ℝ) := by positivity
    have hm : b.minFac ≤ a.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime h).two_le ((Nat.minFac_dvd a).trans ha)
    have xd := Nat.le_of_dvd hd hx
    have hle : (b.minFac:ℝ)^k ≤ Y * (d:ℝ) := by
      calc
        _ ≤ (a.minFac:ℝ)^k := by gcongr
        _ ≤ Y * (x:ℝ) := by
          apply le_of_mul_le_mul_left _ ap
          push_cast at hh
          linarith only [hh]
        _ ≤ _ := by gcongr
    exact False.elim (not_lt.mpr hle r.2)
  have unique (n : ℕ) (hn : 1 ≤ n) :
      ∃! d : ℕ, d ∈ n.divisors ∧ D d ∧ (d = n ∨ R d (n/d)) := by
    let S := n.divisors.filter D
    have hs : S.Nonempty := ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,one⟩⟩
    obtain ⟨d,hd,hm⟩ := S.exists_max_image id hs
    obtain ⟨hdn,dd⟩ := mem_filter.mp hd
    have dv := (Nat.mem_divisors.mp hdn).1
    have pd := Nat.pos_of_dvd_of_pos dv hn
    have dn := Nat.mul_div_cancel' dv
    have step : d = n ∨ R d (n/d) := by
      by_cases e : d = n
      · exact Or.inl e
      have hb : 1 < n/d := by
        by_contra! h
        have t : n/d = 1 := le_antisymm h (Nat.div_pos (Nat.le_of_dvd hn dv) pd)
        rw [t,mul_one] at dn
        exact e dn
      refine Or.inr ⟨hb,?_⟩
      let p := (n/d).minFac
      have pp : p.Prime := Nat.minFac_prime (by omega)
      by_contra! bad
      have dp : d*p ∣ n := (Nat.mul_dvd_mul_left d (Nat.minFac_dvd (n/d))).trans (dvd_of_eq dn)
      have grow : D (d*p) := by
        intro a ha ha1
        obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp ha).1
        have px := Nat.pos_of_dvd_of_pos hx pd
        rcases (Nat.dvd_prime pp).mp hy with t|t <;> subst y
        · rw [mul_one] at ha1 ⊢
          apply (dd x (Nat.mem_divisors.mpr ⟨hx,pd.ne'⟩) ha1).trans
          have hl := Nat.le_of_dvd (Nat.mul_pos pd pp.pos) (Nat.dvd_mul_right d p)
          gcongr
        · by_cases t : x = 1
          · rw [t,one_mul,pp.minFac_eq,Nat.cast_mul]
            change (p:ℝ)^k ≤ Y * (d:ℝ) at bad
            nlinarith [mul_le_mul_of_nonneg_left bad (Nat.cast_nonneg (α:=ℝ) p)]
          have hh := dd x (Nat.mem_divisors.mpr ⟨hx,pd.ne'⟩) (by omega)
          have hle := Nat.minFac_le_of_dvd (n:=x*p) (Nat.minFac_prime t).two_le
            ((Nat.minFac_dvd x).trans (Nat.dvd_mul_right _ _))
          push_cast
          calc
            _ ≤ (x:ℝ) * (p:ℝ) * (x.minFac:ℝ)^k := by gcongr
            _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) p)]
      have hle : d * p ≤ d := hm _ (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dp,by omega⟩,grow⟩)
      exact (not_lt.mpr hle) (by simpa using Nat.mul_lt_mul_of_pos_left pp.one_lt pd)
    refine ⟨d,⟨hdn,dd,step⟩,?_⟩
    rintro e ⟨he,de,ee⟩
    have ed := (Nat.mem_divisors.mp he).1
    have pe := Nat.pos_of_dvd_of_pos ed hn
    have hle : e ≤ d := hm e (mem_filter.mpr ⟨he,de⟩)
    apply le_antisymm hle
    rcases ee with rfl|r
    · exact Nat.le_of_dvd hn dv
    exact Nat.le_of_dvd pe (dominates e (n/e) d pe r (by rwa [Nat.mul_div_cancel' ed]) dd)
  refine ⟨unique,?_⟩
  intro X W
  symm
  rw [sum_sigma']
  refine sum_bij (fun z _ => z.1 * z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,b⟩ hz
    obtain ⟨hd,hb⟩ := mem_sigma.mp hz
    obtain ⟨id,sd,dd⟩ := mem_filter.mp hd
    obtain ⟨ib,sb,r⟩ := mem_filter.mp hb
    obtain ⟨pd,dx⟩ := mem_Icc.mp id
    obtain ⟨pb,bx⟩ := mem_Icc.mp ib
    have db : d*b ≤ X := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le pd).mp bx
    have co : d.Coprime b := by
      apply Nat.coprime_of_dvd
      intro p hp hdv hbv
      have low := Nat.minFac_le_of_dvd hp.two_le hbv
      have hh := dd p (Nat.mem_divisors.mpr ⟨hdv,by omega⟩) hp.one_lt
      rw [hp.minFac_eq] at hh
      have bound : (b.minFac:ℝ)^k ≤ (p:ℝ)^k := by gcongr
      have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      exact not_lt.mpr (bound.trans ((le_mul_of_one_le_left (by positivity) h1).trans hh)) r.2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pd (by omega),db⟩,
      (Nat.squarefree_mul co).mpr ⟨sd,sb⟩,?_⟩
    intro h
    have hle := Nat.le_of_dvd pd (dominates d b (d*b) pd r dvd_rfl h)
    exact not_lt.mpr hle (by simpa using Nat.mul_lt_mul_of_pos_left r.1 pd)
  · rintro ⟨d,b⟩ hz ⟨e,c⟩ hw eq
    obtain ⟨hd,hb⟩ := mem_sigma.mp hz
    obtain ⟨he,hc⟩ := mem_sigma.mp hw
    have pd := (mem_Icc.mp (mem_filter.mp hd).1).1
    have pe := (mem_Icc.mp (mem_filter.mp he).1).1
    change d*b = e*c at eq
    have de := dominates e c d pe (mem_filter.mp hc).2.2 (eq ▸ Nat.dvd_mul_right _ _) (mem_filter.mp hd).2.2
    have ed := dominates d b e pd (mem_filter.mp hb).2.2 (eq.symm ▸ Nat.dvd_mul_right _ _) (mem_filter.mp he).2.2
    have h := Nat.dvd_antisymm de ed
    subst e
    rw [Nat.eq_of_mul_eq_mul_left pd eq]
  · intro n hn
    obtain ⟨i,sn,dn⟩ := mem_filter.mp hn
    obtain ⟨pn,nx⟩ := mem_Icc.mp i
    obtain ⟨d,⟨hd,dd,dr⟩,_⟩ := unique n pn
    have dv := (Nat.mem_divisors.mp hd).1
    have pd := Nat.pos_of_dvd_of_pos dv pn
    have eq := Nat.mul_div_cancel' dv
    rcases dr with rfl|r
    · exact (dn dd).elim
    have sf : Squarefree (d*(n/d)) := by rw [eq]; exact sn
    obtain ⟨_,sd,sb⟩ := Nat.squarefree_mul_iff.mp sf
    refine ⟨⟨d,n/d⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pd,(Nat.le_of_dvd pn dv).trans nx⟩,sd,dd⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨r.1,Nat.div_le_div_right nx⟩,sb,r⟩⟩,eq⟩
