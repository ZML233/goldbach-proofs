import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Algebra.Ring.Real
open Finset
set_option maxHeartbeats 3000000 in

theorem Conjectures.Goldbach.RoughSharpCriterionForSeveralFactorCapacities : (by
  classical
  exact
    ∀ k : ℕ, 2 ≤ k →
    let T := fun (m : ℕ) (D : ℝ) =>
      ∀ d ∈ m.divisors, 1 < d → (d:ℝ) * (d.minFac:ℝ)^(k-1) ≤ D
    (∀ (m : ℕ) (D : ℝ), 1 ≤ m → 1 ≤ D →
      (T m D ↔ (∀ B : Fin k → ℝ, (∀ i, 1 ≤ B i) → (∏ i, B i) = D →
        ∃ a : Fin k → ℕ, (∏ i, a i) = m ∧ ∀ i, 1 ≤ a i ∧ (a i:ℝ) ≤ B i))) ∧
    (∀ (r s : ℕ) (D E : ℝ), 1 ≤ r → 1 ≤ s → 1 ≤ D → 1 ≤ E →
      T r D → T s E → T (r*s) (max D ((r:ℝ)*E)))) := by
  classical
  intro k hk T
  have kp : 0 < k := by omega
  let _ : NeZero k := ⟨kp.ne'⟩
  have fit (m : ℕ) (hm : 1 ≤ m) (B : Fin k → ℝ) (bh : ∀ i, 1 ≤ B i)
      (ht : T m (∏ i, B i)) :
      ∃ a : Fin k → ℕ, (∏ i, a i) = m ∧ ∀ i, 1 ≤ a i ∧ (a i:ℝ) ≤ B i := by
    induction m using Nat.strong_induction_on generalizing B with
    | ind m ih =>
      by_cases h : m = 1
      · exact ⟨fun _ => 1,by simp [h],fun i => ⟨le_rfl,by simpa using bh i⟩⟩
      have nz : m ≠ 0 := by omega
      have hs : m.primeFactors.Nonempty :=
        ⟨_,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h,Nat.minFac_dvd m,nz⟩⟩
      obtain ⟨p,hp,top⟩ := m.primeFactors.exists_max_image id hs
      obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
      have ppos := pp.pos
      have pr : 0 < (p:ℝ) := by positivity
      have ex : ∃ i, (p:ℝ) ≤ B i := by
        by_contra! e
        have lt := prod_lt_prod_of_nonempty₀ (s := (univ : Finset (Fin k))) (f := B)
          (g := fun _ => (p:ℝ)) (fun i _ => lt_of_lt_of_le zero_lt_one (bh i))
          (fun i _ => e i) univ_nonempty
        have hh := ht p (Nat.mem_divisors.mpr ⟨dv,nz⟩) pp.one_lt
        rw [pp.minFac_eq, ← pow_succ', Nat.sub_add_cancel kp] at hh
        simp only [prod_const,card_univ,Fintype.card_fin] at lt
        exact (not_lt.mpr hh) lt
      obtain ⟨i,hi⟩ := ex
      let C := Function.update B i (B i / p)
      have ch : ∀ j, 1 ≤ C j := by
        intro j
        by_cases e : j = i
        · subst j
          simpa [C] using (one_le_div pr).mpr hi
        · simpa [C,e] using bh j
      have eq : (∏ j, C j) * (p:ℝ) = ∏ j, B j := by
        rw [← mul_prod_erase _ C (mem_univ i),← mul_prod_erase _ B (mem_univ i)]
        have aux : ∏ j ∈ univ.erase i, C j = ∏ j ∈ univ.erase i, B j :=
          prod_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
        rw [aux,show C i = B i / p from Function.update_self ..]
        field_simp
      have dd := Nat.div_mul_cancel dv
      have pm := Nat.div_pos (Nat.le_of_dvd hm dv) ppos
      have ct : T (m/p) (∏ j, C j) := by
        intro d hd h1
        have d0 := (Nat.mem_divisors.mp hd).1
        have d1 := d0.trans (Nat.div_dvd_of_dvd dv)
        have d2 : d*p ∣ m := (mul_dvd_mul d0 (dvd_refl p)).trans (dvd_of_eq dd)
        have q := Nat.minFac_prime (show d ≠ 1 by omega)
        have mn : d.minFac ≤ p := top _ (Nat.mem_primeFactors.mpr
          ⟨q,(Nat.minFac_dvd _).trans d1,nz⟩)
        have big : 1 < d*p := by nlinarith [pp.one_lt]
        have q' := Nat.minFac_prime (show d*p ≠ 1 by omega)
        have ml : d.minFac ≤ (d*p).minFac := by
          rcases q'.dvd_mul.mp (Nat.minFac_dvd (d*p)) with l|l
          · exact Nat.minFac_le_of_dvd q'.two_le l
          · exact mn.trans (le_of_eq (((Nat.dvd_prime pp).mp l).resolve_left q'.ne_one).symm)
        have j := ht (d*p) (Nat.mem_divisors.mpr ⟨d2,nz⟩) big
        apply le_of_mul_le_mul_right _ pr
        rw [eq, mul_right_comm,← Nat.cast_mul]
        exact le_trans (by gcongr) j
      obtain ⟨a,ha,ok⟩ := ih (m/p) (Nat.div_lt_self hm pp.one_lt) pm C ch ct
      let v := Function.update a i (a i * p)
      refine ⟨v,?_,?_⟩
      · have aux : ∏ j ∈ univ.erase i, v j = ∏ j ∈ univ.erase i, a j :=
          prod_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
        rw [← mul_prod_erase _ v (mem_univ i), aux, show v i = a i * p from Function.update_self ..,
          mul_right_comm, mul_prod_erase _ a (mem_univ i), ha,dd]
      · intro j
        have h := ok j
        by_cases e : j = i
        · subst j
          simp only [C,v,Function.update_self,Nat.cast_mul] at h ⊢
          exact ⟨Nat.mul_pos h.1 ppos,(le_div_iff₀ pr).mp h.2⟩
        · simpa [v,C,e] using h
  constructor
  · intro m D hm hD
    constructor
    · intro hh B bh be
      exact fit m hm B bh (be.symm ▸ hh)
    intro solve d hd h1
    let p : ℝ := d.minFac
    have pg : 1 < p := by unfold p; exact_mod_cast (Nat.minFac_prime (show d ≠ 1 by omega)).one_lt
    have dg : 1 < (d:ℝ) := by exact_mod_cast h1
    have dr : 0 < (d:ℝ) := by linarith
    by_contra! bad
    have hp : 1 < p^(k-1) := one_lt_pow₀ pg (by omega)
    have ex : ∃ y : ℝ, 1 ≤ y ∧ y ≤ D ∧ D/d < y ∧ y < p^(k-1) := by
      have lt : D/d < p^(k-1) := (div_lt_iff₀ dr).mpr (by rw [mul_comm]; exact bad)
      by_cases e : D/d < 1
      · exact ⟨1,le_rfl,hD,e,hp⟩
      have lt' : D/d < D := div_lt_self (by linarith) dg
      obtain ⟨y,lo,hi⟩ := exists_between (lt_min lt' lt)
      exact ⟨y,(le_of_not_gt e).trans lo.le, (lt_min_iff.mp hi).1.le,lo,(lt_min_iff.mp hi).2⟩
    obtain ⟨y,y1,yd,dy,yp⟩ := ex
    have cont : Continuous (fun x : ℝ => x^(k-1)) := continuous_id.pow _
    obtain ⟨c,⟨cl,cu⟩,eq⟩ := intermediate_value_Icc pg.le cont.continuousOn
      (show y ∈ Set.Icc ((1:ℝ)^(k-1)) (p^(k-1)) from ⟨by simpa using y1, yp.le⟩)
    change c^(k-1) = y at eq
    have cp : c < p := lt_of_pow_lt_pow_left₀ _ (by linarith) (eq.trans_lt yp)
    let i : Fin k := ⟨0,kp⟩
    let B := Function.update (fun _ : Fin k => c) i (D/y)
    have yp0 : 0 < y := by linarith
    have bh : ∀ j, 1 ≤ B j := by
      intro j
      by_cases h : j = i
      · subst j
        simpa [B] using (one_le_div yp0).mpr yd
      · simpa [B,h] using cl
    have be : (∏ j, B j) = D := by
      rw [← mul_prod_erase _ B (mem_univ i)]
      have aux : ∏ j ∈ univ.erase i, B j = ∏ _j ∈ univ.erase i, c :=
        prod_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
      rw [aux,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,eq,
        show B i = D/y from Function.update_self ..,div_mul_cancel₀ _ yp0.ne']
    obtain ⟨a,ha,ok⟩ := solve B bh be
    have co : d.Coprime (∏ j ∈ univ.erase i, a j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      have eqj : B j = c := Function.update_of_ne (mem_erase.mp hj).1 _ _
      apply Nat.coprime_of_dvd
      intro l hl ld la
      have le := (Nat.minFac_le_of_dvd hl.two_le ld).trans (Nat.le_of_dvd (ok j).1 la)
      exact not_lt.mpr (show p ≤ (a j:ℝ) by unfold p; exact_mod_cast le) ((ok j).2.trans_lt (eqj.trans_lt cp))
    have dv := (Nat.mem_divisors.mp hd).1
    rw [← ha,← mul_prod_erase _ a (mem_univ i)] at dv
    have le : (d:ℝ) ≤ (a i:ℝ) := by exact_mod_cast Nat.le_of_dvd (ok i).1 (co.dvd_of_dvd_mul_right dv)
    have hi := le.trans (ok i).2
    rw [show B i = D/y from Function.update_self ..] at hi
    linarith only [(le_div_iff₀ yp0).mp hi,(div_lt_iff₀ dr).mp dy]
  · intro r s D E hr hs _ hn t u d hd hd1
    obtain ⟨a,b,da,db,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
    have pa := Nat.pos_of_dvd_of_pos da hr
    have pb := Nat.pos_of_dvd_of_pos db hs
    by_cases h : b = 1
    · rw [h,mul_one] at hd1 ⊢
      exact le_max_of_le_left (t a (Nat.mem_divisors.mpr ⟨da,by omega⟩) hd1)
    have mp := Nat.minFac_le_of_dvd (n:=a*b) (Nat.minFac_prime h).two_le
      ((Nat.minFac_dvd b).trans (Nat.dvd_mul_left b a))
    have hle := u b (Nat.mem_divisors.mpr ⟨db,by omega⟩) (by omega)
    apply le_max_of_le_right
    rw [Nat.cast_mul,mul_assoc]
    have ar := Nat.le_of_dvd hr da
    have en : 0 ≤ E := by linarith
    calc
      _ ≤ (r:ℝ) * ((b:ℝ) * (b.minFac:ℝ)^(k-1)) := by gcongr
      _ ≤ _ := by gcongr
