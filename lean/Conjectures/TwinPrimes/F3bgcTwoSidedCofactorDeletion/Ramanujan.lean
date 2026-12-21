import Conjectures.TwinPrimes.F3bgcTwoSidedCofactorDeletion.Basic

/-
SPDX-License-Identifier: Apache-2.0
Polynomial Dirichlet convolution and the finite functional equation
of the Ramanujan coefficients away from a denominator.
-/
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate

namespace Cofactor
open FlatThree

variable {n a b m k s : ℕ} {x y : ℤ} {A B P Q N X₀ d g f : R}

def allM (n : ℕ) := (V (n+1)).filter Monic

theorem all_mem : P ∈ allM n ↔ P.Monic ∧ P.natDegree ≤ n := by
  rw [allM,mem_filter]
  exact ⟨fun h => ⟨h.2,Nat.le_of_lt_succ (vLt h.1 h.2.ne_zero)⟩,fun h => ⟨vOfLe h.2,h.1⟩⟩

def grade (x : ℤ) := if 0 ≤ x then M x.toNat else ∅

theorem gr_mem : P ∈ grade x ↔ P.Monic ∧ (P.natDegree:ℤ) = x := by
  by_cases h : 0 ≤ x
  · rw [grade,ite_eq_left h,mMem]; exact and_congr_right fun _ => by omega
  rw [grade,ite_eq_right h]
  simp only [notMem_empty,false_iff]
  rintro ⟨_,hh⟩;omega

theorem gr_zero (hx : x < 0) : grade x = ∅ := ite_eq_right (by omega)
theorem gr_nat (a : ℕ) : grade a = M a := by simp [grade]
theorem gr_le (h : (P.natDegree:ℤ) ≤ x) (hm : P.Monic) : P ∈ allM x.toNat :=
  all_mem.mpr ⟨hm,by omega⟩

theorem gr_mul (hp : P ∈ grade x) (hq : Q ∈ grade y) : P*Q ∈ grade (x+y) := by
  obtain ⟨hp,hx⟩ := gr_mem.mp hp
  obtain ⟨hq,hy⟩ := gr_mem.mp hq
  exact gr_mem.mpr ⟨hp.mul hq,by rw [hp.natDegree_mul hq];omega⟩

theorem div_comp (hp : P.Monic) (ha : A ∈ divs P) :
    P/A ∈ divs P ∧ A*(P/A) = P ∧
      A.natDegree + (P/A).natDegree = P.natDegree ∧ P/(P/A) = A := by
  obtain ⟨hm,hd⟩ := (div_mem hp.ne_zero).mp ha
  obtain ⟨h₁,h₂,h₃⟩ := mon_div hp hm hd
  exact ⟨(div_mem hp.ne_zero).mpr ⟨h₁,A,h₂.symm.trans (mul_comm _ _)⟩,h₂,h₃,div_div hp hm hd⟩

theorem div_mul_cancel (h : A.Monic) (B : R) : A*B/A = B :=
  (EuclideanDomain.eq_div_of_mul_eq_left h.ne_zero (mul_comm B A)).symm

theorem div_flip (hp : P.Monic) (w : R → ℂ) :
    ∑ A ∈ divs P, w (P/A) = ∑ A ∈ divs P, w A :=
  sum_bij' (fun A _ => P/A) (fun A _ => P/A)
    (fun _ h => (div_comp hp h).1) (fun _ h => (div_comp hp h).1)
    (fun _ h => (div_comp hp h).2.2.2) (fun _ h => (div_comp hp h).2.2.2) (fun _ _ => rfl)

theorem dgrade_sum (hx : x ≤ n) (w : R → R → ℂ) :
    ∑ P ∈ grade x, ∑ A ∈ divs P, w A (P/A) =
      ∑ A ∈ allM n, ∑ B ∈ grade (x-A.natDegree), w A B := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.2,p.1/p.2⟩) (fun z _ => ⟨z.1*z.2,z.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨P,A⟩ h
    obtain ⟨hp,ha⟩ := mem_sigma.mp h
    obtain ⟨hm,hd⟩ := gr_mem.mp hp
    obtain ⟨hd',_,h',_⟩ := div_comp hm ha
    exact mem_sigma.mpr ⟨all_mem.mpr ⟨((div_mem hm.ne_zero).mp ha).1,by dsimp at *; omega⟩,
      gr_mem.mpr ⟨((div_mem hm.ne_zero).mp hd').1,by dsimp at *; omega⟩⟩
  · rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    obtain ⟨hm,_⟩ := all_mem.mp ha
    obtain ⟨hm',hd⟩ := gr_mem.mp hb
    have hh := hm.mul hm'
    exact mem_sigma.mpr ⟨gr_mem.mpr ⟨hh,by dsimp at *; rw [hm.natDegree_mul hm'];omega⟩,
      (div_mem hh.ne_zero).mpr ⟨hm,dvd_mul_right _ _⟩⟩
  · rintro ⟨P,A⟩ h
    obtain ⟨hp,ha⟩ := mem_sigma.mp h
    simp only [(div_comp (gr_mem.mp hp).1 ha).2.1]
  · rintro ⟨A,B⟩ h
    have hm := (all_mem.mp (mem_sigma.mp h).1).1
    simp only [div_mul_cancel hm]
  · exact fun _ _ => rfl

theorem deg_pairs (n : ℕ) (w : R → R → ℂ) :
    ∑ P ∈ M n, ∑ A ∈ divs P, w A (P/A) =
      ∑ i ∈ range (n+1), ∑ A ∈ M i, ∑ B ∈ M (n-i), w A B := by
  rw [← gr_nat,dgrade_sum (n := n) le_rfl]
  have he : ∀ A ∈ allM n, A.natDegree ∈ range (n+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (all_mem.mp h).2)
  rw [← sum_fiberwise_of_maps_to he]
  refine sum_congr rfl fun i hi => ?_
  have hil := Nat.le_of_lt_succ (mem_range.mp hi)
  have hset : ((allM n).filter fun A => A.natDegree = i) = M i := by
    ext A
    rw [mem_filter,all_mem,mMem]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans hil⟩,h.2⟩⟩
  rw [hset]
  exact sum_congr rfl fun A hA => by rw [(mMem.mp hA).2,← Nat.cast_sub hil,gr_nat]

def con (u v : R → ℂ) (P : R) := ∑ A ∈ divs P, u A * v (P/A)

theorem con_eq (hp : P.Monic) {u v u' v' : R → ℂ}
    (hu : ∀ A : R, A.Monic → u A = u' A) (hv : ∀ A : R, A.Monic → v A = v' A) :
    con u v P = con u' v' P := by
  refine sum_congr rfl fun A ha => ?_
  rw [hu _ ((div_mem hp.ne_zero).mp ha).1,
      hv _ ((div_mem hp.ne_zero).mp (div_comp hp ha).1).1]

theorem con_comm (hp : P.Monic) (u v : R → ℂ) : con u v P = con v u P := by
  unfold con
  rw [← div_flip hp (fun A => v A * u (P/A))]
  exact sum_congr rfl fun A ha => by rw [(div_comp hp ha).2.2.2,mul_comm]

theorem con_assoc (hp : P.Monic) (u v w : R → ℂ) :
    con (con u v) w P = con u (con v w) P := by
  have fwd {A d : R} (ha : A ∈ divs P) (hd : d ∈ divs A) :
      d ∈ divs P ∧ A/d ∈ divs (P/d) ∧ (P/d)/(A/d) = P/A := by
    obtain ⟨hm,hap⟩ := (div_mem hp.ne_zero).mp ha
    obtain ⟨hdm,hda⟩ := (div_mem hm.ne_zero).mp hd
    have hdp := (div_mem hp.ne_zero).mpr ⟨hdm,hda.trans hap⟩
    obtain ⟨h₁,h₂,_⟩ := mon_div hm hdm hda
    have he : A/d*(P/A) = P/d := by
      apply mul_left_cancel₀ hdm.ne_zero
      rw [← mul_assoc,h₂,(div_comp hp ha).2.1,(div_comp hp hdp).2.1]
    have hn := ((div_mem hp.ne_zero).mp (div_comp hp hdp).1).1.ne_zero
    exact ⟨hdp,(div_mem hn).mpr ⟨h₁,_,he.symm⟩,by rw [← he,div_mul_cancel h₁]⟩
  have rev {d b : R} (hd : d ∈ divs P) (hb : b ∈ divs (P/d)) :
      d*b ∈ divs P ∧ d ∈ divs (d*b) := by
    have hm := ((div_mem hp.ne_zero).mp hd).1
    have hn := ((div_mem hp.ne_zero).mp (div_comp hp hd).1).1
    obtain ⟨h₁,h₂⟩ := (div_mem hn.ne_zero).mp hb
    exact ⟨(div_mem hp.ne_zero).mpr ⟨hm.mul h₁,(div_comp hp hd).2.1 ▸ mul_dvd_mul_left d h₂⟩,
      (div_mem (hm.mul h₁).ne_zero).mpr ⟨hm,dvd_mul_right _ _⟩⟩
  simp only [con,sum_mul,mul_sum,sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.2,z.1/z.2⟩) (fun z _ => ⟨z.1*z.2,z.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hz
    exact mem_sigma.mpr ⟨(fwd h₁ h₂).1,(fwd h₁ h₂).2.1⟩
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hz
    exact mem_sigma.mpr (rev h₁ h₂)
  · rintro ⟨A,d⟩ hz
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hz
    have hm := ((div_mem hp.ne_zero).mp h₁).1
    simp only [(div_comp hm h₂).2.1]
  · rintro ⟨d,b⟩ hz
    have hm := ((div_mem hp.ne_zero).mp (mem_sigma.mp hz).1).1
    simp only [div_mul_cancel hm]
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hz
    dsimp
    rw [(fwd h₁ h₂).2.2,mul_assoc]

def uni (P : R) : ℂ := if P = 1 then 1 else 0
def mob (P : R) : ℂ := mu P
def sm (Q P : R) : ℂ := if supported Q P then 1 else 0
def cp (Q P : R) : ℂ := if IsCoprime Q P then 1 else 0

theorem con_uni (hp : P.Monic) (u : R → ℂ) : con uni u P = u P := by
  have hh : (1:R) ∈ divs P := (div_mem hp.ne_zero).mpr ⟨monic_one,one_dvd _⟩
  rw [con,sum_eq_single_of_mem 1 hh]
  · simp [uni]
  exact fun A _ h => by simp [uni,h]

theorem con_mob (hp : P.Monic) : con mob 1 P = uni P := by
  simp only [con,mob,Pi.one_apply,mul_one,← Complex.ofReal_sum,mu_divs hp,uni]
  split <;> simp

theorem sup_dvd {Q P x : R} (h : supported Q P) (hd : x ∣ P) : supported Q x :=
  let ⟨i,hi⟩ := h; ⟨i,hd.trans hi⟩

theorem sup_unique {u v : R} (_hp : P.Monic) (ha : A.Monic) (hu : u.Monic)
    (hs : supported Q A) (hc : IsCoprime Q B) (he : P = A*B)
    (ht : supported Q u) (hd : IsCoprime Q v) (he' : P = u*v) : A = u := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  have hA : A ∣ u*v := he.symm.trans he' ▸ dvd_mul_right _ _
  have hu' : u ∣ A*B := he'.symm.trans he ▸ dvd_mul_right _ _
  exact monic_eq ha hu ((hd.pow_left.of_isCoprime_of_dvd_left hi).dvd_of_dvd_mul_right hA)
    ((hc.pow_left.of_isCoprime_of_dvd_left hj).dvd_of_dvd_mul_right hu')

theorem con_sm_cp (hq : Q.Monic) (hp : P.Monic) : con (sm Q) (cp Q) P = 1 := by
  obtain ⟨u,v,hu,hv,hs,hc,rfl⟩ := supported_part hq hp
  have hm : u ∈ divs (u*v) := (div_mem hp.ne_zero).mpr ⟨hu,dvd_mul_right _ _⟩
  rw [con,sum_eq_single_of_mem u hm,sm,cp,div_mul_cancel hu,ite_eq_left hs,ite_eq_left hc,one_mul]
  intro A ha hne
  have hd := ((div_mem hp.ne_zero).mp ha).1
  unfold sm cp
  split_ifs with hx hy <;> simp
  exact (hne (sup_unique hp hd hu hx hy (div_comp hp ha).2.1.symm hs hc rfl)).elim

theorem con_coprime (hp : P.Monic) (Q : R) (u v : R → ℂ) :
    con (cp Q*u) (cp Q*v) P = cp Q P * con u v P := by
  rw [con,con,mul_sum]
  refine sum_congr rfl fun A ha => ?_
  simp only [Pi.mul_apply,cp]
  have he : IsCoprime Q P ↔ IsCoprime Q A ∧ IsCoprime Q (P/A) :=
    (congrArg (IsCoprime Q) (div_comp hp ha).2.1.symm).to_iff.trans cop_iff
  simp only [he]; split_ifs <;> simp_all

theorem sm_mul (Q A B : R) : supported Q (A*B) ↔ supported Q A ∧ supported Q B := by
  refine ⟨fun h => ⟨sup_dvd h (dvd_mul_right _ _),sup_dvd h (dvd_mul_left _ _)⟩,?_⟩
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  exact ⟨i+j,by rw [pow_add]; exact mul_dvd_mul hi hj⟩

theorem sm_mob (hp : P.Monic) (Q : R) : con (sm Q*mob) (sm Q) P = uni P := by
  have he : con (sm Q*mob) (sm Q) P = sm Q P * con mob 1 P := by
    rw [con,con,mul_sum]
    refine sum_congr rfl fun A ha => ?_
    have hh : supported Q P ↔ supported Q A ∧ supported Q (P/A) :=
      (congrArg (supported Q) (div_comp hp ha).2.1.symm).to_iff.trans (sm_mul Q A _)
    simp only [Pi.mul_apply,sm,Pi.one_apply,hh]
    split_ifs <;> simp_all
  rw [he,con_mob hp]
  by_cases h : P = 1
  · have hh : supported Q 1 := ⟨0,one_dvd _⟩
    simp [sm,h,hh]
  simp [uni,h]

theorem con_inverse (hp : P.Monic) (u : R → ℂ) : con mob (con 1 u) P = u P := by
  rw [← con_assoc hp,← con_uni hp u]
  exact con_eq hp (fun _ h => con_mob h) (fun _ _ => rfl)

theorem mob_cp (hq : Q.Monic) (hp : P.Monic) : con mob (cp Q) P = sm Q P * mob P := by
  have he (M : R) (hm : M.Monic) : con (sm Q*mob) 1 M = cp Q M := by
    calc
      _ = con (sm Q*mob) (con (sm Q) (cp Q)) M := con_eq hm (fun _ _ => rfl)
        (fun _ h => (con_sm_cp hq h).symm)
      _ = con uni (cp Q) M := by
        rw [← con_assoc hm]
        exact con_eq hm (fun _ h => sm_mob h Q) (fun _ _ => rfl)
      _ = _ := con_uni hm _
  calc
    _ = con mob (con 1 (sm Q*mob)) P := con_eq hp (fun _ _ => rfl)
      (fun _ h => (he _ h).symm.trans (con_comm h _ _))
    _ = _ := con_inverse hp _

def cf (u : R → ℂ) (x : ℤ) := (q (-x):ℂ) * ∑ P ∈ grade x, u P
def dif (F : ℤ → ℂ) (x : ℤ) := F x - F (x-1)

theorem cf_nat (u : R → ℂ) (n : ℕ) : cf u n = (q (-(n:ℤ)):ℂ) * ∑ P ∈ M n, u P := by
  rw [cf,gr_nat]

theorem cf_neg (u : R → ℂ) (h : x < 0) : cf u x = 0 := by rw [cf,gr_zero h,sum_empty,mul_zero]

theorem cf_congr {u v : R → ℂ} (e : ∀ P : R, P.Monic → u P = v P) (x : ℤ) :
    cf u x = cf v x := by
  rw [cf,cf,sum_congr rfl (fun P hp => e P (gr_mem.mp hp).1)]

theorem cf_one (x : ℤ) : cf 1 x = if 0 ≤ x then 1 else 0 := by
  by_cases h : 0 ≤ x
  · rw [ite_eq_left h,← Int.toNat_of_nonneg h,cf_nat]
    simp only [Pi.one_apply,sum_const,nsmul_one,mCard,Nat.cast_pow,Nat.cast_ofNat,
      ← cqnat,← Complex.ofReal_mul,qm,neg_add_cancel,qzero,Complex.ofReal_one]
  exact (cf_neg _ (by omega)).trans (ite_eq_right h).symm

theorem cf_con (hx : x ≤ n) (u v : R → ℂ) :
    cf (con u v) x = ∑ A ∈ allM n, (q (-(A.natDegree:ℤ)):ℂ)*u A*cf v (x-A.natDegree) := by
  rw [cf]
  unfold con
  rw [dgrade_sum hx (fun A B => u A*v B),mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [cf,← mul_sum]
  have he : (q (-x):ℂ) = (q (-(A.natDegree:ℤ)):ℂ)*(q (-(x-A.natDegree)):ℂ) := by
    rw [← Complex.ofReal_mul,qm,show -(A.natDegree:ℤ)+ -(x-A.natDegree) = -x by omega]
  rw [he]
  ring

theorem cf_diff (u : R → ℂ) (x : ℤ) : dif (cf (con 1 u)) x = cf u x := by
  have hx : x ≤ (x.toNat:ℤ) := by omega
  have hg : grade x = (allM x.toNat).filter (fun P => (P.natDegree:ℤ)=x) := by
    ext P; rw [gr_mem,mem_filter,all_mem]; grind
  have he := cf_congr (u := con 1 u) (v := con u 1) (fun _ h => con_comm h 1 u)
  rw [dif,he,he,cf_con hx,cf_con (show x-1 ≤ (x.toNat:ℤ) by omega),← sum_sub_distrib]
  conv_rhs => rw [cf,hg,sum_filter,mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [cf_one,cf_one]
  rcases lt_trichotomy (A.natDegree:ℤ) x with h|h|h
  · rw [ite_eq_right h.ne,ite_eq_left (show 0 ≤ x-A.natDegree by omega),
      ite_eq_left (show 0 ≤ x-1-A.natDegree by omega)]
    ring
  · rw [ite_eq_left h,ite_eq_left (show 0 ≤ x-A.natDegree by omega),
      ite_eq_right (show ¬ 0 ≤ x-1-A.natDegree by omega),h]
    ring
  rw [ite_eq_right h.ne',ite_eq_right (show ¬ 0 ≤ x-A.natDegree by omega),
    ite_eq_right (show ¬ 0 ≤ x-1-A.natDegree by omega)]
  ring

theorem cf_mob (u : R → ℂ) (x : ℤ) : cf (con mob u) x = dif (cf u) x := by
  have he : cf (con 1 (con mob u)) = cf u := by
    funext y
    exact cf_congr (fun P hp => by
      rw [← con_assoc hp]
      exact (con_eq hp (fun _ h => (con_comm h 1 mob).trans (con_mob h)) (fun _ _ => rfl)).trans (con_uni hp u)) y
  rw [← cf_diff (con mob u) x,he]

/- Completion with all and with primitive numerators. -/
def ram (N P : R) : ℂ := ∑ z ∈ U P, ψ P (N*z)
def full (N P : R) : ℂ := ∑ z ∈ V P.natDegree, ψ P (N*z)

theorem gcd_scale (hp : P.Monic) (hd : d ∈ divs P) (hc : IsCoprime g (P/d)) :
    GCDMonoid.gcd (d*g) P = d := by
  obtain ⟨hm,hp'⟩ := (div_mem hp.ne_zero).mp hd
  refine monic_eq (EEFR.gcd_monic_right hp.ne_zero) hm ?_ (dvd_gcd (dvd_mul_right d g) hp')
  obtain ⟨x,y,hxy⟩ := hc
  have he : x*(d*g) + y*P = d := by
    linear_combination d*hxy - y*(div_comp hp hd).2.1
  conv_rhs => rw [← he]
  exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left (d*g) P) x) (dvd_mul_of_dvd_right (gcd_dvd_right (d*g) P) y)

theorem vscale (hd : d.Monic) (h : A.Monic) (hg : g ∈ V A.natDegree) :
    d*g ∈ V (d*A).natDegree := by
  rw [hd.natDegree_mul h]
  exact vMul le_rfl hg le_rfl

theorem scale_slots (hp : P.Monic) (w : R → ℂ) :
    ∑ d ∈ divs P, ∑ z ∈ U (P/d), w (d*z) = ∑ x ∈ V P.natDegree, w x := by
  rw [sum_sigma']
  refine sum_bij (fun z _ => z.1*z.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d,z⟩ h
    obtain ⟨hd,hz⟩ := mem_sigma.mp h
    have hm := ((div_mem hp.ne_zero).mp hd).1
    have he := ((div_mem hp.ne_zero).mp (div_comp hp hd).1).1
    have hl := vscale hm he (uMem.mp hz).1
    rw [(div_comp hp hd).2.1] at hl
    exact hl
  · rintro ⟨d,z⟩ h ⟨d',z'⟩ h' he
    obtain ⟨hd,hz⟩ := mem_sigma.mp h
    obtain ⟨hd',hz'⟩ := mem_sigma.mp h'
    change d*z = d'*z' at he
    have hdd : d = d' := by
      exact (gcd_scale hp hd (uMem.mp hz).2).symm.trans ((congrArg (fun a => GCDMonoid.gcd a P) he).trans (gcd_scale hp hd' (uMem.mp hz').2))
    subst d'
    have hz₀ := mul_left_cancel₀ ((div_mem hp.ne_zero).mp hd).1.ne_zero he
    subst z'
    rfl
  intro x hx
  let d := GCDMonoid.gcd x P
  have hm : d.Monic := EEFR.gcd_monic_right hp.ne_zero
  have hd : d ∈ divs P := (div_mem hp.ne_zero).mpr ⟨hm,gcd_dvd_right _ _⟩
  have he : d*(x/d) = x := EuclideanDomain.mul_div_cancel' hm.ne_zero (gcd_dvd_left _ _)
  refine ⟨⟨d,x/d⟩,mem_sigma.mpr ⟨hd,uMem.mpr ⟨?_,isCoprime_div_gcd_div_gcd hp.ne_zero⟩⟩,he⟩
  change x/d ∈ V (P/d).natDegree
  by_cases hz : x/d = 0
  · exact hz.symm ▸ vZero _
  have hh := (div_comp hp hd).2.2.1
  have hv : (d*(x/d)).natDegree < P.natDegree := vLt (he.symm ▸ hx) (mul_ne_zero hm.ne_zero hz)
  rw [natDegree_mul hm.ne_zero hz] at hv
  exact vIff.mpr (.inr (by omega))

theorem full_ram (hp : P.Monic) (N : R) : full N P = con 1 (ram N) P := by
  rw [full,← scale_slots hp,con]
  refine sum_congr rfl fun d hd => ?_
  rw [Pi.one_apply,one_mul,ram]
  obtain ⟨hm,_⟩ := (div_mem hp.ne_zero).mp hd
  obtain ⟨ha,he,_⟩ := div_comp hp hd
  have hf := ((div_mem hp.ne_zero).mp ha).1
  refine sum_congr rfl fun z _ => ?_
  rw [← ψ_scale hf hm, mul_comm (P/d),he]
  congr 1
  ring

theorem mob_ram (hp : P.Monic) (N : R) : con mob (full N) P = ram N P := by
  exact (con_eq hp (fun _ _ => rfl) (fun _ h => full_ram h N)).trans (con_inverse hp _)

theorem full_eq (hp : P.Monic) (N : R) :
    full N P = if P ∣ N then (q P.natDegree:ℂ) else 0 := by
  rw [full,orth_full hp,cqnat]

def RC (Q N : R) := cf (cp Q*ram N)
def DC (Q N : R) := cf (cp Q*full N)

theorem RC_eq (Q N : R) (x : ℤ) :
    RC Q N x = (q (-x):ℂ) * ∑ P ∈ grade x,
      if IsCoprime Q P then ∑ z ∈ U P, ψ P (N*z) else 0 := by
  unfold RC cf
  simp only [Pi.mul_apply,cp,ram,ite_mul,one_mul,zero_mul]

theorem RC_neg (Q N : R) (hx : x < 0) : RC Q N x = 0 := cf_neg _ hx

theorem RC_raw (Q N : R) (m : ℕ) : ‖RC Q N m‖ ≤ q m := by
  rw [RC_eq,gr_nat,norm_mul,Complex.norm_real,Real.norm_of_nonneg (qn _)]
  have hh (P : R) (hp : P ∈ M m) :
      ‖if IsCoprime Q P then ∑ z ∈ U P, ψ P (N*z) else (0:ℂ)‖ ≤ q m := by
    split
    · exact norm_q' (uκ _) (y := 0) (fun _ _ => by simp) (by rw [(mMem.mp hp).2]; omega)
    · rw [norm_zero];exact qn _
  exact (qmul (le_refl _) (norm_q (qM m).le hh) (qn _)).trans (qle (by omega))

theorem RC_bound₁ (Q : R) (x : ℤ) : ‖cf (cp Q*mob) x‖ ≤ 1 := by
  by_cases h : x < 0
  · rw [cf_neg _ h,norm_zero];norm_num
  have h' : ((grade x).card:ℝ) ≤ q x := by
    rw [← Int.toNat_of_nonneg (by omega : 0 ≤ x),gr_nat,qM]
  rw [cf,norm_mul,Complex.norm_real,Real.norm_of_nonneg (qn _)]
  have he (A : R) (_h : A ∈ grade x) : ‖(cp Q*mob) A‖ ≤ q 0 := by
    rw [Pi.mul_apply,cp,qzero,mob]
    split
    · rw [one_mul,Complex.norm_real,Real.norm_eq_abs];exact mu_le _
    simp
  exact (qmul (le_refl _) (norm_q h' he) (qn _)).trans (by rw [add_zero,neg_add_cancel,qzero])

theorem RC_bound (Q : R) (hN : N ≠ 0) (x : ℤ) :
    ‖RC Q N x‖ ≤ ((divs N).card:ℝ) := by
  have he : RC Q N x = cf (con (cp Q*full N) (cp Q*mob)) x := by
    apply cf_congr
    intro P hp
    rw [con_comm hp,con_coprime hp,mob_ram hp,Pi.mul_apply]
  rw [he,cf_con (Int.self_le_toNat x)]
  refine (norm_sum_le _ _).trans ?_
  have hh (A : R) (ha : A ∈ allM x.toNat) :
      ‖(q (-(A.natDegree:ℤ)):ℂ)*(cp Q*full N) A*cf (cp Q*mob) (x-A.natDegree)‖ ≤
       if A ∣ N then (1:ℝ) else 0 := by
    rw [Pi.mul_apply,full_eq (all_mem.mp ha).1,cp]
    split_ifs <;> simp
    rw [abs_of_nonneg (qn _),abs_of_nonneg (qn _),qm,neg_add_cancel,qzero,one_mul]
    exact RC_bound₁ _ _
  refine (sum_le_sum hh).trans ?_
  rw [← sum_filter,sum_const,nsmul_one]
  apply Nat.cast_le.mpr
  exact card_le_card fun A ha => (div_mem hN).mpr
    ⟨(all_mem.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩

/- Denominator-supported part and its complement. -/
def headP (Q N : R) :=
  if h : Q.Monic ∧ N.Monic then (supported_part h.1 h.2).choose else 1

def tailP (Q N : R) := N / headP Q N

structure SplitP (Q N A B : R) : Prop where
  ma : A.Monic
  mb : B.Monic
  sup : supported Q A
  cop : IsCoprime Q B
  eq : N = A*B

theorem splitP (hq : Q.Monic) (hn : N.Monic) :
    SplitP Q N (headP Q N) (tailP Q N) := by
  unfold tailP headP
  rw [dite_eq_left ⟨hq,hn⟩]
  obtain ⟨b,hm,hb,hs,hc,he⟩ := (supported_part hq hn).choose_spec
  have hh : N/(supported_part hq hn).choose = b := by
    exact EuclideanDomain.eq_div_of_mul_eq_left hm.ne_zero (he.trans (mul_comm _ _)).symm |>.symm
  rw [hh]
  exact ⟨hm,hb,hs,hc,he⟩

theorem SplitP.deg (h : SplitP Q N A B) : A.natDegree+B.natDegree = N.natDegree := by
  rw [h.eq,h.ma.natDegree_mul h.mb]

theorem SplitP.dvd (h : SplitP Q N A B) : A ∣ N := ⟨B,h.eq⟩
theorem SplitP.dvd' (h : SplitP Q N A B) : B ∣ N := ⟨A,h.eq.trans (mul_comm _ _)⟩

theorem head_eq (hq : Q.Monic) (hn : N.Monic) (h : SplitP Q N A B) :
    headP Q N = A := by
  have h' := splitP hq hn
  exact sup_unique hn h'.ma h.ma h'.sup h'.cop h'.eq h.sup h.cop h.eq

theorem tail_eq (hq : Q.Monic) (hn : N.Monic) (h : SplitP Q N A B) :
    tailP Q N = B := by
  have h' := splitP hq hn
  exact mul_left_cancel₀ h.ma.ne_zero (by
    have := h'.eq
    rw [head_eq hq hn h] at this
    exact this.symm.trans h.eq)

theorem SplitP.tail_iff (h : SplitP Q N A B) {u : R} :
    u ∣ B ↔ IsCoprime Q u ∧ u ∣ N := by
  refine ⟨fun e => ⟨h.cop.of_isCoprime_of_dvd_right e,e.trans h.dvd'⟩,?_⟩
  rintro ⟨hc,hu⟩
  obtain ⟨i,hi⟩ := h.sup
  rw [h.eq] at hu
  exact (hc.symm.pow_right.of_isCoprime_of_dvd_right hi).dvd_of_dvd_mul_left hu

theorem SplitP.head_iff (h : SplitP Q N A B) {u : R} :
    u ∣ A ↔ supported Q u ∧ u ∣ N := by
  refine ⟨fun e => ⟨sup_dvd h.sup e,e.trans h.dvd⟩,?_⟩
  rintro ⟨⟨i,hi⟩,hu⟩
  rw [h.eq] at hu
  exact (h.cop.pow_left.of_isCoprime_of_dvd_left hi).dvd_of_dvd_mul_right hu

theorem sup_cop (h : supported Q A) (hc : IsCoprime Q B) : IsCoprime A B :=
  let ⟨_,e⟩ := h; hc.pow_left.of_isCoprime_of_dvd_left e

theorem sup_prod (h : supported Q A) (hd : Q ∣ B) : supported B A :=
  let ⟨i,e⟩ := h; ⟨i,e.trans (pow_dvd_pow_of_dvd hd _)⟩

theorem sup_trans (h : supported Q A) (hg : supported B Q) : supported B A := by
  obtain ⟨i,e⟩ := h
  obtain ⟨j,f⟩ := hg
  exact ⟨j*i,by rw [pow_mul];exact e.trans (pow_dvd_pow_of_dvd f _)⟩

theorem split_prod (hq : Q.Monic) (ha : A.Monic) (hb : B.Monic) :
    SplitP Q (A*B) (headP Q A*headP Q B) (tailP Q A*tailP Q B) := by
  have h := splitP hq ha
  have g := splitP hq hb
  refine ⟨h.ma.mul g.ma,h.mb.mul g.mb,(sm_mul _ _ _).mpr ⟨h.sup,g.sup⟩,h.cop.mul_right g.cop,?_⟩
  rw [mul_mul_mul_comm,← h.eq,← g.eq]

theorem head_mul (hq : Q.Monic) (ha : A.Monic) (hb : B.Monic) :
    headP Q (A*B) = headP Q A*headP Q B :=
  head_eq hq (ha.mul hb) (split_prod hq ha hb)

theorem tail_mul (hq : Q.Monic) (ha : A.Monic) (hb : B.Monic) :
    tailP Q (A*B) = tailP Q A*tailP Q B :=
  tail_eq hq (ha.mul hb) (split_prod hq ha hb)

def len (Q N : R) := (headP Q (normalize N)).natDegree

theorem DC_eval (hq : Q.Monic) (hn : N ≠ 0) (x : ℤ) :
    DC Q N x = ∑ A ∈ divs (tailP Q (normalize N)),
      if (A.natDegree:ℤ) = x then (1:ℂ) else 0 := by
  have h := splitP hq (monic_normalize hn)
  have he : ((grade x).filter fun P => IsCoprime Q P ∧ P ∣ N) =
      (divs (tailP Q (normalize N))).filter fun P => (P.natDegree:ℤ) = x := by
    ext A
    rw [mem_filter,gr_mem,mem_filter,div_mem h.mb.ne_zero,h.tail_iff,dvd_normalize_iff]
    tauto
  rw [DC,cf,mul_sum,← sum_filter,← he,sum_filter]
  refine sum_congr rfl fun A ha => ?_
  obtain ⟨hm,hd⟩ := gr_mem.mp ha
  rw [Pi.mul_apply,full_eq hm,cp,hd]
  by_cases hc : IsCoprime Q A
  · by_cases hh : A ∣ N
    · rw [ite_eq_left hh,ite_eq_left hc,ite_eq_left ⟨hc,hh⟩,one_mul,
        ← Complex.ofReal_mul,qm,neg_add_cancel,qzero,Complex.ofReal_one]
    simp [hh]
  simp [hc]

theorem DC_symm (hq : Q.Monic) (hn : N ≠ 0) (x : ℤ) :
    DC Q N x = DC Q N (N.natDegree-(len Q N:ℤ)-x) := by
  have h := splitP hq (monic_normalize hn)
  rw [DC_eval hq hn,DC_eval hq hn,← div_flip h.mb
    (fun A => if (A.natDegree:ℤ) = x then (1:ℂ) else 0)]
  refine sum_congr rfl fun d hd => ?_
  have hm := h.deg
  rw [natDegree_normalize] at hm
  have ht := (div_comp h.mb hd).2.2.1
  unfold len
  exact if_congr (by omega) rfl rfl

theorem dif_symm (hq : Q.Monic) (hn : N ≠ 0) (x : ℤ) :
    dif (DC Q N) x = -dif (DC Q N) (N.natDegree+1-(len Q N:ℤ)-x) := by
  unfold dif
  rw [DC_symm hq hn x,DC_symm hq hn (x-1),neg_sub]
  congr 2 <;> omega

/- The factor at infinity comes from the subtraction in dif. -/
theorem RC_smooth (hq : Q.Monic) (N : R) (hx : x ≤ n) :
    RC Q N x = ∑ A ∈ smoothSet Q n, (q (-(A.natDegree:ℤ)):ℂ) *
      dif (DC Q N) (x-A.natDegree) := by
  have h (P : R) (hp : P.Monic) :
      con (sm Q) (con mob (cp Q*full N)) P = (cp Q*ram N) P := by
    have he (A : R) (ha : A.Monic) :
        con (sm Q) (cp Q*full N) A = con 1 (cp Q*ram N) A := by
      have hl (B : R) (hb : B.Monic) : (cp Q * full N) B = con (cp Q) (cp Q*ram N) B := by
        have hr := con_coprime hb Q 1 (ram N)
        rw [mul_one,← full_ram hb] at hr
        exact hr.symm
      rw [con_eq ha (fun _ _ => rfl) hl,← con_assoc ha]
      exact con_eq ha (fun _ h' => con_sm_cp hq h') (fun _ _ => rfl)
    rw [← con_assoc hp]
    calc
      _ = con (con mob (sm Q)) (cp Q * full N) P :=
        con_eq hp (fun _ h' => con_comm h' _ _) (fun _ _ => rfl)
      _ = _ := by
        rw [con_assoc hp,con_eq hp (fun _ _ => rfl) he,con_inverse hp]
  have ht : smoothSet Q n = (allM n).filter (supported Q) := by
    ext A;rw [smooth_mem,mem_filter,all_mem];tauto
  rw [RC,← cf_congr h,cf_con hx,ht,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  simp only [sm,cf_mob,DC]
  split <;> simp

theorem dif_RC (hq : Q.Monic) (N : R) (hx : x ≤ n) :
    dif (DC Q N) x = ∑ A ∈ smoothSet Q n, (q (-(A.natDegree:ℤ)):ℂ) *
      mob A * RC Q N (x-A.natDegree) := by
  have h (P : R) (hp : P.Monic) :
      con mob (cp Q * full N) P = con (sm Q * mob) (cp Q * ram N) P := by
    have hl (B : R) (hb : B.Monic) : (cp Q * full N) B = con (cp Q) (cp Q*ram N) B := by
      have hr := con_coprime hb Q 1 (ram N)
      rw [mul_one,← full_ram hb] at hr
      exact hr.symm
    rw [con_eq hp (fun _ _ => rfl) hl,← con_assoc hp]
    exact con_eq hp (fun _ h' => mob_cp hq h') (fun _ _ => rfl)
  have ht : smoothSet Q n = (allM n).filter (supported Q) := by
    ext A;rw [smooth_mem,mem_filter,all_mem];tauto
  rw [DC,← cf_mob,cf_congr h,cf_con hx,ht,sum_filter]
  refine sum_congr rfl fun A _ => ?_
  simp only [Pi.mul_apply,sm,RC]
  split <;> simp

/- A product of pairwise coprime supports. -/
theorem head_sup (hq : Q.Monic) (ha : A.Monic) (h : supported Q A) :
    headP Q A = A :=
  head_eq hq ha ⟨ha,monic_one,h,isCoprime_one_right,(mul_one _).symm⟩

theorem head_cop (hq : Q.Monic) (ha : A.Monic) (h : IsCoprime Q A) :
    headP Q A = 1 :=
  head_eq hq ha ⟨monic_one,ha,⟨0,one_dvd _⟩,h,(one_mul _).symm⟩

theorem head_union (hp : P.Monic) (hq : Q.Monic) (ha : A.Monic)
    (hc : IsCoprime P Q) :
    headP (P*Q) A = headP P A * headP Q A := by
  have h₁ := splitP hp ha
  have h₂ := splitP hq h₁.mb
  have h₃ : headP Q A = headP Q (tailP P A) := by
    calc
      _ = headP Q (headP P A * tailP P A) := congrArg (headP Q) h₁.eq
      _ = _ := by
        rw [head_mul hq h₁.ma h₁.mb,head_cop hq h₁.ma (sup_cop h₁.sup hc).symm,one_mul]
  rw [h₃]
  refine head_eq (hp.mul hq) ha (B := tailP Q (tailP P A))
    ⟨h₁.ma.mul h₂.ma,h₂.mb, (sm_mul _ _ _).mpr
      ⟨sup_prod h₁.sup (dvd_mul_right _ _),sup_prod h₂.sup (dvd_mul_left _ _)⟩,
      (h₁.cop.of_isCoprime_of_dvd_right h₂.dvd').mul_left h₂.cop,?_⟩
  rw [mul_assoc,← h₂.eq,← h₁.eq]

variable {ι : Type} {l : Finset ι} {T : ι → R}
theorem head_product (hT : ∀ i ∈ l, (T i).Monic)
    (hc : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → IsCoprime (T i) (T j)) (ha : A.Monic) :
    headP (∏ i ∈ l, T i) A = ∏ i ∈ l, headP (T i) A := by
  induction l using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,head_cop monic_one ha isCoprime_one_left]
  | @insert i l hi ih =>
    have hm (j : ι) (hj : j ∈ l) := hT j (mem_insert_of_mem hj)
    rw [prod_insert hi,prod_insert hi,head_union (hT i (mem_insert_self _ _))
      (monic_prod_of_monic _ _ hm) ha (IsCoprime.prod_right fun j hj =>
        hc _ (mem_insert_self _ _) _ (mem_insert_of_mem hj) (by rintro rfl; contradiction))]
    rw [ih hm (fun x hx y hy => hc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))]

theorem sup_fin (h : ∀ i ∈ l, supported Q (T i)) : supported Q (∏ i ∈ l, T i) := by
  induction l using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i l hi ih =>
    rw [prod_insert hi,sm_mul]
    exact ⟨h _ (mem_insert_self _ _),ih fun _ e => h _ (mem_insert_of_mem e)⟩

theorem mob_prod (hT : ∀ i ∈ l, (T i).Monic)
    (hc : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → IsCoprime (T i) (T j)) :
    mob (∏ i ∈ l, T i) = ∏ i ∈ l, mob (T i) := by
  induction l using Finset.induction_on with
  | empty => simp [mob,mu_one]
  | @insert i l hi ih =>
    have hm (j : ι) (hj : j ∈ l) := hT j (mem_insert_of_mem hj)
    have hco : IsCoprime (T i) (∏ j ∈ l, T j) := IsCoprime.prod_right fun j hj =>
        hc _ (mem_insert_self _ _) _ (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    rw [prod_insert hi,prod_insert hi,← ih hm
      (fun x hx y hy => hc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))]
    simp only [mob,mu_cop (hT i (mem_insert_self _ _)) (monic_prod_of_monic _ _ hm) hco,
      Complex.ofReal_mul]

/- The two signs of the correction polynomial. -/
def sfw (m : Bool) (P : R) := if m then mob P else (1:ℂ)

theorem sfw_prod (m : Bool) (hT : ∀ i ∈ l, (T i).Monic)
    (hc : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → IsCoprime (T i) (T j)) :
    sfw m (∏ i ∈ l, T i) = ∏ i ∈ l, sfw m (T i) := by
  cases m
  · simp [sfw]
  exact mob_prod hT hc

def sc (m : Bool) (P : R) (j : ℕ) :=
  ∑ F ∈ (smoothSet P j).filter (fun F => F.natDegree = j), sfw m F

theorem sfw_norm (m : Bool) (P : R) : ‖sfw m P‖ ≤ 1 := by
  cases m
  · simp [sfw]
  simpa [sfw,mob] using mu_le P

theorem sc_bound (h : Budget n s) (m : Bool) (hp : P.Monic)
    (hd : P.natDegree ≤ 100*n) (hj : k ≤ 100*n) : ‖sc m P k‖ ≤ q s :=
  norm_q' (card_sub (h.sm hp hd hj) _) (y := 0)
    (fun _ _ => qzero.symm ▸ sfw_norm m _) (by omega)

variable [Fintype ι] [DecidableEq ι]

def grid (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun _ => range (m+1))

theorem grid_mem {e : ι → ℕ} : e ∈ grid ι m ↔ ∀ i, e i ≤ m := by
  simp only [grid,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]

theorem grid_bound (h : Budget n s) (hm : m ≤ 100*n) :
    ((grid ι m).card:ℝ) ≤ q ((s:ℤ)*Fintype.card ι) := by
  rw [grid,Fintype.card_piFinset,prod_const,card_univ,card_range,Nat.cast_pow,← qpow]
  exact pow_le_pow_left₀ (by positivity) (h.num (by omega)) _

def array (T : ι → R) (m : ℕ) := Fintype.piFinset (fun i => smoothSet (T i) m)

theorem array_mem {F : ι → R} : F ∈ array T m ↔ ∀ i, F i ∈ smoothSet (T i) m :=
  Fintype.mem_piFinset

theorem array_monic {F : ι → R} (h : F ∈ array T m) (i : ι) :
    (F i).Monic := (smooth_mem.mp (array_mem.mp h i)).1

theorem array_deg {F : ι → R} (h : F ∈ array T m) :
    (∏ i, F i).natDegree = ∑ i, (F i).natDegree :=
  natDegree_prod_of_monic _ _ (fun i _ => array_monic h i)

theorem array_cop {F : ι → R} (h : F ∈ array T m)
    (hc : ∀ i j, i ≠ j → IsCoprime (T i) (T j)) :
    ∀ i j, i ≠ j → IsCoprime (F i) (F j) := by
  intro i j hi
  have hf (k : ι) := (smooth_mem.mp (array_mem.mp h k)).2.2
  exact sup_cop (hf i) (sup_cop (hf j) (hc j i (Ne.symm hi))).symm

theorem array_prod {F : ι → R} (h : F ∈ array T m) : supported (∏ i, T i) (∏ i, F i) :=
  sup_fin (fun i _ => sup_prod (smooth_mem.mp (array_mem.mp h i)).2.2
    (dvd_prod_of_mem _ (mem_univ _)))

theorem array_head {F : ι → R} (h : F ∈ array T m)
    (ht : ∀ i, (T i).Monic) (hc : ∀ i j, i ≠ j → IsCoprime (T i) (T j))
    (i : ι) : headP (T i) (∏ j, F j) = F i := by
  have he := (array_monic h i)
  have hh (j : ι) := (smooth_mem.mp (array_mem.mp h j)).2.2
  refine head_eq (ht i) (monic_prod_of_monic _ _ (fun j _ => array_monic h j))
    (B := ∏ j ∈ univ.erase i, F j) ⟨he,monic_prod_of_monic _ _ (fun j _ => array_monic h j),
      hh i,?_,(mul_prod_erase _ _ (mem_univ _)).symm⟩
  exact IsCoprime.prod_right (fun j hj => (sup_cop (hh j) (hc _ _ (mem_erase.mp hj).1)).symm)

theorem unfold_smooth (ht : ∀ i, (T i).Monic)
    (hc : ∀ i j, i ≠ j → IsCoprime (T i) (T j))
    (hs : supported Q (∏ i, T i)) (hd : supported (∏ i, T i) Q) (m : ℕ) (w : R → ℂ) :
    ∑ A ∈ smoothSet Q m, w A = ∑ F ∈ (array T m).filter (fun F => (∏ i, F i).natDegree ≤ m),
      w (∏ i, F i) := by
  symm
  refine sum_bij (fun F _ => ∏ i, F i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro F h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact smooth_mem.mpr ⟨monic_prod_of_monic _ _ (fun i _ => array_monic h i),h',
      sup_trans (array_prod h) hs⟩
  · intro F hF G hG he
    funext i
    exact (array_head (mem_filter.mp hF).1 ht hc i).symm.trans
      ((congrArg (headP (T i)) he).trans (array_head (mem_filter.mp hG).1 ht hc i))
  intro A hA
  obtain ⟨hm,ha,hh⟩ := smooth_mem.mp hA
  have he : (∏ i, headP (T i) A) = A := by
    rw [← head_product (fun i _ => ht i) (fun i _ j _ => hc i j) hm]
    exact head_sup (monic_prod_of_monic _ _ (fun i _ => ht i)) hm (sup_trans hh hd)
  refine ⟨fun i => headP (T i) A,mem_filter.mpr ⟨array_mem.mpr ?_,by rw [he];exact ha⟩,he⟩
  intro i
  have hh := splitP (ht i) hm
  exact smooth_mem.mpr ⟨hh.ma,(natDegree_le_of_dvd hh.dvd hm.ne_zero).trans ha,hh.sup⟩

def total (e : ι → ℕ) := ∑ i, e i
def dgrid (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) :=
  (grid ι m).filter (fun e => total e ≤ m)
theorem dg_le {e : ι → ℕ} (he : e ∈ dgrid ι m) : total e ≤ m := (mem_filter.mp he).2
theorem dg_mem {e : ι → ℕ} (he : e ∈ dgrid ι m) (i : ι) : e i ≤ m :=
  grid_mem.mp (mem_filter.mp he).1 i

theorem sc_prod (m : Bool) (T : ι → R) (e : ι → ℕ) (he : e ∈ grid ι n) :
    (∏ i, sc m (T i) (e i)) =
      ∑ F ∈ (array T n).filter (fun F => (fun i => (F i).natDegree) = e), ∏ i, sfw m (F i) := by
  let l (i : ι) := (smoothSet (T i) (e i)).filter (fun F => F.natDegree = e i)
  change (∏ i, ∑ A ∈ l i, sfw m A) = _
  rw [prod_univ_sum l (fun _ F => sfw m F)]
  apply sum_congr _ (fun _ _ => rfl)
  ext F
  rw [Fintype.mem_piFinset,mem_filter,array_mem]
  constructor
  · intro h
    have h' (i : ι) := mem_filter.mp (h i)
    refine ⟨fun i => ?_,funext fun i => (h' i).2⟩
    obtain ⟨ha,hb,hc⟩ := smooth_mem.mp (h' i).1
    exact smooth_mem.mpr ⟨ha,hb.trans (grid_mem.mp he i),hc⟩
  rintro ⟨h,he⟩ i
  have hh := congrFun he i
  obtain ⟨ha,_,hc⟩ := smooth_mem.mp (h i)
  exact mem_filter.mpr ⟨smooth_mem.mpr ⟨ha,hh.le,hc⟩,hh⟩

theorem sc_smooth (ht : ∀ i, (T i).Monic)
    (hc : ∀ i j, i ≠ j → IsCoprime (T i) (T j))
    (hs : supported Q (∏ i, T i)) (hd : supported (∏ i, T i) Q)
    (b : Bool) (n : ℕ) (w : ℕ → ℂ) :
    ∑ A ∈ smoothSet Q n, sfw b A * w A.natDegree =
      ∑ e ∈ dgrid ι n, (∏ i, sc b (T i) (e i)) * w (total e) := by
  have hg (F : ι → R) (hF : F ∈ array T n) :
      (fun i => (F i).natDegree) ∈ grid ι n :=
    grid_mem.mpr fun i => (smooth_mem.mp (array_mem.mp hF i)).2.1
  rw [unfold_smooth ht hc hs hd,sum_filter,← sum_fiberwise_of_maps_to hg,dgrid,sum_filter]
  refine sum_congr rfl fun e he => ?_
  have hif (p : Prop) [Decidable p] (l : Finset (ι → R)) (f : (ι → R) → ℂ) :
      (if p then ∑ i ∈ l, f i else 0) = ∑ i ∈ l, if p then f i else 0 := by
    by_cases h : p <;> simp [h]
  rw [sc_prod b T e he,sum_mul,hif]
  refine sum_congr rfl fun F hf => ?_
  obtain ⟨hm,he⟩ := mem_filter.mp hf
  have ht' : (∏ i, F i).natDegree = total e := (array_deg hm).trans (congrArg total he)
  rw [ht',sfw_prod b (fun i _ => array_monic hm i)
    (fun i _ j _ => array_cop hm hc i j)]

def corr (P : R) (a b : ℕ) := sc false P a * sc true P b
def debit (e f : ι → ℕ) : ℤ := total e + (total f:ℤ)
def delta (e f : ι → ℕ) : ℤ := total e - (total f:ℤ)

theorem rc_pos (ht : ∀ i, (T i).Monic)
    (hc : ∀ i j, i ≠ j → IsCoprime (T i) (T j))
    (hs : supported Q (∏ i, T i)) (hd : supported (∏ i, T i) Q)
    (hq : Q.Monic) (N : R) (hx : x ≤ n) :
    RC Q N x = ∑ e ∈ dgrid ι n, (∏ i, sc false (T i) (e i)) *
      ((q (-(total e:ℤ)):ℂ) * dif (DC Q N) (x-total e)) := by
  rw [RC_smooth hq N hx]
  simpa [sfw] using sc_smooth ht hc hs hd false n
    (fun j => (q (-(j:ℤ)):ℂ) * dif (DC Q N) (x-j))

theorem rc_neg (ht : ∀ i, (T i).Monic)
    (hc : ∀ i j, i ≠ j → IsCoprime (T i) (T j))
    (hs : supported Q (∏ i, T i)) (hd : supported (∏ i, T i) Q)
    (hq : Q.Monic) (N : R) (hx : x ≤ m) :
    dif (DC Q N) x = ∑ f ∈ dgrid ι m, (∏ i, sc true (T i) (f i)) *
      ((q (-(total f:ℤ)):ℂ) * RC Q N (x-total f)) := by
  rw [dif_RC hq N hx,← sc_smooth ht hc hs hd true m
    (fun j => (q (-(j:ℤ)):ℂ) * RC Q N (x-j))]
  refine sum_congr rfl fun A _ => ?_
  simp only [sfw,ite_true]
  ring

theorem rc_reflect (ht : ∀ i, (T i).Monic)
    (hc : ∀ i j, i ≠ j → IsCoprime (T i) (T j))
    (hs : supported Q (∏ i, T i)) (hd : supported (∏ i, T i) Q)
    (hq : Q.Monic) (hn : N ≠ 0) (hN : N.natDegree+1 ≤ 4*n) (hk : k ≤ n) :
    RC Q N k = - ∑ e ∈ dgrid ι n, ∑ f ∈ dgrid ι (10*n),
      (q (-debit e f):ℂ) * (∏ i, corr (T i) (e i) (f i)) *
        RC Q N (N.natDegree+1-(len Q N:ℤ)-k+delta e f) := by
  rw [rc_pos ht hc hs hd hq N (show (k:ℤ) ≤ n by omega),← sum_neg_distrib]
  refine sum_congr rfl fun e he => ?_
  have := dg_le he
  rw [dif_symm hq hn,rc_neg ht hc hs hd hq N
      (m := 10*n) (by omega),mul_neg,mul_neg,mul_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  simp only [corr,prod_mul_distrib,delta,debit,neg_add,← qm,Complex.ofReal_mul]
  rw [show (N.natDegree:ℤ)+1-len Q N-(k-(total e:ℤ))-total f =
      N.natDegree+1-(len Q N:ℤ)-k+(total e-(total f:ℤ)) by omega]
  ring

open UniqueFactorizationMonoid

/- Sieve over the common prime divisors of Q and N. -/
def common (Q N : R) := normalize (radical (GCDMonoid.gcd N Q))

theorem common_mon (Q N : R) : (common Q N).Monic := monic_normalize radical_ne_zero
theorem common_sf (Q N : R) : Squarefree (common Q N) :=
  squarefree_radical.squarefree_of_dvd (normalize_dvd_iff.mpr (dvd_refl _))

theorem common_iff (hq : Q.Monic) :
    A ∣ common Q N ↔ Squarefree A ∧ A ∣ Q ∧ A ∣ N := by
  have hne : GCDMonoid.gcd N Q ≠ 0 := gcd_ne_zero_of_right hq.ne_zero
  constructor
  · intro h
    have hs := (common_sf _ _).squarefree_of_dvd h
    have hh := (dvd_radical_iff hs.isRadical hne).mp (dvd_normalize_iff.mp h)
    exact ⟨hs,hh.trans (gcd_dvd_right _ _),hh.trans (gcd_dvd_left _ _)⟩
  rintro ⟨hs,h₁,h₂⟩
  exact dvd_normalize_iff.mpr ((dvd_radical_iff hs.isRadical hne).mpr (dvd_gcd h₂ h₁))

theorem common_left (hq : Q.Monic) (N : R) : common Q N ∣ Q :=
  ((common_iff hq).mp (dvd_refl _)).2.1

theorem common_right (hq : Q.Monic) (N : R) : common Q N ∣ N :=
  ((common_iff hq).mp (dvd_refl _)).2.2

theorem sup_one {T A : R} (h : A ∣ T) : supported T A := ⟨1,by rwa [pow_one]⟩

theorem common_sup (hq : Q.Monic) (hd : A ∣ Q) (h : A ∣ N) :
    supported (common Q N) A := by
  have ha := ne_zero_of_dvd_ne_zero hq.ne_zero hd
  exact sup_trans (exists_dvd_radical_self_pow ha)
    (sup_one ((common_iff hq).mpr ⟨squarefree_radical,radical_dvd_self.trans hd,
      radical_dvd_self.trans h⟩))

theorem common_strip (hq : Q.Monic) (hn : N ≠ 0) :
    headP (common Q N) (normalize N) = headP Q (normalize N) := by
  have hc := common_mon Q N
  have hm := monic_normalize hn
  have h₁ := splitP hc hm
  have h₂ := splitP hq hm
  apply monic_eq h₁.ma h₂.ma
  · exact h₂.head_iff.mpr ⟨sup_prod h₁.sup (common_left hq N),h₁.dvd⟩
  refine h₁.head_iff.mpr ⟨?_,h₂.dvd⟩
  let A := headP Q (normalize N)
  have ha : A ≠ 0 := h₂.ma.ne_zero
  have hd : radical A ∣ Q :=
    (exists_dvd_pow_iff_radical_dvd ha).mp h₂.sup
  exact sup_trans (exists_dvd_radical_self_pow ha)
    (sup_one ((common_iff hq).mpr ⟨squarefree_radical,hd,
      radical_dvd_self.trans (dvd_normalize_iff.mp h₂.dvd)⟩))

theorem common_len (hq : Q.Monic) (hn : N ≠ 0) : len Q N = len (common Q N) N := by
  rw [len,len,common_strip hq hn]

theorem sieve_common (hq : Q.Monic) (hk : Q.natDegree ≤ n) (N : R) (w : R → ℂ) :
    w (common Q N) = ∑ U ∈ allM n,
      if Squarefree U ∧ U ∣ Q ∧ U ∣ N then ∑ S ∈ divs U, mob (U/S) * w S else 0 := by
  have hc := common_mon Q N
  have h₁ : con (con w mob) 1 (common Q N) = w (common Q N) := by
    rw [con_assoc hc]
    calc
      _ = con w uni (common Q N) := con_eq hc (fun _ _ => rfl) (fun _ h => con_mob h)
      _ = _ := (con_comm hc _ _).trans (con_uni hc _)
  have hh : divs (common Q N) = (allM n).filter
      (fun U => Squarefree U ∧ U ∣ Q ∧ U ∣ N) := by
    ext U
    rw [div_mem hc.ne_zero,common_iff hq,mem_filter,all_mem]
    exact ⟨fun h => ⟨⟨h.1,(natDegree_le_of_dvd h.2.2.1 hq.ne_zero).trans hk⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [← h₁,con,hh,sum_filter]
  refine sum_congr rfl fun U _ => ?_
  split
  · simp only [con,Pi.one_apply,one_mul,mul_comm]
  rfl

theorem sf_sup (ha : Squarefree A) (hs : supported Q A) : A ∣ Q := by
  obtain ⟨i,hi⟩ := hs
  exact (ha.dvd_pow_iff_dvd (Nat.succ_ne_zero i)).mp (hi.trans (pow_dvd_pow _ (by omega)))

theorem sf_prime (ha : Squarefree A)
    (h : ∀ p : R, Prime p → p ∣ A → p ∣ Q) : A ∣ Q := by
  by_cases hq : Q = 0
  · rw [hq]; exact dvd_zero _
  by_cases hA : A = 0
  · exact (ha.ne_zero hA).elim
  apply sf_sup ha
  rw [supported,exists_dvd_pow_iff_radical_dvd hA,radical_dvd_iff_primeFactors_subset hq]
  intro p hp
  have hp' := mem_primeFactors.mp hp
  have hpr := prime_of_normalized_factor p hp'
  exact mem_primeFactors.mpr ((mem_normalizedFactors_iff' hq).mpr
    ⟨hpr.irreducible,(normalize_normalized_factor _ hp'),h p hpr (dvd_of_mem_normalizedFactors hp')⟩)

theorem sf_sq (ha : Squarefree A) (hd : A ∣ Q)
    (h : ∀ p : R, Prime p → p ∣ A → p*p ∣ Q) : A*A ∣ Q := by
  obtain ⟨b,rfl⟩ := hd
  exact mul_dvd_mul_left A (sf_prime ha fun p hp hd =>
    ha.dvd_of_squarefree_of_mul_dvd_mul_right (h p hp hd))

omit [Fintype ι] [DecidableEq ι] in
theorem prod_pick {p : R} (hp : Prime p) {l : Finset ι} {w : ι → R}
    (hd : p ∣ ∏ i ∈ l, w i) : ∃ i ∈ l, p ∣ w i :=
  (hp.dvd_finsetProd_iff w).mp hd

theorem tot_degree {e : ι → ℕ} (he : e ∈ dgrid ι n) : (total e:ℤ) ≤ n := by
  exact_mod_cast dg_le he

theorem corr_grid_bound (h : Budget n s) (hp : P.Monic) (hd : P.natDegree ≤ 100*n)
    (ha : a ≤ 100*n) (hb : b ≤ 100*n) : ‖corr P a b‖ ≤ q (2*(s:ℤ)) := by
  rw [corr,norm_mul,two_mul,← qm]
  exact mul_le_mul (sc_bound h false hp hd ha) (sc_bound h true hp hd hb)
    (norm_nonneg _) (qn _)

omit [DecidableEq ι] in
theorem debit_bounds (e f : ι → ℕ) :
    0 ≤ debit e f ∧ -(debit e f) ≤ delta e f ∧ delta e f ≤ debit e f := by
  unfold debit delta
  omega

end Cofactor
