import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
open scoped Classical
noncomputable section
namespace LW
def semi (N m : ℕ) := ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r ≤ s ∧ N < r ^ 3 ∧ r * s = m
def val (w : ℕ →₀ ℚ) (m : ℕ) := ∑ d ∈ m.divisors, w d
def cond (N : ℕ) (w : ℕ →₀ ℚ) :=
  w 1 = 1 ∧ ∀ d ∈ w.support, d ^ 2 ≤ N ∧ ∀ r ∈ d.primeFactors, r ^ 3 ≤ N
def rest (N : ℕ) (w : ℕ →₀ ℚ) (p : ℕ) :=
  if (N-p).Prime ∨ semi N (N-p) then 0 else (val w (N-p)) ^ 2
lemma nonneg (N w p) : 0 ≤ rest N w p := by unfold rest;split <;> positivity
lemma rough {N m r : ℕ} (eq : m = r * (m/r)) (hp : r.Prime) (h : r ^ 3 ≤ N)
    (big : r < m) : ¬ (m.Prime ∨ semi N m) := by
  have rd : r ∣ m := ⟨m/r,eq⟩
  rintro (p|⟨a,b,pa,pb,ab,na,e⟩)
  · exact big.ne ((Nat.prime_dvd_prime_iff_eq hp p).mp rd)
  rw [←e] at rd
  have u : a ≤ r := by
    rcases hp.dvd_mul.mp rd with g|g
    · rw [(Nat.prime_dvd_prime_iff_eq hp pa).mp g]
    rw [(Nat.prime_dvd_prime_iff_eq hp pb).mp g];exact ab
  exact na.not_ge ((Nat.pow_le_pow_left u 3).trans h)
lemma mainEq {N m : ℕ} {w : ℕ →₀ ℚ} (hw : cond N w) (bound : N < m^2) (hm : 0 < m)
    (h : m.Prime ∨ semi N m) : val w m = 1 := by
  unfold val
  rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩) ?_,hw.1]
  intro d hd ne
  by_contra nz
  obtain ⟨dd,dm⟩ := hw.2 d (Finsupp.mem_support_iff.mpr nz)
  have dv := (Nat.mem_divisors.mp hd).1
  rcases h with q|⟨r,s,pr,ps,rs,hr,e⟩
  · have ed := (Nat.dvd_prime q).mp dv
    rw [ed.resolve_left ne] at dd; have := q.one_lt
    omega
  have dn : d ≠ 0 := ne_zero_of_dvd_ne_zero hm.ne' dv
  have pp := Nat.minFac_prime ne
  have small := dm d.minFac (Nat.mem_primeFactors.mpr ⟨pp,Nat.minFac_dvd _,dn⟩)
  have a := dvd_trans (Nat.minFac_dvd d) dv
  rw [←e] at a
  have u : r ≤ d.minFac := by
    rcases pp.dvd_mul.mp a with g|g
    · rw [(Nat.prime_dvd_prime_iff_eq pp pr).mp g]
    rw [(Nat.prime_dvd_prime_iff_eq pp ps).mp g];exact rs
  exact hr.not_ge ((Nat.pow_le_pow_left u 3).trans small)
end LW
namespace LW
def window (N j : ℕ) := (range N).filter (fun p =>
      Nat.Prime p ∧ N ≤ j * p ∧ j * p ≤ (j - 1) * N)
lemma win {N j p : ℕ} (hj : 3 ≤ j) (hp : p.Prime ∧ N ≤ 3*p ∧ 3*p ≤ 2*N) :
    p ∈ window N j := by
  obtain ⟨h,a,b⟩ := hp
  have := h.pos
  have pn : p < N := by omega
  refine mem_filter.mpr ⟨mem_range.mpr pn,h,a.trans (Nat.mul_le_mul_right p hj),?_⟩
  have l := Nat.mul_le_mul_left j (show 0 ≤ N-p by omega)
  have z := Nat.mul_le_mul_right (N-p) hj
  rw [Nat.mul_sub, Nat.mul_sub] at z
  rw [Nat.sub_mul,one_mul]
  have d := Nat.mul_le_mul_left j pn.le
  omega
lemma bits {N : ℕ} {w : ℕ →₀ ℚ} (hw : cond N w)
    (p r t : ℕ) (D : Finset ℕ)
    (a : 0 < r ∧ t.Prime ∧ N < t^3 ∧ N-p = r*t ∧
      (∀ d ∈ D, d ∣ r) ∧ (∀ d ∈ range 182, d ∣ r → d ∈ D))
    (b : N < 182^2) :
    val w (N-p) = ∑ d ∈ D, w d := by
  obtain ⟨hr,pt,ht,e,sub,f⟩ := a
  rw [e];symm
  apply sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (sub _ hd) _,(Nat.mul_pos hr pt.pos).ne'⟩
  intro d hd g
  by_contra nz
  have dv := (Nat.mem_divisors.mp hd).1
  have dn := ne_zero_of_dvd_ne_zero (Nat.mul_pos hr pt.pos).ne' dv
  obtain ⟨small,pr⟩ := hw.2 d (Finsupp.mem_support_iff.mpr nz)
  have co : t.Coprime d := pt.coprime_iff_not_dvd.mpr (fun u =>
    ht.not_ge (pr _ (Nat.mem_primeFactors.mpr ⟨pt,u,dn⟩)))
  exact g (f d (mem_range.mpr (by nlinarith)) (co.symm.dvd_of_dvd_mul_right dv))
lemma face {N j : ℕ} {w : ℕ →₀ ℚ} (hw : cond N w) (hj : 3 ≤ j) (hn : N < 182^2)
    (x y z r s a b c : ℕ)
    (hp : (x.Prime ∧ N ≤ 3*x ∧ 3*x ≤ 2*N) ∧
      (y.Prime ∧ N ≤ 3*y ∧ 3*y ≤ 2*N) ∧ (z.Prime ∧ N ≤ 3*z ∧ 3*z ≤ 2*N))
    (h : r.Prime ∧ s.Prime ∧ r ≠ s ∧ r^3 ≤ N ∧ s^3 ≤ N ∧
       a.Prime ∧ b.Prime ∧ c.Prime ∧ N < a^3 ∧ N < b^3 ∧ N < c^3 ∧
       N-x = r*a ∧ N-y = s*b ∧ N-z = (r*s)*c ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (f : ∀ d ∈ range 182, d ∣ r*s → d ∈ ({1,r,s} : Finset ℕ)) :
    ({x,y,z} : Finset ℕ) ⊆ window N j ∧
      (1:ℚ)/3 ≤ ∑ p ∈ ({x,y,z} : Finset ℕ), rest N w p := by
  constructor
  · intro p l
    simp only [mem_insert,mem_singleton] at l
    rcases l with rfl|rfl|rfl
    · exact win hj hp.1
    · exact win hj hp.2.1
    exact win hj hp.2.2
  obtain ⟨pr,ps,rs,hr,hs,pa,pb,pc,la,lb,lc,ex,ey,ez,xy,xz,yz⟩ := h
  have one (q t p : ℕ) (pq : q.Prime) (pt : t.Prime) (lt : N<t^3)
      (lq : q^3 ≤ N) (eq : N-p=q*t) : rest N w p = (1+w q)^2 := by
    have u := rough (m:=N-p) (by rw [eq,Nat.mul_div_cancel_left _ pq.pos]) pq lq
      (by rw [eq];nlinarith [pq.pos,pt.one_lt])
    rw [rest,if_neg u,bits hw p q t {1,q} ⟨pq.pos,pt,lt,eq,by simp,
      fun d _ e => by simpa using (Nat.dvd_prime pq).mp e⟩ hn]
    rw [sum_insert (by simp [Ne.symm pq.ne_one]),sum_singleton,hw.1]
  have u := rough (m:=N-z) (r:=r) (by rw [ez,Nat.mul_assoc,Nat.mul_div_cancel_left _ pr.pos])
    pr hr (by
      rw [ez,Nat.mul_assoc]
      have l : 1 < s*c := by nlinarith [ps.one_lt,pc.one_lt]
      nlinarith [pr.pos])
  have d : rest N w z = (1+w r+w s)^2 := by
    rw [rest,if_neg u,bits hw z (r*s) c {1,r,s} ⟨Nat.mul_pos pr.pos ps.pos,pc,lc,ez,?_,f⟩ hn]
    · rw [sum_insert (by simp [Ne.symm pr.ne_one,Ne.symm ps.ne_one]),sum_insert (by simp [rs]),sum_singleton,hw.1,add_assoc]
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · exact one_dvd _
    · exact dvd_mul_right _ _
    exact dvd_mul_left _ _
  rw [sum_insert (by simp [xy,xz]),sum_insert (by simp [yz]),sum_singleton,d,
    one r a x pr pa la hr ex,one s b y ps pb lb hs ey]
  nlinarith only [sq_nonneg (w r-w s),sq_nonneg (3*(w r+w s)+4)]
end LW
namespace LW
lemma step {N j : ℕ} {w : ℕ →₀ ℚ} {D E : Finset ℕ} {c d : ℚ}
    (a : D ⊆ window N j ∧ c ≤ ∑ p ∈ D, rest N w p)
    (b : E ⊆ window N j ∧ d ≤ ∑ p ∈ E, rest N w p) (ds : Disjoint D E) :
    D ∪ E ⊆ window N j ∧ c+d ≤ ∑ p ∈ D ∪ E, rest N w p :=
  ⟨union_subset a.1 b.1,by rw [sum_union ds];exact add_le_add a.2 b.2⟩
lemma endcase {N j : ℕ} {w : ℕ →₀ ℚ} {D : Finset ℕ} {c : ℚ}
    (a : D ⊆ window N j ∧ c ≤ ∑ p ∈ D, rest N w p) (h : 2 < c) :
    2 < ∑ p ∈ window N j, rest N w p :=
  h.trans_le (a.2.trans (sum_le_sum_of_subset_of_nonneg a.1 fun i _ _ => nonneg _ _ _))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma cert32768 {j : ℕ} {w : ℕ →₀ ℚ} (hw : cond 32768 w) (hj : 3 ≤ j) :
    2 < ∑ p ∈ window 32768 j, rest 32768 w p := by
  have h0 := face hw hj (by decide) 21559 21157 14629 11 17 1019 683 97 (by norm_num) (by decide +kernel) (by decide +kernel)
  have h1 := face hw hj (by decide) 21601 19219 17077 13 17 859 797 71 (by norm_num) (by decide +kernel) (by decide +kernel)
  have t1 := step h0 h1 (by decide +kernel)
  have h2 := face hw hj (by decide) 20107 21751 15817 11 23 1151 479 67 (by norm_num) (by decide +kernel) (by decide +kernel)
  have t2 := step t1 h2 (by decide +kernel)
  have h3 := face hw hj (by decide) 18637 18199 13099 13 17 1087 857 89 (by norm_num) (by decide +kernel) (by decide +kernel)
  have t3 := step t2 h3 (by decide +kernel)
  have h4 := face hw hj (by decide) 18097 21121 15649 17 19 863 613 53 (by norm_num) (by decide +kernel) (by decide +kernel)
  have t4 := step t3 h4 (by decide +kernel)
  have h5 := face hw hj (by decide) 19777 21061 12781 11 23 1181 509 79 (by norm_num) (by decide +kernel) (by decide +kernel)
  have t5 := step t4 h5 (by decide +kernel)
  have h6 := face hw hj (by decide) 17791 20551 13711 17 19 881 643 59 (by norm_num) (by decide +kernel) (by decide +kernel)
  have t6 := step t5 h6 (by decide +kernel)
  exact endcase t6 (by norm_num)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
lemma cert32772 {j : ℕ} {w : ℕ →₀ ℚ} (hw : cond 32772 w) (hj : 3 ≤ j) :
    2 < ∑ p ∈ window 32772 j, rest 32772 w p := by
  have h0 := face hw hj (by decide) 21683 21391 21163 13 19 853 599 47 (by norm_num) (by decide +kernel) (by decide +kernel)
  have h1 := face hw hj (by decide) 21841 21011 11131 17 19 643 619 67 (by norm_num) (by decide +kernel) (by decide +kernel)
  have t1 := step h0 h1 (by decide +kernel)
  have h2 := face hw hj (by decide) 21673 21773 21739 11 17 1009 647 59 (by norm_num) (by decide +kernel) (by decide +kernel)
  have t2 := step t1 h2 (by decide +kernel)
  have h3 := face hw hj (by decide) 21319 20593 19681 13 19 881 641 53 (by norm_num) (by decide +kernel) (by decide +kernel)
  have t3 := step t2 h3 (by decide +kernel)
  have h4 := face hw hj (by decide) 21563 21569 19121 11 17 1019 659 73 (by norm_num) (by decide +kernel) (by decide +kernel)
  have t4 := step t3 h4 (by decide +kernel)
  have h5 := face hw hj (by decide) 20981 20479 18199 13 19 907 647 59 (by norm_num) (by decide +kernel) (by decide +kernel)
  have t5 := step t4 h5 (by decide +kernel)
  have h6 := face hw hj (by decide) 21211 20719 14633 11 17 1051 709 97 (by norm_num) (by decide +kernel) (by decide +kernel)
  have t6 := step t5 h6 (by decide +kernel)
  exact endcase t6 (by norm_num)
end LW
open LW

theorem Conjectures.Goldbach.LiLiuSevenFaceWindowCertificates : (by
  classical
  exact
    let primes := fun (N j : ℕ) => (Finset.range N).filter (fun p =>
      Nat.Prime p ∧ N ≤ j * p ∧ j * p ≤ (j - 1) * N)
    let semis := fun (N j : ℕ) => (primes N j).filter (fun p =>
      ∃ r s : ℕ, Nat.Prime r ∧ Nat.Prime s ∧ r ≤ s ∧ N < r ^ 3 ∧ r * s = N - p)
    let upper := fun (N j : ℕ) (w : ℕ →₀ ℚ) =>
      ∑ p ∈ primes N j, (∑ d ∈ (N - p).divisors, w d) ^ 2
    ∀ N j : ℕ, (N = 32768 ∨ N = 32772) → 3 ≤ j → j ^ 3 < N →
      ∀ w : ℕ →₀ ℚ, w 1 = 1 →
        (∀ d ∈ w.support, d ^ 2 ≤ N ∧ Squarefree d ∧ ∀ r ∈ d.primeFactors, r ^ 3 ≤ N) →
        (↑((primes N j).filter (fun p => Nat.Prime (N - p))).card : ℚ) +
          (↑(semis N j).card : ℚ) + 2 < upper N j w) := by
  classical
  intro primes semis upper N j e hj nj w hw h
  have hn : cond N w := ⟨hw,fun d hd => ⟨(h d hd).1,(h d hd).2.2⟩⟩
  have rem : 2 < ∑ p ∈ primes N j, rest N w p := by
    rcases e with rfl|rfl
    · exact cert32768 hn hj
    exact cert32772 hn hj
  let F := primes N j
  let P := F.filter (fun p => Nat.Prime (N-p))
  let Q := semis N j
  have eq : upper N j w = (P.card:ℚ) + (Q.card:ℚ) + ∑ p ∈ F, rest N w p := by
    have ep : (P.card:ℚ) = ∑ p ∈ F, if (N-p).Prime then (1:ℚ) else 0 := by
      rw [←sum_filter];simp [P]
    have eq' : (Q.card:ℚ) = ∑ p ∈ F, if semi N (N-p) then (1:ℚ) else 0 := by
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
    rw [ep,eq',←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have m : p<N := mem_range.mp (mem_filter.mp hp).1
    have t := (mem_filter.mp hp).2.2.2
    have u : N ≤ j*(N-p) := by
      rw [Nat.sub_mul,one_mul] at t
      rw [Nat.mul_sub]
      have := Nat.mul_le_mul_right N (by omega : 1 ≤ j)
      rw [one_mul] at this;omega
    have l : j < N-p := by
      by_contra! z
      have := Nat.mul_le_mul_left j z
      nlinarith [show j^2 ≤ j^3 by exact Nat.pow_le_pow_right (by omega) (by decide)]
    have b : N < (N-p)^2 := by nlinarith [show 0 < N-p by omega]
    change (val w (N-p))^2 = (if (N-p).Prime then 1 else 0) +
      (if semi N (N-p) then 1 else 0) + rest N w p
    by_cases a : (N-p).Prime
    · have q : ¬semi N (N-p) := by
        rintro ⟨r,s,pr,ps,_,_,rs⟩
        rw [←rs] at a
        have := (Nat.dvd_prime a).mp (dvd_mul_right r s)
        nlinarith [this.resolve_left pr.ne_one,pr.pos,ps.one_lt]
      rw [mainEq hn b (by omega) (Or.inl a)]
      simp [rest,a,q]
    by_cases c : semi N (N-p)
    · rw [mainEq hn b (by omega) (Or.inr c)]
      simp [rest,a,c]
    simp [rest,a,c]
  rw [eq]
  exact add_lt_add_right rem _
