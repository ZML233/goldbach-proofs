import Conjectures.Goldbach.FcxValues.GWOdd

/-
Adapted from Conjectures.Goldbach.FcxSquareLarge.GWIncome.
-/

/-
SPDX-License-Identifier: Apache-2.0
Local bounds at two when the cube or the high power is even.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace LargeProfile.Extended.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real
open OrderTriple OrderTriple.Column Spectral Jets

open LargeProfile.Dyad

def score (h k : ℝ) := 0.1727825*k - 0.0923258*min 0 h - 0.2426

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {c k h d : ℝ}

lemma joint_gain (hp : p.val = 2) (ht : Chart (p:=p) t c k d)
    (hk : 0 ≤ k) (hd : d ≤ 0) (hb : 1/2+d ≤ k/2) :
    Gain p t ((23*min 1 k+40+161*d)/431) := by
  refine ht.dyad hp hk ?_
  have hv : d+1/2 ≤ joint (1/2) 0 k d := by
    simp only [joint,le_min_iff]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  rw [min_eq_right hd]
  linarith

lemma short_low (hp : p.val = 2) (ht : Chart (p:=p) t 0 (1/2) (1/2-5/4))
    (ht' : |padVal t| = 1/2) : Net p t (score (-3/4) (-3/2)) := by
  rw [Net,ht',score]
  apply (joint_gain hp ht (by norm_num) (by norm_num) (by norm_num)).mono
  norm_num

lemma short_high (ht : Chart (p:=p) t 0 c (c-1)) (ht' : |padVal t| = c)
    (hc : c = -1-2*h) (hh : h ≤ -3/2) : Net p t (score h (2*h)) := by
  rw [Net,ht',score,min_eq_right (by linarith)]
  by_cases hg : 6 ≤ c
  · exact (ht.short (by linarith) (by linarith)).mono (by linarith)
  by_cases he : 3 ≤ c
  · exact (ht.short3 (by linarith) (by linarith)).mono (by linarith)
  exact (ht.short2 (by linarith) (by linarith)).mono (by linarith)

lemma long_low (hp : p.val = 2)
    (ht : Chart (p:=p) t (log 2/2) (9/4) (9/4-9/4)) (hv : VExact p.val t 0) :
    Net p t (score (1/2) (9/4)) := by
  exact ((joint_gain hp ht (by norm_num) (by norm_num) (by norm_num)).net hv).mono
    (by norm_num [score])

lemma long_high (ht : Chart (p:=p) t (log 2/2) k (k-3/2))
    (hv : VExact p.val t 0) (hk : 3 ≤ k) : Net p t (score (1/2) k) := by
  rw [score,min_eq_left (by norm_num)]
  by_cases he : 9/2 ≤ k
  · exact ((ht.long (by linarith) (by linarith)).net hv).mono (by linarith)
  exact ((ht.long2 (by linarith) (by linarith)).net hv).mono (by linarith)

end LargeProfile.Extended.Dyad
end

noncomputable section
namespace LargeProfile.Extended.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

open LargeProfile.Dyad
variable {p : Nat.Primes} {Y a e i : PadicAlgCl p.val} {x y n h k : ℝ}

lemma at_low (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (ha : VExact p.val a h) (hA : VExact p.val (A a) (2*h))
    (hh : h = -3/4 ∨ h ≤ -3/2) : Net p (mark i a e) (score h (2*h)) := by
  have ht := mark_ne hi v.aux
  have he := mark_relation hi v.aux
  rcases hh with hh|hh
  · have hj := short_jet (m:=5/4) u v h2 ha hA (by linarith) (by norm_num) (by linarith)
    have hc := j_coefficient h2 hi hj (by norm_num)
    rw [show 1+2*h=-(1/2) by linarith] at hc
    rw [show 2*h= -3/2 by linarith,hh]
    obtain ⟨g,q⟩ := short_chart (p:=p) ht hc he (by norm_num) (by norm_num)
    exact short_low hp g q
  have hj := short_jet (m:=1) u v h2 ha hA (by linarith) le_rfl (by linarith)
  have hc := j_coefficient h2 hi hj le_rfl
  rw [show 1+2*h= -(-1-2*h) by ring] at hc
  obtain ⟨g,q⟩ := short_chart (p:=p) ht hc he (by linarith) zero_le_one
  exact short_high g q rfl hh

lemma at_mid (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (ha : VExact p.val a (1/2)) (hA : VExact p.val (A a) k)
    (hk : k = 9/4 ∨ 3 ≤ k) : Net p (mark i a e) (score (1/2) k) := by
  have ht := mark_ne hi v.aux
  have he := mark_relation hi v.aux
  rcases hk with rfl|hk
  · have hj := long_jet (m:=9/4) u v h2 ha hA le_rfl (by norm_num) (by norm_num)
    have hc := j_coefficient h2 hi hj (by norm_num)
    obtain ⟨g,q⟩ := shifted_chart (p:=p) ht h2 (by norm_num) (by norm_num) hc he
    exact long_low hp g q
  have hj := long_jet (m:=3/2) u v h2 ha hA (by linarith) le_rfl (by linarith)
  have hc := j_coefficient h2 hi hj (by norm_num)
  obtain ⟨g,q⟩ := shifted_chart (p:=p) ht h2 (by linarith) (by norm_num) hc he
  exact long_high g q hk

end LargeProfile.Extended.Dyad
end

noncomputable section
namespace LargeProfile.Extended.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Real

open LargeProfile.Dyad
def pole (n : ℝ) : ℝ := if n=11 then -(231/1724) else -(133/1293)

variable {p : Nat.Primes} {Y a e i : PadicAlgCl p.val} {x y n h t : ℝ}

lemma half_score (hi : i^2 = -1) (he : e^2 = M a)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (ht : t ≤ 0) {k : ℝ} (hk : 1 ≤ k) (hA : JExact (A a) k t) :
    Net p (mark i a e) ((63+161*t)/431) := by
  have hh := exactJet hA (by rfl : A a = A a) (by rfl : k=k)
    (show k-(k-t)=t by ring)
  have hc := j_coefficient h2 hi hh (by linarith)
  obtain ⟨g,q⟩ := shifted_chart (p:=p) (mark_ne hi he) h2 hk (by linarith) hc
    (mark_relation hi he)
  rw [show k-(k-t)=t by ring] at g
  have hv := (joint_gain hp (show Chart (p:=p) _ _ _ _ from g) (by linarith) ht (by linarith)).net q
  rw [min_eq_left hk] at hv
  exact hv.mono (by linarith)

lemma at_pole (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) 0)
    (ha : VExact p.val a h) (hA : VExact p.val (A a) 1)
    (hB : VExact p.val (B a) 1) (hn : 0 < n) (hh : 12*h = n+4) :
    Net p (mark i a e) (pole n) := by
  have hj := pole_a u v h2 h3 ha hA hB (by linarith [u.high hn])
  by_cases he : n=11
  · have hv := derivative_A h2 (hj.mono (show -7/4 ≤ h-3 by linarith))
      (by linarith) hA (by norm_num)
    exact (half_score (p:=p) hi v.aux hp h2 (by norm_num) le_rfl hv).mono (by norm_num [pole,he])
  have hg : 12 ≤ n := by rcases u.sn with g|g|g <;> first | contradiction | linarith
  have hv := derivative_A h2 (hj.mono (show -5/3 ≤ h-3 by linarith))
    (by linarith) hA (by norm_num)
  exact (half_score (p:=p) hi v.aux hp h2 (by norm_num) le_rfl hv).mono (by norm_num [pole,he])

end LargeProfile.Extended.Dyad
end

/-
SPDX-License-Identifier: Apache-2.0
The unit and half-integral radii above an even square, and the total at two.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace LargeProfile.Extended.Dyad
open LargeProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
variable {p : Nat.Primes} {Y a e i : PadicAlgCl p.val} {x y n : ℝ}

lemma square_half (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (h3 : VExact p.val (3 : PadicAlgCl p.val) 0)
    (ha : VExact p.val a (1/2)) (hA : VExact p.val (A a) (3/2))
    (hB : VExact p.val (B a) (3/2)) (hx : 2 ≤ x) (hn : n=0) :
    Net p (mark i a e) (-(35/862)) := by
  obtain ⟨S,hS,hs⟩ := viaSquare u v h2 hx hn
  have he := at_half v.aux hA
  obtain ⟨hL,hC⟩ := radius h2 h3 ha hA he hS.val hs hx hn
  have hZ : VBound p.val (Z a) 4 := (hL.mul hC).mono (by norm_num)
  have hu := ha.bound.mono (show (0:ℝ) ≤ 1/2 by norm_num)
  have h₁ := fun j => de j hu he.bound h2 v.aux
  have h₂ := fun j => ds j ha he.bound (hZ.mono (show (2:ℝ) ≤ 4 by norm_num))
    (Z_error j hu hL hC (by norm_num)) hS hs (by norm_num)
  have hj := solve_a h2 ha hB he.bound v.aux hs hZ h₁ h₂ (m:=-3/2) (by norm_num)
  have ht := derivative_A h2 hj (by norm_num) hA (by norm_num)
  exact (half_score (p:=p) hi v.aux hp h2 (by norm_num) (by norm_num) ht).mono (by norm_num)

lemma square_unit (u : Entry Y x y n) (v : Point Y a e) (hi : i^2 = -1)
    (hp : p.val = 2) (h2 : VExact p.val (2 : PadicAlgCl p.val) 1)
    (ha : VExact p.val a 0) (hA : VExact p.val (A a) 0)
    (hB : VExact p.val (B a) 0) (hx : 2 ≤ x) (hn : n=0) :
    Net p (mark i a e) (-(219/862)) := by
  obtain ⟨S,hS,hs⟩ := viaSquare u v h2 hx hn
  obtain ⟨hu,he,hZ⟩ := at_unit h2 ha hA v.aux hS.val hs hx hn
  have h₁ := fun j => de j ha.bound (he.mono (by norm_num)) h2 v.aux
  have h₂ := fun j => ds j ha (he.mono (by norm_num)) (hZ.mono (by norm_num : (-1:ℝ) ≤ 1/2))
    ((Z_error j ha.bound (L_proxy j ha.bound).val (C_proxy j ha.bound).val le_rfl).mono (by norm_num)) hS hs (by norm_num)
  have hj := solve_a h2 ha hB he v.aux hs hZ h₁ h₂ (m:=-3/2) (by norm_num)
  have hF := F_bound ha.bound he (hS.val.bound.mono (show 1/2 ≤ (x-n)/2 by linarith))
  have hj' := solve_e h2 ha hB he v.aux hs hu hF h₁ h₂
  have hU : JBound (a-1) (1/2) (-3/2) := by
    exact (hj.bound.sub (JExact.one.bound.mono le_rfl (by norm_num))).tighten hu
  have hV : JBound ((a-1)*e) 0 (-1) := (hU.mul hj').mono (by norm_num) (by norm_num)
  have hA' := (derivative_A h2 hj le_rfl hA (by norm_num)).bound.mono le_rfl
    (show -1 ≤ (-3:ℝ)/2+1 by norm_num)
  have ht : JBound (mark i a e) 0 (-1) := by
    simpa [mark] using (i_jet hi h2).bound.mul (hA'.sub hV)
  have hv := unit_mark (mark_ne hi v.aux) ((h2.mul (i_unit hi)).mul hA)
    (mark_relation hi v.aux) (by norm_num)
  have hz : VBound p.val (mark i a e - 1) (1/2) := by
    have ht' := hv.bound.sub VExact.one.bound
    have hx : VExact p.val (mark i a e ^ 2 - 1) 1 := by
      rw [mark_relation hi v.aux]
      simpa using ((h2.mul (i_unit hi)).mul hA).mul hv
    have hg : VBound p.val ((mark i a e - 1)^2) 1 :=
      (hx.bound.sub (by simpa using h2.bound.mul ht' :
        VBound p.val (2*(mark i a e-1)) 1)).congr (by ring)
    by_cases h : mark i a e-1=0
    · rw [h]; exact VBound.zero
    have he := val h
    have hh := (he.pow 2).bound_iff.mp hg
    rw [he.bound_iff]
    norm_num at hh
    linarith
  have hjt : JBound (mark i a e - 1) (1/2) (-1) :=
    (ht.sub (JExact.one.bound.mono le_rfl (by norm_num))).tighten hz
  exact ((joint_gain hp (Chart.right (p:=p) hjt) (by norm_num)
    (by norm_num) (by norm_num)).net hv).mono (by norm_num)

end LargeProfile.Extended.Dyad
end

noncomputable section
namespace LargeProfile.Extended.Dyad
open LargeProfile.Dyad
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic Finset

variable {p : Nat.Primes} {Y i : PadicAlgCl p.val} {x y n : ℝ}
    (u : Entry Y x y n) (hi : i^2 = -1) (hp : p.val = 2)
    (h2 : VExact p.val (2 : PadicAlgCl p.val) 1) (h3 : VExact p.val (3 : PadicAlgCl p.val) 0)
include u hi hp h2 h3

section
variable {a e : PadicAlgCl p.val} (v : Point Y a e)
include v

lemma high (hn : 0 < n) : Net p (mark i a e) (pole n) := by
  have ha := val v.nz
  have hA := val (v.ne u.cube.val.ne).1
  have hB := val (v.ne u.cube.val.ne).2
  rcases lt_trichotomy (padVal a) (1/2) with h|h|h
  · linarith [(below u v h2 h3 ha hA hB h).2.1]
  · rw [h] at ha
    linarith [(middle u v h2 h3 ha hA hB).1]
  obtain ⟨hk,hb,_,hh⟩ := above u v h2 h3 ha hA hB h
  rw [hk] at hA
  rw [hb] at hB
  exact at_pole u v hi hp h2 h3 ha hA hB hn hh

lemma cube (hy : 0 < y) : Net p (mark i a e) (score (padVal a) (padVal (A a))) := by
  have ha := val v.nz
  have hA := val (v.ne u.cube.val.ne).1
  have hB := val (v.ne u.cube.val.ne).2
  rcases lt_trichotomy (padVal a) (1/2) with h|h|h
  · obtain ⟨hk,_,hh⟩ := below u v h2 h3 ha hA hB h
    rw [hk] at hA ⊢
    rcases hh with g|g
    · linarith [g.2.1]
    exact at_low u v hi hp h2 ha hA g.2
  · rw [h] at ha ⊢
    rcases (middle u v h2 h3 ha hA hB).2 with g|g
    · linarith [g.2.2]
    exact at_mid u v hi hp h2 ha hA g.2
  linarith [(above u v h2 h3 ha hA hB h).2.2.1,(u.at_y hy).2]

lemma square (hx : 2 ≤ x) : Net p (mark i a e) ((368*padVal a-219)/862) := by
  obtain ⟨hy,hn⟩ := u.at_x (by linarith)
  have ha := val v.nz
  have hA := val (v.ne u.cube.val.ne).1
  have hB := val (v.ne u.cube.val.ne).2
  rcases lt_trichotomy (padVal a) (1/2) with h|h|h
  · obtain ⟨hk,_,hh⟩ := below u v h2 h3 ha hA hB h
    rcases hh with ⟨ha',_,hb⟩|g
    · rw [ha'] at ha ⊢
      rw [show padVal (A a)=0 by linarith] at hA
      rw [hb] at hB
      exact (square_unit (p:=p) u v hi hp h2 ha hA hB hx hn).mono (by norm_num)
    linarith [g.1]
  · rw [h] at ha ⊢
    rcases (middle u v h2 h3 ha hA hB).2 with ⟨hk,hb,_⟩|g
    · rw [hk] at hA
      rw [hb] at hB
      exact (square_half (p:=p) u v hi hp h2 h3 ha hA hB hx hn).mono (by norm_num)
    linarith [g.1]
  linarith [(above u v h2 h3 ha hA hB h).2.2.1]
end

def tax (y n : ℝ) : ℝ := if 0 < y then 0.838 else if 0 < n then 532/431 else 578/431

lemma total {a e : Index → PadicAlgCl p.val} (f : Family Y a e)
    (he : 2 ≤ x ∨ 0 < y ∨ 0 < n) :
    Earnings p (fun j => mark i (a j) (e j))
      (0.0923258*y - tax y n - (if n=11 then 161/431 else 0)) := by
  rcases he with hx|hy|hn
  · obtain ⟨hy,hn⟩ := u.at_x (by linarith)
    refine ⟨fun j => (368*padVal (a j)-219)/862,fun j => square u hi hp h2 h3 (f.pt j) hx,?_⟩
    rw [← sum_div,sum_sub_distrib,← mul_sum,prod_constant u f h2 h3]
    norm_num [Index,hy,hn,tax]
  · refine ⟨fun j => score (padVal (a j)) (padVal (A (a j))),
      fun j => cube u hi hp h2 h3 (f.pt j) hy,?_⟩
    simp only [score,sum_sub_distrib,← mul_sum,prod_A u f h2,neg_product u f hy h2 h3 (.inl rfl)]
    norm_num [Index,tax,hy,(u.at_y hy).2]
    linarith
  refine ⟨fun _ => pole n,fun j => high u hi hp h2 h3 (f.pt j) hn,?_⟩
  norm_num [Index,(u.at_n hn).2,pole,tax,hn]
  split <;> norm_num

end LargeProfile.Extended.Dyad
end

/-
SPDX-License-Identifier: Apache-2.0
The finite prime sum with the dyadic contribution kept separate.
Adapted from Conjectures.Erdos.Oai14OrderTriple by OpenAI.
-/
noncomputable section
namespace LargeProfile.Extended
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OrderTriple Real

def charge (k : ℕ) : ℝ := if k=11 then 161/4741 else 0

def target (t u k : ℕ) (p : Nat.Primes) :=
  0.0923258*u.factorization p.val - Dyad.tax (u.factorization 2) (t.factorization 2)*(if p.val=2 then 1 else 0) -
    1449/431*(if p.val=3 then 1 else 0) - charge k*t.factorization p.val

lemma sum_target (t u k : ℕ) : HasPrimeSum (target t u k)
    (0.0923258*log u - Dyad.tax (u.factorization 2) (t.factorization 2)*log 2 - 1449/431*log 3 - charge k*log t) :=
  ((((HasPrimeSum.factorization u).const_mul 0.0923258).sub
    (HasPrimeSum.two.const_mul (Dyad.tax (u.factorization 2) (t.factorization 2)))).sub (HasPrimeSum.three.const_mul (1449/431))).sub
    ((HasPrimeSum.factorization t).const_mul (charge k))

variable {t y v k : ℕ} {X Y : ℤ}

lemma danger (p : Nat.Primes) (ft : Full k t) (hk : 11 ≤ k) :
    (if (t.factorization p.val:ℝ)=11 then 161/431 else 0) ≤ charge k*t.factorization p.val := by
  by_cases hd : p.val ∣ t
  · have h := ft p.val p.prop hd
    have he : (k:ℝ) ≤ t.factorization p.val := by exact_mod_cast h
    have hk' : (11:ℝ) ≤ k := by exact_mod_cast hk
    unfold charge
    split <;> split <;> try linarith
    have hv : t.factorization p.val = 11 := by exact_mod_cast (by assumption :
      (t.factorization p.val:ℝ)=11)
    omega
  norm_num [vanishes hd]

lemma earnings {p : Nat.Primes} {i : PadicAlgCl p.val} {a e : Index → PadicAlgCl p.val}
    (g : Signed t (y^3) v X Y) (fv : Full 2 v) (ft : Full k t) (hk : 11 ≤ k)
    (hi : i^2 = -1) (f : Family (parameter (PadicAlgCl p.val) X Y) a e) :
    Earnings p (fun j => mark i (a j) (e j)) (target t (y^3) k p) := by
  have u := arithmetic (p:=p.val) g fv (ft.mono hk)
  have hd := danger p ft hk
  have h₂ := VExact.two (p:=p.val)
  have h₃ := threes (p:=p.val)
  unfold target
  by_cases h : p.val=2
  · have h' : p.val ≠ 3 := by omega
    rw [ite_eq_left h] at h₂ ⊢
    rw [ite_eq_right h'] at h₃ ⊢
    obtain ⟨d,hd',hl⟩ := Dyad.total (p:=p) u hi h h₂ h₃ f (even_term g fv h)
    have hh : Dyad.tax ((y^3).factorization p.val) (t.factorization p.val) =
        Dyad.tax ((y^3).factorization 2) (t.factorization 2) := by rw [h]
    rw [hh] at hl
    exact ⟨d,hd',by linarith⟩
  rw [ite_eq_right h] at h₂ ⊢
  obtain ⟨d,hd',hl⟩ := Odd.total (p:=p) u f hi h₂ h₃ (by split <;> simp)
  exact ⟨d,hd',by linarith⟩

end LargeProfile.Extended
end
