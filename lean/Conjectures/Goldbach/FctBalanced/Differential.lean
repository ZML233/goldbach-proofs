import Conjectures.Goldbach.FctBalanced.Charts
import Conjectures.Goldbach.FctBalanced.Fibre

/-
SPDX-License-Identifier: Apache-2.0
Calculus for the valued first jets of OAI.NumberTheory.Beal. The error
in a derivative of a power contains the valuation of the exponent.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cyclic
open Real

section
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    {x y : K} {a b c : ℝ}

omit [Fact p.Prime] in
lemma align (hx : VExact p x a) (he : y = x) (hu : b = a) : VExact p y b := by
  rwa [he,hu]

lemma val_add [IsUltrametricDist K] (hx : VExact p x a) (hy : VBound p y b) (h : a < b) :
    VExact p (x+y) a := hx.add_of_lt hy h

lemma cancel (hx : VExact p x a) (h : VBound p (x*y) b) (hle : a+c ≤ b) : VBound p y c :=
  hx.cancel_left (h.mono hle)

lemma forced [IsUltrametricDist K] {z : K} (hx : VBound p x a) (hy : VExact p y b)
    (hz : VBound p z c) (he : x+y=z) (hb : b < a) (hc : b < c) : False := by
  have h := hy.bound_iff.mp (show VBound p y (min a c) from by
    rw [show y=z-x by rw [← he]; ring,min_comm]
    exact hz.sub_min hx)
  exact (not_lt_of_ge h) (lt_min hb hc)

end

section
variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p}
    {a b c l d e : ℝ} {j : Jet p} {dx dy : ℂ_[p]}

lemma exactJet (h : JExact x a d) (hy : y = x) (hb : b = a) (he : e = d) :
    JExact y b e := by rwa [hy,hb,he]

lemma proxy (h : JBound x a d) (j : Jet p) (hl : l ≤ a) (hd : l ≤ d) :
    j.Proxy x 0 l := ⟨h.val.mono hl,by rw [sub_zero]; exact (h.der j).mono hd⟩

lemma constant (j : Jet p) (n : ℕ) : j.Proxy (n : PadicAlgCl p) 0 0 :=
  proxy (JBound.natCast _) j le_rfl le_rfl

lemma lift_power (n : ℕ) (hx : VBound p x a) (hy : VBound p y b)
    (hx' : VBound p (j.D x - dx) d) (hy' : VBound p (j.D y - dy) e)
    (hn : VBound p (n : PadicAlgCl p) c)
    (h₀ : l ≤ a+n*b) (h₁ : l ≤ d+n*b) (h₂ : l ≤ a+c+(↑(n-1 : ℕ):ℝ)*b+e) :
    VBound p (j.D (x*y^n) - ((y : ℂ_[p])^n*dx +
      (x : ℂ_[p])*n*(y : ℂ_[p])^(n-1)*dy)) l := by
  have h := ((j.proxy hx).mul ((j.proxy hy).pow n)).err.mono h₀
  have h' := (hx'.mul (hy.coe.pow n)).mono h₁
  have h'' := (((hx.coe.mul hn.coe).mul (hy.coe.pow (n-1))).mul hy').mono h₂
  apply ((h.add h').add h'').congr
  simp only [PadicComplex.coe_eq,map_pow,map_natCast]
  ring

lemma solve_power {n : ℕ} (hx : VBound p x a) (hy : VBound p y b)
    (hx' : VBound p (j.D x) d) (hy' : VBound p (j.D y - dy) e)
    (hn : VBound p (n : PadicAlgCl p) c)
    (h₀ : l ≤ a+n*b) (h₁ : l ≤ d+n*b) (h₂ : l ≤ a+c+(↑(n-1 : ℕ):ℝ)*b+e) :
    VBound p (j.D (x*y^n) - ((x : ℂ_[p])*n*(y : ℂ_[p])^(n-1)*dy)) l := by
  simpa only [mul_zero,zero_add] using lift_power n hx hy
    (show VBound p (j.D x-0) d by rwa [sub_zero]) hy' hn h₀ h₁ h₂

lemma integral_unit {x : PadicAlgCl p} (h : JBound x 0 0) (v : VExact p x 0) :
    JExact x 0 (0-1) := (h.exact v).mono (by norm_num)

lemma jpow {x : PadicAlgCl p} (h : JBound x 0 0) (n : ℕ) : JBound (x^n) 0 0 := by
  induction n with
  | zero => rw [pow_zero]; exact JExact.one.bound
  | succ n ih =>
    rw [pow_succ]
    simpa using ih.mul h

lemma jmul {x y : PadicAlgCl p} (h : JBound x 0 0) (k : JBound y 0 0) :
    JBound (x*y) 0 0 := by simpa using h.mul k

lemma junit {x : PadicAlgCl p} (h : JExact x 0 0) : JBound x⁻¹ 0 0 := by
  simpa using h.inv.bound

lemma unit_sub {x : PadicAlgCl p} (j : Jet p) (h : VBound p x 0) :
    j.Proxy (x-1) (j.D x) 0 := by
  simpa using (j.proxy h).sub Jet.Proxy.one

end
section
variable {p : ℕ} [Fact p.Prime] {x : PadicAlgCl p}
    {a b z : ℝ} {j : Jet p} {q : ℕ}

lemma scaled_const (j : Jet p) (n l k : ℕ) (hq : VExact p (q : PadicAlgCl p) z)
    (hz : 0 ≤ z) (h : n = q^(l+1)*k) : j.Proxy (n : PadicAlgCl p) 0 (l*z) := by
  have ha := (JBound.natCast q).exact hq
  have he := (show JExact (q : PadicAlgCl p) z (z-z) by simpa using ha).pow_loss (l+1)
  have hh := he.bound.mul_loss ((JBound.natCast k).mono le_rfl (show 0-z ≤ 0 by linarith))
  rw [h,Nat.cast_mul,Nat.cast_pow]
  exact proxy hh j (by push_cast; linarith) (by push_cast; linarith)

lemma threes {p : ℕ} [Fact p.Prime] :
    VExact p (3 : PadicAlgCl p) (if p = 3 then 1 else 0) := by
  simpa using (VExact.prime (p:=p) (by decide : Nat.Prime 3))

lemma numer (q : ℕ) : VBound p (q : PadicAlgCl p) 0 :=
  (JBound.natCast q).val

end
end SquareProfile
end
