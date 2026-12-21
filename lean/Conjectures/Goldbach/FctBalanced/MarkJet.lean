import Conjectures.Goldbach.FctBalanced.Entries

/-
SPDX-License-Identifier: Apache-2.0
Local parameters at the four marked directions. In the exterior
case the parameter is t or the reciprocal of t.
-/
noncomputable section
namespace SquareProfile
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

section
variable {p : ℕ} [Fact p.Prime] {t i a b e : PadicAlgCl p} {w c d k m l : ℝ}

lemma reciprocal_equation (ht : t ≠ 0) (he : t^2-1=b*t) :
    t⁻¹^2-1=(-b)*t⁻¹ := by
  field_simp
  linear_combination -he

lemma positive_mark (ht : VExact p t d) (hb : VExact p b m) (he : t^2-1=b*t)
    (hd : 0 < d) : m+d=0 := by
  have h := hb.mul ht
  rw [← he,sub_eq_add_neg,add_comm] at h
  exact h.unique (VExact.one.neg.add_of_lt (ht.pow 2).bound (by push_cast; linarith))

lemma unit_mark (ht : t ≠ 0) (hb : VExact p b m) (he : t^2-1=b*t)
    (hm : 0 ≤ m) : VExact p t 0 := by
  have hv := val ht
  rcases lt_trichotomy (padVal t) 0 with h|h|h
  · have he' := reciprocal_equation ht he
    linarith [positive_mark hv.inv hb.neg he' (by linarith)]
  · rwa [h] at hv
  linarith [positive_mark hv hb he h]

lemma solve_short (ht : VExact p t d) (hb : JExact b (-c) (-c-l))
    (he : t^2-1=b*t) (hd : 0 ≤ d) (hc : 0 < c) (hl : 0 ≤ l) :
    JExact t c (c-l) := by
  have ht' : VExact p t c := by
    have hu := (ht.bound.mono hd).pow 2
    simp only [mul_zero] at hu
    have hq := (hu.sub VExact.one.bound)
    rw [he] at hq
    have he' := (hb.val.mul ht).bound_iff.mp hq
    have eq := positive_mark ht hb.val he (by linarith)
    rwa [show c=d by linarith]
  have h2 : VBound p (2 : PadicAlgCl p) 0 := by simpa using numer (p:=p) 2
  have hv := hb.val.sub_of_lt (h2.mul ht'.bound) (by linarith)
  refine ⟨ht',fun j => ?_⟩
  have h₁ := ((j.proxy (ht'.bound.mono hc.le)).pow 2)
  simp only [mul_zero] at h₁
  have h₂ := ((h₁.sub Jet.Proxy.one).err).mono (show -l ≤ 0 by linarith)
  have h₃ := ((j.proxy hb.val.bound).mul (j.proxy ht'.bound)).err.mono
    (show -l ≤ -c+c by linarith)
  have h₄ := (ht'.coe.bound.mul (hb.der j)).mono (show -l ≤ c+(-c-l) by linarith)
  rw [he] at h₂
  refine cancel hv.coe (((h₂.sub h₃).sub h₄).congr ?_) (by linarith)
  simp only [PadicComplex.coe_eq,map_sub,map_mul,map_ofNat]
  norm_num
  ring

lemma j_coefficient (h2 : VExact p (2 : PadicAlgCl p) w)
    (hi : i^2 = -1) (hA : JExact (A a) k (k-l)) (hl : 1 ≤ l) :
    JExact (2*i*A a) (w+k) (w+k-l) := by
  have hu := (i_jet hi h2).mono (show 0-l ≤ -w by linarith [h2.two_le])
  have hh := (JExact.two_of h2).mono (show w-l ≤ w-1 by linarith)
  simpa using (hh.mul_loss hu).mul_loss hA

end

variable {p : Nat.Primes} {t b : PadicAlgCl p.val} {c l : ℝ}

lemma short_chart (ht : t ≠ 0) (hb : JExact b (-c) (-c-l))
    (he : t^2-1=b*t) (hc : 0 < c) (hl : 0 ≤ l) :
    Chart t 0 c (c-l) ∧ |padVal t| = c := by
  have hv := val ht
  rcases le_total 0 (padVal t) with h|h
  · have hj := solve_short hv hb he h hc hl
    exact ⟨Chart.direct hj.bound,by rw [abs_of_nonneg h]; exact hj.val.log_eq⟩
  have hj := solve_short hv.inv hb.neg (reciprocal_equation ht he) (by linarith) hc hl
  exact ⟨Chart.inverse ht hj.bound,by rw [abs_of_nonpos h]; exact hv.inv.unique hj.val⟩

end SquareProfile
end
