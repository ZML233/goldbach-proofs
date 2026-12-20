import Mathlib

open Finset Filter Topology

noncomputable section
namespace OppositeT75

def res (W : ℕ) (r : Bool) : ℕ := if r then 1 else W - 1
def sig (r : Bool) : ℤ := if r then 1 else -1

variable {W M a b c d n q : ℕ} {r s : Bool}

lemma res_lt (hw : 2 ≤ W) (r : Bool) : res W r < W := by
  cases r <;> simp [res] <;> omega

lemma res_coprime (hw : 2 ≤ W) (r : Bool) : Nat.Coprime (res W r) W := by
  cases r
  · exact (Nat.coprime_self_sub_left (by omega : 1 ≤ W)).mpr (by simp)
  · exact Nat.coprime_one_left _

lemma res_congr (hw : 2 ≤ W) (r : Bool) :
    (res W r : ℤ) ≡ sig r [ZMOD (W : ℤ)] := by
  cases r
  · simp only [res,sig,Bool.false_eq_true,ite_false,Nat.cast_sub (show 1 ≤ W by omega),Nat.cast_one]
    rw [Int.modEq_iff_dvd]
    convert dvd_neg.mpr (dvd_refl (W:ℤ)) using 1
    ring
  · simp [res,sig]

lemma cdvd_res (hw : 2 ≤ W) (hr : a % W = res W r) :
    (a : ℤ) ≡ sig r [ZMOD (W:ℤ)] := by
  have hm : a ≡ res W r [MOD W] := by rw [Nat.ModEq,hr,Nat.mod_eq_of_lt (res_lt hw r)]
  exact (Int.natCast_modEq_iff.mpr hm).trans (res_congr hw r)

lemma good_mod (hw : 2 ≤ W) (hd : d % W = res W r)
    (hq : q % W = res W s) (hn : (n:ℤ) = (d:ℤ)*q + (if r = s then (-2:ℤ) else 2)) :
    W.Coprime n := by
  have hf : (n : ℤ) ≡ (if r = s then (-1:ℤ) else 1) [ZMOD (W:ℤ)] := by
    rw [hn]
    have h := ((cdvd_res hw hd).mul (cdvd_res hw hq)).add
      (Int.ModEq.refl (if r = s then (-2:ℤ) else 2))
    convert h using 1
    cases r <;> cases s <;> norm_num [sig]
  apply Nat.coprime_of_dvd
  intro p hp hpW hpn
  have h : (p:ℤ) ∣ (if r = s then (-1:ℤ) else 1) :=
    (hf.of_dvd (Int.natCast_dvd_natCast.mpr hpW)).dvd_iff.mp (Int.natCast_dvd_natCast.mpr hpn)
  apply hp.not_dvd_one
  by_cases hh : r = s <;> simpa [hh] using Int.natCast_dvd.mp h

lemma combine_res (hw : 2 ≤ W) (hM : 1 ≤ M) (hcop : W.Coprime M)
    (r : Bool) (hc : c < M) (hc' : c.Coprime M) :
    ∃ z : ℕ, z < W * M ∧ z.Coprime (W * M) ∧
      ∀ q : ℕ, (q % W = res W r ∧ q % M = c ↔ q % (W * M) = z) := by
  let v := Nat.chineseRemainder hcop (res W r) c
  have hv : v.val < W * M := Nat.chineseRemainder_lt_mul hcop _ _ (by omega) (by omega)
  refine ⟨v.val,hv,Nat.Coprime.mul_right ?_ ?_,?_⟩
  · rw [Nat.Coprime,v.property.1.gcd_eq]
    exact res_coprime hw r
  · rw [Nat.Coprime,v.property.2.gcd_eq]
    exact hc'
  · intro q
    have H : (q ≡ v.val [MOD W] ∧ q ≡ v.val [MOD M]) ↔ q ≡ v.val [MOD W*M] :=
      Nat.modEq_and_modEq_iff_modEq_mul hcop
    simp only [Nat.ModEq,Nat.mod_eq_of_lt hv] at H
    have h1 : v.val % W = res W r := by simpa [Nat.ModEq,Nat.mod_eq_of_lt (res_lt hw r)] using v.property.1
    have h2 : v.val % M = c := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hc] using v.property.2
    rwa [h1,h2] at H

end OppositeT75
