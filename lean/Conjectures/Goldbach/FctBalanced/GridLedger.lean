import Conjectures.Goldbach.FctBalanced.GridDivisor

/-
SPDX-License-Identifier: Apache-2.0
Reading the two coordinates of a primitive direction and computing a
usable part of its congruence modulus.
-/
namespace HighGrid.Read
open SquareSmall SquareSmall.Verify

def unit : ℕ := 1099511627776
def bias : ℕ := 549755813888
def width : ℕ := 1208925819614629174706176
def r (a : ℕ) := a % unit
def s (a : ℕ) := a / unit % unit
def vec (a : ℕ) : Vector := (r a,↑(s a)-bias)

def signedForm (x : Raw) : Form :=
  ⟨x.a,x.b,↑x.p-x.q,↑x.t-x.w,((x.bp:ℤ)-x.bm)/2⟩

def posH (x : Raw) (r s m : ℕ) :=
  let v := (delta s m)^2
  decide (x.am*r^2 + (x.bm*s+x.bp*m)*r + x.cm*v <
    x.ap*r^2 + (x.bp*s+x.bm*m)*r + x.cp*v)

def three (neg : Bool) (z : ℕ) := z % 9 == 0 || (!neg && z == 3)

def chooseMod (neg : Bool) (z D F H : ℕ) : ℕ :=
  let a := Nat.gcd D F
  if Nat.gcd a (3*H) == 1 then a else
  let b := a / Nat.gcd a ((Nat.gcd a H)^128)
  if b % 3 == 0 then
    if three neg z then b / 3 else b / Nat.gcd b (3^128)
  else b

def useMod (neg : Bool) (z D n F H : ℕ) :=
  ((D % n == 0 && F % n == 0 && Nat.gcd n (3*H) == 1) ||
    (three neg z && D % (3*n) == 0 && F % (3*n) == 0 && Nat.gcd n H == 1))

def validDirection (neg : Bool) (z D n F H a : ℕ) :=
  Nat.gcd (r a) (delta (s a) bias) == 1 && F != D && useMod neg z D n F H

variable {neg : Bool} {z D n a : ℕ} {x : Raw} {g : Form} {F H : ℤ}

lemma recover (hf : x.Fits g) : signedForm x = g := by
  have hb := hf.B
  cases g with
  | mk a b c e B =>
    have ⟨ha,hb',hc,he,_⟩ := hf
    change a=x.a at ha
    change b=x.b at hb'
    change c=↑x.p-x.q at hc
    change e=↑x.t-x.w at he
    change 2*B=↑x.bp-x.bm at hb
    simp only [signedForm,ha,hb',hc,he,← hb]
    congr 1
    omega

lemma positive (hf : x.Fits g) (hr : posH x (r a) (s a) bias = true) :
    0 < g.H (vec a).1 (vec a).2 := by
  have hh := Int.ofNat_lt.mpr (of_decide_eq_true hr)
  push_cast at hh
  rw [Raw.cast_delta_sq] at hh
  rw [Form.H,hf.A,hf.C]
  simp only [vec]
  rw [hf.B]
  linarith only [hh]

lemma legal_ok (h : useMod neg z D n F.natAbs H.natAbs = true) :
    Legal neg z D n F H := by
  simp only [useMod,three,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    beq_iff_eq,← Nat.dvd_iff_mod_eq_zero] at h
  rcases h with ⟨⟨h₁,h₂⟩,h₃⟩|⟨⟨⟨hz,h₁⟩,h₂⟩,h₃⟩
  · exact .inl (mod_regular h₁ h₂ h₃)
  rcases hz with hz|⟨hn,hz⟩
  · exact .inl (mod_three hz h₁ h₂ h₃)
  refine .inr ⟨hn,by exact_mod_cast hz,by exact_mod_cast h₁,?_,?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using Int.natCast_dvd.mpr h₂
  rwa [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one,Int.natAbs_natCast]

lemma direction_ok (hf : x.Fits g)
    (h : validDirection neg z D n (x.valF (r a) (s a) bias) (x.valH (r a) (s a) bias) a = true) :
    Witness neg z D n g (vec a).1 (vec a).2 := by
  rw [hf.valF,hf.valH] at h
  simp only [validDirection,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  refine ⟨?_,?_,legal_ok h.2⟩
  · rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one]
    simp only [vec,Int.natAbs_natCast,← delta_eq (show (s a:ℤ)-bias=(s a:ℤ)-bias by rfl)]
    exact h.1.1
  rw [← Int.natCast_natAbs]
  exact_mod_cast h.1.2

end HighGrid.Read

/-
SPDX-License-Identifier: Apache-2.0
Integer verification for one direction, a root, or an interval.
-/
namespace HighGrid.Read
open SquareSmall SquareSmall.Verify

def direct (neg : Bool) (z D : ℕ) (x : Raw) (a : ℕ) :=
  let F := x.valF (r a) (s a) bias
  let H := x.valH (r a) (s a) bias
  let n := chooseMod neg z D F H
  validDirection neg z D n F H a &&
    if neg then decide (2^202*H^3 < z^3*n^6)
    else decide (2*D^2*H^3+4*2^202*F^2 < z^2*n^6)

def root (z D : ℕ) (x : Raw) (a : ℕ) :=
  let F := x.valF (r a) (s a) bias
  let H := x.valH (r a) (s a) bias
  let n := chooseMod true z D F H
  let b := Nat.sqrt H
  validDirection true z D n F H a && F == 0 && H == b^2 && factorCheck z n (D*b^3/n)

def piece (neg : Bool) (z D : ℕ) (x : Raw) (a l h : ℕ) :=
  let F := x.valF (r a) (s a) bias
  let H := x.valH (r a) (s a) bias
  let n := chooseMod neg z D F H
  validDirection neg z D n F H a && posH x (r a) (s a) bias &&
    decide (4*D^2*H < l^2*n^2) && decide (8*h*F^2 < H^2*n^2)

def tri (z D : ℕ) (x : Raw) (a l h : ℕ) :=
  let b := a/width
  let c := b/width
  let g := signedForm x
  piece true z D x a l h && piece true z D x b l h && piece true z D x c l h &&
    decide (dot g (vec a) (vec b)*dot g (vec b) (vec c)*dot g (vec c) (vec a) ≤ 0)

variable {neg : Bool} {z D a l h : ℕ} {x : Raw} {g : Form}

lemma direct_ok (hf : x.Fits g) (hv : direct neg z D x a = true) : ¬ Solves neg z D g := by
  intro hg
  simp only [direct,Bool.and_eq_true] at hv
  have hw := direction_ok hf hv.1
  apply hg.no_small hw
  have hc := hv.2
  unfold Small
  cases neg
  · have ht := Int.ofNat_lt.mpr (of_decide_eq_true hc)
    simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow,Nat.cast_ofNat] at ht
    conv_lhs at ht =>
      rw [hf.valH,Int.natCast_natAbs,hf.valF,Int.natCast_natAbs,sq_abs]
    exact ht
  have ht := Int.ofNat_lt.mpr (of_decide_eq_true hc)
  simp only [Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat] at ht
  conv_lhs at ht => rw [hf.valH,Int.natCast_natAbs]
  exact ht

lemma root_ok (hf : x.Fits g) (hv : root z D x a = true) : ¬ Solves true z D g := by
  intro hg
  simp only [root,Bool.and_eq_true,beq_iff_eq] at hv
  have hw := direction_ok hf hv.1.1.1
  have hz := hv.1.1.2
  rw [hf.valF,Int.natAbs_eq_zero] at hz
  apply hg.no_root hw hz _ hv.2
  exact (hf.valH _ _ _).symm.trans hv.1.2

lemma piece_ok (hf : x.Fits g) (hv : piece neg z D x a l h = true) :
    Fit neg z D g (vec a) l h := by
  simp only [piece,Bool.and_eq_true,decide_eq_true_eq] at hv
  have hp := positive hf hv.1.1.2
  refine ⟨_,direction_ok hf hv.1.1.1,hp,by positivity,?_⟩
  have h₁ := Int.ofNat_lt.mpr hv.1.2
  have h₂ := Int.ofNat_lt.mpr hv.2
  simp only [Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat] at h₁ h₂
  simp only [vec] at hp
  conv_lhs at h₁ => rw [hf.valH,Int.natCast_natAbs,abs_of_pos hp]
  conv_lhs at h₂ => rw [hf.valF,Int.natCast_natAbs,sq_abs]
  conv_rhs at h₂ => lhs; rw [hf.valH,Int.natCast_natAbs,sq_abs]
  exact ⟨h₁,h₂⟩

lemma tri_ok (hf : x.Fits g) (hv : tri z D x a l h = true) : Excludes true z D g l h := by
  simp only [tri,Bool.and_eq_true,decide_eq_true_eq,recover hf] at hv
  exact (piece_ok hf hv.1.1.1).triple (piece_ok hf hv.1.1.2) (piece_ok hf hv.1.2) hv.2

end HighGrid.Read

/-
SPDX-License-Identifier: Apache-2.0
An interval certificate is a chain of at most four overlapping
intervals. Endpoints and directions are stored as natural numbers.
-/
namespace HighGrid.Read
open SquareSmall SquareSmall.Verify

def level : ℕ := 295147905179352825856

def batch (neg : Bool) (z D : ℕ) (x : Raw) (l h a : ℕ) :=
  if neg then tri z D x a l h else piece false z D x a l h

def length (neg : Bool) : ℕ :=
  if neg then 1766847064778384329583297500742918515827483896875618958121606201292619776
  else width

def chain (neg : Bool) (z D : ℕ) (x : Raw) : ℕ → ℕ → ℕ → ℕ
  | 0,l,a => if batch neg z D x l level a then a / length neg else 0
  | k+1,l,a =>
    let h := a % level
    let b := a / level
    if batch neg z D x l h b then chain neg z D x k h (b / length neg) else 0

def allowed (z D l : ℕ) :=
  decide (l ≤ 76000) || decide (l^9 ≤ 2*(z*D^2)^4)

def test (neg : Bool) (z D : ℕ) (x : Raw) (a : ℕ) : ℕ :=
  if x.a == 0 && direct neg z D x (1+bias*unit) then a
  else if a % 2 == 0 then
    if direct neg z D x (a/2) then a/2/width else 0
  else if a % 4 == 3 then
    if neg && root z D x (a/4) then a/4/width else 0
  else
    let l := (a/16) % level
    if allowed z D l then chain neg z D x (a/4 % 4) l (a/16/level) else 0

variable {neg : Bool} {z D a l h k : ℕ} {x : Raw} {f g : Form}

lemma batch_ok (hf : x.Fits g) (hb : batch neg z D x l h a = true) :
    Excludes neg z D g l h := by
  cases neg
  · exact (piece_ok hf hb).single
  exact tri_ok hf hb

lemma chain_ok (hf : x.Fits g) (hc : chain neg z D x k l a ≠ 0) :
    Excludes neg z D g l level := by
  induction k generalizing l a with
  | zero =>
    rw [chain] at hc
    split at hc
    · exact batch_ok hf (by assumption)
    contradiction
  | succ k ih =>
    rw [chain] at hc
    split at hc
    · rename_i hb
      intro f u v r s hi hd he hl hh
      rcases le_total f.A ((a % level:ℕ):ℤ) with h|h
      · exact batch_ok hf hb f u v r s hi hd he hl h
      exact ih hc f u v r s hi hd he h hh
    contradiction

lemma height_ok (hi : Input neg z D f) (hl : allowed z D l = true) :
    (l:ℤ) ≤ f.A ∧ f.A ≤ level := by
  have hp := hi.pos
  constructor
  · simp only [allowed,Bool.or_eq_true,decide_eq_true_eq] at hl
    rcases hl with h|h
    · exact le_trans (show (l:ℤ) ≤ 76000 by exact_mod_cast h) hi.floor
    have hv : (l:ℤ)^9 ≤ f.A^9 := le_trans (by exact_mod_cast h) hi.large
    exact le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity) hv
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    (hi.roof.trans (by decide +kernel : (2:ℤ)^202 ≤ (level:ℤ)^3))

lemma test_ok (hf : x.Fits g) (hc : test neg z D x a ≠ 0) : ¬ Solves neg z D g := by
  unfold test at hc
  split at hc
  · rename_i h
    exact direct_ok hf (Bool.and_eq_true _ _ |>.mp h).2
  split at hc
  · split at hc
    · exact direct_ok hf (by assumption)
    contradiction
  split at hc
  · split at hc
    · rename_i h
      simp only [Bool.and_eq_true] at h
      rw [h.1]
      exact root_ok hf h.2
    contradiction
  dsimp only at hc
  split at hc
  · rename_i h
    rintro ⟨f,u,v,r,s,hi,hd,he⟩
    obtain ⟨hl,hr⟩ := height_ok hi h
    exact chain_ok hf hc f u v r s hi hd he hl hr
  contradiction

end HighGrid.Read

/-
SPDX-License-Identifier: Apache-2.0
Exponent ranges, coefficient filters and the list of tests for one form.
-/
namespace HighGrid
open SquareSmall SquareSmall.Verify

def cap (_neg : Bool) : ℕ := 14500

def Base (neg : Bool) (z : ℕ) :=
  1 < z ∧ z ≤ cap neg ∧ (neg = true → ¬IsSquare (3*z))

lemma Base.le {neg : Bool} {z : ℕ} (hz : Base neg z) : z ≤ cap neg := hz.2.1

def indices (z : ℕ) : List ℕ :=
  5 :: if 3310 < z then [] else
  6 :: if 492 < z then [] else
  8 :: 9 :: 11 :: 12 :: if 38 < z then [] else
  [14,15,18,20,21,23,26,29,30,33,35,36,39,41,44,48,50,51,53,54,56,63,65,68,69,74,75]

def FitsRange (z k : ℕ) := z*(z^k)^2 < 2^152
def Excluded (neg : Bool) (z : ℕ) (g : Form) :=
  ∀ k ∈ indices z, FitsRange z k → ¬ Solves neg z (↑(z^k:ℕ)) g

def Clear (neg : Bool) (g : Form) :=
  ∀ z : ℕ, Base neg z → Reduced neg z g → Excluded neg z g

namespace Verify
variable {neg : Bool} {z D k data : ℕ} {x : Raw} {g : Form}

def safeBase (neg : Bool) (z : ℕ) : Bool :=
  decide (1 < z) && decide (z ≤ 14500) &&
    (if neg && z % 3 == 0 then (Nat.sqrt (3*z))^2 != 3*z else true)

lemma safeBase_ok (hz : Base neg z) : safeBase neg z = true := by
  have h₁ : z ≤ 14500 := hz.le
  simp only [safeBase,decide_eq_true hz.1,decide_eq_true h₁,Bool.true_and]
  split
  · rename_i h
    rw [bne_iff_ne]
    intro he
    apply hz.2.2 (Bool.and_eq_true _ _ |>.mp h).1
    exact ⟨Nat.sqrt (3*z),by rw [← sq]; exact he.symm⟩
  rfl

def run (neg : Bool) (z : ℕ) (x : Raw) (l : List ℕ) (data : ℕ) : ℕ :=
  l.foldl (fun d k => if d == 0 then 0 else
    let D := z^k
    if z*D^2 < 2^152 then Read.test neg z D x d else d) data

lemma run_ok {l : List ℕ} (hf : x.Fits g) (h : run neg z x l data ≠ 0) :
    data ≠ 0 ∧ ∀ k ∈ l, FitsRange z k → ¬ Solves neg z (↑(z^k:ℕ)) g := by
  induction l generalizing data with
  | nil => exact ⟨h,by simp⟩
  | cons a l ih =>
    rw [run,List.foldl_cons] at h
    obtain ⟨hm,hh⟩ := ih h
    split at hm
    · contradiction
    rename_i hn
    refine ⟨by simpa using hn,?_⟩
    intro k hk hr
    rcases List.mem_cons.mp hk with rfl|g
    · unfold FitsRange at hr
      simp only [hr,ite_true] at hm
      exact Read.test_ok hf hm
    exact hh k g hr

def prefilter (neg : Bool) (x : Raw) (z : ℕ) : Bool :=
  safeBase neg z &&
    (z % 3 != 0 || (x.a % 3 == 0 && delta x.t x.w % 3 == 0)) &&
    Nat.gcd (Nat.gcd (delta x.ap x.am) (x.mid/2)) (delta x.cp x.cm) == 1

lemma prefilter_ok (hf : x.Fits g) (hz : Base neg z) (hg : Reduced neg z g) :
    prefilter neg x z = true := by
  rw [prefilter,hf.mid,delta_eq hf.A,delta_eq hf.C,
    delta_eq hf.e,← show g.a.natAbs=x.a by rw [hf.a,Int.natAbs_natCast],
    show 2*g.B.natAbs/2 = g.B.natAbs by omega]
  simp only [safeBase_ok hz,hg.content,beq_self_eq_true,Bool.true_and,Bool.and_true,
    Bool.or_eq_true,bne_iff_ne,Bool.and_eq_true,beq_iff_eq]
  by_cases h₃ : 3 ∣ z
  · obtain ⟨ha,he⟩ := hg.at3 (by exact_mod_cast h₃)
    right
    rw [← Nat.dvd_iff_mod_eq_zero,← Nat.dvd_iff_mod_eq_zero]
    exact ⟨Int.natCast_dvd.mp ha,Int.natCast_dvd.mp he⟩
  exact Or.inl (mt Nat.dvd_of_mod_eq_zero h₃)

def check (neg : Bool) (x : Raw) (data : ℕ) : ℕ :=
  if x.mid % 2 == 0 then
    let z := x.mag
    if prefilter neg x z then run neg z x (indices z) data else data
  else data

theorem sound (h : check neg x data ≠ 0) (hf : x.Fits g) (hz : Base neg z)
    (hg : Reduced neg z g) : Excluded neg z g := by
  have h₁ : x.mid % 2 = 0 := by rw [hf.mid]; omega
  have h₂ : x.mag = z := by rw [hf.mag,hg.hd]; split <;> simp
  simp only [check,h₁,h₂,beq_self_eq_true,ite_true,prefilter_ok hf hz hg] at h
  exact (run_ok hf h).2

end Verify
end HighGrid
