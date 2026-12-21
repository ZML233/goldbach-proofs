import Conjectures.Goldbach.FctBalanced.ShortReduced

/-
SPDX-License-Identifier: Apache-2.0
A short congruence witness forces the distinguished direction.
-/

namespace ShortGrid
open SquareSmall (Form)

lemma coprime_add_power {n a b : ℤ} (h : IsCoprime n a) {k : ℕ} (hb : n ∣ b^k) (c : ℤ) :
    IsCoprime n (a+b*c) := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hn hc
  have h₁ := Int.natCast_dvd.mpr hn
  have h₂ := Int.natCast_dvd.mp (h₁.trans hb)
  rw [Int.natAbs_pow] at h₂
  have h₃ := Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow h₂)
  have h₄ := (dvd_add_left (dvd_mul_of_dvd_left h₃ c)).mp (Int.natCast_dvd.mpr hc)
  exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hn
    (Int.isCoprime_iff_nat_coprime.mp h))) (Int.natCast_dvd.mp h₄)

def Modular (z D n F H : ℤ) : Prop :=
  (n ∣ D ∧ n ∣ F ∧ IsCoprime n (3*H)) ∨
  (9 ∣ z ∧ 3*n ∣ D ∧ 3*n ∣ F ∧ IsCoprime n H)

def Short (neg : Bool) (z D n F H : ℤ) : Prop :=
  2*D^2 * (|H|^3 + if neg then 0 else 3*z*F^2) < z^2*n^6

def Cert (neg : Bool) (z D : ℤ) (g : Form) (r s n : ℤ) : Prop :=
  IsCoprime r s ∧ |g.F r s| ≠ D ∧
  Modular z D n (g.F r s) (g.H r s) ∧ Short neg z D n (g.F r s) (g.H r s)

namespace Initial
variable {neg : Bool} {z D n u v : ℤ} {f : Form}

lemma congruence (hi : Initial neg z D f) (hn : n ∣ D) (hF : n ∣ f.F u v) :
    n ∣ v*(3*f.A*f.H u v + 4*f.disc*v^2) := by
  rw [← Form.T_eq]
  apply (hi.cpJ.of_isCoprime_of_dvd_left hn).dvd_of_dvd_mul_left
  have ha : n ∣ f.a := hi.ha.symm ▸ hn
  apply (dvd_add_right (dvd_mul_of_dvd_left ha (f.S u v))).mp
  rw [← Form.cubic hi.good]
  exact dvd_mul_of_dvd_right hF _

lemma divide (hi : Initial neg z D f) (h : Modular z D n (f.F u v) (f.H u v)) :
    n ∣ v := by
  obtain ⟨k,hk,_⟩ := hi.pow
  have hd : D ∣ f.disc^k := by
    rw [hk,hi.hd]
    split
    · exact pow_dvd_pow_of_dvd (dvd_neg.mpr (dvd_refl _)) _
    exact dvd_refl _
  rcases h with ⟨hn,hF,hc⟩|⟨h₉,hn,hF,hc⟩
  · apply IsCoprime.dvd_of_dvd_mul_right _ (hi.congruence hn hF)
    have h₁ := (hi.cpA.of_isCoprime_of_dvd_left hn).mul_right hc
    convert coprime_add_power h₁ (hn.trans hd) (4*v^2) using 1
    ring
  have ht : n ∣ D := (dvd_mul_left _ _).trans hn
  have h₀ : (9:ℤ) ∣ f.disc := by rw [hi.hd]; split <;> simp [h₉]
  obtain ⟨b,hb⟩ := h₀
  have hx : n ∣ (3*b)^(2*k) := by
    rw [pow_mul]
    exact (ht.trans hd).trans (pow_dvd_pow_of_dvd ⟨b,by rw [hb]; ring⟩ _)
  have h₁ := (hi.cpA.of_isCoprime_of_dvd_left ht).mul_right hc
  have hh := hi.congruence hn hF
  rw [hb,show v*(3*f.A*f.H u v + 4*(9*b)*v^2) =
    3*(v*(f.A*f.H u v + 3*b*(4*v^2))) by ring] at hh
  exact (coprime_add_power h₁ hx (4*v^2)).dvd_of_dvd_mul_right
    ((mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp hh)

lemma negative_height (hi : Initial true z D f) (u v : ℤ) :
    z^2*v^6 ≤ 2*D^2*|f.H u v|^3 := by
  have hz := hi.hz
  have h := f.hess u v
  rw [hi.hd,ite_eq_left rfl] at h
  have h₁ : z*v^2 ≤ f.A*|f.H u v| :=
    le_trans (show z*v^2 ≤ f.A*f.H u v by linarith [sq_nonneg (f.h u v)])
      (mul_le_mul_of_nonneg_left (le_abs_self _) (show 0 < f.A from hi.size.1).le)
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 3
  apply (mul_le_mul_iff_left₀ hz).mp
  linarith only [h₂,mul_le_mul_of_nonneg_right (show f.A^3 ≤ 2*z*D^2 from hi.size.2)
    (show 0 ≤ |f.H u v|^3 by positivity)]

lemma positive_height (hi : Initial false z D f) (u v : ℤ) :
    z^2*v^6 ≤ 2*D^2*(|f.H u v|^3+3*z*(f.F u v)^2) := by
  have hz := hi.hz
  have h := Form.transfer hi.good hi.hA u v
  rw [hi.ha,hi.hd,ite_eq_right (by decide)] at h
  have ht : z^2*v^6 ≤ (f.T u v)^2 := by
    rw [Form.T,hi.hd,ite_eq_right (by decide)]
    have hl : 0 ≤ (f.h u v)^2 * v^2 * (9*(f.h u v)^2+6*z*v^2) := by positivity
    linarith only [hl]
  have hx : f.J^2 ≤ 2*z*D^2 := hi.size
  have hh : (f.H u v)^3 ≤ |f.H u v|^3 := by
    rw [← abs_pow]
    exact le_abs_self _
  linarith only [h,ht,sq_nonneg (f.T u v - 2*f.J*f.F u v),
    mul_le_mul_of_nonneg_left hh (sq_nonneg D),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (f.F u v)),
    show 0 ≤ z*D^2*(f.F u v)^2 by positivity]

theorem no_cert (hi : Initial neg z D f) (hc : Cert neg z D f u v n) : False := by
  obtain ⟨hc,hne,hm,hs⟩ := hc
  have hn := hi.divide hm
  by_cases hv : v = 0
  · rw [hv] at hc hne
    have hu := Int.isUnit_iff.mp (hc.isUnit_of_dvd (dvd_zero _))
    have hD := hi.hD
    rcases hu with h|h <;> simp [Form.F,h,hi.ha,abs_of_pos hD] at hne
  have he := Int.natAbs_le_of_dvd_ne_zero hn hv
  have h₁ : n^6 ≤ v^6 := by
    have hh : |n| ≤ |v| := by
      rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
      exact_mod_cast he
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 6
    simpa only [show (6:ℕ)=2*3 from rfl,pow_mul,sq_abs] using hh'
  have hh := mul_le_mul_of_nonneg_left h₁ (sq_nonneg z)
  apply (not_lt_of_ge hh)
  apply lt_of_le_of_lt _ hs
  cases neg
  · exact hi.positive_height u v
  simpa using hi.negative_height u v

end Initial

theorem Represents.no_cert {neg : Bool} {z D i j n : ℤ} {g : Form}
    (h : Represents neg z D g) (hc : Cert neg z D g i j n) : False := by
  obtain ⟨f,u,v,r,s,hi,hd,rfl⟩ := h
  rw [Cert,Form.move_F,Form.move_H hi.good hd] at hc
  exact hi.no_cert (u:=u*i+r*j) (v:=v*i+s*j) (n:=n) ⟨SquareSmall.coprime_transform hd hc.1,hc.2⟩

end ShortGrid

/-
SPDX-License-Identifier: Apache-2.0
Closed arithmetic checks for small congruence witnesses.
-/

namespace ShortGrid.Verify
open SquareSmall (Form)

def cut (neg : Bool) (z D n F H : ℕ) : Bool :=
  decide (2*D^2 * (H^3 + if neg then 0 else 3*z*F^2) < z^2*n^6)

def tryMod (neg : Bool) (z D n F H : ℕ) : Bool :=
  ((D % n == 0 && F % n == 0 && Nat.gcd n (3*H) == 1) ||
  (z % 9 == 0 && D % (3*n) == 0 && F % (3*n) == 0 && Nat.gcd n H == 1)) &&
  cut neg z D n F H

def fallback (m H z : ℕ) : ℕ :=
  let v := m / Nat.gcd m ((Nat.gcd m H)^128)
  if v % 3 == 0 then
    if z % 9 == 0 then v / 3 else v / Nat.gcd v (3^64)
  else v

def quick (neg : Bool) (z D F H : ℕ) : Bool :=
  let m := Nat.gcd D F
  if Nat.gcd m (3*H) == 1 then cut neg z D m F H
  else tryMod neg z D (fallback m H z) F H

def test (neg : Bool) (z D : ℕ) (g : Form) (r s : ℤ) : Bool :=
  let F := (g.F r s).natAbs
  Nat.gcd r.natAbs s.natAbs == 1 && F != D &&
    quick neg z D F (g.H r s).natAbs

variable {neg : Bool} {z D n : ℕ} {F H : ℤ} {g : Form} {r s : ℤ}

theorem cut_ok (h : cut neg z D n F.natAbs H.natAbs = true) : Short neg z D n F H := by
  have h₁ := Int.ofNat_lt.mpr (of_decide_eq_true h)
  unfold Short
  cases neg <;> simpa only [Bool.false_eq_true,ite_false,ite_true,Int.natCast_mul,
    Int.natCast_add,Int.natCast_pow,Int.natCast_natAbs,Nat.cast_ofNat,sq_abs,
    Int.natCast_zero] using h₁

theorem mod_regular (h₁ : n ∣ D) (h₂ : n ∣ F.natAbs)
    (h₃ : n.gcd (3*H.natAbs) = 1) : Modular z D n F H := by
  refine Or.inl ⟨Int.natCast_dvd_natCast.mpr h₁,Int.natCast_dvd.mpr h₂,?_⟩
  rw [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one,Int.natAbs_natCast,
    Int.natAbs_mul]
  exact h₃

theorem mod_three (hz : 9 ∣ z) (h₁ : 3*n ∣ D) (h₂ : 3*n ∣ F.natAbs)
    (h₃ : n.gcd H.natAbs = 1) : Modular z D n F H := by
  refine Or.inr ⟨by exact_mod_cast hz,by exact_mod_cast h₁,?_,?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using Int.natCast_dvd.mpr h₂
  rwa [Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one,Int.natAbs_natCast]

theorem quick_ok (h : quick neg z D F.natAbs H.natAbs = true) :
    ∃ m : ℤ, Modular z D m F H ∧ Short neg z D m F H := by
  unfold quick at h
  dsimp only at h
  split at h
  · rename_i hc
    exact ⟨_,mod_regular (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) (eq_of_beq hc),cut_ok h⟩
  rw [tryMod,Bool.and_eq_true] at h
  refine ⟨_,?_,cut_ok h.2⟩
  have hm := h.1
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero] at hm
  rcases hm with ⟨⟨h₁,h₂⟩,h₃⟩|⟨⟨⟨hz,h₁⟩,h₂⟩,h₃⟩
  · exact mod_regular h₁ h₂ h₃
  exact mod_three hz h₁ h₂ h₃

theorem test_ok (h : test neg z D g r s = true) : ¬ Represents neg z D g := by
  intro he
  simp only [test,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨n,hn,hs⟩ := quick_ok h.2
  apply he.no_cert (i:=r) (j:=s) (n:=n)
  refine ⟨Int.isCoprime_iff_nat_coprime.mpr h.1.1,?_,hn,hs⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast h.1.2

/-- One packed witness has a 52-bit nonnegative first coordinate and
a signed second coordinate shifted into 48 bits. -/
def probe (neg : Bool) (z D : ℕ) (g : Form) (data : ℕ) : ℕ :=
  let r := data % 4503599627370496
  let s := data / 4503599627370496 % 281474976710656
  if test neg z D g r ((s:ℤ)-140737488355328) then
    data / 1267650600228229401496703205376
  else 0

theorem probe_ok {data : ℕ} (h : probe neg z D g data ≠ 0) :
    ¬ Represents neg z D g := by
  simp only [probe] at h
  split at h
  · rename_i he
    exact test_ok he
  contradiction

end ShortGrid.Verify

/-
SPDX-License-Identifier: Apache-2.0
Finite ranges and checks for a single pair of discriminant and cubic.
-/

namespace ShortGrid
open SquareSmall (Form)

def cap (neg : Bool) : ℕ := if neg then 409160 else 3000

def allowance (neg : Bool) (z : ℕ) : ℕ :=
  if z % 3 == 0 then
    if z % 2 == 0 then (if neg then 3736 else 100)
    else (if neg then 9246 else 100)
  else if z % 2 == 0 then (if neg then 165322 else 3000)
  else cap neg

def Base (neg : Bool) (z : ℕ) := 1 < z ∧ z ≠ 3 ∧ z ≤ allowance neg z

lemma Base.le {neg : Bool} {z : ℕ} (hz : Base neg z) : z ≤ cap neg := by
  apply hz.2.2.trans
  unfold allowance cap
  split_ifs <;> decide

/-- The exponent is 2k+1, with k in this list. -/
def indices (z : ℕ) : List ℕ :=
  5 :: if 2123 < z then [] else
  6 :: if 68 < z then [] else
  8 :: if 31 < z then [] else
  9 :: if 12 < z then [] else
  11 :: 12 :: if 6 < z then [] else
  14 :: if 5 < z then [] else
  15 :: if 3 < z then [] else
  18 :: 20 :: if 2 < z then [] else
  [21,23,26,29,30]

def limit (neg : Bool) (z D : ℕ) :=
  (if neg then 2 else 2) * z * D^2

def top : ℕ := 902576261010649

def Large (neg : Bool) (z k : ℕ) := top < limit neg z (z^k)

def Excluded (neg : Bool) (z : ℕ) (g : Form) :=
  ∀ k ∈ indices z, Large neg z k → ¬ Represents neg z (↑(z^k:ℕ)) g

def Clear (neg : Bool) (g : Form) :=
  ∀ z : ℕ, Base neg z → Reduced neg z g → Excluded neg z g

namespace Verify

variable {neg : Bool} {z D k data : ℕ} {g : Form}

def single (neg : Bool) (z : ℕ) (g : Form) (data k : ℕ) : ℕ :=
  let d := z^k
  if limit neg z d ≤ top then data else probe neg z d g data

def powers (neg : Bool) (z : ℕ) (g : Form) (l : List ℕ) (data : ℕ) : ℕ :=
  l.foldl (fun d k => if d == 0 then 0 else single neg z g d k) data

theorem powers_ok {l : List ℕ} (h : powers neg z g l data ≠ 0) :
    data ≠ 0 ∧ ∀ k ∈ l, Large neg z k → ¬ Represents neg z (↑(z^k:ℕ)) g := by
  induction l generalizing data with
  | nil => exact ⟨h,by simp⟩
  | cons a l ih =>
    rw [powers,List.foldl_cons] at h
    obtain ⟨hm,hh⟩ := ih h
    split at hm
    · contradiction
    rename_i hn
    refine ⟨by simpa using hn,?_⟩
    intro k hk hl
    rcases List.mem_cons.mp hk with rfl|ht
    · rw [single] at hm
      rw [ite_eq_right (not_le.mpr hl)] at hm
      exact probe_ok hm
    exact hh k ht hl

def safeBase (neg : Bool) (z : ℕ) : Bool :=
  decide (1 < z) && z != 3 && decide (z ≤ allowance neg z)

theorem safeBase_ok (h : Base neg z) : safeBase neg z = true := by
  simp [safeBase,h.1,h.2.1,h.2.2]

def select (neg : Bool) (z : ℕ) (g : Form) : Bool :=
  safeBase neg z &&
    (z % 3 != 0 || (g.a.natAbs % 3 == 0 && g.e.natAbs % 3 == 0)) &&
    Nat.gcd (Nat.gcd g.A.natAbs g.B.natAbs) g.C.natAbs == 1

theorem select_ok (h : Base neg z) (hg : Reduced neg z g) : select neg z g = true := by
  simp only [select,safeBase_ok h,hg.content,beq_self_eq_true,Bool.true_and,Bool.and_true,
    Bool.or_eq_true,bne_iff_ne,Bool.and_eq_true,beq_iff_eq]
  by_cases h₃ : 3 ∣ z
  · obtain ⟨ha,he⟩ := hg.at3 (by exact_mod_cast h₃)
    right
    rw [← Nat.dvd_iff_mod_eq_zero,← Nat.dvd_iff_mod_eq_zero]
    exact ⟨Int.natCast_dvd.mp ha,Int.natCast_dvd.mp he⟩
  exact Or.inl (mt Nat.dvd_of_mod_eq_zero h₃)

def handle (neg : Bool) (g : Form) (data : ℕ) : ℕ :=
  let z := g.disc.natAbs
  if select neg z g then powers neg z g (indices z) data else data

theorem handle_ok (h : handle neg g data ≠ 0) : Clear neg g := by
  intro z hz hg
  have he : g.disc.natAbs = z := by rw [hg.hd]; split <;> simp
  simp only [handle,he,select_ok hz hg,ite_true] at h
  exact (powers_ok h).2

def atEntry (neg : Bool) (a b c e : ℤ) (data : ℕ) : ℕ :=
  let t := b*c-a*e
  if t.natAbs % 2 == 0 then handle neg ⟨a,b,c,e,t/2⟩ data else data

theorem atEntry_ok (h : atEntry neg g.a g.b g.c g.e data ≠ 0) : Clear neg g := by
  intro z hz hg
  have ht := hg.good.symm
  have h₁ : (2*g.B).natAbs % 2 = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero]
    exact Int.natCast_dvd.mp (dvd_mul_right (2:ℤ) _)
  simp only [atEntry,ht,h₁,beq_self_eq_true,ite_true,
    show 2*g.B/2 = g.B by omega] at h
  exact handle_ok h z hz hg

end Verify
end ShortGrid
