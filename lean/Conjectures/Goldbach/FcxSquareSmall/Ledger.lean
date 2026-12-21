import Conjectures.Goldbach.FcxSquareSmall.Inspect

/-
SPDX-License-Identifier: Apache-2.0
Finite ranges and checks for a single pair of discriminant and cubic.
-/

namespace SquareSmall

def cap (neg : Bool) : ℕ := if neg then 409160 else 31468

def allowance (neg : Bool) (z : ℕ) : ℕ :=
  if z % 3 == 0 then
    if z % 2 == 0 then (if neg then 3736 else 287)
    else (if neg then 9246 else 711)
  else if z % 2 == 0 then (if neg then 165322 else 12714)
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
  (if neg then 2 else 1) * z * D^2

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
end SquareSmall
