import Conjectures.Goldbach.FcxSquareLarge.EndRoutes

/-
SPDX-License-Identifier: Apache-2.0
Adapted from FcxSquareSmall and FctBalanced.
-/
namespace EndGrid
open SquareSmall SquareSmall.Verify

def cap (_neg : Bool) : ℕ := 225000

def Base (neg : Bool) (z : ℕ) :=
  1 < z ∧ z ≤ cap neg ∧ (neg = true → ¬IsSquare (3*z))

lemma Base.le {neg : Bool} {z : ℕ} (hz : Base neg z) : z ≤ cap neg := hz.2.1

def indices (z : ℕ) : List ℕ :=
  5 :: if 12549 < z then [] else
  6 :: if 1362 < z then [] else
  8 :: 9 :: 11 :: 12 :: if 68 < z then [] else
  [14,15,18,20,21,23,26,29,30,33,35,36,39,41,44,48,50,51,53,54,56,63,65,68,69,74,75,78,81,83,86]

def FitsRange (z k : ℕ) := 2^35 < z*(z^k)^2 ∧ (k=5 ∨ z*(z^k)^2 < 2^177)
def Excluded (neg : Bool) (z : ℕ) (g : Form) :=
  ∀ k ∈ indices z, FitsRange z k → ¬ Solves neg z (↑(z^k:ℕ)) g

def Clear (neg : Bool) (g : Form) :=
  ∀ z : ℕ, Base neg z → Reduced neg z g → Excluded neg z g

namespace Verify
variable {neg : Bool} {z D k data : ℕ} {x : Raw} {g : Form}

def safeBase (neg : Bool) (z : ℕ) : Bool :=
  decide (1 < z) && decide (z ≤ 225000) &&
    (if neg && z % 3 == 0 then (Nat.sqrt (3*z))^2 != 3*z else true)

lemma safeBase_ok (hz : Base neg z) : safeBase neg z = true := by
  have h₁ : z ≤ 225000 := hz.le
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
    if 2^35 < z*D^2 ∧ (k=5 ∨ z*D^2 < 2^177) then Read.test neg z D x d else d) data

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
      simp only [hr.1,hr.2,true_and,ite_true] at hm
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
end EndGrid
