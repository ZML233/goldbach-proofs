import Conjectures.Goldbach.FcxSquareSum.PositiveReduce
import Conjectures.Goldbach.FcxSquareSum.PositiveBound
import Conjectures.Goldbach.FcxSquareSum.PositiveNine

/-
SPDX-License-Identifier: Apache-2.0
Single-direction and four-line certificates with a preceding congruence test.
-/
namespace PositiveGrid.Verify
open SquareSmall (Form Reduced)
open SquareSmall.Verify (Raw)
open EndGrid (indices FitsRange Base)
open EndGrid.Read (bundle ray_ok r s bias width unit valid valid_ok direct)

variable {x : Raw} {g : Form} {z D k data a : ℕ}

lemma direct_ok (hf : x.Fits g) (h : direct false z D x a = true) :
    ¬Solves z D g := by
  intro hg
  simp only [direct,Bool.and_eq_true] at h
  apply ordinary hg (valid_ok hf h.2)
  have hh := h.1
  generalize HighGrid.Read.chooseMod true z D _ _ = n at hh ⊢
  rw [hf.valF,hf.valH] at hh
  rcases HighGrid.Read.legal_ok hh with hm|hm
  · exact hm
  cases hm.1

lemma bundle_ok (hf : x.Fits g) (h : bundle false z D x a) : ¬Solves z D g := by
  simp only [bundle,Bool.and_eq_true,beq_iff_eq,← Nat.dvd_iff_mod_eq_zero] at h
  intro hg
  exact four_lines hg (by exact_mod_cast h.1.1.1.1) (ray_ok hf h.1.1.1.2)
    (ray_ok hf h.1.1.2) (ray_ok hf h.1.2) (ray_ok hf h.2)

def single (z D : ℕ) (x : Raw) (a : ℕ) :=
  let F := x.valF (r a) (s a) bias
  let H := x.valH (r a) (s a) bias
  let n := Nat.gcd D F
  if Nat.gcd n (3*H) == 1 then valid false z D n F H a
  else direct false z D x a

lemma single_ok (hf : x.Fits g) (hs : single z D x a) : ¬Solves z D g := by
  dsimp only [single] at hs
  split at hs
  · rename_i hm
    intro hg
    apply ordinary hg (valid_ok hf hs)
    rw [hf.valF,hf.valH] at hm
    rw [hf.valF]
    exact SquareSmall.Verify.mod_regular (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..) (eq_of_beq hm)
  exact direct_ok hf hs

def test (z D : ℕ) (x : Raw) (a : ℕ) : ℕ :=
  if x.a == 0 && direct false z D x (1+bias*unit) then a else
  if a % 2 == 0 then
    if single z D x (a/2) then a/(2*width) else 0
  else if bundle false z D x (a/2) then a/(2*width^4) else 0
lemma test_ok (hf : x.Fits g) (ht : test z D x a ≠ 0) : ¬Solves z D g := by
  unfold test at ht
  split at ht
  · rename_i h
    exact direct_ok hf (Bool.and_eq_true_iff.mp h).2
  split at ht
  · split at ht
    · rename_i h; exact single_ok hf h
    contradiction
  split at ht
  · rename_i h; exact bundle_ok hf h
  contradiction

def Excluded (z : ℕ) (g : Form) :=
  ∀ k ∈ indices z, FitsRange z k → ¬Solves z (↑(z^k:ℕ)) g

def Clear (g : Form) := ∀ z : ℕ, Base false z → Chosen z g → Excluded z g

def run (z : ℕ) (x : Raw) (l : List ℕ) (data : ℕ) : ℕ :=
  l.foldl (fun d k => if d == 0 then 0 else
    let D := z^k
    if 2^35 < z*D^2 ∧ (k=5 ∨ z*D^2 < 2^177) ∧ possible x D then test z D x d else d) data

lemma run_ok {l : List ℕ} (hf : x.Fits g) (h : run z x l data ≠ 0) :
    data ≠ 0 ∧ ∀ k ∈ l, FitsRange z k → ¬ Solves z (↑(z^k:ℕ)) g := by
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
      intro hs
      simp only [hr.1,hr.2,true_and,ite_true,possible_ok hf hs] at hm
      exact test_ok hf hm hs
    exact hh k g hr

def check (x : Raw) (data : ℕ) : ℕ :=
  if x.mid % 2 == 0 then
    let z := x.mag
    if EndGrid.Verify.prefilter false x z then run z x (indices z) data else data
  else data

theorem sound (h : check x data ≠ 0) (hf : x.Fits g) (hz : Base false z)
    (hg : Reduced false z g) : Excluded z g := by
  have h₁ : x.mid % 2 = 0 := by rw [hf.mid]; omega
  have h₂ : x.mag = z := by rw [hf.mag,hg.hd]; simp
  simp only [check,h₁,h₂,beq_self_eq_true,ite_true,EndGrid.Verify.prefilter_ok hf hz hg] at h
  exact (run_ok hf h).2

end PositiveGrid.Verify
