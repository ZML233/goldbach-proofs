import Conjectures.Goldbach.DswCubic.Prop26Bridge

open scoped Classical Polynomial
open Polynomial Finset Filter
open DswCubicOT DswCubicOT.Mark DswCubicOT.Char3ClosureAssembly
open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned

namespace HalfDiagAux
noncomputable section

def lin (c t : ℝ) : ℝ := tieWeight t * (t - c)

def band (c : ℝ) (I : Set ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  Z (partWeight n m) I (fun t => t - c)

def remLow (c : ℝ) (n : ℕ) :=
  unsignedMarkType n (9/20) (fun t => if t ∈ Set.Icc 0 (9/20) then 1 - c - t else 0)

def remHigh (c : ℝ) (n : ℕ) :=
  ZRawType n (Set.Ico (1/2) (11/20)) (lin c)

def terminal (c : ℝ) (n : ℕ) :=
  ZRawType n (Set.Ioc (9/20) (1/2)) (lin c)

private lemma mass_nonneg (n : ℕ) (m : Multiset ℕ) (s : Finset ↥(partLabels m)) :
    0 ≤ mass (partWeight n m) s :=
  sum_nonneg fun _ _ => by unfold partWeight; positivity

private lemma flip_tie (t : ℝ) : tieWeight (1 - t) = tieWeight t := by
  have ht : 1 - t = 1/2 ↔ t = 1/2 := by constructor <;> intro h <;> linarith
  simp only [tieWeight, ht]

private lemma flip_mass {n : ℕ} {m : Multiset ℕ} (hn : 0 < n) (hm : m.sum = n)
    (s : Finset ↥(partLabels m)) :
    mass (partWeight n m) sᶜ = 1 - mass (partWeight n m) s := by
  have h := sum_compl_add_sum s (partWeight n m)
  rw [sum_partWeight hn hm] at h
  unfold mass
  linarith

lemma prime_split (c : ℝ) {n : ℕ} {m : Multiset ℕ} (hn : 0 < n) (hm : m.sum = n) :
    p1Type m = band c (Set.Iic (1/2)) n m + (remLow c n m + remHigh c n m) := by
  have hw := sum_partWeight hn hm
  have : Nonempty ↥(partLabels m) := by
    rw [← Fintype.card_pos_iff, Fintype.card_coe, card_partLabels]
    have hnz : m ≠ 0 := fun h => by simp [h] at hm; omega
    exact Multiset.card_pos.mpr hnz
  rw [← sub_eq_iff_eq_add']
  unfold p1Type band
  rw [← Zc_eq_Z_lower, prime_sub_Zc_marked_only _ hw]
  let e : Finset ↥(partLabels m) ≃ Finset ↥(partLabels m) :=
    ⟨compl, compl, compl_compl, compl_compl⟩
  have hhigh : remHigh c n m =
      ∑ s : Finset ↥(partLabels m),
        if 1 - mass (partWeight n m) s ∈ Set.Ico (1/2) (11/20) then
          lin c (1 - mass (partWeight n m) s) * mobiusSign s else 0 := by
    unfold remHigh ZRawType ZRaw
    rw [← e.sum_comp]
    refine sum_congr rfl fun s _ => ?_
    rw [show e s = sᶜ from rfl, flip_mass hn hm s, compl_compl]
    split_ifs <;> rfl
  rw [hhigh]
  unfold remLow unsignedMarkType
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have ht := mass_nonneg n m s
  set t := mass (partWeight n m) s
  by_cases h₁ : t ≤ 9/20
  · have ha : t ∈ Set.Icc (0 : ℝ) (9/20) := ⟨ht, h₁⟩
    have hb : 1 - t ∉ Set.Ico (1/2 : ℝ) (11/20) := fun h => by linarith [h.2]
    rw [ite_eq_left h₁]
    dsimp only
    rw [ite_eq_left ha, ite_eq_right hb, lowerWeight, ite_eq_left (show t ≤ 1/2 by linarith),
      tieWeight, ite_eq_right (show t ≠ 1/2 by linarith)]
    ring
  · rw [ite_eq_right h₁]
    by_cases h₂ : t ≤ 1/2
    · have ha : 1 - t ∈ Set.Ico (1/2 : ℝ) (11/20) := by constructor <;> linarith
      rw [ite_eq_left ha, lowerWeight, ite_eq_left h₂, lin, flip_tie]
      ring
    · have ha : 1 - t ∉ Set.Ico (1/2 : ℝ) (11/20) := fun h => by linarith [h.1]
      rw [ite_eq_right ha, lowerWeight, ite_eq_right h₂]
      ring

lemma band_split (c : ℝ) (n : ℕ) (m : Multiset ℕ) :
    band c (Set.Iic (1/2)) n m = band c (Set.Icc 0 (9/20)) n m + terminal c n m := by
  unfold band Z terminal ZRawType ZRaw lin
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have ht := mass_nonneg n m s
  simp only [Set.mem_Iic, Set.mem_Icc, Set.mem_Ioc]
  set t := mass (partWeight n m) s
  by_cases h₁ : t ≤ 9/20
  · have h₂ : 0 ≤ t ∧ t ≤ 9/20 := ⟨ht, h₁⟩
    have h₃ : ¬ (9/20 < t ∧ t ≤ 1/2) := fun h => not_lt.mpr h₁ h.1
    rw [ite_eq_left (show t ≤ 1/2 by linarith), ite_eq_left h₂, ite_eq_right h₃, add_zero]
  · have h₂ : ¬ (0 ≤ t ∧ t ≤ 9/20) := fun h => h₁ h.2
    rw [ite_eq_right h₂, zero_add]
    exact if_congr ⟨fun h => ⟨lt_of_not_ge h₁, h⟩, fun h => h.2⟩ rfl rfl

lemma cross_identity {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) (c : ℝ) :
    let D := roughDiscrepancy F κ n s h
    let A := band c (Set.Iic (1/2)) n
    let B := band c (Set.Icc 0 (9/20)) n
    D p1Type A - D A A - (D p1Type B - D A B) =
      D (remLow c n) (terminal c n) + D (remHigh c n) (terminal c n) := by
  intro D A B
  let r := fun m => remLow c n m + remHigh c n m
  have hp (g : Multiset ℕ → ℝ) : D p1Type g = D A g + D r g := by
    change roughDiscrepancy F κ n s h p1Type g = _
    rw [roughDiscrepancy_congr_left F (f₂ := fun m => A m + r m)
      (fun hn m hm _ => prime_split c hn hm), roughDiscrepancy_add_left]
  have hz : D r A = D r B + (D (remLow c n) (terminal c n) +
      D (remHigh c n) (terminal c n)) := by
    change roughDiscrepancy F κ n s h r A = _
    rw [roughDiscrepancy_congr_right F (g₂ := fun m => B m + terminal c n m)
      (fun _ m _ _ => band_split c n m), roughDiscrepancy_add_right]
    exact congrArg (D r B + ·)
      (roughDiscrepancy_add_left F κ n s h (remLow c n) (remHigh c n) (terminal c n))
  rw [hp A, hp B, hz]
  ring

end
end HalfDiagAux
