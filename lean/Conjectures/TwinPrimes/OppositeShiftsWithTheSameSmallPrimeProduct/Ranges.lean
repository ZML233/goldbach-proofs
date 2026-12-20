import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Regime

open ProductiveT70
open Finset Filter Topology KcShiftP71 KcShiftP71.TypeI

noncomputable section
namespace OppositeT75

def join (z : ℕ × ℕ) := z.1*z.2
def combined (W X : ℕ) (r s : Bool) := (pairs W X r s).image join

variable {W m X a b q : ℕ} {r s : Bool}

lemma firstSet_mem (hb : b ∈ firstSet W X r) :
    b.Prime ∧ b % W = res W r ∧ firstBase X < (b:ℝ) ∧ (b:ℝ) ≤ 1.1 * firstBase X := by
  obtain ⟨h,hmod⟩ := mem_filter.mp hb
  obtain ⟨hm,hp⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  have hz : 0 ≤ firstBase X := by unfold firstBase; positivity
  exact ⟨hp,hmod,(Nat.floor_lt hz).mp hl,(Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))⟩

lemma lastSet_mem (hq : q ∈ lastSet W X s) :
    q.Prime ∧ q % W = res W s ∧ lastBase X < (q:ℝ) ∧ (q:ℝ) ≤ 1.1 * lastBase X := by
  obtain ⟨h,hmod⟩ := mem_filter.mp hq
  obtain ⟨hm,hp⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  have hz : 0 ≤ lastBase X := by unfold lastBase; positivity
  exact ⟨hp,hmod,(Nat.floor_lt hz).mp hl,(Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))⟩

lemma scaled_product (H : Regime m X) (hb : b ∈ firstSet W X r)
    (hl : lastBase X < (q:ℝ)) (hu : (q:ℝ) ≤ 1.1*lastBase X) :
    (X:ℝ) ≤ (b:ℝ)*q ∧ (b:ℝ)*q ≤ 2*(X:ℝ) := by
  obtain ⟨_,_,hf,hf'⟩ := firstSet_mem hb
  have hp : 0 ≤ firstBase X := by linarith [H.hsmall]
  have hq : 0 ≤ lastBase X := by linarith [H.large]
  have h1 := mul_le_mul hf.le hl.le hq (Nat.cast_nonneg b)
  have h2 := mul_le_mul hf' hu (Nat.cast_nonneg q) (by positivity)
  exact ⟨H.prod.symm.le.trans h1,by nlinarith [H.prod,H.pos]⟩

lemma prime_cop {p : ℕ} (hp : p.Prime) (h : 2 < (p:ℝ)) : p.Coprime 2 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have : (p:ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd (by decide) hd
  linarith

lemma pair_order (H : Regime m X) {p : ℕ × ℕ} (hp : p ∈ pairs W X r s) :
    p.1.Prime ∧ p.2.Prime ∧ p.1 < p.2 := by
  obtain ⟨hb,hq⟩ := mem_product.mp hp
  obtain ⟨ph,_,_,hf⟩ := firstSet_mem hb
  obtain ⟨qh,_,hl,_⟩ := lastSet_mem hq
  exact ⟨ph,qh,by exact_mod_cast ((hf.trans H.hsep).trans_lt hl)⟩

lemma join_injective (H : Regime m X) (W : ℕ) (r s : Bool) :
    Set.InjOn join (pairs W X r s : Set (ℕ × ℕ)) := by
  intro a ha b hb hab
  obtain ⟨ha₁,ha₂,ha'⟩ := pair_order H ha
  obtain ⟨hb₁,hb₂,hb'⟩ := pair_order H hb
  change a.1 * a.2 = b.1 * b.2 at hab
  have h1 : a.1 ∣ b.1 * b.2 := hab ▸ (dvd_mul_right _ _)
  have h2 : b.1 ∣ a.1 * a.2 := hab.symm ▸ (dvd_mul_right _ _)
  have hx : a.1 = b.1 := by
    rcases ha₁.dvd_mul.mp h1 with h|h
    · exact (Nat.prime_dvd_prime_iff_eq ha₁ hb₁).mp h
    have h' := (Nat.prime_dvd_prime_iff_eq ha₁ hb₂).mp h
    rcases hb₁.dvd_mul.mp h2 with t|t
    · exact ((Nat.prime_dvd_prime_iff_eq hb₁ ha₁).mp t).symm
    have := (Nat.prime_dvd_prime_iff_eq hb₁ ha₂).mp t
    omega
  exact Prod.ext hx (Nat.eq_of_mul_eq_mul_left ha₁.pos (hab.trans (by rw [hx])))

lemma join_props (H : Regime m X) (hp : q ∈ combined W X r s) :
    q.Coprime 2 ∧ 1 ≤ q ∧ (q:ℝ) ≤ paramX m X + 2 ∧
      (X:ℝ) ≤ q ∧ (q:ℝ) ≤ 2*(X:ℝ) := by
  obtain ⟨⟨b,c⟩,h,rfl⟩ := mem_image.mp hp
  obtain ⟨hb,hc⟩ := mem_product.mp h
  obtain ⟨pb,_,hbf,_⟩ := firstSet_mem hb
  obtain ⟨pc,_,hcf,hcg⟩ := lastSet_mem hc
  obtain ⟨h₁,h₂⟩ := scaled_product H hb hcf hcg
  have hbp := prime_cop pb (H.hsmall.trans_lt hbf)
  have hcp := prime_cop pc (H.large.trans_lt hcf)
  refine ⟨hbp.mul_left hcp,Nat.mul_pos pb.pos pc.pos,?_,?_,?_⟩
  all_goals simp only [join,Nat.cast_mul]
  all_goals linarith [par_ge m H.hL]

lemma output_bounds (H : Regime m X) (ha : 1 ≤ a)
    (hu : (a:ℝ) ≤ 2^m * Real.log X ^ total m)
    {v : ℝ} (hlv : (X:ℝ) ≤ v) (huv : v ≤ 2*X) :
    4*paramX m X ^ (3/4:ℝ) ≤ (a:ℝ)*v-2 ∧ (a:ℝ)*v+2 ≤ paramX m X ∧
      2 * lastBase X ≤ (a:ℝ)*v-2 := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hX : (100:ℝ) ≤ X := by exact_mod_cast H.hX
  have hl := mul_le_mul ha' hlv (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hh : 4 * (a:ℝ)*X ≤ paramX m X := by
    rw [paramX]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 4 by norm_num)) (Nat.cast_nonneg X)).trans
      (le_of_eq (by ring))
  have h' := mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg a)
  refine ⟨by linarith [H.hroot],?_,by linarith [H.hlast]⟩
  nlinarith

end OppositeT75
