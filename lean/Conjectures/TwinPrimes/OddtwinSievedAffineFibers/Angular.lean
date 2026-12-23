import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Band
import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Dispersion

section
open scoped Classical Polynomial
open Polynomial
open FruitG1Affine.Average

namespace FruitG1Affine.Collapse

def Upper (F : Type) [Field F] [Fintype F] (w : ℝ) : Prop :=
  ∀ {a b l e : ℝ}, 3/7 < a → a < b → a ≤ l → b ≤ e → l < e → e ≤ 19/40 →
    b-a ≤ w → e-l ≤ w → 2*a+9*l ≤ 5 → 1/40 ≤ (ringChar F:ℝ)*(l-b) →
    ∃ r : ℝ, 0 < r ∧ 4*r < 1+a ∧ r+2*b < 1 ∧ MeanReady F r a b l e

end FruitG1Affine.Collapse

namespace FruitG1Affine.Reduction

variable {F : Type} [Field F] [Fintype F] {τ ρ : ℝ}
  {P : ℝ → ℝ → ℝ → ℝ → Prop}

def LowFive (P : ℝ → ℝ → ℝ → ℝ → Prop) (ρ : ℝ) : Prop :=
  ∃ w : ℝ, 0 < w ∧ ∀ {a b l e : ℝ}, 2/5+ρ ≤ a → a ≤ 3/7 →
    a < b → a ≤ l → b ≤ e → l < e → e ≤ 19/40 → b-a ≤ w → e-l ≤ w →
    2*a+9*l ≤ 5 → 1 ≤ 5*e-3*a → 1/200 ≤ l-b → P a b l e

def MeanTransfer (F : Type) [Field F] [Fintype F] (P : ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ {a b l e : ℝ}, 2/5 < a → a < b → a ≤ l → b ≤ e → l < e → e ≤ 19/40 →
    ∀ {r : ℝ}, 0 < r → 4*r < 1+a → r+2*b < 1 → MeanReady F r a b l e → P a b l e

lemma field_char_five (hq : Fintype.card F = 625) : ringChar F = 5 := by
  have hp := CharP.char_is_prime F (ringChar F)
  have hord : addOrderOf (1:F) = ringChar F :=
    CharP.eq F (CharP.addOrderOf_one F) inferInstance
  have hdiv : ringChar F ∣ Fintype.card F := by rw [← hord]; exact addOrderOf_dvd_card
  rw [hq,show 625 = 5^4 by norm_num] at hdiv
  exact ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp
    (hp.dvd_of_dvd_pow hdiv)).resolve_left hp.ne_one

theorem corner_by_mean (tr : MeanTransfer F P) (hρ : 0 < ρ)
    (hc : ∃ w : ℝ, 0 < w ∧ Collapse.Upper F w)
    (hf : Fintype.card F = 625 → LowFive P ρ) :
    Corner P (Fintype.card F) (ringChar F) ρ := by
  obtain ⟨w,hw,hh⟩ := hc
  have hlow : ∃ u : ℝ, 0 < u ∧ (Fintype.card F = 625 →
      ∀ {a b l e : ℝ}, 2/5+ρ ≤ a → a ≤ 3/7 → a < b → a ≤ l → b ≤ e → l < e →
        e ≤ 19/40 → b-a ≤ u → e-l ≤ u → 2*a+9*l ≤ 5 → 1 ≤ 5*e-3*a →
        1/200 ≤ l-b → P a b l e) := by
    by_cases hq : Fintype.card F = 625
    · obtain ⟨u,hu,H⟩ := hf hq
      exact ⟨u,hu,fun _ => H⟩
    · exact ⟨1,zero_lt_one,fun he => (hq he).elim⟩
  obtain ⟨u,hu,hlow⟩ := hlow
  refine ⟨min w u,lt_min hw hu,?_⟩
  intro a b l e ha hab hal hbe hle he hb hl h9 h5 _ hg
  rcases lt_or_ge (3/7:ℝ) a with ha'|ha'
  · obtain ⟨r,hr,hr4,hr2,hm⟩ := hh ha' hab hal hbe hle he
      (hb.trans (min_le_left _ _)) (hl.trans (min_le_left _ _)) h9 hg
    exact tr (by linarith only [ha']) hab hal hbe hle he hr hr4 hr2 hm
  have hq : Fintype.card F = 625 := by
    by_contra hn
    rw [edge,if_neg hn] at ha
    linarith
  rw [edge,if_pos hq] at ha
  rw [field_char_five hq,Nat.cast_ofNat] at hg
  exact hlow hq ha ha' hab hal hbe hle he
    (hb.trans (min_le_right _ _)) (hl.trans (min_le_right _ _)) h9 (h5 hq) (by linarith)

theorem angular (tr : MeanTransfer F P)
    (hc : ∃ w : ℝ, 0 < w ∧ Collapse.Upper F w)
    (ht : 0 < τ) (hf : Fintype.card F = 625 →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/35 → LowFive P ρ) :
    ∃ ρ : ℝ, mesh τ ≤ ρ ∧ ρ < τ ∧ ρ ≤ 1/25 ∧ Corner P (Fintype.card F) (ringChar F) ρ := by
  have hm := mesh_pos ht
  have h₁ : mesh τ ≤ τ/256 := min_le_left _ _
  have h₂ : mesh τ ≤ 1/1000 := min_le_right _ _
  exact ⟨mesh τ,le_rfl,by linarith,by linarith,
    corner_by_mean tr hm hc (fun hq => hf hq _ hm (by linarith))⟩

theorem angular_open (tr : MeanTransfer F P)
    (hc : ∃ w : ℝ, 0 < w ∧ Collapse.Upper F w)
    (ht : 1/35 < τ) :
    ∃ ρ : ℝ, mesh τ ≤ ρ ∧ ρ < τ ∧ ρ ≤ 1/25 ∧ Corner P (Fintype.card F) (ringChar F) ρ := by
  let ρ := min ((τ+1/35)/2) (1/25)
  have hρ : 1/35 < ρ := lt_min (by linarith) (by norm_num)
  have hm : mesh τ ≤ 1/1000 := min_le_right _ _
  refine ⟨ρ,by linarith,lt_of_le_of_lt (min_le_left _ _) (by linarith),min_le_right _ _,
    corner_by_mean tr (by linarith) hc ?_⟩
  intro _
  refine ⟨1,zero_lt_one,?_⟩
  intro a b l e ha ha'
  exfalso
  linarith only [ha,ha',hρ]

end FruitG1Affine.Reduction
end
