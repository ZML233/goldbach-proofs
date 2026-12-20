import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Bricks

/- SPDX-License-Identifier: Apache-2.0
The dyadic labels and the calculation in bin_cap are adapted from
RoughSemiprimeJointTenth/RosserAllocation.lean, Goldbach-Proofs contributors,
535756d182695a46dcc52db63def774131db933d. The squarefree product argument
uses PortWangSieveS1BaseCountLowerPremise/SieveLayers.lean.
-/

open Finset WangSieve Dyadic2k.RI
open Wang2.Sort (bin)
open scoped Classical
noncomputable section
namespace EXBrick.SW613.High

variable {k L p : ℕ} {η : ℝ} {test : Multiset ℝ → Prop}

theorem bin_cap (hk : 0 < k) (hb : bin k p < 0.200999) :
    (p:ℝ) ≤ (2^k:ℝ)^(201/1000:ℝ) := by
  have hl : (p:ℝ) ≤ (2^k:ℝ)^bin k p := by
    change (p:ℝ) ≤ (2^k:ℝ)^JointTenth.Sort.bin k p
    change JointTenth.Sort.bin k p < 0.200999 at hb
    unfold JointTenth.Sort.bin at hb ⊢
    rcases min_choice (201/1000:ℝ) (((Nat.log 2 p + 1:ℕ):ℝ) / k) with h | h
    · rw [h] at hb
      norm_num at hb
    rw [h, ← Real.rpow_natCast_mul (by norm_num),
      mul_div_cancel₀ _ (by positivity : (k:ℝ) ≠ 0), Real.rpow_natCast]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)) p).le
  exact hl.trans (Real.rpow_le_rpow_of_exponent_le
    (one_le_pow₀ (by norm_num)) (by linarith))

theorem label_cap (hk : 1000000 ≤ k) (s : BB.Blocks.Site k L) (hp : 0 < p)
    (hb : bin k p < 0.200999) :
    (p:ℝ) ≤ (L:ℝ)^zInner := by
  have hL : 2 ≤ L := le_trans (by decide) s.big
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hk' : 0 < k := by omega
  have hl := (abs_le.mp (Wang2.Tail.bin_close hk' hL s.low s.high hp (bin_cap hk' hb))).1
  have he : 1/(k:ℝ) ≤ 1/1000000 := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hk
  have hu : Real.log p / Real.log L ≤ zInner := by
    unfold zInner
    linarith only [hb,hl,he]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow (by positivity)]
  exact (div_le_iff₀ (Real.log_pos hL')).mp hu

theorem max_filter (F : Finset ℕ) (hF : F.Nonempty) :
    F.filter (F.max' hF ≤ ·) = {F.max' hF} := by
  ext q
  rw [mem_filter, mem_singleton]
  exact ⟨fun h => le_antisymm (F.le_max' q h.1) h.2, by
    rintro rfl
    exact ⟨F.max'_mem hF, le_rfl⟩⟩

theorem allow_one (hg : Gate test) (ha : Sort.allow k test {p}) :
    bin k p < 0.200999 := by
  apply hg
  simpa [Sort.allow] using ha

theorem label_lt (hg : Gate test) {F : Finset ℕ}
    (ha : Cut.Pass (Sort.allow k test) F) (hp : p ∈ F) :
    bin k p < 0.200999 := by
  have hF : F.Nonempty := ⟨p,hp⟩
  have hm := ha _ (F.max'_mem hF)
  rw [max_filter F hF] at hm
  exact (JointTenth.Sort.bin_mono k (F.le_max' p hp)).trans_lt
    (allow_one hg (hm (by norm_num [Nat.odd_iff])))

theorem first_label_lt (hg : Gate test) {F : Finset ℕ} {D : ℕ}
    (ha : Cut.First (Sort.allow k test) D F) (hcard : 1 < F.card) (hp : p ∈ F) :
    bin k p < 0.200999 := by
  have hm := ha.before _ (F.max'_mem ha.nonempty)
  rw [max_filter F ha.nonempty] at hm
  refine (JointTenth.Sort.bin_mono k (F.le_max' p hp)).trans_lt (allow_one hg
    (hm (by norm_num [Nat.odd_iff]) ?_))
  intro he
  rw [← he,card_singleton] at hcard
  omega

private theorem transfer_permitted {P Q : Finset ℕ} {n D : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ p ∈ Q, p.Prime)
    (hsub : ∀ p ∈ n.primeFactors, p ∈ P → p ∈ Q) (h : rosserPermitted P D true n) :
    rosserPermitted Q D true n := by
  have hp : (∏ p ∈ P, p).primeFactors = P := Nat.primeFactors_prod hP
  have hs : Squarefree (∏ p ∈ P, p) := by
    have hs := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rwa [hp] at hs
  obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp h.1
  have hq : n.primeFactors ⊆ Q := by
    intro p hpn
    exact hsub p hpn (hp ▸ Nat.primeFactors_mono hd hne hpn)
  refine ⟨Nat.mem_divisors.mpr ⟨?_,(prod_pos fun p h => (hQ p h).pos).ne'⟩,h.2⟩
  have he := Nat.prod_primeFactors_of_squarefree (hs.squarefree_of_dvd hd)
  exact he ▸ prod_dvd_prod_of_subset _ _ id hq

theorem outer_eq (hk : 1000000 ≤ k) (s : BB.Blocks.Site k L) (hg : Gate test) :
    Sort.outer test k (level L) (ps η L) = Sort.outer test k (level L) (inner η L) := by
  ext n
  rw [Sort.outer,Sort.outer,Cut.weight_apply,Cut.weight_apply]
  by_cases ha : Cut.Pass (Sort.allow k test) n.primeFactors
  · rw [ite_eq_left ha,ite_eq_left ha]
    change mainRosser (ps η L) (level L) true n = mainRosser (inner η L) (level L) true n
    have hP : ∀ p ∈ ps η L, p.Prime := fun _ h => (band_mem.mp h).1
    have hQ : ∀ p ∈ inner η L, p.Prime := fun _ h => (band_mem.mp h).1
    have he : rosserPermitted (ps η L) (level L) true n ↔
        rosserPermitted (inner η L) (level L) true n := by
      constructor
      · apply transfer_permitted hP hQ
        intro p hpn hp
        obtain ⟨h₁,h₂,h₃,h₄,_⟩ := band_mem.mp hp
        exact band_mem.mpr ⟨h₁,h₂,h₃,h₄,label_cap hk s h₁.pos (label_lt hg ha hpn)⟩
      · apply transfer_permitted hQ hP
        intro p _ hp
        obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := band_mem.mp hp
        have hL : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by have := s.big; omega)
        exact band_mem.mpr ⟨h₁,h₂,h₃,h₄,h₅.trans
          (Real.rpow_le_rpow_of_exponent_le hL (by norm_num [zInner,z]))⟩
    rw [rosser_signed_indicator,rosser_signed_indicator,he]
  rw [ite_eq_right ha,ite_eq_right ha]

end EXBrick.SW613.High
end
