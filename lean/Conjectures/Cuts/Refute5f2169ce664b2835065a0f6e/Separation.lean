import Conjectures.Cuts.Refute5f2169ce664b2835065a0f6e.Core

namespace Winding
open Real Finset
noncomputable section

variable {N k m : ℕ} {L ω r C h : ℝ}

lemma survives (N d : ℕ) (E : Finset ℕ) (he : 1000*(E.card:ℝ) < (N:ℝ)) :
    ∃ k ∈ Icc N (N+N/100), k ∉ E ∧ k+d ∉ E := by
  let J := Icc N (N+N/100)
  by_contra! h
  have hsub : (J \ E).image (fun k => k+d) ⊆ E := by
    intro m hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    exact h k (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2
  have hi : Set.InjOn (fun k : ℕ => k+d) ↑(J \ E) :=
    fun _ _ _ _ hk => Nat.add_right_cancel hk
  have hc := card_le_card hsub
  rw [card_image_of_injOn hi] at hc
  have he' : 1000*E.card < N := by exact_mod_cast he
  have hs : J.card ≤ (J \ E).card + E.card := card_le_card_sdiff_add_card
  have hj : N ≤ 100*J.card := by unfold J; rw [Nat.card_Icc]; omega
  omega

lemma opposite (s : Size N L ω r) (hk : k ∈ core N) (hm : m ∈ core N)
    (h : |ω*log ((m:ℝ)/N) - (ω*log ((k:ℝ)/N)+π)| ≤ 1/10) :
    ‖twist ω m - (-twist ω k)‖ ≤ 1/10 := by
  have xp := s.xp
  have kp := xp.trans_le (core_bounds xp hk).1
  have mp := xp.trans_le (core_bounds xp hm).1
  rw [Real.log_div mp.ne' xp.ne',Real.log_div kp.ne' xp.ne',
    show ω*(log m - log N) - (ω*(log k - log N) + π) =
      ω*log m - (ω*log k+π) by ring] at h
  unfold twist
  rw [← e_pi]
  exact (e_lip _ _).trans h

lemma far_pair {z u v : ℂ} (hu : ‖u‖ = 1) (hop : ‖v - (-u)‖ ≤ 1/10)
    (h₁ : ‖u-z‖ ≤ 1/10) (h₂ : ‖v-z‖ ≤ 1/10) : False := by
  have h := tri u z v
  rw [norm_sub_rev z v] at h
  have h' := tri u v (-u)
  rw [sub_neg_eq_add,← two_mul,norm_mul,hu,mul_one,Complex.norm_ofNat] at h'
  linarith

lemma separate (s : Size N L ω r) (F : Finset ℕ) (hf : 1000*(F.card:ℝ) < (N:ℝ))
    (z : ℂ) (h : ∀ k ∈ core N, k ∉ F → ‖twist ω k-z‖ ≤ 1/10) : False := by
  have hl : 16 ≤ N := by exact_mod_cast (show (16:ℝ) ≤ N by linarith [s.xl])
  obtain ⟨a,ha⟩ := WrapOsc.shifts N ω hl s.wl s.wx
  obtain ⟨k,hk,h₁,h₂⟩ := survives N (2*a) F hf
  obtain ⟨hu,_,ho⟩ := ha k hk
  have hb := (mem_Icc.mp hk).1
  have hk' : k ∈ core N := by rw [core_nat,mem_Icc]; omega
  have hm : k+2*a ∈ core N := by rw [core_nat,mem_Icc]; omega
  exact far_pair (e_norm _) (opposite s hk' hm ho) (h _ hk' h₁) (h _ hm h₂)

/- A phase close to a constant after the claimed deletions would force
the same for the character, even after discarding all transition strips. -/
theorem obstruction (s : Size N L ω r) (hs : Slow N L ω) (est : Estimates N L ω)
    (hL : 100000 ≤ L) (hc : 0 < C) (hcr : 100000*C*r ≤ 1) (hh : h ≤ r)
    (b : ℝ) (E : Finset ℕ) (he : (E.card:ℝ) ≤ C*(r*N))
    (hclose : ∀ k ∈ core N, k ∉ E → |Complex.arg (e (beta N L ω k - b))| ≤ C*(h+r)) :
    False := by
  let S := strips N ω (1/L)
  have xp := s.xp
  have hl := s.lp
  have hS : (S.card:ℝ) ≤ 15*(1/L)*N := strips_card s le_rfl
  have hF : 1000*((E ∪ S).card:ℝ) < (N:ℝ) := by
    have hcard : ((E ∪ S).card:ℝ) ≤ (E.card:ℝ) + S.card := by exact_mod_cast card_union_le E S
    have him : 1/L ≤ 1/100000 := one_div_le_one_div_of_le (by norm_num) hL
    linarith only [hcard,hS,he,mul_le_mul_of_nonneg_right him xp.le,
      mul_le_mul_of_nonneg_right hcr xp.le,xp]
  apply separate s (E ∪ S) hF (e b)
  intro k hk hnot
  have hE : k ∉ E := fun he => hnot (mem_union_left _ he)
  have hS' : k ∉ S := fun hs => hnot (mem_union_right _ hs)
  have hbeta := (chord_arg _ _).trans (hclose k hk hE)
  apply (tri _ (e (beta N L ω k)) _).trans
  have ha := core_close s hs est hk hS'
  unfold discrepancy at ha
  linarith only [ha,hbeta,hcr,s.rs,mul_le_mul_of_nonneg_left hh hc.le]

end
end Winding
