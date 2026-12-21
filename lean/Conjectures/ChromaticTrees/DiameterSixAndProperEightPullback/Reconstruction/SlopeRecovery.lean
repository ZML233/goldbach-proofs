module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeProducts
public import Mathlib.Algebra.Field.Defs
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeSlice
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeRootPolynomial
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeField

section

public section


namespace DiameterSix.Slope
open Classical Finset
noncomputable section

theorem recover_positive {d : ℕ} (hd : 0 < d) {p q : Multiset ℕ} {W V : Multiset Wing}
    (posW : ∀ w ∈ W, 0 < w.2.card) (posV : ∀ w ∈ V, 0 < w.2.card)
    (types : W.map wingType = V.map wingType) (total : totalPool p W = totalPool q V)
    (obs : ∀ (F : Type) [Field F] (x z t : F), x ≠ 0 → t ≠ 0 → 1-t ≠ 0 →
      twoProducts 0 d p W x z t (z/x) = twoProducts 0 d q V x z t (z/x)) :
    W.filter (fun w => 0 < w.1) = V.filter (fun w => 0 < w.1) := by
  let bad := (W+V).toFinset.filter (fun w => 0 < w.1 ∧ W.count w ≠ V.count w)
  have mem_bad {w : Wing} (h : 0 < w.1) (c : W.count w ≠ V.count w) : w ∈ bad := by
    have hmem : w ∈ W ∨ w ∈ V := by
      by_contra! hn
      exact c ((Multiset.count_eq_zero.mpr hn.1).trans (Multiset.count_eq_zero.mpr hn.2).symm)
    exact mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr hmem),h,c⟩
  have none : ¬bad.Nonempty := by
    intro hb
    let sizes := bad.image (fun w => w.2.card)
    have hn : sizes.Nonempty := hb.image _
    let k := sizes.max' hn
    obtain ⟨w,hw,hk⟩ := mem_image.mp (max'_mem sizes hn)
    change w.2.card = k at hk
    have hdata := (mem_filter.mp hw).2
    have hm := Multiset.mem_add.mp (Multiset.mem_toFinset.mp (mem_filter.mp hw).1)
    have hp : 0 < k := hk ▸ hm.elim (posW w) (posV w)
    have high (m b : ℕ) (hlt : k < m) (hb' : 0 < b) : slice W (m,b) = slice V (m,b) := by
      apply Multiset.ext.mpr
      intro v
      by_cases e : wingType v = (m,b)
      · simp only [slice,Multiset.count_filter,if_pos e]
        by_contra ne
        have e₁ := congrArg Prod.fst e
        have e₂ := congrArg Prod.snd e
        change v.2.card = m at e₁
        change v.1 = b at e₂
        have hv := mem_bad (e₂ ▸ hb') ne
        have hm' : m ∈ sizes := mem_image.mpr ⟨v,hv,e₁⟩
        exact (not_lt_of_ge (le_max' sizes m hm')) hlt
      · simp only [slice,Multiset.count_filter,if_neg e]
    have hpole : pole hp w.1 ≠ 0 := by
      intro h
      have resonance := (resonant_iff hp w.1 k w.1).mpr ⟨Nat.mul_comm _ _, dvd_refl _⟩
      simp [h, zero_pow hp.ne'] at resonance
    have measures := normalized_eq_of_measurements total (obs (JetField (PoleField k)))
      (slopeEmbed hp rationalX) (pole hp w.1) hpole (z_pow_ne_one (slopeEmbed hp))
    have eq := recover_slice hp hdata.1 hd (slopeEmbed hp) (pole hp w.1)
      (resonant_iff hp w.1) posW posV types measures high
    have hw' : wingType w = (k,w.1) := Prod.ext hk rfl
    have hcount := congrArg (Multiset.count w) eq
    exact hdata.2 (by simpa only [slice,Multiset.count_filter,if_pos hw'] using hcount)
  apply Multiset.ext.mpr
  intro w
  by_cases h : 0 < w.1
  · simp only [Multiset.count_filter,if_pos h]
    by_contra ne
    exact none ⟨w, mem_bad h ne⟩
  · simp only [Multiset.count_filter,if_neg h]

end
end DiameterSix.Slope
end
end
