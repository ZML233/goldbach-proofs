import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows
import Conjectures.Goldbach.RoughTwoAndThreePrimeCountsWithACommonCap.Defs

noncomputable section
open Finset Filter
open scoped Classical
namespace CapRow

-- Uses the log mass estimate of allezgavin in the least-prime layer proof.
private lemma bad_size {N:ℕ} (hn:Lay.large N)
    (hs:(Real.log N)^3 ≤ (N:ℝ)^(1/10:ℝ)) :
    ((bad N).card:ℝ) ≤ 12*((N:ℝ)/(Real.log N)^3) := by
  let T := (N:ℝ)/(Real.log N)^3
  let J := Icc 1 ⌊T⌋₊
  let S := N.primeFactors.filter fun p : ℕ => (N:ℝ)^(1/10:ℝ) ≤ (p:ℝ)
  let E := fun p:ℕ => J.image (fun m => p*m)
  have hl : 0 < Real.log N := hn.lp
  have hn' := hn.nr
  have hS : (S.card:ℝ) ≤ 10 := by
    have h := Lay.log_mass hn (s:=S) (filter_subset _ _) (show (0:ℝ)<1/10 by norm_num)
      fun p hp => (Lay.log_lower hn (Nat.pos_of_mem_primeFactors (mem_filter.mp hp).1)).mp
        (mem_filter.mp hp).2
    norm_num at h
    exact_mod_cast h
  have small {m:ℕ} (hm:0 < m) (h:(m:ℝ)*(Real.log N)^3 ≤ N) : m∈J :=
    mem_Icc.mpr ⟨hm,Nat.le_floor ((le_div_iff₀ (by positivity)).mpr h)⟩
  have sub : bad N ⊆ (J ∪ J.image (fun n => N-n)) ∪ S.biUnion E := by
    intro n h
    obtain ⟨hi,h⟩ := mem_filter.mp h
    obtain ⟨h₂,hN⟩ := mem_Ico.mp hi
    rw [mem_union,mem_union]
    rcases h with hn | hn | ⟨p,hp,hp',hd⟩
    · exact .inl (.inl (small (by omega) hn.le))
    · exact .inl (.inr (mem_image.mpr ⟨N-n,small (by omega) hn.le,by omega⟩))
    · right
      refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hp'⟩,?_⟩
      obtain ⟨m,rfl⟩ := hd
      refine mem_image.mpr ⟨m,small (Nat.pos_of_mul_pos_left (by omega : 0 < p*m)) ?_,rfl⟩
      calc
        _ ≤ (m:ℝ)*p := mul_le_mul_of_nonneg_left (hs.trans hp') (by positivity)
        _ ≤ (N:ℝ) := by rw [mul_comm]; exact_mod_cast hN.le
  have hJ : (J.card:ℝ) ≤ T := by
    simpa [J,Nat.card_Icc] using (Nat.floor_le (show 0 ≤ T by unfold T;positivity))
  have he : (S.biUnion E).card ≤ S.card * J.card := by
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum (f:=fun p => (E p).card) (g:=fun _ => J.card)
      (s:=S) (fun p _ => card_image_le)).trans_eq (by simp)
  have htotal : (bad N).card ≤ (J.card+J.card)+ S.card*J.card :=
    (card_le_card sub).trans (card_union_le _ _ |>.trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)) he))
  have hcast := Nat.cast_le (α:=ℝ) |>.mpr htotal
  push_cast at hcast
  change ((bad N).card:ℝ) ≤ 12*T
  nlinarith [mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg (α:=ℝ) J.card)]

theorem bad_bound {δ ε:ℝ} (hd:0 < δ) (hd':δ ≤ 1/100) (he:0 < ε) :
    ∀ᶠ N:ℕ in atTop, (Real.log N)^3 ≤ (N:ℝ)^δ ∧
    Real.log N*((bad N).card:ℝ)/(N:ℝ) ≤ ε := by
  have ht := (isLittleO_log_rpow_rpow_atTop (3:ℕ) hd).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨_,_,hh⟩ := Lay.inputs
  filter_upwards [hh,tendsto_natCast_atTop_atTop.eventually ht,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (12/ε)]
    with N h hδ hL
  have hn := h.1
  have hl : 0 < Real.log N := hn.lp
  have hp := hn.nr
  have hδ' : (Real.log N)^3 ≤ (N:ℝ)^δ := by
    simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) δ)] using (le_trans (le_abs_self _)
      (show |Real.log N ^ ((3:ℕ):ℝ)| ≤ 1 * ‖(N:ℝ)^δ‖ from hδ))
  refine ⟨hδ',?_⟩
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from hn.np)
  have hbad := bad_size hn (hδ'.trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)))
  change 12/ε ≤ Real.log N at hL
  have hl' : 1 ≤ Real.log N := hn.2.1
  calc
    _ ≤ Real.log N*(12*((N:ℝ)/(Real.log N)^3))/(N:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbad hl.le) hp.le
    _ = 12/(Real.log N)^2 := by field_simp
    _ ≤ 12/Real.log N := div_le_div_of_nonneg_left (by norm_num) hl (by nlinarith)
    _ ≤ ε := by rw [div_le_iff₀ hl,mul_comm];exact (div_le_iff₀ he).mp hL
