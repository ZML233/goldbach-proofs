import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.LowBound

/- The contribution of the sparse endpoints and repeated large factors
   is estimated separately from the pointwise small change on the interior.
   SparseBound is FIGold.ap_sparse_finite with its exact normalizations. -/
noncomputable section
namespace L4Edge.Low
open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical

def SparseBound : Prop :=
  ∀ {H L : ℕ}, 0 < L → L ≤ H →
    ∀ {S V : Finset ℕ}, S ⊆ Ioc 0 L → V ⊆ Ico 1 L →
    ∀ {c f : ℕ → ℝ} {J b : ℕ} {M : ℝ},
    (∀ r ∈ S, |c r| ≤ (J+1:ℝ)*(r.divisors.card : ℝ)^J) →
    0 ≤ M → (∀ n ∈ V, |f n| ≤ M*(n.divisors.card:ℝ)^b) →
    |weightedError S c (fun r => ∑ n ∈ V, f n * FIGold.apKernel L r n)| ≤
      4*(J+1:ℝ)*M*Real.sqrt ((V.card:ℝ)*H)*(1+Real.log H)^r3Loss J b

def kept (L : ℕ) (m : ℝ) (M : ℕ) :=
  (source L).filter (fun n => ¬ bad L m M n)

def residue (H L : ℕ) (m : ℝ) (w : ℕ → ℝ) (V : Finset ℕ) : ℝ :=
  weightedError (lowSet H) w (fun r =>
    ∑ n ∈ V, (W L m n - model L m (bins H) n) * FIGold.apKernel L r n)

variable {H J L : ℕ} {C m : ℝ} {w : ℕ → ℝ}

theorem split (H L : ℕ) (m : ℝ) (w : ℕ → ℝ) :
    weightedError (lowSet H) w (FIGold.apSum L (W L m)) =
      weightedError (lowSet H) w (FIGold.apSum L (model L m (bins H))) +
        (residue H L m w (lost L m (bins H)) + residue H L m w (kept L m (bins H))) := by
  unfold residue weightedError lost kept
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [← mul_add,← mul_add,sum_filter_add_sum_filter_not]
  simp only [source,FIGold.apSum,sub_mul,sum_sub_distrib]
  ring

section
variable [hh : R6Large H]
include hh

theorem lost_sum (sp : SparseBound) (bud : Budget H J C) (h : Level L m)
    (hu : L ≤ H) (hlo : H ≤ 2*L)
    (hw : ∀ r ∈ lowSet H, |w r| ≤ ((J:ℝ)+1)*(r.divisors.card:ℝ)^J) :
    R6Up H |residue H L m w (lost L m (bins H))| 0.9999996 := by
  have hL : 0 < L := Nat.zero_lt_of_lt h.size
  have hv : lost L m (bins H) ⊆ Ico 1 L := (filter_subset _ _).trans (filter_subset _ _)
  have he := sp hL hu (low_cover hlo) hv (b:=3) hw (by norm_num : (0:ℝ) ≤ 7)
    (f:=fun n => W L m n - model L m (bins H) n)
    (fun n hn => diff_all h (mem_Ico.mp (hv hn)).2 (mem_Ico.mp (hv hn)).1)
  have hc := (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).times bud.j
  have hd := hc.times (r6_cst (by norm_num : (0:ℝ) ≤ 7) (by norm_num))
  have hs := ((card_lost h hu bud.log).times (height H)).root
  exact (((hd.times hs).times bud.loss₃).raise (by norm_num [r6ι])).of_le (abs_nonneg _) he

theorem kept_sum (sp : SparseBound) (bud : Budget H J C) (h : Level L m)
    (hu : L ≤ H) (hlo : H ≤ 2*L)
    (hw : ∀ r ∈ lowSet H, |w r| ≤ ((J:ℝ)+1)*(r.divisors.card:ℝ)^J) :
    R6Up H |residue H L m w (kept L m (bins H))| 0.9999996 := by
  have hL : 0 < L := Nat.zero_lt_of_lt h.size
  have hv : kept L m (bins H) ⊆ Ico 1 L := (filter_subset _ _).trans (filter_subset _ _)
  have hf : ∀ n ∈ kept L m (bins H),
      |W L m n - model L m (bins H) n| ≤ (600000 / bins H) * (n.divisors.card:ℝ)^0 := by
    intro n hn
    rw [pow_zero,mul_one]
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    obtain ⟨hn,ho⟩ := mem_filter.mp hn
    unfold bad at hb
    obtain ⟨he,hv,hs⟩ := not_not.mp hb
    exact diff_small h bins_pos (mem_Ico.mp hn).2 ho he hv hs
  have he := sp hL hu (low_cover hlo) hv hw (by positivity) hf
  have ht : R6Up H (kept L m (bins H)).card 1 := by
    apply (height H).of_le (by positivity)
    apply Nat.cast_le.mpr
    exact (card_le_card hv).trans (by rw [Nat.card_Ico]; omega)
  have hc := (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).times bud.j
  have hd := hc.times (bud.fixed.over (bins_low H))
  have hs := (ht.times (height H)).root
  exact (((hd.times hs).times bud.loss₀).raise (by norm_num [r6ι])).of_le (abs_nonneg _) he

theorem combined (sp : SparseBound) (bud : Budget H J C) (htw : Twist C) (hC : 0 < C)
    (h : Level L m) (hu : L ≤ H) (hlo : H ≤ 2*L)
    (hw : ∀ r ∈ lowSet H, |w r| ≤ ((J:ℝ)+1)*(r.divisors.card:ℝ)^J) :
    |weightedError (lowSet H) w (FIGold.apSum L (W L m))| ≤ (H:ℝ)^(0.9999997:ℝ) := by
  have he := (lost_sum sp bud h hu hlo hw).plus (kept_sum sp bud h hu hlo hw) le_rfl le_rfl
  have ht := (model_sum (m:=m) bud htw hC h.size hu hlo hw).plus he (c:=0.99999961)
    (by norm_num) (by norm_num [r6ι])
  rw [split]
  exact (abs_add_le ..).trans ((add_le_add le_rfl (abs_add_le ..)).trans
    (ht.raise (by norm_num [r6ι])).le)
end

end L4Edge.Low
end
