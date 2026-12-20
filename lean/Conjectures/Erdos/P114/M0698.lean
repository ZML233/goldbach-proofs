import Conjectures.Erdos.P114.M0696
import Conjectures.Erdos.P114.M0493
import Conjectures.Erdos.P114.M0625
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal
namespace EHP.Certificates
def CoefficientsWithin (F : ℂ[X]) (n : ℕ) (bounds : Array ℕ) : Prop :=
  ∀ j, 1≤j → j<bounds.size → ‖F.coeff (n-j)‖≤(descentEntry bounds j:ℝ)
private theorem entry_nonnegative (a : Array ℕ) (j : ℕ) : 0≤(descentEntry a j:ℝ) := by
  unfold descentEntry
  positivity
namespace DerivativeDescentStep
private theorem unit_nonneg (s : DerivativeDescentStep) (j : ℕ) : 0≤(s.unit j:ℝ) := by
  unfold unit
  positivity
theorem propagate_at (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ)
    (line : ℚ) (hlinepos : 0<line) (hs : s.valid n old line)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (v₀ u : ℂ) (hu : ‖u‖=1) (hline : affineLineDeficit F v₀ u≤(line:ℝ))
    (hold : CoefficientsWithin F n old) : CoefficientsWithin F n s.after := by
  obtain ⟨hk,hkn,hr,herr,hsin,hcos,hsample,hunit,hchoice,hscale,hsize,hafter⟩ := hs
  let m := n-s.k
  let G := monicIteratedDerivative F s.k
  have hm : 5≤m := by dsimp only [m]; omega
  have hG : G.Monic := monicIteratedDerivative_monic F hF s.k (by omega)
  have hdeg : G.natDegree=m := (monicIteratedDerivative_natDegree F hF s.k (by omega)).trans (by rw [hd])
  obtain ⟨ξ,hξ⟩ := exists_root_enumeration G
  obtain ⟨i,_,hfin,hsharp,hE⟩ := finite_derivative_root_radius F hF hc s.k (by omega)
    (by omega) ξ hξ v₀ u hu
  let R := ‖ξ i‖
  have hR₀ : 0≤R := norm_nonneg _
  let U := weightedRootEnergy ξ (fun _ => 1)
  change 2*equalPairConstant*R≤U.toReal at hsharp
  change U.toReal≤affineLineDeficit F v₀ u+sampledErrorBound (F.natDegree-s.k) s.k*R at hE
  have he : 0≤(s.sample:ℝ) := Rat.cast_nonneg.mpr herr
  have hr' : 0<(s.radius:ℝ) := Rat.cast_pos.mpr hr
  have hsam := (descent_sampling_bound n s.k hk (by omega) hsin hcos).trans
    ((Rat.cast_le (K:=ℝ)).mpr hsample)
  rw [hd] at hE
  have hl : 0<(line:ℝ) := Rat.cast_pos.mpr hlinepos
  have hbudget : U.toReal≤(line:ℝ)+(s.sample:ℝ)*R :=
    hE.trans (add_le_add hline (mul_le_mul_of_nonneg_right hsam hR₀))
  have hpair : (913/500:ℝ)≤2*equalPairConstant := by linarith only [equalPairConstant_gt]
  have hroot : (913/500:ℝ)*R≤(line:ℝ)+(s.sample:ℝ)*R :=
    (mul_le_mul_of_nonneg_right hpair hR₀).trans (hsharp.trans hbudget)
  let A := ((line:ℝ)+(s.sample:ℝ)*R)/(913/500)
  have hA : 0<A := by dsimp only [A]; positivity
  have hU : U≤ENNReal.ofReal (2*equalPairConstant*A) := by
    rw [←ENNReal.ofReal_toReal (show U≠⊤ from hfin.ne)]
    apply ENNReal.ofReal_le_ofReal
    apply hbudget.trans
    calc
      _ = (913/500:ℝ)*A := by dsimp only [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hpair hA.le
  have hcoeff (j : ℕ) (hj : j≤m) : ‖G.coeff (m-j)‖≤(s.unit j:ℝ)*A^j := by
    rcases hunit with ⟨hunit0,hnewton⟩ | ⟨hm₂,hm₁₇,hrow⟩
    · have hg0 : (1:ℝ)≤(s.unit 0:ℝ) := by exact_mod_cast hunit0
      have hrec (j : ℕ) (hj : 2≤j) (hj' : j≤m) :
          min ((m.choose j:ℝ)*((1000/433)/(m:ℝ))^j)
            ((∑ l∈range j, (s.unit l:ℝ)*(descentPowerBound m (j-l):ℝ))/(j:ℝ)) ≤ (s.unit j:ℝ) := by
        have h := hnewton ⟨j-2,by change j-2 < m-1; omega⟩
        dsimp only at h
        rw [Nat.sub_add_cancel hj] at h
        have hh := (Rat.cast_le (K:=ℝ)).mpr h
        push_cast [Rat.cast_min,←Nat.choose_eq_fast_choose] at hh
        exact hh
      exact descent_coefficient_bounds F hF hc n s.k hd hkn ξ hξ A hA hU
        (fun j => (s.unit j:ℝ)) hg0 (s.unit_nonneg 1) hrec j hj
    · have hGc := monicIteratedDerivative_centered F hF hc s.k (by omega)
      have hcenter : ∑ l, ξ l=0 := by
        have hh := (isCentered_iff_sum_roots G hG (by omega)).mp hGc
        rw [←hξ] at hh
        simpa only [Multiset.sum_coe,List.sum_ofFn] using hh
      have hbound := PeeledRoots.bounds_for_degree G.natDegree (by omega) (by omega)
        ξ A hA hcenter hU j (by omega)
      rw [labeledPolynomial_of_enumeration G hG ξ hξ,hdeg] at hbound
      change ‖G.coeff (m-j)‖≤(peelCap s.unitCoefficients j:ℝ)*A^j
      rwa [hrow]
  have hR : R≤(s.radius:ℝ) := by
    by_contra! hRlarge
    rcases hchoice with hbase | hsum
    · have hbase' := (Rat.cast_le (K:=ℝ)).mpr hbase
      push_cast at hbase'
      have hK : (s.sample:ℝ)<913/500 := by
        by_contra! hno
        linarith only [hl,hbase',mul_le_mul_of_nonneg_right hno hr'.le]
      nlinarith only [hbase',hroot,mul_pos (sub_pos.mpr hRlarge) (sub_pos.mpr hK)]
    · have hRpos := hr'.trans hRlarge
      have hsum₀ := root_normalized_coefficient_sum G hG m hdeg (ξ i)
        (norm_pos_iff.mp hRpos) (root_enumeration_eval_eq_zero G ξ hξ i)
      change 1≤∑ l∈range m, ‖G.coeff l‖/R^(m-l) at hsum₀
      have hb (j : ℕ) (hj : 0<j) (hjm : j≤m) :
          ‖G.coeff (m-j)‖/R^j≤(s.rootTerm n old j line:ℝ) := by
        have hf := descent_root_fraction line s.sample R s.radius (s.unit j)
          ‖G.coeff (m-j)‖ j hl he hr' hRlarge.le (s.unit_nonneg j) (hcoeff j hjm)
        unfold rootTerm
        split_ifs with hknown
        · rw [Rat.cast_min]
          apply le_min _ (by push_cast; exact hf)
          obtain ⟨hj₂,hjo⟩ := hknown
          have hratio := descent_choose_ratio_pos n m j (by dsimp [m]; omega) hjm
          have hco := hold j (by omega) hjo
          rw [descent_derivative_ratio F n s.k j hd (by omega) hjm] at hco
          have hp : ‖G.coeff (m-j)‖≤(descentEntry old j:ℝ)/(descentChooseRatio n m j:ℝ) :=
            (le_div_iff₀ hratio).mpr (by simpa only [mul_comm] using hco)
          push_cast
          exact (div_le_div_of_nonneg_right hp (pow_pos hRpos _).le).trans
            (div_le_div_of_nonneg_left (div_nonneg (entry_nonnegative _ _) hratio.le)
              (pow_pos hr' _) (pow_le_pow_left₀ hr'.le hRlarge.le _))
        · push_cast
          exact hf
      have hsumle : (∑ l∈range m, ‖G.coeff l‖/R^(m-l)) ≤
          ∑ l∈range m, (s.rootTerm n old (m-l) line:ℝ) := by
        apply sum_le_sum
        intro l hl
        have hl' := mem_range.mp hl
        simpa only [Nat.sub_sub_self hl'.le] using hb (m-l) (by omega) (by omega)
      have hsum' := (Rat.cast_lt (K:=ℝ)).mpr hsum
      push_cast at hsum'
      exact (not_lt_of_ge (hsum₀.trans hsumle)) hsum'
  have hA' : A≤(s.energyScale:ℝ) := by
    have hsc := (Rat.cast_le (K:=ℝ)).mpr hscale
    push_cast at hsc
    apply le_trans _ hsc
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hR he)
  intro j hj hlast
  have hjm : j≤m := by rw [hsize] at hlast; exact Nat.le_of_lt_succ hlast
  by_cases h1 : j=1
  · subst j
    have hcz : F.coeff (n-1)=0 := by simpa only [IsCentered,hd] using hc
    rw [hcz,norm_zero]
    exact entry_nonnegative _ _
  have hj2 : 2≤j := by omega
  have hrow := hafter ⟨j-2,by change j-2<m-1; omega⟩
  dsimp only at hrow
  rw [Nat.sub_add_cancel hj2] at hrow
  apply le_trans _ ((Rat.cast_le (K:=ℝ)).mpr hrow)
  have hratio := descent_choose_ratio_pos n m j (by dsimp [m]; omega) hjm
  have hfresh : ‖F.coeff (n-j)‖≤(descentChooseRatio n m j:ℝ)*(s.unit j:ℝ)*(s.energyScale:ℝ)^j := by
    rw [descent_derivative_ratio F n s.k j hd (by omega) hjm,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hcoeff j hjm).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hA' j) (s.unit_nonneg j))) hratio.le
  unfold nextCap
  split_ifs with hknown
  · rw [Rat.cast_min]
    exact le_min (hold j hj hknown.2) (by push_cast; exact hfresh)
  · push_cast
    exact hfresh
theorem propagate (s : DerivativeDescentStep) (n : ℕ) (old : Array ℕ) (hs : s.valid n old)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (v₀ u : ℂ) (hu : ‖u‖=1) (hline : affineLineDeficit F v₀ u≤49/60)
    (hold : CoefficientsWithin F n old) : CoefficientsWithin F n s.after := by
  exact s.propagate_at n old (49/60) (by norm_num) hs F hF hd hc v₀ u hu
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hline) hold
end DerivativeDescentStep
end EHP.Certificates
