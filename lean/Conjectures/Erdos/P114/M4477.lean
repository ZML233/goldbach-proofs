import Conjectures.Erdos.P114.M4315
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Conjectures.Erdos.P114.M4345
import Conjectures.Erdos.P114.M0427
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Conjectures.Erdos.P114.M4470
import Conjectures.Erdos.P114.M0299
section
noncomputable section
open Polynomial Set Real
namespace EHP
theorem real_root_count_of_phase (p : ℝ[X]) (hp : p ≠ 0)
    (φ : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hφ : ContinuousOn φ (Icc a b))
    (hroot : ∀ x ∈ Icc a b, Real.sin (φ x)=0 → p.eval x=0) :
    φ a-φ b ≤ Real.pi*((realRootCountIn p (Icc a b):ℝ)+1) := by
  classical
  let S := Finset.Ioc ⌊φ b/Real.pi⌋ ⌊φ a/Real.pi⌋
  let R := p.roots.toFinset.filter (fun x => x ∈ Icc a b)
  have he (j : ℤ) (hj : j ∈ S) :
      ∃ x ∈ Icc a b, φ x=(j:ℝ)*Real.pi := by
    obtain ⟨hjlo,hjhi⟩ := Finset.mem_Ioc.mp hj
    have hlow : φ b/Real.pi < (j:ℝ) := Int.floor_lt.mp hjlo
    have hhigh : (j:ℝ) ≤ φ a/Real.pi := Int.le_floor.mp hjhi
    have hmem : (j:ℝ)*Real.pi ∈ Icc (φ b) (φ a) :=
      ⟨(div_lt_iff₀ Real.pi_pos).mp hlow |>.le,
        (le_div_iff₀ Real.pi_pos).mp hhigh⟩
    exact intermediate_value_Icc' hab hφ hmem
  choose f hfi hfv using he
  let g : S → R := fun j => ⟨f j j.property,by
    apply Finset.mem_filter.mpr
    refine ⟨?_,hfi j j.property⟩
    rw [Multiset.mem_toFinset,mem_roots hp,IsRoot]
    apply hroot _ (hfi j j.property)
    rw [hfv j j.property]
    exact Real.sin_int_mul_pi j⟩
  have hinj : Function.Injective g := by
    intro i j hij
    have hx : f i i.property=f j j.property := congrArg Subtype.val hij
    have hh : (i:ℝ)*Real.pi=(j:ℝ)*Real.pi :=
      (hfv i i.property).symm.trans ((congrArg φ hx).trans (hfv j j.property))
    apply Subtype.ext
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hh
  have hc : S.card ≤ realRootCountIn p (Icc a b) := by
    have hR : R.card = realRootCountIn p (Icc a b) := by
      unfold realRootCountIn
      congr 1
      ext x
      simp only [R,Finset.mem_filter]
    rw [← hR]
    exact Finset.card_le_card_of_injective (f:=g) hinj
  have hfloor : (⌊φ a/Real.pi⌋:ℝ)-(⌊φ b/Real.pi⌋:ℝ) ≤ (S.card:ℝ) := by
    have hh : ⌊φ a/Real.pi⌋-⌊φ b/Real.pi⌋ ≤
        ((⌊φ a/Real.pi⌋-⌊φ b/Real.pi⌋).toNat:ℤ) := by omega
    dsimp [S]
    rw [Int.card_Ioc]
    exact_mod_cast hh
  have hcR : (S.card:ℝ) ≤ realRootCountIn p (Icc a b) := by exact_mod_cast hc
  have hA := Int.lt_floor_add_one (φ a/Real.pi)
  have hB := Int.floor_le (φ b/Real.pi)
  have hratio : (φ a-φ b)/Real.pi ≤ (realRootCountIn p (Icc a b):ℝ)+1 := by
    rw [sub_div]
    linarith
  have hh := (div_le_iff₀ Real.pi_pos).mp hratio
  simpa only [mul_comm] using hh
end EHP
end
end
section
noncomputable section
open Complex Polynomial Real Set
open scoped BigOperators
namespace EHP
theorem finite_product_norm_phase {ι:Type*} [Fintype ι] (z:ι→ℂ) :
    (∏ i,z i) = ((∏ i,‖z i‖:ℝ):ℂ)*
      Complex.exp (((∑ i,(z i).arg:ℝ):ℂ)*I) := by
  classical
  calc
    _ = ∏ i,((‖z i‖:ℝ):ℂ)*Complex.exp (((z i).arg:ℂ)*I) := by
      apply Finset.prod_congr rfl
      intro i _
      exact (Complex.norm_mul_exp_arg_mul_I (z i)).symm
    _ = (∏ i,((‖z i‖:ℝ):ℂ))*(∏ i,Complex.exp (((z i).arg:ℂ)*I)) :=
      Finset.prod_mul_distrib
    _ = _ := by
      rw [← Complex.exp_sum]
      push_cast
      rw [Finset.sum_mul]
theorem finite_product_im_phase {ι:Type*} [Fintype ι] (a:ℂ) (z:ι→ℂ) :
    (a*∏ i,z i).im=(‖a‖*∏ i,‖z i‖)*
      Real.sin (a.arg+∑ i,(z i).arg) := by
  have he : a*(∏ i,z i)=((‖a‖*(∏ i,‖z i‖):ℝ):ℂ)*
      Complex.exp (((a.arg+∑ i,(z i).arg:ℝ):ℂ)*I) := by
    rw [finite_product_norm_phase]
    conv_lhs => lhs; rw [← Complex.norm_mul_exp_arg_mul_I a]
    push_cast
    rw [add_mul,Complex.exp_add]
    ring
  rw [he]
  simp only [Complex.mul_im,ofReal_im,zero_mul,ofReal_re,add_zero,
    Complex.exp_ofReal_mul_I_im]
def horizontalProductPhase {ι:Type*} [Fintype ι] (a:ℂ) (ζ:ι→ℂ) (h x:ℝ) : ℝ :=
  a.arg+∑ i,horizontalRootArgument (ζ i) h x
theorem horizontalProductPhase_continuous {ι:Type*} [Fintype ι]
    (a:ℂ) (ζ:ι→ℂ) (h:ℝ) (hζ:∀ i,(ζ i).im≠h) :
    Continuous (horizontalProductPhase a ζ h) := by
  unfold horizontalProductPhase
  apply continuous_const.add
  exact continuous_finsetSum _ (fun i _ => horizontalRootArgument_continuous (ζ i) h (hζ i))
theorem horizontal_product_real_root_count {ι:Type*} [Fintype ι]
    (p:ℝ[X]) (hp:p≠0) (a:ℂ) (ζ:ι→ℂ) (h s:ℝ)
    (hs:0<s) (hh:0<h) (hζ:∀ i,(ζ i).im≠h)
    (heval:∀ x:ℝ,p.eval x=(a*∏ i,((x:ℂ)+(h:ℂ)*I-ζ i)).im) :
    (Fintype.card ι:ℝ)*(2/Real.pi)*Real.arctan (s/h)-
      (∑ i,‖ζ i‖)/s-2*(Finset.univ.filter (fun i => h<(ζ i).im)).card-1 ≤
      (realRootCountIn p (Icc (-s) s):ℝ) := by
  classical
  have hzeros (x:ℝ) (_hx:x∈Icc (-s) s)
      (hx:Real.sin (horizontalProductPhase a ζ h x)=0) : p.eval x=0 := by
    rw [heval,finite_product_im_phase]
    change (‖a‖*∏ i,‖(x:ℂ)+(h:ℂ)*I-ζ i‖)*
      Real.sin (horizontalProductPhase a ζ h x)=0
    rw [hx,mul_zero]
  have hcount:=real_root_count_of_phase p hp (horizontalProductPhase a ζ h)
    (-s) s (by linarith) (horizontalProductPhase_continuous a ζ h hζ).continuousOn hzeros
  have hloss:=Finset.sum_le_sum (fun i (_:i∈Finset.univ) =>
    horizontalRootArgument_loss (ζ i) s h hs hh (hζ i))
  have hind : (∑ i,(if h<(ζ i).im then 2*Real.pi else 0))=
      2*Real.pi*(Finset.univ.filter (fun i => h<(ζ i).im)).card := by
    rw [← Finset.sum_filter]
    simp
    ring
  have hnormsum : (∑ i,Real.pi*‖ζ i‖/s)=Real.pi*(∑ i,‖ζ i‖)/s := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hnormsum,hind] at hloss
  simp only [horizontalProductPhase,add_sub_add_left_eq_sub] at hcount
  have hh' : Real.pi*((Fintype.card ι:ℝ)*(2/Real.pi)*Real.arctan (s/h)-
      (∑ i,‖ζ i‖)/s-2*(Finset.univ.filter (fun i => h<(ζ i).im)).card-1) ≤
      Real.pi*(realRootCountIn p (Icc (-s) s):ℝ) := by
    have he : Real.pi*((Fintype.card ι:ℝ)*(2/Real.pi)*Real.arctan (s/h)-
        (∑ i,‖ζ i‖)/s-2*(Finset.univ.filter (fun i => h<(ζ i).im)).card-1) =
        (Fintype.card ι:ℝ)*(2*Real.arctan (s/h))-
          Real.pi*(∑ i,‖ζ i‖)/s-
          2*Real.pi*(Finset.univ.filter (fun i => h<(ζ i).im)).card-Real.pi := by
      field_simp [Real.pi_ne_zero]
    rw [he]
    nlinarith only [hloss,hcount]
  exact (mul_le_mul_iff_right₀ Real.pi_pos).mp hh'
end EHP
end
end
section
noncomputable section
open Polynomial Complex Real Set
open scoped BigOperators
namespace EHP
theorem monic_eval_on_rotated_line (G:ℂ[X]) (hG:G.Monic)
    (ξ:Fin G.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=G.roots)
    (u z:ℂ) (hu:u≠0) :
    G.eval (u*z)=u^G.natDegree*∏ i,(z-u⁻¹*ξ i) := by
  classical
  rw [(IsAlgClosed.splits G).eval_eq_prod_roots_of_monic hG,← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,
    List.prod_ofFn,Function.comp_apply]
  calc
    _=∏ i,u*(z-u⁻¹*ξ i) := by
      apply Finset.prod_congr rfl
      intro i _
      field_simp
    _=_ := by rw [Finset.prod_mul_distrib]; simp
theorem realSlice_iterated_derivative_nonzero (F:ℂ[X]) (hF:F.Monic)
    (u:ℂ) (hu:u≠0) (h:ℝ) (k:ℕ) (hk:k≤F.natDegree)
    (hdir:(u^F.natDegree).im≠0) :
    derivative^[k] (realSlice F u h)≠0 := by
  have hc : (derivative^[k] (realSlice F u h)).coeff (F.natDegree-k)≠0 := by
    rw [coeff_iterate_derivative,Nat.sub_add_cancel hk,nsmul_eq_mul,
      realSlice_top_coeff F hF hu h]
    apply mul_ne_zero
    · exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
    · exact hdir
  exact ne_of_apply_ne (fun P:ℝ[X] => P.coeff (F.natDegree-k)) (by simpa using hc)
theorem real_slice_inner_root_lower_bound (F G:ℂ[X]) (hF:F.Monic) (hG:G.Monic)
    (k:ℕ) (hk:k≤F.natDegree)
    (L:ℝ) (hderiv:derivative^[k] F=C (L:ℂ)*G)
    (ξ:Fin G.natDegree→ℂ) (hξ:(List.ofFn ξ:Multiset ℂ)=G.roots)
    (u:ℂ) (hu:‖u‖=1) (s h:ℝ) (hs:0<s) (hh:0<h)
    (hdir:(u^F.natDegree).im≠0) (hheight:∀ i,(u⁻¹*ξ i).im≠h) :
    (G.natDegree:ℝ)*(2/Real.pi)*Real.arctan (s/h)-(k:ℝ)-
      (∑ i,‖ξ i‖)/s-1-
      (2*(Finset.univ.filter (fun i => h<(u⁻¹*ξ i).im)).card+
        (F.natDegree:ℝ)-(realSlice F u h).roots.toFinset.card) ≤
      (realRootCountIn (realSlice F u h) (Icc (-s) s):ℝ) := by
  classical
  have hu0:u≠0:=norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let P:=derivative^[k] (realSlice F u h)
  have hP:P≠0:=realSlice_iterated_derivative_nonzero F hF u hu0 h k hk hdir
  have heval (x:ℝ) : P.eval x=
      (((L:ℂ)*u^(k+G.natDegree))*∏ i,((x:ℂ)+(h:ℂ)*I-u⁻¹*ξ i)).im := by
    dsimp [P]
    rw [realSlice_iterated_derivative,hderiv,imaginaryPart_eval]
    simp only [eval_mul,eval_C,eval_comp,eval_add,eval_X]
    have harg:u*(x:ℂ)+u*(h:ℂ)*I=u*((x:ℂ)+(h:ℂ)*I):=by ring
    rw [harg,monic_eval_on_rotated_line G hG ξ hξ u _ hu0,pow_add]
    congr 1
    ring
  have hcount:=horizontal_product_real_root_count P hP ((L:ℂ)*u^(k+G.natDegree))
    (fun i => u⁻¹*ξ i) h s hs hh hheight heval
  simp only [Fintype.card_fin,norm_mul,norm_inv,hu,inv_one,one_mul] at hcount
  have hrolle:=real_root_count_middle_lower_bound (realSlice F u h) k F.natDegree
    (realSlice_natDegree_le F u h) hk (-s) s (by linarith)
  have hrolleR : (realRootCountIn P (Icc (-s) s):ℝ)+
      ((realSlice F u h).roots.toFinset.card:ℝ) ≤
      (realRootCountIn (realSlice F u h) (Icc (-s) s):ℝ)+F.natDegree+k := by
    exact_mod_cast hrolle
  linarith only [hcount,hrolleR]
end EHP
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace EHP
theorem exists_direction_integral_le (f : ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) (T H C : ℝ)
    (hT : 0<T) (_hC : 0≤C) (P : ℝ → Prop) (hP : ∀ᵐ θ : ℝ, P θ)
    (hbound : (∫⁻ θ in Icc (0:ℝ) T, ∫⁻ h in Ioo (0:ℝ) H, f θ h) ≤
      ENNReal.ofReal (T*C)) :
    ∃ θ ∈ Icc (0:ℝ) T, P θ ∧
      (∫⁻ h in Ioo (0:ℝ) H, f θ h) ≤ ENNReal.ofReal C := by
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) T)
  have hmass : μ univ=ENNReal.ofReal T := by
    simp [μ,Real.volume_Icc]
  have hμ : μ≠0 := by
    intro hz
    have hzero : ENNReal.ofReal T=0 := hmass.symm.trans (by rw [hz]; simp)
    exact (ENNReal.ofReal_pos.mpr hT).ne' hzero
  have hgood : ∀ᵐ θ ∂μ, θ∈Icc (0:ℝ) T ∧ P θ :=
    (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae hP)
  let N : Set ℝ := {θ | ¬(θ∈Icc (0:ℝ) T ∧ P θ)}
  have hN : μ N=0 := (ae_iff).mp hgood
  have hm : Measurable (fun θ => ∫⁻ h in Ioo (0:ℝ) H, f θ h) := hf.lintegral_prod_right
  obtain ⟨θ,hθ,havg⟩ := exists_notMem_null_le_laverage hμ hm.aemeasurable hN
  have hθgood : θ∈Icc (0:ℝ) T ∧ P θ := by simpa only [N,mem_ofPred_eq,not_not] using hθ
  refine ⟨θ,hθgood.1,hθgood.2,havg.trans ?_⟩
  rw [laverage_eq,hmass]
  have hb : (∫⁻ θ, (∫⁻ h in Ioo (0:ℝ) H, f θ h) ∂μ) ≤ ENNReal.ofReal (T*C) := hbound
  apply (ENNReal.div_le_div_right hb _).trans_eq
  rw [ENNReal.ofReal_mul hT.le,mul_comm,
    ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top]
theorem exists_many_heights_le (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (H c γ : ℝ) (hH : 0<H) (hc : 0<c) (_hγ : 0≤γ) (hγ1 : γ≤1)
    (hbound : (∫⁻ h in Ioo (0:ℝ) H, f h) ≤ ENNReal.ofReal (c*((1-γ)*H))) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E⊆Ioo 0 H ∧
      ENNReal.ofReal (γ*H) ≤ volume E ∧ ∀ h∈E, f h≤ENNReal.ofReal c := by
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) H)
  let B : Set ℝ := {h | ENNReal.ofReal c<f h}
  have hB : MeasurableSet B := measurableSet_lt measurable_const hf
  have hBbound : μ B ≤ ENNReal.ofReal ((1-γ)*H) := by
    have hM := meas_ge_le_lintegral_div (μ:=μ) hf.aemeasurable
      (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
    have hsub : B ⊆ {h | ENNReal.ofReal c≤f h} := by
      intro h hh
      change ENNReal.ofReal c≤f h
      exact (show ENNReal.ofReal c<f h from hh).le
    refine ((measure_mono hsub).trans hM).trans ?_
    apply (ENNReal.div_le_div_right hbound _).trans_eq
    rw [ENNReal.ofReal_mul hc.le,mul_comm,
      ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
  let E := Ioo (0:ℝ) H \ B
  refine ⟨E,measurableSet_Ioo.diff hB,sdiff_subset,?_,?_⟩
  · have hm : μ univ=ENNReal.ofReal H := by simp [μ,Real.volume_Ioo]
    have he : volume E=μ (univ \ B) := by
      rw [Measure.restrict_apply (MeasurableSet.univ.diff hB)]
      congr 1
      ext h
      simp only [E,mem_inter_iff,Set.mem_sdiff,mem_univ,true_and,and_comm]
    rw [he]
    have hsub := (tsub_le_tsub_left hBbound (μ univ)).trans
      (le_measure_sdiff (μ:=μ) (s₁:=univ) (s₂:=B))
    rw [hm] at hsub
    have heq : ENNReal.ofReal H-ENNReal.ofReal ((1-γ)*H)=ENNReal.ofReal (γ*H) := by
      rw [← ENNReal.ofReal_sub H (mul_nonneg (sub_nonneg.mpr hγ1) hH.le)]
      congr 1
      ring
    rwa [heq] at hsub
  · intro h hh
    exact le_of_not_gt hh.2
end EHP
end
end
section
noncomputable section
open MeasureTheory Filter Set Polynomial Complex
open scoped ENNReal NNReal
namespace EHP
theorem ae_slice_regular_direction (n : ℕ) (hn : 0<n) :
    ∀ᵐ θ : ℝ, (Complex.exp ((θ:ℂ)*I)^n).im≠0 := by
  have hae : ∀ᵐ θ : ℝ, Real.sin ((n:ℝ)*θ)≠0 := by
    rw [ae_iff]
    simpa using (countable_zero_slice_directions n hn).measure_zero volume
  filter_upwards [hae] with θ hθ
  have he : (Complex.exp ((θ:ℂ)*I)^n).im=Real.sin ((n:ℝ)*θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul,mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((n:ℝ)*θ)
  rwa [he]
theorem exists_parallel_slices_cost_le {m : ℕ} (F : ℂ[X]) (hF : F.Monic)
    (hn : 0<F.natDegree) (ξ : Fin m → ℂ) (H γ C : ℝ)
    (hH : 0<H) (hγ : 0≤γ) (hγ1 : γ<1) (hC : 0<C)
    (hbudget : 2*(2*(∑ i,‖ξ i‖)+lineDeficit F) ≤ 2*Real.pi*C) :
    ∃ θ ∈ Icc (0:ℝ) (2*Real.pi),
      (Complex.exp ((θ:ℂ)*I)^F.natDegree).im≠0 ∧
      ∃ E : Set ℝ, MeasurableSet E ∧ E⊆Ioo 0 H ∧
        ENNReal.ofReal (γ*H) ≤ volume E ∧
        ∀ h∈E, (∀ i,normalProjection θ (ξ i)≠h) ∧
          parallelSliceCost F ξ θ h ≤ ENNReal.ofReal (C/((1-γ)*H)) := by
  have hm := measurable_parallelSliceCost F ξ
  have hb : (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioo (0:ℝ) H,
      parallelSliceCost F ξ θ h) ≤ ENNReal.ofReal ((2*Real.pi)*C) :=
    (parallelSliceCost_integral_le F hF hn ξ H).trans (ENNReal.ofReal_le_ofReal hbudget)
  obtain ⟨θ,hθ,hdir,hθint⟩ := exists_direction_integral_le (parallelSliceCost F ξ)
    hm (2*Real.pi) H C (by positivity) hC.le
    (fun θ => (Complex.exp ((θ:ℂ)*I)^F.natDegree).im≠0)
    (ae_slice_regular_direction F.natDegree hn) hb
  have hd : 0<(1-γ)*H := mul_pos (sub_pos.mpr hγ1) hH
  have hθmeas : Measurable (parallelSliceCost F ξ θ) := by
    simpa only [Function.comp_def,Function.uncurry] using! hm.comp
      (show Measurable (fun h : ℝ => (θ,h)) by fun_prop)
  have heq : (C/((1-γ)*H))*((1-γ)*H)=C := div_mul_cancel₀ C hd.ne'
  have hθbound : (∫⁻ h in Ioo (0:ℝ) H, parallelSliceCost F ξ θ h) ≤
      ENNReal.ofReal ((C/((1-γ)*H))*((1-γ)*H)) := by rwa [heq]
  obtain ⟨E,hEm,hEs,hEv,hEc⟩ := exists_many_heights_le (parallelSliceCost F ξ θ)
    hθmeas H (C/((1-γ)*H)) γ hH (div_pos hC hd) hγ hγ1.le hθbound
  let B : Set ℝ := range (fun i => normalProjection θ (ξ i))
  have hB : B.Finite := Set.finite_range _
  have hBzero : volume B=0 := hB.measure_zero volume
  refine ⟨θ,hθ,hdir,E\B,hEm.diff hB.measurableSet,
    sdiff_subset.trans hEs,?_,?_⟩
  · rwa [measure_sdiff_null hBzero]
  · intro h hh
    refine ⟨?_,hEc h hh.1⟩
    intro i hi
    exact hh.2 ⟨i,hi⟩
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Set
open scoped ENNReal
namespace EHP
theorem parallelSliceCost_toReal {m : ℕ} (F : ℂ[X]) (hF : F.Monic)
    (ξ : Fin m → ℂ) (θ h : ℝ)
    (hdir : (Complex.exp ((θ : ℂ)*I)^F.natDegree).im ≠ 0) :
    (parallelSliceCost F ξ θ h).toReal =
      2*(rootsAboveHeight ξ θ h : ℝ) + F.natDegree -
        (realSlice F (Complex.exp ((θ : ℂ)*I)) h).roots.toFinset.card := by
  have hnon := realSlice_ne_zero F hF (Complex.exp_ne_zero _) h hdir
  rw [parallelSliceCost, polynomialAngularCount_zero_eq,
    polynomial_intersection_count_eq_root_card F θ h hnon, ← ENNReal.natCast_sub,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
  rw [Nat.cast_sub (R:=ℝ) (sliceIntersection_count_le F (Complex.exp ((θ:ℂ)*I)) h)]
  ring
theorem exists_parallel_slices_root_lower_bound (F : ℂ[X]) (hF : F.Monic)
    (hn : 0<F.natDegree) (k : ℕ) (hk : k≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = (monicIteratedDerivative F k).roots)
    (s H γ B : ℝ) (hs : 0<s) (hH : 0<H) (hγ : 0≤γ) (hγ1 : γ<1) (hB : 0<B)
    (hbudget : 2*(2*(∑ i,‖ξ i‖)+lineDeficit F) ≤ 2*Real.pi*B) :
    ∃ θ ∈ Icc (0:ℝ) (2*Real.pi), (Complex.exp ((θ:ℂ)*I)^F.natDegree).im≠0 ∧
      ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioo 0 H ∧ ENNReal.ofReal (γ*H) ≤ volume E ∧
        ∀ h∈E, ((F.natDegree-k : ℕ) : ℝ)*(2/Real.pi)*Real.arctan (s/H) -
          k - (∑ i,‖ξ i‖)/s - 1 - B/((1-γ)*H) ≤
          (realRootCountIn (realSlice F (Complex.exp ((θ:ℂ)*I)) h) (Icc (-s) s) : ℝ) := by
  classical
  obtain ⟨θ,hθ,hdir,E,hEm,hEs,hEv,hgood⟩ :=
    exists_parallel_slices_cost_le F hF hn ξ H γ B hH hγ hγ1 hB hbudget
  refine ⟨θ,hθ,hdir,E,hEm,hEs,hEv,?_⟩
  let u := Complex.exp ((θ:ℂ)*I)
  have hproj (z : ℂ) : (u⁻¹*z).im = normalProjection θ z := by
    simp only [u,normalProjection,neg_mul,Complex.exp_neg]
  intro h hh
  obtain ⟨hheight,hcost⟩ := hgood h hh
  obtain ⟨hh0,hhH⟩ := hEs hh
  have hupper := ENNReal.toReal_le_of_le_ofReal
    (div_nonneg hB.le (mul_nonneg (sub_nonneg.mpr hγ1.le) hH.le)) hcost
  rw [parallelSliceCost_toReal F hF ξ θ h hdir] at hupper
  have hroots := real_slice_inner_root_lower_bound F (monicIteratedDerivative F k) hF
    (monicIteratedDerivative_monic F hF k hk) k hk (F.natDegree.descFactorial k : ℝ)
    (by simpa using monicIteratedDerivative_identity F k hk) ξ hξ u
    (Complex.norm_exp_ofReal_mul_I θ) s h hs hh0 hdir (fun i => by
      rw [hproj]; exact hheight i)
  simp only [hproj,monicIteratedDerivative_natDegree F hF k hk] at hroots
  change 2*((Finset.univ.filter (fun i => h<normalProjection θ (ξ i))).card : ℝ) +
    F.natDegree - (realSlice F u h).roots.toFinset.card ≤ _ at hupper
  have hangle := Real.arctan_mono (div_le_div_of_nonneg_left hs.le hh0 hhH.le)
  have hscaled := mul_le_mul_of_nonneg_left hangle
    (show 0≤((F.natDegree-k : ℕ) : ℝ)*(2/Real.pi) by positivity)
  change _ ≤ (realRootCountIn (realSlice F u h) (Icc (-s) s) : ℝ)
  linarith only [hroots,hupper,hscaled]
end EHP
end
end
