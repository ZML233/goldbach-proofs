import Conjectures.Erdos.P114.M4386
import Conjectures.Erdos.P114.M4483
import Conjectures.Erdos.P114.M0681
import Conjectures.Erdos.P114.M0421
import Conjectures.Erdos.P114.M0318
import Mathlib.Topology.Order.Monotone
section
noncomputable section
open Polynomial Complex Finset Set
namespace EHP
private theorem rotated_power_coeff (u : ℂ) (h : ℝ) (d j : ℕ) :
    ((C u*X+C (u*(h:ℂ)*I))^d).coeff j =
      u^d*(((h:ℂ)*I)^(d-j)*(d.choose j:ℂ)) := by
  rw [show C u*X+C (u*(h:ℂ)*I)=C u*(X+C ((h:ℂ)*I)) by
    rw [mul_add,←C_mul,mul_assoc],mul_pow,←C_pow,coeff_C_mul,coeff_X_add_C_pow]
theorem high_part_real_slice_coeff (F : ℂ[X]) (k j : ℕ) (hk : k≤F.natDegree)
    (u : ℂ) (hu : ‖u‖=1) (h H : ℝ) (hh : |h|≤H) (T : ℕ → ℝ)
    (hT : ∀ i, i≤F.natDegree-k → ‖(polynomialHighPart F k).coeff (F.natDegree-i)‖≤T i) :
    |(realSlice (polynomialHighPart F k) u h).coeff j| ≤
      ∑ i∈range (F.natDegree-k+1), T i*((F.natDegree-i).choose j:ℝ)*H^(F.natDegree-i-j) := by
  rw [realSlice,imaginaryPart_coeff]
  apply (abs_im_le_norm _).trans
  simp only [polynomialHighPart,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,finsetSum_coeff,coeff_C_mul,
    rotated_power_coeff]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  have hi' : i≤F.natDegree-k := by simpa using hi
  have ht := hT i hi'
  rw [polynomialHighPart_coeff F k _ hk,ite_eq_left (by omega)] at ht
  simp only [norm_mul,norm_pow,hu,one_pow,norm_I,mul_one,one_mul,norm_real,Real.norm_eq_abs,
    Complex.norm_natCast]
  rw [mul_right_comm (T i),mul_assoc]
  have hT₀ : 0≤T i := (norm_nonneg _).trans ht
  gcongr
theorem iterated_real_slice_disk_bound (F : ℂ[X]) (k : ℕ) (hk : k≤F.natDegree)
    (u : ℂ) (hu : ‖u‖=1) (s h H B : ℝ) (hh : |h|≤H)
    (hB : ∀ z : ℂ, ‖z‖≤Real.sqrt (s^2+H^2) → ‖(monicIteratedDerivative F k).eval z‖≤B)
    (x : ℝ) (hx : x∈Icc (-s) s) :
    |(derivative^[k] (realSlice F u h)).eval x|≤(F.natDegree.descFactorial k:ℝ)*B := by
  have harg : u*(x:ℂ)+u*(h:ℂ)*I=u*((x:ℂ)+(h:ℂ)*I) := by ring
  have hz : ‖u*((x:ℂ)+(h:ℂ)*I)‖≤Real.sqrt (s^2+H^2) := by
    rw [norm_mul,hu,one_mul]
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,ofReal_re,mul_re,I_re,mul_zero,
      ofReal_im,I_im,sub_zero,add_zero,add_im,mul_im,mul_one,zero_add]
    nlinarith only [sq_le_sq' hx.1 hx.2, sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2]
  rw [realSlice_iterated_derivative,monicIteratedDerivative_identity F k hk,imaginaryPart_eval]
  apply (abs_im_le_norm _).trans
  simp only [eval_mul,eval_C,eval_comp,eval_add,eval_X,harg,norm_mul,norm_pow,hu,one_pow,
    one_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hB _ hz) (Nat.cast_nonneg _)
theorem finite_low_slice_coeff (F : ℂ[X]) (k : ℕ) (hk : k≤F.natDegree)
    (u : ℂ) (hu : ‖u‖=1) (s h H B : ℝ) (hs : 0≤s) (hh : |h|≤H) (hB₀ : 0≤B)
    (hB : ∀ z : ℂ, ‖z‖≤Real.sqrt (s^2+H^2) → ‖(monicIteratedDerivative F k).eval z‖≤B)
    (T : ℕ → ℝ) (hT : ∀ i, i≤F.natDegree-k → ‖(polynomialHighPart F k).coeff (F.natDegree-i)‖≤T i)
    (M : ℕ) (hn : ∀ i, i<k → M+i≤realRootCountIn (derivative^[i] (realSlice F u h)) (Icc (-s) s))
    (j l : ℕ) (bs : List ℕ) (hb : j+(l+bs.sum)=k) (ha : admissibleInterpolationBlocks M j (l::bs)) :
    |(realSlice (F-polynomialHighPart F k) u h).coeff j| ≤
      (s^l*(2*s)^bs.sum/((l.factorial:ℝ)*((bs.map Nat.factorial).prod:ℝ))*
       ((F.natDegree.descFactorial k:ℝ)*B))/(j.factorial:ℝ)+
      ∑ i∈range (F.natDegree-k+1), T i*((F.natDegree-i).choose j:ℝ)*H^(F.natDegree-i-j) := by
  have hD := iterated_interpolation_at_zero (realSlice F u h) s ((F.natDegree.descFactorial k:ℝ)*B)
    hs (by positivity) M k hn (iterated_real_slice_disk_bound F k hk u hu s h H B hh hB) j l bs hb ha
  rw [←coeff_zero_eq_eval_zero,coeff_iterate_derivative,zero_add,Nat.descFactorial_self,
    nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hD
  have hj : (0:ℝ)<j.factorial := by positivity
  rw [mul_comm (j.factorial:ℝ)] at hD
  have hF := (le_div_iff₀ hj).mpr hD
  have hsub : (realSlice (F-polynomialHighPart F k) u h).coeff j=
      (realSlice F u h).coeff j-(realSlice (polynomialHighPart F k) u h).coeff j := by
    simp only [realSlice,imaginaryPart_coeff,sub_comp,coeff_sub,Complex.sub_im]
  rw [hsub]
  exact (abs_sub _ _).trans (add_le_add hF (high_part_real_slice_coeff F k j hk u hu h H hh T hT))
end EHP
end
end
section
noncomputable section
open Polynomial Complex Finset Set
namespace EHP
def higherCoefficientTail (k j : ℕ) (H : ℝ) (B : ℕ → ℝ) : ℝ :=
  ∑ l∈range (k-1-j), ((l+1+j).choose j:ℝ)*B (l+1+j)*H^(l+1)
private theorem two_height_coefficient_step (Q : ℂ[X]) (u : ℂ) (hu : ‖u‖=1)
    (k j : ℕ) (hp : Q.natDegree<k) (hj : j+1<k)
    (h₀ h₁ H d : ℝ) (h₀₀ : 0≤h₀) (h₁H : h₁≤H) (hd : 0<d) (hsep : d≤h₁-h₀)
    (K B : ℕ → ℝ) (hK₀ : ∀ i<k, |(realSlice Q u h₀).coeff i|≤K i)
    (hK₁ : ∀ i<k, |(realSlice Q u h₁).coeff i|≤K i)
    (hB : ∀ t, j+1<t → t<k → ‖Q.coeff t‖≤B t) :
    ‖Q.coeff (j+1)‖ ≤ K (j+1)+2*K j/(d*(j+1:ℕ))+
      2*higherCoefficientTail k (j+1) H B := by
  let P := Q.comp (C u*X)
  have hu₀ : u≠0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hdeg : P.natDegree<k :=
    (natDegree_comp_le.trans (by rw [natDegree_C_mul_X u hu₀,mul_one] : _≤Q.natDegree)).trans_lt hp
  have hcoef (t : ℕ) : ‖P.coeff t‖=‖Q.coeff t‖ := by
    simp only [P,comp_C_mul_X_coeff,norm_mul,norm_pow,hu,one_pow,mul_one]
  let f (h : ℝ) := (hasseDeriv (j+1) P).eval ((h:ℂ)*I)
  let b := higherCoefficientTail k (j+1) H B
  have htail (h : ℝ) (hh : 0≤h) (hhH : h≤H) : ‖f h-P.coeff (j+1)‖≤b := by
    exact hasse_eval_tail_bound P k (j+1) hdeg hj H _ (by simpa [abs_of_nonneg hh])
      B (fun t ht htk => (hcoef t).le.trans (hB t ht htk))
  obtain ⟨h,hh,hreal⟩ := exists_real_taylor_bound_between_heights Q u j h₀ h₁ d (K j) hd hsep
    (hK₀ j (by omega)) (hK₁ j (by omega))
  have h₀H : h₀≤H := by linarith
  have hrealDiff := (abs_re_le_norm _).trans (htail h (h₀₀.trans hh.1.le) (hh.2.le.trans h₁H))
  have himDiff := (abs_im_le_norm _).trans (htail h₀ h₀₀ h₀H)
  have hI := hK₀ (j+1) hj
  rw [realSlice_coeff_hasse] at hI
  change |(f h₀).im|≤K (j+1) at hI
  change |(f h).re|≤2*K j/(d*(j+1:ℕ)) at hreal
  rw [Complex.sub_re,abs_sub_comm] at hrealDiff
  rw [Complex.sub_im,abs_sub_comm] at himDiff
  have hR : |(P.coeff (j+1)).re|≤b+2*K j/(d*(j+1:ℕ)) := by
    calc
      _ = |((P.coeff (j+1)).re-(f h).re)+(f h).re| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hrealDiff hreal)
  have hIm : |(P.coeff (j+1)).im|≤b+K (j+1) := by
    calc
      _ = |((P.coeff (j+1)).im-(f h₀).im)+(f h₀).im| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add himDiff hI)
  rw [←hcoef (j+1)]
  linarith only [norm_le_abs_re_add_abs_im (P.coeff (j+1)),hIm,hR]
theorem two_height_coefficient_recovery (Q : ℂ[X]) (u : ℂ) (hu : ‖u‖=1)
    (k : ℕ) (hp : Q.natDegree<k) (h₀ h₁ H d : ℝ) (h₀₀ : 0≤h₀) (h₁H : h₁≤H)
    (hd : 0<d) (hsep : d≤h₁-h₀) (K B : ℕ → ℝ)
    (hK₀ : ∀ i<k, |(realSlice Q u h₀).coeff i|≤K i)
    (hK₁ : ∀ i<k, |(realSlice Q u h₁).coeff i|≤K i)
    (hrec : ∀ j, j+1<k → K (j+1)+2*K j/(d*(j+1:ℕ))+
      2*higherCoefficientTail k (j+1) H B≤B (j+1)) :
    ∀ j, 0<j → j<k → ‖Q.coeff j‖≤B j := by
  intro j hj hjk
  generalize hN : k-j=N
  induction N using Nat.strong_induction_on generalizing j with
  | ind N ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    exact (two_height_coefficient_step Q u hu k i hp hjk h₀ h₁ H d h₀₀ h₁H hd hsep K B hK₀ hK₁
      (fun t ht htk => ih (k-t) (by omega) t (by omega) htk rfl)).trans (hrec i hjk)
theorem disk_derivative_of_coefficient_bounds (Q : ℂ[X]) (k : ℕ) (hk : 0<k) (hp : Q.natDegree<k)
    (B : ℕ → ℝ) (hB : ∀ j, 0<j → j<k → ‖Q.coeff j‖≤B j)
    (r : ℝ) (z : ℂ) (hz : ‖z‖≤r) :
    ‖Q.derivative.eval z‖ ≤ ∑ j∈range (k-1), (j+1:ℕ)*B (j+1)*r^j := by
  by_cases hk₁ : k=1
  · have hconst : Q=C (Q.coeff 0) := eq_C_of_natDegree_le_zero (by omega)
    rw [show Q.derivative=0 by rw [hconst,derivative_C],hk₁]
    simp
  rw [Polynomial.eval_eq_sum_range' (n:=k-1)
    ((natDegree_derivative_le Q).trans_lt (by omega)) z]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  have hb := hB (j+1) (by omega) (by have := mem_range.mp hj; omega)
  have hb₀ := (norm_nonneg _).trans hb
  have hc : ‖(j:ℂ)+1‖=((j+1:ℕ):ℝ) := by rw [←Nat.cast_succ,Complex.norm_natCast]
  simp only [coeff_derivative,norm_mul,norm_pow,hc]
  calc
    _ ≤ (B (j+1)*(j+1:ℕ))*r^j := by gcongr
    _ = _ := by push_cast; ring
end EHP
end
end
section
noncomputable section
open Set MeasureTheory Polynomial Complex
namespace EHP
theorem separated_heights_in_closure (E : Set ℝ) (H d : ℝ) (hd : 0<d)
    (hsub : E⊆Ioo 0 H) (hvol : ENNReal.ofReal d≤volume E) :
    ∃ h₀∈closure E, ∃ h₁∈closure E, 0≤h₀ ∧ h₁≤H ∧ d≤h₁-h₀ := by
  have he : E.Nonempty := by
    by_contra! hempty
    rw [hempty,measure_empty,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at hvol
    exact hd.not_ge hvol
  have hlo : BddBelow E := ⟨0,fun _ hx => (hsub hx).1.le⟩
  have hhi : BddAbove E := ⟨H,fun _ hx => (hsub hx).2.le⟩
  have hc : E⊆Icc (sInf E) (sSup E) :=
    fun x hx => ⟨csInf_le hlo hx,le_csSup hhi hx⟩
  have hwidth := hvol.trans (measure_mono hc)
  rw [Real.volume_Icc] at hwidth
  obtain ⟨x,hx⟩ := he
  refine ⟨sInf E,csInf_mem_closure ⟨x,hx⟩ hlo,sSup E,csSup_mem_closure ⟨x,hx⟩ hhi,
    le_csInf ⟨x,hx⟩ (fun _ ht => (hsub ht).1.le),
    csSup_le ⟨x,hx⟩ (fun _ ht => (hsub ht).2.le),?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr ((hc hx).1.trans (hc hx).2))).mp hwidth
private theorem p114_coeff_closure_aux (F : ℝ × ℝ → ℝ) (hf : Continuous F)
    (θ : ℝ) (E : Set ℝ) (K : ℝ) (he : ∀ t ∈ E, |F (θ,t)| ≤ K)
    (h : ℝ) (hh : h ∈ closure E) : |F (θ,h)| ≤ K := by
  have hp : Continuous (fun t : ℝ => (θ, t)) := continuous_const.prodMk continuous_id
  have hc : Continuous (fun t : ℝ => |F (θ,t)|) := (hf.comp hp).abs
  have hs : IsClosed {t : ℝ | |F (θ,t)| ≤ K} := isClosed_le hc continuous_const
  have sub : E ⊆ {t : ℝ | |F (θ,t)| ≤ K} := fun t ht => he t ht
  exact (closure_minimal sub hs) hh
theorem realSlice_coeff_bound_closure (Q : ℂ[X]) (θ : ℝ) (E : Set ℝ)
    (k : ℕ) (K : ℕ → ℝ)
    (hK : ∀ h∈E, ∀ j<k, |(realSlice Q (Complex.exp ((θ:ℂ)*I)) h).coeff j|≤K j) :
    ∀ h∈closure E, ∀ j<k, |(realSlice Q (Complex.exp ((θ:ℂ)*I)) h).coeff j|≤K j := by
  intro h hh j hj
  exact p114_coeff_closure_aux
    (fun t : ℝ × ℝ => (realSlice Q (Complex.exp ((t.1 : ℂ) * I)) t.2).coeff j)
    (continuous_realSlice_coeff Q j) θ E (K j) (fun t ht => hK t ht j hj) h hh
end EHP
end
end
section
noncomputable section
open Polynomial Complex Finset Set MeasureTheory
namespace EHP
theorem finite_low_coefficients_from_many_slices (F : ℂ[X]) (k M : ℕ)
    (hk : 0<k) (hkn : k≤F.natDegree) (θ s H d B : ℝ) (hs : 0≤s) (hd : 0<d) (hB₀ : 0≤B)
    (hB : ∀ z : ℂ, ‖z‖≤Real.sqrt (s^2+H^2) → ‖(monicIteratedDerivative F k).eval z‖≤B)
    (T K U : ℕ → ℝ)
    (hT : ∀ i, i≤F.natDegree-k → ‖(polynomialHighPart F k).coeff (F.natDegree-i)‖≤T i)
    (E : Set ℝ) (hsub : E⊆Ioo 0 H) (hvol : ENNReal.ofReal d≤volume E)
    (hcounts : ∀ h∈E, ∀ j<k, M+j≤realRootCountIn
      (derivative^[j] (realSlice F (exp ((θ:ℂ)*I)) h)) (Icc (-s) s))
    (hK : ∀ j<k, ∃ l bs, j+(l+List.sum bs)=k ∧ admissibleInterpolationBlocks M j (l::bs) ∧
      (s^l*(2*s)^bs.sum/((l.factorial:ℝ)*((bs.map Nat.factorial).prod:ℝ))*
        ((F.natDegree.descFactorial k:ℝ)*B))/(j.factorial:ℝ)+
        ∑ i∈range (F.natDegree-k+1), T i*((F.natDegree-i).choose j:ℝ)*H^(F.natDegree-i-j) ≤ K j)
    (hrec : ∀ j, j+1<k → K (j+1)+2*K j/(d*(j+1:ℕ))+
      2*higherCoefficientTail k (j+1) H U≤U (j+1)) :
    ∀ j, 0<j → j<k → ‖(F-polynomialHighPart F k).coeff j‖≤U j := by
  let Q := F-polynomialHighPart F k
  let u := exp ((θ:ℂ)*I)
  have hu : ‖u‖=1 := by simp [u]
  have hdeg : Q.natDegree<k := by
    by_cases hQ : Q=0
    · simpa only [hQ,natDegree_zero] using hk
    · exact (Polynomial.natDegree_lt_iff_degree_lt hQ).mpr (polynomialHighPart_remainder_degree F k hkn)
  have hKE (h : ℝ) (hh : h∈E) (j : ℕ) (hj : j<k) : |(realSlice Q u h).coeff j|≤K j := by
    obtain ⟨l,bs,hsum,ha,hbound⟩ := hK j hj
    have hhH : |h|≤H := by rw [abs_of_pos (hsub hh).1]; exact (hsub hh).2.le
    exact (finite_low_slice_coeff F k hkn u hu s h H B hs hhH hB₀ hB T hT M
      (hcounts h hh) j l bs hsum ha).trans hbound
  have hclosed := realSlice_coeff_bound_closure Q θ E k K hKE
  obtain ⟨h₀,he₀,h₁,he₁,h₀₀,h₁H,hsep⟩ := separated_heights_in_closure E H d hd hsub hvol
  exact two_height_coefficient_recovery Q u hu k hdeg h₀ h₁ H d h₀₀ h₁H hd hsep K U
    (hclosed h₀ he₀) (hclosed h₁ he₁) hrec
theorem finite_low_derivative_from_many_slices (F : ℂ[X]) (k M : ℕ)
    (hk : 0<k) (hkn : k≤F.natDegree) (θ s H d B : ℝ) (hs : 0≤s) (hd : 0<d) (hB₀ : 0≤B)
    (hB : ∀ z : ℂ, ‖z‖≤Real.sqrt (s^2+H^2) → ‖(monicIteratedDerivative F k).eval z‖≤B)
    (T K U : ℕ → ℝ)
    (hT : ∀ i, i≤F.natDegree-k → ‖(polynomialHighPart F k).coeff (F.natDegree-i)‖≤T i)
    (E : Set ℝ) (hsub : E⊆Ioo 0 H) (hvol : ENNReal.ofReal d≤volume E)
    (hcounts : ∀ h∈E, ∀ j<k, M+j≤realRootCountIn
      (derivative^[j] (realSlice F (exp ((θ:ℂ)*I)) h)) (Icc (-s) s))
    (hK : ∀ j<k, ∃ l bs, j+(l+List.sum bs)=k ∧ admissibleInterpolationBlocks M j (l::bs) ∧
      (s^l*(2*s)^bs.sum/((l.factorial:ℝ)*((bs.map Nat.factorial).prod:ℝ))*
        ((F.natDegree.descFactorial k:ℝ)*B))/(j.factorial:ℝ)+
        ∑ i∈range (F.natDegree-k+1), T i*((F.natDegree-i).choose j:ℝ)*H^(F.natDegree-i-j) ≤ K j)
    (hrec : ∀ j, j+1<k → K (j+1)+2*K j/(d*(j+1:ℕ))+
      2*higherCoefficientTail k (j+1) H U≤U (j+1))
    (r : ℝ) (z : ℂ) (hz : ‖z‖≤r) :
    ‖(F-polynomialHighPart F k).derivative.eval z‖ ≤
      ∑ j∈range (k-1), (j+1:ℕ)*U (j+1)*r^j := by
  let Q := F-polynomialHighPart F k
  have hdeg : Q.natDegree<k := by
    by_cases hQ : Q=0
    · simpa only [hQ,natDegree_zero] using hk
    · exact (Polynomial.natDegree_lt_iff_degree_lt hQ).mpr (polynomialHighPart_remainder_degree F k hkn)
  exact disk_derivative_of_coefficient_bounds Q k hk hdeg U
    (finite_low_coefficients_from_many_slices F k M hk hkn θ s H d B hs hd hB₀ hB T K U hT
      E hsub hvol hcounts hK hrec) r z hz
end EHP
end
end
