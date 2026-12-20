import Conjectures.Erdos.P114.M4469
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Conjectures.Erdos.P114.M4400
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Conjectures.Erdos.P114.M4401
import Conjectures.Erdos.P114.M4315
section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace EHP
theorem blaschke_denominator_ne_zero (b s:ℝ) (hs:0≤s) (hb:s<b)
    (a z:ℂ) (ha:‖a‖≤s) (hz:‖z‖≤s) :
    (b:ℂ)^2-conj a*z≠0 := by
  have hb0:0<b:=lt_of_le_of_lt hs hb
  apply sub_ne_zero.mpr
  intro he
  have hn:=congrArg norm he
  simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb0,
    norm_mul,norm_conj] at hn
  have hh:‖a‖*‖z‖≤s*s:=mul_le_mul ha hz (norm_nonneg _) hs
  nlinarith only [hh,hn,hs,hb]
theorem blaschke_factor_moduli_bound (b:ℝ) (hb:0<b) (a z:ℂ)
    (ha:‖a‖<b) (hz:‖z‖<b) :
    b*‖z-a‖/(‖(b:ℂ)^2-conj a*z‖)≤
      b*(‖z‖+‖a‖)/(b^2+‖z‖*‖a‖) := by
  let u:=‖z‖
  let v:=‖a‖
  let t:ℝ:=(conj a*z).re
  have hu:0≤u:=norm_nonneg _
  have hv:0≤v:=norm_nonneg _
  have hnorm:‖conj a*z‖=u*v:=by simp only [norm_mul,norm_conj,u,v]; ring
  have ht:0≤u*v+t:=by
    have hh: -‖conj a*z‖≤(conj a*z).re := (abs_le.mp (Complex.abs_re_le_norm _)).1
    rw [hnorm] at hh
    linarith only [hh]
  have hza:‖z-a‖^2=u^2+v^2-2*t:=by
    rw [← normSq_eq_norm_sq,Complex.normSq_sub]
    simp only [normSq_eq_norm_sq,u,v,t,mul_comm z (conj a)]
  have hden:‖(b:ℂ)^2-conj a*z‖^2=b^4+u^2*v^2-2*b^2*t:=by
    rw [← ofReal_pow,← normSq_eq_norm_sq,Complex.normSq_sub]
    simp only [normSq_eq_norm_sq,
      norm_mul,norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg b),
      mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,conj_re,u,v,t]
    ring
  have hbp:0<b^2+u*v:=by positivity
  have hdn:0<‖(b:ℂ)^2-conj a*z‖:=by
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro he
    have hh:=congrArg norm he
    simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,hnorm] at hh
    have hmul:u*v<b*b:=
      (mul_le_mul_of_nonneg_right hz.le hv).trans_lt (mul_lt_mul_of_pos_left ha hb)
    nlinarith only [hh,hmul]
  have hbu:0≤b^2-u^2:=by dsimp [u]; nlinarith only [hz,norm_nonneg z]
  have hbv:0≤b^2-v^2:=by dsimp [v]; nlinarith only [ha,norm_nonneg a]
  have hfactor:0≤2*(u*v+t)*(b^2-u^2)*(b^2-v^2):=by
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) ht) hbu
    · exact hbv
  have hsq:(b*‖z-a‖*(b^2+u*v))^2≤(b*(u+v)*‖(b:ℂ)^2-conj a*z‖)^2:=by
    have he:(u+v)^2*(b^4+u^2*v^2-2*b^2*t)-
        (u^2+v^2-2*t)*(b^2+u*v)^2=2*(u*v+t)*(b^2-u^2)*(b^2-v^2):=by ring
    have hn:0≤b^2*(2*(u*v+t)*(b^2-u^2)*(b^2-v^2)):=mul_nonneg (sq_nonneg b) hfactor
    simp only [mul_pow]
    rw [hza,hden]
    have he2:=congrArg (fun x:ℝ => b^2*x) he
    nlinarith only [he2,hn]
  have hlin: b*‖z-a‖*(b^2+u*v)≤b*(u+v)*‖(b:ℂ)^2-conj a*z‖:=
    (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  exact (div_le_div_iff₀ hdn hbp).mpr hlin
theorem blaschke_factor_small_disk_bound (b s:ℝ) (hs:0≤s) (hb:s<b)
    (a z:ℂ) (ha:‖a‖≤s) (hz:‖z‖≤s) :
    b*‖z-a‖/‖(b:ℂ)^2-conj a*z‖≤2*s*b/(s^2+b^2) := by
  have hb0:0<b:=lt_of_le_of_lt hs hb
  apply (blaschke_factor_moduli_bound b hb0 a z (ha.trans_lt hb) (hz.trans_lt hb)).trans
  have hd:0<b^2+‖z‖*‖a‖:=by positivity
  have he:0<s^2+b^2:=by positivity
  apply (div_le_div_iff₀ hd he).mpr
  have hsa:s*‖a‖≤s^2:=by nlinarith only [mul_le_mul_of_nonneg_left ha hs]
  have hsz:s*‖z‖≤s^2:=by nlinarith only [mul_le_mul_of_nonneg_left hz hs]
  have h1:0≤(s-‖z‖)*(b^2-s*‖a‖):=mul_nonneg (sub_nonneg.mpr hz) (by nlinarith only [hsa,hs,hb])
  have h2:0≤(s-‖a‖)*(b^2-s*‖z‖):=mul_nonneg (sub_nonneg.mpr ha) (by nlinarith only [hsz,hs,hb])
  nlinarith only [mul_nonneg hb0.le h1,mul_nonneg hb0.le h2]
end EHP
end
end
section
noncomputable section
open Polynomial Finset Complex Metric Set
open scoped ComplexConjugate
namespace EHP
theorem polynomial_divisible_by_distinct_roots (p:ℂ[X]) (A:Finset ℂ)
    (hA:∀ a∈A,p.eval a=0) : (∏ a∈A,(X-C a))∣p := by
  classical
  by_cases hp:p=0
  · rw [hp]; exact dvd_zero _
  rw [Finset.prod_eq_multiset_prod]
  apply (Multiset.prod_X_sub_C_dvd_iff_le_roots hp A.val).mpr
  apply (Multiset.le_iff_subset A.nodup).mpr
  intro a ha
  exact (mem_roots hp).mpr (hA a ha)
theorem blaschke_modified_factor_norm (b:ℝ) (hb:0<b) (a z:ℂ)
    (ha:‖a‖<b) (hz:‖z‖=b) :
    ‖(b:ℂ)⁻¹*((b:ℂ)^2-conj a*z)‖=‖z-a‖ := by
  have hza:z-a≠0:=by
    intro he
    have hza:=sub_eq_zero.mp he
    rw [hza] at hz
    linarith only [ha,hz]
  have hh:=Complex.norm_canonicalFactor_eval_circle_eq_one
    (by simpa only [mem_ball,dist_zero_right] using ha)
    (by simpa only [mem_sphere,dist_zero_right] using hz)
  rw [Complex.canonicalFactor_apply,norm_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hb] at hh
  have hpos:0<b*‖z-a‖:=mul_pos hb (norm_pos_iff.mpr hza)
  have he:‖(b:ℂ)^2-conj a*z‖=b*‖z-a‖:=(div_eq_one_iff_eq hpos.ne').mp hh
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,he,
    ← mul_assoc,inv_mul_cancel₀ hb.ne',one_mul]
theorem polynomial_many_zeros_bound (p:ℂ[X]) (A:Finset ℂ)
    (hA:∀ a∈A,p.eval a=0) (s b:ℝ) (hs:0≤s) (hb:s<b)
    (hsmall:∀ a∈A,‖a‖≤s) (M:ℝ) (hM:0≤M)
    (hbound:∀ z:ℂ,‖z‖=b→‖p.eval z‖≤M)
    (z:ℂ) (hz:‖z‖≤s) :
    ‖p.eval z‖≤(2*s*b/(s^2+b^2))^A.card*M := by
  classical
  have hb0:0<b:=lt_of_le_of_lt hs hb
  have hbC:(b:ℂ)≠0:=by exact_mod_cast hb0.ne'
  obtain ⟨Q,hQ⟩:=polynomial_divisible_by_distinct_roots p A hA
  let H:ℂ[X]:=Q*∏ a∈A,C ((b:ℂ)⁻¹)*(C ((b:ℂ)^2)-C (conj a)*X)
  have hHnorm (w:ℂ) (hw:‖w‖=b) : ‖H.eval w‖=‖p.eval w‖ := by
    rw [hQ]
    simp only [H,eval_mul,eval_prod,eval_sub,eval_C,eval_X,norm_mul,norm_prod]
    rw [mul_comm ‖Q.eval w‖]
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    have he:=blaschke_modified_factor_norm b hb0 a w ((hsmall a ha).trans_lt hb) hw
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb0,norm_inv] using he
  have hH:‖H.eval z‖≤M:=polynomial_bound_inside_sphere H b hb0 M
    (fun w hw => (hHnorm w hw).trans_le (hbound w hw)) z (hz.trans hb.le)
  have he:p.eval z=H.eval z*∏ a∈A,((b:ℂ)*(z-a)/((b:ℂ)^2-conj a*z)) := by
    have hf (a:ℂ) (ha:a∈A) :
        ((b:ℂ)⁻¹*((b:ℂ)^2-conj a*z))*
          ((b:ℂ)*(z-a)/((b:ℂ)^2-conj a*z))=z-a := by
      have hd:=blaschke_denominator_ne_zero b s hs hb a z (hsmall a ha) hz
      field_simp
    rw [hQ]
    simp only [H,eval_mul,eval_prod,eval_sub,eval_C,eval_X]
    rw [mul_comm (∏ a∈A,(z-a)) (Q.eval z),mul_assoc,← prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro a ha
    exact (hf a ha).symm
  have hp: (∏ a∈A,‖(b:ℂ)*(z-a)/((b:ℂ)^2-conj a*z)‖)≤
      (2*s*b/(s^2+b^2))^A.card := by
    calc
      _≤∏ _a∈A,(2*s*b/(s^2+b^2)):=by
        apply Finset.prod_le_prod₀ (fun a _ => norm_nonneg _)
        intro a ha
        rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb0]
        exact blaschke_factor_small_disk_bound b s hs hb a z (hsmall a ha) hz
      _=_:=by rw [prod_const]
  rw [he,norm_mul,norm_prod]
  calc
    _≤M*(2*s*b/(s^2+b^2))^A.card:=mul_le_mul hH hp (Finset.prod_nonneg (fun a _ => norm_nonneg _)) hM
    _=_:=mul_comm _ _
end EHP
end
end
section
noncomputable section
open Polynomial Finset Complex Metric Set
namespace EHP
theorem polynomial_slice_absorption (Q T:ℂ[X]) (k:ℕ) (hk:Q.natDegree≤k)
    (A:Finset ℂ) (hA:∀ a∈A,(Q+T).eval a=0)
    (s b:ℝ) (hs:0<s) (hb:s<b) (hsmall:∀ a∈A,‖a‖≤s)
    (M:ℝ) (hM:0≤M) (hT:∀ z:ℂ,‖z‖≤b→‖T.eval z‖≤M)
    (habs:(2*s*b/(s^2+b^2))^A.card*(b/s)^k<1)
    (z:ℂ) (hz:‖z‖≤s) :
    ‖Q.eval z‖≤
      ((1+(2*s*b/(s^2+b^2))^A.card)/
        (1-(2*s*b/(s^2+b^2))^A.card*(b/s)^k))*M := by
  let q:ℝ:=2*s*b/(s^2+b^2)
  have hb0:0<b:=hs.trans hb
  have hq:0≤q:=by dsimp [q]; positivity
  obtain ⟨w,hw,hwmax⟩:=(isCompact_closedBall (0:ℂ) s).exists_isMaxOn
    (nonempty_closedBall.mpr hs.le) Q.continuous.norm.continuousOn
  have hws:‖w‖≤s:=by simpa only [mem_closedBall,dist_zero_right] using hw
  have hQ:∀ v:ℂ,‖v‖≤s→‖Q.eval v‖≤‖Q.eval w‖:=by
    intro v hv
    exact hwmax (by simpa only [mem_closedBall,dist_zero_right] using hv)
  have houter:∀ v:ℂ,‖v‖=b→‖(Q+T).eval v‖≤‖Q.eval w‖*(b/s)^k+M:=by
    intro v hv
    rw [eval_add]
    exact (norm_add_le _ _).trans (add_le_add
      (polynomial_disk_growth Q k hk s hs _ (norm_nonneg _) hQ b hb.le v hv.le)
      (hT v hv.le))
  have hsum:=polynomial_many_zeros_bound (Q+T) A hA s b hs.le hb hsmall
    (‖Q.eval w‖*(b/s)^k+M) (by positivity) houter w hws
  have htri:‖Q.eval w‖≤‖(Q+T).eval w‖+‖T.eval w‖:=by
    simpa only [eval_add,add_sub_cancel_right] using
      norm_sub_le (Q.eval w+T.eval w) (T.eval w)
  have htw:=hT w (hws.trans hb.le)
  have hD:0<1-q^A.card*(b/s)^k:=by dsimp [q]; linarith only [habs]
  have hmax:‖Q.eval w‖≤((1+q^A.card)/(1-q^A.card*(b/s)^k))*M:=by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hD).mpr
    change ‖(Q+T).eval w‖≤q^A.card*(‖Q.eval w‖*(b/s)^k+M) at hsum
    nlinarith only [htri,htw,hsum]
  exact (hQ z hz).trans hmax
end EHP
end
end
section
noncomputable section
namespace EHP
set_option maxRecDepth 12000 in
theorem large_slice_contraction (n k M : ℕ) (hn : 256≤n)
    (hk : 256*k≤33*n) (hM : 9*n≤25*M) :
    (20/29:ℝ)^M*(5/2:ℝ)^k < 1/20 := by
  have hM' : 92*n≤M*256 := by omega
  have hq := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤20/29)
    (by norm_num : (20/29:ℝ)≤1) hM'
  have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤5/2)
    (show k*256≤33*n by omega)
  have hcert : (20/29:ℝ)^92*(5/2:ℝ)^33 < 1/20 := by norm_num
  apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 256≠0)).mp
  calc
    _ = (20/29:ℝ)^(M*256)*(5/2:ℝ)^(k*256) := by rw [mul_pow,←pow_mul,←pow_mul]
    _ ≤ (20/29:ℝ)^(92*n)*(5/2:ℝ)^(33*n) :=
      mul_le_mul hq ht (by positivity) (by positivity)
    _ = ((20/29:ℝ)^92*(5/2:ℝ)^33)^n := by rw [mul_pow,←pow_mul,←pow_mul]
    _ < (1/20:ℝ)^n := (pow_lt_pow_iff_left₀ (by positivity) (by norm_num)
      (by omega : n≠0)).mpr hcert
    _ ≤ (1/20:ℝ)^256 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
theorem large_slice_growth_contraction (n k : ℕ) (hk : 256*k≤33*n) :
    (23/48:ℝ)^n*(243/20:ℝ)^k ≤ ((19/20:ℝ)*(3/4:ℝ))^n := by
  let q : ℝ := 115/171
  let t : ℝ := 243/20
  have hq0 : 0≤q := by norm_num [q]
  have ht0 : 0≤t := by norm_num [t]
  have hc : q^256*t^33≤1 := by norm_num [q,t]
  have ht := pow_le_pow_right₀ (by norm_num [t] : 1≤t) (show k*256≤33*n by omega)
  have hprod : q^n*t^k≤1 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 256≠0)).mp
    rw [one_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm n 256]
    calc
      _≤q^(256*n)*t^(33*n) := mul_le_mul_of_nonneg_left ht (by positivity)
      _=(q^256*t^33)^n := by rw [mul_pow,←pow_mul,←pow_mul]
      _≤1 := pow_le_one₀ (by positivity) hc
  have he : (23/48:ℝ)=((19/20:ℝ)*(3/4))*q := by norm_num [q]
  rw [he,mul_pow,mul_assoc]
  exact mul_le_of_le_one_right (by positivity) hprod
theorem large_low_part_scalar_bound (n k : ℕ) (hn : 256≤n) (hk : 256*k≤33*n) :
    (36864000:ℝ)*k*(23/48:ℝ)^n*(243/20:ℝ)^k <
      (n:ℝ)*(19/20:ℝ)^(n-1)*Real.exp (-(46/5:ℝ))/4 := by
  have hg := large_slice_growth_contraction n k hk
  have hk' : (k:ℝ)≤n := by exact_mod_cast (by omega : k≤n)
  have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hE : Real.exp (46/5:ℝ)<(3:ℝ)^10 := by
    calc
      _ < Real.exp (10:ℝ) := Real.exp_lt_exp.mpr (by norm_num)
      _ = (Real.exp 1)^10 := by simp
      _ < _ := (pow_lt_pow_iff_left₀ (Real.exp_pos 1).le (by norm_num) (by decide : 10≠0)).mpr
        (Real.exp_one_lt_d9.trans (by norm_num))
  have hcoeff : (36864000:ℝ)*(3/4:ℝ)^n < Real.exp (-(46/5:ℝ))/4 := by
    calc
      _ ≤ (36864000:ℝ)*(3/4:ℝ)^256 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (by norm_num)
      _ < (1/(3:ℝ)^10)/4 := by norm_num
      _ ≤ _ := by
        rw [Real.exp_neg,← one_div]
        gcongr
  have hr := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤19/20)
    (by norm_num : (19/20:ℝ)≤1) (Nat.sub_le n 1)
  calc
    _ = (36864000*(k:ℝ))*((23/48:ℝ)^n*(243/20:ℝ)^k) := by ring
    _ ≤ (36864000*(n:ℝ))*(((19/20:ℝ)*(3/4:ℝ))^n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hk' (by norm_num)) hg (by positivity) (by positivity)
    _ = ((n:ℝ)*(19/20:ℝ)^n)*(36864000*(3/4:ℝ)^n) := by rw [mul_pow]; ring
    _ < ((n:ℝ)*(19/20:ℝ)^n)*(Real.exp (-(46/5:ℝ))/4) :=
      mul_lt_mul_of_pos_left hcoeff (by positivity)
    _ ≤ ((n:ℝ)*(19/20:ℝ)^(n-1))*(Real.exp (-(46/5:ℝ))/4) := by gcongr
    _ = _ := by ring
theorem large_critical_value_radius (n : ℕ) (hn : 256≤n) :
    (500+(n:ℝ)/4)*(19/20:ℝ)^n < 1/4 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hnR : (256:ℝ)≤n := by exact_mod_cast hn
    have hdec : (500+((n:ℝ)+1)/4)*(19/20:ℝ)≤500+(n:ℝ)/4 := by linarith
    calc
      _ = ((500+((n:ℝ)+1)/4)*(19/20:ℝ))*(19/20:ℝ)^n := by
        rw [Nat.cast_succ,pow_succ]; ring
      _ ≤ (500+(n:ℝ)/4)*(19/20:ℝ)^n := mul_le_mul_of_nonneg_right hdec (by positivity)
      _ < _ := ih
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set
namespace EHP
theorem large_slice_absorption (F Q T : ℂ[X]) (hsum : F=Q+T)
    (n k : ℕ) (hn : 256≤n) (hk : 256*k≤33*n) (hQ : Q.natDegree≤k)
    (u : ℂ) (hu : ‖u‖=1) (h : ℝ) (hh : |h|≤1/16)
    (hcount : 9*n≤25*realRootCountIn (realSlice F u h) (Icc (-(1/6:ℝ)) (1/6)))
    (hT : ∀ z : ℂ, ‖z‖≤23/48 → ‖T.eval z‖≤500*(23/48:ℝ)^n) :
    ∀ z : ℂ, ‖z‖≤1/6 → ‖(complexSlice Q u h).eval z‖≤1000*(23/48:ℝ)^n := by
  classical
  let A := (realSlice F u h).roots.toFinset.filter (fun x => x ∈ Icc (-(1/6:ℝ)) (1/6))
  let emb : ℝ ↪ ℂ := ⟨(fun x => (x:ℂ)),Complex.ofReal_injective⟩
  have hzero : ∀ a ∈ A.map emb, (complexSlice Q u h + complexSlice T u h).eval a=0 := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨hxr,_⟩ := Finset.mem_filter.mp hx
    change (complexSlice Q u h + complexSlice T u h).eval (x:ℂ)=0
    rw [← complexSlice_add,← hsum,complexSlice_eval_real]
    exact_mod_cast isRoot_of_mem_roots (Multiset.mem_toFinset.mp hxr)
  have hsmall : ∀ a ∈ A.map emb, ‖a‖≤(1/6:ℝ) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    have hseg := (Finset.mem_filter.mp hx).2
    change ‖(x:ℂ)‖≤1/6
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    exact ⟨hseg.1,hseg.2⟩
  have hcard : A.card=realRootCountIn (realSlice F u h) (Icc (-(1/6:ℝ)) (1/6)) := by
    unfold A realRootCountIn
    congr 1
    ext x; simp only [Finset.mem_filter]
  have hc := large_slice_contraction n k (A.map emb).card hn hk (by
    rwa [Finset.card_map,hcard])
  have hq : 2*(1/6:ℝ)*(5/12)/((1/6:ℝ)^2+(5/12:ℝ)^2)=20/29 := by norm_num
  have hb : (5/12:ℝ)/(1/6)=5/2 := by norm_num
  have hp : (20/29:ℝ)^(A.map emb).card ≤
      (20/29:ℝ)^(A.map emb).card*(5/2:ℝ)^k :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hratio : (1+(20/29:ℝ)^(A.map emb).card)/
      (1-(20/29:ℝ)^(A.map emb).card*(5/2:ℝ)^k)≤2 := by
    apply (div_le_iff₀ (by linarith only [hc])).mpr
    linarith only [hc,hp]
  have hout := complexSlice_disk_bound T u hu h (1/16) (5/12) hh (500*(23/48:ℝ)^n)
    (by norm_num at hT ⊢; exact hT)
  intro z hz
  have H := polynomial_slice_absorption (complexSlice Q u h) (complexSlice T u h) k
    ((complexSlice_natDegree_le Q u h).trans hQ) (A.map emb) hzero (1/6) (5/12)
    (by norm_num) (by norm_num) hsmall (500*(23/48:ℝ)^n) (by positivity) hout
    (by rw [hq,hb]; linarith only [hc]) z hz
  rw [hq,hb] at H
  calc
    _ ≤ _ := H
    _ ≤ 2*(500*(23/48:ℝ)^n) := mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := by ring
end EHP
end
end
