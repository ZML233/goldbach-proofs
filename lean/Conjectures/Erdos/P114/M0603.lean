import Conjectures.Erdos.P114.M0510
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0588
import Conjectures.Erdos.P114.M0527
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
section
noncomputable section
open Complex Real
namespace EHP
theorem cyclic_three_sum {V : Type*} [AddCommMonoid V] (v : Fin 3 → V) (i : Fin 3) :
    v i+v (i+1)+v (i+2)=∑ j, v j := by
  fin_cases i <;> norm_num [Fin.sum_univ_three] <;> abel
theorem scaled_unit_chord (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (u v : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    (a+b)*(‖u-v‖/2)≤‖a • u-b • v‖ := by
  have he : ‖a • u-b • v‖^2=a*b*‖u-v‖^2+(a-b)^2 := by
    rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
      real_inner_smul_left,real_inner_smul_right,hu,hv]
    ring
  have hd := norm_sub_le u v
  rw [hu,hv] at hd
  have hs := (sq_le_sq₀ (norm_nonneg (u-v)) (by norm_num : (0:ℝ)≤2)).mpr (by linarith only [hd])
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  nlinarith only [he,mul_nonneg (sq_nonneg (a-b)) (sub_nonneg.mpr hs)]
private theorem unit_chord_balance (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (u v w : ℂ) (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1)
    (h : a • u+b • v+c • w=0) :
    b*c*‖v-w‖^2=(b+c)^2-a^2 := by
  have hsum : b • v+c • w= -(a • u) := by linear_combination h
  have hsq := congrArg (fun z : ℂ => ‖z‖^2) hsum
  rw [norm_add_sq_real,norm_neg,norm_smul,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
    abs_of_nonneg hc,real_inner_smul_left,real_inner_smul_right,hu,hv,hw] at hsq
  rw [norm_sub_sq_real,hv,hw]
  nlinarith only [hsq]
private theorem weighted_third_moment {m : ℕ} (d q : Fin m → ℝ)
    (hd : ∀ i, 0≤d i) (hq : ∀ i, 0≤q i)
    (h₂ : (∑ i, d i*(q i)^2)=1) (hsum : (∑ i, d i)≤4/3) :
    Real.sqrt 3/2≤∑ i, d i*(q i)^3 := by
  let u := Real.sqrt 3/2
  have hu : 0≤u := by dsimp only [u]; positivity
  have hu₂ : u^2=3/4 := by dsimp only [u]; rw [div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have h (i) : (3*u/2)*(d i*(q i)^2)-(u^3/2)*d i ≤ d i*(q i)^3 := by
    have hpoly := mul_nonneg (sq_nonneg (q i-u)) (show 0≤q i+u/2 by linarith only [hq i,hu])
    nlinarith only [mul_nonneg (hd i) hpoly]
  have htotal := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,h₂,mul_one] at htotal
  have hc : 3*u/2-(u^3/2)*(4/3)=u := by
    linear_combination -(2*u/3)*hu₂
  change u≤_
  linarith only [htotal,hc,mul_le_mul_of_nonneg_left hsum (show 0≤u^3/2 by positivity)]
theorem three_direction_first_moment (r : Fin 3 → ℝ) (u : Fin 3 → ℂ)
    (hr : ∀ i, 0<r i) (hu : ∀ i, ‖u i‖=1) (hc : ∑ i, r i • u i=0) :
    let S := ∑ i, r i
    (∀ i, 0≤S-2*r i) ∧
      Real.sqrt 3/2*S≤∑ i, (S-2*r i)*(‖u (i+1)-u (i+2)‖/2) := by
  dsimp only
  let S := ∑ i, r i
  let d (i : Fin 3) := 4*r (i+1)*r (i+2)/S^2
  let q (i : Fin 3) := ‖u (i+1)-u (i+2)‖/2
  have hS : 0<S := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  have hd (i) : 0≤d i := by dsimp [d]; positivity [hr (i+1),hr (i+2)]
  have hq (i) : 0≤q i := by dsimp [q]; positivity
  have hid (i : Fin 3) : d i*(q i)^2=(S-2*r i)/S := by
    have h := unit_chord_balance (r i) (r (i+1)) (r (i+2))
      (hr i).le (hr _).le (hr _).le _ _ _ (hu i) (hu _) (hu _)
      ((cyclic_three_sum (fun j => r j • u j) i).trans hc)
    have hs : S=r i+r (i+1)+r (i+2) := (cyclic_three_sum r i).symm
    dsimp only [d,q]
    field_simp [hS.ne']
    rw [hs]
    nlinarith only [h]
  have hpos (i) : 0≤S-2*r i := by
    have h := mul_nonneg (hd i) (sq_nonneg (q i))
    rw [hid] at h
    have hh := mul_nonneg h hS.le
    rwa [div_mul_cancel₀ _ hS.ne'] at hh
  have h₂ : (∑ i, d i*(q i)^2)=1 := by
    simp_rw [hid]
    rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const]
    simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (3*S-2*S)/S=1
    field_simp
    ring
  have htotal : (∑ i, d i)≤4/3 := by
    dsimp only [d]
    rw [←Finset.sum_div,div_le_iff₀ (sq_pos_of_pos hS)]
    simp only [S,Fin.sum_univ_three]
    norm_num
    nlinarith only [sq_nonneg (r 0-r 1),sq_nonneg (r 0-r 2),sq_nonneg (r 1-r 2)]
  have h := weighted_third_moment d q hd hq h₂ htotal
  refine ⟨hpos,?_⟩
  change Real.sqrt 3/2*S≤∑ i, (S-2*r i)*q i
  calc
    _ ≤ (∑ i, d i*(q i)^3)*S := mul_le_mul_of_nonneg_right h hS.le
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      have hi := (eq_div_iff hS.ne').mp (hid i)
      calc
        d i*(q i)^3*S = (d i*(q i)^2*S)*q i := by ring
        _ = _ := by rw [hi]
end EHP
end
end
section
noncomputable section
open Complex Real Set
open scoped ENNReal
namespace EHP
private def rootDirection (z : ℂ) : ℂ := ‖z‖⁻¹ • z
private theorem norm_rootDirection {z : ℂ} (hz : z≠0) : ‖rootDirection z‖=1 := by
  simp [rootDirection,hz]
private theorem rootDirection_scale {z : ℂ} (hz : z≠0) : ‖z‖ • rootDirection z=z := by
  rw [rootDirection,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
private theorem equal_radial_mass_pair {v w : ℂ} (hv : v≠0) (hw : w≠0)
    (s : ℝ) (hs : 0≤s) :
    ENNReal.ofReal (equalPairConstant*s*‖rootDirection v-rootDirection w‖) ≤
      weightedRootEnergy (![v,w] : Fin 2 → ℂ) (![s/‖v‖,s/‖w‖] : Fin 2 → ℝ) := by
  rcases hs.eq_or_lt with he|hs₀
  · rw [←he]; simp
  have hv₀ := norm_pos_iff.mpr hv
  have hw₀ := norm_pos_iff.mpr hw
  have hsum := add_pos hv₀ hw₀
  have hscale : (s/‖v‖)*(s/‖w‖)/(s/‖v‖+s/‖w‖)=s/(‖v‖+‖w‖) := by
    field_simp [hs₀.ne',hv₀.ne',hw₀.ne',hsum.ne', (add_pos (div_pos hs₀ hv₀) (div_pos hs₀ hw₀)).ne']; ring
  have hp := sharp_two_atom_root_energy (s/‖v‖) (s/‖w‖) (div_pos hs₀ hv₀) (div_pos hs₀ hw₀) v w
  rw [hscale] at hp
  have hc := scaled_unit_chord ‖v‖ ‖w‖ hv₀.le hw₀.le _ _ (norm_rootDirection hv) (norm_rootDirection hw)
  rw [rootDirection_scale hv,rootDirection_scale hw] at hc
  apply le_trans _ hp
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (2*equalPairConstant*(s/(‖v‖+‖w‖)))*((‖v‖+‖w‖)*(‖rootDirection v-rootDirection w‖/2)) := by
      field_simp [hsum.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg (by norm_num) equalPairConstant_nonneg)
      (div_nonneg hs hsum.le))
theorem three_atom_centered_first_moment (ξ : Fin 3 → ℂ) (w : Fin 3 → ℝ)
    (hw : ∀ i, 0<w i) (hξ : ∀ i, ξ i≠0) (hc : ∑ i, w i • ξ i=0) :
    ENNReal.ofReal ((Real.sqrt 3/2)*equalPairConstant*(∑ i, w i*‖ξ i‖))≤
      weightedRootEnergy ξ w := by
  let r (i : Fin 3) := w i*‖ξ i‖
  let u (i : Fin 3) := rootDirection (ξ i)
  let S := ∑ i, r i
  let B (i : Fin 3) := (S-2*r i)/2
  have hr (i) : 0<r i := mul_pos (hw i) (norm_pos_iff.mpr (hξ i))
  have hu (i) : ‖u i‖=1 := norm_rootDirection (hξ i)
  have hc' : (∑ i, r i • u i)=0 := by
    have he (i) : r i • u i=w i • ξ i := by
      change (w i*‖ξ i‖) • rootDirection (ξ i)=_
      rw [mul_smul,rootDirection_scale (hξ i)]
    simp_rw [he]; exact hc
  obtain ⟨hn,hm⟩ := three_direction_first_moment r u hr hu hc'
  have hnB (i) : 0≤B i := div_nonneg (hn i) (by norm_num)
  let f (i : Fin 3) : Fin 2 → Fin 3 := ![i+1,i+2]
  let v (i : Fin 3) : Fin 2 → ℝ := ![B i/‖ξ (i+1)‖,B i/‖ξ (i+2)‖]
  let weight (i : Fin 3) := indexWeights (f i) (v i)
  have hv (i : Fin 3) (j : Fin 2) : 0≤v i j := by
    fin_cases j <;> simp only [v] <;>
      exact div_nonneg (hnB i) (norm_nonneg _)
  have hwg (i j) : 0≤weight i j := Finset.sum_nonneg (fun k _ => by
    split_ifs <;> first | exact hv i k | exact le_rfl)
  have hmass (j : Fin 3) : ∑ i, weight i j=w j := by
    have hnorm : ∀ i, ‖ξ i‖≠0 := fun i => norm_ne_zero_iff.mpr (hξ i)
    fin_cases j <;> norm_num [weight,indexWeights,v,f,Fin.sum_univ_two,Fin.sum_univ_three,B,S,r] <;>
      field_simp [hnorm] <;> ring
  have hpair (i : Fin 3) :
      ENNReal.ofReal (equalPairConstant*B i*‖u (i+1)-u (i+2)‖)≤weightedRootEnergy ξ (weight i) := by
    dsimp only [weight]
    rw [weightedRootEnergy_indexWeights]
    have he : ξ ∘ f i = (![ξ (i+1),ξ (i+2)] : Fin 2 → ℂ) := by funext j; fin_cases j <;> rfl
    rw [he]
    exact equal_radial_mass_pair (hξ _) (hξ _) _ (hnB i)
  have hactual : Real.sqrt 3/2*equalPairConstant*S ≤
      ∑ i, equalPairConstant*B i*‖u (i+1)-u (i+2)‖ := by
    calc
      _ = equalPairConstant*(Real.sqrt 3/2*S) := by ring
      _ ≤ equalPairConstant*(∑ i, (S-2*r i)*(‖u (i+1)-u (i+2)‖/2)) :=
        mul_le_mul_of_nonneg_left hm equalPairConstant_nonneg
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [B]
        ring
  change ENNReal.ofReal (Real.sqrt 3/2*equalPairConstant*S)≤_
  apply (ENNReal.ofReal_le_ofReal hactual).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg
    (mul_nonneg equalPairConstant_nonneg (hnB i)) (norm_nonneg _))]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hpair i)).trans
  have h := weightedRootEnergy_finset_sum ξ Finset.univ weight (fun j _ i => hwg j i)
  simpa only [hmass] using h
end EHP
end
end
section
noncomputable section
open Finset Set
namespace EHP
private theorem exists_small_centered_weights {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (hw : ∀ i, 0≤w i) (hw₀ : ∃ i, 0<w i)
    (hc : ∑ i, w i • ξ i=0) :
    ∃ (k : ℕ) (f : Fin k → Fin m) (v : Fin k → ℝ), 0<k ∧ k≤3 ∧
      (∀ i, 0<w (f i)) ∧ (∀ i, 0<v i) ∧ ∑ i, v i=1 ∧ ∑ i, v i • ξ (f i)=0 := by
  classical
  let s := Finset.univ.filter (fun i => 0<w i)
  have hmem (i : Fin m) : i∈s ↔ 0<w i := by simp [s]
  obtain ⟨j,hj⟩ := hw₀
  have hmass : 0<∑ i∈s, w i := hj.trans_le (Finset.single_le_sum
    (fun i (_ : i∈s) => hw i) ((hmem j).mpr hj))
  have hcenter : ∑ i∈s, w i • ξ i=0 := by
    rw [←hc]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have h := not_lt.mp (mt (hmem i).mpr hi)
    simp [le_antisymm h (hw i)]
  let pts := ξ '' (s : Set (Fin m))
  have hh := Finset.centerMass_mem_convexHull (s:=pts) s (fun i _ => hw i) hmass
    (fun i hi => ⟨i,hi,rfl⟩)
  rw [Finset.centerMass,hcenter,smul_zero] at hh
  obtain ⟨ι,inst,z,a,hz,ha,ha₀,ha₁,hbal⟩ := eq_pos_convex_span_of_mem_convexHull hh
  let : Fintype ι := inst
  have hdim := (Submodule.finrank_le (vectorSpan ℝ (Set.range z))).trans_eq Complex.finrank_real_complex
  have hcard := ha.card_le_finrank_succ.trans (Nat.succ_le_succ hdim)
  have hpos : 0<Fintype.card ι := by
    by_contra! h
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp at ha₁
  have hrep (i : ι) : ∃ j, j∈s ∧ ξ j=z i := hz (Set.mem_range_self i)
  choose g hg hgz using hrep
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => g (e i),fun i => a (e i),hpos,hcard,
    fun i => (hmem _).mp (hg _),fun i => ha₀ _,(e.sum_comp a).trans ha₁,?_⟩
  simp_rw [hgz]
  exact (e.sum_comp (fun i => a i • z i)).trans hbal
theorem exists_centered_three_labels {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (hw : ∀ i, 0≤w i) (hw₀ : ∃ i, 0<w i)
    (hc : ∑ i, w i • ξ i=0) :
    ∃ (f : Fin 3 → Fin m) (v : Fin 3 → ℝ), (∀ i, 0<w (f i)) ∧
      (∀ i, 0<v i) ∧ ∑ i, v i=1 ∧ ∑ i, v i • ξ (f i)=0 := by
  obtain ⟨k,f,v,hk,k₃,hf,hv,hm,hb⟩ := exists_small_centered_weights ξ w hw hw₀ hc
  have hk' : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hk' with rfl|rfl|rfl
  · refine ⟨fun _ => f 0, fun _ => v 0/3,fun _ => hf 0,
      fun _ => div_pos (hv 0) (by norm_num),?_,?_⟩
    · rw [Fin.sum_univ_three]
      linarith [show v 0=1 by simpa [Fin.sum_univ_one] using hm]
    · simp only [Fin.sum_univ_three,←add_smul]
      convert (show v 0 • ξ (f 0)=0 by simpa [Fin.sum_univ_one] using hb) using 2; ring
  · let g : Fin 3 → Fin m := ![f 0,f 1,f 1]
    let a : Fin 3 → ℝ := ![v 0,v 1/2,v 1/2]
    refine ⟨g,a,?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> apply hf
    · intro i; fin_cases i
      · exact hv 0
      · exact half_pos (hv 1)
      · exact half_pos (hv 1)
    · rw [Fin.sum_univ_three]
      change v 0+v 1/2+v 1/2=1
      linarith [show v 0+v 1=1 by simpa [Fin.sum_univ_two] using hm]
    · rw [Fin.sum_univ_three]
      change v 0 • ξ (f 0)+(v 1/2) • ξ (f 1)+(v 1/2) • ξ (f 1)=0
      rw [add_assoc,←add_smul,add_halves]
      simpa [Fin.sum_univ_two] using hb
  · exact ⟨f,v,hf,hv,hm,hb⟩
end EHP
end
end
section
noncomputable section
open Finset
namespace EHP
private theorem exists_weight_scale {m : ℕ} (w v : Fin m → ℝ)
    (hw : ∀ i, 0≤w i) (hv : ∀ i, 0≤v i) (hp : ∃ i, 0<v i)
    (hs : ∀ i, 0<v i → 0<w i) :
    ∃ t : ℝ, 0<t ∧ (∀ i, t*v i≤w i) ∧
      (univ.filter (fun i => 0<w i-t*v i)).card < (univ.filter (fun i => 0<w i)).card := by
  classical
  let s := univ.filter (fun i => 0<v i)
  have hmem (i : Fin m) : i∈s ↔ 0<v i := by simp [s]
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image (fun i => w i/v i) ⟨i,(hmem i).mpr hi⟩
  let t := w j/v j
  have hvj := (hmem j).mp hj
  have ht : 0<t := div_pos (hs j hvj) hvj
  have he : t*v j=w j := div_mul_cancel₀ _ hvj.ne'
  refine ⟨t,ht,?_,?_⟩
  · intro k
    by_cases hk : 0<v k
    · exact (le_div_iff₀ hk).mp (hmin k ((hmem _).mpr hk))
    · simp [le_antisymm (not_lt.mp hk) (hv k),hw k]
  · apply Finset.card_lt_card
    have hsub : univ.filter (fun i => 0<w i-t*v i) ⊆ univ.filter (fun i => 0<w i) := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨mem_univ _,by linarith [mul_nonneg ht.le (hv i)]⟩
    exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨j,by simp [hs j hvj],by simp [he]⟩
theorem exists_centered_weight_reduction {m : ℕ} (ξ : Fin m → ℂ)
    (w : Fin m → ℝ) (hw : ∀ i, 0≤w i) (hp : ∃ i, 0<w i)
    (hc : ∑ i, w i • ξ i=0) :
    ∃ (f : Fin 3 → Fin m) (a : Fin 3 → ℝ) (b : Fin m → ℝ),
      (∀ j, 0<w (f j)) ∧ (∀ j, 0<a j) ∧ (∑ j, a j • ξ (f j))=0 ∧
      (∀ i, 0≤b i) ∧ (∑ i, b i • ξ i)=0 ∧
      (∀ i, indexWeights f a i+b i=w i) ∧
      (univ.filter (fun i => 0<b i)).card < (univ.filter (fun i => 0<w i)).card := by
  classical
  obtain ⟨f,v,hf,hv,hm,hb⟩ := exists_centered_three_labels ξ w hw hp hc
  let q := indexWeights f v
  have hq (i) : 0≤q i := Finset.sum_nonneg (fun j _ => by
    split_ifs <;> first | exact (hv j).le | exact le_rfl)
  have hmass : ∑ i, q i=1 := by
    simpa only [smul_eq_mul,mul_one] using
      (indexWeights_smul_sum f v (fun _ => (1:ℝ))).trans (by simpa using hm)
  have hqpos : ∃ i, 0<q i := by
    by_contra! hh
    have hz i := le_antisymm (hh i) (hq i)
    simp [hz] at hmass
  have hsup (i) (hi : 0<q i) : 0<w i := by
    by_contra! hn
    have hne (j) : i≠f j := fun hj => (not_lt.mpr hn) (hj ▸ hf j)
    have hz : q i=0 := by simp [q,indexWeights,hne]
    linarith
  obtain ⟨t,ht,htw,hcard⟩ := exists_weight_scale w q hw hq hqpos hsup
  let a (j : Fin 3) := t*v j
  let b (i : Fin m) := w i-t*q i
  have hscale (i) : indexWeights f a i=t*q i := by
    unfold indexWeights
    change (∑ j, if i=f j then t*v j else 0) = t*∑ j, if i=f j then v j else 0
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have ha : (∑ j, a j • ξ (f j))=0 := by simp only [a,mul_smul,←Finset.smul_sum,hb,smul_zero]
  have hqcenter : (∑ i, q i • ξ i)=0 := (indexWeights_smul_sum f v ξ).trans hb
  refine ⟨f,a,b,hf,fun j => mul_pos ht (hv j),ha,fun i => sub_nonneg.mpr (htw i),?_,?_,hcard⟩
  · simp only [b,sub_smul,Finset.sum_sub_distrib,mul_smul,←Finset.smul_sum,hc,hqcenter,smul_zero,sub_zero]
  · intro i
    simp only [hscale,b,add_sub_cancel]
end EHP
end
end
section
noncomputable section
open Finset
open scoped ENNReal
namespace EHP
private theorem first_moment_off_origin {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ)
    (hw : ∀ i, 0≤w i) (hc : ∑ i, w i • ξ i=0) (hξ : ∀ i, 0<w i → ξ i≠0) :
    ENNReal.ofReal (Real.sqrt 3/2*equalPairConstant*(∑ i, w i*‖ξ i‖)) ≤ weightedRootEnergy ξ w := by
  classical
  let C := Real.sqrt 3/2*equalPairConstant
  have hC : 0≤C := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) equalPairConstant_nonneg
  suffices h : ∀ k (v : Fin m → ℝ), (∀ i, 0≤v i) → (∑ i, v i • ξ i)=0 →
      (∀ i, 0<v i → ξ i≠0) → (univ.filter (fun i => 0<v i)).card=k →
      ENNReal.ofReal (C*(∑ i, v i*‖ξ i‖))≤weightedRootEnergy ξ v from
    h _ w hw hc hξ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hv hcenter hnz hk
    by_cases hp : ∃ i, 0<v i
    · obtain ⟨f,a,b,hf,ha,hab,hb,hbc,hsplit,hfewer⟩ :=
        exists_centered_weight_reduction ξ v hv hp hcenter
      have hnon (i) : 0 ≤ indexWeights f a i := Finset.sum_nonneg (fun j _ => by
        split_ifs <;> first | exact (ha j).le | exact le_rfl)
      have hbnz (i) (hi : 0<b i) : ξ i≠0 := hnz i (by
        rw [←hsplit i]
        exact add_pos_of_nonneg_of_pos (hnon i) hi)
      have hrest := ih _ (hfewer.trans_eq hk) b hb hbc hbnz rfl
      have hpiece := three_atom_centered_first_moment (ξ ∘ f) a ha
        (fun j => hnz _ (hf j)) hab
      rw [←weightedRootEnergy_indexWeights] at hpiece
      have hadd := weightedRootEnergy_add ξ (indexWeights f a) b hnon hb
      simp only [hsplit] at hadd
      have hm : (∑ i, v i*‖ξ i‖) = (∑ j, a j*‖ξ (f j)‖)+(∑ i, b i*‖ξ i‖) := by
        have he := indexWeights_smul_sum f a (fun i => ‖ξ i‖)
        simp only [smul_eq_mul] at he
        calc
          _ = ∑ i, (indexWeights f a i+b i)*‖ξ i‖ := by simp only [hsplit]
          _ = _ := by simp only [add_mul,Finset.sum_add_distrib,he]
      rw [hm,mul_add,ENNReal.ofReal_add (mul_nonneg hC
        (Finset.sum_nonneg (fun j _ => mul_nonneg (ha j).le (norm_nonneg _))))
        (mul_nonneg hC (Finset.sum_nonneg (fun i _ => mul_nonneg (hb i) (norm_nonneg _))))]
      exact (add_le_add hpiece hrest).trans hadd
    · push Not at hp
      have hz (i) := le_antisymm (hp i) (hv i)
      simp [hz]
theorem centered_weighted_first_absolute_moment {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ)
    (hw : ∀ i, 0≤w i) (hc : ∑ i, w i • ξ i=0) :
    ENNReal.ofReal (Real.sqrt 3/2*equalPairConstant*(∑ i, w i*‖ξ i‖)) ≤ weightedRootEnergy ξ w := by
  classical
  let v (i : Fin m) := if ξ i=0 then 0 else w i
  have hv (i) : 0≤v i := by dsimp [v]; split_ifs <;> first | exact hw i | exact le_rfl
  have hvw (i) : v i≤w i := by dsimp [v]; split_ifs <;> first | exact hw i | exact le_rfl
  have hb (i) : v i • ξ i=w i • ξ i := by by_cases hi : ξ i=0 <;> simp [v,hi]
  have hm (i) : v i*‖ξ i‖=w i*‖ξ i‖ := by by_cases hi : ξ i=0 <;> simp [v,hi]
  have hn (i) (hi : 0<v i) : ξ i≠0 := by intro h; simp [v,h] at hi
  have h := first_moment_off_origin ξ v hv (by simpa only [hb] using hc) hn
  simp only [hm] at h
  exact h.trans (weightedRootEnergy_mono_weights ξ v w hv hvw)
theorem weighted_root_energy_central_absolute {m : ℕ} (ξ : Fin m → ℂ) (w : Fin m → ℝ)
    (c : ℂ) (hw : ∀ i, 0≤w i) (hc : (∑ i, w i • ξ i)=(∑ i, w i) • c) :
    ENNReal.ofReal (Real.sqrt 3/2*equalPairConstant*(∑ i, w i*‖ξ i-c‖)) ≤ weightedRootEnergy ξ w := by
  have hbal : (∑ i, w i • (ξ i-c))=0 := by
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hc,sub_self]
  simpa only [sub_eq_add_neg,weightedRootEnergy_translate] using
    centered_weighted_first_absolute_moment (fun i => ξ i-c) w hw hbal
end EHP
end
end
