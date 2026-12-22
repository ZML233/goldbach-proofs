import Mathlib
import Conjectures.Erdos.P436.A02PublicData

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- AffineElliott.Cells
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {I J : Finset ℕ} {X x y t : ℝ} {n h : ℕ}

def Cells (I : Finset ℕ) (x : ℝ) := ∃ n ∈ I, (n:ℝ) ≤ x ∧ x ≤ n+1

theorem InScale.card_le (hX : 1 ≤ X) (hI : InScale X I) : (I.card:ℝ) ≤ 2*X := by
  have hs : I ⊆ Ioc 0 ⌊2*X⌋₊ := by
    intro n hn
    exact mem_Ioc.mpr ⟨by exact_mod_cast hX.trans (hI.2 n hn).1,Nat.le_floor (hI.2 n hn).2⟩
  have he : I.card ≤ ⌊2*X⌋₊ := by simpa using card_le_card hs
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by linarith))

theorem cell_left (hn : n ∈ I) : Cells I n := ⟨n,hn,le_rfl,by simp⟩

theorem cell_right (hn : n ∈ I) : Cells I (n+1) := ⟨n,hn,by simp,le_rfl⟩

theorem Cells.mono (hx : Cells I x) (h : I ⊆ J) : Cells J x := by
  obtain ⟨n,hn,e⟩ := hx
  exact ⟨n,h hn,e⟩

theorem Cells.bounds (hx : Cells I x) (hi : InScale X I) (hX : 1 ≤ X) :
    X ≤ x ∧ x ≤ 3*X := by
  obtain ⟨n,hn,l,r⟩ := hx
  exact ⟨(hi.2 n hn).1.trans l,by linarith [(hi.2 n hn).2]⟩

theorem InScale.between (hi : InScale X I) {m n j : ℕ} (hm : m ∈ I) (hn : n ∈ I)
    (h : m ≤ j) (e : j ≤ n) : j ∈ I := hi.1.out hm hn ⟨h,e⟩

theorem InScale.cells_between (hi : InScale X I) (hx : Cells I x) (hy : Cells I y)
    (h : x ≤ t) (e : t ≤ y) : Cells I t := by
  obtain ⟨m,hm,l,_⟩ := hx
  obtain ⟨n,hn,l',r⟩ := hy
  by_cases ht : (n:ℝ) ≤ t
  · exact ⟨n,hn,ht,e.trans r⟩
  have h' := l.trans h
  have ht' := (Nat.cast_nonneg m).trans h'
  have hh : ⌊t⌋₊ ≤ n :=
    Nat.cast_le.mp ((Nat.floor_le ht').trans (le_of_not_ge ht))
  exact ⟨⌊t⌋₊,hi.between hm hn (Nat.le_floor h') hh,Nat.floor_le ht',(Nat.lt_floor_add_one _).le⟩

theorem InScale.endpoints (hi : InScale X I) (h : I.Nonempty) :
    ∃ m n : ℕ, m < n ∧ I = Ico m n := by
  let m := I.min' h
  let n := I.max' h
  have hm : m ∈ I := min'_mem _ _
  have hn : n ∈ I := max'_mem _ _
  refine ⟨m,n+1,Nat.lt_succ_of_le (le_max' _ _ hm),?_⟩
  ext j
  rw [mem_Ico]
  exact ⟨fun hj => ⟨min'_le _ _ hj,Nat.lt_succ_of_le (le_max' _ _ hj)⟩,
    fun hj => hi.between hm hn hj.1 (Nat.le_of_lt_succ hj.2)⟩

theorem InScale.restrict (hi : InScale X I) (hs : J ⊆ I)
    (h : ∀ m ∈ J, ∀ n ∈ J, ∀ j, m ≤ j → j ≤ n → j ∈ J) : InScale X J :=
  ⟨⟨fun _ hm _ hn _ hj => h _ hm _ hn _ hj.1 hj.2⟩,fun n hn => hi.2 n (hs hn)⟩

theorem InScale.before (hi : InScale X I) (n : ℕ) :
    InScale X (I.filter fun j => j < n) := by
  refine hi.restrict (filter_subset _ _) ?_
  intro i hi' j hj l hl hu
  exact mem_filter.mpr ⟨hi.between (mem_filter.mp hi').1 (mem_filter.mp hj).1 hl hu,
    hu.trans_lt (mem_filter.mp hj).2⟩

theorem InScale.after (hi : InScale X I) (n : ℕ) :
    InScale X (I.filter fun j => n ≤ j) := by
  refine hi.restrict (filter_subset _ _) ?_
  intro i hi' j hj l hl hu
  exact mem_filter.mpr ⟨hi.between (mem_filter.mp hi').1 (mem_filter.mp hj).1 hl hu,
    (mem_filter.mp hi').2.trans hl⟩

def overlap (I : Finset ℕ) (h : ℕ) := I.filter fun n => n+h ∈ I

theorem InScale.overlap (hi : InScale X I) (h : ℕ) :
    InScale X (AffineElliott.overlap I h) := by
  refine hi.restrict (filter_subset _ _) ?_
  intro i hi' j hj l hl hu
  exact mem_filter.mpr ⟨hi.between (mem_filter.mp hi').1 (mem_filter.mp hj).1 hl hu,
    hi.between (mem_filter.mp hi').2 (mem_filter.mp hj).2
      (Nat.add_le_add_right hl _) (Nat.add_le_add_right hu _)⟩

theorem overlap_cells (hx : Cells (overlap I h) x) : Cells I x ∧ Cells I (x+h) := by
  obtain ⟨n,hn,l,r⟩ := hx
  obtain ⟨a,b⟩ := mem_filter.mp hn
  exact ⟨⟨n,a,l,r⟩,⟨n+h,b,by push_cast; linarith,by push_cast; linarith⟩⟩

end
end AffineElliott
end

-- AffineElliott.Jets
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {I : Finset ℕ} {X x y L U V : ℝ} {d h : ℕ} {φ f g : ℝ → ℝ}

def Differentiates (I : Finset ℕ) (f g : ℝ → ℝ) :=
  ∀ x, Cells I x → HasDerivAt f (g x) x

def forward (φ : ℝ → ℝ) (h : ℕ) (x : ℝ) := φ (x+h) - φ x

theorem wave_forward (φ : ℝ → ℝ) (h : ℕ) (x : ℝ) :
    wave (forward φ h) x = wave φ (x+h) * conj (wave φ x) := by
  simp only [wave,forward,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ← Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

theorem wave_diff (φ : ℝ → ℝ) (x y : ℝ) :
    ‖wave φ y - wave φ x‖ ≤ |φ y - φ x| := by
  have h : wave φ y - wave φ x = (Complex.exp (Complex.I * ↑(φ y - φ x)) - 1) * wave φ x := by
    rw [sub_mul,one_mul,wave,wave,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h,norm_mul,wave_norm,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem hasDerivAt_wave (hf : HasDerivAt φ (f x) x) :
    HasDerivAt (wave φ) (wave φ x * (↑(f x) * Complex.I)) x :=
  (hf.ofReal_comp.mul_const Complex.I).cexp

theorem Differentiates.forward (hf : Differentiates I φ f) (h : ℕ) :
    Differentiates (overlap I h) (forward φ h) (forward f h) := by
  intro x hx
  obtain ⟨h₀,h₁⟩ := overlap_cells hx
  exact ((hf _ h₁).comp_add_const x (h:ℝ)).sub (hf _ h₀)

theorem Differentiates.between (hf : Differentiates I φ f) (hi : InScale X I)
    (hx : Cells I x) (hy : Cells I y) (h : x ≤ y) :
    ∃ t, Cells I t ∧ φ y - φ x = f t * (y-x) := by
  rcases h.eq_or_lt with rfl|hh
  · exact ⟨_,hx,by simp⟩
  have hd (t) (ht : t ∈ Set.Icc x y) := hf _ (hi.cells_between hx hy ht.1 ht.2)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope φ f hh
    (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun t ht => hd _ ⟨ht.1.le,ht.2.le⟩)
  exact ⟨_,hi.cells_between hx hy ht.1.le ht.2.le,((eq_div_iff (sub_pos.mpr hh).ne').mp he).symm⟩

theorem Differentiates.wave_bound (hf : Differentiates I φ f) (hi : InScale X I)
    (hu : ∀ t, Cells I t → |f t| ≤ U) (hx : Cells I x) (hy : Cells I y) (h : x ≤ y) :
    ‖wave φ y - wave φ x‖ ≤ U*(y-x) := by
  obtain ⟨t,ht,he⟩ := hf.between hi hx hy h
  apply (wave_diff _ _ _).trans
  rw [he,abs_mul,abs_of_nonneg (sub_nonneg.mpr h)]
  exact mul_le_mul_of_nonneg_right (hu t ht) (sub_nonneg.mpr h)

def Jet (I : Finset ℕ) (φ : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | 0, L, U, V => ∃ f g, Differentiates I φ f ∧ Differentiates I f g ∧
      ∀ x, Cells I x → ContinuousAt g x ∧ L ≤ |f x| ∧ |f x| ≤ U ∧ |g x| ≤ V
  | d+1, L, U, V => ∃ f, Differentiates I φ f ∧ Jet I f d L U V

theorem Jet.difference (hi : InScale X I) (hφ : Jet I φ (d+1) L U V) (h : ℕ) :
    Jet (overlap I h) (forward φ h) d (L*h) (U*h) (V*h) := by
  induction d generalizing φ with
  | zero =>
    rw [Jet] at hφ
    obtain ⟨f,hf,hs⟩ := hφ
    rw [Jet] at hs ⊢
    obtain ⟨g,u,hg,hu,he⟩ := hs
    refine ⟨_,_,hf.forward h,hg.forward h,?_⟩
    intro x hx
    obtain ⟨l,r⟩ := overlap_cells hx
    have hl : x ≤ x+h := le_add_of_nonneg_right (Nat.cast_nonneg _)
    obtain ⟨t,ht,et⟩ := hg.between hi l r hl
    obtain ⟨s,hs,es⟩ := hu.between hi l r hl
    have hc := (hu.forward h x hx).continuousAt
    refine ⟨hc,?_⟩
    simp only [forward,et,es,add_sub_cancel_left,abs_mul,Nat.abs_cast]
    exact ⟨mul_le_mul_of_nonneg_right (he _ ht).2.1 (by positivity),
      mul_le_mul_of_nonneg_right (he _ ht).2.2.1 (by positivity),
      mul_le_mul_of_nonneg_right (he _ hs).2.2.2 (by positivity)⟩
  | succ d ih =>
    rw [Jet] at hφ ⊢
    obtain ⟨f,hf,hs⟩ := hφ
    exact ⟨_,hf.forward h,ih hs⟩

end
end AffineElliott
end

-- AffineElliott.Nonstationary
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory intervalIntegral
variable {I : Finset ℕ} {X L U V x : ℝ} {n : ℕ} {φ f g : ℝ → ℝ}

def slopeFactor (f : ℝ → ℝ) (x : ℝ) := (f x:ℂ)*Complex.I

def waveBoundary (φ f : ℝ → ℝ) (x : ℝ) := wave φ x / slopeFactor f x

def waveDrift (φ f g : ℝ → ℝ) (x : ℝ) := wave φ x * slopeFactor g x / (slopeFactor f x)^2

theorem slopeFactor_norm (f : ℝ → ℝ) (x : ℝ) : ‖slopeFactor f x‖ = |f x| := by
  simp [slopeFactor]

theorem boundary_norm (hl : 0 < L) (he : L ≤ |f x|) (φ : ℝ → ℝ) :
    ‖waveBoundary φ f x‖ ≤ 1/L := by
  rw [waveBoundary,norm_div,wave_norm,slopeFactor_norm]
  exact one_div_le_one_div_of_le hl he

theorem drift_norm (hl : 0 < L) (he : L ≤ |f x|) (hg : |g x| ≤ V) (φ : ℝ → ℝ) :
    ‖waveDrift φ f g x‖ ≤ V/L^2 := by
  rw [waveDrift,norm_div,norm_pow,norm_mul,wave_norm,one_mul,slopeFactor_norm,slopeFactor_norm]
  exact div_le_div₀ (le_trans (abs_nonneg _) hg) hg (by positivity) (by gcongr)

theorem waveBoundary_deriv (hf : HasDerivAt φ (f x) x) (hg : HasDerivAt f (g x) x)
    (h : 0 < |f x|) :
    HasDerivAt (waveBoundary φ f) (wave φ x - waveDrift φ f g x) x := by
  have hn : slopeFactor f x ≠ 0 := norm_pos_iff.mp ((slopeFactor_norm f x).symm ▸ h)
  have hd : HasDerivAt (slopeFactor f) (slopeFactor g x) x := hg.ofReal_comp.mul_const _
  have hw : HasDerivAt (wave φ) (wave φ x * slopeFactor f x) x := hasDerivAt_wave hf
  have he : wave φ x - waveDrift φ f g x =
      (wave φ x * slopeFactor f x * slopeFactor f x - wave φ x * slopeFactor g x) /
        (slopeFactor f x)^2 := by
    unfold waveDrift
    field_simp
  rw [he]
  exact hw.div hd hn

theorem waveDrift_continuous (hf : HasDerivAt φ (f x) x) (hg : HasDerivAt f (g x) x)
    (hc : ContinuousAt g x) (h : 0 < |f x|) : ContinuousAt (waveDrift φ f g) x := by
  have hn : slopeFactor f x ≠ 0 := norm_pos_iff.mp (by rwa [slopeFactor_norm])
  have hd : ContinuousAt (slopeFactor f) x := hg.ofReal_comp.continuousAt.mul continuousAt_const
  have he : ContinuousAt (slopeFactor g) x := hc.ofReal.mul continuousAt_const
  exact ((hasDerivAt_wave hf).continuousAt.mul he).div (hd.pow 2) (pow_ne_zero _ hn)

theorem cell_span (hn : n ∈ I) {x : ℝ} (h : x ∈ Set.uIcc (n:ℝ) (n+1)) : Cells I x := by
  rw [Set.uIcc_of_le (by simp)] at h
  exact ⟨n,hn,h⟩

theorem cell_nonstationary (hn : n ∈ I) (hl : 0 < L)
    (hf : Differentiates I φ f) (hg : Differentiates I f g)
    (he : ∀ x, Cells I x → ContinuousAt g x ∧ L ≤ |f x| ∧ |g x| ≤ V) :
    ‖(∫ x in (n:ℝ)..(n+1:ℝ), wave φ x) -
      (waveBoundary φ f (n+1:ℕ) - waveBoundary φ f n)‖ ≤ V/L^2 := by
  have hw : ContinuousOn (wave φ) (Set.uIcc (n:ℝ) (n+1)) :=
    fun x hx => (hasDerivAt_wave (hf x (cell_span hn hx))).continuousAt.continuousWithinAt
  have hd : ContinuousOn (waveDrift φ f g) (Set.uIcc (n:ℝ) (n+1)) := by
    intro x hx
    have h := cell_span hn hx
    exact (waveDrift_continuous (hf _ h) (hg _ h) (he _ h).1
      (hl.trans_le (he _ h).2.1)).continuousWithinAt
  have hs : ∀ x ∈ Set.uIcc (n:ℝ) (n+1),
      HasDerivAt (waveBoundary φ f) ((wave φ - waveDrift φ f g) x) x := by
    intro x hx
    have h := cell_span hn hx
    exact waveBoundary_deriv (hf _ h) (hg _ h) (hl.trans_le (he _ h).2.1)
  have ht := integral_eq_sub_of_hasDerivAt hs ((hw.sub hd).intervalIntegrable)
  simp only [Pi.sub_apply] at ht
  rw [integral_sub hw.intervalIntegrable hd.intervalIntegrable] at ht
  rw [Nat.cast_add,Nat.cast_one,← ht,sub_sub_cancel]
  have hb : ∀ x ∈ Set.uIoc (n:ℝ) (n+1), ‖waveDrift φ f g x‖ ≤ V/L^2 := by
    intro x hx
    have h := he _ (cell_span hn (Set.uIoc_subset_uIcc hx))
    exact drift_norm hl h.2.1 h.2.2 φ
  exact (norm_integral_le_of_norm_le_const hb).trans_eq (by simp)

theorem Jet.integral (hi : InScale X I) (hφ : Jet I φ 0 L U V) (hl : 0 < L) :
    ‖cellIntegral φ I‖ ≤ 2/L + I.card * (V/L^2) := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h,cellIntegral]; positivity
  rw [Jet] at hφ
  obtain ⟨f,g,hf,hg,he⟩ := hφ
  let A (n : ℕ) := waveBoundary φ f n
  have hs : ‖cellIntegral φ I - (∑ n ∈ I, (A (n+1) - A n))‖ ≤ I.card * (V/L^2) := by
    rw [cellIntegral,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    exact (sum_le_card_nsmul _ _ _ (fun _ hn => cell_nonstationary hn hl hf hg
      (fun x hx => ⟨(he x hx).1,(he x hx).2.1,(he x hx).2.2.2⟩))).trans_eq (by rw [nsmul_eq_mul])
  obtain ⟨a,b,hab,hI⟩ := hi.endpoints h
  have hl' : Cells I a := cell_left (by rw [hI]; exact mem_Ico.mpr ⟨le_rfl,hab⟩)
  have hr : Cells I b := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    rw [Nat.cast_succ]
    exact cell_right (by rw [hI]; exact mem_Ico.mpr ⟨by omega,by omega⟩)
  apply (norm_le_norm_sub_add _ _).trans
  rw [add_comm]
  refine add_le_add ?_ hs
  rw [hI,sum_Ico_sub A hab.le]
  exact (norm_sub_le _ _).trans
    ((add_le_add (boundary_norm hl (he _ hr).2.1 φ) (boundary_norm hl (he _ hl').2.1 φ)).trans_eq
      (by ring))

end
end AffineElliott
end

-- AffineElliott.WindowIntegral
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory intervalIntegral
variable {u v X : ℝ} {I : Finset ℕ} {φ : ℝ → ℝ}

theorem IntervalPoints.inScale (hi : IntervalPoints u v I) (hu : X ≤ u) (hv : v ≤ 2*X) :
    InScale X I := by
  refine ⟨⟨?_⟩,fun n hn => ⟨hu.trans (hi.1 n hn).1,(hi.1 n hn).2.trans hv⟩⟩
  intro m hm n hn j hj
  rcases (show m ≤ j from hj.1).eq_or_lt with rfl|h
  · exact hm
  rcases (show j ≤ n from hj.2).eq_or_lt with rfl|h'
  · exact hn
  exact hi.2 j ((hi.1 m hm).1.trans_lt (Nat.cast_lt.mpr h))
    ((Nat.cast_lt.mpr h').trans_le (hi.1 n hn).2)

theorem IntervalPoints.short (hi : IntervalPoints u v I) (hu : 0 ≤ u) (he : I = ∅) :
    v ≤ u+1 := by
  by_contra! h
  have hh := hi.2 (⌊u⌋₊+1) (by simpa using Nat.lt_floor_add_one u)
    (by simpa using (show (⌊u⌋₊:ℝ)+1 < v by linarith [Nat.floor_le hu]))
  simp [he] at hh

theorem IntervalPoints.edges {m n : ℕ} (hi : IntervalPoints u v (Ico m n))
    (hu : 0 ≤ u) (hn : m < n) : |u - m| ≤ 1 ∧ |v - n| ≤ 1 := by
  obtain ⟨hl,hr⟩ := hi.1 m (mem_Ico.mpr ⟨le_rfl,hn⟩)
  have h₁ : (m:ℝ) ≤ u+1 := by
    by_contra! h
    have hh := hi.2 (⌊u⌋₊+1) (by simpa using Nat.lt_floor_add_one u)
      (by simpa using (show (⌊u⌋₊:ℝ)+1 < v by linarith [Nat.floor_le hu]))
    have hm : (m:ℝ) ≤ ((⌊u⌋₊+1:ℕ):ℝ) := Nat.cast_le.mpr (mem_Ico.mp hh).1
    push_cast at hm
    linarith [Nat.floor_le hu]
  have h₂ : v ≤ n := le_of_not_gt fun e => (lt_irrefl _ (mem_Ico.mp
    (hi.2 n (hl.trans_lt (Nat.cast_lt.mpr hn)) e)).2)
  have h₃ := (hi.1 (n-1) (mem_Ico.mpr ⟨by omega,by omega⟩)).2
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at h₃
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem wave_integrable (hφ : Measurable φ) (u v : ℝ) :
    IntervalIntegrable (wave φ) volume u v := by
  have h : Measurable (wave φ) := by unfold wave; fun_prop
  exact (intervalIntegrable_const (c:=(1:ℝ))).mono_fun' h.aestronglyMeasurable
    (Eventually.of_forall fun x => (wave_norm φ x).le)

theorem wave_integral_bound (φ : ℝ → ℝ) (u v : ℝ) :
    ‖∫ x in u..v, wave φ x‖ ≤ |v-u| := by
  exact (norm_integral_le_of_norm_le_const (fun x _ => (wave_norm φ x).le)).trans_eq (by simp)

theorem cell_endpoints (hφ : Measurable φ) (hx : 0 ≤ X) (hu : X ≤ u) (hv : v ≤ 2*X)
    (huv : u ≤ v) (hi : IntervalPoints u v I) :
    ‖cellIntegral φ I - ∫ x in u..v, wave φ x‖ ≤ 2 := by
  have hu' := hx.trans hu
  rcases eq_empty_or_nonempty I with h|h
  · rw [cellIntegral,h,sum_empty,zero_sub,norm_neg]
    apply (wave_integral_bound _ _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr huv)]
    linarith [hi.short hu' h]
  obtain ⟨m,n,hm,rfl⟩ := (hi.inScale hu hv).endpoints h
  obtain ⟨h₁,h₂⟩ := hi.edges hu' hm
  have e : cellIntegral φ (Ico m n) = ∫ x in (m:ℝ)..n, wave φ x := by
    simpa only [cellIntegral,Nat.cast_add,Nat.cast_one] using
      sum_integral_adjacent_intervals_Ico (a:=fun i => (i:ℝ)) hm.le
        (fun _ _ => wave_integrable hφ _ _)
  rw [e,integral_interval_sub_interval_comm (wave_integrable hφ _ _)
    (wave_integrable hφ _ _) (wave_integrable hφ _ _)]
  exact (norm_sub_le _ _).trans ((add_le_add ((wave_integral_bound _ _ _).trans h₁)
    ((wave_integral_bound _ _ _).trans h₂)).trans_eq (by norm_num))

theorem count_endpoints (hx : 0 ≤ X) (hu : X ≤ u) (hv : v ≤ 2*X)
    (huv : u ≤ v) (hi : IntervalPoints u v I) : |I.card - (v-u)| ≤ 2 := by
  have h := cell_endpoints (φ:=fun _ => 0) measurable_const hx hu hv huv hi
  simpa [cellIntegral,wave,intervalIntegral.integral_const,smul_eq_mul,← Complex.ofReal_natCast,
    ← Complex.ofReal_sub] using h

end
end AffineElliott
end

-- AffineElliott.PeriodicWave
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open MeasureTheory intervalIntegral
variable {I : Finset ℕ} {X L U V : ℝ} {n P : ℕ} {φ f : ℝ → ℝ} {w : ℕ → ℂ}

def discrepancy (P : ℕ) (w : ℕ → ℂ) (n : ℕ) := ∑ i ∈ range n, (w i - cycle P w)

theorem discrepancy_next (P : ℕ) (w : ℕ → ℂ) (n : ℕ) :
    discrepancy P w (n+1) = discrepancy P w n + (w n - cycle P w) :=
  sum_range_succ _ _

theorem discrepancy_period (hP : 0 < P) (hw : Weight P w) :
    Function.Periodic (discrepancy P w) P := by
  intro n
  have e : (P:ℂ) * cycle P w = ∑ n ∈ range P, w n :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hP.ne')
  rw [discrepancy,sum_range_add,sum_sub_distrib (s:=range P),periodic_shift_sum hw.1,
    sum_const,card_range,nsmul_eq_mul,e,sub_self,add_zero]
  rfl

theorem discrepancy_bound (hP : 0 < P) (hw : Weight P w) (n : ℕ) :
    ‖discrepancy P w n‖ ≤ 2*P := by
  rw [← periodic_mod (discrepancy_period hP hw) n,discrepancy]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ 2 (fun i _ => (norm_sub_le _ _).trans
    ((add_le_add (hw.2 _) (cycle_norm hP hw.2)).trans_eq (by norm_num)))).trans
  rw [card_range,nsmul_eq_mul,mul_comm]
  gcongr
  exact (Nat.mod_lt n hP).le

theorem telescopic_bound (hi : InScale X I) {A : ℕ → ℂ}
    (ha : ∀ n, ‖A n‖ ≤ U) (hu : 0 ≤ U) :
    ‖∑ n ∈ I, (A (n+1) - A n)‖ ≤ 2*U := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]; positivity
  obtain ⟨m,n,h,e⟩ := hi.endpoints h
  rw [e,sum_Ico_sub A h.le,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha _) (ha _))

theorem periodic_discrete (hi : InScale X I) (hP : 0 < P) (hw : Weight P w)
    (hf : Differentiates I φ f) (hu : ∀ t, Cells I t → |f t| ≤ U) :
    ‖(∑ n ∈ I, w n * wave φ n) - cycle P w * ∑ n ∈ I, wave φ n‖ ≤
      4*P + I.card * (2*P*U) := by
  let A := fun n : ℕ => discrepancy P w n * wave φ n
  have ha (n) : ‖A n‖ ≤ 2*P := by
    unfold A
    rw [norm_mul,wave_norm,mul_one]
    exact discrepancy_bound hP hw _
  let B := fun n : ℕ => discrepancy P w (n+1) * (wave φ n - wave φ (n+1:ℕ))
  have hb (n) (hn : n ∈ I) : ‖B n‖ ≤ 2*P*U := by
    unfold B
    rw [norm_mul,norm_sub_rev,Nat.cast_succ]
    have he := hf.wave_bound hi hu (cell_left hn) (cell_right hn) (by simp)
    simp only [add_sub_cancel_left,mul_one] at he
    exact mul_le_mul (discrepancy_bound hP hw _) he (norm_nonneg _) (by positivity)
  have e : (∑ n ∈ I, w n * wave φ n) - cycle P w * (∑ n ∈ I, wave φ n) =
      (∑ n ∈ I, (A (n+1) - A n)) + ∑ n ∈ I, B n := by
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold A B
    rw [discrepancy_next]
    ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add
    ((telescopic_bound hi ha (by positivity)).trans_eq (by ring))
    ((norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ hb).trans_eq (by rw [nsmul_eq_mul]))))

theorem cell_approx (hi : InScale X I) (hn : n ∈ I) (hf : Differentiates I φ f)
    (hu : ∀ t, Cells I t → |f t| ≤ U) :
    ‖wave φ n - ∫ t in (n:ℝ)..(n+1:ℝ), wave φ t‖ ≤ U := by
  have hw : ContinuousOn (wave φ) (Set.uIcc (n:ℝ) (n+1)) :=
    fun x hx => (hasDerivAt_wave (hf x (cell_span hn hx))).continuousAt.continuousWithinAt
  have he : (∫ _ in (n:ℝ)..(n+1:ℝ), wave φ n) = wave φ n := by simp
  rw [← he,← integral_sub intervalIntegrable_const hw.intervalIntegrable]
  have h : ∀ t ∈ Set.uIoc (n:ℝ) (n+1), ‖wave φ n - wave φ t‖ ≤ U := by
    rw [Set.uIoc_of_le (by simp)]
    intro t ht
    rw [norm_sub_rev]
    apply (hf.wave_bound hi hu (cell_left hn) ⟨n,hn,ht.1.le,ht.2⟩ ht.1.le).trans
    exact mul_le_of_le_one_right ((abs_nonneg _).trans (hu _ (cell_left hn))) (by linarith [ht.2])
  exact (norm_integral_le_of_norm_le_const h).trans_eq (by simp)

theorem periodic_approx (hi : InScale X I) (hP : 0 < P) (hw : Weight P w)
    (hf : Differentiates I φ f) (hu : ∀ t, Cells I t → |f t| ≤ U) :
    ‖(∑ n ∈ I, w n * wave φ n) - cycle P w * cellIntegral φ I‖ ≤
      4*P + I.card * ((2*P+1)*U) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cycle P w * ∑ n ∈ I, wave φ n) _).trans
  rw [← mul_sub,norm_mul,cellIntegral,← sum_sub_distrib]
  apply (add_le_add (periodic_discrete hi hP hw hf hu) (mul_le_of_le_one_left
    (norm_nonneg _) (cycle_norm hP hw.2))).trans
  exact (add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _
    (fun _ hn => cell_approx hi hn hf hu)))).trans_eq (by rw [nsmul_eq_mul]; ring)

theorem Jet.sum (hi : InScale X I) (hφ : Jet I φ 0 L U V) (hl : 0 < L)
    (hP : 0 < P) (hw : Weight P w) :
    ‖∑ n ∈ I, w n * wave φ n‖ ≤
      4*P + I.card * ((2*P+1)*U) + (2/L + I.card * (V/L^2)) := by
  have h := hφ.integral hi hl
  rw [Jet] at hφ
  obtain ⟨f,g,hf,_,he⟩ := hφ
  apply (norm_le_norm_sub_add _ (cycle P w * cellIntegral φ I)).trans
  rw [norm_mul]
  exact add_le_add (periodic_approx hi hP hw hf (fun t ht => (he t ht).2.2.1))
    ((mul_le_of_le_one_left (norm_nonneg _) (cycle_norm hP hw.2)).trans h)

end
end AffineElliott
end

-- AffineElliott.SparseCells
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k : ℕ} {I J : Finset ℕ} {bad : ℝ → Prop} {f : ℕ → ℂ} {X r E : ℝ}

def SeparatedPoints (x : Fin k → ℝ) (r : ℝ) :=
  ∀ i j, i ≠ j → r ≤ |x i - x j|

def SparseCells (I : Finset ℕ) (bad : ℝ → Prop) (r : ℝ) (k : ℕ) :=
  ∀ x : Fin k → ℝ, (∀ i, Cells I (x i) ∧ bad (x i)) → SeparatedPoints x r → False

theorem SparseCells.tail (hs : SparseCells I bad r (k+1)) (h : J ⊆ I)
    {t : ℝ} (ht : Cells I t) (hb : bad t) (he : ∀ y, Cells J y → t+r ≤ y) :
    SparseCells J bad r k := by
  intro x hx hh
  have hd (i) : r ≤ |x i - t| := (by linarith [he _ (hx i).1] : r ≤ x i-t).trans (le_abs_self _)
  apply hs (Fin.cons t x)
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨ht,hb⟩
    | succ i => exact ⟨(hx i).1.mono h,(hx i).2⟩
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · contradiction
  · rw [abs_sub_comm]
    exact hd _
  · exact hd _
  · exact hh _ _ (fun e => hij (congrArg Fin.succ e))

theorem sparse_step (hi : InScale X I) (hr : 0 ≤ r)
    (hs : SparseCells I bad r (k+1))
    (hb : ∃ x, Cells I x ∧ bad x) :
    ∃ A B C : Finset ℕ, A ⊆ I ∧ B ⊆ I ∧ C ⊆ I ∧ InScale X A ∧ InScale X C ∧
      (∀ x, Cells A x → ¬ bad x) ∧ (B.card:ℝ) ≤ r+2 ∧ SparseCells C bad r k ∧
      ∀ g : ℕ → ℂ, ∑ i ∈ I, g i = (∑ i ∈ A, g i) + (∑ i ∈ B, g i) + ∑ i ∈ C, g i := by
  let S := I.filter fun n : ℕ => ∃ x : ℝ, (n:ℝ) ≤ x ∧ x ≤ n+1 ∧ bad x
  have hn : S.Nonempty := by
    obtain ⟨x,⟨n,hn,l,u⟩,h⟩ := hb
    exact ⟨n,mem_filter.mpr ⟨hn,x,l,u,h⟩⟩
  let n := S.min' hn
  obtain ⟨hm,t,l,u,h⟩ := mem_filter.mp (show n ∈ S from min'_mem _ _)
  let m := n+⌈r⌉₊+1
  let A := I.filter fun j => j < n
  let J := I.filter fun j => n ≤ j
  let B := J.filter fun j => j < m
  let C := J.filter fun j => m ≤ j
  have hj : J ⊆ I := filter_subset _ _
  have hc : C ⊆ I := (filter_subset _ _).trans hj
  refine ⟨A,B,C,filter_subset _ _,(filter_subset _ _).trans hj,hc,hi.before _,(hi.after _).after _,
    ?_,?_,hs.tail hc ⟨n,hm,l,u⟩ h ?_,?_⟩
  · rintro x ⟨i,hi',a,b⟩ hh
    have he := mem_filter.mp hi'
    exact (not_le.mpr he.2) (min'_le S i (mem_filter.mpr ⟨he.1,x,a,b,hh⟩))
  · have e : B ⊆ Ico n m := fun j hj =>
      mem_Ico.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).2,(mem_filter.mp hj).2⟩
    apply (Nat.cast_le.mpr (card_le_card e)).trans
    rw [Nat.card_Ico,show m-n = ⌈r⌉₊+1 by unfold m; omega,Nat.cast_add,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hr]
  · rintro y ⟨j,hj,a,_⟩
    have e : (n:ℝ)+⌈r⌉₊+1 ≤ j := by exact_mod_cast (mem_filter.mp hj).2
    linarith [Nat.le_ceil r]
  · intro g
    have he := sum_filter_add_sum_filter_not I (fun j => j < n) g
    have e := sum_filter_add_sum_filter_not J (fun j => j < m) g
    simp only [not_lt] at he e
    rw [add_assoc,show (∑ i ∈ B, g i) + ∑ i ∈ C, g i = ∑ i ∈ J, g i from e]
    exact he.symm

theorem sparse_sum (hi : InScale X I) (hr : 0 ≤ r) (he : 0 ≤ E)
    (hs : SparseCells I bad r k) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hg : ∀ J ⊆ I, InScale X J → (∀ x, Cells J x → ¬bad x) → ‖∑ n ∈ J, f n‖ ≤ E) :
    ‖∑ n ∈ I, f n‖ ≤ k*(E+(r+2)) := by
  induction k generalizing I with
  | zero =>
    exact (hs Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)).elim
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    by_cases hb : ∃ x, Cells I x ∧ bad x
    · obtain ⟨A,B,C,ha,_,hc,hi',hc',h₁,h₂,h₃,h⟩ := sparse_step hi hr hs hb
      rw [h f,add_comm _ (E+(r+2))]
      apply (norm_add_le _ _).trans
      refine add_le_add ((norm_add_le _ _).trans (add_le_add (hg A ha hi' h₁) ?_))
        (ih hc' h₃ fun J hJ => hg J (hJ.trans hc))
      exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1
        (fun i _ => hf i)).trans (by simpa using h₂))
    push Not at hb
    exact (hg I (Subset.refl _) hi hb).trans
      ((le_add_of_nonneg_right (by positivity : 0 ≤ r+2)).trans (le_add_of_nonneg_left (by positivity)))

end
end AffineElliott
end

-- AffineElliott.ShiftSquare
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {I : Finset ℕ} {X E : ℝ} {H W N j i : ℕ} {f : ℕ → ℂ}

theorem square_norm_sum (N : ℕ) (g : ℕ → ℂ) :
    ‖∑ n ∈ range N, g n‖^2 ≤ N * ∑ n ∈ range N, ‖g n‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans
  simpa [nsmul_eq_mul] using sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ))
    (fun n => ‖g n‖)

def rowPair (N : ℕ) (F : ℕ → ℕ → ℂ) (i j : ℕ) :=
  ∑ n ∈ range N, F i n * conj (F j n)

theorem rowPair_symm (N : ℕ) (F : ℕ → ℕ → ℂ) (i j : ℕ) :
    ‖rowPair N F i j‖ = ‖rowPair N F j i‖ := by
  rw [← RCLike.norm_conj (rowPair N F j i)]
  simp [rowPair,map_sum,map_mul,mul_comm]

theorem rowPair_bound (N H : ℕ) (F : ℕ → ℕ → ℂ) :
    ‖∑ i ∈ range H, ∑ n ∈ range N, F i n‖^2 ≤
      N * ∑ i ∈ range H, ∑ j ∈ range H, ‖rowPair N F i j‖ := by
  rw [sum_comm]
  apply (square_norm_sum _ _).trans
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have he : ((∑ n ∈ range N, ‖∑ i ∈ range H, F i n‖^2 : ℝ):ℂ) =
      ∑ i ∈ range H, ∑ j ∈ range H, rowPair N F i j := by
    simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul,mul_sum]
    rw [sum_comm (s:=range H) (t:=range H),sum_comm]
    exact sum_congr rfl fun i _ => by rw [sum_comm]; rfl
  have hr := congrArg Complex.re he
  rw [Complex.ofReal_re] at hr
  rw [hr,Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Complex.re_sum]
  exact sum_le_sum fun _ _ => Complex.re_le_norm _

def shifted (I : Finset ℕ) (f : ℕ → ℂ) (W i n : ℕ) :=
  if n+i*W ∈ I then f (n+i*W) else 0

def shiftSum (I : Finset ℕ) (f : ℕ → ℂ) (h : ℕ) :=
  ∑ n ∈ overlap I h, f (n+h) * conj (f n)

theorem full_shift {g : ℕ → ℂ} {h : ℕ} (hi : InScale X I) (hN : 2*X < N) (hh : (h:ℝ) ≤ X) :
    (∑ n ∈ range N, if n+h ∈ I then g (n+h) else 0) = ∑ n ∈ I, g n := by
  symm
  have hl (n) (hn : n ∈ I) : h ≤ n ∧ n < N :=
    ⟨Nat.cast_le.mp (hh.trans (hi.2 n hn).1),Nat.cast_lt.mp ((hi.2 n hn).2.trans_lt hN)⟩
  refine sum_of_injOn (fun n => n-h) ?_ ?_ ?_ ?_
  · intro i hi j hj e
    have hi' := (hl i hi).1
    have hj' := (hl j hj).1
    dsimp only at e
    omega
  · exact fun n hn => mem_range.mpr ((Nat.sub_le _ _).trans_lt (hl _ hn).2)
  · intro n hn he
    exact ite_eq_right fun h => he ⟨_,h,Nat.add_sub_cancel _ _⟩
  · intro n hn
    rw [Nat.sub_add_cancel (hl n hn).1,ite_eq_left hn]

theorem shift_pair (hi : InScale X I) (hN : 2*X < N) (hj : (↑(j*W):ℝ) ≤ X)
    (he : j ≤ i) :
    rowPair N (shifted I f W) i j = shiftSum I f ((i-j)*W) := by
  let h := (i-j)*W
  have e : i*W = j*W+h := by rw [← Nat.add_mul,Nat.add_sub_of_le he]
  let g := fun n => if n+h ∈ I then f (n+h) * conj (f n) else 0
  rw [shiftSum,overlap,sum_filter]
  apply Eq.trans _ (full_shift (g:=g) hi hN hj)
  refine sum_congr rfl fun n _ => ?_
  simp only [shifted,e,← add_assoc,g]
  split_ifs <;> simp_all

theorem shift_zero (hi : InScale X I) (hx : 1 ≤ X) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖shiftSum I f 0‖ ≤ 2*X := by
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ 1 ?_).trans ?_
  · intro n _
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)
  simpa [overlap] using hi.card_le hx

theorem shift_square (hi : InScale X I) (hx : 1 ≤ X) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hH : 0 < H) (hW : (↑(H*W):ℝ) ≤ X) (hE : 0 ≤ E)
    (hs : ∀ h : ℕ, 0 < h → h ≤ H → ‖shiftSum I f (h*W)‖ ≤ E) :
    ‖∑ n ∈ I, f n‖^2 ≤ 3*X * (2*X/H + E) := by
  let N := ⌊2*X⌋₊+1
  let F := shifted I f W
  have hn : 2*X < N := by simpa [N] using Nat.lt_floor_add_one (2*X)
  have hn' : (N:ℝ) ≤ 3*X := by
    unfold N
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 2*X by linarith)]
  have h (i) (hi : i ∈ range H) : (↑(i*W):ℝ) ≤ X :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_right W (mem_range.mp hi).le)).trans hW
  have ha : (∑ i ∈ range H, ∑ n ∈ range N, F i n) = (H:ℂ) * ∑ n ∈ I, f n := by
    rw [← nsmul_eq_mul,← card_range H,← sum_const,card_range]
    exact sum_congr rfl fun i hi' => full_shift hi hn (h i hi')
  have hb (i j) (hi' : i ∈ range H) (hj' : j ∈ range H) (hij : j < i) :
      ‖rowPair N F i j‖ ≤ E := by
    rw [show F = shifted I f W from rfl,shift_pair hi hn (h j hj') hij.le]
    exact hs _ (Nat.sub_pos_of_lt hij) ((Nat.sub_le _ _).trans (mem_range.mp hi').le)
  have hc (i) (he : i ∈ range H) :
      (∑ j ∈ range H, ‖rowPair N F i j‖) ≤ 2*X + H*E := by
    have hu : ∑ j ∈ range H, ‖rowPair N F i j‖ ≤
        ∑ j ∈ range H, ((if j=i then 2*X else 0) + E) := by
      refine sum_le_sum fun j hj => ?_
      split
      next e =>
        subst j
        rw [show F = shifted I f W from rfl,shift_pair hi hn (h i he) le_rfl,
          Nat.sub_self,zero_mul]
        exact (shift_zero hi hx hf).trans (le_add_of_nonneg_right hE)
      next e =>
        rw [zero_add]
        rcases lt_or_gt_of_ne e with h₁|h₁
        · exact hb _ _ he hj h₁
        rw [rowPair_symm]
        exact hb _ _ hj he h₁
    simpa [sum_add_distrib,he,nsmul_eq_mul] using hu
  have ht := rowPair_bound N H F
  rw [ha,norm_mul,Complex.norm_natCast,mul_pow] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ)^2 by positivity)
  apply ht.trans
  apply (mul_le_mul hn' (sum_le_card_nsmul _ _ _ hc) (by positivity)
    (by linarith)).trans_eq
  rw [card_range,nsmul_eq_mul]
  field_simp

end
end AffineElliott
end

-- AffineElliott.Interpolation
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k : ℕ} {x : Fin k → ℝ} {T E : ℝ}

theorem det_disk (M : Matrix (Fin k) (Fin k) ℝ) (hm : ∀ i j, |M i j| ≤ 1) :
    |M.det| ≤ k.factorial := by
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_card_nsmul _ _ 1 ?_).trans_eq (by simp [Fintype.card_perm])
  intro σ _
  have hs : |(((Equiv.Perm.sign σ:ℤˣ):ℤ):ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
  rw [abs_mul,hs,one_mul,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => hm _ _)

theorem adjugate_disk (M : Matrix (Fin k) (Fin k) ℝ) (hm : ∀ i j, |M i j| ≤ 1)
    (i j : Fin k) : |M.adjugate i j| ≤ k.factorial := by
  rw [Matrix.adjugate_apply]
  refine det_disk _ fun u v => ?_
  rw [Matrix.updateRow_apply,Pi.single_apply]
  split_ifs <;> first | exact hm _ _ | norm_num

theorem vandermonde_min (ht : 1 ≤ T) (hs : SeparatedPoints x (1/T)) :
    1 / T^(k*k) ≤ |(Matrix.vandermonde x).det| := by
  have ht' := zero_lt_one.trans_le ht
  rw [Matrix.det_vandermonde,abs_prod]
  have hm (i : Fin k) : (1/T)^k ≤ |∏ j ∈ Ioi i, (x j - x i)| := by
    rw [abs_prod]
    have hc : (Ioi i).card ≤ k := by rw [Fin.card_Ioi]; omega
    apply (pow_le_pow_of_le_one (by positivity)
      ((div_le_iff₀ ht').mpr (by simpa)) hc).trans
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity)
      (fun j hj => hs j i (mem_Ioi.mp hj).ne')
  simpa [← pow_mul,div_pow] using
    prod_le_prod₀ (s:=univ) (fun _ _ => by positivity) (fun i _ => hm i)

theorem interpolate_bound (ht : 1 ≤ T) (hx : ∀ i, |x i| ≤ 1)
    (hs : SeparatedPoints x (1/T)) {u : Fin k → ℝ} (_he : 0 ≤ E)
    (hu : ∀ i, |∑ l, x i ^ (l : Fin k).val * u l| ≤ E) (l : Fin k) :
    |u l| ≤ k * k.factorial * E * T^(k*k) := by
  let M := Matrix.vandermonde x
  have hb : ∀ i j, |M i j| ≤ 1 := by
    intro i j
    rw [show M i j = x i ^ j.val from Matrix.vandermonde_apply _ _ _,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hx _)
  have hm (i) : |M.mulVec u i| ≤ E := by
    simpa [M,Matrix.mulVec,dotProduct,Matrix.vandermonde_apply] using hu i
  have h : M.adjugate.mulVec (M.mulVec u) = M.det • u := by
    rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hd : |M.det| * |u l| ≤ k * k.factorial * E := by
    rw [← abs_mul,show M.det * u l = _ from (congrFun h l).symm]
    rw [Matrix.mulVec_apply,dotProduct]
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_card_nsmul _ _ (k.factorial * E) ?_).trans_eq
      (by simp [nsmul_eq_mul,mul_assoc])
    intro i _
    rw [abs_mul]
    exact mul_le_mul (adjugate_disk M hb l i) (hm i) (abs_nonneg _) (by positivity)
  have hu' := (mul_le_mul_of_nonneg_right (vandermonde_min ht hs) (abs_nonneg (u l))).trans hd
  have ht' := zero_lt_one.trans_le ht
  rwa [one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity)] at hu'

theorem inverse_points (ht : 1 ≤ T) {X : ℝ} (hx : 0 < X)
    (hb : ∀ i, X ≤ x i ∧ x i ≤ 3*X) (hs : SeparatedPoints x (X/T)) :
    (∀ i, |X/x i| ≤ 1) ∧ SeparatedPoints (fun i => X/x i) (1/(9*T)) := by
  have ht' := zero_lt_one.trans_le ht
  have hp (i) := hx.trans_le (hb i).1
  constructor
  · intro i
    rw [abs_of_pos (div_pos hx (hp i)),div_le_one (hp i)]
    exact (hb i).1
  intro i j hij
  have he : X/x i - X/x j = X*(x j-x i)/(x i*x j) := by
    have := hp i
    have := hp j
    field_simp
  rw [he,abs_div,abs_mul,abs_of_pos hx,abs_of_pos (mul_pos (hp i) (hp j))]
  calc
    _ = X*(X/T)/(3*X*(3*X)) := by field_simp; norm_num
    _ ≤ _ := by
      have := hp i
      have := hp j
      gcongr
      · exact hs j i hij.symm
      · exact (hb i).2
      · exact (hb j).2

end
end AffineElliott
end

-- AffineElliott.FiniteAverage
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {ι κ : Type*} [Fintype ι]

def finiteAvg (f : ι → ℂ) := (∑ i, f i) / Fintype.card ι

theorem finiteAvg_const [Nonempty ι] (z : ℂ) : finiteAvg (fun _ : ι => z) = z := by
  have h : (Fintype.card ι:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [finiteAvg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ h]

theorem finiteAvg_congr {f g : ι → ℂ} (he : ∀ i, f i = g i) : finiteAvg f = finiteAvg g :=
  congrArg finiteAvg (funext he)

theorem finiteAvg_mul (f : ι → ℂ) (z : ℂ) : finiteAvg (fun i => f i * z) = finiteAvg f * z := by
  rw [finiteAvg,← sum_mul,finiteAvg,div_mul_eq_mul_div]

theorem mul_finiteAvg (z : ℂ) (f : ι → ℂ) : finiteAvg (fun i => z * f i) = z * finiteAvg f := by
  rw [finiteAvg,← mul_sum,finiteAvg,mul_div_assoc]

theorem finiteAvg_div (f : ι → ℂ) (z : ℂ) : finiteAvg (fun i => f i / z) = finiteAvg f / z := by
  simp only [div_eq_mul_inv,finiteAvg_mul]

theorem finiteAvg_sub (f g : ι → ℂ) : finiteAvg (fun i => f i - g i) = finiteAvg f - finiteAvg g := by
  rw [finiteAvg,sum_sub_distrib,finiteAvg,finiteAvg,sub_div]

theorem finiteAvg_sum {J : Finset κ} (f : ι → κ → ℂ) :
    finiteAvg (fun i => ∑ j ∈ J, f i j) = ∑ j ∈ J, finiteAvg (fun i => f i j) := by
  simp only [finiteAvg,div_eq_mul_inv,sum_mul]
  rw [sum_comm]

theorem finiteAvg_product [DecidableEq ι] [Fintype κ] (g : ι → κ → ℂ) :
    finiteAvg (fun σ : ι → κ => ∏ i, g i (σ i)) = ∏ i, finiteAvg (g i) := by
  simp only [finiteAvg,← Fintype.prod_sum,Fintype.card_fun,Nat.cast_pow,prod_div_distrib,
    prod_const,card_univ]

theorem finiteAvg_bound [Nonempty ι] {f : ι → ℂ} {R : ℝ}
    (h : ∀ i, ‖f i‖ ≤ R) : ‖finiteAvg f‖ ≤ R := by
  rw [finiteAvg,norm_div,Complex.norm_natCast,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ R (fun _ _ => h _)).trans_eq
    (by rw [card_univ,nsmul_eq_mul,mul_comm]))

theorem finiteAvg_large [Nonempty ι] (f : ι → ℂ) : ∃ i, ‖finiteAvg f‖ ≤ ‖f i‖ := by
  obtain ⟨i,_,h⟩ := exists_max_image univ (fun i => ‖f i‖) univ_nonempty
  exact ⟨i,finiteAvg_bound fun j => h j (mem_univ j)⟩

end
end AffineElliott
end

-- AffineElliott.UnitChord
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {z c : ℂ}

def unitDirection (z : ℂ) := if z = 0 then 1 else z/(‖z‖:ℂ)

theorem direction_norm (z : ℂ) : ‖unitDirection z‖ = 1 := by
  by_cases h : z = 0
  · simp [unitDirection,h]
  rw [unitDirection,ite_eq_right h,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]

theorem direction_recover (z : ℂ) : unitDirection z * ‖z‖ = z := by
  by_cases h : z = 0
  · simp [h]
  rw [unitDirection,ite_eq_right h,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr h))]

def chordHeight (z : ℂ) (b : Bool) :=
  if b then Real.sqrt (1-‖z‖^2) else -Real.sqrt (1-‖z‖^2)

def unitChord (z : ℂ) (b : Bool) :=
  unitDirection z * ((‖z‖:ℂ) + (chordHeight z b:ℂ)*Complex.I)

theorem chord_height_sq (hz : ‖z‖ ≤ 1) (b : Bool) : chordHeight z b ^ 2 = 1-‖z‖^2 := by
  have h := Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg z) hz (n:=2)))
  cases b <;> simp [chordHeight,h]

theorem unitChord_norm (hz : ‖z‖ ≤ 1) (b : Bool) : ‖unitChord z b‖ = 1 := by
  rw [unitChord,norm_mul,direction_norm,one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp
  linarith [chord_height_sq hz b]

theorem unitChord_sum (z : ℂ) : unitChord z true + unitChord z false = 2*z := by
  calc
    _ = 2*(unitDirection z * ‖z‖) := by simp [unitChord,chordHeight]; ring
    _ = _ := by rw [direction_recover]

theorem unitChord_mean (z : ℂ) : finiteAvg (unitChord z) = z := by
  rw [finiteAvg,Fintype.sum_bool,Fintype.card_bool,unitChord_sum]
  push_cast
  ring

theorem unitChord_inner (z : ℂ) (b : Bool) : (unitChord z b * conj z).re = ‖z‖^2 := by
  have e : unitChord z b * conj z =
      ((‖z‖:ℂ) + (chordHeight z b:ℂ)*Complex.I) * ‖z‖ := by
    have h : unitDirection z * conj (unitDirection z) = 1 := by
      simp [Complex.mul_conj',direction_norm]
    rw [unitChord]
    nth_rw 1 [show conj z = conj (unitDirection z * ‖z‖) by rw [direction_recover]]
    rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,h,one_mul]
  rw [e]
  simp [sq]

theorem unitChord_charge (hz : ‖z‖ ≤ 1) (hc : ‖c‖ ≤ 1) (b : Bool) :
    1 - (unitChord z b * conj c).re ≤ 2*(1-(z*conj c).re) := by
  have h : (unitChord z b * conj c).re + (unitChord z (!b) * conj c).re =
      2*(z*conj c).re := by
    have e : unitChord z b + unitChord z (!b) = 2*z := by
      cases b <;> simp only [Bool.not_false,Bool.not_true] <;>
        first | exact unitChord_sum z | rw [add_comm,unitChord_sum]
    rw [← Complex.add_re,← add_mul,e,mul_assoc]
    simp
  have he := Complex.re_le_norm (unitChord z (!b) * conj c)
  rw [norm_mul,unitChord_norm hz,one_mul,Complex.norm_conj] at he
  linarith

end
end AffineElliott
end

-- AffineElliott.Dyadic
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
theorem prefix_norm {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (N : ℕ) :
    ‖partialSum g N‖ ≤ (N:ℝ) := by
  simpa [partialSum] using (norm_sum_le_of_le (Icc 1 N) (f:=g) (n:=fun _ => 1) (fun j _ => hg j))

theorem prefix_split (g : ℕ → ℂ) {m n : ℕ} (h : m≤ n) :
    partialSum g n = partialSum g m + ∑ j ∈ Ioc m n, g j := by
  have he (r : ℕ) : Icc 1 r = Ioc 0 r := by ext x; simp; omega
  rw [partialSum,partialSum,he,he,sum_Ioc_consecutive g (Nat.zero_le _) h]

theorem half_scale (m : ℕ) : InScale ((m:ℝ)/2) (Ioc (m/2) m) := by
  refine ⟨by rw [coe_Ioc]; exact Set.ordConnected_Ioc,?_⟩
  intro n hn
  obtain ⟨hu,hv⟩ := mem_Ioc.mp hn
  have hL : (m:ℝ) ≤ 2*n := by exact_mod_cast (show m ≤ 2*n by omega)
  have hR : (n:ℝ) ≤ m := by exact_mod_cast hv
  constructor <;> linarith

theorem extract_scale {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1)
    {N : ℕ} {η : ℝ} (hη : 0<η) (h : η*N < ‖partialSum g N‖) :
    ∃ Y : ℝ, η/4*N < Y ∧ Y ≤ N ∧
      ∃ I : Finset ℕ, InScale Y I ∧ η/2 * Y < ‖∑ n ∈ I, g n‖ := by
  let P := fun m : ℕ => η/2 * N + η/2 * m < ‖partialSum g m‖
  have ex : ∃ m, P m := ⟨N,by unfold P; linarith⟩
  let m := Nat.find ex
  have hN : m ≤ N := Nat.find_min' ex (by unfold P; linarith)
  have hu : η/2 * N + η/2 * m < ‖partialSum g m‖ := Nat.find_spec ex
  have hb := hu.trans_le (prefix_norm hg m)
  have hm : m ≠ 0 := by
    intro h0
    rw [h0,Nat.cast_zero,mul_zero,add_zero] at hb
    exact not_lt_of_ge (by positivity) hb
  have hi : ¬P (m/2) := Nat.find_min ex (show m/2 < m by omega)
  have he : ‖partialSum g (m/2)‖ ≤ η/2 * N + η/2 * ((m/2:ℕ):ℝ) := le_of_not_gt hi
  have hw : ((m/2:ℕ):ℝ) ≤ (m:ℝ)/2 := (le_div_iff₀ (by norm_num)).mpr (by
    exact_mod_cast (show (m/2)*2 ≤ m by omega))
  refine ⟨(m:ℝ)/2,?_,?_,_,half_scale m,?_⟩
  · linarith [show 0≤η/2*m by positivity]
  · linarith [Nat.cast_le (α:=ℝ) |>.mpr hN,Nat.cast_nonneg (α:=ℝ) m]
  rw [prefix_split g (show m/2≤ m by omega)] at hu
  have hz := hu.trans_le (norm_add_le _ _)
  linarith [mul_le_mul_of_nonneg_left hw hη.le]

theorem scale_floor {η : ℝ} (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ Y : ℝ, η/4*N < Y → 1 < Y ∧ (N:ℝ) ≤ Y^2 := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (show 0<η/4 by positivity)
  filter_upwards [h.eventually (eventually_gt_atTop (max 1 (4/η)))] with N hn Y hy
  obtain ⟨ha,hb⟩ := max_lt_iff.mp (lt_trans hn hy)
  have ht := (div_lt_iff₀ hη).mp hb
  refine ⟨ha,?_⟩
  have hq := mul_lt_mul_of_pos_right hy (show 0 < Y by linarith)
  nlinarith [mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α:=ℝ) N)]

end
end AffineElliott
end

-- AffineElliott.Harmonic
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
def average (g : ℕ → ℂ) (N : ℕ) := partialSum g N / (N:ℂ)

def mass (a b : ℕ) := ∑ n ∈ Ioc a b, 1/(n:ℝ)

def logSum (g : ℕ → ℂ) (a b : ℕ) := ∑ n ∈ Ioc a b, g n/(n:ℂ)

def logMean (g : ℕ → ℂ) (U V : ℝ) := logSum g ⌊U⌋₊ ⌊V⌋₊ / (mass ⌊U⌋₊ ⌊V⌋₊:ℂ)

theorem average_mul (g : ℕ → ℂ) (n : ℕ) :
    average g n * (n:ℂ) = partialSum g n := by
  by_cases hn : n = 0
  · simp [hn,partialSum]
  exact div_mul_cancel₀ _ (by exact_mod_cast hn)

theorem average_cap {g : ℕ → ℂ} {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hn : ‖partialSum g n‖ ≤ C*n) : ‖average g n‖ ≤ C := by
  by_cases h : n = 0
  · simpa [average,h]
  rw [average,norm_div,Complex.norm_natCast]
  exact (div_le_iff₀ (by positivity)).mpr hn

theorem average_norm {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) (n : ℕ) :
    ‖average g n‖ ≤ 1 :=
  average_cap zero_le_one (by simpa using prefix_norm hg n)

theorem abel_step (g : ℕ → ℂ) (b : ℕ) :
    g (b+1)/((b+1:ℕ):ℂ) =
      average g (b+1)-average g b + average g b/((b+1:ℕ):ℂ) := by
  have h := prefix_split g (Nat.le_succ b)
  rw [show Ioc b (b+1) = {b+1} by ext n; simp,sum_singleton] at h
  have hn := average_mul g (b+1)
  rw [h,← average_mul g b] at hn
  have h0 : ((b+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
  apply (div_eq_iff h0).mpr
  rw [add_mul,div_mul_cancel₀ _ h0,sub_mul, hn,Nat.cast_succ]
  ring

theorem abel_window (g : ℕ → ℂ) {a b : ℕ} (hab : a≤b) :
    logSum g a b = average g b - average g a +
      ∑ n ∈ Ioc a b, average g (n-1)/(n:ℂ) := by
  unfold logSum
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ioc_succ_top hb,sum_Ioc_succ_top hb,ih,abel_step,Nat.add_sub_cancel]
    ring

theorem log_bound {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {a b N : ℕ}
    (hab : a≤b) {ε : ℝ} (he : 0≤ε) (h : ∀ n≥N, ‖partialSum g n‖ ≤ ε*n) :
    ‖logSum g a b‖ ≤ 2 + N + ε*mass a b := by
  rw [abel_window g hab]
  have h₀ : ‖average g b - average g a‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [average_norm hg b,average_norm hg a])
  refine (norm_add_le _ _).trans ((add_le_add h₀ ?_).trans_eq (add_assoc 2 (N:ℝ) _).symm)
  let I := Ioc a b
  calc
    _ ≤ ∑ n ∈ I, ((if n ≤ N then (1:ℝ) else 0)+ε*(1/n)) := by
      refine norm_sum_le_of_le _ fun n hn => ?_
      have hp := (mem_Ioc.mp hn).1
      have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤ n by omega)
      rw [norm_div,Complex.norm_natCast]
      split_ifs with u
      · exact le_trans (div_le_self (norm_nonneg _) h1)
          ((average_norm hg _).trans (le_add_of_nonneg_right (by positivity)))
      · rw [zero_add,← mul_div_assoc,mul_one]
        exact div_le_div_of_nonneg_right (average_cap he (h _ (by omega))) (by positivity)
    _ ≤ _ := by
      have hs : I.filter (fun n => n≤N) ⊆ Icc 1 N := by
        intro n hn
        obtain ⟨hn,hN⟩ := mem_filter.mp hn
        have := (mem_Ioc.mp hn).1
        exact mem_Icc.mpr ⟨by omega,hN⟩
      rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add (Nat.cast_le.mpr (by simpa using card_le_card hs)) le_rfl

theorem large_mass {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {U V : ℝ} {N : ℕ}
    (hab : U≤V) {ε : ℝ} (he : 0<ε) (h : ∀ n≥N, ‖partialSum g n‖ ≤ ε*n)
    (hm : (2+(N:ℝ))/ε < mass ⌊U⌋₊ ⌊V⌋₊) :
    ‖logMean g U V‖ < 2*ε := by
  have hp := lt_trans (by positivity : (0:ℝ) < (2+(N:ℝ))/ε) hm
  rw [logMean,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_lt_iff₀ hp]
  linarith [log_bound hg (Nat.floor_mono hab) he.le h,(div_lt_iff₀ he).mp hm]

end
end AffineElliott
end

-- AffineElliott.Prefix
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
theorem prefix_inverse {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ}
    (hi : InverseAt a b M 1) {η : ℝ} (hη : 0<η) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ j, MultiplicativeDisk (f j)) →
        Weight M w → η*N < ‖partialSum (entry a b f w) N‖ →
        ∃ t : Fin k → ℝ, Resonance (beta a b) t N C ∧
          ∀ j, ∀ Z : ℝ, Z ≤ (N:ℝ)^d → Close (f j) Z C (t j) := by
  obtain ⟨K,hK,h⟩ := hi (η/2) (by positivity)
  refine ⟨K+4*(2*d:ℕ),by linarith [Nat.cast_nonneg (α:=ℝ) (2*d)],?_⟩
  obtain ⟨X₀,h₀⟩ := eventually_atTop.mp h
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (show 0<η/4 by positivity)
  filter_upwards [scale_floor hη,ht.eventually (eventually_ge_atTop X₀)] with N hn hN f w hf hw hu
  obtain ⟨Y,hy,hyn,I,hI,hs⟩ := extract_scale (bounded_entry a b hf hw) hη hu
  obtain ⟨hy1,hy2⟩ := hn Y hy
  have hy0 : 0 < Y := by linarith
  have hm := h₀ Y (le_trans hN hy.le) I hI f f hf (fun j => (hf j).2.1) w hw (fun _ => Y)
    (by intro j; simp [exp_log hy0])
  rw [plain_sum a b hf] at hm
  obtain ⟨t,hr,hc⟩ := hm hs.le
  refine ⟨t,fun l => (hr l).trans ?_,fun j Z hz => close_move (hf j) hy1 ?_ (hc j)⟩
  · exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (pow_le_pow_left₀ hy0.le hyn _)
      (by positivity) (by positivity)
  · rw [pow_mul]
    exact hz.trans (pow_le_pow_left₀ (by positivity) hy2 _)

theorem prefix_capture {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} (ha : Forms a b)
    (hi : InverseAt a b M 1) {η : ℝ} (hη : 0<η) (d : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ j, MultiplicativeDisk (f j)) →
        Weight M w → η*N < ‖partialSum (entry a b f w) N‖ →
        ∀ j, ∃ t : ℝ, |t| ≤ K * (N:ℝ)^(k-1) ∧
          ∀ Z : ℝ, Z ≤ (N:ℝ)^d → Close (f j) Z K t := by
  obtain ⟨C,hC,h⟩ := prefix_inverse hi hη d
  have hC0 : 0≤C := by linarith
  have hu : C ≤ amplification (beta a b) * C := le_mul_of_one_le_left hC0 (amplification_ge _)
  refine ⟨_,hC.trans hu,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N hn hN f w hf hw hs j
  obtain ⟨t,hr,ht⟩ := hn f w hf hw hs
  refine ⟨t j,height_bound ha.2.2 (by exact_mod_cast hN) hC0 hr j,?_⟩
  intro Z hz
  obtain ⟨q,hq,hq',χ,hχ,hχ'⟩ := ht j Z hz
  exact ⟨q,hq,hq'.trans hu,χ,hχ,hχ'.trans hu⟩

theorem varying {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} (ha : Forms a b)
    (hi : InverseAt a b M 1) {η : ℝ} (hη : 0<η) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ A : ℝ, A₀ ≤ A → A ≤ N →
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ j, MultiplicativeDisk (f j)) →
        Weight M w → (∃ j, Far (f j) A (A*(N:ℝ)^(k-1))) →
        ‖partialSum (entry a b f w) N‖ ≤ η*N := by
  obtain ⟨K,hK,h⟩ := prefix_capture ha hi hη k
  refine ⟨K+1,by linarith,?_⟩
  filter_upwards [h] with N hn A hA han f w hf hw hj
  by_contra! hs
  obtain ⟨j,hj⟩ := hj
  obtain ⟨t,ht,hc⟩ := hn f w hf hw hs j
  have hz : A*(N:ℝ)^(k-1) ≤ (N:ℝ)^k := calc
    _ ≤ (N:ℝ)*(N:ℝ)^(k-1) := mul_le_mul_of_nonneg_right han (by positivity)
    _ = _ := by rw [mul_comm,← pow_succ,Nat.sub_add_cancel ha.1]
  obtain ⟨q,hq,hk,χ,_,he⟩ := hc _ hz
  have hm := hj q hq (by linarith) χ t
    (ht.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  linarith

theorem strong_bound {k M : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} (ha : Forms a b)
    (hi : InverseAt a b M 1) {η : ℝ} (hη : 0<η) (j : Fin k)
    {g : ℕ → ℂ} (hs : Strong g) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (f : Fin k → ℕ → ℂ) (w : ℕ → ℂ), (∀ i, MultiplicativeDisk (f i)) →
        Weight M w → f j = g → ‖partialSum (entry a b f w) N‖ ≤ η*N := by
  obtain ⟨K,hK,h⟩ := prefix_capture ha hi hη k
  have hlim : Tendsto (fun N : ℕ => (N:ℝ)^k) atTop atTop :=
    (tendsto_pow_atTop ha.1.ne').comp tendsto_natCast_atTop_atTop
  filter_upwards [h,hlim.eventually (strong_excludes hs K),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K)] with N hn ht hN f w hf hw he
  by_contra! hu
  obtain ⟨t,hb,hc⟩ := hn f w hf hw hu j
  rw [he] at hc
  refine ht t (hb.trans ?_) (hc _ le_rfl)
  calc
    _ ≤ (N:ℝ)*(N:ℝ)^(k-1) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by rw [mul_comm,← pow_succ,Nat.sub_add_cancel ha.1]

end
end AffineElliott
end
