import Conjectures.Goldbach.TgfqtShort.ConeQuotient
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Cartier
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Coordinates
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Theta
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Traces

/- RankComplete -/
section
open Dwork TgfqtShortProof TgfqtShortProof.Toric Finset
open scoped Classical
noncomputable section
namespace Fruit.Rank.Tate

abbrev Ball (p : ℕ) [Fact p.Prime] (I : Type) := WeightedC0 p I (fun _ => PosReal.one)
abbrev Lattice (p : ℕ) [Fact p.Prime] (I : Type) := I →₀ padicValSubring p

variable {p : ℕ} [Fact p.Prime] {I J K : Type}

def basis (p : ℕ) [Fact p.Prime] (i : I) : Ball p I := pt _ i

lemma basis_apply (i j : I) : basis p i j = if j = i then 1 else 0 :=
  pt_apply i j

lemma basis_norm (i : I) : ‖basis p i‖ = 1 := pt_norm i

def includeFinite (u : Lattice p I) : Ball p I :=
  ∑ i ∈ u.support, (u i : ℂ_[p]) • basis p i

lemma include_apply (u : Lattice p I) (i : I) :
    includeFinite u i = (u i : ℂ_[p]) := by
  simp only [includeFinite, WeightedC0.sum_apply, WeightedC0.smul_apply,
    basis_apply, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  split
  · rfl
  · rename_i hi
    rw [Finsupp.notMem_support_iff.mp hi]
    rfl

lemma include_single (i : I) : includeFinite (Finsupp.single i (1 : padicValSubring p)) =
    basis p i := by
  apply WeightedC0.ext
  intro j
  rw [include_apply, basis_apply]
  by_cases hij : j = i
  · subst j
    simp [Finsupp.single_eq_same]
  · simp [Finsupp.single_eq_of_ne hij,hij]

lemma include_zero : includeFinite (0 : Lattice p I) = 0 := by
  simp [includeFinite]

lemma include_add (u v : Lattice p I) :
    includeFinite (u+v) = includeFinite u + includeFinite v := by
  apply WeightedC0.ext
  intro i
  rw [WeightedC0.add_apply, include_apply, include_apply, include_apply, Finsupp.add_apply]
  rfl

lemma include_smul (r : padicValSubring p) (v : Lattice p I) :
    includeFinite (r • v) = (r : ℂ_[p]) • includeFinite v := by
  apply WeightedC0.ext
  intro i
  rw [WeightedC0.smul_apply, include_apply, include_apply, Finsupp.smul_apply, smul_eq_mul]
  rfl

lemma norm_include (v : Lattice p I) : ‖includeFinite v‖ ≤ 1 := by
  apply (WeightedC0.norm_le_iff zero_le_one).mpr
  intro i
  rw [include_apply]
  change ‖(v i : ℂ_[p])‖ * 1 ≤ 1
  rw [mul_one]
  exact (v i).property

def extend (A : Lattice p I →ₗ[padicValSubring p] Lattice p J) :
    Ball p I →L[ℂ_[p]] Ball p J :=
  WeightedC0.mkCLM (fun i => includeFinite (A (Finsupp.single i 1))) 1 zero_le_one
    (fun i => by rw [one_mul]; exact norm_include _)

lemma norm_extend (A : Lattice p I →ₗ[padicValSubring p] Lattice p J) : ‖extend A‖ ≤ 1 :=
  WeightedC0.norm_mkCLM_le _ _ _ _

lemma extend_basis (A : Lattice p I →ₗ[padicValSubring p] Lattice p J) (i : I) :
    extend A (basis p i) = includeFinite (A (Finsupp.single i 1)) := by
  rw [extend, basis, mk_points]

lemma extend_matrix (A : Lattice p I →ₗ[padicValSubring p] Lattice p J) (j : J) (i : I) :
    extend A (basis p i) j = (A (Finsupp.single i 1) j : ℂ_[p]) := by
  rw [extend_basis, include_apply]

lemma extend_apply (A : Lattice p I →ₗ[padicValSubring p] Lattice p J) (v : Lattice p I) :
    extend A (includeFinite v) = includeFinite (A v) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [include_zero, map_zero, map_zero, include_zero]
  | add u v hu hv => rw [include_add, map_add, hu, hv, map_add, include_add]
  | single i r =>
    have h : Finsupp.single i r = r • Finsupp.single i (1 : padicValSubring p) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, include_smul, include_single, map_smul, extend_basis, map_smul, include_smul]

theorem extend_comp (A : Lattice p I →ₗ[padicValSubring p] Lattice p J)
    (B : Lattice p J →ₗ[padicValSubring p] Lattice p K) :
    extend (B.comp A) = (extend B).comp (extend A) := by
  apply eq_points
  intro i
  change extend (B.comp A) (basis p i) = extend B (extend A (basis p i))
  rw [extend_basis, extend_basis, extend_apply, LinearMap.comp_apply]

theorem extend_add (A B : Lattice p I →ₗ[padicValSubring p] Lattice p J) :
    extend (A+B) = extend A + extend B := by
  apply eq_points
  intro i
  change extend (A+B) (basis p i) = extend A (basis p i) + extend B (basis p i)
  rw [extend_basis, extend_basis, extend_basis, LinearMap.add_apply, include_add]

theorem extend_zero :
    extend (0 : Lattice p I →ₗ[padicValSubring p] Lattice p J) = 0 := by
  apply eq_points
  intro i
  change extend (0 : Lattice p I →ₗ[padicValSubring p] Lattice p J) (basis p i) = 0
  rw [extend_basis, LinearMap.zero_apply, include_zero]

theorem extend_id :
    extend (LinearMap.id : Lattice p I →ₗ[padicValSubring p] Lattice p I) =
      ContinuousLinearMap.id ℂ_[p] (Ball p I) := by
  apply eq_points
  intro i
  change extend (LinearMap.id : Lattice p I →ₗ[padicValSubring p] Lattice p I)
    (basis p i) = basis p i
  rw [extend_basis, LinearMap.id_apply, include_single]

/- Bounds are on output rows. A finite input basis vector need not be
sent to a finite output by the middle continuous map. -/
def Travel (ρ : ℝ) (h : J → ℕ) (F : Ball p I →L[ℂ_[p]] Ball p J) : Prop :=
  ∀ i j, ‖F (basis p i) j‖ ≤ ρ ^ h j

def Lower (g : I → ℕ) (h : J → ℕ) (A : Lattice p I →ₗ[padicValSubring p] Lattice p J) :
    Prop := ∀ i j, g i < h j → A (Finsupp.single i 1) j = 0

lemma term_norm (x : Ball p I) (i : I) : ‖x i‖ ≤ ‖x‖ := by
  simpa only [show PosReal.one.val = 1 from rfl, mul_one] using WeightedC0.term_le_norm x i

theorem output_bound (F : Ball p I →L[ℂ_[p]] Ball p J) (x : Ball p I) (j : J)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖x i‖ * ‖F (basis p i) j‖ ≤ c) :
    ‖F x j‖ ≤ c := by
  let V : Ball p I →L[ℂ_[p]] ℂ_[p] := (WeightedC0.coordCLM j).comp F
  have hs := (hasSum_points x).map V V.continuous
  change ‖V x‖ ≤ c
  rw [← hs.tsum_eq]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hc
  intro i
  rw [Function.comp_apply, map_smul, norm_smul]
  exact h i

theorem Travel.pre {ρ : ℝ} {h : K → ℕ} {F : Ball p J →L[ℂ_[p]] Ball p K}
    (hf : Travel ρ h F) (hr : 0 ≤ ρ) (A : Ball p I →L[ℂ_[p]] Ball p J) (ha : ‖A‖ ≤ 1) :
    Travel ρ h (F.comp A) := by
  intro i k
  apply output_bound F (A (basis p i)) k (pow_nonneg hr _)
  intro j
  have hn : ‖A (basis p i)‖ ≤ 1 := by
    apply le_trans (A.le_opNorm _)
    rw [basis_norm, mul_one]
    exact ha
  exact (mul_le_of_le_one_left (norm_nonneg _) ((term_norm _ j).trans hn)).trans (hf j k)

theorem Travel.post {ρ : ℝ} {g : J → ℕ} {h : K → ℕ} {F : Ball p I →L[ℂ_[p]] Ball p J}
    (hf : Travel ρ g F) (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    {A : Lattice p J →ₗ[padicValSubring p] Lattice p K} (ha : Lower g h A) :
    Travel ρ h ((extend A).comp F) := by
  intro i k
  apply output_bound (extend A) (F (basis p i)) k (pow_nonneg hr _)
  intro j
  rw [extend_matrix]
  by_cases hj : g j < h k
  · rw [ha j k hj]
    change ‖F (basis p i) j‖ * ‖(0 : ℂ_[p])‖ ≤ ρ ^ h k
    rw [norm_zero, mul_zero]
    exact pow_nonneg hr _
  have he := (A (Finsupp.single j 1) k).property
  exact (mul_le_of_le_one_right (norm_nonneg _) he).trans
    ((hf i j).trans (pow_le_pow_of_le_one hr hu (le_of_not_gt hj)))

end Fruit.Rank.Tate
end
end

/- Cut -/
section
open Finset Dwork TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Cut
open Rank.Tate

variable {p : ℕ} [Fact p.Prime] {I J K : Type} {P : I → Prop} {Q : J → Prop} {w : I → ℕ}

abbrev O (p : ℕ) [Fact p.Prime] := padicValSubring p
abbrev unit (p : ℕ) [Fact p.Prime] (i : I) : Lattice p I := Finsupp.single i 1

def keep (p : ℕ) [Fact p.Prime] (P : I → Prop) : Module.End (O p) (Lattice p I) :=
  Finsupp.linearCombination (O p) (fun i => if P i then unit p i else 0)

lemma keep_unit (p : ℕ) [Fact p.Prime] (P : I → Prop) (i : I) :
    keep p P (unit p i) = if P i then unit p i else 0 := by
  rw [keep,unit,Finsupp.linearCombination_single,one_smul]

def mask (p : ℕ) [Fact p.Prime] (P : I → Prop) := Fruit.Rank.Tate.extend (keep p P)

def Live (P : I → Prop) (x : Ball p I) := ∀ i, ¬ P i → x i = 0

lemma mask_basis (p : ℕ) [Fact p.Prime] (P : I → Prop) (i : I) :
    mask p P (basis p i) = if P i then basis p i else 0 := by
  rw [mask,extend_basis,keep_unit]
  split
  · exact include_single _
  exact include_zero

lemma mask_val (P : I → Prop) (x : Ball p I) (i : I) :
    mask p P x i = if P i then x i else 0 := by
  by_cases hi : P i
  · have h : (WeightedC0.coordCLM i).comp (mask p P) = WeightedC0.coordCLM i := by
      apply eq_points
      intro j
      change mask p P (basis p j) i = basis p j i
      rw [mask_basis]
      by_cases hj : P j
      · rw [ite_eq_left hj]
      rw [ite_eq_right hj,basis_apply,ite_eq_right (show i ≠ j from fun hij => hj (hij ▸ hi))]
      rfl
    rw [ite_eq_left hi]
    exact DFunLike.congr_fun h x
  have h : (WeightedC0.coordCLM i).comp (mask p P) = 0 := by
    apply eq_points
    intro j
    change mask p P (basis p j) i = 0
    rw [mask_basis]
    by_cases hj : P j
    · rw [ite_eq_left hj,basis_apply,ite_eq_right (show i ≠ j from fun hij => hi (hij.symm ▸ hj))]
    rw [ite_eq_right hj]
    rfl
  rw [ite_eq_right hi]
  exact DFunLike.congr_fun h x

lemma masked (P : I → Prop) (x : Ball p I) : Live P (mask p P x) :=
  fun i hi => (mask_val P x i).trans (ite_eq_right hi)

lemma Live.fixed {x : Ball p I} (h : Live P x) : mask p P x = x := by
  apply WeightedC0.ext
  intro i
  rw [mask_val]
  split
  · rfl
  exact (h _ ‹_›).symm

lemma live_basis (p : ℕ) [Fact p.Prime] {i : I} (hi : P i) :
    Live P (basis p i) := by
  intro j hj
  exact (basis_apply _ _).trans (ite_eq_right (fun he : j = i => hj (he.symm ▸ hi)))

lemma on_mask {F G : Ball p I →L[ℂ_[p]] Ball p J}
    (h : ∀ i, P i → F (basis p i) = G (basis p i)) :
    F.comp (mask p P) = G.comp (mask p P) := by
  apply eq_points
  intro i
  change F (mask p P (basis p i)) = G (mask p P (basis p i))
  rw [mask_basis]
  split
  · exact h i ‹_›
  rw [map_zero,map_zero]

lemma on_live {F G : Ball p I →L[ℂ_[p]] Ball p J}
    (h : ∀ i, P i → F (basis p i) = G (basis p i)) (x : Ball p I) (hx : Live P x) :
    F x = G x := by
  have he := DFunLike.congr_fun (on_mask h) x
  rwa [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hx.fixed] at he

lemma maps_live {F : Ball p I →L[ℂ_[p]] Ball p J}
    (h : ∀ i, P i → Live Q (F (basis p i))) (x : Ball p I) (hx : Live P x) :
    Live Q (F x) := by
  have he : mask p Q (F x) = F x :=
    on_live (F:=(mask p Q).comp F) (G:=F) (fun i hi => (h i hi).fixed) x hx
  exact he ▸ masked Q (F x)

lemma supported {F : Ball p I →L[ℂ_[p]] Ball p J}
    (h : ∀ i, ¬ P i → F (basis p i) = 0) :
    F.comp (mask p P) = F := by
  apply eq_points
  intro i
  change F (mask p P (basis p i)) = F (basis p i)
  rw [mask_basis]
  split
  · rfl
  rw [map_zero,h i ‹_›]

lemma supported_left {F : Ball p I →L[ℂ_[p]] Ball p J} (h : ∀ x, Live Q (F x)) :
    (mask p Q).comp F = F := ContinuousLinearMap.ext fun x => (h x).fixed

def piece (p : ℕ) [Fact p.Prime] (P : I → Prop) (w : I → ℕ) (n : ℕ) :=
  Submodule.span (O p) {v | ∃ i, P i ∧ w i ≤ n ∧ v = unit p i}

lemma piece_unit (p : ℕ) [Fact p.Prime] (w : I → ℕ) {i : I} {n : ℕ}
    (hi : P i) (hn : w i ≤ n) : unit p i ∈ piece p P w n :=
  Submodule.subset_span ⟨i,hi,hn,rfl⟩

lemma piece_zero {n : ℕ} {x : Lattice p I} (hx : x ∈ piece p P w n)
    (i : I) (hi : ¬(P i ∧ w i ≤ n)) : x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,hj,hw,rfl⟩ := hy
    exact Finsupp.single_eq_of_ne (show i≠j from fun h => hi (h.symm ▸ And.intro hj hw))
  | zero => rfl
  | add u v _ _ h k => rw [Finsupp.add_apply,h,k,add_zero]
  | smul a u _ h => rw [Finsupp.smul_apply,h,smul_zero]

lemma piece_live {n : ℕ} {x : Lattice p I} (hx : x ∈ piece p P w n) :
    Live P (includeFinite x) := by
  intro i hi
  rw [include_apply,piece_zero hx i (fun h => hi h.1)]
  rfl

lemma keep_fixed {n : ℕ} {x : Lattice p I} (hx : x ∈ piece p P w n) : keep p P x = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,hj,_,rfl⟩ := hy
    rw [keep_unit,ite_eq_left hj]
  | zero => rw [map_zero]
  | add u v _ _ h k => rw [map_add,h,k]
  | smul a u _ h => rw [map_smul,h]

lemma lower {g : J → ℕ} {A : Lattice p I →ₗ[O p] Lattice p J}
    (h : ∀ i, P i → A (unit p i) ∈ piece p Q g (w i)) :
    Lower w g (A.comp (keep p P)) := by
  intro i j hj
  rw [LinearMap.comp_apply,keep_unit]
  split
  · exact piece_zero (h _ ‹_›) j fun hc => hj.not_ge hc.2
  rw [map_zero]
  rfl

lemma extend_live {g : J → ℕ} {A : Lattice p I →ₗ[O p] Lattice p J}
    (h : ∀ i, P i → A (unit p i) ∈ piece p Q g (w i)) (x : Ball p I)
    (hx : Live P x) : Live Q (Fruit.Rank.Tate.extend A x) := by
  refine maps_live ?_ x hx
  intro i hi
  rw [extend_basis]
  exact piece_live (h i hi)

lemma travel_extend {g : J → ℕ} {A : Lattice p I →ₗ[O p] Lattice p J}
    (h : ∀ i, P i → A (unit p i) ∈ piece p Q g (w i))
    {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) {U : Ball p K →L[ℂ_[p]] Ball p I}
    (hv : Travel ρ w U) (hu : ∀ x, Live P (U x)) :
    Travel ρ g ((Fruit.Rank.Tate.extend A).comp U) := by
  have ht := hv.post hr hr' (lower h)
  have he : (Fruit.Rank.Tate.extend (keep p P)).comp U = U := supported_left hu
  rw [extend_comp,ContinuousLinearMap.comp_assoc,he] at ht
  exact ht

lemma include_sum {A : Type} (s : Finset A) (f : A → Lattice p I) :
    includeFinite (∑ i ∈ s, f i) = ∑ i ∈ s, includeFinite (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,include_zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,include_add,ih]

end Fruit.Cut
end
end

/- Sweep -/
section
open Finset Dwork TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Float

open Fiber.Row Rank.Tate Rank.Chart
open Rank.Line (Index usable indexWeight block column)
open Cut (Live mask masked piece piece_unit piece_live unit)

variable {p t n : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {M : Finset B} {i : B} {c : Coeff B (Bar p)}
variable {F : Frame B (padicValSubring p)}

def liftCoeff (c : Coeff B (Bar p)) : Coeff B (padicValSubring p) :=
  fun i j => ⟨teichLift p (c i j),norm_teichLift_le_one _⟩

abbrev Chart (F : Frame B (padicValSubring p)) (c : Coeff B (Bar p)) :=
  Certificate F (liftCoeff c)

abbrev valid (t : ℕ) (M : Finset B) : Key B → Prop := Raw.valid t M

abbrev rawSpace (p : ℕ) [Fact p.Prime] (B : Type) := Ball p (Key B)
abbrev quotient (p : ℕ) [Fact p.Prime] (B : Type) := Ball p (Index B)

lemma is_slice {v : Lattice p (Key B)} :
    v ∈ Fiber.Row.slice (padicValSubring p) t M n ↔
      v ∈ piece p (valid t M) (Raw.height M) n := Iff.rfl

lemma is_block {w : Lattice p (Index B)} :
    w ∈ block B (padicValSubring p) t n ↔
      w ∈ piece p (usable t) indexWeight n := by
  unfold block piece
  have he : {x | ∃ u : B →₀ ℕ, ∃ k : ℕ, Rank.Line.fits (Fintype.card B) t n (u,k) ∧
      x = Rank.Line.atom (padicValSubring p) u k} =
      {x | ∃ i : Index B, usable t i ∧ indexWeight i ≤ n ∧ x = unit p i} := by
    ext x
    change (∃ u : B →₀ ℕ, ∃ k : ℕ, (u.degree ≤ n ∧ k+t ≤ u.degree + Fintype.card B) ∧
      x = Rank.Line.atom (padicValSubring p) u k) ↔ _
    constructor
    · rintro ⟨u,k,⟨h₁,h₂⟩,rfl⟩
      exact ⟨(u,k),h₂,h₁,rfl⟩
    rintro ⟨⟨u,k⟩,h₂,h₁,rfl⟩
    exact ⟨u,k,⟨h₁,h₂⟩,rfl⟩
  rw [he]

lemma dy_point (c : Coeff B (Bar p)) (i : B) (x : Key B) :
    Raw.Dy c i (basis p x) = includeFinite (dy (liftCoeff c) i (unit p x)) := by
  change Raw.Dy c i (Raw.basis p x) = includeFinite (dy _ i (point _ x))
  rw [Raw.dy_pt,dy,op_point,include_add,Cut.include_sum]
  simp only [include_smul,point,include_single,liftCoeff,Subring.coe_natCast]
  rfl

lemma dx_point (c : Coeff B (Bar p)) (j : Option B) (x : Key B) :
    Raw.Dx c j (basis p x) = includeFinite (dx (liftCoeff c) j (unit p x)) := by
  change Raw.Dx c j (Raw.basis p x) = includeFinite (dx _ j (point _ x))
  rw [Raw.dx_pt,dx,op_point,include_add,Cut.include_sum]
  simp only [include_smul,point,include_single,liftCoeff,Subring.coe_natCast]
  rfl

lemma times_point (p : ℕ) [Fact p.Prime] (j : Option (Option B)) (x : Key B) :
    Raw.along p (Raw.raiseX j) (basis p x) =
      includeFinite (Fiber.Row.times (padicValSubring p) j (unit p x)) := by
  change Raw.along p (Raw.raiseX j) (Raw.basis p x) =
    includeFinite (Fiber.Row.times _ j (point _ x))
  rw [Raw.along_basis,Fiber.Row.times,op_point,point,include_single]
  rfl

lemma erase_valid {x : Key B} (hx : valid t M x) (hi : 0 < x.1 i) :
    valid t (M.erase i) x := by
  refine ⟨fun k hk => ?_,hx.2⟩
  by_cases he : k=i
  · exact he.symm ▸ hi
  exact hx.1 _ fun hm => hk (mem_erase.mpr ⟨he,hm⟩)

lemma dy_live (c : Coeff B (Bar p)) (hi : i ∈ M) (x : rawSpace p B)
    (h : Live (valid t M) x) :
    Live (valid t (M.erase i)) (Raw.Dy c i x) := by
  refine Cut.maps_live ?_ x h
  intro z hz
  have ht (j : Option (Option B)) :
      Live (valid t (M.erase i)) (basis p (Raw.shift i j z)) :=
    Cut.live_basis _ (erase_valid (i:=i) (hz.shifted i j) (by simp [Raw.shift]))
  intro y hy
  rw [show basis p z = Raw.basis p z from rfl,Raw.dy_pt,WeightedC0.add_apply,
    WeightedC0.smul_apply,WeightedC0.sum_apply,sum_eq_zero]
  · rw [add_zero]
    by_cases he : z.1 i = 0
    · rw [he,Nat.cast_zero,zero_mul]
    rw [show Raw.basis p z y = 0 from Cut.live_basis p
      (erase_valid hz (Nat.pos_of_ne_zero he)) y hy,mul_zero]
  intro j _
  rw [WeightedC0.smul_apply,show Raw.basis p (Raw.shift i j z) y = 0 from ht j y hy,mul_zero]

lemma dx_live (c : Coeff B (Bar p)) (j : Option B) (x : rawSpace p B)
    (h : Live (valid t M) x) : Live (valid t M) (Raw.Dx c j x) := by
  refine Cut.maps_live ?_ x h
  intro z hz y hy
  rw [show basis p z = Raw.basis p z from rfl,Raw.dx_pt,WeightedC0.add_apply,
    WeightedC0.smul_apply,WeightedC0.sum_apply,sum_eq_zero]
  · rw [show Raw.basis p z y = 0 from Cut.live_basis p hz y hy,mul_zero,add_zero]
  intro i _
  rw [WeightedC0.smul_apply,show Raw.basis p (Raw.shift i (some j) z) y = 0 from
    Cut.live_basis p (hz.shifted i (some j)) y hy,mul_zero]

lemma times_live (j : Option (Option B)) (x : rawSpace p B)
    (h : Live (valid (t+1) M) x) : Live (valid t M) (Raw.along p (Raw.raiseX j) x) := by
  refine Cut.maps_live ?_ x h
  intro z hz
  rw [show basis p z = Raw.basis p z from rfl,Raw.along_basis]
  exact Cut.live_basis _ (hz.raised _)

variable (C : Chart F c)

def proj (t : ℕ) : rawSpace p B →L[ℂ_[p]] quotient p B :=
  (Fruit.Rank.Tate.extend C.project).comp (mask p (valid t ∅))

def incl (t : ℕ) : quotient p B →L[ℂ_[p]] rawSpace p B :=
  (Fruit.Rank.Tate.extend C.lift).comp (mask p (usable t))

def delta (c : Coeff B (Bar p)) (t : ℕ) (M : Finset B) (i : B) :=
  (Raw.Dy c i).comp (mask p (valid t (insert i M)))

def hom (t : ℕ) (M : Finset B) (i : B) :=
  (Fruit.Rank.Tate.extend (C.H t M i)).comp (mask p (valid t M))

lemma project_unit (t : ℕ) (x : Key B) (hx : valid t ∅ x) :
    C.project (unit p x) ∈ piece p (usable t) indexWeight (Raw.height ∅ x) :=
  is_block.mp (C.project_mem t _ _ (piece_unit p _ hx le_rfl))

lemma lift_unit (t : ℕ) (y : Index B) (hy : usable t y) :
    C.lift (unit p y) ∈ piece p (valid t ∅) (Raw.height ∅) (indexWeight y) :=
  C.lift_mem t _ _ (is_block.mpr (piece_unit p _ hy le_rfl))

lemma projected (t : ℕ) (x : rawSpace p B) :
    Live (usable t) (proj C t x) :=
  Cut.extend_live (project_unit C t) _ (masked _ _)

lemma included (t : ℕ) (x : quotient p B) :
    Live (valid t ∅) (incl C t x) :=
  Cut.extend_live (lift_unit C t) _ (masked _ _)

lemma projected_incl (t : ℕ) :
    (proj C t).comp (incl C t) = mask p (usable t) := by
  apply eq_points
  intro i
  change proj C t (incl C t (basis p i)) = mask p (usable t) (basis p i)
  rw [proj,ContinuousLinearMap.comp_apply,(included C _ _).fixed,incl,
    ContinuousLinearMap.comp_apply,Cut.mask_basis]
  split
  · rename_i h
    rw [extend_basis,extend_apply,show C.project (C.lift (unit p i)) = _ from
      C.project_lift t _ _ (is_block.mpr (piece_unit p _ h le_rfl)),include_single]
  rw [map_zero,map_zero]

lemma project_delta (t : ℕ) (i : B) : (proj C t).comp (delta c t ∅ i) = 0 := by
  apply eq_points
  intro x
  change proj C t (delta c t ∅ i (basis p x)) = 0
  rw [delta,ContinuousLinearMap.comp_apply,Cut.mask_basis]
  split
  · rename_i h
    have he : Live (valid t ∅) (Raw.Dy c i (basis p x)) := by
      simpa only [erase_insert (notMem_empty i)] using
        dy_live c (M:=insert i ∅) (mem_insert_self _ _) _ (Cut.live_basis p h)
    rw [proj,ContinuousLinearMap.comp_apply,he.fixed,dy_point,extend_apply,
      C.project_dy t i _ _ (piece_unit p _ h le_rfl),include_zero]
  rw [map_zero,map_zero]

lemma project_dx {x : rawSpace p B} (hx : Live (valid t ∅) x) (j : Option B) :
    proj C t (Raw.Dx c j x) = Fruit.Rank.Tate.extend (column F.a 1 j) (proj C t x) := by
  let G := Fruit.Rank.Tate.extend (column F.a (1:padicValSubring p) j)
  have he (z : Key B) (hz : valid t ∅ z) :
      ((proj C t).comp (Raw.Dx c j)) (basis p z) = (G.comp (proj C t)) (basis p z) := by
    have h := Cut.live_basis p hz
    simp only [ContinuousLinearMap.comp_apply,proj,(dx_live c j _ h).fixed,h.fixed,G]
    rw [dx_point,extend_apply,extend_basis,extend_apply]
    exact congrArg includeFinite (C.project_dx t j _ _ (piece_unit p _ hz le_rfl))
  exact Cut.on_live he x hx

lemma project_times {x : rawSpace p B} (hx : Live (valid (t+1) ∅) x)
    (j : Option (Option B)) :
    proj C t (Raw.along p (Raw.raiseX j) x) = Fruit.Rank.Tate.extend (lineMult F j) (proj C (t+1) x) := by
  let G := Fruit.Rank.Tate.extend (lineMult F j)
  have he (z : Key B) (hz : valid (t+1) ∅ z) :
      ((proj C t).comp (Raw.along p (Raw.raiseX j))) (basis p z) =
        (G.comp (proj C (t+1))) (basis p z) := by
    have h := Cut.live_basis p hz
    simp only [ContinuousLinearMap.comp_apply,proj,(times_live j _ h).fixed,h.fixed,G]
    rw [times_point,extend_apply,extend_basis,extend_apply]
    exact congrArg includeFinite (C.project_times t j _ _ (piece_unit p _ hz le_rfl))
  exact Cut.on_live he x hx

end Fruit.Float
end

open Finset Dwork TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Float

open Fiber.Row Rank.Tate Rank.Chart
open Rank.Line (Index usable indexWeight block column)
open Cut (Live mask masked piece piece_unit piece_live unit)

variable {p t n : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {M : Finset B} {i : B} {c : Coeff B (Bar p)}
variable {F : Frame B (padicValSubring p)} (C : Chart F c)

lemma hom_unit {x : Key B} (hx : valid t M x) :
    hom C t M i (basis p x) = includeFinite (C.H t M i (unit p x)) := by
  rw [hom,ContinuousLinearMap.comp_apply,(Cut.live_basis p hx).fixed,extend_basis]

lemma hom_live (hi : i ∉ M) (x : rawSpace p B) :
    Live (valid t (insert i M)) (hom C t M i x) :=
  Cut.extend_live (w:=Raw.height M) (g:=Raw.height (insert i M))
    (P:=valid t M) (A:=C.H t M i)
    (fun z hz => C.H_mem t M i hi _ _ (piece_unit p _ hz le_rfl)) _ (masked _ _)

lemma delta_on {x : rawSpace p B} (hx : Live (valid t (insert i M)) x) :
    delta c t M i x = Raw.Dy c i x := by
  rw [delta,ContinuousLinearMap.comp_apply,hx.fixed]

lemma hom_on {x : rawSpace p B} (hx : Live (valid t M) x) :
    hom C t M i x = Fruit.Rank.Tate.extend (C.H t M i) x := by
  rw [hom,ContinuousLinearMap.comp_apply,hx.fixed]

lemma hd_entry {x : Key B} (hi : i ∈ M) (hx : valid t M x) :
    (hom C t (M.erase i) i * delta c t (M.erase i) i) (basis p x) =
    includeFinite (C.H t (M.erase i) i (dy (liftCoeff c) i (unit p x))) := by
  have he : Live (valid t (insert i (M.erase i))) (basis p x) := by
    rw [insert_erase hi]
    exact Cut.live_basis p hx
  change hom C t (M.erase i) i (delta c t (M.erase i) i (basis p x)) = _
  rw [delta_on he,hom_on C (dy_live c hi _ (Cut.live_basis p hx)),
    dy_point,extend_apply]

lemma dh_entry {x : Key B} (hi : i ∉ M) (hx : valid t M x) :
    (delta c t M i * hom C t M i) (basis p x) =
    includeFinite (dy (liftCoeff c) i (C.H t M i (unit p x))) := by
  have he : Raw.Dy c i = Fruit.Rank.Tate.extend (dy (liftCoeff c) i) := by
    apply eq_points
    intro z
    change Raw.Dy c i (basis p z) = Fruit.Rank.Tate.extend (dy (liftCoeff c) i) (basis p z)
    rw [dy_point,extend_basis]
  change delta c t M i (hom C t M i (basis p x)) = _
  rw [delta_on (hom_live C hi _),he,hom_unit C hx,extend_apply]

lemma top_entry {x : Key B} (hx : valid t ∅ x) :
    ((incl C t).comp (proj C t)) (basis p x) =
      includeFinite (C.lift (C.project (unit p x))) := by
  rw [ContinuousLinearMap.comp_apply,incl,ContinuousLinearMap.comp_apply,(projected C t _).fixed,
    proj,ContinuousLinearMap.comp_apply,(Cut.live_basis p hx).fixed,extend_basis,extend_apply]

def splitSum (t : ℕ) (M : Finset B) : Raw.Op p (Key B) :=
  (if M = ∅ then (incl C t).comp (proj C t) else 0) +
    ((∑ i ∈ M, hom C t (M.erase i) i * delta c t (M.erase i) i) +
      ∑ i ∈ Mᶜ, delta c t M i * hom C t M i)

set_option maxHeartbeats 1000000 in
lemma split_in {x : Key B} (hx : valid t M x) : splitSum C t M (basis p x) = basis p x := by
  have h := C.homotopy t M (Raw.height M x) (unit p x) (piece_unit p _ hx le_rfl)
  have hh := congrArg (includeFinite (p:=p)) h
  rw [include_single,include_add,include_add,Cut.include_sum,Cut.include_sum,add_assoc] at hh
  have hs : (if M = ∅ then (incl C t).comp (proj C t) else 0) (basis p x) =
      includeFinite (if M = ∅ then C.lift (C.project (unit p x)) else 0) := by
    split
    · subst M
      exact top_entry C hx
    exact include_zero.symm
  rw [splitSum,ContinuousLinearMap.add_apply,hs,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply]
  refine Eq.trans ?_ hh.symm
  refine congrArg (_ + ·) (congrArg₂ (· + ·) (sum_congr rfl fun _ hi => hd_entry C hi hx) ?_)
  exact sum_congr rfl fun _ hi => dh_entry C (mem_compl.mp hi) hx

set_option maxHeartbeats 1000000 in
lemma split_out {x : Key B} (hx : ¬valid t M x) : splitSum C t M (basis p x) = 0 := by
  have hz : mask p (valid t M) (basis p x) = 0 :=
    (Cut.mask_basis p _ _).trans (ite_eq_right hx)
  have hs : (if M = ∅ then (incl C t).comp (proj C t) else 0) (basis p x) = 0 := by
    split
    · subst M
      rw [proj,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hz,map_zero,map_zero]
    rfl
  rw [splitSum,ContinuousLinearMap.add_apply,hs,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply,zero_add]
  rw [sum_eq_zero, sum_eq_zero, add_zero]
  · intro i _
    change delta c t M i (hom C t M i (basis p x)) = 0
    rw [hom,ContinuousLinearMap.comp_apply,hz,map_zero,map_zero]
  intro i hi
  change hom C t (M.erase i) i (delta c t (M.erase i) i (basis p x)) = 0
  rw [delta,ContinuousLinearMap.comp_apply,insert_erase hi,hz,map_zero,map_zero]

def retract (t : ℕ) : RowEuler.Retraction p B (Key B) (Index B) where
  R M := mask p (valid t M)
  D := delta c t
  H := hom C t
  project := proj C t
  lift := incl C t
  kill := project_delta C t
  split M := by
    apply eq_points
    intro x
    change mask p (valid t M) (basis p x) = splitSum C t M (basis p x)
    rw [Cut.mask_basis]
    split
    · exact (split_in C ‹_›).symm
    exact (split_out C ‹_›).symm

end Fruit.Float
end

open Finset Dwork Equiv TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Float
open Fiber.Row Rank.Tate Rank.Chart
open Rank.Line (Index usable indexWeight column)
open Cut (Live mask masked)

variable {p t n Q : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {c c' c'' : Coeff B (Bar p)} {F F' F'' : Frame B (padicValSubring p)}
variable {U V : Raw.Family p B (Option B)} {a : Option B → ℕ} {π : Perm (Option B)}

lemma dye {M : Finset B} {i : B} (hi : i ∉ M) (h : Raw.Branch c c' t π Q a U)
    (x : rawSpace p B) (hx : Live (valid t (insert i M)) x) :
    U M (Raw.Dy c i x) = Raw.Dy c' i (U (insert i M) x) := by
  have he := h.y (insert i M) i (mem_insert_self _ _) x hx
  convert he using 3
  ext j
  by_cases hj : j=i <;> simp [hj,hi]

variable (C : Chart F c) (D : Chart F' c')

def reduce (t : ℕ) (U : Raw.Family p B (Option B)) : Raw.Op p (Index B) :=
  (proj D t).comp ((U ∅).comp (incl C t))

lemma reduce_val (t : ℕ) (U : Raw.Family p B (Option B)) (x : quotient p B) :
    reduce C D t U x = proj D t (U ∅ (incl C t x)) := rfl

lemma reduce_range (t : ℕ) (U : Raw.Family p B (Option B)) (x : quotient p B) :
    Live (usable t) (reduce C D t U x) := projected D t _

lemma reduce_selector (t : ℕ) (U : Raw.Family p B (Option B)) (x : quotient p B) :
    reduce C D t U (mask p (usable t) x) = reduce C D t U x := by
  rw [reduce_val,reduce_val,incl,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,(masked _ _).fixed]

lemma nuclear (h : Raw.Active t U) : IsNuclear (reduce C D t U) :=
  ((h.nuclear ∅).comp_right _).comp_left _

lemma reduce_travel (h : Raw.Active t U)
    (hu : Travel (Raw.rate p) (Raw.height ∅) (U ∅)) :
    Travel (Raw.rate p) indexWeight (reduce C D t U) := by
  have hr := (Raw.rate_pos p).le
  have hs := (Raw.rate_lt_one p).le
  have hl : ‖incl C t‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (norm_extend _) (norm_nonneg _) (norm_extend _))
  have hw := Cut.travel_extend (project_unit D t) hr hs (hu.pre hr _ hl)
    (fun x => h.range ∅ (incl C t x))
  have he : reduce C D t U = (Fruit.Rank.Tate.extend D.project).comp ((U ∅).comp (incl C t)) := by
    apply ContinuousLinearMap.ext
    intro x
    have hv : Live (valid t ∅) (U ∅ (incl C t x)) := h.range ∅ _
    rw [reduce_val,proj,ContinuousLinearMap.comp_apply,hv.fixed]
    rfl
  rw [he]
  exact hw

lemma on_boundary (h : Raw.Branch c c' t π Q a U) (i : B) (x : rawSpace p B)
    (hx : Live (valid t (insert i ∅)) x) :
    proj D t (U ∅ (Raw.Dy c i x)) = 0 := by
  rw [dye (notMem_empty _) h _ hx]
  have hu : Live (valid t (insert i ∅)) (U (insert i ∅) x) := h.stable _ _ hx
  rw [← delta_on hu]
  exact DFunLike.congr_fun (project_delta D t i) _

lemma resolution (t : ℕ) (x : rawSpace p B) (hx : Live (valid t ∅) x) :
    x = incl C t (proj C t x) + ∑ i, Raw.Dy c i (hom C t ∅ i x) := by
  have he := DFunLike.congr_fun ((retract C t).split ∅) x
  change mask p (valid t ∅) x = splitSum C t ∅ x at he
  rw [hx.fixed,splitSum] at he
  simp only [ite_true,sum_empty,compl_empty,zero_add,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.mul_apply] at he
  refine he.trans (congrArg (_ + ·) (sum_congr rfl fun i _ => ?_))
  exact delta_on (hom_live C (notMem_empty _) _)

theorem reduce_project (h : Raw.Branch c c' t π Q a U) (x : rawSpace p B)
    (hx : Live (valid t ∅) x) :
    reduce C D t U (proj C t x) = proj D t (U ∅ x) := by
  have he (i : B) : proj D t (U ∅ (Raw.Dy c i (hom C t ∅ i x))) = 0 :=
    on_boundary D h i _ (hom_live C (notMem_empty _) _)
  conv_rhs => rw [resolution C t x hx,map_add,map_add,map_sum,map_sum]
  simp only [he,sum_const_zero,add_zero]
  rfl

theorem reduce_column (h : Raw.Branch c c' t π Q a U) (j : Option B) (x : quotient p B)
    (hx : Live (usable t) x) :
    reduce C D t U (Fruit.Rank.Tate.extend (column F.a 1 j) x) =
      (Q:ℂ_[p]) • Fruit.Rank.Tate.extend (column F'.a 1 (π j)) (reduce C D t U x) +
        (a j:ℂ_[p]) • reduce C D t U x := by
  have hx' := included C t x
  have he : proj C t (incl C t x) = x :=
    (DFunLike.congr_fun (projected_incl C t) x).trans hx.fixed
  have hf := project_dx C hx' j
  rw [he] at hf
  rw [← hf,reduce_project C D h _ (dx_live _ j _ hx'),h.x _ _ _ hx',map_add,map_smul,
    map_smul,project_dx D (h.stable _ _ hx') (π j)]
  rfl

theorem reduce_comp (E : Chart F'' c'') (h₁ : Raw.Branch c c' t π Q a U)
    {τ : Perm (Option B)} {P : ℕ} {a' : Option B → ℕ}
    (h₂ : Raw.Branch c' c'' t τ P a' V) :
    reduce C E t (fun M => (V M).comp (U M)) = (reduce D E t V).comp (reduce C D t U) := by
  apply ContinuousLinearMap.ext
  intro x
  exact (reduce_project D E h₂ _ (h₁.stable _ _ (included C t x))).symm

theorem acts (h : Raw.Branch c c t π Q a U) (hu : Raw.Active t U) :
    (retract C t).Acts U := by
  refine ⟨fun M => Cut.supported_left (Q:=valid t M) (F:=U M) (fun x => hu.range M x),
    fun M => Cut.supported (P:=valid t M) (F:=U M) (hu.input M),?_⟩
  intro M i hi
  apply ContinuousLinearMap.ext
  intro x
  have hv : Live (valid t (insert i M)) (U (insert i M) x) := hu.range _ _
  have he : U (insert i M) (mask p (valid t (insert i M)) x) = U (insert i M) x :=
    DFunLike.congr_fun (Cut.supported (P:=valid t (insert i M)) (F:=U (insert i M))
      (hu.input (insert i M))) x
  change delta c t M i (U (insert i M) x) = U M (delta c t M i x)
  rw [delta_on hv,delta,ContinuousLinearMap.comp_apply,dye hi h _ (masked _ _),he]

theorem trace (h : Raw.Branch c c t π Q a U) (hu : Raw.Active t U) (hn : 1 ≤ n) :
    (∑ M, (-1:ℂ_[p])^M.card * nuclearTrace (U M ^ n)) =
      nuclearTrace (reduce C C t U ^ n) :=
  (acts C h hu).trace_power hu.nuclear hn

end Fruit.Float
end

open Finset Dwork Equiv TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Raw

variable {p t : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]
variable {π : Perm J} {c c' : B → Option J → Bar p} {a : J → ℕ}

lemma close_raise (p : ℕ) [Fact p.Prime] (π : Perm J)
    (j : Option J) (v : Space p (Index B J)) :
    close p π (along p (raiseX j) v) =
      along p (raiseX (Option.map π j)) (close p π v) := by
  let E : Op p (Index B J) := close p π
  let L (i : Option J) : Op p (Index B J) := along p (raiseX i)
  have he : E.comp (L j) = (L (Option.map π j)).comp E := by
    apply eq_points
    intro x
    change close p π (along p (raiseX j) (basis p x)) =
      along p (raiseX (Option.map π j)) (close p π (basis p x))
    rw [along_basis,close_basis,close_basis,along_basis,roll_raise]
  exact DFunLike.congr_fun he v

lemma close_one (p : ℕ) [Fact p.Prime] (v : Space p (Index B J)) : close p 1 v = v := by
  apply WeightedC0.ext
  intro x
  rw [close_val]
  rfl

lemma raise_zero (v : Space p (Index B J)) : along p (raiseX none) v = v := by
  have he : (along p (raiseX none) : Op p (Index B J)) = 1 := by
    apply eq_points
    intro x
    change along p (raiseX none) (basis p x) = basis p x
    rw [along_basis,raise_none]
  rw [he]
  rfl

def link (hp : 5 ≤ p) (π : Perm J) (c : B → Option J → Bar p) (t : ℕ) (a : J → ℕ) :
    Family p B J :=
  fun M => (close p π).comp (operator hp c t M a)

theorem link_branch (hp : 5 ≤ p) (h : Twist π (powerUp c) c')
    (ha : ∀ j, a j < p) (ht : permits p t a) :
    Branch c c' t π p a (link hp π c t a) := by
  have he := (step_branch hp c ha ht).comp (close_branch h t)
  simp only [mul_one,mul_zero,add_zero] at he
  exact he

lemma link_active (hp : 5 ≤ p) (h : Twist π (powerUp c) c')
    (t : ℕ) (a : J → ℕ) : Active t (link hp π c t a) :=
  (step_active hp c t a).then_branch (close_branch h t)

lemma link_travel (hp : 5 ≤ p) (π : Perm J) (c : B → Option J → Bar p)
    (t : ℕ) (a : J → ℕ) (M : Finset B) :
    Rank.Tate.Travel (rate p) (height M) (link hp π c t a M) := by
  intro x y
  change ‖close p π (operator hp c t M a (basis p x)) y‖ ≤ _
  rw [close_val,op_basis]
  exact entry_bound hp c t M a _ _

lemma twist_id (c : B → Option J → Bar p) : Twist 1 c c := by
  rintro i (_|j) <;> rfl

end Fruit.Raw

namespace Fruit.Float
open Fiber.Row Rank.Tate Rank.Chart
open Rank.Line (Index usable indexWeight column)
open Cut (Live mask)

variable {p t : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {π : Perm (Option B)} {c c' : Coeff B (Bar p)}
variable {F F' : Frame B (padicValSubring p)} {a : Option B → ℕ}

variable (hp : 5 ≤ p) (C : Chart F c) (D : Chart F' c')

def turn (π : Perm (Option B)) (t : ℕ) (a : Option B → ℕ) :=
  reduce C D t (Raw.link hp π c t a)

lemma turn_travel (h : Raw.Twist π (Raw.powerUp c) c') (t : ℕ) (a : Option B → ℕ) :
    Travel (Raw.rate p) indexWeight (turn hp C D π t a) :=
  reduce_travel C D (Raw.link_active hp h t a) (Raw.link_travel hp π c t a ∅)

lemma turn_dx (h : Raw.Twist π (Raw.powerUp c) c') (ha : ∀ j, a j < p)
    (ht : Raw.permits p t a) (j : Option B) (x : quotient p B) (hx : Live (usable t) x) :
    turn hp C D π t a (Fruit.Rank.Tate.extend (column F.a 1 j) x) =
      (p:ℂ_[p]) • Fruit.Rank.Tate.extend (column F'.a 1 (π j)) (turn hp C D π t a x) +
        (a j:ℂ_[p]) • turn hp C D π t a x :=
  reduce_column C D (Raw.link_branch hp h ha ht) j x hx

lemma project_included (x : quotient p B) (hx : Live (usable t) x) :
    proj C t (incl C t x) = x :=
  (DFunLike.congr_fun (projected_incl C t) x).trans hx.fixed

lemma turn_raw (h : Raw.Twist π (Raw.powerUp c) c') (ha : ∀ j, a j < p)
    (ht : Raw.permits p t a) (j : Option (Option B)) (x : quotient p B)
    (hx : Live (usable (t+1)) x) :
    turn hp C D π t a (Fruit.Rank.Tate.extend (lineMult F j) x) =
      proj D t (Raw.close p π (Raw.operator hp c t ∅ a
        (Raw.along p (Raw.raiseX j) (incl C (t+1) x)))) := by
  have he := project_times C (included C (t+1) x) j
  rw [project_included C x hx] at he
  rw [← he,turn,reduce_project C D (Raw.link_branch hp h ha ht) _
    (times_live j _ (included C (t+1) x))]
  rfl

lemma turn_zero (h : Raw.Twist π (Raw.powerUp c) c') (ha : ∀ j, a j < p)
    (ht : Raw.permits p t a) (x : quotient p B) (hx : Live (usable (t+1)) x) :
    turn hp C D π t a x = proj D t (Raw.close p π
      (Raw.operator hp c t ∅ a (incl C (t+1) x))) := by
  have he := turn_raw hp C D h ha ht none x hx
  rw [Raw.raise_zero] at he
  have hx' : Fruit.Rank.Tate.extend (lineMult F none) x = x := by
    change Fruit.Rank.Tate.extend (LinearMap.id : Lattice p (Index B) →ₗ[padicValSubring p] Lattice p (Index B)) x = x
    rw [extend_id]
    rfl
  rwa [hx'] at he

theorem turn_no_carry (h : Raw.Twist π (Raw.powerUp c) c') (ha : ∀ j, a j < p)
    (ht : Raw.permits p t a) (j : Option B) (hj : a j + 1 < p)
    (x : quotient p B) (hx : Live (usable (t+1)) x) :
    turn hp C D π t (Raw.up a j) (Fruit.Rank.Tate.extend (lineMult F (some j)) x) = turn hp C D π t a x := by
  have ha' (i) : Raw.up a j i < p := by
    by_cases he : i=j
    · simpa [Raw.up,he] using hj
    simpa [Raw.up,he] using ha i
  rw [turn_raw hp C D h ha' (ht.up j) (some j) x hx,turn_zero hp C D h ha ht x hx]
  rw [Raw.chain_up hp ht c j _ (included C (t+1) x)]

theorem turn_carry_zero (h : Raw.Twist π (Raw.powerUp c) c') (ha : ∀ j, a j < p)
    (ht : Raw.permits p (t+1) a)
    (x : quotient p B) (hx : Live (usable (t+1)) x) :
    turn hp C D π t a x = turn hp C D π (t+1) a x := by
  rw [turn_zero hp C D h ha ht.lower x hx,Raw.chain_zero hp ht c _ (included C (t+1) x)]
  have hh := (Raw.link_active hp h (t+1) a).range ∅ (incl C (t+1) x)
  have h' : Raw.lives t ∅ (Raw.link hp π c (t+1) a ∅ (incl C (t+1) x)) := by
    intro z hz
    exact hh _ fun he => hz ⟨he.1,le_trans (Nat.add_le_add_left (Nat.le_succ _) _) he.2⟩
  let z := Raw.link hp π c (t+1) a ∅ (incl C (t+1) x)
  have he : Live (valid t ∅) z := h'
  have hf : Live (valid (t+1) ∅) z := hh
  change proj D t z = proj D (t+1) z
  rw [proj,proj,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he.fixed,hf.fixed]

theorem turn_carry (h : Raw.Twist π (Raw.powerUp c) c') (ha : ∀ j, a j < p)
    (ht : Raw.permits p (t+1) a) (j : Option B) (hj : a j = p-1)
    (x : quotient p B) (hx : Live (usable (t+1)) x) :
    turn hp C D π t (Raw.reset a j) (Fruit.Rank.Tate.extend (lineMult F (some j)) x) =
      Fruit.Rank.Tate.extend (lineMult F' (some (π j))) (turn hp C D π (t+1) a x) := by
  have ha' (i) : Raw.reset a j i < p := by
    unfold Raw.reset
    split
    · omega
    exact ha _
  have hh : Live (valid (t+1) ∅) (Raw.close p π
      (Raw.operator hp c (t+1) ∅ a (incl C (t+1) x))) :=
    (Raw.link_active hp h (t+1) a).range ∅ (incl C (t+1) x)
  rw [turn_raw hp C D h ha' (ht.reset hj) (some j) x hx]
  rw [Raw.chain_hit hp ht c hj _ (included C (t+1) x),Raw.close_raise,project_times D hh]
  rfl

end Fruit.Float
end
end

/- Labels -/
section
open Finset Dwork Equiv TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Grid
open Descent Table Fibre LinearTheta

variable {p b : ℕ} [Fact p.Prime] [NeZero b]
variable {A B J K : Type} [Fintype A] [Fintype B] [Fintype J] [Fintype K]
variable (σ : Perm A) (τ : Perm J) (e : J ≃ K)
variable {β : J → Bar p} {c : A → B → Option J → Bar p}

lemma general_blocks (hp : 5 ≤ p) (h : follows σ τ (p^b) c) (β : J → Bar p) :
    (∑ x : Pts σ τ b β, ∑ y : B → V σ p b, block σ b c x.val y) =
      (satisfying σ τ b β c).card * (scale A B (p^b) : ℂ_[p]) := by
  obtain ⟨ι⟩ := PhasePath.cp_equiv p
  apply ι.injective
  simp only [map_sum,block_eq σ τ hp h,map_mul,map_natCast]
  exact Marked.sum_table σ τ h β ι

theorem general_expansion (hp : 5 ≤ p) (h : follows σ τ (p^b) c) (β : J → Bar p) :
    HasSum (fun k : Terms b A B J =>
      coeff c k * torusSum σ τ b β (colW p k) * affineSum (p:=p) σ b (affW p k))
      ((satisfying σ τ b β c).card * (scale A B (p^b):ℂ_[p])) := by
  rw [← general_blocks σ τ hp h β]
  exact block_expansion σ τ c hp β

def rename (e : J ≃ K) (c : A → B → Option J → Bar p) :=
  fun i l j => c i l (Option.map e.symm j)

def relabelled (β : J → Bar p) :
    Pts σ τ b β ≃ Pts σ (e.permCongr τ) b (β ∘ e.symm) where
  toFun x := ⟨fun i j => x.val i (e.symm j),by
    refine ⟨fun i j => ?_, fun j => x.property.prod _⟩
    simp only [permCongr_apply,symm_apply_apply]
    exact x.property.move _ _⟩
  invFun y := ⟨fun i j => y.val i (e j),by
    refine ⟨fun i j => ?_, fun j => ?_⟩
    · simpa only [permCongr_apply,symm_apply_apply] using y.property.move i (e j)
    simpa only [Function.comp_apply,symm_apply_apply] using y.property.prod (e j)⟩
  left_inv x := Subtype.ext (funext fun i => funext fun j => by simp)
  right_inv y := Subtype.ext (funext fun i => funext fun j => by simp)

lemma satisfying_rename (c : A → B → Option J → Bar p) (β : J → Bar p) :
    (satisfying σ (e.permCongr τ) b (β ∘ e.symm) (rename e c)).card =
      (satisfying σ τ b β c).card := by
  symm
  apply card_equiv (relabelled (b:=b) σ τ e β)
  intro x
  simp only [satisfying,mem_filter,mem_univ,true_and]
  have he (l : B) (i : A) :
      Table.evalLine (rename e c) ((relabelled σ τ e β x).val) l i =
        Table.evalLine c x.val l i := by
    simp only [Table.evalLine,rename,relabelled,Equiv.coe_fn_mk,Option.map_none,Option.map_some]
    exact congrArg (_ + ·) (Equiv.sum_comp e.symm (fun j => c i l (some j) * x.val i j))
  simp only [vanishes,he]

lemma follows_rename (h : follows σ τ (p^b) c) :
    follows σ (e.permCongr τ) (p^b) (rename e c) := by
  rintro i l (_|j)
  · exact h i l none
  simpa only [rename,Option.map_some,permCongr_apply,symm_apply_apply] using h i l (some (e.symm j))

lemma invariant_rename (ht : invariant τ (p^b) β) :
    invariant (e.permCongr τ) (p^b) (β ∘ e.symm) := by
  intro j
  simp only [Function.comp_apply,permCongr_apply,symm_apply_apply,ht _]

variable [Nonempty A] [DecidableEq A] [DecidableEq J] [DecidableEq K]

set_option maxHeartbeats 900000 in
theorem general_circle (hp : 5 ≤ p) (h : follows σ τ (p^b) c)
    (ht : invariant τ (p^b) β) (hβ : ∀ j, β j ≠ 0) :
    circle σ τ b c β =
      Silent.orientation σ τ ℂ_[p] * ySign A B σ ℂ_[p] * (satisfying σ τ b β c).card := by
  have hq := scale_ne p b A B
  have hc := pts_ne σ τ ht hβ
  have hd : ratio σ τ p b =
      Silent.orientation σ τ ℂ_[p] * Fintype.card (Pts σ τ b β) :=
    Silent.det_ratio σ τ ht hβ
  have hs : HasSum (diagTerm (b:=b) σ τ c β)
      ((Fintype.card (Pts σ τ b β):ℂ_[p])⁻¹ * (ySign A B σ ℂ_[p] *
        ((satisfying σ τ b β c).card * (scale A B (p^b):ℂ_[p])))) := by
    refine (((general_expansion σ τ hp h β).mul_left _).mul_left _).congr_fun fun k => ?_
    rw [← diag_eq σ τ ht hβ,inv_mul_cancel_left₀ hc]
  rw [circle,independent,hd,hs.tsum_eq]
  field_simp

theorem rename_circle (hp : 5 ≤ p) (h : follows σ τ (p^b) c)
    (ht : invariant τ (p^b) β) (hβ : ∀ j, β j ≠ 0) :
    circle σ (e.permCongr τ) b (rename e c) (β ∘ e.symm) = circle σ τ b c β := by
  rw [general_circle σ τ hp h ht hβ,general_circle σ _ hp (follows_rename σ τ e h)
    (invariant_rename τ e ht) (fun j => hβ _),satisfying_rename]
  simp only [Silent.orientation,Perm.sign_permCongr,Fintype.card_congr e]

end Fruit.Grid

namespace Fruit.Pivot
open Rank.Chart Rank.Line Descent Table Fibre

variable {p b a r d : ℕ} [Fact p.Prime] [NeZero b]
variable {α β : Fin (a+1) → Bar p} {τ : Perm (Fin (a+1))}

def frame (hi : Function.Injective α) (k : ℕ) : Frame (Fin a) (O p) :=
  Frame.ofMinor (lifted α k) (fun i j => (lifted α k)⁻¹ i j) (unitSlope hi k) (extra α k)
    (by
      intro i j
      exact (right_inv hi k i j).trans (by by_cases he : i=j <;> simp [he]))
    (by
      intro i j
      exact (left_inv hi k i j).trans (by by_cases he : i=j <;> simp [he]))

def site (α : Fin (a+1) → Bar p) (i : Fin a) (j : Option (Option (Fin a))) :=
  Marked.matrix α i (Option.map (finSuccEquiv a).symm j)

def slice (α : Fin (a+1) → Bar p) (k : ℕ) (i : Fin a) (j : Option (Option (Fin a))) :=
  tc (site α i j ^ p^k)

lemma frame_node (hi : Function.Injective α) (k : ℕ) : Nodes (frame hi k).a :=
  ⟨node_unit hi k,fun i j => node_diff_unit hi k⟩

lemma frame_pivot (hi : Function.Injective α) (k : ℕ) (i j : Fin a) :
    (frame hi k).P i j * ↑(((frame hi k).s j)⁻¹) = slice α k i (some (some j)) :=
  rescale hi k i j

lemma frame_star (hi : Function.Injective α) (k : ℕ) (i : Fin a) :
    -(∑ j, (frame hi k).P i j) = slice α k i (some none) := star_eq hi k i

lemma frame_extra (hi : Function.Injective α) (k : ℕ) (i : Fin a) :
    (∑ j, (frame hi k).P i j * (frame hi k).a j) = slice α k i none := extra_eq hi k i

theorem chart_match (hi : Function.Injective α) (k : ℕ) :
    Fiber.Row.matchesFrame (frame hi k) (slice α k) :=
  ⟨frame_pivot hi k,frame_star hi k,frame_extra hi k⟩

def rotate (τ : Perm (Fin (a+1))) := (finSuccEquiv a).permCongr τ

lemma rotate_pow (τ : Perm (Fin (a+1))) (j : ℕ) :
    rotate (τ^j) = (rotate τ)^j := by
  induction j with
  | zero => ext i; simp [rotate,permCongr_apply]
  | succ j ih =>
    rw [pow_succ',pow_succ',← ih]
    ext i
    simp [rotate,permCongr_apply]

lemma site_turn (hi : Function.Injective α) (ht : invariant τ (p^b) α)
    (l : Fin a) (j : Option (Option (Fin a))) :
    site α l (Option.map (rotate τ) j) = site α l j ^ p^b := by
  have h : follows (1:Perm Unit) τ (p^b) (fun _ => Marked.matrix α) :=
    fun _ => Marked.matrix_turn hi ht
  exact Grid.follows_rename _ _ (finSuccEquiv a) h () l j

def values (β : Fin (a+1) → Bar p) := β ∘ (finSuccEquiv a).symm

lemma values_turn (ht : invariant τ (p^b) β) :
    invariant (rotate τ) (p^b) (values β) := Grid.invariant_rename _ _ ht

lemma values_ne (hβ : ∀ i, β i ≠ 0) (j : Option (Fin a)) :
    values β j ≠ 0 := hβ _

def average (b r d : ℕ) [NeZero b] (τ : Perm (Option (Fin a)))
    (α β : Fin (a+1) → Bar p) :=
  (∑ σ : Perm (Fin d), ∑ ρ : Perm (Fin (r-d)), ((Perm.sign σ:ℤ):ℂ_[p]) *
    Grid.circle (Equiv.sumCongr σ ρ) τ b (fun _ => site α) (values β)) /
    (Marked.multiple r d : ℂ_[p])

theorem average_eq (hp : 5 ≤ p) (h₀ : 0 < d) (h : Marked.Based τ α β b) (r j : ℕ) [NeZero j] :
    average (b*j) r d ((rotate τ)^j) α β = Marked.projected (b*j) r d (τ^j) α β := by
  let _ : NeZero d := ⟨h₀.ne'⟩
  rw [← rotate_pow,average,Marked.projected]
  congr 1
  refine sum_congr rfl fun σ _ => sum_congr rfl fun ρ _ => congrArg (_ * ·) ?_
  have hi : follows (Equiv.sumCongr σ ρ) (τ^j) (p^(b*j)) (fun _ => Marked.matrix α) :=
    fun _ => Marked.matrix_turn h.1 (Marked.orbit_power h.2.1 _)
  exact Grid.rename_circle _ _ (finSuccEquiv a) hp hi (Marked.orbit_power h.2.2.1 _) h.2.2.2

end Fruit.Pivot
end
end

/- RankSplit -/
section
open Dwork Finset
open scoped Classical
noncomputable section
namespace Fruit.Rank.Tate

variable {R I J K : Type} [CommRing R]

def slice (R : Type) [CommRing R] (w : I → ℕ) (H : ℕ) : Submodule R (I →₀ R) :=
  Submodule.span R {x | ∃ i, w i ≤ H ∧ x = unitVec R i}

def validSlice (R : Type) [CommRing R] (w : J → ℕ) (valid : J → Prop) (H : ℕ) :
    Submodule R (J →₀ R) :=
  Submodule.span R {x | ∃ i, valid i ∧ w i ≤ H ∧ x = unitVec R i}

lemma unit_mem {w : I → ℕ} {i : I} {H : ℕ} (h : w i ≤ H) : unitVec R i ∈ slice R w H :=
  Submodule.subset_span ⟨i,h,rfl⟩

lemma valid_mem {w : J → ℕ} {v : J → Prop} {j : J} {H : ℕ} (hj : v j) (h : w j ≤ H) :
    unitVec R j ∈ validSlice R w v H := Submodule.subset_span ⟨j,hj,h,rfl⟩

lemma slice_mono {w : I → ℕ} {H N : ℕ} (hn : H ≤ N) : slice R w H ≤ slice R w N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact unit_mem (hi.trans hn)

lemma vanishes {w : I → ℕ} {H : ℕ} {x : I →₀ R} (hx : x ∈ slice R w H)
    (i : I) (hi : H < w i) : x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    have hne : i ≠ j := by rintro rfl; omega
    exact Finsupp.single_eq_of_ne hne
  | zero => rfl
  | add x y _ _ h k => rw [Finsupp.add_apply, h, k, add_zero]
  | smul a x _ h => rw [Finsupp.smul_apply, h, smul_zero]

def Filtered (w : I → ℕ) (g : J → ℕ) (A : (I →₀ R) →ₗ[R] (J →₀ R)) : Prop :=
  ∀ H, slice R w H ≤ (slice R g H).comap A

lemma filtered_of_units {w : I → ℕ} {g : J → ℕ} {A : (I →₀ R) →ₗ[R] (J →₀ R)}
    (h : ∀ i, A (unitVec R i) ∈ slice R g (w i)) : Filtered w g A := by
  intro H
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact slice_mono hi (h i)

lemma Filtered.comp {w : I → ℕ} {g : J → ℕ} {l : K → ℕ}
    {A : (I →₀ R) →ₗ[R] (J →₀ R)} {B : (J →₀ R) →ₗ[R] (K →₀ R)}
    (hb : Filtered g l B) (ha : Filtered w g A) : Filtered w l (B.comp A) :=
  fun n _ hx => hb n (ha n hx)

/- The augmentation lands in a coordinate subspace of the chosen ambient
space. Sections on the other coordinates are set to zero. -/
structure Presentation (R I J K : Type) [CommRing R] where
  source : I → ℕ
  target : J → ℕ
  rel : K → ℕ
  valid : J → Prop
  aug : (I →₀ R) →ₗ[R] (J →₀ R)
  bd : (K →₀ R) →ₗ[R] (I →₀ R)
  onto : ∀ H, (slice R source H).map aug = validSlice R target valid H
  exactAt : ∀ H, slice R source H ⊓ LinearMap.ker aug = (slice R rel H).map bd
  inj : Function.Injective bd

namespace Presentation

variable (C : Presentation R I J K)

theorem aug_mem {H : ℕ} {x : I →₀ R} (hx : x ∈ slice R C.source H) :
    C.aug x ∈ validSlice R C.target C.valid H := by
  rw [← C.onto]
  exact ⟨x,hx,rfl⟩

theorem filtered_aug : Filtered C.source C.target C.aug := by
  have hv (n : ℕ) : validSlice R C.target C.valid n ≤ slice R C.target n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,_,hi,rfl⟩
    exact unit_mem hi
  exact fun n _ hx => hv n (C.aug_mem hx)

theorem filtered_bd : Filtered C.rel C.source C.bd := by
  intro n x hx
  have h : C.bd x ∈ (slice R C.rel n).map C.bd := ⟨x,hx,rfl⟩
  rw [← C.exactAt] at h
  exact h.1

theorem zero_comp : C.aug.comp C.bd = 0 := by
  apply linear_test
  intro i
  have h : C.bd (unitVec R i) ∈ (slice R C.rel (C.rel i)).map C.bd :=
    ⟨_,unit_mem le_rfl,rfl⟩
  rw [← C.exactAt] at h
  exact LinearMap.mem_ker.mp h.2

theorem exists_section :
    ∃ B : (J →₀ R) →ₗ[R] (I →₀ R), Filtered C.target C.source B ∧
      (∀ j, C.valid j → C.aug (B (unitVec R j)) = unitVec R j) ∧
      C.aug.comp (B.comp C.aug) = C.aug := by
  have hv (j : J) : ∃ y ∈ slice R C.source (C.target j),
      C.valid j → C.aug y = unitVec R j := by
    by_cases hj : C.valid j
    · have he : unitVec R j ∈ validSlice R C.target C.valid (C.target j) := valid_mem hj le_rfl
      rw [← C.onto] at he
      obtain ⟨y,hy,h⟩ := he
      exact ⟨y,hy,fun _ => h⟩
    · exact ⟨0,Submodule.zero_mem _,fun h => (hj h).elim⟩
  choose f hf hg using hv
  let B := Finsupp.linearCombination R f
  have h (j : J) : B (unitVec R j) = f j := lc_unit _ _
  refine ⟨B,filtered_of_units (fun j => by rw [h]; exact hf j),
    fun j hj => by rw [h]; exact hg j hj,?_⟩
  have eq (n : ℕ) (x : J →₀ R) (hx : x ∈ validSlice R C.target C.valid n) :
      C.aug (B x) = x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj,_,rfl⟩ := hx
      rw [h, hg j hj]
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul r x _ hx => rw [map_smul, map_smul, hx]
  apply linear_test
  intro i
  exact eq (C.source i) _ (C.aug_mem (unit_mem le_rfl))

structure Split (C : Presentation R I J K) where
  back : (J →₀ R) →ₗ[R] (I →₀ R)
  retract : (I →₀ R) →ₗ[R] (K →₀ R)
  back_low : Filtered C.target C.source back
  retract_low : Filtered C.source C.rel retract
  section_valid : ∀ j, C.valid j → C.aug (back (unitVec R j)) = unitVec R j
  fixed : C.aug.comp (back.comp C.aug) = C.aug
  sum_id : C.bd.comp retract + back.comp C.aug = LinearMap.id
  left_id : retract.comp C.bd = LinearMap.id

theorem admits_split : Nonempty C.Split := by
  obtain ⟨B,hB,hj,hb⟩ := C.exists_section
  have hf (i : I) : ∃ z ∈ slice R C.rel (C.source i),
      C.bd z = unitVec R i - B (C.aug (unitVec R i)) := by
    have hv : unitVec R i ∈ slice R C.source (C.source i) := unit_mem le_rfl
    have hh : unitVec R i - B (C.aug (unitVec R i)) ∈
        slice R C.source (C.source i) ⊓ LinearMap.ker C.aug := by
      refine ⟨Submodule.sub_mem _ hv (hB _ (C.filtered_aug _ hv)),?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hb (unitVec R i)).symm
    rw [C.exactAt] at hh
    exact hh
  choose f hf hg using hf
  let U := Finsupp.linearCombination R f
  have hu (i : I) : U (unitVec R i) = f i := lc_unit _ _
  have he : C.bd.comp U + B.comp C.aug = LinearMap.id := by
    apply linear_test
    intro i
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hu, hg,
      sub_add_cancel, LinearMap.id_apply]
  refine ⟨⟨B,U,hB,filtered_of_units (fun i => by rw [hu]; exact hf i),hj,hb,he,?_⟩⟩
  apply LinearMap.ext
  intro x
  apply C.inj
  have hx := LinearMap.congr_fun he (C.bd x)
  have hz := LinearMap.congr_fun C.zero_comp x
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hz
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hz,
    map_zero, add_zero, LinearMap.id_apply] at hx
  exact hx

def split : C.Split := Classical.choice C.admits_split

end Presentation

variable {p : ℕ} [Fact p.Prime]

theorem Filtered.lower {w : I → ℕ} {g : J → ℕ} {A : Lattice p I →ₗ[padicValSubring p] Lattice p J}
    (h : Filtered w g A) : Lower w g A :=
  fun i j he => vanishes (show A (unitVec _ i) ∈ slice _ g (w i) from
    h _ (unit_mem le_rfl)) j he

namespace Presentation

variable (C : Presentation (padicValSubring p) I J K)

theorem completed_sum :
    (extend C.bd).comp (extend C.split.retract) + (extend C.split.back).comp (extend C.aug) =
      ContinuousLinearMap.id ℂ_[p] (Ball p I) := by
  rw [← extend_comp, ← extend_comp, ← extend_add, C.split.sum_id, extend_id]

theorem completed_left :
    (extend C.split.retract).comp (extend C.bd) = ContinuousLinearMap.id ℂ_[p] (Ball p K) := by
  rw [← extend_comp, C.split.left_id, extend_id]

theorem completed_fixed :
    (extend C.aug).comp ((extend C.split.back).comp (extend C.aug)) = extend C.aug := by
  rw [← extend_comp, ← extend_comp, C.split.fixed]

theorem completed_zero :
    (extend C.aug).comp (extend C.bd) = 0 := by
  rw [← extend_comp, C.zero_comp, extend_zero]

theorem completed_inj : Function.Injective (extend C.bd) := by
  have h : Function.LeftInverse (extend C.split.retract) (extend C.bd) :=
    fun x => DFunLike.congr_fun C.completed_left x
  exact h.injective

theorem completed_exact :
    LinearMap.ker (extend C.aug).toLinearMap = LinearMap.range (extend C.bd).toLinearMap := by
  apply le_antisymm
  · intro x hx
    change extend C.aug x = 0 at hx
    have he := DFunLike.congr_fun C.completed_sum x
    change extend C.bd (extend C.split.retract x) + extend C.split.back (extend C.aug x) = x at he
    rw [hx, map_zero, add_zero] at he
    exact ⟨_,he⟩
  · rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun C.completed_zero x

theorem closed_relations : IsClosed (Set.range (extend C.bd)) := by
  have he : Set.range (extend C.bd) = (extend C.aug) ⁻¹' {0} :=
    Set.ext fun _ => (SetLike.ext_iff.mp C.completed_exact _).symm
  rw [he]
  exact isClosed_singleton.preimage (extend C.aug).continuous

end Presentation
end Fruit.Rank.Tate
end
end

/- Stage -/
section
open Finset Equiv Dwork TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit
open Fiber.Row Rank.Line Rank.Tate

structure Stage (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] where
  coeff : Coeff B (Bar p)
  β : Option B → Bar p
  frame : Rank.Chart.Frame B (padicValSubring p)
  chart : Float.Chart frame coeff
  nodes : Nodes frame.a

namespace Stage
open Silent

variable {p n m : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S D H : Stage p B} {π τ : Perm (Option B)}

def Move (S D : Stage p B) (n : ℕ) (π : Perm (Option B)) : Prop :=
  Raw.Twist π (Raw.evolve S.coeff n) D.coeff ∧ ∀ j, D.β (π j) = S.β j ^ p^n

lemma Move.comp (h : Move S D n π) (h' : Move D H m τ) : Move S H (n+m) (τ*π) := by
  refine ⟨h.1.join h'.1,fun j => ?_⟩
  rw [Perm.mul_apply,h'.2,h.2,pow_add,pow_mul]

lemma Move.repeat (h : Move S S n π) (k : ℕ) : Move S S (n*k) (π^k) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    exact ⟨h.1.repeat 0,fun j => by simp⟩
  | succ k ih =>
    rw [Nat.mul_succ,pow_succ']
    exact ih.comp h

lemma Move.tick (h : Move S D 1 π) : Raw.Twist π (Raw.powerUp S.coeff) D.coeff := by
  intro i j
  rw [h.1,Raw.evolve,pow_one]
  rfl

def scalar (S : Stage p B) (j : Option B) : ℂ_[p] := teichLift p (S.β j)

lemma Move.scalar (h : Move S D n π) (j : Option B) :
    D.scalar (π j) = S.scalar j ^ p^n := by
  rw [Stage.scalar,Stage.scalar,h.2,teichLift_pow]

lemma scalar_le (S : Stage p B) (j : Option B) : ‖S.scalar j‖ ≤ 1 :=
  norm_teichLift_le_one _

variable (hp : 5 ≤ p) (S D : Stage p B)

def raw (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n)) :=
  Raw.cycle hp π S.coeff t (Word.digit p z) n

def act (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n)) :=
  Float.reduce S.chart D.chart t (S.raw hp n π t z)

def line (j : Option (Option B)) := Rank.Tate.extend (lineMult S.frame j)

variable {S D} {I : Finset (Option B)} {z : Option B → Fin (p^n)}

lemma act_live (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n))
    (x : Float.quotient p B) : Cut.Live (usable t) (act hp S D n π t z x) :=
  Float.reduce_range S.chart D.chart _ _ _

lemma act_nuclear (h : Move S D n π) (hn : 0 < n) (t : ℕ) (z : Option B → Fin (p^n)) :
    IsNuclear (act hp S D n π t z) :=
  Float.nuclear _ _ (Raw.cycle_active' hp h.1 _ _ hn)

theorem act_cost (h : Move S D n π) (hn : 0 < n) (t : ℕ) (z : Option B → Fin (p^n)) :
    Travel (Raw.rate p) indexWeight (act hp S D n π t z) := by
  apply Float.reduce_travel _ _ (Raw.cycle_active' hp h.1 _ _ hn)
  cases n with
  | zero => omega
  | succ n =>
    intro x y
    let f := Word.digit p z
    change ‖Raw.cycle hp π S.coeff t f (n+1) ∅ (Raw.basis p x) y‖ ≤ _
    rw [Raw.cycle,ContinuousLinearMap.comp_apply,Raw.close_val,Raw.walk_succ,
      ContinuousLinearMap.comp_apply]
    have hn' : ‖Raw.walk hp S.coeff t f n ∅‖ ≤ 1 :=
      Word.norm_compose_le _ (fun i => Raw.norm_operator hp (Raw.evolve S.coeff i) t ∅ (f i)) _
    have hx : ‖Raw.walk hp S.coeff t f n ∅ (Raw.basis p x)‖ ≤ 1 := by
      apply le_trans ((Raw.walk hp S.coeff t f n ∅).le_opNorm _)
      rw [show ‖Raw.basis p x‖ = 1 from basis_norm (p:=p) x,mul_one]
      exact hn'
    refine (Raw.op_bounds _ _ _ _ _ _ _).trans
      ((mul_le_of_le_one_right (Raw.bound_nonneg _ _ _ _) hx).trans ?_)
    rw [Raw.bound]
    split
    · exact le_rfl
    exact pow_nonneg (Raw.rate_pos p).le _

lemma raw_branch (h : Move S D n π) (hz : Word.Layer (p^n) I (Grid.digits z)) :
    Raw.Branch S.coeff D.coeff I.card π (p^n) (Grid.digits z) (raw hp S n π I.card z) :=
  Raw.cycle_digits hp h.1 hz

theorem act_var (h : Move S D n π) (hz : Word.Layer (p^n) I (Grid.digits z))
    (j : Option B) (x : Float.quotient p B) (hx : Cut.Live (usable I.card) x) :
    act hp S D n π I.card z (Rank.Tate.extend (column S.frame.a 1 j) x) =
      ((p^n:ℕ):ℂ_[p]) • Rank.Tate.extend (column D.frame.a 1 (π j)) (act hp S D n π I.card z x) +
        (Grid.digits z j:ℂ_[p]) • act hp S D n π I.card z x :=
  Float.reduce_column _ _ (raw_branch hp h hz) j x hx

theorem act_add (h : Move S D n π) (h' : Move D H m τ)
    (hz : Word.Layer (p^n) I (Grid.digits z)) {d : Option B → Fin (p^m)}
    (hd : Word.Layer (p^m) (Digits.send π I) (Grid.digits d)) :
    act hp S H (n+m) (τ*π) I.card (Digits.append p π z d) =
      (act hp D H m τ I.card d).comp (act hp S D n π I.card z) := by
  have hd' := raw_branch hp h' hd
  rw [Digits.send_card] at hd'
  rw [act,raw,Raw.cycle_add hp h.1]
  exact Float.reduce_comp _ _ _ (raw_branch hp h hz) hd'

lemma one_as_turn (t : ℕ) (z : Option B → Fin (p^1)) :
    act hp S D 1 π t z = Float.turn hp S.chart D.chart π t (Grid.digits z) := by
  have he : Word.digit p z 0 = Grid.digits z := by
    funext j
    have hi : (z j).val < p := (z j).isLt.trans_eq (pow_one _)
    rw [Word.digit,pow_zero,Nat.div_one,Nat.mod_eq_of_lt hi]
    rfl
  have hc : Raw.evolve S.coeff 0 = S.coeff := by funext i j; simp [Raw.evolve]
  unfold act raw Raw.cycle Raw.walk
  simp only [Word.compose,he,hc]
  rfl

variable {A : Type} [Fintype A] [DecidableEq A] (σ : Perm A)

def loop (S D : Stage p B) (n : ℕ) (π : Perm (Option B)) (t : ℕ) (z : Option B → Fin (p^n)) :=
  ∏ c : Cycles σ, nuclearTrace (act hp S D n π t z ^ Fintype.card (Rows σ c))

lemma loop_rows [NeZero n] (h : Move S S n π) (hz : Word.Layer (p^n) I (Grid.digits z)) :
    (∑ M : Cycles σ → Finset B, (∏ c, (-1:ℂ_[p]) ^ (M c).card) *
      ∑' x : A → Raw.Index B (Option B), ∏ i,
        matrixEntry (Word.rowOp π S.coeff I (M (cycleId σ i)) z hp) (x (σ i)) (x i)) =
      loop hp σ S S n π I.card z := by
  have hu := raw_branch hp h hz
  have ha := Raw.cycle_active' hp h.1 (Word.digit p z) I.card (NeZero.pos n)
  refine (Loops.signed_traces σ (raw hp S n π I.card z) ha.nuclear hu.norm).trans ?_
  exact prod_congr rfl fun c _ =>
    Float.trace S.chart hu ha (Fintype.card_pos_iff.mpr (cycle_nonempty σ c))

theorem independent [NeZero n] [Nonempty A] (h : Move S S n π) :
    Grid.independent σ π n (fun _ => S.coeff) S.β =
      ∑ z : Option B → Fin (p^n), ∑ I : Fiber.ColumnLayer π (p^n) (Grid.digits z),
        Fiber.columnWeight π S.scalar I * loop hp σ S S n π I.val.card z := by
  rw [Word.independent_cycles σ π S.coeff S.β n hp]
  refine sum_congr rfl fun z _ => sum_congr rfl fun I _ => ?_
  exact congrArg (fun x => Fiber.columnWeight π S.scalar I * x) (loop_rows hp σ h I.property.2)

end Stage
end Fruit
end

open Finset Dwork Equiv TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Raw

variable {p : ℕ} [Fact p.Prime] {B J : Type} [Fintype B] [Fintype J]

lemma shift_raise (i : B) (j k : Option J) (x : Index B J) :
    shift i k (raiseX j x) = raiseX j (shift i k x) := by
  exact Prod.ext rfl (funext fun _ => Nat.add_right_comm _ _ _)

lemma raise_raise (j k : Option J) (x : Index B J) :
    raiseX k (raiseX j x) = raiseX j (raiseX k x) := by
  exact Prod.ext rfl (funext fun _ => Nat.add_right_comm _ _ _)

def shiftBy (p : ℕ) [Fact p.Prime] (j : Option J) (k : J) : ℂ_[p] :=
  - ((if some k = j then 1 else 0 : ℕ):ℂ_[p])

theorem move_var (c : B → Option J → Bar p) (j : Option J) (k : J)
    (v : Space p (Index B J)) :
    along p (raiseX j) (Dx c k v) =
      Dx c k (along p (raiseX j) v) + shiftBy p j k • along p (raiseX j) v := by
  let L : Op p (Index B J) := along p (raiseX j)
  have he : L.comp (Dx c k) = (Dx c k).comp L + shiftBy p j k • L := by
    apply eq_points
    intro x
    change along p (raiseX j) (Dx c k (basis p x)) =
      Dx c k (along p (raiseX j) (basis p x)) + shiftBy p j k • along p (raiseX j) (basis p x)
    simp only [dx_pt,map_add,map_smul,map_sum,along_basis,shift_raise]
    rw [show (raiseX j x).2 k = x.2 k + if some k = j then 1 else 0 from rfl,
      Nat.cast_add,shiftBy,add_smul,neg_smul]
    abel
  exact DFunLike.congr_fun he v

lemma commute_along (j k : Option J) (v : Space p (Index B J)) :
    along p (raiseX j) (along p (raiseX k) v) =
      along p (raiseX k) (along p (raiseX j) v) := by
  let L (i : Option J) : Op p (Index B J) := along p (raiseX i)
  have he : (L j).comp (L k) = (L k).comp (L j) := by
    apply eq_points
    intro x
    simp only [ContinuousLinearMap.comp_apply,L,along_basis]
    rw [raise_raise j k]
  exact DFunLike.congr_fun he v

end Fruit.Raw

namespace Fruit.Stage

open Fiber.Row Rank.Line Rank.Tate
open Float (proj incl quotient)
open Cut (Live)

variable {p t : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable (S : Stage p B)

lemma line_apply {x : Float.rawSpace p B} (hx : Live (Float.valid (t+1) ∅) x)
    (j : Option (Option B)) :
    S.line j (proj S.chart (t+1) x) = proj S.chart t (Raw.along p (Raw.raiseX j) x) :=
  (Float.project_times S.chart hx j).symm

lemma line_base (t : ℕ) (j : Option (Option B)) (x : quotient p B)
    (hx : Live (usable (t+1)) x) :
    S.line j x = proj S.chart t (Raw.along p (Raw.raiseX j) (incl S.chart (t+1) x)) := by
  have h := S.line_apply (Float.included S.chart (t+1) x) j
  rwa [Float.project_included S.chart x hx] at h

lemma line_live (t : ℕ) (j : Option (Option B)) (x : quotient p B)
    (hx : Live (usable (t+1)) x) : Live (usable t) (S.line j x) := by
  rw [line_base S t j x hx]
  exact Float.projected _ _ _

lemma line_none (x : quotient p B) : S.line none x = x := by
  change Rank.Tate.extend (LinearMap.id : Lattice p (Index B) →ₗ[padicValSubring p] Lattice p (Index B)) x = x
  rw [extend_id]
  rfl

lemma line_comm (t : ℕ) (j k : Option (Option B)) (x : quotient p B)
    (hx : Live (usable (t+2)) x) : S.line j (S.line k x) = S.line k (S.line j x) := by
  have hy := Float.included S.chart (t+2) x
  rw [line_base S (t+1) k x hx,line_base S (t+1) j x hx,
    S.line_apply (Float.times_live k _ hy),S.line_apply (Float.times_live j _ hy),
    Raw.commute_along j k]

theorem line_var (t : ℕ) (j : Option (Option B)) (k : Option B) (x : quotient p B)
    (hx : Live (usable (t+1)) x) :
    S.line j (Rank.Tate.extend (column S.frame.a 1 k) x) =
      Rank.Tate.extend (column S.frame.a 1 k) (S.line j x) + Raw.shiftBy p j k • S.line j x := by
  let v := incl S.chart (t+1) x
  have hy := Float.included S.chart (t+1) x
  have he : proj S.chart (t+1) v = x := Float.project_included S.chart x hx
  rw [← he,← Float.project_dx S.chart hy k,
    S.line_apply (Float.dx_live _ k _ hy) j,Raw.move_var,map_add,map_smul,
    Float.project_dx S.chart (Float.times_live j _ hy) k,S.line_apply hy j]

theorem line_filtered (t n : ℕ) (j : Option (Option B))
    {x : Lattice p (Index B)} (hx : x ∈ block B (padicValSubring p) (t+1) n) :
    lineMult S.frame j x ∈ block B (padicValSubring p) t n := by
  have he : S.chart.project (S.chart.lift x) = x := S.chart.project_lift t.succ n x hx
  have hu := S.chart.lift_mem t.succ n x hx
  rw [← he,← S.chart.project_times t j n _ hu]
  apply S.chart.project_mem
  change Fiber.Row.times (padicValSubring p) j (S.chart.lift x) ∈
    Cut.piece p (Float.valid t ∅) (Raw.height ∅) n
  have h : S.chart.lift x ∈ Cut.piece p (Float.valid (t+1) ∅) (Raw.height ∅) n := hu
  generalize S.chart.lift x = v at h ⊢
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,hi,hn,rfl⟩ := hz
    change Fiber.Row.times _ j (point (padicValSubring p) i) ∈ _
    rw [Fiber.Row.times,op_point]
    exact Cut.piece_unit _ _ (hi.raised j) hn
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

end Fruit.Stage
end
end
