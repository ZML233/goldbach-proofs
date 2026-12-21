import Conjectures.MathEncyclopedia.BabaiDiameterAlternating.RotationPartOne

/-
Adapted from the proof by Matija Bucić, BabaiDiameter/Rotation.lean.
https://github.com/mbucic4/polynomial-diameter-palomar/tree/9834e442632fb44b1041533d8567e115e70bf31a
Apache License 2.0, distributed in the repository LICENSE.
https://www.apache.org/licenses/LICENSE-2.0
Mathematics by Matija Bucić, Fankang He and Filip Kučerák,
https://hexagonmath.org/2612.04299v2 (CC BY 4.0).

Modified for this contribution. Ported to Mathlib 4.36, with reorganized
modules, revised declarations and proofs, and condensed documentation.
-/
namespace BabaiDiameter

section

namespace HexRotation
open Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} {P Q : Submodule ℝ E} {B : End ℝ E}

set_option maxRecDepth 8192 in
lemma range_close (he : 0 ≤ ε)
    (h : ∀ x, ‖B (P.starProjection x) - Q.starProjection x‖ ≤ ε*‖x‖)
    {x : E} (hx : x ∈ Q) : ‖x - P.starProjection x‖ ≤ ε*‖x‖ := by
  let z := x - P.starProjection x
  have hz : P.starProjection z = 0 := by
    unfold z
    rw [map_sub,P.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _),sub_self]
  have hh := h z
  rw [hz,map_zero,zero_sub,norm_neg] at hh
  have ident : ‖z‖^2 = ⟪Q.starProjection z,x⟫ := by
    rw [Q.inner_starProjection_left_eq_right,Q.starProjection_eq_self_iff.mpr hx,
      ← real_inner_self_eq_norm_sq]
    calc
      ⟪z,z⟫ = ⟪z,x - P.starProjection x⟫ := rfl
      _ = _ := by rw [inner_sub_right,← P.inner_starProjection_left_eq_right,hz,
        inner_zero_left,sub_zero]
  change ‖z‖ ≤ _
  by_cases hc : 0 < ‖z‖
  · apply le_of_mul_le_mul_right _ hc
    rw [← sq,ident,mul_right_comm ε]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
  exact (not_lt.mp hc).trans (mul_nonneg he (norm_nonneg _))

set_option maxRecDepth 8192 in
theorem fixed_of_rank (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (h : ∀ x, ‖B (P.starProjection x) - Q.starProjection x‖ ≤ ε*‖x‖)
    (hr : finrank ℝ P ≤ finrank ℝ Q) {y : E} (hy : y ∈ P) :
    ‖B y - y‖ ≤ 4*ε*‖y‖ := by
  let f : Q →ₗ[ℝ] P := P.orthogonalProjectionOnto.toLinearMap.comp Q.subtype
  have hf (x : Q) : (f x).val = P.starProjection x.val := rfl
  have hn (x : Q) : ‖x.val‖ ≤ 2*‖(f x).val‖ := by
    have hc := range_close he h x.property
    rw [hf]
    linarith only [hc,norm_sub_norm_le x.val (P.starProjection x.val),
      mul_le_mul_of_nonneg_right he' (norm_nonneg x.val)]
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hh := hn x
    rw [hx,Submodule.coe_zero,norm_zero,mul_zero] at hh
    exact Subtype.ext (norm_le_zero_iff.mp hh)
  have hsurj : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj]
    exact (LinearMap.finrank_le_finrank_of_injective hinj).antisymm hr
  obtain ⟨x,hx⟩ := hsurj ⟨y,hy⟩
  have hp : P.starProjection x.val = y := (hf _).symm.trans (congrArg Subtype.val hx)
  have hu := hn x
  rw [hf,hp] at hu
  have hc := range_close he h x.property
  rw [hp] at hc
  have hb := h x.val
  rw [hp,Q.starProjection_eq_self_iff.mpr x.property] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ x.val _).trans
    (by linarith only [hc,hb,mul_le_mul_of_nonneg_left hu he])

end HexRotation

end

section

namespace HexRotation
open Finset Module RotationWord
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {m k n D : ℕ} {ε M : ℝ}

set_option maxRecDepth 8192 in
noncomputable def center (w : List J) (m : ℕ) : E :=
  avg m (fun i => A.shift (repeatWord w i))

set_option maxRecDepth 8192 in
lemma center_bound (w : List J) (hm : 1 ≤ m) (hM : 0 ≤ M) (hs : ∀ a, ‖A.step a‖ ≤ M) :
    ‖center A w m‖ ≤ w.length*(m:ℝ)*M := by
  refine norm_avg_le hm _ fun i hi => (A.shift_bound hs _).trans ?_
  rw [repeat_length,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hi.le) (Nat.cast_nonneg _)) hM

set_option maxRecDepth 8192 in
lemma cycle_orbit (U : Rot E) (m i : ℕ) (x : E) :
    cycle U m (orbitSum U i x) = orbitSum U i (cycle U m x) := by
  have hh (a b : ℕ) : (U^a) ((U^b) x) = (U^b) ((U^a) x) := by
    rw [← rot_mul,← rot_mul,← pow_add,← pow_add,add_comm]
  unfold orbitSum
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [cycle_apply,cycle_apply,avg,avg,map_smul,map_sum]
  exact congrArg _ (sum_congr rfl fun _ _ => hh _ _)

set_option maxRecDepth 8192 in
theorem center_small (w : List J) (hm : 1 ≤ m) (h : ‖A.shift (repeatWord w m)‖ ≤ ε) :
    ‖cycle (A.rot w) m (center A w m)‖ ≤ ε := by
  unfold center
  rw [avg_map]
  refine norm_avg_le hm _ fun i hi => ?_
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [A.shift_repeat,cycle_orbit]
  refine (norm_orbit_le _ _ _).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le)
    (norm_nonneg _)).trans ?_)
  rw [cycle_apply,avg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    mul_inv_cancel_left₀ hp.ne']
  rwa [A.shift_repeat] at h

set_option maxRecDepth 8192 in
lemma centers_comp (u v : List J) (m : ℕ) (hk : 1 ≤ k) :
    center A u m + cycle (A.rot u) m (center A v k) =
      avg m (fun i => avg k (fun j => A.shift (repeatWord u i ++ repeatWord v j))) := by
  rw [center,center,cycle_apply,avg_add]
  congr 1
  funext i
  rw [show A.rot u ^ i = A.rot (repeatWord u i) from (repeat_eval A.letter u i).symm]
  simp only [A.shift_append,← avg_const_add hk]
  simp only [avg,map_smul,map_sum]

set_option maxRecDepth 8192 in
theorem centers_swaps (hn : 2 ≤ n) (hD : n ≤ D)
    (hP : A.PowerBound (D^10) n (error D))
    (u v : List J) (hu : u.length ≤ 2*D^3) (hv : v.length ≤ 2*D^3)
    (hx : gap (A.rot u) 1 ≤ 1/10) (hy : gap (A.rot v) 1 ≤ 1/10)
    (hm : 1 ≤ m) (hm' : m ≤ n^2) (hk : 1 ≤ k) (hk' : k ≤ n^2) :
    ‖(center A u m + cycle (A.rot u) m (center A v k)) -
      (center A v k + cycle (A.rot v) k (center A u m))‖ ≤ 4*error D := by
  rw [centers_comp A u v m hk,centers_comp A v u k hm,
    avg_swap k m (fun j i => A.shift (repeatWord v j ++ repeatWord u i)),avg_sub]
  refine norm_avg_le hm _ fun i hi => ?_
  rw [avg_sub]
  exact norm_avg_le hk _ fun j hj => (affine_powers A hn hD hP u v hu hv hx hy
    (hi.le.trans hm') (hj.le.trans hk')).2

end HexRotation

end

section

namespace HexRotation
open RotationWord
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {m n H : ℕ} {δ : ℝ}

set_option maxRecDepth 8192 in
def conjugated (w s : List J) := s ++ w ++ A.invert s

set_option maxRecDepth 8192 in
lemma conjugated_length (w s : List J) :
    (conjugated A w s).length = s.length + w.length + s.length := by
  rw [conjugated,List.length_append,List.length_append,A.invert_length]

set_option maxRecDepth 8192 in
lemma conjugated_rot (w s : List J) :
    A.rot (conjugated A w s) = A.rot s * A.rot w * (A.rot s)⁻¹ := by
  rw [conjugated,A.rot_append,A.rot_append,A.rot_invert]

set_option maxRecDepth 8192 in
lemma conjugated_power (w s : List J) (i : ℕ) :
    A.rot (conjugated A w s)^i = A.rot s * (A.rot w)^i * (A.rot s)⁻¹ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,ih,conjugated_rot,pow_succ]
    simp only [mul_assoc,inv_mul_cancel_left]

set_option maxRecDepth 8192 in
lemma conjugated_gap (w s : List J) (i : ℕ) :
    gap (A.rot (conjugated A w s)^i) 1 = gap (A.rot w ^ i) 1 := by
  rw [conjugated_power,← gap_right _ _ (A.rot s),inv_mul_cancel_right,one_mul]
  simpa only [mul_one] using gap_left (A.rot s) (A.rot w ^ i) 1

set_option maxRecDepth 8192 in
lemma conjugated_swap (w s : List J) (a : J) (i : ℕ) :
    A.rot (conjugated A w s)^i * A.letter a =
      A.letter a * A.rot (conjugated A w (A.rev a::s))^i := by
  rw [conjugated_power,conjugated_power,
    show A.rot (A.rev a::s) = (A.letter a)⁻¹ * A.rot s by simp [Action.rot,A.undo],
    mul_inv_rev,inv_inv]
  simp only [mul_assoc,mul_inv_cancel_left]

set_option maxRecDepth 8192 in
lemma cycle_transport (u v : List J) (a : J)
    (h : ∀ i, A.rot u ^ i * A.letter a = A.letter a * A.rot v ^ i)
    (m : ℕ) (x : E) :
    cycle (A.rot u) m (A.letter a x) = A.letter a (cycle (A.rot v) m x) := by
  rw [cycle_apply,cycle_apply,avg,avg,map_smul,map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← rot_mul,h,rot_mul]

set_option maxRecDepth 8192 in
theorem center_transport (hn : 0 < n) (hP : A.PowerBound H n δ)
    (u v : List J) (a : J)
    (h : ∀ i, A.rot u ^ i * A.letter a = A.letter a * A.rot v ^ i)
    (hm : 1 ≤ m)
    (hu : 2*(u.length*m+1) ≤ H) (hv : 2*(v.length*m+1) ≤ H) :
    ‖center A u m + cycle (A.rot u) m (A.step a) -
      (A.step a + A.letter a (center A v m))‖ ≤ 4*δ := by
  have he : A.letter a (center A v m) =
      avg m (fun i => A.letter a (A.shift (repeatWord v i))) := by
    rw [center,avg,map_smul,map_sum,avg]
  rw [he,center,cycle_apply,avg_add,avg_const_add hm,avg_sub]
  refine norm_avg_le hm _ fun i hi => ?_
  let r := repeatWord u i ++ [a]
  let t := a :: repeatWord v i
  have hr : 2*r.length ≤ H := by
    simp only [r,List.length_append,repeat_length,List.length_cons,List.length_nil]
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi.le) _)).trans hu
  have ht : 2*t.length ≤ H := by
    simp only [t,List.length_cons,repeat_length]
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi.le) _)).trans hv
  have hc : A.close n r t := by
    have he' : A.rot r = A.rot t := by
      rw [show A.rot r = A.rot (repeatWord u i) * A.letter a by simp [r,Action.rot],
        show A.rot t = A.letter a * A.rot (repeatWord v i) by simp [t,Action.rot],
        show A.rot (repeatWord u i) = A.rot u ^ i from repeat_eval A.letter u i,
        show A.rot (repeatWord v i) = A.rot v ^ i from repeat_eval A.letter v i,h]
    rw [Action.close,he',gap_self]
    exact cutoff_pos hn
  have hh := (A.close_estimates hP (show r.length+r.length ≤ H by omega)
    (show r.length+t.length ≤ H by omega) hc).2
  unfold r t at hh
  rw [A.shift_append,Action.shift,Action.shift,Action.shift,map_zero,add_zero,
    show A.rot (repeatWord u i) = A.rot u ^ i from repeat_eval A.letter u i] at hh
  exact hh

set_option maxRecDepth 8192 in
theorem affine_transport (hn : 0 < n) (hP : A.PowerBound H n δ)
    (u v : List J) (a : J)
    (h : ∀ i, A.rot u ^ i * A.letter a = A.letter a * A.rot v ^ i)
    (hm : 1 ≤ m)
    (hu : 2*(u.length*m+1) ≤ H) (hv : 2*(v.length*m+1) ≤ H)
    (x : E) :
    ‖center A u m + cycle (A.rot u) m (A.step a + A.letter a x) -
      (A.step a + A.letter a (center A v m + cycle (A.rot v) m x))‖ ≤ 4*δ := by
  rw [map_add,map_add,cycle_transport A u v a h,← add_assoc,← add_assoc (A.step a), add_sub_add_right_eq_sub]
  exact center_transport A hn hP u v a h hm hu hv

end HexRotation

end

section

namespace Hexagon.Last
open Equiv Real WordBall LowDegree Eleven Twelve Diameter
variable {V : Type} [Fintype V] [DecidableEq V]
    {S : Finset (Perm V)} {W : ℕ} {δ c₀ : ℝ}

set_option maxRecDepth 8192 in
def ShortOrbits (S : Finset (Perm V)) (R : ℕ) {k : ℕ} (P : Tuple V k) : Prop :=
  let n := Fintype.card V
  ∃ b : ℕ, (b:ℝ) ≤ (log n)^2 ∧
    ∃ H : List (Perm V), H.length = 100000 ∧
      (∀ h ∈ H, h ∈ ball S (4*R) ∧ ∀ i, h (P i) = P i) ∧
      ∃ (r : Fin b → V) (Y : Finset V), 99*(n-k) ≤ 100*Y.card ∧
        ∀ y ∈ Y, ∃ i, (orbits H).r (r i) y

set_option maxRecDepth 8192 in
def PrefixInput (S : Finset (Perm V)) (W : ℕ) (δ c₀ : ℝ) : Prop :=
  let n := Fintype.card V
  ∀ R, W ≤ R → (n:ℝ)^δ ≤ exponent S R → ¬ Small S (12*R) →
    let T := exponent S R
    let η := (log T/log n)/100000000
    let k := ⌊(1-η)*T⌋₊
    ((ball S (9*R)).card:ℝ) < ((ball S R).card:ℝ)^(1+c₀*η) →
      ∃ P : Tuple V k, (n:ℝ)^((1-η)*k) ≤ (imagesOf S (3*R) P).card ∧ ShortOrbits S R P

end Hexagon.Last

end

section

namespace Hexagon.Observe
open Finset Equiv Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

set_option maxRecDepth 8192 in
def frob (G H : Kernel V) := ∑ b, ∑ x, ∑ z, (G x b z - H x b z)^2

set_option maxRecDepth 8192 in
def pull (H : Kernel V) (g : Perm V) : Kernel V :=
  fun x b z => H (g x) (g ∘ b) (g z)

abbrev PairOp (V : Type) := V → V → V → V → ℝ

set_option maxRecDepth 8192 in
def act (H : PairOp V) (u : V → V → ℝ) (i j : V) :=
  ∑ x, ∑ z, H i j x z * u x z

set_option maxRecDepth 8192 in
def model (a b : ℝ) : PairOp V := fun i j x z =>
  (if i = x ∧ j = z then a else 0) + (if i = z ∧ j = x then b else 0)

set_option maxRecDepth 8192 in
def defect (H : PairOp V) (a b : ℝ) :=
  ∑ i, ∑ j, ∑ x, ∑ z, (H i j x z - model a b i j x z)^2

set_option maxRecDepth 8192 in
def prefixWeight (_ : Tuple V r) := (Fintype.card (Tuple V r):ℝ)⁻¹

set_option maxRecDepth 8192 in
def Represents (G : Kernel V) (H : PairOp V) : Prop :=
  ∀ u : V → V → ℝ, (∑ i, ∑ j, act H u i j ^ 2) =
    ∑ b, (∑ x, ∑ z, u x z * G x b z)^2

structure MatrixInput (ν : Prob V) (θ a b : ℝ) (G K : (Fin r → V) → Kernel V)
    (H : Tuple V r → PairOp V) : Prop where
  entries : ∀ Y x p z, |G Y x p z| ≤ 1
  squares : ∀ Y x p, ∑ z, G Y x p z ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ
  centered : ∀ Y x p, ∑ z, K Y x p z = 0
  bounded : ∀ Y, Operator (K Y) θ
  clip : (∑ X : Tuple V r, prefixWeight X * frob (G X) (K X)) ≤
    (Fintype.card V:ℝ)^5*θ/10^27
  moved : (∑ X : Tuple V r, prefixWeight X * ν.E (fun g => frob (G X) (pull (G (g ∘ X)) g))) ≤
    (Fintype.card V:ℝ)^5*θ/10^27
  represents : ∀ X : Tuple V r, Represents (G X) (H X)
  lower : (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2
  approximation : (∑ X : Tuple V r, prefixWeight X * defect (H X) a b) ≤
    (Fintype.card V:ℝ)^5*θ/10^27

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V}

set_option maxRecDepth 8192 in
def delta (x y z : V) : ℝ := (if z = x then 1 else 0) - (if z = y then 1 else 0)

set_option maxRecDepth 8192 in
def pair (x y : V) (u : V → ℝ) (i j : V) := delta x y i * u j

set_option maxRecDepth 8192 in
lemma sum_delta (x y : V) (f : V → ℝ) : ∑ i, delta x y i * f i = f x - f y := by
  simp only [delta,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq',mem_univ,↓reduceIte]

set_option maxRecDepth 8192 in
lemma sum_pair (x y : V) (u : V → ℝ) (B : V → V → ℝ) :
    ∑ i, ∑ j, pair x y u i j * B i j =
      (∑ j, u j * B x j) - ∑ j, u j * B y j := by
  simp only [pair,mul_assoc,← mul_sum]
  exact sum_delta x y (fun i => ∑ j, u j * B i j)

set_option maxRecDepth 8192 in
lemma pair_sq (hxy : x ≠ y) (u : V → ℝ) :
    ∑ i, ∑ j, pair x y u i j ^ 2 = 2 * ∑ i, u i ^ 2 := by
  have he : ∑ i, delta x y i ^ 2 = 2 := by
    simp only [sq,sum_delta]
    norm_num [delta,hxy,hxy.symm]
  simp only [pair,mul_pow,← mul_sum,← sum_mul,he]

set_option maxRecDepth 8192 in
lemma pair_cross (x y : V) (u : V → ℝ) (he : u x = u y) :
    ∑ i, ∑ j, pair x y u i j * pair x y u j i = 0 := by
  rw [sum_pair x y u (fun i j => pair x y u j i)]
  simp only [pair,he,sub_self]

set_option maxRecDepth 8192 in
lemma act_model (a b : ℝ) (f : V → V → ℝ) (i j : V) :
    act (model a b) f i j = a*f i j + b*f j i := by
  have h (a : ℝ) (i j : V) : (∑ x, ∑ z, (if i = x ∧ j = z then a else 0)*f x z) =
      a*f i j := by
    rw [sum_eq_single i]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  unfold act model
  simp only [add_mul,sum_add_distrib]
  rw [h]
  exact congrArg (_ + ·) (by simpa only [and_comm] using h b j i)

set_option maxRecDepth 8192 in
lemma model_size (a b : ℝ) (hxy : x ≠ y) (u : V → ℝ) (he : u x = u y) :
    (∑ i, ∑ j, act (model a b) (pair x y u) i j ^ 2) =
      (a^2+b^2)*(2*∑ i, u i^2) := by
  let p := pair x y u
  have h (i j : V) : act (model a b) p i j ^ 2 =
      a^2*(p i j)^2 + b^2*(p j i)^2 + (2*a*b)*(p i j*p j i) := by
    rw [act_model]
    ring
  change (∑ i, ∑ j, act (model a b) p i j ^ 2) = _
  simp only [h,sum_add_distrib,← mul_sum]
  rw [sum_comm (f := fun i j => p j i ^ 2)]
  unfold p
  rw [pair_cross _ _ _ he,pair_sq hxy]
  ring

set_option maxRecDepth 8192 in
def vec (U : Finset V) (g : Perm V) (z : V) :=
  bit (U.map g.toEmbedding) z - (U.card:ℝ)*(Fintype.card V:ℝ)⁻¹

set_option maxRecDepth 8192 in
lemma vec_test (U : Finset V) (g : Perm V) (f : V → ℝ) :
    (∑ z, vec U g z * f z) = ∑ z ∈ U, (f (g z) - mean f) := by
  unfold vec mean
  rw [show (∑ z, (bit (U.map g.toEmbedding) z - (U.card:ℝ)*(Fintype.card V:ℝ)⁻¹)* f z) =
      (∑ z ∈ U.map g.toEmbedding, f z) -
        (U.card:ℝ)*(Fintype.card V:ℝ)⁻¹*(∑ z, f z) by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,bit,ite_mul,one_mul,zero_mul,
      ← sum_filter,filter_mem_eq_inter,univ_inter]]
  rw [sum_map,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_assoc]
  rfl

set_option maxRecDepth 8192 in
lemma vec_equal {U : Finset V} {g : Perm V}
    (hx : x ∉ U.map g.toEmbedding) (hy : y ∉ U.map g.toEmbedding) :
    vec U g x = vec U g y := by simp only [vec,bit,hx,hy,↓reduceIte]

set_option maxRecDepth 8192 in
lemma vec_size {t : ℝ} {U : Finset V} (g : Perm V) (hn : 0 < Fintype.card V)
    (hl : t/2 ≤ (U.card:ℝ)) (hu : (U.card:ℝ) ≤ t)
    (ht : t ≤ (Fintype.card V:ℝ)/10^9) :
    t/4 ≤ ∑ z, vec U g z ^ 2 := by
  have hd : (U.card:ℝ)*(Fintype.card V:ℝ)⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    linarith only [hu,ht,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  have h (z : V) (hz : z ∈ U.map g.toEmbedding) : (1:ℝ)/2 ≤ vec U g z ^ 2 := by
    simp only [vec,bit,ite_eq_left hz]
    nlinarith only [hd]
  have hh := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,card_map] at hh
  exact (le_trans (by linarith only [hl]) hh).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv Four Law Four.Dist
noncomputable section
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R]
    {θ t : ℝ} {ξ ν : Prob V}

set_option maxRecDepth 8192 in
lemma factor_sum (w f : J → ℝ) (a : ℝ) :
    (∑ j, w j * (a * f j)) = a * ∑ j, w j * f j := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma discrepancy_nn (c K : Kernel V) (g : Perm V) : 0 ≤ discrepancy c K g :=
  sum_nonneg fun b _ => mul_nonneg (uniform_nn b)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

set_option maxRecDepth 8192 in
theorem price_prefix (S : Scheme V) (K : (R → V) → Kernel V)
    (c : Kernel V) (X : R → V)
    (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6) (hθ : 0 ≤ θ)
    (hc : Centered c) (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ)
    (hsize : (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ 2*t) :
    (∑ i, S.w i * ξ.E (fun h =>
      price ν (pack S X i h) (predict S K) (signal (S.U i) c h))) ≤
        (8*t/(Fintype.card V:ℝ)) * ν.E (fun g => discrepancy c (K (g ∘ X)) g) +
        32*Fintype.card V*θ*(S.transport ξ + S.transport ν) := by
  let n := (Fintype.card V:ℝ)
  let B := ν.E fun g => discrepancy c (K (g ∘ X)) g
  have hb : 0 ≤ B := e_nn ν fun _ => discrepancy_nn _ _ _
  have h (i : S.I) : ξ.E (fun h =>
      price ν (pack S X i h) (predict S K) (signal (S.U i) c h)) ≤
        4/n*B*((S.U i).card:ℝ) + 32*n*θ*combined S ξ ν i := by
    refine (price_average S K c X i hn hξ hc hk hK).trans_eq ?_
    change (4*(S.U i).card/n)*B + 32*n*θ*combined S ξ ν i = _
    ring
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (S.nn i)).trans ?_
  simp_rw [mul_add (S.w _)]
  rw [sum_add_distrib,factor_sum,factor_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (combined_bound S ξ ν) (by positivity))
  change _ ≤ 8*t/n*B
  exact (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 4/n*B)).trans_eq (by ring)

set_option maxRecDepth 8192 in
def pairWeight (S : Scheme V) (w : J → ℝ) (p : J × S.I) := w p.1 * S.w p.2

omit [Fintype V] [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma pair_total (S : Scheme V) (w : J → ℝ) (hw : ∑ j, w j = 1) :
    ∑ p, pairWeight S w p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairWeight,← mul_sum,S.total,mul_one,hw]

set_option maxRecDepth 8192 in
theorem price_total (S : Scheme V) (w : J → ℝ) (X : J → R → V)
    (c : J → Kernel V) (K : (R → V) → Kernel V)
    (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hw : ∀ j, 0 ≤ w j) (htot : ∑ j, w j = 1)
    (hc : ∀ j, Centered (c j)) (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ)
    (hsize : (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ 2*t)
    (hmove : S.transport ξ + S.transport ν ≤ t/10^25)
    (hmat : (∑ j, w j * ν.E (fun g => discrepancy (c j) (K (g ∘ X j)) g)) ≤
      (Fintype.card V:ℝ)^2*θ/10^25) :
    (∑ p, pairWeight S w p * ξ.E (fun h =>
      price ν (pack S (X p.1) p.2 h) (predict S K) (signal (S.U p.2) (c p.1) h))) ≤
      Fintype.card V*(t*θ)/10^20 := by
  let n := (Fintype.card V:ℝ)
  have hpos : 0 < n := Nat.cast_pos.mpr (by omega)
  rw [Fintype.sum_prod_type]
  simp only [pairWeight,mul_assoc (w _) (S.w _),← mul_sum]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (price_prefix (ν := ν) S K (c j) (X j) hn hξ hθ (hc j) hk hK hsize) (hw j)).trans ?_
  simp_rw [mul_add (w _)]
  rw [sum_add_distrib,factor_sum,← sum_mul,htot,one_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hmat (by positivity))
    (mul_le_mul_of_nonneg_left hmove (by positivity))).trans ?_
  change 8*t/n*(n^2*θ/10^25) + 32*n*θ*(t/10^25) ≤ n*(t*θ)/10^20
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg n) ht) hθ,
    mul_nonneg (mul_nonneg hpos.le ht) hθ,mul_nonneg ht hθ]

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {θ a b : ℝ} {K : Kernel V}

set_option maxRecDepth 8192 in
def pairMass (H : PairOp V) := ∑ i, ∑ j, ∑ x, ∑ z, H i j x z ^ 2

set_option maxRecDepth 8192 in
def kernelMass (G : Kernel V) := ∑ p, ∑ x, ∑ z, G x p z ^ 2

set_option maxRecDepth 8192 in
lemma Represents.mass {G : Kernel V} {H : PairOp V} (h : Represents G H) :
    pairMass H = kernelMass G := by
  have pick (x z : V) (B : V → V → ℝ) :
      (∑ i, ∑ j, model 1 0 x z i j * B i j) = B x z := by
    simpa only [act,one_mul,zero_mul,add_zero] using act_model 1 0 B x z
  have he (x z i j : V) : act H (model 1 0 x z) i j = H i j x z := by
    unfold act
    simp_rw [mul_comm (H i j _ _) (model 1 0 x z _ _)]
    exact pick x z (H i j)
  have h₁ (x z : V) : (∑ i, ∑ j, H i j x z ^ 2) = ∑ p, G x p z ^ 2 := by
    have hp (p : Test V) := pick x z (fun i j => G i p j)
    have hx := h (model 1 0 x z)
    simp_rw [he,hp] at hx
    exact hx
  calc
    pairMass H = ∑ u : V × V, ∑ v : V × V, H u.1 u.2 v.1 v.2 ^ 2 := by
      simp only [pairMass,Fintype.sum_prod_type]
    _ = ∑ x, ∑ z, ∑ p, G x p z ^ 2 := by
      rw [sum_comm]
      simp only [Fintype.sum_prod_type,h₁]
    _ = kernelMass G := by
      unfold kernelMass
      rw [sum_comm (f := fun p x => ∑ z, G x p z ^ 2)]
      exact sum_congr rfl fun _ _ => sum_comm

set_option maxRecDepth 8192 in
lemma model_mass (V : Type) [Fintype V] [DecidableEq V] (a b : ℝ) :
    pairMass (model (V := V) a b) = (Fintype.card V:ℝ)^2*(a^2+b^2) +
      Fintype.card V*(2*a*b) := by
  have h (i j : V) : (∑ x, ∑ z, model a b i j x z ^ 2) =
      (a^2+b^2) + (if i = j then 2*a*b else 0) := by
    simp only [sq]
    rw [show (∑ x, ∑ z, model a b i j x z * model a b i j x z) =
      a*model a b i j i j + b*model a b i j j i from act_model a b (model a b i j) i j]
    by_cases he : i = j
    · subst j; simp [model]; ring
    simp [model,he,Ne.symm he]
  unfold pairMass
  simp only [h,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,
    sum_const,card_univ,nsmul_eq_mul]
  ring

set_option maxRecDepth 8192 in
lemma mass_compare (G : Kernel V) (H : PairOp V) (a b : ℝ) (h : Represents G H) :
    4*kernelMass G ≤ 5*pairMass (model (V := V) a b) + 20*defect H a b ∧
    pairMass (model (V := V) a b) ≤ 2*kernelMass G + 2*defect H a b := by
  rw [← h.mass]
  unfold pairMass defect
  simp only [mul_sum,← sum_add_distrib]
  constructor
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ =>
      sum_le_sum fun z _ => ?_
    linarith only [sq_nonneg (4*H i j x z-5*model a b i j x z)]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ =>
    sum_le_sum fun z _ => ?_
  linarith only [sq_nonneg (2*H i j x z-model a b i j x z)]

end
end Hexagon.Observe

end

section

namespace Hexagon.Observe
open Finset Equiv Law Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V}
    {ξ : Prob V} {t θ a b : ℝ} {H : PairOp V}

set_option maxRecDepth 8192 in
def row (H : PairOp V) (a b : ℝ) (u : V → ℝ) (x : V) :=
  ∑ i, ∑ j, (∑ z, u z * (H i j x z - model a b i j x z))^2

set_option maxRecDepth 8192 in
lemma row_nn (H : PairOp V) (a b : ℝ) (u : V → ℝ) (x : V) :
    0 ≤ row H a b u x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

set_option maxRecDepth 8192 in
lemma vector_second (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (U : Finset V) (f : V → ℝ) (x : V) :
    ξ.E (fun h => (∑ z, vec U h z * f z)^2) ≤
      (2*U.card/(Fintype.card V:ℝ))*(∑ z, f z^2) := by
  let G : Kernel V := fun _ _ => f
  let p : Test V := fun _ => x
  simp_rw [vec_test]
  exact (second hn hξ U _ (sum_center G x p)).trans
    (mul_le_mul_of_nonneg_left (center_squares G x p) (by positivity))

omit [DecidableEq V] in
set_option maxRecDepth 8192 in
lemma sum_reorder (f : V → V → V → ℝ) :
    (∑ x, ∑ i, ∑ j, f i j x) = ∑ i, ∑ j, ∑ x, f i j x := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

set_option maxRecDepth 8192 in
theorem row_mean (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (U : Finset V) (H : PairOp V) (a b : ℝ) :
    ξ.E (fun h => ∑ x, row H a b (vec U h) x) ≤
      (2*U.card/(Fintype.card V:ℝ))*defect H a b := by
  let f (i j x z : V) := H i j x z - model a b i j x z
  let C := 2*U.card/(Fintype.card V:ℝ)
  have h (x : V) : ξ.E (fun h => row H a b (vec U h) x) ≤
      C*(∑ i, ∑ j, ∑ z, f i j x z ^ 2) := by
    let q (i j : V) (h : Perm V) := (∑ z, vec U h z * f i j x z)^2
    change ξ.E (fun h => ∑ i, ∑ j, q i j h) ≤ _
    rw [e_sum ξ univ (fun i h => ∑ j, q i j h),mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [e_sum ξ univ (q i),mul_sum]
    exact sum_le_sum fun j _ => vector_second hn hξ U (f i j x) x
  rw [e_sum ξ univ (fun x h => row H a b (vec U h) x)]
  refine (sum_le_sum fun x _ => h x).trans_eq ?_
  rw [← mul_sum]
  exact congrArg (C * ·) (sum_reorder (fun i j x => ∑ z, f i j x z ^ 2))

set_option maxRecDepth 8192 in
lemma pair_action (H : PairOp V) (x y : V) (u : V → ℝ) (i j : V) :
    act H (pair x y u) i j =
      (∑ z, u z * H i j x z) - ∑ z, u z * H i j y z := by
  unfold act
  simp_rw [mul_comm (H i j _ _) (pair x y u _ _)]
  exact sum_pair x y u (H i j)

set_option maxRecDepth 8192 in
lemma pair_error (H : PairOp V) (a b : ℝ) (x y : V) (u : V → ℝ) :
    (∑ i, ∑ j, act (model a b) (pair x y u) i j ^ 2) ≤
      2*(∑ i, ∑ j, act H (pair x y u) i j ^ 2) +
        4*row H a b u x + 4*row H a b u y := by
  unfold row
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let E r := ∑ z, u z * (H i j r z - model a b i j r z)
  have he : act (model a b) (pair x y u) i j =
      act H (pair x y u) i j - E x + E y := by
    unfold E
    simp only [pair_action,mul_sub,sum_sub_distrib]
    ring
  rw [he]
  change _ ≤ 2*(act H (pair x y u) i j)^2 + 4*(E x)^2 + 4*(E y)^2
  linarith only [sq_nonneg (act H (pair x y u) i j + E x - E y),sq_nonneg (E x + E y)]

set_option maxRecDepth 8192 in
theorem separated_rows {G : Kernel V} {U : Finset V} {g : Perm V}
    (hn : 0 < Fintype.card V) (ht : 1 ≤ t) (hθ : 0 ≤ θ)
    (hl : t/2 ≤ (U.card:ℝ)) (hu : (U.card:ℝ) ≤ t)
    (ht' : t ≤ (Fintype.card V:ℝ)/10^9)
    (hG : Represents G H) (hab : (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2)
    (hxy : x ≠ y) (hx : x ∉ U.map g.toEmbedding) (hy : y ∉ U.map g.toEmbedding)
    (hex : row H a b (vec U g) x ≤ (Fintype.card V:ℝ)^3*(t*θ)/1000)
    (hey : row H a b (vec U g) y ≤ (Fintype.card V:ℝ)^3*(t*θ)/1000) :
    t*θ/100 ≤ ∑ p, uniform V p *
      (signal U (center G) g x p - signal U (center G) g y p)^2 := by
  let u := vec U g
  let n := (Fintype.card V:ℝ)
  let D (p : Test V) := signal U (center G) g x p - signal U (center G) g y p
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hl' : n^3*θ/4*(2*(t/4)) ≤ (a^2+b^2)*(2*∑ i, u i ^ 2) :=
    mul_le_mul hab (mul_le_mul_of_nonneg_left (vec_size g hn hl hu ht') (by norm_num))
      (by positivity) (by positivity)
  have he (p : Test V) : (∑ i, ∑ j, pair x y u i j * G i p j) = D p := by
    rw [sum_pair x y u (fun i j => G i p j)]
    unfold u D signal center
    rw [vec_test,vec_test]
  have hm := pair_error H a b x y u
  rw [model_size a b hxy u (vec_equal hx hy),hG (pair x y u)] at hm
  simp_rw [he] at hm
  simp_rw [uniform_cube]
  rw [← mul_sum,le_inv_mul_iff₀ (pow_pos hn' 3)]
  change n^3*(t*θ/100) ≤ ∑ p, D p^2
  change row H a b u x ≤ n^3*(t*θ)/1000 at hex
  change row H a b u y ≤ n^3*(t*θ)/1000 at hey
  linarith only [hl',hm,hex,hey,mul_nonneg (pow_nonneg hn'.le 3)
    (mul_nonneg (zero_le_one.trans ht) hθ)]

end
end Hexagon.Observe

end

section

namespace HexOrder
open Real Finset

set_option maxRecDepth 8192 in
theorem band_size {n r : ℕ} {U : Finset ℕ} {W : ℝ}
    (hL : 100 ≤ log n) (hw : exp (log n/2) ≤ W) (hr : 2 ≤ r)
    (hu : ∀ d ∈ U, 1 ≤ d ∧ (d:ℝ) ≤ W/r)
    (hc : Sieve.Cap U (2*r) (exp (log n/(8*r)))) :
    (U.card:ℝ)*log n ≤ 46080*W*log (4*r) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  have hwp : 0 < W := lt_of_lt_of_le (exp_pos _) hw
  have hl : 1/2 ≤ log (4*r) :=
    (show (1:ℝ)/2 ≤ log 2 by simpa using Sieve.half_log (by decide : 2 ≤ (2:ℕ))).trans
      (log_le_log (by norm_num) (by linarith))
  let y := exp (log n/(8*r))
  have he : log y = log n/(8*r) := log_exp _
  by_cases hy : 2 ≤ y
  · have hx : y*y ≤ W/r := by
      have h₂ : 1/2 ≤ log y :=
        (show (1:ℝ)/2 ≤ log 2 by simpa using Sieve.half_log (by decide : 2 ≤ (2:ℕ))).trans
          (log_le_log (by norm_num) hy)
      rw [he,le_div_iff₀ (by positivity)] at h₂
      have hr₁ : (r:ℝ) ≤ exp (log n/4) :=
        le_trans (by linarith only [h₂]) (add_one_le_exp _)
      have hr₂ : y*y ≤ exp (log n/4) := by
        unfold y
        rw [← exp_add,exp_le_exp,← two_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
        linarith only [hL,mul_le_mul_of_nonneg_left hr' (by linarith only [hL] : 0 ≤ log n)]
      rw [le_div_iff₀ hp]
      exact (mul_le_mul hr₂ hr₁ hp.le (exp_pos _).le).trans (by
        rw [← exp_add,show log n/4+log n/4 = log n/2 by ring]
        exact hw)
    have hs := Sieve.sieve_cap hy hr' hx hu hc
    rw [he,Nat.cast_mul,Nat.cast_ofNat] at hs
    have hh := log_le_log (by positivity : (0:ℝ) < 2*r) (by linarith : (2:ℝ)*r ≤ 4*r)
    have hh' := hs.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 640*(W/r))) _)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hh'
    refine hh'.trans_eq ?_
    field_simp
    ring
  · have hb : log n ≤ 8*r := by
      have h := (log_le_log (by unfold y; positivity : 0 < y) (lt_of_not_ge hy).le).trans
        (log_le_sub_one_of_pos (by norm_num))
      rw [he,div_le_iff₀ (by positivity)] at h
      linarith only [h]
    have hsub : U ⊆ Icc 1 ⌊W/r⌋₊ := fun d hd =>
      mem_Icc.mpr ⟨(hu d hd).1,Nat.le_floor (hu d hd).2⟩
    have hcard : U.card ≤ ⌊W/r⌋₊ :=
      (card_le_card hsub).trans_eq (by rw [Nat.card_Icc,Nat.add_sub_cancel])
    have h₁ : (U.card:ℝ) ≤ W/r := (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
    refine (mul_le_mul h₁ hb (by linarith only [hL]) (by positivity)).trans ?_
    rw [mul_comm (8:ℝ) (r:ℝ),← mul_assoc,div_mul_cancel₀ _ hp.ne']
    linarith only [mul_le_mul_of_nonneg_left hl hwp.le,hwp]

end HexOrder

end

end BabaiDiameter

namespace BabaiDiameter

section

namespace HexOrder.Limited
open Finset Real
variable {n R r : ℕ} {W : ℝ} {D U : Finset ℕ} {w : ℕ → ℕ}

set_option maxRecDepth 8192 in
theorem cap (H : Limited n R W D w) (hr : 2 ≤ r)
    (hs : U ⊆ D) (hw : ∀ d ∈ U, W ≤ ((2*r:ℕ):ℝ)*w d) :
    Sieve.Cap U (2*r) (exp (log n/(8*r))) := by
  intro V hv a p ha he
  by_contra! hc
  obtain ⟨T,ht,hcard,hweight⟩ :=
    HexOrder.Limited.choose (by omega : 1 ≤ 2*r) (U := V) (fun d h => hw d (hv h)) hc.le
  have hd := ht.trans (hv.trans hs)
  have hp (d : ℕ) (h : d ∈ T) : 0 < p d := by
    have h₁ := H.pos d (hd h)
    rw [(he d (ht h)).1] at h₁
    by_contra! hn
    rw [show p d = 0 by omega,Nat.mul_zero] at h₁
    omega
  have hu : a ≤ n := by
    obtain ⟨d,h⟩ := card_pos.mp (by omega : 0 < T.card)
    exact (Nat.le_mul_of_pos_right _ (hp _ h)).trans
      (((he d (ht h)).1.symm.le).trans (H.bounded d (hd h)))
  have hn := H.degree
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn₁
  have hr₀ : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hprod : ∏ d ∈ T, p d ≤ n := by
    suffices hh : (∏ d ∈ T, (p d:ℝ)) ≤ n by exact_mod_cast hh
    calc
      _ ≤ ∏ _d ∈ T, exp (log n/(8*r)) :=
        prod_le_prod₀ (fun _ _ => by positivity) fun d h => (he _ (ht h)).2
      _ = exp (log n/4) := by
        rw [prod_const,hcard,← exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat]
        congr 1
        field_simp
        ring
      _ ≤ n := (exp_le_exp.mpr (by linarith only [log_nonneg hn₁] : log n/4 ≤ log n)).trans_eq
        (exp_log hn₀)
  have h₁ : 0 < a*∏ d ∈ T, p d := Nat.mul_pos ha (prod_pos hp)
  have h₂ : a*(∏ d ∈ T, p d) ≤ n^R :=
    (Nat.mul_le_mul hu hprod).trans ((sq n).symm.le.trans
      (Nat.pow_le_pow_right (by omega) H.scale))
  apply hweight.not_gt
  refine H.short T hd _ h₁ h₂ fun d h => ?_
  rw [(he d (ht h)).1]
  exact Nat.mul_dvd_mul_left a (dvd_prod_of_mem p h)

end HexOrder.Limited

end

section

namespace HexOrder
open Finset Equiv WordBall
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
    {W k : ℕ} {x y : X} {V C D : Finset X} {p : ℝ} {f : X → ℝ}
    {a g : Perm X}

set_option maxRecDepth 8192 in
def letters (S : Finset (Perm X)) (W : ℕ) (x y : X) (C : Finset X) :=
  (ball S W).filter fun b => ∀ z ∈ insert x (insert y C), b z = z

set_option maxRecDepth 8192 in
lemma letters_inv (hs : ∀ u ∈ S, u⁻¹ ∈ S) (b : Perm X) (hb : b ∈ letters S W x y C) :
    b⁻¹ ∈ letters S W x y C := by
  obtain ⟨hm,h⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨WordBall.inv_mem hs hm,fun z hz => ?_⟩
  exact (congrArg b.symm (h z hz).symm).trans (b.symm_apply_apply z)

set_option maxRecDepth 8192 in
lemma letters_mono (hd : D ⊆ C) : letters S W x y C ⊆ letters S W x y D := by
  intro b hb
  obtain ⟨hm,h⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hm,fun z hz => h z (insert_subset_insert x (insert_subset_insert y hd) hz)⟩

set_option maxRecDepth 8192 in
def Realized (S : Finset (Perm X)) (W : ℕ) (x y : X) (C V : Finset X) (p : ℝ)
    (f : X → ℝ) : Prop :=
  ∃ (I : Type) (_i : Fintype I) (w : I → ℝ) (q : I → Perm X),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ i, q i ∈ Subgroup.closure (letters S W x y C : Set (Perm X))) ∧
    ∀ z, f z = load w q V z - p

set_option maxRecDepth 8192 in
theorem first_law (S : Finset (Perm X)) (W : ℕ) (x y : X) (C V : Finset X) (p : ℝ) :
    Realized S W x y C V p (fun z => mark V z - p) := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,fun _ => zero_le_one,
    by simp,fun _ => Subgroup.one_mem _,fun z => ?_⟩
  by_cases h : z ∈ V <;> simp [load,mark,h]

omit [Fintype X] [DecidableEq X] in
set_option maxRecDepth 8192 in
lemma turn_power (g a : Perm X) (j : ℕ) : (g*a*g⁻¹)^j = g*a^j*g⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,ih,pow_succ]; simp only [mul_assoc,inv_mul_cancel_left]

omit [Fintype X] [DecidableEq X] in
set_option maxRecDepth 8192 in
lemma turn_apply (g a : Perm X) (j : ℕ) (z : X) :
    ((g*a*g⁻¹)^j) z = g ((a^j) (g⁻¹ z)) := by
  rw [turn_power,Perm.mul_apply,Perm.mul_apply]

set_option maxRecDepth 8192 in
theorem Realized.advance (h : Realized S W x y C V p f) (hd : D ⊆ C)
    (ha : g*a*g⁻¹ ∈ letters S W x y D) (k : ℕ) :
    Realized S W x y D V p (smear k a f g) := by
  obtain ⟨I,i,w,q,h₁,h₂,h₃,h₄⟩ := h
  let A := g*a*g⁻¹
  let M := (k:ℝ)+1
  have hp : 0 < M := by unfold M; positivity
  refine ⟨Fin (k+1) × I,inferInstance,fun r => w r.2 / M,
    fun r => q r.2 * A^r.1.val,fun r => div_nonneg (h₁ _) hp.le,?_,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← sum_div,h₂,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    exact mul_div_cancel_left₀ _ hp.ne'
  · intro r
    refine Subgroup.mul_mem _ ?_ (Subgroup.pow_mem _ (Subgroup.subset_closure ha) _)
    exact Subgroup.closure_mono (show (letters S W x y C : Set (Perm X)) ⊆
      (letters S W x y D : Set (Perm X)) from letters_mono hd) (h₃ _)
  · intro z
    have hconst : (∑ _r : Fin (k+1), p) / M = p := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact mul_div_cancel_left₀ _ hp.ne'
    unfold smear
    simp_rw [h₄]
    rw [sum_sub_distrib,sub_div]
    change _ - (∑ _r : Fin (k+1), p) / M = _
    rw [hconst]
    congr 1
    simp only [load,Fintype.sum_prod_type,Perm.mul_apply,A,turn_apply]
    change _ / M = _
    simp only [sum_div,ite_div,zero_div]

set_option maxRecDepth 8192 in
theorem smear_zero (hx : (g*a*g⁻¹) x = x) (hy : (g*a*g⁻¹) y = y)
    (hf : ∑ z ∈ rest x y, f z = 0) (k : ℕ) :
    ∑ z ∈ rest x y, smear k a f g z = 0 := by
  have hz (r : Fin (k+1)) : ∑ z ∈ rest x y, f (g ((a^r.val) (g⁻¹ z))) = 0 := by
    let b := (g*a*g⁻¹)^r.val
    have h : (rest x y).image b = rest x y := eq_of_subset_of_card_le
      (image_subset_iff.mpr (fun z hz => pow_rest hx hy r.val hz))
      (by rw [card_image_of_injective _ b.injective])
    have hs := (sum_image (f := f) (s := rest x y) b.injective.injOn).symm.trans
      ((congrArg (fun A : Finset X => ∑ z ∈ A, f z) h).trans hf)
    simpa only [b,turn_apply] using hs
  unfold smear
  rw [← sum_div,sum_comm]
  simp only [hz,sum_const_zero,zero_div]

end
end HexOrder

end

section

namespace HexOrder
open Finset Equiv Real
noncomputable section

set_option maxRecDepth 8192 in
theorem sieve_scale (A : ℝ) (ha : 1 ≤ A) :
    ∃ R : ℕ, 2 ≤ R ∧ 1000000*A*log (4*R) ≤ R := by
  let b := ⌈4000000*A⌉₊
  have hb : 4000000*A ≤ (b:ℝ) := Nat.le_ceil _
  have hb' : 2 ≤ (b:ℝ) := by linarith only [ha,hb]
  have hb₀ : 0 < (b:ℝ) := by linarith only [hb']
  have h₂ : 2 ≤ b := by exact_mod_cast hb'
  refine ⟨b^2,h₂.trans (le_self_pow₀ (by omega : 1 ≤ b) (by decide : 2 ≠ 0)),?_⟩
  rw [Nat.cast_pow,show 4*(b:ℝ)^2 = (2*b)^2 by ring,log_pow,Nat.cast_ofNat]
  have hh : log (2*b) ≤ 2*b := (log_le_sub_one_of_pos (by positivity)).trans
    (sub_le_self _ zero_le_one)
  linarith only [mul_le_mul_of_nonneg_left hh (zero_le_one.trans ha),
    mul_le_mul_of_nonneg_right hb hb₀.le]

set_option maxRecDepth 8192 in
theorem large_fixed {X : Type} [Fintype X] [DecidableEq X] (a : Perm X)
    {R : ℕ} {A T : ℝ} (hr : 2 ≤ R) (hs : 1000000*A*log (4*R) ≤ R)
    (hn : 2 ≤ Fintype.card X) (hl : 100 ≤ log (Fintype.card X))
    (ht : exp (log (Fintype.card X)/2) ≤ T)
    (he : T^2 = A * Fintype.card X * log (Fintype.card X))
    (hu : 4*R*T ≤ Fintype.card X) :
    ∃ Q : ℕ, 1 ≤ Q ∧ Q ≤ (Fintype.card X)^R ∧ T ≤ (((a^Q).supportᶜ).card:ℝ) := by
  let n := Fintype.card X
  have h₀ : 0 < T := (exp_pos _).trans_le ht
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl' : 0 < log n := by linarith only [hl]
  by_contra! h
  obtain ⟨D,w,H⟩ := limited a hn hr h
  have hb : (n:ℝ)*log n ≤ R*T*log n + 184320*T^2*log (4*R)/R := by
    apply H.sum_bound h₀
    intro r hr U hd hu hw
    apply band_size hl ht hr _ (H.cap hr hd hw)
    intro d h
    refine ⟨H.pos d (hd h),(le_div_iff₀ (Nat.cast_pos.mpr (by omega) : (0:ℝ) < r)).mpr ?_⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (H.weight d (hd h)))
      (Nat.cast_nonneg _)).trans (hu d h).le
  have hr' : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 184320*T^2*log (4*R)/R ≤ (n:ℝ)*log n/4 := by
    rw [he,div_le_iff₀ hr']
    change 184320*(A*n*log n)*log (4*R) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hs (mul_pos hn' hl').le,
      mul_pos (mul_pos hn' hl') hr']
  change 4*R*T ≤ (n:ℝ) at hu
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hu hl'.le,mul_pos hn' hl']

set_option maxRecDepth 8192 in
theorem threshold {n R : ℕ} {A : ℝ} (hn : 0 < n) (ha : 1 ≤ A)
    (hL : 100 ≤ log n) (h₁ : 16*A ≤ log n) (h₂ : 64*(R:ℝ)^2 ≤ log n) :
    ∃ T : ℝ, exp (log n/2) ≤ T ∧ T^2 = A*n*log n ∧
      4*R*T ≤ (n:ℝ) ∧ T^4 ≤ (n:ℝ)^3 := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hl : 1 ≤ log n := by linarith only [hL]
  have hl' := zero_lt_one.trans_le hl
  have h₀ := zero_lt_one.trans_le ha
  let T := √(A*n*log n)
  have he : T^2 = A*n*log n := sq_sqrt (by positivity)
  have hx : exp (log n/2)^2 = n := by rw [sq,← exp_add,add_halves,exp_log hn']
  have hy : A*log n ≤ exp (log n/2) := by
    rw [show log n/2 = log n/4 + log n/4 by ring,exp_add,← sq]
    have hb : log n/4 ≤ exp (log n/4) := by linarith only [add_one_le_exp (log n/4)]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right h₁ hl'.le])
      (pow_le_pow_left₀ (by positivity) hb 2)
  refine ⟨T,?_,he,?_,?_⟩
  · apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [hx,he]
    linarith only [mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le ha hl) hn'.le]
  · apply le_of_sq_le_sq _ hn'.le
    have hb : (4*(R:ℝ))^2 ≤ exp (log n/2) := by
      linarith only [h₂,hL,add_one_le_exp (log n/2)]
    have hc := (mul_le_mul hb hy (by positivity) (exp_pos _).le).trans_eq
      ((sq _).symm.trans hx)
    rw [mul_pow,he]
    linarith only [mul_le_mul_of_nonneg_right hc hn'.le]
  · have hs := (pow_le_pow_left₀ (by positivity) hy 2).trans_eq hx
    rw [show T^4 = (T^2)^2 by ring,he]
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (n:ℝ))]

end
end HexOrder

end

section

namespace HexOrder
open Finset Equiv WordBall
variable {X : Type} [Fintype X] [DecidableEq X] {S : Finset (Perm X)}
    {W K k : ℕ} {x y : X} {T : ℝ} {a : Perm X}

set_option maxRecDepth 8192 in
def stage (a : Perm X) (x y : X) (K : ℕ) (C : Finset X) (f : X → ℝ) : Prop :=
  let n := Fintype.card X
  let E := energy (rest x y) f
  (C = a.supportᶜ ∧ E ≤ n) ∨ (K ≤ C.card ∧ (E/n)^260*n ≤ C.card)

set_option maxRecDepth 8192 in
theorem Frame.run (H : Frame a K k T) (s : Hexagon.Ready S) (ha : ShortTurns S W a)
    (hx : x ≠ y) (V : Finset X) (p : ℝ) (C : Finset X) (f : X → ℝ)
    (hc : C ⊆ rest x y) (hfix : C ⊆ a.supportᶜ)
    (hf : ∑ z ∈ rest x y, f z = 0) (hr : Realized S W x y C V p f)
    (hs : stage a x y K C f) :
    ∃ D ⊆ a.supportᶜ, K ≤ D.card ∧ ∃ F : X → ℝ, Realized S W x y D V p F ∧
      energy (rest x y) F ^ 1040 * Fintype.card X ≤ (Fintype.card X:ℝ)^1040 := by
  have hn : 0 < (Fintype.card X:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) H.degree)
  by_cases ht : T ≤ (C.card:ℝ)
  · obtain ⟨g,D,hd,hlt,hk,hl,hw,hg,he⟩ := H.step s ha hx hc ht f hf
    have hz := smear_zero (hg x (mem_insert_self _ _))
      (hg y (mem_insert_of_mem (mem_insert_self _ _))) hf k
    have hr' := hr.advance hd (show g*a*g⁻¹ ∈ letters S W x y D from mem_filter.mpr ⟨hw,hg⟩) k
    refine H.run s ha hx V p D (smear k a f g) (hd.trans hc) (hd.trans hfix) hz hr' ?_
    refine Or.inr ⟨hk,?_⟩
    have hq := rate_power H.maximal
    rcases hs with ⟨rfl,he₀⟩|⟨_,he₀⟩
    · exact first_energy hn hq hl he₀ (energy_nn _ _) he
    · exact next_energy hn (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq hl he₀
        (energy_nn _ _) he
  rcases hs with ⟨rfl,_⟩|⟨hk,he⟩
  · exact False.elim (ht H.lower)
  refine ⟨C,hfix,hk,f,hr,finish_energy hn he ?_⟩
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (lt_of_not_ge ht).le _).trans H.upper
termination_by C.card
decreasing_by exact hlt

end HexOrder

end

section

namespace HexOrder
open Finset Equiv WordBall

set_option maxRecDepth 8192 in
theorem sparse {n b B K e : ℕ} (hn : 2 ≤ n) (hk : 2*K ≤ n) (hb : 1 ≤ B)
    (hB : B ≤ b+2) (hs : (6*(b+2))^e*n ≤ n^e) :
    (3*B)^(e*4)*n^3 < (n-K)^(e*4) := by
  have h : (3*B)^e*n ≤ (n-K)^e := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^e by positivity)
    calc
      _ = (2*(3*B))^e*n := by rw [mul_pow 2 (3*B),Nat.mul_assoc]
      _ ≤ (6*(b+2))^e*n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ n^e := hs
      _ ≤ (2*(n-K))^e := Nat.pow_le_pow_left (by omega) _
      _ = _ := mul_pow _ _ _
  have h' : n^3 < n^4 := Nat.pow_lt_pow_right hn (by decide)
  rw [pow_mul,pow_mul]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h' (show 0 < ((3*B)^e)^4 by positivity))
    ((mul_pow _ _ _).symm.le.trans (Nat.pow_le_pow_left h 4))

variable {X : Type*} [Fintype X] [DecidableEq X]
    {A : Finset (Perm X)} {a : Perm X} {e W K : ℕ}

set_option maxRecDepth 8192 in
def Averaged (A : Finset (Perm X)) (a : Perm X) (K e W : ℕ) : Prop :=
  ∀ m : ℕ, a^m ≠ 1 → 100*(a^m).support.card < Fintype.card X →
  ∃ (x : X) (C : Finset X) (D : Finset (Perm X)) (b : ℕ) (p : ℝ)
    (I : Type) (_i : Fintype I) (w : I → ℝ) (g : I → Perm X),
    let y := (a^m) x
    y ≠ x ∧ K ≤ C.card ∧ (∀ z ∈ C, a z = z) ∧
    (∀ u ∈ D, u⁻¹ ∈ D) ∧
    (∀ u ∈ D, u ∈ ball A W ∧ ∀ z ∈ insert x (insert y C), u z = z) ∧
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ i, g i ∈ Subgroup.closure (D : Set (Perm X))) ∧
    p ≤ 1/50 ∧
    (∑ z ∈ ({x,y} : Finset X)ᶜ, (load w g (a^m).support z - p)^2) ≤ (b:ℝ)/32 ∧
    (6*(b+2))^e * Fintype.card X ≤ (Fintype.card X)^e

set_option maxRecDepth 8192 in
theorem Averaged.prepared (h : Averaged A a K e W)
    (hn : 2 ≤ Fintype.card X) (hk : 2*K ≤ Fintype.card X) :
    Prepared A a K (e*4) (W*(Fintype.card X)^3) := by
  intro m hm hm'
  obtain ⟨x,C,D,b,p,I,i,w,g,hx,hc,hf,hs,hD,hw,ht,hg,hp,hv,hb⟩ := h m hm hm'
  have hfix (z : X) (hz : z ∈ C) : (a^m) z = z :=
    (Seventeen.power_fixes a z m).mpr (by
      rw [(a.cycleOf_eq_one_iff).mpr (hf z hz),orderOf_one]
      exact one_dvd _)
  have hx' : x ∉ C := fun hz => hx (hfix _ hz)
  have hy : (a^m) x ∉ C := fun hz => hx ((a^m).injective (hfix _ hz))
  obtain ⟨B,hB,hd,h₁,h₂,he⟩ :=
    variance_escape (a := a) (m := m) (x := x) rfl (by omega) hx' hy hs hD hw ht hg hp hv
  exact ⟨x,C,B,hx,hc,hf,hd,h₁,h₂,sparse hn hk (card_pos.mpr ⟨x,h₁⟩) hB hb,he⟩

end HexOrder

end

section

namespace HexRotation
open Module RotationWord

variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {D d k : ℕ} {δ : ℝ}

set_option maxRecDepth 8192 in
def Relations (D : ℕ) (δ : ℝ) : Prop :=
  ∀ w : List J, w.length ≤ 2*D → gap (A.rot w) 1 ≤ 1/10 →
    gap (A.rot w) 1 + ‖A.shift w‖ ≤ δ

set_option maxRecDepth 8192 in
theorem near_estimates (h41 : Relations A D δ) {u v : List J}
    (hu : u.length ≤ D) (hv : v.length ≤ D) (h : gap (A.rot u) (A.rot v) ≤ 1/10) :
    gap (A.rot u) (A.rot v) ≤ δ ∧ ‖A.shift u - A.shift v‖ ≤ 2*δ := by
  have hq (x : List J) :
      gap (A.rot (A.invert u ++ x)) 1 = gap (A.rot u) (A.rot x) := by
    rw [A.rot_append,A.rot_invert,← gap_left (A.rot u),mul_inv_cancel_left,mul_one,gap_symm]
  have ha := h41 (A.invert u ++ v) (by rw [List.length_append,A.invert_length]; omega)
    (by rwa [hq])
  have hb := h41 (A.invert u ++ u) (by rw [List.length_append,A.invert_length]; omega)
    (by rw [hq,gap_self]; norm_num)
  rw [hq] at ha
  rw [hq,gap_self,zero_add] at hb
  have hd := norm_sub_le (A.shift (A.invert u ++ u)) (A.shift (A.invert u ++ v))
  have he : A.shift (A.invert u ++ u) - A.shift (A.invert u ++ v) =
      A.rot (A.invert u) (A.shift u) - A.rot (A.invert u) (A.shift v) := by
    rw [A.shift_append,A.shift_append,add_sub_add_left_eq_sub]
  rw [he,norm_difference] at hd
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans ha,
    by linarith only [ha,hb,hd,gap_nonneg (A.rot u) (A.rot v)]⟩

variable [FiniteDimensional ℝ E]

set_option maxRecDepth 8192 in
theorem classes_of_budget (hd : finrank ℝ E ≤ d) (hk : 41^(d^2) ≤ k)
    (h41 : Relations A D δ) :
    ∃ c : {w : List J // w.length ≤ D} → Fin k, ∀ u v, c u = c v →
      gap (A.rot u) (A.rot v) ≤ δ ∧ ‖A.shift u - A.shift v‖ ≤ 2*δ := by
  let W (w : {w : List J // w.length ≤ D}) := A.rot w
  obtain ⟨c,hc⟩ := rotation_codes W hd hk
  exact ⟨c,fun u v huv => near_estimates A h41 u.property v.property (hc u v huv).le⟩

set_option maxRecDepth 8192 in
theorem classes (hd : finrank ℝ E ≤ d) (h41 : Relations A D δ) :
    ∃ c : {w : List J // w.length ≤ D} → Fin (128^(d^2)), ∀ u v, c u = c v →
      gap (A.rot u) (A.rot v) ≤ δ ∧ ‖A.shift u - A.shift v‖ ≤ 2*δ :=
  classes_of_budget A hd (Nat.pow_le_pow_left (by decide) _) h41

end HexRotation

end

section

namespace HexRotation
open Module RotationWord Finset
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m k : ℕ} {ε δ : ℝ}

set_option maxRecDepth 8192 in
theorem cycle_stable (U : Rot E) (hm : 1 ≤ m) (h : gap (U^m) 1 ≤ ε) :
    Stable (cycle U m) ε := by
  intro x y
  let z := cycle U m y
  have h₁ (i : ℕ) (hi : i < m) :
      ‖⟪(U^i) x,z⟫ - ⟪x,z⟫‖ ≤ ε*‖x‖*‖y‖ := by
    rw [Real.norm_eq_abs,← (U^i).inner_map_map x z,← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map,norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (cycle_invariant U hm h y hi.le)
      (norm_nonneg x)).trans_eq (by ring)
  have hb := norm_avg_le hm _ h₁
  rw [← avg_sub m (fun i => ⟪(U^i) x,z⟫) (fun _ => ⟪x,z⟫),avg_constant hm,
    Real.norm_eq_abs] at hb
  change |⟪cycle U m x,z⟫ - ⟪x,z⟫| ≤ _
  rw [cycle_apply,avg,real_inner_smul_left,sum_inner]
  simpa only [avg,smul_eq_mul] using hb

set_option maxRecDepth 8192 in
theorem cycle_swaps (U V : Rot E) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (h : ∀ i < m, ∀ j < k, gap (U^i * V^j) (V^j * U^i) ≤ δ) :
    Swaps (cycle U m) (cycle V k) δ := by
  intro x
  have he (X Y : Rot E) (a b : ℕ) :
      cycle X a (cycle Y b x) = avg a (fun i => avg b (fun j => (X^i*Y^j) x)) := by
    rw [cycle_apply,cycle_apply]
    simp only [avg,map_smul,map_sum,rot_mul]
  rw [he,he,avg_swap k m (fun j i => (V^j * U^i) x),avg_sub]
  refine norm_avg_le hm _ fun i hi => ?_
  rw [avg_sub]
  exact norm_avg_le hk _ fun j hj =>
    (apply_gap _ _ _).trans (mul_le_mul_of_nonneg_right (h i hi j hj) (norm_nonneg x))

variable [FiniteDimensional ℝ E]

set_option maxRecDepth 8192 in
theorem cycles_projection (R : I → Rot E) (r : I → ℕ)
    (hr : ∀ i, 1 ≤ r i) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hp : ∀ i, gap (R i ^ r i) 1 ≤ ε)
    (hc : ∀ i j, ∀ a < r i, ∀ b < r j, gap (R i^a * R j^b) (R j^b * R i^a) ≤ δ)
    (L : List I) :
    ∃ P : Submodule ℝ E, ∀ x,
      ‖chain (fun i => cycle (R i) (r i)) L x - P.starProjection x‖ ≤
        5 * (L.length*ε + (L.length:ℝ)^2*δ) * ‖x‖ := by
  let F := fun i => cycle (R i) (r i)
  have hh (i : I) : Shrinks (F i) := cycle_shrinks _ (hr i)
  have hs (i : I) : Stable (F i) ε := cycle_stable _ (hr i) (hp i)
  have hswap (i j : I) : Swaps (F i) (F j) δ := cycle_swaps _ _ (hr i) (hr j) (hc i j)
  exact round_projection (chain F L) (by positivity) (chain_shrinks hh L)
    ((chain_stable hh hs hswap he hd L).gram (by positivity))

end HexRotation

end

section

namespace HexRotation
open RotationWord
noncomputable section

set_option maxRecDepth 8192 in
def tau (P k : ℕ) : ℝ := 1/(P:ℝ)^k

namespace Scale
variable {n P k j r : ℕ}

set_option maxRecDepth 8192 in
lemma positive (hp : 100 ≤ P) (k : ℕ) : 0 < tau P k := by
  have ha : 0 < P := by omega
  unfold tau
  positivity

set_option maxRecDepth 8192 in
lemma large (hp : 100 ≤ P) : (100:ℝ) ≤ P := by exact_mod_cast hp
set_option maxRecDepth 8192 in
lemma one (hp : 100 ≤ P) : (1:ℝ) ≤ P := by linarith only [large hp]

set_option maxRecDepth 8192 in
lemma spare (hp : 100 ≤ P) (hi : r+j ≤ k) :
    (P:ℝ)^r * tau P k ≤ tau P j := by
  have ha : (0:ℝ) < P := zero_lt_one.trans_le (one hp)
  rw [tau,tau,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,← pow_add]
  exact pow_le_pow_right₀ (one hp) hi

set_option maxRecDepth 8192 in
lemma mono (hp : 100 ≤ P) (hi : j ≤ k) : tau P k ≤ tau P j := by
  simpa only [pow_zero,one_mul] using spare hp (r := 0) (j := j) (k := k) (by omega)

set_option maxRecDepth 8192 in
lemma upper (hp : 100 ≤ P) (k : ℕ) : tau P k ≤ 1 := by
  simpa only [tau,pow_zero,div_one] using mono hp (k := k) (j := 0) (by omega)

set_option maxRecDepth 8192 in
lemma drift (hp : 100 ≤ P) : 4*error (P^4) ≤ tau P 700 := by
  have he : error (P^4) = tau P 800 := by rw [error,Nat.cast_pow,← pow_mul,tau]
  rw [he]
  have ha : (4:ℝ) ≤ (P:ℝ)^1 := by rw [pow_one]; linarith only [large hp]
  exact (mul_le_mul_of_nonneg_right ha (positive hp _).le).trans (spare hp (by decide))

set_option maxRecDepth 8192 in
lemma quadrupleBound (hp : 100 ≤ P) (d j : ℕ) (hj : 1+j ≤ d) :
    4 * tau P d ≤ tau P j := by
  have ha : (4:ℝ) ≤ (P:ℝ)^1 := by rw [pow_one]; linarith only [large hp]
  exact (mul_le_mul_of_nonneg_right ha (positive hp d).le).trans (spare hp hj)

set_option maxRecDepth 8192 in
lemma quarter (hp : 100 ≤ P) : tau P 1600 ≤ 1/4 := by
  have hb := quadrupleBound hp 1600 0 (by decide)
  linarith only [hb,upper hp 0]

set_option maxRecDepth 8192 in
lemma separation (hp : 100 ≤ P) (hn : 2 ≤ n) (hnp : n ≤ P) :
    2*tau P 1600 + tau P 1650 < cutoff n := by
  generalize hd : (1600 : ℕ) = d
  generalize he : (1650 : ℕ) = e
  have hb := quadrupleBound hp d 2 (by omega)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc : tau P 2 ≤ cutoff n := one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)^2)
    (pow_le_pow_left₀ hn'.le (Nat.cast_le.mpr hnp) _)
  have hde : d ≤ e := by omega
  linarith only [hb,hc,positive hp d,mono hp hde]

set_option maxRecDepth 8192 in
lemma commute (hp : 100 ≤ P) (hnp : n ≤ P) {a b : ℕ} (ha : a ≤ n^2) (hb : b ≤ n^2) :
    (a:ℝ)*b*tau P 1700 ≤ tau P 1650 := by
  have hc : (a:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast ha.trans (Nat.pow_le_pow_left hnp 2)
  have hd : (b:ℝ) ≤ (P:ℝ)^2 := by exact_mod_cast hb.trans (Nat.pow_le_pow_left hnp 2)
  have he := mul_le_mul hc hd (Nat.cast_nonneg _) (by positivity)
  rw [← pow_add] at he
  exact (mul_le_mul_of_nonneg_right he (positive hp _).le).trans (spare hp (by decide))

set_option maxRecDepth 8192 in
lemma rounding (hp : 100 ≤ P) {l : ℕ} (hl : l ≤ P+1) :
    5*((l:ℝ)*tau P 1650 + (l:ℝ)^2*tau P 1650) ≤ tau P 1600 := by
  have h₁ : (l:ℝ) ≤ (P:ℝ)+1 := by exact_mod_cast hl
  have h₂ : (l:ℝ) ≤ (P:ℝ)^2 := by nlinarith only [h₁,large hp]
  have h₃ : (l:ℝ)^2 ≤ (P:ℝ)^4 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2).trans_eq (by rw [← pow_mul])
  have h₄ := h₂.trans (pow_le_pow_right₀ (one hp) (by decide : 2 ≤ 4))
  have he : 5*((l:ℝ)+(l:ℝ)^2) ≤ (P:ℝ)^5 := by
    rw [pow_succ (P:ℝ) 4]
    linarith only [h₃,h₄,mul_le_mul_of_nonneg_left (large hp) (by positivity : 0 ≤ (P:ℝ)^4),
      show 0 ≤ (P:ℝ)^4 by positivity]
  rw [← add_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he (positive hp _).le).trans (spare hp (by decide))

set_option maxRecDepth 8192 in
lemma permitted (hp : 100 ≤ P) (hnp : n ≤ P)
    {l m : ℕ} (hl : l ≤ 4*P) (hm : m ≤ n^2) :
    2*(l*m+1) ≤ (P^4)^10 ∧ l ≤ 2*(P^4)^3 ∧ (l:ℝ)*m*P ≤ (P:ℝ)^5 := by
  have h₀ : 0 < P := by omega
  have h₁ : l ≤ P^2 := hl.trans (by rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  have h₂ := Nat.mul_le_mul h₁ (hm.trans (Nat.pow_le_pow_left hnp 2))
  rw [← pow_add] at h₂
  change l*m ≤ P^4 at h₂
  refine ⟨?_,?_,?_⟩
  · rw [← pow_mul]
    have h : 1 ≤ P^4 := one_le_pow₀ h₀
    refine le_trans (b := 4*P^4) (by omega) ?_
    exact (Nat.mul_le_mul_right _ (by omega : 4 ≤ P)).trans
      ((pow_succ' P 4).symm.le.trans (Nat.pow_le_pow_right h₀ (by decide)))
  · rw [← pow_mul]
    exact h₁.trans ((Nat.pow_le_pow_right h₀ (by decide : 2 ≤ 4*3)).trans (by omega))
  · have he := Nat.mul_le_mul_right P h₂
    rw [← pow_succ] at he
    exact_mod_cast he

end Scale
end
end HexRotation

end

section

namespace HexRotation
open RotationWord Module
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {ε : ℝ}

set_option maxRecDepth 8192 in
theorem pick_list (r : List I → ℕ) (depth : I → ℕ) (i₀ : I)
    (hzero : depth i₀ = 0) (h : r [i₀] < d) :
    ∃ L : List I, L.length ≤ d ∧ r L < d ∧ (∀ i ∈ L, depth i < L.length) ∧
      ∀ i, depth i ≤ L.length → r L ≤ r (i::L) := by
  suffices ∀ k : ℕ, ∀ L : List I, L.length + k ≤ d ∧ r L ≤ k →
      r L < d → (∀ i ∈ L, depth i < L.length) →
      ∃ T : List I, T.length ≤ d ∧ r T < d ∧ (∀ i ∈ T, depth i < T.length) ∧
        ∀ i, depth i ≤ T.length → r T ≤ r (i::T) by
    exact this (r [i₀]) [i₀] ⟨by simp; omega,le_rfl⟩ h (by simp [hzero])
  intro k
  induction k with
  | zero =>
    intro L hL hr ht
    exact ⟨L,by omega,hr,ht,fun _ _ => by omega⟩
  | succ k ih =>
    intro L hL hr ht
    by_cases ha : ∀ i, depth i ≤ L.length → r L ≤ r (i::L)
    · exact ⟨L,by omega,hr,ht,ha⟩
    push Not at ha
    obtain ⟨i,hi,hr'⟩ := ha
    refine ih (i::L) ⟨by rw [List.length_cons]; omega,by omega⟩ (hr'.trans hr) ?_
    intro j hj
    rw [List.length_cons]
    rcases List.mem_cons.mp hj with rfl|hj
    · omega
    exact (ht j hj).trans (Nat.lt_succ_self _)

set_option maxRecDepth 8192 in
theorem first_drop (R : Rot E) {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (h : gap (R^m) 1 ≤ δ) (hu : 2*ε+δ < gap R 1)
    (he : 0 ≤ ε) (P : Submodule ℝ E)
    (hp : ∀ x, ‖cycle R m x - P.starProjection x‖ ≤ ε*‖x‖) :
    finrank ℝ P < finrank ℝ E := by
  by_contra! hdim
  have htop := Submodule.eq_top_of_finrank_eq (P.finrank_le.antisymm hdim)
  have hd := (gap_nonneg _ _).trans h
  apply hu.not_ge
  apply gap_le (by positivity)
  intro x
  have hh := hp x
  rw [P.starProjection_eq_self_iff.mpr (by rw [htop]; trivial)] at hh
  have hi := cycle_invariant R hm h x hm
  rw [pow_one] at hi
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (R x) (R (cycle R m x)) x
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (R (cycle R m x)) (cycle R m x) x
  rw [norm_difference,norm_sub_rev x] at h₁
  rw [rot_one]
  linarith only [h₁,h₂,hi,hh]

end HexRotation

end

section

namespace HexRotation
open Module RotationWord

section Short
variable {J E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Action J E) {D d : ℕ} {M δ : ℝ}

set_option maxRecDepth 8192 in
theorem close_equivalence (h41 : Relations A D δ) (he : δ ≤ 1/100) :
    Equivalence (fun u v : {w : List J // w.length ≤ D} => A.close 4 u v) := by
  have hk : cutoff 4 = 1/16 := by norm_num [cutoff]
  constructor
  · intro u
    rw [Action.close,gap_self,hk]
    norm_num
  · intro u v hu
    unfold Action.close at *
    rwa [gap_symm]
  · intro u v w huv hvw
    have hsmall : cutoff 4 ≤ 1/10 := by rw [hk]; norm_num
    have h₁ := (near_estimates A h41 u.property v.property (huv.le.trans hsmall)).1
    have h₂ := (near_estimates A h41 v.property w.property (hvw.le.trans hsmall)).1
    rw [Action.close,hk]
    exact (gap_triangle _ (A.rot v.val) _).trans_lt (by linarith only [h₁,h₂,he])

variable [FiniteDimensional ℝ E]

set_option maxRecDepth 8192 in
theorem short_displacement (hd : finrank ℝ E ≤ d) (h41 : Relations A D δ)
    (he : δ ≤ 1/100) (hM : 0 ≤ M) (hs : ∀ a, ‖A.step a‖ ≤ M)
    (w : List J) (hw : w.length ≤ D) :
    ‖A.shift w‖ ≤ ((41^(d^2) : ℕ) : ℝ)*M + 2*δ := by
  obtain ⟨c,hc⟩ := classes_of_budget A hd le_rfl h41
  have hclose (u v : {w : List J // w.length ≤ D}) (h : c u = c v) : A.close 4 u v := by
    have hx : (1 : ℝ)/100 < cutoff 4 := by norm_num [cutoff]
    exact (hc u v h).1.trans_lt (he.trans_lt hx)
  obtain ⟨v,hv,hvr,hvw⟩ := A.short_representative c hclose (close_equivalence A h41 he) hw
  have hgap : gap (A.rot v) (A.rot w) ≤ 1/10 :=
    hvw.le.trans (by norm_num [cutoff])
  have hu := (A.shift_bound hs v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv.le) hM)
  have hh := norm_sub_le (A.shift v) (A.shift v - A.shift w)
  rw [sub_sub_cancel] at hh
  exact hh.trans (add_le_add hu (near_estimates A h41 hvr hw hgap).2)

end Short

section Small
variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (A : Action J E) (p : J → ℝ) {D d : ℕ} {M δ : ℝ}

end Small
end HexRotation

end

section

namespace Hexagon.Sparse
open Finset Equiv Law LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

set_option maxRecDepth 8192 in
theorem away (F G : V → ℝ) (Y : Finset V) (q : ℝ)
    (hq : (Y.card:ℝ) ≤ q) (hn : 2*q ≤ Fintype.card V)
    (hc : ∀ x ∉ Y, ∀ y ∉ Y, G x = G y) :
    (Fintype.card V:ℝ)*(∑ x ∈ univ \ Y, F x ^ 2) ≤
      16*(∑ x, F x)^2 + 16*q*(∑ x, F x^2) +
        16*Fintype.card V*(∑ x, (F x-G x)^2) := by
  let Z := univ \ Y
  have hs : (Fintype.card V:ℝ) ≤ 2*Z.card := by
    unfold Z
    rw [card_sdiff_of_subset (subset_univ _),card_univ,
      Nat.cast_sub (card_le_univ _)]
    linarith only [hn,hq]
  have hg : (Z.card:ℝ)*(∑ x ∈ Z, G x^2) = (∑ x ∈ Z, G x)^2 := by
    rcases Z.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    have he : ∀ y ∈ Z, G y = G x :=
      fun y hy => hc _ (mem_sdiff.mp hy).2 _ (mem_sdiff.mp hx).2
    rw [sum_congr rfl he,sum_congr rfl (show ∀ y ∈ Z, G y ^ 2 = G x ^ 2
      from fun y hy => congrArg (· ^ 2) (he y hy)),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    ring
  have h₂ : (∑ x ∈ Y, F x)^2 ≤ q*∑ x, F x^2 :=
    (sq_sum_le_card_mul_sum_sq (s:=Y) (f:=F)).trans
      (mul_le_mul hq (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)
        (le_trans (Nat.cast_nonneg _) hq))
  have h₃ : (∑ x ∈ Z, (F x-G x))^2 ≤ (Fintype.card V:ℝ)*∑ x, (F x-G x)^2 :=
    (sq_sum_le_card_mul_sum_sq (s:=Z) (f:=fun x => F x-G x)).trans
      (mul_le_mul (Nat.cast_le.mpr (card_le_univ _))
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have h₄ : (∑ x ∈ Z, G x)^2 ≤ 4*((∑ x, F x)^2 + (∑ x ∈ Y, F x)^2) +
      2*(∑ x ∈ Z, (F x-G x))^2 := by
    rw [sum_sub_distrib,← sum_sdiff (subset_univ Y)]
    change _ ≤ 4*(((∑ x ∈ Z, F x)+(∑ x ∈ Y, F x))^2 + _) + _
    linarith only [sq_nonneg ((∑ x ∈ Z, G x) - 2*∑ x ∈ Z, F x),
      sq_nonneg ((∑ x ∈ Z, F x)+2*∑ x ∈ Y, F x)]
  have h₅ := sum_le_sum (s:=Z) (fun x _ =>
    (show F x^2 ≤ 2*G x^2 + 2*(F x-G x)^2 by linarith only [sq_nonneg (F x-2*G x)]))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h₅
  have h₆ : (∑ x ∈ Z, (F x-G x)^2) ≤ ∑ x, (F x-G x)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h₇ := mul_le_mul (Nat.cast_le.mpr (card_le_univ Z)) h₆
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  change _*(∑ x ∈ Z, F x^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hs
    (sum_nonneg (s:=Z) fun x _ => sq_nonneg (F x)),hg,h₂,h₃,h₄,h₇,
    sq_nonneg (∑ x ∈ Z, (F x-G x)),
    mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α:=ℝ) Z.card)]

set_option maxRecDepth 8192 in
lemma outside (U : Finset V) (h f : V → ℝ)
    (hc : ∃ c, ∀ z ∉ U, f z = c) (hn : 0 < Fintype.card V)
    (hu : 2*U.card ≤ Fintype.card V) :
    let n := (Fintype.card V:ℝ)
    (∑ z, if z ∈ U then 0 else h z ^ 2) ≤ 30 * (∑ z, (h z-f z)^2) +
      30/n*(∑ z,h z)^2 + 30*U.card/n*(∑ z,h z^2) := by
  intro n
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  obtain ⟨c,hc⟩ := hc
  have ha := away h f U U.card le_rfl (by exact_mod_cast hu)
    (fun i hi j hj => (hc i hi).trans (hc j hj).symm)
  have he : (∑ z, if z ∈ U then 0 else h z ^ 2) = ∑ z ∈ univ \ U, h z^2 := by
    simp_rw [show ∀ z : V, (if z ∈ U then 0 else h z^2) = if z ∉ U then h z^2 else 0 by
      intro z; by_cases hz : z ∈ U <;> simp [hz]]
    rw [← sum_filter]
    exact sum_congr (by ext z; simp) (fun _ _ => rfl)
  rw [he]
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_add,mul_add,← mul_assoc n (30/n),mul_div_cancel₀ _ hn'.ne',
    ← mul_assoc n (30*U.card/n),mul_div_cancel₀ _ hn'.ne']
  change n*_ ≤ _ at ha
  linarith only [ha,sq_nonneg (∑ z,h z),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) U.card) (sum_nonneg (s:=univ) fun z _ => sq_nonneg (h z)),
    mul_nonneg hn'.le (sum_nonneg (s:=univ) fun z _ => sq_nonneg (h z-f z))]

end
end Hexagon.Sparse

end

section

namespace Hexagon
open RotationWord
open Finset Real Twenty
open scoped RealInnerProductSpace
noncomputable section

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Action J E} {w : J → ℝ} {n D d p : ℕ} {h k u : ℝ}

structure Spread (A : Action J E) (w : J → ℝ) (D d : ℕ) (u h k : ℝ) : Prop where
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jump : ∀ a, ‖A.step a‖ ≤ u
  mean : ‖∑ a, w a • A.step a‖ ≤ 1/(D:ℝ)^8
  variance : 2/5*((d:ℝ)*h) ≤ ∑ a, w a * ‖A.step a‖^2
  direction : ∀ x : E, (∑ a, w a * ⟪x,A.step a⟫^2) ≤ 7*k*‖x‖^2

end
end Hexagon

end

section

namespace Hexagon
open RotationWord Module Real Finset
open scoped RealInnerProductSpace
noncomputable section

set_option maxRecDepth 8192 in
def room (P k r : ℕ) := 1 / ((P:ℝ)^k * 2^r)

structure Stage {J E : Type} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : Action J E) (w : J → ℝ) (n P d : ℕ) (u h : ℝ) : Prop where
  rank : finrank ℝ E ≤ d
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1
  jump : ∀ a, ‖A.step a‖ ≤ u
  mean : ‖∑ a, w a • A.step a‖ ≤ room P 20 (finrank ℝ E)
  variance : 2/5*((d:ℝ)*(h/2)) + (finrank ℝ E:ℝ)*h/10 ≤ ∑ a, w a * ‖A.step a‖^2
  direction : ∀ x : E, (∑ a, w a * ⟪x,A.step a⟫^2) ≤ 7*(2*log n*h^2)*‖x‖^2
  powers : ∀ v : List J, v.length ≤ (P^10)^10 →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n^2 ∧
      gap (A.rot v ^ m) 1 ≤ room P 1850 (finrank ℝ E) ∧
      ‖A.shift (repeatWord v m)‖ ≤ room P 800 (finrank ℝ E)

set_option maxRecDepth 8192 in
def Middle {J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Action J E) (n P : ℕ) : Prop :=
  ∃ v : List J, v.length ≤ 2*P ∧ cutoff n ≤ gap (A.rot v) 1 ∧ gap (A.rot v) 1 ≤ 1/10

set_option maxRecDepth 8192 in
def RankDrop : Prop :=
  ∀ {J E : Type} [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n P d : ℕ} {u h : ℝ} (A : Action J E) (w : J → ℝ),
    100000000 ≤ log n → P = n^100000000000 → u = (n:ℝ)^1000000000 →
    1 ≤ d → 1/log n ≤ h → (d:ℝ) ≤ 2/h → Stage A w n P d u h → Middle A n P →
    ∃ U : Submodule ℝ E, finrank ℝ U < finrank ℝ E ∧
      ∃ B : Action J U, Stage B w n P d u h

variable {n P d k r : ℕ} {h : ℝ}

set_option maxRecDepth 8192 in
theorem room_le (hp : (2:ℝ) ≤ P) {i : ℕ} (hi : i ≤ k) :
    room P k r ≤ 1/(P:ℝ)^i := by
  have h₁ : (1:ℝ) ≤ P := by linarith only [hp]
  exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le h₁) _)
    ((pow_le_pow_right₀ h₁ hi).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))))

set_option maxRecDepth 8192 in
theorem rank_factor (hn : 0 < (n:ℝ)) (hh : 1/log n ≤ h)
    (hl : 0 < log n) (hd : (d:ℝ) ≤ 2/h) :
    (2:ℝ)^d ≤ (n:ℝ)^2 := by
  have h₀ : 0 < h := (one_div_pos.mpr hl).trans_le hh
  have h₁ : (d:ℝ) ≤ 2*log n := by
    apply le_of_mul_le_mul_right _ h₀
    linarith only [(div_le_iff₀ hl).mp hh,(le_div_iff₀ h₀).mp hd]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith only [log_two_lt_d9])).trans h₁

set_option maxRecDepth 8192 in
theorem reserve (hp : (2:ℝ) ≤ P) (hr : (2:ℝ)^r ≤ (P:ℝ)^2) {i : ℕ}
    (hi : k+2 ≤ 10*i) : 1/(((P^10:ℕ):ℝ)^i) ≤ room P k r := by
  have h₁ : (1:ℝ) ≤ P := by linarith only [hp]
  rw [Nat.cast_pow,← pow_mul]
  unfold room
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans
    ((pow_add (P:ℝ) k 2).symm.le.trans (pow_le_pow_right₀ h₁ hi))

end
end Hexagon

end

section

namespace Hexagon.Variance
open Law Finset Equiv LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

set_option maxRecDepth 8192 in
def invariant (f : Tuple V r → PairOp V) : Prop :=
  ∀ (g : Perm V) X i j x z, f (onTuple r g X) (g i) (g j) (g x) (g z) = f X i j x z

set_option maxRecDepth 8192 in
def fringe (X : Tuple V r) (i j x : V) : Finset V :=
  insert x (insert i (insert j (univ.map X)))

set_option maxRecDepth 8192 in
def symm (H : Tuple V r → PairOp V) (X : Tuple V r) : PairOp V :=
  fun i j x z => (Prob.unif V).E (fun g => H (onTuple r g X) (g i) (g j) (g x) (g z))

set_option maxRecDepth 8192 in
def dist (H F : PairOp V) :=
  ∑ i, ∑ j, ∑ x, ∑ z, (H i j x z - F i j x z)^2

set_option maxRecDepth 8192 in
def bad (X : Tuple V r) (G : Kernel V) :=
  ∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0:ℝ) else ∑ p, G x p z ^ 2

set_option maxRecDepth 8192 in
def lines (G : Kernel V) :=
  ∑ p, ∑ z, (∑ x, G x p z)^2

end
end Hexagon.Variance

end

section

namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {G : Kernel V} {H : PairOp V}

set_option maxRecDepth 8192 in
lemma single (h : Represents G H) (x z : V) :
    (∑ i, ∑ j, H i j x z ^ 2) = ∑ p, G x p z ^ 2 := by
  have pick (B : V → V → ℝ) :
      (∑ i, ∑ j, model 1 0 x z i j * B i j) = B x z := by
    simpa only [act,one_mul,zero_mul,add_zero] using act_model 1 0 B x z
  have he (i j : V) : act H (model 1 0 x z) i j = H i j x z := by
    unfold act
    simp_rw [mul_comm (H i j _ _) (model 1 0 x z _ _)]
    exact pick (H i j)
  have hp (p : Test V) := pick (fun i j => G i p j)
  have hx := h (model 1 0 x z)
  simp_rw [he,hp] at hx
  exact hx

set_option maxRecDepth 8192 in
lemma right_sums (h : Represents G H) (hz : ∀ x p, ∑ z, G x p z = 0) :
    (∑ i, ∑ j, ∑ x, (∑ z, H i j x z)^2) = 0 := by
  have aux (x : V) : (∑ i, ∑ j, (∑ z, H i j x z)^2) = 0 := by
    have he := h (fun y _ => if x = y then 1 else 0)
    simp only [act,← sum_mul,← mul_sum,hz] at he
    simpa [ite_mul,mul_ite] using he
  have hh : (∑ p : V × V, ∑ x, (∑ z, H p.1 p.2 x z)^2) = 0 := by
    rw [sum_comm]
    simp only [Fintype.sum_prod_type,aux,sum_const_zero]
  simpa only [Fintype.sum_prod_type] using hh

set_option maxRecDepth 8192 in
lemma left_sums (h : Represents G H) :
    (∑ i, ∑ j, ∑ z, (∑ x, H i j x z)^2) = lines G := by
  have aux (z : V) : (∑ i, ∑ j, (∑ x, H i j x z)^2) = ∑ p, (∑ x, G x p z)^2 := by
    have he := h (fun _ y => if z = y then 1 else 0)
    simpa [act,ite_mul,mul_ite] using he
  have hh : (∑ p : V × V, ∑ z, (∑ x, H p.1 p.2 x z)^2) = lines G := by
    rw [sum_comm]
    simp only [Fintype.sum_prod_type,aux]
    exact sum_comm
  simpa only [Fintype.sum_prod_type] using hh

set_option maxRecDepth 8192 in
def invalid (X : Tuple V r) (H : PairOp V) :=
  ∑ i, ∑ j, ∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0:ℝ) else H i j x z ^ 2

set_option maxRecDepth 8192 in
lemma invalid_eq (X : Tuple V r) (H : PairOp V) :
    invalid X H =
      ∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0:ℝ) else
        ∑ i, ∑ j, H i j x z ^ 2 := by
  let t (p q : V × V) := if q.1 ≠ q.2 ∧ q.1 ∉ Set.range X ∧ q.2 ∉ Set.range X
                           then (0:ℝ) else H p.1 p.2 q.1 q.2 ^ 2
  have he : (∑ p, ∑ q, t p q) = ∑ q, ∑ p, t p q := sum_comm
  simp only [Fintype.sum_prod_type,t] at he
  refine he.trans (sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_)
  split <;> simp_all only [sum_const_zero]

set_option maxRecDepth 8192 in
lemma invalid_root (X : Tuple V r) (h : Represents G H) : invalid X H = bad X G := by
  rw [invalid_eq]
  simp only [single h,bad]

end
end Hexagon.Variance

end

end BabaiDiameter
