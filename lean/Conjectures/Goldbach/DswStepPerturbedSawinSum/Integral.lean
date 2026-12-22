import Conjectures.Goldbach.DswStepPerturbedSawinSum.Coordinates
import Conjectures.Goldbach.DswStepPerturbedSawinSum.Transitions
import Conjectures.Goldbach.DswStepPerturbedSawinSum.SingleRow

/- RankTransport -/
section
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Rank.Chart
variable {B R : Type*} [Fintype B] [CommRing R]
namespace Frame
variable (F : Frame B R)

private lemma undo (A D : B → B → R)
    (h : ∀ i j, ∑ k, D j k * A k i = if j = i then 1 else 0) (i : B) :
    (∑ k, C (A k i) * ∑ j, C (D j k) * X (y j) : RingOf B R) = X (y i) := by
  simp_rw [mul_sum, ← mul_assoc, ← map_mul]
  rw [sum_comm]
  simp_rw [mul_comm (A _ i), ← sum_mul, ← map_sum, h]
  simp [apply_ite C, ite_mul]

theorem new_old (j : Axis B) : bind₁ F.new (F.old j) = X j := by
  rcases j with i | i | b
  · simp only [old, map_sum, map_mul, bind₁_C_right, bind₁_X_right, y, new]
    exact undo F.P F.Q (fun j k => F.qp k j) i
  · simp only [old, l, x, z, map_add, map_sub, map_mul, bind₁_C_right, bind₁_X_right, new]
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    ring
  · rw [old, bind₁_X_right, new]

theorem old_new (j : Axis B) : bind₁ F.old (F.new j) = X j := by
  rcases j with i | i | b
  · simp only [new, map_sum, map_mul, bind₁_C_right, bind₁_X_right, y, old]
    exact undo F.Q F.P (fun j k => F.pq k j) i
  · simp only [new, l, x, z, map_add, map_sub, map_mul, bind₁_C_right, bind₁_X_right, old]
    rw [show ∀ a b c : RingOf B R, a-b+c+b-c=a by intros; abel,
      ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  · rw [new, bind₁_X_right, old]

theorem to_reduced (P : RingOf B R) : bind₁ F.new (bind₁ F.old P) = P := by
  simp only [bind₁_bind₁, new_old, bind₁_X_left, AlgHom.id_apply]

theorem from_reduced (P : RingOf B R) : bind₁ F.old (bind₁ F.new P) = P := by
  simp only [bind₁_bind₁, old_new, bind₁_X_left, AlgHom.id_apply]

theorem potential_old : bind₁ F.old (potential B R) = F.original := by
  simp only [potential, original, map_sum, map_mul, bind₁_X_right, y, l, old]
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem potential_new : bind₁ F.new F.original = potential B R := by
  rw [← F.potential_old, F.to_reduced]

def direction (c : Axis B → R) (P : RingOf B R) : RingOf B R :=
  ∑ j, C (c j) * pderiv j P

lemma direction_X (c : Axis B → R) (j : Axis B) :
    direction c (X j) = C (c j) := by
  simp [direction, pderiv_X, Pi.single_apply, mul_ite]

lemma direction_mul (c : Axis B → R) (P Q : RingOf B R) :
    direction c (P*Q) = direction c P * Q + P * direction c Q := by
  simp only [direction, pderiv_mul, mul_add, sum_add_distrib, sum_mul, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

lemma chain (j : Axis B) (c : Axis B → R) (hc : ∀ i, pderiv j (F.old i) = C (c i))
    (P : RingOf B R) :
    pderiv j (bind₁ F.old P) = bind₁ F.old (direction c P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [direction]
  | add P Q ih jh =>
    have hd : direction c (P+Q) = direction c P + direction c Q := by
      simp [direction, mul_add, sum_add_distrib]
    rw [hd, map_add, map_add, map_add, ih, jh]
  | mul_X P i ih =>
    rw [direction_mul, direction_X, map_mul, pderiv_mul, bind₁_X_right, hc, ih,
      map_add, map_mul, map_mul, bind₁_X_right, bind₁_C_right]

def pivotDir (i : B) : Axis B → R := fun j =>
  if j = l i then ↑((F.s i)⁻¹) else 0

def xDir (B R : Type*) [CommRing R] : Axis B → R
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr b) => if b then 1 else 0

def affineDir (k : B) : Axis B → R
  | Sum.inl i => F.P k i
  | Sum.inr _ => 0

lemma pivot_deriv (i : B) (P : RingOf B R) :
    pderiv (l i) (bind₁ F.old P) =
      bind₁ F.old (C (↑((F.s i)⁻¹) : R) * pderiv (l i) P) := by
  have hc (j : Axis B) : pderiv (l i) (F.old j) = C (F.pivotDir i j) := by
    rcases j with k | k | b
    · simp [old, pivotDir, y, l, pderiv_X]
    · by_cases hk : k = i
      · subst k
        simp [old, pivotDir, l, x, z, pderiv_X]
      · simp [old, pivotDir, l, x, z, hk, pderiv_X]
    · simp [old, pivotDir, l, pderiv_X]
  rw [F.chain _ _ hc]
  simp [direction, pivotDir, apply_ite C, ite_mul]

lemma x_deriv (P : RingOf B R) :
    pderiv (x B) (bind₁ F.old P) =
      bind₁ F.old (pderiv (x B) P - ∑ i : B, pderiv (l i) P) := by
  have hc (j : Axis B) : pderiv (x B) (F.old j) = C (xDir B R j) := by
    rcases j with i | i | b
    · simp [old, xDir, y, x, pderiv_X]
    · simp [old, xDir, x, z, l, pderiv_X]
    · cases b <;> simp [old, xDir, x, pderiv_X]
  rw [F.chain _ _ hc]
  congr 1
  simp [direction, Fintype.sum_sum_type, xDir, x, l, sum_neg_distrib]
  abel

lemma y_deriv (k : B) (P : RingOf B R) :
    pderiv (y k) (bind₁ F.old P) =
      bind₁ F.old (∑ i, C (F.P k i) * pderiv (y i) P) := by
  have hc (j : Axis B) : pderiv (y k) (F.old j) = C (F.affineDir k j) := by
    rcases j with i | i | b <;>
      simp [old, affineDir, y, x, z, l, pderiv_X, Pi.single_apply, mul_ite]
  rw [F.chain _ _ hc]
  simp [direction, Fintype.sum_sum_type, affineDir, y]

lemma potential_l (i : B) :
    pderiv (l i) (potential B R) = X (y i) := by
  simp [potential, pderiv_X, Pi.single_apply, l, y, mul_ite]

lemma potential_y (i : B) :
    pderiv (y i) (potential B R) = X (l i) := by
  simp [potential, pderiv_X, Pi.single_apply, l, y]

lemma potential_x : pderiv (x B) (potential B R) = 0 := by
  simp [potential, pderiv_X, x, l, y]

theorem pivot_action (δ : R) (i : B) (P : RingOf B R) :
    F.eulerPart (l i) δ (bind₁ F.old P) =
      bind₁ F.old ((X (l i) + X (x B) - C (F.a i) * X (z B)) *
        (C δ * pderiv (l i) P + X (y i) * P)) := by
  rw [eulerPart, affinePart, ← F.potential_old, F.pivot_deriv, F.pivot_deriv,
    potential_l]
  simp only [map_add, map_mul, map_sub, bind₁_C_right, bind₁_X_right, l, x, z, old]
  ring

theorem star_action (δ : R) (P : RingOf B R) :
    F.eulerPart (x B) δ (bind₁ F.old P) =
      bind₁ F.old (X (x B) * (C δ * pderiv (x B) P -
        ∑ i : B, (C δ * pderiv (l i) P + X (y i) * P))) := by
  rw [eulerPart, affinePart, ← F.potential_old, F.x_deriv, F.x_deriv, potential_x]
  have hx : F.old (x B) = X (x B) := rfl
  simp only [potential_l, map_sub, map_add, map_mul, map_sum, map_zero, bind₁_X_right,
    bind₁_C_right, sum_add_distrib, ← mul_sum, ← sum_mul, hx]
  ring

theorem affine_action (δ : R) (k : B) (P : RingOf B R) :
    F.affinePart (y k) δ (bind₁ F.old P) =
      bind₁ F.old (∑ i, C (F.P k i) * (C δ * pderiv (y i) P + X (l i) * P)) := by
  rw [affinePart, ← F.potential_old, F.y_deriv, F.y_deriv]
  simp only [potential_y, map_add, map_mul, map_sum, bind₁_C_right, bind₁_X_right,
    mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

private lemma recover (A D : B → B → R)
    (h : ∀ i j, ∑ k, A i k * D k j = if i = j then 1 else 0)
    (d : B → R) (k : B) :
    (∑ i, A k i * ∑ j, D i j * d j) = d k := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, h]
  simp [ite_mul]

theorem ofMinor_original (A D : B → B → R) (s : B → Rˣ) (c d : B → R)
    (h : ∀ i j, ∑ k, A i k * D k j = if i = j then 1 else 0)
    (g : ∀ i j, ∑ k, D i k * A k j = if i = j then 1 else 0)
    (hs : ∀ i, -(∑ j, D i j * c j) = ↑(s i)) :
    (ofMinor A D s d h g).original =
      ∑ k, X (y k) * ((∑ i, C (A k i) * X (l i)) +
        C (c k) * X (x B) + C (d k) * X (z B)) := by
  rw [original_expand]
  apply sum_congr rfl
  intro k _
  have hx : -(∑ i, A k i * ↑(s i)) = c k := by
    simp_rw [← hs, mul_neg, sum_neg_distrib, neg_neg]
    exact recover A D h c k
  have hz (i : B) (u : R) : A k i * ↑(s i) * (↑((s i)⁻¹) * u) = A k i * u := by
    rw [mul_assoc, ← mul_assoc (↑(s i) : R), Units.mul_inv, one_mul]
  have hp (i : B) : A k i * ↑(s i) * ↑((s i)⁻¹) = A k i := by
    rw [mul_assoc, Units.mul_inv, mul_one]
  simp only [ofMinor, hp, hx, hz, recover A D h]

def scale (u v : R) : Axis B → RingOf B R
  | Sum.inl i => C u * X (y i)
  | Sum.inr i => C v * X (Sum.inr i)

theorem old_bidegree (u v : R) (P : RingOf B R) :
    bind₁ (scale u v) (bind₁ F.old P) = bind₁ F.old (bind₁ (scale u v) P) := by
  rw [bind₁_bind₁, bind₁_bind₁]
  congr 2
  funext j
  rcases j with i | i | b
  · simp only [old, scale, map_mul, map_sum, bind₁_C_right, bind₁_X_right, y, mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  · simp only [old, scale, map_mul, map_add, map_sub, bind₁_C_right, bind₁_X_right, l, x, z]
    ring
  · simp [old, scale]

theorem new_bidegree (u v : R) (P : RingOf B R) :
    bind₁ (scale u v) (bind₁ F.new P) = bind₁ F.new (bind₁ (scale u v) P) := by
  calc
    _ = bind₁ F.new (bind₁ F.old (bind₁ (scale u v) (bind₁ F.new P))) :=
      (F.to_reduced _).symm
    _ = _ := by rw [← F.old_bidegree, F.from_reduced]

end Frame
end Fruit.Rank.Chart

namespace Fruit.Rank.Line

open Fruit.Rank.Chart

variable {B R : Type*} [Fintype B] [CommRing R]

/- Restore the missing exponent of Z. Admissibility ensures no truncation
is used when passing through a multiplication by Z. -/
def exps (t : ℕ) (w u : B →₀ ℕ) (k : ℕ) : Axis B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j : Axis B => match j with
    | Sum.inl i => u i
    | Sum.inr (Sum.inl i) => w i
    | Sum.inr (Sum.inr true) => k
    | Sum.inr (Sum.inr false) => u.degree + Fintype.card B - (w.degree+k+t))

lemma exps_y (t : ℕ) (w u : B →₀ ℕ) (k : ℕ) (i : B) :
    exps t w u k (y i) = u i := rfl

lemma exps_l (t : ℕ) (w u : B →₀ ℕ) (k : ℕ) (i : B) :
    exps t w u k (l i) = w i := rfl

lemma exps_x (t : ℕ) (w u : B →₀ ℕ) (k : ℕ) :
    exps t w u k (x B) = k := rfl

lemma exps_z (t : ℕ) (w u : B →₀ ℕ) (k : ℕ) :
    exps t w u k (z B) = u.degree + Fintype.card B - (w.degree+k+t) := rfl

lemma exps_injective (t : ℕ) : Function.Injective
    (fun q : RawIndex B => exps t q.1 q.2.1 q.2.2) := by
  rintro ⟨w,u,k⟩ ⟨w',u',k'⟩ h
  change exps t w u k = exps t w' u' k' at h
  have hw : w = w' := Finsupp.ext fun i => DFunLike.congr_fun h (l i)
  have hu : u = u' := Finsupp.ext fun i => DFunLike.congr_fun h (y i)
  have hk : k = k' := DFunLike.congr_fun h (x B)
  rw [hw,hu,hk]

omit [Fintype B] in
private lemma axes_ext {f g : Axis B →₀ ℕ}
    (hy : ∀ i, f (y i) = g (y i)) (hl : ∀ i, f (l i) = g (l i))
    (hx : f (x B) = g (x B)) (hz : f (z B) = g (z B)) : f = g := by
  ext j
  rcases j with i | i | b
  · exact hy i
  · exact hl i
  · cases b
    · exact hz
    · exact hx

lemma exps_inc_l (t : ℕ) (w u : B →₀ ℕ) (k : ℕ) (i : B) :
    exps t (w+inc i) u k = inc (l i) + exps (t+1) w u k := by
  apply axes_ext
  · intro j
    rw [Finsupp.add_apply, exps_y, exps_y]
    simp [inc, l, y]
  · intro j
    rw [Finsupp.add_apply, exps_l, exps_l, Finsupp.add_apply]
    simp [inc, l, Finsupp.single_apply, add_comm]
  · rw [Finsupp.add_apply, exps_x, exps_x]
    simp [inc,l,x]
  · rw [Finsupp.add_apply, exps_z, exps_z, map_add, degree_inc,
      show inc (l i) (z B) = 0 by simp [inc,l,z]]
    omega

lemma exps_inc_y (t : ℕ) (w u : B →₀ ℕ) (k : ℕ) (i : B) :
    exps (t+1) w (u+inc i) k = inc (y i) + exps t w u k := by
  apply axes_ext
  · intro j
    rw [Finsupp.add_apply, exps_y, exps_y, Finsupp.add_apply]
    simp [inc,y,Finsupp.single_apply,add_comm]
  · intro j
    rw [Finsupp.add_apply, exps_l, exps_l]
    simp [inc,l,y]
  · rw [Finsupp.add_apply, exps_x, exps_x]
    simp [inc,y,x]
  · rw [Finsupp.add_apply, exps_z, exps_z, map_add, degree_inc,
      show inc (y i) (z B) = 0 by simp [inc,y,z]]
    omega

lemma exps_inc_x (t : ℕ) (w u : B →₀ ℕ) (k : ℕ) :
    exps t w u (k+1) = inc (x B) + exps (t+1) w u k := by
  apply axes_ext
  · intro j
    rw [Finsupp.add_apply, exps_y, exps_y]
    simp [inc,x,y]
  · intro j
    rw [Finsupp.add_apply, exps_l, exps_l]
    simp [inc,x,l]
  · rw [Finsupp.add_apply, exps_x, exps_x]
    simp [inc,add_comm]
  · rw [Finsupp.add_apply, exps_z, exps_z, show inc (x B) (z B) = 0 by simp [inc,x,z]]
    omega

lemma exps_inc_z (t : ℕ) (w u : B →₀ ℕ) (k : ℕ)
    (h : w.degree+k+(t+1) ≤ u.degree + Fintype.card B) :
    exps t w u k = inc (z B) + exps (t+1) w u k := by
  apply axes_ext
  · intro j
    rw [Finsupp.add_apply, exps_y, exps_y]
    simp [inc,z,y]
  · intro j
    rw [Finsupp.add_apply, exps_l, exps_l]
    simp [inc,z,l]
  · rw [Finsupp.add_apply, exps_x, exps_x]
    simp [inc,z,x]
  · rw [Finsupp.add_apply, exps_z, exps_z, show inc (z B) (z B) = 1 from Finsupp.single_eq_same]
    omega

def encode (B R : Type*) [Fintype B] [CommRing R] (t : ℕ) :
    Raw B R →ₗ[R] RingOf B R :=
  Finsupp.linearCombination R (fun q : RawIndex B => monomial (exps t q.1 q.2.1 q.2.2) 1)

lemma encode_term (t : ℕ) (w u : B →₀ ℕ) (k : ℕ) :
    encode B R t (term R w u k) = monomial (exps t w u k) 1 := by
  rw [encode, term, Finsupp.linearCombination_single, one_smul]

theorem encode_inj (B R : Type*) [Fintype B] [CommRing R] (t : ℕ) :
    Function.Injective (encode B R t) :=
  by
    have h := (MvPolynomial.basisMonomials (Axis B) R).linearIndependent.comp _ (exps_injective t)
    rw [MvPolynomial.coe_basisMonomials] at h
    exact h

lemma encode_rel (t : ℕ) (δ : R) (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    encode B R t (relation δ i w u k) =
      C δ * pderiv (y i) (encode B R (t+1) (term R w u k)) +
        X (l i) * encode B R (t+1) (term R w u k) := by
  rw [relation, map_add, map_smul, encode_term, encode_term, encode_term, pderiv_monomial,
    exps_y, exps_inc_l, MvPolynomial.smul_eq_C_mul, C_mul_monomial, C_mul_monomial,
    mul_one, one_mul, X, monomial_mul_monomial, one_mul, add_comm]
  by_cases h : u i = 0
  · simp [inc,h]
  have he : exps (t+1) w u k - inc (y i) = exps t w (u-inc i) k := by
    have hh := exps_inc_y t w (u-inc i) k i
    rw [tsub_add_cancel_of_le (inc_le h), add_comm (inc _)] at hh
    rw [hh, drop_inc]
  simp only [inc] at he ⊢
  rw [he]

lemma encode_drive (t : ℕ) (δ : R) (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    encode B R (t+1) (drive δ i w u k) =
      C δ * pderiv (l i) (encode B R t (term R w u k)) +
        X (y i) * encode B R t (term R w u k) := by
  rw [drive, map_add, map_smul, encode_term, encode_term, encode_term, pderiv_monomial,
    exps_l, exps_inc_y, MvPolynomial.smul_eq_C_mul, C_mul_monomial, C_mul_monomial,
    mul_one, one_mul, X, monomial_mul_monomial, one_mul, add_comm]
  by_cases h : w i = 0
  · simp [inc,h]
  have he : exps t w u k - inc (l i) = exps (t+1) (w-inc i) u k := by
    have hh := exps_inc_l t (w-inc i) u k i
    rw [tsub_add_cancel_of_le (inc_le h), add_comm (inc _)] at hh
    rw [hh, drop_inc]
  simp only [inc] at he ⊢
  rw [he]

lemma drive_block {t H : ℕ} (δ : R) (i : B) (w u : B →₀ ℕ) (k : ℕ) (hu : u.degree ≤ H)
    (h : w.degree+k+t ≤ u.degree + Fintype.card B) :
    drive δ i w u k ∈ rawBlock B R (t+1) (H+1) := by
  apply Submodule.add_mem
  · apply Submodule.subset_span
    refine ⟨w,u+inc i,k,?_,?_,rfl⟩ <;> rw [map_add, degree_inc] <;> omega
  · by_cases hi : w i = 0
    · rw [hi, Nat.cast_zero, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    have hv := sub_degree (inc_le hi)
    rw [degree_inc] at hv
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w-inc i,u,k,by omega,by omega,rfl⟩)

lemma encode_X (t : ℕ) (A : Raw B R) :
    encode B R t (mulX B R A) = X (x B) * encode B R (t+1) A := by
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, mul_add]
  | single j c =>
    rcases j with ⟨w,u,k⟩
    have he : Finsupp.single (w,u,k) c = c • term R w u k := by
      rw [term, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hx : mulX B R (term R w u k) = term R w u (k+1) := by
      rw [mulX, term, Finsupp.linearCombination_single, one_smul]
    rw [he, map_smul, hx, map_smul, map_smul, encode_term, encode_term, exps_inc_x,
      mul_smul_comm, X, monomial_mul_monomial, one_mul, inc]

lemma encode_L (t : ℕ) (i : B) (A : Raw B R) :
    encode B R t (mulL R i A) = X (l i) * encode B R (t+1) A := by
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, mul_add]
  | single j c =>
    rcases j with ⟨w,u,k⟩
    have he : Finsupp.single (w,u,k) c = c • term R w u k := by
      rw [term, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hl : mulL R i (term R w u k) = term R (w+inc i) u k := by
      rw [mulL, term, Finsupp.linearCombination_single, one_smul]
    rw [he, map_smul, hl, map_smul, map_smul, encode_term, encode_term, exps_inc_l,
      mul_smul_comm, X, monomial_mul_monomial, one_mul, inc]

lemma encode_Z {t H : ℕ} {A : Raw B R} (hA : A ∈ rawBlock B R (t+1) H) :
    encode B R t A = X (z B) * encode B R (t+1) A := by
  induction hA using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨w,u,k,_,hk,rfl⟩ := hq
    rw [encode_term, encode_term, exps_inc_z t w u k hk, X, monomial_mul_monomial, one_mul, inc]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, hu, hv, map_add, mul_add]
  | smul r u _ hu => rw [map_smul, hu, map_smul, mul_smul_comm]

def positive : Option B → Axis B
  | none => x B
  | some i => l i

def realize (F : Frame B R) (t : ℕ) : Raw B R →ₗ[R] RingOf B R :=
  (bind₁ F.old).toLinearMap.comp (encode B R t)

lemma realize_apply (F : Frame B R) (t : ℕ) (A : Raw B R) :
    realize F t A = bind₁ F.old (encode B R t A) := rfl

lemma realize_inj (F : Frame B R) (t : ℕ) : Function.Injective (realize F t) := by
  intro A B' h
  rw [realize_apply, realize_apply] at h
  have he := congrArg (bind₁ F.new) h
  rw [F.to_reduced, F.to_reduced] at he
  exact encode_inj _ _ _ he

theorem realize_relation (F : Frame B R) (t : ℕ) (δ : R) (j : B) (w u : B →₀ ℕ) (k : ℕ) :
    realize F t (∑ i, F.P j i • relation δ i w u k) =
      F.affinePart (y j) δ (realize F (t+1) (term R w u k)) := by
  rw [realize_apply, realize_apply, F.affine_action, map_sum]
  simp only [map_smul, encode_rel, MvPolynomial.smul_eq_C_mul]

theorem realize_pivot (F : Frame B R) (t : ℕ) (δ : R) (i : B) (w u : B →₀ ℕ) (k : ℕ)
    (hk : w.degree+k+t ≤ u.degree + Fintype.card B) :
    realize F t (rawColumn F.a δ (some i) (term R w u k)) =
      F.eulerPart (l i) δ (realize F t (term R w u k)) := by
  have hz := encode_Z (drive_block δ i w u k le_rfl hk)
  rw [raw_pivot, realize_apply, realize_apply, F.pivot_action, map_sub, map_add, map_smul, encode_L,
    encode_X, hz, encode_drive, MvPolynomial.smul_eq_C_mul]
  congr 1
  ring

theorem realize_star (F : Frame B R) (t : ℕ) (δ : R) (w u : B →₀ ℕ) (k : ℕ) :
    realize F t (rawColumn F.a δ none (term R w u k)) =
      F.eulerPart (x B) δ (realize F t (term R w u k)) := by
  have hx : X (x B) * pderiv (x B) (encode B R t (term R w u k)) =
      (k : R) • encode B R t (term R w u k) := by
    rw [encode_term, X_mul_pderiv_monomial, exps_x, Nat.cast_smul_eq_nsmul]
  rw [raw_star, realize_apply, realize_apply, F.star_action, map_sub, map_smul, map_sum]
  congr 1
  simp only [encode_X, encode_drive, ← mul_sum, mul_sub, mul_left_comm (X (x B)) (C δ), hx,
    MvPolynomial.smul_eq_C_mul, map_mul, mul_assoc]

theorem realize_column (F : Frame B R) (t : ℕ) (δ : R) (j : Option B)
    {H : ℕ} {A : Raw B R} (hA : A ∈ rawBlock B R t H) :
    realize F t (rawColumn F.a δ j A) =
      F.eulerPart (positive j) δ (realize F t A) := by
  induction hA using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨w,u,k,_,hk,rfl⟩ := hq
    cases j with
    | none => exact realize_star F t δ w u k
    | some i => exact realize_pivot F t δ i w u k hk
  | zero => simp [Frame.eulerPart, Frame.affinePart]
  | add A B' _ _ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add]
    simp only [Frame.eulerPart, Frame.affinePart, map_add]
    ring
  | smul r A _ h =>
    rw [map_smul, map_smul, h, map_smul]
    simp only [Frame.eulerPart, Frame.affinePart, MvPolynomial.smul_eq_C_mul, pderiv_C_mul]
    ring

/- The actual top polynomial, in the original column coordinates, has
a unique representative after elimination of the affine directions. -/
theorem unique_representative (F : Frame B R) (δ : R) {t H : ℕ} {A : Raw B R}
    (hA : A ∈ rawBlock B R t H) :
    ∃! r : Space B R, r ∈ block B R t H ∧
      realize F t A - realize F t (insertZero B R r) ∈
        (boundaries B δ t H).map (realize F t) := by
  refine ⟨project δ A,⟨project_block δ t H hA,?goal⟩,?uniq⟩
  case goal => exact ⟨_,difference δ hA,map_sub _ _ _⟩
  case uniq =>
    rintro r ⟨_,D,hD,he⟩
    rw [← map_sub] at he
    have h := (realize_inj F t he)
    rw [← kernel] at hD
    have hz := LinearMap.mem_ker.mp hD.2
    rw [h, map_sub, section_project] at hz
    exact (sub_eq_zero.mp hz).symm

end Fruit.Rank.Line
end
end

/- FiberRetract -/
section
open Finset
noncomputable section
namespace Fruit.Fiber.Koszul

/-- D gives the monic coordinate relations and S divides by them.
The matrix P expresses the original directions in these coordinates. -/
structure Splitting (B R V : Type) [Fintype B] [DecidableEq B] [CommRing R] [AddCommGroup V] [Module R V] where
  D : B → Module.End R V
  S : B → Module.End R V
  P : B → B → R
  Q : B → B → R
  pq : ∀ i j, ∑ k, P i k * Q k j = if i = j then 1 else 0
  qp : ∀ i j, ∑ k, Q i k * P k j = if i = j then 1 else 0
  ds : ∀ i, S i * D i = 1
  comm : ∀ i j, D i * D j = D j * D i
  cross : ∀ i j, i ≠ j → S i * D j = D j * S i

namespace Splitting

variable {B R V : Type} [Fintype B] [LinearOrder B] [CommRing R] [AddCommGroup V] [Module R V]
variable (A : Splitting B R V)

def rest (i : B) := 1 - A.D i * A.S i

def reduce : List B → Module.End R V
  | [] => 1
  | i :: l => A.rest i * reduce l

lemma rest_D (i : B) : A.rest i * A.D i = 0 := by
  rw [rest,sub_mul,one_mul,mul_assoc,A.ds,mul_one,sub_self]

lemma rest_other {i j : B} (h : i ≠ j) : A.rest i * A.D j = A.D j * A.rest i := by
  rw [rest,sub_mul,mul_sub,one_mul,mul_one,mul_assoc,A.cross i j h,
    ← mul_assoc,A.comm i j,mul_assoc]

lemma reduce_D (l : List B) (i : B) :
    A.reduce l * A.D i = if i ∈ l then 0 else A.D i * A.reduce l := by
  induction l with
  | nil => simp [reduce]
  | cons j l ih =>
    rw [reduce,mul_assoc,ih]
    by_cases hi : i ∈ l
    · simp [hi]
    rw [ite_eq_right hi,← mul_assoc]
    by_cases hij : j = i
    · subst j
      simp [rest_D]
    · rw [A.rest_other hij,mul_assoc]
      simp [hi,Ne.symm hij]

lemma reduce_fixed (l : List B) {x : V} (h : ∀ i, A.S i x = 0) :
    A.reduce l x = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [reduce,mul_apply_eq_comp,ih,rest,LinearMap.sub_apply,one_apply_eq_self,
      mul_apply_eq_comp,h,map_zero,sub_zero]


def E (i : B) := lower R V (fun j => A.P j i)
def W (i : B) := raise R V (A.Q i)

def part (i : B) := coeff B (A.D i) * A.E i
def d := ∑ i, A.part i
def up (i : B) := coeff B (A.S i) * A.W i
def step (i : B) := coeff B (A.rest i) * (A.E i * A.W i)

lemma EC (i : B) (f : Module.End R V) : A.E i * coeff B f = coeff B f * A.E i :=
  (coeff_lower _ _).symm

lemma WC (i : B) (f : Module.End R V) : A.W i * coeff B f = coeff B f * A.W i :=
  (coeff_raise _ _).symm

lemma EE (i : B) : A.E i * A.E i = 0 := lower_square V _

lemma E_anti (i j : B) : A.E i * A.E j + A.E j * A.E i = 0 :=
  lower_lower V _ _

lemma EW (i : B) : A.E i * A.W i + A.W i * A.E i = 1 := by
  rw [E,W,lower_raise,A.qp,ite_eq_left rfl,one_smul]

lemma EW_other {i j : B} (h : i ≠ j) : A.E i * A.W j + A.W j * A.E i = 0 := by
  rw [E,W,lower_raise,A.qp,ite_eq_right h.symm,zero_smul]

lemma part_part (i j : B) :
    A.part i * A.part j = coeff B (A.D i * A.D j) * (A.E i * A.E j) := by
  rw [part,part,map_mul,mul_assoc,← mul_assoc (A.E i),EC,mul_assoc,mul_assoc]

theorem d_square : A.d * A.d = 0 := by
  refine square_sum univ A.part (fun i => ?_) (fun i j _ => ?_)
  · rw [part_part,EE,mul_zero]
  · rw [part_part,part_part,A.comm i j,← mul_add,A.E_anti i j,mul_zero]

lemma part_up (i j : B) :
    A.part i * A.up j = coeff B (A.D i * A.S j) * (A.E i * A.W j) := by
  rw [part,up,map_mul,mul_assoc,← mul_assoc (A.E i),EC,mul_assoc,mul_assoc]

lemma up_part (i j : B) :
    A.up i * A.part j = coeff B (A.S i * A.D j) * (A.W i * A.E j) := by
  rw [part,up,map_mul,mul_assoc,← mul_assoc (A.W i),WC,mul_assoc,mul_assoc]

lemma hom_step (i : B) : A.d * A.up i + A.up i * A.d = 1 - A.step i := by
  rw [d,sum_mul,mul_sum,← sum_add_distrib,sum_eq_single i]
  · rw [part_up,up_part,A.ds,map_one,one_mul,step,rest,map_sub,map_one,
      sub_mul,one_mul,← A.EW i]
    abel
  · intro j _ hji
    rw [part_up,up_part,A.cross i j hji.symm,← mul_add,A.EW_other hji,mul_zero]
  · exact fun h => (h (mem_univ _)).elim

lemma comm_step (i : B) : A.d * A.step i = A.step i * A.d := by
  have h : A.step i = 1 - (A.d * A.up i + A.up i * A.d) := by
    rw [hom_step,sub_sub_cancel]
  rw [h,mul_sub,sub_mul,mul_one,one_mul,mul_add,add_mul,
    ← mul_assoc,A.d_square,zero_mul,mul_assoc (A.up i),A.d_square,
    mul_zero,zero_add,add_zero,mul_assoc]

def retract : List B → Module.End R (Cube B V)
  | [] => 1
  | i :: l => A.step i * retract l

def homotopy : List B → Module.End R (Cube B V)
  | [] => 0
  | i :: l => homotopy l + A.up i * A.retract l

lemma comm_retract (l : List B) : A.d * A.retract l = A.retract l * A.d := by
  induction l with
  | nil => simp [retract]
  | cons i l ih => rw [retract,← mul_assoc,comm_step,mul_assoc,ih,mul_assoc]

theorem hom_eq (l : List B) :
    A.d * A.homotopy l + A.homotopy l * A.d = 1 - A.retract l := by
  induction l with
  | nil => simp [homotopy,retract]
  | cons i l ih =>
    rw [homotopy,retract,mul_add,add_mul,add_add_add_comm,ih,
      mul_assoc (A.up i),← comm_retract,← mul_assoc,← mul_assoc (A.up i),
      ← add_mul,hom_step,sub_mul,one_mul]
    abel

lemma E_step (i j : B) :
    A.E i * A.step j = if i = j then 0 else A.step j * A.E i := by
  rw [step,← mul_assoc,EC,mul_assoc,← mul_assoc (A.E i)]
  split
  · subst j
    rw [EE,zero_mul,mul_zero]
  · rename_i hij
    have h₁ : A.E i * A.E j * A.W j + A.E j * A.E i * A.W j = 0 := by
      rw [← add_mul,E_anti,zero_mul]
    have h₂ : A.E j * A.W j * A.E i + A.E j * A.E i * A.W j = 0 := by
      rw [mul_assoc,mul_assoc (A.E j) (A.E i),← mul_add,add_comm (A.W j * A.E i),
        A.EW_other hij,mul_zero]
    rw [add_right_cancel (h₁.trans h₂.symm),← mul_assoc]

lemma E_retract (l : List B) (i : B) :
    A.E i * A.retract l = if i ∈ l then 0 else A.retract l * A.E i := by
  induction l with
  | nil => simp [retract]
  | cons j l ih =>
    rw [retract,← mul_assoc,E_step]
    by_cases hij : i = j
    · subst j
      simp
    rw [ite_eq_right hij,mul_assoc,ih]
    by_cases hi : i ∈ l <;> simp [hi,hij,mul_assoc]

lemma recover_cut (k : B) : (∑ i, A.Q i k • A.E i) = cut R V k := by
  simp only [E,lower,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp_rw [mul_comm (A.Q _ k),← Finset.sum_smul,A.pq]
  simp [ite_smul]

lemma retract_empty (l : List B) (x : Cube B V) : A.retract l x ∅ = A.reduce l (x ∅) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h (v : Cube B V) : (A.E i * A.W i) v ∅ = v ∅ := by
      have he := congrFun (LinearMap.congr_fun (A.EW i) v) ∅
      rw [LinearMap.add_apply,Pi.add_apply,mul_apply_eq_comp (A.W i),W,
        raise_empty,add_zero,one_apply_eq_self] at he
      exact he
    rw [retract,reduce,mul_apply_eq_comp,step,mul_apply_eq_comp,coeff_apply,
      h,ih,mul_apply_eq_comp]

theorem retract_positive (l : List B) (hl : ∀ i, i ∈ l) (x : Cube B V)
    {M : Finset B} (hM : M ≠ ∅) : A.retract l x M = 0 := by
  refine lower_ne V (R := R) (fun k => ?_) hM
  rw [← A.recover_cut k,LinearMap.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [LinearMap.smul_apply,← mul_apply_eq_comp,E_retract,ite_eq_left (hl i),
    LinearMap.zero_apply,smul_zero]

def row (k : B) := ∑ i, A.P k i • A.D i

lemma d_apply (x : Cube B V) (M : Finset B) :
    A.d x M = ∑ k, A.row k (cut R V k x M) := by
  simp only [d,part,mul_apply_eq_comp,E,lower,row,LinearMap.sum_apply,
    LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,coeff_apply,map_sum,map_smul]
  rw [sum_comm]

lemma up_apply (i : B) (x : Cube B V) (M : Finset B) :
    A.up i x M = ∑ k, A.Q i k • A.S i (put R V k x M) := by
  simp only [up,mul_apply_eq_comp,coeff_apply,W,raise,LinearMap.sum_apply,Finset.sum_apply,
    LinearMap.smul_apply,Pi.smul_apply,map_sum,map_smul]

def within (F : ℕ → Submodule R V) : Submodule R (Cube B V) :=
  Submodule.pi Set.univ fun M => F M.card

omit [Fintype B] [LinearOrder B] in
lemma mem_within {F : ℕ → Submodule R V} {x : Cube B V} :
    x ∈ within F ↔ ∀ M, x M ∈ F M.card := by
  simp [within,Submodule.mem_pi]

variable {F : ℕ → Submodule R V}
variable (hd : ∀ n i, F (n+1) ≤ (F n).comap (A.D i))
variable (hs : ∀ n i, F n ≤ (F (n+1)).comap (A.S i))

include hd in
lemma d_mem {x : Cube B V} (hx : x ∈ within F) : A.d x ∈ within F := by
  rw [mem_within] at hx ⊢
  intro M
  rw [d_apply]
  apply Submodule.sum_mem
  intro k _
  by_cases h : k ∈ M
  · rw [cut_apply,ite_eq_left h,map_zero]
    exact Submodule.zero_mem _
  have hm : cut R V k x M ∈ F (M.card+1) := by
    rw [cut_apply,ite_eq_right h,← card_insert_of_notMem h]
    exact Submodule.smul_mem _ _ (hx _)
  rw [row,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hd _ i hm)

include hs in
lemma up_mem (i : B) {x : Cube B V} (hx : x ∈ within F) : A.up i x ∈ within F := by
  rw [mem_within] at hx ⊢
  intro M
  rw [up_apply]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  by_cases h : k ∈ M
  · rw [put_apply,ite_eq_left h]
    have hm := hs (M.erase k).card i
      ((F _).smul_mem (parity R k M) (hx (M.erase k)))
    rw [card_erase_add_one h] at hm
    exact hm
  · rw [put_apply,ite_eq_right h,map_zero]
    exact Submodule.zero_mem _

include hd hs in
lemma retract_mem (l : List B) {x : Cube B V} (hx : x ∈ within F) :
    A.retract l x ∈ within F := by
  induction l with
  | nil => exact hx
  | cons i l ih =>
    have h : A.step i = 1 - (A.d * A.up i + A.up i * A.d) := by
      rw [hom_step,sub_sub_cancel]
    rw [retract,h,mul_apply_eq_comp,LinearMap.sub_apply,one_apply_eq_self,
      LinearMap.add_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    exact Submodule.sub_mem _ ih (Submodule.add_mem _
      (A.d_mem hd (A.up_mem hs i ih)) (A.up_mem hs i (A.d_mem hd ih)))

include hd hs in
theorem hom_mem (l : List B) {x : Cube B V} (hx : x ∈ within F) :
    A.homotopy l x ∈ within F := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons i l ih =>
    rw [homotopy,LinearMap.add_apply,mul_apply_eq_comp]
    exact Submodule.add_mem _ ih (A.up_mem hs i (A.retract_mem hd hs l hx))

end Splitting
end Fruit.Fiber.Koszul
end
end

/- FiberDivide -/
section
open Finset
noncomputable section
namespace Fruit.Fiber.Row

open Fruit.Rank.Line

variable {B R : Type} [CommRing R]

lemma raw_ext {T : Type} [AddCommGroup T] [Module R T] {A C : Raw B R →ₗ[R] T}
    (h : ∀ w u k, A (term R w u k) = C (term R w u k)) : A = C := by
  apply Finsupp.lhom_ext
  rintro ⟨w,u,k⟩ c
  have he : Finsupp.single (w,u,k) c = c • term R w u k := by
    rw [term,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,map_smul,h]

def diff (R : Type) [CommRing R] (i : B) : Module.End R (Raw B R) :=
  Finsupp.linearCombination R fun z => relation (1 : R) i z.1 z.2.1 z.2.2

lemma diff_rel (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    diff R i (term R w u k) = relation (1 : R) i w u k := by
  rw [diff,term,Finsupp.linearCombination_single,one_smul]

lemma diff_term (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    diff R i (term R w u k) = term R (w + inc i) u k + (u i : R) • term R w (u-inc i) k := by
  rw [diff_rel,relation,one_mul]

/-- Divide a monomial by the monic relation in L i. The fuel is its exponent. -/
def divAux (R : Type) [CommRing R] (i : B) (k : ℕ) :
    ℕ → (B →₀ ℕ) → (B →₀ ℕ) → Raw B R
  | 0, _, _ => 0
  | n+1, w, u => term R (w-inc i) u k - (u i : R) • divAux R i k n (w-inc i) (u-inc i)

def divide (R : Type) [CommRing R] (i : B) : Module.End R (Raw B R) :=
  Finsupp.linearCombination R fun z => divAux R i z.2.2 (z.1 i) z.1 z.2.1

lemma divide_term (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    divide R i (term R w u k) = divAux R i k (w i) w u := by
  rw [divide,term,Finsupp.linearCombination_single,one_smul]

lemma divide_zero (i : B) {w : B →₀ ℕ} (h : w i = 0) (u : B →₀ ℕ) (k : ℕ) :
    divide R i (term R w u k) = 0 := by
  rw [divide_term,h,divAux]

lemma divide_inc (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    divide R i (term R (w+inc i) u k) =
      term R w u k - (u i : R) • divide R i (term R w (u-inc i) k) := by
  rw [divide_term,Finsupp.add_apply,show inc i i = 1 from Finsupp.single_eq_same,
    divAux,drop_inc,divide_term]

theorem left_inverse (R : Type) [CommRing R] (i : B) : divide R i * diff R i = 1 := by
  apply raw_ext
  intro w u k
  rw [mul_apply_eq_comp,diff_term,map_add,map_smul,divide_inc,sub_add_cancel,one_apply_eq_self]

lemma cancel_diff (i : B) (x : Raw B R) : divide R i (diff R i x) = x :=
  LinearMap.congr_fun (left_inverse R i) x

theorem diff_comm (R : Type) [CommRing R] (i j : B) :
    diff R i * diff R j = diff R j * diff R i := by
  by_cases he : i = j
  · rw [he]
  apply raw_ext
  intro w u k
  have h (v : B →₀ ℕ) : v-inc j-inc i = v-inc i-inc j := by
    ext a
    simp only [Finsupp.tsub_apply]
    omega
  have hi : inc j i = 0 := Finsupp.single_eq_of_ne he
  have hj : inc i j = 0 := Finsupp.single_eq_of_ne (Ne.symm he)
  simp only [mul_apply_eq_comp,diff_term,map_add,map_smul,h,Finsupp.tsub_apply,hi,hj,
    Nat.sub_zero,add_right_comm w (inc j) (inc i)]
  module

lemma diff_swap (i j : B) (x : Raw B R) : diff R i (diff R j x) = diff R j (diff R i x) :=
  LinearMap.congr_fun (diff_comm R i j) x

theorem divide_comm (R : Type) [CommRing R] (i j : B) (hij : i ≠ j) :
    divide R i * diff R j = diff R j * divide R i := by
  apply raw_ext
  intro w u k
  simp only [mul_apply_eq_comp]
  induction hd : w i generalizing w u with
  | zero =>
    have hz : (w+inc j) i = 0 := by
      rw [Finsupp.add_apply,hd,inc,Finsupp.single_eq_of_ne hij,zero_add]
    rw [divide_zero i hd,map_zero,diff_term,map_add,map_smul,divide_zero i hz,
      divide_zero i hd,smul_zero,add_zero]
  | succ n ih =>
    let v := w-inc i
    have hv : v i = n := by
      rw [show v = w-inc i from rfl,Finsupp.tsub_apply,hd,inc,Finsupp.single_eq_same,
        Nat.succ_sub_one]
    have he : v + inc i = w := tsub_add_cancel_of_le (inc_le (by omega))
    have ht : term R w u k =
        diff R i (term R v u k) - (u i : R) • term R v (u-inc i) k := by
      rw [diff_term,he,add_sub_cancel_right]
    rw [ht,map_sub,map_smul,map_sub,map_smul,diff_swap j i,cancel_diff,
      ih v (u-inc i) hv,map_sub,map_smul,cancel_diff,map_sub,map_smul]

variable [Fintype B] {t H : ℕ}

lemma diff_block (R : Type) [CommRing R] (t H : ℕ) (i : B) :
    rawBlock B R (t+1) H ≤ (rawBlock B R t H).comap (diff R i) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,u,k,hu,hk,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,diff_rel]
  exact relation_mem 1 i w u k hu (by omega)

lemma divide_mem (i : B) (w u : B →₀ ℕ) (k : ℕ)
    (hu : u.degree ≤ H) (hk : w.degree+k+t ≤ u.degree + Fintype.card B) :
    divide R i (term R w u k) ∈ rawBlock B R (t+1) H := by
  induction hd : w i generalizing w u with
  | zero =>
    rw [divide_zero i hd]
    exact Submodule.zero_mem _
  | succ n ih =>
    let v := w-inc i
    have hv : v i = n := by
      rw [show v = w-inc i from rfl,Finsupp.tsub_apply,hd,inc,Finsupp.single_eq_same,
        Nat.succ_sub_one]
    have he : v + inc i = w := tsub_add_cancel_of_le (inc_le (by omega))
    rw [← he,map_add,degree_inc] at hk
    rw [← he,divide_inc]
    apply Submodule.sub_mem
    · exact Submodule.subset_span ⟨v,u,k,hu,by omega,rfl⟩
    by_cases hz : u i = 0
    · rw [hz,Nat.cast_zero,zero_smul]
      exact Submodule.zero_mem _
    have hl := sub_degree (inc_le hz)
    rw [degree_inc] at hl
    exact Submodule.smul_mem _ _ (ih v (u-inc i) (by omega) (by omega) hv)

theorem divide_block (R : Type) [CommRing R] (t H : ℕ) (i : B) :
    rawBlock B R t H ≤ (rawBlock B R (t+1) H).comap (divide R i) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,u,k,hu,hk,rfl⟩
  exact divide_mem i w u k hu hk

end Fruit.Fiber.Row
end

open Finset
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Row

open Fruit.Rank.Line

variable {B R : Type} [CommRing R] [Fintype B] {M : Finset B} {t H : ℕ}

omit [Fintype B] in
lemma attach_term (M : Finset B) (w u : B →₀ ℕ) (k : ℕ) :
    attachRow M (term R w u k) = point R (pack M w u k) := attach_one M w u k

lemma strip_pack (M : Finset B) (w u : B →₀ ℕ) (k : ℕ) :
    strip M (point R (pack M w u k)) = term R w u k := by
  rw [strip_point,unpack_pack,term]

lemma term_mem {w u : B →₀ ℕ} {k : ℕ} (hu : u.degree ≤ H)
    (hk : w.degree + k + t ≤ u.degree + Fintype.card B) :
    term R w u k ∈ rawBlock B R t H :=
  Submodule.subset_span ⟨w,u,k,hu,hk,rfl⟩

lemma packed_mem {w u : B →₀ ℕ} {k : ℕ} (hu : u.degree ≤ H)
    (hk : w.degree + k + (t + M.card) ≤ u.degree + Fintype.card B) :
    point R (pack M w u k) ∈ slice R t M H :=
  Submodule.subset_span ⟨_,(pack_valid M w u k t).mpr hk,by rw [pack_height]; exact hu,rfl⟩

theorem attach_mem {v : Raw B R} (hv : v ∈ rawBlock B R (t+M.card) H) :
    attachRow M v ∈ slice R t M H := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,u,k,hu,hk,rfl⟩ := h
    rw [attach_term]
    exact packed_mem hu hk
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => rw [map_add]; exact Submodule.add_mem _ ih jh
  | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

theorem strip_mem {v : Chain B R} (hv : v ∈ slice R t M H) :
    strip M v ∈ rawBlock B R (t+M.card) H := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,hx,hh,rfl⟩ := h
    have he := pack_unpack hx
    generalize unpack M x = z at he
    obtain ⟨w,u,k⟩ := z
    change pack M w u k = x at he
    subst x
    rw [strip_pack]
    rw [pack_height] at hh
    exact term_mem hh ((pack_valid M w u k t).mp hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => rw [map_add]; exact Submodule.add_mem _ ih jh
  | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

def stripEquiv (R : Type) [CommRing R] (M : Finset B) (t H : ℕ) :
    slice R t M H ≃ₗ[R] rawBlock B R (t+M.card) H where
  toFun v := ⟨strip M v.val,strip_mem v.property⟩
  invFun v := ⟨attachRow M v.val,attach_mem v.property⟩
  left_inv v := Subtype.ext (attach_strip v.property)
  right_inv v := Subtype.ext (strip_attach M v.val)
  map_add' x y := Subtype.ext (map_add (strip M) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (strip M) c x.val)

def shiftCol (R : Type) [CommRing R] : Option (Option B) → Module.End R (Raw B R)
  | none => 1
  | some none => mulX B R
  | some (some i) => mulL R i

def moreY (R : Type) [CommRing R] (i : B) : Module.End R (Raw B R) :=
  Finsupp.linearCombination R fun z => term R z.1 (z.2.1+inc i) z.2.2

omit [Fintype B] in
lemma moreY_term (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    moreY R i (term R w u k) = term R w (u+inc i) k := by
  rw [moreY,term,Finsupp.linearCombination_single,one_smul]

omit [Fintype B] in
lemma mulL_term (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    mulL R i (term R w u k) = term R (w+inc i) u k := by
  rw [mulL,term,Finsupp.linearCombination_single,one_smul]

omit [Fintype B] in
lemma mulX_term (w u : B →₀ ℕ) (k : ℕ) :
    mulX B R (term R w u k) = term R w u (k+1) := by
  rw [mulX,term,Finsupp.linearCombination_single,one_smul]

omit [Fintype B] in
lemma times_attach (j : Option (Option B)) (M : Finset B) (v : Raw B R) :
    times R j (attachRow M v) = attachRow M (shiftCol R j v) := by
  have h : (times R j).comp (attachRow M) = (attachRow M).comp (shiftCol R j) := by
    apply raw_ext
    intro w u k
    rw [LinearMap.comp_apply,LinearMap.comp_apply,attach_term,times,op_point]
    rcases j with _ | (_ | i)
    · rw [zero_step,shiftCol,one_apply_eq_self,attach_term]
    · rw [star_step,shiftCol,mulX_term,attach_term]
    · rw [pivot_step,shiftCol,mulL_term,attach_term]
  exact LinearMap.congr_fun h v

theorem shiftCol_mem (j : Option (Option B)) {v : Raw B R} (hv : v ∈ rawBlock B R (t+1) H) :
    shiftCol R j v ∈ rawBlock B R t H := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,u,k,hu,hk,rfl⟩ := h
    rcases j with _ | (_ | i)
    · rw [shiftCol,one_apply_eq_self]
      exact term_mem hu (by omega)
    · rw [shiftCol,mulX_term]
      exact term_mem hu (by omega)
    · rw [shiftCol,mulL_term]
      exact term_mem hu (by rw [map_add,degree_inc]; omega)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => rw [map_add]; exact Submodule.add_mem _ ih jh
  | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

theorem moreY_mem (i : B) {v : Raw B R} (hv : v ∈ rawBlock B R t H) :
    moreY R i v ∈ rawBlock B R (t+1) (H+1) := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,u,k,hu,hk,rfl⟩ := h
    rw [moreY_term]
    apply term_mem <;> rw [map_add,degree_inc] <;> omega
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => rw [map_add]; exact Submodule.add_mem _ ih jh
  | smul _ _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

lemma times_mem (j : Option (Option B)) {v : Chain B R} (hv : v ∈ slice R (t+1) M H) :
    times R j v ∈ slice R t M H := by
  have hs := strip_mem hv
  rw [add_right_comm t 1 M.card] at hs
  rw [← attach_strip hv,times_attach]
  exact attach_mem (shiftCol_mem j hs)

lemma dx_mem (c : Coeff B R) (j : Option B) {v : Chain B R} (hv : v ∈ slice R t M H) :
    dx c j v ∈ slice R t M (H+1) := by
  rw [← attach_strip hv]
  have hs := strip_mem hv
  generalize strip M v = z at hs ⊢
  induction hs using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,u,k,hu,hk,rfl⟩ := h
    rw [attach_term,dx_term]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (packed_mem (hu.trans (Nat.le_succ _)) hk)
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    rw [← attach_term,← moreY_term,times_attach]
    exact attach_mem (shiftCol_mem _ (moreY_mem i (term_mem hu hk)))
  | zero => simp
  | add _ _ _ _ ih jh => rw [map_add,map_add]; exact Submodule.add_mem _ ih jh
  | smul _ _ _ ih => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ ih

variable [DecidableEq B]

lemma dy_mem (c : Coeff B R) (i : B) (hi : i ∉ M) {v : Chain B R}
    (hv : v ∈ slice R t (insert i M) H) : dy c i v ∈ slice R t M H := by
  rw [← attach_strip hv]
  have hs := strip_mem hv
  rw [card_insert_of_notMem hi,← add_assoc] at hs
  generalize strip (insert i M) v = z at hs ⊢
  induction hs using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,u,k,hu,hk,rfl⟩ := h
    rw [attach_term,dy_insert M w u k c i hi]
    apply Submodule.add_mem
    · by_cases h : u i = 0
      · rw [h,Nat.cast_zero,zero_smul]
        exact Submodule.zero_mem _
      have he := sub_degree (inc_le h)
      rw [degree_inc] at he
      exact Submodule.smul_mem _ _ (packed_mem (by omega) (by omega))
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    rw [← attach_term,times_attach]
    exact attach_mem (shiftCol_mem j (term_mem hu hk))
  | zero => simp
  | add _ _ _ _ ih jh => rw [map_add,map_add]; exact Submodule.add_mem _ ih jh
  | smul _ _ _ ih => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ ih

end Fruit.Fiber.Row
end

open Finset
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Row

open Fruit.Rank.Line Fruit.Rank.Chart Fruit.Fiber.Koszul

variable {B R : Type} [Fintype B] [LinearOrder B] [CommRing R]
variable (F : Frame B R) {t H : ℕ}

def splitting : Splitting B R (Raw B R) where
  D := diff R
  S := divide R
  P := F.P
  Q := F.Q
  pq i j := by rw [F.pq]; by_cases h : i = j <;> simp [h]
  qp i j := by rw [F.qp]; by_cases h : i = j <;> simp [h]
  ds := left_inverse R
  comm := diff_comm R
  cross := divide_comm R

def layers (B R : Type) [Fintype B] [CommRing R] (t H n : ℕ) : Submodule R (Raw B R) :=
  rawBlock B R (t+n) H

def cells (B R : Type) [Fintype B] [CommRing R] (t H : ℕ) :
    Submodule R (Cube B (Raw B R)) := Splitting.within (layers B R t H)

omit [LinearOrder B] in
lemma mem_cells {x : Cube B (Raw B R)} :
    x ∈ cells B R t H ↔ ∀ M, x M ∈ rawBlock B R (t+M.card) H :=
  Splitting.mem_within

lemma lowers (t H n : ℕ) (i : B) :
    layers B R t H (n+1) ≤ (layers B R t H n).comap ((splitting F).D i) := by
  rw [layers,layers,← add_assoc]
  exact diff_block R _ H i

lemma raises (t H n : ℕ) (i : B) :
    layers B R t H n ≤ (layers B R t H (n+1)).comap ((splitting F).S i) := by
  rw [layers,layers,← add_assoc]
  exact divide_block R _ H i

def order (B : Type) [Fintype B] := (univ : Finset B).toList

omit [LinearOrder B] in
lemma covers (i : B) : i ∈ order B := by simp [order]

def D := (splitting F).d
def S := (splitting F).homotopy (order B)

theorem D_mem {x : Cube B (Raw B R)} (hx : x ∈ cells B R t H) :
    D F x ∈ cells B R t H :=
  (splitting F).d_mem (lowers F t H) hx

theorem S_mem {x : Cube B (Raw B R)} (hx : x ∈ cells B R t H) :
    S F x ∈ cells B R t H :=
  (splitting F).hom_mem (lowers F t H) (raises F t H) _ hx

theorem D_square (x : Cube B (Raw B R)) : D F (D F x) = 0 :=
  LinearMap.congr_fun (splitting F).d_square x

def normal (B R : Type) [Fintype B] [CommRing R] :
    Cube B (Raw B R) →ₗ[R] Space B R :=
  (project (1 : R)).comp (LinearMap.proj ∅)

def reps (B R : Type) [DecidableEq B] [CommRing R] :
    Space B R →ₗ[R] Cube B (Raw B R) := by
  exact LinearMap.pi fun M => if M = ∅ then insertZero B R else 0

omit [LinearOrder B] in
lemma normal_eval (x : Cube B (Raw B R)) : normal B R x = project 1 (x ∅) := rfl

omit [Fintype B] in
lemma reps_eval (r : Space B R) (M : Finset B) :
    reps B R r M = if M = ∅ then insertZero B R r else 0 := by
  by_cases h : M = ∅ <;> simp [reps,h]

lemma normal_reps (r : Space B R) : normal B R (reps B R r) = r := by
  rw [normal_eval,reps_eval,ite_eq_left rfl,section_project]

omit [LinearOrder B] in
lemma normal_mem {x : Cube B (Raw B R)} (hx : x ∈ cells B R t H) :
    normal B R x ∈ block B R t H := by
  have he := mem_cells.mp hx ∅
  rw [card_empty,add_zero] at he
  exact project_block 1 t H he

lemma reps_mem {r : Space B R} (hr : r ∈ block B R t H) :
    reps B R r ∈ cells B R t H := by
  refine mem_cells.mpr fun M => ?_
  rw [reps_eval]
  split
  · subst M
    rw [card_empty,add_zero]
    exact insert_block B R t H hr
  · exact Submodule.zero_mem _

omit [Fintype B] [LinearOrder B] in
lemma divide_reps (i : B) (r : Space B R) : divide R i (insertZero B R r) = 0 := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add x y ih jh => rw [map_add,map_add,ih,jh,add_zero]
  | single z c =>
    obtain ⟨u,k⟩ := z
    have he : Finsupp.single (u,k) c = c • atom R u k := by
      rw [atom,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,map_smul,insert_atom,divide_zero i rfl,smul_zero]

lemma reduce_project {x : Raw B R} (hx : x ∈ rawBlock B R t H) :
    (splitting F).reduce (order B) x = insertZero B R (project 1 x) := by
  have h : boundaries B (1 : R) t H ≤ LinearMap.ker ((splitting F).reduce (order B)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,w,u,k,_,_,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,← diff_rel]
    change (splitting F).reduce (order B) ((splitting F).D i (term R w u k)) = 0
    rw [← mul_apply_eq_comp,Splitting.reduce_D,ite_eq_left (covers i),LinearMap.zero_apply]
  have he := LinearMap.mem_ker.mp (h (difference 1 hx))
  rw [map_sub,(splitting F).reduce_fixed _ (x := insertZero B R (project 1 x))
    (fun i => divide_reps i _)] at he
  exact sub_eq_zero.mp he

theorem retraction {x : Cube B (Raw B R)} (hx : x ∈ cells B R t H) :
    (splitting F).retract (order B) x = reps B R (normal B R x) := by
  funext M
  rw [reps_eval]
  split
  · subst M
    have he := mem_cells.mp hx ∅
    rw [card_empty,add_zero] at he
    rw [Splitting.retract_empty,reduce_project F he,normal_eval]
  · exact (splitting F).retract_positive _ covers x ‹_›

theorem integral_contraction {x : Cube B (Raw B R)} (hx : x ∈ cells B R t H) :
    D F (S F x) + S F (D F x) = x - reps B R (normal B R x) := by
  have h := LinearMap.congr_fun ((splitting F).hom_eq (order B)) x
  rw [LinearMap.sub_apply,one_apply_eq_self,retraction F hx] at h
  exact h

lemma row_term (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    (splitting F).row i (term R w u k) =
      ∑ j, F.P i j • relation (1 : R) j w u k := by
  simp only [Splitting.row,LinearMap.sum_apply,LinearMap.smul_apply,splitting,diff_rel]

lemma normal_D (x : Cube B (Raw B R)) : normal B R (D F x) = 0 := by
  have h (j : B) : (project (1 : R)).comp (diff R j) = 0 := by
    apply raw_ext
    intro w u k
    rw [LinearMap.comp_apply,diff_rel,project_relation,LinearMap.zero_apply]
  have hd (j : B) (v : Raw B R) : project (1 : R) (diff R j v) = 0 :=
    LinearMap.congr_fun (h j) v
  rw [normal_eval,D,Splitting.d_apply]
  simp only [Splitting.row,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    splitting,hd,smul_zero,sum_const_zero]

lemma D_reps (r : Space B R) : D F (reps B R r) = 0 := by
  funext M
  rw [D,Splitting.d_apply,Pi.zero_apply]
  refine sum_eq_zero fun i _ => ?_
  simp [cut_apply,reps_eval]

end Fruit.Fiber.Row
end

open Finset
noncomputable section
namespace Fruit.Fiber.Row

open Fruit.Rank.Line Fruit.Rank.Chart

variable {B R : Type} [Fintype B] [CommRing R] [DecidableEq B]
variable {F : Frame B R} {tc : Coeff B R}

/-- Boundaries at the top, in the original coordinates. -/
def rowImages (tc : Coeff B R) (t n : ℕ) : Submodule R (Chain B R) :=
  ⨆ i : B, (slice R t {i} n).map (dy tc i)

namespace Certificate

variable (C : Certificate F tc)

theorem top_kernel (t n : ℕ) :
    slice R t (∅ : Finset B) n ⊓ LinearMap.ker C.project = rowImages tc t n := by
  rw [rowImages]
  apply le_antisymm
  · intro v hv
    have h := C.homotopy t ∅ n v hv.1
    rw [ite_eq_left rfl, LinearMap.mem_ker.mp hv.2, map_zero, sum_empty, add_zero, zero_add] at h
    rw [h]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact (le_iSup (fun j : B => (slice R t {j} n).map (dy tc j)) i)
      ⟨_,C.H_mem t ∅ i (notMem_empty _) n v hv.1,rfl⟩
  · refine iSup_le fun i => ?_
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨dy_mem tc i (notMem_empty _) hv,LinearMap.mem_ker.mpr (C.project_dy t i n v hv)⟩

def topMap (t n : ℕ) : slice R t (∅ : Finset B) n →ₗ[R] block B R t n :=
  (C.project.comp (slice R t (∅ : Finset B) n).subtype).codRestrict _ fun v =>
    C.project_mem t n v.val v.property

theorem topMap_surjective (t n : ℕ) : Function.Surjective (C.topMap t n) := by
  intro w
  exact ⟨⟨C.lift w.val,C.lift_mem t n w.val w.property⟩,
    Subtype.ext (C.project_lift t n w.val w.property)⟩

lemma topMap_ker (t n : ℕ) :
    (rowImages tc t n).comap (slice R t (∅ : Finset B) n).subtype = LinearMap.ker (C.topMap t n) := by
  rw [← C.top_kernel]
  ext v
  change (v.val ∈ slice R t (∅ : Finset B) n ∧ v.val ∈ LinearMap.ker C.project) ↔ _
  rw [and_iff_right v.property,LinearMap.mem_ker,LinearMap.mem_ker]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

/-- Equality of classes is exactly equality in the line block. -/
theorem top_classes (t n : ℕ) (u v : slice R t (∅ : Finset B) n) :
    u.val - v.val ∈ rowImages tc t n ↔ C.topMap t n u = C.topMap t n v := by
  rw [← C.top_kernel,Subtype.ext_iff]
  change (u.val - v.val ∈ slice R t ∅ n ∧ u.val - v.val ∈ LinearMap.ker C.project) ↔
    C.project u.val = C.project v.val
  rw [and_iff_right ((slice R t (∅ : Finset B) n).sub_mem u.property v.property),
    LinearMap.mem_ker,map_sub,sub_eq_zero]

end Certificate

end Fruit.Fiber.Row
end

open Finset
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Row

open Fruit.Rank.Line Fruit.Rank.Chart Fruit.Fiber.Koszul

variable {B R : Type} [Fintype B] [CommRing R]
variable {F : Frame B R} {tc : Coeff B R} {M : Finset B} {t n : ℕ}

def liftedMul (F : Frame B R) : Option (Option B) → Module.End R (Raw B R)
  | none => 1
  | some none => mulX B R
  | some (some i) => (F.s i : R) • (mulL R i + mulX B R - F.a i • 1)

lemma project_mul (F : Frame B R) (j : Option (Option B)) (A : Raw B R) :
    project 1 (liftedMul F j A) = lineMult F j (project 1 A) := by
  rcases j with _ | (_ | i)
  · rfl
  · exact project_mulX 1 A
  · simp only [liftedMul,lineMult,LinearMap.smul_apply,LinearMap.sub_apply,
      LinearMap.add_apply,one_apply_eq_self,map_smul,map_add,map_sub,project_mulL,project_mulX]

lemma slice_lower {s : ℕ} (hst : s ≤ t) : slice R t M n ≤ slice R s M n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,hh,rfl⟩
  exact Submodule.subset_span ⟨x,⟨hx.1,(Nat.add_le_add_left hst _).trans hx.2⟩,hh,rfl⟩

omit [Fintype B] in
lemma times_zero (v : Chain B R) : times R none v = v := by
  have h : times R (none : Option (Option B)) = 1 := by
    apply Finsupp.lhom_ext
    intro x c
    have hx : Finsupp.single x c = c • point R x := by
      rw [point,Finsupp.smul_single,smul_eq_mul,mul_one]
    have he : Fruit.Raw.raiseX none x = x := by
      apply Prod.ext
      · rfl
      funext j
      simp [Fruit.Raw.raiseX]
    rw [hx,map_smul,times,op_point,he,one_apply_eq_self]
  rw [h,one_apply_eq_self]

variable [LinearOrder B]

def slot (R : Type) [CommRing R] (M : Finset B) : Raw B R →ₗ[R] Cube B (Raw B R) :=
  LinearMap.single R (fun _ : Finset B => Raw B R) M

omit [Fintype B] in
lemma slot_eval (M : Finset B) (A : Raw B R) :
    slot R M A = Pi.single M A := rfl

lemma slot_mem {A : Raw B R} (hA : A ∈ rawBlock B R (t+M.card) n) :
    slot R M A ∈ cells B R t n := by
  refine mem_cells.mpr fun N => ?_
  rw [slot_eval]
  by_cases h : N = M
  · subst N
    rw [Pi.single_eq_same]
    exact hA
  · rw [Pi.single_eq_of_ne h]
    exact Submodule.zero_mem _

def edge (F : Frame B R) (M : Finset B) (i : B) : Module.End R (Raw B R) :=
  parity R i M • (LinearMap.proj (insert i M)).comp ((S F).comp (slot R M))

lemma edge_eval (F : Frame B R) (M : Finset B) (i : B) (A : Raw B R) :
    edge F M i A = parity R i M • S F (slot R M A) (insert i M) := rfl

theorem edge_mem (F : Frame B R) (i : B) {A : Raw B R}
    (hA : A ∈ rawBlock B R (t+M.card) n) :
    edge F M i A ∈ rawBlock B R (t+(insert i M).card) n := by
  rw [edge_eval]
  exact Submodule.smul_mem _ _ (mem_cells.mp (S_mem F (slot_mem hA)) _)

lemma D_slot (F : Frame B R) (M : Finset B) (A : Raw B R) :
    D F (slot R M A) =
      ∑ i ∈ M, parity R i (M.erase i) • slot R (M.erase i) ((splitting F).row i A) := by
  funext N
  rw [D,Splitting.d_apply,Finset.sum_apply]
  let f (i : B) := (parity R i (M.erase i) • slot R (M.erase i) ((splitting F).row i A)) N
  have hfilter : ∑ i ∈ M, f i = ∑ i, if i ∈ M then f i else 0 := by
    rw [← sum_filter]
    simp
  rw [hfilter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ M
  · rw [ite_eq_left hi]
    by_cases hn : N = M.erase i
    · subst N
      dsimp only [f,Pi.smul_apply]
      rw [cut_apply,ite_eq_right (notMem_erase _ _),map_smul,insert_erase hi,slot_eval,
        Pi.single_eq_same,slot_eval,Pi.single_eq_same]
    · have hz : cut R (Raw B R) i (slot R M A) N = 0 := by
        rw [cut_apply]
        split
        · rfl
        · rename_i hn'
          have hne : insert i N ≠ M := by
            intro he
            exact hn (by rw [← he,erase_insert hn'])
          rw [slot_eval,Pi.single_eq_of_ne hne,smul_zero]
      rw [hz,map_zero]
      simp only [f,Pi.smul_apply,slot_eval,Pi.single_eq_of_ne hn,smul_zero]
  · have hne : insert i N ≠ M := by
      intro he
      exact hi (he ▸ mem_insert_self i N)
    rw [ite_eq_right hi,cut_apply,slot_eval,Pi.single_eq_of_ne hne,smul_zero,ite_self,map_zero]

lemma incoming (F : Frame B R) (M : Finset B) (A : Raw B R) :
    S F (D F (slot R M A)) M =
      ∑ i ∈ M, edge F (M.erase i) i ((splitting F).row i A) := by
  rw [D_slot,map_sum,Finset.sum_apply]
  refine sum_congr rfl fun i hi => ?_
  rw [edge_eval,insert_erase hi,map_smul,Pi.smul_apply]

lemma outgoing (F : Frame B R) (M : Finset B) (A : Raw B R) :
    D F (S F (slot R M A)) M =
      ∑ i ∈ Mᶜ, (splitting F).row i (edge F M i A) := by
  rw [D,Splitting.d_apply]
  let f (i : B) := (splitting F).row i (edge F M i A)
  have hfilter : ∑ i ∈ Mᶜ, f i = ∑ i, if i ∉ M then f i else 0 := by
    rw [← sum_filter]
    simp [compl_eq_univ_sdiff,sdiff_eq_filter]
  rw [hfilter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ M
  · simp [cut_apply,hi]
  · rw [ite_eq_left hi,cut_apply,ite_eq_right hi]
    rfl

theorem edge_identity (F : Frame B R) {A : Raw B R} (hA : A ∈ rawBlock B R (t+M.card) n) :
    A = (if M = ∅ then insertZero B R (project 1 A) else 0) +
      (∑ i ∈ M, edge F (M.erase i) i ((splitting F).row i A)) +
      ∑ i ∈ Mᶜ, (splitting F).row i (edge F M i A) := by
  have h := congrFun (integral_contraction F (slot_mem hA)) M
  rw [Pi.add_apply,Pi.sub_apply,incoming,outgoing,reps_eval] at h
  have he : slot R M A M = A := by rw [slot_eval,Pi.single_eq_same]
  have hp : (if M = ∅ then insertZero B R (normal B R (slot R M A)) else 0) =
      if M = ∅ then insertZero B R (project 1 A) else 0 := by
    split
    · subst M
      rw [normal_eval,he]
    · rfl
  rw [he,hp] at h
  rw [add_assoc,add_comm (∑ i ∈ M, edge F (M.erase i) i ((splitting F).row i A)),h]
  abel

end Fruit.Fiber.Row
end
end

/- FiberCertificate -/
section
open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Row

open Fruit.Rank.Line Fruit.Rank.Chart

variable {B R : Type} [Fintype B] [CommRing R] {t H : ℕ}

def axis : Option (Option B) → Axis B
  | none => z B
  | some j => positive j

lemma encode_shift (j : Option (Option B)) {A : Raw B R} (hA : A ∈ rawBlock B R (t+1) H) :
    encode B R t (shiftCol R j A) = X (axis j) * encode B R (t+1) A := by
  rcases j with _ | (_ | i)
  · exact encode_Z hA
  · exact encode_X t A
  · exact encode_L t i A

lemma encode_more (t : ℕ) (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    encode B R (t+1) (term R w (u+inc i) k) =
      X (y i) * encode B R t (term R w u k) := by
  rw [encode_term,encode_term,exps_inc_y,X,monomial_mul_monomial,one_mul,inc]

lemma encode_moreY (t : ℕ) (i : B) (A : Raw B R) :
    encode B R (t+1) (moreY R i A) = X (y i) * encode B R t A := by
  induction A using Finsupp.induction_linear with
  | zero => simp
  | add u v ih jh => rw [map_add,map_add,ih,jh,map_add,mul_add]
  | single q c =>
    obtain ⟨w,u,k⟩ := q
    have he : Finsupp.single (w,u,k) c = c • term R w u k := by
      rw [term,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,moreY_term,map_smul,map_smul,encode_more,mul_smul_comm]

def polyBlock (B R : Type) [Fintype B] [CommRing R] (t H : ℕ) :=
  (rawBlock B R t H).map (encode B R t)

lemma col_block (j : Option (Option B)) {P : RingOf B R} (hP : P ∈ polyBlock B R (t+1) H) :
    X (axis j) * P ∈ polyBlock B R t H := by
  obtain ⟨A,hA,rfl⟩ := hP
  exact ⟨_,shiftCol_mem j hA,encode_shift j hA⟩

lemma y_block (i : B) {P : RingOf B R} (hP : P ∈ polyBlock B R t H) :
    X (y i) * P ∈ polyBlock B R (t+1) (H+1) := by
  obtain ⟨A,hA,rfl⟩ := hP
  exact ⟨_,moreY_mem i hA,encode_moreY t i A⟩

lemma const_mul {P : RingOf B R} (c : R) (hP : P ∈ polyBlock B R t H) :
    C c * P ∈ polyBlock B R t H := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ hP

structure Graded (f : Axis B → RingOf B R) : Prop where
  row : ∀ {t H : ℕ} (i : B) {P : RingOf B R}, P ∈ polyBlock B R t H →
    f (y i) * P ∈ polyBlock B R (t+1) (H+1)
  col : ∀ {t H : ℕ} (j : Option (Option B)) {P : RingOf B R}, P ∈ polyBlock B R (t+1) H →
    f (axis j) * P ∈ polyBlock B R t H

lemma old_graded (F : Frame B R) : Graded F.old := by
  constructor
  · intro t H i P hP
    rw [y,Frame.old,sum_mul]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [mul_assoc]
    exact const_mul _ (y_block k hP)
  intro t H j P hP
  rcases j with _ | (_ | i)
  · exact col_block none hP
  · exact col_block (some none) hP
  · rw [axis,positive,l,Frame.old,add_mul,sub_mul,mul_assoc,mul_assoc (C (F.a i))]
    exact Submodule.add_mem _ (Submodule.sub_mem _
      (const_mul _ (col_block (some (some i)) hP)) (col_block (some none) hP))
      (const_mul _ (col_block none hP))

lemma new_graded (F : Frame B R) : Graded F.new := by
  constructor
  · intro t H i P hP
    rw [y,Frame.new,sum_mul]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [mul_assoc]
    exact const_mul _ (y_block k hP)
  intro t H j P hP
  rcases j with _ | (_ | i)
  · exact col_block none hP
  · exact col_block (some none) hP
  · rw [axis,positive,l,Frame.new,mul_assoc,sub_mul,add_mul,mul_assoc (C (F.a i))]
    exact const_mul _ (Submodule.sub_mem _ (Submodule.add_mem _
      (col_block (some (some i)) hP) (col_block (some none) hP)) (const_mul _ (col_block none hP)))

variable {f : Axis B → RingOf B R}

/-- With no column factors the height counts just the remaining multipliers. -/
lemma Graded.pure (hf : Graded f) (u : B →₀ ℕ) (hu : u.degree ≤ H) :
    bind₁ f (encode B R (u.degree + Fintype.card B) (term R 0 u 0)) ∈
      polyBlock B R (u.degree + Fintype.card B) H := by
  induction hd : u.degree generalizing u H with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff _).mp hd
    have hz : exps (Fintype.card B) (0 : B →₀ ℕ) 0 0 = 0 := by
      ext j
      rcases j with i | i | b
      · exact exps_y _ _ _ _ i
      · exact exps_l _ _ _ _ i
      · cases b <;> simp [exps]
    have he : encode B R (Fintype.card B) (term R 0 0 0) = 1 := by
      rw [encode_term,hz,monomial_zero',map_one]
    rw [zero_add,he,map_one]
    exact ⟨_,term_mem hu (by simp),he⟩
  | succ n ih =>
    obtain ⟨v,i,rfl⟩ := peel (show 0 < u.degree by omega)
    rw [map_add,degree_inc] at hd hu
    obtain _ | H := H
    · omega
    rw [Nat.succ_add,encode_more,map_mul,bind₁_X_right]
    exact hf.row i (ih v (by omega) (by omega))

/-- Remove a column factor first. Raising the layer records the factor removed,
including the zero column that is implicit in the packed index. -/
lemma Graded.term (hf : Graded f) (w u : B →₀ ℕ) (k : ℕ) (hu : u.degree ≤ H)
    (hk : w.degree+k+t ≤ u.degree + Fintype.card B) :
    bind₁ f (encode B R t (term R w u k)) ∈ polyBlock B R t H := by
  induction hn : u.degree + Fintype.card B - t generalizing w k t with
  | zero =>
    have hw : w.degree = 0 := by omega
    have ht : t = u.degree + Fintype.card B := by omega
    have he : k = 0 := by omega
    rw [(Finsupp.degree_eq_zero_iff _).mp hw,he,ht]
    exact hf.pure u hu
  | succ n ih =>
    by_cases hw : 0 < w.degree
    · obtain ⟨v,i,rfl⟩ := peel hw
      rw [map_add,degree_inc] at hk
      rw [← mulL_term,encode_L,map_mul,bind₁_X_right]
      exact hf.col (some (some i)) (ih v k (t := t+1) (by omega) (by omega))
    cases k with
    | zero =>
      have hs : Fruit.Rank.Line.term R w u 0 ∈ rawBlock B R (t+1) H := term_mem hu (by omega)
      rw [encode_Z hs,map_mul,bind₁_X_right]
      exact hf.col none (ih w 0 (t := t+1) (by omega) (by omega))
    | succ k =>
      rw [← mulX_term,encode_X,map_mul,bind₁_X_right]
      exact hf.col (some none) (ih w k (t := t+1) (by omega) (by omega))

theorem Graded.preserves (hf : Graded f) {A : Raw B R} (hA : A ∈ rawBlock B R t H) :
    bind₁ f (encode B R t A) ∈ polyBlock B R t H := by
  induction hA using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,u,k,hu,hk,rfl⟩ := h
    exact hf.term w u k hu hk
  | zero => simp
  | add _ _ _ _ ih jh => rw [map_add,map_add]; exact Submodule.add_mem _ ih jh
  | smul _ _ _ ih => rw [map_smul,map_smul]; exact Submodule.smul_mem _ _ ih

def decode (B R : Type) [Fintype B] [CommRing R] (t : ℕ) : RingOf B R →ₗ[R] Raw B R :=
  (Finsupp.lcomapDomain _ (exps_injective t)).comp
    (MvPolynomial.basisMonomials (Axis B) R).repr.toLinearMap

lemma decode_encode (t : ℕ) (A : Raw B R) : decode B R t (encode B R t A) = A := by
  have h : (decode B R t).comp (encode B R t) = LinearMap.id := by
    apply raw_ext
    intro w u k
    rw [LinearMap.comp_apply,encode_term,LinearMap.id_apply,decode,LinearMap.comp_apply]
    let E := MvPolynomial.basisMonomials (Axis B) R
    change Finsupp.lcomapDomain (R := R) _ (exps_injective t) (E.repr (E (exps t w u k))) = _
    rw [Module.Basis.repr_self,Finsupp.lcomapDomain_apply]
    exact Finsupp.comapDomain_single (fun q : RawIndex B => exps t q.1 q.2.1 q.2.2)
      (w,u,k) (1 : R) (exps_injective t).injOn
  exact LinearMap.congr_fun h A

def changeVars (t : ℕ) (f : Axis B → RingOf B R) : Module.End R (Raw B R) :=
  (decode B R t).comp ((bind₁ f).toLinearMap.comp (encode B R t))

theorem Graded.change_mem (hf : Graded f) {A : Raw B R} (hA : A ∈ rawBlock B R t H) :
    changeVars t f A ∈ rawBlock B R t H := by
  obtain ⟨P,hP,he⟩ := hf.preserves hA
  change decode B R t (bind₁ f (encode B R t A)) ∈ _
  rw [← he,decode_encode]
  exact hP

theorem Graded.encode_change (hf : Graded f) {A : Raw B R} (hA : A ∈ rawBlock B R t H) :
    encode B R t (changeVars t f A) = bind₁ f (encode B R t A) := by
  obtain ⟨P,_,he⟩ := hf.preserves hA
  change encode B R t (decode B R t (bind₁ f (encode B R t A))) = _
  rw [← he,decode_encode]

lemma change_old_new (F : Frame B R) {A : Raw B R} (hA : A ∈ rawBlock B R t H) :
    changeVars t F.old (changeVars t F.new A) = A := by
  apply encode_inj B R t
  rw [(old_graded F).encode_change ((new_graded F).change_mem hA),
    (new_graded F).encode_change hA,F.from_reduced]

lemma change_new_old (F : Frame B R) {A : Raw B R} (hA : A ∈ rawBlock B R t H) :
    changeVars t F.new (changeVars t F.old A) = A := by
  apply encode_inj B R t
  rw [(new_graded F).encode_change ((old_graded F).change_mem hA),
    (old_graded F).encode_change hA,F.to_reduced]

end Fruit.Fiber.Row
end

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Row

open Fruit.Rank.Line Fruit.Rank.Chart

variable {B R : Type} [Fintype B] [CommRing R] {s t H : ℕ}
variable {M : Finset B} {F : Frame B R} {tc : Coeff B R}

def form (tc : Coeff B R) (i : B) : RingOf B R :=
  ∑ j, C (tc i j) * X (axis j)

omit [Fintype B] in
lemma axis_injective : Function.Injective (axis (B := B)) := by
  rintro (_ | (_ | i)) (_ | (_ | j)) <;> simp [axis,positive,x,l,z]

omit [Fintype B] in
lemma axis_ne_y (j : Option (Option B)) (i : B) : axis j ≠ y i := by
  rcases j with _ | (_ | i) <;> simp [axis,positive,x,l,z,y]

lemma matchesFrame.original (h : matchesFrame F tc) :
    F.original = ∑ i, X (y i) * form tc i := by
  rw [F.original_tc tc h.1 h.2.1 h.2.2]
  refine sum_congr rfl fun i _ => ?_
  rw [form,Fintype.sum_option,Fintype.sum_option]
  change _ = X (y i) * (C (tc i none) * X (z B) +
    (C (tc i (some none)) * X (x B) +
      ∑ j, C (tc i (some (some j))) * X (l j)))
  ring

lemma form_y (i k : B) : pderiv (y i) (form tc k) = 0 := by
  rw [form,map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [pderiv_C_mul,pderiv_X_of_ne (axis_ne_y j i),mul_zero]

lemma form_col (j : Option (Option B)) (i : B) :
    pderiv (axis j) (form tc i) = C (tc i j) := by
  rw [form,map_sum,sum_eq_single j]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro k _ hk
    rw [pderiv_C_mul,pderiv_X_of_ne (axis_injective.ne hk),mul_zero]
  · simp

lemma matchesFrame.dY (h : matchesFrame F tc) (i : B) :
    pderiv (y i) F.original = form tc i := by
  rw [h.original,map_sum,sum_eq_single i]
  · rw [pderiv_mul,form_y,pderiv_X_self,mul_zero,one_mul,add_zero]
  · intro k _ hk
    have hne : y k ≠ y i := fun he => hk (Sum.inl.inj he)
    rw [pderiv_mul,form_y,pderiv_X_of_ne hne,mul_zero,zero_mul,add_zero]
  · simp

lemma matchesFrame.dX (h : matchesFrame F tc) (j : Option (Option B)) :
    pderiv (axis j) F.original = ∑ i, X (y i) * C (tc i j) := by
  rw [h.original,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pderiv_mul,form_col,pderiv_X_of_ne (Ne.symm (axis_ne_y j i)),zero_mul,zero_add]

def polynomial (s : ℕ) (M : Finset B) : Chain B R →ₗ[R] RingOf B R :=
  (encode B R s).comp (strip M)

lemma poly_attach (s : ℕ) (M : Finset B) (A : Raw B R) :
    polynomial s M (attachRow M A) = encode B R s A := by
  rw [polynomial,LinearMap.comp_apply,strip_attach]

lemma poly_point (s : ℕ) (M : Finset B) (w u : B →₀ ℕ) (k : ℕ) :
    polynomial s M (point R (pack M w u k)) = encode B R s (term R w u k) := by
  rw [polynomial,LinearMap.comp_apply,strip_pack]

lemma poly_times (M : Finset B) (j : Option (Option B)) {A : Raw B R}
    (hA : A ∈ rawBlock B R (s+1) H) :
    polynomial s M (times R j (attachRow M A)) = X (axis j) * encode B R (s+1) A := by
  rw [times_attach,poly_attach,encode_shift j hA]

lemma poly_ext {x v : Chain B R} (hx : x ∈ slice R t M H) (hv : v ∈ slice R t M H)
    (he : polynomial (t+M.card) M x = polynomial (t+M.card) M v) : x = v := by
  have h : strip M x = strip M v := encode_inj B R _ he
  rw [← attach_strip hx,h,attach_strip hv]

lemma y_diff (s : ℕ) (i : B) (w u : B →₀ ℕ) (k : ℕ) :
    (u i : R) • encode B R s (term R w (u-inc i) k) =
      pderiv (y i) (encode B R (s+1) (term R w u k)) := by
  have he := encode_rel s (1 : R) i w u k
  rw [relation,map_add,map_smul,one_mul,map_one,one_mul,
    ← mulL_term,encode_L,add_comm (X (l i) * _)] at he
  exact add_right_cancel he

lemma x_euler (s : ℕ) (j : Option B) (w u : B →₀ ℕ) (k : ℕ) :
    ((j.elim k w : ℕ) : R) • encode B R s (term R w u k) =
      X (positive j) * pderiv (positive j) (encode B R s (term R w u k)) := by
  rw [encode_term,X_mul_pderiv_monomial,Nat.cast_smul_eq_nsmul]
  cases j <;> rfl

lemma poly_dx_term (hc : matchesFrame F tc) (M : Finset B) (j : Option B)
    (w u : B →₀ ℕ) (k : ℕ) (hk : w.degree+k+s ≤ u.degree + Fintype.card B) :
    polynomial s M (dx tc j (attachRow M (term R w u k))) =
      F.eulerPart (positive j) 1 (encode B R s (term R w u k)) := by
  have hh : pderiv (positive j) F.original = ∑ i, X (y i) * C (tc i (some j)) :=
    hc.dX (some j)
  rw [attach_term,dx_term,map_add,map_smul,poly_point,x_euler,Frame.eulerPart,
    Frame.affinePart,map_one,one_mul,hh,mul_add,map_sum,sum_mul,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have ha : term R w (u+inc i) k ∈ rawBlock B R (s+1) (u.degree+1) := by
    apply term_mem
    · rw [map_add,degree_inc]
    · rw [map_add,degree_inc]
      omega
  rw [map_smul,← attach_term,poly_times M _ ha,encode_more,
    MvPolynomial.smul_eq_C_mul,axis]
  ring

theorem poly_dx (hc : matchesFrame F tc) (M : Finset B) (j : Option B) {A : Raw B R}
    (hA : A ∈ rawBlock B R s H) :
    polynomial s M (dx tc j (attachRow M A)) =
      F.eulerPart (positive j) 1 (encode B R s A) := by
  induction hA using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,u,k,_,hk,rfl⟩ := h
    exact poly_dx_term hc M j w u k hk
  | zero => simp [Frame.eulerPart,Frame.affinePart]
  | add _ _ _ _ ih jh =>
    rw [map_add,map_add,map_add,ih,jh,map_add]
    simp only [Frame.eulerPart,Frame.affinePart,map_add]
    ring
  | smul _ _ _ ih =>
    rw [map_smul,map_smul,map_smul,ih,map_smul]
    simp only [Frame.eulerPart,Frame.affinePart,MvPolynomial.smul_eq_C_mul,pderiv_C_mul]
    ring

variable [DecidableEq B]

lemma poly_dy_term (hc : matchesFrame F tc) (i : B) (hi : i ∉ M)
    (w u : B →₀ ℕ) (k : ℕ) (hk : w.degree+k+(s+1) ≤ u.degree + Fintype.card B) :
    polynomial s M (dy tc i (attachRow (insert i M) (term R w u k))) =
      F.affinePart (y i) 1 (encode B R (s+1) (term R w u k)) := by
  rw [attach_term,dy_insert M w u k tc i hi,map_add,map_smul,poly_point,y_diff,
    Frame.affinePart,map_one,one_mul,hc.dY,form,map_sum,sum_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,← attach_term,poly_times M j (term_mem le_rfl hk),
    MvPolynomial.smul_eq_C_mul,mul_assoc]

theorem poly_dy (hc : matchesFrame F tc) (i : B) (hi : i ∉ M) {A : Raw B R}
    (hA : A ∈ rawBlock B R (s+1) H) :
    polynomial s M (dy tc i (attachRow (insert i M) A)) =
      F.affinePart (y i) 1 (encode B R (s+1) A) := by
  induction hA using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,u,k,_,hk,rfl⟩ := h
    exact poly_dy_term hc i hi w u k hk
  | zero => simp [Frame.affinePart]
  | add _ _ _ _ ih jh =>
    rw [map_add,map_add,map_add,ih,jh,map_add]
    simp only [Frame.affinePart,map_add]
    ring
  | smul _ _ _ ih =>
    rw [map_smul,map_smul,map_smul,ih,map_smul]
    simp only [Frame.affinePart,MvPolynomial.smul_eq_C_mul,pderiv_C_mul]
    ring

end Fruit.Fiber.Row
end

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Row

open Fruit.Rank.Line Fruit.Rank.Chart Fruit.Fiber.Koszul

variable {B R : Type} [Fintype B] [CommRing R] {t H s : ℕ}
variable {M : Finset B} {F : Frame B R} {tc : Coeff B R}

def pull (F : Frame B R) (t : ℕ) (M : Finset B) : Chain B R →ₗ[R] Raw B R :=
  (changeVars (t+M.card) F.new).comp (strip M)

def push (F : Frame B R) (t : ℕ) (M : Finset B) : Raw B R →ₗ[R] Chain B R :=
  (attachRow M).comp (changeVars (t+M.card) F.old)

lemma pull_mem (F : Frame B R) {v : Chain B R} (hv : v ∈ slice R t M H) :
    pull F t M v ∈ rawBlock B R (t+M.card) H :=
  (new_graded F).change_mem (strip_mem hv)

lemma push_mem (F : Frame B R) {A : Raw B R} (hA : A ∈ rawBlock B R (t+M.card) H) :
    push F t M A ∈ slice R t M H :=
  attach_mem ((old_graded F).change_mem hA)

lemma push_pull (F : Frame B R) {v : Chain B R} (hv : v ∈ slice R t M H) :
    push F t M (pull F t M v) = v := by
  rw [push,pull,LinearMap.comp_apply,LinearMap.comp_apply,
    change_old_new F (strip_mem hv),attach_strip hv]

lemma pull_push (F : Frame B R) {A : Raw B R} (hA : A ∈ rawBlock B R (t+M.card) H) :
    pull F t M (push F t M A) = A := by
  rw [push,pull,LinearMap.comp_apply,LinearMap.comp_apply,strip_attach,change_new_old F hA]

def chartEquiv (F : Frame B R) (t : ℕ) (M : Finset B) (H : ℕ) :
    slice R t M H ≃ₗ[R] rawBlock B R (t+M.card) H where
  toFun v := ⟨pull F t M v.val,pull_mem F v.property⟩
  invFun v := ⟨push F t M v.val,push_mem F v.property⟩
  left_inv v := Subtype.ext (push_pull F v.property)
  right_inv v := Subtype.ext (pull_push F v.property)
  map_add' u v := Subtype.ext (map_add (pull F t M) u.val v.val)
  map_smul' c u := Subtype.ext (map_smul (pull F t M) c u.val)

lemma realize_pull (F : Frame B R) {v : Chain B R} (hv : v ∈ slice R t M H) :
    realize F (t+M.card) (pull F t M v) = polynomial (t+M.card) M v := by
  rw [realize_apply,pull,LinearMap.comp_apply,(new_graded F).encode_change (strip_mem hv),
    F.from_reduced]
  rfl

theorem pull_dx (hc : matchesFrame F tc) (j : Option B) {v : Chain B R} (hv : v ∈ slice R t M H) :
    pull F t M (dx tc j v) = rawColumn F.a 1 j (pull F t M v) := by
  apply realize_inj F (t+M.card)
  rw [realize_pull F (dx_mem tc j hv),realize_column F _ _ j (pull_mem F hv),
    realize_pull F hv]
  have he := poly_dx hc M j (strip_mem hv)
  rw [attach_strip hv] at he
  exact he

lemma realize_mul (F : Frame B R) (j : Option (Option B)) {A : Raw B R}
    (hA : A ∈ rawBlock B R (s+1) H) :
    realize F s (liftedMul F j A) = X (axis j) * realize F (s+1) A := by
  rw [realize_apply,realize_apply]
  rcases j with _ | (_ | i)
  · rw [liftedMul,one_apply_eq_self,encode_Z hA,map_mul,bind₁_X_right]
    rfl
  · rw [liftedMul,encode_X,map_mul,bind₁_X_right]
    rfl
  · rw [← F.old_new (axis (some (some i))),← map_mul]
    apply congrArg (bind₁ F.old)
    rw [liftedMul,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,
      LinearMap.smul_apply,one_apply_eq_self,map_smul,map_sub,map_add,map_smul,
      encode_L,encode_X,encode_Z hA,axis,positive,l,Frame.new]
    simp only [MvPolynomial.smul_eq_C_mul,l]
    ring

theorem pull_times (F : Frame B R) (j : Option (Option B)) {v : Chain B R}
    (hv : v ∈ slice R (t+1) M H) :
    pull F t M (times R j v) = liftedMul F j (pull F (t+1) M v) := by
  have he : t+1+M.card = t+M.card+1 := by omega
  have hp := pull_mem F hv
  rw [he] at hp
  have hr := realize_pull F hv
  rw [he] at hr
  have hs := strip_mem hv
  rw [he] at hs
  apply realize_inj F (t+M.card)
  rw [realize_pull F (times_mem j hv),realize_mul F j hp,hr]
  have ha := poly_times M j hs
  rw [attach_strip hv] at ha
  exact ha

variable [LinearOrder B]

lemma realize_row (F : Frame B R) (s : ℕ) (i : B) (A : Raw B R) :
    realize F s ((splitting F).row i A) =
      F.affinePart (y i) 1 (realize F (s+1) A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [Frame.affinePart]
  | add u v ih jh =>
    rw [map_add,map_add,ih,jh,map_add]
    simp only [Frame.affinePart,map_add]
    ring
  | single q c =>
    obtain ⟨w,u,k⟩ := q
    have he : Finsupp.single (w,u,k) c = c • term R w u k := by
      rw [term,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [he,map_smul,map_smul,row_term,realize_relation,map_smul]
    simp only [Frame.affinePart,MvPolynomial.smul_eq_C_mul,pderiv_C_mul]
    ring

theorem pull_dy (hc : matchesFrame F tc) (i : B) (hi : i ∉ M) {v : Chain B R}
    (hv : v ∈ slice R t (insert i M) H) :
    pull F t M (dy tc i v) = (splitting F).row i (pull F t (insert i M) v) := by
  have he : t + (insert i M).card = t + M.card + 1 := by
    rw [card_insert_of_notMem hi,add_assoc]
  have hr := realize_pull F hv
  rw [he] at hr
  have hs := strip_mem hv
  rw [he] at hs
  apply realize_inj F (t+M.card)
  rw [realize_pull F (dy_mem tc i hi hv),realize_row,hr]
  have ha := poly_dy hc i hi hs
  rw [attach_strip hv] at ha
  exact ha

end Fruit.Fiber.Row
end

open Finset
open scoped Classical
noncomputable section
namespace Fruit.Fiber.Row

open Fruit.Rank.Line Fruit.Rank.Chart Fruit.Fiber.Koszul

variable {B R : Type} [Fintype B] [CommRing R]
variable {F : Frame B R} {tc : Coeff B R} {M : Finset B} {t n : ℕ}

/-- The zero column acts as the identity on packed indices.
Consequently the variable changes agree on all overlapping layers. -/
lemma pull_zero (F : Frame B R) {v : Chain B R} (hv : v ∈ slice R t M n) :
    pull F 0 M v = pull F t M v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := pull_times F none hv
    rw [times_zero,liftedMul,one_apply_eq_self] at he
    exact (ih (slice_lower (Nat.le_succ _) hv)).trans he

lemma push_zero (F : Frame B R) {A : Raw B R} (hA : A ∈ rawBlock B R (t+M.card) n) :
    push F 0 M A = push F t M A := by
  have hv := push_mem F hA
  calc
    _ = push F 0 M (pull F 0 M (push F t M A)) := by rw [pull_zero F hv,pull_push F hA]
    _ = _ := push_pull F (slice_lower (Nat.zero_le _) hv)

def topProject (F : Frame B R) : Chain B R →ₗ[R] Space B R :=
  (project 1).comp (pull F 0 ∅)

def topLift (F : Frame B R) : Space B R →ₗ[R] Chain B R :=
  (push F 0 ∅).comp (insertZero B R)

lemma project_at (F : Frame B R) {v : Chain B R} (hv : v ∈ slice R t ∅ n) :
    topProject F v = project 1 (pull F t ∅ v) := by
  rw [topProject,LinearMap.comp_apply,pull_zero F hv]

lemma lift_at (F : Frame B R) {w : Space B R} (hw : w ∈ block B R t n) :
    topLift F w = push F t ∅ (insertZero B R w) := by
  have he : insertZero B R w ∈ rawBlock B R (t+(∅ : Finset B).card) n := insert_block B R t n hw
  exact push_zero F he

lemma project_mem (F : Frame B R) {v : Chain B R} (hv : v ∈ slice R t ∅ n) :
    topProject F v ∈ block B R t n := by
  rw [project_at F hv]
  have hp := pull_mem F hv
  rw [card_empty,add_zero] at hp
  exact project_block 1 t n hp

lemma lift_mem (F : Frame B R) {w : Space B R} (hw : w ∈ block B R t n) :
    topLift F w ∈ slice R t ∅ n := by
  rw [lift_at F hw]
  exact push_mem F (t := t) (M := ∅) (insert_block B R t n hw)

lemma project_lift (F : Frame B R) {w : Space B R} (hw : w ∈ block B R t n) :
    topProject F (topLift F w) = w := by
  have he : insertZero B R w ∈ rawBlock B R (t+(∅ : Finset B).card) n := insert_block B R t n hw
  rw [project_at F (lift_mem F hw),lift_at F hw,pull_push F he,section_project]

lemma project_dx (hc : matchesFrame F tc) (j : Option B) {v : Chain B R}
    (hv : v ∈ slice R t ∅ n) :
    topProject F (dx tc j v) = column F.a 1 j (topProject F v) := by
  rw [project_at F (dx_mem tc j hv),pull_dx hc j hv,project_column,project_at F hv]

lemma project_times (F : Frame B R) (j : Option (Option B)) {v : Chain B R}
    (hv : v ∈ slice R (t+1) ∅ n) :
    topProject F (times R j v) = lineMult F j (topProject F v) := by
  rw [project_at F (times_mem j hv),pull_times F j hv,project_mul,project_at F hv]

section

variable [LinearOrder B]

lemma project_dy (hc : matchesFrame F tc) (i : B) {v : Chain B R}
    (hv : v ∈ slice R t {i} n) : topProject F (dy tc i v) = 0 := by
  have hs : v ∈ slice R t (insert i ∅) n := hv
  have h : (project (1 : R)).comp ((splitting F).row i) = 0 := by
    apply raw_ext
    intro w u k
    rw [LinearMap.comp_apply,row_term,map_sum,LinearMap.zero_apply]
    exact sum_eq_zero fun j _ => by rw [map_smul,project_relation,smul_zero]
  rw [project_at F (dy_mem tc i (notMem_empty _) hs),pull_dy hc i (notMem_empty _) hs]
  exact LinearMap.congr_fun h _

def diagonal (F : Frame B R) (t : ℕ) (M : Finset B) (i : B) : Module.End R (Chain B R) :=
  (push F t (insert i M)).comp ((edge F M i).comp (pull F t M))

lemma diagonal_eval (F : Frame B R) (t : ℕ) (M : Finset B) (i : B) (v : Chain B R) :
    diagonal F t M i v = push F t (insert i M) (edge F M i (pull F t M v)) := rfl

theorem diagonal_mem (F : Frame B R) (i : B) {v : Chain B R} (hv : v ∈ slice R t M n) :
    diagonal F t M i v ∈ slice R t (insert i M) n :=
  push_mem F (edge_mem F i (pull_mem F hv))

lemma diagonal_in (hc : matchesFrame F tc) {v : Chain B R} (hv : v ∈ slice R t M n)
    (i : B) (hi : i ∈ M) :
    push F t M (edge F (M.erase i) i ((splitting F).row i (pull F t M v))) =
      diagonal F t (M.erase i) i (dy tc i v) := by
  have hs : v ∈ slice R t (insert i (M.erase i)) n := by rw [insert_erase hi]; exact hv
  rw [diagonal_eval,pull_dy hc i (notMem_erase i M) hs,insert_erase hi]

lemma diagonal_out (hc : matchesFrame F tc) {v : Chain B R} (hv : v ∈ slice R t M n)
    (i : B) (hi : i ∉ M) :
    push F t M ((splitting F).row i (edge F M i (pull F t M v))) =
      dy tc i (diagonal F t M i v) := by
  have hd := diagonal_mem F i hv
  rw [← push_pull F (dy_mem tc i hi hd),pull_dy hc i hi hd,diagonal_eval,
    pull_push F (edge_mem F i (pull_mem F hv))]

theorem diagonal_identity (hc : matchesFrame F tc) {v : Chain B R} (hv : v ∈ slice R t M n) :
    v = (if M = ∅ then topLift F (topProject F v) else 0) +
      (∑ i ∈ M, diagonal F t (M.erase i) i (dy tc i v)) +
      ∑ i ∈ Mᶜ, dy tc i (diagonal F t M i v) := by
  have h := congrArg (push F t M) (edge_identity F (pull_mem F hv))
  rw [push_pull F hv,map_add,map_add,map_sum,map_sum] at h
  refine h.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
  · split
    · subst M
      rw [lift_at F (project_mem F hv),project_at F hv]
    · exact map_zero _
  · exact sum_congr rfl (diagonal_in hc hv)
  · exact sum_congr rfl fun i hi => diagonal_out hc hv i (mem_compl.mp hi)

def orderedCertificate (hc : matchesFrame F tc) : Certificate F tc where
  project := topProject F
  lift := topLift F
  H := diagonal F
  project_mem _ _ _ := project_mem F
  lift_mem _ _ _ := lift_mem F
  project_lift _ _ _ := project_lift F
  H_mem _ _ i _ _ _ := diagonal_mem F i
  homotopy _ _ _ _ := diagonal_identity hc
  project_dy _ i _ _ := project_dy hc i
  project_dx _ j _ _ := project_dx hc j
  project_times _ j _ _ := project_times F j

end

variable [deq : DecidableEq B]

def certificate (hc : matchesFrame F tc) : Certificate F tc := by
  let e := Fintype.equivFin B
  let ord : LinearOrder B := LinearOrder.lift' e e.injective
  let result := @orderedCertificate B R _ _ F tc ord hc
  have he : ord.toDecidableEq = deq := Subsingleton.elim _ _
  exact he ▸ result

end Fruit.Fiber.Row
end
end

/- Origin -/
section
open Finset Dwork Equiv TgfqtShortProof TgfqtShortProof.Toric
open scoped Classical
noncomputable section
namespace Fruit.Stage

variable {p a b n m : ℕ} [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
variable {S D H : Stage p B} {π τ : Perm (Option B)}

def Clear (S : Stage p B) := ∀ j, S.β j ≠ 0

lemma Move.clear (h : Move S D n π) (hs : S.Clear) : D.Clear := by
  intro i
  obtain ⟨j,rfl⟩ := π.surjective i
  rw [h.2]
  exact pow_ne_zero _ (hs j)

inductive Steps : Stage p B → Stage p B → ℕ → Perm (Option B) → Prop
  | unit {S D : Stage p B} {π : Perm (Option B)} (h : Move S D 1 π) : Steps S D 1 π
  | join {S D H : Stage p B} {π τ : Perm (Option B)} {n m : ℕ}
      (f : Steps S D n π) (g : Steps D H m τ) : Steps S H (n+m) (τ*π)

lemma Steps.move (h : Steps S D n π) : Move S D n π := by
  induction h with
  | unit f => exact f
  | join _ _ ih ip => exact ih.comp ip

lemma Steps.pos (h : Steps S D n π) : 0 < n := by
  induction h with
  | unit _ => exact Nat.zero_lt_one
  | join _ _ ih _ => exact Nat.add_pos_left ih _

lemma Steps.repeat (h : Steps S S n π) {j : ℕ} (hj : 0 < j) :
    Steps S S (n*j) (π^j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : j = 0
    · subst j
      simpa using h
    rw [Nat.mul_succ,pow_succ']
    exact (ih (by omega)).join h

lemma relay (f : ℕ → Stage p B) (hf : ∀ k, Move (f k) (f (k+1)) 1 1)
    (n : ℕ) (hn : 0 < n) : Steps (f 0) (f n) n 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      exact Steps.unit (hf 0)
    have h := (ih (by omega)).join (Steps.unit (hf n))
    rwa [one_mul] at h

lemma complete (f : ℕ → Stage p B) (hf : ∀ k, Move (f k) (f (k+1)) 1 1)
    (n : ℕ) (hn : 0 < n) (h : Move (f 0) (f 0) n π) :
    Steps (f 0) (f 0) n π := by
  cases n with
  | zero => omega
  | succ n =>
    by_cases he : n = 0
    · subst n
      exact .unit h
    have hu := relay f hf n (by omega)
    have he : Move (f n) (f 0) 1 π := by
      constructor
      · intro i j
        have hc : (f n).coeff i j = (f 0).coeff i j ^ p^n := by
          have hg := hu.move.1 i j
          simpa [Raw.evolve] using hg
        rw [h.1,Raw.evolve,Raw.evolve,hc,pow_succ,pow_one,pow_mul]
      intro j
      have hc : (f n).β j = (f 0).β j ^ p^n := hu.move.2 j
      rw [h.2,hc,pow_succ,pow_one,pow_mul]
    have he' := hu.join (Steps.unit he)
    rwa [mul_one] at he'

end Fruit.Stage

namespace Fruit.Pivot
open Rank.Chart Rank.Line Descent Table Fibre

variable {p a b : ℕ} [Fact p.Prime] [NeZero b]
variable {α β : Fin (a+1) → Bar p} {τ : Perm (Fin (a+1))}

def place (hi : Function.Injective α) (β : Fin (a+1) → Bar p) (k : ℕ) : Stage p (Fin a) where
  coeff := Raw.evolve (site α) k
  β j := values β j ^ p^k
  frame := frame hi k
  chart := Fiber.Row.certificate (chart_match hi k)
  nodes := frame_node hi k

theorem place_step (hi : Function.Injective α) (β : Fin (a+1) → Bar p) (k : ℕ) :
    Stage.Move (place hi β k) (place hi β (k+1)) 1 1 := by
  constructor
  · intro i j
    simp [place,Raw.evolve,pow_succ,pow_mul]
  intro j
  simp [place,pow_succ,pow_mul]

lemma place_site (hi : Function.Injective α) (β : Fin (a+1) → Bar p) :
    (place hi β 0).coeff = site α := by
  funext i j
  simp [place,Raw.evolve]

lemma place_values (hi : Function.Injective α) (β : Fin (a+1) → Bar p) :
    (place hi β 0).β = values β := by
  funext j
  simp [place]

lemma place_clear (hi : Function.Injective α) (h : ∀ i, β i ≠ 0) (k : ℕ) :
    (place hi β k).Clear :=
  fun j => pow_ne_zero _ (values_ne h j)

theorem place_cycle (h : Marked.Based τ α β b) :
    Stage.Steps (place h.1 β 0) (place h.1 β 0) b (rotate τ) := by
  apply Stage.complete (place h.1 β) (place_step h.1 β) b (NeZero.pos b)
  constructor
  · intro i j
    rw [place_site,Raw.evolve]
    exact site_turn h.1 h.2.1 _ _
  intro j
  rw [place_values]
  exact values_turn h.2.2.1 j

end Fruit.Pivot
end
end
