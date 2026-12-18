import QuarterModulus12
namespace QuarterFifth.Dyadic11
open Finset DirichletCharacter
open scoped Classical
noncomputable section

variable (S V : Finset ℕ) (c : ℕ → ℕ → ℂ) {n : ℕ}

def twist12 (χ : DirichletCharacter ℂ n) :=
  bilinear S V c (fun s => χ (s : ZMod n)) (fun v => χ (v : ZMod n))

def progression12 (a : ZMod n) : ℂ :=
  ∑ s ∈ S, ∑ v ∈ V, if a = (s : ZMod n) * v then c s v else 0

def reduced12 (n : ℕ) : ℂ :=
  ∑ s ∈ S, ∑ v ∈ V, if IsUnit ((s : ZMod n) * v) then c s v else 0

def deviation12 (a : ZMod n) :=
  progression12 S V c a - (invPhi n : ℂ) * reduced12 S V c n

theorem principal12 (n : ℕ) :
    twist12 S V c (1 : DirichletCharacter ℂ n) = reduced12 S V c n := by
  unfold twist12 bilinear reduced12
  refine sum_congr rfl fun s _ => sum_congr rfl fun v _ => ?_
  rw [← map_mul]
  split
  next h => rw [MulChar.one_apply h, mul_one]
  next h => rw [MulChar.map_nonunit _ h, mul_zero]

variable [NeZero n] {a : ZMod n}

theorem orthogonal12 (ha : IsUnit a) :
    (∑ χ : DirichletCharacter ℂ n, χ a⁻¹ * twist12 S V c χ) =
    (n.totient : ℂ) * progression12 S V c a := by
  unfold twist12 bilinear progression12
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp_rw [← map_mul, mul_left_comm _ (c s v), ← mul_sum,
    sum_char_inv_mul_char_eq ℂ ha]
  split <;> ring

theorem deviation_identity12 (ha : IsUnit a) :
    deviation12 S V c a = (invPhi n : ℂ) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).erase 1,
        χ a⁻¹ * twist12 S V c χ := by
  have h := sum_erase_add univ (fun χ : DirichletCharacter ℂ n =>
    χ a⁻¹ * twist12 S V c χ) (mem_univ 1)
  have hi : IsUnit a⁻¹ := by
    obtain ⟨u,rfl⟩ := ha
    rw [ZMod.inv_coe_unit]
    exact Units.isUnit _
  rw [orthogonal12 S V c ha, MulChar.one_apply hi, one_mul, principal12] at h
  rw [eq_sub_of_add_eq h, mul_sub, ← mul_assoc]
  have hp : (n.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos n)).ne'
  simp [invPhi, hp, deviation12]

theorem deviation_le12 (ha : IsUnit a) :
    ‖deviation12 S V c a‖ ≤ invPhi n *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).erase 1, ‖twist12 S V c χ‖ := by
  have hp : 0 ≤ invPhi n := by unfold invPhi; positivity
  rw [deviation_identity12 S V c ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)) hp
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

theorem cover12 (ha : IsUnit a) (R : ℕ) (ds : Finset ℕ)
    (h : ∀ r : ℕ, R ≤ r → r ≤ n → ∃ D ∈ ds, r ∈ Ico D (2*D)) :
    ‖deviation12 S V c a‖ ≤ invPhi n *
      (∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ n)).erase 1).filter
        (fun χ => χ.conductor < R), ‖twist12 S V c χ‖) +
      ∑ D ∈ ds, invPhi n *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).filter
          (fun χ => χ.conductor ∈ Ico D (2*D)), ‖twist12 S V c χ‖ := by
  refine (deviation_le12 S V c ha).trans ?_
  rw [← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold invPhi; positivity)
  rw [← sum_filter_add_sum_filter_not _ (fun χ : DirichletCharacter ℂ n => χ.conductor < R)]
  refine add_le_add le_rfl ?_
  simp_rw [sum_filter]
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset 1 univ)
    (fun χ _ _ => sum_nonneg fun D _ => by split <;> simp))
  refine sum_le_sum fun χ _ => ?_
  split
  next hc =>
    obtain ⟨D,hD,hr⟩ := h χ.conductor (le_of_not_gt hc)
      (Nat.le_of_dvd (NeZero.pos n) χ.conductor_dvd_level)
    exact le_trans (le_of_eq (ite_eq_left hr).symm)
      (single_le_sum (f := fun d => if χ.conductor ∈ Ico d (2*d) then ‖twist12 S V c χ‖ else 0)
        (fun _ _ => by split <;> simp) hD)
  next => exact sum_nonneg fun _ _ => by split <;> simp

theorem progression_strip12 (m l k B N J X Q R : ℕ) (ds : Finset ℕ)
    (a : (n : ℕ) → ZMod n) (ha : ∀ n ∈ Icc 1 Q, IsUnit (a n))
    (hd : ∀ D ∈ ds, 0 < D)
    (hc : ∀ r : ℕ, R ≤ r → r ≤ Q → ∃ D ∈ ds, r ∈ Ico D (2*D))
    (hb : N^3 ≤ B^50) (hn : 0 < N)
    (hv : ∃ s : ℕ, k*s < N ∧ N^3 ≤ s^50) (hh : m+l < 2^J) :
    (∑ n ∈ Icc 1 Q, ‖deviation12 (Ico m (m+l)) (Ico 1 (1+k)) (triples N X B) (a n)‖) ≤
    (∑ n ∈ Icc 1 Q, invPhi n *
      ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ n)).erase 1).filter
        (fun χ => χ.conductor < R), norm12 m l k B N X n χ) +
    ∑ D ∈ ds, (1 + Real.log ↑(Q/D : ℕ))^2 *
      (J * (1 / (D : ℝ) * (Real.sqrt l + 2*D) * (Real.sqrt k + 2*D) *
        (Real.sqrt l * Real.sqrt ((k : ℝ) * 22050)))) := by
  have hp : ∀ n ∈ Icc 1 Q, NeZero n := fun n h => ⟨Nat.ne_of_gt (mem_Icc.mp h).1⟩
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum fun D hD =>
    modulus_strip12 m l k D B N J X Q (hd D hD) hb hn hv hh))
  rw [sum_comm (s := ds) (t := Icc 1 Q), ← sum_add_distrib]
  refine sum_le_sum fun n h => ?_
  have : NeZero n := hp n h
  have he : @Finset.erase (DirichletCharacter ℂ n) (fun x y => Classical.propDecidable (x = y)) univ 1 = univ.erase 1 := by ext; simp
  rw [he]
  exact cover12 (Ico m (m+l)) (Ico 1 (1+k)) (triples N X B) (ha n h) R ds (fun r hr hrn => hc r hr (hrn.trans (mem_Icc.mp h).2))
#print axioms deviation_identity12
#print axioms progression_strip12
end
end QuarterFifth.Dyadic11
