import QuarterStrip11
namespace QuarterFifth.Dyadic11
open Finset DirichletCharacter
open scoped Classical
noncomputable section

def invPhi (n : ℕ) : ℝ := 1 / (n.totient : ℝ)

theorem phi_split {r q : ℕ} (hr : 0 < r) (hq : 0 < q) :
    invPhi (r*q) ≤ invPhi q * invPhi r := by
  unfold invPhi
  calc
    _ ≤ 1 / ((r.totient : ℝ) * q.totient) :=
      one_div_le_one_div_of_le
        (by exact_mod_cast Nat.mul_pos (Nat.totient_pos.mpr hr) (Nat.totient_pos.mpr hq))
        (by exact_mod_cast Nat.totient_super_multiplicative r q)
    _ = _ := by simp [one_div, mul_comm]

theorem multiples12 (Q D r : ℕ) (hd : 0 < D) (hr : D ≤ r) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 Q with r ∣ n, f n) =
    ∑ q ∈ Icc 1 (Q/D) with r*q ≤ Q, f (r*q) := by
  symm
  have hp := hd.trans_le hr
  refine sum_bij (fun q _ => r*q) ?_ ?_ ?_ (by intros; rfl)
  · intro q h
    obtain ⟨h,hq⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp (mem_Icc.mp h).1,hq⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e
  · intro n h
    obtain ⟨h,⟨q,rfl⟩⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_Icc.mp h
    refine ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd).mpr ?_⟩,hb⟩,rfl⟩
    · by_contra! hq
      simp [show q = 0 by omega] at ha
    · rw [mul_comm]
      exact (Nat.mul_le_mul_right q hr).trans hb

theorem aggregate12 (Q D : ℕ) (hd : 0 < D) (F : ℕ → ℕ → ℝ)
    (hf : ∀ n r, 0 ≤ F n r) (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ q : ℕ, (∑ r ∈ Icc 1 (2*D), |weight D r| * F (r*q) r) ≤ C) :
    (∑ n ∈ Icc 1 Q, ∑ r ∈ Ico D (2*D) with r ∣ n, invPhi n * F n r) ≤
    (1 + Real.log ↑(Q/D : ℕ))^2 * C := by
  simp_rw [sum_filter]
  rw [sum_comm]
  simp_rw [← sum_filter]
  have he : (∑ r ∈ Ico D (2*D), ∑ n ∈ Icc 1 Q with r ∣ n, invPhi n * F n r) =
      ∑ r ∈ Ico D (2*D), ∑ q ∈ Icc 1 (Q/D) with r*q ≤ Q, invPhi (r*q) * F (r*q) r :=
    sum_congr rfl fun r hr => multiples12 Q D r hd (mem_Ico.mp hr).1 (fun n => invPhi n * F n r)
  rw [he]
  simp_rw [sum_filter]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Conjectures.Goldbach.SelbergSharpLargeSieve_aux.GoldbachEstermann.sum_inv_totient_le (Q/D)) hc)
  rw [sum_mul]
  refine sum_le_sum fun q hq => ?_
  have hp : 0 ≤ invPhi q := by unfold invPhi; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h q) hp)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show Ico D (2*D) ⊆ Icc 1 (2*D) from fun r hr =>
      mem_Icc.mpr ⟨hd.trans_le (mem_Ico.mp hr).1,(mem_Ico.mp hr).2.le⟩)
    (fun r _ _ => mul_nonneg hp (mul_nonneg (abs_nonneg _) (hf _ _))))
  refine sum_le_sum fun r hr => ?_
  split
  · rw [weight, ite_eq_left (mem_Ico.mp hr), abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / r.totient), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (phi_split (hd.trans_le (mem_Ico.mp hr).1)
      (mem_Icc.mp hq).1) (hf _ _)
  · exact mul_nonneg hp (mul_nonneg (abs_nonneg _) (hf _ _))

def lifted12 (f : (n : ℕ) → DirichletCharacter ℂ n → ℝ) (n r : ℕ) : ℝ :=
  if h : r ∣ n then
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
      f n (changeLevel h ψ)
  else 0

theorem fiber12 (f : (n : ℕ) → DirichletCharacter ℂ n → ℝ)
    {n r : ℕ} [NeZero n] (h : r ∣ n) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).filter (fun χ => χ.conductor = r),
      f n χ) = lifted12 f n r := by
  unfold lifted12
  rw [dite_eq_left h]
  symm
  refine sum_bij (fun ψ _ => changeLevel h ψ) ?_
    (fun _ _ _ _ e => changeLevel_injective h e) ?_ (by intros; rfl)
  · intro ψ hp
    exact mem_filter.mpr ⟨mem_univ _, (conductor_changeLevel ψ h).trans (mem_filter.mp hp).2⟩
  · intro χ hc
    have he := (mem_filter.mp hc).2
    subst r
    exact ⟨χ.primitiveCharacter, mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩,
      χ.changeLevel_primitiveCharacter⟩

theorem regroup12 (f : (n : ℕ) → DirichletCharacter ℂ n → ℝ)
    (D n : ℕ) [NeZero n] :
    (invPhi n * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).filter
      (fun χ => χ.conductor ∈ Ico D (2*D)), f n χ) =
    ∑ r ∈ Ico D (2*D) with r ∣ n, invPhi n * lifted12 f n r := by
  rw [← sum_fiberwise_of_maps_to (g := fun χ : DirichletCharacter ℂ n => χ.conductor)
    (t := (Ico D (2*D)).filter (· ∣ n))
    (fun χ hc => mem_filter.mpr ⟨(mem_filter.mp hc).2, χ.conductor_dvd_level⟩) (f n), mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [← fiber12 f (mem_filter.mp hr).2]
  congr 1
  refine sum_congr ?_ (by intros; rfl)
  ext χ
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun he => ⟨he.symm ▸ (mem_filter.mp hr).1,he⟩⟩

def norm12 (m l k B N X n : ℕ) (χ : DirichletCharacter ℂ n) : ℝ :=
  ‖bilinear (Ico m (m+l)) (Ico 1 (1+k)) (triples N X B)
    (fun s => χ (s : ZMod n)) (fun v => χ (v : ZMod n))‖

theorem modulus_strip12 (m l k D B N J X Q : ℕ)
    (hd : 0 < D) (hb : N^3 ≤ B^50) (hn : 0 < N)
    (hv : ∃ s : ℕ, k*s < N ∧ N^3 ≤ s^50) (hh : m+l < 2^J) :
    (∑ n ∈ Icc 1 Q, invPhi n * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ n)).filter
      (fun χ => χ.conductor ∈ Ico D (2*D)), norm12 m l k B N X n χ) ≤
    (1 + Real.log ↑(Q/D : ℕ))^2 *
      (J * (1 / (D : ℝ) * (Real.sqrt l + 2*D) * (Real.sqrt k + 2*D) *
        (Real.sqrt l * Real.sqrt ((k : ℝ) * 22050)))) := by
  refine le_trans (le_of_eq (sum_congr rfl ?_))
    (aggregate12 Q D hd (lifted12 (norm12 m l k B N X)) ?_ _ (by positivity) ?_)
  · intro n h
    have : NeZero n := ⟨Nat.ne_of_gt (mem_Icc.mp h).1⟩
    exact regroup12 _ D n
  · intro n r
    unfold lifted12
    split
    · exact sum_nonneg fun _ _ => norm_nonneg _
    · exact le_rfl
  · intro q
    simpa only [lifted12, dite_eq_left (dvd_mul_right _ _), norm12] using
      induced_strip m l k D B N J X q hd hb hn hv hh
#print axioms regroup12
#print axioms modulus_strip12
end
end QuarterFifth.Dyadic11
