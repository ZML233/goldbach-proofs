import Conjectures.TriangleLogSaving.Pf16.Setup

-- DBase16
noncomputable section
namespace Six
open scoped Classical symmDiff

def wal (A : Finset ℕ) (x : ℕ) : ℝ :=
  ∏ p ∈ A, (-1:ℝ)^PF.a p x

def dg (T : Finset ℕ) (r : ℕ) (t : ℝ) (y z : ℕ) : ℝ :=
  ∑ A ∈ ball T r, t^A.card * (wal A y * wal A z)

def kern (X : ℕ) (T : Finset ℕ) (y z : ℕ) : ℝ :=
  (dg T (smallR X T) (16*eta X) y z)^2

def PosMat (Y : Finset ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ u : ℕ → ℝ, 0 ≤ ∑ y ∈ Y, ∑ z ∈ Y, f y z * (u y * u z)

end Six
end

-- DPos16
noncomputable section
namespace Six
open scoped Classical symmDiff

private theorem pos_wal_sum {Y : Finset ℕ} (C : Finset (Finset ℕ)) (w : Finset ℕ → ℝ)
    (hw : ∀ A ∈ C, 0 ≤ w A) (f : ℕ → ℕ → ℝ) (hf : PosMat Y f) :
    PosMat Y (fun y z => (∑ A ∈ C, w A * (wal A y * wal A z)) * f y z) := by
  intro u
  have h : 0 ≤ ∑ A ∈ C, w A * (∑ y ∈ Y, ∑ z ∈ Y,
      f y z * ((wal A y * u y) * (wal A z * u z))) :=
    Finset.sum_nonneg fun A hA =>
      mul_nonneg (hw A hA) (hf fun y => wal A y * u y)
  simp_rw [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  apply le_of_le_of_eq h
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A _ => by ring

theorem pos_dg {Y : Finset ℕ} (T : Finset ℕ) (r : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (f : ℕ → ℕ → ℝ) (hf : PosMat Y f) :
    PosMat Y (fun y z => dg T r t y z * f y z) :=
  pos_wal_sum (ball T r) (fun A => t^A.card) (fun _ _ => pow_nonneg ht _) f hf

private lemma toggle_del {A : Finset ℕ} {p : ℕ} (hp : p ∈ A) :
    A ∆ {p} = A.erase p := by
  ext q
  by_cases h : q = p
  · simp [Finset.mem_symmDiff, h, hp]
  · simp [Finset.mem_symmDiff, h]

private lemma toggle_add {A : Finset ℕ} {p : ℕ} (hp : p ∉ A) :
    A ∆ {p} = insert p A := by
  ext q
  by_cases h : q = p
  · simp [Finset.mem_symmDiff, h, hp]
  · simp [Finset.mem_symmDiff, h]

private lemma wal_toggle (A : Finset ℕ) (p y : ℕ) :
    (-1:ℝ)^(PF.a p y) * wal A y = wal (A ∆ {p}) y := by
  by_cases h : p ∈ A
  · rw [toggle_del h, wal, wal, ← Finset.mul_prod_erase A _ h, ← mul_assoc]
    have hs : (-1:ℝ)^(PF.a p y) * (-1:ℝ)^(PF.a p y) = 1 := by
      rw [← sq, ← sq_abs, abs_pow]
      norm_num
    rw [hs, one_mul]
  · rw [toggle_add h, wal, wal, Finset.prod_insert h]

private lemma toggle_diff (T : Finset ℕ) (y z : ℕ) :
    (T.card:ℝ) - 2 * (diff T y z).card =
      ∑ p ∈ T, (-1:ℝ)^PF.a p y * (-1:ℝ)^PF.a p z := by
  have hf : (T.filter fun p => p ∈ diff T y z) = diff T y z := by
    apply Finset.filter_mem_eq_inter.trans
    apply Finset.inter_eq_right.mpr
    exact Finset.symmDiff_subset_union.trans
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  calc
    _ = ∑ p ∈ T, ((1:ℝ) - 2 * (if p ∈ diff T y z then 1 else 0)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
        Finset.sum_const, nsmul_eq_mul, mul_one, hf]
    _ = _ := by
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hy : jacobiSym (y:ℤ) p = -1 <;>
        by_cases hz : jacobiSym (z:ℤ) p = -1 <;>
        norm_num [diff, bits, Finset.mem_symmDiff, hp, PF.a, hy, hz]

private def dw (r : ℕ) (t : ℝ) (A : Finset ℕ) : ℝ :=
  if A.card ≤ r then t^A.card else 0

private lemma dw_nonneg {t : ℝ} (ht : 0 ≤ t) (r : ℕ) (A : Finset ℕ) :
    0 ≤ dw r t A := by
  unfold dw
  split <;> positivity

private lemma dg_full (T : Finset ℕ) (r : ℕ) (t : ℝ) (y z : ℕ) :
    dg T r t y z = ∑ A ∈ T.powerset, dw r t A * (wal A y * wal A z) := by
  rw [dg, ball, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  unfold dw
  split <;> simp

private lemma dg_flip (T : Finset ℕ) (r : ℕ) (t : ℝ) (y z p : ℕ) (hp : p ∈ T) :
    ((-1:ℝ)^PF.a p y * (-1:ℝ)^PF.a p z) * dg T r t y z =
    ∑ A ∈ T.powerset, dw r t (A ∆ {p}) * (wal A y * wal A z) := by
  have mem (A : Finset ℕ) (hA : A ∈ T.powerset) : A ∆ {p} ∈ T.powerset :=
    Finset.mem_powerset.mpr (Finset.symmDiff_subset_union.trans (Finset.union_subset
      (Finset.mem_powerset.mp hA) (Finset.singleton_subset_iff.mpr hp)))
  rw [dg_full, Finset.mul_sum]
  refine Finset.sum_bij' (fun A _ => A ∆ {p}) (fun A _ => A ∆ {p}) mem mem
    (fun A _ => symmDiff_symmDiff_cancel_right _ _) (fun A _ => symmDiff_symmDiff_cancel_right _ _)
    ?_
  intro A _
  rw [symmDiff_symmDiff_cancel_right, ← wal_toggle, ← wal_toggle]
  ring

private def shiftedDw (T : Finset ℕ) (r : ℕ) (t c : ℝ) (A : Finset ℕ) : ℝ :=
  (∑ p ∈ T, dw r t (A ∆ {p})) - c * dw r t A

private lemma dg_shifted (T : Finset ℕ) (r : ℕ) (t c : ℝ) (y z : ℕ) :
    ((T.card:ℝ) - 2 * (diff T y z).card - c) * dg T r t y z =
    ∑ A ∈ T.powerset, shiftedDw T r t c A * (wal A y * wal A z) := by
  rw [toggle_diff, sub_mul, Finset.sum_mul]
  simp only [shiftedDw, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm (s := T.powerset)]
    exact Finset.sum_congr rfl fun p hp => dg_flip T r t y z p hp
  · rw [dg_full, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm

private lemma dw_interior {T A : Finset ℕ} {r : ℕ} {t : ℝ}
    (ht : 0 < t) (hr : 2 * r ≤ T.card) (hA : A ⊆ T) (hj : A.card < r) :
    (t/2*T.card)*dw r t A ≤ ∑ p ∈ T, dw r t (A ∆ {p}) := by
  have hsize : T.card ≤ 2 * (T \ A).card := by
    rw [Finset.card_sdiff_of_subset hA]
    omega
  have hc : (T.card:ℝ) ≤ 2 * (T \ A).card := by exact_mod_cast hsize
  have hs : t/2 * T.card ≤ ((T \ A).card:ℝ) * t := by
    linarith only [mul_le_mul_of_nonneg_left hc ht.le]
  calc
    _ ≤ ((T \ A).card:ℝ) * t * dw r t A :=
      mul_le_mul_of_nonneg_right hs (dw_nonneg ht.le _ _)
    _ = ∑ p ∈ T \ A, dw r t (A ∆ {p}) := by
      rw [dw, ite_eq_left hj.le, mul_assoc, ← pow_succ', ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      have h := (Finset.mem_sdiff.mp hp).2
      rw [toggle_add h, dw, Finset.card_insert_of_notMem h, ite_eq_left (show A.card + 1 ≤ r from hj)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => dw_nonneg ht.le _ _)

private lemma dw_boundary {T A : Finset ℕ} {r : ℕ} {t : ℝ}
    (ht : 0 < t) (hr : (T.card:ℝ)*t^2 ≤ r) (hA : A ⊆ T) (hj : A.card = r) :
    (t/2*T.card)*dw r t A ≤ ∑ p ∈ T, dw r t (A ∆ {p}) := by
  have hc : t/2 * (T.card:ℝ) * t ≤ A.card := by
    rw [hj]
    linarith only [hr, Nat.cast_nonneg (α := ℝ) r]
  apply le_of_mul_le_mul_right _ ht
  calc
    _ = (t/2*(T.card:ℝ)*t) * dw r t A := by ring
    _ ≤ (A.card:ℝ) * dw r t A := mul_le_mul_of_nonneg_right hc (dw_nonneg ht.le _ _)
    _ = (∑ p ∈ A, dw r t (A ∆ {p})) * t := by
      rw [Finset.sum_mul, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp => ?_
      have he := Finset.card_erase_add_one hp
      have hle : (A.erase p).card ≤ r := by omega
      rw [toggle_del hp, dw, ite_eq_left hj.le, dw, ite_eq_left hle, ← pow_succ, he]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hA
      (fun _ _ _ => dw_nonneg ht.le _ _)) ht.le

private lemma shifted_nonneg {X : ℕ} {T : Finset ℕ} (hη : 0 < eta X)
    (hr : 2 * smallR X T ≤ T.card) (A : Finset ℕ) (hA : A ∈ T.powerset) :
    0 ≤ shiftedDw T (smallR X T) (16 * eta X) (8 * eta X * T.card) A := by
  have ht : 0 < 16 * eta X := by positivity
  have hsub := Finset.mem_powerset.mp hA
  rw [shiftedDw, sub_nonneg, show 8 * eta X = (16 * eta X) / 2 by ring]
  rcases lt_trichotomy A.card (smallR X T) with hj | hj | hj
  · exact dw_interior ht hr hsub hj
  · exact dw_boundary ht (Nat.le_ceil _) hsub hj
  rw [dw, ite_eq_right hj.not_ge, mul_zero]
  exact Finset.sum_nonneg fun _ _ => dw_nonneg ht.le _ _

theorem dpos {X : ℕ} {T Y : Finset ℕ}
    (hη : 0 < eta X) (hr : 2 * smallR X T ≤ T.card)
    (f : ℕ → ℕ → ℝ) (hf : PosMat Y f) :
    0 ≤ ∑ y ∈ Y, ∑ z ∈ Y,
      ((T.card:ℝ) - 2 * (diff T y z).card - 8 * eta X * T.card) *
        (kern X T y z * f y z) := by
  have h₁ := pos_dg T (smallR X T) (16*eta X) (by positivity) f hf
  have h₂ := pos_wal_sum T.powerset _ (shifted_nonneg hη hr) _ h₁ (fun _ => 1)
  refine le_of_le_of_eq h₂ ?_
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  rw [← dg_shifted, kern]
  ring

end Six
end

-- DGram16
noncomputable section
namespace Six
open PF (ip window)

private theorem pos_diag16 {Y : Finset ℕ} {K : ℕ → ℕ → ℝ} (hp : PosMat Y K)
    (c : ℕ → ℝ) : PosMat Y (fun y z => K y z * (c y * c z)) := by
  intro u
  apply (hp (fun y => c y * u y)).trans_eq
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  ring

private theorem gram_nonneg16 {Y : Finset ℕ} {K : ℕ → ℕ → ℝ} (hp : PosMat Y K)
    (Q : Finset ℕ) (v : ℕ → ℕ → ℝ) {N : ℝ} (hN : 0 ≤ N) :
    0 ≤ ∑ y ∈ Y, ∑ z ∈ Y, K y z * (ip Q (v y) (v z) / N) := by
  simp only [← mul_div_assoc, ← Finset.sum_div]
  refine div_nonneg ?_ hN
  calc
    0 ≤ ∑ x ∈ Q, ∑ y ∈ Y, ∑ z ∈ Y, K y z * (v y x * v z x) :=
      Finset.sum_nonneg fun x _ => hp (fun y => v y x)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      simp only [ip, Finset.mul_sum]

private theorem pos_gram16 {Y : Finset ℕ} {K : ℕ → ℕ → ℝ} (hp : PosMat Y K)
    (Q : Finset ℕ) (v : ℕ → ℕ → ℝ) {N : ℝ} (hN : 0 ≤ N) :
    PosMat Y (fun y z => K y z * (ip Q (v y) (v z) / N)) := by
  intro u
  apply (gram_nonneg16 (pos_diag16 hp u) Q v hN).trans_eq
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem proj_identity16 (Q : Finset ℕ) (a v w : ℕ → ℝ) (c d : ℝ) :
    ip Q (fun x => v x - c * a x) (fun x => w x - d * a x) =
      ip Q v w - c * ip Q a w - d * ip Q a v + c*d * ip Q a a := by
  simp only [ip, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem proj_step16 {Y : Finset ℕ} {K : ℕ → ℕ → ℝ} (hp : PosMat Y K)
    (Q : Finset ℕ) (v : ℕ → ℕ → ℝ) (a : ℕ → ℝ) {N : ℝ} (hN : 0 < N)
    (ha : ip Q a a ≤ N) :
    (∑ y ∈ Y, ∑ z ∈ Y, K y z * ((ip Q a (v y) / N) * (ip Q a (v z) / N))) ≤
      ∑ y ∈ Y, ∑ z ∈ Y, K y z * (ip Q (v y) (v z) / N) := by
  let c (y : ℕ) := ip Q a (v y) / N
  let w (y x : ℕ) := v y x - c y * a x
  have h₁ := gram_nonneg16 hp Q w hN.le
  have h₂ := mul_nonneg (sub_nonneg.mpr ((div_le_one hN).mpr ha)) (hp c)
  apply sub_nonneg.mp
  apply (add_nonneg h₁ h₂).trans_eq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  unfold w
  rw [proj_identity16]
  unfold c
  ring

theorem pos_normG (X : ℕ) (T : Finset ℕ) (γ : ℕ → ℝ) (Y : Finset ℕ) :
    PosMat Y (normG X T γ) := by
  have hp : PosMat Y (fun _ _ => 1) := by
    intro u
    simp only [one_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _
  have hn : 0 ≤ 2*(X:ℝ) := by positivity
  have h₁ := pos_gram16 hp (window X) (vec T γ) hn
  have h₂ := pos_gram16 h₁ (window X) (vec T γ) hn
  change PosMat Y (fun y z => normG X T γ y z)
  simpa only [normG, gram, sq, one_mul] using h₂

private theorem proj_bound16 (X : ℕ) (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1) :
    ip (window X) α α ≤ 2 * (X:ℝ) := by
  calc
    _ ≤ ∑ _x ∈ window X, (1:ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul (hα x) (hα x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    _ = _ := by simp [window]

private theorem proj_fourth16 {r a b : ℝ} (hr : 0 ≤ r) (ha : r ≤ |a|) (hb : r ≤ |b|) :
    r^4 ≤ (a*b)*(a*b) := by
  have hm : r^2 ≤ |a*b| := by
    rw [sq, abs_mul]
    exact mul_le_mul ha hb hr (abs_nonneg _)
  calc
    _ = (r^2)^2 := by ring
    _ ≤ |a*b|^2 := pow_le_pow_left₀ (sq_nonneg _) hm _
    _ = _ := by rw [sq_abs, sq]

theorem gram_proj {X : ℕ} {T Y : Finset ℕ} {γ α : ℕ → ℝ} (hX : 1 < X)
    (hα : ∀ n, |α n| ≤ 1) (hY : Rich X T γ α Y) (K : ℕ → ℕ → ℝ)
    (hk : ∀ y z, 0 ≤ K y z) (hp : PosMat Y K) :
    (1 / (Real.log X)^14)^4 * (∑ y ∈ Y, ∑ z ∈ Y, K y z) ≤
      ∑ y ∈ Y, ∑ z ∈ Y, K y z * normG X T γ y z := by
  let N := 2 * (X:ℝ)
  let c (y : ℕ) := ip (window X) α (vec T γ y) / N
  let G (y z : ℕ) := ip (window X) (vec T γ y) (vec T γ z) / N
  have hN : 0 < N := by
    have hx : 0 < X := by omega
    unfold N
    positivity
  have ha := proj_bound16 X α hα
  have h₁ := proj_step16 (pos_diag16 hp c) (window X) (vec T γ) α hN ha
  have h₂ := proj_step16 (pos_gram16 hp (window X) (vec T γ) hN.le) (window X) (vec T γ) α hN ha
  calc
    _ ≤ ∑ y ∈ Y, ∑ z ∈ Y, (K y z * (c y * c z)) * (c y * c z) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => ?_
      rw [mul_comm _ (K y z), mul_assoc (K y z)]
      exact mul_le_mul_of_nonneg_left
        (proj_fourth16 (by positivity) (hY.2.2 y hy) (hY.2.2 z hz)) (hk y z)
    _ ≤ ∑ y ∈ Y, ∑ z ∈ Y, (K y z * (c y * c z)) * G y z := h₁
    _ = ∑ y ∈ Y, ∑ z ∈ Y, (K y z * G y z) * (c y * c z) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
    _ ≤ ∑ y ∈ Y, ∑ z ∈ Y, (K y z * G y z) * G y z := h₂
    _ = _ := by simp only [G, normG, gram, N, sq, mul_assoc]

end Six
end

-- DKernel16
noncomputable section
namespace Six
open scoped Classical symmDiff

private theorem dg_dominates {Y : Finset ℕ} (T : Finset ℕ) (r : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (f : ℕ → ℕ → ℝ) (hf : PosMat Y f) :
    (∑ y ∈ Y, ∑ z ∈ Y, f y z) ≤
      ∑ y ∈ Y, ∑ z ∈ Y, dg T r t y z * f y z := by
  let F (A : Finset ℕ) := t^A.card *
    (∑ y ∈ Y, ∑ z ∈ Y, f y z * (wal A y * wal A z))
  have hnon (A : Finset ℕ) (_ : A ∈ ball T r) : 0 ≤ F A :=
    mul_nonneg (pow_nonneg ht _) (hf (wal A))
  have hmem : ∅ ∈ ball T r := by simp [ball]
  calc
    _ = F ∅ := by simp [F, wal]
    _ ≤ ∑ A ∈ ball T r, F A := Finset.single_le_sum hnon hmem
    _ = _ := by
      unfold F
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [dg, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_
      ring

private theorem pos_const (Y : Finset ℕ) : PosMat Y (fun _ _ => 1) := by
  intro u
  simp only [one_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← pow_two]
  exact sq_nonneg _

theorem kern_base {X : ℕ} (T Y : Finset ℕ) (he : 0 < eta X) :
    PosMat Y (kern X T) ∧
    (Y.card:ℝ)^2 ≤ ∑ y ∈ Y, ∑ z ∈ Y, kern X T y z := by
  have ht : 0 ≤ 16 * eta X := by positivity
  have h1 : PosMat Y (dg T (smallR X T) (16 * eta X)) := by
    simpa only [mul_one] using pos_dg T (smallR X T) _ ht _ (pos_const Y)
  have hk : kern X T = fun y z =>
      dg T (smallR X T) (16 * eta X) y z * dg T (smallR X T) (16 * eta X) y z := by
    funext y z
    rw [kern, pow_two]
  rw [hk]
  constructor
  · exact pos_dg T (smallR X T) _ ht _ h1
  · have h₂ := dg_dominates T (smallR X T) _ ht _ h1
    have h₁ := dg_dominates T (smallR X T) _ ht _ (pos_const Y)
    simp only [mul_one] at h₁
    refine le_trans ?_ (h₁.trans h₂)
    simp [pow_two]

theorem kern_cap {X : ℕ} (T : Finset ℕ) (he : 0 < eta X)
    (he' : 16 * eta X ≤ 1) (y z : ℕ) :
    kern X T y z ≤ ((ball T (smallR X T)).card:ℝ)^2 := by
  unfold kern
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (ball T (smallR X T)).card)]
  calc
    _ ≤ ∑ A ∈ ball T (smallR X T), |(16 * eta X)^A.card * (wal A y * wal A z)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ ball T (smallR X T), (1:ℝ) := by
      refine Finset.sum_le_sum fun A _ => ?_
      have hw (x : ℕ) : |wal A x| = 1 := by
        simp [wal, Finset.abs_prod, abs_pow]
      rw [abs_mul, abs_mul, hw, hw, one_mul, mul_one, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) he'
    _ = _ := by simp

end Six
end

-- Ball16
noncomputable section
namespace Six
open Filter Real

private lemma ball16_card_pos (T : Finset ℕ) (r : ℕ) : 0 < ((ball T r).card:ℝ) := by
  have h : (∅ : Finset ℕ) ∈ ball T r := by simp [ball]
  exact_mod_cast (Finset.card_pos.mpr ⟨_, h⟩)

private lemma ball16_weight (T : Finset ℕ) (r : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ((ball T r).card:ℝ) * z^r ≤ (1+z)^T.card := by
  calc
    _ = ∑ _A ∈ ball T r, z^r := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ A ∈ ball T r, z^A.card :=
      Finset.sum_le_sum fun A hA =>
        pow_le_pow_of_le_one hz hz' (Finset.mem_filter.mp hA).2
    _ ≤ ∑ A ∈ T.powerset, z^A.card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
    _ = (1+z)^T.card := by
      simpa only [Finset.prod_const] using (Finset.prod_one_add (f := fun _ => z) T).symm

private lemma ball16_log (T : Finset ℕ) (r : ℕ) {j : ℝ} (hj : 1 ≤ j) :
    log ((ball T r).card:ℝ) ≤ T.card * (1/j^2) + 2 * r * log j := by
  have hjp := zero_lt_one.trans_le hj
  have hz : 0 < 1/j^2 := by positivity
  have hz' : 1/j^2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hj) (by positivity)
  have hb := ball16_card_pos T r
  have h := log_le_log (by positivity) (ball16_weight T r hz.le hz')
  rw [log_mul hb.ne' (by positivity), log_pow, one_div, log_inv, log_pow, log_pow,
    Nat.cast_ofNat] at h
  have hl : log (1+(j^2)⁻¹) ≤ (j^2)⁻¹ := by
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+(j^2)⁻¹)]
  rw [one_div]
  linarith only [h, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) T.card)]

private lemma ball16_eta_low {X : ℕ} (hL : 1 ≤ log X) (hj : 1 ≤ log (log X)) :
    1 / log X ≤ 2 * eta X := by
  have hpos := zero_lt_one.trans_le hL
  have hjp := zero_lt_one.trans_le hj
  have he : 0 < eta X := Real.rpow_pos_of_pos hjp _
  calc
    _ ≤ 1 / log (log X) := div_le_div_of_nonneg_left zero_le_one hjp
      (by linarith only [log_le_sub_one_of_pos hpos])
    _ = log (log X) ^ (-1:ℝ) := by rw [Real.rpow_neg_one, one_div]
    _ ≤ eta X := Real.rpow_le_rpow_of_exponent_le hj (by norm_num)
    _ ≤ _ := by linarith only [he]

private lemma ball16_eta_range : ∀ᶠ X : ℕ in atTop,
    1 < X ∧ 8 ≤ log X ∧ 1 ≤ log (log X) ∧ 0 < eta X ∧ 16 * eta X ≤ 1/2 := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hj : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp ht
  have he := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2/3)).comp hj
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop 8),
    hj.eventually (eventually_ge_atTop 1),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32))] with X hX hL hj' he'
  change eta X < 1/32 at he'
  exact ⟨hX, hL, hj', Real.rpow_pos_of_pos (zero_lt_one.trans_le hj') _,
    by linarith only [he']⟩

theorem ball16_range : ∀ᶠ X : ℕ in atTop, ∀ T : Finset ℕ, size X T →
    1 < X ∧ 0 < eta X ∧ 16 * eta X ≤ 1 ∧ 2 * smallR X T ≤ T.card ∧
    (1 / (Real.log X)^60)^2 ≤ 2 * eta X * (1/(Real.log X)^14)^4 := by
  filter_upwards [ball16_eta_range] with X h
  obtain ⟨hX, hL, hj, he, hs⟩ := h
  intro T hT
  have hL' : 1 ≤ log X := by linarith
  refine ⟨hX, he, by linarith, ?_, ?_⟩
  · have ht : (4:ℝ) ≤ T.card := by linarith only [hL, hT.1]
    have hc : (smallR X T:ℝ) < T.card * (16 * eta X)^2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 16 * eta X) hs 2
    exact_mod_cast (show 2 * (smallR X T:ℝ) ≤ (T.card:ℝ) by
      linarith only [hc, ht, mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) T.card)])
  · have hpos := zero_lt_one.trans_le hL'
    calc
      _ = 1/(log X)^120 := by rw [div_pow, one_pow, ← pow_mul]
      _ ≤ 1/(log X)^57 := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ hL' (by decide))
      _ = 1/log X * (1/(log X)^14)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (ball16_eta_low hL' hj) (by positivity)

private lemma ball16_growth : ∀ᶠ L : ℝ in atTop, 1000000*(log L)^2 ≤ L := by
  have h := (isLittleO_log_rpow_rpow_atTop ((2:ℕ):ℝ)
    (by norm_num : (0:ℝ) < 1)).bound (by norm_num : (0:ℝ) < 1/1000000)
  filter_upwards [eventually_gt_atTop 0, h] with L hL ho
  rw [Real.rpow_natCast, Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg hL.le] at ho
  linarith only [ho]

private lemma ball16_thin : ∀ᶠ j : ℝ in atTop,
    400000 ≤ j ∧ (j^(-(2/3:ℝ)))^2 * j * log j ≤ 1/100000000 := by
  filter_upwards [eventually_ge_atTop 400000,
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).bound
      (by norm_num : (0:ℝ) < 1/100000000)] with j hj ho
  have hjp : 0 < j := by linarith
  have hl : 0 ≤ log j := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_pos_of_pos hjp _).le] at ho
  refine ⟨hj, ?_⟩
  have he : (j^(-(2/3:ℝ)))^2 * j * j^(1/3:ℝ) = 1 := by
    rw [sq, ← Real.rpow_add hjp, ← Real.rpow_add_one hjp.ne', ← Real.rpow_add hjp]
    norm_num
  calc
    _ ≤ (j^(-(2/3:ℝ)))^2 * j * (1/100000000 * j^(1/3:ℝ)) :=
      mul_le_mul_of_nonneg_left ho (by positivity)
    _ = _ := by linarith only [he]

private lemma ball16_linear {L j k : ℝ} (hL : 0 < L) (hj : 400000 ≤ j)
    (hk : k ≤ 4 * L) : k * (1/j^2) * j ≤ L/100000 := by
  have hjp : 0 < j := by linarith
  calc
    _ = k / j := by field_simp
    _ ≤ _ := (div_le_div_iff₀ hjp (by norm_num)).mpr (by
      linarith only [hk, mul_le_mul_of_nonneg_left hj hL.le])

private lemma ball16_radius {L j k e r : ℝ} (hj : 400000 ≤ j)
    (hL : 1000000*j^2 ≤ L) (he : e^2 * j * log j ≤ 1/100000000)
    (hk₀ : 0 ≤ k) (hk : k ≤ 4*L) (hr : r ≤ k*(16*e)^2+1) :
    r * log j * j ≤ L/10000 := by
  have hjp : 0 < j := by linarith
  have hl : 0 ≤ log j := Real.log_nonneg (by linarith)
  have ht : log j ≤ j := by linarith only [log_le_sub_one_of_pos hjp]
  calc
    _ ≤ (k*(16*e)^2+1) * log j * j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hl) hjp.le
    _ = 256*k*(e^2*j*log j) + log j*j := by ring
    _ ≤ 256*k*(1/100000000) + j*j := add_le_add
        (mul_le_mul_of_nonneg_left he (by positivity))
        (mul_le_mul_of_nonneg_right ht hjp.le)
    _ ≤ _ := by linarith only [hL, hk, sq_nonneg j]

private lemma ball16_size_upper {X : ℕ} {T : Finset ℕ} (hL : 1 ≤ log X) (hs : size X T) :
    (T.card:ℝ) ≤ 4 * log X := by
  have h2 : 1/2 ≤ log 2 := by linarith only [Real.log_two_gt_d9]
  have h : log X / log 2 ≤ 2 * log X := by
    rw [div_le_iff₀ (by linarith only [h2] : 0 < log 2)]
    linarith only [mul_le_mul_of_nonneg_left h2 (by linarith only [hL] : 0 ≤ log X)]
  linarith only [hL, h, hs.2]

private lemma ball16_volume : ∀ᶠ X : ℕ in atTop, ∀ T : Finset ℕ, size X T →
    3 * (log X)^85 * ((ball T (smallR X T)).card:ℝ)^2 ≤ big X := by
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
    tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop 1), ht.eventually ball16_growth,
    ht'.eventually ball16_thin] with X hL hg hh
  intro T hs
  obtain ⟨hj, he⟩ := hh
  let j := log (log X)
  change 400000 ≤ j at hj
  change 1000000*j^2 ≤ log X at hg
  change (eta X)^2 * j * log j ≤ 1/100000000 at he
  have hjp : 0 < j := by linarith
  have hl : 0 < log X := zero_lt_one.trans_le hL
  have hk := ball16_size_upper hL hs
  have hlin := ball16_linear hl hj hk
  have hr : (smallR X T:ℝ) ≤ T.card * (16 * eta X)^2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hrad := ball16_radius hj hg he (Nat.cast_nonneg _) hk hr
  have hb := ball16_log T (smallR X T) (show 1 ≤ j by linarith)
  have hb' := mul_le_mul_of_nonneg_right hb hjp.le
  have h3 : log 3 * j ≤ 2 * j^2 := by
    have h3' : log 3 ≤ 2 * j := by
      linarith only [hj, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [mul_le_mul_of_nonneg_right h3' hjp.le]
  have hbp := ball16_card_pos T (smallR X T)
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  change (log 3 + 85*j) + 2*log ((ball T (smallR X T)).card:ℝ) ≤ log X / (1000*j)
  rw [le_div_iff₀ (by positivity)]
  linarith only [hg, hlin, hrad, hb', h3, sq_nonneg j]
theorem ball16_final : ∀ᶠ X : ℕ in atTop, ∀ T : Finset ℕ, size X T → ∀ M N : ℝ,
    X / (Real.log X)^14 ≤ M →
    2 * eta X * (1/(Real.log X)^14)^4 * M^2 ≤ N * ((ball T (smallR X T)).card:ℝ)^2 →
    3*(X:ℝ)^2 / big X ≤ N := by
  filter_upwards [ball16_eta_range, ball16_volume] with X h hv
  obtain ⟨_, hL, hj, he, _⟩ := h
  intro T hs M N hM hN
  have hL' : 1 ≤ log X := by linarith only [hL]
  have hpos := zero_lt_one.trans_le hL'
  let B := ((ball T (smallR X T)).card:ℝ)
  have hbp : 0 < B := ball16_card_pos _ _
  have hnp : 0 ≤ N := nonneg_of_mul_nonneg_left
    (le_trans (by positivity) hN) (by positivity : 0 < B^2)
  have hweak : (X:ℝ)^2 / (log X)^85 ≤ N * B^2 := calc
    _ = 1/log X * (1/(log X)^14)^4 * ((X:ℝ)/(log X)^14)^2 := by ring
    _ ≤ 2 * eta X * (1/(log X)^14)^4 * M^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (ball16_eta_low hL' hj) (by positivity))
        (pow_le_pow_left₀ (by positivity) hM 2) (by positivity) (by positivity)
    _ ≤ _ := hN
  apply (div_le_iff₀ (show 0 < big X from exp_pos _)).mpr
  calc
    _ = 3 * (log X)^85 * ((X:ℝ)^2 / (log X)^85) := by field_simp
    _ ≤ 3 * (log X)^85 * (N * B^2) := mul_le_mul_of_nonneg_left hweak (by positivity)
    _ = N * (3 * (log X)^85 * B^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hv T hs) hnp
end Six
end
