import Conjectures.BenGreen.U4Dilation.Probes
import Conjectures.BenGreen.U4Dilation.Rank

/-! Counting incidences of twelve labels with an affine column.
The exponential weight of a matrix is exactly cancelled by the bound
on the size of each of its fibres. -/

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical Pointwise
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge

variable {p n : ℕ} [Fact p.Prime] {P : ℝ}

abbrev Triple (X : Type) := Four X × Four X × Four X

def relations (c : ZMod p) (X : Type) [AddCommGroup X] [Fintype X] [Module (ZMod p) X] :
    Finset (Triple X) :=
  univ.filter fun t => probe c t.1 + probe c t.2.1 = probe c t.2.2

lemma mem_relations (c : ZMod p) {X : Type} [AddCommGroup X] [Fintype X] [Module (ZMod p) X]
    (t : Triple X) : t ∈ relations c X ↔ probe c t.1 + probe c t.2.1 = probe c t.2.2 := by
  simp only [relations, mem_filter, mem_univ, true_and]

lemma rel_card (c : ZMod p) (X : Type) [AddCommGroup X] [Fintype X] [Module (ZMod p) X] :
    (relations c X).card ≤ (Fintype.card X)^11 := by
  let f (t : Triple X) := (t.1, t.2.1, Fin.tail t.2.2)
  have hf : Set.InjOn f ↑(relations c X) := by
    rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' e
    simp only [f, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, ht⟩ := e
    have a := (mem_filter.mp h).2
    have b := (mem_filter.mp h').2
    exact Prod.ext rfl (Prod.ext rfl (tail_unique (a.symm.trans b) ht))
  rw [← card_image_iff.mpr hf]
  refine (card_le_univ _).trans_eq ?_
  simp [Four]
  ring

def sampleMat (M : V p n → Mat p n) (c : ZMod p) (x : Four (V p n)) : Mat p n :=
  probe c (fun i => M (x i))

def defectMat (M : V p n → Mat p n) (c : ZMod p) (t : Triple (V p n)) :=
  sampleMat M c t.1 + sampleMat M c t.2.1 - sampleMat M c t.2.2

def sampleErr (E : V p n → Finset (V p n)) (c : ZMod p) (x : Four (V p n)) :=
  E (x 0) - E (x 1) + (E (x 2) - E (x 3)).image (fun v => c • v)

def defectErr (E : V p n → Finset (V p n)) (c : ZMod p) (t : Triple (V p n)) :=
  sampleErr E c t.1 + sampleErr E c t.2.1 - sampleErr E c t.2.2

def price (M : Mat p n) : ℝ := (p : ℝ) ^ rk M

lemma price_pos (M : Mat p n) : 0 < price M :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _

lemma price_fibre (M : Mat p n) (A E : Finset (V p n)) (h : ∀ m ∈ A, M m ∈ E) :
    (A.card : ℝ) * price M ≤ E.card * (Fintype.card (V p n) : ℝ) := by
  have h1 (v : V p n) : ((A.filter fun m => M m = v).card : ℝ) * price M ≤
      Fintype.card (V p n) := by
    have ht := card_linear_fiber_le M v
    rw [cardVR]
    have hsub := Nat.cast_le (α := ℝ) |>.mpr
      (card_le_card (filter_subset_filter (fun m => M m = v) (subset_univ A)))
    refine (mul_le_mul_of_nonneg_right (hsub.trans ht) (price_pos _).le).trans_eq ?_
    change (p : ℝ)^n * (p : ℝ)^(-rk M) * (p : ℝ)^rk M = _
    rw [mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr (Fact.out : p.Prime).pos : (0:ℝ) < p), neg_add_cancel, Real.rpow_zero, mul_one]
  have hsum := sum_le_sum (s := E) fun v _ => h1 v
  rw [← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise h, sum_const, nsmul_eq_mul] at hsum
  exact hsum

private lemma err_card (E : V p n → Finset (V p n)) (h : ∀ x, ((E x).card : ℝ) ≤ P)
    (c : ZMod p) (t : Triple (V p n)) : ((defectErr E c t).card : ℝ) ≤ P^12 := by
  have hP : 0 ≤ P := (Nat.cast_nonneg _).trans (h 0)
  have h2 (a b : V p n) : ((E a - E b).card : ℝ) ≤ P^2 := by
    rw [sq]
    refine (show ((E a - E b).card : ℝ) ≤ (E a).card * ((E b).card : ℝ)
      by exact_mod_cast card_sub_le).trans ?_
    exact mul_le_mul (h a) (h b) (by positivity) hP
  have h4 (x : Four (V p n)) : ((sampleErr E c x).card : ℝ) ≤ P^4 := by
    have hle : (sampleErr E c x).card ≤
        (E (x 0) - E (x 1)).card * (E (x 2) - E (x 3)).card :=
      card_add_le.trans (Nat.mul_le_mul_left _ card_image_le)
    have hle' := (Nat.cast_le (α := ℝ)).mpr hle
    rw [Nat.cast_mul] at hle'
    exact hle'.trans ((mul_le_mul (h2 _ _) (h2 _ _) (by positivity) (by positivity)).trans_eq (by ring))
  have hle : (defectErr E c t).card ≤
      (sampleErr E c t.1).card * (sampleErr E c t.2.1).card * (sampleErr E c t.2.2).card :=
    card_sub_le.trans (Nat.mul_le_mul_right _ card_add_le)
  have hle' := (Nat.cast_le (α := ℝ)).mpr hle
  simp only [Nat.cast_mul] at hle'
  exact hle'.trans ((mul_le_mul (mul_le_mul (h4 _) (h4 _) (by positivity) (by positivity))
    (h4 _) (by positivity) (by positivity)).trans_eq (by ring))

/-- A column can have its own affine function and its own scalar. -/
def Matches (M : V p n → Mat p n) (E : V p n → Finset (V p n))
    (m : V p n) (D : Finset (V p n)) : Prop :=
  ∃ (Q : Mat p n) (b : V p n), ∀ x ∈ D, M x m - (Q x + b) ∈ E x

lemma match_triple (M : V p n → Mat p n) (E : V p n → Finset (V p n))
    {m : V p n} {D : Finset (V p n)} (h : Matches M E m D)
    {c : ZMod p} {u v : V p n} {x y z : Four (V p n)}
    (hx : x ∈ reps D c u) (hy : y ∈ reps D c v) (hz : z ∈ reps D c (u+v)) :
    defectMat M c (x,y,z) m ∈ defectErr E c (x,y,z) := by
  obtain ⟨Q, b, hQ⟩ := h
  have h1 (w : V p n) (r : Four (V p n)) (hr : r ∈ reps D c w) :
      sampleMat M c r m - Q w ∈ sampleErr E c r := by
    obtain ⟨hr1, rfl⟩ := mem_reps.mp hr
    let e (i : Fin 4) := M (r i) m - (Q (r i) + b)
    have he (i : Fin 4) : e i ∈ E (r i) := hQ _ (hr1 i)
    have hf : sampleMat M c r m - Q (probe c r) = e 0 - e 1 + c • (e 2 - e 3) := by
      simp only [sampleMat, probe, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_add, map_sub, map_smul, e, smul_sub, smul_add]
      abel
    rw [hf]
    exact add_mem_add (sub_mem_sub (he 0) (he 1))
      (mem_image_of_mem _ (sub_mem_sub (he 2) (he 3)))
  have he := sub_mem_sub (add_mem_add (h1 _ _ hx) (h1 _ _ hy)) (h1 _ _ hz)
  rw [map_add Q] at he
  unfold defectErr
  convert he using 1
  simp only [defectMat, LinearMap.add_apply, LinearMap.sub_apply]
  abel

def spend (M : V p n → Mat p n) (E : V p n → Finset (V p n)) (m : V p n) : ℝ :=
  ∑ c : ZMod p, ∑ t ∈ relations c (V p n) with defectMat M c t m ∈ defectErr E c t,
    price (defectMat M c t)

theorem choose_column (M : V p n → Mat p n) (E : V p n → Finset (V p n))
    (A : Finset (V p n)) (hP : 2 ≤ P) (hp : (p : ℝ) ≤ P)
    (hA : (Fintype.card (V p n) : ℝ) ≤ P * A.card)
    (hE : ∀ h, ((E h).card : ℝ) ≤ P) :
    ∃ m ∈ A, spend M E m ≤ P^14 * (Fintype.card (V p n) : ℝ)^11 := by
  let N := (Fintype.card (V p n) : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have h0 : 0 < P := by linarith
  have hn : A.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty.mp hc, card_empty, Nat.cast_zero, mul_zero] at hA
    exact hN.not_ge hA
  have hs (c : ZMod p) (t : Triple (V p n)) :
      (∑ m ∈ A, if defectMat M c t m ∈ defectErr E c t then price (defectMat M c t)
        else 0) ≤ P^12 * N := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact (price_fibre _ _ _ (fun _ h => (mem_filter.mp h).2)).trans
      (mul_le_mul_of_nonneg_right (err_card _ hE _ _) hN.le)
  have ht (c : ZMod p) :
      (∑ m ∈ A, ∑ t ∈ relations c (V p n) with defectMat M c t m ∈ defectErr E c t,
        price (defectMat M c t)) ≤ N^11 * (P^12 * N) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine (sum_le_sum (fun t _ => hs c t)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by unfold N; exact_mod_cast rel_card c (V p n)) (by positivity)
  apply exists_le_of_sum_le hn
  unfold spend
  rw [sum_comm]
  refine (sum_le_sum fun c _ => ht c).trans ?_
  rw [sum_const, sum_const, card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul]
  calc
    _ ≤ P * (N^11 * (P^12 * (P * A.card))) := by gcongr
    _ = _ := by unfold N; ring

end
end GreenDilation
