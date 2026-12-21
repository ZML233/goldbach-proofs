import Conjectures.TwinPrimes.OddpairEulerRemoval
import Conjectures.TwinPrimes.OddpairSupportBudget

open Polynomial Finset OddEulerRemoval
open scoped Classical

set_option maxHeartbeats 1200000 in

theorem Conjectures.TwinPrimes.OddtwinJointSupportBudget : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let q : ℝ := Fintype.card F
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let budget := fun n : ℕ =>
      let box := (Finset.range (2*n+1)).biUnion (fun i => (Finset.univ : Finset (Fin i → F)).image (enc i))
      let A := box.sup (fun T => (box.filter (fun K => K ∣ T^K.natDegree)).card)
      let B := box.sup (fun Z => (box.filter (fun K => K ∣ Z)).card)
      ((1+A : ℕ) : ℝ) * ((1+B : ℕ) : ℝ)
    ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, budget n ≤ C*q^(σ*(n:ℝ))) := by
  classical
  intro F _ _ h2 q enc budget σ hσ
  have hodd : Odd (Fintype.card F) := by
    apply Nat.odd_iff.mpr
    apply FiniteField.odd_card_of_char_ne_two
    intro he
    apply h2
    have h0 := CharP.cast_eq_zero F (ringChar F)
    simpa [he] using h0
  obtain ⟨C, hc, hC⟩ := Conjectures.TwinPrimes.OddpairSupportBudget F hodd (σ/4)
    (by positivity)
  refine ⟨(1+C)*(1+C), by positivity, ?_⟩
  intro n
  let box := (range (2*n+1)).biUnion (fun i => (univ : Finset (Fin i → F)).image (enc i))
  let A := fun T : Polynomial F => (box.filter (fun K => K ∣ T^K.natDegree)).card
  let B := fun Z : Polynomial F => (box.filter (fun K => K ∣ Z)).card
  change (((1 + box.sup A : ℕ) : ℝ) * ((1 + box.sup B : ℕ) : ℝ)) ≤ _
  have nbox : box.Nonempty := by
    refine ⟨enc 0 (fun _ => 0), mem_biUnion.mpr ⟨0, mem_range.mpr (by omega), ?_⟩⟩
    exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
  have mk (T : Polynomial F) (ht : T ∈ box) : T.Monic ∧ T.natDegree ≤ 2*n := by
    obtain ⟨k, hk, ht⟩ := mem_biUnion.mp ht
    obtain ⟨x, _, rfl⟩ := mem_image.mp ht
    exact ⟨(spec x).1, (spec x).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk))⟩
  have hq : 1 ≤ q := by
    unfold q
    exact_mod_cast (show 1 ≤ Fintype.card F from Fintype.card_pos)
  let u := q ^ ((σ/4)*((2*n : ℕ) : ℝ))
  have hu : 1 ≤ u := Real.one_le_rpow hq (by positivity)
  have bound (T : Polynomial F) (ht : T ∈ box) : (A T : ℝ) ≤ C*u := by
    let S := fun i : ℕ => (univ : Finset (Fin i → F)).filter
      (fun x => enc i x ∣ T^(enc i x).natDegree)
    have hsub : box.filter (fun K => K ∣ T^K.natDegree) ⊆
        (range (2*n+1)).biUnion (fun i => (S i).image (enc i)) := by
      intro K hK
      obtain ⟨h1, h2⟩ := mem_filter.mp hK
      obtain ⟨k, hk, hx⟩ := mem_biUnion.mp h1
      obtain ⟨x, _, rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨k, hk, mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h2⟩, rfl⟩⟩
    have hb : A T ≤ ∑ i ∈ range (2*n+1), (S i).card :=
      (card_le_card hsub).trans (card_biUnion_le.trans
        (sum_le_sum fun i _ => card_image_le))
    exact (Nat.cast_le.mpr hb).trans (hC (2*n) T (mk T ht).1 (mk T ht).2)
  have ba (Z : Polynomial F) : B Z ≤ A Z := by
    apply card_le_card
    intro K hk
    obtain ⟨ht, hd⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨ht, ?_⟩
    by_cases e : K.natDegree = 0
    · rw [eq_one_of_monic_natDegree_zero (mk K ht).1 e]
      exact one_dvd _
    exact hd.trans (dvd_pow_self Z e)
  obtain ⟨T, ht, he⟩ := exists_mem_eq_sup box nbox A
  obtain ⟨Z, hz, hf⟩ := exists_mem_eq_sup box nbox B
  rw [he, hf, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have bz : (B Z : ℝ) ≤ C*u := (Nat.cast_le.mpr (ba Z)).trans (bound Z hz)
  calc
    _ ≤ ((1+C)*u)*((1+C)*u) :=
      mul_le_mul (by linarith [bound T ht]) (by linarith) (by positivity)
        (mul_nonneg (by positivity) (by linarith))
    _ = _ := by
      rw [mul_mul_mul_comm, show u*u = q^(σ*(n:ℝ)) by
        unfold u
        rw [← Real.rpow_add (zero_lt_one.trans_le hq)]
        push_cast
        congr 1
        ring]
