import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators

open Polynomial Finset
namespace GuardCount

variable {F : Type} [Field F]

noncomputable def make (n : ℕ) (x : Fin n → F) : F[X] :=
  X ^ n + ∑ i : Fin n, C (x i) * X ^ (i : ℕ)

noncomputable def codes (n : ℕ) :
    (Fin n → F) ≃ {p : F[X] // p.Monic ∧ p.natDegree = n} :=
  ((monicEquivDegreeLT n).trans (degreeLTEquiv F n).toEquiv).symm

theorem code_eq (n : ℕ) (x : Fin n → F) : (codes n x).val = make n x := by
  simp only [make, C_mul_X_pow_eq_monomial]
  rfl

theorem code_inj (n : ℕ) : Function.Injective (make n (F := F)) := by
  intro a b h
  apply (codes n).injective
  exact Subtype.ext (by simpa only [code_eq] using h)

theorem repr_monic {p : F[X]} {n : ℕ} (hp : p.Monic) (hd : p.natDegree = n) :
    ∃ x : Fin n → F, make n x = p := by
  obtain ⟨x, hx⟩ := (codes n).surjective ⟨p,hp,hd⟩
  exact ⟨x, (code_eq n x).symm.trans (congrArg Subtype.val hx)⟩

theorem split_monic {n : ℕ} (x : Fin n → F) {p : F[X]} (hp : p.Monic)
    (h : p ∣ make n x) :
    p.natDegree ≤ n ∧ ∃ z : Fin (n-p.natDegree) → F, make n x = p * make _ z := by
  obtain ⟨q, hq⟩ := h
  have hm := (codes n x).property
  rw [code_eq, hq] at hm
  have hq' := hp.of_mul_monic_left hm.1
  have hd := hm.2
  rw [natDegree_mul hp.ne_zero hq'.ne_zero] at hd
  obtain ⟨z, hz⟩ := repr_monic hq' (show q.natDegree = n - p.natDegree by omega)
  exact ⟨by omega, z, by rw [hz,hq]⟩

theorem geo (q : ℕ) (h : 2 ≤ q) (m : ℕ) : ∑ i ∈ range m, q ^ i ≤ q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    exact (Nat.add_le_add_right ih _).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ h)

variable [Fintype F]

theorem bound (n y : ℕ) (hy : y ≤ n) (S : Finset ((Fin n → F) × (Fin n → F)))
    (hs : ∀ x ∈ S, ∃ p : F[X], p.Monic ∧ y < p.natDegree ∧
      p ∣ make n x.1 ∧ p ∣ make n x.2) :
    S.card * Fintype.card F ^ y ≤ Fintype.card F ^ (2*n) := by
  classical
  let q := Fintype.card F
  let f := fun x : (Fin n → F) × (Fin n → F) => (make n x.1, make n x.2)
  have hf : Function.Injective f := fun _ _ e =>
    Prod.ext (code_inj n (congrArg Prod.fst e)) (code_inj n (congrArg Prod.snd e))
  let pool := fun j : ℕ =>
    (univ : Finset ((Fin (n-j) → F) × (Fin j → F) × (Fin j → F))).image
      (fun u => (make (n-j) u.1 * make j u.2.1, make (n-j) u.1 * make j u.2.2))
  have incl : S.image f ⊆ (range (n-y)).biUnion pool := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    obtain ⟨p,hp,hd,ha,hb⟩ := hs x hx
    obtain ⟨hle, z, hz⟩ := split_monic _ hp ha
    obtain ⟨_, v, hv⟩ := split_monic _ hp hb
    obtain ⟨c,hc⟩ := repr_monic hp (show p.natDegree = n-(n-p.natDegree) by omega)
    refine mem_biUnion.mpr ⟨n-p.natDegree,mem_range.mpr (by omega),?_⟩
    exact mem_image.mpr ⟨(c,z,v),mem_univ _,by simp only [f,hc,hz,hv]⟩
  have hpools (j : ℕ) (hj : j ∈ range (n-y)) : (pool j).card ≤ q^n * q^j := by
    have hj' := mem_range.mp hj
    refine card_image_le.trans ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, q]
    rw [← pow_add, ← pow_add, ← pow_add, show n - j + (j + j) = n + j by omega]
  have hs' : S.card ≤ q^n * q^(n-y) := by
    rw [← card_image_of_injective S hf]
    refine (card_le_card incl).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum hpools).trans ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ (geo q (Fintype.one_lt_card : 1 < Fintype.card F) _)
  refine (Nat.mul_le_mul_right _ hs').trans ?_
  change q^n * q^(n-y) * q^y ≤ q^(2*n)
  rw [← pow_add, ← pow_add, show n + (n-y) + y = 2*n by omega]

end GuardCount

theorem Conjectures.TwinPrimes.FqsawinMarkToCellGuardRemoval : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      ∀ (n y : ℕ), 1 ≤ y → 2 * y ≤ n →
      let mkM : (Fin n → F) → Polynomial F := fun f =>
        Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)
      let isRough : Polynomial F → Prop := fun f =>
        Squarefree f ∧ ∀ π : Polynomial F, π.Monic → Irreducible π → π ∣ f → y < π.natDegree
      let sharedBad : ℕ := ((Finset.univ : Finset ((Fin n → F) × (Fin n → F))).filter
        (fun p => isRough (mkM p.1) ∧ isRough (mkM p.2) ∧
          ∃ π : Polynomial F, π.Monic ∧ Irreducible π ∧ y < π.natDegree ∧
            π ∣ mkM p.1 ∧ π ∣ mkM p.2)).card
      (sharedBad : ℝ) ≤ (q ^ (2 * n) : ℝ) * (2 : ℝ) * q ^ (-(y : ℝ))) := by
  classical
  intro F _ _ _ q n y _ hy mkM isRough sharedBad
  let S := (univ : Finset ((Fin n → F) × (Fin n → F))).filter
    (fun p => isRough (mkM p.1) ∧ isRough (mkM p.2) ∧
      ∃ π : F[X], π.Monic ∧ Irreducible π ∧ y < π.natDegree ∧ π ∣ mkM p.1 ∧ π ∣ mkM p.2)
  have hb : sharedBad * Fintype.card F ^ y ≤ Fintype.card F ^ (2*n) := by
    apply GuardCount.bound n y (by omega) S
    intro x hx
    obtain ⟨π, hm, _, hd, h1, h2⟩ := (mem_filter.mp hx).2.2.2
    exact ⟨π, hm, hd, h1, h2⟩
  have hq : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  rw [Real.rpow_neg hq.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hq _)]
  have hreal : (sharedBad:ℝ) * q^y ≤ q^(2*n) := by
    dsimp [q]
    exact_mod_cast hb
  exact hreal.trans (by have := pow_pos hq (2*n); linarith)
