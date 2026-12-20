import Conjectures.BenGreen.U4Dilation.Greedy
import Conjectures.BenGreen.U4Dilation.Rows

/-
SPDX-License-Identifier: Apache-2.0
The heavy-set covering strategy follows @oscar123technion,
Conjectures.BenGreen.U4Transfer.Steps1to3Bridge (greedy_affine_cover),
commit d79c3e29ccfdbf51c9d6fa1b9f104927baeed0eb.
We use a different threshold, the rank-independent slice from chunk_probes,
and the general finite greedy lemma.
-/

namespace GreenDilation
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate Pointwise
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

variable {p n : ℕ} [Fact p.Prime] {K P : ℝ}

def boost (K : ℝ) := (K^128)^128

lemma le_boost (hk : 2 ≤ K) : K ≤ boost K := by
  have ht : K ≤ K^128 := base_le hk (by decide)
  exact ht.trans (base_le (hk.trans ht) (by decide))

abbrev Model (p n : ℕ) := Mat p n × V p n

def atPoint (j : Model p n) (x : V p n) := j.1 x + j.2

def heavy (K : ℝ) (g : V p n → ℂ) :=
  univ.filter fun z : V p n × V p n => (K^20)⁻¹ ≤ ‖wigner g z.1 z.2‖

lemma mem_heavy {g : V p n → ℂ} {z : V p n × V p n} :
    z ∈ heavy K g ↔ (K^20)⁻¹ ≤ ‖wigner g z.1 z.2‖ := by
  simp only [heavy, mem_filter, mem_univ, true_and]

lemma heavy_projection (hp : 5 ≤ p) (hk : 2 ≤ K) {g : V p n → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ 1) {T : Finset (V p n × V p n)} (ht : T ⊆ heavy K g) :
    (T.card : ℝ) ≤ K^40 * (T.image Prod.fst).card := by
  have h0 : 0 < K := by linarith
  have h1 (x : V p n) : ((T.filter fun z => z.1 = x).card : ℝ) ≤ K^40 := by
    let D := univ.filter fun ξ => (K^20)⁻¹ ≤ ‖wigner g x ξ‖
    have hm : (T.filter fun z => z.1 = x).card ≤ D.card := by
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · rintro ⟨y,z⟩ h
        obtain ⟨h, he⟩ := (show (y,z) ∈ T ∧ y = x from mem_filter.mp h)
        subst y
        have h' := (mem_heavy (z := (x,z)) (K := K) (g := g)).mp (ht h)
        exact mem_filter.mpr ⟨mem_univ _,h'⟩
      intro a ha b hb he
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
    have hh : (∑ _ξ ∈ D, ((K^20)⁻¹)^2) ≤ 1 := by
      refine le_trans ?_ (wigner_parseval_le_one hp hg x)
      exact (sum_le_sum fun ξ hξ => pow_le_pow_left₀ (by positivity)
        (show (K^20)⁻¹ ≤ ‖wigner g x ξ‖ from (mem_filter.mp hξ).2) 2).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    rw [sum_const, nsmul_eq_mul, inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_iff₀
      (by positivity), one_mul] at hh
    exact (Nat.cast_le.mpr hm).trans hh
  have hh := sum_le_sum (s := T.image Prod.fst) fun x _ => h1 x
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := Prod.fst)
    (fun _ hi => mem_image_of_mem _ hi), sum_const, nsmul_eq_mul, mul_comm] at hh
  exact hh

lemma heavy_fit (h : Large p (boost K) P) (hk : 2 ≤ K) {g : V p n → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ 1) (T : Finset (V p n × V p n)) (ht : T ⊆ heavy K g)
    (hs : (Fintype.card (V p n) : ℝ) < K^50 * T.card) :
    ∃ j : Model p n, (Fintype.card (V p n) : ℝ) ≤
      P^14 * (T.filter fun z => z.2 = atPoint j z.1).card := by
  let D := T.image Prod.fst
  have h0 : 0 < K := by linarith
  have hd : (Fintype.card (V p n) : ℝ) ≤ K^128 * D.card := by
    refine hs.le.trans ((mul_le_mul_of_nonneg_left
      (heavy_projection h.primeBound hk hg ht) (by positivity)).trans ?_)
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (base_pow hk (by decide)) (by positivity)
  have hh (x) (hx : x ∈ D) : ∃ ξ, (x,ξ) ∈ T := by
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp hx
    exact ⟨b,ha⟩
  choose! φ hφ using hh
  have hw (x) (hx : x ∈ D) : (K^128)⁻¹ ≤ ‖wigner g x (φ x)‖ :=
    (inv_anti₀ (by positivity : 0 < K^20) (base_pow hk (by decide))).trans
      ((mem_heavy (K := K) (g := g) (z := (x,φ x))).mp (ht (hφ x hx)))
  obtain ⟨S,hS,hc⟩ := peak_chunk h.primeBound hg (hk.trans (base_le hk (by decide))) D φ hd hw
  obtain ⟨U,L,b,A,c,ha,he,hsize,_⟩ := chunk_probes h hc
  refine ⟨(L,b),hsize.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity))⟩
  refine card_le_card_of_injOn (fun x => (x,φ x)) ?_ (fun _ _ _ _ e => congrArg Prod.fst e)
  exact fun x hx => mem_filter.mpr ⟨hφ x (hS (ha hx)),he x hx⟩

lemma column_cover (h : Large p (boost K) P) (hk : 2 ≤ K) {g : V p n → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∃ (J : Finset (Model p n)) (B : Finset (V p n)), (J.card : ℝ) ≤ P^54 ∧
      K^50 * B.card ≤ (Fintype.card (V p n) : ℝ) ∧
      ∀ x ∉ B, ∀ ξ, (K^20)⁻¹ ≤ ‖wigner g x ξ‖ → ∃ j ∈ J, ξ = atPoint j x := by
  let R (z : V p n × V p n) (j : Model p n) := z.2 = atPoint j z.1
  have hp := h.pos
  have h0 : 0 < K := by linarith
  have hn : (0:ℝ) < Fintype.card (V p n) := by positivity
  obtain ⟨J,B,hJ,hB,he⟩ := greedy (W := K^50) R hn (by positivity : 0 < P^14)
    (heavy K g) (by
      intro T ht ht'
      obtain ⟨j,hj⟩ := heavy_fit h hk hg T ht ht'
      refine ⟨j,hj.trans_eq ?_⟩
      congr 3
      ext x
      simp only [mem_filter, R])
  refine ⟨J,B.image Prod.fst,?_,(mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr card_image_le) (by positivity)).trans hB,?_⟩
  · apply le_of_mul_le_mul_right _ hn
    refine hJ.trans ((mul_le_mul_of_nonneg_left
      (heavy_projection h.primeBound hk hg (Subset.refl (heavy K g))) (by positivity)).trans ?_)
    rw [← mul_assoc]
    have hkp := (le_boost hk).trans h.le
    have h1 : P^14 * K^40 ≤ P^54 := by
      rw [show (54:ℕ) = 14+40 by decide, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hkp _) (by positivity)
    exact mul_le_mul h1 (Nat.cast_le.mpr (card_le_univ _)) (by positivity) (by positivity)
  intro x hx ξ hξ
  exact he (x,ξ) ((mem_heavy (z := (x,ξ)) (K := K) (g := g)).mpr hξ) (fun hd => hx (mem_image_of_mem _ hd))

end
end GreenDilation
