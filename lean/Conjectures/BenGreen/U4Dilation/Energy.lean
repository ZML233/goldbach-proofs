import Conjectures.BenGreen.U4Dilation.Rank
import Conjectures.BenGreen.U4Dilation.Parameters
import Conjectures.BenGreen.U4Quadratic

namespace GreenDilation
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate Pointwise
open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.U4Steps1to4Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Bridge
open Conjectures.BenGreen.U4Transfer.Steps1to3Reflect

variable {p n : ℕ} [Fact p.Prime] 
open PFRLogM.Inverse (rep bsg)

lemma quad_count (D : Finset (V p n)) (φ : V p n → V p n) :
    (exactQuadCount D φ : ℝ) ≤ ∑ d, rep (pairs D φ) d ^ 2 := by
  let A := pairs D φ
  let F (x : V p n) := (x,φ x)
  let Q := univ.filter fun t : V p n × V p n × V p n =>
    let x := t.1; let a := t.2.1; let b := t.2.2
    x ∈ D ∧ x+a ∈ D ∧ x+b ∈ D ∧ x+a+b ∈ D ∧ φ x + φ (x+a+b) = φ (x+a) + φ (x+b)
  let gap (t : V p n × V p n × V p n) := F (t.1+t.2.1) - F t.1
  have hq : exactQuadCount D φ = ∑ d, (Q.filter fun t => gap t = d).card := by
    rw [exactQuadCount_eq]
    exact card_eq_sum_card_fiberwise fun t _ => mem_univ (gap t)
  rw [hq, Nat.cast_sum]
  refine sum_le_sum fun d _ => ?_
  let T := A.filter fun x => x-d ∈ A
  let W := Q.filter fun t => gap t = d
  let u (t : V p n × V p n × V p n) := (F (t.1+t.2.1), F (t.1+t.2.1+t.2.2))
  have hm : ∀ t ∈ W, u t ∈ T ×ˢ T := by
    rintro ⟨x,a,b⟩ ht
    obtain ⟨ht',he⟩ := mem_filter.mp ht
    obtain ⟨hx,ha,hb,hab,hφ⟩ := (show x ∈ D ∧ x+a ∈ D ∧ x+b ∈ D ∧ x+a+b ∈ D ∧
        φ x + φ (x+a+b) = φ (x+a) + φ (x+b) from (mem_filter.mp ht').2)
    change F (x+a) - F x = d at he
    have he' : F (x+a+b) - F (x+b) = d := by
      rw [← he]
      apply Prod.ext
      · change x+a+b-(x+b) = x+a-x
        abel
      · change φ (x+a+b) - φ (x+b) = φ (x+a) - φ x
        rw [sub_eq_sub_iff_add_eq_add, add_comm, hφ]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_pairs ha, by
      rw [← he, sub_sub_cancel]; exact mem_pairs hx⟩, mem_filter.mpr ⟨mem_pairs hab, by
      rw [← he', sub_sub_cancel]; exact mem_pairs hb⟩⟩
  have hi : Set.InjOn u W := by
    rintro ⟨x,a,b⟩ h ⟨y,c,e⟩ h' he
    have h1 : x+a = y+c := congrArg (fun z => z.1.1) he
    have h2 : x+a+b = y+c+e := congrArg (fun z => z.2.1) he
    have h3 : x+a-x = y+c-y := congrArg Prod.fst
      ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
    rw [h1] at h2 h3
    have hxy := sub_right_injective h3
    have hbe := add_left_cancel h2
    subst y
    subst e
    have hac := add_left_cancel h1
    subst c
    rfl
  have h := card_le_card_of_injOn u hm hi
  rw [card_product, ← sq] at h
  change (W.card : ℝ) ≤ (T.card : ℝ)^2
  exact_mod_cast h

lemma graph_energy (hp : 5 ≤ p) {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1)
    {q : ℝ} (hq : 2 ≤ q) (D : Finset (V p n)) (φ : V p n → V p n)
    (hd : (Fintype.card (V p n) : ℝ) ≤ q * D.card)
    (hφ : ∀ x ∈ D, q⁻¹ ≤ ‖wigner g x (φ x)‖) :
    2 * (q^9)⁻¹ * ((pairs D φ).card : ℝ)^3 ≤ ∑ d, rep (pairs D φ) d ^ 2 := by
  have h0 : 0 < q := by linarith
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hN := pow_pos hp0 n
  have hD : (D.card : ℝ) ≤ (p:ℝ)^n := by
    rw [← cardVR]
    exact_mod_cast card_le_univ D
  rw [cardVR] at hd
  have h1 : q⁻¹ ≤ (D.card : ℝ) / (p:ℝ)^n := by
    rw [le_div_iff₀ hN, inv_mul_le_iff₀ h0]
    exact hd
  have h2 := (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h1 (inv_pos.mpr h0).le) 4).trans
    (reflection_quad_density_of_graph hp hg D φ (inv_pos.mpr h0).le hφ)
  rw [exactQuadDensity, le_div_iff₀ (by positivity)] at h2
  rw [card_pairs]
  refine le_trans ?_ (h2.trans (quad_count D φ))
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hD 3) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (q^9)⁻¹)).trans_eq (by
    field_simp)

end
end GreenDilation
