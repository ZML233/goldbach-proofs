import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz50sPerturb : (by
  classical
  exact
    ∀ (n : ℕ) (x y F : ℕ → ℝ) (T : Finset (ℕ × ℕ)) (t : ℝ),
      0 < t → F 0 = 0 →
      (∀ a b : ℕ, a < b → b ≤ n → (x b - x a)^2 ≤ F b - F a) →
      (∀ p ∈ T, p.1 < p.2 ∧ p.2 ≤ n) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1) →
      (∑ p ∈ T, (y p.2 - y p.1)^2) ≤ (1+t) * F n +
        4 * (1+t⁻¹) * ∑ i ∈ Finset.range (n+1), (y i - x i)^2) := by
  classical
  intro n x y F T t ht h0 hf hp hd
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : F i ≤ F j := by
    rcases hij.eq_or_lt with e|e
    · exact e ▸ le_rfl
    · exact sub_nonneg.mp ((sq_nonneg _).trans (hf i j e hj))
  have total (S : Finset (ℕ × ℕ)) (hS : S ⊆ T) (m : ℕ) (hm : m ≤ n)
      (hu : ∀ p ∈ S, p.2 ≤ m) :
      (∑ p ∈ S, (x p.2 - x p.1)^2) ≤ F m := by
    induction S using Finset.strongInductionOn generalizing m with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with e|ne
      · rw [e, Finset.sum_empty, ← h0]
        exact mono 0 m (Nat.zero_le _) hm
      obtain ⟨p, h, hmax⟩ := Finset.exists_max_image S Prod.snd ne
      obtain ⟨a,b⟩ := hp p (hS h)
      have l := ih (S.erase p) (Finset.erase_ssubset h)
        ((Finset.erase_subset _ _).trans hS) p.1 (by omega) (by
          intro q hq
          obtain ⟨neq,hq⟩ := Finset.mem_erase.mp hq
          have := (hp q (hS hq)).1
          have := hmax q hq
          rcases hd q (hS hq) p (hS h) neq with e|e
          · exact e
          · omega)
      rw [← Finset.add_sum_erase _ _ h]
      linarith only [l,hf _ _ a b,mono _ _ (hu p h) hm]
  let z := fun i => (y i - x i)^2
  have sumz (g : ℕ × ℕ → ℕ) (hg : ∀ p ∈ T, p.1 ≤ g p ∧ g p ≤ p.2)
      (hin : Set.InjOn g ↑T) :
      (∑ p ∈ T, z (g p)) ≤ ∑ i ∈ Finset.range (n+1), z i := by
    rw [← Finset.sum_image hin]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hg p h).2.trans (hp p h).2))
    · exact fun _ _ _ => sq_nonneg _
  have za := sumz Prod.fst (fun p h => ⟨le_rfl,(hp p h).1.le⟩) (by
    intro p h q h' e
    by_contra ne
    have := (hp p h).1
    have := (hp q h').1
    have := hd p h q h' ne
    omega)
  have zb := sumz Prod.snd (fun p h => ⟨(hp p h).1.le,le_rfl⟩) (by
    intro p h q h' e
    by_contra ne
    have := (hp p h).1
    have := (hp q h').1
    have := hd p h q h' ne
    omega)
  have hpoint (p : ℕ × ℕ) :
      (y p.2 - y p.1)^2 ≤ (1+t)*(x p.2-x p.1)^2 + 2*(1+t⁻¹)*(z p.1+z p.2) := by
    let u := x p.2-x p.1
    let v := y p.2-x p.2
    let w := y p.1-x p.1
    have key : (u+v-w)^2 ≤ (1+t)*u^2 + 2*(1+t⁻¹)*(w^2+v^2) := by
      field_simp
      nlinarith only [sq_nonneg (t*u-v+w), mul_nonneg (show 0 ≤ t+1 by linarith) (sq_nonneg (v+w))]
    rw [show y p.2-y p.1 = u+v-w by unfold u v w; ring]
    exact key
  refine le_trans (Finset.sum_le_sum (s := T) (fun p _ => hpoint p)) ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have ht' : 0 ≤ 1+t⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr ht.le)
  have a := total T (by rfl) n le_rfl (fun p h => (hp p h).2)
  unfold z at *
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ 1+t by linarith),
    mul_le_mul_of_nonneg_left za ht', mul_le_mul_of_nonneg_left zb ht']
