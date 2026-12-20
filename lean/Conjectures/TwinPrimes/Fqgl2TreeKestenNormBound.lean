import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

theorem Conjectures.TwinPrimes.Fqgl2TreeKestenNormBound : (by
  classical
  exact ∀ (q : ℕ), 3 ≤ q →
      let V := {w : List (Fin (q + 1)) // ∀ (i : ℕ) (h : i + 1 < w.length), w[i] ≠ w[i + 1]}
      let adj : V → V → Prop := fun u v =>
        (∃ a : Fin (q + 1), v.val = a :: u.val) ∨ (∃ a : Fin (q + 1), u.val = a :: v.val)
      ∀ (f : V →₀ ℝ),
        (∑ u ∈ f.support,
          (∑ v ∈ (f.support.filter (fun v => adj u v)), f v) ^ 2) ≤
        (4 * (q : ℝ)) * ∑ u ∈ f.support, f u ^ 2) := by
  classical
  intro q hq V adj f
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (q : ℝ) := by linarith
  let child : V → V → Prop := fun u v => ∃ a, v.val = a :: u.val
  let N : V → Finset V := fun u => f.support.filter (adj u)
  -- An edge gets weight 1 toward a child and weight q toward the parent.
  let w : V → V → ℝ := fun u v => if child u v then 1 else q
  have hmem (u v : V) (hv : v ∈ N u) : child u v ∨ child v u :=
    (Finset.mem_filter.mp hv).2
  have hlen {u v : V} (h : child u v) : v.val.length = u.val.length + 1 := by
    obtain ⟨a, ha⟩ := h
    simp [ha]
  have nonneg (u v : V) : 0 ≤ w u v := by
    unfold w
    split <;> positivity
  have prod (u v : V) (h : v ∈ N u) : w u v * w v u = q := by
    rcases hmem u v h with huv | hvu
    · have hn : ¬child v u := by
        intro h'
        have := hlen huv
        have := hlen h'
        omega
      simp [w, huv, hn]
    · have hn : ¬child u v := by
        intro h'
        have := hlen hvu
        have := hlen h'
        omega
      simp [w, hvu, hn]
  -- All children have different initial letters. A non-root word excludes its own.
  have row (u : V) : (∑ v ∈ N u, w u v) ≤ 2 * (q : ℝ) := by
    let C := (N u).filter (child u)
    let P := (N u).filter (fun v => ¬child u v)
    let letter : V → Fin (q+1) := fun v => v.val.headD 0
    have inj : Set.InjOn letter (C : Set V) := by
      intro v hv z hz heq
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hz).2
      have hab : a = b := by simpa [letter, ha, hb] using heq
      exact Subtype.ext (by rw [ha, hb, hab])
    have parent (v : V) (hv : v ∈ P) : child v u := by
      obtain ⟨h, h'⟩ := Finset.mem_filter.mp hv
      exact (hmem u v h).resolve_left h'
    have hp : P.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro v hv z hz
      obtain ⟨a, ha⟩ := parent v hv
      obtain ⟨b, hb⟩ := parent z hz
      exact Subtype.ext (List.cons.inj (ha.symm.trans hb)).2
    have eq : (∑ v ∈ N u, w u v) = (C.card : ℝ) + (P.card : ℝ) * q := by
      unfold w
      rw [Finset.sum_ite]
      simp [C, P]
    rw [eq]
    by_cases h : P.Nonempty
    · obtain ⟨v, hv⟩ := h
      obtain ⟨a, ha⟩ := parent v hv
      have hc : C.card ≤ q := by
        have hm : Set.MapsTo letter (C : Set V)
            ((Finset.univ.erase a : Finset (Fin (q+1))) : Set (Fin (q+1))) := by
          intro z hz
          obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hz).2
          have he : z.val = b :: a :: v.val := by rw [hb, ha]
          have hba : b ≠ a := by
            have hh := z.property
            rw [he] at hh
            exact hh 0 (by simp)
          exact Finset.mem_erase.mpr ⟨by simpa [letter, he] using hba, Finset.mem_univ _⟩
        simpa using Finset.card_le_card_of_injOn letter hm inj
      have hc' : (C.card : ℝ) ≤ q := by exact_mod_cast hc
      have hp' : (P.card : ℝ) ≤ 1 := by exact_mod_cast hp
      linarith [mul_le_mul_of_nonneg_right hp' hpos.le]
    · have hc : C.card ≤ q + 1 := by
        have hm : Set.MapsTo letter (C : Set V)
            ((Finset.univ : Finset (Fin (q+1))) : Set (Fin (q+1))) :=
          fun _ _ => Finset.mem_univ _
        simpa using Finset.card_le_card_of_injOn letter hm inj
      have hc' : (C.card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hc
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, Nat.cast_zero]
      linarith
  -- Directed weights on an edge multiply to q. Weighted Cauchy-Schwarz then
  -- converts the row bound to a sum with the direction of each edge reversed.
  have point (u : V) :
      (∑ v ∈ N u, f v) ^ 2 ≤ 2 * ∑ v ∈ N u, w v u * (f v)^2 := by
    let g : V → ℝ := fun v => w v u * ((f v)^2 / (q : ℝ))
    have hg (v : V) (_ : v ∈ N u) : 0 ≤ g v :=
      mul_nonneg (nonneg v u) (div_nonneg (sq_nonneg _) hpos.le)
    have he (v : V) (hv : v ∈ N u) : (f v)^2 = w u v * g v := by
      unfold g
      rw [← mul_assoc, prod u v hv, mul_div_cancel₀ _ hpos.ne']
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (N u)
      (fun v _ => nonneg u v) hg (fun v hv => (he v hv).le)).trans ?_
    refine (mul_le_mul_of_nonneg_right (row u) (Finset.sum_nonneg hg)).trans_eq ?_
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v hv
    unfold g
    rw [mul_left_comm, mul_div_cancel₀ _ hpos.ne']
  have swap :
      (∑ u ∈ f.support, ∑ v ∈ N u, w v u * (f v)^2) =
      ∑ v ∈ f.support, ∑ u ∈ N v, w v u * (f v)^2 := by
    simp only [N, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    have hsym : adj u v ↔ adj v u := or_comm
    simp only [hsym]
  change (∑ u ∈ f.support, (∑ v ∈ N u, f v)^2) ≤ _
  refine (Finset.sum_le_sum (fun u (_ : u ∈ f.support) => point u)).trans ?_
  rw [← Finset.mul_sum, swap, show (4 : ℝ) * q = 2 * (2 * q) by ring, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (row v) (sq_nonneg _)
