import Conjectures.Goldbach.FerrLagBalancedClass.Slice
import Conjectures.Goldbach.FerrLagBalancedClass.Ordered

/- Lower bound for the ordered sum with a prescribed residue.
   Adapted from Goldbach Proofs, RedTeamBLinnikFiveShortFirstMoment.EdgePhysical.
   The endpoint congruences are imposed on the two parity slices. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace LagBalanced.Pivot
private lemma exponent_step {α : Type} {I : Finset α} {m L : ℕ}
    (k : ℕ) (u : α → ℕ) (hu : Function.Injective u)
    (hb : ∀ i ∈ I, u i ∈ Icc 1 L) (hc : m ≤ I.card)
    {f : α → ℝ} {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j)
    (hf : ∀ i ∈ I, (m:ℝ)^k * f i ≤ g (u i)) :
    (m:ℝ)^(k+1) * (𝔼 i ∈ I, f i) ≤ ∑ j ∈ Icc 1 L, g j := by
  have hsub : I.image u ⊆ Icc 1 L := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hb i hi
  rw [pow_succ', mul_assoc, mul_expect I f]
  calc
    _ ≤ (m:ℝ) * (𝔼 i ∈ I, g (u i)) :=
      mul_le_mul_of_nonneg_left (expect_le_expect hf) (by positivity)
    _ ≤ (I.card:ℝ) * (𝔼 i ∈ I, g (u i)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (expect_nonneg fun _ _ => hg _)
    _ = ∑ j ∈ I.image u, g j := by rw [card_mul_expect, sum_image hu.injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hg _

private def idx {d m : ℕ} (a : Fin d) (i : Fin m) := a.val + 1 + d*i.val

private lemma idx_mem {d m L : ℕ} (hl : d*m ≤ L) (a : Fin d) (i : Fin m) :
    idx a i ∈ Icc 1 L := by
  have h := Nat.mul_le_mul_left d (show i.val + 1 ≤ m from i.isLt)
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [mem_Icc]
  unfold idx
  omega

private lemma idx_inj {d m : ℕ} (a : Fin d) : Function.Injective (@idx d m a) := by
  intro i j h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt a.isLt) (Nat.add_left_cancel h))

private lemma succ_mem {Q d m L : ℕ} {σ : Bool} (hl : d*m ≤ L)
    (x : ZMod Q) (e : ℕ) (he : e ∈ slice Q (d*m) σ x) : e+1 ∈ Icc 1 L := by
  have h := mem_range.mp (mem_filter.mp he).1
  exact mem_Icc.mpr ⟨Nat.succ_pos _, le_trans h hl⟩

def edgeSum {d m : ℕ} (a b c : Fin d) (i k l : Fin m) (e f : ℕ) : ℕ :=
  2^(idx a i) + 2^(idx b k) + 2^(idx c l) + 2^(e+1) + 2^(f+1)

lemma edgeSum_le {Q d m L : ℕ} {σ ρ : Bool} (hl : d*m ≤ L)
    (a b c : Fin d) (i k l : Fin m) {x y : ZMod Q} {e f : ℕ}
    (he : e ∈ slice Q (d*m) σ x) (hf : f ∈ slice Q (d*m) ρ y) :
    edgeSum a b c i k l e f ≤ 5 * 2^L := by
  have h (j : ℕ) (hj : j ∈ Icc 1 L) : (2:ℕ)^j ≤ 2^L :=
    Nat.pow_le_pow_right (by decide) (mem_Icc.mp hj).2
  have ha := h _ (idx_mem hl a i)
  have hb := h _ (idx_mem hl b k)
  have hc := h _ (idx_mem hl c l)
  have hx := h _ (succ_mem hl x e he)
  have hy := h _ (succ_mem hl y f hf)
  unfold edgeSum
  omega

theorem edge_total {Q d m L : ℕ} (n r : ℕ) (hl : d*m ≤ L)
    (ht : 3 ∣ Q) (hp : 2^d ≡ 1 [MOD Q]) (he : Even n) (hr : r < 3)
    (a b c : Fin d) (x y : ZMod Q) (σ ρ : Bool)
    (hxy : x + y + 2^a.val + 2^b.val + 2^c.val = ((n/2:ℕ) : ZMod Q))
    (hx' : project ht x = target n r + 2^σ.toNat)
    (hy' : project ht y = target n r + 2^ρ.toNat)
    (hx : m ≤ (slice Q (d*m) σ x).card) (hy : m ≤ (slice Q (d*m) ρ y).card) :
    (m:ℝ)^5 * (𝔼 i : Fin m, 𝔼 k : Fin m, 𝔼 l : Fin m,
      𝔼 e ∈ slice Q (d*m) σ x, 𝔼 f ∈ slice Q (d*m) ρ y,
        Five.rep (n - edgeSum a b c i k l e f)) ≤ ordered n L r := by
  have hm : m ≤ (univ : Finset (Fin m)).card := by simp
  have hs : Function.Injective (fun i : ℕ => i+1) := Nat.succ_injective
  unfold ordered
  refine exponent_step 4 _ (idx_inj a) (fun i _ => idx_mem hl a i) hm ?_ ?_
  · exact fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mask_nonneg _ _ _
  intro i _
  refine exponent_step 3 _ (idx_inj b) (fun k _ => idx_mem hl b k) hm ?_ ?_
  · exact fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => mask_nonneg _ _ _
  intro k _
  refine exponent_step 2 _ (idx_inj c) (fun l _ => idx_mem hl c l) hm ?_ ?_
  · exact fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mask_nonneg _ _ _
  intro l _
  refine exponent_step 1 _ hs (succ_mem hl x) hx ?_ ?_
  · exact fun _ => sum_nonneg fun _ _ => mask_nonneg _ _ _
  intro e ee
  refine exponent_step 0 _ hs (succ_mem hl y) hy (fun _ => mask_nonneg _ _ _) ?_
  intro f ef
  rw [pow_zero, one_mul]
  have H := edge_residue ht hp he hr x y a.val b.val c.val i.val k.val l.val e f hxy
    (site_project ht hx' ee) (site_project ht hy' ef)
  unfold mask edgeSum idx
  rw [if_pos H]

end LagBalanced.Pivot
