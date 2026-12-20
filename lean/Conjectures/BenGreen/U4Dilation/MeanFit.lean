import Conjectures.BenGreen.U4Dilation.Rank

/-! Rank stability for independent finite choices at each input.
Replace each distribution by a matrix minimizing its mean rank distance.
Each of the three costs is bounded by the original triple error. -/

namespace GreenDilation
noncomputable section
open Finset
open scoped Classical BigOperators

variable {p n : ℕ} [Fact p.Prime] {ι : Type}

def loss (F : ι → Mat p n) (s : Finset ι) (A : Mat p n) : ℝ :=
  𝔼 i ∈ s, rk (F i - A)

def triLoss (F : ι → Mat p n) (a b c : Finset ι) : ℝ :=
  𝔼 i ∈ a, 𝔼 j ∈ b, 𝔼 k ∈ c, rk (F i + F j - F k)

private lemma left_cost {F : ι → Mat p n} {a b c : Finset ι} {A : Mat p n}
    (hA : ∀ X, loss F a A ≤ loss F a X) (hb : b.Nonempty) (hc : c.Nonempty) :
    loss F a A ≤ triLoss F a b c := by
  unfold triLoss
  rw [expect_comm]
  refine le_expect hb (fun j _ => ?_)
  rw [expect_comm]
  refine le_expect hc (fun k _ => ?_)
  refine (hA (F k - F j)).trans ?_
  exact le_of_eq (expect_congr rfl fun i _ => congrArg rk (by abel))

private lemma mid_cost {F : ι → Mat p n} {a b c : Finset ι} {B : Mat p n}
    (hB : ∀ X, loss F b B ≤ loss F b X) (ha : a.Nonempty) (hc : c.Nonempty) :
    loss F b B ≤ triLoss F a b c := by
  unfold triLoss
  refine le_expect ha (fun i _ => ?_)
  rw [expect_comm]
  refine le_expect hc (fun k _ => ?_)
  refine (hB (F k - F i)).trans ?_
  exact le_of_eq (expect_congr rfl fun j _ => congrArg rk (by abel))

private lemma right_cost {F : ι → Mat p n} {a b c : Finset ι} {C : Mat p n}
    (hC : ∀ X, loss F c C ≤ loss F c X) (ha : a.Nonempty) (hb : b.Nonempty) :
    loss F c C ≤ triLoss F a b c := by
  refine le_expect ha (fun i _ => le_expect hb (fun j _ => ?_))
  refine (hC (F i + F j)).trans ?_
  exact le_of_eq (expect_congr rfl fun k _ => rk_comm _ _)

private lemma rank_triangle (A B C X Y Z : Mat p n) :
    rk (A+B-C) ≤ rk (X+Y-Z) + rk (X-A) + rk (Y-B) + rk (Z-C) := by
  have he : A+B-C = X+Y-Z - (X-A) - (Y-B) + (Z-C) := by abel
  rw [he]
  refine (rk_add _ _).trans (add_le_add ?_ le_rfl)
  refine (rk_sub _ _).trans (add_le_add ?_ le_rfl)
  exact rk_sub _ _

private lemma center_bound {F : ι → Mat p n} {a b c : Finset ι} {A B C : Mat p n}
    (hA : ∀ X, loss F a A ≤ loss F a X) (hB : ∀ X, loss F b B ≤ loss F b X)
    (hC : ∀ X, loss F c C ≤ loss F c X)
    (ha : a.Nonempty) (hb : b.Nonempty) (hc : c.Nonempty) :
    rk (A + B - C) ≤ 4 * triLoss F a b c := by
  have h1 : rk (A+B-C) ≤ 𝔼 i ∈ a, 𝔼 j ∈ b, 𝔼 k ∈ c,
      (rk (F i+F j-F k) + rk (F i-A) + rk (F j-B) + rk (F k-C)) :=
    le_expect ha fun i _ => le_expect hb fun j _ => le_expect hc fun k _ =>
      rank_triangle A B C (F i) (F j) (F k)
  simp only [expect_add_distrib, expect_const ha, expect_const hb, expect_const hc] at h1
  change rk (A+B-C) ≤ triLoss F a b c + loss F a A + loss F b B + loss F c C at h1
  linarith only [h1, left_cost hA hb hc, mid_cost hB ha hc, right_cost hC ha hb]

variable {G : Type} [AddCommGroup G] [Fintype G] [Module (ZMod p) G]

theorem mean_fit (hp : 5 ≤ p) {C : ℝ} (hc : 0 < C) (hs : RankStability C)
    (F : ι → Mat p n) (R : G → Finset ι) (hn : ∀ x, (R x).Nonempty) :
    ∃ L : G →ₗ[ZMod p] Mat p n, (𝔼 x, loss F (R x) (L x)) ≤
      (1 + 4*C) * (𝔼 x, 𝔼 y, triLoss F (R x) (R y) (R (x+y))) := by
  let : Fintype (Mat p n) := Fintype.ofEquiv _ Matrix.toLin'.toEquiv
  have ha (x : G) : ∃ A, ∀ B, loss F (R x) A ≤ loss F (R x) B := by
    obtain ⟨A, _, h⟩ := exists_min_image univ (loss F (R x)) univ_nonempty
    exact ⟨A, fun B => h B (mem_univ _)⟩
  choose A hA using ha
  let T (x y : G) := triLoss F (R x) (R y) (R (x+y))
  let t := 𝔼 x, 𝔼 y, T x y
  have h1 : (𝔼 x, loss F (R x) (A x)) ≤ t := by
    exact expect_le_expect fun x _ => le_expect univ_nonempty fun y _ =>
      left_cost (hA x) (hn y) (hn (x+y))
  have h2 : (𝔼 x, 𝔼 y, rk (A x + A y - A (x+y))) ≤ 4 * t := by
    unfold t
    simp only [mul_expect]
    exact expect_le_expect fun x _ => expect_le_expect fun y _ =>
      center_bound (hA x) (hA y) (hA (x+y)) (hn x) (hn y) (hn (x+y))
  obtain ⟨L, hL⟩ := hs p hp n G A
  refine ⟨L, ?_⟩
  have h3 : (𝔼 x, rk (A x - L x)) ≤ C * (4 * t) :=
    hL.trans (mul_le_mul_of_nonneg_left h2 hc.le)
  calc
    _ ≤ 𝔼 x, (loss F (R x) (A x) + rk (A x - L x)) := by
      refine expect_le_expect fun x _ => ?_
      unfold loss
      rw [← expect_const (hn x) (rk (A x - L x)), ← expect_add_distrib]
      exact expect_le_expect fun i _ =>
        (congrArg rk (show F i - L x = F i - A x + (A x - L x) by abel)).trans_le (rk_add _ _)
    _ ≤ t + C * (4 * t) := by rw [expect_add_distrib]; exact add_le_add h1 h3
    _ = (1 + 4*C) * t := by ring

end
end GreenDilation
