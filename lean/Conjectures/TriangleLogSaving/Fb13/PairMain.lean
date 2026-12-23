import Conjectures.TriangleLogSaving.Fb13.FBRam

noncomputable section
namespace FB
open Finset Filter
open scoped Classical

private theorem pair_packet_mono {h H : ℕ} (hle : h ≤ H) : packet h ⊆ packet H := by
  intro p hp
  obtain ⟨hm, hu⟩ := mem_sigma.mp hp
  obtain ⟨ha, hb⟩ := mem_Icc.mp hm
  exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨ha, hb.trans hle⟩, hu⟩

private theorem pair_packet_card (H : ℕ) : (packet H).card ≤ H^2 := by
  unfold packet
  rw [card_sigma]
  calc
    _ ≤ ∑ _q ∈ Icc 1 H, H := by
      refine sum_le_sum fun q hq => ?_
      exact (card_filter_le _ _).trans ((card_range q).trans_le (mem_Icc.mp hq).2)
    _ = H^2 := by simp [Nat.card_Icc, sq]

private theorem pair_sum {H : ℕ} {s : Finset Frac} (hs : s ⊆ packet H)
    {f : Frac → ℂ} {B : ℝ} (hb : 0 ≤ B) (hf : ∀ p ∈ s, ‖f p‖ ≤ B) :
    ‖∑ p ∈ s, f p‖ ≤ (H:ℝ)^2 * B := by
  calc
    _ ≤ ∑ _p ∈ s, B := (norm_sum_le _ _).trans (sum_le_sum hf)
    _ = (s.card:ℝ) * B := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hb
      exact_mod_cast (card_le_card hs).trans (pair_packet_card H)

private theorem pair_weight {H : ℕ} {p : Frac} (hp : p ∈ packet H) :
    ‖wt p.1‖ ≤ 1 := by
  have hq : 0 < p.1 := (mem_Icc.mp (mem_sigma.mp hp).1).1
  have hφ : (1:ℝ) ≤ p.1.totient := by
    exact_mod_cast (show 1 ≤ p.1.totient from Nat.totient_pos.mpr hq)
  rw [wt, mu, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  apply (div_le_one (zero_lt_one.trans_le hφ)).mpr
  refine le_trans ?_ hφ
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := p.1))

private def pair_term (a b n : ℕ) (p r : Frac) : ℂ :=
  wt p.1 * wt r.1 * PF.phase (-freq r) n *
    ∑ x ∈ Ioc a b, PF.phase (freq r - freq p) x

private theorem pair_phase {x n : ℕ} (h : x ≤ n) (u v : ℝ) :
    PF.phase (-u) x * PF.phase (-v) (n-x) = PF.phase (-v) n * PF.phase (v-u) x := by
  unfold PF.phase
  rw [← Complex.exp_add, ← Complex.exp_add, Nat.cast_sub h]
  congr 1
  push_cast
  ring

private theorem pair_expand (h H a b n : ℕ) (hbn : b ≤ n) :
    (∑ x ∈ Ioc a b, ram h x * ram H (n-x)) =
      ∑ p ∈ packet h, ∑ r ∈ packet H, pair_term a b n p r := by
  unfold ram
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [pair_term, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_mul_mul_comm, pair_phase ((mem_Ioc.mp hx).2.trans hbn), ← mul_assoc]

private theorem pair_diag (a b n : ℕ) (hab : a ≤ b) (p : Frac) :
    pair_term a b n p p = (wt p.1)^2 * PF.phase (-freq p) n * (((b:ℝ)-a:ℝ):ℂ) := by
  have hz (x : ℕ) : PF.phase 0 x = 1 := by simp [PF.phase]
  simp [pair_term, sq, hz, Nat.card_Ioc, Nat.cast_sub hab]

private theorem pair_offdiag (hs : GapBound) (hg : Geometric)
    {H : ℕ} {p r : Frac} (hp : p ∈ packet H) (hr : r ∈ packet H) (hne : r ≠ p)
    (a b n : ℕ) : ‖pair_term a b n p r‖ ≤ (H:ℝ)^2 := by
  obtain ⟨hu, hv⟩ := mem_Icc.mp (mem_sigma.mp hp).1
  have hH : 0 < H := hu.trans hv
  have hg' := hg _ ((H:ℝ)^2) (by positivity) (hs H r hr p hp hne) a b
  have hphase : ‖PF.phase (-freq r) n‖ = 1 := by simp [PF.phase, Complex.norm_exp]
  rw [pair_term, norm_mul, norm_mul, hphase, mul_one, norm_mul]
  have hw : ‖wt p.1‖ * ‖wt r.1‖ ≤ 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) (pair_weight hp)).trans (pair_weight hr)
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hg'

private theorem pair_estimate (hs : GapBound) (hg : Geometric) (h H a b n : ℕ)
    (hh : h ≤ H) (hab : a ≤ b) (hbn : b ≤ n) :
    ‖(∑ x ∈ Ioc a b, ram h x * ram H (n-x)) -
       diag h n * (((b:ℝ)-a:ℝ):ℂ)‖ ≤ (H:ℝ)^6 := by
  rw [pair_expand h H a b n hbn, diag, sum_mul, ← sum_sub_distrib,
    show (H:ℝ)^6 = (H:ℝ)^2 * ((H:ℝ)^2 * (H:ℝ)^2) by ring]
  apply pair_sum (pair_packet_mono hh) (by positivity)
  intro p hp
  have hp' := pair_packet_mono hh hp
  rw [← pair_diag a b n hab p, ← sum_erase_eq_sub hp']
  apply pair_sum (erase_subset _ _) (sq_nonneg _)
  intro r hr
  exact pair_offdiag hs hg hp' (mem_erase.mp hr).2 (mem_erase.mp hr).1 a b n

theorem pair_main (hs : GapBound) (hg : Geometric)
    (hsm : ∀ k D : ℕ, ∀ᶠ X : ℕ in atTop, (cap (2*X):ℝ)^k ≤ PF.save X D)
    (hmo : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → cap m ≤ cap n) : PairMain := by
  filter_upwards [eventually_ge_atTop 1, hsm 6 25] with X hX hsave
  intro a b n hab hb _
  have hbn : b ≤ n := by unfold hi at hb; omega
  exact (pair_estimate hs hg (cap X) (cap (2*X)) a b n
    (hmo hX (by omega)) hab.2.1 hbn).trans hsave

end FB
end
