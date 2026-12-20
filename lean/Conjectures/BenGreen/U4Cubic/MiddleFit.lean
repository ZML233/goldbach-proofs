import Mathlib
import Conjectures.BenGreen.U4Cubic.MiddleDefs

namespace Conjectures.BenGreen.U4Cubic.MiddleFit

open scoped Classical
open Finset
open Conjectures.BenGreen.U4Cubic.Middle
open Conjectures.BenGreen.U4Transfer.QuadLift

noncomputable section

variable {α β : Type} {s : Finset α} {t : Finset β}

private lemma avg_mono {f g : α → ℝ} (h : ∀ x ∈ s, f x ≤ g x) :
    avg s f ≤ avg s g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private lemma avg_const (hs : s.Nonempty) (c : ℝ) :
    avg s (fun _ => c) = c := by
  have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [avg, sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ h]

private lemma le_avg (hs : s.Nonempty) {c : ℝ} {f : α → ℝ}
    (h : ∀ x ∈ s, c ≤ f x) : c ≤ avg s f :=
  (avg_const hs c).symm.le.trans (avg_mono h)

private lemma avg_add (s : Finset α) (f g : α → ℝ) :
    avg s (fun x => f x + g x) = avg s f + avg s g := by
  simp only [avg, sum_add_distrib, add_div]

private lemma avg_swap (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    avg s (fun x => avg t (f x)) = avg t (fun y => avg s (fun x => f x y)) := by
  simp only [avg, ← sum_div]
  rw [sum_comm, div_right_comm]

private lemma avg_shift [AddCommGroup α] [Fintype α] (z : α) (f : α → ℝ) :
    avg univ (fun x => f (x + z)) = avg univ f := by
  unfold avg
  exact congrArg (fun a : ℝ => a / (univ : Finset α).card)
    (Equiv.sum_comp (Equiv.addRight z) f)

private lemma exists_le_avg (hs : s.Nonempty) (f : α → ℝ) :
    ∃ x ∈ s, f x ≤ avg s f := by
  obtain ⟨x, hx, h⟩ := s.exists_min_image f hs
  exact ⟨x, hx, le_avg hs h⟩

private lemma markov_half (hs : s.Nonempty) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    {b : ℝ} (hb : 0 < b) (h : avg s f ≤ b) :
    ∃ G ⊆ s, (s.card : ℝ) ≤ 2 * G.card ∧ ∀ x ∈ G, f x ≤ 2 * b := by
  refine ⟨s.filter (fun x => f x ≤ 2 * b), filter_subset _ _, ?_,
    fun _ hx => (mem_filter.mp hx).2⟩
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hsum := (div_le_iff₀ hcard).mp h
  have haux : (∑ _x ∈ s, 2 * b) ≤
      ∑ x ∈ s, (f x + if f x ≤ 2 * b then 2 * b else 0) := by
    refine sum_le_sum fun x _ => ?_
    split <;> linarith [hf x]
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at haux
  apply le_of_mul_le_mul_left _ hb
  linarith

variable {p n : ℕ} [Fact p.Prime]

private lemma rk_add (A B : Mat p n) : rk (A + B) ≤ rk A + rk B := by
  unfold rk
  exact_mod_cast (Submodule.finrank_mono (LinearMap.range_add_le A B)).trans
    (finrank_sup_le_add _ _)

private lemma rk_flip (A B : Mat p n) : rk (A - B) = rk (B - A) := by
  unfold rk
  rw [← LinearMap.range_neg (A - B), neg_sub]

private lemma avg_submodule (U : Submodule (ZMod p) (V p n)) (f : V p n → ℝ) :
    avg (univ.filter (· ∈ U)) f = avg univ (fun x : U => f x) := by
  unfold avg
  rw [sum_subtype _ (p := (· ∈ U)) (by simp) f, card_univ,
    Fintype.card_subtype (· ∈ U)]

private lemma rank_linear (hp : 5 ≤ p) {K : ℝ} (hK : rankBound K)
    (U : Submodule (ZMod p) (V p n)) (C : U → Mat p n) :
    ∃ L : Family p n,
      avg univ (fun v : U => rk (C v - L v)) ≤
        K * avg univ (fun v : U => avg univ (fun w : U =>
          rk (C v + C w - C (v + w)))) := by
  obtain ⟨l, hl⟩ := hK p hp n n U (fun v => LinearMap.toMatrix' (C v))
  let l₀ : U →ₗ[ZMod p] Mat p n :=
    Matrix.toLin'.toLinearMap.comp (l.toZModLinearMap p)
  obtain ⟨L, hL⟩ := l₀.exists_extend
  have he (v : U) : L v = Matrix.toLin' (l v) :=
    DFunLike.congr_fun hL v
  refine ⟨L, ?_⟩
  have hr (X : Mat p n) : rk X = ((LinearMap.toMatrix' X).rank : ℝ) := by
    rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', rk]
  have hc : (0 : ℝ) < Fintype.card U := by positivity
  simp only [avg, card_univ, ← sum_div, ← mul_div_assoc]
  rw [div_le_div_iff_of_pos_right hc, le_div_iff₀ hc, mul_comm]
  simp only [hr, he, map_sub, map_add, LinearMap.toMatrix'_toLin']
  exact hl


variable {ι : Type} (A : ι → Mat p n)

private def loss (s : Finset ι) (B : Mat p n) : ℝ :=
  avg s fun i => rk (A i - B)

private def defect (s t u : Finset ι) : ℝ :=
  avg s fun i => avg t fun j => avg u fun k => rk (A i + A j - A k)

private def comparison (s t : Finset ι) (B : Mat p n) : ℝ :=
  avg s fun i => avg t fun j => rk (B + A i - A j)

private lemma minimizer (s : Finset ι) :
    ∃ B : Mat p n, ∀ D, loss A s B ≤ loss A s D := by
  let : Fintype (Mat p n) :=
    Fintype.ofEquiv (Matrix (Fin n) (Fin n) (ZMod p)) Matrix.toLin'.toEquiv
  obtain ⟨B, _, h⟩ := univ.exists_min_image (loss A s) univ_nonempty
  exact ⟨B, fun D => h D (mem_univ _)⟩

private lemma min_le_defect {s t u : Finset ι} {B : Mat p n}
    (h : ∀ D, loss A s B ≤ loss A s D) (ht : t.Nonempty) (hu : u.Nonempty) :
    loss A s B ≤ defect A s t u := by
  unfold defect
  rw [avg_swap s t]
  refine le_avg ht fun j _ => ?_
  rw [avg_swap s u]
  refine le_avg hu fun k _ => ?_
  refine (h (A k - A j)).trans (avg_mono fun i _ => ?_)
  exact le_of_eq (congrArg rk (by abel))

private lemma rk_defect (B C D X Y Z : Mat p n) :
    rk (B + C - D) ≤
      rk (X - B) + rk (Y - C) + rk (Z - D) + rk (X + Y - Z) := by
  rw [rk_flip X B, rk_flip Y C]
  calc
    _ = rk (B - X + (C - Y) + (Z - D) + (X + Y - Z)) := by congr 1; abel
    _ ≤ _ := (rk_add _ _).trans (add_le_add_left
      ((rk_add _ _).trans (add_le_add_left (rk_add _ _) _)) _)

private lemma defect_bound {s t u : Finset ι} (hs : s.Nonempty)
    (ht : t.Nonempty) (hu : u.Nonempty) (B C D : Mat p n) :
    rk (B + C - D) ≤
      loss A s B + loss A t C + loss A u D + defect A s t u := by
  have h := le_avg hs (f := fun i => avg t fun j => avg u fun k =>
      rk (A i - B) + rk (A j - C) + rk (A k - D) + rk (A i + A j - A k))
    (fun i _ => le_avg ht fun j _ => le_avg hu fun k _ =>
      rk_defect B C D (A i) (A j) (A k))
  simp only [avg_add, avg_const hu, avg_const ht, avg_const hs] at h
  exact h

private lemma rk_compare (B C D X Y : Mat p n) :
    rk (B - (D - C)) ≤ rk (X - C) + rk (Y - D) + rk (B + X - Y) := by
  rw [rk_flip X C]
  calc
    _ = rk (C - X + (Y - D) + (B + X - Y)) := by congr 1; abel
    _ ≤ _ := (rk_add _ _).trans (add_le_add_left (rk_add _ _) _)

private lemma comparison_bound {s t : Finset ι} (hs : s.Nonempty)
    (ht : t.Nonempty) (B C D : Mat p n) :
    rk (B - (D - C)) ≤ loss A s C + loss A t D + comparison A s t B := by
  have h := le_avg hs (f := fun i => avg t fun j =>
      rk (A i - C) + rk (A j - D) + rk (B + A i - A j))
    (fun i _ => le_avg ht fun j _ => rk_compare B C D (A i) (A j))
  simp only [avg_add, avg_const ht, avg_const hs] at h
  exact h


private lemma avg_pair [AddCommGroup α] [Fintype α] (e : α → ℝ) (d : α → α → ℝ) :
    avg univ (fun v => avg univ (fun w =>
      e v + e w + e (v + w) + d v w)) =
      3 * avg univ e + avg univ (fun v => avg univ (d v)) := by
  have h (v : α) : avg univ (fun w => e (v + w)) = avg univ e :=
    congrArg (fun a : ℝ => a / (univ : Finset α).card)
      (Equiv.sum_comp (Equiv.addLeft v) e)
  simp only [avg_add, h, avg_const univ_nonempty]
  ring

private lemma loss_triangle (s : Finset ι) (hs : s.Nonempty) (B C : Mat p n) :
    loss A s C ≤ loss A s B + rk (B - C) := by
  unfold loss
  conv_rhs => rhs; rw [← avg_const hs (rk (B - C))]
  rw [← avg_add]
  refine avg_mono fun i _ => ?_
  exact (congrArg rk (show A i - C = A i - B + (B - C) by abel)).le.trans (rk_add _ _)

-- Pass from the sample of representatives to a single linear family.
private lemma fit_linear (hp : 5 ≤ p) {K b : ℝ} (hK : 0 < K) (hr : rankBound K)
    (U : Submodule (ZMod p) (V p n)) (r : U → Finset ι)
    (full : ∀ v, (r v).Nonempty)
    (triple : avg univ (fun v => avg univ (fun w =>
      defect A (r v) (r w) (r (v + w)))) ≤ b) :
    ∃ L : Family p n, avg univ (fun v : U => loss A (r v) (L v)) ≤
      (1 + 4 * K) * b := by
  choose C hC using fun v => minimizer A (r v)
  let e := fun v => loss A (r v) (C v)
  let d := fun v w => defect A (r v) (r w) (r (v + w))
  have h₁ : avg univ e ≤ b := by
    refine le_trans (avg_mono ?_) triple
    intro v _
    exact le_avg univ_nonempty fun w _ =>
      min_le_defect A (hC v) (full w) (full (v + w))
  have h₂ : avg univ (fun v => avg univ (fun w =>
      rk (C v + C w - C (v + w)))) ≤ 4 * b := by
    refine le_trans ?_ ((avg_pair e d).le.trans ?_)
    · exact avg_mono fun v _ => avg_mono fun w _ =>
        defect_bound A (full v) (full w) (full (v + w)) _ _ _
    · change avg univ (fun v => avg univ (d v)) ≤ b at triple
      linarith
  obtain ⟨L, hL⟩ := rank_linear hp hr U C
  refine ⟨L, ?_⟩
  calc
    _ ≤ avg univ (fun v => e v + rk (C v - L v)) :=
      avg_mono fun v _ => loss_triangle A _ (full v) _ _
    _ ≤ b + K * (4 * b) := by
      rw [avg_add]
      exact add_le_add h₁ (hL.trans (mul_le_mul_of_nonneg_left h₂ hK.le))
    _ = _ := by ring


private lemma compare_shift (U : Submodule (ZMod p) (V p n))
    (r : V p n → Finset ι) (full : ∀ v ∈ U, (r v).Nonempty)
    (L : Family p n) (B : Mat p n) (z : V p n) (hz : z ∈ U) :
    rk (B - L z) ≤
      2 * avg univ (fun w : U => loss A (r w) (L w)) +
        avg (univ.filter (· ∈ U)) (fun w => comparison A (r w) (r (w + z)) B) := by
  let u : U := ⟨z, hz⟩
  let e := fun w : U => loss A (r w) (L w)
  let d := fun w : U => comparison A (r w) (r (w.val + z)) B
  rw [avg_submodule]
  calc
    _ ≤ avg univ (fun w : U => e w + e (w + u) + d w) := by
      refine le_avg univ_nonempty fun w _ => ?_
      have h := comparison_bound A (full w w.property)
        (full (w.val + z) (U.add_mem w.property hz)) B (L w) (L (w.val + z))
      rw [map_add, add_sub_cancel_left] at h
      simpa only [e, d, Submodule.coe_add, u, map_add] using h
    _ = _ := by rw [avg_add, avg_add, avg_shift, two_mul]

variable {H : Finset (V p n)} {M : V p n → Mat p n} {a K : ℝ}

private lemma fit_pair (hp : 5 ≤ p) (hK : 0 < K) (hr : rankBound K)
    (D : Sample H M a) (hs : D.S.Nonempty) :
    ∃ L : Family p n, avg D.S (fun h => avg D.S (fun k =>
      rk (M h - M k - L (h - k)))) ≤ (3 + 8 * K) * (1000 * a ^ 2) := by
  have ht := D.triple
  simp only [avg_submodule] at ht
  obtain ⟨L, hL⟩ := fit_linear D.A hp hK hr D.U (fun v => D.reps v)
    (fun v => D.full v v.property) ht
  let m := fun h k => avg (univ.filter (· ∈ D.U)) (fun w =>
    comparison D.A (D.reps w) (D.reps (w + (h - k))) (M h - M k))
  let c := 2 * avg univ (fun w : D.U => loss D.A (D.reps w) (L w))
  refine ⟨L, ?_⟩
  calc
    _ ≤ avg D.S (fun h => avg D.S (fun k => c + m h k)) :=
      avg_mono fun h hh => avg_mono fun k hk =>
        compare_shift D.A D.U D.reps D.full L _ _ (D.diff h hh k hk)
    _ = c + avg D.S (fun h => avg D.S (m h)) := by
      simp only [avg_add, avg_const hs]
    _ ≤ _ := by
      have hm : avg D.S (fun h => avg D.S (m h)) ≤ 1000 * a ^ 2 := D.mixed
      unfold c
      linarith

private lemma good_mass (hp : 5 ≤ p) (ha : 1 ≤ a) (D : Sample H M a)
    {G : Finset (V p n)} (hG : (D.S.card : ℝ) ≤ 2 * G.card) :
    (p : ℝ) ^ (-(4 * a)) * (p : ℝ) ^ n ≤ G.card := by
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpa : (2 : ℝ) ≤ (p : ℝ) ^ a := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p) ha)
    rw [Real.rpow_one]
    linarith
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  calc
    _ ≤ (p : ℝ) ^ a * ((p : ℝ) ^ (-(4 * a)) * (p : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_right hpa (by positivity)
    _ = (p : ℝ) ^ (-(3 * a)) * (p : ℝ) ^ n := by
      rw [← mul_assoc, ← Real.rpow_add hp0, show a + -(4 * a) = -(3 * a) by ring]
    _ ≤ _ := D.mass.trans hG


private def symmetrizer : Mat p n →ₗ[ZMod p] Mat p n where
  toFun := symmetrizeLinear
  map_add' X Y := by
    have h : transposeLinear (X + Y) = transposeLinear X + transposeLinear Y := by
      ext x i
      simp [transposeLinear, dotV_add_left]
    unfold symmetrizeLinear
    rw [h, ← smul_add]
    congr 1
    abel
  map_smul' c X := by
    have h : transposeLinear (c • X) = c • transposeLinear X := by
      ext x i
      simp [transposeLinear, dotV_smul_left]
    unfold symmetrizeLinear
    rw [h, ← smul_add, smul_comm, RingHom.id_apply]

theorem stabilize : Conjectures.BenGreen.U4Cubic.Middle.Stabilize := by
  intro p _ hp n H M a K ha hK hr hsym D
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have ha0 : 0 < a := by linarith
  have hs : D.S.Nonempty := by
    have h : (0 : ℝ) < D.S.card := lt_of_lt_of_le (by positivity) D.mass
    exact card_pos.mp (by exact_mod_cast h)
  obtain ⟨L, hL⟩ := fit_pair hp hK hr D hs
  rw [avg_swap] at hL
  obtain ⟨k, _, hk⟩ := exists_le_avg hs (fun k => avg D.S (fun h =>
    rk (M h - M k - L (h - k))))
  obtain ⟨G, hsub, hcard, hclose⟩ := markov_half hs
    (fun h => rk (M h - M k - L (h - k))) (fun _ => Nat.cast_nonneg _)
    (b := (3 + 8 * K) * (1000 * a ^ 2)) (by positivity) (hk.trans hL)
  let B := M k - L k
  refine ⟨⟨symmetrizer B, symmetrizer.comp L, G, hsub.trans D.sub,
    good_mass hp ha D hcard, ?_, ?_⟩⟩
  · intro h
    rw [LinearMap.comp_apply, ← map_add]
    exact symmetrizeLinear_symm _
  · intro h hh
    rw [LinearMap.comp_apply, ← map_add]
    have he : M h - (B + L h) = M h - M k - L (h - k) := by
      unfold B
      rw [map_sub]
      abel
    calc
      _ ≤ 2 * rk (M h - (B + L h)) := by
        unfold rk
        exact_mod_cast finrank_sub_symmetrize_le hp (M h) (B + L h)
          (hsym h (D.sub (hsub hh)))
      _ ≤ 2 * (2 * ((3 + 8 * K) * (1000 * a ^ 2))) := by
        rw [he]
        exact mul_le_mul_of_nonneg_left (hclose h hh) (by norm_num)
      _ = radius K a := by unfold radius; ring

end

end Conjectures.BenGreen.U4Cubic.MiddleFit
