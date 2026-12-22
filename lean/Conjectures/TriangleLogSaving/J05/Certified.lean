import Conjectures.TriangleLogSaving.J05.Checks

namespace JFive
open Filter

lemma row_b {t : Three} {j} (hj : j < 915) (ct : Context t j)
    (ht : t.test = true) (top : t.top = true ∨ j < 179) :
    Good (changeVol t 0 (base j) (topMark j) drift) := by
  have g := wide_guard hj ct top (sample_top ht).2 0 (Or.inl rfl)
  simpa only [zero_mul,zero_smul,add_zero,changeVol] using g

lemma row_e {t : Three} {j} (hj : j < 915) (ct : Context t j)
    (ht : t.test = true) (top : t.top = true ∨ j < 179) (hg : growing t) :
    deltaMove t (base j) (topMark j) drift ≠ 0 := by
  have c := (sample_motion ht hg.1).1.resolve_left (by simp [hg.2])
  have z := basic_guard hj ct top c
  rw [val_sub] at z
  exact z.ne

lemma row_g {t : Three} {j} (ht : t.test = true) (top : t.top = true ∨ j < 179)
    (h : scale j ≠ 0) : scale j * line (t.der 0 drift) ≠ 0 := by
  have a := sample_direction ht
  have e : t.top = true := top.resolve_right fun hl => h (ite_eq_left (by omega : j < 895))
  rw [ite_eq_left e] at a
  exact mul_ne_zero h a

lemma row_e_all {t : Three} {j} (hj : j < 915) (ct : Context t j)
    (ht : t.test = true) (top : t.top = true ∨ j < 179) (u : ℕ) :
    changeVol t 0 (base j) (topMark j) drift +
      deltaMove t (base j) (topMark j) drift * 16^u ≠ 0 := by
  obtain ⟨v,hv,ev⟩ := representatives u
  have norm : Good (changeVol t v (base j) (topMark j) drift) := by
    rcases hv with rfl|⟨i,hi,rfl⟩
    · exact row_b hj ct ht top
    cases h : t.moves with
    | false =>
      unfold changeVol
      rw [(steady _ h _).2.1]
      exact row_b hj ct ht top
    | true => exact basic_guard hj ct top ((sample_motion ht h).2 _ hi)
  have h := move_move t v (base j) (topMark j) drift 0
  rw [zero_smul,add_zero,zero_mul,add_zero,mul_comm v] at h
  rw [h] at norm
  exact (norm.transfer ((Int.ModEq.refl _).add (ev.mul_left _))).ne

lemma row_g_all {t : Three} {j} (hj : j < 915) (ct : Context t j)
    (ht : t.test = true) (top : t.top = true ∨ j < 179) (v : ℕ) :
    changeVol t 0 (base j) (topMark j) drift +
      scale j * line (t.der 0 drift) * 16^v ≠ 0 := by
  obtain ⟨w,hw,ew⟩ := representatives v
  have z := wide_guard hj ct top (sample_top ht).2 w hw
  change Good (changeVol t 0 (base j + (w * scale j) • direction) (topMark j) drift) at z
  rw [move_move,zero_mul,add_zero,mul_assoc w,mul_comm w] at z
  exact (z.transfer ((Int.ModEq.refl _).add (ew.mul_left _))).ne

lemma flat_all {t : Three} {j} (hj : j < 915) (ct : Context t j)
    (ht : t.test = true) (nf : t.top = false) (lo : 179 ≤ j) (u v : ℕ) :
    plainVol t (16^u) (base j+(16^v * scale j) • direction) ≠ 0 := by
  obtain ⟨a,ha,ea⟩ := representatives u
  obtain ⟨b,hb,eb⟩ := representatives v
  have z := leaf_guard hj ct lo (sample_leaves ht nf a ha) b hb
  rw [topMark,ite_eq_right lo.not_gt] at z
  change Good (plainVol t a (base j+(b * scale j) • direction)) at z
  rw [flat_move] at z ⊢
  exact (z.transfer (((Int.ModEq.refl _).add (ea.mul_right _)).add
    ((eb.mul_right _).mul_right _))).ne

def ready (t : Three) (j s l : ℕ) :=
  ∀ u v : ℕ, (u = 0 ∨ growing t) → (v=0 ∨ scale j ≠ 0) →
    evaluation t s l u v (base j) (topMark j) (scale j) ≠ 0

lemma cert_rank {t : Three} {j} (hj : j < 915) (ct : Context t j)
    (ht : t.test = true) (s : ℕ) : ∀ᶠ l : ℕ in atTop, ready t j s l := by
  by_cases h : t.top = true ∨ j < 179
  · exact evaluate_eventually _ _ _ _ _
      (basic_guard hj ct h (sample_top ht).1).ne (row_b hj ct ht h).ne
      (row_e hj ct ht h) (row_g ht h) (row_e_all hj ct ht h) (row_g_all hj ct ht h)
  push Not at h
  have nf : t.top = false := by cases t0 : t.top <;> simp_all only [ne_eq,not_true_eq_false,false_and]
  refine Eventually.of_forall ?_
  intro l u v _ _
  rw [evaluation,topMark,ite_eq_right h.2.not_gt]
  exact free_raw nf (flat_all hj ct ht nf h.2 u v)

end JFive
