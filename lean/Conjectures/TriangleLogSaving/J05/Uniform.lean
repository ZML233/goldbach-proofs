import Conjectures.TriangleLogSaving.J05.Algebra

namespace JFive
open Filter

def growing (a : Three) : Prop := a.moves = true ∧ a.fixed = false

def evaluation (a : Three) (s t u v : ℕ) (p : V) (r w : ℤ) :=
  totalVol a s t (16^u) (signedV s t (p+(16^v*w) • direction) r)

def start (a : Three) (s : ℕ) (p : V) (r : ℤ) :=
  519 * plainVol a 0 p - changeVol a 0 p r (constantVec s)
def partU (a : Three) (s : ℕ) (p : V) (r : ℤ) :=
  519 * deltaFlat a p - deltaMove a p r (constantVec s)
def partV (a : Three) (s : ℕ) (w : ℤ) :=
  w * (519 * line (a.flat 0) - line (a.der 0 (constantVec s)))

lemma evaluate_eq (a : Three) (s t u v : ℕ) (p : V) (r w : ℤ) :
    evaluation a s t u v p r w =
    519^3 * (start a s p r + (-3 * changeVol a 0 p r drift) * t +
      (-remSum s * changeVol a 0 p r direction) * 16^t +
      (partU a s p r + (-3 * deltaMove a p r drift)*t)*16^u +
      (partV a s w + (-3 * (w * line (a.der 0 drift)))*t)*16^v) := by
  rw [evaluation,total_eq,unchanged,flat_move,move_move,move_move]
  unfold start partU partV
  ring

lemma evaluate_eventually (a : Three) (s : ℕ) (p : V) (r w : ℤ)
    (hu : changeVol a 0 p r direction ≠ 0)
    (hb : changeVol a 0 p r drift ≠ 0)
    (he : growing a → deltaMove a p r drift ≠ 0)
    (hg : w ≠ 0 → w * line (a.der 0 drift) ≠ 0)
    (heu : ∀ u : ℕ, changeVol a 0 p r drift + deltaMove a p r drift * 16^u ≠ 0)
    (hgv : ∀ v : ℕ, changeVol a 0 p r drift + w * line (a.der 0 drift) * 16^v ≠ 0) :
    ∀ᶠ t : ℕ in atTop, ∀ u v : ℕ, (u = 0 ∨ growing a) → (v = 0 ∨ w ≠ 0) →
      evaluation a s t u v p r w ≠ 0 := by
  filter_upwards [gap (start a s p r) (-3 * changeVol a 0 p r drift)
    (-remSum s * changeVol a 0 p r direction) (partU a s p r) (-3 * deltaMove a p r drift)
    (partV a s w) (-3 * (w * line (a.der 0 drift)))
    (mul_ne_zero (by decide) hb) (mul_ne_zero (neg_ne_zero.mpr (rem_ne _)) hu)] with t h u v ua va
  rw [evaluate_eq]
  refine mul_ne_zero (by decide) (h u v ⟨?_,?_⟩ ⟨?_,?_⟩)
  · exact ua.elim (fun e => Or.inr (Or.inr e))
      (fun g => Or.inl (mul_ne_zero (by decide) (he g)))
  · rw [mul_assoc (-3), ←mul_add]
    exact mul_ne_zero (by decide) (heu _)
  · exact va.elim (fun e => Or.inr (Or.inr e))
      (fun g => Or.inl (mul_ne_zero (by decide) (hg g)))
  · rw [mul_assoc (-3), ←mul_add]
    exact mul_ne_zero (by decide) (hgv _)

lemma unmarked {a : Three} (h : a.top = false) :
    a.x.w = 0 ∧ a.y.w = 0 ∧ a.z.w = 0 := by
  have one (x : Item) (h : x.top = false) : x.w = 0 := by
    simp only [Item.top,Bool.or_eq_false_iff,decide_eq_false_iff_not] at h
    simp [Item.w,topMark,h.1,h.2]
  simp only [Three.top,Bool.or_eq_false_iff] at h
  exact ⟨one _ h.1.1,one _ h.1.2,one _ h.2⟩

lemma free_raw {a : Three} {s t : ℕ} {u : ℤ} {v : V}
    (h : a.top = false) (ne : plainVol a u v ≠ 0) :
    totalVol a s t u (signedV s t v 0) ≠ 0 := by
  obtain ⟨hx,hy,hz⟩ := unmarked h
  simp only [totalVol, Three.actual, signedV, hx, hy, hz,
    neg_zero, zero_smul, add_zero, vol_smul]
  rw [plain_eq] at ne
  exact mul_ne_zero (by decide) ne

lemma move_direction (a : Three) (u : ℤ) (p : V) :
    changeVol a u direction 0 p = line (a.der 0 p) := by
  have h := move_move a u 0 0 p 1
  have z (k) : changeVol a k 0 0 p = 0 := by simp [changeVol,valF,dot]
  simpa only [deltaMove,z,sub_zero,zero_add,mul_zero,one_mul,one_smul] using h

lemma same_direction (a : Three) (u : ℤ) : changeVol a u direction 0 direction = 0 := by
  have h := unchanged a u 0 0 1
  simpa [changeVol,valF,dot] using h

lemma flat_direction (a : Three) (u : ℤ) : plainVol a u direction = line (a.flat 0) := by
  simpa only [line,plainVol,valF,mul_zero,add_zero] using line_flat a u

lemma direction_eventually (a : Three) (s : ℕ)
    (h : if a.top then line (a.der 0 drift) ≠ 0 else line (a.flat 0) ≠ 0) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℤ, totalVol a s t u (signedV s t direction 0) ≠ 0 := by
  cases ha : a.top with
  | false =>
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    exact Eventually.of_forall fun _ u => free_raw ha (by rwa [flat_direction])
  | true =>
    simp only [ha, ↓reduceIte] at h
    filter_upwards [affine_ne (519 * line (a.flat 0) - line (a.der 0 (constantVec s)))
      (-3 * line (a.der 0 drift)) (mul_ne_zero (by decide) h)] with t ht u
    rw [total_eq,same_direction,move_direction,move_direction,flat_direction]
    intro e
    apply ht
    linarith

end JFive
