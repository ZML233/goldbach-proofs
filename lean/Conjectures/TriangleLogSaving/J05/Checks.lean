import Conjectures.TriangleLogSaving.J05.Uniform

namespace JFive

def tested (u : ℤ) : Prop := u = 0 ∨ ∃ i : ℕ, i < 8 ∧ u = 16^i

lemma representatives (i : ℕ) : ∃ u, tested u ∧ u ≡ (16:ℤ)^i [ZMOD modulus] := by
  by_cases h : i < 8
  · exact ⟨_,Or.inr ⟨i,h,rfl⟩,Int.ModEq.refl _⟩
  refine ⟨0,Or.inl rfl,Int.ModEq.symm (Int.modEq_zero_iff_dvd.mpr ?_)⟩
  rw [show modulus = (16:ℤ)^8 by decide]
  exact pow_dvd_pow 16 (by omega)

lemma steady (t : Three) (h : t.moves = false) (u : ℤ) :
    t.normal u = t.normal 0 ∧ (∀ z, t.der u z = t.der 0 z) ∧ t.flat u = t.flat 0 := by
  have off (x : Item) (hx : x.tower = false) : t.atV x u = t.atV x 0 := by
    have lt : x.id < 895 := by simp [Item.tower] at hx;omega
    simp [Three.atV,Three.speed,scale,lt]
  simp only [Three.moves,Bool.or_eq_false_iff] at h
  simp only [Three.flat,Three.der,Three.normal,off _ h.1.1,off _ h.1.2,off _ h.2]
  simp

lemma sample_direction {t : Three} (h : t.test = true) :
    if t.top then line (t.der 0 drift) ≠ 0 else line (t.flat 0) ≠ 0 := by
  unfold Three.test at h
  simp only [Bool.and_eq_true] at h
  have q := h.1.1.2
  cases b : t.top <;> simpa [b] using q

lemma sample_top {t : Three} (h : t.test = true) :
    guardF (t.der 0 direction) (normMask t) t.ignore = true ∧
    guardF (t.der 0 drift) (wideMask t) t.ignore = true := by
  unfold Three.test at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

lemma sample_motion {t : Three} (h : t.test = true) (hm : t.moves = true) :
    (t.fixed = true ∨ guardF (subF (t.der 1 drift) (t.der 0 drift)) (normMask t) t.ignore = true) ∧
      ∀ i : ℕ, i < 8 → guardF (t.der ((16:ℤ)^i) drift) (normMask t) t.ignore = true := by
  unfold Three.test at h
  simp only [Bool.and_eq_true,hm,↓reduceIte,Bool.or_eq_true] at h
  exact ⟨h.1.2.1,fun i hi => checked h.1.2.2 hi⟩

lemma sample_leaves {t : Three} (h : t.test = true) (ht : t.top = false) :
    ∀ u : ℤ, tested u → guardF (t.flat u) flatMask t.ignore = true := by
  unfold Three.test at h
  simp only [Bool.and_eq_true,ht,Bool.false_eq_true,↓reduceIte] at h
  intro u hu
  rcases hu with rfl|⟨i,hi,rfl⟩
  · exact h.2.1
  cases hm : t.moves with
  | false =>
    rw [(steady t hm _).2.2]
    exact h.2.1
  | true =>
    have q := h.2.2
    rw [ite_eq_left hm] at q
    exact checked q hi

lemma basic_guard {f : Form} {t : Three} {j : ℕ} (hj : j < 915) (ct : Context t j)
    (top : t.top = true ∨ j < 179) (guard : guardF f (normMask t) t.ignore = true) :
    Good (valF f (base j) (topMark j)) := by
  have g := readGuard (by omega : j < 1075) (t:=t) (by rwa [kind_self hj]) (normBit hj top) guard
  rwa [slot_early hj,kind_self hj] at g

lemma wide_guard {f : Form} {t : Three} {j : ℕ} (hj : j < 915) (ct : Context t j)
    (top : t.top = true ∨ j < 179) (guard : guardF f (wideMask t) t.ignore = true)
    (x : ℤ) (hx : tested x) :
    Good (valF f (base j + (x * scale j) • direction) (topMark j)) := by
  have start : Good (valF f (base j) (topMark j)) := by
    have h : j < 1075 := by omega
    have g := readGuard h (t:=t) (by rwa [kind_self hj]) (wideBit h top) guard
    rwa [slot_early hj,kind_self hj] at g
  by_cases h : j < 895
  · simpa only [scale,ite_eq_left h,mul_zero,zero_smul,add_zero] using start
  rcases hx with rfl|⟨i,hi,rfl⟩
  · simpa using start
  obtain ⟨a,b,c⟩ := trial_ok hj (by omega) hi
  have tt : t.top = true := top.resolve_right (by omega)
  have g := readGuard a (t:=t) (by rwa [b]) (wideBit a (Or.inl tt)) guard
  rwa [c,b] at g

lemma leaf_guard {f : Form} {t : Three} {j : ℕ} (hj : j < 915) (ct : Context t j)
    (lo : 179 ≤ j) (guard : guardF f flatMask t.ignore = true)
    (x : ℤ) (hx : tested x) :
    Good (valF f (base j + (x * scale j) • direction) (topMark j)) := by
  have start : Good (valF f (base j) (topMark j)) := by
    have h : j < 1075 := by omega
    have g := readGuard h (t:=t) (by rwa [kind_self hj]) (flatBit h lo) guard
    rwa [slot_early hj,kind_self hj] at g
  by_cases h : j < 895
  · simpa only [scale,ite_eq_left h,mul_zero,zero_smul,add_zero] using start
  rcases hx with rfl|⟨i,hi,rfl⟩
  · simpa using start
  obtain ⟨a,b,c⟩ := trial_ok hj (by omega) hi
  have g := readGuard a (t:=t) (by rwa [b]) (flatBit a (by unfold trial; omega)) guard
  rwa [c,b] at g

end JFive
