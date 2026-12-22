import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Bsd.ClosureSupbsdPulseEnvelope : (by classical exact ∀ {s : ℝ} {a b δ ε : ℝ}, 0 < a → 0 < s → 0 < δ → 0 < ε → ∀ {g : ℝ → ℝ}, Continuous g → (∀ r ∈ Set.Ioo a b, 0 ≤ g r) → (∀ r ∈ Set.Ioo a b, g r ≤ s * δ) → (∀ x y, g x - g y ≤ s * |x - y|) → ∃ f : ℝ → ℝ, (∃ L : List (ℝ × ℝ), (∀ t ∈ L, 0 < t.1 ∧ t.1 < t.2) ∧ f = L.foldr (fun t (h : ℝ → ℝ) (r : ℝ) => max (s * (min (r - t.1) (t.2 - r))⁺) (h r)) (fun _ => 0)) ∧ f ≤ Set.indicator (Set.Ioo a b) g ∧ ∀ r ∈ Set.Icc (a + δ) (b - δ), g r - f r ≤ ε) := by
  classical
  intro s a b δ ε ha hs hd he g hg hn hb hl
  let I := Set.Icc (a+δ) (b-δ)
  let G := Set.indicator (Set.Ioo a b) g
  let edge (x : I) : ℝ × ℝ := (x.val - g x / s, x.val + g x / s)
  let tent (t : ℝ × ℝ) (y : ℝ) := s * (min (y - t.1) (t.2 - y))⁺
  let join (L : List (ℝ × ℝ)) := L.foldr
      (fun t (h : ℝ → ℝ) y => max (tent t y) (h y)) (fun _ => 0)
  have inside (x : I) : x.val ∈ Set.Ioo a b :=
    ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
  have bounds (x : I) : a ≤ (edge x).1 ∧ (edge x).2 ≤ b := by
    have e := (div_le_iff₀ hs).mpr (show g x ≤ δ*s from by rw [mul_comm]; exact hb _ (inside x))
    dsimp [edge]
    constructor <;> linarith [x.property.1, x.property.2]
  have nn (y : ℝ) : 0 ≤ G y := by
    by_cases h : y ∈ Set.Ioo a b
    · simpa [G, Set.indicator_of_mem h] using hn _ h
    simp [G, Set.indicator_of_notMem h]
  have major (x : I) (y : ℝ) : tent (edge x) y ≤ G y := by
    change s * max (min (y - (edge x).1) ((edge x).2 - y)) 0 ≤ G y
    rw [mul_max_of_nonneg _ _ hs.le, mul_zero]
    refine max_le ?_ (nn y)
    rcases le_or_gt (min (y - (edge x).1) ((edge x).2 - y)) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hs.le h).trans (nn y)
    have h1 := lt_min_iff.mp h
    have yi : y ∈ Set.Ioo a b :=
      ⟨by linarith [h1.1, (bounds x).1], by linarith [h1.2, (bounds x).2]⟩
    rw [show G y = g y from Set.indicator_of_mem yi g]
    have lip := hl x y
    have cancel := mul_div_cancel₀ (g x) hs.ne'
    dsimp [edge]
    rcases le_total y x.val with hxy | hxy
    · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hs.le).trans
      rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at lip
      linarith only [lip, cancel]
    · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le).trans
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at lip
      linarith only [lip, cancel]
  have peak (x : I) : tent (edge x) x = g x := by
    have hx : 0 ≤ g x / s := div_nonneg (hn _ (inside x)) hs.le
    dsimp [tent, edge]
    rw [sub_sub_cancel, add_sub_cancel_left, min_self, posPart_def, sup_eq_left.mpr hx,
      mul_div_cancel₀ _ hs.ne']
  let U (x : I) := {y : ℝ | g y - tent (edge x) y < ε}
  have op (x : I) : IsOpen (U x) := by
    have ct : Continuous (tent (edge x)) := by
      change Continuous (fun y : ℝ => s * max (min (y - (edge x).1) ((edge x).2 - y)) 0)
      exact continuous_const.mul (((continuous_id'.sub continuous_const).min
        (continuous_const.sub continuous_id')).max continuous_const)
    exact isOpen_lt (hg.sub ct) continuous_const
  have cover : I ⊆ ⋃ x : I, U x := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y,hy⟩, ?_⟩
    change g y - tent (edge ⟨y,hy⟩) y < ε
    simpa only [show tent (edge ⟨y,hy⟩) y = g y from peak ⟨y,hy⟩, sub_self] using he
  obtain ⟨T,hT⟩ := (show IsCompact I from isCompact_Icc).elim_finite_subcover U op cover
  have make (F : Finset I) : ∃ L : List (ℝ × ℝ),
      (∀ t ∈ L, 0 < t.1 ∧ t.1 < t.2) ∧ (∀ y, 0 ≤ join L y) ∧ join L ≤ G ∧
      ∀ x ∈ F, tent (edge x) ≤ join L := by
    induction F using Finset.induction_on with
    | empty => exact ⟨[], by simp, fun _ => le_rfl, nn, by simp⟩
    | @insert x F _ ih =>
      obtain ⟨L,hL,hz,hG,hm⟩ := ih
      by_cases hp : (edge x).1 < (edge x).2
      · refine ⟨edge x :: L, ?_, fun y => (hz y).trans (le_max_right _ _),
          fun y => max_le (major x y) (hG y), ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨ha.trans_le (bounds x).1, hp⟩
          exact hL t ht
        intro z hz' y
        rcases Finset.mem_insert.mp hz' with rfl | h
        · exact le_max_left _ _
        exact (hm z h y).trans (le_max_right _ _)
      refine ⟨L,hL,hz,hG,?_⟩
      intro z hz' y
      rcases Finset.mem_insert.mp hz' with rfl | h
      · have h0 : min (y - (edge z).1) ((edge z).2 - y) ≤ 0 := by
          by_contra! e
          obtain ⟨e1,e2⟩ := lt_min_iff.mp e
          exact hp (by linarith)
        dsimp [tent]
        rw [posPart_eq_zero.mpr h0, mul_zero]
        exact hz y
      exact hm z h y
  obtain ⟨L,hL,_,hG,hM⟩ := make T
  refine ⟨join L, ⟨L,hL,rfl⟩, hG, ?_⟩
  intro y hy
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hT hy)
  obtain ⟨ht,he'⟩ := Set.mem_iUnion.mp hx
  exact (sub_le_sub_left (hM x ht y) _).trans (le_of_lt (show g y - tent (edge x) y < ε from he'))

