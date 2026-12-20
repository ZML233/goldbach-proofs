import Conjectures.BrownianBuriedPoints.Excursions.BrownianBase
import Conjectures.BrownianBuriedPoints.OrderedVisits.KoebeHalfPlane

namespace Conjectures.BrownianBuriedPoints.OrderedVisitsDiscretize

open MeasureTheory Set Topology Filter Metric
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.OrderedVisitsKoebe
open scoped ENNReal NNReal Real

noncomputable section

/-- Starting log-radius level for a single crossing step. -/
def stepStartLevel (dir : Bool) (p q : ℤ) : ℤ :=
  if dir then p else q

/-- Open target set in `V` for an outward (`dir = true`) or inward (`dir = false`) crossing. -/
def stepTarget (g : ℂ → ℂ) (dir : Bool) (p q : ℤ) : Set ℂ :=
  if dir then g '' {z : ℂ | z ∈ UHP ∧ Real.exp ((q : ℝ) - 1 / 2) < ‖z‖}
  else g '' {z : ℂ | z ∈ UHP ∧ ‖z‖ < Real.exp ((p : ℝ) + 1 / 2)}

lemma isOpen_stepTarget {V : Set ℂ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g UHP) (hbij : Set.BijOn g UHP V)
    (dir : Bool) (p q : ℤ) :
    IsOpen (stepTarget g dir p q) := by
  unfold stepTarget
  cases dir with
  | true =>
    simp only [↓reduceIte]
    exact holo_isOpen_image isOpen_UHP
      (isOpen_UHP.inter (isOpen_lt continuous_const continuous_norm))
      (fun _ hz => hz.1) hg hbij.injOn
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact holo_isOpen_image isOpen_UHP
      (isOpen_UHP.inter (isOpen_lt continuous_norm continuous_const))
      (fun _ hz => hz.1) hg hbij.injOn

lemma stepStartLevel_bounds {l : ℝ} {p q : ℤ} {dir : Bool}
    (hp : -l ≤ (p : ℝ)) (hpq : p + 3 ≤ q) (hq : (q : ℝ) ≤ 0) :
    -l ≤ (stepStartLevel dir p q : ℝ) ∧ (stepStartLevel dir p q : ℝ) ≤ 0 := by
  have hp_le_q : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : p ≤ q)
  unfold stepStartLevel
  cases dir with
  | true =>
    simp only [↓reduceIte]
    exact ⟨hp, hp_le_q.trans hq⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨hp.trans hp_le_q, hq⟩

/-- Any excursion cover of `[-l, 0]` by at most `k` excursions (with `4 * k < l`) yields an ordered
sub-chain of `1 ≤ m ≤ k` integer-aligned crossings of total integer length `≥ l - 4 * k`. -/
lemma discretize_cover
    {V : Set ℂ} (hV : IsOpen V)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP) (hbij : Set.BijOn g UHP V)
    {h l : ℝ} (hl : 4 ≤ l) {k : ℕ} (hk : 1 ≤ k) (hlk : 4 * (k : ℝ) < l)
    {z₀ : ℂ} {f : Ω}
    {n : ℕ} (_hn1 : 1 ≤ n) (hnk : n ≤ k)
    {a b : Fin n → ℝ}
    (hab : ∀ i, 0 < a i ∧ a i < b i ∧ b i < h ∧ z₀ + X f (a i) ∉ V ∧ z₀ + X f (b i) ∉ V ∧
      Set.MapsTo (fun t => z₀ + X f t) (Set.Ioo (a i) (b i)) V)
    (hord : ∀ i j, i < j → b i ≤ a j)
    (hcov : ∀ u ∈ Set.Icc (-l) 0, ∃ i, u ∈ closure {v : ℝ | ∃ t ∈ Set.Ioo (a i) (b i),
      ∃ p ∈ UHP, g p = z₀ + X f t ∧ v = Real.log ‖p‖}) :
    ∃ (m : ℕ) (_hm1 : 1 ≤ m) (_hmk : m ≤ k)
      (p q : Fin m → ℤ) (dir : Fin m → Bool) (a' t₁ t₂ b' : Fin m → ℝ),
      (∀ i, -l ≤ (p i : ℝ) ∧ p i + 3 ≤ q i ∧ (q i : ℝ) ≤ 0) ∧
      (l - 4 * (k : ℝ) ≤ ∑ i : Fin m, ((q i - p i : ℤ) : ℝ)) ∧
      (∀ i, 0 < a' i ∧ a' i < t₁ i ∧ t₁ i < t₂ i ∧ t₂ i < b' i ∧ b' i < h) ∧
      (∀ i, z₀ + X f (a' i) ∉ V ∧ z₀ + X f (b' i) ∉ V ∧
        Set.MapsTo (fun t => z₀ + X f t) (Set.Ioo (a' i) (b' i)) V) ∧
      (∀ i j, i < j → b' i ≤ a' j) ∧
      (∀ i, ‖Function.invFunOn g UHP (z₀ + X f (t₁ i))‖ =
          Real.exp ((stepStartLevel (dir i) (p i) (q i) : ℤ) : ℝ) ∧
        z₀ + X f (t₂ i) ∈ stepTarget g (dir i) (p i) (q i)) := by
  classical
  obtain ⟨hbij_inv, hleft, hright, hcont_inv, _, _⟩ :=
    holo_inv_differentiableOn isOpen_UHP hV hg hbij
  set gInv : ℂ → ℂ := Function.invFunOn g UHP
  let J : Fin n → Set ℝ := fun i =>
    {v : ℝ | ∃ t ∈ Set.Ioo (a i) (b i), ∃ p ∈ UHP, g p = z₀ + X f t ∧ v = Real.log ‖p‖}
  let K : Fin n → Set ℝ := fun i => closure (J i) ∩ Set.Icc (-l) 0
  let u : Fin n → ℝ := fun i => sInf (K i)
  let v : Fin n → ℝ := fun i => sSup (K i)
  have hK_closed : ∀ i, IsClosed (K i) := fun i => isClosed_closure.inter isClosed_Icc
  have hK_bddBelow : ∀ i, BddBelow (K i) := fun i => ⟨-l, fun _ hx => hx.2.1⟩
  have hK_bddAbove : ∀ i, BddAbove (K i) := fun i => ⟨0, fun _ hx => hx.2.2⟩
  have hK_sub_Icc : ∀ i, K i ⊆ Set.Icc (u i) (v i) := fun i x hx =>
    ⟨csInf_le (hK_bddBelow i) hx, le_csSup (hK_bddAbove i) hx⟩
  have hu_mem : ∀ i, (K i).Nonempty → u i ∈ K i := fun i hne =>
    (hK_closed i).csInf_mem hne (hK_bddBelow i)
  have hv_mem : ∀ i, (K i).Nonempty → v i ∈ K i := fun i hne =>
    (hK_closed i).csSup_mem hne (hK_bddAbove i)
  -- Lebesgue measure subadditivity gives `l ≤ ∑_{K i nonempty} (v i - u i)`.
  let NonEmp : Finset (Fin n) := Finset.univ.filter (fun i => (K i).Nonempty)
  have hIcc_sub : Set.Icc (-l) 0 ⊆ ⋃ i ∈ NonEmp, Set.Icc (u i) (v i) := by
    intro x hx
    obtain ⟨i, hi⟩ := hcov x hx
    have hxK : x ∈ K i := ⟨hi, hx⟩
    have hi_mem : i ∈ NonEmp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨x, hxK⟩⟩
    exact Set.mem_biUnion hi_mem (hK_sub_Icc i hxK)
  have hvol_le : ENNReal.ofReal l ≤ ENNReal.ofReal (∑ i ∈ NonEmp, (v i - u i)) := by
    have h1 : (volume : Measure ℝ) (Set.Icc (-l) 0) = ENNReal.ofReal l := by
      rw [Real.volume_Icc]; ring_nf
    have h2 : (volume : Measure ℝ) (Set.Icc (-l) 0) ≤
        ∑ i ∈ NonEmp, (volume : Measure ℝ) (Set.Icc (u i) (v i)) :=
      (measure_mono hIcc_sub).trans (measure_biUnion_finset_le NonEmp _)
    have h3 : (∑ i ∈ NonEmp, (volume : Measure ℝ) (Set.Icc (u i) (v i))) =
        ENNReal.ofReal (∑ i ∈ NonEmp, (v i - u i)) := by
      have hnn : ∀ i ∈ NonEmp, 0 ≤ v i - u i := fun i hi => by
        have hne := (Finset.mem_filter.mp hi).2
        have huv : u i ≤ v i := csInf_le (hK_bddBelow i) (hv_mem i hne)
        linarith
      rw [ENNReal.ofReal_sum_of_nonneg hnn]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.volume_Icc]
    rw [h1] at h2
    exact h2.trans_eq h3
  have hl_le_sum : l ≤ ∑ i ∈ NonEmp, (v i - u i) := by
    have hsum_nn : 0 ≤ ∑ i ∈ NonEmp, (v i - u i) :=
      Finset.sum_nonneg fun i hi => by
        have hne := (Finset.mem_filter.mp hi).2
        have huv : u i ≤ v i := csInf_le (hK_bddBelow i) (hv_mem i hne)
        linarith
    exact (ENNReal.ofReal_le_ofReal_iff hsum_nn).mp hvol_le
  -- Integer endpoints `p_cand i = ⌊u i⌋ + 1` and `q_cand i = ⌈v i⌉ - 1`.
  let p_cand : Fin n → ℤ := fun i => ⌊u i⌋ + 1
  let q_cand : Fin n → ℤ := fun i => ⌈v i⌉ - 1
  let Keep : Finset (Fin n) := NonEmp.filter (fun i => p_cand i + 3 ≤ q_cand i)
  have hsum_bound : ∑ i ∈ NonEmp, (v i - u i) ≤
      (∑ i ∈ Keep, ((q_cand i - p_cand i : ℤ) : ℝ)) + 4 * (NonEmp.card : ℝ) := by
    have hterm : ∀ i ∈ NonEmp, v i - u i ≤
        (if p_cand i + 3 ≤ q_cand i then ((q_cand i - p_cand i : ℤ) : ℝ) else 0) + 4 := by
      intro i _
      have hu_ge : (⌊u i⌋ : ℝ) ≤ u i := Int.floor_le (u i)
      have hv_le : v i ≤ (⌈v i⌉ : ℝ) := Int.le_ceil (v i)
      split_ifs with hkp
      · have hqp : ((q_cand i - p_cand i : ℤ) : ℝ) = (⌈v i⌉ : ℝ) - (⌊u i⌋ : ℝ) - 2 := by
          dsimp only [p_cand, q_cand]; push_cast; ring
        linarith
      · have hle : ⌈v i⌉ - 1 ≤ ⌊u i⌋ + 3 := by dsimp only [p_cand, q_cand] at hkp; omega
        have hle_r : (⌈v i⌉ : ℝ) - 1 ≤ (⌊u i⌋ : ℝ) + 3 := by exact_mod_cast hle
        linarith
    calc ∑ i ∈ NonEmp, (v i - u i)
        ≤ ∑ i ∈ NonEmp, ((if p_cand i + 3 ≤ q_cand i then ((q_cand i - p_cand i : ℤ) : ℝ) else 0) + 4) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ NonEmp, if p_cand i + 3 ≤ q_cand i then ((q_cand i - p_cand i : ℤ) : ℝ) else 0) +
          ∑ _i ∈ NonEmp, (4 : ℝ) := Finset.sum_add_distrib
      _ = (∑ i ∈ Keep, ((q_cand i - p_cand i : ℤ) : ℝ)) + 4 * (NonEmp.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hNonEmp_le_k : (NonEmp.card : ℝ) ≤ (k : ℝ) := by
    have h1 : NonEmp.card ≤ n := by
      calc NonEmp.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    exact_mod_cast h1.trans hnk
  have hsum_keep_lb : l - 4 * (k : ℝ) ≤ ∑ i ∈ Keep, ((q_cand i - p_cand i : ℤ) : ℝ) := by
    linarith
  have hKeep_ne : Keep.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_keep_lb
    linarith
  set m : ℕ := Keep.card
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hKeep_ne
  have hmk : m ≤ k := by
    have h1 : m ≤ NonEmp.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : NonEmp.card ≤ n := by
      calc NonEmp.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Fintype.card_fin n
    exact (h1.trans h2).trans hnk
  let ord : Fin m ↪o Fin n := Keep.orderEmbOfFin rfl
  have hord_mem : ∀ j : Fin m, ord j ∈ Keep := fun j => Finset.orderEmbOfFin_mem Keep rfl j
  have hord_img : Finset.univ.image ord = Keep := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact hord_mem j
    · rw [Finset.card_image_of_injective _ ord.injective, Finset.card_fin]
  -- For each `i ∈ Keep`, extract `dir, t₁, t₂` strictly inside `(a i, b i)` via IVT.
  have hstep_ex : ∀ i ∈ Keep,
      ∃ (d_i : Bool) (t₁_i t₂_i : ℝ),
        a i < t₁_i ∧ t₁_i < t₂_i ∧ t₂_i < b i ∧
        ‖gInv (z₀ + X f t₁_i)‖ = Real.exp ((stepStartLevel d_i (p_cand i) (q_cand i) : ℤ) : ℝ) ∧
        z₀ + X f t₂_i ∈ stepTarget g d_i (p_cand i) (q_cand i) := by
    intro i hi
    have hi_ne : (K i).Nonempty := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hpq : p_cand i + 3 ≤ q_cand i := (Finset.mem_filter.mp hi).2
    have hu_cl : u i ∈ closure (J i) := (hu_mem i hi_ne).1
    have hv_cl : v i ∈ closure (J i) := (hv_mem i hi_ne).1
    have hu_lt_p : u i < (p_cand i : ℝ) := by
      dsimp only [p_cand]; push_cast; exact Int.lt_floor_add_one (u i)
    have hq_lt_v : (q_cand i : ℝ) < v i := by
      dsimp only [q_cand]; push_cast; linarith [Int.ceil_lt_add_one (v i)]
    have hp_lt_q : (p_cand i : ℝ) < (q_cand i : ℝ) := by
      exact_mod_cast (by omega : p_cand i < q_cand i)
    let φ : ℝ → ℝ := fun t => Real.log ‖gInv (z₀ + X f t)‖
    have hJ_val : ∀ t ∈ Set.Ioo (a i) (b i), ∀ p ∈ UHP, g p = z₀ + X f t → p = gInv (z₀ + X f t) :=
      fun _ _ p hp hgp => by rw [← hgp]; exact (hleft p hp).symm
    have hφ_cont : ContinuousOn φ (Set.Ioo (a i) (b i)) := by
      have hpath : Continuous (fun t : ℝ => z₀ + X f t) := continuous_const.add (continuous_X f)
      have h1 : ContinuousOn (fun t : ℝ => gInv (z₀ + X f t)) (Set.Ioo (a i) (b i)) :=
        hcont_inv.comp hpath.continuousOn (hab i).2.2.2.2.2
      have h2 : ContinuousOn (fun t : ℝ => ‖gInv (z₀ + X f t)‖) (Set.Ioo (a i) (b i)) :=
        continuous_norm.comp_continuousOn h1
      refine ContinuousOn.log h2 fun t ht => ?_
      have hmemU : gInv (z₀ + X f t) ∈ UHP := hbij_inv.mapsTo ((hab i).2.2.2.2.2 ht)
      intro h0
      have h0' : gInv (z₀ + X f t) = 0 := norm_eq_zero.mp h0
      have him : 0 < (gInv (z₀ + X f t)).im := hmemU
      rw [h0', Complex.zero_im] at him
      exact lt_irrefl 0 him
    -- Pick `s_p ∈ (a i, b i)` with `φ s_p < p_cand i` and `s_q ∈ (a i, b i)` with `q_cand i < φ s_q`.
    obtain ⟨vp, hvp_J, hvp_dist⟩ := Metric.mem_closure_iff.mp hu_cl ((p_cand i : ℝ) - u i) (sub_pos.mpr hu_lt_p)
    have hvp_lt : vp < (p_cand i : ℝ) := by rw [Real.dist_eq, abs_lt] at hvp_dist; linarith
    obtain ⟨s_p, hsp_mem, p_p, hp_pU, hgp_p, rfl⟩ := hvp_J
    have hφ_sp : φ s_p < (p_cand i : ℝ) := by
      dsimp only [φ]; rw [← hJ_val s_p hsp_mem p_p hp_pU hgp_p]; exact hvp_lt
    obtain ⟨vq, hvq_J, hvq_dist⟩ := Metric.mem_closure_iff.mp hv_cl (v i - (q_cand i : ℝ)) (sub_pos.mpr hq_lt_v)
    have hvq_gt : (q_cand i : ℝ) < vq := by rw [Real.dist_eq, abs_lt] at hvq_dist; linarith
    obtain ⟨s_q, hsq_mem, p_q, hp_qU, hgp_q, rfl⟩ := hvq_J
    have hφ_sq : (q_cand i : ℝ) < φ s_q := by
      dsimp only [φ]; rw [← hJ_val s_q hsq_mem p_q hp_qU hgp_q]; exact hvq_gt
    have hnorm_pos : ∀ t ∈ Set.Ioo (a i) (b i), 0 < ‖gInv (z₀ + X f t)‖ := fun t ht => by
      have hmemU : gInv (z₀ + X f t) ∈ UHP := hbij_inv.mapsTo ((hab i).2.2.2.2.2 ht)
      exact norm_pos_iff.mpr fun h0 => by
        have him : 0 < (gInv (z₀ + X f t)).im := hmemU
        rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him
    have hsp_ne_sq : s_p ≠ s_q := fun heq => by rw [heq] at hφ_sp; linarith
    rcases lt_or_gt_of_ne hsp_ne_sq with hlt | hgt
    · -- Outward crossing (`dir = true`): `s_p < t₁ < s_q`, `φ t₁ = p_cand i`, `t₂ = s_q`.
      have hsub : Set.Icc s_p s_q ⊆ Set.Ioo (a i) (b i) :=
        fun t ht => ⟨hsp_mem.1.trans_le ht.1, ht.2.trans_lt hsq_mem.2⟩
      have hmem_ivt : (p_cand i : ℝ) ∈ Set.Icc (φ s_p) (φ s_q) := ⟨hφ_sp.le, by linarith⟩
      obtain ⟨t₁, ht₁_Icc, ht₁_eq⟩ := intermediate_value_Icc hlt.le (hφ_cont.mono hsub) hmem_ivt
      have ht₁_lt_sq : t₁ < s_q := lt_of_le_of_ne ht₁_Icc.2 fun heq => by rw [heq] at ht₁_eq; linarith
      have ht₁_Ioo : t₁ ∈ Set.Ioo (a i) (b i) := hsub ht₁_Icc
      refine ⟨true, t₁, s_q, ht₁_Ioo.1, ht₁_lt_sq, hsq_mem.2, ?_, ?_⟩
      · simp only [stepStartLevel, ↓reduceIte]
        rw [← ht₁_eq, Real.exp_log (hnorm_pos t₁ ht₁_Ioo)]
      · simp only [stepTarget, ↓reduceIte]
        refine ⟨gInv (z₀ + X f s_q), ⟨hbij_inv.mapsTo ((hab i).2.2.2.2.2 hsq_mem), ?_⟩,
          hright _ ((hab i).2.2.2.2.2 hsq_mem)⟩
        rw [← Real.lt_log_iff_exp_lt (hnorm_pos s_q hsq_mem)]
        have : (q_cand i : ℝ) - 1 / 2 < (q_cand i : ℝ) := by linarith
        linarith
    · -- Inward crossing (`dir = false`): `s_q < t₁ < s_p`, `φ t₁ = q_cand i`, `t₂ = s_p`.
      have hsub : Set.Icc s_q s_p ⊆ Set.Ioo (a i) (b i) :=
        fun t ht => ⟨hsq_mem.1.trans_le ht.1, ht.2.trans_lt hsp_mem.2⟩
      have hmem_ivt : (q_cand i : ℝ) ∈ Set.Icc (φ s_p) (φ s_q) := ⟨by linarith, hφ_sq.le⟩
      obtain ⟨t₁, ht₁_Icc, ht₁_eq⟩ := intermediate_value_Icc' hgt.le (hφ_cont.mono hsub) hmem_ivt
      have ht₁_lt_sp : t₁ < s_p := lt_of_le_of_ne ht₁_Icc.2 fun heq => by rw [heq] at ht₁_eq; linarith
      have ht₁_Ioo : t₁ ∈ Set.Ioo (a i) (b i) := hsub ht₁_Icc
      refine ⟨false, t₁, s_p, ht₁_Ioo.1, ht₁_lt_sp, hsp_mem.2, ?_, ?_⟩
      · simp only [stepStartLevel, Bool.false_eq_true, ↓reduceIte]
        rw [← ht₁_eq, Real.exp_log (hnorm_pos t₁ ht₁_Ioo)]
      · simp only [stepTarget, Bool.false_eq_true, ↓reduceIte]
        refine ⟨gInv (z₀ + X f s_p), ⟨hbij_inv.mapsTo ((hab i).2.2.2.2.2 hsp_mem), ?_⟩,
          hright _ ((hab i).2.2.2.2.2 hsp_mem)⟩
        rw [← Real.log_lt_iff_lt_exp (hnorm_pos s_p hsp_mem)]
        have : (p_cand i : ℝ) < (p_cand i : ℝ) + 1 / 2 := by linarith
        linarith
  have hstep_j : ∀ j : Fin m,
      ∃ (d_j : Bool) (t₁_j t₂_j : ℝ),
        a (ord j) < t₁_j ∧ t₁_j < t₂_j ∧ t₂_j < b (ord j) ∧
        ‖gInv (z₀ + X f t₁_j)‖ = Real.exp ((stepStartLevel d_j (p_cand (ord j)) (q_cand (ord j)) : ℤ) : ℝ) ∧
        z₀ + X f t₂_j ∈ stepTarget g d_j (p_cand (ord j)) (q_cand (ord j)) :=
    fun j => hstep_ex (ord j) (hord_mem j)
  choose dir t₁ t₂ ht_spec using hstep_j
  refine ⟨m, hm1, hmk, fun j => p_cand (ord j), fun j => q_cand (ord j), dir,
    fun j => a (ord j), t₁, t₂, fun j => b (ord j), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hj_keep := hord_mem j
    have hj_ne := (Finset.mem_filter.mp (Finset.mem_filter.mp hj_keep).1).2
    have hu_lo : -l ≤ u (ord j) := (hu_mem (ord j) hj_ne).2.1
    have hv_hi : v (ord j) ≤ 0 := (hv_mem (ord j) hj_ne).2.2
    have hu_lt_p : u (ord j) < (p_cand (ord j) : ℝ) := by
      dsimp only [p_cand]; push_cast; exact Int.lt_floor_add_one _
    have hq_lt_v : (q_cand (ord j) : ℝ) < v (ord j) := by
      dsimp only [q_cand]; push_cast; linarith [Int.ceil_lt_add_one (v (ord j))]
    exact ⟨by linarith, (Finset.mem_filter.mp hj_keep).2, by linarith⟩
  · have hsum_eq : ∑ j : Fin m, ((q_cand (ord j) - p_cand (ord j) : ℤ) : ℝ) =
        ∑ i ∈ Keep, ((q_cand i - p_cand i : ℤ) : ℝ) := by
      rw [← hord_img, Finset.sum_image (fun x _ y _ hxy => ord.injective hxy)]
    rw [hsum_eq]
    exact hsum_keep_lb
  · intro j
    have h := hab (ord j)
    have ht := ht_spec j
    exact ⟨h.1, ht.1, ht.2.1, ht.2.2.1, h.2.2.1⟩
  · intro j
    have h := hab (ord j)
    exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro j₁ j₂ hlt
    exact hord (ord j₁) (ord j₂) (ord.strictMono hlt)
  · intro j
    exact ⟨(ht_spec j).2.2.2.1, (ht_spec j).2.2.2.2⟩

/-- Combine `discretize_cover` with `dyadicArcCover_spec` to also assign a dyadic sin-band `j i`
and angular center `α i : Fin 2048` whose `r / 4`-ball contains `z₀ + X f (t₁ i)`. -/
lemma discretize_cover_with_arcs
    {V : Set ℂ} (hV : IsOpen V) (hVne : Vᶜ.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g UHP) (hbij : Set.BijOn g UHP V)
    {δ h l : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ Metric.infDist (g Complex.I) Vᶜ)
    (hl : 4 ≤ l) {k : ℕ} (hk : 1 ≤ k) (hlk : 4 * (k : ℝ) < l)
    {z₀ : ℂ} {f : Ω}
    {n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k)
    {a b : Fin n → ℝ}
    (hab : ∀ i, 0 < a i ∧ a i < b i ∧ b i < h ∧ z₀ + X f (a i) ∉ V ∧ z₀ + X f (b i) ∉ V ∧
      Set.MapsTo (fun t => z₀ + X f t) (Set.Ioo (a i) (b i)) V)
    (hord : ∀ i j, i < j → b i ≤ a j)
    (hcov : ∀ u ∈ Set.Icc (-l) 0, ∃ i, u ∈ closure {v : ℝ | ∃ t ∈ Set.Ioo (a i) (b i),
      ∃ p ∈ UHP, g p = z₀ + X f t ∧ v = Real.log ‖p‖}) :
    ∃ (m : ℕ) (_hm1 : 1 ≤ m) (_hmk : m ≤ k)
      (p q : Fin m → ℤ) (dir : Fin m → Bool)
      (j : Fin m → ℕ) (α : Fin m → Fin 2048)
      (a' t₁ t₂ b' : Fin m → ℝ),
      (∀ i, -l ≤ (p i : ℝ) ∧ p i + 3 ≤ q i ∧ (q i : ℝ) ≤ 0) ∧
      (l - 4 * (k : ℝ) ≤ ∑ i : Fin m, ((q i - p i : ℤ) : ℝ)) ∧
      (∀ i, 0 < a' i ∧ a' i < t₁ i ∧ t₁ i < t₂ i ∧ t₂ i < b' i ∧ b' i < h) ∧
      (∀ i, z₀ + X f (a' i) ∉ V ∧ z₀ + X f (b' i) ∉ V ∧
        Set.MapsTo (fun t => z₀ + X f t) (Set.Ioo (a' i) (b' i)) V) ∧
      (∀ i j', i < j' → b' i ≤ a' j') ∧
      (∀ i, let c := dyadicArcCenter g (stepStartLevel (dir i) (p i) (q i)) (j i) (α i)
            let r := Metric.infDist c Vᶜ / 10
            z₀ + X f (t₁ i) ∈ Metric.ball c (r / 4) ∧
            z₀ + X f (t₂ i) ∈ stepTarget g (dir i) (p i) (q i)) := by
  classical
  obtain ⟨hbij_inv, _, hright, _, _, _⟩ :=
    holo_inv_differentiableOn isOpen_UHP hV hg hbij
  obtain ⟨m, hm1, hmk, p, q, dir, a', t₁, t₂, b', hpq, hsum, htimes, hVspec, hord', hcross⟩ :=
    discretize_cover hV hg hbij hl hk hlk hn1 hnk hab hord hcov
  have harc : ∀ i : Fin m, ∃ (ji : ℕ) (αi : Fin 2048),
      let c := dyadicArcCenter g (stepStartLevel (dir i) (p i) (q i)) ji αi
      let r := Metric.infDist c Vᶜ / 10
      z₀ + X f (t₁ i) ∈ Metric.ball c (r / 4) := by
    intro i
    have ht1_V : z₀ + X f (t₁ i) ∈ V :=
      (hVspec i).2.2 ⟨(htimes i).2.1, (htimes i).2.2.1.trans (htimes i).2.2.2.1⟩
    set zi : ℂ := Function.invFunOn g UHP (z₀ + X f (t₁ i))
    have hzi_UHP : zi ∈ UHP := hbij_inv.mapsTo ht1_V
    have hzi_norm : ‖zi‖ = Real.exp ((stepStartLevel (dir i) (p i) (q i) : ℤ) : ℝ) := (hcross i).1
    have hzi_pos : 0 < ‖zi‖ := by rw [hzi_norm]; exact Real.exp_pos _
    have hs_pos : 0 < zi.im / ‖zi‖ := div_pos hzi_UHP hzi_pos
    have hs_le1 : zi.im / ‖zi‖ ≤ 1 := (div_le_one hzi_pos).mpr (Complex.im_le_norm zi)
    obtain ⟨ji, hji_lo, hji_hi⟩ := exists_dyadic_sin_band hs_pos hs_le1
    have hlev := stepStartLevel_bounds (dir := dir i) (hpq i).1 (hpq i).2.1 (hpq i).2.2
    have hspec := (dyadicArcCover_spec hV hVne hg hbij hδ hδ_le
      hlev.1 hlev.2 ji).2 zi hzi_UHP hzi_norm hji_lo hji_hi
    obtain ⟨αi, hαi⟩ := hspec
    refine ⟨ji, αi, ?_⟩
    have hgz : g zi = z₀ + X f (t₁ i) := hright _ ht1_V
    rwa [hgz] at hαi
  choose j α hα_mem using harc
  exact ⟨m, hm1, hmk, p, q, dir, j, α, a', t₁, t₂, b', hpq, hsum, htimes, hVspec, hord',
    fun i => ⟨hα_mem i, (hcross i).2⟩⟩

end

end Conjectures.BrownianBuriedPoints.OrderedVisitsDiscretize
