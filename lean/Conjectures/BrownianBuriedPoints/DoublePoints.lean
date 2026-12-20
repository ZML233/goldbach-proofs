import Conjectures.BrownianBuriedPoints.DoublePoints.Structure
import Conjectures.BrownianBuriedPoints.DoublePoints.Moments
import Conjectures.BrownianBuriedPoints.DoublePoints.Extraction

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private lemma realize_anchor (g : Ω) : anchor (block g) = X g 3 := by
  change X g 1 + X (shiftMap2 1 g) 1 + X (shiftMap2 2 g) 1 = _
  rw [X_shiftMap2 _ _ zero_le_one, X_shiftMap2 _ _ zero_le_one]
  norm_num

private lemma realize_hit {μ : Measure Ω} (S : Stock μ) {η : ℝ} (hη : 0 < η)
    {g : Ω} {p : Stamp} (hg : goodMark S.K η (block g) p) (hc : closeAt 0 (block g) p)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 4) :
    X g u = loc (block g) p ↔ u = p.1 ∨ u = 3+p.2 := by
  have hl : SupportAux.once g p.1 := (S.valid _ _ hg.1).2.2.1
  have hr : SupportAux.once (shiftMap2 3 g) p.2 := (S.valid _ _ hg.2.1).2.2.1
  have he : loc (block g) p = X g 3 + dst (block g) p := by
    rw [← realize_anchor]
    exact dist_le_zero.mp hc
  have hd : dst (block g) p = X g (3+p.2) - X g 3 := by
    have ht : 0 ≤ p.2 := (S.valid _ _ hg.2.1).2.1.1.le
    change X (shiftMap2 3 g) p.2 = _
    rw [X_shiftMap2 _ _ ht]
    norm_num
  constructor
  · intro hh
    rcases le_total u 1 with hu1 | hu1
    · exact Or.inl (hl u ⟨hu.1,hu1⟩ hh)
    rcases le_total u 2 with hu2 | hu2
    · have hx := hg.2.2.1 (u-1) ⟨by linarith only [hu1], by linarith only [hu2]⟩
      have heq : X (block g).2.1 (u-1) = loc (block g) p - X (block g).1.1 1 := by
        change X (shiftMap2 1 g) (u-1) = loc (block g) p - X g 1
        rw [X_shiftMap2 _ _ (sub_nonneg.mpr hu1), NNReal.coe_one, add_sub_cancel, hh]
      rw [heq, dist_self] at hx
      exact (hη.not_ge hx).elim
    rcases le_total u 3 with hu3 | hu3
    · have hx := hg.2.2.2 (u-2) ⟨by linarith only [hu2], by linarith only [hu3]⟩
      have h1 : X (block g).2.2 1 = X g 3 - X g 2 := by
        change X (shiftMap2 2 g) 1 = _
        rw [X_shiftMap2 _ _ zero_le_one]
        norm_num
      have h2 : X (block g).2.2 (u-2) = X g u - X g 2 := by
        change X (shiftMap2 2 g) (u-2) = _
        rw [X_shiftMap2 _ _ (sub_nonneg.mpr hu2)]
        norm_num
      rw [h1, h2, hh, he] at hx
      have hzero : dst (block g) p +
          (X g 3 - X g 2 - (X g 3 + dst (block g) p - X g 2)) = 0 := by abel
      rw [hzero, norm_zero] at hx
      exact (hη.not_ge hx).elim
    · have h3 : X (shiftMap2 3 g) (u-3) = X g u - X g 3 := by
        rw [X_shiftMap2 _ _ (sub_nonneg.mpr hu3)]
        norm_num
      have eq : X (shiftMap2 3 g) (u-3) = X (shiftMap2 3 g) p.2 := by
        change _ = dst (block g) p
        rw [h3, hh, he, add_sub_cancel_left]
      have hm := hr (u-3) ⟨by linarith only [hu3],by linarith only [hu.2]⟩ eq
      exact Or.inr (by linarith only [hm])
  · rintro (rfl|rfl)
    · rfl
    · rw [he, hd, add_sub_cancel]

private def realizeMap (f : Ω) {h : ℝ} (hh : 0 < h) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (Real.sqrt h : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hh).ne')).trans
      (Homeomorph.addLeft (X f (beginAt h)))

private lemma realize_dim (f : Ω) {h : ℝ} (hh : 0 < h) (A : Set ℂ) :
    dimH (realizeMap f hh '' A) = dimH A := by
  let k := (Real.sqrt h : ℂ)
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hh).ne'
  let z := X f (beginAt h)
  let e : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 k hk)
  have he : (fun x => z + x) '' (e '' A) = realizeMap f hh '' A := by
    rw [image_image]
    rfl
  rw [← he, (isometry_add_left z).dimH_image, e.dimH_image]

private lemma realize_eval (f : Ω) {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8)
    {u : ℝ} (hu : 0 ≤ u) :
    X f (beginAt h + h*u) = realizeMap f hh (X (localPath h f) u) := by
  have ha : 0 ≤ beginAt h := by unfold beginAt; linarith only [hh']
  have hk : (Real.sqrt h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hh).ne'
  change _ = X f (beginAt h) + (Real.sqrt h : ℂ) * X (localPath h f) u
  rw [localPath, X_scaleMap2 _ _ hu, Real.coe_toNNReal _ hh.le,
    X_shiftMap2 _ _ (mul_nonneg hh.le hu), Real.coe_toNNReal _ ha,
    mul_inv_cancel_left₀ hk, add_sub_cancel]

private lemma realize_range {h u : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8)
    (hu : u ∈ Icc (0:ℝ) 4) :
    beginAt h + h*u ∈ I_unit := by
  unfold beginAt
  have hlam := mul_le_mul_of_nonneg_left hu.2 hh.le
  have hp := mul_nonneg hh.le hu.1
  exact ⟨by linarith only [hh',hp], by linarith only [hh',hlam]⟩

private lemma realize_interval {f : Ω} {h : ℝ} (hh : 0 < h)
    {x : ℂ} (hout : x ∉ remote h f) {t : ℝ} (ht : t ∈ I_unit)
    (he : X f t = realizeMap f hh x) :
    ∃ u ∈ Icc (0:ℝ) 4, beginAt h + h * u = t := by
  have hk : (Real.sqrt h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hh).ne'
  have hno : t ∉ Icc 0 (beginAt h) ∪ Icc (endAt h) 1 := by
    intro hm
    apply hout
    refine ⟨t, hm, ?_⟩
    change ↑(Real.sqrt h)⁻¹ * (X f t - X f (beginAt h)) = x
    change X f t = X f (beginAt h) + (Real.sqrt h : ℂ)*x at he
    rw [he, add_sub_cancel_left, Complex.ofReal_inv, inv_mul_cancel_left₀ hk]
  have ha : beginAt h < t := lt_of_not_ge fun h => hno (Or.inl ⟨ht.1, h⟩)
  have hb : t < beginAt h + 4*h := lt_of_not_ge fun h => hno (Or.inr ⟨h, ht.2⟩)
  refine ⟨(t - beginAt h) / h, ⟨div_nonneg (sub_nonneg.mpr ha.le) hh.le,
    (div_le_iff₀ hh).mpr (by linarith only [hb])⟩, ?_⟩
  rw [mul_div_cancel₀ _ hh.ne', add_sub_cancel]

private lemma realize_pair {μ : Measure Ω} (S : Stock μ) {η : ℝ} (hη : 0 < η)
    {f : Ω} {h δ : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8) (hd : 4*h < δ)
    {p : Stamp} (hg : goodMark S.K η (localBlock h f) p)
    (hc : closeAt 0 (localBlock h f) p) (hx : loc (localBlock h f) p ∉ remote h f) :
    nearPair f (realizeMap f hh (loc (localBlock h f) p)) (1/2) δ
      (beginAt h + h) (beginAt h + 3*h) := by
  have hs : p.1 ∈ Ioo (0:ℝ) 1 := (S.valid _ _ hg.1).2.1
  have ht : p.2 ∈ Ioo (0:ℝ) 1 := (S.valid _ _ hg.2.1).2.1
  have ha : p.1 ∈ Icc (0:ℝ) 4 := ⟨hs.1.le, by linarith only [hs.2]⟩
  have hb : 3+p.2 ∈ Icc (0:ℝ) 4 := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have he : ∀ u ∈ Icc (0:ℝ) 4,
      X f (beginAt h + h*u) = realizeMap f hh (loc (localBlock h f) p) ↔
        u = p.1 ∨ u = 3+p.2 := by
    intro u hu
    rw [realize_eval f hh hh' hu.1, (realizeMap f hh).injective.eq_iff]
    exact realize_hit S hη (g := localPath h f) hg hc hu
  have hs0 := mul_pos hh hs.1
  have hs1 := mul_lt_mul_of_pos_left hs.2 hh
  have ht0 := mul_pos hh ht.1
  have ht1 := mul_lt_mul_of_pos_left ht.2 hh
  refine ⟨beginAt h + h*p.1, beginAt h + h*(3+p.2),
    ⟨realize_range hh hh' ha, realize_range hh hh' hb, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · linarith only [hs1, ht0, hh]
  · intro t htime
    constructor
    · intro hit
      obtain ⟨u, hu, rfl⟩ := realize_interval hh hx htime hit
      rcases (he u hu).mp hit with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact (he _ ha).mpr (Or.inl rfl)
      · exact (he _ hb).mpr (Or.inr rfl)
  · unfold beginAt
    linarith only [hs0, hh, hd]
  · linarith only [hs1]
  · linarith only [ht0]
  · unfold beginAt
    linarith only [ht1, hh, hd]

private lemma realize_map {f : Ω} {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8) :
    MapsTo (realizeMap f hh) (T (localPath h f) 1) (T f 1) := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨_, realize_range hh hh' ⟨hu.1,by linarith only [hu.2]⟩, realize_eval f hh hh' hu.1⟩

private lemma realize_mem {f : Ω} {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8)
    {x : ℂ} (hx : x ∈ DComp (localPath h f) 1 (X (localPath h f) (1/2))) :
    realizeMap f hh x ∈ DComp f 1 (X f (1/2)) := by
  have hr : X (localPath h f) (1/2) ∈ KSet (T (localPath h f) 1) :=
    connectedComponentIn_nonempty_iff.mp ⟨x, hx⟩
  have hm := RootAux.map_buried (realizeMap f hh) (realize_map hh hh')
  have he : realizeMap f hh (X (localPath h f) (1/2)) = X f (1/2) := by
    rw [← realize_eval f hh hh' (by norm_num : (0:ℝ) ≤ 1/2)]
    rw [show beginAt h + h * (1/2) = 1/2 by unfold beginAt; ring]
  have h := ((realizeMap f hh).continuous.continuousOn.mapsTo_connectedComponentIn hr).mono_right
    (connectedComponentIn_mono _ hm.image_subset) hx
  rw [he] at h
  exact h

private lemma realize_guard {f : Ω} {h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8)
    {x : ℂ} (hx : guarded (T (localPath h f) 1) x) :
    guarded (T f 1) (realizeMap f hh x) := by
  intro e B hm
  exact hx ((realizeMap f hh).trans e) B (hm.comp (realize_map hh hh'))

theorem dp_realize {μ : Measure Ω} (S : Stock μ) {η : ℝ} (hη : 0 < η)
    {c : Prices} {f : Ω} {h δ : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8) (hd : 4*h < δ)
    (hs : survives S.K η c (localBlock h f) (remote h f)) :
    gem f (1/2) δ := by
  obtain ⟨A, hA, hdim, hgood⟩ := dp_fiber S hη hs
  refine ⟨realizeMap f hh '' A, hA.image (realizeMap f hh).continuous, ?_,
    (realize_dim f hh A).trans hdim, beginAt h+h, beginAt h+3*h, by linarith only [hh], ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, p, hp, _, rfl⟩ := hgood _ hx
    exact realize_mem hh hh' (S.valid _ _ hp.1).2.2.2.1
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hout, p, hp, hc, rfl⟩ := hgood _ hx
    exact ⟨realize_guard hh hh' (S.valid _ _ hp.1).2.2.2.2.1,
      realize_pair S hη hh hh' hd hp hc hout⟩


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private lemma move_buffer {f : Ω} {t a b : ℝ} (ho : SupportAux.once f t)
    (ht : t ∈ Ioo a b) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧
      ∀ s : ℝ, dist s t < r → ∀ u ∈ I_unit, X f u = X f s → u ∈ Icc a b := by
  have hk : IsCompact (I_unit ∩ (Ioo a b)ᶜ) := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  have hx : ∀ u ∈ I_unit ∩ (Ioo a b)ᶜ, 0 < dist (X f u) (X f t) := by
    rintro u ⟨hu,hn⟩
    exact dist_pos.mpr fun he => hn ((ho u hu he).symm ▸ ht)
  obtain ⟨ε,hε,he⟩ := hk.exists_forall_le'
    ((continuous_X f).dist continuous_const).continuousOn hx
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp ((continuous_X f).continuousAt (x := t)) ε hε
  refine ⟨min r δ, lt_min hr hd, min_le_right _ _, ?_⟩
  intro s hs u hu heq
  by_contra hn
  have hv := he u ⟨hu, fun ha => hn (Ioo_subset_Icc_self ha)⟩
  rw [heq] at hv
  exact hv.not_gt (h (lt_of_lt_of_le hs (min_le_left _ _)))

private lemma move_pair {f g : Ω} {a c t r δ : ℝ} {e : ℂ ≃ₜ ℂ}
    (hc : 0 < c) (hm : a + c * (1/2) = t)
    (hs : MapsTo (fun z => a + c*z) I_unit I_unit)
    (he : ∀ s ∈ I_unit, X f (a+c*s) = e (X g s))
    (hb : ∀ s : ℝ, dist s t < r → ∀ u ∈ I_unit, X f u = X f s → u ∈ Icc a (a+c))
    (hr : r ≤ δ) {p : ℂ} {u v : ℝ} (h : nearPair g p (1/2) (r/c) u v) :
    nearPair f (e p) t δ (a+c*u) (a+c*v) := by
  obtain ⟨l,k,⟨hl,hk,hlk,hx⟩,hl',hlu,hvk,hk'⟩ := h
  have h1 : t-r < a+c*l := by
    have h' : 1/2-l < r/c := by linarith
    have hh := (lt_div_iff₀ hc).mp h'
    linarith
  have h2 : a+c*k < t+r := by
    have h' : k-1/2 < r/c := by linarith
    have hh := (lt_div_iff₀ hc).mp h'
    linarith
  have h3 := add_lt_add_right (mul_lt_mul_of_pos_left hlk hc) a
  have hs' : dist (a+c*l) t < r := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  have el := (he l hl).trans (congrArg e ((hx l hl).mpr (.inl rfl)))
  have ek := (he k hk).trans (congrArg e ((hx k hk).mpr (.inr rfl)))
  have hlu' := add_le_add_right (mul_le_mul_of_nonneg_left hlu hc.le) a
  have hvk' := add_le_add_right (mul_le_mul_of_nonneg_left hvk hc.le) a
  refine ⟨_, _, ⟨hs hl,hs hk,?_,?_⟩, by dsimp; linarith,
    hlu', hvk', by dsimp; linarith⟩
  · dsimp; linarith
  · intro z hz
    constructor
    · intro hz'
      obtain ⟨hzl,hzr⟩ := hb _ hs' z hz (hz'.trans el.symm)
      let y := (z-a)/c
      have hy : y ∈ I_unit := ⟨div_nonneg (sub_nonneg.mpr hzl) hc.le,
        (div_le_iff₀ hc).mpr (by linarith)⟩
      have hy' : z = a+c*y := by unfold y; field_simp; ring
      have hgy : X g y = p := e.injective ((he y hy).symm.trans (hy' ▸ hz'))
      rcases (hx y hy).mp hgy with hyl|hyk
      · exact .inl (hyl ▸ hy')
      · exact .inr (hyk ▸ hy')
    · rintro (rfl|rfl)
      · exact el
      · exact ek

private lemma move_segment {f g : Ω} {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hl : a+c ≤ 1) (hm : a+c*(1/2) = t) (e : ℂ ≃ₜ ℂ)
    (he : ∀ s ∈ I_unit, X f (a+c*s) = e (X g s))
    (hd : ∀ S : Set ℂ, dimH (e '' S) = dimH S) (hg : localGems g (1/2)) :
    localGems f t := by
  have hs : MapsTo (fun s => a+c*s) I_unit I_unit := by
    intro s h
    exact ⟨add_nonneg ha (mul_nonneg hc.le h.1),
      le_trans (add_le_add_right (mul_le_of_le_one_right hc.le h.2) a) hl⟩
  have ht : X f t = e (X g (1/2)) := hm ▸ he (1/2) (by norm_num [I_unit])
  have ht' : MapsTo e (T g 1) (T f 1) := by
    rintro _ ⟨s,h,rfl⟩
    exact ⟨_,hs h,he s h⟩
  intro ho δ hδ
  have ho' : SupportAux.once g (1/2) := by
    intro s h hy
    have heq := ho _ (hs h) ((he _ h).trans ((congrArg e hy).trans ht.symm))
    exact mul_left_cancel₀ hc.ne' (add_left_cancel (heq.trans hm.symm))
  obtain ⟨r,hr,hδ',hb⟩ := move_buffer ho
    (show t ∈ Ioo a (a+c) by constructor <;> linarith) hδ
  obtain ⟨S,hS,hcS,h2,u,v,huv,hp⟩ := hg ho' (r/c) (div_pos hr hc)
  have huv' := add_lt_add_right (mul_lt_mul_of_pos_left huv hc) a
  refine ⟨e '' S,hS.image e.continuous,?_,(hd S).trans h2,a+c*u,a+c*v,huv',?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hmem := hcS hx
    have hmid := connectedComponentIn_nonempty_iff.mp
      (show (DComp g 1 (X g (1/2))).Nonempty from ⟨x,hmem⟩)
    have hpc : IsPreconnected (DComp g 1 (X g (1/2))) := isPreconnected_connectedComponentIn
    have hpre := hpc.image e e.continuous.continuousOn
    exact hpre.subset_connectedComponentIn (F := KSet (T f 1))
      (show X f t ∈ e '' DComp g 1 (X g (1/2)) from
        ⟨_,mem_connectedComponentIn hmid,ht.symm⟩)
      (image_subset_iff.mpr fun _ hy =>
        RootAux.map_buried e ht' (connectedComponentIn_subset _ _ hy))
      (mem_image_of_mem e hmem)
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hguard,hpair⟩ := hp x hx
    exact ⟨fun d B h => hguard (e.trans d) B (h.comp ht'),
      move_pair hc hm hs he hb hδ' hpair⟩

theorem dp_transport {f : Ω} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hg : localGems (RootAux.centered t f) (1/2)) : localGems f t := by
  let c := RootAux.width t
  let a := RootAux.start t
  have hc : 0 < c := RootAux.width_pos ht
  have ht₁ : c ≤ t := min_le_left _ _
  have ht₂ : c ≤ 1-t := min_le_right _ _
  have ha : 0 ≤ a := by change 0 ≤ t-c/2; linarith
  have hl : a+c ≤ 1 := by change t-c/2+c ≤ 1; linarith
  have hm : a+c*(1/2) = t := by change t-c/2+c*(1/2) = t; ring
  let w : ℂ := (Real.sqrt c : ℂ)
  have hw : w ≠ 0 := by unfold w; exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  let d := DilationEquiv.mulLeft w hw
  let e := d.toHomeomorph.trans (Homeomorph.addLeft (X f a))
  apply move_segment ha hc hl hm e _ _ hg
  · intro s hs
    change X f (a+c*s) = X f a + w * X (scaleMap2 c.toNNReal (shiftMap2 a.toNNReal f)) s
    rw [X_scaleMap2 _ _ hs.1, Real.coe_toNNReal _ hc.le,
      X_shiftMap2 _ _ (mul_nonneg hc.le hs.1), Real.coe_toNNReal _ ha]
    change _ = X f a + w * (w⁻¹ * (X f (a + c*s) - X f a))
    rw [mul_inv_cancel_left₀ hw, add_sub_cancel]
  · intro S
    have h := le_antisymm ((Dilation.lipschitzWith d).dimH_image_le S)
      ((Dilation.antilipschitzWith d).le_dimH_image S)
    have eq := (isometry_add_left (X f a)).dimH_image (d '' S)
    rw [image_image] at eq
    exact eq.trans h

theorem dp_all_components {f : Ω} (hs : SupportAux.supports f)
    (ht : SupportAux.typical f) (hd : ClockAux.diffuse f)
    (hg : ∀ᵐ t ∂unitLaw, localGems f t) : goal f := by
  intro C hC t hti hx δ hδ
  let A := {s : ℝ | s ∈ I_unit ∧ X f s ∈ C}
  have ha : 0 < volume (A ∩ ball t (δ/2)) :=
    ((hs C hC).2 t hti).1.mp hx _ (half_pos hδ)
  have sub : A ∩ ball t (δ/2) ⊆ I_unit := fun _ h => h.1.1
  obtain ⟨s,⟨⟨_,hsC⟩,hst⟩,hs1,hs2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ha.ne'
    (ae_restrict_of_ae_restrict_of_subset sub (ht.2.2.and hg))
  obtain ⟨S,hS,hS',h2,u,v,huv,hp⟩ := hs2 hs1 (δ/2) (half_pos hδ)
  obtain ⟨⟨x,hx',eq⟩,hm⟩ := hC
  have eq' : C = DComp f 1 (X f s) := eq.trans (connectedComponentIn_eq (show X f s ∈ DComp f 1 x from eq ▸ hsC))
  have hn : ¬ C.Subsingleton := fun h => hm.ne' (hd _ h.countable)
  rw [← eq'] at hS'
  refine ⟨S,hS,hS',h2,u,v,huv,fun p h => ?_⟩
  obtain ⟨guard,l,k,hvisit,hl,hlu,hvk,hk⟩ := hp p h
  have hst' := abs_lt.mp (show |s-t| < δ/2 by rw [← Real.dist_eq]; exact hst)
  refine ⟨?_, l,k,hvisit,by linarith [hst'.1],hlu,hvk,by linarith [hst'.2]⟩
  subst C
  exact guard (Homeomorph.refl ℂ) (T f 1) (fun _ h => h) x hx' (hS' h) hn


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube


private theorem dp_power (n : ℕ) : 0 ≤ power n ∧ power n < 2 := by
  unfold power eps
  constructor
  · have hc : (1:ℝ)/((n:ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by simp)
    linarith
  · exact sub_lt_self _ (by positivity)

private theorem dp_mid {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (he : (P.prod P) escapes = 1) :
    ∀ᵐ f ∂P.prod P, localGems f (1/2) := by
  obtain ⟨S⟩ := stock_exists hB he
  obtain ⟨η,hη,a,ha,ha',hl⟩ := dp_first hB S
  have hs : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ,
      (∫⁻ z, mass S.K η n z ^ 2 ∂four (P.prod P)) ≤ C := by
    simp only [dp_mass_sq]
    exact dp_energy hB S η le_rfl (by norm_num)
  have he' := fun j => dp_energy hB S η (dp_power j).1 (dp_power j).2
  have : IsProbabilityMeasure (four (P.prod P)) := by unfold four; infer_instance
  obtain ⟨c,hc⟩ := dp_positive S.compact ha ha' hl hs he'
  have hg := dp_germ hB S.compact η c (dp_block_pos hB S.compact η c hc)
  have hu : ∀ᵐ f ∂P.prod P, ∀ h : ℚ, (0:ℝ) < h → (h:ℝ) ≤ 1/8 →
      wins S.K η c (localBlock h f) → survives S.K η c (localBlock h f) (remote h f) := by
    refine ae_all_iff.mpr fun h => ?_
    by_cases hh : (0:ℝ) < h ∧ (h:ℝ) ≤ 1/8
    · filter_upwards [dp_remote hB S hη c hh.1 hh.2] with _ hx using fun _ _ => hx
    exact Eventually.of_forall fun _ h1 h2 => (hh ⟨h1,h2⟩).elim
  filter_upwards [hg,hu] with f h1 h2
  intro _ δ hδ
  obtain ⟨h,hp,hs',hd,hw⟩ := h1 δ hδ
  exact dp_realize S hη hp hs' hd (h2 h hp hs' hw)

theorem dp_main (P : Measure F) (hp : IsProbabilityMeasure P)
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, goal f := by
  obtain ⟨_, hz|h⟩ := Conjectures.BrownianBuriedPoints.RootDichotomy P hp hB
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz, ClockAux.diffuse_ae hB] with f hf hd
    intro C hc
    obtain ⟨⟨x, _, rfl⟩, hm⟩ := hc
    have hdisc : IsTotallyDisconnected (KSet (T f 1)) := not_not.mp hf
    have hsub := hdisc _ (connectedComponentIn_subset _ (x := x))
      isPreconnected_connectedComponentIn
    exact (hm.ne' (hd _ hsub.countable)).elim
  · have hg := (RootAux.centered_ae hB.toIsPreBrownianReal (p := localGems)
      (dp_mid hB h.1) (fun _ ht _ => dp_transport ht)).2
    filter_upwards [SupportAux.support_main P hp hB, SupportAux.typical_ae hB,
      ClockAux.diffuse_ae hB, hg] with f hs ht hd ha using dp_all_components hs ht hd ha

end Conjectures.BrownianBuriedPoints.DoubleAux

private abbrev doublePointsStatement : Prop := (by
  classical
  exact
    let F := ContinuousMap NNReal ℝ
    let Ω := F × F
    let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
    let I := Set.Icc (0:ℝ) 1
    let T (f : Ω) (u : ℝ) := X f '' Set.Icc 0 u
    let K (S : Set ℂ) := S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}
    let D (f : Ω) (u : ℝ) := connectedComponentIn (K (T f u))
    let E : Set Ω := {f | ¬IsTotallyDisconnected (K (T f 1))}
    let L := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    ∀ P : MeasureTheory.Measure F, MeasureTheory.IsProbabilityMeasure P →
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    let mass (f : Ω) (t : ℝ) (S : Set ℂ) := L {s | s ∈ Set.Icc 0 t ∧ X f s ∈ S}
    let live (f : Ω) (C : Set ℂ) := (∃ x ∈ K (T f 1), C = D f 1 x) ∧ 0 < mass f 1 C
    let twice (f : Ω) (p : ℂ) (a b : ℝ) := a ∈ I ∧ b ∈ I ∧ a < b ∧
    (∀ t ∈ I, X f t = p ↔ t = a ∨ t = b)
    ∀ᶠ f in MeasureTheory.ae μ, ∀ C : Set ℂ, live f C →
    ∀ t ∈ I, X f t ∈ closure C → ∀ δ : ℝ, 0 < δ →
    ∃ S : Set ℂ, IsCompact S ∧ S ⊆ C ∧ dimH S = 2 ∧ ∃ u v : ℝ, u < v ∧
    ∀ p ∈ S, IsConnected (C \ {p}) ∧ ∃ a b : ℝ, twice f p a b ∧ t-δ < a ∧ a ≤ u ∧ v ≤ b ∧ b < t+δ)

theorem Conjectures.BrownianBuriedPoints.DoublePoints : doublePointsStatement := by
  unfold doublePointsStatement
  exact Conjectures.BrownianBuriedPoints.DoubleAux.dp_main
