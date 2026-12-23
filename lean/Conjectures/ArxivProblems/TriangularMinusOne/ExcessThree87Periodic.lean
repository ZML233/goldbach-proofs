import Conjectures.ArxivProblems.TriangularMinusOne.ExcessThreeA

/-! ### ExcessThree87 -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


variable {B : PhysPlane D V} {x y : V}

/-- Negative excess on the link of x. -/
noncomputable def linkMass (B : PhysPlane D V) (x : V) : ℕ :=
  ∑ z ∈ B.suppV, if B.toPlaneTri.adj x z then B.toPlaneTri.negExc z else 0

structure Pair87 (B : PhysPlane D V) (x y : V) : Prop where
  dx : B.deg x = 8
  dy : B.deg y = 7
  hp : B.toPlaneTri.totalP = 3
  apart : ¬ B.toPlaneTri.adj x y

namespace Pair87

lemma ne (P : Pair87 B x y) : x ≠ y := by
  have := P.dx; have := P.dy
  rintro rfl; omega

lemma pos (P : Pair87 B x y) : B.posVerts = {x,y} := by
  have hx := P.dx
  have hy := P.dy
  have hp := P.hp
  ext z
  rw [B.mem_posVerts_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    by_contra! h
    have sub : ({z,x,y} : Finset V) ⊆ B.suppV := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      apply mem_suppV_of_ne6 B.toPlaneTri
      rcases hw with he | he | he <;> rw [he] <;> omega
    have hs := Finset.sum_le_sum_of_subset (f := B.toPlaneTri.posExc) sub
    rw [Finset.sum_insert (by simp [h]),Finset.sum_pair P.ne] at hs
    change _ ≤ B.toPlaneTri.totalP at hs
    unfold PlaneTri.posExc at hs
    omega
  · rintro (rfl | rfl) <;> omega

lemma cover (P : Pair87 B x y) {z : V} (hz : B.deg z < 6) :
    B.toPlaneTri.adj x z ∨ B.toPlaneTri.adj y z := by
  have hs := B.sum_defc_posVerts_eq_totalP
  rw [P.hp] at hs
  obtain ⟨w,hw,h⟩ := excess_three_dominates B B.posVerts (by
    intro u hu v hv h
    simp only [P.pos,Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact p3_ne (G := B) h rfl
    · exact P.apart h
    · exact P.apart (B.toPlaneTri.adj_symm h)
    · exact p3_ne (G := B) h rfl)
    (fun _ hv => B.mem_posVerts_iff.mp hv) hs hz
  simp only [P.pos,Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

lemma sigma (P : Pair87 B x y) (W : V → ℤ) (t : ℤ)
    (hneg : ∀ z, B.deg z < 6 → W z = if B.toPlaneTri.adj x z then t else 0) :
    B.toPlaneTri.sigma (fun z => (W z : ℝ)) =
      2 * (W x : ℝ) + (W y : ℝ) - (t : ℝ) * (linkMass B x : ℝ) := by
  have h₁ : ∑ z ∈ B.suppV, (W z : ℝ) * B.toPlaneTri.posExc z =
      2 * (W x : ℝ) + (W y : ℝ) := by
    rw [← Finset.sum_subset (show B.posVerts ⊆ B.suppV from Finset.filter_subset _ _) (by
      intro z _ hz
      have : ¬ 6 < B.deg z := fun h => hz (B.mem_posVerts_iff.mpr h)
      rw [show B.toPlaneTri.posExc z = 0 by unfold PlaneTri.posExc; omega]
      simp : ∀ z ∈ B.suppV, z ∉ B.posVerts → (W z : ℝ) * B.toPlaneTri.posExc z = 0)]
    rw [P.pos,Finset.sum_pair P.ne]
    norm_num [PlaneTri.posExc,P.dx,P.dy]
    ring
  have h₂ : ∑ z ∈ B.suppV, (W z : ℝ) * B.toPlaneTri.negExc z =
      (t : ℝ) * (linkMass B x : ℝ) := by
    unfold linkMass
    rw [Nat.cast_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : B.deg z < 6
    · rw [hneg z hz]; split_ifs <;> simp
    · rw [show B.toPlaneTri.negExc z = 0 by unfold PlaneTri.negExc; omega]; simp
  unfold PlaneTri.sigma
  simp only [PlaneTri.defc_eq_pos_sub_neg,Int.cast_sub,Int.cast_natCast,mul_sub,Finset.sum_sub_distrib]
  rw [h₁,h₂]

/-- Uniform link at the eight-valent center, variable profile at the other.
Only edges joining two large noncentral weights need an extra condition. -/
lemma uniform (P : Pair87 B x y) (W : V → ℤ) (t : ℤ) (ht : 0 ≤ t ∧ t ≤ 4)
    (hx : W x = 6 + t) (hn : ∀ z, B.toPlaneTri.adj x z → W z = t)
    (hlo : ∀ z, 0 ≤ W z) (hup : ∀ z, z ≠ x → z ≠ y → W z ≤ 4)
    (hy : ∃ e, B.T.vert e = y ∧ P3StarValid (W y) (fun i => W (nbr7 B.T e i)))
    (hbig : ∀ e, B.T.vert e ≠ x → B.T.vert e ≠ y → B.T.head e ≠ x → B.T.head e ≠ y →
      6 < W (B.T.vert e) + W (B.T.head e) →
      2 ≤ W (B.toPlaneTri.oppLeft e) + W (B.toPlaneTri.oppRight e))
    (hneg : ∀ z, B.deg z < 6 → W z = if B.toPlaneTri.adj x z then t else 0)
    (hscore : 20 ≤ 2 * W x + W y - t * (linkMass B x : ℤ)) : False := by
  obtain ⟨f,hf,hv⟩ := hy
  apply p3_star_contra B W (fun z => z = y)
  · rintro u rfl; exact ⟨f,hf,P.dy,hv⟩
  · intro e h1 h2
    have hl := hlo (B.toPlaneTri.oppLeft e)
    by_cases h : B.T.vert e = x
    · have hh := hn _ (show B.toPlaneTri.adj x (B.T.head e) from ⟨e,h,rfl⟩)
      have ho := hn _ (h ▸ B.toPlaneTri.adj_vert_oppLeft e)
      rw [h,hx]; omega
    by_cases k : B.T.head e = x
    · have hh := hn _ (B.toPlaneTri.adj_symm (show B.toPlaneTri.adj (B.T.vert e) x from ⟨e,rfl,k⟩))
      have ho := hn _ (k ▸ B.toPlaneTri.adj_head_oppLeft e)
      rw [k,hx]; omega
    have := hup _ h h1
    have := hup _ k h2
    omega
  · intro e h1 h2
    by_cases h : B.T.vert e = x
    · have hh := hn _ (show B.toPlaneTri.adj x (B.T.head e) from ⟨e,h,rfl⟩)
      have hl := hn _ (h ▸ B.toPlaneTri.adj_vert_oppLeft e)
      have hr := hn _ (h ▸ B.toPlaneTri.adj_vert_oppRight e)
      rw [h,hx]; omega
    by_cases k : B.T.head e = x
    · have hh := hn _ (B.toPlaneTri.adj_symm (show B.toPlaneTri.adj (B.T.vert e) x from ⟨e,rfl,k⟩))
      have hl := hn _ (k ▸ B.toPlaneTri.adj_head_oppLeft e)
      have hr := hn _ (k ▸ B.toPlaneTri.adj_head_oppRight e)
      rw [k,hx]; omega
    have := hup _ h h1
    have := hup _ k h2
    have := hlo (B.toPlaneTri.oppLeft e)
    have := hlo (B.toPlaneTri.oppRight e)
    specialize hbig e h h1 k h2
    omega
  · intro z hz hzy
    by_cases hzx : z = x
    · subst z
      obtain ⟨e,he,hp,hq,_⟩ := B.wall_three_sectors x hz
      have hprev := hn _ (show B.toPlaneTri.adj x (B.wPrev x) from ⟨e,he,hp⟩)
      have hnext := hn _ (show B.toPlaneTri.adj x (B.wNext x) from
        ⟨B.T.rotV^[3] e, by change B.T.vert (B.T.rotV (B.T.rotV (B.T.rotV e))) = _; simp only [B.T.vert_rotV, he], hq⟩)
      omega
    have := hup _ hzx hzy
    have := hlo (B.wPrev z)
    have := hlo (B.wNext z)
    omega
  · rw [P.sigma W t hneg]
    exact_mod_cast hscore

end Pair87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThree87Far -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}

namespace Pair87
variable {B : PhysPlane D V} {x y : V}

lemma rim_bound (B : PhysPlane D V) (W : V → ℤ) (hlo : ∀ z, 0 ≤ W z)
    {e : D} {z : V} (hz : 2 ≤ W z)
    (hu : B.toPlaneTri.adj z (B.T.vert e)) (hv : B.toPlaneTri.adj z (B.T.head e)) :
    2 ≤ W (B.toPlaneTri.oppLeft e) + W (B.toPlaneTri.oppRight e) := by
  have := hlo (B.toPlaneTri.oppLeft e)
  have := hlo (B.toPlaneTri.oppRight e)
  rcases B.toSimplePlaneTri.common_nbr_of_adj_eq_opp (d := e) rfl rfl
    (B.toPlaneTri.adj_symm hu) (B.toPlaneTri.adj_symm hv) with h | h <;>
      rw [h] at hz <;> omega

lemma far_low (P : Pair87 B x y)
    (hfar : ∀ z, B.toPlaneTri.adj x z → ¬ B.toPlaneTri.adj y z)
    (hr : linkMass B x ≤ 1) : False := by
  let W : V → ℤ := fun z => if z = x then 10 else if z = y ∨ B.toPlaneTri.adj x z then 4 else 0
  have hx : W x = 10 := by simp [W]
  have hy : W y = 4 := by simp [W,P.ne.symm]
  have hlo : ∀ z, 0 ≤ W z := by intro z; unfold W; split_ifs <;> omega
  have hring : ∀ z, B.toPlaneTri.adj x z → W z = 4 := by
    intro z hz
    simp [W,hz,(p3_ne (G := B) hz).symm]
  refine P.uniform W 4 (by decide) hx hring hlo ?_ ?_ ?_ ?_ ?_
  · intro z hz _
    unfold W; rw [ite_eq_right hz]; split_ifs <;> omega
  · obtain ⟨e,he⟩ := B.exists_dart y
    refine ⟨e,he,?_⟩
    have zero : (fun i => W (nbr7 B.T e i)) = (fun _ : Fin 7 => 0) := by
      funext i
      have ha := nbr7_adj_center' B.toSimplePlaneTri he i
      have hn : nbr7 B.T e i ≠ x := fun h => P.apart (B.toPlaneTri.adj_symm (h ▸ ha))
      have hna : ¬ B.toPlaneTri.adj x (nbr7 B.T e i) := fun h => hfar _ h ha
      simp [W, hn, hna, nbr7_ne_center B.toSimplePlaneTri he i]
    rw [zero,hy]
    unfold P3StarValid; decide
  · intro e hv hv' hh hh' h
    simp only [W,hv,hv',hh,hh',false_or,ite_false] at h
    apply rim_bound B W hlo (e := e) (z := x) (by omega) <;>
      split_ifs at h <;> first | assumption | omega
  · intro z hz
    have h1 : z ≠ x := fun h => by rw [h,P.dx] at hz; omega
    have h2 : z ≠ y := fun h => by rw [h,P.dy] at hz; omega
    simp [W,h1,h2]
  · omega

lemma mass_exclusive (P : Pair87 B x y) (hr : 2 ≤ linkMass B x) :
    ∃ e : D, B.T.vert e = y ∧ ∀ z, B.deg z < 6 → ¬ B.toPlaneTri.adj x z → z = B.T.head e := by
  let g : V → ℕ := fun z => if B.toPlaneTri.adj x z then 0 else B.toPlaneTri.negExc z
  have hs : linkMass B x + ∑ z ∈ B.suppV, g z = 3 := by
    rw [← P.hp, B.toPlaneTri.totalP_eq_totalN]
    unfold linkMass PlaneTri.totalN
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold g; split_ifs <;> omega
  by_cases h : ∃ z, B.deg z < 6 ∧ ¬ B.toPlaneTri.adj x z
  · obtain ⟨z,hz,hx⟩ := h
    obtain ⟨e,hev,heh⟩ := (P.cover hz).resolve_left hx
    refine ⟨e,hev,?_⟩
    intro w hw hn
    rw [heh]
    by_contra hne
    have sub : ({w,z} : Finset V) ⊆ B.suppV := by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      apply mem_suppV_of_ne6 B.toPlaneTri
      rcases hu with rfl | rfl <;> omega
    have hb := Finset.sum_le_sum_of_subset (f := g) sub
    rw [Finset.sum_pair hne] at hb
    have hg' : 2 ≤ g w + g z := by simp only [g,hn,hx,ite_false,PlaneTri.negExc]; omega
    omega
  · obtain ⟨e,hev⟩ := B.exists_dart y
    exact ⟨e,hev,fun z hz hx => (h ⟨z,hz,hx⟩).elim⟩

lemma far_high (P : Pair87 B x y)
    (hfar : ∀ z, B.toPlaneTri.adj x z → ¬ B.toPlaneTri.adj y z)
    (hr : 2 ≤ linkMass B x) : False := by
  obtain ⟨e,hev,hex⟩ := P.mass_exclusive hr
  let W : V → ℤ := fun z => if z = x then 6 else if z = y then 8 else
    if h : ∃ i, nbr7 B.T e i = z then prof7W h.choose else 0
  have hx : W x = 6 := by simp [W]
  have hy : W y = 8 := by simp [W,P.ne.symm]
  have hbounds : ∀ i, 0 ≤ prof7W i ∧ prof7W i ≤ 4 := by decide
  have hlo : ∀ z, 0 ≤ W z := by
    intro z; unfold W; split_ifs with _ _ h
    · decide
    · decide
    · exact (hbounds _).1
    · decide
  have hn : ∀ z, B.toPlaneTri.adj x z → W z = 0 := by
    intro z hz
    have he : ¬ ∃ i, nbr7 B.T e i = z := fun h =>
      hfar _ hz ((adj_center_iff_nbr7' B.toSimplePlaneTri P.dy hev z).mpr h)
    have hzy : z ≠ y := fun h => P.apart (h ▸ hz)
    simp [W,(p3_ne (G := B) hz).symm,hzy,he]
  have hyw : ∀ i, W (nbr7 B.T e i) = prof7W i := by
    intro i
    have hn1 : nbr7 B.T e i ≠ x := fun h =>
      P.apart (B.toPlaneTri.adj_symm (h ▸ nbr7_adj_center' B.toSimplePlaneTri hev i))
    have ha : ∃ j, nbr7 B.T e j = nbr7 B.T e i := ⟨i,rfl⟩
    unfold W
    rw [ite_eq_right hn1,ite_eq_right (nbr7_ne_center B.toSimplePlaneTri hev i),
      dite_eq_left ha,nbr7_inj B.toSimplePlaneTri P.dy hev ha.choose_spec]
  have hup : ∀ z, z ≠ x → z ≠ y → W z ≤ 4 ∧ (2 < W z → B.toPlaneTri.adj y z) := by
    intro z hzx hzy
    unfold W; rw [ite_eq_right hzx,ite_eq_right hzy]
    split_ifs with h
    · exact ⟨(hbounds _).2,fun _ => (adj_center_iff_nbr7' B.toSimplePlaneTri P.dy hev z).mpr h⟩
    · exact ⟨by decide,by omega⟩
  refine P.uniform W 0 (by decide) hx hn hlo (fun z h k => (hup z h k).1) ?_ ?_ ?_ ?_
  · refine ⟨e,hev,?_⟩
    rw [hy,funext hyw]
    unfold P3StarValid
    decide
  · intro d h1 h2 h3 h4 h
    obtain ⟨hu,hu'⟩ := hup _ h1 h2
    obtain ⟨hv,hv'⟩ := hup _ h3 h4
    exact rim_bound B W hlo (z := y) (by omega) (hu' (by omega)) (hv' (by omega))
  · intro z hz
    by_cases h : B.toPlaneTri.adj x z
    · simp [hn _ h]
    have ht : z = nbr7 B.T e 0 := hex z hz h
    rw [ht,hyw,ite_self]
    decide
  · rw [hx,hy]; omega

theorem exists_common (P : Pair87 B x y) : ∃ z, B.toPlaneTri.adj x z ∧ B.toPlaneTri.adj y z := by
  by_contra! h
  by_cases hr : linkMass B x ≤ 1
  · exact P.far_low h hr
  exact P.far_high h (by omega)

end Pair87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThree87High -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Pair87
variable {B : PhysPlane D V} {x y : V}

def Profile (w : Fin 7 → ℤ) : Prop :=
  P3StarValid 8 w ∧ (∀ i, 0 ≤ w i ∧ w i ≤ 4) ∧
    ∀ i j, w i + w j < 2 → i = j ∨ j = i+1 ∨ j = i+6

lemma profile_w : Profile prof7W := by unfold Profile P3StarValid; decide
lemma profile_w' : Profile prof7W' := by unfold Profile P3StarValid; decide

def mirrorW (i : Fin 7) : ℤ := prof7W' (-i)
lemma profile_mirror : Profile mirrorW := by unfold Profile P3StarValid; decide

/-- The uniform value on the eight-ring can also serve as background.
When it is large, two low opposite weights would have to be adjacent. -/
lemma high (P : Pair87 B x y) {e : D} (hev : B.T.vert e = y)
    (w : Fin 7 → ℤ) (hw : Profile w) (t : ℤ) (ht : 0 ≤ t ∧ t ≤ 4)
    (hmatch : ∀ i, B.toPlaneTri.adj x (nbr7 B.T e i) → w i = t)
    (hex : ∀ z, B.deg z < 6 → ¬ B.toPlaneTri.adj x z → ∃ i, nbr7 B.T e i = z ∧ w i = 0)
    (hr : t = 0 ∨ linkMass B x = 2) : False := by
  let W : V → ℤ := fun z => if z = x then 6 + t else if z = y then 8 else
    if h : ∃ i, nbr7 B.T e i = z then w h.choose else t
  have hx : W x = 6 + t := by simp [W]
  have hy : W y = 8 := by simp [W,P.ne.symm]
  have hlo : ∀ z, 0 ≤ W z := by
    intro z; unfold W; split_ifs with _ _ h
    · omega
    · decide
    · exact (hw.2.1 _).1
    · exact ht.1
  have hn : ∀ z, B.toPlaneTri.adj x z → W z = t := by
    intro z hz
    have hzy : z ≠ y := fun h => P.apart (h ▸ hz)
    unfold W
    rw [ite_eq_right (p3_ne (G := B) hz).symm,ite_eq_right hzy]
    split_ifs with h
    · exact hmatch _ (by rw [h.choose_spec]; exact hz)
    · rfl
  have hyw : ∀ i, W (nbr7 B.T e i) = w i := by
    intro i
    have hn1 : nbr7 B.T e i ≠ x := fun h =>
      P.apart (B.toPlaneTri.adj_symm (h ▸ nbr7_adj_center' B.toSimplePlaneTri hev i))
    have ha : ∃ j, nbr7 B.T e j = nbr7 B.T e i := ⟨i,rfl⟩
    unfold W
    rw [ite_eq_right hn1,ite_eq_right (nbr7_ne_center B.toSimplePlaneTri hev i),
      dite_eq_left ha,nbr7_inj B.toSimplePlaneTri P.dy hev ha.choose_spec]
  have hup : ∀ z, z ≠ x → z ≠ y → W z ≤ 4 ∧ (t < W z → B.toPlaneTri.adj y z) := by
    intro z hzx hzy
    unfold W; rw [ite_eq_right hzx,ite_eq_right hzy]
    split_ifs with h
    · exact ⟨(hw.2.1 _).2,fun _ => (adj_center_iff_nbr7' B.toSimplePlaneTri P.dy hev z).mpr h⟩
    · exact ⟨ht.2,by omega⟩
  have low : ∀ z, W z < t → ∃ i, nbr7 B.T e i = z := by
    intro z hz; by_contra h
    unfold W at hz; rw [dite_eq_right h] at hz; split_ifs at hz <;> omega
  refine P.uniform W t ht hx hn hlo (fun z h k => (hup z h k).1) ?_ ?_ ?_ ?_
  · refine ⟨e,hev,?_⟩
    rw [hy,funext hyw]; exact hw.1
  · intro d h1 h2 h3 h4 h
    obtain ⟨hu,hu'⟩ := hup _ h1 h2
    obtain ⟨hv,hv'⟩ := hup _ h3 h4
    by_cases ht2 : t ≤ 2
    · exact rim_bound B W hlo (z := y) (by omega) (hu' (by omega)) (hv' (by omega))
    by_contra! hlt
    have hL := hlo (B.toPlaneTri.oppLeft d)
    have hR := hlo (B.toPlaneTri.oppRight d)
    obtain ⟨i,hi⟩ := low (B.toPlaneTri.oppLeft d) (by omega)
    obtain ⟨j,hj⟩ := low (B.toPlaneTri.oppRight d) (by omega)
    rw [← hi,← hj,hyw,hyw] at hlt
    rcases hw.2.2 i j hlt with heq | hadj
    · exact B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four d (by rw [← hi,← hj,heq])
    · apply B.toSimplePlaneTri.not_adj_oppLeft_oppRight B.deg_ge_four d
      rw [← hi,← hj,nbr7_adj_iff B.toSimplePlaneTri P.dy hev]
      exact hadj
  · intro z hz
    by_cases h : B.toPlaneTri.adj x z
    · rw [ite_eq_left h,hn _ h]
    obtain ⟨i,hi,hw0⟩ := hex z hz h
    rw [ite_eq_right h,← hi,hyw,hw0]
  · rw [hx,hy]
    rcases hr with hr | hr
    · rw [hr]; norm_num
    · rw [hr]; norm_num; omega


/-- If no common neighbor has degree four, then all common neighbors lie on
a single edge of the seven-ring. -/
lemma common_indices (P : Pair87 B x y) (h4 : ∀ z, B.deg z = 4 →
    ¬ (B.toPlaneTri.adj x z ∧ B.toPlaneTri.adj y z)) {e : D} (he : B.T.vert e = y) :
    ∃ i j : Fin 7, B.toPlaneTri.adj x (nbr7 B.T e i) ∧ B.toPlaneTri.adj x (nbr7 B.T e j) ∧
      (i = j ∨ j = i+1 ∨ j = i+6) ∧
      ∀ k, B.toPlaneTri.adj x (nbr7 B.T e k) → k = i ∨ k = j := by
  obtain ⟨u,hu,hv⟩ := P.exists_common
  obtain ⟨i,rfl⟩ := (adj_center_iff_nbr7' B.toSimplePlaneTri P.dy he _).mp hv
  have hadj : ∀ k l, B.toPlaneTri.adj x (nbr7 B.T e k) → B.toPlaneTri.adj x (nbr7 B.T e l) →
      k ≠ l → l = k+1 ∨ l = k+6 := by
    intro k l hk hl hn
    exact (nbr7_adj_iff B.toSimplePlaneTri P.dy he k l).mp
      (p3_common_link (G := B) P.ne P.apart hk (nbr7_adj_center' B.toSimplePlaneTri he k)
        hl (nbr7_adj_center' B.toSimplePlaneTri he l)
        (fun h => hn (nbr7_inj B.toSimplePlaneTri P.dy he h)) h4)
  by_cases h : ∃ j, B.toPlaneTri.adj x (nbr7 B.T e j) ∧ i ≠ j
  · obtain ⟨j,hj,hij⟩ := h
    have hi := hadj i j hu hj hij
    refine ⟨i,j,hu,hj,Or.inr hi,?_⟩
    intro k hk
    by_contra! hne
    have h1 := hadj i k hu hk hne.1.symm
    have h2 := hadj j k hj hk hne.2.symm
    exact (by decide : ∀ a b c : Fin 7, b = a+1 ∨ b = a+6 → c = a+1 ∨ c = a+6 →
      c = b+1 ∨ c = b+6 → False) i j k hi h1 h2
  · exact ⟨i,i,hu,hu,Or.inl rfl,fun k hk => Or.inl
      (Classical.byContradiction fun hne => h ⟨k,hk,Ne.symm hne⟩)⟩

lemma exclusive_forced (P : Pair87 B x y) (h4 : ∀ z, B.deg z = 4 →
    ¬ (B.toPlaneTri.adj x z ∧ B.toPlaneTri.adj y z)) :
    ∃ z, B.deg z < 6 ∧ ¬ B.toPlaneTri.adj x z := by
  by_contra h
  obtain ⟨z,hxz,e,hev,heh⟩ := P.exists_common
  obtain ⟨i,j,_,_,hij,hall⟩ := P.common_indices h4 hev
  have h0 := hall 0 (by change B.toPlaneTri.adj x (B.T.head e); rwa [heh])
  have hor : (prof7W' i = 0 ∧ prof7W' j = 0) ∨ (mirrorW i = 0 ∧ mirrorW j = 0) :=
    (by decide : ∀ i j : Fin 7, i = j ∨ j = i+1 ∨ j = i+6 → 0 = i ∨ 0 = j →
      (prof7W' i = 0 ∧ prof7W' j = 0) ∨ (mirrorW i = 0 ∧ mirrorW j = 0)) i j hij h0
  have aux : ∀ w, Profile w → w i = 0 ∧ w j = 0 → False := by
    intro w hw hz
    apply P.high hev w hw 0 (by decide) _ (fun u hu hn => (h ⟨u,hu,hn⟩).elim) (Or.inl rfl)
    intro k hk
    rcases hall k hk with rfl | rfl
    · exact hz.1
    · exact hz.2
  exact hor.elim (aux _ profile_w') (aux _ profile_mirror)

/-- High mass without a four-valent common neighbor forces an exclusive
negative and a common edge, with the former next to one end of that edge. -/
theorem high_reduction (P : Pair87 B x y) (hr : 2 ≤ linkMass B x)
    (h4 : ∀ z, B.deg z = 4 → ¬ (B.toPlaneTri.adj x z ∧ B.toPlaneTri.adj y z)) :
    linkMass B x = 2 ∧ ∃ e : D, B.T.vert e = y ∧ B.deg (B.T.head e) = 5 ∧
      ¬ B.toPlaneTri.adj x (B.T.head e) ∧
      ((∀ i, B.toPlaneTri.adj x (nbr7 B.T e i) ↔ i = 1 ∨ i = 2) ∨
       (∀ i, B.toPlaneTri.adj x (nbr7 B.T e i) ↔ i = 5 ∨ i = 6)) := by
  obtain ⟨z,hz,hxz⟩ := P.exclusive_forced h4
  let g : V → ℕ := fun z => if B.toPlaneTri.adj x z then 0 else B.toPlaneTri.negExc z
  have hs : linkMass B x + ∑ u ∈ B.suppV, g u = 3 := by
    rw [← P.hp, B.toPlaneTri.totalP_eq_totalN]
    unfold linkMass PlaneTri.totalN
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold g; split_ifs <;> omega
  have hb := Finset.sum_le_sum_of_subset (f := g)
    (show ({z} : Finset V) ⊆ B.suppV from Finset.singleton_subset_iff.mpr
      (mem_suppV_of_ne6 B.toPlaneTri (by omega)))
  rw [Finset.sum_singleton] at hb
  have hg : g z = 6 - B.deg z := by simp [g,hxz,PlaneTri.negExc]
  have h2 : linkMass B x = 2 := by omega
  obtain ⟨e,he,hex⟩ := P.mass_exclusive hr
  have hez := hex z hz hxz
  refine ⟨h2,e,he,by rw [← hez]; omega,by rwa [← hez],?_⟩
  obtain ⟨i,j,hi,hj,hij,hall⟩ := P.common_indices h4 he
  have avoid : ∀ k, B.toPlaneTri.adj x (nbr7 B.T e k) → k ≠ 0 := by
    rintro k hk rfl
    exact hxz (by rw [hez]; exact hk)
  have aux : ∀ w, Profile w → w 0 = 0 → w i ≠ w j := by
    intro w hw h0 heq
    refine P.high he w hw (w i) (hw.2.1 i) ?_ ?_ (Or.inr h2)
    · intro k hk
      rcases hall k hk with h | h
      · rw [h]
      · rw [h, heq]
    · exact fun u hu hn => ⟨0,(hex u hu hn).symm,h0⟩
  have nw := aux _ profile_w (by decide)
  have nw' := aux _ profile_w' (by decide)
  have nm := aux _ profile_mirror (by decide)
  have hc : ∀ k, B.toPlaneTri.adj x (nbr7 B.T e k) ↔ k = i ∨ k = j := by
    intro k
    refine ⟨hall k,?_⟩
    rintro (rfl | rfl)
    · exact hi
    · exact hj
  simp only [hc]
  have ha : i ≠ 0 := avoid i hi
  have hb' : j ≠ 0 := avoid j hj
  have pair : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) :=
    (by decide : ∀ i j : Fin 7, i ≠ 0 → j ≠ 0 → (i = j ∨ j = i+1 ∨ j = i+6) →
      prof7W i ≠ prof7W j → prof7W' i ≠ prof7W' j → mirrorW i ≠ mirrorW j →
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5)) i j ha hb' hij nw nw' nm
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

end Pair87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThree87Four -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Pair87
variable {B : PhysPlane D V} {x y : V}

/-- Three common neighbors in a path force degree four at the middle. -/
private lemma middle_four {m z u l r : V}
    (hmz : m ≠ z) (hna : ¬ B.toPlaneTri.adj m z) (hlr : l ≠ r)
    (hu : B.toPlaneTri.adj m u) (hu' : B.toPlaneTri.adj z u)
    (hl : B.toPlaneTri.adj m l) (hl' : B.toPlaneTri.adj z l)
    (hr : B.toPlaneTri.adj m r) (hr' : B.toPlaneTri.adj z r)
    (hul : B.toPlaneTri.adj u l) (hur : B.toPlaneTri.adj u r) : B.deg u = 4 := by
  obtain ⟨N,hN⟩ := exists_nbr_finset' B m
  let S := N.filter (B.toPlaneTri.adj z)
  have hs : ∀ w, w ∈ S ↔ B.toPlaneTri.adj m w ∧ B.toPlaneTri.adj z w :=
    fun w => by simp [S,hN]
  have sub : ({u,l,r} : Finset V) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rw [hs]
    rcases hw with rfl | rfl | rfl
    · exact ⟨hu,hu'⟩
    · exact ⟨hl,hl'⟩
    · exact ⟨hr,hr'⟩
  have hcard : ({u,l,r} : Finset V).card = 3 := by
    simp [p3_ne (G := B) hul,p3_ne (G := B) hur,hlr]
  obtain ⟨hmax,_,hp⟩ := B.lemma_common_neighbors hmz hna S hs
  have := Finset.card_le_card sub
  obtain ⟨a,b,c,he,_,_,hac,hb,_,_,hna'⟩ := hp (by omega)
  have hS := Finset.eq_of_subset_of_card_le sub (by omega)
  have link : ∀ w ∈ S, u ≠ w → B.toPlaneTri.adj u w := by
    intro w hw hn
    simp only [← hS,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (hn rfl).elim
    · exact hul
    · exact hur
  have hmem : u ∈ S := (hs _).mpr ⟨hu,hu'⟩
  simp only [he,Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with ha | ha | ha
  · subst u; exact (hna' (link c (by simp [he]) hac)).elim
  · rwa [ha]
  · subst u; exact (hna' (B.toPlaneTri.adj_symm (link a (by simp [he]) hac.symm))).elim

theorem no_common_four (P : Pair87 B x y) (m : V) (hm : B.deg m = 4) :
    ¬ (B.toPlaneTri.adj x m ∧ B.toPlaneTri.adj y m) := by
  rintro ⟨hxm,hym⟩
  have hs : ∀ {u v}, B.toPlaneTri.adj u v → B.toPlaneTri.adj v u := fun h => B.toPlaneTri.adj_symm h
  let S := fun u => u = x ∨ u = y
  let W : V → ℤ := fun u => if S u then 6 else if u = m then -2 else
    if B.toPlaneTri.adj m u then 0 else 2
  have hx := P.dx
  have hy := P.dy
  have nx := p3_ne (G := B) hxm
  have ny := p3_ne (G := B) hym
  have wx : W x = 6 := by simp [W,S]
  have wy : W y = 6 := by simp [W,S]
  have wm : W m = -2 := by simp [W,S,nx.symm,ny.symm]
  have lo : ∀ u, -2 ≤ W u ∧ W u ≤ 6 := by
    intro u; unfold W; split_ifs <;> omega
  have nn : ∀ u, u ≠ m → 0 ≤ W u := by
    intro u h; unfold W; rw [ite_eq_right h]; split_ifs <;> omega
  have away : ∀ u, ¬ S u → W u ≤ 2 := by
    intro u h; unfold W; rw [ite_eq_right h]; split_ifs <;> omega
  have independent : ∀ u v, S u → B.toPlaneTri.adj u v → ¬ S v := by
    rintro u v (rfl | rfl) h (rfl | rfl)
    · exact p3_ne (G := B) h rfl
    · exact P.apart h
    · exact P.apart (hs h)
    · exact p3_ne (G := B) h rfl
  have large : ∀ u, u ≠ m → ¬ B.toPlaneTri.adj m u → 2 ≤ W u := by
    intro u h h'
    unfold W; rw [ite_eq_right h,ite_eq_right h']; split_ifs <;> omega
  have radial : ∀ u z l r, S u → B.toPlaneTri.adj u z →
      B.toPlaneTri.adj u l → B.toPlaneTri.adj u r →
      B.toPlaneTri.adj z l → B.toPlaneTri.adj z r →
      l ≠ r → ¬ B.toPlaneTri.adj l r → W u + W z - W l - W r ≤ 6 := by
    intro u z l r hu huz hul hur hzl hzr hlr hna
    have hmu : B.toPlaneTri.adj m u := by rcases hu with rfl | rfl; exact hs hxm; exact hs hym
    have du : B.deg u ≠ 4 := by rcases hu with rfl | rfl <;> omega
    have uz := independent _ _ hu huz
    have wz := away _ uz
    have wu := (lo u).2
    have zero : B.toPlaneTri.adj z m → W z = 0 := by
      intro h; simp [W,uz,p3_ne (G := B) h,hs h]
    by_cases hl : l = m
    · subst l; have := large r hlr.symm hna; rw [zero hzl]; omega
    by_cases hr : r = m
    · subst r; have := large l hlr (hna ∘ hs); rw [zero hzr]; omega
    have := nn l hl
    have := nn r hr
    by_cases hz : z = m
    · rw [hz]; omega
    by_cases hmz : B.toPlaneTri.adj m z
    · rw [zero (hs hmz)]; omega
    by_cases hml : B.toPlaneTri.adj m l
    · by_cases hmr : B.toPlaneTri.adj m r
      · exact (du (middle_four (B := B) (Ne.symm hz) hmz hlr hmu (hs huz) hml hzl hmr hzr hul hur)).elim
      have := large _ hr hmr; omega
    have := large _ hl hml; omega
  apply p3_star_contra B W (fun _ => False) (fun _ h => h.elim)
  · intro e _ _
    have := lo (B.toPlaneTri.oppLeft e)
    have := lo (B.T.vert e)
    have := lo (B.T.head e)
    by_cases h : S (B.T.vert e)
    · have := away (B.T.head e) (independent _ _ h ⟨e,rfl,rfl⟩); omega
    have := away _ h; omega
  · intro e _ _
    have hz : B.toPlaneTri.adj (B.T.vert e) (B.T.head e) := ⟨e,rfl,rfl⟩
    have hl := B.toPlaneTri.adj_vert_oppLeft e
    have hr := B.toPlaneTri.adj_vert_oppRight e
    have hl' := B.toPlaneTri.adj_head_oppLeft e
    have hr' := B.toPlaneTri.adj_head_oppRight e
    have hn := B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four e
    have hn' := B.toSimplePlaneTri.not_adj_oppLeft_oppRight B.deg_ge_four e
    by_cases h : S (B.T.vert e)
    · exact radial _ _ _ _ h hz hl hr hl' hr' hn hn'
    by_cases k : S (B.T.head e)
    · rw [add_comm]; exact radial _ _ _ _ k (hs hz) hl' hr' hl hr hn hn'
    have := away _ h
    have := away _ k
    have := lo (B.toPlaneTri.oppLeft e)
    have := lo (B.toPlaneTri.oppRight e)
    by_cases he : B.toPlaneTri.oppLeft e = m
    · have := nn _ (show B.toPlaneTri.oppRight e ≠ m from fun h => hn (he.trans h.symm))
      omega
    have := nn _ he; omega
  · intro u hu _
    obtain ⟨e,hev,hep,hen,_⟩ := B.wall_three_sectors u hu
    have hne : B.wNext u ≠ B.wPrev u := fun h =>
      B.rotV_inj_lt e 3 (by decide) (by have := B.deg_ge_four (B.T.vert e); omega)
        (B.no_parallel _ _ (by simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,B.T.vert_rotV])
          (hen.trans (h.trans hep.symm)))
    have := lo u
    have := lo (B.wPrev u)
    have := lo (B.wNext u)
    by_cases h : B.wNext u = m
    · have := nn _ (show B.wPrev u ≠ m from fun he => hne (h.trans he.symm)); omega
    have := nn _ h; omega
  · rw [← B.toPlaneTri.sigma_add_const _ (-2)]
    unfold PlaneTri.sigma
    have sub : ({x,y,m} : Finset V) ⊆ B.suppV := by
      intro z hz; apply mem_suppV_of_ne6 B.toPlaneTri
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz <;> rw [hz] <;> omega
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub ?_)
    · rw [Finset.sum_insert (by simp [P.ne,nx]), Finset.sum_pair ny]
      norm_num [wx,wy,wm,PlaneTri.defc,hx,hy,hm]
    · intro z _ hz
      have hn : ¬ S z := by
        intro h; apply hz; rcases h with h | h <;> simp [h]
      have hd : B.deg z ≤ 6 := by
        by_contra! h
        have hp := B.mem_posVerts_iff.mpr h
        exact hn (by simpa only [P.pos,Finset.mem_insert,Finset.mem_singleton] using hp)
      have hw : (W z : ℝ) ≤ 2 := by exact_mod_cast away _ hn
      have hdef : B.toPlaneTri.defc z ≤ 0 := by unfold PlaneTri.defc; omega
      exact mul_nonneg_of_nonpos_of_nonpos (by dsimp only; linarith) (by exact_mod_cast hdef)

end Pair87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThree87Low -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Pair87
variable {B : PhysPlane D V} {x y : V}

/-- The only obstruction to the uniform assignment at low link mass is a
spoke from y to the shared link with two negative, exclusive opposites. -/
theorem low_reduction (P : Pair87 B x y) (hr : linkMass B x ≤ 1) :
    ∃ e, B.T.vert e = y ∧ B.toPlaneTri.adj x (B.T.head e) ∧
      B.deg (B.T.head e) ≥ 5 ∧
      (B.deg (B.toPlaneTri.oppLeft e) < 6 ∧ ¬ B.toPlaneTri.adj x (B.toPlaneTri.oppLeft e)) ∧
      (B.deg (B.toPlaneTri.oppRight e) < 6 ∧ ¬ B.toPlaneTri.adj x (B.toPlaneTri.oppRight e)) := by
  by_contra hbad
  let W : V → ℤ := fun z => if z = x then 10 else if z = y ∨ B.toPlaneTri.adj x z then 4
    else if B.deg z < 6 then 0 else 2
  have hx : W x = 10 := by simp [W]
  have hy : W y = 4 := by simp [W,P.ne.symm]
  have hlo : ∀ z, 0 ≤ W z := by intro z; unfold W; split_ifs <;> omega
  have hring : ∀ z, B.toPlaneTri.adj x z → W z = 4 := by
    intro z hz
    simp [W,hz,(p3_ne (G := B) hz).symm]
  have high : ∀ z, z ≠ x → z ≠ y → W z ≤ 4 ∧ (2 < W z → B.toPlaneTri.adj x z) := by
    intro z hzx hzy
    simp only [W,hzx,hzy,false_or,ite_false]
    split_ifs with h
    · exact ⟨by decide,fun _ => h⟩
    · exact ⟨by decide,by omega⟩
    · exact ⟨by decide,by omega⟩
  have low : ∀ z, W z < 2 → B.deg z < 6 ∧ ¬ B.toPlaneTri.adj x z := by
    intro z hz
    unfold W at hz
    split_ifs at hz with h1 h2 h3 <;> first | omega | exact ⟨h3,fun h => h2 (Or.inr h)⟩
  have spoke : ∀ d, B.T.vert d = y →
      4 + W (B.T.head d) - W (B.toPlaneTri.oppLeft d) - W (B.toPlaneTri.oppRight d) ≤ 6 := by
    intro d hd
    have hyz := show B.toPlaneTri.adj y (B.T.head d) from ⟨d,hd,rfl⟩
    have nz : B.T.head d ≠ x := fun h => P.apart (B.toPlaneTri.adj_symm (h ▸ hyz))
    obtain ⟨hu, hu'⟩ := high _ nz (p3_ne (G := B) hyz).symm
    have := hlo (B.toPlaneTri.oppLeft d)
    have := hlo (B.toPlaneTri.oppRight d)
    by_contra! hgt
    have ha := hu' (by omega)
    have h5 : 5 ≤ B.deg (B.T.head d) := by
      have := B.deg_ge_four (B.T.head d)
      have h4 : B.deg (B.T.head d) ≠ 4 := fun h => P.no_common_four _ h ⟨ha,hyz⟩
      omega
    exact hbad ⟨d,hd,ha,h5,low _ (by omega),low _ (by omega)⟩
  refine P.uniform W 4 (by decide) hx hring hlo (fun z h k => (high z h k).1) ?_ ?_ ?_ ?_
  · obtain ⟨e,he⟩ := B.exists_dart y
    refine ⟨e,he,?_⟩
    rw [hy]
    have hw : ∀ i, 0 ≤ W (nbr7 B.T e i) ∧ W (nbr7 B.T e i) ≤ 4 := by
      intro i
      have hz := nbr7_adj_center' B.toSimplePlaneTri he i
      have n : nbr7 B.T e i ≠ x := fun h => P.apart (B.toPlaneTri.adj_symm (h ▸ hz))
      exact ⟨hlo _, (high _ n (p3_ne (G := B) hz).symm).1⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      have := hw i
      have := hw (i+6)
      dsimp only
      omega
    · intro i
      have := spoke (B.T.rotVInv^[i.val] e) (by rw [vert_rotVInv_iter,he])
      rw [oppLeft_eq_nbr7 B.toSimplePlaneTri P.dy he i,
          oppRight_eq_nbr7 B.toSimplePlaneTri P.dy he i] at this
      exact this
    · intro i
      have := hw i
      have := hw (i+3)
      dsimp only
      omega
  · intro e h1 h2 h3 h4 h
    obtain ⟨hu,hu'⟩ := high _ h1 h2
    obtain ⟨hv,hv'⟩ := high _ h3 h4
    exact rim_bound B W hlo (z := x) (by omega) (hu' (by omega)) (hv' (by omega))
  · intro z hz
    have h1 : z ≠ x := fun h => by rw [h,P.dx] at hz; omega
    have h2 : z ≠ y := fun h => by rw [h,P.dy] at hz; omega
    simp [W,h1,h2,hz]
  · omega

end Pair87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThreeFlip -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


/-- Flip with a regular or negative endpoint allowed. The degree bookkeeping
is separate from the excess identity so either orientation can be used. -/
lemma flip_ge_five (G : HomotopyDiskPlane D V) (G_p : PhysPlane D V)
    (hG : G.toPlaneTri = G_p.toPlaneTri) {d : D}
    (hd : 5 ≤ G_p.deg (G_p.T.vert d) ∧ 5 ≤ G_p.deg (G_p.T.head d)) :
    ∃ G' : HomotopyDiskPlane D V,
      (∀ v : V, 4 ≤ G'.deg v) ∧
      (∀ v : V, (G'.deg v : ℤ) = (G_p.deg v : ℤ) -
        (if v = G_p.T.vert d ∨ v = G_p.T.head d then 1 else 0) +
        (if v = G_p.toPlaneTri.oppLeft d ∨ v = G_p.toPlaneTri.oppRight d then 1 else 0)) ∧
      (∀ e : D, e ∉ dartDia G_p.T d →
        G'.T.twin e = G_p.T.twin e ∧ G'.T.nextF e = G_p.T.nextF e ∧
        G'.T.prevF e = G_p.T.prevF e ∧ G'.T.vert e = G_p.T.vert e ∧
        G'.T.head e = G_p.T.head e) ∧
      (∀ x y : V, (x ≠ G_p.T.vert d ∨ y ≠ G_p.T.head d) →
        (x ≠ G_p.T.head d ∨ y ≠ G_p.T.vert d) →
        G_p.toPlaneTri.adj x y → G'.toPlaneTri.adj x y) ∧
      (∀ x y : V, (x ≠ G_p.toPlaneTri.oppLeft d ∨ y ≠ G_p.toPlaneTri.oppRight d) →
        (x ≠ G_p.toPlaneTri.oppRight d ∨ y ≠ G_p.toPlaneTri.oppLeft d) →
        ¬ G_p.toPlaneTri.adj x y → ¬ G'.toPlaneTri.adj x y) ∧
      (∀ e : D, G'.T.twin e = G_p.T.twin e) ∧
      (∀ e : D, G'.T.vert e =
        if e = d then G_p.toPlaneTri.oppRight d
        else if e = G_p.T.twin d then G_p.toPlaneTri.oppLeft d
        else G_p.T.vert e) := by
  have hdeg4 : ∀ v : V, 4 ≤ G_p.deg v := G_p.deg_ge_four
  have hT : G.T = G_p.T := congrArg PlaneTri.T hG
  have hdeg_eq : ∀ v : V, G.deg v = G_p.deg v := fun v => congrFun (congrArg PlaneTri.deg hG) v
  have nvl := p3_ne (G := G_p) (G_p.toPlaneTri.adj_vert_oppLeft d)
  have nvr := p3_ne (G := G_p) (G_p.toPlaneTri.adj_vert_oppRight d)
  have nhl := p3_ne (G := G_p) (G_p.toPlaneTri.adj_head_oppLeft d)
  have nhr := p3_ne (G := G_p) (G_p.toPlaneTri.adj_head_oppRight d)
  have hdisj : G.T.twin d ≠ G.T.nextF d ∧ G.T.twin d ≠ G.T.prevF d := by
    rw [hT]; refine ⟨fun h => ?_, fun h => ?_⟩
    · have hv := congrArg G_p.T.head h
      have hh1 : G_p.T.head (G_p.T.twin d) = G_p.T.vert d := by
        unfold DartTri.head; rw [G_p.T.twin_invol]
      have hh2 : G_p.T.head (G_p.T.nextF d) = G_p.toPlaneTri.oppLeft d := by
        unfold DartTri.head PlaneTri.oppLeft; rw [← G_p.T.vert_nextF]; rfl
      rw [hh1, hh2] at hv; exact nvl hv
    · have hv := congrArg G_p.T.vert h
      change G_p.T.head d = G_p.toPlaneTri.oppLeft d at hv; exact nhl hv
  have hneLR : G_p.toPlaneTri.oppLeft d ≠ G_p.toPlaneTri.oppRight d :=
    G_p.toSimplePlaneTri.oppLeft_ne_oppRight hdeg4 d
  have hXY : G.T.vert d ≠ G.T.head d := by rw [hT]; exact G_p.no_loop d
  have hXU : G.T.vert d ≠ G.T.vert (G.T.prevF d) := by
    rw [hT]; intro h; change G_p.T.vert d = G_p.toPlaneTri.oppLeft d at h; exact nvl h
  have hXV : G.T.vert d ≠ G.T.vert (G.T.prevF (G.T.twin d)) := by
    rw [hT]; intro h; change G_p.T.vert d = G_p.toPlaneTri.oppRight d at h; exact nvr h
  have hYU : G.T.head d ≠ G.T.vert (G.T.prevF d) := by
    rw [hT]; intro h; change G_p.T.head d = G_p.toPlaneTri.oppLeft d at h; exact nhl h
  have hYV : G.T.head d ≠ G.T.vert (G.T.prevF (G.T.twin d)) := by
    rw [hT]; intro h; change G_p.T.head d = G_p.toPlaneTri.oppRight d at h; exact nhr h
  have hUV : G.T.vert (G.T.prevF d) ≠ G.T.vert (G.T.prevF (G.T.twin d)) := by rw [hT]; exact hneLR
  let G' := G.flip d hdisj hXY hXU hXV hYU hYV hUV
  have hG'_twin : ∀ e : D, G'.T.twin e = G_p.T.twin e := fun e => by
    change G.T.twin e = G_p.T.twin e; rw [hT]
  have hG'_vert : ∀ e : D, G'.T.vert e =
      if e = d then G_p.toPlaneTri.oppRight d
      else if e = G_p.T.twin d then G_p.toPlaneTri.oppLeft d
      else G_p.T.vert e := fun e => by
    change (G.T.flip d hdisj).vert e = _
    rw [flip_vert_eq G.T d hdisj e, hT]; rfl
  have hG'_head : ∀ e : D, G'.T.head e =
      if G_p.T.twin e = d then G_p.toPlaneTri.oppRight d
      else if e = d then G_p.toPlaneTri.oppLeft d
      else G_p.T.head e := fun e => by
    unfold DartTri.head; rw [hG'_twin e, hG'_vert (G_p.T.twin e)]
    by_cases h1 : G_p.T.twin e = d
    · simp [h1]
    · by_cases h2 : e = d
      · subst h2; simp [h1]
      · have hne : G_p.T.twin e ≠ G_p.T.twin d := fun h => h2 (by rw [← G_p.T.twin_invol e, h, G_p.T.twin_invol])
        simp [h1, h2, hne]
  have hG'_deg : ∀ v : V, (G'.deg v : ℤ) = (G_p.deg v : ℤ) -
      (if v = G_p.T.vert d ∨ v = G_p.T.head d then 1 else 0) +
      (if v = G_p.toPlaneTri.oppLeft d ∨ v = G_p.toPlaneTri.oppRight d then 1 else 0) := by
    intro v
    change ((if v = G.T.vert d then G.deg (G.T.vert d) - 1
      else if v = G.T.head d then G.deg (G.T.head d) - 1
      else if v = G.toPlaneTri.oppLeft d then G.deg (G.toPlaneTri.oppLeft d) + 1
      else if v = G.toPlaneTri.oppRight d then G.deg (G.toPlaneTri.oppRight d) + 1
      else G.deg v : ℕ) : ℤ) = _
    have hoL : G.toPlaneTri.oppLeft d = G_p.toPlaneTri.oppLeft d := by rw [hG]
    have hoR : G.toPlaneTri.oppRight d = G_p.toPlaneTri.oppRight d := by rw [hG]
    rw [hT, hoL, hoR, hdeg_eq, hdeg_eq, hdeg_eq, hdeg_eq, hdeg_eq]
    have hv := hd.1
    have hh := hd.2
    by_cases h1 : v = G_p.T.vert d
    · subst h1
      have hnL : G_p.T.vert d ≠ G_p.toPlaneTri.oppLeft d := fun h => by exact nvl h
      have hnR : G_p.T.vert d ≠ G_p.toPlaneTri.oppRight d := fun h => by exact nvr h
      simp [hnL, hnR]; omega
    by_cases h2 : v = G_p.T.head d
    · subst h2
      have hnL : G_p.T.head d ≠ G_p.toPlaneTri.oppLeft d := fun h => by exact nhl h
      have hnR : G_p.T.head d ≠ G_p.toPlaneTri.oppRight d := fun h => by exact nhr h
      simp [h1, hnL, hnR]; omega
    by_cases h3 : v = G_p.toPlaneTri.oppLeft d
    · subst h3; simp [h1, h2]
    by_cases h4 : v = G_p.toPlaneTri.oppRight d
    · subst h4; simp [h1, h2, h3]
    · simp [h1, h2, h3, h4]
  refine ⟨G', ?_, hG'_deg, ?_, ?_, ?_, hG'_twin, hG'_vert⟩
  · intro v; have h := hG'_deg v; have h4 := hdeg4 v
    by_cases hv1 : v = G_p.T.vert d
    · rw [hv1] at h ⊢; have := hd.1; split_ifs at h <;> omega
    by_cases hv2 : v = G_p.T.head d
    · rw [hv2] at h ⊢; have := hd.2; split_ifs at h <;> omega
    · simp only [hv1, hv2, or_self, ite_false, sub_zero] at h; split_ifs at h <;> omega
  · intro e he
    have he' : e ∉ dartDia G.T d := by rwa [hT]
    have hfo := flip_outside_eq G.T d hdisj he'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change G.T.twin e = G_p.T.twin e; rw [hT]
    · change (G.T.flip d hdisj).nextF e = G_p.T.nextF e; rw [hfo.2.1, hT]
    · change (G.T.flip d hdisj).prevF e = G_p.T.prevF e; rw [hfo.2.2.1, hT]
    · change (G.T.flip d hdisj).vert e = G_p.T.vert e; rw [hfo.2.2.2.1, hT]
    · unfold DartTri.head; rw [hG'_twin e, hG'_vert (G_p.T.twin e)]
      have hne1 : G_p.T.twin e ≠ d := fun h => he (by
        have := congrArg G_p.T.twin h; rw [G_p.T.twin_invol] at this
        rw [this]; simp [dartDia])
      have hne2 : G_p.T.twin e ≠ G_p.T.twin d := fun h => he (by
        have := congrArg G_p.T.twin h; rw [G_p.T.twin_invol, G_p.T.twin_invol] at this
        rw [this]; simp [dartDia])
      simp [hne1, hne2]
  · intro x y h1 h2 ⟨e, hev, heh⟩
    have hne1 : e ≠ d := by
      intro h; rw [h] at hev heh
      rcases h1 with h1 | h1
      · exact h1 hev.symm
      · exact h1 heh.symm
    have hne2 : e ≠ G_p.T.twin d := by
      intro h; rw [h] at hev heh
      have htv : G_p.T.vert (G_p.T.twin d) = G_p.T.head d := rfl
      have hth : G_p.T.head (G_p.T.twin d) = G_p.T.vert d := by unfold DartTri.head; rw [G_p.T.twin_invol]
      rcases h2 with h2 | h2
      · exact h2 (hev.symm.trans htv)
      · exact h2 (heh.symm.trans hth)
    have htw_ne : G_p.T.twin e ≠ d := fun h => hne2 (by rw [← G_p.T.twin_invol e, h])
    refine ⟨e, ?_, ?_⟩
    · rw [hG'_vert e]; simp [hne1, hne2, hev]
    · rw [hG'_head e]; simp [htw_ne, hne1, heh]
  · intro x y h1 h2 hno ⟨e, hev, heh⟩
    by_cases he1 : e = d
    · have hv1 := hG'_vert d; have hh1 := hG'_head d
      rw [he1] at hev heh; rw [hv1] at hev; rw [hh1] at heh
      have htw : G_p.T.twin d ≠ d := G_p.T.twin_ne d
      simp [htw] at hev heh
      rcases h2 with h | h
      · exact h hev.symm
      · exact h heh.symm
    by_cases he2 : e = G_p.T.twin d
    · have hv2 := hG'_vert (G_p.T.twin d); have hh2 := hG'_head (G_p.T.twin d)
      rw [he2] at hev heh; rw [hv2] at hev; rw [hh2] at heh
      have htw : G_p.T.twin d ≠ d := G_p.T.twin_ne d
      have hti : G_p.T.twin (G_p.T.twin d) = d := G_p.T.twin_invol d
      simp [htw, hti] at hev heh
      rcases h1 with h | h
      · exact h hev.symm
      · exact h heh.symm
    · have htw_ne : G_p.T.twin e ≠ d := fun h => he2 (by rw [← G_p.T.twin_invol e, h])
      rw [hG'_vert e] at hev; simp [he1, he2] at hev
      rw [hG'_head e] at heh; simp [htw_ne, he1] at heh
      exact hno ⟨e, hev, heh⟩


private lemma p3_sum_pos (T : PlaneTri D V) (S : Finset V) (h : T.suppV ⊆ S) :
    ∑ z ∈ S, T.posExc z = T.totalP := by
  symm
  exact Finset.sum_subset h fun z _ hn => by
    unfold PlaneTri.posExc
    rw [T.deg_eq_six_of_notMem z hn,Nat.sub_self]

lemma flip_excess (B : PhysPlane D V) (H : PlaneTri D V) {d : D}
    (h : ∀ z, (H.deg z : ℤ) = (B.deg z : ℤ) -
      (if z = B.T.vert d ∨ z = B.T.head d then 1 else 0) +
      (if z = B.toPlaneTri.oppLeft d ∨ z = B.toPlaneTri.oppRight d then 1 else 0)) :
    H.totalP + (if 6 < B.deg (B.T.vert d) then 1 else 0) +
        (if 6 < B.deg (B.T.head d) then 1 else 0) =
      B.toPlaneTri.totalP + (if 6 ≤ B.deg (B.toPlaneTri.oppLeft d) then 1 else 0) +
        (if 6 ≤ B.deg (B.toPlaneTri.oppRight d) then 1 else 0) := by
  let a := B.T.vert d
  let b := B.T.head d
  let l := B.toPlaneTri.oppLeft d
  let r := B.toPlaneTri.oppRight d
  let S := H.suppV ∪ B.suppV ∪ {a,b,l,r}
  have ab : a ≠ b := B.no_loop d
  have al : a ≠ l := p3_ne (G := B) (B.toPlaneTri.adj_vert_oppLeft d)
  have ar : a ≠ r := p3_ne (G := B) (B.toPlaneTri.adj_vert_oppRight d)
  have bl : b ≠ l := p3_ne (G := B) (B.toPlaneTri.adj_head_oppLeft d)
  have br : b ≠ r := p3_ne (G := B) (B.toPlaneTri.adj_head_oppRight d)
  have lr : l ≠ r := B.toSimplePlaneTri.oppLeft_ne_oppRight B.deg_ge_four d
  have heq : ∀ z, H.posExc z + (if z = a then (if 6 < B.deg a then 1 else 0) else 0) +
        (if z = b then (if 6 < B.deg b then 1 else 0) else 0) =
      B.toPlaneTri.posExc z + (if z = l then (if 6 ≤ B.deg l then 1 else 0) else 0) +
        (if z = r then (if 6 ≤ B.deg r then 1 else 0) else 0) := by
    intro z
    have hz : (H.deg z : ℤ) = (B.deg z : ℤ) -
      (if z = a ∨ z = b then 1 else 0) + (if z = l ∨ z = r then 1 else 0) := h z
    unfold PlaneTri.posExc
    by_cases ha : z = a
    · subst z; simp [ab,al,ar] at hz ⊢; split_ifs <;> omega
    by_cases hb : z = b
    · subst z; simp [ab.symm,bl,br] at hz ⊢; split_ifs <;> omega
    by_cases hl : z = l
    · subst z; simp [al.symm,bl.symm,lr] at hz ⊢; split_ifs <;> omega
    by_cases hr : z = r
    · subst z; simp [ar.symm,br.symm,lr.symm] at hz ⊢; split_ifs <;> omega
    simp [ha,hb,hl,hr] at hz ⊢
    omega
  have hs := Finset.sum_congr (s₁ := S) rfl (fun z _ => heq z)
  have hh : H.suppV ⊆ S := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have hb : B.suppV ⊆ S := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', show a ∈ S by simp [S],
    show b ∈ S by simp [S],show l ∈ S by simp [S],show r ∈ S by simp [S],ite_true,
    p3_sum_pos H S hh,p3_sum_pos B.toPlaneTri S hb] at hs
  exact hs

lemma no_P3_critical (G : HomotopyDiskPlane D V) (B : PhysPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) (hp : B.toPlaneTri.totalP = 3) {x y : V} :
    ¬ B.isCriticalEdge x y := by
  rintro ⟨d,rfl,rfl,hx,hy,hl,hr⟩
  have hm : IsCritMatching B.toPlaneTri [d] := by
    refine ⟨?_,by simp⟩
    intro e he
    rw [List.mem_singleton.mp he]
    exact ⟨hx,hy,hl,hr⟩
  have h := totalP_flip_matching_ge_two G B hG [d] hm
  have he : sharedDeg5 B.toPlaneTri [d] = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    have hc := (Finset.mem_filter.mp hv).2.2
    unfold oppCount at hc
    simp only [List.filter_cons,List.filter_nil] at hc
    split_ifs at hc <;> simp at hc
  simp [hp,he] at h

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThree87Spoke -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


lemma concentrated_eight (H : HomotopyDiskPlane D V) (h4 : ∀ v, 4 ≤ H.deg v)
    (hp : H.toPlaneTri.totalP = 2) {x m : V} (hx : H.deg x = 8) (hm : H.deg m < 6) :
    H.deg m = 5 ∧ ∃ n, n ≠ m ∧ H.deg n = 5 ∧
      (∀ v, H.deg v ≠ 6 → v = x ∨ v = m ∨ v = n) ∧
      ∃ e f, H.T.vert e = x ∧ H.T.head e = m ∧ H.T.vert f = x ∧ H.T.head f = n ∧
        H.T.rotVInv^[4] e = f := by
  have pos : ∀ z, 6 < H.deg z → z = x := by
    intro z hz
    by_contra hzx
    have hs := Finset.sum_le_sum_of_subset (f := H.toPlaneTri.posExc)
      (show ({z,x} : Finset V) ⊆ H.suppV by
        intro v hv
        apply mem_suppV_of_ne6 H.toPlaneTri
        simp only [Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> omega)
    rw [Finset.sum_pair hzx] at hs
    change _ ≤ H.toPlaneTri.totalP at hs
    unfold PlaneTri.posExc at hs; omega
  let S := H.suppV.filter (fun v => H.deg v ≠ 6)
  have hc : S.card < 4 := by
    have h : ∑ _z ∈ S.erase x, 1 ≤ ∑ z ∈ S.erase x, H.toPlaneTri.negExc z := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hne := Finset.ne_of_mem_erase hz
      have h6 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2
      have : ¬ 6 < H.deg z := hne ∘ pos z
      unfold PlaneTri.negExc; omega
    have hle := Finset.sum_le_sum_of_subset (f := H.toPlaneTri.negExc)
      (show S.erase x ⊆ H.suppV from Finset.Subset.trans (Finset.erase_subset _ _) (Finset.filter_subset _ _))
    change _ ≤ H.toPlaneTri.totalN at hle
    rw [← H.toPlaneTri.totalP_eq_totalN,hp] at hle
    have hcard := Finset.card_le_card (show S ⊆ insert x (S.erase x) by
      intro z hz; by_cases hzx : z = x <;> simp [hz,hzx])
    rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _)] at hcard
    simp at h; omega
  obtain ⟨o,a,b,oa,ob,ab,ho,ha,hb,hall,_⟩ := lemma_concentrated H h4 hp hc
  have heo := pos o (by omega)
  subst x
  rcases (hall m).mp (by omega) with he | he | he
  · rw [he] at hm; omega
  · subst m
    have he := fun z => (hall z).mp
    exact ⟨ha,b,ab.symm,hb,he,classify_855 H o a b oa ob ab ho ha hb he⟩
  · subst m
    have he : ∀ z, H.deg z ≠ 6 → z = o ∨ z = b ∨ z = a :=
      fun z hz => ((hall z).mp hz).imp_right Or.symm
    exact ⟨hb,a,ab,ha,he,classify_855 H o b a ob oa ab.symm ho hb ha he⟩

namespace Pair87

variable {B : PhysPlane D V} {x y : V}

structure LowSpoke (B : PhysPlane D V) (x y : V) (e g : D) : Prop where
  ey : B.T.vert e = y
  gm : B.T.head g = B.T.head e
  gx : B.T.vert g = x
  dm : B.deg (B.T.head e) = 6
  dl : B.deg (B.toPlaneTri.oppLeft e) = 5
  dr : B.deg (B.toPlaneTri.oppRight e) = 5
  nl : ¬ B.toPlaneTri.adj x (B.toPlaneTri.oppLeft e)
  nr : ¬ B.toPlaneTri.adj x (B.toPlaneTri.oppRight e)
  dn : B.deg (B.T.head (B.T.rotVInv^[4] g)) = 5
  only : ∀ z, B.deg z ≠ 6 → z = x ∨ z = y ∨ z = B.toPlaneTri.oppLeft e ∨
    z = B.toPlaneTri.oppRight e ∨ z = B.T.head (B.T.rotVInv^[4] g)

theorem low_spoke (P : Pair87 B x y) (G : HomotopyDiskPlane D V) (hG : G.toPlaneTri = B.toPlaneTri)
    (hr : linkMass B x ≤ 1) : ∃ e g, LowSpoke B x y e g := by
  obtain ⟨e,hev,hxm,hm5,⟨hl,nl⟩,⟨hr',nr⟩⟩ := P.low_reduction hr
  have hx := P.dx
  have hy := P.dy
  have nxy := P.ne
  have nxm := p3_ne (G := B) hxm
  have nxl : x ≠ B.toPlaneTri.oppLeft e := fun h => by rw [h] at hx; omega
  have nxr : x ≠ B.toPlaneTri.oppRight e := fun h => by rw [h] at hx; omega
  have nmy : B.T.head e ≠ y := by rw [← hev]; exact (B.no_loop e).symm
  have nml := p3_ne (G := B) (B.toPlaneTri.adj_head_oppLeft e)
  have nmr := p3_ne (G := B) (B.toPlaneTri.adj_head_oppRight e)
  have hm6 : B.deg (B.T.head e) ≤ 6 := by
    by_contra! h
    have hv := B.mem_posVerts_iff.mpr h
    simp [P.pos,nmy,nxm.symm] at hv
  obtain ⟨H,h4,hdeg,hout,_,_,ht,hv⟩ := flip_ge_five G B hG (d := e) ⟨by rw [hev,hy]; decide,hm5⟩
  have hp : H.toPlaneTri.totalP = 2 := by
    have h := flip_excess B H.toPlaneTri (d := e) hdeg
    rw [P.hp,hev,hy] at h
    split_ifs at h <;> omega
  have h8 : H.deg x = 8 := by
    have h := hdeg x; simp [hev,nxy,nxm,nxl,nxr,hx] at h; omega
  have hm := hdeg (B.T.head e)
  simp [nml,nmr] at hm
  obtain ⟨hm',n,nm,hn,honly,g,f,hgv,hgh,hfv,hfh,hrot⟩ :=
    concentrated_eight H h4 hp h8 (m := B.T.head e) (by omega)
  have hxf : ∀ k, H.T.vert k = x → B.T.vert k = x ∧ B.T.head k = H.T.head k := by
    intro k hk
    rw [hv k] at hk
    split_ifs at hk with h h'
    · exact (nxr hk.symm).elim
    · exact (nxl hk.symm).elim
    · refine ⟨hk,?_⟩
      unfold DartTri.head
      rw [ht,hv]
      have h1 : B.T.twin k ≠ e := fun he => h' (by rw [← he,B.T.twin_invol])
      have h2 : B.T.twin k ≠ B.T.twin e := fun he => h (by rw [← B.T.twin_invol k,he,B.T.twin_invol])
      simp [h1,h2]
  obtain ⟨gv,gh⟩ := hxf g hgv
  obtain ⟨fv,fh⟩ := hxf f hfv
  have hnf := fh.trans hfh
  have hxn : B.toPlaneTri.adj x n := ⟨f,fv,hnf⟩
  have nnl : n ≠ B.toPlaneTri.oppLeft e := fun h => nl (h ▸ hxn)
  have nnr : n ≠ B.toPlaneTri.oppRight e := fun h => nr (h ▸ hxn)
  have nny : n ≠ y := fun h => P.apart (h ▸ hxn)
  have hnf' : B.T.head (B.T.rotVInv^[4] g) = n := by
    rw [flip_rotVInv_iter_eq B H hout ht 4 g (by rw [gv,hev]; exact nxy)
      (by rw [gv]; exact nxm) (by rw [gv]; exact nxl) (by rw [gv]; exact nxr)] at hrot
    rw [hrot,hnf]
  refine ⟨e,g,hev,gh.trans hgh,gv,by omega,?_,?_,nl,nr,?_,?_⟩
  · have h := hdeg (B.toPlaneTri.oppLeft e)
    have ne : B.toPlaneTri.oppLeft e ≠ y := fun he => by rw [he] at hl; omega
    simp [hev,ne,nml.symm] at h
    by_contra hne
    rcases honly _ (by omega : H.deg (B.toPlaneTri.oppLeft e) ≠ 6) with h | h | h
    · exact nxl h.symm
    · exact nml h.symm
    · exact nnl h.symm
  · have h := hdeg (B.toPlaneTri.oppRight e)
    have ne : B.toPlaneTri.oppRight e ≠ y := fun he => by rw [he] at hr'; omega
    simp [hev,ne,nmr.symm] at h
    by_contra hne
    rcases honly _ (by omega : H.deg (B.toPlaneTri.oppRight e) ≠ 6) with h | h | h
    · exact nxr h.symm
    · exact nmr h.symm
    · exact nnr h.symm
  · rw [hnf']
    have h := hdeg n
    simp [hev,nny,nm,nnl,nnr] at h; omega
  · intro z hz
    rw [hnf']
    by_contra! h
    have hnm : z ≠ B.T.head e := fun he => by rw [he] at hz; omega
    have he := hdeg z
    simp [hev,h.2.1,hnm,h.2.2.1,h.2.2.2.1] at he
    rcases honly z (by omega) with h' | h' | h'
    · exact h.1 h'
    · exact hnm h'
    · exact h.2.2.2.2 h'

end Pair87

end Conjectures.ArxivProblems.TriangularMinusOneAux

/-! ### ExcessThree87Periodic -/

namespace Conjectures.ArxivProblems.TriangularMinusOneAux

open Classical

variable {D V : Type*}


namespace Pair87
variable {B : PhysPlane D V} {x y : V}

/-- Two valleys separated by half a turn. -/
def periodic (k i : Fin 8) : ℤ :=
  match (i - k).val % 4 with
  | 0 => 1
  | 2 => 4
  | _ => 3

lemma periodic_bounds : ∀ k i, 1 ≤ periodic k i ∧ periodic k i ≤ 4 ∧
    8 + periodic k i - periodic k (i-1) - periodic k (i+1) ≤ 6 := by decide

lemma periodic_valleys : ∀ k, periodic k k = 1 ∧ periodic k (k+4) = 1 := by decide

private lemma unique_common (P : Pair87 B x y) {e g : D} (L : LowSpoke B x y e g)
    (z : V) (hz : B.toPlaneTri.adj x z) (hz' : B.toPlaneTri.adj y z) : z = B.T.head e := by
  by_contra hn
  have hxm : B.toPlaneTri.adj x (B.T.head e) := ⟨g,L.gx,L.gm⟩
  have hym : B.toPlaneTri.adj y (B.T.head e) := ⟨e,L.ey,rfl⟩
  have hmz := p3_common_link (G := B) P.ne P.apart hxm hym hz hz' (Ne.symm hn) P.no_common_four
  rcases B.toSimplePlaneTri.common_nbr_of_adj_eq_opp L.ey rfl hz' hmz with h | h
  · exact L.nl (h ▸ hz)
  · exact L.nr (h ▸ hz)

/-- A score of twenty follows from the repeated four-term profile and a
singleton of weight five. All off-ring, noncentral weights are at most one. -/
private lemma periodic_bound (P : Pair87 B x y) {e g : D} (L : LowSpoke B x y e g)
    (W : V → ℤ) (wx : W x = 8) (wy : W y = 5) (wm : W (B.T.head e) = 1)
    (wl : W (B.toPlaneTri.oppLeft e) = 0) (wr : W (B.toPlaneTri.oppRight e) = 0)
    (wn : W (B.T.head (B.T.rotVInv^[4] g)) = 1)
    (lo : ∀ z, 0 ≤ W z)
    (ring : ∀ z, B.toPlaneTri.adj x z → 1 ≤ W z ∧ W z ≤ 4)
    (small : ∀ z, z ≠ x → z ≠ y → ¬ B.toPlaneTri.adj x z → W z ≤ 1)
    (rad : ∀ d, B.T.vert d = x →
      8 + W (B.T.head d) - W (B.toPlaneTri.oppLeft d) - W (B.toPlaneTri.oppRight d) ≤ 6) :
    False := by
  have hs : ∀ {u v}, B.toPlaneTri.adj u v → B.toPlaneTri.adj v u := fun h => B.toPlaneTri.adj_symm h
  have hy : ∀ z, B.toPlaneTri.adj y z → W z ≤ 1 := by
    intro z hz
    by_cases h : B.toPlaneTri.adj x z
    · rw [P.unique_common L z h hz,wm]
    exact small z (fun he => P.apart (hs (he ▸ hz))) (p3_ne (G := B) hz).symm h
  have hup : ∀ z, z ≠ x → W z ≤ 5 := by
    intro z hn
    by_cases h : B.toPlaneTri.adj x z
    · have := ring z h; omega
    by_cases he : z = y
    · rw [he,wy]
    have := small z hn he h; omega
  have face : ∀ u v, B.toPlaneTri.adj u v → W u + W v ≤ 12 := by
    intro u v h
    by_cases hu : u = x
    · subst u; have := ring v h; omega
    by_cases hv : v = x
    · subst v; have := ring u (hs h); omega
    have := hup _ hu; have := hup _ hv
    omega
  apply p3_star_contra B W (fun _ => False) (fun _ h => h.elim)
  · intro d _ _
    have := face (B.T.vert d) (B.T.head d) ⟨d,rfl,rfl⟩
    have := lo (B.toPlaneTri.oppLeft d)
    omega
  · intro d _ _
    have ha : B.toPlaneTri.adj (B.T.vert d) (B.T.head d) := ⟨d,rfl,rfl⟩
    by_cases h1 : B.T.vert d = x
    · rw [h1,wx]; exact rad d h1
    by_cases h2 : B.T.head d = x
    · have h := rad (B.T.twin d) h2
      have ht : B.T.head (B.T.twin d) = B.T.vert d := by unfold DartTri.head; rw [B.T.twin_invol]
      rw [ht,oppLeft_twin,oppRight_twin] at h
      rw [h2,wx]; omega
    have := lo (B.toPlaneTri.oppLeft d)
    have := lo (B.toPlaneTri.oppRight d)
    have := hup _ h1
    have := hup _ h2
    by_cases h3 : B.T.vert d = y
    · rw [h3] at ha; have := hy _ ha; omega
    by_cases h4 : B.T.head d = y
    · rw [h4] at ha; have := hy _ (hs ha); omega
    by_cases hv : B.toPlaneTri.adj x (B.T.vert d)
    · by_cases hh : B.toPlaneTri.adj x (B.T.head d)
      · have := ring _ hv
        have := ring _ hh
        have := rim_bound B W lo (e := d) (z := x) (by omega) hv hh
        omega
      have := small _ h2 h4 hh; omega
    have := small _ h1 h3 hv; omega
  · intro z hz _
    by_cases h : z = x
    · subst z
      obtain ⟨d,hv,hp,hn,_⟩ := B.wall_three_sectors x hz
      have := ring (B.wPrev x) ⟨d,hv,hp⟩
      have := ring (B.wNext x) ⟨B.T.rotV^[3] d,by
        simp only [Function.iterate_succ_apply',Function.iterate_zero,id_eq,B.T.vert_rotV,hv],hn⟩
      omega
    have := hup _ h
    have := lo (B.wPrev z)
    have := lo (B.wNext z)
    omega
  · let n := B.T.head (B.T.rotVInv^[4] g)
    have dn : B.deg n = 5 := L.dn
    have wN : W n = 1 := wn
    have dx := P.dx
    have dy := P.dy
    have xn : x ≠ n := fun h => by rw [h] at dx; omega
    have yn : y ≠ n := fun h => by rw [h] at dy; omega
    have sub : ({x,y,n} : Finset V) ⊆ B.suppV := by
      intro z hz; apply mem_suppV_of_ne6 B.toPlaneTri
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz <;> rw [hz] <;> omega
    unfold PlaneTri.sigma
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub ?_)
    · rw [Finset.sum_insert (by simp [P.ne,xn]),Finset.sum_pair yn]
      norm_num [wx,wy,wN,PlaneTri.defc,dx,dy,dn]
    · intro z _ hz
      by_cases h : B.deg z = 6
      · simp [PlaneTri.defc,h]
      rcases L.only z h with he | he | he | he | he
      · exact (hz (by simp [he])).elim
      · exact (hz (by simp [he])).elim
      · simp [he,wl]
      · simp [he,wr]
      · exact (hz (by simp [he,n])).elim


theorem mass_ge_two (P : Pair87 B x y) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) : 2 ≤ linkMass B x := by
  by_contra! hr
  obtain ⟨e,g,L⟩ := P.low_spoke G hG (by omega)
  obtain ⟨f,hv,hrot,hinj,_,hopp,hlink⟩ := link8_of_deg8 B P.dx
  let a : Fin 8 → V := fun i => B.T.head (f i)
  have ha : ∀ i, B.toPlaneTri.adj x (a i) := fun i => ⟨f i,hv i,rfl⟩
  obtain ⟨k,hk⟩ := (hlink (B.T.head e)).mp ⟨g,L.gx,L.gm⟩
  have hg : g = f k := B.no_parallel _ _ (L.gx.trans (hv k).symm) (L.gm.trans hk.symm)
  have h4 : B.T.rotVInv^[4] g = f (k+4) := by
    rw [hg]
    change B.T.rotVInv (B.T.rotVInv (B.T.rotVInv (B.T.rotVInv (f k)))) = _
    rw [hrot,hrot,hrot,hrot,show k+1+1+1+1 = k+4 from
      (by decide : ∀ i : Fin 8, i+1+1+1+1 = i+4) k]
  let W : V → ℤ := fun z => if z = x then 8 else if z = y then 5 else
    if h : ∃ i, a i = z then periodic k h.choose else 0
  have wx : W x = 8 := by simp [W]
  have wy : W y = 5 := by simp [W,P.ne.symm]
  have hw : ∀ i, W (a i) = periodic k i := by
    intro i
    have hn : a i ≠ y := fun h => P.apart (h ▸ ha i)
    have hex : ∃ j, a j = a i := ⟨i,rfl⟩
    unfold W; rw [ite_eq_right (p3_ne (G := B) (ha i)).symm,ite_eq_right hn,dite_eq_left hex,
      show hex.choose = i from hinj hex.choose_spec]
  have off : ∀ z, z ≠ x → z ≠ y → ¬ B.toPlaneTri.adj x z → W z = 0 := by
    intro z nx ny hn
    have h : ¬ ∃ i, a i = z := fun h => hn ((hlink z).mpr h)
    simp [W,nx,ny,h]
  have off5 : ∀ z, B.deg z = 5 → ¬ B.toPlaneTri.adj x z → W z = 0 := by
    intro z hz h
    exact off z (fun he => by rw [he,P.dx] at hz; omega)
      (fun he => by rw [he,P.dy] at hz; omega) h
  have wm : W (B.T.head e) = 1 := by
    rw [← hk]; exact (hw k).trans (periodic_valleys k).1
  have wn : W (B.T.head (B.T.rotVInv^[4] g)) = 1 := by
    rw [h4]; exact (hw (k+4)).trans (periodic_valleys k).2
  apply periodic_bound P L W wx wy wm (off5 _ L.dl L.nl) (off5 _ L.dr L.nr) wn
  · intro z; unfold W; split_ifs with _ _ h
    · decide
    · decide
    · have := (periodic_bounds k h.choose).1; omega
    · decide
  · intro z hz
    obtain ⟨i,hi⟩ := (hlink z).mp hz
    rw [← hi,show W (B.T.head (f i)) = periodic k i from hw i]
    have := periodic_bounds k i; omega
  · intro z h1 h2 h3; rw [off z h1 h2 h3]; decide
  · intro d hd
    obtain ⟨i,hi⟩ := (hlink (B.T.head d)).mp ⟨d,hd,rfl⟩
    have heq : d = f i := B.no_parallel _ _ (hd.trans (hv i).symm) hi.symm
    rw [heq,(hopp i).1,(hopp i).2]
    change 8 + W (a i) - W (a (i-1)) - W (a (i+1)) ≤ 6
    rw [hw,hw,hw]
    exact (periodic_bounds k i).2.2

theorem shared_edge (P : Pair87 B x y) (G : HomotopyDiskPlane D V)
    (hG : G.toPlaneTri = B.toPlaneTri) :
    linkMass B x = 2 ∧ ∃ e : D, B.T.vert e = y ∧ B.deg (B.T.head e) = 5 ∧
      ¬ B.toPlaneTri.adj x (B.T.head e) ∧
      ((∀ i, B.toPlaneTri.adj x (nbr7 B.T e i) ↔ i = 1 ∨ i = 2) ∨
       (∀ i, B.toPlaneTri.adj x (nbr7 B.T e i) ↔ i = 5 ∨ i = 6)) :=
  P.high_reduction (P.mass_ge_two G hG) P.no_common_four

end Pair87

end Conjectures.ArxivProblems.TriangularMinusOneAux
