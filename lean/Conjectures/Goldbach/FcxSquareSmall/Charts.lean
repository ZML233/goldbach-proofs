import Conjectures.Goldbach.FcxSquareSmall.Profile

/-
SPDX-License-Identifier: Apache-2.0
Ramified and unramified charts for the degree-six map.
Adapted for the interval [1,2) from the OpenAI NumberTheory
constructions in Conjectures.Erdos.Oai14OrderTriple under Apache-2.0.
Source modules include Covers, FourthRoots.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {s : Shape} {w z : PadicAlgCl p} {t D g : ℝ}

private theorem wronskian (hw : s.Root w)
    (hz : JExact z t (t - D))
    (hg : g ≤ -s.vd p) (hg' : g ≤ s.vd p - D + |t|)
    (j : Jet p) :
    VBound p (s.row w z 0 * j.D (s.row w z 1) -
      s.row w z 1 * j.D (s.row w z 0)) (2 * min 0 t + g) := by
  rw [row_zero, row_one]
  have hn := s.vd_nonneg p
  have hmin := min_le_left 0 t
  have hmin' := min_le_right 0 t
  have hwlock : j.Proxy w 0 (-s.vd p) :=
    ⟨hw.jet.bound.der_val, by rw [sub_zero]; exact hw.jet.der j⟩
  have hvlock : j.Proxy (s.vel w) 0 (-s.vd p) :=
    ⟨hw.jet_vel.der_val, by rw [sub_zero]; exact hw.jet_vel.der j⟩
  have hz' := j.proxy hz.val.bound
  have hx := (Jet.Proxy.one.mono hmin).sub (hz'.mono hmin')
  have hy := (hwlock.mono (show -s.vd p + min 0 t ≤ _ by linarith)).add
    (hvlock.mul (hz'.mono hmin'))
  have herr := (hx.val.coe.mul hy.err).sub_min (hy.val.coe.mul hx.err)
  have hmain := hw.val_det.coe.bound.mul (hz.der j)
  apply ((herr.mono (show 2 * min 0 t + g ≤ _ from le_min (by linarith) (by linarith))).add
    (hmain.mono ?_)).congr
  · simp only [det, PadicComplex.coe_eq, map_sub, map_add, map_mul, map_one]
    ring
  · rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hg'
      linarith
    · rw [abs_of_nonpos h] at hg'
      linarith

private theorem row_depth (hw : s.Root w) (hz : VExact p z t) :
    ∃ b : ℝ, min 0 t ≤ b ∧ b - min 0 t ≤ s.vd p ∧
      VBound p (s.row w z 0) b ∧ VBound p (s.row w z 1) b ∧
      (VExact p (s.row w z 0) b ∨ VExact p (s.row w z 1) b) := by
  rw [row_zero, row_one]
  have hw' := hw.jet.val.bound
  have hv := hw.jet_vel.val
  have h₀ := VExact.one.bound.sub_min hz.bound
  have h₁ := hw'.add_min (hv.mul hz.bound)
  rw [zero_add] at h₁
  have hn : w + s.vel w * z ≠ 0 ∨ 1-z ≠ 0 := by
    by_contra! h
    have he := hw.val_det.ne
    apply he
    unfold det
    linear_combination h.1 + s.vel w*h.2
  obtain ⟨b, hb, hb₀, hb₁, he⟩ : ∃ b, min 0 t ≤ b ∧
      VBound p (1-z) b ∧ VBound p (w + s.vel w * z) b ∧
      (VExact p (1-z) b ∨ VExact p (w + s.vel w * z) b) := by
    rcases le_total ‖w + s.vel w * z‖ ‖1-z‖ with h | h
    · have hx : 1-z ≠ 0 := hn.elim
        (fun e => norm_pos_iff.mp ((norm_pos_iff.mpr e).trans_le h)) id
      obtain ⟨b, hb⟩ := VExact.exists (p:=p) hx
      exact ⟨b, hb.bound_iff.mp h₀, hb.bound, hb.bound.of_norm_le h, Or.inl hb⟩
    · have hy : w + s.vel w * z ≠ 0 := hn.elim id
        (fun e => norm_pos_iff.mp ((norm_pos_iff.mpr e).trans_le h))
      obtain ⟨b, hb⟩ := VExact.exists (p:=p) hy
      exact ⟨b, hb.bound_iff.mp h₁, hb.bound.of_norm_le h, hb.bound, Or.inr hb⟩
  refine ⟨b, hb, ?_, hb₀, hb₁, he⟩
  rw [sub_le_iff_le_add, add_min, add_zero, le_min_iff]
  constructor
  · rw [← hw.val_det.bound_iff]
    have h := hv.mul hb₀
    rw [zero_add] at h
    exact (hb₁.add h).congr (by unfold det; ring)
  · rw [← (hw.val_det.mul hz).bound_iff]
    have h := hw'.mul hb₀
    rw [zero_add] at h
    exact (hb₁.sub h).congr (by unfold det; ring)

theorem net_offIso {m d r : ℝ} {k : CoverIso} (hw : hex.Root w)
    (hz : JExact (z^3) m (m-D))
    (hok : p = 3 → m = 0 → VExact p (z^3-1) 0)
    (hd : d ≤ -hex.vd p) (hd' : d ≤ hex.vd p - hex.wild p - D + |m|/3)
    (hr : ∀ s, OfferIso s 0 d k p r) :
    NetIso k w z r := by
  have h₁ := hz.of_pow (hex.val_n p)
  rw [sub_sub] at h₁
  have h₂ : d ≤ hex.vd p - (D + hex.wild p) + |m/3| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [hd']
  change JExact z (m/3) (m/3 - (D+hex.wild p)) at h₁
  obtain ⟨b,blo,bhi,hx,hy,he⟩ := row_depth hw h₁.val
  have hb : b = min 0 (m/3) := by
    by_cases hp : p = 3
    · have hval : VExact p (1-z) (min 0 (m/3)) := by
        by_cases hm : m = 0
        · specialize hok hp hm
          rw [hm,zero_div] at h₁ ⊢
          rw [min_self]
          exact val_cube_unit h₁.val hok
        · exact val_ne_one h₁.val (by positivity)
      exact le_antisymm (hval.bound_iff.mp hx) blo
    · have hv : hex.vd p = 0 := by simp [vd,wild,n,hp]
      linarith
  subst b
  have hd₀ := hd.trans (neg_nonpos.mpr (hex.vd_nonneg p))
  have hi := wronskian hw h₁ hd h₂
  rcases he with he|he
  · let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (hex.row w z) = hex.row w z 0 := by simp [F,bare,Flag.pivot,Flag.β]
    have hc : F.cross (hex.row w z) = hex.row w z 1 := by simp [F,bare,Flag.cross,Flag.α]
    have hv : VExact p (F.pivot (hex.row w z)) (min 0 (m/3)) := by rwa [hp]
    refine ⟨F,0,d,r,le_rfl,hd₀,hv.ne,?_,hr _,?_⟩
    · rw [Flag.slope,hc,hp]
      exact JBound.of_wronskian he hy hd₀ hi
    · simp [corr_eq h₁.val hv (by rwa [hc])]
  · let F := bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (hex.row w z) = hex.row w z 1 := by simp [F,bare,Flag.pivot,Flag.β]
    have hc : F.cross (hex.row w z) = -(hex.row w z 0) := by simp [F,bare,Flag.cross,Flag.α]
    have hv : VExact p (F.pivot (hex.row w z)) (min 0 (m/3)) := by rwa [hp]
    refine ⟨F,0,d,r,le_rfl,hd₀,hv.ne,?_,hr _,?_⟩
    · rw [Flag.slope,hc,hp,neg_div]
      exact (JBound.of_wronskian he hx hd₀ (fun j => by simpa using (hi j).neg)).neg
    · simp [corr_eq h₁.val hv (by rw [hc]; exact hx.neg)]

end OrderTriple
end
noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {w z x M : PadicAlgCl p} {b : Bool}
variable {s : Shape} {F : Flag} {t a d D g : ℝ} {k : CoverIso}

private lemma denom {r δ : ℝ} {P : PadicAlgCl p}
    (h : Content M r δ) (he : JBound (P-M) t (t-1))
    (ht : r < t) (ht' : δ ≤ t) :
    JExact (M*P) (2*r) (2*r-1) := by
  rw [show M*P = M^2 + M*(P-M) by ring]
  exact (h.sq.add_of_lt (h.jet.bound.mul he) (by linarith)).mono
    (le_min le_rfl (le_min (by linarith) (by linarith)))

lemma net_targetIso (hw : hex.Root w) (h : hex.TargetRow w x b F M)
    (hz : JBound (z-x) t (t-1)) (ht : hex.vf p b < t) (ht' : hex.vd p ≤ t)
    (hval : JBound (z-x) a (a-D)) (hD : 1 ≤ D)
    {c : ℝ} (hc : c = a+hex.vd p - 2*hex.vf p b) (hc' : 0 ≤ c)
    (ho : OfferIso (fee b) c (c-D) k p g) :
    NetIso k w z (g + hex.vf p b) := by
  have he := h.pivot_err hw hz
  have hd := denom h.content he ht ht'
  have hp := h.content.jet.val.add_of_lt he.val ht
  have hu := (exact_target h.pow).val.add_of_lt hz.val ((hex.vf_nonneg p b).trans_lt ht)
  rw [add_sub_cancel] at hp hu
  have hs : JBound (F.slope (hex.row w z)) c (c-D) := by
    rw [Flag.slope,← mul_div_mul_left _ _ h.content.jet.val.ne,h.cross_eq,mul_comm (hex.det w),hc]
    have h₁ : JBound (hex.det w) (hex.vd p) (hex.vd p-D) :=
      hw.jet_det.bound.mono le_rfl (by linarith)
    exact (hval.mul_loss h₁).div_loss (hd.mono (by linarith))
  have hcross := (hs.val.mono hc').mul hp.bound
  rw [Flag.slope,div_mul_cancel₀ _ hp.ne,zero_add] at hcross
  refine ⟨F,c,c-D,g,hc',by linarith,hp.ne,hs,?_,?_⟩
  · rw [h.penalty]
    exact ho
  rw [corr_eq hu hp hcross,mul_div_cancel_right₀ _ (log_prime_pos p).ne']
  simp

theorem net_activeIso {m c : ℝ} (hw : hex.Root w)
    (hz : JBound (z^3 - ε b) m (m-1)) (ht : hex.vf p b < m - hex.wild p)
    (ht' : hex.vd p ≤ m - hex.wild p)
    (hc : c = hex.depth p b m)
    (ho : OfferIso (fee b) c (c-1) k p g) :
    NetIso k w z (g + hex.vf p b) := by
  obtain ⟨x,F,M,h,hx⟩ := exists_near_target hw (b := b) hz
    (sub_pos.mp ((hex.vf_nonneg p b).trans_lt ht))
  refine net_targetIso hw h hx ht ht' hx le_rfl hc ?_ ho
  unfold depth at hc
  linarith only [hc,hex.vf_le p b,ht]

theorem net_active_twoIso {m : ℝ} (hp : p ≠ 3) (hw : hex.Root w)
    (hz : JBound (z^3 - ε b) m (m-2)) (hm : 1 < m)
    (ho : OfferIso (fee b) m (m-2) k p g) : NetIso k w z g := by
  have hwild : hex.wild p = 0 := by simp [wild,n,hp]
  have hv : hex.vd p = 0 := by simp [vd,hwild]
  have hf : hex.vf p b = 0 := by simp [vf,hv]
  have hz' : JBound (z^3 - ε b) (m-1) (m-1-1) := hz.mono (by linarith) (by linarith)
  obtain ⟨x,F,M,h,hx⟩ := exists_near_target hw (b := b) hz' (by linarith)
  have hv' : VBound p (z-x) m := by
    apply refine_cube hp (exact_target h.pow).val hx.val (by linarith)
    rw [show x^3 = ε b from h.pow]
    exact hz.val
  have hx' : JBound (z-x) m (m-2) := (hx.tighten hv').mono le_rfl (by linarith)
  have h₀ := net_targetIso hw h hx (by linarith) (by linarith) hx' (by norm_num)
    (c := m) (by linarith) (by linarith) ho
  simpa only [hf,add_zero] using h₀

end OrderTriple
end
noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [hp : Fact p.Prime] {x y w : PadicAlgCl p} {a b r s : ℝ}

lemma local_givenIso {k : CoverIso} {g : ℝ} (hx : VExact p x a) (hy : VExact p y b)
    (h : ∀ u : PadicAlgCl p, u^3 = x/y → NetIso k w u r)
    (hg : g ≤ r + min a b / 3) :
    LocalIso k w x y g := by
  intro u hu
  refine (h u hu).mono ?_
  rw [hx.padVal,hy.padVal]
  linarith

lemma local_zerosIso {k : CoverIso} {g : ℝ} (hx : VExact p x 0) (hy : VExact p y 0)
    (h : ∀ u : PadicAlgCl p, u^3 = x/y → NetIso k w u g) :
    LocalIso k w x y g :=
  local_givenIso hx hy h (by simp)

lemma local_swapIso {k : CoverIso} {g : ℝ} (h : LocalIso k w (-x) (-y) g) :
    LocalIso k w x y g := by
  simpa [LocalIso,padVal] using h

end OrderTriple
end

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {w x y z : PadicAlgCl p}

lemma net_unitIso (k : CoverIso) (hp : p ≠ 3) (hw : hex.Root w) (hz : JExact (z^3) 0 0) :
    NetIso k w z 0 := by
  apply net_offIso (d := 0) (m := 0) (D := 0) hw (by simpa using hz)
    (fun h => (hp h).elim) _ _ (fun s => OfferIso.trivial k s p)
  all_goals simp [vd,wild,n,hp]

lemma net_at_threeIso (k : CoverIso) (hp : p = 3) (hw : hex.Root w)
    {d : ℝ} (hz : JExact (z^3) 0 d) (hd : 0 ≤ d)
    (h : VExact p (z^3 - 1) 0) :
    NetIso k w z (-1/4) := by
  refine net_offIso (d := -1/2) (m := 0) (D := 0) hw
    (hz.mono (by linarith)) (fun _ _ => h) ?_ ?_ ?_
  · norm_num [vd,wild,n,hp]
  · norm_num [vd,wild,n,hp]
  intro s
  simpa only [neg_div] using (OfferIso.zero k s p (by norm_num : (0:ℝ) ≤ 1/2)).mono (show (-1:ℝ)/4 ≤ -(1/2)/2 by norm_num)
def awayDIso (p : ℕ) : ℝ := if p = 3 then -1/4 else 0

lemma local_D_unitIso (hp : p ≠ 2) (hw : hex.Root w)
    (hx : JExact (x^2) 0 0) (hy : JExact (y^2) 0 0)
    (ht : VExact p (x^2-y^2) 0) : LocalIso .first w (x+y) (x-y) (awayDIso p) := by
  have h₁ := square_unit hx hp
  have h₂ := square_unit hy hp
  obtain ⟨ha,hb⟩ := unit_add_sub h₁ h₂ ht
  apply local_zerosIso ha.val hb.val
  intro u hu
  have h₃ : JExact (u^3) 0 0 := by rw [hu]; simpa using ha.div hb
  by_cases he : p = 3
  · have h₄ : VExact p (u^3-1) 0 := by
      rw [hu,show (x+y)/(x-y)-1 = 2*y/(x-y) by field_simp [hb.val.ne]; ring]
      simpa using ((two_unit hp).mul h₂.val).div hb.val
    simpa [awayDIso,he] using net_at_threeIso .first he hw h₃ le_rfl h₄
  rw [awayDIso,ite_eq_right he]
  exact net_unitIso .first he hw h₃

lemma net_farIso (hw : hex.Root w) {m : ℝ} (hm : 3 ≤ |m|) (hz : JExact (z^3) m (m-1))
    (k : CoverIso) :
    NetIso k w z (if p = 3 then (-1/4) else 0) := by
  have hne : m ≠ 0 := by rintro rfl; norm_num at hm
  by_cases he : p = 3
  · rw [ite_eq_left he]
    refine net_offIso (d := -1/2) hw hz (fun _ h => (hne h).elim) ?_ ?_ ?_
    · norm_num [vd,wild,n,he]
    · norm_num [vd,wild,n,he]; linarith
    intro s
    simpa only [neg_div] using (OfferIso.zero k s p (by norm_num : (0:ℝ) ≤ 1/2)).mono (show (-1:ℝ)/4 ≤ -(1/2)/2 by norm_num)
  rw [ite_eq_right he]
  refine net_offIso (d := 0) hw hz (fun _ h => (hne h).elim) ?_ ?_
    (fun s => OfferIso.trivial k s p)
  · norm_num [vd,wild,n,he]
  · norm_num [vd,wild,n,he]; linarith

lemma net_far_DIso (hw : hex.Root w) {m : ℝ}
    (hm : 3 - 2 * (if p = 2 then 1 else 0 : ℝ) ≤ |m|)
    (hz : JExact (z^3) m (m-1)) :
    NetIso .first w z (awayDIso p - (if p = 2 then 1 else 0)/3) := by
  by_cases hp : p = 2
  · have hne : m ≠ 0 := by rintro rfl; norm_num [hp] at hm
    norm_num [hp] at hm
    refine net_offIso (d := -2/3) hw hz (fun _ h => (hne h).elim) ?_ ?_ ?_
    · norm_num [vd,wild,n,hp]
    · norm_num [vd,wild,n,hp]; linarith
    intro s
    rw [awayDIso,hp]
    norm_num
    exact (OfferIso.zero _ _ _ (by norm_num : (0:ℝ) ≤ 2/3)).mono (by norm_num)
  simp only [ite_eq_right hp,mul_zero,sub_zero] at hm
  simpa [awayDIso,hp] using net_farIso hw hm hz .first

lemma local_D_awayIso (hw : hex.Root w) {m : ℝ} (hm : 3 ≤ m)
    (hy : JExact (y^2) 0 0) (ht : JExact (x^2-y^2) m (m-1)) :
    LocalIso .first w (x+y) (x-y) (awayDIso p) := by
  let r : ℝ := if p = 2 then 1 else 0
  have hr : r ≤ 1 := by unfold r; split <;> norm_num
  have hh := ht.peel_sq (root_square hy) VExact.two (by change r < m; linarith)
    (by change r ≤ m-r; linarith)
  rcases hh with ⟨hb,ha⟩|⟨ha,hb⟩
  · refine local_givenIso (r := awayDIso p-r/3) ha.val hb.val ?_ ?_
    · intro u hu
      apply net_far_DIso hw (m := r-(m-r))
      · exact le_trans (by change 3-2*r ≤ -(r-(m-r)); linarith) (neg_le_abs _)
      rw [hu]
      exact ha.div_loss hb
    change awayDIso p ≤ awayDIso p-r/3+min r (m-r)/3
    rw [min_eq_left (by linarith)]
    linarith
  · refine local_givenIso (r := awayDIso p-r/3) ha.val hb.val ?_ ?_
    · intro u hu
      apply net_far_DIso hw (m := m-r-r)
      · exact le_trans (by change 3-2*r ≤ m-r-r; linarith) (le_abs_self _)
      rw [hu]
      exact ha.div_loss hb
    change awayDIso p ≤ awayDIso p-r/3+min (m-r) r/3
    rw [min_eq_right (by linarith)]
    linarith

end OrderTriple
end
noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {w x y z r : PadicAlgCl p} {m : ℕ} {j : Bool}

lemma active3Iso {b : ℝ} (hp : p = 3) (hw : hex.Root w)
    (hb : 3/2 ≤ b) (hb' : j = true → 2 ≤ b)
    (hz : JBound (z^3-ε j) b (b-1)) {g : ℝ} {k : CoverIso}
    (ho : OfferIso (fee j) (contact3 j b) (der3 j b) k 3 g) :
    NetIso k w z (g + extra j) := by
  have hf : hex.vf p j = extra j := by cases j <;> norm_num [vf,vd,wild,n,hp,extra]
  have hd : der3 j b = contact3 j b - 1 := by
    apply max_eq_left
    cases j <;> norm_num [contact3,extra] at * <;> linarith
  rw [hd,← hp] at ho
  rw [← hf]
  apply net_activeIso hw hz _ _ _ ho
  · rw [hf]
    cases j <;> norm_num [extra,wild,n,hp] at * <;> linarith
  · norm_num [vd,wild,n,hp]; linarith
  · unfold depth
    rw [hf]
    norm_num [contact3,vd,wild,n,hp]
    ring

lemma active_largeIso {b : ℝ} (hp : p ≠ 3) (hw : hex.Root w)
    (hb : 0 < b) (hz : JBound (z^3-ε j) b (b-1)) {g : ℝ} {k : CoverIso}
    (ho : OfferIso (fee j) b (b-1) k p g) : NetIso k w z g := by
  have hv : hex.vf p j = 0 := by simp [vf,vd,wild,n,hp]
  have ht : hex.vf p j < b - hex.wild p := by simpa [hv,wild,n,hp]
  have ht' : hex.vd p ≤ b - hex.wild p := by simpa [vd,wild,n,hp] using hb.le
  have he : b = hex.depth p j b := by simp [depth,hv,wild,vd,n,hp]
  simpa only [hv,add_zero] using net_activeIso hw hz ht ht' he ho

end OrderTriple
end
