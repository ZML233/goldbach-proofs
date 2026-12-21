import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Cover

/-
SPDX-License-Identifier: Apache-2.0
Selection of local flags and the archimedean estimate.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
Local charts with explicit height penalty, jet order and content.
Adapted from Erdos.Oai14OrderTriple.Covers and Window.
-/
noncomputable section
namespace Neighbours
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : ℕ} [Fact p.Prime] {w u x M : PadicAlgCl p} {b : Bool}
  {c d r t m : ℝ} {F : Flag}

def Chart (w u : PadicAlgCl p) (s c d r : ℝ) :=
  ∃ F : Flag, hex.penalty F = s ∧ F.pivot (hex.row w u) ≠ 0 ∧
    JBound (F.slope (hex.row w u)) c d ∧ hex.corr w u = r * log p

lemma chart (hu : VExact p u t) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hp : VExact p (F.pivot (hex.row w u)) r)
    (hs : JBound (F.slope (hex.row w u)) c d) :
    Chart w u (hex.penalty F) c d r := by
  have hx := (hs.val.mono hc).mul hp.bound
  rw [Flag.slope,div_mul_cancel₀ _ hp.ne,zero_add] at hx
  exact ⟨F,rfl,hp.ne,hs,by rw [corr_eq hu hp hx,min_eq_left ht,sub_zero]⟩

lemma chart_active (hw : hex.Root w)
    (hz : JBound (u^3 - ε b) m (m-1)) (ht : hex.vd p < m - hex.wild p)
    (hc : c = hex.depth p b m) :
    Chart w u (hex.weightLog b) c (c-1) (hex.vf p b) := by
  obtain ⟨x,F,M,h,hx⟩ := exists_near_target hw (b:=b) hz
    (sub_pos.mp ((hex.vd_nonneg p).trans_lt ht))
  have he := h.pivot_err hw hx
  have hp := h.content.jet.val.add_of_lt he.val ((hex.vf_le p b).trans_lt ht)
  have hu := (exact_target h.pow).val.add_of_lt hx.val ((hex.vd_nonneg p).trans_lt ht)
  rw [add_sub_cancel] at hp hu
  rw [← h.penalty,hc]
  apply chart hu le_rfl _ hp (h.slope hw hx ht)
  unfold depth
  linarith only [ht,hex.vf_le p b]

lemma chart_ordinary (hw : hex.Root w) (hp : p ≠ 3)
    (hz : JBound (u^3 - ε b) m (m-1)) (hm : 0 < m) :
    Chart w u (hex.weightLog b) m (m-1) 0 := by
  have h := chart_active hw hz (c:=m) (by simpa [vd,wild,n,hp]) (by simp [depth,vf,vd,wild,n,hp])
  simpa [vf,vd,wild,n,hp] using h

lemma chart_three (hw : hex.Root w) (hp : p = 3)
    (hz : JBound (u^3 - ε b) m (m-1)) (hm : 3 ≤ m) :
    Chart w u (hex.weightLog b) (OrderTriple.contact3 b m)
      (OrderTriple.contact3 b m-1) (OrderTriple.extra b) := by
  have h := chart_active hw hz (c:=OrderTriple.contact3 b m)
    (by norm_num [vd,wild,n,hp]; linarith)
    (by cases b <;> norm_num [depth,vf,vd,wild,n,hp,OrderTriple.contact3,OrderTriple.extra] <;> ring)
  have hv : hex.vf p b = OrderTriple.extra b := by
    cases b <;> norm_num [vf,vd,wild,n,hp,OrderTriple.extra]
  rwa [hv] at h

lemma turn (hz : JBound (u^3-1) c d) : JBound ((-u)^3-ε false) c d := by
  convert hz.neg using 1
  simp only [ε, Bool.false_eq_true, ↓reduceIte]
  ring

end Neighbours
end

/-
Integral row operations away from three. The unit pivot argument
is adapted from Erdos.Oai14OrderTriple.Covers.
-/
noncomputable section
namespace Neighbours
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : ℕ} [Fact p.Prime] {w u x M : PadicAlgCl p} {b : Bool}
  {s : Shape} {c d r t m : ℝ} {F : Flag}

private theorem row_depth (hw : s.Root w) (hz : VExact p u t) :
    ∃ b : ℝ, min 0 t ≤ b ∧ b - min 0 t ≤ s.vd p ∧
      VBound p (s.row w u 0) b ∧ VBound p (s.row w u 1) b ∧
      (VExact p (s.row w u 0) b ∨ VExact p (s.row w u 1) b) := by
  rw [row_zero, row_one]
  have hw' := hw.jet.val.bound
  have hv := hw.jet_vel.val
  have h₀ := VExact.one.bound.sub_min hz.bound
  have h₁ := hw'.add_min (hv.mul hz.bound)
  rw [zero_add] at h₁
  have hn : w + s.vel w * u ≠ 0 ∨ 1-u ≠ 0 := by
    by_contra! h
    have he := hw.val_det.ne
    apply he
    unfold det
    linear_combination h.1 + s.vel w*h.2
  obtain ⟨b, hb, hb₀, hb₁, he⟩ : ∃ b, min 0 t ≤ b ∧
      VBound p (1-u) b ∧ VBound p (w + s.vel w * u) b ∧
      (VExact p (1-u) b ∨ VExact p (w + s.vel w * u) b) := by
    rcases le_total ‖w + s.vel w * u‖ ‖1-u‖ with h | h
    · have hx : 1-u ≠ 0 := hn.elim
        (fun e => norm_pos_iff.mp ((norm_pos_iff.mpr e).trans_le h)) id
      obtain ⟨b, hb⟩ := VExact.exists (p:=p) hx
      exact ⟨b, hb.bound_iff.mp h₀, hb.bound, hb.bound.of_norm_le h, Or.inl hb⟩
    · have hy : w + s.vel w * u ≠ 0 := hn.elim id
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

lemma row_jet (hw : hex.Root w) (hp : p ≠ 3) (hu : JExact u 0 d) (hd : d ≤ 0) :
    JBound (hex.row w u 0) 0 d ∧ JBound (hex.row w u 1) 0 d := by
  have hv : hex.vd p = 0 := by simp [vd,wild,n,hp]
  have hw' := hw.jet.bound.mono le_rfl (show d ≤ _ by rw [hv,neg_zero]; exact hd)
  have hm := hw.jet_vel.mono le_rfl (show d ≤ _ by rw [hv,neg_zero]; exact hd)
  rw [row_zero,row_one]
  refine ⟨(JExact.one.bound.mono le_rfl hd).sub hu.bound,hw'.add ?_⟩
  exact (hm.mul hu.bound).mono (by simp) (by simp)

lemma row_linear {r s : ℤ} {a b : PadicAlgCl p} (ha : JBound a 0 d)
    (hb : JBound b 0 d) (hd : d ≤ 0) : JBound (a*(r:PadicAlgCl p)-b*(s:PadicAlgCl p)) 0 d := by
  apply JBound.sub
  · exact (ha.mul (JBound.intCast r)).mono (by simp) (by simp [hd])
  exact (hb.mul (JBound.intCast s)).mono (by simp) (by simp [hd])

lemma at_unit (hw : hex.Root w) (hp : p ≠ 3) (hu : JExact u 0 d) (hd : d ≤ 0)
    (hc : 0 ≤ c) (hv : VExact p (F.pivot (hex.row w u)) 0)
    (hx : VBound p (F.cross (hex.row w u)) c) :
    Chart w u (hex.penalty F) c d 0 := by
  obtain ⟨h₀,h₁⟩ := row_jet hw hp hu hd
  have hP : JBound (F.pivot (hex.row w u)) 0 d := row_linear h₀ h₁ hd
  have hC : JBound (F.cross (hex.row w u)) 0 d := by
    rw [Flag.cross,mul_comm,mul_comm (F.α 1:PadicAlgCl p)]
    exact row_linear h₁ h₀ hd
  apply chart hu.val le_rfl hc hv
  exact ((hC.tighten hx).div (hP.exact hv)).mono (by simp) (by simp [hc])

lemma passive (hw : hex.Root w) (hp : p ≠ 3) (hu : JExact (u^3) 0 0) :
    ∃ s : ℝ, Chart w u s 0 0 0 := by
  have h : JExact u 0 0 := by
    have hu' : JExact (u^3) 0 (0-0) := by simpa
    simpa [wild,n,hp] using hu'.of_pow (show VExact p ((3:ℕ) : PadicAlgCl p) 0 by
      simpa [hp] using SquareProfile.threes (p:=p))
  obtain ⟨v,h₀,h₁,hx,hy,he⟩ := row_depth hw h.val
  have hv : v = 0 := by simp [vd,wild,n,hp] at h₀ h₁; linarith
  subst v
  rcases he with h'|h'
  · let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    exact ⟨_,at_unit (F:=F) hw hp h le_rfl le_rfl
      (by simpa [F,bare,Flag.pivot,Flag.β] using h')
      (by simpa [F,bare,Flag.cross,Flag.α] using hy)⟩
  let F := bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
  exact ⟨_,at_unit (F:=F) hw hp h le_rfl le_rfl
    (by simpa [F,bare,Flag.pivot,Flag.β] using h')
    (by simpa [F,bare,Flag.cross,Flag.α] using hx.neg)⟩

end Neighbours
end

/-
Reduction at two to a nearby short flag. Only a valuation bound
is needed for selecting the nearest root. Adapted from Cyclic.LocalNearest.
-/
noncomputable section
namespace Neighbours
open Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : ℕ} [Fact p.Prime] {s : Shape} {w z x M : PadicAlgCl p}
  {c d t : ℝ} {F : Flag}
private def geom (s : Shape) (z y : PadicAlgCl p) :=
  ∑ j ∈ range s.n, z ^ j * y ^ (s.n - 1 - j)

private theorem sum_geom (hw : s.Root w) (z x : PadicAlgCl p) :
    ∑ i ∈ range s.n, geom s z (x * (w^2)^i) = s.n * z ^ (s.n - 1) := by
  cases s <;> norm_num [geom, n, sum_range_succ, Shape.Root, e] at * <;> grind

lemma near_short (hw : hex.Root w) (hp : p ≠ 3) (hu : VExact p z 0)
    (hz : VBound p (z^3-1) c) :
    ∃ x F M, hex.TargetRow w x true F M ∧ VBound p (z-x) c := by
  obtain ⟨x,hx⟩ := exists_target hw true

  have hn : (range hex.n).Nonempty := ⟨0, mem_range.mpr hex.n_pos⟩
  obtain ⟨i, _, hi⟩ := (le_sup'_iff hn).mp
    (hn.norm_sum_le_sup'_norm (fun j ↦ geom hex z (x * (w^2)^j)))
  rw [sum_geom hw] at hi
  obtain ⟨F,M,ht⟩ := hx.rotate hw i
  refine ⟨_,F,M,ht,?_⟩
  have hv := (hex.val_n p).mul (hu.pow (hex.n-1))
  rw [mul_zero,add_zero,show hex.wild p = 0 by simp [wild,n,hp]] at hv
  apply hv.cancel_left
  rw [zero_add]
  change VBound p (z^hex.n-ε true) c at hz
  rw [← ht.pow] at hz
  apply hz.of_norm_le
  rw [norm_mul, ← geom_sum₂_mul, norm_mul (∑ _ ∈ _, _)]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

lemma chart_shallow (hw : hex.Root w) (hp : p ≠ 3)
    (hz : JBound (z^3-1) c d) (hc : 0 < c) (hd : d ≤ 0) :
    Chart w z (hex.weightLog true) c d 0 := by
  have h₀ := VExact.one.add_of_lt hz.val hc
  rw [add_sub_cancel] at h₀
  have h₁ : JExact (z^3) 0 (0-(-d)) := by
    have hr := (hz.mono hc.le le_rfl).add (JExact.one.bound.mono le_rfl hd)
    rw [sub_add_cancel] at hr
    simpa using hr.exact h₀
  have hu : JExact z 0 d := by
    simpa using h₁.of_pow (show VExact p ((3:ℕ):PadicAlgCl p) 0 by
      simpa [hp] using SquareProfile.threes (p:=p))
  obtain ⟨x,F,M,h,hx⟩ := near_short hw hp hu.val hz.val
  have hm : VExact p M 0 := by simpa [vf,vd,wild,n,hp] using h.content.jet.val
  have hi (i) : VBound p (F.β i : PadicAlgCl p) 0 := (JBound.intCast _).val
  have hy : VBound p (-(F.β 1 : PadicAlgCl p) - hex.vel w * F.β 0) 0 :=
    (hi _).neg.sub ((hw.jet_vel.val.mul (hi _)).mono (by norm_num))
  have hv : VBound p (F.pivot (hex.row w z)-M) c := by
    apply ((hx.mul hy).mono (show c ≤ c+0 by simp)).congr
    rw [Flag.pivot,row_zero,row_one]
    linear_combination (F.β 1 : PadicAlgCl p)*h.left - (F.β 0 : PadicAlgCl p)*h.right +
      M * F.det_cast (R := PadicAlgCl p)
  have he := hm.add_of_lt hv hc
  rw [add_sub_cancel] at he
  rw [← h.penalty]
  apply at_unit hw hp hu hd hc.le he
  apply hm.cancel_left
  rw [zero_add,h.cross_eq]
  exact (hw.val_det.bound.mul hx).mono (by simp [vd,wild,n,hp])

end Neighbours
end

/-
At the prime three, the primitive row reduces to the line [1,1].
The shear retaining this half unit of contact follows DeLise, section 6.
-/
noncomputable section
namespace Neighbours
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : ℕ} [Fact p.Prime] {w u : PadicAlgCl p} {c d t : ℝ}

lemma root_three (hp : p = 3) (hw : hex.Root w) :
    JBound (w-1) (1/2) (-1/2) ∧ JBound (w+2) (1/2) (-1/2) := by
  have hv : JBound w 0 (-1/2) := hw.jet.bound.mono le_rfl
    (by norm_num [vd,wild,n,hp])
  have h₁ : VExact p ((w-1)^2) 1 := by
    rw [show (w-1)^2 = -(3*w) by linear_combination third hw]
    simpa using ((threeAt hp).mul hw.padicUnit).neg
  have h₂ : VExact p (w-1) (1/2) := by simpa using h₁.of_pow (by decide)
  have h₃ : VBound p (w+2) (1/2) := by
    rw [show w+2 = w-1+3 by ring]
    exact h₂.bound.add ((threeAt hp).bound.mono (by norm_num))
  have h₄ : JBound (2:PadicAlgCl p) 0 0 := by simpa using JBound.natCast (p:=p) 2
  exact ⟨(hv.sub (JExact.one.bound.mono le_rfl (by norm_num))).tighten h₂.bound,
    (hv.add (h₄.mono le_rfl (by norm_num))).tighten h₃⟩

lemma chart_shear (hw : hex.Root w) (hp : p = 3) (hu : JExact u t (d-1/2))
    (ht : 0 ≤ t) (hd : d ≤ -1/2) (hz : VExact p (1-u) 0) :
    ∃ s, Chart w u s (1/2) d 0 := by
  let F := bare !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have h₀ : F.pivot (hex.row w u) = 1-u := by simp [F,Flag.pivot,bare,Flag.β,row_zero]
  have h₁ : F.cross (hex.row w u) = (w-1)+(w+2)*u := by
    norm_num [F,Flag.cross,bare,Flag.α,row_zero,row_one,vel,e]
    ring
  have hv : VExact p (F.pivot (hex.row w u)) 0 := by rwa [h₀]
  obtain ⟨hr,hs⟩ := root_three hp hw
  have hc : JBound ((w-1)+(w+2)*u) (1/2) d := (hr.mono le_rfl hd).add
    ((hs.mul hu.bound).mono (by linarith) (le_min (by linarith) (by linarith)))
  have hq : JExact (1-u) 0 (d-1/2) :=
    ((JExact.one.bound.mono le_rfl (by linarith)).sub (hu.bound.mono ht le_rfl)).exact hz
  refine ⟨_,chart hu.val ht (by norm_num) hv ?_⟩
  rw [Flag.slope,h₀,h₁]
  exact (hc.div hq).mono (by norm_num) (le_min (by linarith) (by linarith))

end Neighbours
end

/-
A product estimate for the archimedean cost of the four sheets.
-/
noncomputable section
namespace Neighbours
open Real Finset OrderTriple

private lemma skew {r s C : ℝ} (hr : 0 ≤ r) (hc : 40 ≤ C) (hs : C*r ≤ s) :
    (s+r)^3 ≤ (1+3.1/C)*(s^3-r^3) := by
  have h : 40*r ≤ s := (mul_le_mul_of_nonneg_right hc hr).trans hs
  have hs' : 0 ≤ s := by linarith
  have hp : 0 < C := by linarith
  rw [← mul_le_mul_iff_right₀ hp,show C*((1+3.1/C)*(s^3-r^3)) =
    (C+3.1)*(s^3-r^3) by field_simp]
  have h₁ := mul_le_mul_of_nonneg_right hs (show 0 ≤ 3*s^2+3*s*r+2*r^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h (sq_nonneg s)
  have h₃ := mul_le_mul_of_nonneg_right h (mul_nonneg hs' hr)
  have h₄ := mul_le_mul_of_nonneg_right h (sq_nonneg r)
  linarith only [h₁,h₂,h₃,h₄,pow_nonneg hr 3]

variable {y t u : ℂ} {C : ℝ}

lemma dichotomy (h : Point y t u) (hc : 40 ≤ C) (hy : 2000*C^9 < 64*‖y‖) :
    C*‖u‖^2 ≤ 1 ∨ C ≤ ‖u‖^2 := by
  have hp : 1 ≤ C := by linarith
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr h.nonzero
  have ht : ‖t‖ = (‖u‖^2)^3 := by rw [← h.power,norm_pow,← pow_mul]
  have hv := congrArg norm h.mul
  rw [norm_mul,norm_pow,norm_neg,norm_mul,norm_mul,norm_pow] at hv
  norm_num at hv
  have h₁ := norm_sub_le t 1
  have h₉ := norm_sub_le t 9
  norm_num at h₁ h₉
  rcases le_total ‖t‖ 1 with hs|hs
  · left
    have he : 64*‖y‖*‖t‖^3 ≤ 2*10^3 := by
      rw [← hv]
      gcongr <;> linarith
    rw [ht,← pow_mul,show 3*3 = 9 by decide] at he
    by_contra! hn
    have hw := pow_le_pow_left₀ (by norm_num) hn.le 9
    rw [one_pow,mul_pow] at hw
    linarith only [he,hw,mul_lt_mul_of_pos_right hy (show 0 < (‖u‖^2)^9 by positivity)]
  right
  have he : 64*‖y‖*‖t‖^3 ≤ 2*‖t‖*(10*‖t‖)^3 := by
    rw [← hv]
    gcongr <;> linarith
  have hlarge : 64*‖y‖ ≤ 2000*‖t‖ := by
    apply le_of_mul_le_mul_right _ (show 0 < ‖t‖^3 from pow_pos (by linarith) 3)
    linarith only [he]
  rw [ht] at hlarge
  by_contra! hn
  have hq : (‖u‖^2)^3 ≤ C^9 :=
    (pow_le_pow_left₀ (sq_nonneg _) hn.le _).trans (pow_le_pow_right₀ hp (by decide))
  linarith

lemma sheet_bound (h : Point y t u) (hc : 40 ≤ C) (hy : 2000*C^9 < 64*‖y‖) :
    6*termInfinity (u^3) 1 ≤ log ‖t-1‖ + 3.1/C := by
  have hc' : 0 < C := by linarith
  have hy' : y ≠ 0 := norm_ne_zero_iff.mp (show ‖y‖ ≠ 0 by
    have : 0 < 2000*C^9 := by positivity
    linarith)
  have hn := norm_pos_iff.mpr (h.neqs hy').1
  have ht : ‖t‖ = (‖u‖^2)^3 := by rw [← h.power,norm_pow,← pow_mul]
  have he : (1+‖u‖^2)^3 ≤ (1+3.1/C)*‖t-1‖ := by
    rcases dichotomy h hc hy with he|he
    · apply (skew (sq_nonneg _) hc he).trans
      gcongr
      rw [one_pow,← ht,← norm_one (α:=ℂ),norm_sub_rev]
      exact norm_sub_norm_le _ _
    rw [add_comm]
    apply (skew zero_le_one hc (by rwa [mul_one])).trans
    gcongr
    rw [one_pow,← ht,← norm_one (α:=ℂ)]
    exact norm_sub_norm_le _ _
  have hr := log_le_log (by positivity) he
  rw [log_pow,log_mul (by positivity) hn.ne'] at hr
  have hz := log_le_sub_one_of_pos (show 0 < 1+3.1/C by positivity)
  rw [termInfinity,norm_one,one_rpow,norm_pow,← rpow_natCast_mul (norm_nonneg _),
    show (3:ℕ)*(2/3:ℝ) = 2 by norm_num,rpow_two,add_comm]
  norm_num only [Nat.cast_ofNat] at hr
  linarith

def signed {K : Type*} [Field K] (u : Sheet → K) (i : Index) := if i.2 then -u i.1 else u i.1

lemma signed_map {K L : Type*} [Field K] [Field L] (σ : K →+* L) (u : Sheet → K) (i : Index) :
    σ (signed u i) = signed (fun j => σ (u j)) i := by unfold signed; split <;> simp

lemma Family.signed {K : Type*} [Field K] {y : K} {t u : Sheet → K} (h : Family y t u)
    (i : Index) : Point y (t i.1) (Neighbours.signed u i) := by
  unfold Neighbours.signed
  split
  · exact (h.pt _).minus
  exact h.pt _

lemma Family.arch {t u : Sheet → ℂ} (h : Family y t u) (hc : 40 ≤ C)
    (hy : 2000*C^9 < 64*‖y‖) :
    3*∑ i : Index, termInfinity (Neighbours.signed u i ^ 3) 1 ≤
      log ‖y‖ + 6*log 2 + 12.4/C := by
  have hy' : y ≠ 0 := norm_ne_zero_iff.mp (show ‖y‖ ≠ 0 by
    have : 0 < C := by linarith
    have : 0 < 2000*C^9 := by positivity
    linarith)
  have hv := sum_le_sum (s:=univ) (fun i _ => sheet_bound (h.pt i) hc hy)
  have hp : ∑ j, log ‖t j-1‖ = 6*log 2 + log ‖y‖ := by
    rw [← Real.log_prod (fun i _ => norm_ne_zero_iff.mpr ((h.pt i).neqs hy').1),
      ← norm_prod, h.one,norm_mul]
    norm_num
    rw [log_mul (by norm_num) (norm_ne_zero_iff.mpr hy'),
      show (64:ℝ) = 2^6 by norm_num, log_pow]
    norm_num
  rw [← Finset.mul_sum,Finset.sum_add_distrib,hp,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  rw [Fintype.sum_prod_type]
  have hz (i : Sheet) : ∑ j : Bool, termInfinity (Neighbours.signed u (i,j)^3) 1 =
      2*termInfinity (u i^3) 1 := by
    simp [Neighbours.signed,termInfinity,norm_pow,two_mul]
  simp_rw [hz]
  rw [← Finset.mul_sum]
  norm_num only [Nat.cast_ofNat] at hv
  rw [show 12.4/C = 4*(31/10/C) by ring]
  linarith only [hv]

end Neighbours
end

/-
The local accounting is independent of the frequency profile.
-/
noncomputable section
namespace Neighbours
open Real Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

abbrev Rate := ℝ → ℝ → ℝ → ℝ → Prop
variable {p : ℕ} [Fact p.Prime] {w u : PadicAlgCl p} {R : Rate}
  {s c d r a b g q m : ℝ}

def Net (R : Rate) (w u : PadicAlgCl p) (g : ℝ) : Prop :=
  ∃ s c d r a, Chart w u s c d r ∧ 0 ≤ c ∧ d ≤ c ∧ R s c d a ∧ g ≤ a+r

def Pair (R : Rate) (w u : PadicAlgCl p) (g : ℝ) : Prop :=
  ∃ a b, Net R w u a ∧ Net R w (-u) b ∧ g ≤ a+b

lemma Pair.flip (he : Pair R w (-u) g) : Pair R w u g := by
  obtain ⟨a,b,ha,hb,h⟩ := he
  rw [neg_neg] at hb
  exact ⟨b,a,hb,ha,by linarith⟩

lemma Net.pair (h₁ : Net R w u a) (h₂ : Net R w (-u) b) (h : g ≤ a+b) :
    Pair R w u g := ⟨_,_,h₁,h₂,h⟩

lemma Chart.net (h : Chart w u s c d r) (hc : 0 ≤ c) (hd : d ≤ c)
    (hr : R s c d a) (hg : g ≤ a+r) : Net R w u g :=
  ⟨_,_,_,_,_,h,hc,hd,hr,hg⟩

def Lease (R : Rate) (m g : ℝ) : Prop :=
  ∃ a b, R (hex.weightLog true) m (m-1) a ∧
    R (hex.weightLog false) m (m-1) b ∧ g ≤ a+b

def Lease3 (R : Rate) (m g : ℝ) : Prop :=
  ∃ a b, R (hex.weightLog true) (m-3/2) (m-3/2-1) a ∧
    R (hex.weightLog false) (m-1/2) (m-1/2-1) b ∧ g ≤ a+b+1/2

lemma Lease.forward (hr : Lease R m g) (hw : hex.Root w)
    (hp : p ≠ 3) (hm : 0 < m) (hj : JBound (u^3-1) m (m-1)) : Pair R w u g := by
  obtain ⟨a,b,ha,hb,h⟩ := hr
  have ht := chart_ordinary hw hp (b:=true) hj hm
  have hf := chart_ordinary hw hp (turn hj) hm
  exact ⟨a,b,ht.net hm.le (by linarith) ha (by linarith),
    hf.net hm.le (by linarith) hb (by linarith),h⟩

lemma Lease.use (hr : Lease R m g) (hw : hex.Root w) (hp : p ≠ 3) (hm : 0 < m)
    (hj : JBound (u^3-1) m (m-1) ∨ JBound ((-u)^3-1) m (m-1)) : Pair R w u g := by
  rcases hj with ht|ht
  · exact hr.forward hw hp hm ht
  exact (hr.forward hw hp hm ht).flip

lemma Lease3.forward (hr : Lease3 R m g) (hw : hex.Root w)
    (hp : p = 3) (hm : 3 ≤ m) (hj : JBound (u^3-1) m (m-1)) : Pair R w u g := by
  obtain ⟨a,b,ha,hb,h⟩ := hr
  have ht := chart_three hw hp (b:=true) hj hm
  have hf := chart_three hw hp (turn hj) hm
  rw [show OrderTriple.contact3 true m = m-3/2 by norm_num [OrderTriple.contact3, OrderTriple.extra]; ring,show OrderTriple.extra true = 1/2 by rfl] at ht
  rw [show OrderTriple.contact3 false m = m-1/2 by simp [OrderTriple.contact3, OrderTriple.extra],show OrderTriple.extra false = 0 by rfl] at hf
  exact ⟨a+1/2,b,ht.net (by linarith) (by linarith) ha le_rfl,
    hf.net (by linarith) (by linarith) hb (by linarith),by linarith⟩

lemma Lease3.use (hr : Lease3 R m g) (hw : hex.Root w) (hp : p = 3) (hm : 3 ≤ m)
    (hj : JBound (u^3-1) m (m-1) ∨ JBound ((-u)^3-1) m (m-1)) : Pair R w u g := by
  rcases hj with ht|ht
  · exact hr.forward hw hp hm ht
  exact (hr.forward hw hp hm ht).flip

def Earn (R : Rate) (w : PadicAlgCl p) (u : Sheet → PadicAlgCl p) (g : ℝ) : Prop :=
  ∃ f : Index → ℝ, (∀ i, Net R w (signed u i) (f i)) ∧ g ≤ 3*∑ i, f i

lemma earn {u : Sheet → PadicAlgCl p} {f : Sheet → ℝ} (he : ∀ j, Pair R w (u j) (f j))
    (ht : g ≤ 3*∑ j, f j) : Earn R w u g := by
  choose a b ha hb hh using he
  refine ⟨fun i => if i.2 then b i.1 else a i.1,?_,?_⟩
  · rintro ⟨j,t⟩
    cases t
    · exact ha _
    exact hb _
  rw [Fintype.sum_prod_type]
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  simpa [add_comm] using hh i

end Neighbours
end

/-
The quadratic character of conductor three separates marked directions.
The splitting argument follows Goldbach.FctBalanced.Separate.
-/
noncomputable section
namespace Neighbours
open OrderTriple OrderTriple.Quadratic
open NumberField Filter Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

lemma nonsquare : ¬ IsSquare (-3 : ℚ) := by
  rintro ⟨r,hr⟩
  nlinarith [sq_nonneg r]

lemma prim {K : Type} [Field K] [CharZero K] {w : K}
    (hw : Shape.hex.Root w) : IsPrimitiveRoot w 3 := by
  refine .mk_of_lt w (by decide) (cube hw) ?_
  intro n hn hn' h
  have he := third hw
  interval_cases n
  · rw [pow_one] at h
    rw [h] at he
    norm_num at he
  have e := cube hw
  rw [pow_succ,h,one_mul] at e
  rw [e] at he
  norm_num at he

lemma rad {K : Type} [Field K] {w : K}
    (hw : Shape.hex.Root w) : (2*w+1)^2 = -3 := by
  linear_combination 4*third hw

lemma adequate : Adequate 3 (-3) := by
  intro E _ _ ζ h
  have he : ζ^2+ζ+1 = 0 := (mul_eq_zero.mp
    (show (ζ-1)*(ζ^2+ζ+1) = 0 by linear_combination h.pow_eq_one)).resolve_left
      (sub_ne_zero.mpr (h.ne_one (by decide)))
  refine ⟨2*ζ+1,?_⟩
  norm_num
  linear_combination -4*he

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {w t : K}

def Separated (w t : K) := ∀ σ τ : Gal(K/ℚ), σ t = τ t → σ w = τ w

lemma nonrational (hw : Shape.hex.Root w) (h : Separated w t) (r : ℚ) : t ≠ r := by
  intro he
  obtain ⟨τ,hτ⟩ := moves nonsquare (x:=2*w+1) (by norm_num; exact rad hw)
  apply hτ
  have hh : τ w = w := h τ 1 (by simp [he])
  simp [hh,map_ofNat]

lemma splitting (hw : Shape.hex.Root w) (h : Separated w t) : Nonempty (Split t) := by
  have hζ := prim hw
  refine ⟨3,inferInstance,choices hζ t,?_,?_⟩
  · intro y
    by_cases hn : (choices hζ t y).Nonempty
    · obtain ⟨a,ha⟩ := hn
      obtain ⟨τ,_,hτ⟩ := choice_spec hζ ha
      have hsub : choices hζ t y ⊆ choices hζ (2*w+1) (τ (2*w+1)) := by
        intro b hb
        obtain ⟨σ,rfl,hσ⟩ := choice_spec hζ hb
        have he : σ (2*w+1) = τ (2*w+1) := by simp [h σ τ (hσ.trans hτ.symm),map_ofNat]
        rw [← he]
        exact choice_mem hζ _ _
      exact (Nat.mul_le_mul_left 2 (card_le_card hsub)).trans
        (half hζ adequate nonsquare (by norm_num; exact rad hw) _)
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  filter_upwards [frob_residues hζ] with v hv
  exact ⟨_,choice_mem hζ _ _,hv⟩

local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

def Identifies (i t : Qbar) :=
  ∀ σ τ : Qbar →+* ℂ, σ t = τ t → σ i = τ i

lemma totally_complex {K : Type} [Field K] {s : Shape} {w : K} (h : s.Root w) :
    IsTotallyComplex K := by
  constructor
  intro v
  refine ⟨v.embedding, fun hv ↦ ?_, v.mk_embedding⟩
  exact (h.map v.embedding).conj_ne (RingHom.congr_fun hv w)

omit [IsGalois ℚ K] in
lemma sep (f : K →+* Qbar) {i t : K} (h : Identifies (f i) (f t)) :
    Separated i t := by
  intro σ τ he
  let η : K →+* ℂ := Classical.ofNonempty
  obtain ⟨σ',hσ⟩ := Emb.exists_comp_eq f (η.comp σ.toRingEquiv.toRingHom)
  obtain ⟨τ',hτ⟩ := Emb.exists_comp_eq f (η.comp τ.toRingEquiv.toRingHom)
  have hh (x : K) : σ' (f x) = η (σ x) := DFunLike.congr_fun hσ x
  have ht (x : K) : τ' (f x) = η (τ x) := DFunLike.congr_fun hτ x
  exact η.injective ((hh i).symm.trans ((h σ' τ' (by rw [hh,ht,he])).trans (ht i)))

lemma Point.identified {y : ℕ} {w t u : Qbar} (hy : Safe (y:Qbar))
    (hw : Shape.hex.Root w) (h : Point (y:Qbar) t u) : Identifies w (mark w u) := by
  intro σ τ he
  rw [map_mark,map_mark] at he
  have hg := h.map τ
  rw [map_natCast,← map_natCast σ] at hg
  exact identifies (hy.map σ) (root_map σ hw) (root_map τ hw) (h.map σ) hg he

end Neighbours
end

/-
The arithmetic inputs for consecutive integers.
-/
noncomputable section
namespace Neighbours
open OAI.NumberTheory.Beal OrderTriple
open SquareProfile (toll)
variable {p : ℕ} [Fact p.Prime] {n k : ℕ}

lemma toFull (h : ∀ q ∈ n.primeFactors, q^k ∣ n) (hn : 0 < n) : Full k n :=
  fun q hq hd => (hq.pow_dvd_iff_le_factorization hn.ne').mp
    (h q (Nat.mem_primeFactors.mpr ⟨hq,hd,hn.ne'⟩))

lemma nat_jet (hn : 0 < n) :
    JExact (n:PadicAlgCl p) (n.factorization p)
      ((n.factorization p:ℝ)-toll (n.factorization p)) := by
  have hp : p.Prime := Fact.out
  by_cases h : p ∣ n
  · have hv : (n.factorization p:ℝ) ≠ 0 := by
      exact_mod_cast (hp.factorization_pos_of_dvd hn.ne' h).ne'
    rw [toll,ite_eq_right hv,Nat.factorization_def _ hp]
    exact JExact.natCast hn.ne'
  rw [vanishes h]
  have he := int_unit (p:=p) (X:=(n:ℤ)) (by simp : (n:ℤ).natAbs = n) hn h
  simpa [toll] using he

lemma arithmetic (hn : 0 < n) (hx : Full 2 n) (hy : Full 3 (n+1)) :
    Entry ((n+1:ℕ):PadicAlgCl p) (n.factorization p) ((n+1).factorization p) := by
  have hp : p.Prime := Fact.out
  have hco : n.Coprime (n+1) := Nat.coprime_self_add_right.mpr n.coprime_one_right
  constructor
  · rw [Nat.cast_add,Nat.cast_one,show 1-((n:PadicAlgCl p)+1) = -n by ring]
    exact (nat_jet hn).neg
  · exact nat_jet (by omega)
  · by_cases h : p ∣ n
    · exact .inr (by exact_mod_cast hx p hp h)
    exact .inl (by simp [vanishes h])
  · by_cases h : p ∣ n+1
    · have he := hy p hp h
      norm_cast
      omega
    exact .inl (by simp [vanishes h])
  · by_cases h : p ∣ n
    · exact .inr (by simp [vanishes (cop_not hco h)])
    exact .inl (by simp [vanishes h])
  intro he
  rcases Nat.even_or_odd n with h|h
  · exact .inl (by exact_mod_cast hx p hp (he ▸ even_iff_two_dvd.mp h))
  have hh : Even (n+1) := h.add_odd odd_one
  right
  exact_mod_cast hy p hp (he ▸ even_iff_two_dvd.mp hh)

lemma safe_big {K : Type*} [Field K] [CharZero K] (hn : 32 ≤ n) : Safe (n:K) := by
  refine ⟨by exact_mod_cast (show n ≠ 0 by omega),?_,?_,?_⟩
  · exact_mod_cast (show 4*n ≠ 125 by omega)
  · exact_mod_cast (show 27*n ≠ 125 by omega)
  have h : 27*(n:ℤ) ≠ -512 := by omega
  exact_mod_cast h

end Neighbours
end
