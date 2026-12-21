import Conjectures.Erdos.Oai14OrderTriple.Covers

/-
SPDX-License-Identifier: Apache-2.0
The dihedral cover off the two measured divisors.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {w x y z : PadicAlgCl p}

lemma net_unit (k : Cover) (hp : p ≠ 3) (hw : hex.Root w) (hz : JExact (z^3) 0 0) :
    Net k w z 0 := by
  apply net_off (d := 0) (m := 0) (D := 0) hw (by simpa using hz)
    (fun h => (hp h).elim) _ _ (fun s => Offer.trivial k s p)
  all_goals simp [vd,wild,n,hp]

lemma net_at_three (k : Cover) (hp : p = 3) (hw : hex.Root w)
    {d : ℝ} (hz : JExact (z^3) 0 d) (hd : 0 ≤ d)
    (h : VExact p (z^3 - 1) 0) :
    Net k w z (if k = .D then -7/78 else -5/36) := by
  refine net_off (d := -1/2) (m := 0) (D := 0) hw
    (hz.mono (by linarith)) (fun _ _ => h) ?_ ?_ ?_
  · norm_num [vd,wild,n,hp]
  · norm_num [vd,wild,n,hp]
  intro s
  rw [hp]
  cases k
  · exact Offer.half_D3 s
  · exact Offer.half_X3 s

def awayD (p : ℕ) : ℝ := if p = 2 then 4/13 else if p = 3 then -7/78 else 0

lemma local_D_unit (hp : p ≠ 2) (hw : hex.Root w)
    (hx : JExact (x^2) 0 0) (hy : JExact (y^2) 0 0)
    (ht : VExact p (x^2-y^2) 0) : Local .D w (x+y) (x-y) (awayD p) := by
  have h₁ := square_unit hx hp
  have h₂ := square_unit hy hp
  obtain ⟨ha,hb⟩ := unit_add_sub h₁ h₂ ht
  apply local_zeros ha.val hb.val
  intro u hu
  have h₃ : JExact (u^3) 0 0 := by rw [hu]; simpa using ha.div hb
  by_cases he : p = 3
  · have h₄ : VExact p (u^3-1) 0 := by
      rw [hu,show (x+y)/(x-y)-1 = 2*y/(x-y) by field_simp [hb.val.ne]; ring]
      simpa using ((two_unit hp).mul h₂.val).div hb.val
    simpa [awayD,he] using net_at_three .D he hw h₃ le_rfl h₄
  rw [awayD,ite_eq_right hp,ite_eq_right he]
  exact net_unit .D he hw h₃

lemma net_far (hw : hex.Root w) {m : ℝ} (hm : 3 ≤ |m|) (hz : JExact (z^3) m (m-1))
    (k : Cover) :
    Net k w z (if p = 3 then (if k = .D then -7/78 else -5/36) else 0) := by
  have hne : m ≠ 0 := by rintro rfl; norm_num at hm
  by_cases he : p = 3
  · rw [ite_eq_left he]
    refine net_off (d := -1/2) hw hz (fun _ h => (hne h).elim) ?_ ?_ ?_
    · norm_num [vd,wild,n,he]
    · norm_num [vd,wild,n,he]; linarith
    intro s
    rw [he]
    cases k
    · exact Offer.half_D3 s
    · exact Offer.half_X3 s
  rw [ite_eq_right he]
  refine net_off (d := 0) hw hz (fun _ h => (hne h).elim) ?_ ?_
    (fun s => Offer.trivial k s p)
  · norm_num [vd,wild,n,he]
  · norm_num [vd,wild,n,he]; linarith

lemma net_far_D (hw : hex.Root w) {m : ℝ}
    (hm : 3 - 2 * (if p = 2 then 1 else 0 : ℝ) ≤ |m|)
    (hz : JExact (z^3) m (m-1)) :
    Net .D w z (awayD p - (if p = 2 then 1 else 0)/3) := by
  by_cases hp : p = 2
  · have hne : m ≠ 0 := by rintro rfl; norm_num [hp] at hm
    norm_num [hp] at hm
    refine net_off (d := -2/3) hw hz (fun _ h => (hne h).elim) ?_ ?_ ?_
    · norm_num [vd,wild,n,hp]
    · norm_num [vd,wild,n,hp]; linarith
    intro s
    rw [awayD,hp]
    exact Offer.off_D2 s
  simp only [ite_eq_right hp,mul_zero,sub_zero] at hm
  simpa [awayD,hp] using net_far hw hm hz .D

lemma local_D_away (hw : hex.Root w) {m : ℝ} (hm : 3 ≤ m)
    (hy : JExact (y^2) 0 0) (ht : JExact (x^2-y^2) m (m-1)) :
    Local .D w (x+y) (x-y) (awayD p) := by
  let r : ℝ := if p = 2 then 1 else 0
  have hr : r ≤ 1 := by unfold r; split <;> norm_num
  have hh := ht.peel_sq (root_square hy) VExact.two (by change r < m; linarith)
    (by change r ≤ m-r; linarith)
  rcases hh with ⟨hb,ha⟩|⟨ha,hb⟩
  · refine local_given (r := awayD p-r/3) ha.val hb.val ?_ ?_
    · intro u hu
      apply net_far_D hw (m := r-(m-r))
      · exact le_trans (by change 3-2*r ≤ -(r-(m-r)); linarith) (neg_le_abs _)
      rw [hu]
      exact ha.div_loss hb
    change awayD p ≤ awayD p-r/3+min r (m-r)/3
    rw [min_eq_left (by linarith)]
    linarith
  · refine local_given (r := awayD p-r/3) ha.val hb.val ?_ ?_
    · intro u hu
      apply net_far_D hw (m := m-r-r)
      · exact le_trans (by change 3-2*r ≤ m-r-r; linarith) (le_abs_self _)
      rw [hu]
      exact ha.div_loss hb
    change awayD p ≤ awayD p-r/3+min (m-r) r/3
    rw [min_eq_right (by linarith)]
    linarith

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
The endpoint b = 3/2 at the short flag above three.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {w ρ z q : PadicAlgCl p}

lemma val_three (hp : p = 3) : VExact p (3:PadicAlgCl p) 1 := by
  simpa [hp] using (VExact.prime (p:=p) Nat.prime_three)

lemma rho_sq (hw : hex.Root w) : (hex.det w)^2 = -3 := by
  simp [Root,det,vel,e] at *
  linear_combination 4*hw

lemma root_one_offset (hp : p = 3) (h : VBound p (z^3-1) (3/2)) :
    VBound p (z-1) (1/2) := by
  by_cases e : z-1 = 0
  · rw [e]
    exact VBound.zero
  obtain ⟨a,ha⟩ := VExact.exists (p:=p) e
  have h₁ : VExact p z 0 := by
    have ht : VExact p (z^3) 0 := by simpa using VExact.one.add_of_lt h (by norm_num)
    simpa using ht.of_pow (by decide)
  by_contra hn
  have ht := lt_of_not_ge (mt ha.bound_iff.mpr hn)
  have h₂ := ((val_three hp).mul h₁).mul ha
  have h₃ := (ha.pow 3).add_of_lt h₂.bound (by push_cast; linarith)
  rw [show (z-1)^3+3*z*(z-1) = z^3-1 by ring] at h₃
  have he := h₃.bound_iff.mp h
  push_cast at he
  linarith

lemma implicit_cube (hp : p = 3) (hq : VBound p q 0) (hρ : JExact ρ (1/2) (-1/2))
    (he : JBound (q^3-ρ*q^2-q) 0 (-1/2)) : JBound q 0 (-1/2) := by
  have h₁ : VBound p (3*q^2) (1/2) :=
    ((val_three hp).bound.mul (hq.pow 2)).mono (by norm_num)
  have h₂ : VBound p (2*ρ*q) (1/2) := by
    have ht : VBound p (2:PadicAlgCl p) 0 := by simpa using (VBound.natCast (p:=p) (K:=PadicAlgCl p) 2)
    simpa using (ht.mul hρ.val.bound).mul hq
  have hd : VExact p (3*q^2-2*ρ*q-1) 0 := by
    rw [sub_eq_add_neg _ 1,add_comm]
    exact VExact.one.neg.add_of_lt (h₁.sub h₂) (by norm_num)
  refine ⟨hq,fun j => ?_⟩
  have hq' := j.proxy hq
  have ha := hq'.pow 3
  have hb := (j.proxy (hρ.val.bound.mono (by norm_num : (0:ℝ) ≤ 1/2))).mul (hq'.pow 2)
  rw [mul_zero] at ha
  rw [mul_zero,add_zero] at hb
  have hh := (((ha.sub hb).sub hq').der_iff (by norm_num : (-1:ℝ)/2 ≤ 0)).mp (he.der j)
  have h₃ := (hq.pow 2).coe.mul (hρ.der j)
  rw [mul_zero,zero_add] at h₃
  apply hd.coe.cancel_left
  rw [zero_add]
  apply (hh.add h₃).congr
  norm_num [PadicComplex.coe_eq,map_ofNat]
  ring

lemma normalized_short (hp : p = 3) (hw : hex.Root w)
    (hv : VBound p (z^3-1) (3/2)) (he : JBound ((z^3-1)/(hex.det w)^3) 0 (-1/2)) :
    JBound ((z-1)/hex.det w) 0 (-1/2) := by
  have hρ : JExact (hex.det w) (1/2) (-1/2) := by
    have hd := hw.jet_det
    norm_num [vd,wild,n,hp] at hd
    rw [neg_div]; exact hd
  have ht : VBound p ((z-1)/hex.det w) 0 := by
    simpa using (root_one_offset hp hv).div hρ.val
  apply implicit_cube hp ht hρ
  convert he using 1
  have hn := hρ.val.ne
  field_simp
  linear_combination -(z-1)*z*(rho_sq hw)

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Integral charts at 3 for the exceptional short-flag endpoint on D.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Spectral OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {w z x y r : PadicAlgCl p}

lemma net_short_chart (hp : p = 3) (F : Flag) (hz : VExact p z 0)
    (hr : VExact p r (1/2)) (hx : JExact x 0 (-1/2)) (hy : JBound y 0 (-1/2))
    (ha : F.pivot (hex.row w z) = r*x) (hb : F.cross (hex.row w z) = r*y) :
    Net .D w z (-7/78 + 1/2) := by
  have h₁ : VExact p (F.pivot (hex.row w z)) (1/2) := by
    rw [ha]; simpa using hr.mul hx.val
  have h₂ : VBound p (F.cross (hex.row w z)) (1/2) := by
    rw [hb]; simpa using hr.bound.mul hy.val
  refine ⟨F,0,-1/2,-7/78,le_rfl,by norm_num,h₁.ne,?_,?_,?_⟩
  · rw [Flag.slope,ha,hb,mul_div_mul_left _ _ hr.ne]
    simpa using hy.div hx
  · rw [hp]
    exact Offer.half_D3 _
  rw [corr_eq hz h₁ h₂,mul_div_cancel_right₀ _ (log_prime_pos p).ne']
  simp

lemma net_short_three (hp : p = 3) (hw : hex.Root w)
    (hv : VBound p (z^3-1) (3/2)) (he : JBound ((z^3-1)/(hex.det w)^3) 0 (-1/2)) :
    Net .D w z (-7/78 + 1/2) := by
  let q := (z-1)/hex.det w
  have hr : VExact p (hex.det w) (1/2) := by
    have hh := hw.val_det
    rw [show hex.vd p = 1/2 by norm_num [vd,wild,n,hp]] at hh
    exact hh
  have hz : VExact p z 0 := by
    have ht : VExact p (z^3) 0 := by simpa using VExact.one.add_of_lt hv (by norm_num)
    simpa using ht.of_pow (by decide)
  have hq : JBound q 0 (-1/2) := normalized_short hp hw hv he
  let a := hex.vel w
  have ha : JBound a 0 (-1/2) := by
    have ht := hw.jet_vel
    norm_num [vd,wild,n,hp] at ht
    rw [neg_div]
    exact ht
  have hb : JBound (1+a*q) 0 (-1/2) := by
    have h₁ : JBound (1 : PadicAlgCl p) 0 (-1/2) :=
      JExact.one.bound.mono le_rfl (by norm_num)
    exact h₁.add (by simpa using ha.mul hq)
  have eq : hex.det w*q = z-1 := mul_div_cancel₀ _ hr.ne
  have h₁ : hex.row w z 0 = hex.det w*(-q) := by rw [row_zero,mul_neg,eq]; ring
  have h₂ : hex.row w z 1 = hex.det w*(1+a*q) := by
    rw [row_one, mul_add,mul_one,mul_left_comm (hex.det w) a,eq]
    unfold a det
    ring
  by_cases h : VExact p q 0
  · let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    apply net_short_chart hp F hz hr (hq.exact h).neg hb
    · simpa [F,bare,Flag.pivot,Flag.β] using h₁
    · simpa [F,bare,Flag.cross,Flag.α] using h₂
  have h₃ : VExact p (1+a*q) 0 := by
    by_cases hq₀ : q = 0
    · rw [hq₀,mul_zero,add_zero]
      exact VExact.one
    obtain ⟨t,ht⟩ := VExact.exists (p:=p) hq₀
    have ht' : 0 < t := lt_of_le_of_ne (ht.bound_iff.mp hq.val)
      (fun e => h (e.symm ▸ ht))
    exact VExact.one.add_of_lt (ha.val.mul ht.bound) (by linarith)
  let F := bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
  apply net_short_chart hp F hz hr (hb.exact h₃) hq
  · simpa [F,bare,Flag.pivot,Flag.β] using h₂
  · simp [F,bare,Flag.cross,Flag.α,h₁]

lemma normalized_radical (hp : p = 3) (hw : hex.Root w)
    (hy : VExact p y (3/2)) (hq : ∃ v : ℚ, y^2 = v) :
    JExact (y/(hex.det w)^3) 0 0 := by
  have hr : VExact p (hex.det w) (1/2) := by
    have hh := hw.val_det
    rw [show hex.vd p = 1/2 by norm_num [vd,wild,n,hp]] at hh
    exact hh
  have ht := hy.div (hr.pow 3)
  norm_num at ht
  apply square_unit _ (by omega)
  obtain ⟨v,hv⟩ := hq
  have he : (y/(hex.det w)^3)^2 = ((v/(-3)^3:ℚ) : PadicAlgCl p) := by
    rw [div_pow,← pow_mul,mul_comm (3:ℕ),pow_mul,rho_sq hw,hv]
    push_cast
    rfl
  rw [he]
  apply rational_unit
  rw [← he]
  simpa using ht.pow 2

lemma net_three_boundary (hp : p = 3) (hw : hex.Root w)
    (hy : JExact y (3/2) (3/2-1)) (hq : ∃ v : ℚ, y^2 = v)
    (hz : z^3-1 = 2*y/(1-y)) : Net .D w z (-7/78+1/2) := by
  have hu := JExact.one.sub_of_lt hy.bound (by norm_num)
  have h₂ : JExact (2:PadicAlgCl p) 0 0 :=
    (show JBound (2:PadicAlgCl p) 0 0 by simpa using (JBound.natCast (p:=p) 2)).exact
      (two_unit (by omega))
  apply net_short_three hp hw
  · rw [hz]; simpa using (h₂.val.mul hy.val).bound.div hu.val
  rw [hz,show 2*y/(1-y)/(hex.det w)^3 = 2*(y/(hex.det w)^3)/(1-y) by ring]
  have hh := (h₂.mul (normalized_radical hp hw hy.val hq)).bound.div (hu.mono (show (0:ℝ) ≤ _ by norm_num))
  norm_num at hh
  exact hh.mono le_rfl (by norm_num)

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
The dihedral fibre over a prime dividing either measured term.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {w x y z r : PadicAlgCl p} {m : ℕ} {j : Bool}

def paidD (j : Bool) (p m : ℕ) : ℝ :=
  if p = 2 then m*rateD j + twoSave j
  else if p = 3 then m*rateD j - 7/78
  else m*rateD j - (if m = 3 then 3 else 0)*lossD j

lemma cube_diff {t v D : ℝ} (hD : 1 ≤ D)
    (ht : 0 < t) (hr : JExact r t (t-D)) (hv : VExact p (2:PadicAlgCl p) v)
    (hz : z^3 - ε j = ε j * (2*r/(1-r))) :
    JBound (z^3-ε j) (v+t) (v+t-D) := by
  have h₁ : JExact (2:PadicAlgCl p) v (v-D) := (JExact.two_of hv).mono (by linarith)
  have h₂ : JExact (1-r) 0 (0-D) := (JExact.one.sub_of_lt hr.bound ht).mono
    (le_min (by linarith) (by linarith))
  have h₃ : JExact (ε j : PadicAlgCl p) 0 (0-D) := (exact_eps p j).mono (by linarith)
  rw [hz]
  simpa only [sub_zero,zero_add] using
    (h₃.mul_loss ((h₁.mul_loss hr).div_loss h₂)).bound

lemma active3 {b : ℝ} (hp : p = 3) (hw : hex.Root w)
    (hb : 3/2 ≤ b) (hb' : j = true → 2 ≤ b)
    (hz : JBound (z^3-ε j) b (b-1)) {g : ℝ} {k : Cover}
    (ho : Offer (fee j) (contact3 j b) (der3 j b) k 3 g) :
    Net k w z (g + extra j) := by
  have hf : hex.vf p j = extra j := by cases j <;> norm_num [vf,vd,wild,n,hp,extra]
  have hd : der3 j b = contact3 j b - 1 := by
    apply max_eq_left
    cases j <;> norm_num [contact3,extra] at * <;> linarith
  rw [hd,← hp] at ho
  rw [← hf]
  apply net_active hw hz _ _ _ ho
  · rw [hf]
    cases j <;> norm_num [extra,wild,n,hp] at * <;> linarith
  · norm_num [vd,wild,n,hp]; linarith
  · unfold depth
    rw [hf]
    norm_num [contact3,vd,wild,n,hp]
    ring

lemma active_large {b : ℝ} (hp : p ≠ 3) (hw : hex.Root w)
    (hb : 0 < b) (hz : JBound (z^3-ε j) b (b-1)) {g : ℝ} {k : Cover}
    (ho : Offer (fee j) b (b-1) k p g) : Net k w z g := by
  have hv : hex.vf p j = 0 := by simp [vf,vd,wild,n,hp]
  have ht : hex.vf p j < b - hex.wild p := by simpa [hv,wild,n,hp]
  have ht' : hex.vd p ≤ b - hex.wild p := by simpa [vd,wild,n,hp] using hb.le
  have he : b = hex.depth p j b := by simp [depth,hv,wild,vd,n,hp]
  simpa only [hv,add_zero] using net_active hw hz ht ht' he ho

lemma D_near (hw : hex.Root w) (hm : 3 ≤ m)
    (hr : JExact (r^2) m ((m:ℝ)-1)) (hq : ∃ v : ℚ, r^2 = v)
    (hz : z^3 - ε j = ε j * (2*r/(1-r))) :
    Net .D w z (paidD j p m) := by
  have h₀ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ)/2 := by linarith
  have ht := hr.of_pow (show VExact p ((2:ℕ):PadicAlgCl p)
    (if p = 2 then 1 else 0) by simpa using (VExact.two (p:=p)))
  rw [Nat.cast_ofNat] at ht
  by_cases hp : p = 2
  · rw [ite_eq_left hp,show (m:ℝ)/2-1-1 = m/2-2 by ring] at ht
    have hv : VExact p (2:PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p:=p))
    apply net_active_two (by omega) hw (cube_diff (by norm_num) hpos ht hv hz) (by linarith)
    simp only [paidD,ite_eq_left hp]
    rw [hp]
    exact Offer.measured_D2 j hm
  rw [ite_eq_right hp,sub_zero] at ht
  have h := cube_diff (by norm_num) hpos ht (two_unit hp) hz
  rw [zero_add] at h
  rw [paidD,ite_eq_right hp]
  by_cases he : p = 3
  · rw [ite_eq_left he]
    by_cases h₁ : j = true ∧ m = 3
    · rcases h₁ with ⟨rfl,rfl⟩
      rw [Nat.cast_ofNat] at ht ⊢
      have heq : z^3-1 = 2*r/(1-r) := by simpa [ε] using hz
      refine (net_three_boundary he hw ht hq heq).mono ?_
      norm_num [rateD]
    have h₂ : j = true → 2 ≤ (m:ℝ)/2 := by
      intro hj
      have : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by grind)
      linarith
    apply (active3 he hw (by linarith) h₂ h (Offer.measured_D3 j hm)).mono
    linarith
  rw [ite_eq_right he]
  exact active_large he hw hpos h (Offer.measured_D p j hm)

lemma local_D_near (hw : hex.Root w) (hm : 3 ≤ m)
    (hx : JExact (x^2) 0 0) (hy : JExact (y^2) m ((m:ℝ)-1))
    (hq : ∃ v : ℚ, (y/x)^2 = v) (j : Bool) :
    Local .D w (ε j*(x+y)) (x-y) (paidD j p m) := by
  have hv : VExact p x 0 := by simpa using hx.val.of_pow (by decide)
  have ht := hy.val.of_pow (by decide)
  have he : 0 < (m:ℝ)/((2:ℕ):ℝ) := by
    have : 0 < m := by omega
    positivity
  have ha : VExact p (ε j*(x+y)) 0 := by
    simpa using (exact_eps p j).val.mul (hv.add_of_lt ht.bound he)
  have hb := hv.sub_of_lt ht.bound he
  have h : JExact ((y/x)^2) m ((m:ℝ)-1) := by
    rw [div_pow]
    simpa only [sub_zero] using hy.div_loss (hx.mono (show (0:ℝ)-1 ≤ 0 by norm_num))
  apply local_zeros ha hb
  intro z hz
  apply D_near hw hm h hq
  rw [hz,show 1-y/x=(x-y)/x by field_simp [hv.ne]]
  field_simp [hv.ne,hb.ne]
  ring

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Application of the dihedral charts to the signed lifts.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {t u v : ℕ} {p : Nat.Primes} {X Y : ℤ}

lemma cost_zero (ht : ¬p.val ∣ t) : cost t p = 0 := by simp [cost,vanishes ht]
lemma dTerm_zero (j : Bool) (ht : ¬p.val ∣ t) : dTerm j t p = 0 := by
  simp [dTerm,cost_zero ht,vanishes ht]

lemma d_away (h : Signed t u v X Y) (hu : ¬p.val ∣ u) (hv : ¬p.val ∣ v) :
    dTarget t u v p = awayD p.val := by
  rw [dTarget,dTerm_zero _ hu,dTerm_zero _ hv]
  by_cases he : p.val = 2
  · rw [he] at hu hv
    have ht : 2 ∣ t := by by_contra hn; exact hv (h.even hn hu)
    norm_num [dEven,awayD,he,ht]
  simp [awayD,he]; split <;> ring

lemma paid_eq (j : Bool) (n : ℕ) (he : p.val = 2 → dEven t u = twoSave j) :
    dTerm j n p + (if p.val = 2 then dEven t u else 0) -
      (if p.val = 3 then 7/78 else 0) = paidD j p.val (n.factorization p.val) := by
  rcases prime_cases p.val with hp|hp|hp
  · norm_num [dTerm,cost,paidD,hp,he hp,mul_comm]
  · norm_num [dTerm,cost,paidD,hp,mul_comm]
  simp [dTerm,cost,paidD,hp,show p.val ≠ 2 by omega,show p.val ≠ 3 by omega,mul_comm]

lemma rational_power {n : ℕ} {x y : PadicAlgCl p.val} (hx : x^n = X) (hy : y^n = Y) :
    ∃ r : ℚ, (y/x)^n = r := by
  refine ⟨Y/(X:ℚ),?_⟩
  rw [div_pow,hx,hy]
  push_cast
  rfl

theorem d_local : DLocal := by
  intro t u v X Y h ft fu fv p w x y hw hx hy
  by_cases hu : p.val ∣ u
  · have ht := cop_not h.sum.ab.symm hu
    have hv := cop_not h.sum.bc hu
    rw [dTarget,dTerm_zero _ hv,add_zero,paid_eq true u (by
      intro he; rw [he] at ht hu; simp [dEven,ht,hu])]
    simpa [ε] using local_D_near hw (fu _ p.property hu)
      (x:=x) (y:=y) (hx.symm ▸ h.at_left hv) (hy.symm ▸ h.jet_right)
      (rational_power (p:=p) hx hy) true
  by_cases hv : p.val ∣ v
  · have ht := cop_not h.sum.ac.symm hv
    rw [dTarget,dTerm_zero _ hu,zero_add,paid_eq false v (by
      intro he; rw [he] at ht hu; simp [dEven,ht,hu])]
    apply local_swap
    simpa [ε,add_comm y x] using local_D_near hw (fv _ p.property hv)
      (x:=y) (y:=x) (hy.symm ▸ h.at_right hu) (hx.symm ▸ h.jet_left)
      (rational_power (p:=p) hy hx) false
  rw [d_away h hu hv]
  by_cases ht : p.val ∣ t
  · exact local_D_away hw (by exact_mod_cast (ft _ p.property ht) :
      (3:ℝ) ≤ t.factorization p.val) (hy.symm ▸ h.at_right hu)
      (by rw [hx,hy]; exact h.jet_diff)
  have hp : p.val ≠ 2 := by
    intro he
    rw [he] at ht hu hv
    exact hv (h.even ht hu)
  exact local_D_unit hp hw (hx.symm ▸ h.at_left hv) (hy.symm ▸ h.at_right hu)
    (by rw [hx,hy]; exact (h.at_diff ht).val)

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
The fourth-root cover at a unit of the measured term. Derivative at 3.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {i w x y z r : PadicAlgCl p} {m : ℕ}

lemma three_cubed (hp : p = 3) : JExact ((3:PadicAlgCl p)^3) 3 3 := by
  have h := val_three hp
  refine ⟨by simpa using h.pow 3,fun j => ?_⟩
  have hj := (j.proxy h.bound).pow 3
  apply (hj.der_iff (by norm_num : (3:ℝ) ≤ (3:ℕ)*1)).mpr
  have he : VBound p (j.D 3) 0 := by simpa using (JBound.natCast 3).der j
  have hs := (h.coe.mul (h.coe.pow 2)).bound.mul he
  norm_num [PadicComplex.coe_eq,map_ofNat] at hs ⊢
  exact hs

lemma jet_order_three (hp : p = 3) (hr : VExact p r 3) (hq : ∃ q : ℚ, r = q) :
    JExact r 3 3 := by
  have ht := three_cubed hp
  have hu : VExact p (r/3^3) 0 := by simpa using hr.div ht.val
  obtain ⟨q,hq⟩ := hq
  have he : r/3^3 = ((q/3^3:ℚ):PadicAlgCl p) := by rw [hq]; push_cast; rfl
  rw [he] at hu
  have h := (rational_unit hu).mul ht
  rw [← he,div_mul_cancel₀ _ ht.val.ne] at h
  simpa using h

lemma jet_fourth_three (hp : p = 3) (hm : 3 ≤ m)
    (hr : JExact (r^4) m ((m:ℝ)-1)) (hq : ∃ q : ℚ, r^4 = q) :
    JBound r 0 0 := by
  have he : VExact p ((4:ℕ):PadicAlgCl p) 0 := by simpa [hp] using (four_val (p:=p))
  rcases eq_or_lt_of_le hm with h|h
  · subst m
    rw [Nat.cast_ofNat] at hr
    have ht : JExact (r^4) 3 (3-0) := by simpa using jet_order_three hp hr.val hq
    exact (ht.of_pow he).bound.mono (by norm_num) (by norm_num)
  have hh : (4:ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  exact (hr.of_pow he).bound.mono (by positivity) (by push_cast; linarith)

lemma val_one_i (hi : i^2 = -1) {s : ℝ} (h₂ : VExact p (2:PadicAlgCl p) s) :
    VExact p (1+i) (s/2) := by
  have h : VExact p ((1+i)^2) s := by
    rw [show (1+i)^2 = 2*i by linear_combination hi]
    simpa using h₂.mul (i_val hi)
  simpa using h.of_pow (by decide)

lemma net_X_unit (hp : p ≠ 2) (hi : i^2 = -1) (hw : hex.Root w)
    (ha : JExact (1+r) 0 0) (hb : JExact (1-r) 0 0) (hc : VExact p (i+r) 0)
    (hz : z^3 = i*(1+r)/(1-r)) :
    Net .X w z (if p = 3 then -5/36 else 0) := by
  have hu : JExact (z^3) 0 0 := by rw [hz]; simpa using ((i_jet hi hp).mul ha).div hb
  by_cases he : p = 3
  · have ht := val_one_i hi (two_unit hp)
    have hv : VExact p (z^3-1) 0 := by
      rw [hz,show i*(1+r)/(1-r)-1 = (1+i)*(i+r)/(1-r) by
        field_simp [hb.val.ne]; linear_combination -hi]
      simpa using (ht.mul hc).div hb.val
    simpa [he] using net_at_three .X he hw hu le_rfl hv
  rw [ite_eq_right he]
  exact net_unit .X he hw hu

lemma local_X_unit (hp : p ≠ 2) (hw : hex.Root w) (hi : i^2 = -1)
    (hx : JExact (x^4) 0 0) (hy : JExact (y^4) 0 0) (ht : VExact p (x^4-y^4) 0) :
    Local .X w (i*(x+y)) (x-y) (if p = 3 then -5/36 else 0) := by
  have hu := fourth_unit hx hp
  have hv := fourth_unit hy hp
  have hu' : JExact (x^2) 0 0 := by rw [sq]; simpa using hu.mul hu
  have hv' : JExact (y^2) 0 0 := by rw [sq]; simpa using hv.mul hv
  rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul] at ht
  obtain ⟨ha,hb⟩ := unit_add_sub hu' hv' ht
  obtain ⟨hc,hd⟩ := unit_add_sub hu hv hb.val
  have he : JExact (i*x) 0 0 := by simpa using (i_jet hi hp).mul hu
  have hf : VExact p ((i*x)^2-y^2) 0 := by
    rw [mul_pow,hi,neg_one_mul,← neg_add']
    exact ha.val.neg
  have hg := (unit_add_sub he hv hf).1
  apply local_zeros (by simpa using (i_val hi).mul hc.val) hd.val
  intro z hz
  apply net_X_unit (r:=y/x) hp hi hw
  · rw [show 1+y/x=(x+y)/x by field_simp [hu.val.ne]]
    simpa using hc.div hu
  · rw [show 1-y/x=(x-y)/x by field_simp [hu.val.ne]]
    simpa using hd.div hu
  · rw [show i+y/x=(i*x+y)/x by field_simp [hu.val.ne]]
    simpa using hg.val.div hu.val
  · rw [hz]
    field_simp [hu.val.ne]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
The fourth-root cover at a prime dividing an unmeasured term.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {i w x y z r : PadicAlgCl p} {m : ℕ}

def xOff (p m : ℕ) : ℝ :=
  if p = 2 then -7/24 else if p = 3 then -5/36 else -(if m = 3 then 3 else 0)/24

lemma unit_quotient {t d v L : ℝ} (ht : 0 < t) (hv : 0 ≤ v)
    (hr : JExact r t d) (h₂ : VExact p (2:PadicAlgCl p) v)
    (hi : JExact i 0 (0-L)) (hL : 0 ≤ L) (hd : -L ≤ v + d)
    (hz : z^3 = i*(1+r)/(1-r)) : JExact (z^3) 0 (0-L) := by
  have hb := JExact.one.sub_of_lt hr.bound ht
  have hi' : JExact (2:PadicAlgCl p) v 0 := by
    exact (show JBound (2:PadicAlgCl p) 0 0 by simpa using (JBound.natCast 2 (p:=p))).exact h₂
  have he := (hi'.mul hr).div hb
  have hu : JExact (1+2*r/(1-r)) 0 (0-L) :=
    (JExact.one.add_of_lt he.bound (by linarith)).mono
      (by simp only [sub_zero,neg_zero,zero_add,add_zero,mul_zero]
          rw [add_min]
          repeat' first | apply le_min | linarith)
  rw [hz,show i*(1+r)/(1-r) = i*(1+2*r/(1-r)) by field_simp [hb.val.ne]; ring]
  simpa only [zero_add] using hi.mul_loss hu

lemma net_X_off (hw : hex.Root w) (hi : i^2 = -1) (hm : 3 ≤ m)
    (hr : JExact (r^4) m ((m:ℝ)-1)) (hq : ∃ q : ℚ, r^4 = q)
    (hz : z^3 = i*(1+r)/(1-r)) : Net .X w z (xOff p m) := by
  have h₃ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have ht := hr.of_pow four_val
  rw [Nat.cast_ofNat] at ht
  have hpos : 0 < (m:ℝ)/4 := by linarith
  unfold xOff
  by_cases hp : p = 2
  · rw [ite_eq_left hp]
    rw [ite_eq_left hp] at ht
    let L := max 1 (2-(m:ℝ)/4)
    have hL : 1 ≤ L := le_max_left _ _
    have hL' : 2-(m:ℝ)/4 ≤ L := le_max_right _ _
    have he : JExact i 0 (0-L) := (root_square (by rw [hi]; exact JExact.one.neg)
      (x:=i)).mono (by linarith)
    have hv : VExact p (2:PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p:=p))
    have hh := unit_quotient hpos (by norm_num) ht hv he (by linarith) (by linarith) hz
    apply net_off (d := -L) hw hh (fun h => by omega)
    · norm_num [vd,wild,n,hp]; linarith
    · norm_num [vd,wild,n,hp]
    intro s
    rw [hp]
    exact Offer.unmeasured_X2 s hm
  rw [ite_eq_right hp]
  by_cases hp' : p = 3
  · rw [ite_eq_left hp']
    have ha := jet_fourth_three hp' hm hr hq
    have hb := ht.val
    have hh := net_X_unit hp hi hw
      ((JExact.one.bound.add ha).exact (VExact.one.add_of_lt hb.bound hpos))
      ((JExact.one.bound.sub ha).exact (VExact.one.sub_of_lt hb.bound hpos))
      ((i_val hi).add_of_lt hb.bound hpos) hz
    rwa [ite_eq_left hp'] at hh
  rw [ite_eq_right hp']
  rw [ite_eq_right hp] at ht
  let L := max 0 (1-(m:ℝ)/4)
  have hL : 0 ≤ L := le_max_left _ _
  have hL' : 1-(m:ℝ)/4 ≤ L := le_max_right _ _
  have he : JExact i 0 (0-L) := (i_jet hi hp).mono (by linarith)
  have hh := unit_quotient hpos le_rfl ht (two_unit hp) he hL (by linarith) hz
  apply net_off (d := -L) hw hh (fun h => (hp' h).elim)
  · norm_num [vd,wild,n,hp']; linarith
  · norm_num [vd,wild,n,hp']
  exact fun s => Offer.unmeasured_X s p hm

lemma local_X_off (hw : hex.Root w) (hi : i^2 = -1) (hm : 3 ≤ m)
    (hx : JExact (x^4) 0 0) (hy : JExact (y^4) m ((m:ℝ)-1))
    (hq : ∃ q : ℚ, (y/x)^4 = q) :
    Local .X w (i*(x+y)) (x-y) (xOff p m) := by
  have hv : VExact p x 0 := by simpa using hx.val.of_pow (by decide)
  have ht := hy.val.of_pow (by decide)
  have he : 0 < (m:ℝ)/((4:ℕ):ℝ) := by
    have : 0 < m := by omega
    positivity
  have ha : VExact p (i*(x+y)) 0 := by
    simpa using (i_val hi).mul (hv.add_of_lt ht.bound he)
  have hb := hv.sub_of_lt ht.bound he
  have h : JExact ((y/x)^4) m ((m:ℝ)-1) := by
    rw [div_pow]
    simpa only [sub_zero] using hy.div_loss (hx.mono (show (0:ℝ)-1 ≤ 0 by norm_num))
  apply local_zeros ha hb
  intro z hz
  apply net_X_off hw hi hm h hq
  rw [hz]
  field_simp [hv.ne]

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
The two active branches on the fourth-root cover. Rationalizing the
denominator gives the same first-order calculation at every prime.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {i e z r : PadicAlgCl p} {v a : ℝ}

lemma turn_val (hi : i^2 = -1) (hv : VExact p (2:PadicAlgCl p) v)
    (hr : VExact p (r-1) a) (ha : v/2 < a) :
    VExact p (1+i*r) (v/2) := by
  rw [show 1+i*r = 1+i+i*(r-1) by ring]
  exact (val_one_i hi hv).add_of_lt ((i_val hi).mul hr).bound (by rwa [zero_add])

lemma turn_formula (hi : i^2 = -1) (he : e^2 = 1)
    (hd : 1+2*z*(1+z) ≠ 0) (ht : 1-(-e*i*(1+2*z)) ≠ 0) :
    i*(1+(-e*i*(1+2*z)))/(1-(-e*i*(1+2*z)))-e =
      -(2*z)*(i*(1+z)+e*z)/(1+2*z*(1+z)) := by
  rw [div_sub' ht,div_eq_div_iff ht hd]
  ring_nf
  simp only [hi,he]
  ring

lemma jet_turn (hi : i^2 = -1) (he : e^2 = 1) (he' : JExact e 0 0)
    (hv : VExact p (2:PadicAlgCl p) v) (ha : 0 < a) (ha' : v ≤ a)
    (hr : JExact (r-1) a (a-1)) (ht : 1-(-e*i*r) ≠ 0) :
    JBound (i*(1+(-e*i*r))/(1-(-e*i*r))-e) a (a-1) := by
  let q := (r-1)/2
  have heq : r = 1+2*q := by unfold q; ring
  have hq := hr.div_loss (JExact.two_of hv)
  have h₁ : JBound q 0 (0-1) := hq.bound.mono (by linarith) (by linarith)
  have h₂ : JBound (1+q) 0 (0-1) := (JExact.one.bound.mono le_rfl (by norm_num)).add h₁
  have h₃ : JExact (2*q) a (a-1) := by rw [show 2*q = r-1 by unfold q; ring]; exact hr
  have h₄ : JBound (2*q*(1+q)) a (a-1) := by simpa only [add_zero] using h₃.bound.mul_loss h₂
  have hd : JExact (1+2*q*(1+q)) 0 (0-1) :=
    (JExact.one.add_of_lt h₄ ha).mono (le_min (by norm_num) (by linarith))
  have hi' : JBound i 0 (0-1) := (root_square (by rw [hi]; exact JExact.one.neg) (x:=i)).bound
  have h₅ : JBound (i*(1+q)+e*q) 0 (0-1) := by
    simpa only [add_zero] using (hi'.mul_loss h₂).add
      ((he'.bound.mono le_rfl (show (0:ℝ)-1 ≤ 0 by norm_num)).mul_loss h₁)
  rw [heq] at ht ⊢
  rw [turn_formula hi he hd.val.ne ht]
  simpa only [add_zero,sub_zero] using (h₃.bound.neg.mul_loss h₅).div_loss hd

lemma chart_X (hi : i^2 = -1) (j : Bool)
    (hv : VExact p (2:PadicAlgCl p) v) (ha : 0 < a) (ha' : v ≤ a)
    (hr : JExact (r-1) a (a-1)) :
    let t := -ε j*i*r
    VExact p (i*(1+t)) (v/2) ∧ VExact p (1-t) (v/2) ∧
      JBound (i*(1+t)/(1-t)-ε j) a (a-1) := by
  have he : (ε j : PadicAlgCl p)^2 = 1 := by cases j <;> simp [ε]
  have h₁ : VExact p (1+ -ε j*i*r) (v/2) :=
    turn_val (by rw [mul_pow,neg_sq,he,hi,one_mul]) hv hr.val (by linarith)
  have h₂ : VExact p (1- -ε j*i*r) (v/2) := by
    rw [sub_eq_add_neg,← neg_mul]
    exact turn_val (by rw [neg_sq,mul_pow,neg_sq,he,hi,one_mul]) hv hr.val (by linarith)
  exact ⟨by simpa using (i_val hi).mul h₁,h₂,jet_turn hi he (exact_eps p j) hv ha ha' hr h₂.ne⟩

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Measured order and the two kinds of branches of X.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {p : ℕ} [Fact p.Prime] {i w z r : PadicAlgCl p} {m : ℕ} {j : Bool}

def twoDepth (p : ℕ) : ℝ := if p = 2 then 1 else 0

lemma net_X_on (hm : 3 ≤ m) (hw : hex.Root w)
    (hz : JBound (z^3-ε j) (m-2*twoDepth p) (m-2*twoDepth p-1)) :
    Net .X w z (xNear j p m - twoDepth p/2/3) := by
  have h₃ : (3:ℝ) ≤ m := by exact_mod_cast hm
  by_cases hp : p = 2
  · rw [twoDepth,ite_eq_left hp,mul_one] at hz
    have ho : Offer (fee j) (m-2) (m-2-1) .X p ((m-3)*tx j) := by
      rw [hp,show (m:ℝ)-2-1=m-3 by ring]
      exact Offer.measured_X2 j hm
    refine (active_large (by omega) hw (by linarith) hz ho).mono ?_
    norm_num [xNear,twoDepth,hp]
  simp only [twoDepth,ite_eq_right hp,mul_zero,sub_zero,zero_div] at hz ⊢
  rw [xNear,ite_eq_right hp]
  by_cases hp' : p = 3
  · rw [ite_eq_left hp',add_comm]
    exact active3 hp' hw (by linarith) (by intro; linarith) hz (Offer.measured_X3 j hm)
  rw [ite_eq_right hp']
  exact active_large hp' hw (by linarith) hz (Offer.measured_X j p hm)

lemma local_X_on (hi : i^2 = -1) (hm : 3 ≤ m) (hw : hex.Root w) (j : Bool)
    (hr : JExact (r-1) (m-2*twoDepth p) (m-2*twoDepth p-1)) :
    Local .X w (i*(1+ -ε j*i*r)) (1- -ε j*i*r) (xNear j p m) := by
  have h₃ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hv : twoDepth p ≤ 1 := by unfold twoDepth; split <;> norm_num
  obtain ⟨ha,hb,hc⟩ := chart_X hi j (show VExact p (2:PadicAlgCl p) (twoDepth p) from VExact.two)
    (by linarith) (by linarith) hr
  refine local_given (r:=xNear j p m-twoDepth p/2/3) ha hb ?_ (by simp)
  intro z hz
  apply net_X_on hm hw
  rw [hz]
  exact hc

lemma net_X_far (hw : hex.Root w) {s : ℝ} (hs : 3-3*twoDepth p ≤ |s|)
    (hz : JExact (z^3) s (s-1)) : Net .X w z (xAway p - twoDepth p/3) := by
  by_cases hp : p = 2
  · refine net_off (d:=-1) hw hz (fun h => by omega) ?_ ?_ ?_
    · norm_num [vd,wild,n,hp]
    · norm_num [vd,wild,n,hp]; positivity
    intro t
    rw [xAway,twoDepth,hp]
    exact Offer.off_X2 t
  simp [twoDepth,hp] at hs
  simpa [twoDepth,xAway,hp] using net_far hw hs hz .X

lemma local_X_far (hi : i^2 = -1) (hw : hex.Root w) {a b : ℝ}
    (ha : JExact (1+r) a (a-1)) (hb : JExact (1-r) b (b-1))
    (hmin : min a b = twoDepth p) (hs : 3-3*twoDepth p ≤ |a-b|) :
    Local .X w (i*(1+r)) (1-r) (xAway p) := by
  have hi' : JExact i 0 (0-1) := root_square (by rw [hi]; exact JExact.one.neg)
  have ht : JExact (i*(1+r)) a (a-1) := by simpa only [zero_add] using hi'.mul_loss ha
  refine local_given (r:=xAway p-twoDepth p/3) ht.val hb.val ?_ (by simp [hmin])
  intro z hz
  apply net_X_far hw hs
  rw [hz]
  exact ht.div_loss hb

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Iteration of the two square-root valuation laws on the four rotations.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
open OAI.NumberTheory.Beal.Cyclic.DegreeTwelve (rot)

variable {p : ℕ} [Fact p.Prime] {i w x y r : PadicAlgCl p} {m : ℕ} {g : ℝ}

def orbit (w i r : PadicAlgCl p) (g : ℝ) : Prop :=
  ∃ a b c d : ℝ,
    Local .X w (i*(1+r)) (1-r) a ∧
    Local .X w (i*(1+i*r)) (1-i*r) b ∧
    Local .X w (i*(1+ -r)) (1- -r) c ∧
    Local .X w (i*(1+ -(i*r))) (1- -(i*r)) d ∧
    4*g ≤ a+b+c+d

lemma orbit_neg (h : orbit w i (-r) g) : orbit w i r g := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hg⟩ := h
  simp only [mul_neg,neg_neg] at hb hc hd
  exact ⟨c,d,a,b,hc,hd,ha,hb,by linarith⟩

lemma orbit_i (hi : i^2 = -1) (h : orbit w i (i*r) g) : orbit w i r g := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hg⟩ := h
  rw [show i*(i*r) = -r by rw [← mul_assoc,← sq,hi,neg_one_mul]] at hb hd
  rw [neg_neg] at hd
  exact ⟨d,a,b,c,hd,ha,hb,hc,by linarith⟩

def xMean (p m : ℕ) := (xNear true p m + xNear false p m + 2*xAway p)/4

lemma orbit_chosen (hi : i^2 = -1) (hw : hex.Root w) (hm : 3 ≤ m)
    (hr : JExact (r-1) (m-2*twoDepth p) (m-2*twoDepth p-1))
    (ht : JExact (r+1) (twoDepth p) (twoDepth p-1)) :
    orbit w i r (xMean p m) := by
  have h₃ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hv : twoDepth p ≤ 1 := by unfold twoDepth; split <;> norm_num
  have h₁ : JExact (1-r) (m-2*twoDepth p) (m-2*twoDepth p-1) := by
    rw [← neg_sub]; exact hr.neg
  have h₂ : JExact (1+r) (twoDepth p) (twoDepth p-1) := add_comm r 1 ▸ ht
  refine ⟨xAway p,xNear false p m,xAway p,xNear true p m,?_,?_,?_,?_,?_⟩
  · exact local_X_far hi hw h₂ h₁ (min_eq_left (by linarith))
      (le_trans (by linarith) (neg_le_abs _))
  · simpa [ε] using local_X_on hi hm hw false hr
  · exact local_X_far (r := -r) (a := (m:ℝ)-2*twoDepth p) (b := twoDepth p) hi hw
      (by rw [← sub_eq_add_neg]; exact h₁) (by rw [sub_neg_eq_add]; exact h₂)
      (min_eq_right (by linarith))
      (le_trans (by linarith) (le_abs_self _))
  · simpa [ε] using local_X_on hi hm hw true hr
  unfold xMean
  linarith

lemma orbit_square (hi : i^2 = -1) (hw : hex.Root w) (hm : 3 ≤ m)
    (hr : JExact (r^2-1) (m-twoDepth p) (m-twoDepth p-1)) :
    orbit w i r (xMean p m) := by
  have h₃ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hv : twoDepth p ≤ 1 := by unfold twoDepth; split <;> norm_num
  have h₂ : VExact p (2:PadicAlgCl p) (twoDepth p) := VExact.two
  have h := hr.peel_sq_one h₂ (by linarith) (by linarith)
  rw [show (m:ℝ)-twoDepth p-twoDepth p = m-2*twoDepth p by ring] at h
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact orbit_chosen hi hw hm ha hb
  apply orbit_neg
  exact orbit_chosen hi hw hm (by rw [show -r-1=-(r+1) by ring]; exact ha.neg)
    (by rw [show -r+1=-(r-1) by ring]; exact hb.neg)

lemma orbit_fourth (hi : i^2 = -1) (hw : hex.Root w) (hm : 3 ≤ m)
    (hr : JExact (r^4-1) m ((m:ℝ)-1)) :
    orbit w i r (xMean p m) := by
  have h₃ : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hv : twoDepth p ≤ 1 := by unfold twoDepth; split <;> norm_num
  have h₂ : VExact p (2:PadicAlgCl p) (twoDepth p) := VExact.two
  rw [show (4:ℕ) = 2*2 by decide,pow_mul] at hr
  rcases hr.peel_sq_one h₂ (by linarith) (by linarith) with ⟨ha,_⟩|⟨ha,_⟩
  · exact orbit_square hi hw hm ha
  apply orbit_i hi
  apply orbit_square hi hw hm
  rw [mul_pow,hi,neg_one_mul,show -r^2-1=-(r^2+1) by ring]
  exact ha.neg

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
From the normalized four rotations to the homogeneous fibre.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape
open OAI.NumberTheory.Beal.Cyclic.DegreeTwelve (rot)

variable {p : ℕ} [Fact p.Prime] {i w x y r : PadicAlgCl p} {g : ℝ} {m : ℕ}

lemma local_lift (hx : VExact p x 0)
    (h : Local .X w (i*(1+y/x)) (1-y/x) g) :
    Local .X w (i*(x+y)) (x-y) g := by
  have hn : ‖x‖ = 1 := by simpa [VExact] using hx
  have hp (q : PadicAlgCl p) : padVal (x*q) = padVal q := by simp [padVal,norm_mul,hn]
  rw [show i*(x+y) = x*(i*(1+y/x)) by field_simp [hx.ne],
    show x-y = x*(1-y/x) by field_simp [hx.ne]]
  intro z hz
  rw [hp,hp]
  apply h z
  rwa [mul_div_mul_left _ _ hx.ne] at hz

def paidOrbit (w i x y : PadicAlgCl p) (g : ℝ) : Prop :=
  ∃ d : Fin 4 → ℝ, (∀ j, Local .X w (i*(x+rot i y j)) (x-rot i y j) (d j)) ∧
    4*g ≤ ∑ j, d j

lemma paid_of_orbit (hx : VExact p x 0) (h : orbit w i (y/x) g) :
    paidOrbit w i x y g := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hg⟩ := h
  refine ⟨![a,b,c,d],?_,?_⟩
  · intro j
    apply local_lift hx
    fin_cases j
    · exact ha
    · simpa [rot,mul_div_assoc] using hb
    · simpa [rot,neg_div] using hc
    · simpa [rot,neg_div,mul_div_assoc] using hd
  rw [Fin.sum_univ_four]
  exact hg

lemma paid_uniform (hi : i^2 = -1)
    (h : ∀ r : PadicAlgCl p, r^4 = y^4 → Local .X w (i*(x+r)) (x-r) g) :
    paidOrbit w i x y g := by
  refine ⟨fun _ => g,fun j => h _ (Cyclic.DegreeTwelve.rot_pow i y ?_ j),by simp⟩
  simp [Root,e,hi]

lemma paid_measured (hi : i^2 = -1) (hw : hex.Root w) (hm : 3 ≤ m)
    (hx : JExact (x^4) 0 0) (ht : JExact (x^4-y^4) m ((m:ℝ)-1))
    (h : g ≤ xMean p m) : paidOrbit w i x y g := by
  have he : JExact ((y/x)^4-1) m ((m:ℝ)-1) := by
    rw [div_pow,div_sub_one hx.val.ne,← neg_sub]
    simpa only [sub_zero] using ht.neg.div_loss (hx.mono (show (0:ℝ)-1 ≤ 0 by norm_num))
  have hu : VExact p x 0 := by simpa using hx.val.of_pow (by decide)
  obtain ⟨d,hs,hd⟩ := paid_of_orbit hu (orbit_fourth hi hw hm he)
  exact ⟨d,hs,by linarith only [h,hd]⟩

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
The full four-branch local estimate.
-/

noncomputable section
namespace OrderTriple
open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Shape

variable {t u v : ℕ} {p : Nat.Primes} {X Y : ℤ}

lemma price_X_on (ht : p.val ∣ t) (hm : 3 ≤ t.factorization p.val) (hu : ¬p.val ∣ u)
    (hv : ¬p.val ∣ v) : xTarget t u v p ≤ xMean p.val (t.factorization p.val) := by
  rw [xTarget,cost_zero hu,cost_zero hv,xMean]
  have he : p.val = 2 → 2 ∣ t := fun he => he ▸ ht
  rcases prime_cases p.val with hp|hp|hp
  · have h := xNear_two hm
    norm_num [hp,cost,xEven,he hp] at h ⊢
    linarith only [h]
  · have h := xNear_three hm
    norm_num [hp,cost] at h ⊢
    linarith only [h]
  simp only [cost,hp,true_and,ite_eq_right (show p.val ≠ 2 by omega),
    ite_eq_right (show p.val ≠ 3 by omega),zero_add,zero_div,sub_zero]
  rw [mul_comm (0.10729:ℝ),mul_comm (0.00720:ℝ)]
  exact xNear_large hm hp

lemma price_X_off (ht : ¬p.val ∣ t) (hv : ¬p.val ∣ v) :
    xTarget t u v p = xOff p.val (u.factorization p.val) := by
  rw [xTarget,cost_zero ht,cost_zero hv,vanishes ht,xOff]
  have he : p.val = 2 → ¬2 ∣ t := fun he => he ▸ ht
  rcases prime_cases p.val with hp|hp|hp
  · norm_num [hp,cost,xEven,he hp]
  · norm_num [hp,cost]
  simp [cost,hp,show p.val ≠ 2 by omega,show p.val ≠ 3 by omega,neg_div]

theorem x_local : XLocal := by
  intro t u v X Y h ft fu fv p w i x y hw hi hx hy
  by_cases ht : p.val ∣ t
  · have hu := cop_not h.sum.ab ht
    have hv := cop_not h.sum.ac ht
    have hm := ft _ p.property ht
    exact paid_measured hi hw hm (hx.symm ▸ h.at_left hv)
      (by rw [hx,hy]; exact h.jet_diff) (price_X_on ht hm hu hv)
  apply paid_uniform hi
  intro r hr
  rw [hy] at hr
  by_cases hu : p.val ∣ u
  · have hv := cop_not h.sum.bc hu
    rw [price_X_off ht hv]
    exact local_X_off hw hi (fu _ p.property hu)
      (hx.symm ▸ h.at_left hv) (hr.symm ▸ h.jet_right) (rational_power (p:=p) hx hr)
  by_cases hv : p.val ∣ v
  · rw [show xTarget t u v p = xTarget t v u p by simp only [xTarget,add_comm (cost u p)],
      price_X_off ht hu]
    apply local_swap
    simpa [add_comm r x] using local_X_off hw (by rw [neg_sq,hi] : (-i)^2 = -1)
      (fv _ p.property hv) (x:=r) (y:=x)
      (hr.symm ▸ h.at_right hu) (hx.symm ▸ h.jet_left) (rational_power (p:=p) hr hx)
  have hp : p.val ≠ 2 := by
    intro he
    rw [he] at ht hu hv
    exact hv (h.even ht hu)
  rw [price_X_off ht hv,xOff,ite_eq_right hp,vanishes hu]
  simp only [show (0:ℕ) ≠ 3 by decide,↓reduceIte,neg_zero,zero_div]
  exact local_X_unit hp hw hi (hx.symm ▸ h.at_left hv) (hr.symm ▸ h.at_right hu)
    (by rw [hx,hr]; exact (h.at_diff ht).val)

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
An elementary quadratic case of cyclotomic generation.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
open AddChar MulChar
open scoped Classical
variable {p n : ℕ} {ζ : K}

omit [CharZero K] in
lemma half_power (h : IsPrimitiveRoot ζ (n*2)) (hn : 0 < n) : ζ^n = -1 := by
  have he := h.pow (a:=n) (b:=2) (by positivity) rfl
  exact (sq_eq_one_iff.mp he.pow_eq_one).resolve_left (he.ne_one (by decide))

omit [CharZero K] in
lemma two_power (h : IsPrimitiveRoot ζ 8) : IsSquare (2:K) := by
  have hd := half_power (n:=4) h (by decide)
  exact ⟨ζ-ζ^3,by linear_combination (2-ζ^2)*hd⟩

lemma odd_power (hp : p.Prime) (ho : p ≠ 2)
    (h : IsPrimitiveRoot ζ p) (hs : IsSquare (-1:K)) : IsSquare (p:K) := by
  have : Fact p.Prime := ⟨hp⟩
  have hr : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom K)
  have hn : χ ≠ 1 := (ringHomComp_ne_one_iff (show Function.Injective (Int.castRingHom K) from Int.cast_injective)).mpr
    (quadraticChar_ne_one hr)
  have hq : χ.IsQuadratic := (quadraticChar_isQuadratic _).comp _
  have hg := gaussSum_sq hn hq (zmodChar_primitive_of_primitive_root p h)
  rw [ZMod.card] at hg
  have hm : IsSquare (χ (-1) * (p:K)) := (isSquare_iff_exists_sq _).mpr ⟨_,hg.symm⟩
  rcases hq (-1) with e|e|e
  · exact ((isUnit_one.neg.map χ).ne_zero e).elim
  · simpa only [e,one_mul] using hm
  simpa only [e,neg_one_mul,neg_neg] using hs.mul hm

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
Square roots of rational numbers in cyclotomic fields.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
def InRoots (d : ℚ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ {E : Type} [Field E] [CharZero E] {ζ : E},
    IsPrimitiveRoot ζ m → IsSquare (d:E)

lemma InRoots.join {a b : ℚ} (ha : InRoots a) (hb : InRoots b) :
    InRoots (a*b) ∧ InRoots (a/b) := by
  obtain ⟨m,hm,ha⟩ := ha
  obtain ⟨n,hn,hb⟩ := hb
  constructor
  · refine ⟨m*n,by positivity,fun {E} _ _ ζ h => ?_⟩
    rw [Rat.cast_mul]
    exact (ha (h.pow (by positivity) (mul_comm m n))).mul
      (hb (h.pow (by positivity) (a:=m) rfl))
  refine ⟨m*n,by positivity,fun {E} _ _ ζ h => ?_⟩
  rw [Rat.cast_div]
  exact (ha (h.pow (by positivity) (mul_comm m n))).div
    (hb (h.pow (by positivity) (a:=m) rfl))

lemma negative : InRoots (-1) := by
  refine ⟨4,by decide,fun {E} _ _ ζ h => ?_⟩
  rw [Rat.cast_neg,Rat.cast_one]
  exact ⟨ζ,by rw [← sq,half_power (n:=2) h (by decide)]⟩

lemma natural (n : ℕ) : InRoots n := by
  induction n using Nat.recOnMul with
  | zero => exact ⟨1,one_pos,fun {E} _ _ _ _ => by push_cast; exact IsSquare.zero⟩
  | one => exact ⟨1,one_pos,fun {E} _ _ _ _ => by push_cast; exact IsSquare.one⟩
  | prime p hp =>
    refine ⟨4*p,by have := hp.pos; positivity,fun {E} _ _ ζ h => ?_⟩
    rw [Rat.cast_natCast]
    by_cases e : p = 2
    · subst p; rw [Nat.cast_ofNat]; exact two_power h
    have ht := hp.pos
    have hr := h.pow (by positivity) (mul_comm 4 p)
    exact odd_power hp e (h.pow (by positivity) (a:=4) rfl)
      ⟨ζ^p,by rw [← sq,half_power (n:=2) hr (by decide)]⟩
  | mul a b ha hb => rw [Nat.cast_mul]; exact (ha.join hb).1

lemma rational (d : ℚ) : InRoots d := by
  rw [← Rat.num_div_den d]
  refine (InRoots.join ?_ (natural _)).2
  rcases Int.natAbs_eq d.num with ha|ha
  · rw [ha,Int.cast_natCast]; exact natural _
  rw [ha,Int.cast_neg,Int.cast_natCast,← neg_one_mul]
  exact (negative.join (natural _)).1

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
An auxiliary primitive root making the two possible conjugates distinguishable.
-/
noncomputable section
namespace OrderTriple.Quadratic
open OAI.NumberTheory.Beal.Cyclic
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {w u a b v ρ t r x y i : K} {X Y : ℤ}
open NumberField
variable {E : Type} [Field E] [CharZero E] {m : ℕ} {s ζ : E} {d : ℚ}

def Adequate (m : ℕ) (d : ℚ) :=
  ∀ {L : Type} [Field L] [CharZero L] {η : L}, IsPrimitiveRoot η m → IsSquare (d:L)

def Guided (s : E) (ζ : E) :=
  ∃ (c : Option ℚ) (d : ℚ) (m : ℕ), ¬ IsSquare d ∧ value c s ^ 2 = d ∧
    0 < m ∧ IsPrimitiveRoot ζ m ∧ Adequate m d

lemma guide [IsAlgClosed E] (hs : Found s) : ∃ ζ, Guided s ζ := by
  obtain ⟨c,d,hd,he⟩ := hs
  obtain ⟨m,hm,ha⟩ := rational d
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E m
  exact ⟨ζ,c,d,m,hd,he,hm,hζ,ha⟩

lemma Guided.of_map {L : Type} [Field L] [CharZero L]
    (σ : E →+* L) (h : Guided (σ s) (σ ζ)) : Guided s ζ := by
  obtain ⟨c,d,m,hd,he,hm,hζ,ha⟩ := h
  exact ⟨c,d,m,hd,σ.injective (by rw [map_pow,value_map,map_ratCast,he]),hm,
    hζ.of_map_of_injective σ.injective,ha⟩

structure Ready (y : Fin 2 → E) : Prop extends Witness y where
  guide : ∃ ζ, Guided (y 1/y 0) ζ

omit [CharZero E] in
lemma ready {u w : E} (hw : Shape.hex.Root w) (ht : ∃ a : E, a^2 = 2)
    (hh : Found (slope w u)) (hc : ∃ ζ, Guided (slope w u) ζ) :
    Ready (Shape.hex.row w u) := by
  have he : -w - Shape.hex.e = w^2 := by
    rw [Shape.Root] at hw
    simp [Shape.e] at *
    linear_combination -hw
  refine ⟨witness hw ht hh,?_⟩
  change ∃ ζ, Guided ((w-(-w-Shape.hex.e)*u)/(1-u)) ζ
  rw [he]; exact hc

end OrderTriple.Quadratic
end

/-
SPDX-License-Identifier: Apache-2.0
At all but finitely many places, the zeroth and first readings of an
algebraic element are integral. The polynomial identity is proved for
all proxies, so this assertion does not require a uniform choice of lift.
-/

noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Polynomial Filter NumberField

variable {K : Type} [Field K] [NumberField K]

lemma ae_unit {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, VExact v.resPrime.val (v.embedding x) 0 := by
  simpa [VExact] using Place.eventually_iff_fin.mp (Place.eventually_one hx)

lemma ae_bound (x : K) :
    ∀ᶠ v : FinPlace K in cofinite, VBound v.resPrime.val (v.embedding x) 0 := by
  by_cases hx : x = 0
  · exact Eventually.of_forall fun v => by rw [hx,map_zero]; exact VBound.zero
  exact (ae_unit hx).mono fun _ h => h.bound

lemma ae_rat (q : ℚ) : ∀ᶠ v : FinPlace K in cofinite, JBound (v.embedding (q:K)) 0 0 := by
  by_cases hq : q = 0
  · exact Eventually.of_forall fun _ => by rw [hq,Rat.cast_zero,map_zero]; exact JBound.zero
  filter_upwards [ae_unit (Rat.cast_ne_zero (α:=K) |>.mpr hq)] with v hv
  rw [map_ratCast] at hv ⊢
  exact (rational_unit hv).bound

lemma ae_proxy (x : K) (f : ℚ[X]) :
    ∀ᶠ v : FinPlace K in cofinite, ∀ j : Jet v.resPrime.val,
      j.Proxy (v.embedding (aeval x f))
        ((v.embedding (aeval x (derivative f)) : ℂ_[v.resPrime.val]) * j.D (v.embedding x)) 0 := by
  induction f using Polynomial.induction_on with
  | C a =>
    filter_upwards [ae_rat (K:=K) a] with v hv
    intro j
    simp only [aeval_C,derivative_C,map_zero,PadicComplex.coe_zero,zero_mul]
    exact ⟨hv.val,by rw [sub_zero]; exact hv.der j⟩
  | add f g hf hg =>
    filter_upwards [hf,hg] with v hv hw
    intro j
    simpa only [map_add,PadicComplex.coe_eq,add_mul] using (hv j).add (hw j)
  | monomial n a h =>
    filter_upwards [h,ae_bound x] with v hv hx
    intro j
    rw [pow_succ,← mul_assoc,derivative_mul,derivative_X]
    convert (hv j).mul (j.proxy hx) using 1
    · simp
    · simp [PadicComplex.coe_eq]
      ring
    · norm_num

theorem ae_jet (x : K) :
    ∀ᶠ v : FinPlace K in cofinite, JBound (v.embedding x) 0 0 := by
  have hs : (minpoly ℚ x).Separable :=
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).separable
  have hn := hs.aeval_derivative_ne_zero (minpoly.aeval ℚ x)
  filter_upwards [ae_unit hn,ae_proxy x (minpoly ℚ x),ae_bound x] with v hu hh hx
  refine ⟨hx,fun j => ?_⟩
  apply hu.coe.cancel_left
  rw [zero_add]
  apply ((hh j).der_iff le_rfl).mp
  rw [minpoly.aeval,map_zero,j.D_zero]
  exact VBound.zero

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
The height of an unnormalized mark over a Galois field.
The two identities for content and size are adapted from OpenAI/math
(Cyclic/Bridge), under the Apache-2.0 license.
-/

noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {k : Cover}

def lp (v : FinPlace K) := log v.resPrime.val

lemma lp_pos (v : FinPlace K) : 0 < lp v :=
  log_pos (by exact_mod_cast v.resPrime.property.one_lt)

def Quote (k : Cover) (y : Fin 2 → K) (v : FinPlace K) (r : ℝ) : Prop :=
  ∃ (F : Flag) (c d : ℝ), 0 ≤ c ∧ d ≤ c ∧ F.pivot y ≠ 0 ∧
    JBound (v.embedding (F.slope y)) c d ∧
    Offer (Shape.hex.penalty F) c d k v.resPrime.val (r/lp v)

def Single (k : Cover) : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    (y : Fin 2 → E), y 0 ≠ 0 → (∀ t : ℚ, y 1 ≠ t*y 0) → Quadratic.Ready y →
    ∀ (g : FinPlace E → ℝ) (G : ℝ), Total g G →
      (∀ v, Quote k y v (g v)) → G ≤ ht .hex y / 2 + k.fee

lemma ae_free (k : Cover) {y : Fin 2 → K} (hy : y 0 ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, Quote k y v 0 := by
  let F := Shape.bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
  filter_upwards [ae_jet (F.slope y)] with v hv
  refine ⟨F,0,0,le_rfl,le_rfl,?_,hv,?_⟩
  · simpa [F,Shape.bare,Flag.pivot,Flag.β] using hy
  rw [zero_div]
  exact Offer.trivial _ _ _

namespace Height

private def content (s : Shape) (a b : K) (v : FinPlace K) : ℝ :=
  s.padMin (v.embedding a) (v.embedding b)

def corr (s : Shape) (w z : K) (v : FinPlace K) : ℝ :=
  s.corr (v.embedding w) (v.embedding z)

variable {s : Shape} {w z a b : K}
private lemma corr_eq (s : Shape) (w z : K) (v : FinPlace K) :
    corr s w z v = log (max 1 (v.abv z)) + delta v (s.row w z) := by
  rw [corr, Shape.corr, ← s.map_row, ← s.map_row]
  simp [delta, sub_eq_add_neg]

private lemma content_eq (hb : b ≠ 0) (hz : z ≠ 0) (ha : z^s.n * b = a) (v : FinPlace K) :
    content s a b v * lp v =
      -(2 / s.n * log (v.abv b)) - 2 * log (max 1 (v.abv z)) := by
  have hn : 0 < (s.n:ℝ) := by exact_mod_cast s.n_pos
  have hp : 0 < log (v.resPrime.val:ℝ) := lp_pos v
  rw [← ha, content, Shape.padMin, padVal, padVal, lp, v.norm_embedding, v.norm_embedding,
    map_mul, map_pow, log_mul (pow_ne_zero _ (v.abv.pos hz).ne') (v.abv.pos hb).ne', log_pow]
  rcases le_total 1 (v.abv z) with h | h
  · rw [max_eq_right h, min_eq_left, mul_assoc, div_mul_cancel₀ _ hp.ne']
    · field_simp; ring
    · gcongr; exact le_add_of_nonneg_left (mul_nonneg hn.le (log_nonneg h))
  · rw [max_eq_left h, log_one, min_eq_right, mul_assoc, div_mul_cancel₀ _ hp.ne']
    · ring
    · gcongr
      exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hn.le
        (log_nonpos (v.abv.nonneg _) h))

omit [NumberField K] in
private lemma arch_eq (hw : s.Root w) (hb : b ≠ 0) (ha : z^s.n * b = a)
    (σ : K →+* ℂ) :
    log (size s σ (s.row w z)) + 2 / s.n * log ‖σ b‖ =
      s.delta + log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n)) := by
  have hn : 0 < (s.n:ℝ) := by exact_mod_cast s.n_pos
  have hp : 0 < ‖σ b‖ := by simp [hb]
  have he : ‖σ a‖ ^ ((2:ℝ)/s.n) = ‖σ z‖^2 * ‖σ b‖ ^ ((2:ℝ)/s.n) := by
    rw [← ha, map_mul, map_pow, norm_mul, norm_pow, mul_rpow (by positivity) hp.le,
      ← rpow_natCast_mul (norm_nonneg _), mul_div_cancel₀ _ hn.ne', rpow_two]
  simp only [size, Shape.map_row]
  rw [s.Q_row (hw.map σ), he,
    show ‖σ z‖^2 * ‖σ b‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n) =
      (1 + ‖σ z‖^2) * ‖σ b‖ ^ ((2:ℝ)/s.n) by ring,
    log_mul s.D_pos.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hp, s.delta_eq]
  ring

open Shape

def adj (w z a b : K) (v : FinPlace K) : ℝ :=
  min (padVal (v.embedding a)) (padVal (v.embedding b)) / 3 * lp v + corr .hex w z v

theorem total_adj (hw : hex.Root w) (hb : b ≠ 0) (hz : z ≠ 0) (ha : z^3 * b = a) :
    ∃ C, Total (adj w z a b) C ∧
      ht .hex (hex.row w z)/2 + C =
        (𝔼 σ : K →+* ℂ, termInfinity (σ a) (σ b)) + log 3/4 := by
  have hd := total_wsum (finite_delta (hex.row w z))
  have htot := (hd.mul 2).sub ((total_log b).mul (2 / (hex.n:ℝ)))
  refine ⟨_, (htot.div 2).congr ?_,?_⟩
  · intro v
    have hc := content_eq (s:=.hex) hb hz ha v
    rw [content,padMin,show hex.n = 3 from rfl,Nat.cast_ofNat] at hc
    rw [adj,corr_eq,show hex.n = 3 from rfl,Nat.cast_ofNat]
    linarith only [hc]
  have he := Finset.expect_congr (s:=Finset.univ) rfl (fun σ _ => arch_eq hw hb ha σ)
  rw [Finset.expect_add_distrib,← Finset.mul_expect,Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty] at he
  have hd' : hex.delta = log 3/2 := by
    norm_num [Shape.delta,Shape.e]
    rw [log_sqrt (by norm_num)]
  rw [show hex.n = 3 from rfl,Nat.cast_ofNat,hd'] at he
  simp only [ht,termInfinity,← Finset.expect_div,show hex.n=3 from rfl,Nat.cast_ofNat]
  linarith only [he]

end Height
end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Only finitely many places are needed in the simultaneous local test.
-/

noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open Filter NumberField Real Spectral Weighted Cyclic.Bridge
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {k : Cover}
variable {ι : Type} [Fintype ι]

lemma Single.sum [IsGalois ℚ K] [IsTotallyComplex K] (h : Single k)
    {y : ι → Fin 2 → K} (hy : ∀ i, y i 0 ≠ 0 ∧ ∀ t : ℚ, y i 1 ≠ t*y i 0)
    (hw : ∀ i, Quadratic.Ready (y i))
    {b : FinPlace K → ℝ} {B : ℝ} (hb : Total b B)
    (hh : ∀ v, ∃ d : ι → ℝ, (∀ i, Quote k (y i) v (d i)) ∧ b v ≤ ∑ i, d i) :
    B ≤ ∑ i, (ht .hex (y i)/2 + k.fee) := by
  classical
  have h₁ (v : FinPlace K) : ∃ d : ι → ℝ, (∀ i, Quote k (y i) v (d i)) ∧ b v ≤ ∑ i, d i ∧
      (b v = 0 → (∀ i, Quote k (y i) v 0) → d = 0) := by
    by_cases hv : b v = 0 ∧ ∀ i, Quote k (y i) v 0
    · exact ⟨0,hv.2,by simp [hv.1],by simp⟩
    obtain ⟨d,hd,he⟩ := hh v
    exact ⟨d,hd,he,fun hv₁ hv₂ => (hv ⟨hv₁,hv₂⟩).elim⟩
  choose d hd hsum hout using h₁
  have hzero (i) : ∀ᶠ v in cofinite, d v i = 0 := by
    filter_upwards [hb.eventually,eventually_all.mpr (fun j => ae_free k (hy j).1)] with v hv hu
    rw [hout v hv hu]
    rfl
  have ht' (i) := total_wsum' (hzero i)
  exact (hb.le (Total.sum (fun i _ => ht' i)) hsum).trans
    (Finset.sum_le_sum fun i _ => h _ (hy i).1 (hy i).2 (hw i) _ _ (ht' i) (fun v => hd v i))

namespace Height
open Shape
variable {a b w z : K}

lemma mark_nr (hw : hex.Root w) (hh : Nonrational w z) :
    hex.row w z 0 ≠ 0 ∧ ∀ t : ℚ, hex.row w z 1 ≠ t*hex.row w z 0 := by
  have he : -w - hex.e = w^2 := by
    rw [Root] at hw
    simp [e] at *
    linear_combination -hw
  refine ⟨hh.1,fun t => ?_⟩
  change w-(-w-hex.e)*z ≠ (t:K)*(1-z)
  rw [he]
  exact hh.2 t

lemma quote_adj (v : FinPlace K) (hz : z^3 = a/b) {d : ℝ}
    (hl : Local k (v.embedding w) (v.embedding a) (v.embedding b) d) :
    Quote k (hex.row w z) v (d * lp v - adj w z a b v) := by
  obtain ⟨F,c,t,r,hc,ht,hne,hj,ho,hr⟩ :=
    hl (v.embedding z) (by rw [← map_pow,hz,map_div₀])
  have he : (fun j => v.embedding (hex.row w z j)) = hex.row (v.embedding w) (v.embedding z) :=
    funext (hex.map_row _ _ _)
  refine ⟨F,c,t,hc,ht,?_,?_,ho.mono ?_⟩
  · rw [← he,← Flag.map_pivot] at hne
    exact (map_ne_zero _).mp hne
  · rwa [Flag.map_slope,he]
  rw [adj,corr,sub_div,add_div, mul_div_cancel_right₀ _ (lp_pos v).ne',
    mul_div_cancel_right₀ _ (lp_pos v).ne']
  unfold lp
  linarith only [hr]

end Height
end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Simultaneous estimates under all embeddings of a Galois realization.
-/

noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open NumberField Real Weighted Cyclic.Bridge Shape OrderTriple.Height
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {k : Cover}
variable {ι : Type} [Fintype ι] [Nonempty ι]

private lemma sum_bound {T S C : ι → ℝ} {D L G H : ℝ}
    (he : ∀ i, T i / 2 + C i = S i + D)
    (hb : (Fintype.card ι:ℝ) * G - ∑ i, C i ≤ ∑ i, (T i/2 + L))
    (ha : ∑ i, S i ≤ Fintype.card ι * H) :
    G ≤ H+D+L := by
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => he i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs hb
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card ι:ℝ))
  linarith only [hs,hb,ha]

theorem Single.field [IsGalois ℚ K] [IsTotallyComplex K] (h : Single k)
    {w : K} {a b z : ι → K} {H : ℝ} {g : Nat.Primes → ℝ}
    (hw : hex.Root w) (h₂ : ∃ t : K, t^2 = 2)
    (h₃ : ∀ i, ∃ ζ, Quadratic.Guided (Quadratic.slope w (z i)) ζ) (hne : ∀ i, a i ≠ 0 ∧ b i ≠ 0)
    (hz : ∀ i, z i ^ 3 = a i/b i) (hnr : ∀ i, Nonrational w (z i) ∧ Quadratic.Found (Quadratic.slope w (z i)))
    (hg : g.HasFiniteSupport)
    (ha : ∀ σ : K →+* ℂ, ∑ i, termInfinity (σ (a i)) (σ (b i)) ≤ Fintype.card ι * H)
    (hl : ∀ v : FinPlace K, ∃ d : ι → ℝ,
      (∀ i, Local k (v.embedding w) (v.embedding (a i)) (v.embedding (b i)) (d i)) ∧
        Fintype.card ι * g v.resPrime ≤ ∑ i, d i) :
    primeSum g ≤ H + log 3/4 + k.fee := by
  have h₀ (i) : z i ≠ 0 := by
    have hzi := div_ne_zero (hne i).1 (hne i).2
    rw [← hz i] at hzi
    exact fun h => hzi (by simp [h])
  choose C hC he using fun i => total_adj hw (hne i).2 (h₀ i) ((eq_div_iff (hne i).2).mp (hz i))
  apply sum_bound he
  · have hp : Total (fun v : FinPlace K => g v.resPrime * lp v) (primeSum g) :=
      total_resPrime K (hg.mul_left (fun p => log p.val))
    refine h.sum (fun i => mark_nr hw (hnr i).1)
      (fun i => Quadratic.ready hw h₂ (hnr i).2 (h₃ i))
      ((hp.mul (Fintype.card ι)).sub (Total.sum fun i _ => hC i)) ?_
    intro v
    obtain ⟨d,hd,hg'⟩ := hl v
    refine ⟨_,fun i => quote_adj v (hz i) (hd i),?_⟩
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← mul_assoc]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hg' (lp_pos v).le) le_rfl
  · rw [← Finset.expect_sum_comm]
    exact Finset.expect_le Finset.univ_nonempty (fun σ _ => ha σ)

end OrderTriple
end

/-
SPDX-License-Identifier: Apache-2.0
Realization in a common Galois extension, adapted from OpenAI/math
(Cyclic/Bridge), under the Apache-2.0 license.
-/

noncomputable section
namespace OrderTriple
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open NumberField Real

local instance : Algebra.IsAlgebraic ℚ Qbar := Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Bridge.qbar_algClosure

private lemma exists_field {S : Set Qbar} (h : S.Finite) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (f : K →+* Qbar), S ⊆ Set.range f := by
  have := h.to_subtype
  let K := FiniteGaloisIntermediateField.adjoin ℚ S
  have hK : NumberField K := NumberField.of_module_finite ℚ K
  refine ⟨K, inferInstance, hK, ?_, K.toIntermediateField.val.toRingHom, ?_⟩
  · exact K.isGalois
  exact fun x hx ↦ ⟨⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ S hx⟩, rfl⟩

private lemma totally_complex {K : Type} [Field K] {s : Shape} {w : K} (h : s.Root w) :
    IsTotallyComplex K := by
  constructor
  intro v
  refine ⟨v.embedding, fun hv ↦ ?_, v.mk_embedding⟩
  exact (h.map v.embedding).conj_ne (RingHom.congr_fun hv w)

theorem Single.comparison {k : Cover} (h : Single k) : Comparison k := by
  intro ι _ _ w a b H g hw hn hr hg hcomplex hpadic
  choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (a i / b i) (show 0<3 by decide)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (2:Qbar) (show 0<2 by decide)
  choose η hη using fun i => Quadratic.guide (hr i _ (hz i)).2
  obtain ⟨K,_,_,_,f,hf'⟩ := exists_field
    ((((((Set.finite_range a).union (Set.finite_range b)).union (Set.finite_range z)).insert w).insert t).union
      (Set.finite_range η))
  have hft := Set.Subset.trans Set.subset_union_left hf'
  choose η' hη' using fun i => hf' (show η i ∈ _ from .inr ⟨i,rfl⟩)
  obtain ⟨t',rfl⟩ := hft (Set.mem_insert _ _)
  have hf := Set.Subset.trans (Set.subset_insert _ _) hft
  have ht' : t'^2 = 2 := f.injective (by rw [map_pow,map_ofNat,ht])
  obtain ⟨w',rfl⟩ := hf (Set.mem_insert _ _)
  choose a' ha using fun i => hf (show a i ∈ _ from .inr (.inl (.inl ⟨i, rfl⟩)))
  choose b' hb using fun i => hf (show b i ∈ _ from .inr (.inl (.inr ⟨i, rfl⟩)))
  choose z' he using fun i => hf (show z i ∈ _ from .inr (.inr ⟨i, rfl⟩))
  have hw' : Shape.hex.Root w' := f.injective (by simpa [Shape.Root] using hw)
  have := totally_complex hw'
  have hz' (i) : z' i ^ 3 = a' i / b' i :=
    f.injective (by rw [map_pow,he,hz,map_div₀,ha,hb])
  have hgc (i) : ∃ ζ, Quadratic.Guided (Quadratic.slope w' (z' i)) ζ := by
    refine ⟨η' i,Quadratic.Guided.of_map f ?_⟩
    simpa [Quadratic.slope,he,hη'] using hη i
  refine h.field hw' ⟨t',ht'⟩ hgc ?_ hz' ?_ hg ?_ ?_
  · intro i
    simpa only [← ha i,← hb i,map_ne_zero] using hn i
  · intro i
    obtain ⟨⟨h₁,h₂⟩,hs⟩ := hr i _ (hz i)
    refine ⟨⟨?_,?_⟩,Quadratic.Found.of_map f (by simpa [Quadratic.slope,he] using hs)⟩
    · intro h₃
      apply h₁
      simpa only [map_sub,map_one,he,map_zero] using congrArg f h₃
    intro t h₃
    apply h₂ t
    simpa only [map_sub,map_mul,map_ratCast,map_pow,map_one,he] using congrArg f h₃
  · intro σ
    obtain ⟨τ,rfl⟩ := Emb.exists_comp_eq f σ
    simpa only [RingHom.comp_apply,ha,hb] using hcomplex τ
  intro v
  obtain ⟨τ,hτ⟩ := Emb.exists_comp_eq f v.embedding
  rw [← hτ]
  simpa only [RingHom.comp_apply,ha,hb] using hpadic v.resPrime τ

theorem of_single (hd : Single .D) (hx : Single .X) {a b c : ℕ}
    (h : PrimitiveSum a b c) (e : a+b=c) (fa : Full 3 a) (fb : Full 3 b) (fc : Full 3 c) :
    c^4362877 < (2^42 : ℕ)^4362877 * (base (a*b*c))^17550000 :=
  of_comparisons hd.comparison hx.comparison d_local x_local h e fa fb fc

end OrderTriple
end
